use cat_token::moqt::{MoqtValidator, RelayRequestContext};
use cat_token::{
    CatError, CatToken, CatTokenValidator, Decoder, HmacSha256Algorithm, MoqtAction, encode_token,
};
use chrono::{Duration, Utc};
use serde_json::Value;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

#[test]
fn shared_cat_validation() {
    let validator =
        env::var_os("CATAPULT_VALIDATOR").expect("set CATAPULT_VALIDATOR to c4m_validate");
    let work = PathBuf::from(
        env::var_os("CAT_INTEROP_TMP")
            .expect("set CAT_INTEROP_TMP to an empty temporary directory"),
    );
    let fixtures: Value =
        serde_json::from_str(include_str!("test_data/cat_test_vectors.json")).unwrap();
    let secret = fixtures["keys"]["hmac_sha256"].as_str().unwrap();
    let key = HmacSha256Algorithm::new(&hex::decode(secret).unwrap());
    let key_path = work.join("shared.secret");
    let token_path = work.join("shared.hex");
    fs::write(&key_path, secret).unwrap();

    const ISSUER: &str = "https://auth.example.com";
    const AUDIENCE: &str = "https://relay.example.com";
    let cpp_validator = |token_path: &Path, issuer: &str, audience: &str| {
        let mut command = Command::new(&validator);
        command
            .arg("--token")
            .arg(token_path)
            .arg("--key")
            .arg(&key_path)
            .args(["--iss", issuer, "--aud", audience, "--json"]);
        command
    };
    let now = Utc::now();
    let baseline = CatToken::new()
        .with_issuer(ISSUER)
        .with_single_audience(AUDIENCE);
    let valid = encode_token(&baseline, &key).unwrap();
    let expired = encode_token(
        &baseline.clone().with_expiration(now - Duration::hours(1)),
        &key,
    )
    .unwrap();
    let early = encode_token(
        &baseline.clone().with_not_before(now + Duration::hours(1)),
        &key,
    )
    .unwrap();
    let mut tampered = valid.clone();
    *tampered.last_mut().unwrap() ^= 1;

    for (name, token, issuer, audience, expected) in [
        ("valid", &valid, ISSUER, AUDIENCE, true),
        (
            "wrong issuer",
            &valid,
            "https://other.example",
            AUDIENCE,
            false,
        ),
        (
            "wrong audience",
            &valid,
            ISSUER,
            "https://other.example",
            false,
        ),
        ("expired", &expired, ISSUER, AUDIENCE, false),
        ("not yet valid", &early, ISSUER, AUDIENCE, false),
        ("tampered MAC", &tampered, ISSUER, AUDIENCE, false),
    ] {
        let rust_validator = CatTokenValidator::for_expected_issuers([issuer])
            .with_expected_audiences(vec![audience.to_string()]);
        let rust = Decoder::with_algorithm(&key)
            .decode(token)
            .and_then(|verified| verified.validate(&rust_validator))
            .map(|_| ());
        assert_eq!(
            rust.is_ok(),
            expected,
            "{name}: cat-token returned {rust:?}"
        );

        fs::write(&token_path, hex::encode(token)).unwrap();
        let cpp = cpp_validator(&token_path, issuer, audience)
            .args(["--now", &now.timestamp().to_string()])
            .output()
            .unwrap();
        let expected_exit = if expected { 0 } else { 1 };
        assert_eq!(
            cpp.status.code(),
            Some(expected_exit),
            "{name}: c4m_validate returned {}{}",
            String::from_utf8_lossy(&cpp.stdout),
            String::from_utf8_lossy(&cpp.stderr),
        );
        println!(
            "{name}: both {}",
            if expected { "accepted" } else { "rejected" }
        );
    }

    // Rust reads the wall clock internally. Discard any sample that crosses
    // a whole-second boundary before comparing the pinned expiry behavior.
    let rust_validator = CatTokenValidator::for_expected_issuers([ISSUER])
        .with_expected_audiences(vec![AUDIENCE.to_string()]);
    let (exp, token, rust) = (0..10)
        .find_map(|_| {
            let now = Utc::now();
            let exp = now.timestamp();
            let signed = encode_token(&baseline.clone().with_expiration(now), &key).unwrap();
            let rust = Decoder::with_algorithm(&key)
                .decode(&signed)
                .unwrap()
                .validate(&rust_validator);
            (Utc::now().timestamp() == exp).then_some((exp, signed, rust))
        })
        .expect("could not validate within the expiration second");
    assert!(
        rust.is_ok(),
        "pinned cat-token should reproduce the expiry finding"
    );
    fs::write(&token_path, hex::encode(token)).unwrap();
    let cpp = cpp_validator(&token_path, ISSUER, AUDIENCE)
        .args(["--now", &exp.to_string()])
        .output()
        .unwrap();
    assert_eq!(cpp.status.code(), Some(1), "{cpp:?}");
    let report: Value = serde_json::from_slice(&cpp.stdout).unwrap();
    assert_eq!(report["error_type"], "TokenExpiredError");
    println!("at exp: Catapult rejected, cat-token accepted (RFC 8392 finding)");

    // Check the known scope-format divergence using the same C++-minted token
    // and subscribe request in both implementations.
    let draft_token = work.join("draft-scope.cbor");
    let generator = PathBuf::from(&validator).with_file_name("c4m_generate");
    let generated = Command::new(generator)
        .args(["token", "--alg", "HS256", "--key"])
        .arg(&key_path)
        .args(["--iss", ISSUER, "--aud", AUDIENCE])
        .args([
            "--scope",
            "subscribe:live:video",
            "--format",
            "raw",
            "--out",
        ])
        .arg(&draft_token)
        .status()
        .unwrap();
    assert!(generated.success(), "c4m_generate exited with {generated}");

    let output = cpp_validator(&draft_token, ISSUER, AUDIENCE)
        .args([
            "--action",
            "subscribe",
            "--namespace",
            "live",
            "--track",
            "video",
        ])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");

    let validated = Decoder::with_algorithm(&key)
        .decode(&fs::read(draft_token).unwrap())
        .unwrap()
        .validate(&rust_validator)
        .unwrap();
    let request = RelayRequestContext::new(
        AUDIENCE,
        MoqtAction::Subscribe,
        vec![b"live".to_vec()],
        b"video".to_vec(),
    );
    let rust = MoqtValidator::new().authorize(&validated, &request);
    assert!(matches!(rust, Err(CatError::MoqtActionNotAuthorized(_))));
    println!("Catapult draft scope: Catapult admitted, cat-token denied");
}
