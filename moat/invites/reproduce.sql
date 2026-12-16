\set ON_ERROR_STOP on

CREATE EXTENSION IF NOT EXISTS dblink;
INSERT INTO orgs (name) VALUES ('invite-repro');
INSERT INTO users (id, email, idp_provider, idp_subject)
VALUES ('00000000-0000-0000-0000-000000000001', 'member@example.test', 'test', 'member');
INSERT INTO rooms (id, name, namespace_prefix, org)
VALUES ('00000000-0000-0000-0000-000000000002', 'invite-repro', 'test/invite-repro', 'invite-repro');
INSERT INTO room_invites (id, room_id, code, created_by, max_uses)
VALUES ('00000000-0000-0000-0000-000000000003', '00000000-0000-0000-0000-000000000002',
        'first', '00000000-0000-0000-0000-000000000001', 1),
       ('00000000-0000-0000-0000-000000000004', '00000000-0000-0000-0000-000000000002',
        'second', '00000000-0000-0000-0000-000000000001', 1);

SELECT dblink_connect('first', 'dbname=' || current_database());
SELECT dblink_connect('second', 'dbname=' || current_database());

CREATE FUNCTION pg_temp.verify_invite_race(charge_on_conflict bool) RETURNS text
LANGUAGE plpgsql AS $race$
DECLARE
    room constant uuid := '00000000-0000-0000-0000-000000000002';
    member constant uuid := '00000000-0000-0000-0000-000000000001';
    -- Queries from redeem_invite_atomic at the Moat revision in source-lock.json.
    lock_invite constant text := 'SELECT use_count FROM room_invites WHERE id = %L FOR UPDATE';
    check_member constant text := 'SELECT role FROM room_members WHERE room_id = %L AND user_id = %L';
    add_member constant text := '
        INSERT INTO room_members (id, room_id, user_id, role, added_at)
        VALUES (%L, %L, %L, %L, NOW())
        ON CONFLICT (room_id, user_id) DO NOTHING';
    charge_invite constant text := 'UPDATE room_invites SET use_count = use_count + 1 WHERE id = %L';
    session text;
    invite uuid;
    insert_status text;
    expected_status text;
    observed_uses int;
    membership_count int;
BEGIN
    -- Hold both locks and complete both membership checks before either insert.
    FOREACH session IN ARRAY ARRAY['first', 'second'] LOOP
        SELECT id INTO STRICT invite FROM room_invites WHERE code = session;
        PERFORM dblink_exec(session, 'BEGIN ISOLATION LEVEL READ COMMITTED');
        SELECT use_count INTO STRICT observed_uses
          FROM dblink(session, format(lock_invite, invite)) AS row(use_count int);
        IF observed_uses <> 0 OR EXISTS (
            SELECT role FROM dblink(session, format(check_member, room, member)) AS row(role member_role)
        ) THEN
            RAISE EXCEPTION 'Expected a free invite and absent membership for %', session;
        END IF;
    END LOOP;

    FOREACH session IN ARRAY ARRAY['first', 'second'] LOOP
        SELECT id INTO STRICT invite FROM room_invites WHERE code = session;
        insert_status := dblink_exec(session, format(add_member, gen_random_uuid(), room, member, 'publisher'));
        expected_status := CASE session WHEN 'first' THEN 'INSERT 0 1' ELSE 'INSERT 0 0' END;
        IF insert_status <> expected_status THEN
            RAISE EXCEPTION '% session returned %, expected %', session, insert_status, expected_status;
        END IF;
        IF charge_on_conflict OR insert_status = 'INSERT 0 1' THEN
            PERFORM dblink_exec(session, format(charge_invite, invite));
        END IF;
        PERFORM dblink_exec(session, 'COMMIT');
    END LOOP;

    SELECT count(*) INTO membership_count FROM room_members WHERE room_id = room;
    SELECT sum(use_count) INTO observed_uses FROM room_invites WHERE room_id = room;
    IF membership_count <> 1 OR observed_uses <> (CASE WHEN charge_on_conflict THEN 2 ELSE 1 END) THEN
        RAISE EXCEPTION 'Unexpected result: % membership rows, % total invite uses', membership_count, observed_uses;
    END IF;
    RETURN format('%s membership, %s total invite uses', membership_count, observed_uses);
END
$race$;

SELECT pg_temp.verify_invite_race(true) AS pinned_source_result;
DELETE FROM room_members WHERE room_id = '00000000-0000-0000-0000-000000000002';
UPDATE room_invites SET use_count = 0 WHERE room_id = '00000000-0000-0000-0000-000000000002';
SELECT pg_temp.verify_invite_race(false) AS conflict_aware_result;
SELECT dblink_disconnect('first'), dblink_disconnect('second');
