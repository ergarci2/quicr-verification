#include "quicr/session_manager.h"
#include "test_server.h"

#include <chrono>
#include <future>
#include <iostream>
#include <thread>

using namespace quicr;
using namespace std::chrono_literals;

int main(int argc, char** argv)
{
    if (argc != 2 && argc != 3) {
        return 2;
    }
    SessionManager manager;
    auto callbacks = quicr_test::TestServer::Create();
    std::promise<SetupAttributes> setup;
    auto setup_result = setup.get_future();
    callbacks->SetSetupReceivedPromise(std::move(setup));
    std::promise<quicr_test::TestServer::SubscribeDetails> subscribe;
    auto subscribe_result = subscribe.get_future();
    callbacks->SetSubscribePromise(std::move(subscribe));

    ServerConfig config;
    config.endpoint_id = "browser-wire-fixture";
    config.server_bind_ip = "127.0.0.1";
    config.server_port = static_cast<uint16_t>(std::stoi(argv[1]));
    config.transport_config.tls_cert_filename = "server-cert.pem";
    config.transport_config.tls_key_filename = "server-key.pem";
    config.transport_config.quic_qlog_path = "qlog";
    config.transport_config.time_queue_max_duration = 10000;
    config.transport_config.debug = true;
    manager.AddTransport(config, callbacks);
    std::cout << "LISTENING" << std::endl;

    if (setup_result.wait_for(20s) != std::future_status::ready) {
        std::cerr << "SETUP timed out\n";
        return 1;
    }
    std::cout << "NATIVE SETUP received" << std::endl;
    if (subscribe_result.wait_for(10s) != std::future_status::ready) {
        std::cerr << "SUBSCRIBE timed out\n";
        return 1;
    }
    const auto request = subscribe_result.get();
    const FullTrackName expected{ TrackNamespace(std::vector<std::string>{ "loopback" }), { 'p', 'r', 'o', 'b', 'e' } };
    if (request.track_full_name.name_space != expected.name_space || request.track_full_name.name != expected.name) {
        std::cerr << "Unexpected subscription track\n";
        return 1;
    }
    const auto alias = TrackHash(expected).track_fullname_hash;
    const auto deadline = std::chrono::steady_clock::now() + 2s;
    std::shared_ptr<quicr_test::TestPublishTrackHandler> publisher;
    while (std::chrono::steady_clock::now() < deadline) {
        publisher = callbacks->GetSubscriberPublishHandler(alias);
        if (publisher && publisher->CanPublish()) {
            break;
        }
        std::this_thread::sleep_for(10ms);
    }
    if (!publisher || !publisher->CanPublish()) {
        std::cerr << "Publisher never became ready\n";
        return 1;
    }
    std::cout << "NATIVE SUBSCRIBE received" << std::endl;
    if (argc != 3 && std::cin.get() != '\n') {
        std::cerr << "Missing publish signal\n";
        return 1;
    }
    const Bytes payload{ 0x51, 0x55, 0x49, 0x43, 0x52 };
    const ObjectHeaders headers{ .group_id = 1, .object_id = 0, .payload_length = payload.size() };
    if (publisher->PublishObject(headers, payload) != PublishTrackHandler::PublishObjectStatus::kOk) {
        std::cerr << "PublishObject failed\n";
        return 1;
    }
    std::cout << "NATIVE OBJECT enqueued" << std::endl;
    std::this_thread::sleep_for(3s);
}
