#include <quicr/containers/stream_buffer.h>
#include <quicr/messages/message_serialisation.h>

#include <cstdint>
#include <iostream>
#include <vector>

using quicr::messages::StreamSubGroupObject;
using quicr::StreamBuffer;

enum class ParseResult { Delivered, ConsumedIncomplete, Unexpected };

ParseResult Parse(const char* label, const std::vector<std::uint8_t>& wire) {
    StreamBuffer<std::uint8_t> buffer;
    buffer.Push(wire);
    StreamSubGroupObject object;
    object.properties.emplace(0x51);
    const bool parsed = buffer >> object;
    std::cout << label << " parsed=" << std::boolalpha << parsed
              << " payload-bytes=" << object.payload.size()
              << " buffered-bytes=" << buffer.Size() << '\n';
    if (buffer.Size() != 0) {
        return ParseResult::Unexpected;
    }
    if (parsed && object.payload == std::vector<std::uint8_t>{0x41}) {
        return ParseResult::Delivered;
    }
    if (!parsed && object.payload.empty()) {
        return ParseResult::ConsumedIncomplete;
    }
    return ParseResult::Unexpected;
}

int main() {
    // Object delta, entire properties length, property delta (0x39, application
    // use), property length, property byte, object payload length and payload.
    const auto minimal = Parse("minimal", {0x00, 0x03, 0x39, 0x01, 0x7f, 0x01, 0x41});
    const auto nonminimal = Parse("nonminimal", {0x00, 0x04, 0x39, 0x80, 0x01, 0x7f, 0x01, 0x41});
    return minimal == ParseResult::Delivered && nonminimal == ParseResult::ConsumedIncomplete ? 0 : 1;
}
