#!/usr/bin/env bash
set -euo pipefail
: "${1:?usage: build.sh LIBQUICR_SOURCE LIBQUICR_NINJA_BUILD}"
: "${2:?usage: build.sh LIBQUICR_SOURCE LIBQUICR_NINJA_BUILD}"
source_dir=$(cd "$1" && pwd -P)
build_dir=$(cd "$2" && pwd -P)
fixture_dir=$(cd "$(dirname "$0")" && pwd -P)
resolve_ninja_options() {
    local prefix=$1
    sed -n "s/^  $prefix = //p"
}
cd "$build_dir"
integration_record=$(awk '/^build .*quicr_integration_test.dir\/test_server.cpp.o:/{matched=1} matched{if (!$0) exit; print}' build.ninja)
unit_link_record=$(awk '/^build test\/quicr_test /{matched=1} matched{if (!$0) exit; print}' build.ninja)
read -r -a include_paths <<< "$(resolve_ninja_options INCLUDES <<< "$integration_record")"
read -r -a defines <<< "$(resolve_ninja_options DEFINES <<< "$integration_record")"
read -r -a libraries <<< "$(resolve_ninja_options LINK_LIBRARIES <<< "$unit_link_record")"
${CXX:-c++} -std=c++20 -g "${include_paths[@]}" "${defines[@]}" \
    "$fixture_dir/server.cpp" "$source_dir/test/integration_test/test_server.cpp" \
    "${libraries[@]}" -o "$fixture_dir/server"
