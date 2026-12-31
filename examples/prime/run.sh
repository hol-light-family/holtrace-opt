#!/bin/sh
# Downloads a small trace, shortens it, and converts it to HOLTrace-c:
#
#     examples/prime/run.sh [STEP ..]
#
# The steps, all by default:
#
#     download   prime.50   the trace, compared with its checksum
#     shorten    short.50   prime.50 after the passes of holtrace-opt
#     compact    short.5c   prime.50 after the preset compact, as HOLTrace-c
#
# The files go to the directory of this script, and git ignores them. A file
# that exists is not made again; remove it to repeat its step. The last two
# steps check their output with `--verify`.
#
# HOLTRACE_OPT is the program, by default the one that cargo builds from this
# repository. The script needs curl, gunzip, and sha256sum or shasum.
set -eu

url=https://holtrace.cr.yp.to/prime.50.gz
sha256=dbe3ba80bcdf5f76978b45762e78478f685187cbe6283e457c212c4d64d84226

here=$(cd "$(dirname "$0")" && pwd)
fail() { echo "run.sh: $*" >&2; exit 1; }

[ $# -gt 0 ] || set -- download shorten compact
for step; do
  case $step in
    download | shorten | compact) ;;
    *) fail "no step $step; there are: download shorten compact" ;;
  esac
done
# the script changes the directory
case ${HOLTRACE_OPT:-} in
  */*) HOLTRACE_OPT=$(cd "$(dirname "$HOLTRACE_OPT")" && pwd)/${HOLTRACE_OPT##*/} ;;
esac
cd "$here"

opt() {
  if [ -n "${HOLTRACE_OPT:-}" ]; then
    "$HOLTRACE_OPT" "$@"
  else
    cargo run --release --locked --quiet --manifest-path "$here/../../Cargo.toml" --bin holtrace-opt -- "$@"
  fi
}

checksum() {
  if command -v sha256sum > /dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d ' ' -f 1
}

needs() { [ -f "$1" ] || fail "$1 is missing; run the step $2 first"; }

download() {
  curl -fL --retry 3 -o prime.50.gz.part "$url"
  [ "$(checksum prime.50.gz.part)" = "$sha256" ] ||
    fail "$url is not the file that this script expects; it may have been replaced by a newer trace"
  gunzip -c prime.50.gz.part > prime.50.part
  mv prime.50.part prime.50
  rm prime.50.gz.part
}

shorten() {
  needs prime.50 download
  opt prime.50 -o short.50 --verify
}

compact() {
  needs prime.50 download
  opt prime.50 -o for-compact.50 --preset compact --verify
  opt compact for-compact.50 -o short.5c --verify
}

for step; do
  case $step in
    download) file=prime.50 ;;
    shorten) file=short.50 ;;
    compact) file=short.5c ;;
  esac
  if [ -f "$file" ]; then
    echo "$step: $file exists"
  else
    echo "$step: making $file"
    "$step"
  fi
done

echo
for file in prime.50 short.50 short.5c; do
  [ ! -f "$file" ] || printf '%-10s %9d bytes\n' "$file" "$(wc -c < "$file")"
done
