#!/bin/sh
# Downloads the trace of a large proof, shortens it, and converts it to
# HOLTrace-c:
#
#     examples/big-math/run.sh NAME [STEP ..]
#
# NAME is a directory next to this script; its settings.sh has the address of
# the trace and the names of the main theorems. The steps, all by default:
#
#     download   original.50.zst   the trace, compared with its checksum
#     prune      pruned.50         only what the main theorems need, no claims
#     shorten    short.50          pruned.50 after the passes of holtrace-opt
#     compact    short.5c          pruned.50 after the preset compact, as
#                                  HOLTrace-c
#
# One more step has to be named:
#
#     measure    results.md        inferences and sizes of all these files
#
# The files go to NAME/. Git ignores all but results.md, so `git diff` shows if
# a run gives other figures. A file that exists is not made again, except for
# results.md; remove it to repeat its step. The steps `shorten` and `compact`
# check their output with `--verify`.
#
# THREADS is the number of threads, by default 8. HOLTRACE_OPT is the program,
# by default the one that cargo builds from this repository. The script needs
# curl, zstd, and sha256sum or shasum.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
fail() { echo "run.sh: $*" >&2; exit 1; }

names=$(cd "$here" && for d in */; do printf '%s ' "${d%/}"; done)
[ $# -gt 0 ] || fail "usage: run.sh NAME [STEP ..], where NAME is one of: $names"
name=${1%/}
shift
[ -f "$here/$name/settings.sh" ] || fail "no example $name; there are: $names"
[ $# -gt 0 ] || set -- download prune shorten compact
for step; do
  case $step in
    download | shorten | compact) ;;
    prune | measure) command -v zstd > /dev/null || fail "zstd is missing" ;;
    *) fail "no step $step; there are: download prune shorten compact measure" ;;
  esac
done
. "$here/$name/settings.sh"
# the script changes the directory
case ${HOLTRACE_OPT:-} in
  */*) HOLTRACE_OPT=$(cd "$(dirname "$HOLTRACE_OPT")" && pwd)/${HOLTRACE_OPT##*/} ;;
esac
cd "$here/$name"
threads=${THREADS:-8}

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

needs() { [ -f "$1" ] || fail "$name/$1 is missing; run the step $2 first"; }

download() {
  curl -fL --retry 3 -o original.50.zst.part "$url"
  [ "$(checksum original.50.zst.part)" = "$sha256" ] ||
    fail "$url is not the file that settings.sh describes; it may have been replaced by a newer trace"
  mv original.50.zst.part original.50.zst
}

prune() {
  needs original.50.zst download
  zstd -dqf original.50.zst -o original.50
  # shellcheck disable=SC2086 # several names
  opt prune original.50 -o pruned.50 --no-claims $theorems
  rm original.50
}

# pruned.50 has the names of all theorems on the way. Without $theorems, the
# passes would have to keep each of them.
shorten() {
  needs pruned.50 prune
  # shellcheck disable=SC2086 # several options and names
  opt pruned.50 -o short.50 $options --threads "$threads" --stats short.json --verify $theorems
}

# The preset compact leaves the repetition in the proof that the format can
# express, so this is smaller than a conversion of short.50.
compact() {
  needs pruned.50 prune
  # shellcheck disable=SC2086 # several names
  [ -f for-compact.50 ] || opt pruned.50 -o for-compact.50 --preset compact --threads "$threads" --verify $theorems
  # shellcheck disable=SC2086
  opt compact for-compact.50 -o short.5c --verify $theorems
}

# A row of the table: a name and a file.
row() {
  # shellcheck disable=SC2086 # several names
  count=$(opt validate "$2" $theorems | sed -n 's/^valid: .* \([0-9]*\) inferences*,.*/\1/p')
  [ -n "$count" ] || fail "$2 is not valid"
  echo "| $1 | $count | $(wc -c < "$2") | $(zstd -19 --long=27 -T0 -qc "$2" | wc -c) |"
}

measure() {
  needs original.50.zst download
  needs pruned.50 prune
  needs short.50 shorten
  needs short.5c compact
  zstd -dqf original.50.zst -o original.50
  # shellcheck disable=SC2086 # several names
  opt prune short.50 -o short-claims.50 --claims --quiet $theorems
  {
    echo "# Results for \`$name\`"
    echo
    echo "**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs."
    echo
    echo "| File | Inferences | Bytes | Bytes after zstd |"
    echo "| --- | ---: | ---: | ---: |"
    row "Published trace" original.50
    row "\`pruned.50\`, without claims" pruned.50
    row "\`short.50\`, without claims" short.50
    row "\`short.50\`, with claims" short-claims.50
    row "\`short.5c\`, HOLTrace-c" short.5c
    echo
    echo "- SHA-256 of \`original.50.zst\`: \`$(checksum original.50.zst)\`"
    echo "- Program: $(opt --version), with \`$options\` for \`short.50\`"
    echo "- Compression: \`zstd -19 --long=27\`, version $(zstd -q --version)"
  } > results.md.part
  mv results.md.part results.md
  rm original.50 short-claims.50
}

for step; do
  if [ "$step" = measure ]; then
    echo "measure: making $name/results.md"
    measure
    continue
  fi
  case $step in
    download) file=original.50.zst ;;
    prune) file=pruned.50 ;;
    shorten) file=short.50 ;;
    compact) file=short.5c ;;
  esac
  if [ -f "$file" ]; then
    echo "$step: $name/$file exists"
  else
    echo "$step: making $name/$file"
    "$step"
  fi
done

echo
for file in original.50.zst pruned.50 short.50 short.5c; do
  [ ! -f "$file" ] || printf '%-16s %12d bytes\n' "$file" "$(wc -c < "$file")"
done
