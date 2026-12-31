#!/bin/sh
# Records the proof of an example again, after a change of its proof.ml:
#
#     HOL_LIGHT=DIR examples/rewrite-passes/record.sh NAME
#
# DIR is a HOL Light with the recorder of HOLTrace; docs/guide.html describes
# the installation. The result is NAME/original.50, with only what the theorems
# in NAME/settings.sh need. The traces here come from commit 72f2059e of
# https://github.com/jrh13/hol-light and from HOLTrace 20261122. Other versions
# can give other numbers of inferences.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
fail() { echo "record.sh: $*" >&2; exit 1; }

names=$(cd "$here" && for d in */; do printf '%s ' "${d%/}"; done)
[ $# -eq 1 ] || fail "usage: record.sh NAME, where NAME is one of: $names"
name=${1%/}
[ -f "$here/$name/settings.sh" ] || fail "no example $name; there are: $names"
[ -x "${HOL_LIGHT:-}/hol.sh" ] || fail "set HOL_LIGHT to the directory of a HOL Light with the recorder"
. "$here/$name/settings.sh"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

{
  echo "loadt \"$here/$name/proof.ml\";;"
  for theorem in $theorems; do echo "holtrace_nameonethm(\"$theorem\", $theorem);;"; done
  echo "holtrace_stop();;"
} > "$work/record.ml"
if ! HOLTRACE_SAVE=$work/recorded.50 LINE_EDITOR=env "$HOL_LIGHT/hol.sh" < "$work/record.ml" > "$work/hol.log" 2>&1 ||
  grep -q '^Error\|^Exception' "$work/hol.log"; then
  tail -n 40 "$work/hol.log" >&2
  exit 1
fi
# shellcheck disable=SC2086 # several names
cargo run --release --locked --quiet --manifest-path "$here/../../Cargo.toml" --bin holtrace-opt -- \
  prune --no-claims "$work/recorded.50" -o "$here/$name/original.50" $theorems
