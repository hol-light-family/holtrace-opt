#!/bin/sh
# Shortens the recorded trace of a small proof with a pass of holtrace-opt,
# and prints both versions:
#
#     examples/rewrite-passes/run.sh NAME
#
# NAME is a directory next to this script; its settings.sh has the options. The
# result is NAME/short.50, which git ignores. Of a long proof, the script prints
# only the last lines.
#
# HOLTRACE_OPT is the program, by default the one that cargo builds from this
# repository. The script needs cargo in any case, for the viewer.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
fail() { echo "run.sh: $*" >&2; exit 1; }

names=$(cd "$here" && for d in */; do printf '%s ' "${d%/}"; done)
[ $# -eq 1 ] || fail "usage: run.sh NAME, where NAME is one of: $names"
name=${1%/}
[ -f "$here/$name/settings.sh" ] || fail "no example $name; there are: $names"
. "$here/$name/settings.sh"
# the script changes the directory
case ${HOLTRACE_OPT:-} in
  */*) HOLTRACE_OPT=$(cd "$(dirname "$HOLTRACE_OPT")" && pwd)/${HOLTRACE_OPT##*/} ;;
esac
cd "$here/$name"

build() { cargo run --release --locked --quiet --manifest-path "$here/../../Cargo.toml" "$@"; }

opt() {
  if [ -n "${HOLTRACE_OPT:-}" ]; then
    "$HOLTRACE_OPT" "$@"
  else
    build --bin holtrace-opt -- "$@"
  fi
}

show() {
  text=$(build --example show "$1")
  lines=$(printf '%s\n' "$text" | wc -l)
  echo
  echo "$name/$1:"
  if [ "$lines" -le 200 ]; then
    printf '%s\n' "$text"
  else
    echo " ..."
    printf '%s\n' "$text" | tail -n 10
  fi
}

# shellcheck disable=SC2086 # several options
opt original.50 -o short.50 $options
show original.50
show short.50
