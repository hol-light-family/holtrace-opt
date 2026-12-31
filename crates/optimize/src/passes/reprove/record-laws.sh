#!/bin/sh
# Records the proofs of the laws in laws.ml, in this directory, again, after a
# change of that file:
#
#     crates/optimize/src/passes/reprove/record-laws.sh [OUTPUT.50]
#
# By default, the output is laws.50 next to laws.ml, which the program
# contains. The script downloads HOL Light and HOLTrace, builds HOL Light with
# HOLTrace's recorder in a temporary directory, loads laws.ml there, and drops
# all that the laws do not need. With the versions below and the same version
# of holtrace-opt, the same laws.ml gives the same bytes.
#
# It needs git, curl, sha256sum, make, python3, cargo, and OCaml with the
# packages camlp5 and zarith, which HOL Light needs, too. For example, with
# opam, which says if the libraries GMP or PCRE2 are missing:
#
#     opam switch create hol-light 5.4.0
#     eval "$(opam env --switch hol-light)"
#     opam install camlp5.8.04.00 zarith
set -eu

# a commit of https://github.com/jrh13/hol-light
HOL_LIGHT=72f2059e632021b940636156925a7500a3f253fd
# a release from https://holtrace.cr.yp.to/
HOLTRACE=holtrace-20261122
HOLTRACE_SHA256=7e6cf89f7482cfebbd405d5e87fd26e14771872c17eb3707f87fdfa02ea8c878

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
laws=$here/laws.ml
output=${1:-${laws%.ml}.50}
opt() { cargo run --release --locked --quiet --manifest-path "$root/Cargo.toml" --bin holtrace-opt -- "$@"; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

git init -q "$work/hol-light"
git -C "$work/hol-light" fetch -q --depth 1 https://github.com/jrh13/hol-light "$HOL_LIGHT"
git -C "$work/hol-light" checkout -q FETCH_HEAD
curl -fsSL --retry 3 -o "$work/$HOLTRACE.tar.gz" "https://holtrace.cr.yp.to/$HOLTRACE.tar.gz"
echo "$HOLTRACE_SHA256  $work/$HOLTRACE.tar.gz" | sha256sum -c --quiet
tar -xzf "$work/$HOLTRACE.tar.gz" -C "$work"
# `install-worker install+hashtt DIRECTORY`; Python 3.14 forks only if asked
(cd "$work/$HOLTRACE" && python3 -c '
import multiprocessing, runpy, sys
multiprocessing.set_start_method("fork")
del sys.argv[0]
runpy.run_path(sys.argv[0], run_name="__main__")
' install-worker install+hashtt "$work/hol-light")
make -C "$work/hol-light" > "$work/make.log" 2>&1 || { tail -n 40 "$work/make.log" >&2; exit 1; }

# If an error stops laws.ml, `all_laws` has no value and the trace has no names.
cat > "$work/record.ml" << END
loadt "$laws";;
holtrace_namethm all_laws;;
holtrace_stop();;
END
HOLTRACE_SAVE=$work/recorded.50 LINE_EDITOR=env "$work/hol-light/hol.sh" < "$work/record.ml" > "$work/hol.log" 2>&1
tail -c 2000 "$work/recorded.50" | grep -q '^/' || { tail -n 40 "$work/hol.log" >&2; exit 1; }

opt prune --no-claims "$work/recorded.50" -o "$work/pruned.50"
opt --no-claims --passes tidy "$work/pruned.50" -o "$output"
