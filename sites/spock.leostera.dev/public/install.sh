#!/bin/sh
# Installs spock from a GitHub release, checking its SHA-256 against SHA256SUMS.txt.
#
#   install.sh [VERSION] [DIR]
#
# VERSION is a bare version (`0.10.0`), a release tag (`v0.10.0`), or `latest`
# (the default). DIR is where `spock` goes (default `~/.local/bin`).
# `SPOCK_VERSION`, `SPOCK_INSTALL_DIR` and `SPOCK_REPO`
# say the same. With `gh` and a token (`GH_TOKEN`), the release is downloaded through
# GitHub's API; else from its public URL.

set -eu

repo="${SPOCK_REPO:-leostera/spock}"
version="${1:-${SPOCK_VERSION:-latest}}"
dir="${2:-${SPOCK_INSTALL_DIR:-$HOME/.local/bin}}"

case "$version" in
  [0-9]*) version="v$version" ;;
esac

fail() {
  echo "install.sh: $*" >&2
  exit 1
}

os="$(uname -s)"
arch="$(uname -m)"
case "$os/$arch" in
  Linux/x86_64) target=x86_64-unknown-linux-musl ;;
  Linux/aarch64 | Linux/arm64) target=aarch64-unknown-linux-musl ;;
  Darwin/arm64) target=aarch64-apple-darwin ;;
  Darwin/x86_64) target=x86_64-apple-darwin ;;
  *) fail "spock has no prebuilt archive for $os on $arch: build it with \`cargo install spock-cli\`" ;;
esac

archive="spock-$target.tar.gz"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT INT TERM

if [ -z "${SPOCK_DOWNLOAD_URL:-}" ] && command -v gh >/dev/null 2>&1 && [ -n "${GH_TOKEN:-${GITHUB_TOKEN:-}}" ]; then
  tag=""
  [ "$version" = latest ] || tag="$version"
  # shellcheck disable=SC2086 # an empty tag is no argument
  gh release download $tag --repo "$repo" --dir "$work" \
    --pattern "$archive" --pattern "SHA256SUMS.txt" ||
    fail "no $archive in release ${tag:-latest} of $repo"
else
  base="${SPOCK_DOWNLOAD_URL:-https://github.com/$repo/releases}"
  if [ "$version" = latest ]; then
    url="$base/latest/download"
  else
    url="$base/download/$version"
  fi
  for file in "$archive" "SHA256SUMS.txt"; do
    curl --fail --silent --show-error --location --retry 3 \
      --output "$work/$file" "$url/$file" ||
      fail "couldn't download $url/$file"
  done
fi

expected="$(awk -v f="$archive" '$2 == f || $2 == "*" f { print $1; exit }' "$work/SHA256SUMS.txt")"
[ -n "$expected" ] || fail "SHA256SUMS.txt does not list $archive"
if command -v sha256sum >/dev/null 2>&1; then
  actual="$(sha256sum "$work/$archive" | awk '{ print $1 }')"
else
  actual="$(shasum -a 256 "$work/$archive" | awk '{ print $1 }')"
fi
[ "$expected" = "$actual" ] || fail "$archive's SHA-256 is $actual, but its release says $expected"

tar -xzf "$work/$archive" -C "$work"
mkdir -p "$dir"
install -m 0755 "$work/spock" "$dir/spock"
echo "Installed $("$dir/spock" --version) to $dir/spock"

on_path() {
  [ "${PATH+x}" = x ] || return 1
  installed="$(CDPATH= cd -P -- "$dir" && pwd -P)" || return 1
  remaining="$PATH"
  while :; do
    entry="${remaining%%:*}"
    # An empty PATH entry denotes the working directory.
    if resolved="$(CDPATH= cd -P -- "${entry:-.}" 2>/dev/null && pwd -P)" &&
      [ "$resolved" = "$installed" ]; then
      return 0
    fi
    case "$remaining" in
      *:*) remaining="${remaining#*:}" ;;
      *) return 1 ;;
    esac
  done
}

if ! on_path; then
  printf 'Add %s to your PATH to run spock by name.\n' "$dir"
fi
