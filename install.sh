#!/bin/sh
# Installs the bfdev binary from its GitHub releases.
#
#   curl -fsSL https://raw.githubusercontent.com/uhyo/bfdev/master/install.sh | sh
#
# Environment:
#   BFDEV_VERSION      a version such as 0.1.0 (default: the latest release)
#   BFDEV_INSTALL_DIR  where to put the binary (default: $HOME/.local/bin)
#   BFDEV_BASE_URL     where the release files are (default: the GitHub release)
set -eu

repo=uhyo/bfdev
install_dir=${BFDEV_INSTALL_DIR:-$HOME/.local/bin}

fail() {
  echo "bfdev install: $*" >&2
  exit 1
}

case "$(uname -s)" in
  Linux) os=unknown-linux-musl ;;
  Darwin) os=apple-darwin ;;
  *) fail "no prebuilt binary for $(uname -s); on Windows, download the zip from https://github.com/$repo/releases, or run: cargo install bfdev" ;;
esac
case "$(uname -m)" in
  x86_64 | amd64) arch=x86_64 ;;
  aarch64 | arm64) arch=aarch64 ;;
  *) fail "no prebuilt binary for $(uname -m); run: cargo install bfdev" ;;
esac
target=$arch-$os

if [ -n "${BFDEV_VERSION:-}" ]; then
  base=${BFDEV_BASE_URL:-https://github.com/$repo/releases/download/v${BFDEV_VERSION#v}}
else
  base=${BFDEV_BASE_URL:-https://github.com/$repo/releases/latest/download}
fi
archive=bfdev-$target.tar.gz

if command -v curl > /dev/null; then
  fetch() { curl -fsSL -o "$2" "$1"; }
elif command -v wget > /dev/null; then
  fetch() { wget -q -O "$2" "$1"; }
else
  fail "needs curl or wget"
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "Downloading $base/$archive"
fetch "$base/$archive" "$tmp/$archive" || fail "download failed: $base/$archive"
fetch "$base/$archive.sha256" "$tmp/$archive.sha256" || fail "download failed: $base/$archive.sha256"

expected=$(cut -d ' ' -f 1 < "$tmp/$archive.sha256")
if command -v sha256sum > /dev/null; then
  actual=$(sha256sum "$tmp/$archive" | cut -d ' ' -f 1)
elif command -v shasum > /dev/null; then
  actual=$(shasum -a 256 "$tmp/$archive" | cut -d ' ' -f 1)
else
  fail "needs sha256sum or shasum to check the download"
fi
[ "$expected" = "$actual" ] || fail "checksum mismatch for $archive"

tar xzf "$tmp/$archive" -C "$tmp"
mkdir -p "$install_dir"
cp "$tmp/bfdev-$target/bfdev" "$install_dir/bfdev"
chmod +x "$install_dir/bfdev"

echo "Installed $("$install_dir/bfdev" --version) to $install_dir/bfdev"
case ":$PATH:" in
  *":$install_dir:"*) ;;
  *) echo "Add $install_dir to your PATH to run it as \`bfdev\`." ;;
esac
echo "Next: bfdev guide"
