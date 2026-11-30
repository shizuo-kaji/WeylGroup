#!/usr/bin/env python3
"""Download John Stembridge's Maple packages used by the Maple examples."""

from __future__ import annotations

import argparse
import tarfile
from io import BytesIO
from pathlib import Path
from urllib.request import urlopen


BASE_URL = "https://websites.umich.edu/~jrs/software/"
PACKAGES = {
    "coxeter.txt": ("coxeter2.4v.txt", None),
    "posets.txt": ("posets2.4v.txt", None),
    "traverse.txt": ("coxeter2.4.tar.gz", "coxeter/examples/traverse"),
}


def display_path(path: Path) -> str:
    try:
        return str(path.relative_to(Path.cwd()))
    except ValueError:
        return str(path)


def download(
    url: str, destination: Path, force: bool = False, member: str | None = None
) -> None:
    if destination.exists() and not force:
        print(f"skip {display_path(destination)} (already exists; use --force to overwrite)")
        return

    destination.parent.mkdir(parents=True, exist_ok=True)
    with urlopen(url) as response:
        data = response.read()
    if member is not None:
        with tarfile.open(fileobj=BytesIO(data)) as archive:
            with archive.extractfile(member) as source:
                data = source.read()
    if not data.startswith(b"#"):
        raise ValueError(f"Expected Maple source at {url}")
    destination.write_bytes(data)
    print(f"wrote {display_path(destination)} ({len(data)} bytes)")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Download Stembridge's Maple packages and the traverse worksheet helper."
    )
    parser.add_argument(
        "--data-dir",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "data",
        help="directory where coxeter.txt, posets.txt and traverse.txt are stored",
    )
    parser.add_argument(
        "--force",
        action="store_true",
        help="overwrite existing package files",
    )
    args = parser.parse_args()

    for filename, (path, member) in PACKAGES.items():
        download(BASE_URL + path, args.data_dir / filename, force=args.force, member=member)


if __name__ == "__main__":
    main()
