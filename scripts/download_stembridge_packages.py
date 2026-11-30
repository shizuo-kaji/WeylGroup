#!/usr/bin/env python3
"""Download John Stembridge's Maple packages used by the Maple examples."""

from __future__ import annotations

import argparse
from pathlib import Path
from urllib.request import urlopen


PACKAGES = {
    "coxeter.txt": "https://websites.umich.edu/~jrs/software/coxeter2.4v.txt",
    "posets.txt": "https://websites.umich.edu/~jrs/software/posets2.4v.txt",
}


def display_path(path: Path) -> str:
    try:
        return str(path.relative_to(Path.cwd()))
    except ValueError:
        return str(path)


def download(url: str, destination: Path, force: bool = False) -> None:
    if destination.exists() and not force:
        print(f"skip {display_path(destination)} (already exists; use --force to overwrite)")
        return

    destination.parent.mkdir(parents=True, exist_ok=True)
    with urlopen(url) as response:
        data = response.read()
    destination.write_bytes(data)
    print(f"wrote {display_path(destination)} ({len(data)} bytes)")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Download Stembridge's coxeter/weyl and posets Maple packages."
    )
    parser.add_argument(
        "--data-dir",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "data",
        help="directory where coxeter.txt and posets.txt are stored",
    )
    parser.add_argument(
        "--force",
        action="store_true",
        help="overwrite existing package files",
    )
    args = parser.parse_args()

    for filename, url in PACKAGES.items():
        download(url, args.data_dir / filename, force=args.force)


if __name__ == "__main__":
    main()
