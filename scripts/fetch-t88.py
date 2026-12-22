"""Fetch T.88 (08/2018), or import a supplied official ZIP or PDF."""
import argparse
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

# Independent checksums from microsoft/jbig2_rs, validation/source-provenance.json.
ZIP = "e2a3c458c4d28d5a835c0815fd9b23e197dbc1b83fe81d8e8d8b2ac413d8f22f"
PDF = "dff16153d2b959d78e0018bfc0a054bd4ba136b0a156021b03e4743bfa6af2d6"
URL = ("https://www.itu.int/rec/dologin_pub.asp?"
       "id=T-REC-T.88-201808-I%21%21SOFT-ZST-E&lang=e&type=items")
DEST = Path(__file__).resolve().parents[1] / "docs" / "ITU-T_T_88__08_2018.pdf"


def install(data: bytes) -> None:
    if sha256(data).hexdigest() == ZIP:
        with ZipFile(BytesIO(data)) as archive:
            documents = (archive.read(n) for n in archive.namelist() if n.lower().endswith(".pdf"))
            data = next((doc for doc in documents if sha256(doc).hexdigest() == PDF), b"")
    if sha256(data).hexdigest() != PDF:
        raise SystemExit("Unrecognized T.88 package or PDF. No file written.")
    if DEST.exists() and DEST.read_bytes() != data:
        raise SystemExit(f"Existing file differs: {DEST}")
    if not DEST.exists():
        with DEST.open("xb") as output:
            output.write(data)
    print(f"{DEST} ({len(data)} bytes, SHA-256 {PDF})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", type=Path, help="local ITU ZIP or PDF")
    source = parser.parse_args().source
    try:
        if source or DEST.exists():
            install((source or DEST).read_bytes())
        else:
            with urlopen(URL, timeout=60) as response:
                install(response.read())
    except OSError as error:
        raise SystemExit(f"T.88 acquisition failed: {error}") from error
