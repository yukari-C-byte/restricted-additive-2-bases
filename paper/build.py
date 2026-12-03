"""Typeset the research manuscript from its TeX and BibTeX sources in a clean directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "paper.pdf")
    parser.add_argument("--log", type=Path, help="optional location for the final TeX log")
    args = parser.parse_args()
    env = dict(os.environ, SOURCE_DATE_EPOCH="1796256000", FORCE_SOURCE_DATE="1", LC_ALL="C", TZ="UTC")
    with tempfile.TemporaryDirectory(prefix="ro-paper-") as staging:
        build = Path(staging)
        for pattern in ("*.tex", "*.bib", "sections/*.tex"):
            for source in ROOT.glob(pattern):
                dest = build / source.relative_to(ROOT)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, dest)
        subprocess.run(["latexmk", "-pdf", "-halt-on-error", "-interaction=nonstopmode", "main.tex"],
                       cwd=build, env=env, check=True)
        log = (build / "main.log").read_text(encoding="utf-8", errors="replace")
        bibliography = (build / "main.blg").read_text(encoding="utf-8", errors="replace")
        if any(x in log for x in ("undefined references", "undefined citations", "multiply defined",
                                   "Missing character:", "Overfull \\hbox", "Overfull \\vbox")):
            raise SystemExit("Unresolved references, missing glyphs, or a typesetting overflow in " + log)
        if "Warning--" in bibliography:
            raise SystemExit(bibliography)
        if args.log:
            args.log.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(build / "main.log", args.log)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(build / "main.pdf", args.output)


if __name__ == "__main__":
    main()
