# SPDX-License-Identifier: Apache-2.0
"""Build the paper twice in a new directory, keeping both transcripts."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path, help="a new directory for this build")
    args = cli.parse_args()
    source = Path(__file__).resolve().parents[1] / "paper" / "manuscript.tex"
    exe = shutil.which("pdflatex")
    if exe is None:
        cli.error("pdfLaTeX is required on PATH")
    out = args.directory.resolve()
    if out.exists():
        cli.error("choose an unused directory to keep existing files intact")
    out.mkdir(parents=True)
    shutil.copyfile(source, out / source.name)
    env = os.environ.copy()
    env.update(SOURCE_DATE_EPOCH="1798502400", FORCE_SOURCE_DATE="1", TZ="UTC")
    cmd = [exe, "-no-shell-escape", "-halt-on-error", "-file-line-error",
           "-interaction=nonstopmode", "-recorder", source.name]
    for run in (1, 2):
        filename = out / f"pass-{run}.txt"
        with filename.open("wb") as transcript:
            status = subprocess.run(cmd, cwd=out, env=env, stdout=transcript,
                                    stderr=subprocess.STDOUT, check=False)
        if status.returncode:
            raise SystemExit(f"pdfLaTeX pass {run} failed. Inspect {filename}")
    log = (out / "manuscript.log").read_text(encoding="utf-8", errors="replace")
    issues = [s for s in log.splitlines() if re.search(
        r"undefined (?:references|citations)|[Rr]erun to get|"
        r"multiply defined|Overfull \\[hv]box|Missing character|^!", s)]
    if issues:
        raise SystemExit("Inspect the final log.\n" + "\n".join(issues))
    m = re.search(r"Output written on manuscript.pdf \((\d+) pages?", log)
    if not m:
        raise SystemExit("Page count not found. Inspect manuscript.log")
    pdf = out / "manuscript.pdf"
    print("PDF pages", m[1])
    print("SHA-256", sha256(pdf.read_bytes()).hexdigest())
    print("PASS")


if __name__ == "__main__":
    main()
