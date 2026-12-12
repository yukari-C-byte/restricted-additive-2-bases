# Build and verify

## Manuscript

From this directory run `python -B paper/build.py` with TeX Live, pdfLaTeX, Latin Modern, AMS fonts, BibTeX and latexmk on PATH. The command uses an empty temporary directory and writes `paper/paper.pdf`. It rejects undefined references, missing characters, overfull boxes and bibliography warnings. The source edition fixes the PDF metadata date for reproducibility. The tested distribution is TeX Live 2024. To use the conventional entry point directly, change into `paper` in a fresh copy and run `latexmk -pdf -halt-on-error main.tex`.

## Lean

Use Lean `4.19.0`, Lake `5.0.0-6caaee8`, and the Git revisions in [the package lock](lean/lake-manifest.json). The [step-by-step verification instructions](verification/README.md) give the source check, pinned dependency preparation, metered compilation and exact terminal queries. The stand-alone package root for Lake is `lean`; its four project roots preserve the original module names. A normal Lake build and a full serial verification read the same project sources. Use the serial verifier for the resource-bounded job and to save the receipt and actual constant trace.

A claim about clean project compilation assumes an empty project object directory. The dependency cache and compiler are trusted inputs. Record the nine Git HEADs, clean checkout states, compiler commit, input source list, exact statements and transitive axioms when comparing runs. See [dependency notices](docs/upstream-notices.json). Keep raw logs, which may include absolute paths, local to the machine performing the check.

## Five independently specified statements

The [comparison guide](verification/Independent/README.md) gives a shorter build for Theorems 3.1 and 4.1 and Lemmas 4.2, 5.2 and 5.3. Run `python -B verification/verify_independent.py sources` to check the inputs offline. The `prepare` and `rebuild` steps in that guide use the existing lock and a separate object directory. They do not require a full build of the core or the postage extension. A normal `lake build ROCore` does not run these extra checks.

## Reading the result

The additional postage-stamp statement has its own Lake package in `verification/PiEight`, with a relative path dependency on the frozen core. Follow the [extension guide](verification/POSTAGE.md) to rebuild all nine modules against checked core objects and query the numerical terminal. Both receipt families use the same locked compiler and external Git revisions. The supplementary theorem and its source hashes belong to this edition.

Read [the verification status by theorem number](verification/theorem-status.md), the [declaration index](docs/theorem-map.md) and the [proof routes](docs/proof-routes.md) alongside the English text. The proof of the effective grid approximation is a paper proof. Successful checks of the core terminals apply to their displayed types. [The project graph](docs/formal-graph.md) explains how to distinguish reachable declarations from imported modules.
