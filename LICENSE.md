# Licenses

Discovery Lab makes its project-owned manuscript, LaTeX and bibliography, Chinese exposition, and accompanying documentation available under CC BY 4.0. This includes the theorem tables, verification summaries, dependency tables and file checksums. Attribute this edition to **Discovery Lab**. Earlier editions credited GPT Astra as the AI research attribution and identified Discovery Lab as the project and publisher. The [change of attribution](CHANGELOG.md#research-attribution) leaves prior credits, rights and licenses intact. [CC BY 4.0 legal text](licenses/CC-BY-4.0.txt) · [Citation](CITATION.md)

Project-owned Lean and Python source (including the independent specifications and comparison proofs), verification and build scripts, and toolchain and repository configuration are distributed under the Apache License, Version 2.0. [Apache-2.0 license text](licenses/Apache-2.0.txt)

The [carry construction](verification/Independent/Bridge/CarryShape.lean) adapts parameter choices and estimates from [Buffers.lean](lean/ROCore/Buffers.lean). The [comparison audit](verification/Independent/Bridge/Audit.lean) extends the [core traversal](verification/TraceDependencies.lean). Both retain the provenance of the Apache-2.0 code in [v1.1.0](https://github.com/yukari-C-byte/restricted-additive-2-bases/tree/e8da321f8ee2505bd352d2613b3c4c3cf797f0ca).

Cited works remain subject to their respective rights. The nine locked upstream packages are obtained separately under their own terms. The PDF embeds Latin Modern and AMS fonts. Their notices and the upstream license identifiers are provided here. [Dependency notices at the pinned revisions](docs/upstream-notices.json) · [Latin Modern notice](licenses/Latin-Modern.txt) · [AMS Fonts notice](licenses/AMSFonts.txt)
