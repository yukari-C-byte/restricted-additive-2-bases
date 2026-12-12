# Five statements specified from the paper

[Paper](../../paper/paper.pdf) · [All 15 results](../theorem-status.md) · [Joint proofs](Bridge/Results.lean) · [Audit transcript](Bridge.Audit.log) · [Build record](receipt.json)

[`Comparison.allFive`](Bridge/Results.lean) has exactly the type [`RO0001.PhaseOne`](SPEC.lean). It proves the five statements below. The specifications were written from the paper independently of the earlier Lean sources. **The proofs use those sources.** They establish that the earlier mathematics, with the conversions and additional arguments supplied here, suffices for the five specifications. The correspondence between prose and formal definitions is still a matter for mathematical review.

## What the comparison proves

Names in the second column are in `RO0001`. Names in the third column are in `Comparison`.

| Paper | Frozen proposition | Proof and relation to the original formalization |
|---|---|---|
| Theorem 3.1 | [`Theorem31`](RO0001/Phase.lean) | [`phase31`](Bridge/Phase.lean) uses one law and one graph for both bounds at every target. [`iff31`](Bridge/PhaseConverse.lean) proves equivalence with `Historical31`. |
| Theorem 4.1 | [`Theorem41`](RO0001/Matching.lean) | [`matching41`](Bridge/Registration.lean) uses the original matching theorem. [`matching_equiv`](Bridge/Results.lean) proves equivalence with [`Historical41`](Bridge/MatchingConverse.lean). |
| Lemma 4.2 | [`Lemma42`](RO0001/Planes.lean) | [`registration_exact`](Bridge/Registration.lean) preserves the groups and makes each registered edge eligible. [`planes42`](Bridge/Planes.lean) extends all private axes to a single basis in one witness of `private_slots`. |
| Lemma 5.2 | [`Lemma52`](RO0001/Digits.lean) | [`digits52`](Bridge/Digits.lean) uses the original sets, exact counts, the same short interval, modular coverage for distinct long types and integer coverage for mixed pairs. |
| Lemma 5.3 | [`Lemma53`](RO0001/Digits.lean) | [`carry53`](Bridge/Carry.lean) obtains one exceptional set before the digit and the type pair are given. The output carry is fixed before either input is chosen. |

The two equivalences concern quantified existence statements. In Theorem 3.1 the reverse proof requests a smaller positive error, approximates the real weights by normalized rational weights and keeps the graph and all independent sets. Individual weights and their supports may change. In Theorem 4.1 the endpoint embeddings enforce disjointness within each matching. `EdgeUnique` forbids repetition in either orientation across matchings. The square identity is equivalent to the real square-root price. The reverse conversion uses the complete graph on the supplied vertices. Neither equivalence identifies arbitrary witnesses.

For the three lemmas we have forward proofs. We have no reverse conversion to all the earlier interfaces. For instance, an abstract slot table can make two pairs with a common endpoint eligible. Such pairs cannot both be registered as disjoint candidates in one block.

### Four further properties

[`Comparison.extraTargets`](Bridge/Results.lean) proves a conjunction of four propositions recorded with the specifications.

1. [`exact42`](Bridge/Exact.lean) recovers the dimensions, the assigned line as an intersection and its annihilator as the entire sum of the two labels. [The dimension argument](Bridge/Geometry.lean) uses the exact prices. `exact_iff_42` relates **two frozen statements**. On the empty vertex set the proof can choose a new space via one auxiliary isolated vertex.
2. [`filled42`](Bridge/Planes.lean) gives [`Lemma42Filled`](RO0001/Links.lean) under `Blocks.filled`. Registering one edge per slot also yields `matching41ViaPlanes`. Both routes to Theorem 4.1 share the underlying private-plane construction.
3. [`digits52Construction`](Bridge/Digits.lean) fixes $D=(k+1)!$ and the short interval $[0,p+D)$ in the integers. Its proof supplies the threshold and the particular long sets described below.
4. [`carryShape53`](Bridge/CarryShape.lean) returns to the scheduled construction. The same period $P$ is a square and satisfies $P\equiv1\pmod M$ for $M>0$. Zero belongs to the bad set. Each mixed sum covers the entire integer window, including the bad digits. The [forward proof](Bridge/Carry.lean) uses $k+1$ long types and restricts to $k$, allowing $k=0$.

### Why occupancy matters

Fix a block. Its two private coordinates determine a functional on its plane. One can select a line in the kernel before specifying the remaining coordinates. Every candidate on that line works for every completion. For a single block, occupancy of each of its slots suffices by the selector clause of `Planes.serves`. Apply the occupancy hypothesis to the selected slot. `Lemma42Filled` assumes this for every block. If the vertical slot is empty, the functional $(u,v)\mapsto u$ kills only the vertical line, even if every other slot contains an edge. This is a mathematical counterexample to unconditional occupied selection. The Lean results address the per-candidate guarantee and the filled case.

In the [recovery argument](../../paper/sections/recovery.tex) the quotas exhaust all $q^2+1$ slots. In a retained outer block each slot gets one edge per address, with the same colour pair throughout the slot. The first address keeps its edges even though it cannot serve as the later address. Thus a usable $s$ provides both $s$ and $s-M$ for the choice $s-Mc$. A retained mixed address has a full matching and uses $c=0$. The original [registration](../../lean/ROCore/RegisteredCoordinates.lean) and [edge supply](../../lean/ROCore/RegisteredStock.lean) make this distinction explicit. [`realize_block`](../../lean/ROCore/Deployment.lean) takes selection and supply as separate arguments.

### Counting the long sets

For arbitrary integers $p,D,a$ with $1<p$ and $D\le p$, [`long_exact`](Bridge/Digits.lean) proves that the cardinality of [`ROCore.Cyclic.long p D a`](../../lean/ROCore/Cyclic.lean) is `p.toNat + D.toNat`. In the paper $D>0$, giving $p+D$. Reduction modulo $p$ recovers the low digit, proving injectivity on each branch. A collision between branches would make the high digits congruent despite a difference of one. At $p=D=1$ the two branches coincide, outside the hypotheses.

For $p\ge D+2$ and $p\equiv1\pmod D$, write $p=1+Dh$ with $h>1$. The coefficient $-ih$ is $iD^{-1}$ modulo $p$ for $1\le i\le k$. No primality assumption on $p$ is needed. The original upper bound `long_card_le` is sufficient for the price estimate in recovery. The new count proves equality for the original sets without padding them.

## Reproduction

Use Git, Python 3.9 or later and Lean 4.19.0 on PATH. When using elan, set the environment variable `ELAN_TOOLCHAIN` to `leanprover/lean4:v4.19.0` for all three commands so both working directories use the pinned compiler. From the repository root in a disposable checkout, run

```sh
python -B verification/verify_independent.py sources
python -B verification/verify_independent.py prepare
python -B verification/verify_independent.py rebuild ../comparison-run
```

The first step checks the core inventory, both sets of source hashes and the import graph offline. The network preparation step uses the [existing lock](../../lean/lake-manifest.json) and fetches the cache for [47 direct Mathlib imports](mathlib-imports.txt). The original core cache command alone need not cover these imports. With a prepared cache one can skip preparation and pass `--packages PATH` to `rebuild`, pointing to the directory containing all nine pinned Git checkouts. Use `--lean PATH` with an absolute path to the actual Lean 4.19.0 executable to select it directly. Choose an output directory that does not exist. The default is serial. The recorded run used `--jobs 3` and two Lean threads per process.

The [verifier](../verify_independent.py) checks the compiler commit, package revisions and tracked files. Its project search path contains only the fresh output directory and locked package libraries. It builds 29 original modules and the 20 files listed below. Warnings are fatal in the latter. The [specification audit](Audit.lean) prints 30 axiom reports. The [joint audit](Bridge/Audit.lean) also imports the converse for Theorem 3.1, checks the two joint types, prints 15 axiom reports and tests 25 required and eight excluded dependencies. In particular, `digits52` reaches `long_exact` and excludes `long_card_le`. The two reverse proofs exclude the corresponding historical existence theorems.

Compare `receipt.json`, `logs/Audit.log` and `logs/Bridge.Audit.log` with the [receipt](receipt.json), [specification transcript](Audit.log) and [joint transcript](Bridge.Audit.log). The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Some specification checks use a subset. Reachability follows project constants in types, values and recursor rules up to the external library boundary. These tests describe actual proof terms. They do not establish logical necessity. The recorded run emitted 14 linter warnings in seven unchanged core modules and none in the added files. The compiler and external library binaries are trusted. For the separate historical builds see [core](../README.md) and [postage](../POSTAGE.md).

## Provenance

The specifications were frozen on 12 December 2026 from the 19-page [v1.1.0 manuscript](https://github.com/yukari-C-byte/restricted-additive-2-bases/tree/e8da321f8ee2505bd352d2613b3c4c3cf797f0ca) before access to the original Lean sources. A text search in the paper exposed two lines mentioning previous formal work on Theorems 3.1 and 4.1. The first stage had no access to the earlier Lean definitions, statements or proofs. Its comments about open specifications describe that stage. The second stage used the released sources to build the comparisons.

| Record | Included material | SHA-256 of the original archive |
|---|---|---|
| Specification freeze 1.0.0 | [Eight unchanged Lean files](phase1.sha256), including the audit | `14988746632b1a813b09181f9118522d56feef26f88b085dd5c66974bab5c8d5` |
| Comparison 2.0.0 | [Twelve unchanged Lean files](phase2.sha256), including the joint audit | `84a4177b63b74125236a7ffaa285b36fc12e28c4f9bc0cf6842eaab39d1054cb` |

The first archive and its original manifest were also preserved inside the second archive. The two source lists reproduce the Lean entries of the original manifests. [Version metadata](../../VERSION.json) identifies the original paper and freeze manifest. The archives contain internal records and are unnecessary for reproduction. The hashes establish byte identity against those records. The chronology and access limits are process disclosures without independent timestamp certification.
