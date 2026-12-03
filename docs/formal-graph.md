# Project constant references

[project-dependencies.tsv](project-dependencies.tsv) contains the project-to-project rows of the trace from `ROCore.m16_08` and `ROCore.m16_09`. These are the Lean declarations for Theorem 1.1 and Corollary 1.3, respectively. The table contains only the project edges from the original core build. The graph hash in the [verification guide](../verification/README.md) covers the full trace, including edges into libraries. Its four columns are source module, fully qualified source name, target module, and fully qualified target name. Starting at either theorem, follow source → target, deduplicating full names including private names. Count the starting theorem itself.

| Root | Project constants | Modules containing them |
|---|---:|---:|
| `ROCore.m16_08` | 1,370 | 99 |
| `ROCore.m16_09` | 1,438 | 97 |
| Union | 1,458 | 101 |

There are 5,419 direct project edges. The original trace also includes 83,562 boundary edges into Lean, Std and Mathlib, where traversal stopped. These numbers count references in types and values and supporting structural constants. The transitive axiom query is a separate kernel operation. The 104 modules reached by local imports from the terminal module and the 106 modules of the complete Lake library answer different questions. The companion matching-family theorem is in an imported module and has its own axiom query.

Readers can regenerate the dependency trace from compiled objects with the supplied [Lean reader](../verification/TraceDependencies.lean) and compare the project projection to this table. See [the theorem correspondence](theorem-map.md) for the mathematical meaning of the nodes.
