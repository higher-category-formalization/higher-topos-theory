# Higher Topos Theory in Lean

This project will formalize the mathematical results in Chapters 1–7 and the
supporting Appendix A of Jacob Lurie's *Higher Topos Theory*, in source order.
The canonical source is the [April 9, 2017 PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf)
identified as the latest edition on the [author's IAS homepage](https://www.math.ias.edu/~lurie/).

The [source ledger](docs/ledger.csv) lists 1,730 numbered items in order, with
the subsection, PDF page, and printed page. PDF pages are one-based. The
initial entries are all marked `planned`. As the work progresses, `reused`
and `proved` record full items checked in Lean against the book. `blocked`
records a specific unresolved prerequisite. Record the Lean declaration and
any difference in assumptions, and add unnumbered mathematical results when
reviewing their subsections. The repository uses original notes and Lean
code with references by number and page. Keep copies of the book, its prose,
and screenshots out of the repository.

## Build

The project fixes Lean 4.36.0 and Mathlib's
[`v4.36.0` revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
(Apache-2.0) in the Lake configuration and manifest. This pair supplies the
simplicial-set import in the root module and can reuse the existing cloud
cache. With the fixed toolchain available, run:

```sh
lake --wfail build
```

On a fresh checkout, `lake exe cache get` can populate Mathlib's compiled cache
before building. To reproduce the source ledger check, use Python 3 and
Poppler's `pdftotext`. The check validates the source checksum and reads its PDF
from standard input.

```sh
set -o pipefail
curl -fsSL https://www.math.ias.edu/~lurie/papers/HTT.pdf | python3 tools/check_source_index.py -
```
