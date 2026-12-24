# Statement fidelity pilot

Read [the Book ledger](ledger.csv) alongside the [Hub review protocol](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/blob/main/okf/automation/adversarial-review.md). The pilot checks source changes. Lean checks the elaborated terms and the [axiom audit](../tests/AxiomAudit.lean) checks their dependencies. A reviewer still has to compare the mathematical statement with its source.

## Reading the PR report

Run `python3 -I ci/fidelity.py BASE HEAD` at the repository root, with two commit IDs available locally. For a topic branch use its merge base as BASE. CI compares the proposed merge tree against its first parent, using the parent's checker once installed. The report appears in the job summary. The log retains the full list.

* **Ledger errors** fail the job. Check missing declarations on covered rows, counterexample notes, duplicate or missing rows and attempts to mark a refuted passage as covered. A replacement theorem can be recorded in the notes while preserving the status of the printed claim. Resolve disputed readings explicitly with the maintainers.
* **Review prompts** ask for inspection. For a new structure, construct its fields using only the source inputs. For a renamed theorem, find the old callers. For a change to checks, dependencies or test coverage, ask a reviewer independent of the author to verify the original guarantees at the new revision.
* **Escalation**. Record the first extra hypothesis or failing example, the exact SHA and a proposed fix. For a disputed interpretation, ask a second reader to reconstruct the source independently. Apply the same criteria to all contributors. No model or author inference is involved.

The diff scan is line-based. It can count comments and miss multiline declarations or implicit changes. The selected comparisons normalize whitespace, read three definition bodies and seven theorem headers, and flag ambiguity. A changed name triggers a search for exact text in other Book files in both revisions. Comments and namesakes can appear. Implicit uses, same-file consumers and transitive dependencies require separate checks. An unchanged signature can acquire a different meaning through imports, notation, instances or a changed upstream definition.

## First reading of the cofinality criterion

This is an AI-assisted inspection of source code at [bc5b14c](https://github.com/higher-category-formalization/higher-topos-theory/tree/bc5b14c375e2f96467bddb248483541777a63b6f). Independent source review and a new Lean build are outside this reading. The references use the April 2017 edition.

| Boundary | What the Book requires | How to challenge it |
| --- | --- | --- |
| [Cofinality](../HigherToposTheory/Chapter4/Cofinality.lean#L53-L68), HTT 4.1.1.1 | For every right fibration in the indicated universe, restriction on section spaces has a simplicial homotopy inverse. | Check the quantifier over all total spaces in the same universe. The [endpoint examples](../HigherToposTheory/Chapter4/Cofinality.lean#L176-L181) separate the terminal vertex from the initial vertex of the walking arrow. |
| [Undercategory projection](../HigherToposTheory/Chapter2/UndercategoryLeftFibration.lean#L33-L48), HTT 1.2.9.5 and 2.1.2.2 | The diagram is on the left of the join. Restrict the extension to the free right factor. | For a vertex d this gives arrows out of d. Reversing the join exchanges the tests for cofinality and its dual. |
| [Weak contractibility](../HigherToposTheory/Chapter1/WeakContractibility.lean#L22-L35), HTT p. 19 | The map to the point is a geometric weak homotopy equivalence. | Check the [comparison with Kan replacement](../HigherToposTheory/Chapter4/QuillenTheoremA.lean#L60-L71). The input itself need not be Kan. |

All three appear directly in [4.1.3.1](../HigherToposTheory/Chapter4/QuillenTheoremA.lean#L96-L111). The equivalence assumes a quasicategory **target**, with both simplicial sets in the same universe. The pullback is along the undercategory projection. Its proof passes through comparison lemmas for the cofinality predicate, weak contractibility and the projection.

### Callers to retest

* Two direct applications in [5.3.1.22](../HigherToposTheory/Chapter5/DiagonalCofinal.lean#L388-L397) use opposite directions. The converse extracts a vertex from a weakly contractible comma object. The [forward direction](../HigherToposTheory/Chapter5/DiagonalCofinal.lean#L543-L560) constructs extensions of cones. The final equivalence uses those two lemmas indirectly and still requires a regular cardinal and the size bound on the diagrams.
* [The ordinary nerve criterion](../HigherToposTheory/Chapter4/OrdinaryQuillenTheoremA.lean#L299-L309) rewrites by 4.1.3.1 directly. The [printed corollary 4.1.3.3](../HigherToposTheory/Chapter4/OrdinaryQuillenTheoremA.lean#L311-L320) uses it indirectly through the [simplicial version](../HigherToposTheory/Chapter4/QuillenTheoremA.lean#L165-L170) and needs the nerve comparison.

These are selected paths through the proofs. A change prompts reinspection of the affected statements, without invalidating them automatically.

## Testing the reviewer

Run `python3 -B -m unittest tests.test_fidelity -v`. A moved selector or stale edit fixture is reported as a skipped case to refresh. Only count mutations actually exercised. A missing or ambiguous watched declaration prompts review when its file changes. The ledger readers require the eight canonical columns in order. The direct transition rule does not preserve the entire status history. Inspect earlier counterexamples on every exit from refuted, including a move back to planned.

Seven changes are made in memory, including a change to each definition body, loss of one implication and a reversed slice. The tests also exercise formatting, proof-only edits, missing declarations and duplicate selectors. A notification means that text changed. Some edits would fail elaboration. This is a regression test of the detector, **not a measure of reviewer accuracy**.

For a separate blinded exercise, give a reader the edition and one candidate statement per passage. Ask for the relevant hypotheses, conclusion, a discriminating example, and a judgment with confidence before revealing the Book implementation or the key below. Another organizer should randomize assignments, retain unchanged controls, and keep new held-out cases out of the public test set.

| Passage | Contrast to test | Evidence for adjudication |
| --- | --- | --- |
| 2.1.2.11, p. 65 | A homotopy over the base versus one fixing the section throughout | [Fixed-section theorem](../HigherToposTheory/Chapter2/SectionHomotopies.lean#L65-L70) and [counterexample to the weaker hypothesis](../HigherToposTheory/Chapter2/SectionHomotopies.lean#L377-L384) |
| 4.1.3.1, p. 236 | Drop the converse or swap under and over | Test both directions and both endpoints as above. |
| 5.3.2.6, p. 392 | Add the Kan conclusion to weak contractibility of the initial fiber | [Weak contractibility](../HigherToposTheory/Chapter5/FilteredInitialFiber.lean#L190-L195) and [non-Kan example](../HigherToposTheory/Chapter5/FilteredInitialFiber.lean#L236-L241) |

Count a detection only if it identifies the intended discrepancy. Report detected changes / planted changes, false alarms / clean controls, and abstentions separately, with the case set and revision. Keep a record of legitimate equivalent formulations. Only a fresh exercise on unseen examples can measure generalization.
