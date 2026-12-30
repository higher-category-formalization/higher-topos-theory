module

public import HigherToposTheory.Chapter6.ColimitCompletion.Restriction
public import HigherToposTheory.Chapter6.ColimitCompletion.AmbientLift
public import HigherToposTheory.Chapter6.ColimitCompletion.LocalizationLift
public import HigherToposTheory.Chapter6.ColimitCompletion.LiftComposition
public import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
public import HigherToposTheory.Chapter6.ColimitCompletion.IndEquivalence
public import HigherToposTheory.Chapter6.ColimitCompletion.GeneratorColimits
public import HigherToposTheory.Chapter6.ColimitCompletion.AmbientInd
public import HigherToposTheory.Chapter6.ColimitCompletion.FullyFaithful

/-!
# Freely adjoining relations among `κ`-small colimits

This module collects the formalization of
[HTT Lemma 6.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=628)
(April 9, 2017, printed p. 610), following the printed proof.

* `ColimitCompletion.smallColimitCompletionStatement`: HTT Lemma 6.3.4.2, in the form
  `SmallColimitCompletionStatement` used by the Book.
* `ColimitCompletion.colimitCompletion_completionFunctor`: clauses (1)–(3) for the constructed
  functor `F : C → D`.
* `ColimitCompletion.isFullyFaithful_colimitRestriction`: full faithfulness in clause (3).
  For targets with small colimits it is `isFullyFaithful_colimitRestriction_of_admitsSmallColimits`,
  which uses `ColimitCompletion.exists_isCategoricalEquivalence_ind` (`Ind_κ(D) ≃ X`, via HTT
  Proposition 5.3.5.11) and `ColimitCompletion.preservesSmallColimits_of_generators` (the form of
  HTT Proposition 5.5.1.9 used in the printed proof), together with
  `ColimitCompletion.AmbientInd.categoricalEquivalences_continuousRestriction` (HTT Proposition
  5.3.5.10 for a target with small colimits in a larger simplicial universe).
* `ColimitCompletion.exists_smallColimitCompletion_isKappaClosed_isColimitDiagram`: clauses (1)
  and (2), with the codomain `D` in clause (2) as corrected in Hub #3333.
* `ColimitCompletion.completionFunctor_spec`: clauses (1), (2) and the proved inclusion of (3)
  for the same constructed functor `F : C → D`.
* `ColimitCompletion.isColimitDiagram_of_mem_essImage_colimitRestriction`: the functors in the
  essential image of `θ : Fun⁰(D, E) → Fun(C, E)` carry the given diagrams to colimit diagrams.
* `ColimitCompletion.mem_essImage_colimitRestriction_completionFunctor_iff`: the essential image
  of `θ : Fun⁰(D, E) → Fun(C, E)` consists exactly of the functors carrying the given diagrams to
  colimit diagrams, for every `E` with `κ`-small colimits.
* `ColimitCompletion.smallColimitCompletionStatement_of_isFullyFaithful`:
  `SmallColimitCompletionStatement` from the full faithfulness of `θ`
  (`smallColimitCompletionStatement_of_remainingRestrictionClause` is an earlier form).
* `ColimitCompletion.isColimitDiagram_liftCone_undercategoryVertex_iff`: comparison of colimit
  cones along an edge of an undercategory, after lifting to a larger universe.
* `ColimitCompletion.exists_areHomotopic_lift_localization_comp`: a functor `H` out of the lifted
  presheaves preserving small colimits and carrying the lifts of the `j ∘ f̄_a` to colimit
  diagrams factors through the lifted localization `L : P(C) → X` (the use of HTT 5.5.4.20 in
  the proof of (3)).
* `ColimitCompletion.exists_areHomotopic_yoneda_localization_comp`: every functor `g` out of the
  lift of `C` carrying the lifted `f̄_a` to colimit diagrams is homotopic to `L ∘ j` followed by a
  functor out of the lifted `X` (with 5.1.5.6).
* `ColimitCompletion.exists_preservesKappaSmallColimits_areHomotopic`: such a functor `f : C → E`
  extends along `F : C → D` to a functor `D → E` preserving `κ`-small colimits (with 5.3.5.7).
* `ColimitCompletion.liftCone_liftCone`: lifting cones to a larger universe in two steps agrees
  with lifting them in one step.
-/
