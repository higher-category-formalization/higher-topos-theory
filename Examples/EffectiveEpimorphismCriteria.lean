module

import all Examples.UniversalColimits
import all Examples.ColimitTransformations
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria

/-! Witnesses for HTT Corollary 6.2.3.5 and Lemma 6.2.3.13.

- In any quasicategory, the identity of `x` is a final object of `C_{/x}`: it is
  `(-1)`-truncated and the identity maps to it.
- The terminal quasicategory `Δ[0]` has pullbacks, universal colimits and colimits of every shape
  (private helpers of `Examples/ColimitTransformations` and `Examples/UniversalColimits`, reached
  through `import all`). There Corollary 6.2.3.5 applies to the identity, with the identity
  itself as its `(-1)`-truncation, and Lemma 6.2.3.13 applies to every colimit diagram of every
  shape `K`, with the identity of the cone point as the map through which the legs factor. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-- The identity of `x` is `(-1)`-truncated in `C_{/x}`. -/
private theorem isTruncatedObject_overcategoryVertex_id {C : SSet.{0}} [C.Quasicategory]
    (x : C _⦋0⦌) : IsTruncatedObject (-1) (overcategoryVertex (SSet.Edge.id x)) :=
  (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) (SSet.Edge.id x)).1
    (isMonomorphism_of_isIso _ (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance))

/-- In any quasicategory, the identity of `x` is final in `C_{/x}`. -/
example {C : SSet.{0}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsFinal _ (overcategoryVertex (SSet.Edge.id x)) :=
  (isFinal_iff_nonempty_edge_overcategoryVertex_id (isTruncatedObject_overcategoryVertex_id x)).2
    ⟨SSet.Edge.id _⟩

/-- The vertex of the terminal quasicategory. -/
private abbrev pt : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- Corollary 6.2.3.5 in `Δ[0]`, for the identity and its own `(-1)`-truncation. -/
example : IsFinal _ (overcategoryVertex (SSet.Edge.id pt)) ↔
    IsEffectiveEpimorphism (SSet.Edge.id pt) :=
  isFinal_iff_isEffectiveEpimorphism (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (isTruncatedObject_overcategoryVertex_id pt) fun _ ↦ Iff.rfl

/-- Lemma 6.2.3.13 in `Δ[0]`: for a colimit diagram of any shape, the identity of the cone point
is an effective epimorphism through which every leg factors. -/
example {K : SSet.{0}} (p : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ Δ[0]) :
    IsEffectiveEpimorphism (SSet.Edge.id (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ p))) :=
  isEffectiveEpimorphism_of_forall_joinConeLeg_factors (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (hasUniversalColimitsOfShape_point K)
    exists_isInfinityColimit_point (isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ p)
    (fun x ↦ ⟨SSet.HomotopyCategory.homMk (joinConeLeg p x),
      by rw [SSet.HomotopyCategory.homMk_id, Category.comp_id]⟩)

end

end HigherToposTheory.Examples
