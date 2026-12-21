module

import Examples.UniversalColimits
import all Examples.ColimitTransformations
import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.CechDecalage

/-! Witnesses for the monomorphism criteria in `Fun(Δ¹, C)` and for the reduction of the first part
of HTT Proposition 6.2.3.4. The first example works in any quasicategory. The second uses the
terminal quasicategory, which has pullbacks and universal colimits of every shape. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-- The square with two identities over an identity is a pullback: it is the degenerate edge of
`Fun(Δ¹, C)` at the identity arrow. So the identity is a monomorphism by the min-square
criterion. -/
example {C : SSet.{0}} [C.Quasicategory] (x : C _⦋0⦌) : IsMonomorphism (SSet.Edge.id x) := by
  apply isMonomorphism_of_isCartesianEdge_minSquare
  have : SSet.InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have h1 : SSet.yonedaEquiv.symm (SSet.Edge.id x).edge = (SSet.const x : (Δ[1] : SSet.{0}) ⟶ C) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  let g : (Δ[0] : SSet.{0}) ⟶ (ihom (Δ[1] : SSet.{0})).obj C :=
    curry (SSet.const x : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ C)
  have h2 : minSquare (SSet.const x : (Δ[1] : SSet.{0}) ⟶ C) =
      SSet.const (SSet.yonedaEquiv g) := by
    have key {Y X : SSet.{0}} (t : Y ⟶ Δ[0]) (g : Δ[0] ⟶ X) :
        t ≫ g = SSet.const (SSet.yonedaEquiv g) := by
      conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g, SSet.yonedaEquiv_symm_zero,
        SSet.comp_const]
    rw [minSquare, SSet.comp_const,
      ← SSet.comp_const (MonoidalCategoryStruct.whiskerLeft (Δ[1] : SSet.{0})
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))) x,
      curry_natural_left]
    exact key _ g
  rw [h1, h2]
  exact isPCartesianEdge_const _ _

/-- In the terminal quasicategory every diagram `U• → V → X` satisfies the hypotheses of the
reduction: the inner cone is a colimit diagram, and the unique edge of `Fun(Δ¹, Δ⁰)` is Cartesian
with an equivalence as source. So `p₀ : V → X` is a monomorphism. -/
example (Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{0}).op (Δ[0] : SSet.{0}))
      (Δ[0] : SSet.{0}) ⟶ Δ[0]) :
    IsMonomorphism (SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ))) := by
  have : IsIso (arrowEndpoint (Δ[0] : SSet.{0}) 1) :=
    isIso_of_isTerminal isTerminal_ihom_point stdSimplex.isTerminalObj₀ _
  refine CechTruncation.isMonomorphism_apexEdge_of_exists (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ _)
    ⟨isTerminal_ihom_point.from _, isCartesianEdge_of_isIso _ _,
      stdSimplex.isTerminalObj₀.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
  unfold IsEquivalenceEdge
  exact isIso_homMk_point _

/-- In the terminal quasicategory the unique transformation over the outer cone meets the
hypotheses of the split route: it is Cartesian, and its source is a colimit diagram. -/
example (Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{0}).op (Δ[0] : SSet.{0}))
      (Δ[0] : SSet.{0}) ⟶ Δ[0]) :
    IsMonomorphism (SSet.Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ))) := by
  have : IsIso (arrowEndpoint (Δ[0] : SSet.{0}) 1) :=
    isIso_of_isTerminal isTerminal_ihom_point stdSimplex.isTerminalObj₀ _
  exact CechTruncation.isMonomorphism_apexEdge_of_isCartesianTransformation
    (hasUniversalColimitsOfShape_point _) exists_isInfinityColimit_point
    (isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ _)
    (T := isTerminal_ihom_point.from _)
    ((isCartesianTransformation_iff_cartesianEdges _).2 fun _ ↦ isCartesianEdge_of_isIso _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- In the terminal quasicategory the constant augmented simplicial object is a Čech nerve of the
identity, every square is a pullback, and every diagram `U• → V → X` with outer cone that Čech
nerve meets the hypotheses of the assembled statement of HTT Proposition 6.2.3.4. -/
example (Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{0}).op (Δ[0] : SSet.{0}))
      (Δ[0] : SSet.{0}) ⟶ Δ[0]) :
    IsTruncatedObject (-1) (CechTruncation.apex Φ) := by
  have : IsIso (arrowEndpoint (Δ[0] : SSet.{0}) 1) :=
    isIso_of_isTerminal isTerminal_ihom_point stdSimplex.isTerminalObj₀ _
  let x : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  exact (CechTruncation.isTruncation_of_isCechNerveOf_of_forall
    (hasUniversalColimitsOfShape_point _) exists_isInfinityColimit_point
    (isCechNerveOf_const x) (isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun _ ↦ isCartesianEdge_of_isIso _ _).1

end

end HigherToposTheory.Examples
