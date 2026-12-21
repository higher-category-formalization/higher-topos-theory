module

import all Examples.UniversalColimits
import HigherToposTheory.Chapter6.ColimitTransformations

/-! The hypotheses of the colimit-transformation lemmas are met in the terminal quasicategory,
which has pullbacks and in which every diagram is a colimit diagram. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-- Every edge of `Δ[0]` represents an isomorphism of its homotopy category. -/
private theorem isIso_homMk_point {x y : (Δ[0] : SSet.{0}) _⦋0⦌} (e : SSet.Edge x y) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  have hxy : x = y := stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
  subst hxy
  have he : e = SSet.Edge.id x :=
    SSet.Edge.ext (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  rw [he, SSet.HomotopyCategory.homMk_id]
  infer_instance

/-- A cone in the terminal quasicategory pulls back along any arrow into its cone point. -/
example {K : SSet.{0}} (d : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ Δ[0])
    (f : (Δ[0] : SSet.{0}) ⟶ (ihom (Δ[1] : SSet.{0})).obj Δ[0]) :
    ∃ β : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ (ihom (Δ[1] : SSet.{0})).obj Δ[0],
      IsCartesianTransformation β ∧ β ≫ arrowEndpoint Δ[0] 1 = d ∧
        simplicialJoinInr K Δ[0] ≫ β = f :=
  exists_isCartesianTransformation_of_apex isCartesianFibration_arrowEndpoint_point d f
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Every transformation of diagrams in the terminal quasicategory meets the hypotheses of
`isIso_apex_of_isColimitDiagram`. -/
example {K : SSet.{0}}
    (α : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ (ihom (Δ[1] : SSet.{0})).obj Δ[0]) :
    IsIso (SSet.HomotopyCategory.homMk
      (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ α)))) :=
  isIso_apex_of_isColimitDiagram α
    (isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ _)
    (isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ _)
    fun _ ↦ isIso_homMk_point _

/-- `Δ[0]` has universal colimits of every shape (as in `Examples/UniversalColimits`). -/
private theorem hasUniversalColimitsOfShape_point (K : SSet.{0}) :
    HasUniversalColimitsOfShape K (Δ[0] : SSet.{0}) := by
  refine ⟨isCartesianFibration_arrowEndpoint_point, fun f g _ q _ ↦ ?_⟩
  have hFib : IsTerminal (fixedTargetArrowFiber (edgeEndpointPoint f 0)) := by
    refine IsTerminal.ofUniqueHom
      (fun Y ↦ pullback.lift (isTerminal_ihom_point.from Y) (stdSimplex.isTerminalObj₀.from Y)
        (stdSimplex.isTerminalObj₀.hom_ext _ _))
      fun Y z ↦ pullback.hom_ext (isTerminal_ihom_point.hom_ext _ _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact isColimitDiagram_of_isTerminal hFib (q ≫ g)

/-- Every diagram in `Δ[0]` has a colimit. -/
private theorem exists_isInfinityColimit_point {K : SSet.{0}} (d : K ⟶ (Δ[0] : SSet.{0})) :
    ∃ c, IsInfinityColimit d c := by
  let q : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀.from _
  have hq : simplicialJoinInl K (Δ[0] : SSet.{0}) ≫ q = d := stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ q

/-- With universal colimits, the pulled-back cone in `Δ[0]` is again a colimit diagram. -/
example {K : SSet.{0}} (d : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ Δ[0])
    (f : (Δ[0] : SSet.{0}) ⟶ (ihom (Δ[1] : SSet.{0})).obj Δ[0]) :
    ∃ β : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ (ihom (Δ[1] : SSet.{0})).obj Δ[0],
      IsCartesianTransformation β ∧ β ≫ arrowEndpoint Δ[0] 1 = d ∧
        simplicialJoinInr K Δ[0] ≫ β = f ∧ IsColimitDiagram (β ≫ arrowEndpoint Δ[0] 0) :=
  exists_isCartesianTransformation_isColimitDiagram (hasUniversalColimitsOfShape_point K)
    exists_isInfinityColimit_point (isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ d) f
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

end

end HigherToposTheory.Examples
