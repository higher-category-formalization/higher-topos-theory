module

import HigherToposTheory.Chapter6.ColimitCompletion.FullyFaithful

/-! # Relations on the walking arrow and on `Δ[2]` (HTT Lemma 6.3.4.2) -/

open CategoryTheory Limits SSet HigherToposTheory HigherToposTheory.ColimitCompletion
open LeanFormalizations.Quasicategories (isKappaSmall_aleph0_iff)
open scoped Simplicial

namespace HigherToposTheory.Examples.ColimitCompletion

noncomputable section

private abbrev emptyShape := ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})

/-- The cone on the empty diagram with apex the last vertex of `Δ[1]`. It is a colimit diagram
exactly when the last vertex is initial, which fails in `Δ[1]`. -/
private def lastVertexCone : simplicialRightCone emptyShape ⟶ (Δ[1] : SSet.{0}) :=
  SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2)

private instance : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1

private theorem hasCardinalLT_emptyShape : HasCardinalLT emptyShape.N Cardinal.aleph0.{0} :=
  (isKappaSmall_aleph0_iff emptyShape).2 inferInstance

/-- HTT Lemma 6.3.4.2 (1), (2) for the walking arrow, `κ = ω` and the relation making the last
vertex initial: a small ∞-category with finite colimits under `Δ[1]` in which the image of the
last vertex is initial. -/
example : ∃ (D : SSet.{0}) (F : (Δ[1] : SSet.{0}) ⟶ D),
    IsKappaClosed D Cardinal.aleph0.{0} ∧ IsColimitDiagram (lastVertexCone ≫ F) := by
  obtain ⟨D, F, hD, hF⟩ := exists_smallColimitCompletion_isKappaClosed_isColimitDiagram
    (fun _ : Unit ↦ lastVertexCone) Cardinal.isRegular_aleph0 (fun _ ↦ hasCardinalLT_emptyShape)
  exact ⟨D, F, hD, hF ()⟩

/-- The cone on the empty diagram with apex the last vertex of `Δ[2]`. It is a colimit diagram
exactly when the last vertex is initial, which fails in `Δ[2]`. -/
private def lastVertexCone₂ : simplicialRightCone emptyShape ⟶ (Δ[2] : SSet.{0}) :=
  SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)

/-- The cone on the one-point diagram given by the edge `0 → 1` of `Δ[2]`. It is a colimit diagram
exactly when that edge is an equivalence, which fails in `Δ[2]`. -/
private def edgeCone₂ : simplicialRightCone (Δ[0] : SSet.{0}) ⟶ (Δ[2] : SSet.{0}) :=
  (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (2 : Fin 3)

private instance : (Δ[2] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 2

private theorem hasCardinalLT_point : HasCardinalLT (Δ[0] : SSet.{0}).N Cardinal.aleph0.{0} :=
  (isKappaSmall_aleph0_iff _).2 inferInstance

/-- A varying family of two relations on `Δ[2]`, of different shapes, neither of which is a colimit
diagram in `Δ[2]`: the empty diagram, making the last vertex initial, and a one-point diagram,
inverting the edge `0 → 1`. -/
private abbrev twoShapes (b : Bool) : SSet.{0} :=
  Bool.rec emptyShape (Δ[0] : SSet.{0}) b

private def twoCones (b : Bool) : simplicialRightCone (twoShapes b) ⟶ (Δ[2] : SSet.{0}) :=
  Bool.rec (motive := fun b ↦ simplicialRightCone (twoShapes b) ⟶ (Δ[2] : SSet.{0}))
    lastVertexCone₂ edgeCone₂ b

private theorem hasCardinalLT_twoShapes (b : Bool) :
    HasCardinalLT (twoShapes b).N Cardinal.aleph0.{0} := by
  cases b
  · exact hasCardinalLT_emptyShape
  · exact hasCardinalLT_point

/-- HTT Lemma 6.3.4.2 for the two relations `twoCones` on `Δ[2]` and `κ = ω`, for the same
constructed `F : Δ[2] → D`: `D` is small with finite colimits, `F` carries both cones to
colimit diagrams, and for every ∞-category `E` with finite colimits, restriction along `F` is
fully faithful on finite-colimit-preserving functors `D → E`, and a functor `f : Δ[2] → E` is,
up to equivalence, such a restriction exactly when `f` carries both cones to colimit
diagrams. -/
example : IsKappaClosed (smallModel twoCones Cardinal.isRegular_aleph0 hasCardinalLT_twoShapes)
      Cardinal.aleph0.{0} ∧
    IsColimitDiagram (lastVertexCone₂ ≫
      completionFunctor twoCones Cardinal.isRegular_aleph0 hasCardinalLT_twoShapes) ∧
    IsColimitDiagram (edgeCone₂ ≫
      completionFunctor twoCones Cardinal.isRegular_aleph0 hasCardinalLT_twoShapes) ∧
    ∀ (E : SSet.{0}) (hE : IsKappaClosed E Cardinal.aleph0.{0}),
      let _ : E.Quasicategory := hE.quasicategory
      SimplicialMap.IsFullyFaithful (colimitRestriction (IndAmbient.lift.{0, 0}.map
          (completionFunctor twoCones Cardinal.isRegular_aleph0 hasCardinalLT_twoShapes))
          E Cardinal.aleph0.{0}) ∧
      ∀ f : IndAmbient.lift.{0, 0}.obj (Δ[2] : SSet.{0}) ⟶ E,
        (mapHomotopyCategory (colimitRestriction (IndAmbient.lift.{0, 0}.map
            (completionFunctor twoCones Cardinal.isRegular_aleph0 hasCardinalLT_twoShapes))
            E Cardinal.aleph0.{0})).essImage
          (HomotopyCategory.mk (functionSpaceVertexEquiv _ E f)) ↔
        IsColimitDiagram (IndAmbient.liftCone.{0, 0} lastVertexCone₂ ≫ f) ∧
          IsColimitDiagram (IndAmbient.liftCone.{0, 0} edgeCone₂ ≫ f) := by
  obtain ⟨h₁, h₂, h₃⟩ := colimitCompletion_completionFunctor.{0, 0} twoCones
    Cardinal.isRegular_aleph0 hasCardinalLT_twoShapes
  refine ⟨h₁, h₂ false, h₂ true, fun E hE ↦ ⟨(h₃ E hE).1, fun f ↦ ?_⟩⟩
  exact ((h₃ E hE).2 f).trans ⟨fun h ↦ ⟨h false, h true⟩, fun h b ↦ Bool.rec h.1 h.2 b⟩

end

end HigherToposTheory.Examples.ColimitCompletion
