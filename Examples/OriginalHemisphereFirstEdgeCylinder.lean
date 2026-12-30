module

import HigherToposTheory.Chapter6.OriginalHemisphereFirstEdgeCylinder
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses

/-! The first edge and the last edge move between different vertices in
the original point slice of the walking isomorphism. -/

open CategoryTheory MonoidalCategory SSet
open CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.RelativeHomotopyBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.OriginalHemisphereFirstEdgeCylinder

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

private abbrev I := (Δ[1] : SSet.{0})
private abbrev C := pointSlice coherentIso.{0} coherentIso.x₀
private abbrev a : C _⦋0⦌ := overcategoryVertex (Edge.id coherentIso.x₀)
private abbrev b : C _⦋0⦌ := overcategoryVertex coherentIso.inv
private abbrev l : Edge a b := triangleEdgeInSlice coherentIso.homInvId

/-- At both ends the two sides are identity edges, based at genuinely
different objects of the slice. The shared moving vertex is literal. -/
example :
    ∃ U W : I ⊗ coherentIso.{0} ⟶ C,
      (stdSimplex.δ (0 : Fin 2) ▷ coherentIso.{0}) ≫ U =
        (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{0}) ≫ W ∧
      lift (𝟙 I) (SSet.const coherentIso.x₀) ≫ U = SSet.const b ∧
      lift (𝟙 I) (SSet.const coherentIso.x₁) ≫ U = SSet.const a ∧
      lift (𝟙 I) (SSet.const coherentIso.x₀) ≫ W = SSet.const b ∧
      lift (𝟙 I) (SSet.const coherentIso.x₁) ≫ W = SSet.const a ∧ a ≠ b := by
  let π := simplicialOvercategoryProjection (SSet.const coherentIso.x₀ : (Δ[0] : SSet.{0}) ⟶ coherentIso.{0})
  have he : (l.map π).edge = coherentIso.hom.edge :=
    SSet.yonedaEquiv.symm.injective (triangleEdgeInSlice_projection coherentIso.homInvId)
  have hi : IsIso (HomotopyCategory.homMk l) := by
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    apply rightFibrations_reflect_edgeInvStruct
      ((isRightFibration_iff_rightFibrations π).1 (isRightFibration_simplicialOvercategoryProjection _))
    exact ⟨coherentIso.invStructHom.ofEq he.symm⟩
  obtain ⟨U, W, h, hU₀, hU₁, hW₀, hW₁⟩ := exists_comparisonCylinders
    (.idComp l) (.compId l) (.idComp l) (.compId l) hi hi hi
  have hid (x : C _⦋0⦌) : SSet.yonedaEquiv.symm (Edge.id x).edge = (SSet.const x : I ⟶ C) := by
    rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hid] at hU₀ hU₁ hW₀ hW₁
  refine ⟨U, W, h, hU₀, hU₁, hW₀, hW₁, ?_⟩
  intro hab
  have hπa : π.app _ a = coherentIso.x₀ :=
    (l.map π).src_eq.symm.trans ((congrArg (coherentIso.{0}.δ (1 : Fin 2)) he).trans coherentIso.hom.src_eq)
  have hπb : π.app _ b = coherentIso.x₁ :=
    (l.map π).tgt_eq.symm.trans ((congrArg (coherentIso.{0}.δ (0 : Fin 2)) he).trans coherentIso.hom.tgt_eq)
  have hn : coherentIso.x₀.{0} ≠ coherentIso.x₁ := by decide
  exact hn (hπa.symm.trans ((congrArg (π.app _) hab).trans hπb))

end

end HigherToposTheory.Examples.OriginalHemisphereFirstEdgeCylinder
