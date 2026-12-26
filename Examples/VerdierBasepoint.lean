module

import HigherToposTheory.Chapter7.VerdierBasepoint
import HigherToposTheory.Chapter7.HypercoverFiniteRefinement
import HigherToposTheory.Chapter7.RelativeNerveMappingSections
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection

/-! The representing prism for a global vertex on the identity hypercover. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.VerdierBasepointExample

open HypercoverFiniteRefinement LocalModelStructure VerdierClasses

noncomputable section

private abbrev Site := Codiscrete Bool
private abbrev base : Site := ⟨false⟩
private abbrev Y := nerve (Codiscrete Bool)
private abbrev G : Siteᵒᵖ ⥤ SSet := (CategoryTheory.Functor.const _).obj Y

private def label (P : Siteᵒᵖ ⥤ SSet) (b : Bool) : P ⟶ G where
  app _ := SSet.const (nerveEquiv.symm ⟨b⟩)
  naturality _ _ _ := by simp [SSet.comp_const]

private def edge : Y.Edge (nerveEquiv.symm ⟨false⟩) (nerveEquiv.symm ⟨true⟩) :=
  nerve.edgeMk (Codiscrete.iso ⟨false⟩ ⟨true⟩).hom

private def prism (P : Siteᵒᵖ ⥤ SSet) : presheafTensor P Δ[1] ⟶ G where
  app T := snd (P.obj T) Δ[1] ≫ SSet.yonedaEquiv.symm edge.edge
  naturality _ _ _ := rfl

private theorem prism_face (P : Siteᵒᵖ ⥤ SSet) (i : Fin 2) :
    presheafTensorMapRight P (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ prism P =
      presheafTensorFst P Δ[0] ≫ label P (i ≠ 0) := by
  apply NatTrans.ext
  funext T
  change (P.obj T ◁ SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      snd (P.obj T) Δ[1] ≫ SSet.yonedaEquiv.symm edge.edge =
    fst (P.obj T) Δ[0] ≫ SSet.const (nerveEquiv.symm ⟨decide (i ≠ 0)⟩)
  have w : (P.obj T ◁ SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ snd (P.obj T) Δ[1] =
      snd (P.obj T) Δ[0] ≫ SSet.const (stdSimplex.obj₀Equiv.symm i) := rfl
  rw [← Category.assoc, w, Category.assoc]
  fin_cases i
  · have he := (congrArg (· ≫ SSet.yonedaEquiv.symm edge.edge)
        stdSimplex.δ_one_eq_const.symm).trans
        (edge.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    exact congrArg (snd (P.obj T) Δ[0] ≫ ·) he
  · have he := (congrArg (· ≫ SSet.yonedaEquiv.symm edge.edge)
        stdSimplex.δ_zero_eq_const.symm).trans
        (edge.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
    exact congrArg (snd (P.obj T) Δ[0] ≫ ·) he

/-- The original prism runs from the false vertex to the true global vertex.
Both endpoints are evaluated on the literal representable. -/
theorem moving_globalPoint :
    ∃ (p : simplicialPresheafMappingSpace (representableSSet base) G _⦋0⦌)
      (H : presheafTensor (representableSSet base) Δ[1] ⟶ G),
      pathEnd (pointPathOfPrism H) 0 =
        simplicialPresheafMappingVertexEquiv _ _ (label _ false) ∧
      pathEnd (pointPathOfPrism (presheafTensorMapLeft (𝟙 _) Δ[1] ≫ H)) 1 = p ∧
      pathEnd (pointPathOfPrism H) 0 ≠ p := by
  let R := representableSSet base
  let p := simplicialPresheafMappingVertexEquiv R G (label R true)
  have h₀ : pathEnd (pointPathOfPrism (prism R)) 0 =
      simplicialPresheafMappingVertexEquiv R G (label R false) := by
    rw [pathEnd_pointPathOfPrism, prism_face, simplicialPresheafMappingVertexEquiv_apply]
    rfl
  have h₁ : pathEnd (pointPathOfPrism (prism R)) 1 = p := by
    dsimp only [p]
    rw [pathEnd_pointPathOfPrism, prism_face, simplicialPresheafMappingVertexEquiv_apply]
    rfl
  refine ⟨p, prism R, h₀, ?_, ?_⟩
  · have h := pathEnd_restrictedPrism_global (𝟙 R) (𝟙 R) (𝟙 R) (Category.id_comp _)
      p (prism R) (by simpa only [simplicialPresheafMappingPrecomp_id, NatTrans.id_app, types_id_apply] using h₁)
    simpa only [simplicialPresheafMappingPrecomp_id, NatTrans.id_app, types_id_apply] using h
  · rw [h₀]
    intro e
    have eq := (simplicialPresheafMappingVertexEquiv R G).injective e
    exact Bool.false_ne_true (congrArg (fun f : R ⟶ G =>
      (((f.app (op base)).app (op ⦋0⦌) PUnit.unit).obj 0).as) eq)

end

end HigherToposTheory.VerdierBasepointExample
