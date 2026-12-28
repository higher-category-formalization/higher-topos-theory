module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedWhiskeredSides
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictTriangleBoundary
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-! Compare the lifted relative equation with the actual four-face
tetrahedron boundary at the original labeled vertices. -/

open CategoryTheory EnrichedCategory CartesianMonoidalCategory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000

private abbrev UObj (D : SmallSimplicialCategory.{u}) := ForgetEnrichment SSet.{u} D

private theorem edgeId_pointOf {D : SmallSimplicialCategory.{u}} {x y : UObj D} (f : x ⟶ y) :
    SSet.yonedaEquiv.symm (Edge.id (pointOf f)).edge =
      toUnit (Δ[1] : SSet.{u}) ≫ eHomEquiv SSet.{u} f := by
  rw [← yonedaEquiv_const_path, Equiv.symm_apply_apply]
  have h : (SSet.const (X := (Δ[1] : SSet.{u})) (Y := 𝟙_ SSet.{u}) PUnit.unit) =
      toUnit (Δ[1] : SSet.{u}) := isTerminalTensorUnit.hom_ext _ _
  exact (SSet.const_comp PUnit.unit (eHomEquiv SSet.{u} f)).symm.trans
    (congrArg (· ≫ eHomEquiv SSet.{u} f) h)

/-- The two strict outside edges of the boundary give the same whiskers
as the relative lifting equation at the labeled original vertices. -/
theorem exists_tetrahedron_of_strictification_paths {D : SmallSimplicialCategory.{u}}
    (B : (∂Δ[3] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) [(endpointHom B).KanComplex]
    (V : Fin 4 → UObj D) (hV : ∀ i, tetraVertex B i = V i)
    (r : V 0 ⟶ V 1) (m : V 2 ⟶ V 3)
    (hr : stdSimplex.δ (2 : Fin 3) ≫ boundary.ι (3 : Fin 4) ≫ B =
      SSet.yonedaEquiv.symm (simplicialNerveEdge r).edge)
    (hm : stdSimplex.δ (0 : Fin 3) ≫ boundary.ι (0 : Fin 4) ≫ B =
      SSet.yonedaEquiv.symm (simplicialNerveEdge m).edge)
    (c₁ c₂ : ComposableArrows (UObj D) 2)
    (h₁ : boundary.ι (1 : Fin 4) ≫ B = SSet.yonedaEquiv.symm (ordinaryChainSimplex c₁))
    (h₂ : boundary.ι (2 : Fin 4) ≫ B = SSet.yonedaEquiv.symm (ordinaryChainSimplex c₂))
    (γ : (Δ[1] : SSet.{u}) ⟶ (V 1 ⟶[SSet.{u}] V 3))
    (ell : (Δ[1] : SSet.{u}) ⟶ (V 0 ⟶[SSet.{u}] V 2))
    (hγ : tetraTrianglePath B 0 ≫
      eqToHom (congrArg₂ (fun x y : D => x ⟶[SSet.{u}] y) (hV 1) (hV 3)) = γ)
    (hell : tetraTrianglePath B 3 ≫
      eqToHom (congrArg₂ (fun x y : D => x ⟶[SSet.{u}] y) (hV 0) (hV 2)) = ell)
    (hLift : ell ≫ eHomWhiskerLeft SSet.{u} (V 0) m = γ ≫ eHomWhiskerRight SSet.{u} r (V 3)) :
    Nonempty (NerveFillers B) := by
  have hv : V = fun i => (tetraVertex B i : UObj D) := (funext hV).symm
  subst V
  have r0 := tetraFaceEdge_const_at B (3 : Fin 4) (2 : Fin 3) rfl rfl
    (simplicialNerveEdge r).edge ((congrArg SSet.yonedaEquiv hr).trans (Equiv.apply_symm_apply _ _)) rfl rfl
  have m0 := tetraFaceEdge_const_at B (0 : Fin 4) (0 : Fin 3) rfl rfl
    (simplicialNerveEdge m).edge ((congrArg SSet.yonedaEquiv hm).trans (Equiv.apply_symm_apply _ _)) rfl rfl
  have r1 : edgePath 0 1 (by decide) ≫ tetraFaceMap B 3 0 1 =
      toUnit (Δ[1] : SSet.{u}) ≫ eHomEquiv SSet.{u} r := by
    exact (Category.comp_id _).symm.trans (r0.trans (by rw [coherentMorphismPoint_strict, edgeId_pointOf]; rfl))
  have m1 : edgePath 1 2 (by decide) ≫ tetraFaceMap B 0 1 2 =
      toUnit (Δ[1] : SSet.{u}) ≫ eHomEquiv SSet.{u} m := by
    exact (Category.comp_id _).symm.trans (m0.trans (by rw [coherentMorphismPoint_strict, edgeId_pointOf]; rfl))
  apply exists_tetrahedron_of_completed_whiskers B r m r1 m1 c₁ c₂ h₁ h₂
  have hγ' : tetraTrianglePath B 0 = γ := (Category.comp_id _).symm.trans hγ
  have hell' : tetraTrianglePath B 3 = ell := (Category.comp_id _).symm.trans hell
  rw [hγ', hell']
  exact hLift

end
end HigherToposTheory.HoyoisEquivalenceRecognition
