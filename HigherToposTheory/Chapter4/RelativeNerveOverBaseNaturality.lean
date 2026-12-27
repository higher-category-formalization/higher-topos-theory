module

public import HigherToposTheory.Chapter4.RelativeNerveOverBase
public import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter3.RelativeNerveFunctoriality

/-! Natural transformations of strict diagrams over a fixed site induce maps of
relative nerves over the same site and index. Objectwise covariant equivalences
then compare the whole left-fibration presentation. -/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} {D : Type u} [SmallCategory D]

set_option backward.isDefEq.respectTransparency false in
private theorem relativeNerveOverMap_projection {F G : D ⥤ Over C} (η : F ⟶ G) :
    relativeNerveMap (Functor.whiskerRight η (Over.forget C)) ≫ relativeNerveOverProjection G =
      relativeNerveOverProjection F := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [relativeNerveOverProjection, Category.assoc, lift_fst, relativeNerveBaseMap]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨⟨k⟩⟩ := n
    rw [NatTrans.comp_app_apply, relativeNerveCoconeMap_app, relativeNerveCoconeMap_app]
    apply congrArg SSet.yonedaEquiv
    change (x.value (Fin.last k) ≫ (η.app x.base.right).left) ≫ (G.obj x.base.right).hom =
      x.value (Fin.last k) ≫ (F.obj x.base.right).hom
    rw [Category.assoc, Over.w]
  · simp only [relativeNerveOverProjection, Category.assoc, lift_snd, relativeNerveMap_projection]

/-- The relative nerve of an actual natural transformation over the site and the same index. -/
def relativeNerveOverMap {F G : D ⥤ Over C} (η : F ⟶ G) :
    Over.mk (relativeNerveOverProjection F) ⟶ Over.mk (relativeNerveOverProjection G) :=
  Over.homMk (relativeNerveMap (Functor.whiskerRight η (Over.forget C))) (relativeNerveOverMap_projection η)

/-- The map on the original strict fibre is the specified component of the natural transformation. -/
@[reassoc]
theorem relativeNerveOverMap_fiberInclusion {F G : D ⥤ Over C} (η : F ⟶ G) (d : D) :
    (η.app d).left ≫ relativeNerveFiberInclusion (G ⋙ Over.forget C) d =
      relativeNerveFiberInclusion (F ⋙ Over.forget C) d ≫ (relativeNerveOverMap η).left :=
  relativeNerveFiberInclusion_naturality (Functor.whiskerRight η (Over.forget C)) d

set_option backward.isDefEq.respectTransparency false in
/-- An objectwise covariant equivalence compares the whole actual relative nerves when
their projections to the original product base are left fibrations. -/
theorem covariantHEquivalences_relativeNerveOverMap {F G : D ⥤ Over C} (η : F ⟶ G)
    (hF : leftFibrations (relativeNerveOverProjection F))
    (hG : leftFibrations (relativeNerveOverProjection G))
    (hη : ∀ d, covariantHEquivalences C (η.app d)) :
    covariantHEquivalences (C ⊗ nerve D) (relativeNerveOverMap η) := by
  let m := relativeNerveOverMap η
  apply (covariantHEquivalences_iff_geometric_vertexFibres m hF hG).2
  intro t
  let v := t ≫ fst C (nerve D)
  let w := t ≫ snd C (nerve D)
  obtain ⟨d, hd⟩ := nerveVertex_surjective (SSet.yonedaEquiv w)
  let j := lift (𝟙 C) (SSet.const (nerveVertex d))
  have hw : w = SSet.const (nerveVertex d) := by
    rw [← SSet.yonedaEquiv_symm_zero, hd, Equiv.symm_apply_apply]
  have hv : v ≫ j = t := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, SSet.comp_const, ← hw]
  have hFd : leftFibrations (F.obj d).hom := leftFibrations.of_isPullback
    (isPullback_relativeNerveOverProjection F d) hF
  have hGd : leftFibrations (G.obj d).hom := leftFibrations.of_isPullback
    (isPullback_relativeNerveOverProjection G d) hG
  have hPB_F := (IsPullback.of_hasPullback (F.obj d).hom v).paste_horiz (isPullback_relativeNerveOverProjection F d)
  have hPB_G := (IsPullback.of_hasPullback (G.obj d).hom v).paste_horiz (isPullback_relativeNerveOverProjection G d)
  change IsPullback _ _ _ (v ≫ j) at hPB_F hPB_G
  rw [hv] at hPB_F hPB_G
  let eF := hPB_F.isoPullback
  let eG := hPB_G.isoPullback
  let c : pullback (relativeNerveOverProjection F) t ⟶
      pullback (relativeNerveOverProjection G) t := ((Over.pullback t).map m).left
  let c₀ : pullback (F.obj d).hom v ⟶ pullback (G.obj d).hom v :=
    ((Over.pullback v).map (η.app d)).left
  have hc₁ : c ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m.left :=
    pullback.lift_fst _ _ _
  have hc₂ : c ≫ pullback.snd _ _ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hc₀₁ : c₀ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (η.app d).left :=
    pullback.lift_fst _ _ _
  have hc₀₂ : c₀ ≫ pullback.snd _ _ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hComm : eF.hom ≫ c = c₀ ≫ eG.hom := by
    apply pullback.hom_ext
    · calc
        (eF.hom ≫ c) ≫ _ = pullback.fst (F.obj d).hom v ≫
            relativeNerveFiberInclusion (F ⋙ Over.forget C) d ≫ m.left := by
          rw [Category.assoc, hc₁, ← Category.assoc, hPB_F.isoPullback_hom_fst, Category.assoc]
        _ = pullback.fst (F.obj d).hom v ≫
            (η.app d).left ≫ relativeNerveFiberInclusion (G ⋙ Over.forget C) d := by
          rw [relativeNerveOverMap_fiberInclusion]
        _ = (c₀ ≫ eG.hom) ≫ _ := by
          rw [Category.assoc c₀, hPB_G.isoPullback_hom_fst]
          simpa only [Category.assoc] using
            congrArg (fun a ↦ a ≫ relativeNerveFiberInclusion (G ⋙ Over.forget C) d) hc₀₁.symm
    · calc
        (eF.hom ≫ c) ≫ _ = pullback.snd (F.obj d).hom v := by
          rw [Category.assoc, hc₂, hPB_F.isoPullback_hom_snd]
        _ = (c₀ ≫ eG.hom) ≫ _ := by
          rw [Category.assoc, hPB_G.isoPullback_hom_snd, hc₀₂]
  have h₀ : simplicialGeometricWeakEquivalences c₀ :=
    (covariantHEquivalences_iff_geometric_vertexFibres (η.app d) hFd hGd).1 (hη d) v
  change simplicialGeometricWeakEquivalences c
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso eF.hom, hComm]
  exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso c₀ eG.hom).2 h₀

end
end HigherToposTheory
