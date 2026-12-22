module

public import HigherToposTheory.Chapter2.CovariantSimplicialModel
public import HigherToposTheory.Chapter2.SliceSectionRestriction
public import HigherToposTheory.Chapter4.SectionSpaceGluing

import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all HigherToposTheory.Chapter2.SliceSectionRestriction
import HigherToposTheory.Chapter2.SimplicialSliceBaseChange

/-!
# Gluing the simplicial Hom of a slice

The square in the proof of [HTT Proposition 2.2.3.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=103)
restricts both variables of the original slice Hom. The section-space model
turns these restrictions into precomposition on the pulled-back source shapes.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A B T S : SSet.{u}}

/-- Simultaneous base change on the original enriched slice mapping object. -/
def sliceEnrichedMappingRestriction (P Q : Over S) (g : T ⟶ S) :
    sliceEnrichedMapping P Q ⟶
      sliceEnrichedMapping ((Over.pullback g).obj P) ((Over.pullback g).obj Q) :=
  (sliceSimplicialSectionIso P Q).inv ≫ sectionSpaceSliceRestriction g P.hom Q.hom ≫
    (sliceSimplicialSectionIso ((Over.pullback g).obj P) ((Over.pullback g).obj Q)).hom

/-- Simultaneous base change of an actual map out of a slice tensor. -/
def sliceSimplicialTensorHomBaseChange (P Q : Over S) (g : T ⟶ S) {K : SSet.{u}}
    (f : (sliceSimplicialTensor S K).obj P ⟶ Q) :
    (sliceSimplicialTensor T K).obj ((Over.pullback g).obj P) ⟶ (Over.pullback g).obj Q :=
  Over.homMk (pullback.lift (pullback.fst P.hom g ▷ K ≫ f.left)
    (CartesianMonoidalCategory.fst (pullback P.hom g) K ≫ pullback.snd P.hom g)
    (by
      have hf := f.w
      change f.left ≫ Q.hom = CartesianMonoidalCategory.fst _ K ≫ P.hom at hf
      rw [Category.assoc, hf, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        Category.assoc, pullback.condition]))
    (pullback.lift_snd _ _ _)

/-- Under the tensor representing equivalence, simultaneous base change of a family is
the lift with the two original product and pullback projections. -/
theorem sliceEnrichedMappingRestriction_parameter (P Q : Over S) (g : T ⟶ S) {K : SSet.{u}}
    (m : K ⟶ sliceEnrichedMapping P Q) :
    sliceSimplicialMappingHomEquiv _ _ K (m ≫ sliceEnrichedMappingRestriction P Q g) =
      sliceSimplicialTensorHomBaseChange P Q g (sliceSimplicialMappingHomEquiv P Q K m) := by
  apply Over.OverMorphism.ext
  let r := (sliceSimplicialSectionIso P Q).inv
  let e := sliceSimplicialSectionIso ((Over.pullback g).obj P) ((Over.pullback g).obj Q)
  change (sectionSpaceHomEquiv (pullback.snd Q.hom g) (pullback.snd P.hom g) K
      (𝟙 K ≫ (m ≫ (r ≫ sectionSpaceSliceRestriction g P.hom Q.hom ≫ e.hom)) ≫ e.inv)).val =
    pullback.lift (pullback.fst P.hom g ▷ K ≫
      (sectionSpaceHomEquiv Q.hom P.hom K (𝟙 K ≫ m ≫ r)).val) _ _
  simp only [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, ← Category.assoc m r]
    exact sectionSpaceSliceRestriction_family_fst g P.hom Q.hom (m ≫ r)
  · rw [pullback.lift_snd, ← Category.assoc m r]
    exact sectionSpaceSliceRestriction_family_snd g P.hom Q.hom (m ≫ r)

/-- The direct pullback over a composite identifies with the two successive
pullbacks over its factors. The equation specifies the common corner of the square. -/
def slicePullbackToIteratedIso {X : SSet.{u}} (p : X ⟶ S) (g : T ⟶ S)
    (k : A ⟶ T) {a : A ⟶ S} (h : k ≫ g = a) :
    pullback p a ≅ pullback (pullback.snd p g) k :=
  pullback.congrHom rfl h.symm ≪≫ (pullbackLeftPullbackSndIso p g k).symm

private def pullbackShapeMap {X : SSet.{u}} (p : X ⟶ S) (g : T ⟶ S)
    (k : A ⟶ T) {a : A ⟶ S} (h : k ≫ g = a) :
    pullback p a ⟶ pullback p g :=
  (slicePullbackToIteratedIso p g k h).hom ≫ pullback.fst (pullback.snd p g) k

@[reassoc (attr := simp)]
private theorem pullbackShapeMap_fst {X : SSet.{u}} (p : X ⟶ S) (g : T ⟶ S)
    (k : A ⟶ T) {a : A ⟶ S} (h : k ≫ g = a) :
    pullbackShapeMap p g k h ≫ pullback.fst p g = pullback.fst p a := by
  simp [pullbackShapeMap, slicePullbackToIteratedIso, pullback.congrHom_hom]

@[reassoc (attr := simp)]
private theorem pullbackShapeMap_snd {X : SSet.{u}} (p : X ⟶ S) (g : T ⟶ S)
    (k : A ⟶ T) {a : A ⟶ S} (h : k ≫ g = a) :
    pullbackShapeMap p g k h ≫ pullback.snd p g = pullback.snd p a ≫ k := by
  simp [pullbackShapeMap, slicePullbackToIteratedIso, pullback.congrHom_hom]

private abbrev sliceEnrichedMappingOverIso (P Q : Over S) (g : T ⟶ S) :
    sliceEnrichedMapping ((Over.pullback g).obj P) ((Over.pullback g).obj Q) ≅
      sectionSpace Q.hom (pullback.fst P.hom g ≫ P.hom) :=
  (sliceSimplicialSectionIso _ _).symm ≪≫ sectionSpaceSliceBaseChangeIso g P.hom Q.hom

/-- Restrict both slice variables further along the given base map, with the result in the direct
base changes over a. The shape map uses the canonical iterated pullback comparison. -/
def sliceEnrichedMappingRestrictionTo (P Q : Over S) (g : T ⟶ S) (k : A ⟶ T)
    {a : A ⟶ S} (h : k ≫ g = a) :
    sliceEnrichedMapping ((Over.pullback g).obj P) ((Over.pullback g).obj Q) ⟶
      sliceEnrichedMapping ((Over.pullback a).obj P) ((Over.pullback a).obj Q) :=
  (sliceEnrichedMappingOverIso P Q g).hom ≫
    sectionSpaceRestrictTo Q.hom (pullbackShapeMap P.hom g k h)
      (pullbackShapeMap_fst_assoc P.hom g k h P.hom) ≫
    (sliceEnrichedMappingOverIso P Q a).inv

@[reassoc (attr := simp)]
private theorem slicePullbackToIteratedIso_hom_snd {X : SSet.{u}} (p : X ⟶ S) (g : T ⟶ S)
    (k : A ⟶ T) {a : A ⟶ S} (h : k ≫ g = a) :
    (slicePullbackToIteratedIso p g k h).hom ≫ pullback.snd (pullback.snd p g) k =
      pullback.snd p a := by
  simp [slicePullbackToIteratedIso, pullback.congrHom_hom]

@[reassoc (attr := simp)]
private theorem slicePullbackToIteratedIso_inv_fst {X : SSet.{u}} (p : X ⟶ S) (g : T ⟶ S)
    (k : A ⟶ T) {a : A ⟶ S} (h : k ≫ g = a) :
    (slicePullbackToIteratedIso p g k h).inv ≫ pullback.fst p a =
      pullback.fst (pullback.snd p g) k ≫ pullback.fst p g := by
  rw [Iso.inv_comp_eq]
  exact (pullbackShapeMap_fst p g k h).symm

@[reassoc (attr := simp)]
private theorem slicePullbackToIteratedIso_inv_snd {X : SSet.{u}} (p : X ⟶ S) (g : T ⟶ S)
    (k : A ⟶ T) {a : A ⟶ S} (h : k ≫ g = a) :
    (slicePullbackToIteratedIso p g k h).inv ≫ pullback.snd p a =
      pullback.snd (pullback.snd p g) k := by
  rw [Iso.inv_comp_eq, slicePullbackToIteratedIso_hom_snd]

private theorem sliceEnrichedMappingOverIso_family (P Q : Over S) (g : T ⟶ S)
    {K : SSet.{u}} (m : K ⟶ sliceEnrichedMapping ((Over.pullback g).obj P) ((Over.pullback g).obj Q)) :
    (sectionSpaceHomEquiv Q.hom (pullback.fst P.hom g ≫ P.hom) K
      (m ≫ (sliceEnrichedMappingOverIso P Q g).hom)).val =
      (sliceSimplicialMappingHomEquiv _ _ K m).left ≫ pullback.fst Q.hom g := by
  let e := sliceSimplicialSectionIso ((Over.pullback g).obj P) ((Over.pullback g).obj Q)
  let r := sectionSpaceSliceBaseChangeIso g P.hom Q.hom
  change uncurry ((m ≫ e.inv ≫ r.hom) ≫ pullback.fst _ _) =
    uncurry ((𝟙 K ≫ m ≫ e.inv) ≫ pullback.fst _ _) ≫ pullback.fst Q.hom g
  rw [Category.id_comp, Category.assoc, Category.assoc,
    show r.hom ≫ _ = _ from sectionSpaceSliceBaseChangeIso_hom_fst g P.hom Q.hom]
  rw [← Category.assoc, ← Category.assoc, uncurry_natural_right, Category.assoc,
    Category.assoc m e.inv]
  simp only [Over.pullback_obj_left, Over.pullback_obj_hom]

/-- Further restriction has the same families as the ordinary simultaneous
restriction to the iterated pullbacks, transported by their canonical isomorphisms. -/
theorem sliceEnrichedMappingRestrictionTo_parameter (P Q : Over S) (g : T ⟶ S)
    (k : A ⟶ T) {a : A ⟶ S} (h : k ≫ g = a) {K : SSet.{u}}
    (m : K ⟶ sliceEnrichedMapping ((Over.pullback g).obj P) ((Over.pullback g).obj Q)) :
    (sliceSimplicialMappingHomEquiv _ _ K
      (m ≫ sliceEnrichedMappingRestrictionTo P Q g k h)).left =
      (slicePullbackToIteratedIso P.hom g k h).hom ▷ K ≫
        (sliceSimplicialTensorHomBaseChange _ _ k (sliceSimplicialMappingHomEquiv _ _ K m)).left ≫
        (slicePullbackToIteratedIso Q.hom g k h).inv := by
  apply pullback.hom_ext
  · rw [← sliceEnrichedMappingOverIso_family]
    have he : (m ≫ sliceEnrichedMappingRestrictionTo P Q g k h) ≫
        (sliceEnrichedMappingOverIso P Q a).hom =
        (m ≫ (sliceEnrichedMappingOverIso P Q g).hom) ≫
          sectionSpaceRestrictTo Q.hom (pullbackShapeMap P.hom g k h)
            (pullbackShapeMap_fst_assoc P.hom g k h P.hom) := by
      simp [sliceEnrichedMappingRestrictionTo]
    rw [he, sectionSpaceHomEquiv_restrictTo, sliceEnrichedMappingOverIso_family]
    simp only [sliceSimplicialTensorHomBaseChange, Over.homMk_left, Over.pullback_obj_hom, Category.assoc,
      slicePullbackToIteratedIso_inv_fst, pullback.lift_fst_assoc]
    rw [pullbackShapeMap, comp_whiskerRight, Category.assoc]
  · have hw := (sliceSimplicialMappingHomEquiv _ _ K
        (m ≫ sliceEnrichedMappingRestrictionTo P Q g k h)).w
    change _ ≫ pullback.snd Q.hom a = CartesianMonoidalCategory.fst _ K ≫ pullback.snd P.hom a at hw
    rw [hw]
    simp only [sliceSimplicialTensorHomBaseChange, Over.homMk_left, Over.pullback_obj_hom, Category.assoc,
      slicePullbackToIteratedIso_inv_snd, pullback.lift_snd,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, slicePullbackToIteratedIso_hom_snd]

/-- The original base-change square induces a pushout on the pulled-back source shapes. -/
private theorem isPushout_pullbackShapes (P : Over S) {i : A ⟶ T} {k : A ⟶ B}
    {j : T ⟶ S} {b : B ⟶ S} [Mono k] (h : IsPushout i k j b) :
    IsPushout (pullbackShapeMap P.hom j i rfl) (pullbackShapeMap P.hom b k h.w.symm)
      (pullback.fst P.hom j) (pullback.fst P.hom b) := by
  let f : Over.mk (i ≫ j) ⟶ Over.mk j := Over.homMk i rfl
  let f' : Over.mk (i ≫ j) ⟶ Over.mk b := Over.homMk k h.w.symm
  let l : Over.mk j ⟶ Over.mk (𝟙 S) := Over.homMk j (Category.comp_id _)
  let r : Over.mk b ⟶ Over.mk (𝟙 S) := Over.homMk b (Category.comp_id _)
  let : Mono f'.left := ‹Mono k›
  have h' : IsPushout f'.left f.left r.left l.left := h.flip
  have hpb := (SimplicialSliceBaseChange.isPushout_pullback_map_of_mono P.hom h').flip
  have he : IsIso (pullback.snd (𝟙 S) P.hom) :=
    (IsPullback.of_hasPullback (𝟙 S) P.hom).isIso_snd_of_isIso
  refine hpb.of_iso (pullbackSymmetry (i ≫ j) P.hom) (pullbackSymmetry j P.hom)
    (pullbackSymmetry b P.hom) (asIso (pullback.snd (𝟙 S) P.hom)) ?_ ?_ ?_ ?_
  · apply pullback.hom_ext <;> simp [f]
  · apply pullback.hom_ext <;> simp [f']
  · simp
  · simp

/-- A pushout of bases along a monomorphism gives the printed pullback square
of the original simplicial slice Homs, with both variables restricted. -/
theorem isPullback_sliceEnrichedMappingRestriction (P Q : Over S)
    {i : A ⟶ T} {k : A ⟶ B} {j : T ⟶ S} {b : B ⟶ S} [Mono k]
    (h : IsPushout i k j b) :
    IsPullback (sliceEnrichedMappingRestriction P Q j) (sliceEnrichedMappingRestriction P Q b)
      (sliceEnrichedMappingRestrictionTo P Q j i rfl)
      (sliceEnrichedMappingRestrictionTo P Q b k h.w.symm) := by
  have hs := isPullback_sectionSpaceRestrictTo_of_isPushout (isPushout_pullbackShapes P h) Q.hom
    (g := P.hom) rfl rfl (pullbackShapeMap_fst_assoc P.hom j i rfl P.hom)
    (pullbackShapeMap_fst_assoc P.hom b k h.w.symm P.hom)
  refine hs.of_iso' (sliceSimplicialSectionIso P Q).symm
    (sliceEnrichedMappingOverIso P Q j) (sliceEnrichedMappingOverIso P Q b)
    (sliceEnrichedMappingOverIso P Q (i ≫ j)) ?_ ?_ ?_ ?_
  · simp [sliceEnrichedMappingRestriction, sectionSpaceSliceRestriction, sectionSpaceRestrictTo_rfl]
  · simp [sliceEnrichedMappingRestriction, sectionSpaceSliceRestriction, sectionSpaceRestrictTo_rfl]
  · simp [sliceEnrichedMappingRestrictionTo]
  · simp [sliceEnrichedMappingRestrictionTo]

private def sliceMappingCongrEquiv {P Q P' Q' : Over A} (eP : P' ≅ P) (eQ : Q ≅ Q')
    (K : SSet.{u}) :
    (K ⟶ sliceEnrichedMapping P Q) ≃ (K ⟶ sliceEnrichedMapping P' Q') :=
  (sliceSimplicialMappingHomEquiv P Q K).trans
    ((((sliceSimplicialTensor A K).mapIso eP.symm).homCongr eQ).trans
      (sliceSimplicialMappingHomEquiv P' Q' K).symm)

private theorem sliceMappingCongrEquiv_naturality {P Q P' Q' : Over A}
    (eP : P' ≅ P) (eQ : Q ≅ Q') {K L : SSet.{u}} (t : K ⟶ L)
    (m : L ⟶ sliceEnrichedMapping P Q) :
    sliceMappingCongrEquiv eP eQ K (t ≫ m) = t ≫ sliceMappingCongrEquiv eP eQ L m := by
  suffices h : (sliceSimplicialTensor A K).map eP.hom ≫ sliceSimplicialTensorMap (𝟙 P) t =
      sliceSimplicialTensorMap (𝟙 P') t ≫ (sliceSimplicialTensor A L).map eP.hom by
    simp only [sliceMappingCongrEquiv, Equiv.trans_apply, Iso.homCongr_apply,
      Functor.mapIso_inv, Iso.symm_inv, sliceSimplicialMappingHomEquiv_comp_parameter,
      ← sliceSimplicialMappingHomEquiv_symm_comp_parameter, Category.assoc]
    rw [← Category.assoc _ (sliceSimplicialTensorMap (𝟙 P) t), h, Category.assoc]
  apply Over.OverMorphism.ext
  change (eP.hom.left ⊗ₘ 𝟙 K) ≫ (𝟙 P.left ⊗ₘ t) =
    (𝟙 P'.left ⊗ₘ t) ≫ (eP.hom.left ⊗ₘ 𝟙 L)
  simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- Transport the actual enriched mapping objects along the two canonical
isomorphisms from the iterated pullbacks to the direct pullbacks. -/
def sliceEnrichedMappingIteratedIso (P Q : Over S) (g : T ⟶ S) (k : A ⟶ T)
    {a : A ⟶ S} (h : k ≫ g = a) :
    sliceEnrichedMapping ((Over.pullback k).obj ((Over.pullback g).obj P))
      ((Over.pullback k).obj ((Over.pullback g).obj Q)) ≅
    sliceEnrichedMapping ((Over.pullback a).obj P) ((Over.pullback a).obj Q) :=
  let eP : (Over.pullback a).obj P ≅ (Over.pullback k).obj ((Over.pullback g).obj P) :=
    Over.isoMk (slicePullbackToIteratedIso P.hom g k h) (slicePullbackToIteratedIso_hom_snd P.hom g k h)
  let eQ : (Over.pullback k).obj ((Over.pullback g).obj Q) ≅ (Over.pullback a).obj Q :=
    Over.isoMk (slicePullbackToIteratedIso Q.hom g k h).symm (slicePullbackToIteratedIso_inv_snd Q.hom g k h)
  simplicialIsoOfHomEquiv (sliceMappingCongrEquiv eP eQ) (sliceMappingCongrEquiv_naturality eP eQ)

/-- Further restriction is ordinary simultaneous restriction followed by the
canonical transport from iterated to direct pullbacks. -/
theorem sliceEnrichedMappingRestrictionTo_eq (P Q : Over S) (g : T ⟶ S) (k : A ⟶ T)
    {a : A ⟶ S} (h : k ≫ g = a) :
    sliceEnrichedMappingRestrictionTo P Q g k h =
      sliceEnrichedMappingRestriction ((Over.pullback g).obj P) ((Over.pullback g).obj Q) k ≫
        (sliceEnrichedMappingIteratedIso P Q g k h).hom := by
  let K := sliceEnrichedMapping ((Over.pullback g).obj P) ((Over.pullback g).obj Q)
  let r := sliceEnrichedMappingRestriction ((Over.pullback g).obj P) ((Over.pullback g).obj Q) k
  let eP : (Over.pullback a).obj P ≅ (Over.pullback k).obj ((Over.pullback g).obj P) :=
    Over.isoMk (slicePullbackToIteratedIso P.hom g k h) (slicePullbackToIteratedIso_hom_snd P.hom g k h)
  let eQ : (Over.pullback k).obj ((Over.pullback g).obj Q) ≅ (Over.pullback a).obj Q :=
    Over.isoMk (slicePullbackToIteratedIso Q.hom g k h).symm (slicePullbackToIteratedIso_inv_snd Q.hom g k h)
  have he : sliceMappingCongrEquiv eP eQ K r = r ≫ (sliceEnrichedMappingIteratedIso P Q g k h).hom := by
    change _ = r ≫ sliceMappingCongrEquiv eP eQ _ (𝟙 _)
    simpa only [Category.comp_id] using sliceMappingCongrEquiv_naturality eP eQ r (𝟙 _)
  rw [← he]
  apply (sliceSimplicialMappingHomEquiv _ _ K).injective
  apply Over.OverMorphism.ext
  have hm := sliceEnrichedMappingRestrictionTo_parameter P Q g k h (𝟙 K)
  rw [Category.id_comp] at hm
  rw [hm]
  simp only [sliceMappingCongrEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    Iso.homCongr_apply, Functor.mapIso_inv, Iso.symm_inv, Over.comp_left]
  rw [← Category.id_comp r, sliceEnrichedMappingRestriction_parameter]
  rfl

/-- The bottom leg of the printed square is the Kan fibration of HTT Lemma
2.2.3.4 transported along the iterated pullback comparison. -/
theorem sliceEnrichedMappingRestrictionTo_fibration (P Q : Over S)
    (g : T ⟶ S) (k : A ⟶ T) [Mono k] {a : A ⟶ S} (h : k ≫ g = a)
    (hQ : rightFibrations Q.hom) : Fibration (sliceEnrichedMappingRestrictionTo P Q g k h) := by
  rw [sliceEnrichedMappingRestrictionTo_eq]
  let : Fibration (sectionSpaceSliceRestriction k ((Over.pullback g).obj P).hom
      ((Over.pullback g).obj Q).hom) :=
    sectionSpaceSliceRestriction_fibration k (pullback.snd P.hom g) (pullback.snd Q.hom g)
      (rightFibrations.pullback_snd Q.hom g hQ)
  unfold sliceEnrichedMappingRestriction
  infer_instance

end

end HigherToposTheory
