module

import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonSphereRepresented
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex

/-! Probe coordinates for the strict relative cotensor. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open BifibrantSliceNerve

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

variable {X Y : SSet.{u}} (p : X ⟶ Y)

private theorem leftCotensorSections_uncurry (A T : SSet.{u}) {B : SSet.{u}} (b : B ⟶ Y)
    (f : T ⟶ sectionSpace (leftFibrationCotensorProjection p A) b) :
    uncurry (f ≫ (leftFibrationCotensorSectionsIso p b A).hom) =
      cotensorSectionFamilyEquiv p b A T f := by
  apply curry_injective
  rw [curry_uncurry]
  change f ≫ cotensorSectionTests p b A _ (𝟙 _) = cotensorSectionTests p b A T f
  rw [← cotensorSectionTests_parameter, Category.comp_id]

/-- Uncurrying the comparison at a parameterized strict probe composes its
product map with the same evaluation family as the chart's fat cone. -/
theorem relativeCotensorMappingIso_probe [Fibration p] (K T : SSet.{u}) (A : Over Y)
    (f : T ⟶ sliceEnrichedMapping A (strictCotensor p K).val) :
    (sliceSimplicialMappingHomEquiv A (fibrationObject p).val (K ⊗ T)
      (uncurry (f ≫ (relativeCotensorMappingIso p K A).hom))).left =
    lift ((A.left ◁ snd K T) ≫
      (sliceSimplicialMappingHomEquiv A (strictCotensor p K).val T f).left)
      (snd A.left (K ⊗ T) ≫ fst K T) ≫
      (sliceSimplicialMappingHomEquiv (strictCotensor p K).val (fibrationObject p).val K
        (strictCotensorFamily p K)).left := by
  rw [strictCotensorFamily_product]
  let E := relativeCotensorSectionIso p K
  let w := relativeCotensorSectionIso_projection p K
  let g : T ⟶ sectionSpace (cotensorBase p K) A.hom := f ≫ (sliceSimplicialSectionIso A (strictCotensor p K).val).inv
  let m := (sectionSpaceHomEquiv (cotensorBase p K) A.hom T g).val
  let s : T ⟶ sectionSpace (leftFibrationCotensorProjection p K) A.hom :=
    g ≫ sectionSpacePostcompose (cotensorBase p K)
      (leftFibrationCotensorProjection p K) E.hom w A.hom
  let iso := sliceSimplicialSectionIso A (Over.mk p)
  have comparison :
      f ≫ (relativeCotensorMappingIso p K A).hom =
        (s ≫ (leftFibrationCotensorSectionsIso p A.hom K).hom) ≫ (ihom K).map iso.hom := by
    simp only [relativeCotensorMappingIso, relativeCotensorSectionsIso, Iso.trans_hom,
      Iso.symm_hom, Functor.mapIso_hom, s, g, iso, Category.assoc]
    rfl
  change (sectionSpaceHomEquiv p A.hom (K ⊗ T)
    (uncurry (f ≫ (relativeCotensorMappingIso p K A).hom) ≫ iso.inv)).val = _
  rw [comparison, uncurry_natural_right, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    leftCotensorSections_uncurry, cotensorSectionFamilyEquiv_val]
  change (sectionParameterSwap K A.left T).inv ≫
    uncurry ((sectionSpaceHomEquiv (leftFibrationCotensorProjection p K) A.hom T
      (g ≫ sectionSpacePostcompose (cotensorBase p K)
        (leftFibrationCotensorProjection p K) E.hom w A.hom)).val ≫ cotensorFst p K) = _
  rw [sectionSpaceHomEquiv_comp_postcompose, Category.assoc, relativeCotensorSectionIso_fst,
    uncurry_natural_left]
  change _ = lift ((A.left ◁ snd K T) ≫ m) (snd A.left (K ⊗ T) ≫ fst K T) ≫ _
  rw [← Category.assoc, ← Category.assoc]
  congr 1


/-- Precomposition of strict probes, using restriction in the same section
space from which the relative cotensor comparison was constructed. -/
def strictProbePrecompose {A A' : Over Y} (k : A' ⟶ A) (B : Over Y) :
    sliceEnrichedMapping A B ⟶ sliceEnrichedMapping A' B :=
  (sliceSimplicialSectionIso A B).inv ≫ sectionSpaceRestriction k.left B.hom A.hom ≫
    (eqToIso (congrArg (sectionSpace B.hom) (Over.w k))).hom ≫
    (sliceSimplicialSectionIso A' B).hom

private theorem relativeCotensorSectionsIso_probePrecompose (K : SSet.{u}) {B B' : SSet.{u}}
    (b : B ⟶ Y) (i : B' ⟶ B) :
    sectionSpaceRestriction i (cotensorBase p K) b ≫ (relativeCotensorSectionsIso p K (i ≫ b)).hom =
      (relativeCotensorSectionsIso p K b).hom ≫ (ihom K).map (sectionSpaceRestriction i p b) := by
  simp only [relativeCotensorSectionsIso, Iso.trans_hom, Category.assoc]
  rw [← leftFibrationCotensorSectionsIso_restriction, ← Category.assoc, ← Category.assoc]
  congr 1
  let w := relativeCotensorSectionIso_projection p K
  change sectionSpaceRestriction i (cotensorBase p K) b ≫
      sectionSpacePostcompose _ _ (relativeCotensorSectionIso p K).hom w (i ≫ b) =
    sectionSpacePostcompose _ _ (relativeCotensorSectionIso p K).hom w b ≫
      sectionSpaceRestriction i (leftFibrationCotensorProjection p K) b
  let q := leftFibrationCotensorProjection p K
  let m := (relativeCotensorSectionIso p K).hom
  let R := sectionSpaceRestriction i (cotensorBase p K) b
  let M := sectionSpacePostcompose (cotensorBase p K) q m w b
  let S := sectionSpace (cotensorBase p K) b
  apply (sectionSpaceHomEquiv q (i ≫ b) S).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_postcompose, sectionSpaceHomEquiv_comp_restriction]
  have hR : (sectionSpaceHomEquiv (cotensorBase p K) (i ≫ b) S R).val =
      (i ▷ S) ≫ (sectionSpaceHomEquiv (cotensorBase p K) b S (𝟙 S)).val := by
    rw [← sectionSpaceHomEquiv_comp_restriction, Category.id_comp]
  have hM : (sectionSpaceHomEquiv q b S M).val =
      (sectionSpaceHomEquiv (cotensorBase p K) b S (𝟙 S)).val ≫ m := by
    have h := sectionSpaceHomEquiv_comp_postcompose (cotensorBase p K) q m w b (𝟙 S)
    rw [Category.id_comp] at h
    exact h
  change (sectionSpaceHomEquiv (cotensorBase p K) (i ≫ b) S R).val ≫ m =
      (i ▷ S) ≫ (sectionSpaceHomEquiv q b S M).val
  rw [hR, hM, Category.assoc]

/-- The strict comparison is natural in an arbitrary strict map of probes. -/
theorem relativeCotensorMappingIso_probe_naturality (K : SSet.{u})
    {A A' : Over Y} (k : A' ⟶ A) :
    strictProbePrecompose k (Over.mk (cotensorBase p K)) ≫ (relativeCotensorMappingIso p K A').hom =
      (relativeCotensorMappingIso p K A).hom ≫
        (ihom K).map (strictProbePrecompose k (Over.mk p)) := by
  obtain ⟨B, b, rfl⟩ := Over.mk_surjective A
  obtain ⟨B', b', rfl⟩ := Over.mk_surjective A'
  let i : B' ⟶ B := k.left
  have natural (b₁ : B' ⟶ Y) (e : i ≫ b = b₁) :
      strictProbePrecompose (Over.homMk i e) (Over.mk (cotensorBase p K)) ≫
          (relativeCotensorMappingIso p K (Over.mk b₁)).hom =
        (relativeCotensorMappingIso p K (Over.mk b)).hom ≫
          (ihom K).map (strictProbePrecompose (Over.homMk i e) (Over.mk p)) := by
    subst b₁
    have h (P : SSet.{u}) (a : P ⟶ Y) :
        strictProbePrecompose (Over.homMk i rfl :
            Over.mk (i ≫ b) ⟶ Over.mk b) (Over.mk a) =
          (sliceSimplicialSectionIso (Over.mk b) (Over.mk a)).inv ≫
            sectionSpaceRestriction i a b ≫
              (sliceSimplicialSectionIso (Over.mk (i ≫ b)) (Over.mk a)).hom := by
      unfold strictProbePrecompose
      change _ ≫ sectionSpaceRestriction i a b ≫
        eqToHom (show sectionSpace a (i ≫ b) = sectionSpace a (i ≫ b) by rfl) ≫ _ = _
      rw [eqToHom_refl, Category.id_comp]
    rw [h, h]
    simp only [relativeCotensorMappingIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
    have hc := relativeCotensorSectionsIso_probePrecompose p K b i
    change (sliceSimplicialSectionIso (Over.mk b) (Over.mk (cotensorBase p K))).inv ≫
        sectionSpaceRestriction i (cotensorBase p K) b ≫
          (relativeCotensorSectionsIso p K (i ≫ b)).hom ≫ _ =
      (sliceSimplicialSectionIso (Over.mk b) (Over.mk (cotensorBase p K))).inv ≫
        (relativeCotensorSectionsIso p K b).hom ≫ _
    rw [← Category.assoc (sectionSpaceRestriction _ _ _), hc, Category.assoc]
    congr 2
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id]
    exact (CategoryTheory.Functor.map_id (ihom K) _ ▸ Category.id_comp _).symm
  have hk : k = Over.homMk i (Over.w k) := Over.OverMorphism.ext rfl
  exact hk ▸ natural b' (Over.w k)


/-- Postcomposition by the actual shape restriction of normalized relative
cotensors, on the mapping simplicial set of the strict probe. -/
def strictCotensorMappingRestrict {A K : SSet.{u}} (a : A ⟶ K) (B : Over Y) :
    sliceEnrichedMapping B (Over.mk (cotensorBase p K)) ⟶
      sliceEnrichedMapping B (Over.mk (cotensorBase p A)) :=
  (sliceSimplicialSectionIso B (Over.mk (cotensorBase p K))).inv ≫
    sectionSpacePostcompose (cotensorBase p K) (cotensorBase p A) (relativeCotensorRestrict p a)
      (relativeCotensorRestrict_base p a) B.hom ≫
    (sliceSimplicialSectionIso B (Over.mk (cotensorBase p A))).hom

/-- The same probe comparison intertwines postcomposition by the literal
relative cotensor restriction with restriction in the exponential. -/
theorem relativeCotensorMappingIso_restrict {A K : SSet.{u}} (a : A ⟶ K) (B : Over Y) :
    strictCotensorMappingRestrict p a B ≫ (relativeCotensorMappingIso p A B).hom =
      (relativeCotensorMappingIso p K B).hom ≫ (pre a).app (sliceEnrichedMapping B (Over.mk p)) := by
  simp only [strictCotensorMappingRestrict, relativeCotensorMappingIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  have hr := relativeCotensorSectionsIso_restrict p a B.hom
  rw [← Category.assoc (sectionSpacePostcompose _ _ _ _ _), hr, Category.assoc]
  rw [← (pre a).naturality]

open scoped SimplicialUnstraightening in
/-- The same map is enriched composition with the strict evaluation family,
with the probe parameter first in the composition prism. -/
theorem relativeCotensorMappingIso_comp [Fibration p] (K T : SSet.{u}) (A : Over Y)
    (f : T ⟶ sliceEnrichedMapping A (strictCotensor p K).val) :
    uncurry (f ≫ (relativeCotensorMappingIso p K A).hom) =
      (β_ K T).hom ≫ (f ⊗ₘ strictCotensorFamily p K) ≫
        eComp SSet.{u} A (strictCotensor p K).val (fibrationObject p).val := by
  let C := (strictCotensor p K).val
  let B := (fibrationObject p).val
  let m := sliceSimplicialMappingHomEquiv A C T f
  let v := sliceSimplicialMappingHomEquiv C B K (strictCotensorFamily p K)
  let l := sliceSimplicialMappingHomEquiv A B (K ⊗ T)
    (uncurry (f ≫ (relativeCotensorMappingIso p K A).hom))
  have hl : l.left =
      lift ((A.left ◁ snd K T) ≫ m.left) (snd A.left (K ⊗ T) ≫ fst K T) ≫ v.left :=
    relativeCotensorMappingIso_probe p K T A f
  rw [← Equiv.symm_apply_apply (sliceSimplicialMappingHomEquiv A B (K ⊗ T))
    (uncurry (f ≫ (relativeCotensorMappingIso p K A).hom))]
  change (sliceSimplicialMappingHomEquiv A B (K ⊗ T)).symm l = _
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨k, t⟩
  apply Subtype.ext
  change (((sliceSimplicialMappingHomEquiv A B (K ⊗ T)).symm l).app n ⟨k, t⟩).val =
    (SliceParameterizedMap.comp (f.app n t) ((strictCotensorFamily p K).app n k)).val
  rw [sliceSimplicialMappingHomEquiv_symm_app]
  have ht : (f.app n t).val = (A.left ◁ SSet.yonedaEquiv.symm t) ≫ m.left := by
    rw [← sliceSimplicialMappingHomEquiv_symm_app A C m t, Equiv.symm_apply_apply]
  have hk : ((strictCotensorFamily p K).app n k).val =
      (C.left ◁ SSet.yonedaEquiv.symm k) ≫ v.left := by
    have h := sliceSimplicialMappingHomEquiv_symm_app
      (strictCotensor p K).val (fibrationObject p).val
      (sliceSimplicialMappingHomEquiv _ _ K (strictCotensorFamily p K)) k
    rwa [Equiv.symm_apply_apply] at h
  simp only [SliceParameterizedMap.comp, ht, hk, hl]
  rfl

end

end HigherToposTheory.RelativeHomotopyBoundary
