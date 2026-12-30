module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ZeroLeg
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VerticalSlice
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.CartesianOvercategories
import LeanFormalizations.Quasicategories.KappaRightExactUniverse

/-!
HTT 6.3.5.13 (b″), p. 626. Descend the slice presentation of the inverse
image of the prescribed augmentation from the universe of Cartesian sections.
For the shift see Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open ProperGeometricMorphisms EtaleSliceFibration

/-- The comparison of point slices lies over the original lifted base. -/
private theorem liftedPointSlice {A : SSet.{u + 1}} (y : A _⦋0⦌) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let U : Δ[0] ⟶ A := SSet.const y
    let U' : Δ[0] ⟶ L.obj A := SSet.const (ULift.up y)
    ∃ i : L.obj (simplicialOvercategory U) ≅ simplicialOvercategory U',
      i.hom ≫ simplicialOvercategoryProjection U' = L.map (simplicialOvercategoryProjection U) := by
  intro L U U'
  refine ⟨L.mapIso (simplicialOvercategoryIsoShared U) ≪≫
    uliftPointOvercategoryIso.{u + 1, u + 2} y ≪≫ (simplicialOvercategoryIsoShared U').symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← simplicialOvercategoryIsoShared_projection U', Iso.inv_hom_id_assoc,
    uliftPointOvercategoryIso_projection, ← L.map_comp, simplicialOvercategoryIsoShared_projection]

/-- Descend both the equivalence and the projection adjunction on the same slice. -/
private theorem descendSlice {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    (F : A ⟶ B) (hF : IsEtaleInverseImage (SSet.uliftFunctor.{u + 2, u + 1}.map F)) :
    SliceComparison F := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  obtain ⟨U', e', he', hp⟩ := hF
  let y : A _⦋0⦌ := (SSet.yonedaEquiv U').down
  have hU : U' = SSet.const (ULift.up y) := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const (SSet.yonedaEquiv U')).symm
  let U : Δ[0] ⟶ A := SSet.const y
  have : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
  have : (simplicialOvercategory U').Quasicategory := quasicategory_simplicialOvercategory U'
  have : (L.obj (simplicialOvercategory U)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hi : ∃ i : L.obj (simplicialOvercategory U) ≅ simplicialOvercategory U',
      i.hom ≫ simplicialOvercategoryProjection U' = L.map (simplicialOvercategoryProjection U) := by
    rw [hU]
    exact liftedPointSlice y
  obtain ⟨i, hi⟩ := hi
  obtain ⟨e, he⟩ := fullyFaithfulSSetULift.{u + 1, u + 2}.map_surjective (e' ≫ i.inv)
  refine ⟨U, e, F ≫ e, EtaleSliceFunctor.categoricalEquivalences_of_ulift_local e ?_,
    isQuasicategoryLeftAdjoint_of_uliftFunctor_map ?_, .refl _⟩
  · rw [he]
    exact categoricalEquivalences.comp_mem _ _ he' (categoricalEquivalences.of_isIso _)
  · apply hp.of_categoricalEquivalences (categoricalEquivalences.of_isIso i.hom)
      (categoricalEquivalences.id_mem (L.obj A))
    · rw [Category.comp_id, hi]
      exact .refl _
    · rw [L.map_comp, he, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.id_comp]
      exact .refl _

/-- Read the lifted inverse image on the given realization, including its augmentation. -/
private def LiftedZeroLeg (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})) : Prop :=
  let a := SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V)
  let b := rTopOpToLTop.{u}.app (op ⦋1⦌) (opObjEquiv.symm a)
  IsEtaleInverseImage (SSet.uliftFunctor.{u + 2, u + 1}.map (edgeInverseImage (Edge.mk' b)))

private theorem groupoidZeroLeg_of_lifted
    (hLift : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGroupoidObject (X ≫ rTopEt.{u}.ι) →
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V → LiftedZeroLeg V)
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    (hV : IsGeometricRealization (X ≫ rTopEt.{u}.ι) V) :
    SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V) ∈
      rTopEt.{u}.obj (op ⦋1⦌) := by
  refine groupoidZeroLeg ?_ X V hX hV
  intro Y W hY hW
  let a := SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ W)
  let b := rTopOpToLTop.{u}.app (op ⦋1⦌) (opObjEquiv.symm a)
  obtain ⟨hA, hB, _⟩ := (mem_LTop_edge_iff b.1).1 b.2
  have := hA.quasicategory_ambient
  have := hB.quasicategory_ambient
  exact descendSlice (edgeInverseImage (Edge.mk' b)) (hLift Y W hY hW)

/-- Carry the section U back along a homotopy inverse to the identification
of the base. The induced equivalence of slices transports the adjunction. -/
private theorem etaleOfSectionSlice {A B C : SSet.{u}} [A.Quasicategory] [C.Quasicategory]
    (F : A ⟶ B) (U : Δ[0] ⟶ C) (a : A ⟶ C) (b : B ⟶ simplicialOvercategory U)
    (p : C ⟶ simplicialOvercategory U)
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    (hp : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection U) p)
    (hw : AreHomotopic (F ≫ b) (a ≫ p)) :
    IsEtaleInverseImage F := by
  obtain ⟨r, hr₁, hr₂⟩ := (categoricalEquivalences_iff_exists_inverse a).1 ha
  have hr := (categoricalEquivalences_iff_exists_inverse r).2 ⟨a, hr₂, hr₁⟩
  let j := simplicialOvercategoryPostcomp U r
  have hj : categoricalEquivalences j :=
    categoricalEquivalences_simplicialOvercategoryPostcomp U r hr
  have := quasicategory_simplicialOvercategory U
  have := quasicategory_simplicialOvercategory (U ≫ r)
  obtain ⟨k, hk₁, hk₂⟩ := (categoricalEquivalences_iff_exists_inverse j).1 hj
  have hk := (categoricalEquivalences_iff_exists_inverse k).2 ⟨j, hk₂, hk₁⟩
  refine ⟨U ≫ r, b ≫ j, categoricalEquivalences.comp_mem _ _ hb hj, ?_⟩
  apply hp.of_categoricalEquivalences hk ha
  · have h₁ := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hk₂).symm.comp_right
      (simplicialOvercategoryProjection (U ≫ r) ≫ a)
    have h₂ := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr₂).comp_left
      (k ≫ simplicialOvercategoryProjection U)
    rw [Category.id_comp, ← Category.assoc (k ≫ j), Category.assoc k j,
      show j ≫ _ = _ from simplicialOvercategoryPostcomp_projection U r] at h₁
    rw [Category.comp_id] at h₂
    exact h₁.trans (by simpa only [Category.assoc] using h₂)
  · have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hk₁).comp_left (F ≫ b)
    rw [Category.comp_id] at h
    simpa only [Category.assoc] using h.trans hw

/-- The data used on p. 626, with C the large category of Cartesian sections
and U the section obtained from the shift of the final section. -/
private def SectionSlicePresentation {A B : SSet.{u}} (F : A ⟶ B) : Prop :=
  ∃ (C : SSet.{u}) (_ : C.Quasicategory) (U : Δ[0] ⟶ C)
    (a : A ⟶ C) (b : B ⟶ simplicialOvercategory U) (p : C ⟶ simplicialOvercategory U),
    categoricalEquivalences a ∧ categoricalEquivalences b ∧
    IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection U) p ∧
    AreHomotopic (F ≫ b) (a ≫ p)

private def ZeroSectionPresentation
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})) : Prop :=
  let a := SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V)
  let b := rTopOpToLTop.{u}.app (op ⦋1⦌) (opObjEquiv.symm a)
  SectionSlicePresentation (SSet.uliftFunctor.{u + 2, u + 1}.map (edgeInverseImage (Edge.mk' b)))

private theorem liftedZeroLeg_of_sectionPresentation
    {V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})}
    (h : ZeroSectionPresentation V) : LiftedZeroLeg V := by
  let x := SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V)
  let y := rTopOpToLTop.{u}.app (op ⦋1⦌) (opObjEquiv.symm x)
  obtain ⟨hA, _, _⟩ := (mem_LTop_edge_iff y.1).1 y.2
  have := (quasicategory_ulift_iff.{u + 1, u + 2} _).2 hA.quasicategory_ambient
  obtain ⟨C, hC, U, a, b, p, ha, hb, hp, hw⟩ := h
  exact etaleOfSectionSlice (SSet.uliftFunctor.{u + 2, u + 1}.map (edgeInverseImage (Edge.mk' y)))
    U a b p ha hb hp hw

/-- The groupoid input to the coequalizer reduction, conditional only on
the compatible section presentation of the supplied realization. -/
private theorem groupoidZeroLeg_of_sectionPresentation
    (hSections : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGroupoidObject (X ≫ rTopEt.{u}.ι) →
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V → ZeroSectionPresentation V)
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    (hV : IsGeometricRealization (X ≫ rTopEt.{u}.ι) V) :
    SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V) ∈
      rTopEt.{u}.obj (op ⦋1⦌) :=
  groupoidZeroLeg_of_lifted (fun Y W hY hW ↦
    liftedZeroLeg_of_sectionPresentation (hSections Y W hY hW)) X V hX hV

end HigherToposTheory
