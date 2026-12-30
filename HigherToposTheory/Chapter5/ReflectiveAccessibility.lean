module

public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.RightFibrationLocalizations

/-!
# Accessibility of reflective subcategories with filtered-colimit-preserving inclusions

Let `L : P ⟶ D` be left adjoint to a fully faithful functor `G : D ⟶ P` which preserves small
`κ`-filtered colimits. If `P` is `κ`-accessible, then so is `D`
(`isKappaAccessibleQuasicategory_of_isQuasicategoryLeftAdjoint`).

This is the step of the proof of
[HTT Proposition 6.5.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=701) (printed p. 683)
which passes from the presheaves on compact open subsets to the sheaves:

* `G` reflects `κ`-compactness to `L`: the image under `L` of a `κ`-compact object is `κ`-compact,
  since its corepresented functor is that of the original object composed with `G`;
* every object `x` of `D` is equivalent to `L (G x)`, and `G x` is a small `κ`-filtered colimit of
  `κ`-compact objects in `P`, so `x` is the colimit of their images under `L`.

The small generating subcategory of `D` is a small model of the full subcategory of `D` spanned by
the images under `L` of the generators of `P`. It exists because `D` is locally small
(`locallySmall_of_isFullyFaithful`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
  IsWeaklyContractible
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- A quasicategory with a fully faithful functor to a locally small quasicategory is locally
small. -/
theorem locallySmall_of_isFullyFaithful {D P : SSet.{v}} [D.Quasicategory] [P.Quasicategory]
    {G : D ⟶ P} (hG : SimplicialMap.IsFullyFaithful G)
    (hP : ∀ x y : P _⦋0⦌, IsEssentiallySmallSpace.{w} (rightMappingSpace x y)) :
    ∀ x y : D _⦋0⦌, IsEssentiallySmallSpace.{w} (rightMappingSpace x y) := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap] at hG
  intro x y
  obtain ⟨r, hr, hr'⟩ := hG x y
  obtain ⟨K, hs, hk, g, hg⟩ := hP (G.app (op ⦋0⦌) x) (G.app (op ⦋0⦌) y)
  exact ⟨K, hs, hk, g ≫ r, simplicialGeometricWeakEquivalences.comp_mem _ _ hg
    (simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨_, hr', hr⟩)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Accessibility of reflective subcategories.** Let `L : P ⟶ D` be left adjoint to a fully
faithful functor `G : D ⟶ P` which preserves small `κ`-filtered colimits (in particular `D` has
them). If `P` is `κ`-accessible, then so is `D`. The generators of `D` are the images under `L` of
the generators of `P`. -/
theorem isKappaAccessibleQuasicategory_of_isQuasicategoryLeftAdjoint {P D : SSet.{u + 1}}
    [P.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}} {L : P ⟶ D} {G : D ⟶ P}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hGκ : IsSmallKappaContinuous.{u + 1, u, u} G κ)
    (hP : IsKappaAccessibleQuasicategory.{u + 1, u, u} P κ) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} D κ := by
  have hLocD := locallySmall_of_isFullyFaithful hG (locallySmall_of_isKappaAccessible hP)
  obtain ⟨-, B, hBq, hSmallB, f, -, hComp, hGen⟩ := hP
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  have hColD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ := hGκ.domain
  -- The images under `L` of the generators of `P` are `κ`-compact.
  let rep (b : B _⦋0⦌) : D _⦋0⦌ := L.app (op ⦋0⦌) (f.app (op ⦋0⦌) b)
  have hRepComp (b : B _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ (rep b) :=
    hAdj.isKappaCompactObject_image hGκ (hComp b)
  -- Form the full subcategory `F_small` on `Set.range rep`, and its replete closure `F_rep`.
  let S : Set (D _⦋0⦌) := Set.range rep
  let : Small.{u} S := small_range rep
  let P_small : ObjectProperty D.HomotopyCategory :=
    fun v ↦ SSet.HomotopyCategory.objEquiv v ∈ S
  let P_rep : ObjectProperty D.HomotopyCategory :=
    fun v ↦ ∃ b : B _⦋0⦌, Nonempty (v ≅ SSet.HomotopyCategory.mk (rep b))
  let F_small := fullSubcategory D P_small
  let F_rep := fullSubcategory D P_rep
  have hSmallF : IsEssentiallySmallQuasicategory.{u} F_small.toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall D).1 hLocD S inferInstance
  obtain ⟨Bτ, hSmallBτ, hBτq, eSmall, heSmall⟩ := hSmallF
  let : Bτ.Quasicategory := hBτq
  let : FunctorToTypes.Small.{u} Bτ := hSmallBτ
  let : InnerFibration F_small.ι := innerFibration_fullSubcategory_ι P_small
  let : InnerFibration F_rep.ι := innerFibration_fullSubcategory_ι P_rep
  let : F_small.toSSet.Quasicategory := quasicategory_of_innerFibration F_small.ι
  let : F_rep.toSSet.Quasicategory := quasicategory_of_innerFibration F_rep.ι
  have hLe : F_small ≤ F_rep := by
    intro d x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    intro v
    rcases hx v with ⟨b, hb⟩
    exact ⟨b, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hb.symm)⟩⟩
  let j : F_small.toSSet ⟶ F_rep.toSSet := Subcomplex.homOfLE hLe
  have hj_cat : categoricalEquivalences j := by
    rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
    refine ⟨⟨fun v ↦ ?_⟩, fun x y ↦ ?_⟩
    · let vX := SSet.HomotopyCategory.objEquiv v
      have hvProp : P_rep (SSet.HomotopyCategory.mk vX.val) :=
        (mem_fullSubcategory_obj_zero P_rep vX.val).1 vX.property
      obtain ⟨b, ⟨eV⟩⟩ := hvProp
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P_rep).ordinary
      let w : F_small.toSSet _⦋0⦌ :=
        ⟨rep b, (mem_fullSubcategory_obj_zero P_small (rep b)).2 ⟨b, rfl⟩⟩
      refine ⟨SSet.HomotopyCategory.mk w, ⟨?_⟩⟩
      have hEq1 : (SSet.mapHomotopyCategory F_rep.ι).obj
          ((SSet.mapHomotopyCategory j).obj (SSet.HomotopyCategory.mk w)) =
          SSet.HomotopyCategory.mk (rep b) := rfl
      have hEq2 : (SSet.mapHomotopyCategory F_rep.ι).obj v =
          SSet.HomotopyCategory.mk vX.val := by
        have hv' : v = SSet.HomotopyCategory.mk vX :=
          (SSet.HomotopyCategory.objEquiv.symm_apply_apply v).symm
        rw [hv']; rfl
      exact ff.preimageIso (eqToIso hEq1 ≪≫ eV.symm ≪≫ eqToIso hEq2.symm)
    · let mJ := LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y
      let mR := LeanFormalizations.Quasicategories.rightMappingSpaceMap F_rep.ι
        (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
      let mS := LeanFormalizations.Quasicategories.rightMappingSpaceMap F_small.ι x y
      have h1 : IsIso mS := isIso_rightMappingSpaceMap_fullSubcategory_ι P_small x y
      have h2 : IsIso mR := isIso_rightMappingSpaceMap_fullSubcategory_ι P_rep
        (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
      have hCompMap : mJ ≫ mR = mS := by
        dsimp only [mJ, mR, mS]
        exact (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp j F_rep.ι x y).symm
      have hJiso : IsIso mJ := by
        refine ⟨⟨mR ≫ inv mS, ?_, ?_⟩⟩
        · rw [← Category.assoc, hCompMap, IsIso.hom_inv_id]
        · apply (cancel_mono mR).1
          rw [Category.assoc, Category.assoc, hCompMap, IsIso.inv_hom_id, Category.comp_id,
            Category.id_comp]
      exact hasSimplicialHomotopyInverse_of_isIso mJ
  -- Composite equivalence `eRep : Bτ ⟶ F_rep` and fully faithful `fτ : Bτ ⟶ D`.
  let eRep : Bτ ⟶ F_rep.toSSet := eSmall ≫ j
  have heRep : categoricalEquivalences eRep :=
    categoricalEquivalences.comp_mem _ _ heSmall hj_cat
  let fτ : Bτ ⟶ D := eRep ≫ F_rep.ι
  have hfτ : SimplicialMap.IsFullyFaithful fτ := by
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    intro x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (eRep.app (op ⦋0⦌) x) (eRep.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (fτ.app (op ⦋0⦌) x) (fτ.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have h1 := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      eRep).1 heRep).2 x y
    have h2 : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap F_rep.ι
        (eRep.app (op ⦋0⦌) x) (eRep.app (op ⦋0⦌) y)) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι P_rep _ _
    have h1Iso : IsIso (toKanHomotopyCategory.{u + 1}.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap eRep x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Functor.map_comp]
    infer_instance
  have hCompτ (b : Bτ _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ (fτ.app (op ⦋0⦌) b) := by
    have hb : P_rep (SSet.HomotopyCategory.mk (fτ.app (op ⦋0⦌) b)) :=
      (mem_fullSubcategory_obj_zero P_rep _).1 (eRep.app (op ⦋0⦌) b).property
    obtain ⟨t, ⟨et⟩⟩ := hb
    exact (hRepComp t).of_iso et.symm
  -- Homotopy inverse `gRep : F_rep ⟶ Bτ` of `eRep`.
  obtain ⟨gRep, _, hgRep_eRep⟩ := (categoricalEquivalences_iff_exists_inverse eRep).1 heRep
  have hgRep_hom : AreHomotopic (gRep ≫ eRep) (𝟙 F_rep.toSSet) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgRep_eRep
  have hCounit : AreHomotopic (G ≫ L) (𝟙 D) := hAdj.areHomotopic_counit hG
  refine ⟨hColD, Bτ, inferInstance, inferInstance, fτ, hfτ, hCompτ, fun x ↦ ?_⟩
  -- Write `G x` as a small filtered colimit of generators, and apply `L`.
  obtain ⟨K, hK, hKfilt, d, c, hcbase, hccol, ⟨ec⟩⟩ := hGen (G.app (op ⦋0⦌) x)
  let : FunctorToTypes.Small.{u} K := hK
  have hcL : IsColimitDiagram (c ≫ L) := hAdj.isColimitDiagram_comp c hccol
  have hdL_mem (k : K _⦋0⦌) :
      P_rep (SSet.HomotopyCategory.mk ((d ≫ f ≫ L).app (op ⦋0⦌) k)) :=
    ⟨d.app (op ⦋0⦌) k, ⟨Iso.refl _⟩⟩
  let dF : K ⟶ F_rep.toSSet :=
    Subcomplex.lift (d ≫ f ≫ L) (by
      rintro n s ⟨y, rfl⟩
      rw [mem_fullSubcategory_obj]
      intro v
      have hNat := ConcreteCategory.congr_hom ((d ≫ f ≫ L).naturality v.op) y
      change P_rep (SSet.HomotopyCategory.mk (((d ≫ f ≫ L).app n ≫ D.map v.op) y))
      rw [← hNat]
      exact hdL_mem _)
  have hdF_ι : dF ≫ F_rep.ι = d ≫ f ≫ L := Subcomplex.lift_ι _ _
  let dB : K ⟶ Bτ := dF ≫ gRep
  obtain ⟨c', hc'base, hc'col⟩ := hColD.exists_colimit hKfilt (dB ≫ fτ)
  have hBaseHom : AreHomotopic (simplicialRightConeDiagram.app K ≫ c')
      (simplicialRightConeDiagram.app K ≫ (c ≫ L)) := by
    have hR : simplicialRightConeDiagram.app K ≫ (c ≫ L) = d ≫ f ≫ L := by
      rw [← Category.assoc, hcbase, Category.assoc]
    rw [hc'base, hR]
    change AreHomotopic (dF ≫ (gRep ≫ eRep) ≫ F_rep.ι) (d ≫ f ≫ L)
    rw [← hdF_ι]
    have h1 := (hgRep_hom.comp_right F_rep.ι).comp_left dF
    simpa only [Category.id_comp, Category.assoc] using h1
  obtain ⟨e'⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hc'col hcL hBaseHom
  -- The apex of `c ≫ L` is `L` of the apex of `c`, which is equivalent to `L (G x) ≃ x`.
  have eL : SSet.HomotopyCategory.mk (colimitConeApex (c ≫ L)) ≅
      SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) (G.app (op ⦋0⦌) x)) :=
    (SSet.mapHomotopyCategory L).mapIso ec
  obtain ⟨eGL⟩ := hCounit.nonempty_iso_app x
  exact ⟨K, inferInstance, hKfilt, dB, c', hc'base, hc'col, ⟨e' ≪≫ eL ≪≫ eGL⟩⟩

end

end HigherToposTheory
