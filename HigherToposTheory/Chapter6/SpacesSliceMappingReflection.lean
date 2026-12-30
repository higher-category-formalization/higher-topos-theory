module

public import HigherToposTheory.Chapter6.SpacesSliceChart
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SpacesSliceMappingModel
import all HigherToposTheory.Chapter6.KanSliceNerveAdjoints
import all HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.RealizationConnectivityCells

/-!
# Reflection of the strict slice mapping test in spaces (Hub #3459)

This is the converse of the Kan-model comparison used for HTT Corollary 6.5.1.14
(April 2017, printed p. 662). It compares final relative truncation to strict slice
mapping, not yet to connectivity defined by homotopy groups.
-/

public section

noncomputable section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
open Opposite SSet LeanFormalizations.Quasicategories
open HigherToposTheory.RealizationConnectivity HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.KanSliceBaseChange
open CartesianMonoidalCategory (fst lift toUnit)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H
local notation "ho" => SSet.HomotopyCategory.homMk

/-- A categorical equivalence preserves and reflects localization at the truncated objects. -/
theorem isTruncationUnit_map_iff_of_categoricalEquivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : categoricalEquivalences F) (k : ℤ)
    {x y : C _⦋0⦌} (e : Edge x y) :
    IsLocalizationMorphism (truncatedObjectProperty k D) (SSet.yonedaEquiv.symm (e.map F).edge) ↔
    IsLocalizationMorphism (truncatedObjectProperty k C) (SSet.yonedaEquiv.symm e.edge) := by
  refine ⟨fun he ↦ ?_, truncationUnit_map hF k e⟩
  have hEq := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).2 hF
  have hFF := ((SimplicialMap.isGeometricEquivalence_iff F).1 hEq).1
  rw [isLocalizationMorphism_iff_isIso_precompose_edge] at he ⊢
  refine ⟨(isTruncatedObject_iff_of_categoricalEquivalence hF y).1 he.1, fun z hz ↦ ?_⟩
  have hm := he.2 _ ((isTruncatedObject_iff_of_categoricalEquivalence hF z).2 hz)
  let := isIso_hMap_of_fullyFaithful F hFF x z
  change IsIso (preHom (eEdge e) (eVertex C z))
  apply (isIso_comp_right_iff _ (homotopyHomMap F (x := x) (y := z) rfl rfl)).1
  rw [show _ ≫ homotopyHomMap F (x := x) (y := z) rfl rfl = _ from preHom_map F e z]
  exact IsIso.comp_isIso' (isIso_hMap_of_fullyFaithful F hFF y z) hm

/-- An edge into a final vertex is a truncation unit if an isomorphic source has a truncation
unit into a final vertex. The comparison uses the ordinary terminal objects in `hC` to
identify the two precomposition maps in the geometric enrichment. -/
theorem isTruncationUnit_of_sourceIso_of_final {C : SSet.{u}} [C.Quasicategory]
    (k : ℤ) {x y x' y' : C _⦋0⦌} (e : Edge x y) (e' : Edge x' y')
    (i : HomotopyCategory.mk x' ≅ HomotopyCategory.mk x)
    (hy : IsTruncatedObject (-2) y) (hy' : IsTruncatedObject (-2) y')
    (he : IsLocalizationMorphism (truncatedObjectProperty k C) (SSet.yonedaEquiv.symm e.edge)) :
    IsLocalizationMorphism (truncatedObjectProperty k C) (SSet.yonedaEquiv.symm e'.edge) := by
  obtain ⟨ty⟩ := ((isTruncatedObject_neg_two_iff_isHFinal y).1 hy).isTerminal_homotopyCategory
  obtain ⟨ty'⟩ := ((isTruncatedObject_neg_two_iff_isHFinal y').1 hy').isTerminal_homotopyCategory
  let j := ty.uniqueUpToIso ty'
  have hj : ho e' = i.hom ≫ ho e ≫ j.hom := ty'.hom_ext _ _
  have heq : eEdge e' = (enrichedVertexIso i).hom ≫ eEdge e ≫ (enrichedVertexIso j).hom := by
    rw [eEdge_eq, eEdge_eq, hj]
    simp [enrichedVertexIso, Functor.map_comp]
  rw [isLocalizationMorphism_iff_isIso_precompose_edge] at he ⊢
  refine ⟨(isTruncatedObject_iff_of_iso j k).1 he.1, fun z hz ↦ ?_⟩
  let : IsIso (preHom (eEdge e) (eVertex C z)) := he.2 z hz
  let := isIso_preHom (enrichedVertexIso i).hom (eVertex C z)
  let := isIso_preHom (enrichedVertexIso j).hom (eVertex C z)
  change IsIso (preHom (eEdge e') (eVertex C z))
  rw [heq, eHomWhiskerRight_comp, eHomWhiskerRight_comp]
  infer_instance

namespace SpacesSliceMapping

attribute [local instance] kanQuillenModelCategory

private theorem isHomotopyTruncated_sliceHom_of_fibers {Y A X : SSet.{u}} (p : A ⟶ Y)
    [Fibration p] (b : X ⟶ Y) [Fibration b] (k : ℤ)
    (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated k (pullback p v)) :
    IsHomotopyTruncated k (sliceHom p b) := by
  let : (sliceEnrichedMapping (Over.mk b) (Over.mk p)).KanComplex :=
    kanSliceMappingKan Y (kanSliceObj b) (kanSliceObj p)
  let : (sliceHom p b).KanComplex := isFibrant_of_fibration (sliceHomIso p b).hom
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  let i := (boundary.{u} m).ι
  let h := sliceHomEquiv p b _ a
  let sq : CommSq h.val (X ◁ i) p (fst X (Δ[m] : SSet.{u}) ≫ b) := ⟨by
    rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    exact h.property⟩
  have hb (d : ℕ) (hd : k + 1 < (d : ℤ)) :=
    hasLiftingProperty_boundary_of_fibration_of_truncated_vertexFibers p hp d hd
  have hl : HasLiftingProperty (X ◁ i) p := by
    let : Mono (X ◁ i) := by
      apply (NatTrans.mono_iff_mono_app _).2
      intro d
      apply (mono_iff_injective _).2
      intro x y hxy
      change (x.1, x.2.val) = (y.1, y.2.val) at hxy
      injection hxy with h₁ h₂
      exact Prod.ext h₁ (Subtype.ext h₂)
    cases m with
    | zero =>
      have hall : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
        rw [SSet.rlp_monomorphisms]
        rintro _ _ _ ⟨d⟩
        exact hb d (by omega)
      exact hall _ (MorphismProperty.monomorphisms.infer_property _)
    | succ m =>
      refine hasLiftingProperty_of_surjective_through _ p m ?_ (fun d hd ↦ hb d (by omega))
      intro d hd z
      have hz : z.2 ∈ (boundary.{u} (m + 1)).obj (op ⦋d⦌) := by
        rw [boundary_obj_eq_univ d (m + 1) (by omega)]
        exact Set.mem_univ _
      exact ⟨(z.1, ⟨z.2, hz⟩), rfl⟩
  let : sq.HasLift := hl.sq_hasLift sq
  refine ⟨(sliceHomEquiv p b _).symm ⟨sq.lift, sq.fac_right⟩, ?_⟩
  apply (sliceHomEquiv p b _).injective
  apply Subtype.ext
  rw [sliceHomEquiv_naturality, Equiv.apply_symm_apply]
  exact sq.fac_left

/-- A Kan fibration with truncated vertex fibers gives a truncated object in the slice chart. -/
theorem isTruncatedObject_kanSlice_of_truncated_fibers {Y A : SSet.{u}} (p : A ⟶ Y)
    [Fibration p] (k : ℤ)
    (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated k (pullback p v)) :
    IsTruncatedObject k ((coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm
      (kanSliceObj p)) := by
  refine (isTruncatedObject_kanSlice_iff k _).2 fun d ↦ ?_
  let : Fibration d.val.hom := d.property
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (sliceHomIso p d.val.hom).hom) k).1
    (isHomotopyTruncated_sliceHom_of_fibers p d.val.hom k hp)

private theorem slicePrecomp_weak_of_isLocalizationMorphism_kanSliceUnit
    {Y Z A : SSet.{u}} (q : Z ⟶ Y) [Fibration q] (p : A ⟶ Y) [Fibration p] (k : ℤ)
    (h : IsLocalizationMorphism (truncatedObjectProperty k (nerve Y)) (kanSliceUnit q).val)
    (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated k (pullback p v)) :
    simplicialGeometricWeakEquivalences (slicePrecomp p q (𝟙 Y) q (Category.comp_id q)) := by
  unfold kanSliceUnit at h
  have hw := ((isLocalizationMorphism_coherentNerveEdgeOfPoint_iff
    (K := lifted.{u, u + 1} (KanSlice Y)) _ _).1 h).2 (kanSliceObj p)
      (isTruncatedObject_kanSlice_of_truncated_fibers p k hp)
  have he := lift_liftPoint_eComp (C := KanSlice Y) (b := kanSliceObj q) (c := kanSliceObj (𝟙 Y))
    (z := kanSliceObj p) (slicePoint (Over.homMk q : Over.mk q ⟶ Over.mk (𝟙 Y)))
  have hLift : simplicialGeometricWeakEquivalences _ := (he ▸ (show
      simplicialGeometricWeakEquivalences _ from hw))
  have hw' := (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, u + 1} _).1 hLift
  have hsq := slicePrecomp_sliceHomIso p q (𝟙 Y) q (Category.comp_id q)
  have hcomp := MorphismProperty.comp_mem _ _ _
    (simplicialGeometricWeakEquivalences.of_isIso (sliceHomIso p (𝟙 Y)).hom) hw'
  have hcomp' : simplicialGeometricWeakEquivalences (slicePrecomp p q (𝟙 Y) q
      (Category.comp_id q) ≫ (sliceHomIso p q).hom) := hsq.symm ▸ hcomp
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  exact MorphismProperty.of_postcomp _ _ _
    (simplicialGeometricWeakEquivalences.of_isIso (sliceHomIso p q).hom) hcomp'

/-- A final relative truncation of `spacesEdge f` implies the strict Kan slice mapping test. -/
theorem slicePrecomp_weak_of_hasFinalRelativeTruncation_spacesEdge
    {X Y A : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (k : ℤ)
    (h : HasFinalRelativeTruncation k (spacesEdge f)) (p : A ⟶ Y) [Fibration p]
    (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated k (pullback p v)) :
    simplicialGeometricWeakEquivalences (slicePrecomp p f (𝟙 Y) f (Category.comp_id f)) := by
  obtain ⟨Z, j, q, hq, hj, rfl, a, ha, ⟨i⟩⟩ := kanSliceChartAt_holds f
  let : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
  let E := edgeOfSimplicialMap (kanSliceUnit q).val
  have h0 : (kanSliceUnit q).val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm (kanSliceObj q) :=
    (edgeVertex_coherentNerveEdgeOfPoint _).1
  have h1 : (kanSliceUnit q).val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (coherentNerveVertexEquiv (lifted.{u, u + 1} (KanSlice Y))).symm (kanSliceObj (𝟙 Y)) :=
    (edgeVertex_coherentNerveEdgeOfPoint _).2
  have i' : SSet.HomotopyCategory.mk
      (a.app (op ⦋0⦌) ((kanSliceUnit q).val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ≅
      SSet.HomotopyCategory.mk (overcategoryVertex (spacesEdge (j ≫ q))) :=
    eqToIso (by rw [h0]) ≪≫ i.symm
  obtain ⟨t, ht, u, hu⟩ := h
  have hT : IsTruncatedObject (-2) (a.app (op ⦋0⦌)
      ((kanSliceUnit q).val.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
    rw [isTruncatedObject_iff_of_categoricalEquivalence ha, h1]
    exact isTruncatedObject_kanSlice_id Y (-2)
  have hE := (isTruncationUnit_map_iff_of_categoricalEquivalence ha k E).1
    (isTruncationUnit_of_sourceIso_of_final k u (E.map a) i' ht hT hu)
  have hE' : IsLocalizationMorphism (truncatedObjectProperty k (nerve Y)) (kanSliceUnit q).val := by
    simpa only [E, edgeOfSimplicialMap, Edge.mk_edge, Equiv.symm_apply_apply] using hE
  exact (slicePrecomp_self_iff_of_fac p j q hj).1
    (slicePrecomp_weak_of_isLocalizationMorphism_kanSliceUnit q p k hE' hp)

/-- The final-relative-truncation test in the space quasicategory is equivalent to the strict
mapping test over the actual target Kan complex. -/
theorem hasFinalRelativeTruncation_spacesEdge_iff {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] (f : X ⟶ Y) (k : ℤ) :
    HasFinalRelativeTruncation k (spacesEdge f) ↔
      ∀ {A : SSet.{u}} (p : A ⟶ Y) [Fibration p],
        (∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated k (pullback p v)) →
          simplicialGeometricWeakEquivalences (slicePrecomp p f (𝟙 Y) f (Category.comp_id f)) :=
  ⟨fun h {_} p _ hp ↦ slicePrecomp_weak_of_hasFinalRelativeTruncation_spacesEdge f k h p hp,
    hasFinalRelativeTruncation_spacesEdge f k⟩

end SpacesSliceMapping

end HigherToposTheory
