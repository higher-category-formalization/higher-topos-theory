module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.SaturatedArrowRetracts
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter5.WellOrderedDiagrams

import all HigherToposTheory.Chapter3.CovariantMappingSimplexComparisons
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.NecklaceCubes
import HigherToposTheory.Chapter5.FilteredContractible
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

import all LeanFormalizations.Quasicategories.PosetNerveSubsets
import LeanFormalizations.Quasicategories.SubdivisionRightCone

/-!
# Arrows inverted by a class of objects

Let `P` be a property of the objects of a quasicategory `C`. An arrow is inverted by `P` if
composition with it is an equivalence on the mapping spaces into the objects with the property `P`.
A `P`-localization is an arrow inverted by `P` whose target has the property `P`. The arrows
inverted by `P` form a strongly saturated class. Saturated classes, in particular strongly saturated
ones, are closed under transfinite composites.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u w

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}}

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "ho" => SSet.HomotopyCategory.homMk

open LocalEquivalences in
/-- The two forms of composition with an arrow `f` on the mapping spaces into `z`, by transport
along the right fibration `C_{/z} ⟶ C` and by composition in the enriched homotopy category, are
invertible at the same time. -/
theorem isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight [C.Quasicategory]
    (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (nativePrecomposition z f) ↔ IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge f))
      (ForgetEnrichment.of H (vtx C z))) := by
  have h₁ := isIso_map_edgePrecomp_iff_representableSectionRestriction f z
  rw [map_edgePrecomp_eq_eHomWhiskerRight] at h₁
  have h₂ := isIso_reverseEdgeTransport_iff_geometricRestriction
    (leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z))
    (rightFibrations_leftJoinExtensionsProjection _) f
  have hw : (simplicialOvercategoryIsoShared (SSet.const (X := Δ[0]) z)).hom ≫
      leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z) =
        simplicialOvercategoryProjection (SSet.const z) :=
    simplicialOvercategoryIsoShared_projection _
  have hr : rightFibrations (simplicialOvercategoryProjection
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection _)
  have h₃ := geometric_restrict_iff_of_right hr f (stdSimplex.δ (1 : Fin 2))
  have h₄ := geometric_sectionSpaceRestriction_iff_of_targetIso
    (simplicialOvercategoryIsoShared _) hw f (stdSimplex.δ (1 : Fin 2))
  have h₅ := h₂.trans (h₄.symm.trans h₃.symm)
  exact h₅.trans h₁.symm

set_option backward.isDefEq.respectTransparency false in
open LocalEquivalences in
/-- Invertibility of the represented edge is invertibility of precomposition on the
actual enriched Hom of the quasicategory. -/
theorem isEquivalenceEdge_representedEdge_iff_isIso_homotopyHomPrecompose {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (z : C _⦋0⦌) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) ↔
      IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
        (SimplicialMap.homotopyEnrichmentVertex C z)) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have step {a' b' : C _⦋0⦌} (e' : Edge a' b')
      (ha : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a')
      (hb : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b')
      (he' : (edgeOfSimplicialMap f).edge = e'.edge) :
      IsEquivalenceEdge (representedEdge z f) ↔ IsIso (homotopyHomPrecompose
        (homotopyEnrichmentEdge e') (SimplicialMap.homotopyEnrichmentVertex C z)) := by
    subst a' b'
    rw [← Edge.ext he', homotopyEnrichmentEdge_raw,
      ← isIso_nativePrecomposition_iff_representedEdge]
    exact isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight z f
  exact step e (edgeMap_source e) (edgeMap_target e) (Equiv.apply_symm_apply _ _)

open LocalEquivalences in
/-- The arrows of a quasicategory `C` that are inverted by all the objects with the property `P`:
composition with such an arrow is an equivalence on the mapping spaces into every object `z` with
the property `P`. -/
@[expose] def arrowsInvertedBy (P : ObjectProperty C.HomotopyCategory) :
    Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  {f | ∀ z : C _⦋0⦌, P (SSet.HomotopyCategory.mk z) → IsEquivalenceEdge (representedEdge z f)}

theorem arrowsInvertedBy_anti {P P' : ObjectProperty C.HomotopyCategory} (h : P ≤ P') :
    arrowsInvertedBy P' ⊆ arrowsInvertedBy P :=
  fun _ hf z hz ↦ hf z (h _ hz)

open LocalEquivalences in
/-- An arrow `f` is a `P`-localization if and only if its target has the property `P` and it is
inverted by all the objects with the property `P`. -/
theorem isLocalizationMorphism_iff_mem_arrowsInvertedBy [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsLocalizationMorphism P f ↔
      P (SSet.HomotopyCategory.mk (edgeTarget f)) ∧ f ∈ arrowsInvertedBy P := by
  rw [isLocalizationMorphism_iff]
  refine and_congr Iff.rfl (forall₂_congr fun z _ ↦ ?_)
  rw [← isIso_nativePrecomposition_iff_representedEdge]
  exact (isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight z f).symm

open LocalEquivalences in
/-- The arrows inverted by the objects with a property `P` form a strongly saturated class. -/
theorem isStronglySaturated_arrowsInvertedBy [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C)
    (P : ObjectProperty C.HomotopyCategory) :
    IsStronglySaturated.{u, w} (arrowsInvertedBy P) := by
  have h : arrowsInvertedBy P = {f | IsLocalEquivalence (arrowsInvertedBy P) f} :=
    Set.Subset.antisymm (fun f hf z hz ↦ hz f hf) fun f hf z hz ↦ hf z fun g hg ↦ hg z hz
  rw [h]
  exact isStronglySaturated_isLocalEquivalence (fun K hK p ↦ hC (K := K) p) _

/-! ### Transfinite composites -/

section Transfinite

variable (A : Type u) [LinearOrder A]

private def coeOrderIso : A ≃o CofinalLinearOrderGluing.belowTop (WithTop A) where
  toFun a := ⟨a, WithTop.coe_ne_top⟩
  invFun a := a.val.untop a.property
  left_inv _ := rfl
  right_inv _ := Subtype.ext (WithTop.coe_untop _ _)
  map_rel_iff' := WithTop.coe_le_coe

/-- The cone on the nerve of a linearly ordered set `A` is the nerve of `A` with a greatest element
added. -/
def nerveWithTopIso : simplicialRightCone (nerve A) ≅ nerve (WithTop A) :=
  simplicialJoinBifunctor.mapIso
      ((NecklaceCubes.nerveIsoOfOrderIso (coeOrderIso A)).prod (Iso.refl (Δ[0] : SSet.{u}))) ≪≫
    posetNerveRightConeIso (WithTop A)

/-- The inclusion of `A` in `A` with a greatest element added. -/
@[expose] def withTopCoe : A →o WithTop A := ⟨WithTop.some, WithTop.coe_mono⟩

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem inl_nerveWithTopIso :
    simplicialRightConeDiagram.app (nerve A) ≫ (nerveWithTopIso A).hom =
      nerveMap (withTopCoe A).monotone.functor := by
  let f := (NecklaceCubes.nerveIsoOfOrderIso (coeOrderIso A)).hom
  change simplicialJoinInl _ _ ≫ (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫ _) = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  refine (congrArg (f ≫ ·) (posetNerveRightConeIso_inl (WithTop A))).trans ?_
  exact nerve_hom_ext_of_vertices fun _ ↦ rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem inr_nerveWithTopIso :
    simplicialRightConePoint.app (nerve A) ≫ (nerveWithTopIso A).hom =
      nerveLEVertex (⊤ : WithTop A) := by
  let f := (NecklaceCubes.nerveIsoOfOrderIso (coeOrderIso A)).hom
  change simplicialJoinInr _ _ ≫ (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫ _) = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, nerveLEVertex_eq_const]
  exact posetNerveRightConeIso_inr (WithTop A)

variable {A} in
/-- The map `Δ[1] × N(A) ⟶ N(A)` which is constant at the least element of `A` at the vertex `0`
and the identity at the vertex `1`. -/
private def botHomotopy {A : Type u} [PartialOrder A] [OrderBot A] :
    (Δ[1] : SSet.{u}) ⊗ nerve A ⟶ nerve A where
  app d := ↾fun p ↦ (show Monotone fun i ↦
      if (((stdSimplex.isoNerve 1).hom.app d p.1).obj i).down = 0 then ⊥ else p.2.obj i from by
    intro i j hij
    have h : ((stdSimplex.isoNerve 1).hom.app d p.1).obj i ≤
        ((stdSimplex.isoNerve 1).hom.app d p.1).obj j :=
      leOfHom (((stdSimplex.isoNerve 1).hom.app d p.1).map (homOfLE hij))
    dsimp only
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact bot_le
    · rename_i h₂
      exact (h₁ (le_antisymm (h₂ ▸ h : _ ≤ (0 : Fin 2)) (Fin.zero_le _))).elim
    · exact leOfHom (p.2.map (homOfLE hij))).functor
  naturality _ _ _ := rfl

private theorem uncurry_edgeOfArrowVertex {X : SSet.{u}} (T : (Δ[1] : SSet.{u}) ⊗ X ⟶ C)
    (x : X _⦋0⦌) :
    edgeOfArrowVertex ((curry T).app (op ⦋0⦌) x) =
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const x) ≫ T := by
  unfold edgeOfArrowVertex
  rw [show SSet.yonedaEquiv.symm ((curry T).app (op ⦋0⦌) x) = SSet.const x ≫ curry T by
    rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero], uncurry_natural_left,
    uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const]

/-- Closure under transfinite composites uses only closure under small colimits of arrows. -/
private theorem nerveLEEdge_bot_top_mem_of_colimit [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hS : ∀ {K : SSet.{u}} {q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C},
      FunctorToTypes.Small.{w} K → IsColimitDiagram q →
      (∀ x : K _⦋0⦌,
        edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ∈ S) →
      edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S)
    {A : Type u} [LinearOrder A] [OrderBot A] [FunctorToTypes.Small.{w} (nerve A)]
    (G : nerve (WithTop A) ⟶ C) (hG : IsColimitDiagram ((nerveWithTopIso A).hom ≫ G))
    (h : ∀ a : A, nerveLEEdge (WithTop.coe_le_coe.2 (bot_le : ⊥ ≤ a)) ≫ G ∈ S) :
    nerveLEEdge (le_top : ((⊥ : A) : WithTop A) ≤ ⊤) ≫ G ∈ S := by
  let T : (Δ[1] : SSet.{u}) ⊗ nerve (WithTop A) ⟶ C := botHomotopy ≫ G
  let q : simplicialRightCone (nerve A) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    (nerveWithTopIso A).hom ≫ curry T
  have harrow (a : WithTop A) (x : (nerve (WithTop A)) _⦋0⦌) (hx : SSet.yonedaEquiv.symm x =
      nerveLEVertex a) : edgeOfArrowVertex ((curry T).app (op ⦋0⦌) x) =
        nerveLEEdge (show ((⊥ : A) : WithTop A) ≤ a from bot_le) ≫ G := by
    obtain rfl : x = SSet.yonedaEquiv (nerveLEVertex a) := by
      rw [← hx, Equiv.apply_symm_apply]
    rw [uncurry_edgeOfArrowVertex, ← Category.assoc]
    congr 1
    refine nerve_hom_ext_of_vertices fun x ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> rfl
  have hcurry (v : (Δ[1] : SSet.{u}) _⦋0⦌) : q ≫ evalAtVertex v C = (nerveWithTopIso A).hom ≫
      (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ botHomotopy) ≫ G := by
    rw [show q ≫ evalAtVertex v C = (nerveWithTopIso A).hom ≫ curry T ≫ evalAtVertex v C from
      Category.assoc _ _ _, comp_evalAtVertex, uncurry_curry, Category.assoc]
  have hval (v : (Δ[1] : SSet.{u}) _⦋0⦌) : IsColimitDiagram (q ≫ evalAtVertex v C) := by
    refine Eq.mpr (congrArg (IsColimitDiagram (K := nerve A)) (hcurry v)) ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · have e : CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          (𝟙 (nerve (WithTop A))) ≫ botHomotopy =
            SSet.const (SSet.yonedaEquiv (nerveLEVertex (⊥ : WithTop A))) :=
        nerve_hom_ext_of_vertices fun _ ↦ rfl
      have hA : IsFiltered (nerve A) := by
        refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun B hB ↦ ?_
        have := (hasCardinalLT_aleph0_iff B).1 hB
        obtain rfl | hne := B.eq_empty_or_nonempty
        · exact ⟨⊥, fun _ h ↦ h.elim⟩
        · obtain ⟨b, _, hb⟩ := Set.exists_max_image B id B.toFinite hne
          exact ⟨b, hb⟩
      change IsColimitDiagram (_ ≫ (CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (nerve (WithTop A))) ≫ botHomotopy) ≫ G)
      refine Eq.mpr (congrArg (IsColimitDiagram (K := nerve A))
        ((congrArg ((nerveWithTopIso A).hom ≫ ·)
          ((congrArg (· ≫ G) e).trans (SSet.const_comp _ _))).trans (SSet.comp_const _ _))) ?_
      exact isColimitDiagram_const_of_isWeaklyContractible hA.isWeaklyContractible _
    · have e : CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
          (𝟙 (nerve (WithTop A))) ≫ botHomotopy = 𝟙 _ :=
        nerve_hom_ext_of_vertices fun _ ↦ rfl
      change IsColimitDiagram (_ ≫ (CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (nerve (WithTop A))) ≫ botHomotopy) ≫ G)
      exact Eq.mpr (congrArg (IsColimitDiagram (K := nerve A)) (by rw [e, Category.id_comp])) hG
  have hq : IsColimitDiagram q :=
    (isColimitDiagram_functorSimplicialSet_iff q fun v ↦
      ⟨_, (Category.assoc _ _ _).symm, hval v⟩).2 hval
  have key := hS (K := nerve A) ‹_› hq fun x ↦ ?_
  · have e := harrow ⊤ ((nerveWithTopIso A).hom.app (op ⦋0⦌) (simplicialRightConeVertex _)) (by
      rw [← SSet.yonedaEquiv_symm_comp, simplicialRightConeVertex, Equiv.symm_apply_apply,
        inr_nerveWithTopIso])
    exact e ▸ key
  · let a : A := x.obj 0
    have hx : SSet.yonedaEquiv.symm x = nerveLEVertex a := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact ComposableArrows.ext₀ rfl
    have e := harrow a (((simplicialRightConeDiagram.app (nerve A) ≫
        (nerveWithTopIso A).hom).app (op ⦋0⦌) x)) (by
      rw [← SSet.yonedaEquiv_symm_comp, hx, inl_nerveWithTopIso, nerveLEVertex_nerveMap]
      rfl)
    exact (show edgeOfArrowVertex _ = _ from e) ▸ h a

/-- **Transfinite composites.** Let `S` be a saturated class of arrows of a quasicategory `C`, let
`A` be a linearly ordered set with least element `⊥`, and let `G` be a colimit cone on a diagram
indexed by `A`. If all the arrows of the diagram out of `⊥` belong to `S`, then so does the arrow
from the value at `⊥` to the colimit. -/
theorem IsSaturated.nerveLEEdge_bot_top_mem [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    {A : Type u} [LinearOrder A] [OrderBot A] [FunctorToTypes.Small.{w} (nerve A)]
    (G : nerve (WithTop A) ⟶ C) (hG : IsColimitDiagram ((nerveWithTopIso A).hom ≫ G))
    (h : ∀ a : A, nerveLEEdge (WithTop.coe_le_coe.2 (bot_le : ⊥ ≤ a)) ≫ G ∈ S) :
    nerveLEEdge (le_top : ((⊥ : A) : WithTop A) ≤ ⊤) ≫ G ∈ S :=
  nerveLEEdge_bot_top_mem_of_colimit hS.colimit G hG h

open LocalEquivalences in
/-- Strongly saturated classes of arrows are closed under transfinite composites; see
`IsSaturated.nerveLEEdge_bot_top_mem`. -/
theorem LocalEquivalences.IsStronglySaturated.nerveLEEdge_bot_top_mem [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsStronglySaturated.{u, w} S)
    {A : Type u} [LinearOrder A] [OrderBot A] [FunctorToTypes.Small.{w} (nerve A)]
    (G : nerve (WithTop A) ⟶ C) (hG : IsColimitDiagram ((nerveWithTopIso A).hom ≫ G))
    (h : ∀ a : A, nerveLEEdge (WithTop.coe_le_coe.2 (bot_le : ⊥ ≤ a)) ≫ G ∈ S) :
    nerveLEEdge (le_top : ((⊥ : A) : WithTop A) ≤ ⊤) ≫ G ∈ S :=
  nerveLEEdge_bot_top_mem_of_colimit hS.colimit G hG h

end Transfinite

end

end HigherToposTheory
