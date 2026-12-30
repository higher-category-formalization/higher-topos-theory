module

public import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
public import HigherToposTheory.Chapter6.SlicePullbacks
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import all HigherToposTheory.Chapter1.SimplicialGeometricOrdinaryAction
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.LowKanTruncation
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all LeanFormalizations.Quasicategories.EnrichedEquivalence
import all LeanFormalizations.Quasicategories.PointOvercategoryFinal
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Trivial homotopy groups from factorizations through the base point

Let `x` be an object of a quasicategory `C` and let `ev : x ^ Sⁿ → x` be the evaluation at the
base point of a sphere cotensor. By
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676)
(April 9, 2017, printed p. 658) the homotopy group of `x` in degree `n` is trivial when the
`0`-truncation of `ev` in the slice `C/x` is a final object. This file gives a criterion that only
involves homotopy classes of maps: it suffices that every map from `ev` to a `0`-truncated object of
`C/x` factors through the map from `ev` to the identity of `x`. Maps out of the identity are then
determined by their composite with that map, because the constant spheres give a section of `ev`.

## Main results

- `hasTrivialHomotopyGroup_of_forall_exists_comp_eq`: the criterion.
- `isIso_homotopyHomPrecompose_iff_bijective`: into a `0`-truncated object, the actual enriched
  precomposition is invertible precisely when precomposition on homotopy-category hom sets is
  bijective.
- `isLocalizationMorphism_zero_of_bijective`: an edge `a → b` to a `0`-truncated object exhibits
  `b` as a `0`-truncation of `a` as soon as it induces bijections on homotopy classes of maps into
  `0`-truncated objects. Mapping spaces into `0`-truncated objects are discrete, so this is the
  condition of HTT Definition 5.2.7.6 for `0`-truncated objects.
- `isIso_map_of_bijective_mapπ₀`: a map of `0`-truncated Kan complexes which is bijective on path
  components is an isomorphism in the homotopy category of spaces.
- `isFinal_overcategoryVertex_id`: the identity is a final object of the slice.
- `exists_monomorphism_of_isTruncatedObject`: with pullbacks and a final object `t`, a map
  `ψ : w ⟶ z` to a `0`-truncated object gives a monomorphism `M ⟶ w` through which a given
  `t ⟶ w` factors, and which is an equivalence only if `ψ` factors through `w ⟶ t`.
- `hasTrivialHomotopyGroup_of_forall_isIso`: the criterion in terms of monomorphisms into `ev`
  through which the diagonal factors.

The converse of the criterion is `HasTrivialHomotopyGroup.bijective_sphereEvaluation_comp` for
quasicategories with pullbacks and a final object.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal toKanHomotopyCategory arrowEndpoint
  arrowVertexOfEdge arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one
  homMk_evaluatedEdge_arrowVertexOfEdge exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory

/-- A map of `0`-truncated Kan complexes which is bijective on path components becomes an
isomorphism in the homotopy category of spaces. -/
theorem isIso_map_of_bijective_mapπ₀ {K L : SSet.{u}} [K.KanComplex] [L.KanComplex]
    (hK : IsHomotopyTruncated 0 K) (hL : IsHomotopyTruncated 0 L) {m : K ⟶ L}
    (hm : Function.Bijective (mapπ₀ m)) : IsIso ((Q).map m) := by
  have label (X : SSet.{u}) [X.KanComplex] (hX : IsHomotopyTruncated 0 X) :
      IsIso ((Q).map (componentLabel X)) :=
    Localization.inverts Q simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (isHomotopyTruncated_zero_iff_componentLabel.1 hX))
  let e : π₀ K ≅ π₀ L := (Equiv.ofBijective _ hm).toIso
  have nat : m ≫ componentLabel L =
      componentLabel K ≫ ((Functor.const SimplexCategoryᵒᵖ).mapIso e).hom := by
    ext n σ
    change π₀.mk (L.map (⦋0⦌.const n.unop 0).op (m.app n σ)) =
      mapπ₀ m (π₀.mk (K.map (⦋0⦌.const n.unop 0).op σ))
    rw [mapπ₀_mk]
    exact congrArg π₀.mk (ConcreteCategory.congr_hom (m.naturality (⦋0⦌.const n.unop 0).op) σ).symm
  have := label K hK
  have := label L hL
  have h : IsIso ((Q).map m ≫ (Q).map (componentLabel L)) := by
    rw [← Functor.map_comp, nat, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((Q).map (componentLabel L))

/-- Points of a localized simplicial set are its path components. -/
private def unitPointComponentsEquiv (X : SSet.{u}) : π₀ X ≃ (𝟙_ H ⟶ (Q).obj X) :=
  (localizedSimplexEquiv Q ⦋0⦌ X).trans (simplicialGeometricUnitPointEquiv X)

private theorem unitPointComponentsEquiv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (c : π₀ X) :
    unitPointComponentsEquiv Y (mapπ₀ f c) = unitPointComponentsEquiv X c ≫ (Q).map f := by
  simp only [unitPointComponentsEquiv, Equiv.trans_apply, localizedSimplexEquiv_naturality,
    unitPointEquiv_postcomp]

private theorem bijective_comp_iff_of_iso {A B A' B' : H} (f : A ⟶ B) (f' : A' ⟶ B')
    (i : A ≅ A') (j : B ≅ B') (w : f ≫ j.hom = i.hom ≫ f') :
    Function.Bijective (fun p : 𝟙_ H ⟶ A ↦ p ≫ f) ↔
      Function.Bijective (fun p : 𝟙_ H ⟶ A' ↦ p ≫ f') := by
  have heq : (fun p : 𝟙_ H ⟶ A ↦ p ≫ f) =
      (fun q ↦ q ≫ j.inv) ∘ (fun p : 𝟙_ H ⟶ A' ↦ p ≫ f') ∘ (fun p ↦ p ≫ i.hom) := by
    funext p
    simp only [Function.comp_apply, Category.assoc, ← w, Iso.hom_inv_id, Category.comp_id]
  let ei : (𝟙_ H ⟶ A) ≃ (𝟙_ H ⟶ A') := (Iso.homCongr (Iso.refl _) i)
  let ej : (𝟙_ H ⟶ B') ≃ (𝟙_ H ⟶ B) := (Iso.homCongr (Iso.refl _) j.symm)
  have hi : (fun p ↦ p ≫ i.hom) = ei := by
    funext p; simp [ei, Iso.homCongr_apply]
  have hj : (fun q ↦ q ≫ j.inv) = ej := by
    funext p; simp [ej, Iso.homCongr_apply]
  rw [heq, hi, hj]
  exact ⟨fun h ↦ (ej.bijective.of_comp_iff' _).1 ((ei.bijective.of_comp_iff _).1 h),
    fun h ↦ ej.bijective.comp (h.comp ei.bijective)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Composition on homotopy classes is conjugate to the map on points of the geometric Hom
object given by enriched precomposition. -/
private theorem bijective_points_homotopyHomPrecompose_iff {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (z : C _⦋0⦌) :
    Function.Bijective (fun p : 𝟙_ H ⟶ (SimplicialMap.homotopyEnrichmentVertex C b ⟶[H]
      SimplicialMap.homotopyEnrichmentVertex C z) ↦ p ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e)
          (SimplicialMap.homotopyEnrichmentVertex C z)) ↔
      Function.Bijective (fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s) := by
  let conj (x : C _⦋0⦌) : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk z) ≃
      (eVertex C x ⟶ eVertex C z) :=
    (hoToForgetEnrichmentFF C).homEquiv.trans
      (Iso.homCongr (eqToIso (hoToForgetEnrichment_obj x)) (eqToIso (hoToForgetEnrichment_obj z)))
  have hconj (s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z) :
      conj a (homMk e ≫ s) = eEdge e ≫ conj b s := by
    rw [eEdge_eq]
    simp [conj, Functor.FullyFaithful.homEquiv]
  have hE : (fun k : eVertex C b ⟶ eVertex C z ↦ eEdge e ≫ k) =
      conj a ∘ (fun s ↦ homMk e ≫ s) ∘ (conj b).symm := by
    funext k
    simp only [Function.comp_apply, hconj, Equiv.apply_symm_apply]
  have hφ : (fun p : 𝟙_ H ⟶ (SimplicialMap.homotopyEnrichmentVertex C b ⟶[H]
      SimplicialMap.homotopyEnrichmentVertex C z) ↦ p ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e) (SimplicialMap.homotopyEnrichmentVertex C z)) =
      (eHomEquiv H) ∘ (fun k ↦ eEdge e ≫ k) ∘ (eHomEquiv H).symm := by
    funext p
    simp only [Function.comp_apply]
    rw [← LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp, Equiv.apply_symm_apply]
    rfl
  rw [hφ]
  have h₁ : Function.Bijective ((eHomEquiv H) ∘ (fun k : eVertex C b ⟶ eVertex C z ↦ eEdge e ≫ k) ∘
      (eHomEquiv H).symm) ↔ Function.Bijective (fun k : eVertex C b ⟶ eVertex C z ↦ eEdge e ≫ k) :=
    ((eHomEquiv H).bijective.of_comp_iff' _).trans ((eHomEquiv H).symm.bijective.of_comp_iff _)
  exact h₁.trans ((Iff.of_eq (congrArg Function.Bijective hE)).trans
    (((conj a).bijective.of_comp_iff' _).trans ((conj b).symm.bijective.of_comp_iff _)))

set_option backward.isDefEq.respectTransparency false in
/-- Let `e : a ⟶ b` be an edge of a quasicategory and `z` a `0`-truncated object. If composition
with `e` is a bijection on homotopy classes of maps into `z`, then it is an equivalence of mapping
spaces into `z`. -/
private theorem isIso_homotopyHomPrecompose_of_bijective {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) {z : C _⦋0⦌} (hz : IsTruncatedObject 0 z)
    (h : Function.Bijective
      fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex C z)) := by
  let φ := homotopyHomPrecompose (homotopyEnrichmentEdge e)
    (SimplicialMap.homotopyEnrichmentVertex C z)
  have hφ := (bijective_points_homotopyHomPrecompose_iff e z).2 h
  -- Pass to the opposite quasicategory, where precomposition is an actual simplicial map.
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let z' := SSet.opObjEquiv.symm z
  let m := LeanFormalizations.Quasicategories.rightMappingSpacePostcompose z' (opEdge e)
  have hpost := rightMappingSpaceHomotopyIso_postcompose z' (opEdge e)
  have k := geometricHomOppositeIso_postcompose (c := z) (homotopyEnrichmentEdge (opEdge e))
  rw [geometricHomOppositeIso_edge] at k
  have w : (Q).map m ≫ ((rightMappingSpaceHomotopyIso z' _) ≪≫ geometricHomOppositeIso a z).hom =
      ((rightMappingSpaceHomotopyIso z' _) ≪≫ geometricHomOppositeIso b z).hom ≫ φ := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hpost, k]
  have hm : Function.Bijective (mapπ₀ m) := by
    have h₁ := (bijective_comp_iff_of_iso _ _ _ _ w).2 hφ
    have heq : mapπ₀ m = (unitPointComponentsEquiv _).symm ∘ (fun p ↦ p ≫ (Q).map m) ∘
        unitPointComponentsEquiv _ := by
      funext c
      simp only [Function.comp_apply, ← unitPointComponentsEquiv_naturality, Equiv.symm_apply_apply]
    rw [heq]
    exact (unitPointComponentsEquiv _).symm.bijective.comp
      (h₁.comp (unitPointComponentsEquiv _).bijective)
  have htrunc (x : C _⦋0⦌) : IsHomotopyTruncated 0
      (LeanFormalizations.Quasicategories.rightMappingSpace z' (SSet.opObjEquiv.symm x)) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso (X := C.op) _ _).hom)
        0).1 ((isHomotopyTruncated_rightMappingSpace_op_iff x z 0).2 (hz x))
  let : (LeanFormalizations.Quasicategories.rightMappingSpace z'
    (SSet.opObjEquiv.symm b)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace z'
    (SSet.opObjEquiv.symm a)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have := isIso_map_of_bijective_mapπ₀ (htrunc b) (htrunc a) hm
  let i := (rightMappingSpaceHomotopyIso z' _) ≪≫ geometricHomOppositeIso b z
  have : IsIso (i.hom ≫ φ) := by
    rw [← w]
    infer_instance
  exact IsIso.of_isIso_comp_left i.hom φ

/-- Precomposition on mapping spaces into a `0`-truncated object is invertible exactly when
precomposition on homotopy classes of maps is bijective. -/
theorem isIso_homotopyHomPrecompose_iff_bijective {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) {z : C _⦋0⦌} (hz : IsTruncatedObject 0 z) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex C z)) ↔
      Function.Bijective (fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s) := by
  constructor
  · intro h
    apply (bijective_points_homotopyHomPrecompose_iff e z).1
    let f := homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex C z)
    let : IsIso f := h
    let E := (Iso.refl (𝟙_ H)).homCongr (asIso f)
    change Function.Bijective (fun p : 𝟙_ H ⟶ _ ↦ p ≫ f)
    have hE : (fun p : 𝟙_ H ⟶ _ ↦ p ≫ f) = E := by
      funext p
      simp [E, Iso.homCongr_apply]
    rw [hE]
    exact E.bijective
  · exact isIso_homotopyHomPrecompose_of_bijective e hz

/-- **Localization at `0`-truncated objects from homotopy classes.** Let `e : a ⟶ b` be an edge of a
quasicategory with `b` a `0`-truncated object. If for every `0`-truncated object `z` composition
with `e` is a bijection from the homotopy classes of maps `b ⟶ z` to those of maps `a ⟶ z`, then
`e` exhibits `b` as a `0`-truncation of `a`. -/
theorem isLocalizationMorphism_zero_of_bijective {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (hb : IsTruncatedObject 0 b)
    (h : ∀ z : C _⦋0⦌, IsTruncatedObject 0 z → Function.Bijective
      fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s) :
    IsLocalizationMorphism (truncatedObjectProperty 0 C) (SSet.yonedaEquiv.symm e.edge) :=
  (isLocalizationMorphism_iff_isIso_precompose_edge _ e).2
    ⟨hb, fun z hz ↦ isIso_homotopyHomPrecompose_of_bijective e hz (h z hz)⟩

/-- The identity of `x` is a final object of the slice over `x`. -/
theorem isFinal_overcategoryVertex_id {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (overcategoryVertex (Edge.id x)) := by
  have hid : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  have h : sharedOvercategoryVertex (Edge.id x) =
      LeanFormalizations.Quasicategories.pointOvercategoryIdentity x := by
    rw [sharedOvercategoryVertex, LeanFormalizations.Quasicategories.pointOvercategoryIdentity]
    congr 2
    rw [hid, SSet.comp_const]
  rw [overcategoryVertex, h]
  exact (LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity x).map_iso
    (simplicialOvercategoryIsoShared _).symm

/-- **Trivial homotopy groups from factorizations through the base point.** Let `x` be an object
of a quasicategory and let `ev : a ⟶ x` be the evaluation at the base point of a cotensor
`a = x ^ Sⁿ`, given by a limit cone `q`. Suppose that, in the slice over `x`, every map from `ev` to
a `0`-truncated object factors through the map from `ev` to the identity of `x`. Then the homotopy
group of `x` in degree `n` is trivial: the identity of `x` is a `0`-truncation of `ev`. -/
theorem hasTrivialHomotopyGroup_of_forall_exists_comp_eq {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {a : C _⦋0⦌} {ev : Edge a x}
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q)
    (h : ∀ z : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      IsTruncatedObject 0 z →
        ∀ ψ : HomotopyCategory.mk (overcategoryVertex ev) ⟶ HomotopyCategory.mk z,
          ∃ χ : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶ HomotopyCategory.mk z,
            ∀ u : HomotopyCategory.mk (overcategoryVertex ev) ⟶
              HomotopyCategory.mk (overcategoryVertex (Edge.id x)), u ≫ χ = ψ) :
    HasTrivialHomotopyGroup x n := by
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  have hfin := isFinal_overcategoryVertex_id x
  have ht : IsTruncatedObject (-2) (overcategoryVertex (Edge.id x)) :=
    (isTruncatedObject_neg_two_iff_isFinal _).2 hfin
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 ht).isTerminal_homotopyCategory
  obtain ⟨u, hu₁, hu₀⟩ := hfin.exists_hom (overcategoryVertex ev)
  let u' : Edge (overcategoryVertex ev) (overcategoryVertex (Edge.id x)) := Edge.mk u hu₁ hu₀
  -- The constant spheres give a map from the identity of `x` to `ev`.
  obtain ⟨k⟩ := nonempty_evaluation_hom (ev := Edge.id x) (SSet.comp_const _ x) hq hlim (by
    rw [SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]) hev
  have hk : k ≫ homMk u' = 𝟙 _ := hterm.hom_ext _ _
  refine ⟨q, hq, hlim, a, ev, hev, _, ht, u', isLocalizationMorphism_zero_of_bijective u'
    (ht.mono (by norm_num)) fun z hz ↦ ⟨fun χ χ' hχ ↦ ?_, fun ψ ↦ ?_⟩⟩
  · dsimp only at hχ
    rw [← Category.id_comp χ, ← hk, Category.assoc, hχ, reassoc_of% hk]
  · obtain ⟨χ, hχ⟩ := h z hz ψ
    exact ⟨χ, hχ _⟩

/-! ### Equalizing with the base point by a monomorphism -/

/-- **Factorizations through a final object from a monomorphism.** Let `D` be a quasicategory with
pullbacks and a final object `t`, let `k : t ⟶ w` and `ψ : w ⟶ z` with `z` a `0`-truncated object.
The pullback `m : M ⟶ w` of `k ≫ ψ : t ⟶ z` along `ψ` is a monomorphism through which `k` factors.
If `m` is an equivalence, then `ψ` factors through `w ⟶ t`: `u ≫ k ≫ ψ = ψ` for every
`u : w ⟶ t`. -/
theorem exists_monomorphism_of_isTruncatedObject {D : SSet.{u}} [D.Quasicategory]
    (hD : IsCartesianFibration (arrowEndpoint D 1)) {t w z : D _⦋0⦌} (ht : IsFinal D t)
    (hz : IsTruncatedObject 0 z) (k : HomotopyCategory.mk t ⟶ HomotopyCategory.mk w)
    (ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk z) :
    ∃ (M : D _⦋0⦌) (m : Edge M w) (s : HomotopyCategory.mk t ⟶ HomotopyCategory.mk M),
      IsTruncatedMorphism (-1) m ∧ s ≫ homMk m = k ∧
        (IsIso (homMk m) → ∀ u : HomotopyCategory.mk w ⟶ HomotopyCategory.mk t, u ≫ k ≫ ψ = ψ) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Edge t z, homMk σ = k ≫ ψ :=
    exists_edge_of_homotopyCategory_hom (k ≫ ψ)
  obtain ⟨ψe, hψe⟩ : ∃ ψe : Edge w z, homMk ψe = ψ := exists_edge_of_homotopyCategory_hom ψ
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  -- The pullback square, as a Cartesian edge of the arrow quasicategory.
  obtain ⟨s, v, F, hF, hs, hv₀, hv₁, hσv, hψF⟩ : ∃ (s v : ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌)
      (F : Edge s v), IsCartesianEdge (arrowEndpoint D 1) (SSet.yonedaEquiv.symm F.edge) ∧
        (arrowEndpoint D 1).app _ s = w ∧ (arrowEndpoint D 0).app _ v = t ∧
          (arrowEndpoint D 1).app _ v = z ∧ (evaluatedEdge v).edge = σ.edge ∧
          (F.map (arrowEndpoint D 1)).edge = ψe.edge := by
    let v := arrowVertexOfEdge σ
    have hv₁ : (arrowEndpoint D 1).app _ v = z := arrowVertexOfEdge_endpoint_one σ
    obtain ⟨F, hF₀, hF₁, hF⟩ := hD.2 (SSet.yonedaEquiv.symm ψe.edge) (SSet.const v) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, ψe.tgt_eq, hv₁])
    have hFv : ((ihom (Δ[1] : SSet.{u})).obj D).δ 0 (SSet.yonedaEquiv F) = v := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hF₀, SSet.yonedaEquiv_const]
    refine ⟨_, v, Edge.mk (SSet.yonedaEquiv F) rfl hFv, ?_, ?_, arrowVertexOfEdge_endpoint_zero _,
      hv₁, LeanFormalizations.Quasicategories.evaluatedEdge_arrowVertexOfEdge_edge σ, ?_⟩
    · change IsCartesianEdge _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv F))
      rwa [Equiv.symm_apply_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hF₁,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ψe.src_eq]
    · change SSet.yonedaEquiv (F ≫ arrowEndpoint D 1) = ψe.edge
      rw [hF₁, Equiv.apply_symm_apply]
  subst hs hv₀ hv₁
  have hσ' : evaluatedEdge v = σ := Edge.ext hσv
  have hψ' : F.map (arrowEndpoint D 1) = ψe := Edge.ext hψF
  let m := arrowVertexEdge s
  have hm : homMk m = arr s := by
    change homMk (arrowVertexEdge s) = _
    rw [arrowVertexEdge_eq_evaluatedEdge]
  -- The pullback of a monomorphism is a monomorphism.
  have hv : IsTruncatedMorphism (-1) (arrowVertexEdge v) := by
    rw [arrowVertexEdge_eq_evaluatedEdge, hσ']
    exact isTruncatedMorphism_neg_one_of_isFinal ht hz σ
  have hmono := ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
    hF).isTruncatedMorphism_of_pullback (k := -1) (by rwa [edgeMap_target F])
  rw [edgeMap_source F] at hmono
  -- The square commutes in the homotopy category.
  have hsq : homMk m ≫ ψ = homMk (F.map (arrowEndpoint D 0)) ≫ (k ≫ ψ) := by
    rw [hm, ← hσ, ← hσ', ← hψe, ← hψ']
    exact (arr_square F).symm
  -- `k` factors through the pullback.
  obtain ⟨χ, hχ₁, -⟩ := exists_hom_to_pullback F hF k (𝟙 _) (by
    rw [Category.id_comp, arr, hσ', hσ, hψ', hψe])
  refine ⟨_, m, χ, hmono, hm ▸ hχ₁, fun hiso u ↦ ?_⟩
  calc u ≫ k ≫ ψ = (inv (homMk m) ≫ homMk (F.map (arrowEndpoint D 0))) ≫ k ≫ ψ := by
        rw [hterm.hom_ext u]
    _ = ψ := by rw [Category.assoc, ← hsq, IsIso.inv_hom_id_assoc]

/-- **Trivial homotopy groups from monomorphisms.** Let `C` be a quasicategory with pullbacks, let
`ev : a ⟶ x` be the evaluation at the base point of a sphere cotensor `a = x ^ Sⁿ`, and let `k` be
any map in the slice `C/x` from the identity of `x` to `ev`. Suppose that every monomorphism
`m : M ⟶ ev` of the slice through which `k` factors is an equivalence. Then the homotopy group of
`x` in degree `n` is trivial. Truncation and invertibility of `m` are tested after projecting to
`C`. -/
theorem hasTrivialHomotopyGroup_of_forall_isIso {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {x : C _⦋0⦌} {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    {a : C _⦋0⦌} {ev : Edge a x}
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q)
    (k : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶
      HomotopyCategory.mk (overcategoryVertex ev))
    (h : ∀ (M : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
      (m : Edge M (overcategoryVertex ev)),
        IsTruncatedMorphism (-1) (m.map (simplicialOvercategoryProjection _)) →
          (∃ s, s ≫ homMk m = k) → IsIso (homMk (m.map (simplicialOvercategoryProjection _)))) :
    HasTrivialHomotopyGroup x n := by
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  have hπ := isRightFibration_simplicialOvercategoryProjection
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  refine hasTrivialHomotopyGroup_of_forall_exists_comp_eq hq hlim hev fun z hz ψ ↦
    ⟨k ≫ ψ, fun u ↦ ?_⟩
  obtain ⟨M, m, s, hm, hs, hiso⟩ := exists_monomorphism_of_isTruncatedObject
    (isCartesianFibration_arrowTarget_simplicialOvercategory hC x)
    (isFinal_overcategoryVertex_id x) hz k ψ
  have hC' := h M m ((hπ.isTruncatedMorphism_map_iff (-1) m).1 hm) ⟨s, hs⟩
  rw [← isTruncatedMorphism_neg_two_iff_isIso, ← hπ.isTruncatedMorphism_map_iff] at hC'
  exact hiso ((isTruncatedMorphism_neg_two_iff_isIso m).1 hC') u

end

end HigherToposTheory
