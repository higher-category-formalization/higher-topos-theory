module

public import HigherToposTheory.Chapter6.ConstantConeShapes
public import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter7.LocalBoundaryFillers
import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Homotopy groups defined by spheres

We formalize
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676)
in a quasicategory `C`. Let `x` be an object of `C`. The cotensor of `x` with the `n`-sphere `Sⁿ =
∂Δ[n + 1]` is the cone point of a limit cone on the constant diagram `Sⁿ ⟶ C` at `x`. Evaluation at
a base point `k` of `Sⁿ` is an object of the slice `C_{/x}`, and `πₙ(x)` is its `0`-truncation. The
constant map `x ⟶ x ^ Sⁿ` gives a base point `id_x ⟶ πₙ(x)`.

As everywhere in this library, the construction is a relation and not a chosen object: a pair of an
object `t` of the slice and a point `b : id_x ⟶ t` either is the homotopy group or not. Existence
in every ∞-topos is in `HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos`. For `n > 0`
the object `πₙ(x)` is a group, as HTT explains after the definition. For an ∞-topos this is in
`HigherToposTheory.Chapter7.SphereHomotopyGroupObjects`.

## Main definitions

- `IsPointedZeroTruncation σ b`: the pointed object `b : o ⟶ t` is the `0`-truncation of
  `σ : o ⟶ s`.
- `IsCotensorComponents k b`: the pair `(t, b)` is the `0`-truncation of the evaluation
  `x ^ S ⟶ x` at the vertex `k` of an arbitrary simplicial set `S`.
- `IsSphereHomotopyGroup n k b`: the case `S = ∂Δ[n + 1]`, that is, `(t, b) = πₙ(x)`.
- `IsRelativeSphereHomotopyGroup f n k b`: the pair `(t, b)` in the slice over `x` is `πₙ(f)`, for a
  morphism `f : x ⟶ y`.

## Main results

- `IsSphereHomotopyGroup.exists_iso` and `IsRelativeSphereHomotopyGroup.exists_iso`: the pair
  `(t, b)` is unique up to equivalence.
- `isSphereHomotopyGroup_iff_of_basePoint`: the choice of the base point `k` does not matter.
- `IsSphereHomotopyGroup.isFinal_iff` and `IsRelativeSphereHomotopyGroup.isFinal_iff`: the homotopy
  group is trivial if and only if `HasTrivialHomotopyGroup` holds.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Truncations of pointed objects -/

section Truncation

variable {D E : SSet.{u}}

/-- Localization at the `0`-truncated objects is detected on homotopy classes of maps. -/
theorem isLocalizationMorphism_zero_iff_bijective [D.Quasicategory] {a b : D _⦋0⦌} (e : Edge a b) :
    IsLocalizationMorphism (truncatedObjectProperty 0 D) (SSet.yonedaEquiv.symm e.edge) ↔
      IsTruncatedObject 0 b ∧ ∀ z : D _⦋0⦌, IsTruncatedObject 0 z → Function.Bijective
        fun s : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z ↦ homMk e ≫ s :=
  ⟨fun h ↦ ⟨((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ e).1 h).1,
    fun _ hz ↦ h.bijective_homMk_comp hz⟩,
    fun h ↦ isLocalizationMorphism_zero_of_bijective e h.1 h.2⟩

/-- A `0`-truncation of a `0`-truncated object is an equivalence. -/
theorem isIso_homMk_of_isLocalizationMorphism_zero {D : SSet.{u}} [D.Quasicategory] {a b : D _⦋0⦌}
    {e : Edge a b} (he : IsLocalizationMorphism (truncatedObjectProperty 0 D)
      (SSet.yonedaEquiv.symm e.edge)) (ha : IsTruncatedObject 0 a) : IsIso (homMk e) := by
  obtain ⟨hb, h⟩ := (isLocalizationMorphism_zero_iff_bijective e).1 he
  obtain ⟨s, hs⟩ := (h a ha).2 (𝟙 _)
  refine ⟨s, hs, (h b hb).1 ?_⟩
  change homMk e ≫ s ≫ homMk e = homMk e ≫ 𝟙 _
  rw [← Category.assoc, show homMk e ≫ s = 𝟙 _ from hs, Category.id_comp, Category.comp_id]

/-- Let `σ : o ⟶ s` be a morphism, regarded as a point of `s`. The morphism `b : o ⟶ t` is a
*`0`-truncation* of `σ` if there is a `0`-truncation `τ : s ⟶ t` with `τ ∘ σ = b` in the homotopy
category. Then `t` is the `0`-truncation of `s` and `b` is its induced point. -/
@[expose] def IsPointedZeroTruncation {o s t : D _⦋0⦌} (σ : Edge o s) (b : Edge o t) : Prop :=
  ∃ τ : Edge s t, IsLocalizationMorphism (truncatedObjectProperty 0 D)
    (SSet.yonedaEquiv.symm τ.edge) ∧ homMk σ ≫ homMk τ = homMk b

/-- The same notion in terms of homotopy classes of maps. -/
theorem isPointedZeroTruncation_iff [D.Quasicategory] {o s t : D _⦋0⦌} (σ : Edge o s)
    (b : Edge o t) : IsPointedZeroTruncation σ b ↔ IsTruncatedObject 0 t ∧
      ∃ τ : HomotopyCategory.mk s ⟶ HomotopyCategory.mk t, homMk σ ≫ τ = homMk b ∧
        ∀ z : D _⦋0⦌, IsTruncatedObject 0 z → Function.Bijective
          fun r : HomotopyCategory.mk t ⟶ HomotopyCategory.mk z ↦ τ ≫ r := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    rw [isLocalizationMorphism_zero_iff_bijective] at hτ
    exact ⟨hτ.1, homMk τ, h, hτ.2⟩
  · rintro ⟨ht, τ, h, hτ⟩
    obtain ⟨τ, rfl⟩ := exists_edge_of_homotopyCategory_hom τ
    exact ⟨τ, (isLocalizationMorphism_zero_iff_bijective τ).2 ⟨ht, hτ⟩, h⟩

namespace IsPointedZeroTruncation

/-- The truncation is a `0`-truncated object. -/
theorem isTruncatedObject [D.Quasicategory] {o s t : D _⦋0⦌} {σ : Edge o s} {b : Edge o t}
    (h : IsPointedZeroTruncation σ b) : IsTruncatedObject 0 t :=
  ((isPointedZeroTruncation_iff σ b).1 h).1

/-- Pointed `0`-truncations are unique up to equivalence. -/
theorem exists_iso [D.Quasicategory] {o s t t' : D _⦋0⦌} {σ : Edge o s} {b : Edge o t}
    {b' : Edge o t'} (h : IsPointedZeroTruncation σ b) (h' : IsPointedZeroTruncation σ b') :
    ∃ i : HomotopyCategory.mk t ≅ HomotopyCategory.mk t', homMk b ≫ i.hom = homMk b' := by
  obtain ⟨ht, τ, hb, hτ⟩ := (isPointedZeroTruncation_iff σ b).1 h
  obtain ⟨ht', τ', hb', hτ'⟩ := (isPointedZeroTruncation_iff σ b').1 h'
  obtain ⟨f, hf⟩ := (hτ t' ht').2 τ'
  obtain ⟨g, hg⟩ := (hτ' t ht).2 τ
  dsimp only at hf hg
  refine ⟨⟨f, g, (hτ t ht).1 ?_, (hτ' t' ht').1 ?_⟩, ?_⟩
  · dsimp only
    rw [← Category.assoc, hf, hg, Category.comp_id]
  · dsimp only
    rw [← Category.assoc, hg, hf, Category.comp_id]
  · dsimp only
    rw [← hb, Category.assoc, hf, hb']

/-- Pointed `0`-truncations are invariant under equivalences of the pointed object and of the
truncation. -/
theorem of_iso [D.Quasicategory] {o s s' t t' : D _⦋0⦌} {σ : Edge o s} {σ' : Edge o s'}
    {b : Edge o t} {b' : Edge o t'} (h : IsPointedZeroTruncation σ b)
    (i : HomotopyCategory.mk s ≅ HomotopyCategory.mk s') (hi : homMk σ ≫ i.hom = homMk σ')
    (j : HomotopyCategory.mk t ≅ HomotopyCategory.mk t') (hj : homMk b ≫ j.hom = homMk b') :
    IsPointedZeroTruncation σ' b' := by
  obtain ⟨ht, τ, hb, hτ⟩ := (isPointedZeroTruncation_iff σ b).1 h
  refine (isPointedZeroTruncation_iff σ' b').2
    ⟨(isTruncatedObject_iff_of_iso j 0).1 ht, i.inv ≫ τ ≫ j.hom, ?_, fun z hz ↦ ?_⟩
  · rw [← hi, Category.assoc, i.hom_inv_id_assoc, reassoc_of% hb, hj]
  · have he : (fun r : HomotopyCategory.mk t' ⟶ HomotopyCategory.mk z ↦
        (i.inv ≫ τ ≫ j.hom) ≫ r) = (i.homFromEquiv) ∘ (fun r ↦ τ ≫ r) ∘ j.symm.homFromEquiv := by
      funext r
      simp [Iso.homFromEquiv]
    rw [he]
    exact i.homFromEquiv.bijective.comp ((hτ z hz).comp j.symm.homFromEquiv.bijective)

/-- Only the underlying `1`-simplices matter. -/
theorem of_edge_eq {o s t o' s' t' : D _⦋0⦌} {σ : Edge o s} {b : Edge o t}
    {σ' : Edge o' s'} {b' : Edge o' t'} (h : IsPointedZeroTruncation σ b)
    (hσ : σ.edge = σ'.edge) (hb : b.edge = b'.edge) : IsPointedZeroTruncation σ' b' := by
  obtain rfl : o = o' := by rw [← σ.src_eq, hσ, σ'.src_eq]
  obtain rfl : s = s' := by rw [← σ.tgt_eq, hσ, σ'.tgt_eq]
  obtain rfl : t = t' := by rw [← b.tgt_eq, hb, b'.tgt_eq]
  rwa [← Edge.ext hσ, ← Edge.ext hb]

end IsPointedZeroTruncation

/-- Categorical equivalences preserve and detect pointed `0`-truncations. -/
theorem isPointedZeroTruncation_map_iff [D.Quasicategory] [E.Quasicategory] {F : D ⟶ E}
    (hF : categoricalEquivalences F) {o s t : D _⦋0⦌} (σ : Edge o s) (b : Edge o t) :
    IsPointedZeroTruncation (σ.map F) (b.map F) ↔ IsPointedZeroTruncation σ b := by
  have hEq := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).2 hF
  let : (mapHomotopyCategory F).IsEquivalence := hEq.isEquivalence_mapHomotopyCategory
  let G := mapHomotopyCategory F
  have hG {x y : D _⦋0⦌} (e : Edge x y) : homMk (e.map F) = G.map (homMk e) := rfl
  rw [isPointedZeroTruncation_iff, isPointedZeroTruncation_iff,
    isTruncatedObject_iff_of_categoricalEquivalence hF]
  refine and_congr_right fun ht ↦ ?_
  have key (τ : HomotopyCategory.mk s ⟶ HomotopyCategory.mk t) :
      (∀ z : D _⦋0⦌, IsTruncatedObject 0 z → Function.Bijective
        fun r : HomotopyCategory.mk t ⟶ HomotopyCategory.mk z ↦ τ ≫ r) ↔
      ∀ z : E _⦋0⦌, IsTruncatedObject 0 z → Function.Bijective
        fun r : HomotopyCategory.mk (F.app _ t) ⟶ HomotopyCategory.mk z ↦
          (show HomotopyCategory.mk (F.app _ s) ⟶ HomotopyCategory.mk (F.app _ t) from
            G.map τ) ≫ r := by
    have h₁ (z : D _⦋0⦌) : (Function.Bijective
        fun r : HomotopyCategory.mk t ⟶ HomotopyCategory.mk z ↦ τ ≫ r) ↔
        Function.Bijective fun r : G.obj (HomotopyCategory.mk t) ⟶ G.obj (HomotopyCategory.mk z) ↦
          G.map τ ≫ r := by
      let et := (Functor.FullyFaithful.ofFullyFaithful G).homEquiv
        (X := HomotopyCategory.mk t) (Y := HomotopyCategory.mk z)
      let es := (Functor.FullyFaithful.ofFullyFaithful G).homEquiv
        (X := HomotopyCategory.mk s) (Y := HomotopyCategory.mk z)
      have : (fun r ↦ G.map τ ≫ r) ∘ et = es ∘ fun r ↦ τ ≫ r := by
        funext r
        exact (G.map_comp _ _).symm
      exact (Function.Bijective.of_comp_iff' es.bijective _).symm.trans
        ((iff_of_eq (congrArg Function.Bijective this.symm)).trans
          (Function.Bijective.of_comp_iff _ et.bijective))
    constructor
    · intro h z hz
      obtain ⟨w, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := G) (HomotopyCategory.mk z)
      induction w using SSet.HomotopyCategory.rec with
      | mk w =>
        have hw := (isTruncatedObject_iff_of_categoricalEquivalence hF w).1
          ((isTruncatedObject_iff_of_iso i 0).2 hz)
        have he : (fun r : G.obj (HomotopyCategory.mk t) ⟶ HomotopyCategory.mk z ↦ G.map τ ≫ r) =
            i.homToEquiv ∘ (fun r ↦ G.map τ ≫ r) ∘ i.symm.homToEquiv := by
          funext r
          simp [Iso.homToEquiv]
        exact he ▸ i.homToEquiv.bijective.comp
          (((h₁ w).1 (h w hw)).comp i.symm.homToEquiv.bijective)
    · exact fun h z hz ↦ (h₁ z).2 (h _
        ((isTruncatedObject_iff_of_categoricalEquivalence hF z).2 hz))
  constructor
  · rintro ⟨τ, h, hτ⟩
    obtain ⟨τ, rfl⟩ := G.map_surjective (X := HomotopyCategory.mk s) (Y := HomotopyCategory.mk t) τ
    exact ⟨τ, G.map_injective ((G.map_comp _ _).trans h), (key τ).2 hτ⟩
  · rintro ⟨τ, h, hτ⟩
    exact ⟨G.map τ, (G.map_comp _ _).symm.trans (congrArg G.map h), (key τ).1 hτ⟩

end Truncation

/-! ### Evaluation of cotensors and constant maps -/

section Evaluation

variable {C D S S' : SSet.{u}} {x : C _⦋0⦌}

/-- The object of the slice given by a cone with prescribed diagram. -/
def coneSliceVertex {p : S ⟶ C} (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = p) : (simplicialOvercategory p) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩

/-- A morphism from the constant cone as an edge of the slice over the constant diagram. -/
def IsConstantConeMorphism.coneEdge {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C} (h : IsConstantConeMorphism x q κ) :
    Edge (coneSliceVertex (SSet.const x) (SSet.comp_const (simplicialJoinInr _ S) x))
      (coneSliceVertex q h.inr_comp_target) := by
  let p : S ⟶ C := SSet.const x
  let e := (simplicialOvercategoryHomEquiv p Δ[1]).symm ⟨κ, h.inr_comp⟩
  have hface (i : Fin 2) (r : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C)
      (hr : simplicialJoinInr _ _ ≫ r = p)
      (hi : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 S) ≫ κ = r) :
      (simplicialOvercategory p).δ i (SSet.yonedaEquiv e) = coneSliceVertex r hr := by
    apply (simplicialOvercategoryVertexEquiv p).injective
    apply Subtype.ext
    rw [coneSliceVertex, Equiv.apply_symm_apply, simplicialOvercategoryVertexEquiv_apply_val,
      ← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply,
      simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, hi]
  exact Edge.mk (SSet.yonedaEquiv e) (hface 1 _ _ h.source) (hface 0 _ _ h.target)

theorem IsConstantConeMorphism.homEquiv_coneEdge {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C} (h : IsConstantConeMorphism x q κ) :
    (simplicialOvercategoryHomEquiv (SSet.const x : S ⟶ C) Δ[1]
      (SSet.yonedaEquiv.symm h.coneEdge.edge)).val = κ := by
  change (simplicialOvercategoryHomEquiv _ _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _))).val = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Restriction of cones on the constant diagram at `x` along a map of shapes. -/
def constantSliceRestrict (x : C _⦋0⦌) (g : S' ⟶ S) :
    simplicialOvercategory (SSet.const x : S ⟶ C) ⟶
      simplicialOvercategory (SSet.const x : S' ⟶ C) :=
  simplicialOvercategoryRestrict g (SSet.comp_const g x)

theorem constantSliceRestrict_coneSliceVertex (g : S' ⟶ S)
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) :
    (constantSliceRestrict x g).app (op ⦋0⦌) (coneSliceVertex q hq) =
      coneSliceVertex (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ g) ≫ q)
        (by rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hq,
          SSet.comp_const]) := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    constantSliceRestrict, simplicialOvercategoryHomEquiv_restrict,
    ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]

/-- The constant cone on a point is the identity, as an object of the slice. -/
theorem coneSliceVertex_const (x : C _⦋0⦌) :
    coneSliceVertex (SSet.const x) (SSet.comp_const (simplicialJoinInr _ (Δ[0] : SSet.{u})) x) =
      overcategoryVertex (Edge.id x) := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex, coneSliceVertex,
    Equiv.apply_symm_apply]
  have hid : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rw [hid, SSet.comp_const]

/-- Let `q` be a cone on the constant diagram at `x` of shape `S`, for example a limit cone for the
cotensor `x ^ S`, and let `k` be a vertex of `S`. This is the leg of `q` at `k`, as an object of the
slice over `x`: the evaluation `x ^ S → x` at `k`. -/
def cotensorEvaluation (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (k : S _⦋0⦌) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  coneSliceVertex (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ q)
    (by rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hq, SSet.comp_const])

/-- The constant map `x → x ^ S`, given by a morphism `κ` from the constant cone at `x`, as a
morphism of the slice over `x` from the identity of `x` to the evaluation at a vertex `k`. -/
def IsConstantConeMorphism.constantPoint {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C} (h : IsConstantConeMorphism x q κ)
    (k : S _⦋0⦌) :
    Edge (overcategoryVertex (Edge.id x)) (cotensorEvaluation q h.inr_comp_target k) :=
  (h.precomp (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)).coneEdge.ofEq (coneSliceVertex_const x) rfl

/-- The morphism `constantPoint` depends only on the restriction of `κ` to the vertex. -/
theorem IsConstantConeMorphism.constantPoint_edge_eq {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C} (h : IsConstantConeMorphism x q κ) (k : S _⦋0⦌)
    {q' : simplicialJoin (Δ[0] : SSet.{u}) S' ⟶ C} {κ' : simplicialJoin (Δ[1] : SSet.{u}) S' ⟶ C}
    (h' : IsConstantConeMorphism x q' κ') (k' : S' _⦋0⦌)
    (hκ : simplicialJoinBifunctor.map
        (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)) ≫ κ =
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.const k') ≫ κ') :
    (h.constantPoint k).edge = (h'.constantPoint k').edge := by
  change SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv _ _).symm ⟨_, _⟩) =
    SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv _ _).symm ⟨_, _⟩)
  congr 3

/-- Restriction along a map of shapes is compatible with `constantPoint`. -/
theorem IsConstantConeMorphism.precomp_constantPoint_edge
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) (g : S' ⟶ S) (k : S' _⦋0⦌) :
    ((h.precomp g).constantPoint k).edge = (h.constantPoint (g.app (op ⦋0⦌) k)).edge := by
  refine constantPoint_edge_eq _ _ _ _ ?_
  rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, SSet.const_comp]

/-- Functors of slices are compatible with `constantPoint`. -/
theorem IsConstantConeMorphism.comp_constantPoint_edge
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) (F : C ⟶ D) (k : S _⦋0⦌) :
    ((h.comp F).constantPoint k).edge =
      ((h.constantPoint k).map (pointSliceMap F x)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  refine (((h.comp F).precomp (SSet.const k)).homEquiv_coneEdge).trans ?_
  have e : SSet.yonedaEquiv.symm ((h.constantPoint k).map (pointSliceMap F x)).edge =
      SSet.yonedaEquiv.symm (h.precomp (SSet.const k)).coneEdge.edge ≫ pointSliceMap F x :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [e]
  refine Eq.trans ?_ (simplicialOvercategoryHomEquiv_change _ _ F _ _).symm
  rw [(h.precomp (SSet.const k)).homEquiv_coneEdge, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.assoc]

/-- `constantPoint` is the restriction of the morphism of cones to the vertex. -/
theorem IsConstantConeMorphism.map_coneEdge_edge
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) (g : S' ⟶ S) :
    (h.coneEdge.map (constantSliceRestrict x g)).edge = (h.precomp g).coneEdge.edge := by
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [(h.precomp g).homEquiv_coneEdge]
  have e : SSet.yonedaEquiv.symm (h.coneEdge.map (constantSliceRestrict x g)).edge =
      SSet.yonedaEquiv.symm h.coneEdge.edge ≫ constantSliceRestrict x g :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [e, constantSliceRestrict, simplicialOvercategoryHomEquiv_restrict, h.homEquiv_coneEdge]

/-- The morphism of the slice given by `κ` lies over the constant map `x → x ^ S`. -/
theorem IsConstantConeMorphism.map_projection_coneEdge_edge
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) :
    (h.coneEdge.map (simplicialOvercategoryProjection _)).edge = h.apexEdge.edge := by
  apply SSet.yonedaEquiv.symm.injective
  have e : SSet.yonedaEquiv.symm (h.coneEdge.map (simplicialOvercategoryProjection _)).edge =
      SSet.yonedaEquiv.symm h.coneEdge.edge ≫ simplicialOvercategoryProjection _ :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [e, simplicialOvercategoryProjection_homEquiv, h.homEquiv_coneEdge,
    h.yonedaEquiv_symm_apexEdge_edge]

theorem isFinal_coneSliceVertex [C.Quasicategory] {p : S ⟶ C}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} (hlim : IsLimitDiagram q)
    (hq : simplicialJoinInr _ _ ≫ q = p) :
    IsFinal (simplicialOvercategory p) (coneSliceVertex q hq) := by
  subst hq
  exact hlim

private theorem nonempty_isTerminal_of_isFinal [C.Quasicategory] {t : C _⦋0⦌} (h : IsFinal C t) :
    Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
  ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 h)).isTerminal_homotopyCategory

private theorem homMk_comp_of_edge_eq {o s s' o' z z' : C _⦋0⦌} {e : Edge o s} {e' : Edge o s'}
    {d : Edge o' z} {d' : Edge o' z'} (h : e.edge = d.edge) (h' : e'.edge = d'.edge)
    (i : HomotopyCategory.mk s ≅ HomotopyCategory.mk s') (hi : homMk e ≫ i.hom = homMk e') :
    ∃ j : HomotopyCategory.mk z ≅ HomotopyCategory.mk z', homMk d ≫ j.hom = homMk d' := by
  obtain rfl : o = o' := by rw [← e.src_eq, h, d.src_eq]
  obtain rfl : s = z := by rw [← e.tgt_eq, h, d.tgt_eq]
  obtain rfl : s' = z' := by rw [← e'.tgt_eq, h', d'.tgt_eq]
  exact ⟨i, by rwa [← Edge.ext h, ← Edge.ext h']⟩

/-- Two limit cones on the constant diagram at `x` have equivalent evaluations, compatibly with the
constant maps. -/
theorem IsConstantConeMorphism.exists_iso_constantPoint [C.Quasicategory]
    {q q' : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ κ' : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) (hlim : IsLimitDiagram q)
    (h' : IsConstantConeMorphism x q' κ') (hlim' : IsLimitDiagram q') (k : S _⦋0⦌) :
    ∃ i : HomotopyCategory.mk (cotensorEvaluation q h.inr_comp_target k) ≅
        HomotopyCategory.mk (cotensorEvaluation q' h'.inr_comp_target k),
      homMk (h.constantPoint k) ≫ i.hom = homMk (h'.constantPoint k) := by
  let : (simplicialOvercategory (SSet.const x : S ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨t⟩ := nonempty_isTerminal_of_isFinal (isFinal_coneSliceVertex hlim h.inr_comp_target)
  obtain ⟨t'⟩ := nonempty_isTerminal_of_isFinal (isFinal_coneSliceVertex hlim' h'.inr_comp_target)
  let r := constantSliceRestrict x (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)
  refine homMk_comp_of_edge_eq (h.map_coneEdge_edge (SSet.const k))
    (h'.map_coneEdge_edge (SSet.const k)) ((mapHomotopyCategory r).mapIso (t.uniqueUpToIso t')) ?_
  exact ((mapHomotopyCategory r).map_comp _ _).symm.trans
    (congrArg (mapHomotopyCategory r).map (t'.hom_ext (homMk h.coneEdge ≫ _) (homMk h'.coneEdge)))

/-- The leg at `k` of a cone on the constant diagram at `x`, as an edge of `C`. -/
theorem exists_edge_cotensorEvaluation (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (k : S _⦋0⦌) :
    ∃ ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q)) x,
      SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ q := by
  refine ⟨Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ q)) ?_ ?_,
      Equiv.symm_apply_apply _ _⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInr_naturality, Category.assoc, hq, SSet.comp_const, SSet.yonedaEquiv_const]

/-- The evaluation at `k`, as an object of the slice over `x`, is the leg of the cone at `k`. -/
theorem cotensorEvaluation_eq_overcategoryVertex {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) {k : S _⦋0⦌} {a : C _⦋0⦌} {ev : Edge a x}
    (hev : SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫ q) :
    cotensorEvaluation q hq k = overcategoryVertex ev := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex, cotensorEvaluation, coneSliceVertex,
    Equiv.apply_symm_apply, hev]
  exact (Iso.hom_inv_id_assoc (simplicialJoinStdIso.{u} 0 0) _).symm

/-- The projection of `constantPoint` to `C` is the constant map `x → x ^ S`. -/
theorem IsConstantConeMorphism.map_projection_constantPoint_edge
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) (k : S _⦋0⦌) :
    ((h.constantPoint k).map (simplicialOvercategoryProjection _)).edge = h.apexEdge.edge :=
  (h.precomp (SSet.const k)).map_projection_coneEdge_edge.trans (h.precomp_apexEdge_edge _)

private theorem categoricalEquivalences_of_trivialKanFibrations {A B : SSet.{u}} {f : A ⟶ B}
    (hf : trivialKanFibrations f) : categoricalEquivalences f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact categoricalEquivalence_of_rlp_monomorphisms hf

private theorem homEquiv_constantSliceRestrict (x : C _⦋0⦌) (g : S' ⟶ S) {T : SSet.{u}}
    (y : T ⟶ simplicialOvercategory (SSet.const x : S ⟶ C)) :
    (simplicialOvercategoryHomEquiv _ T (y ≫ constantSliceRestrict x g)).val =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ g) ≫ (simplicialOvercategoryHomEquiv _ T y).val :=
  simplicialOvercategoryHomEquiv_restrict _ _ _

private theorem constantSliceRestrict_comp (x : C _⦋0⦌) (g : S' ⟶ S) {T : SSet.{u}} (g' : T ⟶ S') :
    constantSliceRestrict x g ≫ constantSliceRestrict x g' = constantSliceRestrict x (g' ≫ g) := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [homEquiv_constantSliceRestrict, ← Category.id_comp (constantSliceRestrict x g),
    homEquiv_constantSliceRestrict, ← Category.id_comp (constantSliceRestrict x (g' ≫ g)),
    homEquiv_constantSliceRestrict, ← Category.assoc, ← Functor.map_comp, prod_comp,
    Category.id_comp]

private theorem constantSliceRestrict_id (x : C _⦋0⦌) :
    constantSliceRestrict x (𝟙 S) = 𝟙 _ := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [← Category.id_comp (constantSliceRestrict x (𝟙 S)), homEquiv_constantSliceRestrict, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Constant cones: the map from the slice over `x` to the slice over the constant interval. -/
private def constantInterval (x : C _⦋0⦌) :
    simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      simplicialOvercategory (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) :=
  constantSliceRestrict x (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))

private theorem constantInterval_restrict (x : C _⦋0⦌) (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    constantInterval x ≫ constantSliceRestrict x (SSet.const i) = 𝟙 _ := by
  rw [constantInterval, constantSliceRestrict_comp, ← constantSliceRestrict_id]
  congr 1
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem categoricalEquivalences_constantInterval [C.Quasicategory] (x : C _⦋0⦌) :
    categoricalEquivalences (constantInterval x) := by
  have h₀ : categoricalEquivalences (constantSliceRestrict x (stdSimplex.δ (1 : Fin 2))) :=
    categoricalEquivalences_of_trivialKanFibrations
      (Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _
        LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint _)
  refine categoricalEquivalences.of_postcomp _ _ h₀ ?_
  rw [stdSimplex.δ_one_eq_const, constantInterval_restrict]
  exact categoricalEquivalences.of_isIso _

/-- **Change of the evaluation point.** For an edge of `S` from `k` to `k'`, the evaluations of a
cotensor `x ^ S` at `k` and at `k'` are equivalent over `x`, compatibly with the constant maps. -/
theorem IsConstantConeMorphism.exists_iso_constantPoint_of_edge [C.Quasicategory]
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) {k k' : S _⦋0⦌} (e : Edge k k') :
    ∃ i : HomotopyCategory.mk (cotensorEvaluation q h.inr_comp_target k) ≅
        HomotopyCategory.mk (cotensorEvaluation q h.inr_comp_target k'),
      homMk (h.constantPoint k) ≫ i.hom = homMk (h.constantPoint k') := by
  let D := simplicialOvercategory (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let c := constantInterval x
  have hc := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences c).2
    (categoricalEquivalences_constantInterval x)
  let : (mapHomotopyCategory c).IsEquivalence := hc.isEquivalence_mapHomotopyCategory
  let g : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm e.edge
  let h' := h.precomp g
  have ho : c.app (op ⦋0⦌) (overcategoryVertex (Edge.id x)) =
      coneSliceVertex (SSet.const x)
        (SSet.comp_const (simplicialJoinInr _ (Δ[1] : SSet.{u})) x) := by
    rw [← coneSliceVertex_const]
    refine (constantSliceRestrict_coneSliceVertex _ _).trans ?_
    congr 1
  -- The morphism of cones comes from the slice over `x`.
  obtain ⟨s, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory c)
    (HomotopyCategory.mk (coneSliceVertex _ h'.inr_comp_target))
  induction s using SSet.HomotopyCategory.rec with
  | mk s =>
    change HomotopyCategory.mk (c.app (op ⦋0⦌) s) ≅ _ at j
    obtain ⟨φ, hφ⟩ := (mapHomotopyCategory c).map_surjective
      (X := HomotopyCategory.mk (overcategoryVertex (Edge.id x))) (Y := HomotopyCategory.mk s)
      (eqToHom (congrArg HomotopyCategory.mk ho) ≫ homMk h'.coneEdge ≫ j.inv)
    obtain ⟨φ, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    have hφ' : homMk h'.coneEdge ≫ j.symm.hom = homMk ((φ.map c).ofEq ho rfl) := by
      have key {o : D _⦋0⦌} (ho : c.app (op ⦋0⦌) (overcategoryVertex (Edge.id x)) = o)
          (a : HomotopyCategory.mk o ⟶ HomotopyCategory.mk (c.app (op ⦋0⦌) s))
          (ha : homMk (φ.map c) = eqToHom (congrArg HomotopyCategory.mk ho) ≫ a) :
          a = homMk ((φ.map c).ofEq ho rfl) := by
        subst ho
        rw [eqToHom_refl, Category.id_comp] at ha
        exact ha.symm
      exact key ho _ hφ
    -- Both restrictions of `φ.map c` are `φ`.
    have res (i : (Δ[1] : SSet.{u}) _⦋0⦌) (l : S _⦋0⦌) (hl : g.app (op ⦋0⦌) i = l) :
        ∃ a : HomotopyCategory.mk (cotensorEvaluation q h.inr_comp_target l) ≅
          HomotopyCategory.mk s, homMk (h.constantPoint l) ≫ a.hom = homMk φ := by
      subst hl
      let r := constantSliceRestrict x (SSet.const i : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      refine homMk_comp_of_edge_eq (e := h'.coneEdge.map r) (e' := ((φ.map c).ofEq ho rfl).map r)
        ((h'.map_coneEdge_edge (SSet.const i)).trans (h.precomp_constantPoint_edge g i)) ?_
        ((mapHomotopyCategory r).mapIso j.symm) ?_
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (constantInterval_restrict x i) (op ⦋1⦌)) φ.edge
      · exact ((mapHomotopyCategory r).map_comp _ _).symm.trans
          (congrArg (mapHomotopyCategory r).map hφ')
    obtain ⟨a, ha⟩ := res (stdSimplex.obj₀Equiv.symm 0) k (by
      have h := e.δ_one_yonedaEquiv_symm
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
      exact SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_zero _).trans h))
    obtain ⟨a', ha'⟩ := res (stdSimplex.obj₀Equiv.symm 1) k' (by
      have h := e.δ_zero_yonedaEquiv_symm
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
      exact SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_zero _).trans h))
    exact ⟨a ≪≫ a'.symm, by rw [Iso.trans_hom, reassoc_of% ha, ← ha', Iso.symm_hom,
      Category.assoc, a'.hom_inv_id, Category.comp_id]⟩

end Evaluation

/-! ### Homotopy groups -/

section Components

variable {C D S S' : SSet.{u}} {x : C _⦋0⦌}

/-- Let `x` be an object of `C`, let `S` be a simplicial set and `k` a vertex of `S`. Let `t` be an
object of the slice `C_{/x}` and `b` a morphism from the final object `id_x` to `t`. Then `(t, b)`
*represents the components of* `x ^ S` *over* `x` if `t` is the `0`-truncation in `C_{/x}` of the
evaluation `x ^ S → x` at `k`, and if `b` is induced by the constant map `x → x ^ S`. The cotensor
`x ^ S` is the limit of the constant diagram at `x` of shape `S`. -/
@[expose] def IsCotensorComponents (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) : Prop :=
  ∃ (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C) (κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C)
    (h : IsConstantConeMorphism x q κ), IsLimitDiagram q ∧
      IsPointedZeroTruncation (h.constantPoint k) b

/-- **HTT Definition 6.5.1.1**, printed p. 658. Let `x` be an object of `C`
and fix a base point `k` of the `n`-sphere `Sⁿ = ∂Δ[n + 1]`. The pair `(t, b)` is the homotopy group
`πₙ(x)`: the object `t` of the slice over `x` is the `0`-truncation of the evaluation `x ^ Sⁿ ⟶ x`
at `k`, and the point `b : id_x ⟶ t` comes from the constant map `x ⟶ x ^ Sⁿ`. -/
@[expose] def IsSphereHomotopyGroup (n : ℕ) (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) : Prop :=
  IsCotensorComponents k b

namespace IsCotensorComponents

variable {k : S _⦋0⦌} {t t' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
  {b : Edge (overcategoryVertex (Edge.id x)) t} {b' : Edge (overcategoryVertex (Edge.id x)) t'}

/-- Every limit cone and every coherent constant map computes the same components. -/
theorem isPointedZeroTruncation [C.Quasicategory] (hb : IsCotensorComponents k b)
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C}
    (h : IsConstantConeMorphism x q κ) (hlim : IsLimitDiagram q) :
    IsPointedZeroTruncation (h.constantPoint k) b := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q', κ', h', hlim', hb⟩ := hb
  obtain ⟨i, hi⟩ := h'.exists_iso_constantPoint hlim' h hlim k
  exact hb.of_iso i hi (Iso.refl _) (Category.comp_id _)

/-- The object of components is a discrete object of the slice. -/
theorem isTruncatedObject [C.Quasicategory] (hb : IsCotensorComponents k b) :
    IsTruncatedObject 0 t := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨_, _, _, _, hb⟩ := hb
  exact hb.isTruncatedObject

/-- The object of components with its point is unique up to equivalence. -/
theorem exists_iso [C.Quasicategory] (hb : IsCotensorComponents k b)
    (hb' : IsCotensorComponents k b') :
    ∃ i : HomotopyCategory.mk t ≅ HomotopyCategory.mk t', homMk b ≫ i.hom = homMk b' := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q, κ, h, hlim, hb⟩ := hb
  exact hb.exists_iso (hb'.isPointedZeroTruncation h hlim)

/-- Everything equivalent to the object of components, compatibly with the points, represents the
components. -/
theorem of_iso [C.Quasicategory] (hb : IsCotensorComponents k b)
    (i : HomotopyCategory.mk t ≅ HomotopyCategory.mk t') (hi : homMk b ≫ i.hom = homMk b') :
    IsCotensorComponents k b' := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q, κ, h, hlim, hb⟩ := hb
  exact ⟨q, κ, h, hlim, hb.of_iso (Iso.refl _) (Category.comp_id _) i hi⟩

/-- Existence of a limit cone, with its constant map. -/
theorem exists_isConstantConeMorphism (hb : IsCotensorComponents k b) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C) (κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ C),
      IsConstantConeMorphism x q κ ∧ IsLimitDiagram q :=
  ⟨hb.choose, hb.choose_spec.choose, hb.choose_spec.choose_spec.choose,
    hb.choose_spec.choose_spec.choose_spec.1⟩

/-- **Change of the base point.** The components of `x ^ S`, evaluated at the source and at the
target of an edge of `S`, agree. -/
theorem iff_of_edge [C.Quasicategory] {k' : S _⦋0⦌} (e : Edge k k') :
    IsCotensorComponents k b ↔ IsCotensorComponents k' b := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine exists_congr fun q ↦ exists_congr fun κ ↦ exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨i, hi⟩ := h.exists_iso_constantPoint_of_edge e
  exact ⟨fun hb ↦ hb.of_iso i hi (Iso.refl _) (Category.comp_id _),
    fun hb ↦ hb.of_iso i.symm (by rw [← hi, Iso.symm_hom, Category.assoc, i.hom_inv_id,
      Category.comp_id]) (Iso.refl _) (Category.comp_id _)⟩

/-- Restriction of the shape along a weak homotopy equivalence does not change the components. -/
theorem precomp_of_weakEquivalence {g : S' ⟶ S} [C.Quasicategory] {k : S' _⦋0⦌}
    (hg : simplicialGeometricWeakEquivalences g)
    (hb : IsCotensorComponents (g.app (op ⦋0⦌) k) b) : IsCotensorComponents k b := by
  obtain ⟨q, κ, h, hlim, hb⟩ := hb
  exact ⟨_, _, h.precomp g, hlim.precomp_of_weakEquivalence h.inr_comp_target g hg,
    hb.of_edge_eq (h.precomp_constantPoint_edge g k).symm rfl⟩

/-- **Change of shape.** The components of `x ^ S` depend only on the pointed weak homotopy type of
`S`, as soon as the cotensors exist. -/
theorem iff_of_weakEquivalence {g : S' ⟶ S} [C.Quasicategory] {k : S' _⦋0⦌}
    (hg : simplicialGeometricWeakEquivalences g)
    (hS : ∃ q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C,
      simplicialJoinInr _ _ ≫ q = SSet.const x ∧ IsLimitDiagram q) :
    IsCotensorComponents (g.app (op ⦋0⦌) k) b ↔ IsCotensorComponents k b := by
  refine ⟨precomp_of_weakEquivalence hg, fun hb ↦ ?_⟩
  obtain ⟨q, hq, hlim⟩ := hS
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  exact ⟨q, κ, h, hlim, (hb.isPointedZeroTruncation (h.precomp g)
    (hlim.precomp_of_weakEquivalence h.inr_comp_target g hg)).of_edge_eq
      (h.precomp_constantPoint_edge g k) rfl⟩

end IsCotensorComponents

end Components

/-! ### Independence of the base point of the sphere -/

section BasePoint

/-- Two vertices of `∂Δ[1]` are exchanged by an automorphism. -/
private theorem exists_iso_boundary_one (k k' : (∂Δ[1] : SSet.{u}) _⦋0⦌) :
    ∃ g : (∂Δ[1] : SSet.{u}) ≅ ∂Δ[1], g.hom.app (op ⦋0⦌) k = k' := by
  by_cases hk : k = k'
  · exact ⟨Iso.refl _, hk⟩
  let i := twoPointsBoundaryIso.{u}
  let a := SSet.yonedaEquiv ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫ i.hom)
  let b := SSet.yonedaEquiv ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints) ≫ i.hom)
  let g := i.symm ≪≫ coprod.braiding _ _ ≪≫ i
  have hga : g.hom.app (op ⦋0⦌) a = b := by
    rw [← SSet.yonedaEquiv_comp]
    simp [g, b]
  have hgb : g.hom.app (op ⦋0⦌) b = a := by
    rw [← SSet.yonedaEquiv_comp]
    simp [g, a]
  have hab : a ≠ b := by
    intro h
    have h' := (cancel_mono i.hom).1 (SSet.yonedaEquiv.injective h)
    have h'' := congrArg (· ≫ coprod.desc (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) h'
    simp only [coprod.inl_desc, coprod.inr_desc] at h''
    have h₃ := congrArg SSet.yonedaEquiv h''
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h₃
    exact absurd (stdSimplex.obj₀Equiv.symm.injective h₃) (by decide)
  let φ : (∂Δ[1] : SSet.{u}) _⦋0⦌ → Fin 2 := fun c ↦ stdSimplex.obj₀Equiv c.1
  have hφ : Function.Injective φ := fun c d h ↦
    Subtype.ext (stdSimplex.obj₀Equiv.injective h)
  have h₁ : φ a ≠ φ b := hφ.ne hab
  have h₂ : φ k ≠ φ k' := hφ.ne hk
  by_cases h : φ k = φ a
  · have hk' : φ k' = φ b := by omega
    exact ⟨g, by rw [hφ h, hφ hk', hga]⟩
  · have hk₁ : φ k = φ b := by omega
    have hk' : φ k' = φ a := by omega
    exact ⟨g, by rw [hφ hk₁, hφ hk', hgb]⟩

/-- Two vertices of a sphere of positive dimension are joined by an edge. -/
private theorem nonempty_edge_boundary {n : ℕ} (k k' : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌)
    (h : stdSimplex.obj₀Equiv k.1 ≤ stdSimplex.obj₀Equiv k'.1) : Nonempty (Edge k k') := by
  let e : (Δ[n + 2] : SSet.{u}) _⦋1⦌ :=
    stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe _ _ h)
  refine ⟨Edge.mk ⟨e, ?_⟩ (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · rw [boundary_obj_eq_univ 1 (n + 2)]
    trivial
  · apply stdSimplex.obj₀Equiv.injective
    rfl
  · apply stdSimplex.obj₀Equiv.injective
    rfl

/-- The components of `x ^ S`, for `S` the `n`-sphere, do not depend on the vertex of `S` at which
the cotensor is evaluated. -/
theorem isCotensorComponents_boundary_iff {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} {n : ℕ}
    (k k' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) :
    IsCotensorComponents k b ↔ IsCotensorComponents k' b := by
  cases n with
  | zero =>
    have key (k k' : (∂Δ[1] : SSet.{u}) _⦋0⦌) (h : IsCotensorComponents k' b) :
        IsCotensorComponents k b := by
      obtain ⟨g, rfl⟩ := exists_iso_boundary_one k k'
      exact h.precomp_of_weakEquivalence (simplicialGeometricWeakEquivalences.of_isIso _)
    exact ⟨key _ _, key _ _⟩
  | succ n =>
    obtain h | h := le_total (stdSimplex.obj₀Equiv k.1) (stdSimplex.obj₀Equiv k'.1)
    · obtain ⟨e⟩ := nonempty_edge_boundary k k' h
      exact IsCotensorComponents.iff_of_edge e
    · obtain ⟨e⟩ := nonempty_edge_boundary k' k h
      exact (IsCotensorComponents.iff_of_edge e).symm

/-- The homotopy group does not depend on the base point chosen on the sphere. -/
theorem isSphereHomotopyGroup_iff_of_basePoint {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} {n : ℕ}
    (k k' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) :
    IsSphereHomotopyGroup n k b ↔ IsSphereHomotopyGroup n k' b :=
  isCotensorComponents_boundary_iff k k' b

/-- The homotopy group of an object, with its base point, is unique up to equivalence. -/
theorem IsSphereHomotopyGroup.exists_iso {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} {n : ℕ}
    {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {t t' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} {b' : Edge (overcategoryVertex (Edge.id x)) t'}
    (hb : IsSphereHomotopyGroup n k b) (hb' : IsSphereHomotopyGroup n k b') :
    ∃ i : HomotopyCategory.mk t ≅ HomotopyCategory.mk t', homMk b ≫ i.hom = homMk b' :=
  IsCotensorComponents.exists_iso hb hb'

/-- The homotopy group of `x` is a discrete object of the slice over `x`. -/
theorem IsSphereHomotopyGroup.isTruncatedObject {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}
    {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroup n k b) :
    IsTruncatedObject 0 t :=
  IsCotensorComponents.isTruncatedObject hb

end BasePoint

/-! ### Trivial homotopy groups -/

section Trivial

variable {C : SSet.{u}} {x : C _⦋0⦌}

/-- The evaluation at the last vertex of the sphere is the one used in the definition of
`HasTrivialHomotopyGroup`. -/
theorem cotensorEvaluation_boundaryLastVertex {n : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) {a : C _⦋0⦌} {ev : Edge a x}
    (hev : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge n ≫ q) :
    cotensorEvaluation q hq (boundaryLastVertex n) = overcategoryVertex ev := by
  refine cotensorEvaluation_eq_overcategoryVertex hq (hev.trans ?_)
  have hs : sphereEvaluationEdge.{u} n = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (boundaryLastVertex n)) := rfl
  rw [hs, Category.assoc]

/-- The homotopy group of `x` in degree `n` is trivial in the sense of `HasTrivialHomotopyGroup` if
and only if it exists and is a final object of the slice over `x`. -/
theorem hasTrivialHomotopyGroup_iff_exists_isFinal [C.Quasicategory] (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
    HasTrivialHomotopyGroup x n ↔
      ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
        (b : Edge (overcategoryVertex (Edge.id x)) t), IsSphereHomotopyGroup n k b ∧
          IsFinal _ t := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  constructor
  · rintro ⟨q, hq, hlim, a, ev, hev, t, ht, τ, hτ⟩
    obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
    have he := cotensorEvaluation_boundaryLastVertex hq hev
    obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom
      (homMk (h.constantPoint (boundaryLastVertex n)) ≫ homMk (τ.ofEq he.symm rfl))
    exact ⟨t, b, (isSphereHomotopyGroup_iff_of_basePoint (boundaryLastVertex n) k b).1
      ⟨q, κ, h, hlim, τ.ofEq he.symm rfl, hτ, hb.symm⟩,
        (isTruncatedObject_neg_two_iff_isFinal t).1 ht⟩
  · rintro ⟨t, b, hb, ht⟩
    obtain ⟨q, κ, h, hlim, τ, hτ, -⟩ :=
      (isSphereHomotopyGroup_iff_of_basePoint k (boundaryLastVertex n) b).1 hb
    have hev := yonedaEquiv_symm_sphereEvaluation_edge q h.inr_comp_target
    exact ⟨q, h.inr_comp_target, hlim, _, _, hev, t, (isTruncatedObject_neg_two_iff_isFinal t).2 ht,
      τ.ofEq (cotensorEvaluation_boundaryLastVertex h.inr_comp_target hev) rfl, hτ⟩

/-- A homotopy group of `x` is trivial if and only if it is a final object of the slice. -/
theorem IsSphereHomotopyGroup.isFinal_iff [C.Quasicategory] {n : ℕ}
    {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroup n k b) :
    IsFinal _ t ↔ HasTrivialHomotopyGroup x n := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [hasTrivialHomotopyGroup_iff_exists_isFinal n k]
  refine ⟨fun ht ↦ ⟨t, b, hb, ht⟩, ?_⟩
  rintro ⟨t', b', hb', ht'⟩
  obtain ⟨i, -⟩ := IsCotensorComponents.exists_iso hb' hb
  exact (isTruncatedObject_neg_two_iff_isFinal t).1
    ((isTruncatedObject_iff_of_iso i (-2)).1 ((isTruncatedObject_neg_two_iff_isFinal t').2 ht'))

end Trivial

/-! ### Homotopy groups of morphisms -/

section Relative

variable {C E S S' : SSet.{u}}

/-- The map of slices `E_{/v} ⟶ C_{/x}` induced by a map `F : E ⟶ C` with `F v = x`. -/
def sliceMapOfEq (F : E ⟶ C) (v : E _⦋0⦌) {x : C _⦋0⦌} (hv : F.app (op ⦋0⦌) v = x) :
    simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E) ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialOvercategoryChange (SSet.const v) (𝟙 (Δ[0] : SSet.{u})) F
    (by rw [Category.id_comp, SSet.const_comp, hv])

theorem sliceMapOfEq_rfl (F : E ⟶ C) (v : E _⦋0⦌) :
    sliceMapOfEq F v rfl = pointSliceMap F v := by
  rfl

/-- The map of slices preserves the identities. -/
theorem sliceMapOfEq_id (F : E ⟶ C) (v : E _⦋0⦌) {x : C _⦋0⦌} (hv : F.app (op ⦋0⦌) v = x) :
    (sliceMapOfEq F v hv).app (op ⦋0⦌) (overcategoryVertex (Edge.id v)) =
      overcategoryVertex (Edge.id x) := by
  subst hv
  rw [sliceMapOfEq_rfl, pointSliceMap_overcategoryVertex, Edge.map_id]

/-- For a right fibration `F` the map of slices is an equivalence. -/
theorem categoricalEquivalences_sliceMapOfEq [E.Quasicategory] [C.Quasicategory] {F : E ⟶ C}
    (hF : IsRightFibration F) (v : E _⦋0⦌) {x : C _⦋0⦌} (hv : F.app (op ⦋0⦌) v = x) :
    categoricalEquivalences (sliceMapOfEq F v hv) := by
  subst hv
  exact categoricalEquivalences_of_trivialKanFibrations (hF.trivialKanFibrations_pointSliceMap v)

/-- Let `F : E ⟶ C` be a right fibration, for example the projection of a slice, and `F v = x`. The
pair `(t, b)` *represents the components of* `v ^ S` *over* `x` if it is equivalent to the image of
the components of `v ^ S` over `v` under the equivalence `E_{/v} ≃ C_{/x}`. -/
@[expose] def IsRelativeCotensorComponents (F : E ⟶ C) {v : E _⦋0⦌} {x : C _⦋0⦌}
    (hv : F.app (op ⦋0⦌) v = x) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) : Prop :=
  ∃ (T : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E)) _⦋0⦌)
    (B : Edge (overcategoryVertex (Edge.id v)) T), IsCotensorComponents k B ∧
      ∃ i : HomotopyCategory.mk ((sliceMapOfEq F v hv).app (op ⦋0⦌) T) ≅ HomotopyCategory.mk t,
        homMk ((B.map (sliceMapOfEq F v hv)).ofEq (sliceMapOfEq_id F v hv) rfl) ≫ i.hom = homMk b

/-- The components over `x` in terms of the evaluation `v ^ S → x` in `C`: this is the
`0`-truncation of `F (v ^ S) → x` in the slice over `x`. The limit cone `q` and the constant map `κ`
are arbitrary. -/
theorem isRelativeCotensorComponents_iff [E.Quasicategory] [C.Quasicategory] {F : E ⟶ C}
    (hF : IsRightFibration F) {v : E _⦋0⦌} {x : C _⦋0⦌} (hv : F.app (op ⦋0⦌) v = x) (k : S _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t)
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ E} {κ : simplicialJoin (Δ[1] : SSet.{u}) S ⟶ E}
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q)
    (h' : IsConstantConeMorphism x (q ≫ F) (κ ≫ F)) :
    IsRelativeCotensorComponents F hv k b ↔ IsPointedZeroTruncation (h'.constantPoint k) b := by
  subst hv
  let Φ := sliceMapOfEq F v rfl
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) v) :
    (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory := quasicategory_simplicialOvercategory _
  have hΦ : categoricalEquivalences Φ := categoricalEquivalences_sliceMapOfEq hF v rfl
  have hc : (h'.constantPoint k).edge = ((h.constantPoint k).map Φ).edge :=
    h.comp_constantPoint_edge F k
  constructor
  · rintro ⟨T, B, hB, i, hi⟩
    have h₁ := (isPointedZeroTruncation_map_iff hΦ _ _).2 (hB.isPointedZeroTruncation h hlim)
    exact (h₁.of_edge_eq (σ' := h'.constantPoint k)
      (b' := (B.map Φ).ofEq (sliceMapOfEq_id F v rfl) rfl) hc.symm rfl).of_iso (Iso.refl _)
        (Category.comp_id _) i hi
  · intro hb
    have hEq := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).2 hΦ
    let : (mapHomotopyCategory Φ).IsEquivalence := hEq.isEquivalence_mapHomotopyCategory
    obtain ⟨T, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory Φ)
      (HomotopyCategory.mk t)
    induction T using SSet.HomotopyCategory.rec with
    | mk T =>
      change HomotopyCategory.mk (Φ.app (op ⦋0⦌) T) ≅ HomotopyCategory.mk t at i
      have ho := sliceMapOfEq_id F v rfl
      obtain ⟨B, hB⟩ := (mapHomotopyCategory Φ).map_surjective
        (X := HomotopyCategory.mk (overcategoryVertex (Edge.id v))) (Y := HomotopyCategory.mk T)
        (eqToHom (congrArg HomotopyCategory.mk ho) ≫ homMk b ≫ i.inv)
      obtain ⟨B, rfl⟩ := exists_edge_of_homotopyCategory_hom B
      have hB' : homMk ((B.map Φ).ofEq ho rfl) ≫ i.hom = homMk b := by
        have key {o o' : (simplicialOvercategory _) _⦋0⦌} (ho : o = o')
            (β : Edge o (Φ.app (op ⦋0⦌) T)) (a : HomotopyCategory.mk o' ⟶ HomotopyCategory.mk t)
            (ha : homMk β = eqToHom (congrArg HomotopyCategory.mk ho) ≫ a ≫ i.inv) :
            homMk (β.ofEq ho rfl) ≫ i.hom = a := by
          subst ho
          rw [eqToHom_refl, Category.id_comp] at ha
          exact (congrArg (· ≫ i.hom) ha).trans (by simp)
        exact key ho _ _ hB
      refine ⟨T, B, ⟨q, κ, h, hlim, (isPointedZeroTruncation_map_iff hΦ _ _).1 ?_⟩, i, hB'⟩
      exact (hb.of_iso (Iso.refl _) (Category.comp_id _) i.symm
        (b' := (B.map Φ).ofEq ho rfl)
        ((Iso.eq_comp_inv i).2 hB').symm).of_edge_eq hc rfl

namespace IsRelativeCotensorComponents

variable {F : E ⟶ C} {v : E _⦋0⦌} {x : C _⦋0⦌} {hv : F.app (op ⦋0⦌) v = x} {k : S _⦋0⦌}
  {t t' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
  {b : Edge (overcategoryVertex (Edge.id x)) t} {b' : Edge (overcategoryVertex (Edge.id x)) t'}

/-- The object of components of `v ^ S` over `x` with its point is unique up to equivalence. -/
theorem exists_iso [E.Quasicategory] [C.Quasicategory] (hF : IsRightFibration F)
    (hb : IsRelativeCotensorComponents F hv k b) (hb' : IsRelativeCotensorComponents F hv k b') :
    ∃ i : HomotopyCategory.mk t ≅ HomotopyCategory.mk t', homMk b ≫ i.hom = homMk b' := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  subst hv
  obtain ⟨-, -, ⟨q, κ, h, hlim, -⟩, -⟩ := id hb
  exact ((isRelativeCotensorComponents_iff hF rfl k b h hlim (h.comp F)).1 hb).exists_iso
    ((isRelativeCotensorComponents_iff hF rfl k b' h hlim (h.comp F)).1 hb')

/-- Everything equivalent to the object of components, compatibly with the points, represents the
components. -/
theorem of_iso (hb : IsRelativeCotensorComponents F hv k b)
    (i : HomotopyCategory.mk t ≅ HomotopyCategory.mk t') (hi : homMk b ≫ i.hom = homMk b') :
    IsRelativeCotensorComponents F hv k b' := by
  obtain ⟨T, B, hB, j, hj⟩ := hb
  exact ⟨T, B, hB, j ≪≫ i, by rw [Iso.trans_hom, reassoc_of% hj, hi]⟩

/-- The object of components is a discrete object of the slice over `x`. -/
theorem isTruncatedObject [E.Quasicategory] [C.Quasicategory] (hF : IsRightFibration F)
    (hb : IsRelativeCotensorComponents F hv k b) : IsTruncatedObject 0 t := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨T, B, hB, j, -⟩ := hb
  exact (isTruncatedObject_iff_of_iso j 0).1 ((isTruncatedObject_iff_of_categoricalEquivalence
    (categoricalEquivalences_sliceMapOfEq hF v hv) T).2 hB.isTruncatedObject)

end IsRelativeCotensorComponents

/-- **Homotopy groups of a morphism.** Let `f : x ⟶ y` be a morphism of `C`. The homotopy group of
`f` in degree `n` is the homotopy group of `f` as an object of the slice `C_{/y}`. It is an object
of `(C_{/y})_{/f}`, which we carry to `C_{/x}` by the equivalence `(C_{/y})_{/f} ≃ C_{/x}`. So `t`
is an object of `C_{/x}` and its base point is a morphism `b : id_x ⟶ t`. This is the definition in
the paragraph before [HTT Remark 6.5.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=677)
(printed p. 659). -/
@[expose] def IsRelativeSphereHomotopyGroup {x y : C _⦋0⦌} (f : Edge x y) (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) : Prop :=
  IsRelativeCotensorComponents (simplicialOvercategoryProjection _)
    (simplicialOvercategoryProjection_overcategoryVertex f) k b

/-- The homotopy group of a morphism `f : x ⟶ y` is the image of a homotopy group of the object `f`
of the slice over `y`. -/
theorem isRelativeSphereHomotopyGroup_iff {x y : C _⦋0⦌} (f : Edge x y) (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) :
    IsRelativeSphereHomotopyGroup f n k b ↔
      ∃ (T : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
            (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const y))) _⦋0⦌)
        (B : Edge (overcategoryVertex (Edge.id (overcategoryVertex f))) T),
          IsSphereHomotopyGroup n k B ∧
            ∃ i : HomotopyCategory.mk ((sliceMapOfEq (simplicialOvercategoryProjection _)
                (overcategoryVertex f) (simplicialOvercategoryProjection_overcategoryVertex f)).app
                  (op ⦋0⦌) T) ≅ HomotopyCategory.mk t,
              homMk ((B.map (sliceMapOfEq (simplicialOvercategoryProjection _) _
                (simplicialOvercategoryProjection_overcategoryVertex f))).ofEq
                  (sliceMapOfEq_id _ _ _) rfl) ≫ i.hom = homMk b :=
  Iff.rfl

/-- The homotopy group of a morphism, with its base point, is unique up to equivalence. -/
theorem IsRelativeSphereHomotopyGroup.exists_iso [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}
    {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {t t' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} {b' : Edge (overcategoryVertex (Edge.id x)) t'}
    (hb : IsRelativeSphereHomotopyGroup f n k b) (hb' : IsRelativeSphereHomotopyGroup f n k b') :
    ∃ i : HomotopyCategory.mk t ≅ HomotopyCategory.mk t', homMk b ≫ i.hom = homMk b' := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact IsRelativeCotensorComponents.exists_iso
    (isRightFibration_simplicialOvercategoryProjection _) hb hb'

/-- The homotopy group of a morphism is a discrete object of the slice over the source. -/
theorem IsRelativeSphereHomotopyGroup.isTruncatedObject [C.Quasicategory] {x y : C _⦋0⦌}
    {f : Edge x y} {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsRelativeSphereHomotopyGroup f n k b) :
    IsTruncatedObject 0 t := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact IsRelativeCotensorComponents.isTruncatedObject
    (isRightFibration_simplicialOvercategoryProjection _) hb

/-- The homotopy groups of a morphism do not depend on the base point of the sphere. -/
theorem isRelativeSphereHomotopyGroup_iff_of_basePoint [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) {n : ℕ} (k k' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) :
    IsRelativeSphereHomotopyGroup f n k b ↔ IsRelativeSphereHomotopyGroup f n k' b := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact exists_congr fun T ↦ exists_congr fun B ↦ and_congr_left fun _ ↦
    isCotensorComponents_boundary_iff k k' B

/-- The homotopy group of a morphism is trivial, that is, a final object of the slice over the
source, if and only if `HasTrivialHomotopyGroup` holds for the morphism as an object of the slice
over its target. -/
theorem IsRelativeSphereHomotopyGroup.isFinal_iff [C.Quasicategory] {x y : C _⦋0⦌}
    {f : Edge x y} {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsRelativeSphereHomotopyGroup f n k b) :
    IsFinal _ t ↔ HasTrivialHomotopyGroup (overcategoryVertex f) n := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex f) :
    (Δ[0] : SSet.{u}) ⟶ _)).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨T, B, hB, i, -⟩ := hb
  rw [← IsSphereHomotopyGroup.isFinal_iff hB, ← isTruncatedObject_neg_two_iff_isFinal,
    ← isTruncatedObject_neg_two_iff_isFinal, ← isTruncatedObject_iff_of_iso i]
  exact isTruncatedObject_iff_of_categoricalEquivalence (categoricalEquivalences_sliceMapOfEq
    (isRightFibration_simplicialOvercategoryProjection _) _ _) T

/-- The homotopy group of `f` in degree `n` is trivial in the sense of `HasTrivialHomotopyGroup` if
and only if it exists and is a final object of the slice over the source. -/
theorem hasTrivialHomotopyGroup_iff_exists_isFinal_relative [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (n : ℕ) (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
    HasTrivialHomotopyGroup (overcategoryVertex f) n ↔
      ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
        (b : Edge (overcategoryVertex (Edge.id x)) t), IsRelativeSphereHomotopyGroup f n k b ∧
          IsFinal _ t := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  constructor
  · intro h
    obtain ⟨T, B, hB, -⟩ := (hasTrivialHomotopyGroup_iff_exists_isFinal n k).1 h
    have hb : IsRelativeSphereHomotopyGroup f n k _ := ⟨T, B, hB, Iso.refl _, Category.comp_id _⟩
    exact ⟨_, _, hb, hb.isFinal_iff.2 h⟩
  · rintro ⟨t, b, hb, ht⟩
    exact hb.isFinal_iff.1 ht

end Relative

end

end HigherToposTheory
