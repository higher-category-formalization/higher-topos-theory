module

public import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.TwoSidedSlices
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.ArrowLimits
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Extensions across one object as factorizations

Let `Y : A ⋆ B ⟶ C` be a diagram in an ∞-category, let `ℓ : A ⋆ Δ⁰ ⟶ C` be a colimit diagram of
`Y|A` with vertex `L`, and let `m : Δ⁰ ⋆ B ⟶ C` be a limit diagram of `Y|B` with vertex `M`.
There is a diagram `Z : (A ⋆ Δ⁰) ⋆ (Δ⁰ ⋆ B) ⟶ C` that restricts to `Y`, `ℓ` and `m`
(`exists_isLatchingMatchingDiagram`). Its restriction to the two cone points is the canonical
edge `L ⟶ M` (`latchingMatchingEdge`).

The restrictions `C_{Y|A / / Y|B} ⟵ C_{ℓ / / m} ⟶ C_{L / / M}` of the two-sided slices are
trivial Kan fibrations. With the comparison of `TwoSidedSlices`, this gives a categorical
equivalence from the ∞-category `C_{L / / M}` of factorizations `L ⟶ X ⟶ M` of the canonical edge
to the ∞-category of extensions of `Y` along `A ⋆ B ⟶ (A ⋆ Δ⁰) ⋆ B`. It sends a factorization to
an extension with value `X` at the new object
(`IsLatchingMatchingDiagram.exists_categoricalEquivalence_extensions`). This is the equivalence
`C_{X|(J_{<β})_{/J} / / X|(J_{<β})_{J/}} ≃ C_{L_J(X) / / M_J(X)}` of
[HTT Remark A.2.9.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=856)
(April 9, 2017, printed p. 838).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev bmap {A B A' B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    simplicialJoin A B ⟶ simplicialJoin A' B' :=
  simplicialJoinBifunctor.map (f ×ₘ g)

@[reassoc]
private theorem bmap_comp {A B A' B' A'' B'' : SSet.{u}}
    (f : A ⟶ A') (g : B ⟶ B') (h : A' ⟶ A'') (i : B' ⟶ B'') :
    bmap f g ≫ bmap h i = bmap (f ≫ h) (g ≫ i) :=
  (Functor.map_comp simplicialJoinBifunctor _ _).symm

private theorem bmap_id (A B : SSet.{u}) : bmap (𝟙 A) (𝟙 B) = 𝟙 _ :=
  CategoryTheory.Functor.map_id simplicialJoinBifunctor _

private def assoc (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

@[reassoc]
private theorem assoc_naturality {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : SSet.{u}} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (k : Z₁ ⟶ Z₂) :
    bmap (bmap f g) k ≫ (assoc X₂ Y₂ Z₂).hom = (assoc X₁ Y₁ Z₁).hom ≫ bmap f (bmap g k) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality f g k

@[reassoc]
private theorem assoc_inv_naturality {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : SSet.{u}} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    (k : Z₁ ⟶ Z₂) :
    bmap f (bmap g k) ≫ (assoc X₂ Y₂ Z₂).inv = (assoc X₁ Y₁ Z₁).inv ≫ bmap (bmap f g) k := by
  rw [Iso.comp_inv_eq, Category.assoc, assoc_naturality, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem inl_assoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinInl X (simplicialJoin Y Z) ≫ (assoc X Y Z).inv =
      simplicialJoinInl X Y ≫ simplicialJoinInl _ Z := by
  have h : simplicialJoinInl (simplicialJoin X Y) Z ≫ (assoc X Y Z).hom =
      bmap (𝟙 X) (simplicialJoinInl Y Z) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z
  rw [Iso.comp_inv_eq, Category.assoc, h, simplicialJoinInl_naturality, Category.id_comp]

section Restriction

variable {A A' B B' C : SSet.{u}}

/-- Restriction of a two-sided slice along maps `A ⟶ A'` and `B ⟶ B'`. -/
def twoSidedSliceRestrict (a : A ⟶ A') (b : B ⟶ B') (Y' : simplicialJoin A' B' ⟶ C)
    {Y : simplicialJoin A B ⟶ C} (h : simplicialJoinBifunctor.map (a ×ₘ b) ≫ Y' = Y) :
    twoSidedSlice Y' ⟶ twoSidedSlice Y :=
  (twoSidedSliceHomEquiv Y _).symm
    ⟨bmap (bmap a (𝟙 _)) b ≫ (twoSidedSliceHomEquiv Y' _ (𝟙 _)).val, by
      change bmap _ _ ≫ _ = _
      conv_rhs => rw [← h, ← (twoSidedSliceHomEquiv Y' _ (𝟙 _)).property]
      change _ = bmap _ _ ≫ bmap _ _ ≫ _
      rw [bmap_comp_assoc, bmap_comp_assoc, simplicialJoinInl_naturality, Category.id_comp,
        Category.comp_id]⟩

/-- On maps from `T`, restriction precomposes with `(A ⋆ T) ⋆ B ⟶ (A' ⋆ T) ⋆ B'`. -/
theorem twoSidedSliceHomEquiv_restrict (a : A ⟶ A') (b : B ⟶ B') (Y' : simplicialJoin A' B' ⟶ C)
    {Y : simplicialJoin A B ⟶ C} (h : simplicialJoinBifunctor.map (a ×ₘ b) ≫ Y' = Y)
    {T : SSet.{u}} (x : T ⟶ twoSidedSlice Y') :
    (twoSidedSliceHomEquiv Y T (x ≫ twoSidedSliceRestrict a b Y' h)).val =
      simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (a ×ₘ 𝟙 T) ×ₘ b) ≫
        (twoSidedSliceHomEquiv Y' T x).val := by
  have hx := twoSidedSliceHomEquiv_naturality Y' x (𝟙 _)
  rw [Category.comp_id] at hx
  rw [twoSidedSliceHomEquiv_naturality, twoSidedSliceRestrict, Equiv.apply_symm_apply, hx]
  change bmap _ _ ≫ bmap _ _ ≫ _ = bmap _ _ ≫ bmap _ _ ≫ _
  rw [bmap_comp_assoc, bmap_comp_assoc, bmap_comp, bmap_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- Restriction of two-sided slices is compatible with the projections to `C`. -/
theorem twoSidedSliceRestrict_projection (a : A ⟶ A') (b : B ⟶ B')
    (Y' : simplicialJoin A' B' ⟶ C) {Y : simplicialJoin A B ⟶ C}
    (h : simplicialJoinBifunctor.map (a ×ₘ b) ≫ Y' = Y) :
    twoSidedSliceRestrict a b Y' h ≫ twoSidedSliceProjection Y = twoSidedSliceProjection Y' := by
  have h₁ := comp_twoSidedSliceProjection Y (𝟙 _ ≫ twoSidedSliceRestrict a b Y' h)
  have h₂ := comp_twoSidedSliceProjection Y' (𝟙 _)
  rw [twoSidedSliceHomEquiv_restrict, Category.id_comp] at h₁
  rw [Category.id_comp] at h₂
  rw [h₁, h₂, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
    Category.assoc, ← Category.assoc (simplicialJoinInr A _), simplicialJoinInr_naturality,
    Category.id_comp]

private theorem over_lift {q' : B' ⟶ C} {q : B ⟶ C} (b : B ⟶ B') (hb : b ≫ q' = q)
    (h : trivialKanFibrations (simplicialOvercategoryRestrict b hb)) {S T : SSet.{u}} (s : S ⟶ T)
    [Mono s] (x : simplicialJoin S B' ⟶ C) (hx : simplicialJoinInr S B' ≫ x = q')
    (y : simplicialJoin T B ⟶ C) (hy : simplicialJoinInr T B ≫ y = q)
    (w : bmap (𝟙 S) b ≫ x = bmap s (𝟙 B) ≫ y) :
    ∃ z : simplicialJoin T B' ⟶ C, bmap s (𝟙 B') ≫ z = x ∧ bmap (𝟙 T) b ≫ z = y := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  have := h s (inferInstance : Mono s)
  let x' := (simplicialOvercategoryHomEquiv q' S).symm ⟨x, hx⟩
  let y' := (simplicialOvercategoryHomEquiv q T).symm ⟨y, hy⟩
  have sq : CommSq x' s (simplicialOvercategoryRestrict b hb) y' := ⟨by
    apply (simplicialOvercategoryHomEquiv q S).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact w⟩
  refine ⟨(simplicialOvercategoryHomEquiv q' T sq.lift).val, ?_, ?_⟩
  · rw [← simplicialOvercategoryHomEquiv_naturality, sq.fac_left, Equiv.apply_symm_apply]
  · rw [← simplicialOvercategoryHomEquiv_restrict b hb, sq.fac_right, Equiv.apply_symm_apply]

private theorem under_lift {p' : A' ⟶ C} {p : A ⟶ C} (a : A ⟶ A') (ha : a ≫ p' ≫ 𝟙 C = p)
    (h : trivialKanFibrations (simplicialUndercategoryChange p' a (𝟙 C) ha)) {S T : SSet.{u}}
    (s : S ⟶ T) [Mono s] (x : simplicialJoin A' S ⟶ C) (hx : simplicialJoinInl A' S ≫ x = p')
    (y : simplicialJoin A T ⟶ C) (hy : simplicialJoinInl A T ≫ y = p)
    (w : bmap a (𝟙 S) ≫ x = bmap (𝟙 A) s ≫ y) :
    ∃ z : simplicialJoin A' T ⟶ C, bmap (𝟙 A') s ≫ z = x ∧ bmap a (𝟙 T) ≫ z = y := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  have := h s (inferInstance : Mono s)
  let x' := (simplicialUndercategoryHomEquiv p' S).symm ⟨x, hx⟩
  let y' := (simplicialUndercategoryHomEquiv p T).symm ⟨y, hy⟩
  have sq : CommSq x' s (simplicialUndercategoryChange p' a (𝟙 C) ha) y' := ⟨by
    apply (simplicialUndercategoryHomEquiv p S).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id]
    exact w⟩
  refine ⟨(simplicialUndercategoryHomEquiv p' T sq.lift).val, ?_, ?_⟩
  · rw [← simplicialUndercategoryHomEquiv_naturality, sq.fac_left, Equiv.apply_symm_apply]
  · have hc := simplicialUndercategoryHomEquiv_change p' a (𝟙 C) ha sq.lift
    rw [Category.comp_id] at hc
    rw [← hc, sq.fac_right, Equiv.apply_symm_apply]

private theorem mono_bmap (f : A ⟶ A') (g : B ⟶ B') [Mono f] [Mono g] : Mono (bmap f g) :=
  LeanFormalizations.Quasicategories.simplicialJoin_map_mono f g

/-- Suppose that restriction along `a` is a trivial Kan fibration from the undercategory of
`Y'|A'`, and restriction along `b` is one from the overcategory of `Y'|B'`. Then restriction
along both is a trivial Kan fibration of two-sided slices. -/
theorem trivialKanFibrations_twoSidedSliceRestrict (a : A ⟶ A') (b : B ⟶ B')
    (Y' : simplicialJoin A' B' ⟶ C) {Y : simplicialJoin A B ⟶ C}
    (h : simplicialJoinBifunctor.map (a ×ₘ b) ≫ Y' = Y)
    {p' : A' ⟶ C} (hp' : simplicialJoinInl A' B' ≫ Y' = p') {p : A ⟶ C}
    (ha : a ≫ p' ≫ 𝟙 C = p)
    (hA : trivialKanFibrations (simplicialUndercategoryChange p' a (𝟙 C) ha))
    {q' : B' ⟶ C} (hq' : simplicialJoinInr A' B' ≫ Y' = q') {q : B ⟶ C} (hb : b ≫ q' = q)
    (hB : trivialKanFibrations (simplicialOvercategoryRestrict b hb)) :
    trivialKanFibrations (twoSidedSliceRestrict a b Y' h) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro S T s hs
  have : Mono s := hs
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨dS, hdS, eS⟩ : ∃ d, bmap (simplicialJoinInl A' S) (𝟙 B') ≫ d = Y' ∧
      (twoSidedSliceHomEquiv Y' S f).val = d := ⟨_, (twoSidedSliceHomEquiv Y' S f).property, rfl⟩
  obtain ⟨dT, hdT, eT⟩ : ∃ d, bmap (simplicialJoinInl A T) (𝟙 B) ≫ d = Y ∧
      (twoSidedSliceHomEquiv Y T g).val = d := ⟨_, (twoSidedSliceHomEquiv Y T g).property, rfl⟩
  have hST : bmap (bmap a (𝟙 S)) b ≫ dS = bmap (bmap (𝟙 A) s) (𝟙 B) ≫ dT := by
    have hw := congrArg (fun z ↦ (twoSidedSliceHomEquiv Y S z).val) sq.w
    rwa [twoSidedSliceHomEquiv_restrict, twoSidedSliceHomEquiv_naturality, eS, eT] at hw
  have hSr : simplicialJoinInr _ B' ≫ dS = q' := by
    rw [← hq', ← hdS, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  have hSl : simplicialJoinInl A' S ≫ simplicialJoinInl _ B' ≫ dS = p' := by
    rw [← hp', ← hdS, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality]
  -- First extend over `(A ⋆ T) ⋆ B'`, using the overcategories.
  have : Mono (bmap (𝟙 A) s) := mono_bmap _ _
  obtain ⟨e, he₁, he₂⟩ := over_lift b hb hB (bmap (𝟙 A) s) (bmap (bmap a (𝟙 S)) (𝟙 B') ≫ dS)
    (by rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, hSr]) dT
    (by
      have hYr : simplicialJoinInr A B ≫ Y = q := by
        rw [← h, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hq', hb]
      rw [← hYr, ← hdT, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp])
    (by rw [bmap_comp_assoc, Category.id_comp, Category.comp_id, hST])
  -- Then extend over `A' ⋆ (T ⋆ B')`, using the undercategories.
  have : Mono (bmap s (𝟙 B')) := mono_bmap _ _
  obtain ⟨z, hz₁, hz₂⟩ := under_lift a ha hA (bmap s (𝟙 B')) ((assoc A' S B').inv ≫ dS)
    (by rw [← Category.assoc, inl_assoc_inv, Category.assoc, hSl]) ((assoc A T B').inv ≫ e)
    (by
      have h₁ : simplicialJoinInl A T ≫ simplicialJoinInl _ B' ≫ e =
          simplicialJoinInl A S ≫ simplicialJoinInl _ B' ≫ bmap (bmap (𝟙 A) s) (𝟙 B') ≫ e := by
        rw [← Category.assoc (simplicialJoinInl _ B'), simplicialJoinInl_naturality,
          Category.assoc, ← Category.assoc (simplicialJoinInl A S), simplicialJoinInl_naturality,
          Category.id_comp]
      rw [← Category.assoc, inl_assoc_inv, Category.assoc, h₁, he₁,
        ← Category.assoc (simplicialJoinInl _ B'), simplicialJoinInl_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInl A S), simplicialJoinInl_naturality, Category.assoc,
        hSl, ← ha, Category.comp_id])
    (by
      rw [← bmap_id S B', ← Category.assoc, assoc_inv_naturality, ← Category.assoc,
        assoc_inv_naturality, Category.assoc, Category.assoc, he₁])
  have hd₁ : bmap (bmap (𝟙 A') s) (𝟙 B') ≫ (assoc A' T B').hom ≫ z = dS := by
    rw [← Category.assoc, assoc_naturality, Category.assoc, hz₁, Iso.hom_inv_id_assoc]
  have hd₂ : bmap (bmap a (𝟙 T)) b ≫ (assoc A' T B').hom ≫ z = dT := by
    have h₁ : bmap (bmap a (𝟙 T)) b = bmap (𝟙 _) b ≫ bmap (bmap a (𝟙 T)) (𝟙 B') := by
      rw [bmap_comp, Category.id_comp, Category.comp_id]
    rw [h₁, Category.assoc, ← Category.assoc (bmap (bmap a _) _), assoc_naturality, bmap_id,
      Category.assoc, hz₂, Iso.hom_inv_id_assoc, he₂]
  let l := (twoSidedSliceHomEquiv Y' T).symm ⟨(assoc A' T B').hom ≫ z, by
    change bmap _ _ ≫ _ = _
    rw [← hdS, ← hd₁, bmap_comp_assoc, simplicialJoinInl_naturality, Category.id_comp,
      Category.id_comp]⟩
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply (twoSidedSliceHomEquiv Y' S).injective
    apply Subtype.ext
    rw [twoSidedSliceHomEquiv_naturality, Equiv.apply_symm_apply, eS]
    exact hd₁
  · apply (twoSidedSliceHomEquiv Y T).injective
    apply Subtype.ext
    rw [twoSidedSliceHomEquiv_restrict, Equiv.apply_symm_apply, eT]
    exact hd₂

end Restriction

section Factorizations

variable {A B C : SSet.{u}}

/-- The diagram `Z : (A ⋆ Δ⁰) ⋆ (Δ⁰ ⋆ B) ⟶ C` glues `Y : A ⋆ B ⟶ C`, the cone `ℓ` under `Y|A` and
the cone `m` over `Y|B`. -/
structure IsLatchingMatchingDiagram (Y : simplicialJoin A B ⟶ C)
    (ℓ : simplicialJoin A (Δ[0] : SSet.{u}) ⟶ C) (m : simplicialJoin (Δ[0] : SSet.{u}) B ⟶ C)
    (Z : simplicialJoin (simplicialJoin A (Δ[0] : SSet.{u})) (simplicialJoin (Δ[0] : SSet.{u}) B) ⟶
      C) : Prop where
  /-- The restriction to `A ⋆ B` is `Y`. -/
  restrict : simplicialJoinBifunctor.map (simplicialJoinInl A Δ[0] ×ₘ simplicialJoinInr Δ[0] B) ≫
    Z = Y
  /-- The restriction to the left factor is `ℓ`. -/
  left : simplicialJoinInl _ _ ≫ Z = ℓ
  /-- The restriction to the right factor is `m`. -/
  right : simplicialJoinInr _ _ ≫ Z = m

/-- The edge of `C` between the two cone points of `Z`. If `ℓ` is a colimit diagram and `m` is a
limit diagram, it is the canonical edge from the colimit of `Y|A` to the limit of `Y|B`. -/
@[expose]
def latchingMatchingEdge
    (Z : simplicialJoin (simplicialJoin A (Δ[0] : SSet.{u})) (simplicialJoin (Δ[0] : SSet.{u}) B) ⟶
      C) : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ C :=
  simplicialJoinBifunctor.map (simplicialJoinInr A Δ[0] ×ₘ simplicialJoinInl Δ[0] B) ≫ Z

/-- The edge is the restriction of `Z` to the two cone points. -/
theorem map_comp_eq_latchingMatchingEdge
    (Z : simplicialJoin (simplicialJoin A (Δ[0] : SSet.{u})) (simplicialJoin (Δ[0] : SSet.{u}) B) ⟶
      C) : simplicialJoinBifunctor.map (simplicialJoinInr A Δ[0] ×ₘ simplicialJoinInl Δ[0] B) ≫ Z =
        latchingMatchingEdge Z :=
  rfl

/-- The source of the edge is the cone point of `ℓ`. -/
theorem IsLatchingMatchingDiagram.inl_edge {Y : simplicialJoin A B ⟶ C} {ℓ m Z}
    (h : IsLatchingMatchingDiagram Y ℓ m Z) :
    simplicialJoinInl Δ[0] Δ[0] ≫ latchingMatchingEdge Z = simplicialJoinInr A Δ[0] ≫ ℓ := by
  rw [latchingMatchingEdge, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, h.left]

/-- The target of the edge is the cone point of `m`. -/
theorem IsLatchingMatchingDiagram.inr_edge {Y : simplicialJoin A B ⟶ C} {ℓ m Z}
    (h : IsLatchingMatchingDiagram Y ℓ m Z) :
    simplicialJoinInr Δ[0] Δ[0] ≫ latchingMatchingEdge Z = simplicialJoinInl Δ[0] B ≫ m := by
  rw [latchingMatchingEdge, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, h.right]

private theorem exists_lift_point {X S : SSet.{u}} {f : X ⟶ S} (hf : trivialKanFibrations f)
    {T : SSet.{u}} (y : T ⟶ S) : ∃ x : T ⟶ X, x ≫ f = y := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  have := hf (initial.to T) (inferInstanceAs (Mono (initial.to T)))
  have sq : CommSq (initial.to X) (initial.to T) f y := ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- For a colimit diagram `ℓ` of `Y|A` and a limit diagram `m` of `Y|B` there is a diagram that
glues `Y`, `ℓ` and `m`. -/
theorem exists_isLatchingMatchingDiagram (Y : simplicialJoin A B ⟶ C)
    (ℓ : simplicialJoin A (Δ[0] : SSet.{u}) ⟶ C)
    (hℓ : simplicialJoinInl A Δ[0] ≫ ℓ = simplicialJoinInl A B ≫ Y) (cℓ : IsColimitDiagram ℓ)
    (m : simplicialJoin (Δ[0] : SSet.{u}) B ⟶ C)
    (hm : simplicialJoinInr Δ[0] B ≫ m = simplicialJoinInr A B ≫ Y) (cm : IsLimitDiagram m) :
    ∃ Z, IsLatchingMatchingDiagram Y ℓ m Z := by
  have tm : trivialKanFibrations (simplicialOvercategoryRestrict
      (p := m) (r := simplicialJoinInr Δ[0] B ≫ m) (simplicialJoinInr Δ[0] B) rfl) :=
    (Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict m).1 cm
  have tℓ := (isColimitDiagram_iff_trivialKanFibrations_restrict ℓ).1 cℓ
  obtain ⟨u, hu⟩ := exists_lift_point tm
    ((simplicialOvercategoryHomEquiv (simplicialJoinInr Δ[0] B ≫ m) A).symm ⟨Y, hm.symm⟩)
  let Y₁ := simplicialOvercategoryHomEquiv m A u
  have hY₁ : bmap (𝟙 A) (simplicialJoinInr Δ[0] B) ≫ Y₁.val = Y := by
    rw [← simplicialOvercategoryHomEquiv_restrict _ rfl, hu, Equiv.apply_symm_apply]
  obtain ⟨v, hv⟩ := exists_lift_point tℓ
    ((simplicialUndercategoryHomEquiv (simplicialJoinInl A Δ[0] ≫ ℓ) _).symm ⟨Y₁.val, by
      rw [hℓ, ← hY₁, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]⟩)
  let Z := simplicialUndercategoryHomEquiv ℓ _ v
  have hZ : bmap (simplicialJoinInl A Δ[0]) (𝟙 _) ≫ Z.val = Y₁.val := by
    have hc := simplicialUndercategoryHomEquiv_change ℓ (r := simplicialJoinInl A Δ[0] ≫ ℓ)
      (simplicialJoinInl A Δ[0]) (𝟙 C) (by simp) v
    rw [Category.comp_id (simplicialUndercategoryHomEquiv ℓ _ v).val] at hc
    rw [← hc, hv, Equiv.apply_symm_apply]
  refine ⟨Z.val, ?_, Z.property, ?_⟩
  · rw [← hY₁, ← hZ]
    change bmap _ _ ≫ _ = _
    rw [bmap_comp_assoc, Category.id_comp, Category.comp_id]
  · rw [← Y₁.property, ← hZ, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

/-- If `ℓ` is a colimit diagram and `m` is a limit diagram, restriction from the two-sided slice
of `Z` to that of `Y` is a trivial Kan fibration. -/
theorem IsLatchingMatchingDiagram.trivialKanFibrations_restrict {Y : simplicialJoin A B ⟶ C}
    {ℓ m Z} (h : IsLatchingMatchingDiagram Y ℓ m Z) (cℓ : IsColimitDiagram ℓ)
    (cm : IsLimitDiagram m) :
    trivialKanFibrations (twoSidedSliceRestrict _ _ Z h.restrict) :=
  trivialKanFibrations_twoSidedSliceRestrict _ _ Z h.restrict h.left _
    ((isColimitDiagram_iff_trivialKanFibrations_restrict ℓ).1 cℓ) h.right rfl
    ((Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict m).1 cm)

/-- For an ∞-category `C`, restriction from the two-sided slice of `Z` to that of the edge between
the two cone points is a trivial Kan fibration. -/
theorem trivialKanFibrations_twoSidedSliceRestrict_edge [C.Quasicategory]
    (Z : simplicialJoin (simplicialJoin A (Δ[0] : SSet.{u}))
      (simplicialJoin (Δ[0] : SSet.{u}) B) ⟶ C) :
    trivialKanFibrations (twoSidedSliceRestrict _ _ Z (map_comp_eq_latchingMatchingEdge Z)) :=
  trivialKanFibrations_twoSidedSliceRestrict _ _ Z (map_comp_eq_latchingMatchingEdge Z) rfl _
    (trivialKanFibrations_simplicialUndercategoryRestrict _
      (isRightAnodyne_simplicialRightConePoint A) _) rfl rfl
    (Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _
      (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point B) rfl)

private theorem categoricalEquivalences_of_trivialKan {X S : SSet.{u}} {f : X ⟶ S}
    (hf : trivialKanFibrations f) : categoricalEquivalences f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms hf

/-- **HTT Remark A.2.9.16, second equivalence.** Let `Y : A ⋆ B ⟶ C` be a diagram in an
∞-category, `ℓ` a colimit diagram of `Y|A` with vertex `L` and `m` a limit diagram of `Y|B` with
vertex `M`. The two-sided slices `C_{L / / M}` and `C_{Y|A / / Y|B}` are categorically equivalent
over `C`. -/
theorem IsLatchingMatchingDiagram.exists_categoricalEquivalence_twoSidedSlice [C.Quasicategory]
    {Y : simplicialJoin A B ⟶ C} {ℓ m Z} (h : IsLatchingMatchingDiagram Y ℓ m Z)
    (cℓ : IsColimitDiagram ℓ) (cm : IsLimitDiagram m) :
    ∃ Φ : twoSidedSlice (latchingMatchingEdge Z) ⟶ twoSidedSlice Y,
      categoricalEquivalences Φ ∧
        Φ ≫ twoSidedSliceProjection Y = twoSidedSliceProjection (latchingMatchingEdge Z) := by
  have tE := trivialKanFibrations_twoSidedSliceRestrict_edge Z
  obtain ⟨s, hs⟩ := exists_lift_point tE (𝟙 _)
  refine ⟨s ≫ twoSidedSliceRestrict _ _ Z h.restrict, ?_, ?_⟩
  · refine categoricalEquivalences.comp_mem _ _ ?_
      (categoricalEquivalences_of_trivialKan (h.trivialKanFibrations_restrict cℓ cm))
    exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_of_trivialKan tE)
      (hs ▸ categoricalEquivalences.id_mem _)
  · rw [Category.assoc, twoSidedSliceRestrict_projection]
    conv_rhs => rw [← Category.id_comp (twoSidedSliceProjection (latchingMatchingEdge Z)), ← hs]
    rw [Category.assoc, twoSidedSliceRestrict_projection]

/-- Let `Y : A ⋆ B ⟶ C` be a diagram in an ∞-category, `ℓ` a colimit diagram of `Y|A` with
vertex `L` and `m` a limit diagram of `Y|B` with vertex `M`. There is a categorical equivalence
from the ∞-category `C_{L / / M}` of factorizations `L ⟶ X ⟶ M` of the canonical edge to the
∞-category of extensions of `Y` along `A ⋆ B ⟶ (A ⋆ Δ⁰) ⋆ B`. It sends a factorization to an
extension with value `X` at the new object. -/
theorem IsLatchingMatchingDiagram.exists_categoricalEquivalence_extensions [C.Quasicategory]
    {Y : simplicialJoin A B ⟶ C} {ℓ m Z} (h : IsLatchingMatchingDiagram Y ℓ m Z)
    (cℓ : IsColimitDiagram ℓ) (cm : IsLimitDiagram m) :
    ∃ Φ : twoSidedSlice (latchingMatchingEdge Z) ⟶ diagramExtensions
        (simplicialJoinBifunctor.map (simplicialJoinInl A (Δ[0] : SSet.{u}) ×ₘ 𝟙 B)) Y,
      categoricalEquivalences Φ ∧
        Φ ≫ diagramExtensionsEval _ Y
            (simplicialJoinInr A Δ[0] ≫ simplicialJoinInl (simplicialJoin A Δ[0]) B) =
          twoSidedSliceProjection (latchingMatchingEdge Z) := by
  obtain ⟨Φ, hΦ, hp⟩ := h.exists_categoricalEquivalence_twoSidedSlice cℓ cm
  exact ⟨Φ ≫ twoSidedSliceToExtensions Y, categoricalEquivalences.comp_mem _ _ hΦ
    (categoricalEquivalences_twoSidedSliceToExtensions Y), by
      rw [Category.assoc, twoSidedSliceToExtensions_eval, hp]⟩

end Factorizations

end

end HigherToposTheory
