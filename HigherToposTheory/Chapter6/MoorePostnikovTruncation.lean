module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter5.SpacesEdgeTransport
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter5.TruncatedObjects
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import all HigherToposTheory.Chapter1.SpacesComponents

/-!
# Functorial Moore–Postnikov truncation on Kan complexes and `spaces`

For each `n : ℕ` and simplicial set `K : SSet.{u}`, we define the Moore–Postnikov `n`-truncation
`moorePostnikovObj n K` as the quotient of `K` by the equivalence relation `skeletallyEq n K`
identifying two simplices whenever they agree on all faces of dimension `≤ n`.

## Main results

- `moorePostnikovObj n K`, `moorePostnikovProj n K`, `moorePostnikovMap n f`,
  `moorePostnikovProdIso n K L`: strict functoriality, natural quotient projection, bijectivity in
  degrees `≤ n`, and strict preservation of binary products.
- `moorePostnikovObj_kanComplex`: if `K` is a Kan complex, then `moorePostnikovObj n K` is a Kan
  complex (proved by an elementary cone induction in degrees `≥ n + 3`).
- `moorePostnikovProj_fibration` and `hasLiftingProperty_boundary_moorePostnikovProj`:
  `moorePostnikovProj n K : K ⟶ moorePostnikovObj n K` is a Kan fibration with the right lifting
  property against `(∂Δ[j]).ι` for all `j ≤ n + 1`.
- `isHomotopyTruncated_moorePostnikovObj`: `moorePostnikovObj n K` is `n`-truncated.
- `moorePostnikovEnrichedFunctor n`, `spacesTrunc n`, `spacesTruncUnit n`, and
  `spacesTruncUnit_component_edge`: the induced endofunctor of `spaces.{u}` together with its
  natural transformation `𝟙 spaces.{u} ⟶ spacesTrunc n` whose component at `K` is
  `spacesEdge (moorePostnikovProj n K.obj)`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory HomotopicalAlgebra Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Skeletal quotient `moorePostnikovObj` and strict product preservation -/

section MoorePostnikovBasic

/-- Two `r`-simplices of `K` are `n`-skeletally equivalent if they have the same restriction along
every map from a simplex of dimension `≤ n`. -/
def skeletallyEq (n : ℕ) (K : SSet.{u}) {r : SimplexCategoryᵒᵖ} (σ τ : K.obj r) : Prop :=
  ∀ (j : SimplexCategory) (_ : j.len ≤ n) (α : j ⟶ r.unop), K.map α.op σ = K.map α.op τ

/-- The setoid of `n`-skeletal equivalence on `r`-simplices of `K`. -/
def skeletallyEqSetoid (n : ℕ) (K : SSet.{u}) (r : SimplexCategoryᵒᵖ) : Setoid (K.obj r) where
  r := skeletallyEq n K
  iseqv :=
    ⟨fun _ _ _ _ ↦ rfl,
     fun h j hj α ↦ (h j hj α).symm,
     fun h₁ h₂ j hj α ↦ (h₁ j hj α).trans (h₂ j hj α)⟩

/-- `skeletallyEq` is preserved by all simplicial structure maps. -/
theorem skeletallyEq_map {n : ℕ} {K : SSet.{u}} {r r' : SimplexCategoryᵒᵖ} (β : r ⟶ r')
    {σ τ : K.obj r} (h : skeletallyEq n K σ τ) :
    skeletallyEq n K (K.map β σ) (K.map β τ) := by
  intro j hj α
  change (K.map β ≫ K.map α.op) σ = (K.map β ≫ K.map α.op) τ
  rw [← Functor.map_comp]
  exact h j hj (α ≫ β.unop)

/-- `skeletallyEq` is preserved by all maps of simplicial sets. -/
theorem skeletallyEq_app {n : ℕ} {K L : SSet.{u}} (f : K ⟶ L) {r : SimplexCategoryᵒᵖ}
    {σ τ : K.obj r} (h : skeletallyEq n K σ τ) :
    skeletallyEq n L (f.app r σ) (f.app r τ) := by
  intro j hj α
  have hn (x : K.obj r) : L.map α.op (f.app r x) = f.app (op j) (K.map α.op x) :=
    (ConcreteCategory.congr_hom (f.naturality α.op) x).symm
  rw [hn σ, hn τ, h j hj α]

/-- The `n`-th Moore–Postnikov truncation of a simplicial set `K`. -/
def moorePostnikovObj (n : ℕ) (K : SSet.{u}) : SSet.{u} where
  obj r := Quotient (skeletallyEqSetoid n K r)
  map {r r'} β := TypeCat.ofHom (Quotient.map' (K.map β) (fun _ _ h ↦ skeletallyEq_map β h))
  map_id r := by
    ext x
    induction x using Quotient.ind with
    | _ σ =>
      change Quotient.mk (skeletallyEqSetoid n K r) (K.map (𝟙 r) σ) = _
      rw [K.map_id]
      rfl
  map_comp {r₁ r₂ r₃} β γ := by
    ext x
    induction x using Quotient.ind with
    | _ σ =>
      change Quotient.mk (skeletallyEqSetoid n K r₃) (K.map (β ≫ γ) σ) =
        Quotient.mk (skeletallyEqSetoid n K r₃) (K.map γ (K.map β σ))
      rw [K.map_comp]
      rfl

/-- The canonical quotient projection `K ⟶ moorePostnikovObj n K`. -/
def moorePostnikovProj (n : ℕ) (K : SSet.{u}) : K ⟶ moorePostnikovObj n K where
  app r := TypeCat.ofHom (Quotient.mk (skeletallyEqSetoid n K r))
  naturality _ _ _ := rfl

/-- Functoriality of `moorePostnikovObj n` on simplicial maps. -/
def moorePostnikovMap (n : ℕ) {K L : SSet.{u}} (f : K ⟶ L) :
    moorePostnikovObj n K ⟶ moorePostnikovObj n L where
  app r := TypeCat.ofHom (Quotient.map' (f.app r) (fun _ _ h ↦ skeletallyEq_app f h))
  naturality r r' β := by
    ext x
    induction x using Quotient.ind with
    | _ σ =>
      change Quotient.mk (skeletallyEqSetoid n L r') (f.app r' (K.map β σ)) =
        Quotient.mk (skeletallyEqSetoid n L r') (L.map β (f.app r σ))
      have hn := ConcreteCategory.congr_hom (f.naturality β) σ
      exact congrArg (Quotient.mk _) hn

@[simp]
theorem moorePostnikovMap_id (n : ℕ) (K : SSet.{u}) :
    moorePostnikovMap n (𝟙 K) = 𝟙 (moorePostnikovObj n K) := by
  apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro x
  induction x using Quotient.ind with
  | _ σ => rfl

@[simp]
theorem moorePostnikovMap_comp (n : ℕ) {K L M : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M) :
    moorePostnikovMap n (f ≫ g) = moorePostnikovMap n f ≫ moorePostnikovMap n g := by
  apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro x
  induction x using Quotient.ind with
  | _ σ => rfl

@[reassoc (attr := simp)]
theorem moorePostnikovProj_naturality (n : ℕ) {K L : SSet.{u}} (f : K ⟶ L) :
    f ≫ moorePostnikovProj n L = moorePostnikovProj n K ≫ moorePostnikovMap n f := by
  apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro σ; rfl

/-- `moorePostnikovProj n K` is surjective in every simplicial degree. -/
theorem moorePostnikovProj_surjective (n : ℕ) (K : SSet.{u}) (r : SimplexCategoryᵒᵖ) :
    Function.Surjective ((moorePostnikovProj n K).app r) :=
  Quotient.mk_surjective

/-- In degrees `≤ n`, `skeletallyEq` is equality. -/
theorem skeletallyEq_iff_eq_of_le {n : ℕ} {K : SSet.{u}} {r : SimplexCategoryᵒᵖ}
    (hr : r.unop.len ≤ n) {σ τ : K.obj r} :
    skeletallyEq n K σ τ ↔ σ = τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (skeletallyEqSetoid n K r).iseqv.refl _⟩
  have h1 := h r.unop hr (𝟙 r.unop)
  simpa only [op_id, K.map_id, ConcreteCategory.id_apply] using h1

/-- `moorePostnikovProj n K` is bijective in degrees `≤ n`. -/
theorem moorePostnikovProj_bijective_of_le (n : ℕ) (K : SSet.{u}) {r : SimplexCategoryᵒᵖ}
    (hr : r.unop.len ≤ n) :
    Function.Bijective ((moorePostnikovProj n K).app r) := by
  refine ⟨fun σ τ h ↦ ?_, moorePostnikovProj_surjective n K r⟩
  exact (skeletallyEq_iff_eq_of_le hr).1 (Quotient.exact h)

/-- Two simplices of `moorePostnikovObj n K` are equal iff they agree on all simplices of
dimension `≤ n`. -/
theorem moorePostnikovObj_ext {n : ℕ} {K : SSet.{u}} {r : SimplexCategoryᵒᵖ}
    {x y : (moorePostnikovObj n K).obj r}
    (h : ∀ (j : SimplexCategory) (_ : j.len ≤ n) (α : j ⟶ r.unop),
      (moorePostnikovObj n K).map α.op x = (moorePostnikovObj n K).map α.op y) :
    x = y := by
  induction x using Quotient.ind with
  | _ σ =>
    induction y using Quotient.ind with
    | _ τ =>
      apply Quotient.sound
      intro j hj α
      exact (moorePostnikovProj_bijective_of_le n K (r := op j) hj).1 (h j hj α)

/-- Equivalence characterization for `moorePostnikovObj` on morphisms from `Δ[m]`. -/
theorem moorePostnikovObj_hom_ext {n m : ℕ} {K : SSet.{u}}
    {f g : (Δ[m] : SSet.{u}) ⟶ moorePostnikovObj n K}
    (h : ∀ (j : ℕ) (_ : j ≤ n) (α : ⦋j⦌ ⟶ ⦋m⦌), stdSimplex.map α ≫ f = stdSimplex.map α ≫ g) :
    f = g := by
  apply SSet.yonedaEquiv.injective
  apply moorePostnikovObj_ext
  intro j hj α
  have hNat (u : (Δ[m] : SSet.{u}) ⟶ moorePostnikovObj n K) :
      (moorePostnikovObj n K).map α.op (SSet.yonedaEquiv u) =
        SSet.yonedaEquiv (stdSimplex.map α ≫ u) := by
    have hn : u.app (op j) ((Δ[m] : SSet.{u}).map α.op (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))) =
        (moorePostnikovObj n K).map α.op (u.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))) :=
      ConcreteCategory.congr_hom (u.naturality α.op) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))
    change (moorePostnikovObj n K).map α.op (u.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))) =
      u.app (op j) ((stdSimplex.map α).app (op j) (stdSimplex.objEquiv.symm (𝟙 j)))
    rw [← hn]
    congr 1
  rw [hNat f, hNat g]
  exact congrArg SSet.yonedaEquiv (h j.len hj α)

/-- `moorePostnikovObj n` strictly preserves binary products. -/
def moorePostnikovProdIso (n : ℕ) (K L : SSet.{u}) :
    moorePostnikovObj n (K ⊗ L) ≅ moorePostnikovObj n K ⊗ moorePostnikovObj n L where
  hom := lift (moorePostnikovMap n (fst K L)) (moorePostnikovMap n (snd K L))
  inv :=
    { app := fun r ↦ TypeCat.ofHom fun p ↦
        Quotient.liftOn₂ p.1 p.2
          (fun σ τ ↦ Quotient.mk (skeletallyEqSetoid n (K ⊗ L) r) (σ, τ))
          (fun σ₁ τ₁ σ₂ τ₂ h₁ h₂ ↦ Quotient.sound fun j hj α ↦
            Prod.ext (h₁ j hj α) (h₂ j hj α))
      naturality := fun r r' β ↦ by
        ext ⟨x, y⟩
        induction x using Quotient.ind with
        | _ σ =>
          induction y using Quotient.ind with
          | _ τ => rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro x
    induction x using Quotient.ind with
    | _ p => cases p; rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
    induction x using Quotient.ind with
    | _ σ =>
      induction y using Quotient.ind with
      | _ τ => rfl

@[reassoc]
theorem moorePostnikovProj_prod (n : ℕ) (K L : SSet.{u}) :
    moorePostnikovProj n (K ⊗ L) ≫ (moorePostnikovProdIso n K L).hom =
      moorePostnikovProj n K ⊗ₘ moorePostnikovProj n L := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [moorePostnikovProdIso]
  · simp [moorePostnikovProdIso]

end MoorePostnikovBasic

/-! ### Section 2: `moorePostnikovObj n K` is a Kan complex and `moorePostnikovProj n K` is a
Kan fibration -/

section MoorePostnikovKan

/-- Left inverse to `Fin.succAbove j` on elements `≠ j`. -/
private def finPredAbove {m : ℕ} (j y : Fin (m + 2)) : Fin (m + 1) :=
  if h : y.val < j.val then ⟨y.val, by omega⟩ else ⟨y.val - 1, by omega⟩

private theorem finPredAbove_monotone {m : ℕ} (j : Fin (m + 2)) :
    Monotone (finPredAbove j) := by
  intro a b hab
  unfold finPredAbove
  have h : a.val ≤ b.val := hab
  split_ifs <;> simp <;> omega

private theorem succAbove_finPredAbove {m : ℕ} {j y : Fin (m + 2)} (hy : y ≠ j) :
    j.succAbove (finPredAbove j y) = y := by
  have hne : y.val ≠ j.val := fun h ↦ hy (Fin.ext h)
  unfold finPredAbove
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt]
    · exact Fin.ext rfl
    · exact h
  · rw [Fin.succAbove_of_le_castSucc]
    · exact Fin.ext (by change (y.val - 1) + 1 = y.val; omega)
    · change j.val ≤ y.val - 1; omega

/-- Every map `α : ⦋k⦌ ⟶ ⦋m + 1⦌` with `k + 1 ≤ m` misses at least one vertex `j ≠ i`. -/
private theorem exists_factor_through_δ_ne {k m : ℕ} (hk : k + 1 ≤ m) (i : Fin (m + 2))
    (α : ⦋k⦌ ⟶ ⦋m + 1⦌) :
    ∃ (j : Fin (m + 2)) (_ : j ≠ i) (β : ⦋k⦌ ⟶ ⦋m⦌),
      β ≫ SimplexCategory.δ j = α := by
  let img : Finset (Fin (m + 2)) := Finset.univ.image (fun t : Fin (k + 1) ↦ α.toOrderHom t)
  have hcard : img.card ≤ k + 1 := Finset.card_image_le.trans (by simp)
  have hcompl : (Finset.univ.erase i).card = m + 1 := by simp
  have hlt : img.card < (Finset.univ.erase i).card := by omega
  obtain ⟨j, hjErase, hjNotImg⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hji : j ≠ i := Finset.ne_of_mem_erase hjErase
  have hjNot : ∀ t : Fin (k + 1), α.toOrderHom t ≠ j := fun t h ↦
    hjNotImg (Finset.mem_image.2 ⟨t, Finset.mem_univ t, h⟩)
  let β : ⦋k⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
    ⟨fun t ↦ finPredAbove j (α.toOrderHom t), fun t₁ t₂ ht ↦
      finPredAbove_monotone j (α.toOrderHom.monotone ht)⟩
  refine ⟨j, hji, β, ?_⟩
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
  exact succAbove_finPredAbove (hjNot t)

/-- Helper for the cone induction: given `n`-skeleton `f` and fillers on all injective
`(n + 1)`-simplices containing `0`, construct compatible fillers on all injective `(n + d + 1)`-simplices
containing `0` for all `d ≥ 0`. -/
private theorem injective_δ_toOrderHom {m : ℕ} (a : Fin (m + 2)) :
    Function.Injective (SimplexCategory.δ a).toOrderHom :=
  Fin.succAbove_right_injective

private theorem exists_cone_fillers {n m : ℕ} {K : SSet.{u}} [K.KanComplex]
    (f : ∀ (k : ℕ), k ≤ n → (⦋k⦌ ⟶ ⦋m⦌) → (Δ[k] ⟶ K))
    (hf_nat : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
      (α : ⦋k₁⦌ ⟶ ⦋k₂⦌) (β : ⦋k₂⦌ ⟶ ⦋m⦌),
      stdSimplex.map α ≫ f k₂ hk₂ β = f k₁ hk₁ (α ≫ β))
    (base : ∀ (β : ⦋n + 1⦌ ⟶ ⦋m⦌), Function.Injective β.toOrderHom → β.toOrderHom 0 = 0 →
      ∃ σ : Δ[n + 1] ⟶ K, ∀ a : Fin (n + 2),
        stdSimplex.δ a ≫ σ = f n le_rfl (SimplexCategory.δ a ≫ β))
    (t : ℕ) :
    ∃ σ : ∀ (β : ⦋n + t + 1⦌ ⟶ ⦋m⦌), Function.Injective β.toOrderHom → β.toOrderHom 0 = 0 →
        (Δ[n + t + 1] ⟶ K),
      ∀ (β : ⦋n + t + 1⦌ ⟶ ⦋m⦌) (hβ : Function.Injective β.toOrderHom) (hβ0 : β.toOrderHom 0 = 0),
        ∀ (γ : ⦋n⦌ ⟶ ⦋n + t + 1⦌), stdSimplex.map γ ≫ σ β hβ hβ0 = f n le_rfl (γ ≫ β) := by
  suffices hStrong : ∀ t : ℕ,
      ∃ (σ : ∀ (d : ℕ), d ≤ t → ∀ (β : ⦋n + d + 1⦌ ⟶ ⦋m⦌),
          Function.Injective β.toOrderHom → β.toOrderHom 0 = 0 → (Δ[n + d + 1] ⟶ K)),
        (∀ (β : ⦋n + 1⦌ ⟶ ⦋m⦌) (hβ : Function.Injective β.toOrderHom) (hβ0 : β.toOrderHom 0 = 0)
          (a : Fin (n + 2)),
          stdSimplex.δ a ≫ σ 0 (Nat.zero_le t) β hβ hβ0 = f n le_rfl (SimplexCategory.δ a ≫ β)) ∧
        (∀ (d : ℕ) (hd : d + 1 ≤ t) (β : ⦋n + (d + 1) + 1⦌ ⟶ ⦋m⦌)
          (hβ : Function.Injective β.toOrderHom) (hβ0 : β.toOrderHom 0 = 0)
          (a : Fin (n + (d + 1) + 2)) (ha : a ≠ 0),
          stdSimplex.δ a ≫ σ (d + 1) hd β hβ hβ0 =
            σ d (Nat.le_of_succ_le hd) (SimplexCategory.δ a ≫ β)
              (hβ.comp (injective_δ_toOrderHom a))
              (by
                change β.toOrderHom (a.succAbove 0) = 0
                rw [Fin.succAbove_of_castSucc_lt a 0 (Fin.pos_of_ne_zero ha), Fin.castSucc_zero,
                  hβ0])) by
    obtain ⟨σ, hBase, hStep⟩ := hStrong t
    have hSkel : ∀ (d : ℕ) (hd : d ≤ t) (β : ⦋n + d + 1⦌ ⟶ ⦋m⦌)
        (hβ : Function.Injective β.toOrderHom) (hβ0 : β.toOrderHom 0 = 0)
        (γ : ⦋n⦌ ⟶ ⦋n + d + 1⦌),
        stdSimplex.map γ ≫ σ d hd β hβ hβ0 = f n le_rfl (γ ≫ β) := by
      intro d
      induction d with
      | zero =>
        intro hd β hβ hβ0 γ
        let img : Finset (Fin (n + 2)) := Finset.univ.image (fun x ↦ γ.toOrderHom x)
        have hcard : img.card ≤ n + 1 := Finset.card_image_le.trans (by simp)
        have hlt : img.card < (Finset.univ : Finset (Fin (n + 2))).card := by simp; omega
        obtain ⟨a, _, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have haNot' : ∀ x : Fin (n + 1), γ.toOrderHom x ≠ a := fun x h ↦
          haNot (Finset.mem_image.2 ⟨x, Finset.mem_univ x, h⟩)
        let γ' : ⦋n⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
          ⟨fun x ↦ finPredAbove a (γ.toOrderHom x), fun x₁ x₂ hx ↦
            finPredAbove_monotone a (γ.toOrderHom.monotone hx)⟩
        have hγ : γ' ≫ SimplexCategory.δ a = γ := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x
          exact succAbove_finPredAbove (haNot' x)
        rw [← hγ, stdSimplex.map_comp, Category.assoc]
        change stdSimplex.map γ' ≫ (stdSimplex.δ a ≫ σ 0 hd β hβ hβ0) = _
        rw [hBase β hβ hβ0 a, hf_nat le_rfl le_rfl γ' (SimplexCategory.δ a ≫ β),
          ← Category.assoc]
      | succ d ih =>
        intro hd β hβ hβ0 γ
        let img : Finset (Fin (n + (d + 1) + 2)) := Finset.univ.image (fun x ↦ γ.toOrderHom x)
        have hcard : img.card ≤ n + 1 := Finset.card_image_le.trans (by simp)
        have hlt : img.card < (Finset.univ.erase (0 : Fin (n + (d + 1) + 2))).card := by
          simp; omega
        obtain ⟨a, haErase, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase haErase
        have haNot' : ∀ x : Fin (n + 1), γ.toOrderHom x ≠ a := fun x h ↦
          haNot (Finset.mem_image.2 ⟨x, Finset.mem_univ x, h⟩)
        let γ' : ⦋n⦌ ⟶ ⦋n + d + 1⦌ := SimplexCategory.Hom.mk
          ⟨fun x ↦ finPredAbove a (γ.toOrderHom x), fun x₁ x₂ hx ↦
            finPredAbove_monotone a (γ.toOrderHom.monotone hx)⟩
        have hγ : γ' ≫ SimplexCategory.δ a = γ := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x
          exact succAbove_finPredAbove (haNot' x)
        rw [← hγ, stdSimplex.map_comp, Category.assoc]
        change stdSimplex.map γ' ≫ (stdSimplex.δ a ≫ σ (d + 1) hd β hβ hβ0) = _
        rw [hStep d hd β hβ hβ0 a ha0]
        exact (ih (Nat.le_of_succ_le hd) (SimplexCategory.δ a ≫ β) _ _ γ').trans (by
          rw [Category.assoc])
    exact ⟨σ t le_rfl, hSkel t le_rfl⟩
  intro t
  induction t with
  | zero =>
    choose σ₀ hσ₀ using base
    refine ⟨fun d hd ↦ ?_, ?_, fun d hd ↦ by omega⟩
    · obtain rfl : d = 0 := Nat.le_zero.1 hd
      exact σ₀
    · exact hσ₀
  | succ t ih =>
    obtain ⟨σ, hBase, hStep⟩ := ih
    have hNext : ∀ (β : ⦋n + (t + 1) + 1⦌ ⟶ ⦋m⦌) (hβ : Function.Injective β.toOrderHom)
        (hβ0 : β.toOrderHom 0 = 0),
        ∃ w : Δ[n + (t + 1) + 1] ⟶ K,
          ∀ (a : Fin (n + (t + 1) + 2)) (ha : a ≠ 0),
            stdSimplex.δ a ≫ w =
              σ t le_rfl (SimplexCategory.δ a ≫ β)
                (hβ.comp (injective_δ_toOrderHom a))
                (by
                  change β.toOrderHom (a.succAbove 0) = 0
                  rw [Fin.succAbove_of_castSucc_lt a 0 (Fin.pos_of_ne_zero ha), Fin.castSucc_zero,
                    hβ0]) := by
      intro β hβ hβ0
      let faceFn : ∀ (a : Fin ((n + t + 1) + 2)) (_ : a ≠ 0), Δ[n + t + 1] ⟶ K :=
        fun a ha ↦ σ t le_rfl (SimplexCategory.δ a ≫ β)
          (hβ.comp (injective_δ_toOrderHom a))
          (by
            change β.toOrderHom (a.succAbove 0) = 0
            rw [Fin.succAbove_of_castSucc_lt a 0 (Fin.pos_of_ne_zero ha), Fin.castSucc_zero, hβ0])
      have hComp : horn.IsCompatible faceFn := by
        rw [horn.isCompatible_iff]
        intro j k hj hk hjk
        have hkj : (j.castPred (Fin.ne_last_of_lt hjk) : Fin (n + t + 2)) ≤
            k.pred (Fin.ne_zero_of_lt hjk) := by
          change (j.castPred _).val ≤ (k.pred _).val
          have h1 : (j.castPred (Fin.ne_last_of_lt hjk)).val = j.val :=
            congrArg Fin.val (Fin.castSucc_castPred j (Fin.ne_last_of_lt hjk))
          have h2 : (k.pred (Fin.ne_zero_of_lt hjk)).val = k.val - 1 := Fin.val_pred _ _
          have : j.val < k.val := hjk
          omega
        have hSimp : SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ SimplexCategory.δ j =
            SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ SimplexCategory.δ k := by
          have h1 := SimplexCategory.δ_comp_δ (n := n + t) (i := j.castPred (Fin.ne_last_of_lt hjk))
            (j := k.pred (Fin.ne_zero_of_lt hjk)) hkj
          have hj' : (j.castPred (Fin.ne_last_of_lt hjk)).castSucc = j := Fin.castSucc_castPred _ _
          have hk' : (k.pred (Fin.ne_zero_of_lt hjk)).succ = k := Fin.succ_pred _ _
          rw [hj', hk'] at h1
          exact h1.symm
        cases t with
        | zero =>
          dsimp only [faceFn]
          have hL := hBase (SimplexCategory.δ j ≫ β) (hβ.comp (injective_δ_toOrderHom j))
            (by
              change β.toOrderHom (j.succAbove 0) = 0
              rw [Fin.succAbove_of_castSucc_lt j 0 (Fin.pos_of_ne_zero hj), Fin.castSucc_zero, hβ0])
            (k.pred (Fin.ne_zero_of_lt hjk))
          have hR := hBase (SimplexCategory.δ k ≫ β) (hβ.comp (injective_δ_toOrderHom k))
            (by
              change β.toOrderHom (k.succAbove 0) = 0
              rw [Fin.succAbove_of_castSucc_lt k 0 (Fin.pos_of_ne_zero hk), Fin.castSucc_zero, hβ0])
            (j.castPred (Fin.ne_last_of_lt hjk))
          rw [hL, hR, ← Category.assoc, ← Category.assoc, hSimp]
        | succ t' =>
          have hjPos : j.castPred (Fin.ne_last_of_lt hjk) ≠ 0 := by
            intro h
            apply hj
            have h1 : (j.castPred (Fin.ne_last_of_lt hjk)).val = j.val :=
              congrArg Fin.val (Fin.castSucc_castPred j (Fin.ne_last_of_lt hjk))
            have h2 : (j.castPred (Fin.ne_last_of_lt hjk)).val = 0 := congrArg Fin.val h
            exact Fin.ext (h1.symm.trans h2)
          have hkPos : k.pred (Fin.ne_zero_of_lt hjk) ≠ 0 := by
            intro h
            have h1 : k.val - 1 = 0 := congrArg Fin.val h
            have h2 : j.val < k.val := hjk
            have h3 : 0 < j.val := Fin.pos_of_ne_zero hj
            omega
          dsimp only [faceFn]
          have hL := hStep t' le_rfl (SimplexCategory.δ j ≫ β) (hβ.comp (injective_δ_toOrderHom j))
            (by
              change β.toOrderHom (j.succAbove 0) = 0
              rw [Fin.succAbove_of_castSucc_lt j 0 (Fin.pos_of_ne_zero hj), Fin.castSucc_zero, hβ0])
            (k.pred (Fin.ne_zero_of_lt hjk)) hkPos
          have hR := hStep t' le_rfl (SimplexCategory.δ k ≫ β) (hβ.comp (injective_δ_toOrderHom k))
            (by
              change β.toOrderHom (k.succAbove 0) = 0
              rw [Fin.succAbove_of_castSucc_lt k 0 (Fin.pos_of_ne_zero hk), Fin.castSucc_zero, hβ0])
            (j.castPred (Fin.ne_last_of_lt hjk)) hjPos
          rw [hL, hR]
          have hEq : SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ SimplexCategory.δ j ≫ β =
              SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ SimplexCategory.δ k ≫ β := by
            rw [← Category.assoc, ← Category.assoc, hSimp]
          have hCongr : ∀ {β₁ β₂ : ⦋n + t' + 1⦌ ⟶ ⦋m⦌} (h : β₁ = β₂)
              (h₁ : Function.Injective β₁.toOrderHom) (h₁₀ : β₁.toOrderHom 0 = 0)
              (h₂ : Function.Injective β₂.toOrderHom) (h₂₀ : β₂.toOrderHom 0 = 0),
              σ t' (Nat.le_of_succ_le le_rfl) β₁ h₁ h₁₀ =
                σ t' (Nat.le_of_succ_le le_rfl) β₂ h₂ h₂₀ := by
            rintro _ _ rfl _ _ _ _; rfl
          exact hCongr hEq _ _ _ _
      exact hComp.exists_lift_of_kanComplex
    choose σTop hσTop using hNext
    refine ⟨fun d hd ↦ if hdt : d ≤ t then σ d hdt else
        (Nat.le_antisymm hd (Nat.succ_le_of_lt (Nat.lt_of_not_ge hdt))) ▸ σTop, ?_, ?_⟩
    · intro β hβ hβ0 a
      simp only [Nat.zero_le, ↓reduceDIte]
      exact hBase β hβ hβ0 a
    · intro d hd β hβ hβ0 a ha
      by_cases hdt : d + 1 ≤ t
      · have hd' : d ≤ t := Nat.le_of_succ_le hdt
        simp only [hdt, hd', ↓reduceDIte]
        exact hStep d hdt β hβ hβ0 a ha
      · have hdeq : d = t := by omega
        subst hdeq
        have hnot : ¬(d + 1 ≤ d) := by omega
        simp only [hnot, le_refl, ↓reduceDIte]
        exact hσTop β hβ hβ0 a ha

/-- **Moore–Postnikov truncation preserves Kan complexes.** If `K` is a Kan complex, then
`moorePostnikovObj n K` is a Kan complex. -/
instance moorePostnikovObj_kanComplex (n : ℕ) (K : SSet.{u}) [K.KanComplex] :
    (moorePostnikovObj n K).KanComplex := by
  rw [SSet.KanComplex.iff]
  intro r i f hf
  by_cases hr1 : r ≤ n
  · have hLift : ∀ (j : Fin (r + 2)) (hj : j ≠ i),
        ∃ u : Δ[r] ⟶ K, u ≫ moorePostnikovProj n K = f j hj := fun j hj ↦ by
      obtain ⟨s, hs⟩ := moorePostnikovProj_surjective n K (op ⦋r⦌) (SSet.yonedaEquiv (f j hj))
      refine ⟨SSet.yonedaEquiv.symm s, SSet.yonedaEquiv.injective ?_⟩
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hs
    choose u hu using hLift
    have huComp : horn.IsCompatible u := by
      cases r with
      | zero => trivial
      | succ r' =>
        rw [horn.isCompatible_iff] at hf ⊢
        intro j k hj hk hjk
        apply SSet.yonedaEquiv.injective
        apply (moorePostnikovProj_bijective_of_le n K (r := op ⦋r'⦌) (by change r' ≤ n; omega)).1
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
          hu, hu, hf j k hj hk hjk]
    obtain ⟨w, hw⟩ := huComp.exists_lift_of_kanComplex
    refine ⟨w ≫ moorePostnikovProj n K, fun j hj ↦ ?_⟩
    rw [← Category.assoc, hw j hj, hu j hj]
  · by_cases hr2 : r = n + 1
    · subst hr2
      have hLift : ∀ (j : Fin (n + 3)) (hj : j ≠ i),
          ∃ u : Δ[n + 1] ⟶ K, u ≫ moorePostnikovProj n K = f j hj := fun j hj ↦ by
        obtain ⟨s, hs⟩ := moorePostnikovProj_surjective n K (op ⦋n + 1⦌) (SSet.yonedaEquiv (f j hj))
        refine ⟨SSet.yonedaEquiv.symm s, SSet.yonedaEquiv.injective ?_⟩
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hs
      choose u hu using hLift
      have huComp : horn.IsCompatible u := by
        rw [horn.isCompatible_iff] at hf ⊢
        intro j k hj hk hjk
        apply SSet.yonedaEquiv.injective
        apply (moorePostnikovProj_bijective_of_le n K (r := op ⦋n⦌) le_rfl).1
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
          hu, hu, hf j k hj hk hjk]
      obtain ⟨w, hw⟩ := huComp.exists_lift_of_kanComplex
      refine ⟨w ≫ moorePostnikovProj n K, fun j hj ↦ ?_⟩
      rw [← Category.assoc, hw j hj, hu j hj]
    · have hrGe : n + 2 ≤ r := by omega
      let g : (Λ[r + 1, i] : SSet.{u}) ⟶ moorePostnikovObj n K := hf.desc
      have hg (j : Fin (r + 2)) (hj : j ≠ i) : horn.ι i j hj ≫ g = f j hj :=
        hf.ι_desc j hj
      have hSkelExist : ∀ (k : ℕ) (_ : k ≤ n) (α : ⦋k⦌ ⟶ ⦋r + 1⦌),
          ∃ s : Δ[k] ⟶ K, ∀ (j : Fin (r + 2)) (hj : j ≠ i) (β : ⦋k⦌ ⟶ ⦋r⦌),
            β ≫ SimplexCategory.δ j = α → s ≫ moorePostnikovProj n K = stdSimplex.map β ≫ f j hj := by
        intro k hk α
        obtain ⟨j₀, hj₀, β₀, hβ₀⟩ := exists_factor_through_δ_ne (by omega : k + 1 ≤ r) i α
        obtain ⟨sRaw, hsRaw⟩ := moorePostnikovProj_surjective n K (op ⦋k⦌)
          (SSet.yonedaEquiv (stdSimplex.map β₀ ≫ f j₀ hj₀))
        refine ⟨SSet.yonedaEquiv.symm sRaw, fun j hj β hβ ↦ ?_⟩
        have h1 : SSet.yonedaEquiv.symm sRaw ≫ moorePostnikovProj n K =
            stdSimplex.map β₀ ≫ f j₀ hj₀ := SSet.yonedaEquiv.injective (by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hsRaw)
        rw [h1, ← hg j₀ hj₀, ← hg j hj, ← Category.assoc, ← Category.assoc]
        congr 1
        apply (cancel_mono (Λ[r + 1, i]).ι).1
        rw [Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
        change stdSimplex.map β₀ ≫ stdSimplex.map (SimplexCategory.δ j₀) =
          stdSimplex.map β ≫ stdSimplex.map (SimplexCategory.δ j)
        rw [← stdSimplex.map_comp, ← stdSimplex.map_comp, hβ₀, hβ]
      choose skel hskel using hSkelExist
      have hskel_nat : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
          (α : ⦋k₁⦌ ⟶ ⦋k₂⦌) (β : ⦋k₂⦌ ⟶ ⦋r + 1⦌),
          stdSimplex.map α ≫ skel k₂ hk₂ β = skel k₁ hk₁ (α ≫ β) := by
        intro k₁ k₂ hk₁ hk₂ α β
        obtain ⟨j, hj, β', hβ'⟩ := exists_factor_through_δ_ne (by omega : k₂ + 1 ≤ r) i β
        apply SSet.yonedaEquiv.injective
        apply (moorePostnikovProj_bijective_of_le n K (r := op ⦋k₁⦌) hk₁).1
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc,
          hskel k₂ hk₂ β j hj β' hβ',
          hskel k₁ hk₁ (α ≫ β) j hj (α ≫ β') (by rw [Category.assoc, hβ']),
          stdSimplex.map_comp, Category.assoc]
      have hBase : ∀ (β : ⦋n + 1⦌ ⟶ ⦋r + 1⦌), Function.Injective β.toOrderHom →
          β.toOrderHom 0 = 0 →
          ∃ σ : Δ[n + 1] ⟶ K, ∀ a : Fin (n + 2),
            stdSimplex.δ a ≫ σ = skel n le_rfl (SimplexCategory.δ a ≫ β) := by
        intro β _ _
        obtain ⟨j, hj, β', hβ'⟩ := exists_factor_through_δ_ne (by omega : (n + 1) + 1 ≤ r) i β
        obtain ⟨uRaw, huRaw⟩ := moorePostnikovProj_surjective n K (op ⦋r⦌)
          (SSet.yonedaEquiv (f j hj))
        have hu : SSet.yonedaEquiv.symm uRaw ≫ moorePostnikovProj n K = f j hj :=
          SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact huRaw)
        refine ⟨stdSimplex.map β' ≫ SSet.yonedaEquiv.symm uRaw, fun a ↦ ?_⟩
        apply SSet.yonedaEquiv.injective
        apply (moorePostnikovProj_bijective_of_le n K (r := op ⦋n⦌) le_rfl).1
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hu,
          hskel n le_rfl (SimplexCategory.δ a ≫ β) j hj (SimplexCategory.δ a ≫ β')
            (by rw [Category.assoc, hβ']), stdSimplex.map_comp, Category.assoc]
        rfl
      obtain ⟨σTop, hσTop⟩ := exists_cone_fillers skel hskel_nat hBase (r - n)
      have hDim : n + (r - n) + 1 = r + 1 := by omega
      have hEqHom : ∀ {a b : ℕ} (h : a = b),
          Function.Injective (eqToHom (congrArg SimplexCategory.mk h)).toOrderHom ∧
          (eqToHom (congrArg SimplexCategory.mk h)).toOrderHom 0 = 0 := by
        rintro _ _ rfl
        exact ⟨fun _ _ h ↦ h, rfl⟩
      let idMap : ⦋n + (r - n) + 1⦌ ⟶ ⦋r + 1⦌ := eqToHom (congrArg SimplexCategory.mk hDim)
      have hIdInj : Function.Injective idMap.toOrderHom := (hEqHom hDim).1
      have hId0 : idMap.toOrderHom 0 = 0 := (hEqHom hDim).2
      let w : Δ[r + 1] ⟶ K :=
        stdSimplex.map (eqToHom (congrArg SimplexCategory.mk hDim.symm)) ≫ σTop idMap hIdInj hId0
      refine ⟨w ≫ moorePostnikovProj n K, fun j hj ↦ ?_⟩
      apply moorePostnikovObj_hom_ext
      intro k hk α
      let ι : ⦋k⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk
        ⟨fun x ↦ ⟨x.val, by have := x.isLt; change x.val < k + 1 at this; change x.val < n + 1; omega⟩,
          fun _ _ h ↦ h⟩
      let ρ : ⦋n⦌ ⟶ ⦋k⦌ := SimplexCategory.Hom.mk
        ⟨fun x ↦ if hx : x.val ≤ k then ⟨x.val, by change x.val < k + 1; omega⟩ else Fin.last k,
         fun x₁ x₂ hx ↦ by
           change (if hx1 : x₁.val ≤ k then (⟨x₁.val, by omega⟩ : Fin (k + 1)) else Fin.last k) ≤
             (if hx2 : x₂.val ≤ k then (⟨x₂.val, by omega⟩ : Fin (k + 1)) else Fin.last k)
           have hx' : x₁.val ≤ x₂.val := hx
           split_ifs with h1 h2 h2
           · exact hx'
           · exact Fin.le_last _
           · omega
           · exact le_rfl⟩
      have hιρ : ι ≫ ρ = 𝟙 ⦋k⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext x
        have hx : x.val ≤ k := Nat.le_of_lt_succ x.isLt
        change (if h : x.val ≤ k then (⟨x.val, by omega⟩ : Fin (k + 1)) else Fin.last k) = x
        simp only [hx, ↓reduceDIte]
      have hComp : stdSimplex.map (ρ ≫ α ≫ SimplexCategory.δ j) ≫ w =
          skel n le_rfl (ρ ≫ α ≫ SimplexCategory.δ j) := by
        dsimp only [w]
        rw [← Category.assoc, ← stdSimplex.map_comp,
          hσTop idMap hIdInj hId0
            ((ρ ≫ α ≫ SimplexCategory.δ j) ≫ eqToHom (congrArg SimplexCategory.mk hDim.symm))]
        congr 1
        dsimp only [idMap]
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      calc stdSimplex.map α ≫ stdSimplex.δ j ≫ w ≫ moorePostnikovProj n K
          = stdSimplex.map (ι ≫ ρ) ≫ stdSimplex.map (α ≫ SimplexCategory.δ j) ≫
              w ≫ moorePostnikovProj n K := by
            rw [hιρ, CategoryTheory.Functor.map_id, Category.id_comp, stdSimplex.map_comp,
              Category.assoc]
            rfl
        _ = stdSimplex.map ι ≫ (stdSimplex.map (ρ ≫ α ≫ SimplexCategory.δ j) ≫ w) ≫
              moorePostnikovProj n K := by
            simp only [stdSimplex.map_comp, Category.assoc]
        _ = stdSimplex.map ι ≫ skel n le_rfl (ρ ≫ α ≫ SimplexCategory.δ j) ≫
              moorePostnikovProj n K := by
            rw [hComp]
        _ = stdSimplex.map ι ≫ stdSimplex.map (ρ ≫ α) ≫ f j hj := by
            rw [hskel n le_rfl (ρ ≫ α ≫ SimplexCategory.δ j) j hj (ρ ≫ α) (Category.assoc _ _ _)]
        _ = stdSimplex.map α ≫ f j hj := by
            rw [← Category.assoc, ← stdSimplex.map_comp, ← Category.assoc, hιρ, Category.id_comp]

/-- `moorePostnikovProj n K` has the right lifting property against `(∂Δ[j]).ι` for all
`j ≤ n + 1`. -/
theorem hasLiftingProperty_boundary_moorePostnikovProj (n : ℕ) (K : SSet.{u})
    {j : ℕ} (hj : j ≤ n + 1) :
    HasLiftingProperty (SSet.boundary.{u} j).ι (moorePostnikovProj n K) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨wRaw, hwRaw⟩ := moorePostnikovProj_surjective n K (op ⦋j⦌) (SSet.yonedaEquiv b)
  let w : Δ[j] ⟶ K := SSet.yonedaEquiv.symm wRaw
  have hw : w ≫ moorePostnikovProj n K = b := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hwRaw)
  refine CommSq.HasLift.mk' ⟨w, ?_, hw⟩
  cases j with
  | zero =>
    have hInit : IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
      SSet.boundary_zero.{u} ▸ SSet.Subcomplex.isInitialBot
    exact hInit.hom_ext _ _
  | succ j' =>
    refine SSet.boundary.hom_ext fun r ↦ ?_
    apply SSet.yonedaEquiv.injective
    apply (moorePostnikovProj_bijective_of_le n K (r := op ⦋j'⦌) (by change j' ≤ n; omega)).1
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hw]
    have hFace := congrArg (fun u ↦ SSet.yonedaEquiv (SSet.boundary.ι r ≫ u)) sq.w
    simpa only [Category.assoc, SSet.boundary.ι_ι] using hFace.symm

/-- **The Moore–Postnikov projection is a Kan fibration.** -/
instance moorePostnikovProj_fibration (n : ℕ) (K : SSet.{u}) [K.KanComplex] :
    Fibration (moorePostnikovProj n K) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨r, ⟨j⟩⟩ := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  by_cases hr : r ≤ n
  · obtain ⟨wRaw, hwRaw⟩ := moorePostnikovProj_surjective n K (op ⦋r + 1⦌) (SSet.yonedaEquiv b)
    let w : Δ[r + 1] ⟶ K := SSet.yonedaEquiv.symm wRaw
    have hw : w ≫ moorePostnikovProj n K = b := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hwRaw)
    refine CommSq.HasLift.mk' ⟨w, ?_, hw⟩
    refine horn.hom_ext' fun k hk ↦ ?_
    apply SSet.yonedaEquiv.injective
    apply (moorePostnikovProj_bijective_of_le n K (r := op ⦋r⦌) hr).1
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hw]
    have hFace := congrArg (fun u ↦ SSet.yonedaEquiv (horn.ι j k hk ≫ u)) sq.w
    simpa only [Category.assoc, horn.ι_ι] using hFace.symm
  · obtain ⟨w, hw⟩ := SSet.KanComplex.hornFilling a
    refine CommSq.HasLift.mk' ⟨w, hw.symm, ?_⟩
    apply moorePostnikovObj_hom_ext
    intro k hk α
    obtain ⟨m, hm, β, hβ⟩ := exists_factor_through_δ_ne (by omega : k + 1 ≤ r) j α
    calc stdSimplex.map α ≫ w ≫ moorePostnikovProj n K
        = stdSimplex.map β ≫ (horn.ι j m hm ≫ (Λ[r + 1, j]).ι) ≫ w ≫ moorePostnikovProj n K := by
          rw [horn.ι_ι, ← hβ, stdSimplex.map_comp, Category.assoc]
          rfl
      _ = stdSimplex.map β ≫ horn.ι j m hm ≫ a ≫ moorePostnikovProj n K := by
          rw [Category.assoc, ← Category.assoc (Λ[r + 1, j]).ι, ← hw]
      _ = stdSimplex.map β ≫ (horn.ι j m hm ≫ (Λ[r + 1, j]).ι) ≫ b := by
          rw [sq.w, Category.assoc]
      _ = stdSimplex.map α ≫ b := by
          rw [horn.ι_ι, ← hβ, stdSimplex.map_comp, Category.assoc]
          rfl

/-- **The Moore–Postnikov truncation is `n`-truncated.** -/
theorem isHomotopyTruncated_moorePostnikovObj (n : ℕ) (K : SSet.{u}) [K.KanComplex] :
    IsHomotopyTruncated (n : ℤ) (moorePostnikovObj n K) := by
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm g
  cases m with
  | zero => omega
  | succ m' =>
    have hm' : n + 1 ≤ m' := by omega
    have hle : Λ[m' + 1, (0 : Fin (m' + 2))] ≤ ∂Δ[m' + 1] := by
      intro d x hx
      rw [SSet.mem_horn_iff_notMem_range] at hx
      rw [SSet.mem_boundary_iff_notMem_range]
      obtain ⟨j, _, hj⟩ := hx
      exact ⟨j, hj⟩
    obtain ⟨w, hw⟩ := SSet.KanComplex.hornFilling (Subcomplex.homOfLE hle ≫ g)
    refine ⟨w, SSet.boundary.hom_ext fun j ↦ ?_⟩
    by_cases hj : j = 0
    · subst hj
      apply moorePostnikovObj_hom_ext
      intro k hk α
      let img : Finset (Fin (m' + 1)) := Finset.univ.image (fun t : Fin (k + 1) ↦ α.toOrderHom t)
      have hcard : img.card ≤ k + 1 := Finset.card_image_le.trans (by simp)
      have hlt : img.card < (Finset.univ : Finset (Fin (m' + 1))).card := by simp; omega
      obtain ⟨a, _, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have haNot' : ∀ t : Fin (k + 1), α.toOrderHom t ≠ a := fun t h ↦
        haNot (Finset.mem_image.2 ⟨t, Finset.mem_univ t, h⟩)
      cases m' with
      | zero => omega
      | succ m'' =>
        let α' : ⦋k⦌ ⟶ ⦋m''⦌ := SimplexCategory.Hom.mk
          ⟨fun t ↦ finPredAbove a (α.toOrderHom t), fun t₁ t₂ ht ↦
            finPredAbove_monotone a (α.toOrderHom.monotone ht)⟩
        have hα : α' ≫ SimplexCategory.δ a = α := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
          exact succAbove_finPredAbove (haNot' t)
        have hFaceSucc : stdSimplex.δ a.succ ≫ w = SSet.boundary.ι a.succ ≫ g := by
          have h1 := congrArg (horn.ι (0 : Fin (m'' + 3)) a.succ (Fin.succ_ne_zero a) ≫ ·) hw.symm
          have hι : horn.ι (0 : Fin (m'' + 3)) a.succ (Fin.succ_ne_zero a) ≫
              Subcomplex.homOfLE hle = SSet.boundary.ι a.succ := by
            apply (cancel_mono (∂Δ[m'' + 2]).ι).1
            rw [Category.assoc, Subcomplex.homOfLE_ι, horn.ι_ι, SSet.boundary.ι_ι]
          rw [← Category.assoc, ← Category.assoc, horn.ι_ι, hι] at h1
          exact h1
        have hSimp : stdSimplex.δ a ≫ stdSimplex.δ (0 : Fin (m'' + 3)) =
            stdSimplex.δ (0 : Fin (m'' + 2)) ≫ stdSimplex.δ a.succ :=
          (stdSimplex.δ_comp_δ (Fin.zero_le a)).symm
        have hBdry : stdSimplex.δ a ≫ SSet.boundary.ι (0 : Fin (m'' + 3)) =
            stdSimplex.δ (0 : Fin (m'' + 2)) ≫ SSet.boundary.ι a.succ := by
          apply (cancel_mono (∂Δ[m'' + 2]).ι).1
          rw [Category.assoc, Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι, hSimp]
        calc stdSimplex.map α ≫ SSet.boundary.ι 0 ≫ (∂Δ[m'' + 2]).ι ≫ w
            = stdSimplex.map α' ≫ (stdSimplex.δ a ≫ stdSimplex.δ (0 : Fin (m'' + 3))) ≫ w := by
              rw [← hα, stdSimplex.map_comp, ← Category.assoc (SSet.boundary.ι 0), SSet.boundary.ι_ι,
                Category.assoc, Category.assoc]
              rfl
          _ = stdSimplex.map α' ≫ stdSimplex.δ 0 ≫ stdSimplex.δ a.succ ≫ w := by
              rw [hSimp, Category.assoc]
          _ = stdSimplex.map α' ≫ stdSimplex.δ 0 ≫ SSet.boundary.ι a.succ ≫ g := by
              rw [hFaceSucc]
          _ = stdSimplex.map α' ≫ (stdSimplex.δ a ≫ SSet.boundary.ι 0) ≫ g := by
              rw [← Category.assoc (stdSimplex.δ 0), ← hBdry, Category.assoc]
          _ = stdSimplex.map α ≫ SSet.boundary.ι 0 ≫ g := by
              rw [← hα, stdSimplex.map_comp, Category.assoc, Category.assoc]
              rfl
    · have h1 := congrArg (horn.ι (0 : Fin (m' + 2)) j hj ≫ ·) hw.symm
      have hι : horn.ι (0 : Fin (m' + 2)) j hj ≫ Subcomplex.homOfLE hle = SSet.boundary.ι j := by
        apply (cancel_mono (∂Δ[m' + 1]).ι).1
        rw [Category.assoc, Subcomplex.homOfLE_ι, horn.ι_ι, SSet.boundary.ι_ι]
      rw [← Category.assoc, ← Category.assoc, horn.ι_ι, hι] at h1
      rw [← Category.assoc, SSet.boundary.ι_ι]
      exact h1

end MoorePostnikovKan

/-! ### Section 3: Enriched endofunctor on `KanCat` and natural transformation on `spaces` -/

section SpacesTrunc

/-- `moorePostnikovProj n K` is an epimorphism in `SSet.{u}` (degreewise surjective). -/
instance moorePostnikovProj_epi (n : ℕ) (K : SSet.{u}) : Epi (moorePostnikovProj n K) where
  left_cancellation {Z} f g h := by
    apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro y
    obtain ⟨x, rfl⟩ := moorePostnikovProj_surjective n K r y
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h r) x

/-- `moorePostnikovProj n K ▷ A` is an epimorphism in `SSet.{u}`. -/
private instance moorePostnikovProj_whiskerRight_epi (n : ℕ) (K A : SSet.{u}) :
    Epi (moorePostnikovProj n K ▷ A) where
  left_cancellation {Z} f g h := by
    apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro p
    obtain ⟨x, hx⟩ := moorePostnikovProj_surjective n K r p.1
    have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app h r) (show (K ⊗ A).obj r from (x, p.2))
    have hp : ((moorePostnikovProj n K ▷ A).app r) (show (K ⊗ A).obj r from (x, p.2)) = p :=
      Prod.ext hx rfl
    change f.app r ((moorePostnikovProj n K ▷ A).app r (show (K ⊗ A).obj r from (x, p.2))) =
      g.app r ((moorePostnikovProj n K ▷ A).app r (show (K ⊗ A).obj r from (x, p.2))) at hEq
    rw [hp] at hEq
    exact hEq

/-- Action of `moorePostnikovObj n` on internal homs `(ihom K).obj L ⟶ (ihom (P_n K)).obj (P_n L)`.
Note that `MonoidalClosed.curry` takes `K ⊗ A ⟶ L` to `A ⟶ (ihom K).obj L`. -/
def moorePostnikovIhomMap (n : ℕ) (K L : SSet.{u}) :
    (ihom K).obj L ⟶ (ihom (moorePostnikovObj n K)).obj (moorePostnikovObj n L) :=
  curry ((moorePostnikovObj n K ◁ moorePostnikovProj n ((ihom K).obj L)) ≫
    (moorePostnikovProdIso n K ((ihom K).obj L)).inv ≫
    moorePostnikovMap n ((ihom.ev K).app L))

theorem uncurry_moorePostnikovIhomMap (n : ℕ) (K L : SSet.{u}) :
    uncurry (moorePostnikovIhomMap n K L) =
      (moorePostnikovObj n K ◁ moorePostnikovProj n ((ihom K).obj L)) ≫
        (moorePostnikovProdIso n K ((ihom K).obj L)).inv ≫
        moorePostnikovMap n ((ihom.ev K).app L) :=
  uncurry_curry _

/-- Key compatibility of `moorePostnikovIhomMap` with evaluation and `moorePostnikovProj`. -/
private theorem proj_whiskerRight_uncurry_moorePostnikovIhomMap (n : ℕ) (K L : SSet.{u}) :
    (moorePostnikovProj n K ▷ (ihom K).obj L) ≫ uncurry (moorePostnikovIhomMap n K L) =
      (ihom.ev K).app L ≫ moorePostnikovProj n L := by
  rw [uncurry_moorePostnikovIhomMap, ← Category.assoc, ← Category.assoc]
  have h1 : (moorePostnikovProj n K ▷ (ihom K).obj L) ≫
      (moorePostnikovObj n K ◁ moorePostnikovProj n ((ihom K).obj L)) =
      moorePostnikovProj n (K ⊗ (ihom K).obj L) ≫
        (moorePostnikovProdIso n K ((ihom K).obj L)).hom := by
    rw [← tensorHom_def, moorePostnikovProj_prod]
  rw [h1, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← moorePostnikovProj_naturality]
  rfl

private abbrev kanEId (K : KanCat.{u}) : 𝟙_ SSet.{u} ⟶ (ihom K.obj).obj K.obj :=
  eId SSet.{u} K

private abbrev kanEComp (K L M : KanCat.{u}) :
    (ihom K.obj).obj L.obj ⊗ (ihom L.obj).obj M.obj ⟶ (ihom K.obj).obj M.obj :=
  eComp SSet.{u} K L M

private theorem uncurry_kanEId (K : KanCat.{u}) :
    uncurry (kanEId K) = (ρ_ K.obj).hom := by
  change uncurry (MonoidalClosed.id K.obj) = _
  rw [MonoidalClosed.id_eq, uncurry_curry]

private theorem uncurry_kanEComp (K L M : KanCat.{u}) :
    uncurry (kanEComp K L M) =
      (α_ K.obj ((ihom K.obj).obj L.obj) ((ihom L.obj).obj M.obj)).inv ≫
        ((ihom.ev K.obj).app L.obj ▷ (ihom L.obj).obj M.obj) ≫ (ihom.ev L.obj).app M.obj := by
  change uncurry (MonoidalClosed.comp K.obj L.obj M.obj) = _
  rw [MonoidalClosed.comp_eq, uncurry_curry, MonoidalClosed.compTranspose_eq]

/-- The simplicially enriched Moore–Postnikov truncation endofunctor on `KanCat.{u}`. -/
def moorePostnikovEnrichedFunctor (n : ℕ) :
    EnrichedFunctor SSet.{u} KanCat.{u} KanCat.{u} where
  obj K :=
    have : K.obj.KanComplex := K.property
    KanCat.of (moorePostnikovObj n K.obj)
  map K L := moorePostnikovIhomMap n K.obj L.obj
  map_id K := by
    have : K.obj.KanComplex := K.property
    change kanEId K ≫ moorePostnikovIhomMap n K.obj K.obj =
      kanEId (KanCat.of (moorePostnikovObj n K.obj))
    apply uncurry_injective
    apply (cancel_epi (moorePostnikovProj n K.obj ▷ 𝟙_ SSet.{u})).1
    rw [uncurry_natural_left, ← Category.assoc, ← whisker_exchange, Category.assoc,
      proj_whiskerRight_uncurry_moorePostnikovIhomMap, ← Category.assoc]
    have hL : (K.obj ◁ kanEId K) ≫ (ihom.ev K.obj).app K.obj = uncurry (kanEId K) := by
      rw [uncurry_eq]
    rw [hL, uncurry_kanEId, uncurry_kanEId, rightUnitor_naturality]
  map_comp K L M := by
    have : K.obj.KanComplex := K.property
    have : L.obj.KanComplex := L.property
    have : M.obj.KanComplex := M.property
    change kanEComp K L M ≫ moorePostnikovIhomMap n K.obj M.obj =
      (moorePostnikovIhomMap n K.obj L.obj ⊗ₘ moorePostnikovIhomMap n L.obj M.obj) ≫
        kanEComp (KanCat.of (moorePostnikovObj n K.obj))
          (KanCat.of (moorePostnikovObj n L.obj))
          (KanCat.of (moorePostnikovObj n M.obj))
    apply uncurry_injective
    apply (cancel_epi (moorePostnikovProj n K.obj ▷
      ((ihom K.obj).obj L.obj ⊗ (ihom L.obj).obj M.obj))).1
    have hLHS : (moorePostnikovProj n K.obj ▷ ((ihom K.obj).obj L.obj ⊗ (ihom L.obj).obj M.obj)) ≫
        uncurry (kanEComp K L M ≫ moorePostnikovIhomMap n K.obj M.obj) =
        (α_ K.obj ((ihom K.obj).obj L.obj) ((ihom L.obj).obj M.obj)).inv ≫
          ((ihom.ev K.obj).app L.obj ▷ (ihom L.obj).obj M.obj) ≫
          (ihom.ev L.obj).app M.obj ≫ moorePostnikovProj n M.obj := by
      rw [uncurry_natural_left, ← Category.assoc, ← whisker_exchange, Category.assoc,
        proj_whiskerRight_uncurry_moorePostnikovIhomMap, ← Category.assoc]
      have : (K.obj ◁ kanEComp K L M) ≫ (ihom.ev K.obj).app M.obj =
          uncurry (kanEComp K L M) := by rw [uncurry_eq]
      rw [this, uncurry_kanEComp, Category.assoc, Category.assoc]
    have hRHS : (moorePostnikovProj n K.obj ▷ ((ihom K.obj).obj L.obj ⊗ (ihom L.obj).obj M.obj)) ≫
        uncurry ((moorePostnikovIhomMap n K.obj L.obj ⊗ₘ moorePostnikovIhomMap n L.obj M.obj) ≫
          kanEComp (KanCat.of (moorePostnikovObj n K.obj))
            (KanCat.of (moorePostnikovObj n L.obj))
            (KanCat.of (moorePostnikovObj n M.obj))) =
        (α_ K.obj ((ihom K.obj).obj L.obj) ((ihom L.obj).obj M.obj)).inv ≫
          ((ihom.ev K.obj).app L.obj ▷ (ihom L.obj).obj M.obj) ≫
          (ihom.ev L.obj).app M.obj ≫ moorePostnikovProj n M.obj := by
      rw [uncurry_natural_left, uncurry_kanEComp]
      calc (moorePostnikovProj n K.obj ▷ ((ihom K.obj).obj L.obj ⊗ (ihom L.obj).obj M.obj)) ≫
            (moorePostnikovObj n K.obj ◁
              (moorePostnikovIhomMap n K.obj L.obj ⊗ₘ moorePostnikovIhomMap n L.obj M.obj)) ≫
            (α_ (moorePostnikovObj n K.obj) _ _).inv ≫
            ((ihom.ev (moorePostnikovObj n K.obj)).app (moorePostnikovObj n L.obj) ▷ _) ≫
            (ihom.ev (moorePostnikovObj n L.obj)).app (moorePostnikovObj n M.obj)
          = (α_ K.obj ((ihom K.obj).obj L.obj) ((ihom L.obj).obj M.obj)).inv ≫
              ((moorePostnikovProj n K.obj ⊗ₘ moorePostnikovIhomMap n K.obj L.obj) ⊗ₘ
                moorePostnikovIhomMap n L.obj M.obj) ≫
              ((ihom.ev (moorePostnikovObj n K.obj)).app (moorePostnikovObj n L.obj) ▷ _) ≫
              (ihom.ev (moorePostnikovObj n L.obj)).app (moorePostnikovObj n M.obj) := by
            rw [← tensorHom_def_assoc, associator_inv_naturality_assoc]
        _ = (α_ K.obj ((ihom K.obj).obj L.obj) ((ihom L.obj).obj M.obj)).inv ≫
              (((ihom.ev K.obj).app L.obj ≫ moorePostnikovProj n L.obj) ⊗ₘ
                moorePostnikovIhomMap n L.obj M.obj) ≫
              (ihom.ev (moorePostnikovObj n L.obj)).app (moorePostnikovObj n M.obj) := by
            have hStep : ((moorePostnikovProj n K.obj ⊗ₘ moorePostnikovIhomMap n K.obj L.obj) ⊗ₘ
                moorePostnikovIhomMap n L.obj M.obj) ≫
                ((ihom.ev (moorePostnikovObj n K.obj)).app (moorePostnikovObj n L.obj) ▷
                  (ihom (moorePostnikovObj n L.obj)).obj (moorePostnikovObj n M.obj)) =
                ((ihom.ev K.obj).app L.obj ≫ moorePostnikovProj n L.obj) ⊗ₘ
                  moorePostnikovIhomMap n L.obj M.obj := by
              rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
              refine congrArg (· ⊗ₘ moorePostnikovIhomMap n L.obj M.obj) ?_
              rw [tensorHom_def, Category.assoc, ← uncurry_eq,
                proj_whiskerRight_uncurry_moorePostnikovIhomMap]
            rw [← Category.assoc (_ ⊗ₘ _), hStep]
        _ = (α_ K.obj ((ihom K.obj).obj L.obj) ((ihom L.obj).obj M.obj)).inv ≫
              ((ihom.ev K.obj).app L.obj ▷ (ihom L.obj).obj M.obj) ≫
              (ihom.ev L.obj).app M.obj ≫ moorePostnikovProj n M.obj := by
            rw [tensorHom_def, comp_whiskerRight_assoc, Category.assoc, Category.assoc]
            have hTail : (moorePostnikovProj n L.obj ▷ (ihom L.obj).obj M.obj) ≫
                (moorePostnikovObj n L.obj ◁ moorePostnikovIhomMap n L.obj M.obj) ≫
                (ihom.ev (moorePostnikovObj n L.obj)).app (moorePostnikovObj n M.obj) =
                (ihom.ev L.obj).app M.obj ≫ moorePostnikovProj n M.obj := by
              rw [← uncurry_eq, proj_whiskerRight_uncurry_moorePostnikovIhomMap]
            exact congrArg ((α_ K.obj ((ihom K.obj).obj L.obj) ((ihom L.obj).obj M.obj)).inv ≫
              ((ihom.ev K.obj).app L.obj ▷ (ihom L.obj).obj M.obj) ≫ ·) hTail
    exact hLHS.trans hRHS.symm

/-- The Moore–Postnikov `n`-truncation endofunctor of `spaces.{u}`. -/
def spacesTrunc (n : ℕ) : spaces.{u} ⟶ spaces.{u} :=
  SimplicialNerve.map (moorePostnikovEnrichedFunctor n)

theorem spacesTrunc_ofKan (n : ℕ) (K : KanCat.{u}) :
    have : K.obj.KanComplex := K.property
    (spacesTrunc.{u} n).app (op ⦋0⦌) (spaces.ofKan K) =
      spaces.ofKan (KanCat.of (moorePostnikovObj n K.obj)) := by
  apply spaces.vertexEquiv.injective
  rfl

/-- Helper: in `SimplicialThickening (ULift.{u} (Fin (r + 1)))`, any simplex in `i ⟶[SSet] j`
forces `i.as.down ≤ j.as.down`. -/
private theorem le_of_thickeningHom {r : ℕ}
    {i j : SimplicialThickening (ULift.{u} (Fin (r + 1)))}
    {d : SimplexCategoryᵒᵖ} (a : (i ⟶[SSet.{u}] j).obj d) :
    i.as.down ≤ j.as.down := by
  let p : i ⟶ j := (a : ComposableArrows (i ⟶ j) d.unop.len).obj 0
  have h : i.as ≤ j.as := p.left_le j.as p.right
  exact h

/-- Object-level selector for the cylinder `spacesTruncUnit`: `0 ↦ K`, `1 ↦ P_n K`. -/
private def truncObj (n : ℕ) (K : KanCat.{u}) (b : Fin 2) : KanCat.{u} :=
  match b with
  | ⟨0, _⟩ => K
  | ⟨1, _⟩ => (moorePostnikovEnrichedFunctor n).obj K

/-- Hom-level selector for `spacesTruncUnit`: maps `(K ⟶[SSet] L)` to
`(truncObj n K b₁ ⟶[SSet] truncObj n L b₂)` whenever `b₁ ≤ b₂`. -/
private def truncHom (n : ℕ) (K L : KanCat.{u}) (b₁ b₂ : Fin 2) (h : b₁ ≤ b₂) :
    (K ⟶[SSet.{u}] L) ⟶ (truncObj n K b₁ ⟶[SSet.{u}] truncObj n L b₂) :=
  match b₁, b₂, h with
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 _
  | ⟨0, _⟩, ⟨1, _⟩, _ => (ihom K.obj).map (moorePostnikovProj n L.obj)
  | ⟨1, _⟩, ⟨1, _⟩, _ => (moorePostnikovEnrichedFunctor n).map K L
  | ⟨1, _⟩, ⟨0, _⟩, h => absurd (show (1 : ℕ) ≤ 0 from h) (by omega)

private theorem truncHom_id (n : ℕ) (K : KanCat.{u}) (b : Fin 2) :
    eId SSet.{u} K ≫ truncHom n K K b b le_rfl = eId SSet.{u} (truncObj n K b) := by
  fin_cases b
  · exact Category.comp_id _
  · exact (moorePostnikovEnrichedFunctor n).map_id K

private theorem truncHom_comp (n : ℕ) (K L M : KanCat.{u})
    (b₁ b₂ b₃ : Fin 2) (h₁₂ : b₁ ≤ b₂) (h₂₃ : b₂ ≤ b₃) :
    eComp SSet.{u} K L M ≫ truncHom n K M b₁ b₃ (h₁₂.trans h₂₃) =
      (truncHom n K L b₁ b₂ h₁₂ ⊗ₘ truncHom n L M b₂ b₃ h₂₃) ≫
        eComp SSet.{u} (truncObj n K b₁) (truncObj n L b₂) (truncObj n M b₃) := by
  have : K.obj.KanComplex := K.property
  have : L.obj.KanComplex := L.property
  have : M.obj.KanComplex := M.property
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃
  · change eComp SSet.{u} K L M ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} K L M
    simp
  · -- (0, 0, 1)
    change kanEComp K L M ≫ (ihom K.obj).map (moorePostnikovProj n M.obj) =
      (𝟙 ((ihom K.obj).obj L.obj) ⊗ₘ (ihom L.obj).map (moorePostnikovProj n M.obj)) ≫
        kanEComp K L (KanCat.of (moorePostnikovObj n M.obj))
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_kanEComp, uncurry_natural_left, uncurry_kanEComp]
    rw [id_tensorHom, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp only [Category.assoc]
    have hEv : (ihom.ev L.obj).app M.obj ≫ moorePostnikovProj n M.obj =
        (L.obj ◁ (ihom L.obj).map (moorePostnikovProj n M.obj)) ≫
          (ihom.ev L.obj).app (moorePostnikovObj n M.obj) := by
      rw [← uncurry_eq, ← Category.id_comp ((ihom L.obj).map (moorePostnikovProj n M.obj)),
        uncurry_natural_right, uncurry_id_eq_ev]
    rw [hEv]
    rfl
  · exact absurd h₂₃ (by decide)
  · -- (0, 1, 1)
    change kanEComp K L M ≫ (ihom K.obj).map (moorePostnikovProj n M.obj) =
      ((ihom K.obj).map (moorePostnikovProj n L.obj) ⊗ₘ moorePostnikovIhomMap n L.obj M.obj) ≫
        kanEComp K (KanCat.of (moorePostnikovObj n L.obj))
          (KanCat.of (moorePostnikovObj n M.obj))
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_kanEComp, uncurry_natural_left, uncurry_kanEComp]
    simp only [Category.assoc]
    calc (α_ K.obj ((ihom K.obj).obj L.obj) ((ihom L.obj).obj M.obj)).inv ≫
          ((ihom.ev K.obj).app L.obj ▷ (ihom L.obj).obj M.obj) ≫
          (ihom.ev L.obj).app M.obj ≫ moorePostnikovProj n M.obj
        = (α_ K.obj ((ihom K.obj).obj L.obj) ((ihom L.obj).obj M.obj)).inv ≫
            ((ihom.ev K.obj).app L.obj ▷ (ihom L.obj).obj M.obj) ≫
            (moorePostnikovProj n L.obj ▷ (ihom L.obj).obj M.obj) ≫
            (moorePostnikovObj n L.obj ◁ moorePostnikovIhomMap n L.obj M.obj) ≫
            (ihom.ev (moorePostnikovObj n L.obj)).app (moorePostnikovObj n M.obj) := by
          rw [← proj_whiskerRight_uncurry_moorePostnikovIhomMap, uncurry_eq]
      _ = (α_ K.obj ((ihom K.obj).obj L.obj) ((ihom L.obj).obj M.obj)).inv ≫
            (((K.obj ◁ (ihom K.obj).map (moorePostnikovProj n L.obj)) ≫
              (ihom.ev K.obj).app (moorePostnikovObj n L.obj)) ▷ (ihom L.obj).obj M.obj) ≫
            (moorePostnikovObj n L.obj ◁ moorePostnikovIhomMap n L.obj M.obj) ≫
            (ihom.ev (moorePostnikovObj n L.obj)).app (moorePostnikovObj n M.obj) := by
          rw [← comp_whiskerRight_assoc]
          have h1 : (ihom.ev K.obj).app L.obj ≫ moorePostnikovProj n L.obj =
              (K.obj ◁ (ihom K.obj).map (moorePostnikovProj n L.obj)) ≫
                (ihom.ev K.obj).app (moorePostnikovObj n L.obj) := by
            rw [← uncurry_eq, ← Category.id_comp ((ihom K.obj).map (moorePostnikovProj n L.obj)),
              uncurry_natural_right, uncurry_id_eq_ev]
          rw [h1]
      _ = (K.obj ◁ ((ihom K.obj).map (moorePostnikovProj n L.obj) ⊗ₘ
              moorePostnikovIhomMap n L.obj M.obj)) ≫
            (α_ K.obj ((ihom K.obj).obj (moorePostnikovObj n L.obj))
              ((ihom (moorePostnikovObj n L.obj)).obj (moorePostnikovObj n M.obj))).inv ≫
            ((ihom.ev K.obj).app (moorePostnikovObj n L.obj) ▷
              (ihom (moorePostnikovObj n L.obj)).obj (moorePostnikovObj n M.obj)) ≫
            (ihom.ev (moorePostnikovObj n L.obj)).app (moorePostnikovObj n M.obj) := by
          let ev : K.obj ⊗ (ihom K.obj).obj (moorePostnikovObj n L.obj) ⟶
              moorePostnikovObj n L.obj := (ihom.ev K.obj).app (moorePostnikovObj n L.obj)
          change (α_ K.obj _ _).inv ≫
              (((K.obj ◁ (ihom K.obj).map (moorePostnikovProj n L.obj)) ≫ ev) ▷ _) ≫
              (moorePostnikovObj n L.obj ◁ moorePostnikovIhomMap n L.obj M.obj) ≫ _ =
            _ ≫ (α_ K.obj _ _).inv ≫ (ev ▷ _) ≫ _
          rw [comp_whiskerRight_assoc,
            ← whisker_exchange_assoc ev (moorePostnikovIhomMap n L.obj M.obj),
            ← associator_inv_naturality_middle_assoc,
            ← associator_inv_naturality_right_assoc,
            ← whiskerLeft_comp_assoc, ← tensorHom_def]
  · exact absurd h₁₂ (by decide)
  · exact absurd h₁₂ (by decide)
  · exact absurd h₂₃ (by decide)
  · exact (moorePostnikovEnrichedFunctor n).map_comp K L M

/-- Transformed `r`-simplex of `spaces.{u}` for `(F, α) ∈ (spaces ⊗ Δ[1])_r`. -/
private def spacesTruncUnitSimplex (n : ℕ) {r : ℕ}
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (r + 1)))) KanCat.{u})
    (α : (Δ[1] : SSet.{u + 1}) _⦋r⦌) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (r + 1)))) KanCat.{u} :=
  let α' : Fin (r + 1) →o Fin 2 := (stdSimplex.objEquiv α).toOrderHom
  { obj := fun i ↦ truncObj n (F.obj i) (α' i.as.down)
    map := fun i j ↦
      if h : α' i.as.down ≤ α' j.as.down then
        F.map i j ≫ truncHom n (F.obj i) (F.obj j) (α' i.as.down) (α' j.as.down) h
      else
        { app := fun d ↦ TypeCat.ofHom fun a ↦
            absurd (α'.monotone (le_of_thickeningHom a)) h
          naturality := fun _ _ _ ↦ by
            ext a; exact absurd (α'.monotone (le_of_thickeningHom a)) h }
    map_id := fun i ↦ by
      simp only [le_refl, ↓reduceDIte]
      rw [← Category.assoc, F.map_id, truncHom_id]
    map_comp := fun i j k ↦ by
      by_cases hij : α' i.as.down ≤ α' j.as.down <;>
        by_cases hjk : α' j.as.down ≤ α' k.as.down
      · have hik : α' i.as.down ≤ α' k.as.down := hij.trans hjk
        simp only [hij, hjk, hik, ↓reduceDIte]
        rw [← Category.assoc, F.map_comp, Category.assoc, truncHom_comp, ← Category.assoc,
          tensorHom_comp_tensorHom]
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, b⟩
        exact absurd (α'.monotone (le_of_thickeningHom b)) hjk
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, _⟩
        exact absurd (α'.monotone (le_of_thickeningHom a)) hij
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, _⟩
        exact absurd (α'.monotone (le_of_thickeningHom a)) hij }

/-- **The natural transformation `𝟙 spaces.{u} ⟶ spacesTrunc n`** as a simplicial cylinder
`spaces.{u} ⊗ Δ[1] ⟶ spaces.{u}`. -/
def spacesTruncUnit (n : ℕ) : spaces.{u} ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} where
  app r := TypeCat.ofHom fun p ↦ spacesTruncUnitSimplex n p.1 p.2
  naturality {r₁ r₂} θ := by
    ext ⟨F, α⟩
    refine EnrichedFunctor.ext SSet.{u} (fun i ↦ rfl) (fun i j ↦ ?_)
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    have hle : i.as.down ≤ j.as.down := le_of_thickeningHom a
    have hmon : (stdSimplex.objEquiv α).toOrderHom (θ.unop.toOrderHom i.as.down) ≤
        (stdSimplex.objEquiv α).toOrderHom (θ.unop.toOrderHom j.as.down) :=
      (stdSimplex.objEquiv α).toOrderHom.monotone (θ.unop.toOrderHom.monotone hle)
    let F' : EnrichedFunctor SSet.{u}
        (SimplicialThickening (ULift.{u} (Fin (r₂.unop.len + 1)))) KanCat.{u} :=
      (spaces.{u}).map θ F
    let α' : (Δ[1] : SSet.{u + 1}) _⦋r₂.unop.len⦌ := (Δ[1] : SSet.{u + 1}).map θ α
    have hEqL : ((spacesTruncUnitSimplex n F' α').map i j).app d a =
        (F'.map i j ≫ truncHom n (F'.obj i) (F'.obj j)
          ((stdSimplex.objEquiv α').toOrderHom i.as.down)
          ((stdSimplex.objEquiv α').toOrderHom j.as.down) hmon).app d a := by
      dsimp only [spacesTruncUnitSimplex]
      exact congrArg (fun f : (i ⟶[SSet.{u}] j) ⟶ _ ↦ f.app d a) (dite_eq_left hmon)
    have hEqR : (((spaces.{u}).map θ (spacesTruncUnitSimplex n F α)).map i j).app d a =
        ((SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).map i j ≫
          F.map ⟨⟨θ.unop.toOrderHom i.as.down⟩⟩ ⟨⟨θ.unop.toOrderHom j.as.down⟩⟩ ≫
          truncHom n (F.obj ⟨⟨θ.unop.toOrderHom i.as.down⟩⟩)
            (F.obj ⟨⟨θ.unop.toOrderHom j.as.down⟩⟩)
            ((stdSimplex.objEquiv α).toOrderHom (θ.unop.toOrderHom i.as.down))
            ((stdSimplex.objEquiv α).toOrderHom (θ.unop.toOrderHom j.as.down)) hmon).app d a := by
      change ((SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).map i j ≫
        (spacesTruncUnitSimplex n F α).map ⟨⟨θ.unop.toOrderHom i.as.down⟩⟩
          ⟨⟨θ.unop.toOrderHom j.as.down⟩⟩).app d a = _
      dsimp only [spacesTruncUnitSimplex]
      rw [dite_eq_left hmon]
      rfl
    exact hEqL.trans hEqR.symm

/-- At `0`, `spacesTruncUnit n` is the identity on `spaces.{u}`. -/
theorem ι₀_spacesTruncUnit (n : ℕ) : SSet.ι₀ ≫ spacesTruncUnit.{u} n = 𝟙 spaces.{u} := by
  apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro F
  let α : (Δ[1] : SSet.{u + 1}) _⦋r.unop.len⦌ := ((SSet.ι₀ (X := spaces.{u})).app r F).2
  have h0 (t : Fin (r.unop.len + 1)) : (stdSimplex.objEquiv α).toOrderHom t = 0 := rfl
  change spacesTruncUnitSimplex n F α = F
  refine EnrichedFunctor.ext SSet.{u}
    (C := SimplicialThickening (ULift.{u} (Fin (r.unop.len + 1)))) (D := KanCat.{u})
    (fun i ↦ rfl) (fun i j ↦ ?_)
  dsimp only [spacesTruncUnitSimplex]
  have hle : (stdSimplex.objEquiv α).toOrderHom i.as.down ≤
      (stdSimplex.objEquiv α).toOrderHom j.as.down := le_rfl
  rw [dite_eq_left hle]
  exact Category.comp_id _

/-- At `1`, `spacesTruncUnit n` is `spacesTrunc n`. -/
theorem ι₁_spacesTruncUnit (n : ℕ) : SSet.ι₁ ≫ spacesTruncUnit.{u} n = spacesTrunc.{u} n := by
  apply SSet.hom_ext; intro r; apply ConcreteCategory.hom_ext; intro F
  let α : (Δ[1] : SSet.{u + 1}) _⦋r.unop.len⦌ := ((SSet.ι₁ (X := spaces.{u})).app r F).2
  have h1 (t : Fin (r.unop.len + 1)) : (stdSimplex.objEquiv α).toOrderHom t = 1 := rfl
  change spacesTruncUnitSimplex n F α = (spacesTrunc.{u} n).app r F
  refine EnrichedFunctor.ext SSet.{u}
    (C := SimplicialThickening (ULift.{u} (Fin (r.unop.len + 1)))) (D := KanCat.{u})
    (fun i ↦ rfl) (fun i j ↦ ?_)
  dsimp only [spacesTruncUnitSimplex]
  have hle : (stdSimplex.objEquiv α).toOrderHom i.as.down ≤
      (stdSimplex.objEquiv α).toOrderHom j.as.down := le_rfl
  rw [dite_eq_left hle]
  rfl

/-- At every Kan complex `K`, the component edge of `spacesTruncUnit n` is literally
`spacesEdge (moorePostnikovProj n K.obj)`. -/
theorem spacesTruncUnit_component_edge (n : ℕ) (K : KanCat.{u}) :
    have : K.obj.KanComplex := K.property
    SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const (spaces.ofKan K)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        spacesTruncUnit.{u} n) =
      (spacesEdge (moorePostnikovProj n K.obj)).edge := by
  dsimp only
  have : K.obj.KanComplex := K.property
  rw [spacesEdge_eq_spacesEdgeOfHom]
  let fK : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) KanCat.{u} :=
    spaces.ofKan K
  let c : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) KanCat.{u} :=
    (SimplicialThickening.functor
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).comp SSet.{u} fK
  let s : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) KanCat.{u} :=
    spacesTruncUnitSimplex n c (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hs : SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const (spaces.ofKan K)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        spacesTruncUnit.{u} n) = s := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  rw [hs]
  have hHom : simplicialNerveEdgeHom s = ObjectProperty.homMk (moorePostnikovProj n K.obj) := by
    apply (eHomEquiv SSet.{u}).injective
    dsimp only [simplicialNerveEdgeHom]
    rw [eHomEquiv_thickeningFunctorHom]
    have hMap : s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ =
        c.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ (ihom K.obj).map (moorePostnikovProj n K.obj) := by
      dsimp only [s, spacesTruncUnitSimplex]
      have h01 : (0 : Fin 2) ≤ 1 := by decide
      exact dite_eq_left h01
    have hConst : eHomEquiv SSet.{u} thickenedIntervalPath ≫
        (c.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ : _ ⟶ (ihom K.obj).obj K.obj) = kanEId K := by
      have h2 : thickeningFunctorHom
          ((SimplicialThickening.functor
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).comp SSet.{u} fK)
          thickenedIntervalPath = 𝟙 K := by
        rw [thickeningFunctorHom_functor_comp]
        let p0 : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 1))) ⟶ ⟨⟨0⟩⟩ :=
          (SimplicialThickening.functorMap
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj
              thickenedIntervalPath
        have hp : p0 = 𝟙 (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 1))) :=
          SimplicialThickening.Path.ext (Set.ext fun a ↦ by
            obtain rfl : a = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
            exact ⟨fun _ ↦ rfl, fun _ ↦ p0.left⟩)
        change thickeningFunctorHom fK p0 = 𝟙 K
        rw [hp]
        apply (eHomEquiv SSet.{u}).injective
        rw [eHomEquiv_thickeningFunctorHom, eHomEquiv_id, EnrichedFunctor.map_id]
        exact (eHomEquiv_id SSet.{u} K).symm
      have h1 : eHomEquiv SSet.{u} thickenedIntervalPath ≫
          (c.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ : _ ⟶ (ihom K.obj).obj K.obj) =
          eHomEquiv SSet.{u} (thickeningFunctorHom
            ((SimplicialThickening.functor
              (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).comp SSet.{u} fK)
            thickenedIntervalPath) :=
        (eHomEquiv_thickeningFunctorHom _ _).symm
      rw [h1, h2]
      exact eHomEquiv_id SSet.{u} K
    have hLHS : (eHomEquiv SSet.{u} thickenedIntervalPath ≫ s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :
        𝟙_ SSet.{u} ⟶ (ihom K.obj).obj (moorePostnikovObj n K.obj)) =
        kanEId K ≫ (ihom K.obj).map (moorePostnikovProj n K.obj) := by
      calc (eHomEquiv SSet.{u} thickenedIntervalPath ≫ s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :
            𝟙_ SSet.{u} ⟶ (ihom K.obj).obj (moorePostnikovObj n K.obj))
          = eHomEquiv SSet.{u} thickenedIntervalPath ≫
              ((c.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ : _ ⟶ (ihom K.obj).obj K.obj) ≫
                (ihom K.obj).map (moorePostnikovProj n K.obj)) := by
            rw [hMap]
        _ = (eHomEquiv SSet.{u} thickenedIntervalPath ≫
              (c.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ : _ ⟶ (ihom K.obj).obj K.obj)) ≫
              (ihom K.obj).map (moorePostnikovProj n K.obj) := (Category.assoc _ _ _).symm
        _ = kanEId K ≫ (ihom K.obj).map (moorePostnikovProj n K.obj) := by
            rw [hConst]
            rfl
    refine hLHS.trans ?_
    change MonoidalClosed.id K.obj ≫ (ihom K.obj).map (moorePostnikovProj n K.obj) =
      MonoidalClosed.curry' (moorePostnikovProj n K.obj)
    apply uncurry_injective
    rw [uncurry_natural_right, MonoidalClosed.id_eq, uncurry_curry]
    change (ρ_ K.obj).hom ≫ moorePostnikovProj n K.obj =
      uncurry (curry ((ρ_ K.obj).hom ≫ moorePostnikovProj n K.obj))
    rw [uncurry_curry]
  have hRec := ordinaryToSimplicialNerve_simplicialNerveEdgeHom s
  rw [hHom] at hRec
  exact hRec.symm

end SpacesTrunc

end

end HigherToposTheory
