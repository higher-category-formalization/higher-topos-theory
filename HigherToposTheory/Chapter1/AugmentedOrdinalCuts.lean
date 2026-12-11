module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.Order.Interval.Finset.Fin

/-!
# Cuts of augmented ordinals

HTT Definition 1.2.8.1 uses cuts that may have an empty block.
For a map into an ordered sum of augmented ordinals, the pullback
of the first block is an initial segment. Its length determines
both source blocks and the two restricted ordinal maps.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

/-- The number of vertices, including zero for the empty ordinal. -/
def augmentedOrdinalSize : AugmentedSimplexCategory → ℕ
  | .star => 0
  | .of a => a.len + 1

private def ordinalOfSize : ℕ → AugmentedSimplexCategory
  | 0 => .star
  | n + 1 => .of ⦋n⦌

@[simp] private theorem size_ordinalOfSize (n : ℕ) :
    augmentedOrdinalSize (ordinalOfSize n) = n := by
  cases n <;> rfl

private theorem augmentedOrdinalSize_injective : Function.Injective augmentedOrdinalSize := by
  have h (a : AugmentedSimplexCategory) : ordinalOfSize (augmentedOrdinalSize a) = a := by
    cases a with
    | star => rfl
    | of a => cases a; rfl
  exact (fun _ _ e ↦ (h _).symm.trans ((congrArg ordinalOfSize e).trans (h _)))

private def emptyOrderHom (n : ℕ) : Fin 0 →o Fin n where
  toFun := Fin.elim0
  monotone' := fun i ↦ i.elim0

/-- Actual augmented ordinal maps are monotone maps on vertices. -/
def augmentedOrdinalMapEquiv (a b : AugmentedSimplexCategory) :
    (a ⟶ b) ≃ (Fin (augmentedOrdinalSize a) →o Fin (augmentedOrdinalSize b)) := by
  cases a with
  | star =>
    refine
      { toFun := fun _ ↦ emptyOrderHom _
        invFun := fun _ ↦ WithInitial.starInitial.to b
        left_inv := fun f ↦ WithInitial.starInitial.hom_ext _ f
        right_inv := ?_ }
    intro f
    ext i
    exact i.elim0
  | of a =>
    cases b with
    | of b => exact SimplexCategory.homEquivOrderHom
    | star =>
      refine
        { toFun := fun f ↦ (WithInitial.false_of_to_star f).elim
          invFun := fun f ↦ (f ⟨0, Nat.succ_pos a.len⟩).elim0
          left_inv := fun f ↦ (WithInitial.false_of_to_star f).elim
          right_inv := fun f ↦ (f ⟨0, Nat.succ_pos a.len⟩).elim0 }

private abbrev vertices {a b : AugmentedSimplexCategory} (f : a ⟶ b) :=
  augmentedOrdinalMapEquiv a b f

private theorem vertices_comp {a b c : AugmentedSimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (i : Fin (augmentedOrdinalSize a)) :
    vertices (f ≫ g) i = vertices g (vertices f i) := by
  cases a with
  | star => exact i.elim0
  | of a =>
    cases b with
    | star => exact (WithInitial.false_of_to_star f).elim
    | of b =>
      cases c with
      | star => exact (WithInitial.false_of_to_star g).elim
      | of c => rfl

private theorem vertices_eqToHom {a b : AugmentedSimplexCategory} (h : a = b)
    (i : Fin (augmentedOrdinalSize a)) : (vertices (eqToHom h) i).val = i.val := by
  subst b
  cases a with
  | star => exact i.elim0
  | of a => rfl

private theorem size_tensor (a b : AugmentedSimplexCategory) :
    augmentedOrdinalSize (a ⊗ b) = augmentedOrdinalSize a + augmentedOrdinalSize b := by
  cases a <;> cases b
  case of.of a b =>
    change a.len + b.len + 1 + 1 = (a.len + 1) + (b.len + 1)
    omega
  case of.star => rfl
  case star.of b => exact (Nat.zero_add (b.len + 1)).symm
  case star.star => rfl

private theorem vertices_inl {a b : AugmentedSimplexCategory}
    (i : Fin (augmentedOrdinalSize a)) :
    (vertices (AugmentedSimplexCategory.inl a b) i).val = i.val := by
  cases a with
  | star => exact i.elim0
  | of a =>
    cases b with
    | star => rfl
    | of b =>
      exact congrArg Fin.val (AugmentedSimplexCategory.inl'_eval a b i)

private theorem vertices_inr {a b : AugmentedSimplexCategory}
    (i : Fin (augmentedOrdinalSize b)) :
    (vertices (AugmentedSimplexCategory.inr a b) i).val = augmentedOrdinalSize a + i.val := by
  cases b with
  | star => exact i.elim0
  | of b =>
    cases a with
    | star => exact (Nat.zero_add _).symm
    | of a =>
      exact congrArg Fin.val (AugmentedSimplexCategory.inr'_eval a b i)

private def vertexCut {s t : ℕ} (f : Fin s →o Fin t) (a : ℕ) : Fin (s + 1) :=
  ⟨(Finset.univ.filter fun i ↦ (f i).val < a).card, by
    have h := Finset.card_le_card (Finset.filter_subset (fun i ↦ (f i).val < a) Finset.univ)
    simpa using Nat.lt_succ_of_le h⟩

private theorem vertexCut_spec {s t : ℕ} (f : Fin s →o Fin t) (a : ℕ) (i : Fin s) :
    (f i).val < a ↔ i.val < (vertexCut f a).val := by
  let L := Finset.univ.filter (fun j ↦ (f j).val < a)
  change (f i).val < a ↔ i.val < L.card
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ L := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      have h : (f j).val ≤ (f i).val := f.monotone hj
      simp [L, h.trans_lt hi]
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    exact h
  · intro hi
    by_contra h
    have hsub : L ⊆ Finset.Iio i := by
      intro j hj
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      refine lt_of_not_ge (fun hij ↦ h ?_)
      have hle : (f i).val ≤ (f j).val := f.monotone hij
      exact hle.trans_lt hj
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    exact (Nat.not_le_of_gt hi) hle

/-- The source cut of a map into an ordered sum counts the vertices in the first block. -/
def augmentedOrdinalCut {d a b : AugmentedSimplexCategory} (f : d ⟶ a ⊗ b) :
    Fin (augmentedOrdinalSize d + 1) :=
  vertexCut (vertices f) (augmentedOrdinalSize a)

/-- The inverse image of the left summand is exactly the initial segment of the cut. -/
theorem augmentedOrdinalCut_spec {d a b : AugmentedSimplexCategory} (f : d ⟶ a ⊗ b)
    (i : Fin (augmentedOrdinalSize d)) :
    ((augmentedOrdinalMapEquiv d (a ⊗ b) f) i).val < augmentedOrdinalSize a ↔
      i.val < (augmentedOrdinalCut f).val :=
  vertexCut_spec (vertices f) (augmentedOrdinalSize a) i

/-- The two augmented ordinals of a given cut, in their original order. -/
def augmentedOrdinalCutBlocks (d : AugmentedSimplexCategory) (k : Fin (augmentedOrdinalSize d + 1)) :
    AugmentedSimplexCategory × AugmentedSimplexCategory :=
  (ordinalOfSize k.val, ordinalOfSize (augmentedOrdinalSize d - k.val))

private theorem cutBlocks_leftSize (d : AugmentedSimplexCategory) (k : Fin (augmentedOrdinalSize d + 1)) :
    augmentedOrdinalSize (augmentedOrdinalCutBlocks d k).1 = k.val :=
  size_ordinalOfSize _

private theorem cutBlocks_rightSize (d : AugmentedSimplexCategory) (k : Fin (augmentedOrdinalSize d + 1)) :
    augmentedOrdinalSize (augmentedOrdinalCutBlocks d k).2 = augmentedOrdinalSize d - k.val :=
  size_ordinalOfSize _

private theorem cutBlocks_eq (d : AugmentedSimplexCategory) (k : Fin (augmentedOrdinalSize d + 1)) :
    d = (tensor AugmentedSimplexCategory).obj (augmentedOrdinalCutBlocks d k) := by
  apply augmentedOrdinalSize_injective
  change augmentedOrdinalSize d = augmentedOrdinalSize
    ((augmentedOrdinalCutBlocks d k).1 ⊗ (augmentedOrdinalCutBlocks d k).2)
  rw [size_tensor, cutBlocks_leftSize, cutBlocks_rightSize]
  omega

/-- The source identifies with the ordered sum of its two blocks. -/
def augmentedOrdinalCutIso (d : AugmentedSimplexCategory) (k : Fin (augmentedOrdinalSize d + 1)) :
    d ≅ (tensor AugmentedSimplexCategory).obj (augmentedOrdinalCutBlocks d k) :=
  eqToIso (cutBlocks_eq d k)

private theorem ordinalMap_ext {a b : AugmentedSimplexCategory} {f g : a ⟶ b}
    (h : ∀ i, (vertices f i).val = (vertices g i).val) : f = g := by
  apply (augmentedOrdinalMapEquiv a b).injective
  ext i
  exact h i

private def cutLeftToSource (d : AugmentedSimplexCategory) (k : Fin (augmentedOrdinalSize d + 1)) :
    (augmentedOrdinalCutBlocks d k).1 ⟶ d :=
  AugmentedSimplexCategory.inl _ _ ≫ (augmentedOrdinalCutIso d k).inv

private def cutRightToSource (d : AugmentedSimplexCategory) (k : Fin (augmentedOrdinalSize d + 1)) :
    (augmentedOrdinalCutBlocks d k).2 ⟶ d :=
  AugmentedSimplexCategory.inr _ _ ≫ (augmentedOrdinalCutIso d k).inv

private theorem cutLeftToSource_vertex (d : AugmentedSimplexCategory) (k : Fin (augmentedOrdinalSize d + 1))
    (i : Fin (augmentedOrdinalSize (augmentedOrdinalCutBlocks d k).1)) :
    (vertices (cutLeftToSource d k) i).val = i.val := by
  unfold cutLeftToSource
  rw [vertices_comp]
  change (vertices (eqToHom (cutBlocks_eq d k).symm) (vertices (AugmentedSimplexCategory.inl _ _) i)).val = _
  rw [vertices_eqToHom, vertices_inl]

private theorem cutRightToSource_vertex (d : AugmentedSimplexCategory) (k : Fin (augmentedOrdinalSize d + 1))
    (i : Fin (augmentedOrdinalSize (augmentedOrdinalCutBlocks d k).2)) :
    (vertices (cutRightToSource d k) i).val = k.val + i.val := by
  unfold cutRightToSource
  rw [vertices_comp]
  change (vertices (eqToHom (cutBlocks_eq d k).symm) (vertices (AugmentedSimplexCategory.inr _ _) i)).val = _
  rw [vertices_eqToHom, vertices_inr, cutBlocks_leftSize]

private def restrictLeft {d a b : AugmentedSimplexCategory} (f : d ⟶ a ⊗ b)
    (bound : ∀ i, (vertices f i).val < augmentedOrdinalSize a) : d ⟶ a :=
  (augmentedOrdinalMapEquiv d a).symm
    { toFun i := ⟨(vertices f i).val, bound i⟩
      monotone' := fun _ _ h ↦ (vertices f).monotone h }

private theorem restrictLeft_fac {d a b : AugmentedSimplexCategory} (f : d ⟶ a ⊗ b)
    (bound : ∀ i, (vertices f i).val < augmentedOrdinalSize a) :
    restrictLeft f bound ≫ AugmentedSimplexCategory.inl a b = f := by
  apply ordinalMap_ext
  intro i
  rw [vertices_comp, vertices_inl]
  simp [restrictLeft]
  rfl

private def restrictRight {d a b : AugmentedSimplexCategory} (f : d ⟶ a ⊗ b)
    (bound : ∀ i, augmentedOrdinalSize a ≤ (vertices f i).val) : d ⟶ b :=
  (augmentedOrdinalMapEquiv d b).symm
    { toFun i := ⟨(vertices f i).val - augmentedOrdinalSize a, by
        have h := (vertices f i).isLt.trans_le (size_tensor a b).le
        have ha := bound i
        omega⟩
      monotone' _ _ h := Nat.sub_le_sub_right ((vertices f).monotone h) _ }

private theorem restrictRight_fac {d a b : AugmentedSimplexCategory} (f : d ⟶ a ⊗ b)
    (bound : ∀ i, augmentedOrdinalSize a ≤ (vertices f i).val) :
    restrictRight f bound ≫ AugmentedSimplexCategory.inr a b = f := by
  apply ordinalMap_ext
  intro i
  rw [vertices_comp, vertices_inr]
  simp [restrictRight]
  exact Nat.add_sub_of_le (bound i)

private abbrev cutFactor {d a b : AugmentedSimplexCategory} (f : d ⟶ a ⊗ b)
    (k : Fin (augmentedOrdinalSize d + 1)) :=
  { g : augmentedOrdinalCutBlocks d k ⟶ (a, b) //
    (augmentedOrdinalCutIso d k).hom ≫ (tensor AugmentedSimplexCategory).map g = f }

private def factorAtCut {d a b : AugmentedSimplexCategory} (f : d ⟶ a ⊗ b) :
    cutFactor f (augmentedOrdinalCut f) := by
  let k := augmentedOrdinalCut f
  let P := augmentedOrdinalCutBlocks d k
  let gL := cutLeftToSource d k ≫ f
  let gR := cutRightToSource d k ≫ f
  have hl (i) : (vertices gL i).val < augmentedOrdinalSize a := by
    change (vertices (cutLeftToSource d k ≫ f) i).val < _
    rw [vertices_comp, augmentedOrdinalCut_spec]
    change (vertices (cutLeftToSource d k) i).val < k.val
    rw [cutLeftToSource_vertex]
    simpa only [cutBlocks_leftSize] using i.isLt
  have hr (i) : augmentedOrdinalSize a ≤ (vertices gR i).val := by
    change augmentedOrdinalSize a ≤ (vertices (cutRightToSource d k ≫ f) i).val
    rw [vertices_comp, ← not_lt, augmentedOrdinalCut_spec]
    change ¬ (vertices (cutRightToSource d k) i).val < k.val
    rw [cutRightToSource_vertex]
    omega
  let hL := restrictLeft gL hl
  let hR := restrictRight gR hr
  refine ⟨hL ×ₘ hR, ?_⟩
  have he : (tensor AugmentedSimplexCategory).map (hL ×ₘ hR) =
      (augmentedOrdinalCutIso d k).inv ≫ f := by
    apply AugmentedSimplexCategory.tensorObj_hom_ext
    · change AugmentedSimplexCategory.inl P.1 P.2 ≫ (hL ⊗ₘ hR) =
        AugmentedSimplexCategory.inl P.1 P.2 ≫ (augmentedOrdinalCutIso d k).inv ≫ f
      rw [AugmentedSimplexCategory.inl_comp_tensorHom, ← Category.assoc]
      exact restrictLeft_fac gL hl
    · change AugmentedSimplexCategory.inr P.1 P.2 ≫ (hL ⊗ₘ hR) =
        AugmentedSimplexCategory.inr P.1 P.2 ≫ (augmentedOrdinalCutIso d k).inv ≫ f
      rw [AugmentedSimplexCategory.inr_comp_tensorHom, ← Category.assoc]
      exact restrictRight_fac gR hr
  change (augmentedOrdinalCutIso d k).hom ≫ (tensor AugmentedSimplexCategory).map (hL ×ₘ hR) = f
  exact (congrArg (fun m ↦ (augmentedOrdinalCutIso d k).hom ≫ m) he).trans
    ((augmentedOrdinalCutIso d k).hom_inv_id_assoc f)

private theorem factor_left_vertex {d a b : AugmentedSimplexCategory} {f : d ⟶ a ⊗ b}
    {k : Fin (augmentedOrdinalSize d + 1)} (g : cutFactor f k)
    (i : Fin (augmentedOrdinalSize (augmentedOrdinalCutBlocks d k).1)) :
    (vertices f (vertices (cutLeftToSource d k) i)).val = (vertices g.val.1 i).val := by
  have h : cutLeftToSource d k ≫ f = g.val.1 ≫ AugmentedSimplexCategory.inl a b := calc
    _ = cutLeftToSource d k ≫ (augmentedOrdinalCutIso d k).hom ≫ (g.val.1 ⊗ₘ g.val.2) :=
      congrArg (fun m ↦ cutLeftToSource d k ≫ m) g.property.symm
    _ = _ := by
      unfold cutLeftToSource
      rw [Category.assoc, Iso.inv_hom_id_assoc, AugmentedSimplexCategory.inl_comp_tensorHom]
  simpa only [vertices_comp, vertices_inl] using congrArg (fun m ↦ (vertices m i).val) h

private theorem factor_right_vertex {d a b : AugmentedSimplexCategory} {f : d ⟶ a ⊗ b}
    {k : Fin (augmentedOrdinalSize d + 1)} (g : cutFactor f k)
    (i : Fin (augmentedOrdinalSize (augmentedOrdinalCutBlocks d k).2)) :
    (vertices f (vertices (cutRightToSource d k) i)).val = augmentedOrdinalSize a + (vertices g.val.2 i).val := by
  have h : cutRightToSource d k ≫ f = g.val.2 ≫ AugmentedSimplexCategory.inr a b := calc
    _ = cutRightToSource d k ≫ (augmentedOrdinalCutIso d k).hom ≫ (g.val.1 ⊗ₘ g.val.2) :=
      congrArg (fun m ↦ cutRightToSource d k ≫ m) g.property.symm
    _ = _ := by
      unfold cutRightToSource
      rw [Category.assoc, Iso.inv_hom_id_assoc, AugmentedSimplexCategory.inr_comp_tensorHom]
  simpa only [vertices_comp, vertices_inr] using congrArg (fun m ↦ (vertices m i).val) h

private theorem cutLength_eq_of_factor {d a b : AugmentedSimplexCategory} {f : d ⟶ a ⊗ b}
    {k : Fin (augmentedOrdinalSize d + 1)} (g : cutFactor f k) :
    k = augmentedOrdinalCut f := by
  have h (i : Fin (augmentedOrdinalSize d)) : (vertices f i).val < augmentedOrdinalSize a ↔ i.val < k.val := by
    by_cases hi : i.val < k.val
    · let j : Fin (augmentedOrdinalSize (augmentedOrdinalCutBlocks d k).1) :=
        ⟨i.val, by rw [cutBlocks_leftSize]; exact hi⟩
      have hj : vertices (cutLeftToSource d k) j = i := Fin.ext (cutLeftToSource_vertex d k j)
      have hv := (factor_left_vertex g j)
      rw [hj] at hv
      rw [hv]
      exact ⟨fun _ ↦ hi, fun _ ↦ (vertices g.val.1 j).isLt⟩
    · let j : Fin (augmentedOrdinalSize (augmentedOrdinalCutBlocks d k).2) :=
        ⟨i.val - k.val, by
          rw [cutBlocks_rightSize]
          have hiLt := i.isLt
          omega⟩
      have hj : vertices (cutRightToSource d k) j = i := by
        apply Fin.ext
        rw [cutRightToSource_vertex]
        exact Nat.add_sub_of_le (Nat.le_of_not_gt hi)
      have hv := factor_right_vertex g j
      rw [hj] at hv
      rw [hv]
      exact ⟨fun h ↦ by omega, fun h ↦ (hi h).elim⟩
  apply Fin.ext
  by_contra hne
  have hk := k.isLt
  have hc := (augmentedOrdinalCut f).isLt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let i : Fin (augmentedOrdinalSize d) := ⟨k.val, by omega⟩
    exact Nat.lt_irrefl k.val ((h i).1 ((augmentedOrdinalCut_spec f i).2 hlt))
  · let i : Fin (augmentedOrdinalSize d) := ⟨(augmentedOrdinalCut f).val, by omega⟩
    exact Nat.lt_irrefl (augmentedOrdinalCut f).val ((augmentedOrdinalCut_spec f i).1 ((h i).2 hgt))

/-- There is exactly one cut and pair of ordinal maps that reconstruct a map into an ordered sum. -/
@[instance_reducible]
def augmentedOrdinalCutFactorization {d a b : AugmentedSimplexCategory} (f : d ⟶ a ⊗ b) :
    Unique (Σ k, { g : augmentedOrdinalCutBlocks d k ⟶ (a, b) //
      (augmentedOrdinalCutIso d k).hom ≫ (tensor AugmentedSimplexCategory).map g = f }) where
  default := ⟨augmentedOrdinalCut f, factorAtCut f⟩
  uniq := by
    rintro ⟨k, g⟩
    have hk := cutLength_eq_of_factor g
    subst k
    apply congrArg (Sigma.mk (augmentedOrdinalCut f))
    apply Subtype.ext
    apply Prod.ext
    · apply ordinalMap_ext
      intro i
      exact (factor_left_vertex g i).symm.trans (factor_left_vertex (factorAtCut f) i)
    · apply ordinalMap_ext
      intro i
      exact Nat.add_left_cancel
        ((factor_right_vertex g i).symm.trans (factor_right_vertex (factorAtCut f) i))

end HigherToposTheory
