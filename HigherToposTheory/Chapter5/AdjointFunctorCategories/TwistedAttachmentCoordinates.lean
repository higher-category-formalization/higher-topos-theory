module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentRank

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory AugmentedSimplexCategory Opposite SSet
open LeanFormalizations.Quasicategories (twistedArrowOrdinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories.TwistedAttachment

private def leftIndex {d : ℕ} (i : Fin (d + 1)) : Fin (d + d + 2) :=
  ⟨d - i.val, by omega⟩

private def rightIndex {d : ℕ} (i : Fin (d + 1)) : Fin (d + d + 2) :=
  ⟨d + 1 + i.val, by omega⟩

private theorem leftIndex_antitone {d : ℕ} : Antitone (@leftIndex d) := by
  intro i j h
  exact Nat.sub_le_sub_left h d

private theorem rightIndex_monotone {d : ℕ} : Monotone (@rightIndex d) := by
  intro i j h
  exact Nat.add_le_add_left h (d + 1)

private theorem index_comparison {d : ℕ} (i j : Fin (d+1)) : leftIndex i ≤ rightIndex j := by
  change d - i.val ≤ d + 1 + j.val
  omega

private theorem index_cases {d : ℕ} (i : Fin (d + d + 2)) :
    (∃ j : Fin (d + 1), leftIndex j = i) ∨ (∃ j : Fin (d + 1), rightIndex j = i) := by
  by_cases hi : i.val ≤ d
  · exact Or.inl ⟨⟨d - i.val, by omega⟩, Fin.ext (by dsimp [leftIndex]; omega)⟩
  · exact Or.inr ⟨⟨i.val - (d + 1), by omega⟩, Fin.ext (by dsimp [rightIndex]; omega)⟩


def ordinal {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) :
    Fin (d + d + 2) →o Fin (n + 1) :=
  (stdSimplex.objEquiv (SSet.opObjEquiv x)).toOrderHom

def label {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) (i : Fin (d + 1)) :
    Vertex n :=
  (ordinal x (leftIndex i), ordinal x (rightIndex i))

theorem precedes_label {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) {i j : Fin (d + 1)}
    (h : i ≤ j) : precedes (label x i) (label x j) :=
  ⟨(ordinal x).monotone (leftIndex_antitone h), (ordinal x).monotone (rightIndex_monotone h)⟩

noncomputable def chain {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) :
    Finset (Vertex n) := Finset.univ.image (label x)

theorem chain_nested {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) :
    ∀ a ∈ chain x, ∀ b ∈ chain x, precedes a b ∨ precedes b a := by
  intro a ha b hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  exact (le_total i j).imp (precedes_label x) (precedes_label x)

theorem chain_valid {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) :
    ∀ a ∈ chain x, a.1 ≤ a.2 := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact (ordinal x).monotone (index_comparison i i)

theorem mem_chain {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) (v : Vertex n) :
    v ∈ chain x ↔ ∃ i, label x i = v := by
  simp [chain]

theorem mem_support_iff {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) (v : Fin (n + 1)) :
    v ∈ intervalChainSupport (chain x) ↔ v ∈ Set.range (ordinal x) := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i, rfl⟩ := (mem_chain x y).mp hy
      exact ⟨leftIndex i, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i, rfl⟩ := (mem_chain x y).mp hy
      exact ⟨rightIndex i, rfl⟩
  · rintro ⟨i, rfl⟩
    rcases index_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨label x j, (mem_chain x _).mpr ⟨j, rfl⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨label x j, (mem_chain x _).mpr ⟨j, rfl⟩, rfl⟩)

abbrev twistedBoundary {n : ℕ} : (T (Δ[n] : SSet.{u})).Subcomplex :=
  Subcomplex.range (Tmap (boundary.{u} n).ι)

theorem mem_twistedBoundary_iff {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) :
    x ∈ (twistedBoundary : (T (Δ[n] : SSet.{u})).Subcomplex).obj (op ⦋d⦌) ↔
      ∃ v, v ∉ intervalChainSupport (chain x) := by
  change (∃ y, (Tmap (boundary.{u} n).ι).app (op ⦋d⦌) y = x) ↔ _
  constructor
  · rintro ⟨y, rfl⟩
    have h := (SSet.opObjEquiv y).property
    obtain ⟨v, hv⟩ := (mem_boundary_iff_notMem_range _).mp h
    exact ⟨v, ((mem_support_iff _ _).not).mpr hv⟩
  · rintro ⟨v, hv⟩
    have h := (mem_boundary_iff_notMem_range _).mpr ⟨v, ((mem_support_iff _ _).not).mp hv⟩
    exact ⟨SSet.opObjEquiv.symm ⟨SSet.opObjEquiv x, h⟩, by
      apply SSet.opObjEquiv.injective
      simp only [Tmap]
      rfl⟩

private theorem leftIndex_inl {d : ℕ} (i : Fin (d+1)) :
    (inl' ⦋d⦌ ⦋d⦌).toOrderHom i.rev = leftIndex i := by
  apply Fin.ext
  rw [inl'_eval]
  change d + 1 - (i.val + 1) = d - i.val
  omega

private theorem rightIndex_inr {d : ℕ} (i : Fin (d+1)) :
    (inr' ⦋d⦌ ⦋d⦌).toOrderHom i = rightIndex i := by
  rw [inr'_eval]
  rfl

private theorem twistedMap_leftIndex {d e : ℕ} (f : ⦋d⦌ ⟶ ⦋e⦌) (i : Fin (d+1)) :
    (twistedArrowOrdinal.map (SimplexCategory.rev.map f)).toOrderHom (leftIndex i) =
      leftIndex (f.toOrderHom i) := by
  have h := inl_comp_tensorHom (x₁ := .of ⦋d⦌) (x₂ := .of ⦋d⦌)
    (y₁ := .of ⦋e⦌) (y₂ := .of ⦋e⦌) (SimplexCategory.rev.map f)
    (SimplexCategory.rev.map (SimplexCategory.rev.map f))
  have hh := congrArg (fun a ↦ SimplexCategory.Hom.toOrderHom a i.rev) h
  change (twistedArrowOrdinal.map (SimplexCategory.rev.map f)).toOrderHom
      ((inl' ⦋d⦌ ⦋d⦌).toOrderHom i.rev) =
    (inl' ⦋e⦌ ⦋e⦌).toOrderHom ((SimplexCategory.rev.map f).toOrderHom i.rev) at hh
  rw [SimplexCategory.rev_map_apply, Fin.rev_rev, leftIndex_inl, leftIndex_inl] at hh
  exact hh

private theorem twistedMap_rightIndex {d e : ℕ} (f : ⦋d⦌ ⟶ ⦋e⦌) (i : Fin (d+1)) :
    (twistedArrowOrdinal.map (SimplexCategory.rev.map f)).toOrderHom (rightIndex i) =
      rightIndex (f.toOrderHom i) := by
  have h := inr_comp_tensorHom (x₁ := .of ⦋d⦌) (x₂ := .of ⦋d⦌)
    (y₁ := .of ⦋e⦌) (y₂ := .of ⦋e⦌) (SimplexCategory.rev.map f)
    (SimplexCategory.rev.map (SimplexCategory.rev.map f))
  have hh := congrArg (fun a ↦ SimplexCategory.Hom.toOrderHom a i) h
  change (twistedArrowOrdinal.map (SimplexCategory.rev.map f)).toOrderHom
      ((inr' ⦋d⦌ ⦋d⦌).toOrderHom i) =
    (inr' ⦋e⦌ ⦋e⦌).toOrderHom ((SimplexCategory.rev.map (SimplexCategory.rev.map f)).toOrderHom i)
      at hh
  rw [SimplexCategory.rev_map_apply, SimplexCategory.rev_map_apply, Fin.rev_rev, Fin.rev_rev,
    rightIndex_inr, rightIndex_inr] at hh
  exact hh


/-- The interval labels under a simplex operator are the original labels
restricted along that operator. -/
theorem label_map {n d e : ℕ} (f : ⦋d⦌ ⟶ ⦋e⦌)
    (x : (T (Δ[n] : SSet.{u})) _⦋e⦌) (i : Fin (d+1)) :
    label (((T _).map f.op x)) i = label (x) (f.toOrderHom i) := by
  change (ordinal x ((twistedArrowOrdinal.map (SimplexCategory.rev.map f)).toOrderHom (leftIndex i)),
    ordinal x ((twistedArrowOrdinal.map (SimplexCategory.rev.map f)).toOrderHom (rightIndex i))) =
      (ordinal x (leftIndex (f.toOrderHom i)), ordinal x (rightIndex (f.toOrderHom i)))
  rw [twistedMap_leftIndex, twistedMap_rightIndex]

/-- The labels of a twisted simplex determine that simplex in all degrees. -/
theorem label_ext {n d : ℕ} {x y : (T (Δ[n] : SSet.{u})) _⦋d⦌}
    (h : ∀ i, label (x) i = label (y) i) : x = y := by
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro k
  rcases index_cases k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact congrArg Prod.fst (h j)
  · exact congrArg Prod.snd (h j)

/-- Factor a twisted simplex through an order-reflecting simplex when the
interval chain of the former is contained in the interval chain of the latter. -/
theorem factor {n d e : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌)
    (w : (T (Δ[n] : SSet.{u})) _⦋e⦌)
    (hReflect : ∀ i j, precedes (label (w) i) (label (w) j) → i ≤ j)
    (h : chain x ⊆ chain w) :
    ∃ f : ⦋d⦌ ⟶ ⦋e⦌, (T _).map f.op w = x := by
  have hp (i : Fin (d+1)) : ∃ j, label (w) j = label (x) i := by
    have hi := h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    exact ⟨j, hj⟩
  choose f hf using hp
  have hm : Monotone f := by
    intro i j hij
    apply hReflect
    rw [hf i, hf j]
    exact precedes_label x hij
  let g : ⦋d⦌ ⟶ ⦋e⦌ := SimplexCategory.Hom.mk ⟨f, hm⟩
  refine ⟨g, label_ext (fun i ↦ ?_)⟩
  rw [label_map]
  exact hf i


/-- The range of an order-reflecting twisted simplex is determined by
inclusion of interval chains. This applies in every testing degree. -/
theorem cellRange {n d e : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌)
    (w : (T (Δ[n] : SSet.{u})) _⦋e⦌)
    (hReflect : ∀ i j, precedes (label (w) i) (label (w) j) → i ≤ j) :
    x ∈ (Subcomplex.range (SSet.yonedaEquiv.symm w)).obj (op ⦋d⦌) ↔
      chain x ⊆ chain w := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [SSet.yonedaEquiv_symm_app]
    intro i hi
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hi
    rw [label_map] at h
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h⟩
  · intro h
    obtain ⟨f, hf⟩ := factor x w hReflect h
    exact ⟨stdSimplex.objEquiv.symm f, (SSet.yonedaEquiv_symm_app_objEquiv_symm w f).trans hf⟩


/-- Evaluate the left reversed block and the right block of an original
twisted simplex built from a nested sequence. -/
private def blockValue {n d : ℕ} (f : Fin (d + 1) → Vertex n) (k : Fin (d+d+2)) :
    Fin (n + 1) :=
  if hk : k.val ≤ d then (f ⟨d-k.val, by omega⟩).1
  else (f ⟨k.val-(d+1), by omega⟩).2

private theorem blockValue_monotone {n d : ℕ} (f : Fin (d + 1) → Vertex n)
    (hn : ∀ i j, i ≤ j → precedes (f i) (f j))
    (hv : ∀ i, (f i).1 ≤ (f i).2) : Monotone (blockValue f) := by
  intro i j hij
  change i.val ≤ j.val at hij
  unfold blockValue
  split <;> rename_i hi <;> split <;> rename_i hj
  · apply (hn ⟨d-j.val, by omega⟩ ⟨d-i.val, by omega⟩ ?_).1
    change d-j.val ≤ d-i.val
    omega
  · exact ((hn 0 ⟨d-i.val, by omega⟩ (Fin.zero_le _)).1.trans (hv 0)).trans
      (hn 0 ⟨j.val-(d+1), by omega⟩ (Fin.zero_le _)).2
  · omega
  · apply (hn ⟨i.val-(d+1), by omega⟩ ⟨j.val-(d+1), by omega⟩ ?_).2
    change i.val-(d+1) ≤ j.val-(d+1)
    omega

/-- Build a simplex of the actual edgewise subdivision from the ordered
interval coordinates. -/
def simplexOfLabels {n d : ℕ} (f : Fin (d + 1) → Vertex n)
    (hn : ∀ i j, i ≤ j → precedes (f i) (f j))
    (hv : ∀ i, (f i).1 ≤ (f i).2) :
    (T (Δ[n] : SSet.{u})) _⦋d⦌ :=
  SSet.opObjEquiv.symm (stdSimplex.objMk ⟨blockValue f, blockValue_monotone f hn hv⟩)

theorem label_simplexOfLabels {n d : ℕ} (f : Fin (d + 1) → Vertex n)
    (hn : ∀ i j, i ≤ j → precedes (f i) (f j)) (hv : ∀ i, (f i).1 ≤ (f i).2)
    (i : Fin (d + 1)) : label (simplexOfLabels.{u} f hn hv) i = f i := by
  change (blockValue f (leftIndex i), blockValue f (rightIndex i)) = _
  apply Prod.ext
  · change blockValue f (leftIndex i) = (f i).1
    unfold blockValue
    rw [dite_eq_left (by change d-i.val ≤ d; omega)]
    have hi : (⟨d-(leftIndex i).val, by have := i.isLt; omega⟩ : Fin (d+1)) = i := by
      apply Fin.ext
      change d-(d-i.val) = i.val
      omega
    rw [hi]
  · change blockValue f (rightIndex i) = (f i).2
    unfold blockValue
    rw [dite_eq_right (by change ¬ d+1+i.val ≤ d; omega)]
    have hi : (⟨(rightIndex i).val-(d+1), by change d+1+i.val-(d+1)<d+1; omega⟩ : Fin (d+1)) = i := by
      apply Fin.ext
      change d+1+i.val-(d+1) = i.val
      omega
    rw [hi]

/-- The left coordinate of an actual label evaluates the original
source map, with the reversed parameter. -/
theorem label_fst_eq_src {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) (i : Fin (d+1)) :
    (label x i).1 = (stdSimplex.objEquiv
      (SSet.opObjEquiv ((src (Δ[n] : SSet.{u})).app (op ⦋d⦌) x))).toOrderHom i.rev := by
  change ordinal x (leftIndex i) = ordinal x ((inl' ⦋d⦌ ⦋d⦌).toOrderHom i.rev)
  rw [leftIndex_inl]

/-- The right coordinate of an actual label evaluates the original
target map on the same parameter. -/
theorem label_snd_eq_tgt {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) (i : Fin (d+1)) :
    (label x i).2 =
      (stdSimplex.objEquiv ((tgt (Δ[n] : SSet.{u})).app (op ⦋d⦌) x)).toOrderHom i := by
  change ordinal x (rightIndex i) = ordinal x ((inr' ⦋d⦌ ⦋d⦌).toOrderHom i)
  rw [rightIndex_inr]

end HigherToposTheory.AdjointFunctorCategories.TwistedAttachment
