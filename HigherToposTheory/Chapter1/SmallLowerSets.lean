module

public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
public import Mathlib.Order.UpperLower.Closure

/-!
# Small lower sets

The support step in [HTT Lemmas A.1.5.7–A.1.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=820)
(April 2017, printed p. 802) replaces a small set by its downward closure.
If each element has fewer than `κ` strict predecessors, a union of fewer
than `κ` principal lower sets still has size less than the regular cardinal `κ`.
-/

@[expose] public section

open CategoryTheory Set

universe u v

namespace HigherToposTheory

variable {A : Type u} [PartialOrder A] {κ : Cardinal.{v}} [Fact κ.IsRegular]

/-- Small strict predecessor sets give small principal lower sets. -/
theorem hasCardinalLT_Iic (a : A) (h : HasCardinalLT (Iio a) κ) :
    HasCardinalLT (Iic a) κ := by
  have haleph : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  rw [← insert_Iio, ← singleton_union]
  exact hasCardinalLT_union haleph (hasCardinalLT_of_finite _ _ haleph) h

/-- The actual lower closure of a small set remains small. -/
theorem hasCardinalLT_lowerClosure (hPred : ∀ a : A, HasCardinalLT (Iio a) κ)
    {S : Set A} (hS : HasCardinalLT S κ) :
    HasCardinalLT (↑(lowerClosure S) : Set A) κ := by
  have hUnion : (↑(lowerClosure S) : Set A) = ⋃ a : S, Iic a.val := by
    ext x
    simp only [SetLike.mem_coe, mem_lowerClosure, mem_iUnion, mem_Iic, Subtype.exists, exists_prop]
  rw [hUnion]
  exact hasCardinalLT_iUnion _ hS (fun a ↦ hasCardinalLT_Iic a.val (hPred a.val))

/-- Lower sets of cardinality below `κ`, ordered by inclusion. -/
abbrev SmallLowerSet (A : Type u) [PartialOrder A] (κ : Cardinal.{v}) :=
  {B : LowerSet A // HasCardinalLT (B : Set A) κ}

/-- A small seed determines a small lower set by taking its lower closure. -/
def smallLowerClosure (hPred : ∀ a : A, HasCardinalLT (Iio a) κ)
    {S : Set A} (hS : HasCardinalLT S κ) : SmallLowerSet A κ :=
  ⟨lowerClosure S, hasCardinalLT_lowerClosure hPred hS⟩

/-- The small lower closure lies below a small lower set exactly when the
original seed already lies in that lower set. -/
theorem smallLowerClosure_le_iff (hPred : ∀ a : A, HasCardinalLT (Iio a) κ)
    {S : Set A} (hS : HasCardinalLT S κ) (B : SmallLowerSet A κ) :
    smallLowerClosure hPred hS ≤ B ↔ S ⊆ (B.val : Set A) :=
  lowerClosure_le

/-- Unions of small families of small lower sets give upper bounds in the
inclusion poset. -/
theorem isCardinalFiltered_smallLowerSet : IsCardinalFiltered (SmallLowerSet A κ) κ where
  nonempty_cocone F hF := by
    let B : SmallLowerSet A κ :=
      ⟨⨆ i, (F.obj i).val, by
        rw [LowerSet.coe_iSup]
        exact hasCardinalLT_iUnion _ (hasCardinalLT_of_hasCardinalLT_arrow hF)
          fun i ↦ (F.obj i).property⟩
    exact ⟨{ pt := B, ι.app i := homOfLE (le_iSup (fun j ↦ (F.obj j).val) i) }⟩

/-- The small lower sets cover the original poset. -/
theorem iUnion_smallLowerSet (hPred : ∀ a : A, HasCardinalLT (Iio a) κ) :
    (⋃ B : SmallLowerSet A κ, (B.val : Set A)) = univ := by
  refine eq_univ_of_forall fun a ↦ ?_
  exact mem_iUnion_of_mem ⟨LowerSet.Iic a, hasCardinalLT_Iic a (hPred a)⟩ le_rfl

end HigherToposTheory
