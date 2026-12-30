module

public import HigherToposTheory.Chapter7.OrderedFrontierRanks

/-!
# Unary o-minimal geometry for relative frontier ranks

A unary locus presented by finitely many points and open intervals is a finite Boolean
combination of closed rays. Consequently the existing relative-frontier rank on a finite
subspace drops to zero, and on an infinite subspace it drops to at most one. This supplies
the modelwise hypotheses needed to transfer the dimension upper bound to the topology of
complete types in HTT Example 7.2.4.21 (IAS April 2017, printed p. 748).

The `Presented` hypothesis encodes the unary o-minimal geometric presentation. It includes
unbounded intervals, the whole order, and the empty union. It is not a dimension hypothesis.

Adapted from [Yonoha's native-checked handoff for Hub #3748](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3748#issuecomment-7975755763),
using the Book's actual `OrderedFrontierRank` API.
-/

@[expose] public section

open Set Topology TopologicalSpace
open HigherToposTheory.OrderedFrontierRank

namespace HigherToposTheory.UnaryOMinimalTransfer

/-- A one-dimensional o-minimal piece is a point or an open interval.
An absent left or right bound represents an interval unbounded in that direction. -/
inductive Piece (M : Type*) where
  | point (x : M)
  | interval (lo hi : Option M)

/-- The subset of the ordered line represented by a piece. -/
def Piece.carrier {M : Type*} [LinearOrder M] : Piece M → Set M
  | .point x => {x}
  | .interval none none => univ
  | .interval (some x) none => Ioi x
  | .interval none (some y) => Iio y
  | .interval (some x) (some y) => Ioo x y

theorem Piece.unaryCells {M : Type*} [LinearOrder M] (a : Piece M) :
    UnaryCells a.carrier := by
  cases a with
  | point x => exact UnaryCells.singleton x
  | interval lo hi =>
    cases lo <;> cases hi
    · exact UnaryCells.univ
    · exact UnaryCells.Iio _
    · exact UnaryCells.Ioi _
    · exact UnaryCells.Ioo _ _

/-- The usual unary o-minimal presentation by finitely many points and open intervals. -/
def Presented {M : Type*} [LinearOrder M] (s : Set M) : Prop :=
  ∃ pieces : Finset (Piece M), s = ⋃ p ∈ pieces, p.carrier

theorem Presented.unaryCells {M : Type*} [LinearOrder M] {s : Set M} (hs : Presented s) :
    UnaryCells s := by
  obtain ⟨pieces, rfl⟩ := hs
  exact UnaryCells.biUnion_finset pieces Piece.carrier (fun p _ ↦ p.unaryCells)

/-- With exactly one coordinate, a Boolean-ray presentation yields all three rank transfer
hypotheses: the zero-rank criterion, strict relative-frontier drop on nonempty loci, and the
rank bound on the whole coordinate space. The family `A` will be instantiated by formula loci. -/
theorem rankTransferInputs_of_cells {M ι Φ : Type*} [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] [Unique ι] (A : Φ → Set (ι → M))
    (cells : ∀ φ, UnaryCells ((Homeomorph.funUnique ι M) '' A φ)) :
    (∀ κ, unaryRank (A κ) = 0 ↔ A κ = ∅) ∧
    (∀ κ φ, IsOpen (A φ) → unaryRank (A κ) ≠ 0 →
      unaryRank (Subtype.val '' frontier ((Subtype.val : A κ → (ι → M)) ⁻¹' A φ)) <
        unaryRank (A κ)) ∧
    unaryRank (univ : Set (ι → M)) ≤ 1 + 1 :=
  ⟨fun κ ↦ unaryRank_zero_iff (A κ), fun κ φ _ hκ ↦
    unaryRank_relative_drop_of_cells (A κ) (A φ) (cells φ) hκ, unaryRank_le_two _⟩

/-- With exactly one coordinate, the geometric presentation yields all three rank transfer
hypotheses: the zero-rank criterion, strict relative-frontier drop on nonempty loci, and the
rank bound on the whole coordinate space. The family `A` will be instantiated by formula loci. -/
theorem rankTransferInputs {M ι Φ : Type*} [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] [Unique ι] (A : Φ → Set (ι → M))
    (om : ∀ φ, Presented ((Homeomorph.funUnique ι M) '' A φ)) :
    (∀ κ, unaryRank (A κ) = 0 ↔ A κ = ∅) ∧
    (∀ κ φ, IsOpen (A φ) → unaryRank (A κ) ≠ 0 →
      unaryRank (Subtype.val '' frontier ((Subtype.val : A κ → (ι → M)) ⁻¹' A φ)) <
        unaryRank (A κ)) ∧
    unaryRank (univ : Set (ι → M)) ≤ 1 + 1 :=
  rankTransferInputs_of_cells A (fun φ ↦ (om φ).unaryCells)

/-- A strict lower ray in a dense order without a minimum is not closed. Its endpoint
belongs to its frontier. -/
theorem strict_ray_not_closed {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] [DenselyOrdered M] [NoMinOrder M] (a : M) :
    ¬ IsClosed (Iio a) := by
  intro hc
  have he := (show IsClopen (Iio a) from ⟨hc, isOpen_Iio⟩).frontier_eq
  rw [frontier_Iio] at he
  exact Set.singleton_ne_empty a he

/-- A strict upper ray in a dense order without a maximum is not closed. -/
theorem strict_upper_ray_not_closed {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] [DenselyOrdered M] [NoMaxOrder M] (a : M) :
    ¬ IsClosed (Ioi a) := by
  intro hc
  have he := (show IsClopen (Ioi a) from ⟨hc, isOpen_Ioi⟩).frontier_eq
  rw [frontier_Ioi] at he
  exact Set.singleton_ne_empty a he

end HigherToposTheory.UnaryOMinimalTransfer
