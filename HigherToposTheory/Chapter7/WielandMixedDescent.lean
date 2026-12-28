module

public import HigherToposTheory.Chapter7.WielandOnePrimitiveTest
public import HigherToposTheory.Chapter7.WielandEdgeWord
public import HigherToposTheory.Chapter7.WielandEMEvaluation
import HigherToposTheory.Chapter7.WielandCycleLinear
import HigherToposTheory.Chapter7.WielandBoundaryEvaluation
import HigherToposTheory.Chapter7.WielandBoundaryPair
import HigherToposTheory.Chapter7.WielandNormalizedEvaluate
import Mathlib.Data.Fintype.BigOperators

/-!
# Mixed simplices and descent along the normalized boundary

For HTT Warning 7.2.2.31, each placement of the first colour gives two
complementary edge words. Pairing their faces, with degenerate fixed faces,
makes the sum of cocycle evaluations independent of the representative.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "P" => (EM 1 ⊗ EM 1)
local notation "z" => zeroVertex (ZMod 2) 1

/-- Placements of the first colour and a face to remove. -/
abbrev MixedIndex (m p : ℕ) :=
  {s : Finset (Fin (m+1)) // s.card = p} × Fin (m+2)

/-- The two coordinates read complementary indicators along the spine. -/
def mixedSimplex {k : ℕ} (s : Finset (Fin k)) : P _⦋k⦌ :=
  (edgeWord (fun i => if i ∈ s then 1 else 0),
    edgeWord (fun i => if i ∈ s then 0 else 1))

/-- A term of the normalized boundary. -/
def mixedFace {m p : ℕ} (i : MixedIndex m p) : P _⦋m⦌ :=
  (P).map (SimplexCategory.δ i.2).op (mixedSimplex i.1.val)

/-- A pairing can leave a face fixed only when a noninjective endomorphism
fixes that face. -/
structure MixedPairing (m p : ℕ) where
  flip : MixedIndex m p → MixedIndex m p
  involutive : Function.Involutive flip
  same : ∀ i, mixedFace (flip i) = mixedFace i
  degenerate : ∀ i, flip i = i → ∃ θ : ⦋m⦌ ⟶ ⦋m⦌,
    ¬ Function.Injective θ.toOrderHom ∧ (P).map θ.op (mixedFace i) = mixedFace i

variable {m p : ℕ}

/-- Paired faces cancel in characteristic two. Normalization removes fixed faces. -/
theorem MixedPairing.boundary (T : MixedPairing m p) (c : P ⟶ cochains (ZMod 2) m) :
    ∑ s : {s : Finset (Fin (m+1)) // s.card = p},
      emEval (c ≫ coboundaryToCocycles (ZMod 2) m) (mixedSimplex s.val) = 0 := by
  let v := fun i : MixedIndex m p => (c.app _ (mixedFace i)).1 (𝟙 _)
  have h : ∑ i, v i = 0 := by
    apply boundary_pair v T.flip T.involutive
    · intro i
      simp only [v, T.same]
    · intro i hi
      obtain ⟨θ, hn, he⟩ := T.degenerate i hi
      exact normalized_evaluate c _ θ hn he
  simp only [boundary_evaluation]
  rw [Fintype.sum_prod_type] at h
  exact h

/-- The mixed test requires no further descent assumption once its faces pair. -/
theorem MixedPairing.test (T : MixedPairing m p) : Nonempty (MixedTest (m+1) p) := by
  let x : P _⦋0⦌ := (z, z)
  obtain ⟨L, hL⟩ := exists_cycle_linear x
    (fun s : {s : Finset (Fin (m+1)) // s.card = p} => mixedSimplex s.val) T.boundary
  exact ⟨⟨fun s => (mixedSimplex s.val).1, fun s => (mixedSimplex s.val).2,
    fun _ i => edgeWord_edge _ i, fun _ i => edgeWord_edge _ i, L, hL⟩⟩

/-- Only odd mixed coefficients require a boundary pairing. -/
theorem one_primitive_of_pairings
    (h : ∀ p, 0 < p → p < m+1 → ((m+1).choose p : ZMod 2) = 1 →
      Nonempty (MixedPairing m p)) (a : PointH z (m+1)) (ha : UnaryPrimitive a) :
    UnarySquareSpan 1 (m+1) a :=
  one_primitive_test _ (Nat.succ_pos _) (fun p hp hk ho => (h p hp hk ho).some.test) a ha

end HigherToposTheory.WielandTower
