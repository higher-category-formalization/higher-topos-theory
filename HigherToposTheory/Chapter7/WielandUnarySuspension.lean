module

public import HigherToposTheory.Chapter7.WielandUnarySuspends
import HigherToposTheory.Chapter7.WielandOneGenerated
public import HigherToposTheory.Chapter7.WielandSuspendExistence
public import HigherToposTheory.Chapter7.WielandSuspendUnique
public import HigherToposTheory.Chapter7.WielandSuspendAdd
import HigherToposTheory.Chapter7.WielandSuspendSquare
import HigherToposTheory.Chapter7.WielandSuspendLift

/-!
# Cohomology suspension on pointed unary operations

For HTT Warning 7.2.2.31 the universal loop induces a linear suspension
which respects squares. Square words lift, so only the image of suspension
and the classes in its kernel need to be controlled separately.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "V" => (fun n => PointH (zeroVertex (ZMod 2) n))

/-- Suspension of a pointed operation along the universal coboundary loop. -/
def unarySuspension (n k : ℕ) : V (n+1) (k+1) →ₗ[ZMod 2] V n k :=
  (AddMonoidHom.mk' (fun a => (unary_suspends_exists (n := n) (k := k) a).choose)
    (fun a b => (unary_suspends_exists (a + b)).choose_spec.unique
      ((unary_suspends_exists a).choose_spec.add
        (unary_suspends_exists b).choose_spec))).toZModLinearMap 2

variable {n k : ℕ}

/-- The linear map has the specified relative cylinder as its graph. -/
theorem unarySuspension_eq_iff (a : V (n+1) (k+1)) (b : V n k) :
    unarySuspension n k a = b ↔ UnarySuspends a b := by
  have h : UnarySuspends a (unarySuspension n k a) := (unary_suspends_exists a).choose_spec
  exact ⟨fun e => e ▸ h, h.unique⟩

/-- The fundamental class suspends to the fundamental class. -/
theorem unarySuspension_fundamental (n : ℕ) :
    unarySuspension n n (pointRep (zeroVertex (ZMod 2) (n+1)) (𝟙 (EM (n+1))) rfl) =
      pointRep (zeroVertex (ZMod 2) n) (𝟙 (EM n)) rfl :=
  (unarySuspension_eq_iff _ _).mpr (unary_suspends_fundamental n)

/-- Stability, with the target degree written as a successor. -/
theorem unarySuspension_square (a : V (n+1) (k+1)) (i : ℕ) :
    unarySuspension n (k+i)
      (cast (congrArg (V (n+1)) (Nat.add_right_comm k 1 i))
        (pointSqLinear _ i (k+1) a)) =
      pointSqLinear _ i k (unarySuspension n k a) :=
  (unarySuspension_eq_iff _ _).mpr (((unarySuspension_eq_iff a _).mp rfl).square i)

/-- If the image consists of sums of square words, generation in the upper
degree reduces exactly to generation of the kernel. -/
theorem unary_generated_iff_kernel
    (hi : ∀ a, UnarySquareSpan n k (unarySuspension n k a)) :
    (∀ a, UnaryGenerated (n+1) (k+1) a) ↔
      ∀ a, unarySuspension n k a = 0 → UnaryGenerated (n+1) (k+1) a := by
  refine ⟨fun h a _ => h a, ?_⟩
  intro hk a
  obtain ⟨u, hu, he⟩ := (hi a).lift
  have hz : unarySuspension n k (a - u) = 0 := by
    rw [map_sub, (unarySuspension_eq_iff _ _).mpr he, sub_self]
  simpa only [sub_add_cancel] using (hk _ hz).add hu.generated

/-- The generation input to the single-coordinate tower, using the degree-one
calculation at the base and suspension in larger generator degrees. -/
theorem unary_generation_of_suspension
    (hi : ∀ n, 0 < n → ∀ k, n < k → ∀ a, UnarySquareSpan n k (unarySuspension n k a))
    (hk : ∀ n, 0 < n → ∀ k, n < k → ∀ a, unarySuspension n k a = 0 →
      UnaryGenerated (n+1) (k+1) a)
    (m : ℕ) (hm : 0 < m) : ∀ j, m < j → ∀ a, UnaryGenerated m j a := by
  obtain _ | n := m
  · omega
  by_cases hn : 0 < n
  · rintro (_ | k) hj
    · omega
    exact (unary_generated_iff_kernel (hi n hn k (by omega))).mpr (hk n hn k (by omega))
  · obtain rfl : n = 0 := by omega
    exact fun j hj => unary_generated_one j (by omega)

end HigherToposTheory.WielandTower
