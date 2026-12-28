module

public import HigherToposTheory.Chapter7.WielandUnaryGeneration
public import HigherToposTheory.Chapter7.WielandPrimitiveInduction
public import HigherToposTheory.Chapter7.WielandPrimitiveReflection
public import HigherToposTheory.Chapter7.WielandPrimitiveRoots
import HigherToposTheory.Chapter7.WielandDecomposableInduction
import HigherToposTheory.Chapter7.WielandUnaryBelow

/-!
# Primitive decomposables and unary generation

For the unary part of HTT Warning 7.2.2.31, the reverse kernel inclusion
makes the primitive calculation equivalent to its restriction to products
and their sums. A sufficient root test only needs injectivity on the
two-coordinate space in degrees where a nonzero root can occur.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
local notation "V" => (fun n => PointH (z n))

/-- Assuming the reverse kernel inclusion, the only remaining primitive
test is on decomposables at or above the first product degree. -/
theorem primitive_iff_decomposable_test
    (hd : ∀ n, 0 < n → ∀ k, n < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a) :
    (∀ m, 0 < m → ∀ j, ∀ a : V m j, UnaryPrimitive a → UnarySquareSpan m j a) ↔
      ∀ m, 1 < m → ∀ j, m+m ≤ j → ∀ a : V m j,
        UnaryPrimitive a → UnaryDecomposable m j a → UnarySquareSpan m j a := by
  constructor
  · exact fun h m hm j _ a ha _ => h m (by omega) j a ha
  intro h
  refine primitive_induction ?_
  intro n hn k hk a ha hz
  have dec := hd n hn k hk a hz
  by_cases he : (n+1)+(n+1) ≤ k+1
  · exact h _ (by omega) _ he a ha dec
  have e := decomposable_below_double (fun _ hj => unary_below hj) (by omega) dec
  rw [e]
  exact .zero _

/-- Roots need not be supplied with a proof of primitivity if top squares
detect equality on the universal pair of inputs. -/
theorem unary_generation_of_roots
    (hd : ∀ n, 0 < n → ∀ k, n < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a)
    (hr : ∀ n, 1 < n → ∀ k, n+n ≤ k → ∀ a : V n k,
      UnaryPrimitive a → UnaryDecomposable n k a → a ≠ 0 →
        ∃ (j : ℕ) (b : V n j) (e : j+j = k),
          cast (congrArg (PointH (z n)) e) (pointSqLinear (z n) j j b) = a)
    (hi : ∀ n, 1 < n → ∀ j, n ≤ j →
      Function.Injective (pointSqLinear (X := EM n ⊗ EM n) (z n, z n) j j))
    (m : ℕ) (hm : 0 < m) (k : ℕ) : ∀ a, UnaryGenerated m k a := by
  refine unary_generation_of_higher_primitives ?_ hd m hm k
  intro p hp q _ u hu
  refine primitive_roots hd ?_ p (by omega) q u hu
  intro n hn t ht a ha dec ne
  obtain ⟨j, b, rfl, e⟩ := hr n hn t ht a ha dec ne
  change pointSqLinear (z n) j j b = a at e
  subst a
  exact ⟨j, b, rfl, primitive_of_top_square (hi n hn j (by omega)) b ha, rfl⟩

end HigherToposTheory.WielandTower
