module

public import HigherToposTheory.Chapter7.WielandPrimitiveGeneration
import HigherToposTheory.Chapter7.WielandFirstRoot

/-!
# Unary generation beyond the first product degree

For HTT Warning 7.2.2.31, every decomposable at twice the generator
degree already has a primitive root. Hence the square-root and product
injectivity tests are needed only in strictly higher degrees.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
local notation "V" => (fun n => PointH (z n))

/-- At the first product degree use the fundamental class or zero.
Only higher products require additional root and injectivity inputs. -/
theorem unary_generation_of_strict_roots
    (hd : ∀ n, 0 < n → ∀ k, n < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a)
    (hr : ∀ n, 1 < n → ∀ k, n+n < k → ∀ a : V n k,
      UnaryPrimitive a → UnaryDecomposable n k a → a ≠ 0 →
        ∃ (j : ℕ) (b : V n j) (e : j+j = k),
          cast (congrArg (PointH (z n)) e) (pointSqLinear (z n) j j b) = a)
    (hi : ∀ n, 1 < n → ∀ j, n < j →
      Function.Injective (pointSqLinear (X := EM n ⊗ EM n) (z n, z n) j j))
    (m : ℕ) (hm : 0 < m) (k : ℕ) : ∀ a, UnaryGenerated m k a := by
  refine unary_generation_of_higher_primitives ?_ hd m hm k
  intro p hp q _ u hu
  refine primitive_roots hd ?_ p (by omega) q u hu
  intro n hn t ht a ha dec ne
  rcases ht.eq_or_lt with rfl | h
  · obtain ⟨b, hb, e⟩ := first_root (by omega) a dec
    exact ⟨n, b, rfl, hb, e⟩
  obtain ⟨j, b, rfl, e⟩ := hr n hn t h a ha dec ne
  change pointSqLinear (z n) j j b = a at e
  subst a
  exact ⟨j, b, rfl, primitive_of_top_square (hi n hn j (by omega)) b ha, rfl⟩

end HigherToposTheory.WielandTower
