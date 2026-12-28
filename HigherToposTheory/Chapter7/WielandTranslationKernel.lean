module

public import HigherToposTheory.Chapter7.WielandRelativeKernel
public import HigherToposTheory.Chapter7.WielandSecondPrimitive

/-!
# Translation differences in the higher kernel test

The two axes of the universal product give simultaneous boundary conditions
on a second primitive. Supply both when testing decomposability.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
local notation "V" => (fun n => PointH (z n))
local notation "C" => cochains (ZMod 2)

/-- The higher kernel test may use the second primitive on the universal product. -/
theorem unary_generation_of_translation_primitives
    (ht : ∀ n, 0 < n → ∀ j, n+1 < j+1 → ∀ (f : EM (n+1) ⟶ EM (j+1+1))
      (hf : f.app _ (z (n+1)) = z (j+1+1)) (u : C n ⟶ C (j+1)),
      UniversalPrimitive f u → (cocycles (ZMod 2) n).ι ≫ u = coZero (j+1) →
      ∀ v : C n ⊗ EM n ⟶ C j,
        lift (coZero n) (𝟙 (EM n)) ≫ v = coZero j →
        lift (𝟙 (C n)) (emZero n) ≫ v = coZero j →
        v ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j+1)).ι =
          coDifference u (fst _ _) (snd _ _) →
        UnaryDecomposable (n+1) (j+1+1) (pointRep (z (n+1)) f hf))
    (hr : ∀ n, 1 < n → ∀ k, n+n < k → ∀ a : V n k,
      UnaryPrimitive a → UnaryDecomposable n k a → a ≠ 0 →
        ∃ (j : ℕ) (b : V n j) (e : j+j = k),
          cast (congrArg (PointH (z n)) e) (pointSqLinear (z n) j j b) = a)
    (hi : ∀ n, 1 < n → ∀ j, n < j →
      Function.Injective (pointSqLinear (X := EM n ⊗ EM n) (z n, z n) j j))
    (m : ℕ) (hm : 0 < m) (k : ℕ) : ∀ a, UnaryGenerated m k a := by
  refine unary_generation_of_relative_primitives ?_ hr hi m hm k
  intro n hn l hl
  cases l with
  | zero => exact False.elim ((Nat.not_lt_zero _) hl)
  | succ j =>
    rintro f hf ⟨u, hu, hb⟩
    have hp := universal_of_relative (f := f) u hu hb
    obtain ⟨v, hv₀, hv₁, hv⟩ := hp.universal_second_primitive hu
    exact ht n hn j hl f hf u hp hu v hv₀ hv₁ hv

end HigherToposTheory.WielandTower
