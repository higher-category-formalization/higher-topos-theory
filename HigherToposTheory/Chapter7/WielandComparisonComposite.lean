module

public import HigherToposTheory.Chapter7.WielandPointNatural
public import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Pointed comparison through a tower projection

For a comparison map `j` into a fiber with projection `π`, the kernel
equality of Miller (1.6) says that restriction along `j` detects zero on
the image of pullback along `π`. We extract this condition before shifting.
-/

@[expose] public noncomputable section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X V Z : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {z : Z _⦋0⦌}
  (π : PMap v x) (j : PMap z v)

/-- Pullback of pointed classes reverses composition. -/
theorem pointPullLinear_comp (n : ℕ) :
    pointPullLinear (j.comp π (by simp)) n =
      (pointPullLinear j n).comp (pointPullLinear π n) := by
  apply LinearMap.ext
  intro a
  exact Quot.inductionOn a fun _ ↦ rfl

/-- Surjectivity and kernel equality for the composite give both comparison
conditions on ordinary pointed classes. -/
theorem comparison_of_comp
    (hsur : ∀ n, Function.Surjective (pointPullLinear (j.comp π (by simp)) n))
    (hker : ∀ n, LinearMap.ker (pointPullLinear (j.comp π (by simp)) n) =
      LinearMap.ker (pointPullLinear π n)) :
    (∀ n, Function.Surjective ((pointPullLinear j n).comp (pointPullLinear π n))) ∧
    (∀ n a, pointPullLinear j n (pointPullLinear π n a) = 0 → pointPullLinear π n a = 0) := by
  constructor
  · intro n
    rw [← pointPullLinear_comp]
    exact hsur n
  · intro n a ha
    rw [← LinearMap.mem_ker, ← hker n, pointPullLinear_comp, LinearMap.mem_ker]
    exact ha

/-- The comparison into the fiber retains surjectivity for the next stage. -/
theorem pointPullLinear_surjective_of_comp
    (hsur : ∀ n, Function.Surjective (pointPullLinear (j.comp π (by simp)) n)) :
    ∀ n, Function.Surjective (pointPullLinear j n) := by
  intro n b
  obtain ⟨a, ha⟩ := hsur n b
  rw [pointPullLinear_comp] at ha
  exact ⟨pointPullLinear π n a, ha⟩

end HigherToposTheory.WielandTower
