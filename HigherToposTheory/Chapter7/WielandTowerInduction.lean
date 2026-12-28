module

public import HigherToposTheory.Chapter7.WielandLocallyFinite
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Finiteness along a tower of simplicial sets

The tower criterion used for HTT Warning 7.2.2.31 requires finite sets of
simplices at each stage. The bound may depend on both the dimension and the
stage. A degree shift in the family of generators may also vary with the stage.
-/

public section

open CategoryTheory Opposite

namespace HigherToposTheory.WielandTower

/-- Even when degrees truncate at zero, only finitely many generators
can enter any one degree under a fixed downward shift. -/
theorem LocallyFinite.shift {ι : Type} {d : ι → ℕ} (hd : LocallyFinite d) (s : ℕ) :
    LocallyFinite (fun i => d i - s) := by
  intro n
  have := hd.bounded (n + s)
  let f : {i // d i - s = n} → {i // d i ≤ n + s} :=
    fun i => ⟨i.val, by have := i.property; omega⟩
  exact Finite.of_injective f fun _ _ h => Subtype.ext (congrArg (fun z : {i // d i ≤ n + s} => z.val) h)

/-- Degreewise finiteness of the stages follows from a finite initial
stage and a presentation of each successor by a finite construction.
The transition maps need no surjectivity hypothesis. -/
theorem finite_stages (F : ℕᵒᵖ ⥤ SSet.{0})
    (zero : ∀ k, Finite ((F.obj (op 0)).obj k))
    (step : ∀ n : ℕ, (∀ k, Finite ((F.obj (op n)).obj k)) →
      ∀ k, Finite ((F.obj (op (n + 1))).obj k)) :
    ∀ j k, Finite ((F.obj j).obj k) := by
  intro j
  induction j using Opposite.rec with
  | op n => exact Nat.rec zero step n

end HigherToposTheory.WielandTower
