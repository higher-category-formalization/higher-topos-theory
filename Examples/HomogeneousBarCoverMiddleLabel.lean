module

import HigherToposTheory.Chapter1.HomogeneousBarCover
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.GroupTheory.Perm.Basic

open CategoryTheory Opposite HigherToposTheory.HomogeneousBar
open scoped Simplicial

namespace HigherToposTheory.Examples.HomogeneousBarCoverMiddleLabel

private abbrev G := Equiv.Perm (Fin 3)
private def a : G := Equiv.swap 0 1
private def b : G := Equiv.swap 1 2
private def labels (i : Fin 3) : G := if i = 0 then a else if i = 1 then b else a * b
private def face : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ (1 : Fin 3)
private def y : Fin 2 → G := labels ∘ face.toOrderHom

/-- The labels really are noncommuting, and the moving face skips the middle vertex. -/
theorem noncommutingLabels : a * b ≠ b * a := by
  have bad : (a * b) (0 : Fin 3) ≠ (b * a) 0 := by decide
  exact fun h ↦ bad (congrArg (fun p : G ↦ p 0) h)

theorem restrictedLabels : y 0 = a ∧ y 1 = a * b := ⟨rfl, rfl⟩

/-- Use the actual pullback square for the inner face of a two-simplex in the
nerve of a nonabelian group. The vertex missing in the restriction is determined
uniquely by the given base simplex, and its label is the second transposition. -/
theorem actualPullbackMiddleLabel :
    ∃! z : Fin 3 → G,
      (((coordinates G).map face.op z = y) ∧
        ((projection G).app (op ⦋2⦌) z = simplex labels)) ∧ z 1 = b := by
  have hpb := projection_isPullback (G := G) face.op
  have hc : (projection G).app (op ⦋1⦌) y =
      (nerve (SingleObj G)).map face.op (simplex labels) :=
    ConcreteCategory.congr_hom ((projection G).naturality face.op) labels
  obtain ⟨z, hz⟩ := Limits.Types.exists_of_isPullback hpb y (simplex labels) hc
  have he : z = labels := Limits.Types.ext_of_isPullback hpb hz.1 hz.2
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · rw [he]
    rfl
  · intro z' h'
    exact Limits.Types.ext_of_isPullback hpb (h'.1.1.trans hz.1.symm)
      (h'.1.2.trans hz.2.symm)

end HigherToposTheory.Examples.HomogeneousBarCoverMiddleLabel
