module

import HigherToposTheory.Chapter3.BisimplicialJoyalDiagonal
import LeanFormalizations.Quasicategories.CoherentCylinder

/-! The product projection from the coherent interval cylinder of the walking-arrow
cotensors is a categorical equivalence on the diagonal and retains the moving arrow. -/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.BisimplicialDiagonal LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let A := (Δ[1] : SSet.{0})
    let F := cotensorDiagram.obj A
    let I := (Functor.const SimplexCategoryᵒᵖ).obj SSet.coherentIso.{0}
    let f := fst F I
    let e : (diagonal.obj F) _⦋1⦌ :=
      SSet.yonedaEquiv (X := (ihom A).obj A) (curry (snd A A))
    categoricalEquivalences (diagonal.map f) ∧
      ∃ x : (diagonal.obj (F ⊗ I)) _⦋1⦌, (diagonal.map f).app (op ⦋1⦌) x = e := by
  intro A F I f e
  refine ⟨categoricalEquivalences_diagonal_of_objectwise f (fun n ↦ ?_), ?_⟩
  · change categoricalEquivalences (fst (F.obj n) SSet.coherentIso)
    exact categoricalEquivalence_of_rlp_monomorphisms (coherentIso.rlp_cylinder_fst _)
  · let u : SSet.coherentIso.{0} _⦋1⦌ :=
      SSet.yonedaEquiv (SSet.const SSet.coherentIso.x₀)
    exact ⟨(e, u), rfl⟩
