module

public import HigherToposTheory.Chapter7.WielandLiftAssemble
public import HigherToposTheory.Chapter7.WielandLiftLevel
public import HigherToposTheory.Chapter7.WielandLiftSequence
public import HigherToposTheory.Chapter7.WielandLiftZero

/-!
# Extending the prescribed shuffles to a chain map

The shuffle at the identity accounts for the entire set of representatives
in degree zero. At the first step the vertex hypothesis supplies the
necessary primitives. Every further step uses only positive cycles.
-/

public section
open CategoryTheory
namespace HigherToposTheory.WielandTower.ShuffleLift
open Exchange ShuffleBasis

/-- Extend compatible values on all translated shuffles at once. -/
theorem extension {A : Target} (P : Data A) :
    ∃ F : C ⟶ A, (∀ g, N (L g) ≫ F = F ≫ P.ρ g) ∧
      ∀ n p, image n p ≫ F.f n = P.D n p := by
  let _ := other_empty
  obtain ⟨u, _⟩ := level P 0 (fun j => isEmptyElim j)
  obtain ⟨v, _, hv⟩ := sequence u (fillable_zero u)
  exact assemble v hv

end HigherToposTheory.WielandTower.ShuffleLift
