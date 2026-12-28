module

public import HigherToposTheory.Chapter7.WielandModelBase

public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp

/-- In positive total degree, at least one factor of each tensor summand
has positive degree. -/
theorem tensor_supported {A B : Target} {f : A ⟶ A} {g : B ⟶ B}
    (hf : Supported f) (hg : Supported g) : Supported (f ⊗ₘ g) := by
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext (K₁ := A) (K₂ := B)
    (F := curriedTensor _) (c := ComplexShape.down ℕ)
  intro i j hij
  change i + j = n + 1 at hij
  erw [HomologicalComplex.ι_mapBifunctorMap]
  cases i with
  | zero =>
    rw [zero_add] at hij
    subst j
    simp [hg n]
  | succ i => simp [hf i]

end HigherToposTheory.WielandTower.FourOp
