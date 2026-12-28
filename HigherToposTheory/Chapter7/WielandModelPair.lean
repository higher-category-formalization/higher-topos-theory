module

public import HigherToposTheory.Chapter7.WielandModelBase

/-!
# Tensor products of chain homotopies

The four-output contraction uses this construction first within each pair
and then between the two pairs.
-/

@[expose] public section
open CategoryTheory MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp

/-- Change the left factor first, passing through `f' ⊗ₘ g`. -/
noncomputable def pairHomotopy {A B : Target} {f f' : A ⟶ A} {g g' : B ⟶ B}
    (h : _root_.Homotopy f f') (k : _root_.Homotopy g g') :
    _root_.Homotopy (f ⊗ₘ g) (f' ⊗ₘ g') :=
  let F := curriedTensor (ModuleCat.{0} (ZMod 2))
  (HomologicalComplex.mapBifunctorMapHomotopy₁ h g F (.down ℕ)).trans
    (HomologicalComplex.mapBifunctorMapHomotopy₂ f' k F (.down ℕ))

end HigherToposTheory.WielandTower.FourOp
