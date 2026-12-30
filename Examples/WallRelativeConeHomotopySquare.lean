module

import HigherToposTheory.Chapter5.WallRelativeConeTransport
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Single

/-!
A nonzero homotopy of the zero map from ℤ in degree zero to ℤ in degree one
adds the suspended source generator to the target component of the cone map.
-/

open CategoryTheory HomologicalComplex homotopyCofiber

namespace HigherToposTheory.Examples.WallRelativeConeHomotopySquare

noncomputable section

private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev shape := ComplexShape.down ℕ
private abbrev K := (single (ModuleCat ℤ) shape 0).obj Z
private abbrev L := (single (ModuleCat ℤ) shape 1).obj Z
private abbrev f : K ⟶ L := 0
private abbrev s₀ := singleObjXSelf shape 0 Z
private abbrev s₁ := singleObjXSelf shape 1 Z

private theorem step : shape.Rel 1 0 := rfl

private def H : Homotopy (f ≫ 𝟙 L) (𝟙 K ≫ f) where
  hom i j := if h : i = 0 ∧ j = 1 then
    (K.XIsoOfEq h.1).hom ≫ s₀.hom ≫ s₁.inv ≫ (L.XIsoOfEq h.2).inv
    else 0
  zero i j hij := by
    apply dite_eq_right
    rintro ⟨hi, hj⟩
    subst i
    subst j
    exact hij step
  comm i := by simp [dNext, prevD, single_obj_d]

/-- The cone map is a quasi-isomorphism. After projecting to the original
target, the suspended source generator maps to the integral generator. -/
example : QuasiIso (wallRelativeConeMapOfHomotopy H) ∧
    s₀.inv ≫ inlX f 0 1 step ≫ (wallRelativeConeMapOfHomotopy H).f 1 ≫
      sndX f 1 ≫ s₁.hom = 𝟙 Z := by
  refine ⟨quasiIso_wallRelativeConeMapOfHomotopy H, ?_⟩
  rw [inlX_wallRelativeConeMapOfHomotopy_assoc, Preadditive.add_comp,
    Category.assoc, inlX_sndX_assoc, Category.assoc, inrX_sndX_assoc]
  simp only [Limits.zero_comp, Limits.comp_zero, zero_add]
  simp [H]

end

end HigherToposTheory.Examples.WallRelativeConeHomotopySquare
