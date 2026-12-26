module

import HigherToposTheory.Chapter5.WallRelativeConeTransport
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Single

/-!
The cylinder of the degree-zero complex ℤ has a nonzero degree-one term.
Transport along the cylinder projection kills this term in the actual relative
cone. The induced strict map is still a chain homotopy equivalence.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.Examples.WallRelativeConeTransport

noncomputable section

private abbrev Z := ModuleCat.of ℤ ℤ

private def K : ChainComplex (ModuleCat ℤ) ℕ :=
  (single (ModuleCat ℤ) (ComplexShape.down ℕ) 0).obj Z

private def e : HomotopyEquiv K.cylinder K :=
  cylinder.homotopyEquiv K (fun n => ⟨n + 1, rfl⟩)

private def f : K ⟶ K.cylinder := cylinder.ι₀ K

private theorem step : (ComplexShape.down ℕ).Rel 1 0 := rfl

private def cylinderGenerator : K.X 0 ⟶ (homotopyCofiber f).X 1 :=
  cylinder.inlX K 0 1 step ≫ homotopyCofiber.inrX f 1

private theorem cylinderGenerator_ne_zero : cylinderGenerator ≠ 0 := by
  intro h
  let φ : K ⟶ K ⊞ K := biprod.lift (𝟙 K) (-𝟙 K)
  have hId : 𝟙 (K.X 0) = 0 := by
    have h' := congrArg (fun a =>
      a ≫ homotopyCofiber.sndX f 1 ≫ homotopyCofiber.fstX φ 1 0 step) h
    simpa [cylinderGenerator, φ] using h'
  let s : K.X 0 ≅ Z := singleObjXSelf (ComplexShape.down ℕ) 0 Z
  have hZ : 𝟙 Z = 0 := by
    calc
      𝟙 Z = s.inv ≫ 𝟙 (K.X 0) ≫ s.hom := by rw [Category.id_comp, s.inv_hom_id]
      _ = 0 := by rw [hId, zero_comp, comp_zero]
  have hz := congrArg (fun a : Z ⟶ Z => a 1) hZ
  change (1 : ℤ) = 0 at hz
  exact one_ne_zero hz

/-- The strict forward map kills the nonzero cylinder summand in degree one. -/
example :
    ∃ E : HomotopyEquiv (homotopyCofiber f) (homotopyCofiber (f ≫ e.hom)),
      cylinderGenerator ≠ 0 ∧ cylinderGenerator ≫ E.hom.f 1 = 0 := by
  refine ⟨wallRelativeConeHomotopyEquiv f e, cylinderGenerator_ne_zero, ?_⟩
  rw [wallRelativeConeHomotopyEquiv_hom, cylinderGenerator, Category.assoc]
  have h := congrArg (fun m => m.f 1) (inr_wallRelativeConeMap f e.hom)
  simp only [comp_f, homotopyCofiber.inr_f] at h
  rw [h, ← Category.assoc]
  change (cylinder.inlX K 0 1 step ≫ (cylinder.π K).f 1) ≫ _ = 0
  rw [cylinder.inlX_π, zero_comp]

end

end HigherToposTheory.Examples.WallRelativeConeTransport
