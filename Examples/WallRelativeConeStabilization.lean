module

import HigherToposTheory.Chapter5.WallRelativeConeStabilization
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! The integral disk has a nonzero differential. Stabilize the identity of this disk
in degree one and follow its degree-two source generator through the stabilized cone. -/

open CategoryTheory CategoryTheory.Limits HomologicalComplex homotopyCofiber

namespace HigherToposTheory.Examples.WallRelativeConeStabilization

noncomputable section

private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev K := (single (ModuleCat ℤ) (ComplexShape.down ℕ) 0).obj Z
private abbrev disk := homotopyCofiber (𝟙 K)
private abbrev f : disk ⟶ disk := 𝟙 disk

private theorem step₁ : (ComplexShape.down ℕ).Rel 1 0 := rfl
private theorem step₂ : (ComplexShape.down ℕ).Rel 2 1 := rfl
private theorem bottom : ¬ (ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) :=
  by decide

private def generator : K.X 0 ⟶ (homotopyCofiber f).X 2 :=
  inlX (𝟙 K) 0 1 step₁ ≫ inlX f 1 2 step₂

/-- The source block of the stabilized differential takes the disk generator to its
negative in the old cone. Over ℤ this distinguishes the sign. -/
example :
    let ι := wallStabilizedConeInclusion f 1 Z
    let e := wallStabilizedConeIso f 1 Z
    let p := e.hom ≫ biprod.fst
    let f' : disk ⊞ (single (ModuleCat ℤ) (ComplexShape.down ℕ) 1).obj Z ⟶ disk :=
      biprod.fst ≫ f
    generator ≫ ι.f 2 ≫ (homotopyCofiber f').d 2 1 ≫ p.f 1 ≫
      fstX f 1 0 step₁ ≫ sndX (𝟙 K) 0 =
      -𝟙 (K.X 0) := by
  dsimp only
  have h (i : ℕ) :
      (wallStabilizedConeInclusion f 1 Z).f i ≫
        ((wallStabilizedConeIso f 1 Z).hom ≫ biprod.fst).f i = 𝟙 _ := by
    have eq := congrArg (fun g => g.f i)
      (wallStabilizedConeInclusion_iso_hom_assoc f 1 Z biprod.fst)
    simpa only [biprod.inl_fst, comp_f, id_f] using eq
  rw [Hom.comm_assoc, reassoc_of% h 1]
  change generator ≫ d f 2 1 ≫ fstX f 1 0 step₁ ≫ sndX (𝟙 K) 0 = _
  rw [generator, Category.assoc, d_fstX_assoc f 2 1 0 step₂ step₁]
  simp only [Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg, inlX_fstX_assoc]
  change -(inlX (𝟙 K) 0 1 step₁ ≫ d (𝟙 K) 1 0 ≫ sndX (𝟙 K) 0) = _
  rw [inlX_d'_assoc (𝟙 K) 1 0 step₁ bottom, id_f, Category.id_comp]
  exact congrArg (fun a => -a) (inrX_sndX (𝟙 K) 0)

end

end HigherToposTheory.Examples.WallRelativeConeStabilization
