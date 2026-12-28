module

public import HigherToposTheory.Chapter7.WielandTowerKan
public import Mathlib.Data.Quot

/-!
# Relative homotopy classes at Kan stages

In the tower argument for HTT Warning 7.2.2.31, stage induction gives equality
of classes. At a Kan stage the equivalence closure in Mathlib's quotient
reduces to a single relative homotopy, as needed for compactness.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

universe u

variable {X Y Z : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex}
  {φ : (A : SSet) ⟶ (B : SSet)}

/-- Equal relative classes into a Kan complex admit a single relative cylinder. -/
theorem homotopy_of_class_eq [Y.KanComplex] (f g : RelativeMorphism A B φ)
    (h : f.homotopyClass = g.homotopyClass) : Nonempty (f.Homotopy g) := by
  have he : Equivalence (fun a b : RelativeMorphism A B φ => Nonempty (a.Homotopy b)) := {
    refl a := ⟨.refl a⟩
    symm {a b} hab := (rel_iff b a).mp (rel_symmetric A ((rel_iff a b).mpr hab))
    trans {a b c} hab hbc := (rel_iff a c).mp
      (rel_transitive A ((rel_iff a b).mpr hab) ((rel_iff b c).mpr hbc)) }
  exact he.eqvGen_iff.mp (Quot.eq.mp h)

variable {C : Z.Subcomplex} {ψ : (B : SSet) ⟶ (C : SSet)} {χ : (A : SSet) ⟶ (C : SSet)}

/-- Postcomposition on classes agrees with any chosen representative of the projection. -/
theorem homotopyClass_naturality (f : RelativeMorphism A B φ)
    (p : RelativeMorphism B C ψ) (fac : φ ≫ ψ = χ) (k : RelativeMorphism A C χ)
    (hk : k.map = f.map ≫ p.map) :
    f.homotopyClass.postcomp p fac = k.homotopyClass := by
  rw [RelativeMorphism.postcomp_homotopyClass, show f.comp p fac = k from
    RelativeMorphism.ext hk.symm]

/-- Equality after projecting classes yields the stage condition for compactness.
Only the projected target needs to be Kan. -/
theorem rel_of_postcomp_class_eq [Z.KanComplex] (q : Y ⟶ Z) (f g : RelativeMorphism A B φ)
    (hq : B.ι ≫ q = ψ ≫ C.ι) (fac : φ ≫ ψ = χ)
    (h : f.homotopyClass.postcomp ⟨q, hq⟩ fac = g.homotopyClass.postcomp ⟨q, hq⟩ fac) :
    Rel A (f.map ≫ q) (g.map ≫ q) := by
  rw [RelativeMorphism.postcomp_homotopyClass, RelativeMorphism.postcomp_homotopyClass] at h
  exact (rel_iff _ _).mpr (homotopy_of_class_eq _ _ h)

end HigherToposTheory.WielandTower
