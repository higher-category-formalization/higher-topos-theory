module

public import HigherToposTheory.Chapter7.WielandSquareShift
public import HigherToposTheory.Chapter7.WielandRelCylinder
import HigherToposTheory.Chapter7.WielandCylinderAdd
import HigherToposTheory.Chapter7.WielandRelativeAdd
import HigherToposTheory.Chapter7.WielandRelativeComposition

/-!
# Squaring paths with a common boundary

In the mapping fiber for HTT Warning 7.2.2.31, the two paths agree on the
boundary. Their sum therefore vanishes there even when neither path does.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- Shifted squares preserve the sum up to a homotopy fixed wherever the inputs agree. -/
theorem shiftedSq_add_of_eq {X : SSet.{0}} (A : X.Subcomplex) (i n : ℕ)
    (a b : X ⟶ EM (n + 1)) (h : A.ι ≫ a = A.ι ≫ b) :
    RelCylinder A (emAdd a b ≫ shiftedSq i n)
      (emAdd (a ≫ shiftedSq i n) (b ≫ shiftedSq i n)) := by
  have hs := steenrodSq_add_relCylinder A i (n + 1) a (emAdd a b)
    (.inr (by rw [comp_emAdd, h, emAdd_self]))
  rw [emAdd_left_cancel] at hs
  have ht := (RelCylinder.refl A (a ≫ steenrodSq i (n + 1))).emAdd hs
  rw [emAdd_left_cancel] at ht
  -- Transport the comparison to the degree used for loop coboundaries.
  have cast_add {k m : ℕ} (e : k = m) (f g : X ⟶ EM k) :
      emAdd f g ≫ eqToHom (congrArg EM e) =
        emAdd (f ≫ eqToHom (congrArg EM e)) (g ≫ eqToHom (congrArg EM e)) := by
    subst m
    simp
  have hc := ht.symm_kan.postcomp (eqToHom (congrArg EM (Nat.add_right_comm n 1 i)))
  rw [cast_add (Nat.add_right_comm n 1 i)] at hc
  simpa only [shiftedSq, Category.assoc] using hc

end HigherToposTheory.WielandTower
