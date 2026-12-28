module

public import HigherToposTheory.Chapter7.WielandDifferenceCylinder
import HigherToposTheory.Chapter7.WielandEMPositive

/-!
# A second primitive for translation by a cocycle

In the tower argument for HTT Warning 7.2.2.31, the relative cylinder for the
difference gives a primitive one degree lower. For the universal pair this
single primitive vanishes on both coordinate axes.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {n m : ℕ} {f : EM (n + 1) ⟶ EM (m + 1 + 1)}
  {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) (m + 1)}

/-- The translation difference has a primitive relative to the union of the
subcomplexes on which the cochain and the translating cocycle vanish. -/
theorem UniversalPrimitive.second_primitive {X : SSet.{0}} (hu : UniversalPrimitive f u)
    (hr : (cocycles (ZMod 2) n).ι ≫ u = coZero (m + 1))
    (x : X ⟶ cochains (ZMod 2) n) (c : X ⟶ EM n) (A B : X.Subcomplex)
    (hx : A.ι ≫ x = coZero n) (hc : B.ι ≫ c = emZero n) :
    ∃ v : X ⟶ cochains (ZMod 2) m, (A ⊔ B).ι ≫ v = coZero m ∧
      v ≫ coboundaryToCocycles (ZMod 2) m ≫ (cocycles (ZMod 2) (m + 1)).ι =
        coDifference u x c := by
  obtain ⟨g, hg, h⟩ := hu.difference_cylinder hr x c A B hx hc
  obtain ⟨v, hv, hd⟩ := (relCylinder_emZero_succ_iff _ g).mp h
  exact ⟨v, hv, by rw [← Category.assoc, hd, hg]⟩

/-- The universal translation difference admits a primitive zero on both axes. -/
theorem UniversalPrimitive.universal_second_primitive (hu : UniversalPrimitive f u)
    (hr : (cocycles (ZMod 2) n).ι ≫ u = coZero (m + 1)) :
    ∃ v : cochains (ZMod 2) n ⊗ EM n ⟶ cochains (ZMod 2) m,
      lift (coZero n) (𝟙 (EM n)) ≫ v = coZero m ∧
      lift (𝟙 (cochains (ZMod 2) n)) (emZero n) ≫ v = coZero m ∧
      v ≫ coboundaryToCocycles (ZMod 2) m ≫ (cocycles (ZMod 2) (m + 1)).ι =
        coDifference u (fst _ _) (snd _ _) := by
  let i := lift (coZero n) (𝟙 (EM n))
  let j := lift (𝟙 (cochains (ZMod 2) n)) (emZero n)
  obtain ⟨v, hv, hd⟩ := hu.second_primitive hr (fst _ _) (snd _ _)
    (Subcomplex.range i) (Subcomplex.range j)
    (by rw [← cancel_epi (Subcomplex.toRange i), Subcomplex.toRange_ι_assoc]; rfl)
    (by rw [← cancel_epi (Subcomplex.toRange j), Subcomplex.toRange_ι_assoc]; rfl)
  refine ⟨v, ?_, ?_, hd⟩
  · exact congrArg (Subcomplex.lift i (le_sup_left (b := Subcomplex.range j)) ≫ ·) hv
  · exact congrArg (Subcomplex.lift j (le_sup_right (a := Subcomplex.range i)) ≫ ·) hv

end HigherToposTheory.WielandTower
