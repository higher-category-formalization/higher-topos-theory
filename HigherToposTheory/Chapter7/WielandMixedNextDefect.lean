module

public import HigherToposTheory.Chapter7.WielandMixedNextAxes
public import HigherToposTheory.Chapter7.WielandMixedNextExact

/-!
# A primitive for the translation defect in the second gap
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation "D" => coboundaryToCocycles (ZMod 2)

/-- A closed translation defect is exact when the second primitive vanishes
at the trivial translation and the cochain degree is at least two. -/
theorem exists_defect_primitive {n : ℕ} (hn : 1 < n)
    (v : C n ⊗ EM n ⟶ C (n + 1))
    (hv : lift (𝟙 (C n)) (emZero n) ≫ v = coZero (n + 1))
    (hc : translationDefect v ≫ D (n + 1) = emZero (n + 2)) :
    ∃ w : (C n ⊗ EM n) ⊗ EM n ⟶ C n,
      w ≫ D n ≫ (cocycles (ZMod 2) (n + 1)).ι = translationDefect v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n from hn)
  obtain ⟨hl, hr⟩ := defect_product_axes v hv
  have hC := subsingleton_cochains_obj (A := ZMod 2) (Nat.lt_succ_self (k + 1))
  have hE := subsingleton_cocycles_obj (A := ZMod 2) (Nat.lt_succ_self (k + 1))
  have hx : Subsingleton ((C (k + 2) ⊗ EM (k + 2)) _⦋k + 1⦌) :=
    ⟨fun _ _ ↦ Prod.ext (hC.elim _ _) (hE.elim _ _)⟩
  let z := zeroVertex (ZMod 2) (k + 2)
  exact MixedNext.exact_of_axes (k := k) (X := C (k + 2) ⊗ EM (k + 2)) (Y := EM (k + 2))
    hx hE (z.val, z) z (translationDefect v) hc hl hr

end HigherToposTheory.WielandTower
