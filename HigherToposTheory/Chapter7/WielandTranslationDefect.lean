module

public import HigherToposTheory.Chapter7.WielandStrictTranslation
public import HigherToposTheory.Chapter7.WielandDifferenceBoundary

/-!
# The defect of two successive translations

Over the field with two elements, the sum of the three edges records
the failure of the strict translation identity.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

variable {n j : ℕ}

/-- Cocycle addition as a map from the product. -/
def cycleSum (n : ℕ) : EM n ⊗ EM n ⟶ EM n :=
  emAdd (fst _ _) (snd _ _)

/-- Evaluate on the two successive edges and the composite edge. -/
def translationDefect (v : C n ⊗ EM n ⟶ C j) : (C n ⊗ EM n) ⊗ EM n ⟶ C j :=
  coSum (coSum (fst _ _ ≫ v) (lift (fst _ _ ≫ shiftCo n) (snd _ _) ≫ v))
    (lift (fst _ _ ≫ fst _ _) (emAdd (fst _ _ ≫ snd _ _) (snd _ _)) ≫ v)

/-- The degree-two cocycle identity for three successive translations. -/
def CoherentTranslation (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j) : Prop :=
  ∀ (x : (C n) _⦋j⦌) (c d e : (EM n) _⦋j⦌),
    (ncEquiv _ j w).val ((x,c),d) + (ncEquiv _ j w).val ((x,(cycleSum n).app _ (c,d)),e) =
      (ncEquiv _ j w).val (((shiftCo n).app _ (x,c),d),e) +
        (ncEquiv _ j w).val ((x,c),(cycleSum n).app _ (d,e))

end HigherToposTheory.WielandTower
