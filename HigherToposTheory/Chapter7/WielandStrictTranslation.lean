module

public import HigherToposTheory.Chapter7.WielandTranslationInvariant
public import HigherToposTheory.Chapter7.WielandNormalizedCochain

/-!
# The strict identity for translations of the universal cochain

The identity asserts additivity along two consecutive translations.
A section compatible with degeneracies will allow us to integrate it
while preserving normalization.
-/

@[expose] public section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

variable {n j : ℕ}

/-- Translate a normalized cochain by a cocycle. -/
def shiftCo (n : ℕ) : C n ⊗ EM n ⟶ C n :=
  coSum (fst _ _) (snd _ _ ≫ (cocycles (ZMod 2) n).ι)

/-- The strict translation identity evaluated on simplices of the cochain degree. -/
def StrictTranslation (v : C n ⊗ EM n ⟶ C j) : Prop :=
  ∀ (x : (C n) _⦋j⦌) (c d : (EM n) _⦋j⦌),
    (ncEquiv _ j v).val (x, (emAdd (fst _ _) (snd _ _) : EM n ⊗ EM n ⟶ EM n).app _ (c,d)) =
      (ncEquiv _ j v).val (x,c) + (ncEquiv _ j v).val ((shiftCo n).app _ (x,c),d)

/-- A levelwise section commuting with degeneracy operators. -/
structure DegeneracySection {X Y : SSet.{0}} (p : X ⟶ Y) where
  lift (i : SimplexCategoryᵒᵖ) : Y.obj i → X.obj i
  right (i : SimplexCategoryᵒᵖ) (y : Y.obj i) : p.app i (lift i y) = y
  compat {a b : SimplexCategory} (θ : a ⟶ b) [Epi θ] (y : Y.obj (op b)) :
    lift (op a) (Y.map θ.op y) = X.map θ.op (lift (op b) y)

end HigherToposTheory.WielandTower
