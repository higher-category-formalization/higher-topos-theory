module

public import HigherToposTheory.Chapter7.WielandCoherentTranslationZero
public import HigherToposTheory.Chapter7.WielandDefectCoherence
public import HigherToposTheory.Chapter7.WielandDefectClosed

/-!
# The obstruction to coherence for a primitive of the translation defect

The four faces correspond to composing two adjacent translations or dropping
one of the outer translations.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

variable {n j : ℕ}

/-- The alternating sum of the four faces, in characteristic two. -/
def translationObstruction (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j) :
    ((C n ⊗ EM n) ⊗ EM n) ⊗ EM n ⟶ C j :=
  let a : ((C n ⊗ EM n) ⊗ EM n) ⊗ EM n ⟶ C n ⊗ EM n := fst _ _ ≫ fst _ _
  let b : ((C n ⊗ EM n) ⊗ EM n) ⊗ EM n ⟶ EM n := fst _ _ ≫ snd _ _
  let e : ((C n ⊗ EM n) ⊗ EM n) ⊗ EM n ⟶ EM n := snd _ _
  coSum (coSum (fst _ _ ≫ w)
    (lift (lift (a ≫ fst _ _) (emAdd (a ≫ snd _ _) b)) e ≫ w))
    (coSum (lift (lift (a ≫ shiftCo n) b) e ≫ w)
      (lift a (emAdd b e) ≫ w))

/-- The two restrictions where one translation is trivial both vanish. -/
def ReducedTranslation (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j) : Prop :=
  lift (𝟙 (C n ⊗ EM n)) (emZero n) ≫ w = coZero j ∧
    lift (lift (fst (C n) (EM n)) (emZero n)) (snd _ _) ≫ w = coZero j

end HigherToposTheory.WielandTower
