module

public import HigherToposTheory.Chapter7.WielandCorrectionBase
public import HigherToposTheory.Chapter7.WielandPointNatural

/-!
# Translating corrected coordinates by base classes

Every class pulled back along the fiber projection can be added to a corrected
coordinate while keeping the same upper map.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.AdditiveAttachment

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

local notation "P" => fiberProj f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)

/-- Pullback of pointed classes along the projection from the mapping fiber. -/
@[expose] noncomputable def basePull (m : ℕ) : PointH x m →ₗ[ZMod 2] PointH v m :=
  pointPullLinear (RelativeMorphism.ofSimplex₀ P v x (fiberProj_fiberPoint f x y hf)) m

variable {m : ℕ}

theorem basePull_rep (b : X ⟶ EM m) (hb : b.app _ x = zeroVertex (ZMod 2) m) :
    basePull f x y hf m (pointRep x b hb) =
      pointRep v (P ≫ b) ((congrArg (b.app _) (fiberProj_fiberPoint f x y hf)).trans hb) :=
  rfl

/-- Realize an arbitrary base class by changing the contraction of the same upper map. -/
theorem Corrected.translate {g : Y ⟶ EM (m+1)} {c : F ⟶ EM m}
    (a : Corrected f x y hf g c) (u : PointH x m) :
    ∃ c', ∃ a' : Corrected f x y hf g c',
      pointRep v c' a'.1 = pointRep v c a.1 + basePull f x y hf m u := by
  refine Quot.inductionOn u fun b => ?_
  have hb : b.map.app _ x = zeroVertex (ZMod 2) m := (pointedMapEquiv _ _ b).property
  refine ⟨_, a.change b.map hb, ?_⟩
  rw [pointRep_add v c a.1 _ ((congrArg (b.map.app _) (fiberProj_fiberPoint f x y hf)).trans hb)]
  exact congrArg (pointRep v c a.1 + ·) (basePull_rep f x y hf b.map hb).symm

end HigherToposTheory.WielandTower.AdditiveAttachment
