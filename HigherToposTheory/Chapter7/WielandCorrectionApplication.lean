module
public import HigherToposTheory.Chapter7.WielandCorrectionBase
import HigherToposTheory.Chapter7.WielandCorrectionLinear
import HigherToposTheory.Chapter7.WielandCorrectionPull
import HigherToposTheory.Chapter7.WielandCorrectionRelative

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.AdditiveAttachment

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

local notation "v" => fiberPoint f x y hf
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)

/-- Choose corrected desuspensions simultaneously so their pointed classes are
additive on the whole mapping fiber and retain the prescribed relative action. -/
theorem exists_additive {m : ℕ} {I : Type} [AddCommGroup I] (g : I → (Y ⟶ EM (m+1)))
    (hg : ∀ i, (g i).app _ y = zeroVertex (ZMod 2) (m+1))
    (hn : ∀ i, RelCylinder (.ofSimplex x) (f ≫ g i) (emZero _))
    (ha : ∀ i j, pointRep y (g (i+j)) (hg _) = pointRep y (g i) (hg _) + pointRep y (g j) (hg _)) :
    ∃ c : I → (F ⟶ EM m), ∃ hc : ∀ i, Corrected f x y hf (g i) (c i),
      (∀ i, RelativeAction f x y hf (m+1) (g i) (c i)) ∧
      ∀ i j, pointRep v (c (i+j)) (hc _).1 =
        pointRep v (c i) (hc _).1 + pointRep v (c j) (hc _).1 := by
  choose c hc _ using fun i => exists_corrected f x y hf (g i) (hg i) (hn i)
  let T := fun i => pointRep v (c i) (hc i).1
  have hT : ∀ i j, T (i+j) - (T i + T j) ∈ LinearMap.range (basePull f x y hf m) := by
    intro i j
    obtain ⟨b, hb, e, _⟩ :=
      attachment_defect (hc (i+j)) (hc i) (hc j) (hg _) (hg _) (hg _) (ha i j)
    exact ⟨pointRep x b hb, (basePull_rep f x y hf b hb).trans e.symm⟩
  obtain ⟨u, hu⟩ := adjust_sum (basePull f x y hf m) T hT
  choose d hd he using fun i => Corrected.translate f x y hf (hc i) (u i)
  refine ⟨d, hd, fun i => Corrected.relative f x y hf (hd i) (hg i), ?_⟩
  intro i j
  rw [he, he, he]
  exact hu i j

end HigherToposTheory.WielandTower.AdditiveAttachment
