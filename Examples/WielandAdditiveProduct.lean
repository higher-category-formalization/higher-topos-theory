module

import HigherToposTheory.Chapter7.WielandAdditiveProduct

/-!
# Zero labels in a shifted product

Grades zero and one both land in degree zero. Additivity of the lower
classes forces the zero label to vanish even in these two grades.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.AdditiveAttachment

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

private abbrev upper (i : Σ _ : ℕ, ZMod 2) := i.1
private abbrev lower (i : Σ _ : ℕ, ZMod 2) := i.1 - 1

example :
    let z := zeroVertex (ZMod 2) 0
    let f := 𝟙 (EM 0)
    let v := fiberPoint f z z rfl
    let F := fiberOf f z (pathStart _) (pathEnd _)
    let g : EM 0 ⟶ gem upper := SSet.const (gemPoint upper)
    ∃ q : F ⟶ gem lower, ∃ hq : q.app _ v = gemPoint lower,
      (∀ i, RelativeAction f z z rfl (upper i) (g ≫ gemProjection upper i)
        (q ≫ gemProjection lower i)) ∧
      ∀ k, pointRep v (q ≫ gemProjection lower ⟨k, 0⟩)
        (congrFun hq ⟨k, 0⟩) = 0 := by
  intro z f v F g
  have ha : GradeAdditive (I := fun _ => ZMod 2) id z g rfl := by
    intro k _ i j
    change pointRep z (emZero k) rfl = pointRep z (emZero k) rfl + pointRep z (emZero k) rfl
    rw [pointRep_zero, add_zero]
  obtain ⟨q, hq, hadd, action⟩ := exists_product f z z rfl (I := fun _ => ZMod 2) id g rfl
    (.refl _ _) ha
  refine ⟨q, hq, action, fun k => ?_⟩
  let a := fun i : ZMod 2 => pointRep v (q ≫ gemProjection lower ⟨k, i⟩) (congrFun hq ⟨k, i⟩)
  have h : a (0 + 0) = a 0 + a 0 := hadd k 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

end HigherToposTheory.WielandTower.AdditiveAttachment
