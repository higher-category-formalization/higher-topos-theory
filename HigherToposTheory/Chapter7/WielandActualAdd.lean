module

public import HigherToposTheory.Chapter7.WielandActualData

/-!
# Linear corrected classes on the mapping fiber

At and above the shift, choose additive corrections for the given upper
representatives in each grade. Below the shift the target grade is trivial.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ActualRange

open WielandUnstableSquares WielandUnstableSquares.TensorResolution AdditiveAttachment

/-- Correct the visible representatives of a shifted morphism by a graded
linear family on the whole mapping fiber. -/
theorem exists_corrects {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) (t : ℕ) (M : UnstableModule)
    (p : ∀ k, M.grade k → (Y ⟶ EM (k - (t + 1) + 1)))
    (L : M.Hom (shiftedModule (pointedSquares y) t (pointedSquares_adem y)))
    (h : Inputs f x y t M p L) : ∃ V, Corrects f x y hf t M p V := by
  obtain ⟨hp, hr⟩ := h
  unfold Corrects
  let v := fiberPoint f x y hf
  let B := shiftedModule (pointedSquares v) (t + 1) (pointedSquares_adem v)
  refine Classical.axiomOfChoice (r := fun k (V : M.grade k →ₗ[ZMod 2] B.grade k) =>
    ∀ a, ∀ e : t + 1 ≤ k, ∃ c, ∃ hc : Corrected f x y hf (p k a) c,
      pointRep v c hc.1 = V a e) ?_
  intro k
  by_cases e : t + 1 ≤ k
  · have ha : ∀ a b, pointRep y (p k (a + b)) (hp k _) =
        pointRep y (p k a) (hp k _) + pointRep y (p k b) (hp k _) := by
      intro a b
      rw [(hr k (a + b) e).2, (hr k a e).2, (hr k b e).2, map_add]
      have transport {i j : ℕ} (eq : i = j) (u w : PointH y i) :
          cast (congrArg (PointH y) eq) (u + w) =
            cast (congrArg (PointH y) eq) u + cast (congrArg (PointH y) eq) w := by
        subst j
        rfl
      exact transport (by omega) _ _
    obtain ⟨c, hc, _, hadd⟩ :=
      exists_additive f x y hf (p k) (hp k) (fun a => (hr k a e).1) ha
    let U : M.grade k →+ B.grade k :=
      AddMonoidHom.mk' (fun a _ => pointRep v (c a) (hc a).1)
        (fun a b => funext fun _ => hadd a b)
    exact ⟨U.toZModLinearMap 2, fun a _ => ⟨c a, hc a, rfl⟩⟩
  · exact ⟨0, fun _ hk => (e hk).elim⟩

end HigherToposTheory.WielandTower.ActualRange
