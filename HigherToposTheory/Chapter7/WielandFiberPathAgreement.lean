module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandFiberEvaluation
public import HigherToposTheory.Chapter7.WielandLoopSides

/-!
# The common boundary of the two paths on a Wieland mapping fiber

For HTT Warning 7.2.2.31, keeping the contraction explicit lets us apply a
Steenrod square to both paths before adding them. Their common initial value
need not vanish.
-/

public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) {m : ℕ} (g : Y ⟶ EM m)

/-- Path evaluation followed by `g` agrees with the pulled-back contraction
at both ends and along the path over the chosen fiber point. -/
theorem fiber_paths_agree (hg : g.app _ y = zeroVertex (ZMod 2) m)
    (K : X ⊗ Δ[1] ⟶ EM m) (h₀ : ι₀ ≫ K = f ≫ g) (h₁ : ι₁ ≫ K = emZero m)
    (hx : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ K = emZero m) :
    (loopSides (fiberPoint f x y hf)).ι ≫ (fiberEval f y ≫ g) =
      (loopSides (fiberPoint f x y hf)).ι ≫
        (fiberProj f y (pathStart Y) (pathEnd Y) ▷ Δ[1] ≫ K) := by
  refine (loopSides_eq_iff _ _ _).2 ⟨?_, ?_, ?_⟩
  · rw [ι₀_fiberEval_assoc, ι₀_comp_assoc, h₀]
  · rw [ι₁_fiberEval_assoc, const_comp, hg, ι₁_comp_assoc, h₁, comp_emZero, emZero]
  · rw [fiberPoint_fiberEval_assoc, const_comp, hg, lift_whiskerRight_assoc,
      const_comp, fiberProj_fiberPoint, hx, emZero]

/-- On included loops the correction vanishes strictly, using only stationarity
of the specified contraction over `x`. -/
theorem fiber_corrected_restriction (K : X ⊗ Δ[1] ⟶ EM m)
    (hx : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ K = emZero m) :
    loopInclusion f x y hf ▷ Δ[1] ≫
      emAdd (fiberEval f y ≫ g) (fiberProj f y (pathStart Y) (pathEnd Y) ▷ Δ[1] ≫ K) =
        loopEval y ≫ g := by
  have e : (SSet.const x : loopFiber y ⟶ X) ▷ Δ[1] =
      snd _ _ ≫ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) := by
    ext <;> simp
  rw [comp_emAdd, loopInclusion_fiberEval_assoc, ← Category.assoc,
    ← comp_whiskerRight, loopInclusion_proj, e, Category.assoc, hx, comp_emZero, emAdd_emZero]

end HigherToposTheory.WielandTower
