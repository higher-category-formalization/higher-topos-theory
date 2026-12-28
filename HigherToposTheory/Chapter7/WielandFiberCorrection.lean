module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandFiberEvaluation
public import HigherToposTheory.Chapter7.WielandLoopSides
public import HigherToposTheory.Chapter7.WielandPointCylinder

/-!
# Correcting path evaluation on the Wieland mapping fiber

In the tower argument for HTT Warning 7.2.2.31, a pointed nullhomotopy of
the composite lets us close the path in each fiber into a loop in the
mod-two cocycle space. Over the basepoint the correction vanishes.
-/

public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Add the pulled-back nullhomotopy to path evaluation followed by `g`.
Their common initial value cancels in characteristic two. The resulting
pointed loop restricts strictly to evaluation followed by `g`. -/
theorem exists_fiber_loop {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) {m : ℕ} (g : Y ⟶ EM m) (hg : g.app _ y = zeroVertex (ZMod 2) m)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (emZero m)) :
    ∃ H : fiberOf f y (pathStart Y) (pathEnd Y) ⊗ Δ[1] ⟶ EM m,
      IsLoopAt (fiberPoint f x y hf) (zeroVertex (ZMod 2) m) H ∧
      loopInclusion f x y hf ▷ Δ[1] ≫ H = loopEval y ≫ g := by
  obtain ⟨K, h₀, h₁, hx⟩ := (relCylinder_ofSimplex_iff x _ _).mp h
  change _ = SSet.const (g.app _ (f.app _ x)) at hx
  rw [hf, hg] at hx
  refine ⟨emAdd (fiberEval f y ≫ g) (fiberProj f y (pathStart Y) (pathEnd Y) ▷ Δ[1] ≫ K),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [comp_emAdd, ι₀_fiberEval_assoc, ι₀_comp_assoc, h₀,
      emAdd_self]
    rfl
  · rw [comp_emAdd, ι₁_fiberEval_assoc, const_comp, hg, ι₁_comp_assoc, h₁,
      comp_emZero, emAdd_emZero]
  · rw [comp_emAdd, fiberPoint_fiberEval_assoc, const_comp, hg,
      lift_whiskerRight_assoc, const_comp, fiberProj_fiberPoint, hx, emAdd_self]
    rfl
  · have e : (SSet.const x : loopFiber y ⟶ X) ▷ Δ[1] =
        snd _ _ ≫ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) := by
      ext <;> simp
    rw [comp_emAdd, loopInclusion_fiberEval_assoc, ← Category.assoc,
      ← comp_whiskerRight, loopInclusion_proj, e, Category.assoc, hx, comp_const]
    exact emAdd_emZero _

end HigherToposTheory.WielandTower
