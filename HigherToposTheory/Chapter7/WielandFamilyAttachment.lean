module

public import HigherToposTheory.Chapter7.WielandGEMCylinder
public import HigherToposTheory.Chapter7.WielandRelativeAttachment

/-!
# Comparing a mapping-fiber attachment on a pointed family of loops

For the tower in Warning 7.2.2.31, the family can be the loop unit on an
entire shifted product. The degree equality allows the target to retain
the indexing used by the next stage.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

/-- Coordinate descents identify the restriction of a pointed attachment
with the prescribed lower map by a homotopy fixed at the basepoint. -/
theorem exists_family_attachment {ι : Type} (d E : ι → ℕ)
    (hE : E = fun i => d i - 1) (g : Y ⟶ gem d)
    (hg : g.app _ y = gemPoint d)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint d)))
    {Z : SSet.{0}} (z : Z _⦋0⦌) (u : Z ⟶ loopFiber y)
    (hu : u.app _ z = loopPoint y) (r : Z ⟶ gem E) (hr : r.app _ z = gemPoint E)
    (hd : ∀ i, RelativeDescent (.ofSimplex z) (d i)
      (u ▷ Δ[1] ≫ loopEval y ≫ g ≫ gemProjection d i)
      ((r ≫ gemProjection E i) ≫ eqToHom (congrArg EM (congrFun hE i)))) :
    ∃ q : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ gem E,
      q.app _ (fiberPoint f x y hf) = gemPoint E ∧
      RelCylinder (.ofSimplex z) ((u ≫ loopInclusion f x y hf) ≫ q) r := by
  subst E
  obtain ⟨q, hq, action⟩ := exists_relative_attachment f x y hf d g hg h
  refine ⟨q, hq, (relCylinder_gem_iff _ _ _ _).2 fun i => ?_⟩
  rw [Category.assoc]
  refine action i _ u ?_ (r ≫ gemProjection _ i) ?_ ?_
  · rw [Subcomplex.ofSimplex_ι, const_comp, hu]
  · rw [Subcomplex.ofSimplex_ι, ← Category.assoc, const_comp, hr, const_comp]
    rfl
  · simpa using hd i

end HigherToposTheory.WielandTower
