module

public import HigherToposTheory.Chapter7.WielandGEMCylinder
public import HigherToposTheory.Chapter7.WielandRelativeAttachment

/-!
# Comparing a prescribed attachment on a family of loops

In the tower of Warning 7.2.2.31 the attachment may already have been
chosen to preserve addition. Its coordinate actions suffice to compare
its restriction with the prescribed lower representative.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower.AdditiveAttachment

open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

/-- Coordinatewise relative descent identifies the restriction of the given
map `q` with `r` by a homotopy fixed at the basepoint. -/
theorem compare_family {ι : Type} (d E : ι → ℕ)
    (hE : E = fun i => d i - 1) (g : Y ⟶ gem d)
    (q : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ gem E)
    (action : ∀ i, RelativeAction f x y hf (d i) (g ≫ gemProjection d i)
      ((q ≫ gemProjection E i) ≫ eqToHom (congrArg EM (congrFun hE i))))
    {Z : SSet.{0}} (z : Z _⦋0⦌) (u : Z ⟶ loopFiber y)
    (hu : u.app _ z = loopPoint y) (r : Z ⟶ gem E) (hr : r.app _ z = gemPoint E)
    (hd : ∀ i, RelativeDescent (.ofSimplex z) (d i)
      (u ▷ Δ[1] ≫ loopEval y ≫ g ≫ gemProjection d i)
      ((r ≫ gemProjection E i) ≫ eqToHom (congrArg EM (congrFun hE i)))) :
    RelCylinder (.ofSimplex z) ((u ≫ loopInclusion f x y hf) ≫ q) r := by
  subst E
  refine (relCylinder_gem_iff _ _ _ _).2 fun i => ?_
  rw [Category.assoc]
  simp only [eqToHom_refl, Category.comp_id] at action hd
  refine action i _ u ?_ (r ≫ gemProjection _ i) ?_ ?_
  · rw [Subcomplex.ofSimplex_ι, const_comp, hu]
  · rw [Subcomplex.ofSimplex_ι, ← Category.assoc, const_comp, hr, const_comp]
    rfl
  · exact hd i

end HigherToposTheory.WielandTower.AdditiveAttachment
