module

public import HigherToposTheory.Chapter7.WielandFiberEquations
public import HigherToposTheory.Chapter7.WielandPathCylinder
public import HigherToposTheory.Chapter7.WielandTowerRelative

/-!
# Pointed lifts through the Wieland mapping path fiber

For the tower argument in HTT Warning 7.2.2.31, a nullhomotopy of the composite
relative to the source vertex supplies the path coordinate of a pointed lift.
This works on representatives before passing to homotopy classes.
-/

public section

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed SSet

namespace HigherToposTheory.WielandTower

/-- A pointed map lifts strictly through the mapping path fiber precisely when
its composite admits a simplicial nullhomotopy fixed at the basepoint. -/
theorem rel_iff_exists_fiberLift {X Y Z : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌)
    (y : Y _⦋0⦌) (hf : f.app _ x = y) (g : Z ⟶ X) (z : Z _⦋0⦌) (hg : g.app _ z = x) :
    Rel (.ofSimplex z) (g ≫ f) (SSet.const y) ↔
      ∃ b : Z ⟶ fiberOf f y (pathStart Y) (pathEnd Y),
        b.app _ z = fiberPoint f x y hf ∧ b ≫ fiberProj f y (pathStart Y) (pathEnd Y) = g := by
  constructor
  · rintro ⟨H, h₀, h₁, hrel⟩
    let p : Z ⟶ paths Y := curry ((β_ _ _).hom ≫ H)
    have hp : (Subcomplex.ofSimplex z).ι ≫ p = SSet.const (constantPath y) := by
      rw [← curry_uncPath ((Subcomplex.ofSimplex z).ι ≫ p), uncPath_comp,
        show uncPath p = H from uncPath_curry H, hrel, comp_const, comp_const, curry_const]
    refine ⟨fiberLift f y _ _ g p ((curry_pathStart H).trans h₀)
      ((curry_pathEnd H).trans h₁), ?_, rfl⟩
    apply fiber_vertex_ext f y _ _
    · rw [fiberProj_fiberPoint]
      exact hg
    · rw [fiberPath_fiberPoint]
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app hp _)
        ⟨z, Subcomplex.mem_ofSimplex_obj z⟩
      change p.app _ z = (paths Y).map (⦋0⦌.const ⦋0⦌ 0).op (constantPath y) at e
      change p.app _ z = constantPath y
      simpa using e
  · rintro ⟨b, hb, rfl⟩
    refine ⟨uncPath (b ≫ fiberPath f y (pathStart Y) (pathEnd Y)), ?_, ?_, ?_⟩
    · rw [ι₀_uncPath, Category.assoc, fiberPath_start, Category.assoc]
    · rw [ι₁_uncPath, Category.assoc, fiberPath_end, comp_const]
    · rw [← uncPath_comp, Subcomplex.ofSimplex_ι, ← Category.assoc, const_comp,
        hb, const_comp, fiberPath_fiberPoint, uncPath_const, comp_const, comp_const]

end HigherToposTheory.WielandTower
