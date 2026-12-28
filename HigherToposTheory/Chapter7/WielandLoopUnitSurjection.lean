module

public import HigherToposTheory.Chapter7.WielandLoopUnitDesuspension
public import HigherToposTheory.Chapter7.WielandLoopUnitShift

/-!
# Surjectivity of the loop unit on pointed classes

For the projection kernel in HTT Warning 7.2.2.31, the source may be disconnected.
Desuspend each coordinate before assembling the product so that degree-one loops
can retain a distinct degree-zero value on each component.
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

variable {X : SSet.{0}} {ι : Type}

/-- Every pointed loop class in the product lifts to the degree-lowered product. -/
theorem push_loopUnit_surjective (x : X _⦋0⦌) (d : ι → ℕ) :
    Function.Surjective (pushClass (x := x) (loopUnit d) (loopUnit_point d)) := by
  intro a
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  have h := (isLoopAt_gem_iff d x _).mp (isLoopAt_loopEval x (gemPoint d) f)
  choose c hc H using fun i => exists_loopUnitCoordinate x (d i) _ (h i)
  let g := gemLift (fun i => d i - 1) c
  have hg : g.app _ x = gemPoint (fun i => d i - 1) := funext hc
  refine ⟨(RelativeMorphism.ofSimplex₀ g x _ hg).homotopyClass, ?_⟩
  rw [pushClass_mk]
  symm
  apply homotopyClass_eq_of_loopSides
  apply (relCylinder_gem_iff d _ _ _).mpr
  intro i
  change RelCylinder _ _ (((g ≫ loopUnit d) ▷ Δ[1] ≫ loopEval _) ≫ gemProjection d i)
  dsimp only [g]
  rw [Category.assoc ((gemLift _ c ≫ loopUnit d) ▷ Δ[1]), comp_whiskerRight_assoc,
    loopUnit_eval, ← comp_whiskerRight_assoc, gemLift_projection]
  exact H i

/-- Surjectivity also holds when the shifted degrees are given by an equality. -/
theorem push_shiftLoopUnit_surjective (x : X _⦋0⦌) (d E : ι → ℕ)
    (he : E = fun i => d i - 1) :
    Function.Surjective (pushClass (x := x) (shiftLoopUnit d E he)
      (shiftLoopUnit_point d E he)) := by
  subst E
  exact push_loopUnit_surjective x d

end HigherToposTheory.WielandTower
