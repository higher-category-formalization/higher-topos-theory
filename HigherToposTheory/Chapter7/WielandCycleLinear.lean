module

public import HigherToposTheory.Chapter7.WielandCycleInvariant
public import HigherToposTheory.Chapter7.WielandPointRepresentative
import HigherToposTheory.Chapter7.WielandCupDiagonal
import HigherToposTheory.Chapter7.WielandCylinderAdd

/-!
# Evaluating pointed classes on a mod-two cycle

For HTT Warning 7.2.2.31, a finite family of simplices annihilating coboundaries
gives a linear functional on pointed classes in positive degree.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Evaluation on a cycle descends to a linear map with the prescribed value
on every pointed representative. -/
theorem exists_cycle_linear {X : SSet.{0}} {m : ℕ} {ι : Type} [Fintype ι]
    (x : X _⦋0⦌) (σ : ι → X _⦋m + 1⦌)
    (hσ : ∀ c : X ⟶ cochains (ZMod 2) m,
      ∑ i, emEval (c ≫ coboundaryToCocycles (ZMod 2) m) (σ i) = 0) :
    ∃ L : PointH x (m + 1) →ₗ[ZMod 2] ZMod 2,
      ∀ (f : X ⟶ EM (m + 1)) (hf : f.app _ x = zeroVertex (ZMod 2) (m + 1)),
        L (pointRep x f hf) = ∑ i, emEval f (σ i) := by
  let read (a : PointH x (m + 1)) := ∑ i, emEval a.out.map (σ i)
  have eval (f : X ⟶ EM (m + 1)) (hf : f.app _ x = zeroVertex (ZMod 2) (m + 1)) :
      read (pointRep x f hf) = ∑ i, emEval f (σ i) := by
    let a := pointRep x f hf
    exact cycle_invariant x σ hσ a.out.map f
      (pointRep_rel_of_eq x _ _ (pointedMapEquiv _ _ a.out).property hf a.out_eq)
  have rep (a : PointH x (m + 1)) :
      ∃ (f : X ⟶ EM (m + 1)) (hf : f.app _ x = zeroVertex (ZMod 2) (m + 1)),
        pointRep x f hf = a :=
    ⟨a.out.map, (pointedMapEquiv _ _ a.out).property, a.out_eq⟩
  have add (a b : PointH x (m + 1)) : read (a + b) = read a + read b := by
    obtain ⟨f, hf, rfl⟩ := rep a
    obtain ⟨g, hg, rfl⟩ := rep b
    rw [← pointRep_add x f hf g hg (emAdd_point hf hg), eval, eval, eval]
    simp only [emEval_emAdd, Finset.sum_add_distrib]
  exact ⟨(AddMonoidHom.mk' read add).toZModLinearMap 2, eval⟩

end HigherToposTheory.WielandTower
