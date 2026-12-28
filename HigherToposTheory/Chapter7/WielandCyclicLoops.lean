module

public import HigherToposTheory.Chapter7.WielandCyclicLoopCoordinate
public import HigherToposTheory.Chapter7.WielandLoopBridge
public import HigherToposTheory.Chapter7.WielandLoopProduct
public import HigherToposTheory.Chapter7.WielandLoopEvaluate
public import HigherToposTheory.Chapter7.WielandLoopRepresent
public import HigherToposTheory.Chapter7.WielandPositiveTuple

/-!
# Representing pointed loop classes by shifted cyclic coefficients

For the surjectivity premise in the free resolution tower, each degree is
lowered by one. Degrees zero and one both receive a forced zero coefficient.
This comparison does not identify any attaching map with a differential.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

variable {ι : Type} (d : ι → ℕ)

/-- Realize all shifted coefficients as one pointed loop in the product. -/
def cyclicLoopMap (a : PositiveTuple (fun i => d i - 1)) : PMap b2 (loopPoint (gemPoint d)) :=
  let H := gemLift d (fun i => cyclicLoopCoordinate (d i) (a i))
  let h : IsLoopAt b2 (gemPoint d) H :=
    isLoopAt_gemLift d b2 _ (fun i => cyclicLoopCoordinate_loop (d i) (a i))
  RelativeMorphism.ofSimplex₀ (loopOfCylinder _ H h.1 h.2.1) _ _
    (loopOfCylinder_point _ H h.1 h.2.1 b2 h.2.2)

theorem cyclicLoopMap_eval (a : PositiveTuple (fun i => d i - 1)) :
    (cyclicLoopMap d a).map ▷ Δ[1] ≫ loopEval (gemPoint d) =
      gemLift d (fun i => cyclicLoopCoordinate (d i) (a i)) :=
  let h := isLoopAt_gemLift d b2 _ (fun i => cyclicLoopCoordinate_loop (d i) (a i))
  loopOfCylinder_eval _ _ h.1 h.2.1

/-- The loop classes used in the resolution criterion. -/
def cyclicLoopClass (a : PositiveTuple (fun i => d i - 1)) : PClass b2 (loopPoint (gemPoint d)) :=
  (cyclicLoopMap d a).homotopyClass

theorem cyclicLoopClass_zero :
    cyclicLoopClass d (fun _ => ⟨0, fun _ => rfl⟩) = RelativeMorphism.const.homotopyClass := by
  apply homotopyClass_eq_of_loopSides
  rw [cyclicLoopMap_eval]
  simp only [cyclicLoopCoordinate_zero, gemLift_emZero]
  change RelCylinder _ _ ((SSet.const (loopPoint (gemPoint d))) ▷ Δ[1] ≫ _)
  rw [const_loopEval]
  exact RelCylinder.refl _ _

/-- Every pointed class is represented by a single family, even for infinitely many factors. -/
theorem cyclicLoopClass_surjective : Function.Surjective (cyclicLoopClass d) := by
  intro z
  obtain ⟨f, rfl⟩ := z.eq_homotopyClass
  have h := (isLoopAt_gem_iff d b2 _).mp (isLoopAt_loopEval b2 (gemPoint d) f)
  choose a ha using fun i => exists_cyclicLoopCoordinate _ (h i)
  refine ⟨a, Eq.symm ?_⟩
  apply homotopyClass_eq_of_loopSides
  rw [cyclicLoopMap_eval]
  exact (relCylinder_gem_iff d _ _ _).2 ha

end HigherToposTheory.WielandTower
