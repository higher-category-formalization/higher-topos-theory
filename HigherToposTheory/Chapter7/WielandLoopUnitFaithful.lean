module

public import HigherToposTheory.Chapter7.WielandLoopUnitDouble
import HigherToposTheory.Chapter7.WielandDoubleFaithful
import HigherToposTheory.Chapter7.WielandDoubleLoopConverse
import HigherToposTheory.Chapter7.WielandFiberFibration
import HigherToposTheory.Chapter7.WielandGEMKan
import HigherToposTheory.Chapter7.WielandLoopBridgeConverse
import HigherToposTheory.Chapter7.WielandLoopNaturality
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Faithfulness of the looped product comparison

For HTT Warning 7.2.2.31, evaluating a homotopy twice fixes the full
boundary needed to recover the coefficients of a loop in the shifted product.
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

/-- Looping the unit preserves distinctions between pointed cyclic classes. -/
theorem pushLoop_loopUnit_injective {ι : Type} (d : ι → ℕ) :
    Function.Injective (pushClass (x := b2) (loopMap (loopUnit d) _ _ (loopUnit_point d))
      (loopMap_point _ _ _ _)) := by
  intro x y h
  obtain ⟨a, rfl⟩ := cyclicLoopClass_surjective _ x
  obtain ⟨b, rfl⟩ := cyclicLoopClass_surjective _ y
  have := gem_kanComplex d
  have : KanComplex (Δ[0] : SSet.{0}) := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : (loopFiber (gemPoint d)).KanComplex :=
    fiberOf_kanComplex (SSet.const (gemPoint d) : Δ[0] ⟶ gem d) (gemPoint d)
  unfold cyclicLoopClass at h
  rw [pushClass_mk, pushClass_mk] at h
  have H := loopSides_of_homotopyClass_eq _ _ h
  simp only [RelativeMorphism.ofSimplex₀_map, loopMap_loopEval] at H
  apply congrArg (cyclicLoopClass _)
  funext i
  apply doubleLoopCoordinate_injective (d i)
  rw [← loopUnit_double_eval d a i, ← loopUnit_double_eval d b i]
  simpa only [Category.assoc] using H.loopEval.postcomp (gemProjection d i)

end HigherToposTheory.WielandTower
