module

public import HigherToposTheory.Chapter7.WielandCyclicCoefficient
public import HigherToposTheory.Chapter7.WielandCyclicRealization
public import HigherToposTheory.Chapter7.WielandCyclicRigidity
public import HigherToposTheory.Chapter7.WielandGEMCylinder
public import HigherToposTheory.Chapter7.WielandPointedMaps
public import HigherToposTheory.Chapter7.WielandPositiveTuple
public import HigherToposTheory.Chapter7.WielandRigidClasses

/-!
# Pointed classes on the cyclic nerve

Evaluation on the alternating simplex determines every cocycle. Thus each
pointed homotopy class into the product has a unique representative.
-/

@[expose] public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane

variable {ι : Type} (d : ι → ℕ)

/-- Evaluate the projections of a pointed simplicial map on the alternating simplices. -/
noncomputable def cyclicMapEquiv : PMap b2 (gemPoint d) ≃ PositiveTuple d :=
  (pointedMapEquiv b2 (gemPoint d)).trans {
    toFun := fun f i => cyclicCoefficient (f.val ≫ gemProjection d i)
      (congrFun f.property i)
    invFun := fun a => ⟨gemLift d (fun i => realizeCoefficient (d i) (a i)),
      funext fun i => realizeCoefficient_point (d i) (a i)⟩
    left_inv := by
      intro f
      apply Subtype.ext
      apply (gemHomEquiv d B2).injective
      funext i
      change realizeCoefficient (d i) _ = f.val ≫ gemProjection d i
      exact (cocycle_eq_smul_barCocycle2 (f.val ≫ gemProjection d i)).symm
    right_inv := by
      intro a
      funext i
      exact Subtype.ext (evalAlt_realizeCoefficient (d i) (a i)) }

/-- Pointed homotopy classes are arbitrary coefficients on the positive degrees. -/
noncomputable def cyclicClassEquiv : PClass b2 (gemPoint d) ≃ PositiveTuple d :=
  (rigidClassEquiv (fun h => cyclic_rel_eq h)).trans (cyclicMapEquiv d)

theorem cyclicClassEquiv_mk (f : PMap b2 (gemPoint d)) (i : ι) :
    (cyclicClassEquiv d f.homotopyClass i).val = evalAlt (f.map ≫ gemProjection d i) := rfl

theorem cyclicClassEquiv_const :
    cyclicClassEquiv d RelativeMorphism.const.homotopyClass = (fun _ => ⟨0, fun _ => rfl⟩) := rfl

end HigherToposTheory.WielandTower
