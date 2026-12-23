module

public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter1.WeakSaturationMinimality
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

public section

open CategoryTheory MorphismProperty Opposite SSet

universe u

namespace HigherToposTheory.JoyalBergner

open HigherToposTheory.NativeCoherentOpposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem bergnerGenerators_rlp_enrichedOp {A B : SmallSimplicialCategory.{u}} (f : A ⟶ B)
    (hf : bergnerGenerators.rlp f) :
    bergnerGenerators.rlp (enrichedOp.map f) := by
  obtain ⟨hObj, hHom⟩ := (bergnerGenerators_rlp_iff f).1 hf
  apply (bergnerGenerators_rlp_iff (enrichedOp.map f)).2
  constructor
  · intro x
    obtain ⟨a, ha⟩ := hObj x.unop
    exact ⟨op a, congrArg op ha⟩
  · intro x y
    exact hHom y.unop x.unop

/-- The strict enriched opposite of an original Bergner cellular
cofibration is a cofibration for the same printed generators. -/
theorem weakSaturation_bergnerGenerators_op {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B)
    (hi : weakSaturation.{u} bergnerGenerators i) :
    weakSaturation.{u} bergnerGenerators (opHom i) := by
  let : IsLocallyPresentable.{u} SmallSimplicialCategory.{u} := isLocallyPresentable_smallSimplicialCategory
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  intro X Y q hq
  let a := opEquiv.{u}.toAdjunction
  have hq' : bergnerGenerators.rlp (opEquiv.{u}.inverse.map q) := bergnerGenerators_rlp_enrichedOp q hq
  exact (a.hasLiftingProperty_iff i q).2 (weakSaturation_le_llp_rlp _ i hi (opEquiv.{u}.inverse.map q) hq')

end
end HigherToposTheory.JoyalBergner
