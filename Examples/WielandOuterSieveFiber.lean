module

import HigherToposTheory.Chapter7.WielandOuterSieveFiber

/-! A triangle from the level-one projection to the identity at level zero. -/

open CategoryTheory HigherToposTheory.SieveFactorization HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheoryExamples.WielandOuterSieveFiber

noncomputable section

private abbrev I := orbitInclusion 2
private abbrev U : WielandObj 2 := ⟨1⟩
private abbrev V : WielandObj 2 := ⟨0⟩
private abbrev π₀ : U ⟶ V := proj (Nat.zero_le 1)
private abbrev R : Sieve (I.obj V) := ⊤
private abbrev s := R.arrows.categoryMk (𝟙 (I.obj V)) trivial
private abbrev t := R.arrows.categoryMk (I.map π₀) trivial

private def triangle : CostructuredArrow (outerProjection I R) s :=
  CostructuredArrow.mk (Y := (⟨t, CostructuredArrow.mk (𝟙 (I.obj U))⟩ : Total I R))
    (ObjectProperty.homMk (Over.homMk (I.map π₀) (Category.comp_id _)))

-- The push is the projection, and its unit still acts by the identity on the probe.
example :
    ((pushProbe I R s).obj triangle).hom = I.map π₀ ∧
    ((pushProbeAdj I R s).unit.app triangle).left.fiber.left = 𝟙 U ∧
    ¬IsIso ((pushProbeAdj I R s).unit.app triangle) := by
  refine ⟨(pushProbe_hom _ _ _ _).trans (Category.id_comp _), unit_probe _ _ _ _, ?_⟩
  intro hi
  let middle := CostructuredArrow.proj (outerProjection I R) s ⋙ outerProjection I R ⋙ R.arrows.diagram
  have hm := middle.map_isIso ((pushProbeAdj I R s).unit.app triangle)
  change IsIso ((pushProbeAdj I R s).unit.app triangle).left.base.hom.left at hm
  rw [unit_outer] at hm
  have : IsIso (I.map π₀) := hm
  have : IsIso π₀ := isIso_of_reflects_iso π₀ I
  exact Nat.not_succ_le_zero 0 (le_of_hom (inv π₀))

end
end HigherToposTheoryExamples.WielandOuterSieveFiber
