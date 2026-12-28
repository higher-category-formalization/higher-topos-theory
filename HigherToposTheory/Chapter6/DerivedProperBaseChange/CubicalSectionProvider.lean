module

import HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCohomology
import HigherToposTheory.Chapter6.DerivedProperBaseChangeCubeCalculation

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open HigherToposTheory DerivedProperBaseChange ProperBaseChangeCounterexample
open scoped unitInterval

namespace HigherToposTheory.DerivedProperBaseChange

/-- The remaining computation is on the actual shifted section complexes.
The whole-cube, boundary-prefix and interior-prefix clauses suffice for the
section input to the source's two endpoint arguments. -/
structure CubicalSectionProvider : Prop where
  whole_cube (n : ℕ) (resolution : InjectiveResolution (cubicalCoefficient (n + 1))) :
    let K := shiftedCubicalSections n resolution ⊤
    Nonempty (K.homology 0 ≅ AddCommGrpCat.of ℤ) ∧
      ∀ d : ℤ, d ≠ 0 → IsZero (K.homology d)
  boundary_prefix {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval)
      (resolution : InjectiveResolution (cubicalCoefficient (n + 1)))
      (h : ∃ i, (0 : unitInterval) ∈ (J i).set ∨ (1 : unitInterval) ∈ (J i).set) :
    (shiftedCubicalSections n resolution (cubeOpenBox hm J)).Acyclic
  interior_prefix {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval)
      (resolution : InjectiveResolution (cubicalCoefficient (n + 1)))
      (h : ∀ i, (0 : unitInterval) ∉ (J i).set ∧ (1 : unitInterval) ∉ (J i).set) :
    let K := shiftedCubicalSections n resolution (cubeOpenBox hm J)
    Nonempty (K.homology (-(m : ℤ)) ≅ AddCommGrpCat.of ℤ) ∧
      ∀ d : ℤ, d ≠ -(m : ℤ) → IsZero (K.homology d)



/-- The original cubical section input, assuming a comparison on the actual
whole-cube and box section complexes. The singular-side calculation is
unconditional on the disk comparison stack. -/
theorem cubicalSectionProvider_of_singular_comparison
    (whole : ∀ (n : ℕ) (r : InjectiveResolution (cubicalCoefficient (n + 1))) (d : ℤ),
      (shiftedCubicalSections n r ⊤).homology d ≅
        (shiftedRelativeSingularCochains n (cubeSingularPair (n + 1))).homology d)
    (box : ∀ {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval)
      (r : InjectiveResolution (cubicalCoefficient (n + 1))) (d : ℤ),
      (shiftedCubicalSections n r (cubeOpenBox hm J)).homology d ≅
        (shiftedRelativeSingularCochains n (stageBoxPair hm J)).homology d) :
    CubicalSectionProvider where
  whole_cube n r := ⟨⟨whole n r 0 ≪≫ shiftedCubeSingularCohomologyIso n⟩,
    fun d hd ↦ (isZero_shiftedCubeSingularCohomology n d hd).of_iso (whole n r d)⟩
  boundary_prefix hm J r h := by
    intro d
    apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    exact ((shiftedStageBoxSingularCochains_acyclic hm J h) d).isZero_homology.of_iso (box hm J r d)
  interior_prefix := fun {m _} hm J r h ↦
    ⟨⟨box hm J r (-(↑m : ℤ)) ≪≫ shiftedStageBoxInteriorSingularCohomologyIso hm J h⟩,
      fun d hd ↦
        (isZero_shiftedStageBoxInteriorSingularCohomology hm J h d hd).of_iso (box hm J r d)⟩


end HigherToposTheory.DerivedProperBaseChange
