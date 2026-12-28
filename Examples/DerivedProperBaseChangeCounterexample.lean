module

import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCounterexample
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalExchange
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalExchangeReceiver
import HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalRelativeCoherence
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCohomology
import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Pretriangulated
open HigherToposTheory DerivedProperBaseChange OpenExtensionByZero ProperBaseChangeCounterexample
open HigherToposTheory.DerivedProperBaseChange.CubicalExchange
open HigherToposTheory.DerivedProperBaseChange.CubicalExchangeReceiver
open HigherToposTheory.DerivedProperBaseChange.CubicalExchangeCounterexample
open scoped unitInterval

noncomputable section

attribute [local instance] HasDerivedCategory.standard

/-- The surviving whole stages and the boxes meeting the actual boundary
read back the native calculations at the chosen resolutions. -/
example {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval)
    (hJ : ∃ i, (0 : unitInterval) ∈ (J i).set ∨ (1 : unitInterval) ∈ (J i).set)
    {ε : ℝ} (hε : stageHeight n < ε) :
    Nonempty ((shiftedCubicalSections n (chosenStageResolutions n) ⊤).homology 0
      ≅ AddCommGrpCat.of ℤ) ∧
      (shiftedStageSections n (chosenStageResolutions n) (boxStrip J ε)).Acyclic := by
  let P := cubicalSectionProvider_of_absoluteComparison actualCubicalAbsoluteComparison
  refine ⟨(P.whole_cube n (chosenStageResolutions n)).1, ?_⟩
  change (shiftedCubicalSections n (chosenStageResolutions n)
    (Opens.comap (cubicalStage n) (boxStrip J ε))).Acyclic
  simpa [cubicalStage_preimage_box J ε hm, hε] using
    P.boundary_prefix hm J (chosenStageResolutions n) hJ

/-- Positive and complementary degrees on actual surviving boxes, with the
original height parameter and the original shift. -/
example {m n : ℕ} (hm : m ≤ n + 1)
    (J : Fin m → BasicUnitInterval) (hJ : ∀ i,
      (0 : unitInterval) ∉ (J i).set ∧ (1 : unitInterval) ∉ (J i).set)
    {ε : ℝ} (hε : stageHeight n < ε) :
    let K := shiftedStageSections n (chosenStageResolutions n) (boxStrip J ε)
    Nonempty (K.homology (-(m : ℤ)) ≅ AddCommGrpCat.of ℤ) ∧
      ∀ d : ℤ, d ≠ -(m : ℤ) → IsZero (K.homology d) := by
  let U := Opens.comap (cubicalStage n) (boxStrip J ε)
  have hU : U = cubeOpenBox hm J := by
    change Opens.comap (cubicalStage n) (boxStrip J ε) = _
    rw [cubicalStage_preimage_box J ε hm]
    simp [hε]
  change Nonempty ((shiftedCubicalSections n (chosenStageResolutions n) U).homology
      (-(m : ℤ)) ≅ AddCommGrpCat.of ℤ) ∧
    ∀ d : ℤ, d ≠ -(m : ℤ) →
      IsZero ((shiftedCubicalSections n (chosenStageResolutions n) U).homology d)
  rw [hU]
  exact (cubicalSectionProvider_of_absoluteComparison actualCubicalAbsoluteComparison).interior_prefix
    hm J (chosenStageResolutions n) hJ

section CoherentRestriction

private def middlePrefix : Fin 1 → BasicUnitInterval :=
  fun _ ↦ .mid (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)

private def middleStrip := boxStrip middlePrefix (stageHeight 1 + 1 / 8)
private def middleOpen : Opens (CubeSpace 2) := Opens.comap (cubicalStage 1) middleStrip
private abbrev squareInterior := cubeInterior 2
private def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem middleOpen_eq :
    middleOpen = cubeOpenBox (n := 1) (by decide : 1 ≤ 1 + 1) middlePrefix := by
  unfold middleOpen middleStrip
  rw [cubicalStage_preimage_box middlePrefix _ (by decide : 1 ≤ 1 + 1),
    ite_eq_left (by linarith : stageHeight 1 < stageHeight 1 + 1 / 8)]

private abbrev comparedSquare := cubeNaturalSectionTriangleComparison 2

-- The strict middle cut retains a boundary midpoint and removes the origin.
-- The relative comparison commutes with the actual restriction to this cut.
example :
    Nonempty (boundaryOpen squareInterior middleOpen) ∧
      (fun _ ↦ 0 : UnitCube 2) ∉ middleOpen ∧
      (ordinarySectionTriangleRestriction squareInterior (show middleOpen ≤ ⊤ from le_top)).hom₁ ≫
          (comparedSquare.relativeIso middleOpen).hom =
        (comparedSquare.relativeIso ⊤).hom ≫
          (singularPairTriangleMap
            (literalBoundaryPairInclusion squareInterior (show middleOpen ≤ ⊤ from le_top))).hom₁ := by
  refine ⟨?_, ?_, comparedSquare.relativeIso_natural (show middleOpen ≤ ⊤ from le_top)⟩
  · let x : UnitCube 2 := fun i ↦ if i = 0 then half else 0
    refine ⟨⟨⟨x, ?_⟩, ?_⟩⟩
    · exact mt (mem_cubeInterior 2 x).mp (fun h ↦ (h 1).1 rfl)
    · rw [middleOpen_eq]
      change ∀ i : Fin 1, x (Fin.castLE (by decide : 1 ≤ 1 + 1) i) ∈ (middlePrefix i).set
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 3 / 4
      norm_num
  · rw [middleOpen_eq]
    intro h
    have h₀ : (0 : unitInterval) ∈ (middlePrefix 0).set := h 0
    norm_num [middlePrefix, BasicUnitInterval.set] at h₀

example (d : ℤ) := comparedSquare.connecting middleOpen d

example (d : ℤ) :=
  comparedSquare.shiftedStageHomologyIso 1 (chosenStageResolutions 1) middleStrip d

private def coherentAbsolute : CubicalAbsoluteComparison where
  whole n := component n ⊤
  box {_ n} hm J := component n (cubeOpenBox hm J)
where
  component (n : ℕ) (U : Opens (CubeSpace (n + 1))) :
      AbsoluteSectionComparison (cubeInterior (n + 1)) U :=
    let c := cubeNaturalSectionTriangleComparison (n + 1)
    letI := c.ambient_isIso U
    letI := c.boundary_isIso U
    ⟨asIso ((c.map U).hom₂), asIso ((c.map U).hom₃), (c.map U).comm₂⟩

-- The proof of the stage input may be taken from the coherent comparison.
-- The represented exchange and the chosen tail class are the original ones.
example : receivedExchange coherentAbsolute = actualCubicalExchange ∧
    receivedAllOnesClass coherentAbsolute = exchangeAllOnesClass :=
  ⟨rfl, rfl⟩

end CoherentRestriction

end
