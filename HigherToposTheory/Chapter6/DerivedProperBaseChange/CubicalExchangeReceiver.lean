module

import all HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalExchange
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.TailColimit
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.KInjectiveDirectImage
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalSectionProvider
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalOrdinary
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalSectionComparison
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubeCalculation
import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves

/-!
# Assemble the original exchange from the literal absolute restriction comparison

The ordinary triangle comes from the literal cubical boundary stack at
`253d47ed1ee84ce7d08c40e6dd58a43aaeac631b`. The singular calculation comes from
`b94b2e081bf290b66db0f9537e034ae59ab9832e`. The pointwise comparison must
identify the actual restriction arrows on the two absolute vertices.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Pretriangulated TopologicalSpace
open HigherToposTheory HigherToposTheory.DerivedProperBaseChange
open HigherToposTheory.ProperBaseChangeCounterexample
open Topology
open HigherToposTheory.DerivedProperBaseChange.CubicalExchange
open HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage
open scoped unitInterval ZeroObject

namespace HigherToposTheory.DerivedProperBaseChange.CubicalExchangeReceiver

noncomputable section

attribute [local instance] HasDerivedCategory.standard

/-- The two absolute isomorphisms must intertwine the literal restriction
on each whole cube and each stage box used in the counterexample. -/
structure CubicalAbsoluteComparison where
  whole (n : ℕ) : AbsoluteSectionComparison (cubeInterior (n + 1)) ⊤
  box {m n : ℕ} (hm : m ≤ n + 1) (J : Fin m → BasicUnitInterval) :
    AbsoluteSectionComparison (cubeInterior (n + 1)) (cubeOpenBox hm J)

/-- The two implementations use the same literal open and the same subset of it. -/
theorem literalPair_eq_cubeOpenPair (n : ℕ) (U : Opens (CubeSpace (n + 1))) :
    literalBoundaryPair (cubeInterior (n + 1)) U = (cubeOpenPairFunctor (n + 1)).obj U := by
  have h : ((cubeInterior (n + 1) : Opens (CubeSpace (n + 1))) : Set (UnitCube (n + 1)))ᶜ =
      unitCubeBoundary (n + 1) := by
    change (unitCubeBoundary (n + 1))ᶜᶜ = _
    exact compl_compl _
  exact congrArg (fun S : Set (UnitCube (n + 1)) ↦
    TopPair.ofSubset (X := TopCat.of U) (Subtype.val ⁻¹' S)) h

/-- Read off actual section homology from the native relative cochains.
The literal restrictions along reciprocal strips were already checked on
the ordinary side, so this step needs the comparison at each open. -/
def shiftedOpenHomologyComparison (n : ℕ) (U : Opens (CubeSpace (n + 1)))
    (h : AbsoluteSectionComparison (cubeInterior (n + 1)) U)
    (r : InjectiveResolution (cubicalCoefficient (n + 1))) (d : ℤ) :
    (shiftedCubicalSections n r U).homology d ≅
      ((shiftedCubeSingularCochainPresheaf n).obj (op U)).homology d := by
  let P := literalBoundaryPair (cubeInterior (n + 1)) U
  let k := (n : ℤ) + 1
  let T := (singularPairCochainSequenceZ P).X₁
  let D := DerivedCategory.homologyFunctor AddCommGrpCat.{0} d
  let e := h.exists_triangleIso.choose
  have eC : DerivedCategory.Q.obj (shiftedCubicalSections n r U) ≅
      DerivedCategory.Q.obj (T⟦k⟧) :=
    shiftedCubicalDerivedSectionsIso n r U ≪≫
      (shiftFunctor _ k).mapIso (Triangle.π₁.mapIso e) ≪≫
      ((DerivedCategory.Q.commShiftIso k).app T).symm
  have eK : T⟦k⟧ ≅ (shiftedCubeSingularCochainPresheaf n).obj (op U) :=
    eqToIso (congrArg (shiftedRelativeSingularCochains n) (literalPair_eq_cubeOpenPair n U))
  exact ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{0} d).app _).symm ≪≫
    D.mapIso (eC ≪≫ DerivedCategory.Q.mapIso eK) ≪≫
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{0} d).app _

/-- Feed the two comparisons of literal complexes to the native cube calculation's
checked receiver for the exact provider already used by the exchange. -/
theorem cubicalSectionProvider_of_absoluteComparison (c : CubicalAbsoluteComparison) :
    CubicalSectionProvider :=
  cubicalSectionProvider_of_singular_comparison
    (fun n r d ↦ shiftedOpenHomologyComparison n ⊤ (c.whole n) r d ≪≫
      (homologyFunctor _ _ d).mapIso (shiftedCubeSingularCochainPresheafTopIso n))
    (fun hm J r d ↦ shiftedOpenHomologyComparison _ (cubeOpenBox hm J) (c.box hm J) r d ≪≫
      eqToIso (congrArg (fun K : CochainComplex AddCommGrpCat.{0} ℤ ↦ K.homology d)
        (shiftedCubeSingularCochainPresheaf_obj_box hm J)))

/-- The represented right-endpoint model and the actual exchange on the chosen
cubical resolutions, now indexed only by the literal comparison input. -/
abbrev receivedExchange (c : CubicalAbsoluteComparison) :=
  cubicalExchange chosenStageResolutions
    (survivingBoxVanishing_of_provider chosenStageResolutions
      (cubicalSectionProvider_of_absoluteComparison c))

/-- The all-ones class in the degree-zero stalk of the actual exchange source. -/
def receivedAllOnesClass (c : CubicalAbsoluteComparison) :
    pointHomologyStalk.obj ((derivedInverseImage zeroInclusion).obj
      (directImageValue projection (totalModel chosenStageResolutions))) :=
  let p := cubicalSectionProvider_of_absoluteComparison c
  let e := exchangeSourceHomologyIso chosenStageResolutions
    (fullCubeDegreeZero_of_provider chosenStageResolutions p)
  e.addCommGroupIsoToAddEquiv.symm (HigherToposTheory.DerivedProperBaseChange.toTailColimit (fun _ ↦ 1))

theorem receivedAllOnesClass_ne_zero (c : CubicalAbsoluteComparison) :
    receivedAllOnesClass c ≠ 0 := by
  let p := cubicalSectionProvider_of_absoluteComparison c
  let e := (exchangeSourceHomologyIso chosenStageResolutions
    (fullCubeDegreeZero_of_provider chosenStageResolutions p)).addCommGroupIsoToAddEquiv.symm
  change e (HigherToposTheory.DerivedProperBaseChange.toTailColimit (fun _ ↦ 1)) ≠ 0
  intro h
  exact HigherToposTheory.DerivedProperBaseChange.allOnes_survives (e.injective (h.trans (map_zero e).symm))

theorem receivedExchange_kills_allOnes (c : CubicalAbsoluteComparison) :
    pointHomologyStalk.map (receivedExchange c) (receivedAllOnesClass c) = 0 := by
  have h := (DerivedCategory.homologyFunctor (AbSh Point) 0).map_isZero
    cubicalExchange_target_isZero
  have hStalk := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mp h (PUnit.unit : Point)
  have hTarget : IsZero (pointHomologyStalk.obj
      (directImageValue fibreProjection (0 : CochainComplex (AbSh Fibre) ℤ))) := hStalk
  exact ((AddCommGrpCat.isZero_iff_subsingleton (G := _)).mp hTarget).elim _ _

/-- The original square is proper and the actual represented exchange fails. -/
theorem receivedExchange_failure (c : CubicalAbsoluteComparison) :
    IsPullback fibreInclusion fibreProjection projection zeroInclusion ∧
      IsProperMap projection ∧ ¬ IsIso (receivedExchange c) :=
  cubicalCounterexample_of_provider (cubicalSectionProvider_of_absoluteComparison c)

/-- Only the right adjunctions of the projection and its fibre projection are
needed to identify failure of the corresponding global mate. -/
theorem receivedGlobalMate_failure (c : CubicalAbsoluteComparison)
    {Rp : DerivedCategory (HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage.AbSh Total) ⥤
      DerivedCategory (HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage.AbSh Base)}
    {Rp' : DerivedCategory (HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage.AbSh Fibre) ⥤
      DerivedCategory (HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage.AbSh Point)}
    (adjP : HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage.derivedInverseImage projection ⊣ Rp)
    (adjP' : HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage.derivedInverseImage fibreProjection ⊣ Rp') :
    ¬ IsIso ((mateEquiv adjP adjP'
      (HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage.derivedInverseImageSquare
        HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage.properSquare_comm).hom).app
      (DerivedCategory.Q.obj (totalModel chosenStageResolutions))) :=
  let p := cubicalSectionProvider_of_absoluteComparison c
  cubicalGlobalMate_not_isIso chosenStageResolutions
    (fullCubeDegreeZero_of_provider chosenStageResolutions p)
    (survivingBoxVanishing_of_provider chosenStageResolutions p) adjP adjP'

end

end HigherToposTheory.DerivedProperBaseChange.CubicalExchangeReceiver
