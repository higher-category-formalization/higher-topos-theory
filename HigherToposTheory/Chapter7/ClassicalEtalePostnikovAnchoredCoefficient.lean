module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleProObject
import all HigherToposTheory.Chapter7.EtaleClassicalPostnikovTests
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedSourceChartComparison
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents
import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedZeroTensorSource
import HigherToposTheory.Chapter1.DiscreteSpaces

/-! Coefficient actions through the original source comparison and the anchored Postnikov apex. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option maxHeartbeats 750000
section Anchored

open HoyoisDegreeZero

variable (X : Scheme.{u})

private abbrev liftedEvalApex (Y : KanCat.{u}) :=
  spacesπ₀.obj (.mk (colimitConeApex (evLift X Y)))

private abbrev liftedSourceApex (Y : KanCat.{u}) :=
  spacesπ₀.obj (.mk (colimitConeApex (source X Y)))

private def evalApexLiftIso (Y : KanCat.{u}) :
    ULift.{u + 1} (spacesπ₀.obj (.mk (colimitConeApex (evaluated (Q X) Y)))) ≅ liftedEvalApex X Y :=
  spacesComponentsLiftIso.app (.mk (colimitConeApex (evaluated (Q X) Y))) ≪≫
    eqToIso (congrArg (fun v ↦ spacesπ₀.obj (.mk v)) (liftedEvaluationApex (evaluated (Q X) Y)))

private def evalApexReadback (Y : KanCat.{u}) :
    ULift.{u + 1} (spacesπ₀.obj (.mk (colimitConeApex (evaluated (Q X) Y)))) ≅
      ULift.{u + 1} (spacesπ₀.obj (boundedTestClass X Y)) :=
  eqToIso (congrArg (fun v ↦ ULift.{u + 1} (spacesπ₀.obj (.mk v))) (apexEq (Q X) Y))

private def liftedEvalApexMap {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    liftedEvalApex X Y ⟶ liftedEvalApex X Z :=
  (evalApexLiftIso X Y).inv ≫
    liftTestTypes.map (spacesπ₀.map (evalCoefficientApex (Q X) f)) ≫
    (evalApexLiftIso X Z).hom

set_option backward.isDefEq.respectTransparency false in
private theorem postnikovTestLift_coefficient {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (hy : TruncatedTest Y) (hz : TruncatedTest Z) :
    postnikovWeakTestMap X f hy hz ≫ (postnikovTestLift X Z hz).hom =
      (postnikovTestLift X Y hy).hom ≫ liftedEvalApexMap X f := by
  have h (A : KanCat.{u}) (ha : TruncatedTest A) :
      (postnikovTestLift X A ha).hom = (postnikovTestValueIso X A ha).hom ≫
        (evalApexReadback X A).inv ≫ (evalApexLiftIso X A).hom := by
    unfold postnikovTestLift postnikovTestValueIso evalApexReadback evalApexLiftIso
    simp only [Iso.trans_hom, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc]
    rfl
  rw [h Y hy, h Z hz]
  unfold postnikovWeakTestMap liftedEvalApexMap evalCoefficientApex
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc]
  congr 1
  unfold evalApexReadback
  simp only [eqToIso.inv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

private def sourceApexIso (Y : KanCat.{u}) :
    liftedSourceApex X Y ≅
      spacesπ₀.obj (.mk (originalComparisonSource (J := topology X) (X := ⊤_ (Site X)) Y)) :=
  eqToIso (congrArg (fun v ↦ spacesπ₀.obj (.mk v)) (boundedSourceCone_apex Y))

private abbrev chosenBase (Y : KanCat.{u}) : BaseComparison X Y :=
  (exists_boundedSourceComparison (J := topology X) (X := ⊤_ (Site X)) Y).choose

private abbrev chosenApex (Y : KanCat.{u}) : ApexComparison X Y :=
  originalApexComparison X (chosenBase X Y) (exists_boundedSourceComparison Y).choose_spec

private def connectedSourceIso [IsLocallyNoetherian X] (Y : KanCat.{u}) :
    ULift.{u + 1} (colimit (connectedEtaleRepresentedTests X Y)) ≅ liftedSourceApex X Y :=
  liftTestTypes.mapIso (connectedEtaleClassicalColimitIso X Y) ≪≫
    liftedZeroTensorSourceIso Y ≪≫ (sourceApexIso X Y).symm

/-- The coefficient action on original source components is transported through the
zero-tensor comparison and the actual connected scheme-stage maps. -/
private def sourceApexMap [IsLocallyNoetherian X] {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    liftedSourceApex X Y ⟶ liftedSourceApex X Z :=
  (connectedSourceIso X Y).inv ≫
    liftTestTypes.map (colimMap (connectedClassicalTestMap X (kanTestToHomotopy.map f))) ≫
    (connectedSourceIso X Z).hom

set_option backward.isDefEq.respectTransparency false in
private theorem connectedSourceIso_coefficient [IsLocallyNoetherian X] {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (a : (OriginalIndex X)ᵒᵖ) :
    liftTestTypes.map ((connectedClassicalTestMap X (kanTestToHomotopy.map f)).app a) ≫
        liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Z) a) ≫ (connectedSourceIso X Z).hom =
      liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫
        (connectedSourceIso X Y).hom ≫ sourceApexMap X f := by
  unfold sourceApexMap
  rw [Iso.hom_inv_id_assoc, ← liftTestTypes.map_comp_assoc, ← liftTestTypes.map_comp_assoc, ι_colimMap]

set_option backward.isDefEq.respectTransparency false in
private theorem connectedPostnikovRadial_readback [IsLocallyNoetherian X] (Y : KanCat.{u})
    (h : TruncatedTest Y) (a : (OriginalIndex X)ᵒᵖ) :
    connectedPostnikovRadial X Y h a ≫ (postnikovTestLift X Y h).hom ≫ πEdge (chosenApex X Y) =
      liftTestTypes.map (colimit.ι (connectedEtaleRepresentedTests X Y) a) ≫ (connectedSourceIso X Y).hom := by
  let A := chosenApex X Y
  have : IsIso (homMk A) := (exists_boundedSourceCone_legComparison Y (chosenBase X Y)
    (exists_boundedSourceComparison Y).choose_spec).choose_spec.1
  let V := postnikovTestLift X Y h
  let B := spacesπ₀.mapIso (asIso (homMk A))
  let C := sourceApexIso X Y
  let U := liftTestTypes.mapIso (connectedEtaleClassicalColimitIso X Y)
  let S := liftedZeroTensorSourceIso (J := topology X) (X := ⊤_ (Site X)) Y
  have hs : postnikovTestSourceIso X Y h = V ≪≫ B ≪≫ C := rfl
  have hc : connectedEtaleColimitIsoPostnikov X Y h = U ≪≫ S ≪≫
      (postnikovTestSourceIso X Y h).symm := rfl
  have he : connectedSourceIso X Y = U ≪≫ S ≪≫ C.symm := rfl
  unfold connectedPostnikovRadial
  rw [hs] at hc
  rw [hc, he]
  change (_ ≫ (U ≪≫ S ≪≫ (V ≪≫ B ≪≫ C).symm).hom) ≫ V.hom ≫ B.hom = _
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- A square at the original source apex implies the coefficient condition on the
original connected radial legs. -/
private theorem actualPostnikov_radial_of_source_square [IsLocallyNoetherian X] {Y Z : KanCat.{u}}
    (f : Y ⟶ Z) (hy : TruncatedTest Y) (hz : TruncatedTest Z)
    (h : liftedEvalApexMap X f ≫ πEdge (chosenApex X Z) =
      πEdge (chosenApex X Y) ≫ sourceApexMap X f) :
    ∀ a : (OriginalIndex X)ᵒᵖ,
      liftTestTypes.map ((connectedClassicalTestMap X (kanTestToHomotopy.map f)).app a) ≫
          connectedPostnikovRadial X Z hz a =
        connectedPostnikovRadial X Y hy a ≫ postnikovWeakTestMap X f hy hz := by
  intro a
  let A := chosenApex X Z
  have : IsIso (homMk A) := (exists_boundedSourceCone_legComparison Z (chosenBase X Z)
    (exists_boundedSourceComparison Z).choose_spec).choose_spec.1
  apply (cancel_mono ((postnikovTestLift X Z hz).hom ≫ πEdge A)).1
  rw [Category.assoc, connectedPostnikovRadial_readback, Category.assoc,
    ← Category.assoc (postnikovWeakTestMap X f hy hz), postnikovTestLift_coefficient,
    Category.assoc (postnikovTestLift X Y hy).hom, h,
    ← Category.assoc (postnikovTestLift X Y hy).hom,
    ← Category.assoc (connectedPostnikovRadial X Y hy a), connectedPostnikovRadial_readback]
  exact connectedSourceIso_coefficient X f a

end Anchored

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
