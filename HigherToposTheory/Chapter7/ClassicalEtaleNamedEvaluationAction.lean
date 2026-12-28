module

public import HigherToposTheory.Chapter7.ClassicalEtaleChartedBaseNaturality
public import HigherToposTheory.Chapter7.SmallEtaleLimitSite
import all HigherToposTheory.Chapter7.ClassicalEtaleEvaluationApexMap
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents

/-! Identify the apex map of the evaluated cylinder with the named Postnikov action. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality
open HoyoisDegreeZero

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable (X : Scheme.{u})

/-- The components of the apex of the original evaluated cone in the lifted universe. -/
public def liftedEvaluationApexComponents (Y : KanCat.{u}) : Type (u + 1) :=
  liftedEvalApex X Y

/-- The apex map induced by the evaluated action on the original bounded base. -/
public def chartedEvaluatedApexMap {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    liftedEvaluationApexComponents X Y ⟶ liftedEvaluationApexComponents X Z := by
  let J := topology X
  let A := HypercoverIndex.ObjectClass.split J (⊤_ (Site X))
  letI : (BoundedMappingIndex J (⊤_ (Site X))).Quasicategory :=
    (quasicategory_ulift_iff _).2 (smallBoundedIndex_op_filtered A).1
  letI : (D X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  exact apexComponentsMap (T := D X) (liftedOriginalEvaluationCone_isColimit
    (J := J) (X := ⊤_ (Site X)) Y) (chartedEvaluatedCoefficient J f)

/-- The named Postnikov coefficient action on the same lifted evaluation apex components. -/
public def namedEvaluatedApexMap {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    liftedEvaluationApexComponents X Y ⟶ liftedEvaluationApexComponents X Z :=
  liftedEvalApexMap X f

/-- The induced map of evaluated apex components is the named coefficient action. -/
public theorem chartedEvalApexMap_eq {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    chartedEvaluatedApexMap X f = namedEvaluatedApexMap X f := by
  unfold chartedEvaluatedApexMap namedEvaluatedApexMap
  dsimp only
  let J := topology X
  let A := HypercoverIndex.ObjectClass.split J (⊤_ (Site X))
  let : (BoundedMappingIndex J (⊤_ (Site X))).Quasicategory :=
    (quasicategory_ulift_iff _).2 (smallBoundedIndex_op_filtered A).1
  let : (D X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let H := originalEvaluationHomotopy J (⊤_ (Site X)) f
  have hbase := liftedOriginalEvaluationHomotopy_base_class J (⊤_ (Site X)) f
  have hapex := apexComponentsMap_of_coneHomotopy (T := D X)
    (liftedOriginalEvaluationCone_isColimit (J := J) (X := ⊤_ (Site X)) Y) (liftedIndConeHomotopy H)
  change natTransHom (homotopyPrecomp (simplicialRightConeDiagram.app (D X))
    (liftedIndConeHomotopy H)) = chartedEvaluatedCoefficient J f at hbase
  rw [hbase] at hapex
  rw [hapex]
  let q := evaluated (Q X) Y
  let r := evaluated (Q X) Z
  let F := homotopyCategoryULiftUp.{u+2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
  let α := evalCoefficientApex (Q X) f
  have hcast := liftedEvalApexCoefficient H
  rw [originalEvalApexCoefficient] at hcast
  let g := apexCast (evLift X Y) ≫
    homMk (homEdge (liftedIndConeHomotopy H) (simplicialRightConeVertex (D X))) ≫ inv (apexCast (evLift X Z))
  let c (K : KanCat.{u}) := congrArg HomotopyCategory.mk (liftedEvaluationApex (evaluated (Q X) K))
  have hg : eqToHom (c Y) ≫ g = F.map α ≫ eqToHom (c Z) := hcast
  have hp := congrArg spacesπ₀.map hg
  simp only [Functor.map_comp, eqToHom_map] at hp
  let tY := (spacesComponentsLiftIso.app (.mk (colimitConeApex q))).hom
  let tZ := (spacesComponentsLiftIso.app (.mk (colimitConeApex r))).hom
  have hπ := spacesComponentsLiftIso.hom.naturality α
  change liftTestTypes.map (spacesπ₀.map α) ≫ tZ = tY ≫ spacesπ₀.map (F.map α) at hπ
  apply (cancel_epi (evalApexLiftIso X Y).hom).1
  unfold liftedEvalApexMap
  rw [Iso.hom_inv_id_assoc]
  change (tY ≫ eqToHom (congrArg spacesπ₀.obj (c Y))) ≫ spacesπ₀.map g =
    liftTestTypes.map (spacesπ₀.map α) ≫ tZ ≫ eqToHom (congrArg spacesπ₀.obj (c Z))
  rw [Category.assoc, ← Category.assoc (liftTestTypes.map (spacesπ₀.map α)), hπ, Category.assoc]
  exact congrArg (tY ≫ ·) hp

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
