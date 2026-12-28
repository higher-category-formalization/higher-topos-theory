module
import all HigherToposTheory.Chapter7.ClassicalEtaleJointIntervalAction
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedActualColimit

/-! The actual classical colimit and its original radial maps on a cofinal source. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality SliceClassification

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (X : Scheme.{u}) [IsLocallyNoetherian X] {A : SSet.{u + 2}} (i : A ⟶ D X)

private abbrev classicalRestrictedIso (W : KanCat.{u}) :=
  (liftTestTypes.mapIso (connectedToActualClassicalColimit X W)).symm ≪≫
    connectedSourceIso X W ≪≫ (restrictedSourceIso X i W).symm

private theorem classicalRestrictedIso_leg (W : KanCat.{u}) (h : TruncatedTest W)
    (a : (OriginalIndex X)ᵒᵖ) :
    liftTestTypes.map ((actualClassicalRepresentedTestsRestriction X W).hom.app a) ≫
        liftTestTypes.map (colimit.ι (actualClassicalRepresentedTests X W) ((classicalComparison X).op.obj a)) ≫
        (classicalRestrictedIso X i W).hom ≫ (restrictedSourceIso X i W).hom =
      chartedPostnikovRadial X W h a ≫ (chartedPostnikovToSource X W h).hom := by
  rw [← liftTestTypes.map_comp_assoc, ← connectedToActualClassicalColimit_leg, liftTestTypes.map_comp,
    Category.assoc]
  change _ ≫ (liftTestTypes.mapIso (connectedToActualClassicalColimit X W)).hom ≫
    ((liftTestTypes.mapIso (connectedToActualClassicalColimit X W)).inv ≫
      (connectedSourceIso X W).hom ≫ (restrictedSourceIso X i W).inv) ≫ _ = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    chartedPostnikovRadial_source]

private theorem classicalRestrictedIso_natural {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (H : SSet.Homotopy (restrictedCone X i Y) (restrictedCone X i Z))
    (ha : spacesπ₀.map (coneCoefficientAtApex H) ≫ (restrictedSourceIso X i Z).hom =
      (restrictedSourceIso X i Y).hom ≫ sourceApexMap X f) :
    liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map f))) ≫
        (classicalRestrictedIso X i Z).hom =
      (classicalRestrictedIso X i Y).hom ≫ spacesπ₀.map (coneCoefficientAtApex H) := by
  let t := kanTestToHomotopy.map f
  let e (K : KanCat.{u}) := liftTestTypes.mapIso (connectedToActualClassicalColimit X K)
  have hcomp : liftTestTypes.map (colimMap (connectedClassicalTestMap X t)) ≫ (e Z).hom =
      (e Y).hom ≫ liftTestTypes.map (colimMap (actualClassicalTestMap X t)) := by
    change _ ≫ liftTestTypes.map _ = liftTestTypes.map _ ≫ _
    rw [← liftTestTypes.map_comp, ← liftTestTypes.map_comp, connectedToActualClassicalColimit_testMap]
  apply (cancel_epi (e Y).hom).1
  apply (cancel_mono (restrictedSourceIso X i Z).hom).1
  rw [← Category.assoc (e Y).hom, ← hcomp]
  simp only [classicalRestrictedIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, ha,
    sourceApexMap, e, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  rfl

private theorem jointClassicalInterval [A.Quasicategory] (hi : IsCofinal i)
    (hp : (MonoidalClosed.pre (simplicialRightConeFunctor.map i)).app spaces.{u + 1} ≫ eraseCone A =
      eraseCone (D X) ≫ (MonoidalClosed.pre i).app spaces.{u + 1})
    {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (r : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (simplicialRightCone A)).obj spaces.{u + 1})
    (hr : r ≫ eraseCone A = (liftedStrictCoefficient f ≫ literalBoundedMappingClassifier (topology X)
      (terminalIsTerminal (C := Site X))) ≫ (MonoidalClosed.pre i).app spaces.{u + 1})
    (hv : ∀ (b : (Δ[1] : SSet.{u + 2}) _⦋0⦌) (W : KanCat.{u}),
      (liftedStrictCoefficient f).app (op ⦋0⦌) b = ULift.up (spaces.ofKan W) →
      (functionSpaceVertexEquiv _ _).symm (r.app (op ⦋0⦌) b) = restrictedCone X i W) :
    ∃ H : SSet.Homotopy (restrictedCone X i Y) (restrictedCone X i Z), coefficientInterval H = r ∧
      liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map f))) ≫
          (classicalRestrictedIso X i Z).hom =
        (classicalRestrictedIso X i Y).hom ≫ spacesπ₀.map (coneCoefficientAtApex H) := by
  have hv' (b) (W : KanCat.{u}) (e : (liftedStrictCoefficient f).app (op ⦋0⦌) b = ULift.up (spaces.ofKan W)) :
      r.app (op ⦋0⦌) b = functionSpaceVertexEquiv _ _ (restrictedCone X i W) := by
    rw [← hv b W e, Equiv.apply_symm_apply]
  obtain ⟨H, hH⟩ := exists_homotopy_of_coefficientInterval r
    (hv' _ Y (liftedStrictCoefficient_end f 0))
    (hv' _ Z (liftedStrictCoefficient_end f 1))
  refine ⟨H, hH, classicalRestrictedIso_natural X i f H (jointInterval_action X i hi f H ?_ hp)⟩
  rw [hH, hr]

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
