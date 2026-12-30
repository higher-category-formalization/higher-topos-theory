module

public import HigherToposTheory.Chapter6.SpacesSliceSphereCone
public import HigherToposTheory.Chapter4.ConstantConeMappingSpace
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter6.SpacesSliceSphereCone
import all HigherToposTheory.Chapter6.SpacesSliceSphereCotensor
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter6.SpacesDescent.BifibrantSliceMappingComparison
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter6.SpacesSliceChart
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import LeanFormalizations.Quasicategories.MappingSpaceDuality

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory.SpacesSliceMapping

noncomputable section

open BifibrantSliceNerve KanAmbientComparison

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

attribute [local instance] kanQuillenModelCategory liftedModelCategory cotensor_fibration cotensor_kan

set_option backward.isDefEq.respectTransparency false

private def reversedMappingIso {C : SSet.{u}} (x y : C _⦋0⦌) :
    (rightMappingSpace x y).op ≅ leftMappingSpace (opObjEquiv.symm y) (opObjEquiv.symm x) := by
  let e := (opFunctorCompOpFunctorIso.app C).symm
  let := isIso_rightMappingSpaceMap_of_iso e x y
  let a : C.op _⦋0⦌ := opObjEquiv.symm y
  let b : C.op _⦋0⦌ := opObjEquiv.symm x
  exact opFunctor.mapIso (asIso (rightMappingSpaceMap e.hom x y) ≪≫
    rightMappingSpaceIso _ _ ≪≫ (leftMappingSpaceOpIso a b).symm) ≪≫
      opFunctorCompOpFunctorIso.app (leftMappingSpace a b)

variable {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]

private abbrev Slice (Y : SSet.{u}) [Y.KanComplex] := comparisonSource SSet.{u} Y (kanBifibrant Y)

private theorem original_objOf (p : X ⟶ Y) [Fibration p] : originalArrow (objOf p) = Over.mk p := by
  change Over.mk ((down SSet.{u}).functor.map
    ((DerivedQuillenAdjunction.bifibrantInclusion
      (liftedModelEnrichment.{u,u+1,u} SSet.{u})).forget.map
        (apexHom (kanBifibrant X) (kanBifibrant Y) p))) = _
  rw [apexHom_ι, down_up_arrow]

private def testObj (z : (strictSliceNerve Y).op _⦋0⦌) : Slice Y :=
  coherentNerveVertexEquiv (Slice Y) (opObjEquiv z)

/-- The original strict slice probe corresponding to an opposite test vertex. -/
public def sphereProbe (z : (strictSliceNerve Y).op _⦋0⦌) : Over Y := originalArrow (testObj z)

variable (p : X ⟶ Y) [Fibration p] (z : (strictSliceNerve Y).op _⦋0⦌)

private def liftedProbeIso :
    (SSet.uliftFunctor.{u+1,u}).obj (sliceEnrichedMapping (sphereProbe z) (Over.mk p)) ≅
      (testObj z ⟶[SSet.{u+1}] objOf p) :=
  eqToIso (by rw [← original_objOf p]; rfl) ≪≫
    BifibrantSliceMappingComparison.liftedMappingIso (testObj z) (objOf p)

private def reverseProbeIso :
    (rightMappingSpace ((coherentNerveVertexEquiv (Slice Y)).symm (testObj z))
      (strictVertex p)).op ≅ leftMappingSpace (opObjEquiv.symm (strictVertex p)) z :=
  reversedMappingIso _ _ ≪≫ eqToIso (by rw [testObj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl)

/-- Reversed mapping comparison to the left mapping space of the opposite nerve. -/
public def sphereProbeMap :
    ((SSet.uliftFunctor.{u+1,u}).obj (sliceEnrichedMapping (sphereProbe z) (Over.mk p))).op ⟶
      leftMappingSpace (opObjEquiv.symm (strictVertex p)) z :=
  opFunctor.map ((liftedProbeIso p z).hom ≫
    coherentHomToRightMapping (C := Slice Y) (testObj z) (objOf p)) ≫ (reverseProbeIso p z).hom

public theorem sphereProbeMap_geometric : simplicialGeometricWeakEquivalences (sphereProbeMap p z) := by
  apply simplicialGeometricWeakEquivalences.comp_mem _ _ _
    (simplicialGeometricWeakEquivalences.of_isIso (reverseProbeIso p z).hom)
  apply (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso (liftedProbeIso p z).hom)
    (coherentHomToRightMapping_geometric (C := Slice Y) _ _
      (fibratingSliceKan kanModelHomAxiom (liftedApex SSet.{u} Y (kanBifibrant Y)) _ _))

variable (n : ℕ)

private abbrev L := SSet.uliftFunctor.{u+1,u}

/-- The enriched relative power comparison, on the very same opposite sphere
as the mapping-space criterion. Both changes of universe are isomorphisms. -/
public def sphereProbePowerIso :
    ((SSet.uliftFunctor.{u+1,u}).obj (sliceEnrichedMapping (sphereProbe z)
      (Over.mk (leftFibrationCotensorProjection p ∂Δ[n + 1])))).op ≅
      (ihom (∂Δ[n + 1] : SSet.{u+1}).op).obj
        ((SSet.uliftFunctor.{u+1,u}).obj (sliceEnrichedMapping (sphereProbe z) (Over.mk p))).op := by
  let K := (∂Δ[n + 1] : SSet.{u})
  let M := sliceEnrichedMapping (sphereProbe z) (Over.mk p)
  let e := uliftBoundaryIso.{u} n.succ
  let G := MonoidalClosed.internalHom (C := SSet.{u+1})
  let := isIso_simplicialULiftExpComparison.{u,u+1} K M
  exact opFunctor.mapIso ((L).mapIso (relativePowerMappingIso p K (sphereProbe z).hom) ≪≫
    asIso (simplicialULiftExpComparison.{u,u+1} K M) ≪≫
    (G.mapIso e.symm.op).app ((L).obj M)) ≪≫ functionSpaceOpIso _ _

private theorem oppositeApexInclusion (K : SSet.{u}) :
    simplicialJoinInr K.op Δ[0] ≫ (simplicialLeftConeOpIso K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialJoinInl Δ[0] K) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  change _ = (stdSimplex.opIso ⦋0⦌).inv ≫
    opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K) ≫
    (simplicialJoinOpIso Δ[0] K).hom ≫
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
  rw [← Category.assoc (opFunctor.map _), simplicialJoinOpIso_inl]
  change _ = (stdSimplex.opIso ⦋0⦌).inv ≫ simplicialJoinInr K.op _ ≫
    simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
  rw [simplicialJoinInr_naturality, Iso.inv_hom_id_assoc]

private theorem oppositeApex {K C : SSet.{u}} (q : simplicialLeftCone K ⟶ C)
    {x : C _⦋0⦌} (h : simplicialJoinInl Δ[0] K ≫ q = SSet.const x) :
    colimitConeApex (oppositeLimitConeDiagram q) = opObjEquiv.symm x := by
  apply SSet.yonedaEquiv.symm.injective
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, colimitConeApex_const]
  change simplicialJoinInr K.op Δ[0] ≫ (simplicialLeftConeOpIso K).inv ≫ opFunctor.map q = _
  rw [← Category.assoc, oppositeApexInclusion, Category.assoc, ← Functor.map_comp, h,
    op_const_eq, SSet.comp_const]

public theorem oppositeSphereApex :
    colimitConeApex (oppositeLimitConeDiagram (strictSphereCone p n)) =
      opObjEquiv.symm (strictVertex (leftFibrationCotensorProjection p ∂Δ[n + 1])) :=
  oppositeApex _ (strictSphereCone_inl p n)

public theorem oppositeSphereDiagram :
    colimitConeDiagram (oppositeLimitConeDiagram (strictSphereCone p n)) =
      SSet.const (opObjEquiv.symm (strictVertex p)) := by
  change simplicialRightConeDiagram.app _ ≫ (simplicialLeftConeOpIso _).inv ≫
    opFunctor.map (strictSphereCone p n) = _
  erw [simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp]
  change opFunctor.map (simplicialJoinInr _ _ ≫ strictSphereCone p n) = _
  rw [strictSphereCone_inr, op_const_eq]

/-- Precomposition by the actual opposite cone, with its apex identified. -/
public def sphereConePrecomposition :
    leftMappingSpace (opObjEquiv.symm (strictVertex (leftFibrationCotensorProjection p ∂Δ[n + 1]))) z ⟶
      (ihom (∂Δ[n + 1] : SSet.{u+1}).op).obj
        (cylinderMappingFiber (opObjEquiv.symm (strictVertex p)) z) := by
  let := strictSliceNerve_quasicategory Y
  let : (strictSliceNerve Y).op.Quasicategory := quasicategory_op
  exact eqToHom (congrArg (fun a ↦ leftMappingSpace a z) (oppositeSphereApex p n).symm) ≫
    constantConeMappingSpaceComposition _ (oppositeSphereDiagram p n) z

/-- The other path goes through the strict power adjunction, not a choice of
cocone composition. -/
public def spherePowerComparison :
    ((SSet.uliftFunctor.{u+1,u}).obj (sliceEnrichedMapping (sphereProbe z)
      (Over.mk (leftFibrationCotensorProjection p ∂Δ[n + 1])))).op ⟶
      (ihom (∂Δ[n + 1] : SSet.{u+1}).op).obj
        (cylinderMappingFiber (opObjEquiv.symm (strictVertex p)) z) :=
  (sphereProbePowerIso p z n).hom ≫ (ihom (∂Δ[n + 1] : SSet.{u+1}).op).map
    (sphereProbeMap p z ≫ leftMappingSpaceToCylinderFiber _ _)

public theorem spherePowerComparison_geometric :
    simplicialGeometricWeakEquivalences (spherePowerComparison p z n) := by
  let := strictSliceNerve_quasicategory Y
  let : (strictSliceNerve Y).op.Quasicategory := quasicategory_op
  let := fibratingSliceKan kanModelHomAxiom (liftedApex SSet.{u} Y (kanBifibrant Y)) (testObj z) (objOf p)
  let := kanComplex_of_iso (liftedProbeIso p z)
  let := kanComplex_op (K := (L).obj (sliceEnrichedMapping (sphereProbe z) (Over.mk p)))
  let := cylinderMappingFiber_kanComplex (opObjEquiv.symm (strictVertex p)) z
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso (sphereProbePowerIso p z n).hom)
    (simplicialGeometricWeakEquivalences_ihom_map _
      (simplicialGeometricWeakEquivalences.comp_mem _ _ (sphereProbeMap_geometric p z)
        (simplicialGeometricWeakEquivalences_of_homotopyInverse
          (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber _ _))))

/-- Recognition reduces to commutation in the homotopy category, for all
strict probes, of the power comparison with precomposition by this cone. -/
public theorem strictSphereCone_limit_of_comparison
    (h : ∀ z : (strictSliceNerve Y).op _⦋0⦌,
      toKanHomotopyCategory.map (sphereProbeMap (leftFibrationCotensorProjection p ∂Δ[n + 1]) z ≫
        sphereConePrecomposition p z n) = toKanHomotopyCategory.map (spherePowerComparison p z n)) :
    IsLimitDiagram (strictSphereCone p n) := by
  let := strictSliceNerve_quasicategory Y
  let : (strictSliceNerve Y).op.Quasicategory := quasicategory_op
  apply (isLimitDiagram_iff_isColimitDiagram_opposite _).2
  apply (isColimitDiagram_iff_constantConeMappingSpaceComposition _ (oppositeSphereDiagram p n)).2
  intro z
  have hi := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (spherePowerComparison_geometric p z n)
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (sphereProbeMap_geometric (leftFibrationCotensorProjection p ∂Δ[n + 1]) z)
  rw [← h z, Functor.map_comp, isIso_comp_left_iff, sphereConePrecomposition,
    Functor.map_comp, isIso_comp_left_iff] at hi
  exact hi

end

end HigherToposTheory.SpacesSliceMapping
