module

import HigherToposTheory.Chapter6.SpacesSliceSphereLimit
import all HigherToposTheory.Chapter6.SpacesSliceSphereReversal

/-!
# A moving family in the relative zero-sphere power

Over each Boolean base point `b` the family takes the values `(b,false)` and
`(b,true)`. The projected strict edge must evaluate at the latter coordinate.
-/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories HigherToposTheory HigherToposTheory.SpacesSliceMapping
open scoped Simplicial SSet.modelCategoryQuillen

namespace SpacesSliceSphereCotensorTests

noncomputable section

attribute [local instance] kanQuillenModelCategory cotensor_fibration cotensor_kan

private abbrev Y : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool
private abbrev p := fst Y Y

private theorem projection_fibration : Fibration p := by
  have h : IsPullback (snd Y Y) p (terminal.from Y) (terminal.from Y) := by
    apply IsPullback.mk' (terminalIsTerminal.hom_ext _ _)
    · exact fun _ f g h₁ h₂ ↦ CartesianMonoidalCategory.hom_ext f g h₂ h₁
    · exact fun _ a b _ ↦ ⟨lift b a, by simp, by simp [p]⟩
  exact (fibration_iff _).2 ((fibrations SSet.{0}).of_isPullback h
    (mem_fibrations (terminal.from Y)))

attribute [local instance] projection_fibration

private theorem product_kan : (Y ⊗ Y).KanComplex := isFibrant_of_fibration p

attribute [local instance] product_kan

private def family : { g : (∂Δ[1] : SSet.{0}) ⊗ Y ⟶ Y ⊗ Y //
    g ≫ p = snd _ Y ≫ 𝟙 Y } :=
  ⟨lift (snd _ Y) (fst _ Y ≫ boundaryOneOfVertices (X := Y) false true), by simp [p]⟩

private def sectionMap := ((relativePowerEquiv p ∂Δ[1] (𝟙 Y)).symm family).val

private def firstVertex : (∂Δ[1] : SSet.{0}) _⦋0⦌ :=
  SSet.yonedaEquiv (boundary.ι (1 : Fin 2))

private theorem coordinates (b : Bool) :
    (sectionMap ≫ relativeEval p firstVertex).app (op ⦋0⦌) b = (b, false) ∧
    (sectionMap ≫ sphereEval p 0).app (op ⦋0⦌) b = (b, true) := by
  rw [sectionMap, sphereEval, relativePowerEquiv_eval, relativePowerEquiv_eval]
  exact ⟨rfl, rfl⟩

private theorem moving : sectionMap.app (op ⦋0⦌) false ≠ sectionMap.app (op ⦋0⦌) true := by
  intro h
  have he := congrArg ((sphereEval p 0).app (op ⦋0⦌)) h
  exact Bool.false_ne_true (congrArg Prod.fst
    ((coordinates false).2.symm.trans (he.trans (coordinates true).2)))

private theorem projection_edge :
    (((strictSphereEdge p 0).map (strictSliceComparison Y)).map
      (simplicialOvercategoryProjection _)).edge = (spacesEdge (sphereEval p 0)).edge :=
  strictSphereEdge_projection p 0

private def projectedLeg (i : (Δ[1] : SSet.{1}) ⟶
    HigherToposTheory.simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[1] : SSet.{1})) :=
  SSet.yonedaEquiv ((i ≫ strictSphereCone p 0) ≫ strictSliceComparison Y ≫
    simplicialOvercategoryProjection _)

/-- Read both coordinates through the actual cone. The last uses the prescribed
 evaluation inclusion rather than an arbitrary choice of sphere vertex. -/
private theorem cone_coordinates (b : Bool) :
    projectedLeg (sphereLeg 0 firstVertex) = (spacesEdge (relativeEval p firstVertex)).edge ∧
    (sectionMap ≫ relativeEval p firstVertex).app (op ⦋0⦌) b = (b, false) ∧
    projectedLeg (sphereEvaluationEdge 0) = (spacesEdge (sphereEval p 0)).edge ∧
    (sectionMap ≫ sphereEval p 0).app (op ⦋0⦌) b = (b, true) := by
  refine ⟨?_, (coordinates b).1, ?_, (coordinates b).2⟩
  · rw [projectedLeg, ← strictSphereCone_leg, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact strictTriangle_projection _ p _ (relativeEval_over p firstVertex)
  · rw [projectedLeg, ← strictSphereCone_eval, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact projection_edge

/-- The strict power comparison at the identity probe of the moving base. -/
private theorem moving_probe :
    simplicialGeometricWeakEquivalences
      (spherePowerComparison p (opObjEquiv.symm (strictVertex (𝟙 Y))) 0) :=
  spherePowerComparison_geometric _ _ _

/-- Compute the witness cylinder on the entire moving probe mapping space. -/
private theorem moving_apex :
    let q := oppositeLimitConeDiagram (strictSphereCone p 0)
    let z := opObjEquiv.symm (strictVertex (𝟙 Y))
    let f := sphereProbeMap (leftFibrationCotensorProjection p ∂Δ[1]) z ≫
      eqToHom (congrArg (fun a ↦ leftMappingSpace a z) (oppositeSphereApex p 0).symm)
    (cylinderMappingFiberHomEquiv _ _ (f ≫ leftMappingSpaceToCylinderFiber _ _)).val =
      colimitConeApexMappingCylinder q z f := by
  exact apex_mapping_cylinder _ _

/-- The entire reversed family of the two distinct projections agrees after
localization with the cylinder of the actual cone. -/
private theorem moving_reversal :
    ∃ b b' : (∂Δ[1] : SSet.{1}).op ⟶ cylinderMappingFiber
        (opObjEquiv.symm (strictVertex p))
        (opObjEquiv.symm (strictVertex (leftFibrationCotensorProjection p ∂Δ[1]))),
      cylinderFamilyPrism b = MonoidalClosed.uncurry (colimitConeNaturalTransformation
        (oppositeLimitConeDiagram (strictSphereCone p 0))) ∧
      toKanHomotopyCategory.map b = toKanHomotopyCategory.map b' ∧
      cylinderFamilyPrism b' = flipPrism (cylinderFamilyPrism
        (strictSphereRightFamily p 0 ≫ rightMappingSpaceCylinderInclusion _ _)) := by
  let := strictSliceNerve_quasicategory Y
  exact flip_localize (strictSphereRightFamily p 0)

/-- The transported cone is a limit, and its chosen leg in the actual
 overcategory projects to the second of the two moving coordinates. -/
private theorem moving_recognition :
    IsLimitDiagram (strictSphereCone p 0 ≫ strictSliceComparison Y) ∧
      projectedLeg (sphereEvaluationEdge 0) = (spacesEdge (sphereEval p 0)).edge ∧
      ∀ b : Bool, (sectionMap ≫ relativeEval p firstVertex).app (op ⦋0⦌) b = (b, false) ∧
        (sectionMap ≫ sphereEval p 0).app (op ⦋0⦌) b = (b, true) := by
  obtain ⟨_, hlim, ev, hleg, hproj⟩ := sphereCone_limit p 0
  refine ⟨hlim, ?_, coordinates⟩
  rw [projectedLeg, ← Category.assoc, Category.assoc (sphereEvaluationEdge 0), ← hleg,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact hproj

end

end SpacesSliceSphereCotensorTests
