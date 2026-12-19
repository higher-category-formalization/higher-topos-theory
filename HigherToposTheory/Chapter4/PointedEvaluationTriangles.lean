module

public import HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Enriched evaluation in the coherent nerve of spaces

The simplicial composition triangle specializes to the one-point Kan
complex, the source space and the target space. The first parameter is
converted to the enriched Hom from the unit. Under that conversion the
long Hom composition is the lifted internal-hom evaluation.
-/

public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

private abbrev liftedKanCategory := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
private abbrev nerveComparison := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
private abbrev liftSSet := SSet.uliftFunctor.{u + 1, u}

set_option backward.isDefEq.respectTransparency false in
/-- The actual cylinder of the category of spaces is the image of the
canonical cylinder in the common-universe enrichment. -/
theorem spacesRightCylinder_eq (X Y : KanCat.{u}) :
    cylinderFamilyPrism (pointedRightCylinder X Y) =
      coherentHomCylinder (C := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}) X Y ≫
        (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).hom := by
  let f := nerveComparison.{u}.hom
  let a := (coherentNerveVertexEquiv liftedKanCategory).symm X
  let b := (coherentNerveVertexEquiv liftedKanCategory).symm Y
  have hx : f.app (op ⦋0⦌) a = spaces.ofKan X :=
    simplicialNerveEnrichmentULiftIso_ofObjects KanCat X
  have hy : f.app (op ⦋0⦌) b = spaces.ofKan Y :=
    simplicialNerveEnrichmentULiftIso_ofObjects KanCat Y
  have h :
      coherentHomToRightMapping (C := liftedKanCategory.{u}) X Y ≫ rightMappingSpaceMap f a b ≫
        eqToHom (by rw [hx, hy]) = spacesInternalHomToRightMapping X Y := by
    apply (cancel_mono (spacesRightMappingIso X Y).hom).1
    have hm := simplicialNerveRightMappingULiftIso_comp.{u, u + 1} KanCat X Y
    change rightMappingSpaceMap f a b ≫ eqToHom (by rw [hx, hy]) ≫
      (spacesRightMappingIso X Y).hom =
        (coherentNerveRightMappingIsoOfObjects (C := liftedKanCategory.{u}) X Y).hom at hm
    rw [coherentHomToRightMapping, spacesInternalHomToRightMapping]
    simp only [Category.assoc, hm, Iso.inv_hom_id, Category.comp_id]
    with_unfolding_all rfl
  change cylinderFamilyPrism (spacesInternalHomToRightMapping X Y ≫
    rightMappingSpaceCylinderInclusion (spaces.ofKan X) (spaces.ofKan Y)) = _
  rw [← h, coherentHomCylinder]
  simpa only [Category.assoc] using cylinderFamilyPrism_rightMappingMapTo
    (coherentHomToRightMapping (C := liftedKanCategory.{u}) X Y) f hx hy

private theorem uncurry_unitNatIso (X : SSet.{u}) :
    uncurry ((unitNatIso.app X).hom) = (λ_ X).hom := by
  rw [MonoidalClosed.uncurry_eq]
  have h := conjugateEquiv_counit (Adjunction.id (C := SSet.{u})) (ihom.adjunction (𝟙_ SSet.{u}))
    (leftUnitorNatIso SSet.{u}).hom X
  change (𝟙_ SSet.{u} ◁ (unitNatIso.app X).hom) ≫ (ihom.ev (𝟙_ SSet.{u})).app X =
    (λ_ X).hom ≫ 𝟙 X at h
  rwa [Category.comp_id] at h

private theorem unit_enrichedEvaluation (X Y : SSet.{u}) :
    ((unitNatIso.app X).hom ⊗ₘ 𝟙 ((ihom X).obj Y)) ≫ MonoidalClosed.comp (𝟙_ SSet.{u}) X Y =
      (ihom.ev X).app Y ≫ (unitNatIso.app Y).hom := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, comp_eq, uncurry_curry, uncurry_unitNatIso,
    compTranspose_eq]
  rw [← id_tensorHom, associator_inv_naturality_assoc, tensorHom_id,
    ← comp_whiskerRight_assoc, id_tensorHom, ← uncurry_eq, uncurry_unitNatIso]
  change (α_ (𝟙_ SSet.{u}) X ((ihom X).obj Y)).inv ≫ (λ_ X).hom ▷ (ihom X).obj Y ≫
      (ihom.ev X).app Y = _
  rw [← leftUnitor_tensor_hom_assoc, leftUnitor_naturality]
  rfl

private def liftedUnitToHom (X : KanCat.{u}) :
    liftSSet.obj X.obj ⟶
      @EnrichedCategory.Hom SSet.{u + 1} _ _ liftedKanCategory.{u} _ onePointSpace X :=
  liftSSet.map (unitNatIso.app X.obj).hom

set_option backward.isDefEq.respectTransparency false in
private theorem liftedUnit_enrichedEvaluation (X Y : KanCat.{u}) :
    (liftedUnitToHom X ⊗ₘ
        𝟙 (@EnrichedCategory.Hom SSet.{u + 1} _ _ liftedKanCategory.{u} _ X Y)) ≫
      @eComp SSet.{u + 1} _ _ liftedKanCategory.{u} _ onePointSpace X Y =
    liftedKanEvaluation X Y ≫ liftedUnitToHom Y := by
  have hc : @eComp SSet.{u + 1} _ _ liftedKanCategory.{u} _ onePointSpace X Y =
      Functor.LaxMonoidal.μ liftSSet ((ihom (𝟙_ SSet.{u})).obj X.obj) ((ihom X.obj).obj Y.obj) ≫
        liftSSet.map (MonoidalClosed.comp (𝟙_ SSet.{u}) X.obj Y.obj) := by with_unfolding_all rfl
  rw [hc, liftedUnitToHom, tensorHom_id]
  change liftSSet.map (unitNatIso.app X.obj).hom ▷ liftSSet.obj ((ihom X.obj).obj Y.obj) ≫
      Functor.LaxMonoidal.μ liftSSet ((ihom (𝟙_ SSet.{u})).obj X.obj) ((ihom X.obj).obj Y.obj) ≫
        liftSSet.map (MonoidalClosed.comp (𝟙_ SSet.{u}) X.obj Y.obj) = _
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.map_comp,
    ← tensorHom_id, unit_enrichedEvaluation, Functor.map_comp]
  with_unfolding_all rfl

set_option backward.isDefEq.respectTransparency false in
private theorem spacesLiftedPointCylinder_eq (X : KanCat.{u}) :
    cylinderFamilyPrism (liftedSpaceToCylinder X) =
      (liftedUnitToHom X ▷ Δ[1]) ≫ coherentHomCylinder
        (C := liftedKanCategory.{u}) onePointSpace X ≫ nerveComparison.hom := by
  change cylinderFamilyPrism (liftedUnitToHom X ≫ pointedRightCylinder onePointSpace X) = _
  rw [cylinderFamilyPrism_precomp (liftedUnitToHom X) (pointedRightCylinder onePointSpace X),
    spacesRightCylinder_eq]

set_option backward.isDefEq.respectTransparency false in
/-- Enriched composition with an arrow from the one-point space gives the
required evaluation triangle in the actual category of spaces. -/
def pointedEvaluationTriangle (X Y : KanCat.{u}) : PointedEvaluationTriangle X Y := by
  let F := coherentCompositionPrism (C := liftedKanCategory.{u})
    (a := onePointSpace) (b := X) (c := Y) (liftedUnitToHom X)
      (𝟙 (liftSSet.obj ((ihom X.obj).obj Y.obj)))
  refine ⟨F ≫ nerveComparison.hom, ?_, ?_, ?_⟩
  · dsimp only [F]
    rw [← Category.assoc, coherentCompositionPrism_first,
      comp_whiskerRight_assoc, Category.assoc, Category.assoc, ← spacesLiftedPointCylinder_eq,
      ← cylinderFamilyPrism_precomp]
  · dsimp only [F]
    rw [← Category.assoc, coherentCompositionPrism_second,
      Category.comp_id, Category.assoc, ← spacesRightCylinder_eq, ← cylinderFamilyPrism_precomp]
  · dsimp only [F]
    rw [← Category.assoc, coherentCompositionPrism_long]
    let V := coherentHomCylinder (C := liftedKanCategory.{u}) onePointSpace Y
    calc
      _ = ((liftedKanEvaluation X Y ≫ liftedUnitToHom Y) ▷ Δ[1] ≫ V) ≫ nerveComparison.hom :=
        congrArg (fun h ↦ (h ▷ Δ[1] ≫ V) ≫ nerveComparison.hom) (liftedUnit_enrichedEvaluation X Y)
      _ = _ := by
        dsimp only [V]
        rw [comp_whiskerRight_assoc, Category.assoc, Category.assoc, ← spacesLiftedPointCylinder_eq,
          ← cylinderFamilyPrism_precomp]

/-- The actual pointed Yoneda map on each fibre has a simplicial homotopy
inverse. -/
theorem pointedMappingYonedaFiberMap_inverse (X Y : KanCat.{u}) :
    HasSimplicialHomotopyInverse (pointedMappingYonedaFiberMap X Y) :=
  pointedMappingYonedaFiberMap_inverse_of_triangle X Y (pointedEvaluationTriangle X Y)

/-- The pointed Yoneda map is a pointwise equivalence over the actual
category of spaces. -/
theorem pointedMappingYoneda_pointwiseEquivalence (y : spaces.{u} _⦋0⦌) :
    RightFibrationPointwiseEquivalence (pointedMappingYoneda y) := by
  let Y := spaces.vertexEquiv y
  have hy : spaces.ofKan Y = y := spaces.ofKan_vertexEquiv y
  rw [← hy]
  intro v
  let X := spaces.vertexEquiv (SSet.yonedaEquiv v)
  have hx : (SSet.const (spaces.ofKan X) : Δ[0] ⟶ spaces.{u}) = v := by
    dsimp only [X]
    rw [spaces.ofKan_vertexEquiv, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [← hx]
  exact pointedMappingYonedaFiberMap_inverse X Y

private theorem pointedMappingYoneda_rightFibrations (y : spaces.{u} _⦋0⦌) :
    rightFibrations
        (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ spaces.{u})) ∧
      rightFibrations (mappingRightFibration pointedSpacesProjection (pointedSpaceFiber y)).hom := by
  let := pointedSpaceFiber_kan y
  exact ⟨(isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _),
    rightFibrations_mappingRightFibration _ leftFibrations_pointedSpacesProjection⟩

/-- The pointed Yoneda comparison is a simplicial homotopy equivalence
over the category of spaces. -/
theorem pointedMappingYoneda_homotopyInverseOver (y : spaces.{u} _⦋0⦌) :
    HasSimplicialHomotopyInverseOver (pointedMappingYoneda y) := by
  obtain ⟨hp, hq⟩ := pointedMappingYoneda_rightFibrations y
  exact ((rightFibrationPointwiseEquivalence_tfae (pointedMappingYoneda y) hp hq).out 1 2).1
    (pointedMappingYoneda_pointwiseEquivalence y)

/-- Restricting the pointed Yoneda comparison to any simplicial diagram
induces a homotopy equivalence of its section spaces. -/
theorem pointedMappingYoneda_sectionEquivalence (y : spaces.{u} _⦋0⦌) :
    RightFibrationSectionEquivalence (pointedMappingYoneda y) := by
  obtain ⟨hp, hq⟩ := pointedMappingYoneda_rightFibrations y
  exact ((rightFibrationPointwiseEquivalence_tfae (pointedMappingYoneda y) hp hq).out 1 3).1
    (pointedMappingYoneda_pointwiseEquivalence y)

end

end HigherToposTheory
