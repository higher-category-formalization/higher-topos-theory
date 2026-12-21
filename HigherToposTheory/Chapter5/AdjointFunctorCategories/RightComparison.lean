module
public import HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import all HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
public import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MorphismProperty SSet Opposite
open HigherToposTheory.CartesianIntervalCorrespondence
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "Interval" => (Δ[1] : SSet)

/-- The cylinder obtained by adjoining the source of the original right adjoint. -/
abbrev RightExtensionCylinder {C D : SSet.{u}} (g : D ⟶ C) :=
  pushout (SSet.ι₀ : D ⟶ D ⊗ Interval) g

namespace RightExtensionCylinder

variable {C D : SSet.{u}} (g : D ⟶ C)

abbrev prismIn : D ⊗ Interval ⟶ RightExtensionCylinder g := pushout.inl _ g
abbrev sourceIn : C ⟶ RightExtensionCylinder g := pushout.inr _ g

theorem isPushout : IsPushout (SSet.ι₀ : D ⟶ D ⊗ Interval) g (prismIn g) (sourceIn g) :=
  IsPushout.of_hasPushout _ _

/-- The right cylinder maps to the corresponding interval by its actual Cartesian cylinder. -/
def comparison : RightExtensionCylinder g ⟶ (correspondence g).total :=
  (isPushout g).desc (associatedRightCylinder g).hom (correspondence g).sourceInclusion
    (associatedRightCylinder g).atSource

@[reassoc]
theorem prismIn_comparison : prismIn g ≫ comparison g = (associatedRightCylinder g).hom :=
  (isPushout g).inl_desc _ _ _

@[reassoc]
theorem sourceIn_comparison : sourceIn g ≫ comparison g = (correspondence g).sourceInclusion :=
  (isPushout g).inr_desc _ _ _

@[reassoc]
theorem prismIn_comparison_sourceCoordinate :
    prismIn g ≫ comparison g ≫ sourceCoordinate g = fst D Interval ≫ g :=
  (prismIn_comparison_assoc g _).trans (associatedRightCylinder_sourceCoordinate g)

@[reassoc]
theorem sourceIn_comparison_sourceCoordinate :
    sourceIn g ≫ comparison g ≫ sourceCoordinate g = 𝟙 C :=
  (sourceIn_comparison_assoc g _).trans (sourceInclusion_sourceCoordinate g)

private theorem opposite_isPushout :
    IsPushout (SSet.ι₁ : D.op ⟶ D.op ⊗ Interval) (SSet.opFunctor.map g)
      ((LeftExtensionCylinder.oppositePrismIso D).inv ≫ SSet.opFunctor.map (prismIn g))
      (SSet.opFunctor.map (sourceIn g)) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  refine ((isPushout g).map SSet.opFunctor).of_iso (Iso.refl _)
    (LeftExtensionCylinder.oppositePrismIso D) (Iso.refl _) (Iso.refl _) ?_
    (by simp) (by simp) (by simp)
  rw [Iso.refl_hom, Category.id_comp]
  exact opPrismIso_face D (0 : Fin 2)

private def oppositeCylinder : (oppositeCorrespondence (correspondence g)).Cylinder
    (oppositeCorrespondence (correspondence g)).sourceInclusion
    (SSet.opFunctor.map g ≫ (oppositeCorrespondence (correspondence g)).targetInclusion) where
  hom := (LeftExtensionCylinder.oppositePrismIso D).inv ≫ SSet.opFunctor.map (associatedRightCylinder g).hom
  over := by
    simp only [oppositeCorrespondence, oppositeIntervalProjection, Category.assoc,
      ← SSet.opFunctor.map_comp_assoc, (associatedRightCylinder g).over, ← opPrismIso_snd,
      Iso.inv_hom_id_assoc]
  atSource := by
    have hi := opPrismIso_face D (1 : Fin 2)
    change _ = IntervalCorrespondence.intervalFace D.op 0 at hi
    rw [← hi]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← SSet.opFunctor.map_comp,
      (associatedRightCylinder g).atTarget, oppositeCorrespondence_source]
  atTarget := by
    have hi := opPrismIso_face D (0 : Fin 2)
    change _ = IntervalCorrespondence.intervalFace D.op 1 at hi
    rw [← hi]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← SSet.opFunctor.map_comp,
      (associatedRightCylinder g).atSource, oppositeCorrespondence_target]

private theorem oppositeCylinder_cocartesian [C.Quasicategory] (y : D.op _⦋0⦌) :
    IsCocartesianEdge (oppositeCorrespondence (correspondence g)).projection
      (IntervalCorrespondence.intervalEdge y ≫ (oppositeCylinder g).hom) := by
  open LeanFormalizations.Quasicategories in
  let x : D _⦋0⦌ := SSet.opObjEquiv y
  have he : y = SSet.opObjEquiv.symm x := (Equiv.symm_apply_apply _ _).symm
  change IsCocartesianEdge (oppositeIntervalProjection (correspondence g).projection)
    (IntervalCorrespondence.intervalEdge y ≫ (LeftExtensionCylinder.oppositePrismIso D).inv ≫
      SSet.opFunctor.map (associatedRightCylinder g).hom)
  rw [he, ← opPrismIso_edge x]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h := (HigherToposTheory.isCartesianEdge_iff_isCocartesianEdge_op
    (correspondence g).projection _).1 (associatedRightCylinder_edge_isCartesian g x)
  rw [isCocartesianEdge_iff_shared, opEdgeMap_comp] at h
  rw [isCocartesianEdge_iff_shared]
  exact isCocartesianEdge_comp _ _ _ h
    (isCocartesianEdge_of_leftFibrations _ (rlp_of_isIso _ _) _)

/-- The actual comparison of the time-zero cylinder to the canonical Cartesian interval
correspondence is a categorical equivalence. -/
theorem categoricalEquivalences_comparison [C.Quasicategory] [D.Quasicategory] :
    categoricalEquivalences (comparison g) := by
  let M := correspondence g
  let N := oppositeCorrespondence M
  have hp : IsCocartesianFibration N.projection :=
    oppositeCorrespondence_cocartesian M (isCartesianFibration_correspondence g)
  obtain ⟨j, hj, _, hPrism, hTarget⟩ := N.exists_categoricalCylinderComparison hp
    (oppositeCylinder g) (oppositeCylinder_cocartesian g)
  let square := opposite_isPushout g
  let e := square.isoIsPushout _ _ (LeftExtensionCylinder.isPushout (SSet.opFunctor.map g))
  have hMap : e.hom ≫ j = SSet.opFunctor.map (comparison g) := by
    apply square.hom_ext
    · rw [← Category.assoc, IsPushout.inl_isoIsPushout_hom, hPrism]
      change _ = ((LeftExtensionCylinder.oppositePrismIso D).inv ≫ SSet.opFunctor.map (prismIn g)) ≫
        SSet.opFunctor.map (comparison g)
      simp only [oppositeCylinder, Category.assoc, ← SSet.opFunctor.map_comp, prismIn_comparison]
    · rw [← Category.assoc, IsPushout.inr_isoIsPushout_hom, hTarget]
      change _ = SSet.opFunctor.map (sourceIn g) ≫ SSet.opFunctor.map (comparison g)
      simp only [← SSet.opFunctor.map_comp, sourceIn_comparison, N, M,
        oppositeCorrespondence_target]
  apply (categoricalEquivalences_op_iff _).1
  exact hMap ▸ categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hj

end RightExtensionCylinder
end
end HigherToposTheory
