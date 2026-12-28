module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedStrictTransformationPrism
import all HigherToposTheory.Chapter7.HypercoverSplitMate.StrictTransformationPrism
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor
import all HigherToposTheory.Chapter5.StronglySaturatedUniversePreimage

/-! The actual lifted coefficient and augmentation prisms have strict
triangles on the literal original refinement. -/

open CategoryTheory Opposite SSet MonoidalCategory
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero HypercoverIndex LocalModelStructure
open StronglySaturatedUniversePreimage CoherentHypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

private abbrev L := SSet.uliftFunctor.{u + 2, u + 1}

private theorem liftRefinementPrismTriangle {I : SSet.{u + 1}} (e : (Δ[1] : SSet.{u + 1}) ⟶ I)
    (k : Fin 2) :
    prismSimplex k ≫ (((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map e) ▷ Δ[1]) ≫
      (AdjunctionUniverseLift.uliftIntervalProdIso.{u + 1, u + 2} I).hom =
        (uliftStdIso.{u + 1, u + 2} ⦋2⦌).inv ≫ L.map (prismSimplex k ≫ (e ▷ Δ[1])) := by
  have h :
      (((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map e) ▷ Δ[1]) ≫
        (AdjunctionUniverseLift.uliftIntervalProdIso.{u + 1, u + 2} I).hom =
      liftedIntervalProduct.{u + 1, u + 2} ≫ L.map (e ▷ Δ[1]) := by
    let inv₁ := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
    have ht : ((inv₁ ≫ L.map e) ▷ Δ[1]) ≫ (𝟙 (L.obj I) ⊗ₘ inv₁) =
        (inv₁ ⊗ₘ inv₁) ≫ (L.map e ▷ L.obj (Δ[1] : SSet.{u + 1})) := by
      rw [id_tensorHom, ← tensorHom_def, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rw [AdjunctionUniverseLift.uliftIntervalProdIso, Iso.trans_hom, asIso_hom,
      tensorIso_hom, Iso.refl_hom, Iso.symm_hom, ← Category.assoc, ht, Category.assoc,
      Functor.LaxMonoidal.μ_natural_left, liftedIntervalProduct, Category.assoc]
  rw [h, ← Category.assoc, liftedSquareTriangle, uliftStdMapEquiv_apply, Category.assoc, ← L.map_comp]

private theorem liftedStrictPrismTriangle {I : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ I) (k : Fin 2) {F G : I ⟶ spaces.{u}}
    (H : SSet.Homotopy F G) (c : ComposableArrows KanCat.{u} 2)
    (hc : SSet.yonedaEquiv (prismSimplex k ≫ (e ▷ Δ[1]) ≫ H.h) =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) c) :
    ∃ d : ComposableArrows KanCat.{u + 1} 2,
    SSet.yonedaEquiv (prismSimplex k ≫ (((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map e) ▷ Δ[1]) ≫
      (liftComparisonHomotopy H).h) = (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋2⦌) d := by
  refine ⟨c ⋙ HigherToposTheory.HoyoisEquivalenceRecognition.G.{u} ⋙ K.{u}, ?_⟩
  change SSet.yonedaEquiv (prismSimplex k ≫ _ ≫
    (AdjunctionUniverseLift.uliftIntervalProdIso.{u + 1, u + 2} I).hom ≫
    L.map H.h ≫ spacesValueUniverseLift.{u}) = _
  rw [← Category.assoc, ← Category.assoc, Category.assoc (prismSimplex k),
    liftRefinementPrismTriangle, Category.assoc ((uliftStdIso ⦋2⦌).inv), ← L.map_comp_assoc,
    ← Category.assoc, SSet.yonedaEquiv_comp]
  have h :
      SSet.yonedaEquiv ((uliftStdIso.{u + 1, u + 2} ⦋2⦌).inv ≫ L.map
        ((prismSimplex k ≫ (e ▷ Δ[1])) ≫ H.h)) =
      ULift.up (SSet.yonedaEquiv (prismSimplex k ≫ (e ▷ Δ[1]) ≫ H.h)) := by
    rw [Category.assoc]
    with_unfolding_all rfl
  rw [h, hc]
  exact spacesValueUniverseLift_strict c

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private theorem literalRefinementEdge_ulift {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map (SSet.yonedaEquiv.symm (literalRefinementEdge r).edge) =
      SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} (literalRefinementEdge r)).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (literalRefinementEdge r).edge)) = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem originalAugmentationPrism_strict {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (k : Fin 2) :
    ∃ d : ComposableArrows KanCat.{u + 1} 2,
      SSet.yonedaEquiv (prismSimplex k ≫
        (SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} (literalRefinementEdge r)).edge ▷ Δ[1]) ≫
          (liftComparisonHomotopy (augmentationHomotopy M dM K)).h) =
        (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋2⦌) d := by
  let e := SSet.yonedaEquiv.symm (literalRefinementEdge r).edge
  let P := localCoefficient M dM K.obj
  obtain ⟨c, hc⟩ := coherentTransformation_refinementTriangle_strict
    (augmentationTransformation (A := ObjectClass.split J X) P) (e ≫ oppositeChart) k
  rw [← literalRefinementEdge_ulift]
  apply liftedStrictPrismTriangle e k (augmentationHomotopy M dM K) c
  change SSet.yonedaEquiv (prismSimplex k ≫ (e ▷ Δ[1]) ≫ coherentAugmentation (J := J) (X := X) P) = _
  rw [coherentAugmentation, ← comp_whiskerRight_assoc]
  exact hc

private theorem originalCoefficientPrism_strict {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (k : Fin 2) :
    ∃ d : ComposableArrows KanCat.{u + 1} 2,
      SSet.yonedaEquiv (prismSimplex k ≫
        (SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} (literalRefinementEdge r)).edge ▷ Δ[1]) ≫
          (liftComparisonHomotopy (coefficientHomotopy M dM K)).h) =
        (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋2⦌) d := by
  let e := SSet.yonedaEquiv.symm (literalRefinementEdge r).edge
  let η := coefficientUnit M dM K.obj
  obtain ⟨c, hc⟩ := coherentTransformation_refinementTriangle_strict
    (coefficientTransformation (A := ObjectClass.split J X) η) (e ≫ oppositeChart) k
  rw [← literalRefinementEdge_ulift]
  apply liftedStrictPrismTriangle e k (coefficientHomotopy M dM K) c
  change SSet.yonedaEquiv (prismSimplex k ≫ (e ▷ Δ[1]) ≫ coherentCoefficient (J := J) (X := X) η) = _
  rw [coherentCoefficient, ← comp_whiskerRight_assoc]
  exact hc

end

end HigherToposTheory.HoyoisEquivalenceRecognition
