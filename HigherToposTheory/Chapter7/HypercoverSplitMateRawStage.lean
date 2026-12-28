module

import all HigherToposTheory.Chapter7.HypercoverSplitMateEvaluation
import all HigherToposTheory.Chapter7.HypercoverSplitReplacementChart
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverMappingTransformations
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter1.HomotopyGroupoids

/-! Read the stage homotopy and its inverse comparison path class from
the two specified faces of the actual Book localization tetrahedron. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalClosed MonoidalCategory
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero HypercoverIndex LocalModelStructure

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

private def specifiedTriangleMappingEdge {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {e : Edge x z} (T : Edge.CompStruct f g e) :
    let V := functorSimplicialSetVertexEquiv (spaces.vertexEquiv x).obj (spaces.vertexEquiv z).obj
    Edge (V.symm (spacesHom e).hom) (V.symm ((spacesHom f).hom ≫ (spacesHom g).hom)) := by
  let d := spacesHom e
  let c := spacesHom f ≫ spacesHom g
  let w := triangleMappingEdge T.simplex T.d₂ T.d₀ T.d₁
  exact Edge.mk w.val
    ((w.property.1.trans (kanPoint_eq_functionSpaceVertex d)).trans
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm)
    ((w.property.2.1.trans (kanPoint_eq_functionSpaceVertex c)).trans
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm)

/-- The specified triangle gives its long-Hom path from the direct edge
to the composite. This uses the same simplex as the source cone paths. -/
private def specifiedTriangleHomotopy {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {e : Edge x z} (T : Edge.CompStruct f g e) :
    SSet.Homotopy (spacesHom e).hom ((spacesHom f).hom ≫ (spacesHom g).hom) :=
  (functorSimplicialSetEdgeEquiv _ _) (specifiedTriangleMappingEdge T)

private theorem specifiedTriangleHomotopy_evaluation {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {e : Edge x z} (T : Edge.CompStruct f g e)
    (p : (spaces.vertexEquiv x).obj _⦋0⦌) :
    (SliceClassification.homEdge (specifiedTriangleHomotopy T) p).edge =
      (evalAtVertex p (spaces.vertexEquiv z).obj).app (op ⦋1⦌)
        (triangleMappingEdge T.simplex T.d₂ T.d₀ T.d₁).val := by
  have h := (edge_map_evalAtVertex (specifiedTriangleHomotopy T) p).symm
  refine h.trans ?_
  apply congrArg ((evalAtVertex p (spaces.vertexEquiv z).obj).app (op ⦋1⦌))
  change (((functorSimplicialSetEdgeEquiv _ _).symm
    ((functorSimplicialSetEdgeEquiv _ _) (specifiedTriangleMappingEdge T))).edge) = _
  rw [Equiv.symm_apply_apply]
  rfl

private abbrev evaluation {A B : SSet.{u}} (x : A _⦋0⦌) :=
  mapHomotopyCategory (evalAtVertex x B)

private theorem evalObject {A B : SSet.{u}} (x : A _⦋0⦌) (f : A ⟶ B) :
    (evaluation x (B := B)).obj (functorHomotopyObj f) = HomotopyCategory.mk (f.app (op ⦋0⦌) x) :=
  congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv f x)

private theorem evaluation_natTransHom {A B : SSet.{u}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    eqToHom (evalObject x f).symm ≫ (evaluation x).map (natTransHom H) ≫ eqToHom (evalObject x g) =
      homMk (SliceClassification.homEdge H x) := by
  change eqToHom (evalObject x f).symm ≫
    (evaluation x).map (homMk (natTransEdge H)) ≫ eqToHom (evalObject x g) = _
  have h : ((natTransEdge H).map (evalAtVertex x B)).edge = (SliceClassification.homEdge H x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, SliceClassification.homEdge_yoneda]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)) ≫ evalAtVertex x B = _
    rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]
  exact eqToHom_homMk_eqToHom _ _ h _ _

/-- The reverse composite exists as one Kan homotopy of the actual maps.
At every stage point its class cancels the two specified forward paths. -/
private theorem exists_inverseStageHomotopy {A B : SSet.{u}} [B.KanComplex]
    [((ihom A).obj B).KanComplex] {f g h : A ⟶ B}
    (H₀ : SSet.Homotopy f g) (H₁ : SSet.Homotopy g h) :
    ∃ H : SSet.Homotopy h f, ∀ x : A _⦋0⦌,
      homMk (SliceClassification.homEdge H x) ≫ homMk (SliceClassification.homEdge H₀ x) ≫
        homMk (SliceClassification.homEdge H₁ x) = 𝟙 _ := by
  let := homotopyCategory_isGroupoid_of_kanComplex (X := (ihom A).obj B)
  let a := natTransHom H₀ ≫ natTransHom H₁
  obtain ⟨H, hH⟩ := exists_natTransHom_eq (inv a)
  refine ⟨H, fun x => ?_⟩
  let E := evaluation x (B := B)
  have loop : E.map (natTransHom H) ≫ E.map (natTransHom H₀) ≫ E.map (natTransHom H₁) = 𝟙 _ := by
    rw [← E.map_comp, ← E.map_comp, hH]
    change E.map (inv a ≫ a) = _
    rw [IsIso.inv_hom_id, E.map_id]
  rw [← evaluation_natTransHom H x, ← evaluation_natTransHom H₀ x, ← evaluation_natTransHom H₁ x]
  calc
    _ = eqToHom (evalObject x h).symm ≫
        (E.map (natTransHom H) ≫ E.map (natTransHom H₀) ≫ E.map (natTransHom H₁)) ≫
          eqToHom (evalObject x h) := by simp [E, Category.assoc]
    _ = _ := by
      rw [loop]
      let P := evalObject x h
      change eqToHom P.symm ≫ 𝟙 _ ≫ eqToHom P = _
      rw [Category.id_comp, eqToHom_trans]
      rfl

/-- The evaluated middle face and the mate-augmentation face determine
the stage comparison homotopy with the specified inverse path class. -/
private theorem exists_stageHomotopy_of_faces {x y z w : spaces.{u} _⦋0⦌}
    {l : Edge x y} {m : Edge y z} {A : Edge z w} {r : Edge y w} {c : Edge x w}
    (f₀ : Edge.CompStruct m A r) (f₂ : Edge.CompStruct l r c) :
    ∃ H : SSet.Homotopy ((spacesHom l).hom ≫ (spacesHom m).hom ≫ (spacesHom A).hom)
        (spacesHom c).hom,
      ∀ p : (spaces.vertexEquiv x).obj _⦋0⦌,
        homMk (SliceClassification.homEdge H p) ≫
          homMk (SliceClassification.homEdge (specifiedTriangleHomotopy f₂) p) ≫
          homMk (SliceClassification.homEdge (specifiedTriangleHomotopy f₀)
            ((spacesHom l).hom.app (op ⦋0⦌) p)) = 𝟙 _ := by
  let := (spaces.vertexEquiv w).property
  let : ((ihom (spaces.vertexEquiv x).obj).obj (spaces.vertexEquiv w).obj).KanComplex :=
    KanCat.kanComplex_sHom (spaces.vertexEquiv x) (spaces.vertexEquiv w)
  obtain ⟨H, hH⟩ := exists_inverseStageHomotopy (specifiedTriangleHomotopy f₂)
    (SliceClassification.homotopyPrecomp (spacesHom l).hom (specifiedTriangleHomotopy f₀))
  refine ⟨H, fun p => ?_⟩
  have h := hH p
  rw [SliceClassification.homEdge_homotopyPrecomp] at h
  exact h

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private def homotopyPrecompOfEq {U V W : SSet.{u + 1}} (c : U ⟶ V)
    {f g : V ⟶ W} {f' g' : U ⟶ W} (h₀ : c ≫ f = f') (h₁ : c ≫ g = g')
    (H : SSet.Homotopy f g) : SSet.Homotopy f' g' where
  h := (c ▷ Δ[1]) ≫ H.h
  h₀ := by
    change SSet.ι₀ ≫ _ = f'
    rw [SSet.ι₀_comp_assoc, H.h₀, h₀]
  h₁ := by
    change SSet.ι₁ ≫ _ = g'
    rw [SSet.ι₁_comp_assoc, H.h₁, h₁]
  rel := ((SSet.Subcomplex.isInitialBot (X := U)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u + 1}))).hom_ext _ _

set_option maxHeartbeats 800000 in
/-- The two specified stage faces give a raw comparison with the same
whole cylinder after precomposition with the literal original raw chart. -/
theorem exists_splitMateRawStageHomotopy
    (a : Index (ObjectClass.split J X))
    {r : Edge (originalComparisonSource (J := J) (X := X) K)
      (spacesValueUniverseLift.{u}.app (op ⦋0⦌)
        (ULift.up ((localDiagram M dM K).app (op ⦋0⦌) (stageVertex a))))}
    (f₀ : Edge.CompStruct (fullColimitComparison M dM hMcof hMw K) (originalStageAugmentation M dM K a) r)
    (f₂ : Edge.CompStruct (originalComponentLeg K a) r (originalStageCoefficient M dM K a)) :
    let m := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K
    let c := rawToStage (largeStrictDiagram_stage K a)
    let l := (spacesHom (originalComponentLeg K a)).hom
    let A := (spacesHom (originalStageAugmentation M dM K a)).hom
    ∃ H : SSet.Homotopy ((c ≫ l) ≫ (spacesHom m).hom ≫ A)
        (L.map (simplicialPresheafMappingPostcomp a.obj.left (coefficientUnit M dM K.obj)) ≫ rawLocalStage M dM K a),
      ∃ H' : SSet.Homotopy
          ((spacesHom (originalComponentLeg K a)).hom ≫ (spacesHom m).hom ≫
            (spacesHom (originalStageAugmentation M dM K a)).hom)
          (spacesHom (originalStageCoefficient M dM K a)).hom,
        H.h = (rawToStage (largeStrictDiagram_stage K a) ▷ Δ[1]) ≫ H'.h ∧
        ∀ p : (spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a))).obj _⦋0⦌,
          homMk (SliceClassification.homEdge H' p) ≫
            homMk (SliceClassification.homEdge (specifiedTriangleHomotopy f₂) p) ≫
            homMk (SliceClassification.homEdge (specifiedTriangleHomotopy f₀)
              ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) p)) = 𝟙 _ := by
  let m := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K
  let c := rawToStage (largeStrictDiagram_stage K a)
  let l := (spacesHom (originalComponentLeg K a)).hom
  let A := (spacesHom (originalStageAugmentation M dM K a)).hom
  obtain ⟨H, hH⟩ := exists_stageHomotopy_of_faces f₀ f₂
  have h₀ : c ≫ l ≫ (spacesHom m).hom ≫ A = (c ≫ l) ≫ (spacesHom m).hom ≫ A :=
    (Category.assoc _ _ _).symm
  have h₁ : c ≫ (spacesHom (originalStageCoefficient M dM K a)).hom =
      L.map (simplicialPresheafMappingPostcomp a.obj.left (coefficientUnit M dM K.obj)) ≫ rawLocalStage M dM K a :=
    originalStageCoefficient_raw M dM K a
  exact ⟨homotopyPrecompOfEq c h₀ h₁ H, H, rfl, hH⟩


end

end HigherToposTheory.HoyoisEquivalenceRecognition
