module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMarkedSphereReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierApexPathReadback

/-! Assemble the same source and target basepoint paths across all strict
marks of one original hypercover. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup LocalModelStructure

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev F := originalVerdierCoefficient (J := J) M hMw dM K
private abbrev L := SSet.uliftFunctor.{u + 1, u}

variable {U V : spaces.{u + 1} _⦋0⦌} (m : Edge U V)
  (z : (spaces.vertexEquiv U).obj _⦋0⦌) (n : ℕ)

/-- The comparison needed on the actual marked cone. It uses one global chart
and one global target path. The source chart must recover every literal
marked sphere by the original stage map and the specified source path. -/
structure OriginalMarkedApexReadback where
  cover : Index (ObjectClass.split J X)
  point : cover.obj.left ⟶ (F M hMw dM K).F
  globalPoint : (BaseMap X (F M hMw dM K).G) _⦋0⦌
  strictPath : Edge (simplicialPresheafMappingVertexEquiv _ _ (point ≫ (F M hMw dM K).η))
    (joinedPrismRestriction cover globalPoint)
  globalChart : L.obj (BaseMap X (F M hMw dM K).G) ⟶ (spaces.vertexEquiv V).obj
  globalEquivalence : HasSimplicialHomotopyInverse globalChart
  targetPath : Edge (globalChart.app (op ⦋0⦌) (ULift.up globalPoint))
    ((spacesHom m).hom.app (op ⦋0⦌) z)
  stage (j : JoinedPrismMark cover) : RawVerdierStage j.obj.left (F M hMw dM K).η m
  global_eq (j : JoinedPrismMark cover) : (stage j).globalChart = globalChart
  comparison (j : JoinedPrismMark cover) : SSet.Homotopy
    ((stage j).sourceLeg ≫ (spacesHom m).hom ≫ (stage j).augmentation)
    (L.map (simplicialPresheafMappingPostcomp j.obj.left.obj.left (F M hMw dM K).η) ≫
      (stage j).localChart)
  paths (j : JoinedPrismMark cover) :
    MarkedApexPaths (stage j)
      (simplicialPresheafMappingVertexEquiv _ _ ((mark j).hom.left ≫ point)) globalPoint
      (originalMarkedCoefficientEdge M hMw dM K point globalPoint strictPath j) (comparison j)
      (targetPath.ofEq (congrArg (fun k => k.app (op ⦋0⦌) (ULift.up globalPoint)) (global_eq j)).symm rfl)
  source :
    (splitVerdierPointedColimit M hMcof hMw dM K n point globalPoint strictPath).cocone.pt ≃
      SimplicialHomotopyGroup (spaces.vertexEquiv U).obj (n + 1) z
  source_leg (j : JoinedPrismMark cover) (c : SphereMaps (n + 1) (mark j).hom.left point) :
    letI := (spaces.vertexEquiv U).property
    letI := originalMarkedSource_kan M hMw dM K j.obj.left
    source ((splitVerdierPointedColimit M hMcof hMw dM K n point globalPoint strictPath).cocone.ι.app
      (op j) (Quot.mk _ c)) =
      edgeGroupTransport n (paths j).source (map (stage j).sourceLeg _ rfl
        (uliftMap _ _ _ (sphereClassesEquivHomotopyGroup (mark j).hom.left point (Quot.mk _ c))))

private theorem groupTransport_globalChart_eq {A Y : SSet.{u}} [Y.KanComplex]
    {f g : A ⟶ Y} (h : f = g) (x : A _⦋0⦌) {y : Y _⦋0⦌}
    (t : Edge (g.app (op ⦋0⦌) x) y) (n : ℕ) (d : SimplicialHomotopyGroup A (n + 1) x) :
    edgeGroupTransport n (t.ofEq (congrArg (fun k => k.app (op ⦋0⦌) x) h).symm rfl)
      (map f _ rfl d) = edgeGroupTransport n t (map g _ rfl d) := by
  cases h
  rfl

/-- The original strict DHI comparison and the common apex paths give
bijectivity of the actual based group map. -/
theorem originalBasedMap_bijective_of_markedApexPaths
    (R : OriginalMarkedApexReadback (X := X) M hMcof hMw dM K m z n) :
    Function.Bijective (map (n := n + 1) (x := z) (spacesHom m).hom _ rfl) := by
  let := (spaces.vertexEquiv U).property
  let := (spaces.vertexEquiv V).property
  let hKan := (mappingAugmentation J M hMcof hMw (F M hMw dM K).hG R.cover.property.1).1
  let : (BaseMap X (F M hMw dM K).G).KanComplex := hKan
  let : (L.obj (BaseMap X (F M hMw dM K).G)).KanComplex := (kanComplex_ulift_iff _).2 hKan
  let O := splitVerdierPointedColimit M hMcof hMw dM K n R.point R.globalPoint R.strictPath
  let E := (Equiv.ofBijective (uliftMap _ (n + 1) R.globalPoint)
    (bijective_uliftMap _ _ _)).trans
    ((Equiv.ofBijective (map R.globalChart _ rfl)
      (map_bijective_of_hasSimplicialHomotopyInverse R.globalEquivalence _ rfl)).trans
      (edgeGroupTransport n R.targetPath))
  suffices h : map (n := n + 1) (x := z) (spacesHom m).hom _ rfl = E ∘ R.source.symm by
    rw [h]
    exact E.bijective.comp R.source.symm.bijective
  funext c
  obtain ⟨w, rfl⟩ := R.source.surjective c
  obtain ⟨j, u, rfl⟩ := Limits.Types.jointly_surjective_of_isColimit O.isColimit w
  obtain ⟨c, rfl⟩ := Quot.mk_surjective u
  let := (mappingAugmentation J M hMcof hMw (F M hMw dM K).hG j.unop.obj.left.property.1).2.1
  let := originalMarkedSource_kan M hMw dM K j.unop.obj.left
  let d := O.cocone.ι.app j (Quot.mk _ c)
  have hLeg := R.source_leg j.unop c
  change map (spacesHom m).hom _ rfl (R.source d) = E (R.source.symm (R.source d))
  rw [Equiv.symm_apply_apply]
  have hSmall := splitVerdierPointedColimit_strictSphere M hMcof hMw dM K n R.point R.globalPoint
    R.strictPath j.unop c
  have hApex := rawStage_groupReadback_at_apex (R.stage j.unop) _ R.globalPoint
    (originalMarkedCoefficientEdge M hMw dM K R.point R.globalPoint R.strictPath j.unop)
    (R.comparison j.unop) _ (R.paths j.unop) n
    (sphereClassesEquivHomotopyGroup (mark j.unop).hom.left R.point (Quot.mk _ c)) d hSmall
  exact (congrArg (map (spacesHom m).hom _ rfl) hLeg).trans
    (hApex.trans (groupTransport_globalChart_eq (R.global_eq j.unop)
      (ULift.up R.globalPoint) R.targetPath n (uliftMap _ _ _ d)))

end

end HigherToposTheory.HoyoisEquivalenceRecognition
