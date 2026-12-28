module

import all HigherToposTheory.Chapter7.VerdierMarkedComparison
import all HigherToposTheory.Chapter7.VerdierMarkedTarget

import all HigherToposTheory.Chapter7.HypercoverSplitVerdierCoefficients

/-! Read the original Verdier colimit leg at its actual strict marked path. -/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses LocalModelStructure SimplicialHomotopyGroup
open HypercoverFiniteRefinement

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev coefficient := originalVerdierCoefficient (J := J) M hMw dM K

private abbrev fixedPath {a : Index (ObjectClass.split J X)}
    (v : a.obj.left ⟶ (coefficient M hMw dM K).F)
    (p : BaseMap X (coefficient M hMw dM K).G _⦋0⦌) :=
  Edge (simplicialPresheafMappingVertexEquiv _ _ (v ≫ (coefficient M hMw dM K).η))
    (joinedPrismRestriction a p)

/-- Restrict the original DHI colimit leg back along the augmentation at a
strict mark. This recovers literal replacement followed by the restricted
path coordinates in the sealed Verdier assembly. -/
theorem splitVerdierPointedColimit_leg_restrict {a : Index (ObjectClass.split J X)} (n : ℕ)
    (v : a.obj.left ⟶ (coefficient M hMw dM K).F)
    (p : BaseMap X (coefficient M hMw dM K).G _⦋0⦌)
    (h : fixedPath M hMw dM K v p)
    (j : JoinedPrismMark a) (f : SphereMaps (n + 1) (mark j).hom.left v) :
    let F := coefficient M hMw dM K
    let d := pointPathVertex (SSet.yonedaEquiv.symm h.edge)
    map (simplicialPresheafMappingPrecomp F.G j.obj.left.obj.hom) (joinedPrismRestriction j.obj.left p) rfl
        ((splitVerdierPointedColimit M hMcof hMw dM K n v p h).cocone.ι.app (op j) (Quot.mk _ f)) =
      (markedLocalCoordinates (A := HypercoverIndex.ObjectClass.split J X) M hMcof hMw F.η v F.hG n p d
        (edgePathVertex_start h) (edgePathVertex_end h)).hom.app (op j) (Quot.mk _ (postSphere f F.η)) := by
  let F := coefficient (J := J) M hMw dM K
  let d := pointPathVertex (SSet.yonedaEquiv.symm h.edge)
  let aug (i : Index (ObjectClass.split J X)) := mappingAugmentation J M hMcof hMw F.hG i.property.1
  let := (aug a).1
  let := (aug j.obj.left).2.1
  let e := pointedAugEquiv (A := HypercoverIndex.ObjectClass.split J X) n p j.obj.left (aug j.obj.left).2.2
  let c := (markedLocalCoordinates (A := HypercoverIndex.ObjectClass.split J X) M hMcof hMw F.η v F.hG n p d
    (edgePathVertex_start h) (edgePathVertex_end h)).hom.app (op j) (Quot.mk _ (postSphere f F.η))
  have hleg : (splitVerdierPointedColimit M hMcof hMw dM K n v p h).cocone.ι.app
      (op j) (Quot.mk _ f) = e.symm c :=
    pointedMarkedLocalComparison_leg (A := HypercoverIndex.ObjectClass.split J X) M hMcof hMw F.η v F.hG n p d
      (edgePathVertex_start h) (edgePathVertex_end h) F.hη F.hF j f
  exact (congrArg e hleg).trans (e.apply_symm_apply c)

/-- The marked comparison uses the restriction of the one chosen strict path
at the original hypercover, with its literal replacement endpoints. -/
def originalVerdierMarkedTransport {a : Index (ObjectClass.split J X)} (n : ℕ)
    (v : a.obj.left ⟶ (coefficient M hMw dM K).F)
    (p : BaseMap X (coefficient M hMw dM K).G _⦋0⦌)
    (h : fixedPath M hMw dM K v p) (j : JoinedPrismMark a) :
    let F := coefficient M hMw dM K
    let Y := simplicialPresheafMappingSpace j.obj.left.obj.left F.G
    SimplicialHomotopyGroup Y (n + 1)
      (simplicialPresheafMappingVertexEquiv _ _ ((mark j).hom.left ≫ v ≫ F.η)) ≃
      SimplicialHomotopyGroup Y (n + 1) (joinedPrismRestriction j.obj.left p) := by
  let F := coefficient (J := J) M hMw dM K
  let d := pointPathVertex (SSet.yonedaEquiv.symm h.edge)
  let := (mappingAugmentation J M hMcof hMw F.hG j.obj.left.property.1).2.1
  exact groupTransportAlong n (markedPointPath (A := HypercoverIndex.ObjectClass.split J X) j d)
    (markedPointPath_initial (A := HypercoverIndex.ObjectClass.split J X) j (v ≫ F.η) d (edgePathVertex_start h)).symm
    (markedPointPath_global (A := HypercoverIndex.ObjectClass.split J X) j p d (edgePathVertex_end h)).symm

private theorem pointPathVertex_postcomp {Y Z : SSet.{u}} (d : (Δ[1] : SSet.{u}) ⟶ Y) (f : Y ⟶ Z) :
    pointPathVertex (d ≫ f) =
      ((ihom (Δ[1] : SSet.{u})).map f).app (op ⦋0⦌) (pointPathVertex d) := by
  rw [pointPathVertex, pointPathVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

set_option maxHeartbeats 140000 in
private theorem markedEdge_point {a : Index (ObjectClass.split J X)} {G : Cᵒᵖ ⥤ SSet.{u}}
    {x y : (simplicialPresheafMappingSpace a.obj.left G) _⦋0⦌}
    (h : Edge x y) (j : JoinedPrismMark a) :
    pointPathVertex (SSet.yonedaEquiv.symm
      (h.map (simplicialPresheafMappingPrecomp G (mark j).hom.left)).edge) =
      markedPointPath (A := HypercoverIndex.ObjectClass.split J X) j (pointPathVertex (SSet.yonedaEquiv.symm h.edge)) := by
  let f := simplicialPresheafMappingPrecomp G (mark j).hom.left
  have he : SSet.yonedaEquiv.symm (h.map f).edge = SSet.yonedaEquiv.symm h.edge ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  exact (congrArg pointPathVertex he).trans (pointPathVertex_postcomp _ f)

/-- The edge used at a strict mark is the original chosen path precomposed
with that mark. Its endpoints are the strict coefficient image and restriction
of the same global replacement point. -/
def originalVerdierMarkedEdge {a : Index (ObjectClass.split J X)}
    (v : a.obj.left ⟶ (coefficient M hMw dM K).F)
    (p : BaseMap X (coefficient M hMw dM K).G _⦋0⦌)
    (h : fixedPath M hMw dM K v p) (j : JoinedPrismMark a) :
    let F := coefficient M hMw dM K
    Edge (simplicialPresheafMappingVertexEquiv _ _ ((mark j).hom.left ≫ v ≫ F.η))
      (joinedPrismRestriction j.obj.left p) := by
  let F := coefficient (J := J) M hMw dM K
  let d := pointPathVertex (SSet.yonedaEquiv.symm h.edge)
  let r := h.map (simplicialPresheafMappingPrecomp F.G (mark j).hom.left)
  have he := markedEdge_point h j
  have h₀ := (edgePathVertex_start r).symm.trans
    ((congrArg (fun d' => pathEnd d' 0) he).trans
      (markedPointPath_initial (A := HypercoverIndex.ObjectClass.split J X) j (v ≫ F.η) d (edgePathVertex_start h)))
  have h₁ := (edgePathVertex_end r).symm.trans
    ((congrArg (fun d' => pathEnd d' 1) he).trans
      (markedPointPath_global (A := HypercoverIndex.ObjectClass.split J X) j p d (edgePathVertex_end h)))
  exact r.ofEq h₀ h₁

/-- The marked edge and the exact DHI path coordinate give the same based
transport at the marked stage. -/
theorem originalVerdierMarkedTransport_eq_edge {a : Index (ObjectClass.split J X)} (n : ℕ)
    (v : a.obj.left ⟶ (coefficient M hMw dM K).F)
    (p : BaseMap X (coefficient M hMw dM K).G _⦋0⦌)
    (h : fixedPath M hMw dM K v p) (j : JoinedPrismMark a) :
    let F := coefficient M hMw dM K
    letI := (mappingAugmentation J M hMcof hMw F.hG j.obj.left.property.1).2.1
    originalVerdierMarkedTransport M hMcof hMw dM K n v p h j =
      edgeGroupTransport n (originalVerdierMarkedEdge M hMw dM K v p h j) := by
  have he := markedEdge_point h j
  change pointPathVertex (SSet.yonedaEquiv.symm
    (originalVerdierMarkedEdge M hMw dM K v p h j).edge) = _ at he
  unfold originalVerdierMarkedTransport edgeGroupTransport
  simp only [he]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
