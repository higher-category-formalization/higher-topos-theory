module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierSpherePostcomposition
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceStageGroups

/-! The original DHI marked colimit leg agrees, after restriction, with
postcomposition on literal based spheres followed by the literal path. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup
open LocalModelStructure HypercoverFiniteRefinement

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev F := originalVerdierCoefficient (J := J) M hMw dM K

/-- The original coefficient complex at a literal split hypercover is Kan by
the sealed enriched colimit–constant adjunction. -/
theorem originalMarkedSource_kan (a : Index (ObjectClass.split J X)) :
    (simplicialPresheafMappingSpace a.obj.left (F M hMw dM K).F).KanComplex := by
  let := K.property
  exact HypercoverColimit.kanComplex_constColimitMappingSpace a.obj.left K.obj

private theorem transport_start_cast {A B : SSet.{u}} [B.KanComplex] (n : ℕ)
    (k : A ⟶ B) {x : A _⦋0⦌} {y z : B _⦋0⦌} (hy : k.app (op ⦋0⦌) x = y)
    (e : Edge y z) (c : SimplicialHomotopyGroup A (n + 1) x) :
    edgeGroupTransport n (e.ofEq hy.symm rfl) (map k _ rfl c) =
      edgeGroupTransport n e (map k y hy c) := by
  cases hy
  rfl

/-- At the literal coefficient image, the actual marked edge starts at the
vertex used by the based map of the raw simplicial complexes. -/
def originalMarkedCoefficientEdge {a : Index (ObjectClass.split J X)}
    (v : a.obj.left ⟶ (F M hMw dM K).F) (p : BaseMap X (F M hMw dM K).G _⦋0⦌)
    (h : Edge (simplicialPresheafMappingVertexEquiv _ _ (v ≫ (F M hMw dM K).η))
      (joinedPrismRestriction a p)) (j : JoinedPrismMark a) :
    let F := F M hMw dM K
    Edge ((simplicialPresheafMappingPostcomp j.obj.left.obj.left F.η).app (op ⦋0⦌)
      (simplicialPresheafMappingVertexEquiv _ _ ((mark j).hom.left ≫ v)))
      (joinedPrismRestriction j.obj.left p) :=
  (originalVerdierMarkedEdge M hMw dM K v p h j).ofEq
    (coefficientVertex (mark j) v (F M hMw dM K).η).symm rfl

/-- For the original DHI leg, its actual restriction is the strict image of
the literal sphere transported along the original marked path. -/
theorem splitVerdierPointedColimit_strictSphere {a : Index (ObjectClass.split J X)} (n : ℕ)
    (v : a.obj.left ⟶ (F M hMw dM K).F) (p : BaseMap X (F M hMw dM K).G _⦋0⦌)
    (h : Edge (simplicialPresheafMappingVertexEquiv _ _ (v ≫ (F M hMw dM K).η))
      (joinedPrismRestriction a p)) (j : JoinedPrismMark a) (f : SphereMaps (n + 1) (mark j).hom.left v) :
    let F := F M hMw dM K
    letI := originalMarkedSource_kan M hMw dM K j.obj.left
    letI := (mappingAugmentation J M hMcof hMw F.hG j.obj.left.property.1).2.1
    edgeGroupTransport n (originalMarkedCoefficientEdge M hMw dM K v p h j)
      (map (simplicialPresheafMappingPostcomp j.obj.left.obj.left F.η) _ rfl
        (sphereClassesEquivHomotopyGroup (mark j).hom.left v (Quot.mk _ f))) =
      map (simplicialPresheafMappingPrecomp F.G j.obj.left.obj.hom) (joinedPrismRestriction j.obj.left p) rfl
        ((splitVerdierPointedColimit M hMcof hMw dM K n v p h).cocone.ι.app (op j) (Quot.mk _ f)) := by
  let F := F M hMw dM K
  let := originalMarkedSource_kan M hMw dM K j.obj.left
  let := (mappingAugmentation J M hMcof hMw F.hG j.obj.left.property.1).2.1
  let e := originalVerdierMarkedEdge M hMw dM K v p h j
  let P := simplicialPresheafMappingPostcomp j.obj.left.obj.left F.η
  let c := sphereClassesEquivHomotopyGroup (mark j).hom.left v (Quot.mk _ f)
  let hV := coefficientVertex (mark j) v F.η
  let D := pointPathVertex (SSet.yonedaEquiv.symm h.edge)
  let w := sphereClassesEquivHomotopyGroup (mark j).hom.left (v ≫ F.η) (Quot.mk _ (postSphere f F.η))
  have h₁ := transport_start_cast n P hV e c
  have h₂ : w = map P _ hV c := sphereClasses_postSphere (mark j) v F.η f
  have h₃ := congrArg (fun e : _ ≃ _ => e w)
    (originalVerdierMarkedTransport_eq_edge M hMcof hMw dM K n v p h j)
  have h₄ := markedLocalCoordinates_transport M hMcof hMw F.η v F.hG n p D
    (edgePathVertex_start h) (edgePathVertex_end h) j (Quot.mk _ (postSphere f F.η))
  have h₅ := splitVerdierPointedColimit_leg_restrict M hMcof hMw dM K n v p h j f
  exact h₁.trans ((congrArg (edgeGroupTransport n e) h₂.symm).trans
    (h₃.symm.trans (h₄.symm.trans h₅.symm)))

end

end HigherToposTheory.HoyoisEquivalenceRecognition
