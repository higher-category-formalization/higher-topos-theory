module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierMarkedLegReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierLiftedSphereReadback

/-! The strict sphere quotient at an actual acyclic mark uses the based
postcomposition map of the same raw Kan mapping complexes. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup
open LocalModelStructure HypercoverFiniteRefinement

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {a V : Index (ObjectClass.split J X)} {F G : Cᵒᵖ ⥤ SSet.{u}}

theorem coefficientVertex (q : a ⟶ V) (v : V.obj.left ⟶ F) (η : F ⟶ G) :
    (simplicialPresheafMappingPostcomp a.obj.left η).app (op ⦋0⦌)
      (simplicialPresheafMappingVertexEquiv _ _ (q.hom.left ≫ v)) =
    simplicialPresheafMappingVertexEquiv _ _ (q.hom.left ≫ v ≫ η) := by
  simp only [simplicialPresheafMappingVertexEquiv_apply]
  change (presheafTensorFst a.obj.left Δ[0] ≫ q.hom.left ≫ v) ≫ η =
    presheafTensorFst a.obj.left Δ[0] ≫ q.hom.left ≫ v ≫ η
  simp only [Category.assoc]

/-- The strict replacement of a representative sphere gives the based map
induced by the coefficient unit through the literal sphere coordinates. -/
theorem sphereClasses_postSphere
    [(simplicialPresheafMappingSpace a.obj.left F).KanComplex]
    [(simplicialPresheafMappingSpace a.obj.left G).KanComplex]
    {n : ℕ} (q : a ⟶ V) (v : V.obj.left ⟶ F) (η : F ⟶ G) (f : SphereMaps n q.hom.left v) :
    sphereClassesEquivHomotopyGroup q.hom.left (v ≫ η) (Quot.mk _ (postSphere f η)) =
      map (simplicialPresheafMappingPostcomp a.obj.left η) _ (coefficientVertex q v η)
        (sphereClassesEquivHomotopyGroup q.hom.left v (Quot.mk _ f)) := by
  simp only [sphereClassesEquivHomotopyGroup, Equiv.coe_fn_mk, map_mk]
  apply congrArg SimplicialHomotopyGroup.mk
  apply RelativeMorphism.ext
  rfl

/-- The marked local coordinate is the original based sphere class followed
by the restricted path transport with the two specified endpoints. -/
theorem markedLocalCoordinates_transport
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (η : F ⟶ G) (v : V.obj.left ⟶ F) (hG : letI := M; IsFibrant G)
    (n : ℕ) (p : BaseMap X G _⦋0⦌)
    (d : ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌)
    (h₀ : pathEnd d 0 = simplicialPresheafMappingVertexEquiv _ _ (v ≫ η))
    (h₁ : pathEnd d 1 = joinedPrismRestriction V p)
    (j : JoinedPrismMark V) (c : SphereClasses (n + 1) (mark j).hom.left (v ≫ η)) :
    letI := (mappingAugmentation J M hMcof hMw hG j.obj.left.property.1).2.1
    (markedLocalCoordinates (A := HypercoverIndex.ObjectClass.split J X) M hMcof hMw η v hG n p d h₀ h₁).hom.app (op j) c =
      groupTransportAlong n (markedPointPath (A := HypercoverIndex.ObjectClass.split J X) j d)
        (markedPointPath_initial (A := HypercoverIndex.ObjectClass.split J X) j (v ≫ η) d h₀).symm
        (markedPointPath_global (A := HypercoverIndex.ObjectClass.split J X) j p d h₁).symm
        (sphereClassesEquivHomotopyGroup (mark j).hom.left (v ≫ η) c) := by
  rfl

end

end HigherToposTheory.HoyoisEquivalenceRecognition
