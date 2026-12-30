module

public import HigherToposTheory.Chapter6.ConnectivityUniverseLift
public import Examples.RealizationConnectivitySpaces

/-!
# Moving arrows under ambient universe change

Test the point slice on the walking isomorphism, and apply the connectivity
comparison to the realization maps in the original category of small spaces.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u v

namespace HigherToposTheory.IndAmbient

noncomputable section

/-- A moving test: the walking isomorphism still has distinct endpoints, and its
lift represents a final object of the point slice (the `-2` test). -/
theorem lift_walkingIso :
    (ULift.up.{v} coherentIso.x₀.{u} ≠ ULift.up coherentIso.x₁) ∧
    IsTruncatedObject (-2) (overcategoryVertex (liftEdge.{u,v} coherentIso.hom)) ∧
    (liftPointSliceIso.{u,v} coherentIso.x₁).hom.app (op ⦋0⦌)
        (ULift.up (overcategoryVertex coherentIso.hom)) =
      overcategoryVertex (liftEdge.{u,v} coherentIso.hom) := by
  let : (lift.{u,v}.obj coherentIso.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  refine ⟨fun h ↦ coherentIso_x₀_ne_x₁ (ULift.up.inj h), ?_, liftPointSliceIso_overcategoryVertex _⟩
  apply (isTruncatedMorphism_iff_isTruncatedObject_overcategory _ (liftEdge.{u,v} coherentIso.hom)).1
  apply (isTruncatedMorphism_liftEdge_iff.{u,v} _ coherentIso.hom).2
  exact (isTruncatedMorphism_neg_two_iff_isIso _).2
    ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩)

/-- A moving Čech resolution: the actual walking isomorphism lifts to a
zero-connective edge with distinct endpoints. -/
theorem isNConnective_lift_walkingIso :
    (ULift.up.{v} coherentIso.x₀.{u} ≠ ULift.up coherentIso.x₁) ∧
      IsNConnective 0 (liftEdge.{u,v} coherentIso.hom) := by
  refine ⟨lift_walkingIso.1, (isNConnective_liftEdge_iff 0 _).2 ?_⟩
  exact (isNConnective_zero_iff _).2 (isEffectiveEpimorphism_of_isIso _
    ((isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩))

end

end HigherToposTheory.IndAmbient

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

open BisimplicialDiagonal RealizationConnectivity IndAmbient
open scoped SSet.modelCategoryQuillen

attribute [local instance] coherentIso_kanComplex realizationRowsKan

/-- The lifted inclusion is zero-connective, although the original replacement
map is not a weak equivalence. -/
theorem lift_realization_inclusion :
    IsNConnective 0 (liftEdge.{u+1,v} (realizationEdge (diagramMap coherentIso.{u}))) ∧
    ¬ simplicialGeometricWeakEquivalences
      (kanReplacementFunctor.map (realizationMap (diagramMap coherentIso.{u}))) :=
  ⟨(isNConnective_liftEdge_iff 0 _).2 realization_inclusion_connective,
    realization_inclusion_not_weak⟩

/-- The realization transposition moves every vertex. Its prescribed lifted
arrow is connective in every finite degree. -/
theorem lift_realization_swap (n : ℕ) :
    (∀ x, (realizationMap swapRows.{u}).app (op ⦋0⦌) x ≠ x) ∧
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ)))
      (liftEdge.{u+1,v} (spacesEdge (realizationMap swapRows.{u}))) :=
  ⟨realization_swap_moves, (isNConnective_liftEdge_iff _ _).2 (realization_swap_connective n)⟩

end HigherToposTheory.SpacesSliceMapping.VertexExample
