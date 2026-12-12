import HigherToposTheory

/-! Ordered endpoints, the nonconsecutive edge and first-block restriction. -/

open CategoryTheory Opposite HigherToposTheory SSet LeanFormalizations
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

noncomputable section
namespace RightMappingTests

-- Both instances use the actual enriched functors and their strict composition.
example : (inferInstance : Category.{u} SmallSimplicialCategory.{u}) =
    enrichedFunctorCategory := rfl

example : simplicialCategoryObjects.{u} = objects := rfl

example {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    realizedHomMap coherentRealization coherentRealizationObjectsIso f (x := x) (y := y) rfl rfl =
      homMap (coherentRealization.map f)
        (vertex_map coherentRealization coherentRealizationObjectsIso f x)
        (vertex_map coherentRealization coherentRealizationObjectsIso f y) := rfl

private def x : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private def y : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private def edge : (Δ[1] : SSet.{u}) ⟶ Δ[2] := stdSimplex.δ 1

private def forward : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y :=
  (rightMappingSpaceStdSimplexEquiv x y 0).symm
    ⟨𝟙 _, (Category.comp_id _).trans
      ((congrArg (stdSimplex.{u}.map) (show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ =
        SimplexCategory.δ (1 : Fin 2) by
          apply SimplexCategory.Hom.ext_zero_left
          rfl)).trans stdSimplex.δ_one_eq_const),
      (Category.comp_id _).trans
      ((congrArg (stdSimplex.{u}.map) (show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ =
        SimplexCategory.δ (0 : Fin 2) by
          apply SimplexCategory.Hom.ext_zero_left
          rfl)).trans stdSimplex.δ_zero_eq_const)⟩

example : (rightMappingSpaceStdSimplexEquiv x y 0 forward.{u}).val = 𝟙 _ := by
  rw [forward, Equiv.apply_symm_apply]

example : (rightMappingMarkedMap x y forward.{u}).app (op ⦋0⦌) (source ⦋0⦌) =
    stdSimplex.obj₀Equiv.symm 0 :=
  rightMappingMarkedMap_source x y forward

example : (rightMappingMarkedMap x y forward.{u}).app (op ⦋0⦌) (target ⦋0⦌) =
    stdSimplex.obj₀Equiv.symm 1 :=
  rightMappingMarkedMap_target x y forward

private def imageEdge : (Δ[0] : SSet.{u}) ⟶
    rightMappingSpace (edge.app (op ⦋0⦌) x) (edge.app (op ⦋0⦌) y) :=
  forward ≫ rightMappingSpaceMap edge x y

example : (rightMappingMarkedMap _ _ imageEdge.{u}).app (op ⦋0⦌) (source ⦋0⦌) =
    stdSimplex.obj₀Equiv.symm 0 :=
  (rightMappingMarkedMap_source _ _ imageEdge).trans rfl

example : (rightMappingMarkedMap _ _ imageEdge.{u}).app (op ⦋0⦌) (target ⦋0⦌) =
    stdSimplex.obj₀Equiv.symm 2 :=
  (rightMappingMarkedMap_target _ _ imageEdge).trans rfl

example : (Quasicategories.rightMappingRealizationStdSimplexIso
    coherentRealization coherentRealizationObjectsIso).inv.app ⦋0⦌ ≫
    rightMappingRealization.map forward.{u} ≫ rightMappingComparison x y =
    realizedHomMap coherentRealization coherentRealizationObjectsIso (rightMappingMarkedMap x y forward)
      (rightMappingMarkedMap_source x y forward) (rightMappingMarkedMap_target x y forward) :=
  rightMappingComparison_generator x y forward

example : rightMappingRealization.map (rightMappingSpaceMap edge.{u} x y) ≫
    rightMappingComparison (edge.app (op ⦋0⦌) x) (edge.app (op ⦋0⦌) y) =
    rightMappingComparison x y ≫ realizedHomMap coherentRealization
      coherentRealizationObjectsIso edge (x := x) (y := y) rfl rfl :=
  rightMappingComparison_naturality edge x y

example {X : SSet.{u}} (a b : X _⦋0⦌) (g : Δ[2] ⟶ rightMappingSpace a b) :
    rightMappingMarkedMap a b (stdSimplex.δ (1 : Fin 3) ≫ g) =
      Quasicategories.rightMappingWeight.map (SimplexCategory.δ 1) ≫ rightMappingMarkedMap a b g :=
  rightMappingMarkedMap_restrict a b (SimplexCategory.δ 1) g

#print axioms rightMappingSpaceHomEquiv_naturality
#print axioms rightMappingSpaceMap_homEquiv
#print axioms rightMappingSpaceIso_probe
#print axioms rightMappingSpaceIso_naturality
#print axioms rightMappingMarkedMap_source
#print axioms rightMappingMarkedMap_target
#print axioms rightMappingMarkedMap_restrict
#print axioms rightMappingComparison_generator
#print axioms rightMappingComparison_naturality

end RightMappingTests
end
