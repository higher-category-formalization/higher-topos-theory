module

import all HigherToposTheory.Chapter7.ClassicalEtaleCurriedCoefficientComparison
import all HigherToposTheory.Chapter7.ClassicalEtaleColimitFamilyVertices

/-! A coherent family of the actual original bounded source cones. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

set_option maxHeartbeats 850000 in
private theorem literalBoundedMappingClassifier_vertex (W : KanCat.{u}) :
    (functionSpaceVertexEquiv _ _).symm
      ((literalBoundedMappingClassifier J hX).app (op ⦋0⦌) (ULift.up (spaces.ofKan W))) =
      colimitConeDiagram (boundedSourceCone J X W) := by
  let b := ULift.up (spaces.ofKan W)
  let d := literalBoundedMappingClassifier J hX
  change (functionSpaceVertexEquiv _ _).symm (d.app (op ⦋0⦌) b) = _
  rw [← transposeFamily_apply, comp_evalAtVertex, transposeFamily, uncurry_curry]
  change CartesianMonoidalCategory.lift (SSet.const b) (𝟙 _) ≫
    (β_ _ _).hom ≫ uncurry (curry (coefficientProductMap J (X := X) ≫ literalBoundedMappingFamily J hX)) = _
  rw [uncurry_curry]
  have hs : CartesianMonoidalCategory.lift (SSet.const b) (𝟙 _) ≫ (β_ _ _).hom ≫
      coefficientProductMap J (X := X) = strictSlice J (X := X) W := by
    let T := BoundedMappingIndex J X
    let V := spaces.{u}
    let m := coefficientProductMap J (X := X)
    have hf : inv m ≫ fst (UL.obj T) (UL.obj V) = UL.map (fst T V) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
    have ht : inv m ≫ snd (UL.obj T) (UL.obj V) = UL.map (snd T V) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
    apply (cancel_mono (inv m)).1
    change (lift (SSet.const b) (𝟙 (UL.obj T)) ≫ (β_ _ _).hom ≫ m) ≫ inv m =
      strictSlice J (X := X) W ≫ inv m
    rw [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, CartesianMonoidalCategory.lift_snd,
        Category.assoc, hf, strictSlice, ← Functor.map_comp, boundedSourceTestSlice,
        CartesianMonoidalCategory.lift_fst]
      exact (UL.map_id T).symm
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, CartesianMonoidalCategory.lift_fst,
        Category.assoc, ht, strictSlice, ← Functor.map_comp, boundedSourceTestSlice,
        CartesianMonoidalCategory.lift_snd]
      rfl
  rw [← Category.assoc _ (coefficientProductMap J (X := X)), ← Category.assoc, hs,
    literalBoundedMappingFamily_fixed J hX W, boundedSourceBase_slice]

set_option maxHeartbeats 850000 in
private theorem exists_coefficientSourceFamily :
    let T := UL.obj (BoundedMappingIndex J X)
    ∃ r : UL.obj spaces.{u} ⟶ (ihom (simplicialRightCone T)).obj spaces.{u + 1},
      r ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u + 1} =
        literalBoundedMappingClassifier J hX ∧
        ∀ W : KanCat.{u},
          r.app (op ⦋0⦌) (ULift.up (spaces.ofKan W)) = functionSpaceVertexEquiv _ _ (boundedSourceCone J X W) := by
  let T := UL.obj (BoundedMappingIndex J X)
  let : FunctorToTypes.Small.{u + 1} T :=
    fun _ ↦ small_of_injective (f := fun x ↦ x.down) ULift.down_injective
  let k (b : (UL.obj spaces.{u}) _⦋0⦌) := spaces.vertexEquiv b.down
  let q (b : (UL.obj spaces.{u}) _⦋0⦌) := boundedSourceCone J X (k b)
  have hq (b : (UL.obj spaces.{u}) _⦋0⦌) : IsColimitDiagram (q b) :=
    boundedSourceCone_isColimit (k b)
  have hd (b : (UL.obj spaces.{u}) _⦋0⦌) :
      functionSpaceVertexEquiv T spaces.{u + 1} (colimitConeDiagram (q b)) =
        (literalBoundedMappingClassifier J hX).app (op ⦋0⦌) b := by
    have hb : ULift.up (spaces.ofKan (k b)) = b := by
      exact (congrArg ULift.up (spaces.vertexEquiv.symm_apply_apply b.down)).trans
        (ULift.up_down b)
    apply (functionSpaceVertexEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, ← hb]
    exact (literalBoundedMappingClassifier_vertex J hX (k b)).symm
  obtain ⟨r, hr, hv⟩ :=
    exists_spaceColimitConeFamily_withVertices (literalBoundedMappingClassifier J hX) q hq hd
  exact ⟨r, hr, fun W ↦
    (hv (ULift.up (spaces.ofKan W))).trans
      (congrArg (fun V ↦ functionSpaceVertexEquiv _ _ (boundedSourceCone J X V))
        (spaces.vertexEquiv.apply_symm_apply W))⟩

end

end HigherToposTheory.HoyoisTestSpaceNaturality
