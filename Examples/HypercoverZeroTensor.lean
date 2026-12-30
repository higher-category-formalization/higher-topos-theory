module

import Examples.HypercoverFiniteRefinement
import Examples.SplitHypercoverResolution
import HigherToposTheory.Chapter7.HypercoverZeroTensorLocalization
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
The two labels give distinct maps on the original zero tensor over the codiscrete two-object
site. The coordinate sends each original mapping vertex to its corresponding tensor class.
-/

open CategoryTheory Opposite SSet TopologicalSpace HomotopicalAlgebra MorphismProperty
open scoped Simplicial

namespace HigherToposTheory.HypercoverZeroTensorExample

open HypercoverFiniteRefinement HypercoverFiniteRefinementExample HypercoverZeroTensor

noncomputable section

private abbrev Site := Codiscrete Bool
private abbrev base : Site := ⟨false⟩
private abbrev Y := representableSSet base
private abbrev labels := originalCoefficient (C := Site) ((Functor.const SimplexCategoryᵒᵖ).obj Bool)

private def label (b : Bool) : Y ⟶ labels where
  app _ := constMap b
  naturality _ _ _ := by
    ext n x
    rfl

private theorem tensorLabels_distinct :
    presheafTensorFst Y Δ[0] ≫ label false ≠ presheafTensorFst Y Δ[0] ≫ label true := by
  intro h
  have h' := congrArg (fun (f : presheafTensor Y Δ[0] ⟶ labels) =>
    (f.app (op base)).app (op ⦋0⦌) (𝟙 base, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet)))) h
  exact Bool.false_ne_true h'

private theorem moving_zeroTensor_labels :
    ∃ f g : presheafTensor Y Δ[0] ⟶ labels, f ≠ g ∧
      zeroCotensorClassesEquiv Y labels (π₀.mk (simplicialPresheafMappingVertexEquiv Y labels
        (label false))) = zeroTensorClass f ∧
      zeroCotensorClassesEquiv Y labels (π₀.mk (simplicialPresheafMappingVertexEquiv Y labels
        (label true))) = zeroTensorClass g :=
  ⟨_, _, tensorLabels_distinct, zeroCotensorClassesEquiv_mk _, zeroCotensorClassesEquiv_mk _⟩

section TwoOpen

open LocalModelStructure SplitHypercoverResolutionExample
attribute [local instance] kanQuillenModelCategory

local notation "Psh" => (Opens Bool)ᵒᵖ ⥤ SSet
local notation "J" => Opens.grothendieckTopology Bool

private abbrev booleanLabels : SSet := (Functor.const SimplexCategoryᵒᵖ).obj Bool

private def twoOpenLabel (b : Bool) : G ⟶ originalCoefficient booleanLabels where
  app _ := constMap b
  naturality _ _ _ := by
    ext n x
    rfl

/-- For each label, its localized value agrees with its restriction to
the strict two-open refinement, whose augmentation admits no section. -/
private theorem twoOpen_localized
    (M : ModelCategory Psh)
    (hMcof : let := M; cofibrations Psh = injectiveCofibrations (Opens Bool)ᵒᵖ SSet)
    (hMw : let := M; weakEquivalences Psh = localEquivalences J)
    (dM : let := M; FunctorialFactorizationData (trivialCofibrations Psh) (fibrations Psh)) :
    ∃ (W : Psh) (p : W ⟶ G) (hp : IsHypercover J p),
      IsEmpty (G ⟶ W) ∧
      ∀ b : Bool,
        let := M
        let Q := (weakEquivalences Psh).Q
        let t := presheafTensorFst G Δ[0] ≫ twoOpenLabel b
        (originalZeroStage M hMcof hMw dM booleanLabels hp
          (zeroTensorClass (presheafTensorMapLeft p Δ[0] ≫ t)) =
        originalZeroStage M hMcof hMw dM booleanLabels
          (Split.id_isSplitHypercover (⊤ : Opens Bool) J).1 (zeroTensorClass t)) ∧
        Q.map (presheafTensorMapLeft p Δ[0]) ≫
          originalZeroStage M hMcof hMw dM booleanLabels hp
            (zeroTensorClass (presheafTensorMapLeft p Δ[0] ≫ t)) =
          Q.map (presheafTensorMapLeft p Δ[0] ≫ t) := by
  obtain ⟨W, p, _, lift, hp, _, _, _⟩ := refinement_exists
  have hp' : IsHypercover J p := hp.1
  refine ⟨W, p, hp', ⟨refinement_no_global_section lift⟩, fun b => ?_⟩
  refine ⟨?_, originalZeroStage_localized_map M hMcof hMw dM booleanLabels hp' _⟩
  rw [← restrict_zeroTensorClass]
  exact originalZeroStage_refinement M hMcof hMw dM booleanLabels
    (Split.id_isSplitHypercover (⊤ : Opens Bool) J).1 hp' p (Category.comp_id p) _

end TwoOpen

end

end HigherToposTheory.HypercoverZeroTensorExample
