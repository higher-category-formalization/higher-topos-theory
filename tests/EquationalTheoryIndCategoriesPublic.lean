module

import HigherToposTheory

/-! The recognition criterion and the equational theories are usable from the Book root. A theory
without operations and equations has the families of sets indexed by the sorts as its models. -/

open CategoryTheory HigherToposTheory AlgebraicSignature

example : List Lean.Name :=
  [``IsOrdinaryIndCompletion.equivalenceCompInclusion, ``IsOrdinaryIndCompletion.compEquivalence,
    ``IsOrdinaryIndCompletion.exists_isCategoricalEquivalence_indObjects_nerve,
    ``isOrdinaryIndCompletion_finitelyPresentedGroupsInclusion,
    ``indSmallModelFinitelyPresentedGroupsEquiv,
    ``exists_isCategoricalEquivalence_indObjects_nerve_groups,
    ``EquationalTheory.modelsEquivIndFinitelyPresentedInclusion,
    ``EquationalTheory.finitelyPresentedModelsInclusionCompEquivInd,
    ``EquationalTheory.exists_isCategoricalEquivalence_indObjects_nerve_models]

/-- A theory with two sorts and no operations. -/
private def pairsOfSets : EquationalTheory.{0} := ⟨⟨Bool, fun _ _ ↦ Empty⟩, fun _ ↦ ∅⟩

/-- The universal property of a presentation computes morphisms out of a free model. -/
private noncomputable example (X : Bool → Type) (M : pairsOfSets.Model) :
    (EquationalTheory.presented (T := pairsOfSets) (X := X) ∅ ⟶ M) ≃ (∀ b, X b → M b) :=
  (EquationalTheory.presentedHomEquiv M).trans
    ⟨fun f ↦ f.1, fun f ↦ ⟨f, fun _ h ↦ h.elim⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def freeModel (X : Bool → Type) [h : Finite ((b : Bool) × X b)] :
    EquationalTheory.FinitelyPresentedModels pairsOfSets :=
  ⟨EquationalTheory.presented (X := X) ∅,
    ⟨X, h, ∅, Set.finite_empty, ⟨Iso.refl _⟩⟩⟩

/-- A pair of finite sets gives a finitely presentable object, and a representable Ind-object. -/
example (X : Bool → Type) [Finite ((b : Bool) × X b)] :
    IsFinitelyPresentable.{0} (freeModel X).obj ∧
    Nonempty ((EquationalTheory.modelsEquivIndFinitelyPresented pairsOfSets).functor.obj
      (freeModel X).obj ≅ Ind.yoneda.obj (freeModel X)) :=
  ⟨(EquationalTheory.isFinitelyPresentable_iff _).2 (freeModel X).property,
    ⟨(EquationalTheory.finitelyPresentedModelsInclusionCompEquivInd pairsOfSets).app
      (freeModel X)⟩⟩
