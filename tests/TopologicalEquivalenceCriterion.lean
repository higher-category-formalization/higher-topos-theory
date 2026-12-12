import HigherToposTheory

/-! The object map can miss an object, while the action on path components
exchanges distinct arrows and preserves nontrivial composition. -/

open CategoryTheory MonoidalCategory EnrichedCategory
open HigherToposTheory TopologicalCategory
open LeanFormalizations.Quasicategories

namespace TopologicalEquivalenceCriterionTests
noncomputable section

private abbrev square := Fin 2 × Fin 2

private abbrev M : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of square, isWeakHausdorff_of_t2 _⟩

private def combine : M ⊗ M ⟶ M :=
  cgHom ⟨fun p ↦ (p.1 : square) ⊔ p.2,
    (continuous_of_discreteTopology (f := fun x : square × square ↦ x.1 ⊔ x.2)).comp
      ((cgContinuousMap (CartesianMonoidalCategory.fst M M)).continuous.prodMk
        (cgContinuousMap (CartesianMonoidalCategory.snd M M)).continuous)⟩

private theorem cgExt {A B : CompactlyGeneratedWeakHausdorff.{0}} (f g : A ⟶ B)
    (h : ∀ a, cgContinuousMap f a = cgContinuousMap g a) : f = g :=
  by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    exact h

private def pair : TopologicalCategory.{0, 0} where
  Obj := Fin 2
  enrichment := {
    Hom := fun _ _ ↦ M
    id := fun _ ↦ cgPointMap (X := M) (⊥ : square)
    comp := fun _ _ _ ↦ combine
    id_comp := fun _ _ ↦ cgExt _ _ fun a ↦ bot_sup_eq a
    comp_id := fun _ _ ↦ cgExt _ _ fun a ↦ sup_bot_eq a
    assoc := fun _ _ _ _ ↦ cgExt _ _ fun p ↦ sup_assoc p.1 p.2.1 p.2.2 }

private def swap : M ⟶ M := cgHom ⟨Prod.swap, continuous_swap⟩

private def F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{0} pair pair where
  obj _ := (0 : Fin 2)
  map _ _ := swap
  map_id _ := cgExt _ _ fun _ ↦ rfl
  map_comp _ _ _ := cgExt _ _ fun _ ↦ rfl

private def arr (x y : pair) (a : square) : toHo x ⟶ toHo y :=
  classOf (C := pair) (x := x) (y := y) a

private def firstObj : pair := (0 : Fin 2)

example : EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F) ∧
    ¬ Function.Surjective F.obj := by
  refine ⟨(isGeometricEquivalence_iff F).2 ⟨?_, ?_⟩, ?_⟩
  · apply (isFullyFaithful_iff F).2
    intro x y
    have : IsIso swap := ⟨swap, cgExt _ _ fun _ ↦ rfl, cgExt _ _ fun _ ↦ rfl⟩
    exact toGeometricHomotopyCategory.map_isIso swap
  · constructor
    intro y
    exact ⟨toHo firstObj, ⟨{
      hom := arr firstObj y ⊥
      inv := arr y firstObj ⊥
      hom_inv_id := by rfl
      inv_hom_id := by rfl }⟩⟩
  · intro h
    obtain ⟨_, e⟩ := h (1 : Fin 2)
    exact (by decide : (0 : Fin 2) ≠ 1) e

private def loop := arr firstObj firstObj

example : (pathComponentFunctor F).map (loop (0, 1)) = loop (1, 0) ∧
    loop (0, 1) ≠ loop (1, 0) ∧ loop (0, 1) ≫ loop (1, 0) = loop (1, 1) := by
  refine ⟨rfl, ?_, rfl⟩
  intro h
  have j : Joined ((0, 1) : square) (1, 0) := Quotient.exact h
  have e := j.somePath.continuous.isConst_of_preconnectedSpace 0 1
  rw [j.somePath.source, j.somePath.target] at e
  exact (by decide : ((0, 1) : square) ≠ (1, 0)) e

#print axioms HigherToposTheory.TopologicalCategory.isGeometricEquivalence_iff
#print axioms HigherToposTheory.TopologicalCategory.pathComponentFunctor_geometric_map

end
end TopologicalEquivalenceCriterionTests
