module

public import HigherToposTheory.Chapter1.GeometricKanComparison
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import all LeanFormalizations.Quasicategories.EdgeTransportKanCriterion

public section

open CategoryTheory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private theorem homotopyInverse_of_parametrized_homotopy_bijection {M N : SSet.{u}} (f : M ⟶ N)
    (hs : ∀ (K : SSet.{u}) (b : K ⟶ N), ∃ a : K ⟶ M, Nonempty (SSet.Homotopy (a ≫ f) b))
    (hi : ∀ (K : SSet.{u}) (a b : K ⟶ M),
      Nonempty (SSet.Homotopy (a ≫ f) (b ≫ f)) → Nonempty (SSet.Homotopy a b)) :
    HasSimplicialHomotopyInverse f := by
  obtain ⟨g, ⟨hg⟩⟩ := hs N (𝟙 N)
  refine ⟨g, hi M (f ≫ g) (𝟙 M) ?_, ⟨hg⟩⟩
  have h := KanHomotopyCategory.homotopy_precomp f hg
  simpa only [Category.assoc, Category.comp_id, Category.id_comp] using h

private theorem LeftHomotopyRel.precomp_weakEquivalence_iff {C : Type*} [Category C] [ModelCategory C]
    {X Y Z : C} [IsCofibrant X] [IsCofibrant Y] [IsFibrant Z]
    (c : X ⟶ Y) [WeakEquivalence c] (a b : Y ⟶ Z) :
    LeftHomotopyRel (c ≫ a) (c ≫ b) ↔ LeftHomotopyRel a b := by
  let L := (weakEquivalences C).Q
  let : IsIso (L.map c) := Localization.inverts L (weakEquivalences C) c (mem_weakEquivalences c)
  rw [LeftHomotopyRel.iff_map_eq L, LeftHomotopyRel.iff_map_eq L, L.map_comp, L.map_comp]
  exact (cancel_epi (L.map c))

private theorem exists_LeftHomotopyRel_precomp_weakEquivalence {C : Type*} [Category C] [ModelCategory C]
    {X Y Z : C} [IsCofibrant X] [IsCofibrant Y] [IsFibrant Z] (c : X ⟶ Y) [WeakEquivalence c]
    (b : X ⟶ Z) :
    ∃ a : Y ⟶ Z, LeftHomotopyRel (c ≫ a) b := by
  let L := (weakEquivalences C).Q
  let : IsIso (L.map c) := Localization.inverts L (weakEquivalences C) c (mem_weakEquivalences c)
  obtain ⟨a, ha⟩ := map_surjective_of_isLocalization L Y Z (inv (L.map c) ≫ L.map b)
  exact ⟨a, (LeftHomotopyRel.iff_map_eq L X Z).2 (by rw [L.map_comp, ha, IsIso.hom_inv_id_assoc])⟩

/-- The comparison of represented sharp mapping simplicial sets is a
geometric weak equivalence if its action on every parameter is
precomposition by a cofibrant weak equivalence. The two representing
families identify actual simplicial homotopies with model cylinders. -/
private theorem geometricWeakEquivalence_of_parametrized_cylinder_comparison
    {C : Type*} [Category C] [ModelCategory C] {M N : SSet.{u}} (f : M ⟶ N)
    (X Y : SSet.{u} → C) (Z : C) [IsFibrant Z]
    (hX : ∀ K, IsCofibrant (X K)) (hY : ∀ K, IsCofibrant (Y K))
    (U : (K : SSet.{u}) → (K ⟶ M) ≃ (Y K ⟶ Z))
    (V : (K : SSet.{u}) → (K ⟶ N) ≃ (X K ⟶ Z))
    (c : (K : SSet.{u}) → X K ⟶ Y K) (hc : ∀ K, WeakEquivalence (c K))
    (h : ∀ (K : SSet.{u}) (a : K ⟶ M), V K (a ≫ f) = c K ≫ U K a)
    (hu : ∀ (K : SSet.{u}) (a b : K ⟶ M),
        Nonempty (SSet.Homotopy a b) ↔ LeftHomotopyRel (U K a) (U K b))
    (hv : ∀ (K : SSet.{u}) (a b : K ⟶ N),
        Nonempty (SSet.Homotopy a b) ↔ LeftHomotopyRel (V K a) (V K b)) :
    simplicialGeometricWeakEquivalences f := by
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  apply homotopyInverse_of_parametrized_homotopy_bijection f
  · intro K b
    let : IsCofibrant (X K) := hX K
    let : IsCofibrant (Y K) := hY K
    let : WeakEquivalence (c K) := hc K
    obtain ⟨a, ha⟩ := exists_LeftHomotopyRel_precomp_weakEquivalence (c K) (V K b)
    refine ⟨(U K).symm a, (hv K _ _).2 ?_⟩
    rw [h, Equiv.apply_symm_apply]
    exact ha
  · intro K a b hab
    let : IsCofibrant (X K) := hX K
    let : IsCofibrant (Y K) := hY K
    let : WeakEquivalence (c K) := hc K
    have h' := (hv K _ _).1 hab
    rw [h, h] at h'
    exact (hu K a b).2 ((LeftHomotopyRel.precomp_weakEquivalence_iff (c K) _ _).1 h')

end
end HigherToposTheory
