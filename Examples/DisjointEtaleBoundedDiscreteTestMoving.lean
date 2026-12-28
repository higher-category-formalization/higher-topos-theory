module

public import HigherToposTheory.Chapter7.DisjointEtaleBoundedDiscreteTest
import all Examples.DisjointEtaleDiscretePostnikovMoving
import HigherToposTheory.Chapter1.SimplicialGeometricComponents

/-! The actual swap of the two geometric scheme components gives a distinct
class in the bounded weak test with the same discrete coefficient. -/

public noncomputable section

open CategoryTheory Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable (L : Type u) [Field L]

private theorem swapClass_ne_identity :
    toKanHomotopyCategory.map (swapDiscrete L).hom ≠
      toKanHomotopyCategory.map (𝟙 (discreteKan Two.{u}).obj) := by
  let F := Localization.lift π₀Functor.{u}
    simplicialGeometricWeakEquivalences_invertedBy_components toKanHomotopyCategory
  let e : toKanHomotopyCategory ⋙ F ≅ π₀Functor.{u} :=
    Localization.fac _ simplicialGeometricWeakEquivalences_invertedBy_components _
  intro h
  have same (f : (discreteKan Two.{u}).obj ⟶ (discreteKan Two.{u}).obj) :
      π₀Functor.map f =
        e.inv.app _ ≫ F.map (toKanHomotopyCategory.map f) ≫ e.hom.app _ := by
    let A := (discreteKan Two.{u}).obj
    change π₀Functor.map f = e.inv.app A ≫ (toKanHomotopyCategory ⋙ F).map f ≫ e.hom.app A
    calc
      _ = π₀Functor.map f ≫ (e.inv.app A ≫ e.hom.app A) := by
        have he : e.inv.app A ≫ e.hom.app A = 𝟙 _ := (e.app A).inv_hom_id
        rw [he, Category.comp_id]
      _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ e.hom.app A) (e.inv.naturality f)).trans (Category.assoc _ _ _))
  have hp : π₀Functor.map (swapDiscrete L).hom = π₀Functor.map (𝟙 (discreteKan Two.{u}).obj) := by
    rw [same (swapDiscrete L).hom, same (𝟙 _), h]
  have hx := congrArg (fun f ↦ f (π₀.mk (X := (discreteKan Two.{u}).obj) ⟨false⟩)) hp
  change mapπ₀ (swapDiscrete L).hom (π₀.mk ⟨false⟩) =
    mapπ₀ (𝟙 (discreteKan Two.{u}).obj) (π₀.mk ⟨false⟩) at hx
  rw [mapπ₀_mk, mapπ₀_mk] at hx
  exact swap_moves_component L ⟨false⟩ (congrArg (π₀DiscreteKanEquiv Two.{u}) hx)

/-- The original scheme swap and the identity are the distinct images of
bounded weak tests under the canonical augmentation comparison. -/
theorem twoSummandSwap_boundedWeakTest [IsSepClosed L] {P : Type u} [PartialOrder P]
    (i : AffineBoundedReindex (twoFields L) P) (hi : IsCofinal i) :
    ∃ x y : namedBoundedWeakTest (twoFields L) (discreteKan Two.{u}),
      x ≠ y ∧
      namedBoundedDiscreteTestComparison (twoFields L) i hi (discreteKan Two.{u}) x ≠
        namedBoundedDiscreteTestComparison (twoFields L) i hi (discreteKan Two.{u}) y := by
  let f := namedBoundedDiscreteTestComparison (twoFields L) i hi (discreteKan Two.{u})
  have hf : IsIso f := namedBoundedDiscreteTestComparison_isIso (twoFields L) i hi _
  have surj := ((isIso_iff_bijective f).1 hf).surjective
  obtain ⟨x, hx⟩ := surj (ULift.up (toKanHomotopyCategory.map (swapDiscrete L).hom))
  obtain ⟨y, hy⟩ := surj (ULift.up (toKanHomotopyCategory.map (𝟙 (discreteKan Two.{u}).obj)))
  have hxy : f x ≠ f y := by
    rw [hx, hy]
    exact fun h ↦ swapClass_ne_identity L (congrArg ULift.down h)
  exact ⟨x, y, fun h ↦ hxy (congrArg f h), hxy⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
