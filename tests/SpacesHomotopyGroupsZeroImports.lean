module

import HigherToposTheory.Chapter6.SpacesHomotopyGroupsZero

/-!
The module on `π₀` of objects gives its public names. `IsHoProduct` is the product property in the
homotopy category: the identity of the product corresponds to the pair of projections.
-/

open CategoryTheory HigherToposTheory SSet
open HigherToposTheory.SliceClassification (IsHoProduct)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsLimitDiagram.isHoProduct, ``ConnectivityAmbient.isTruncatedMorphism_of_isLimitDiagram,
    ``IsInfinityTopos.isLocalizationMorphism_overcategory_of_isPullbackSquare,
    ``IsInfinityTopos.isSphereHomotopyGroup_zero, ``IsInfinityTopos.exists_isSphereHomotopyGroup_zero,
    ``isSphereHomotopyGroup_zero_spacesComponentsEdge, ``exists_isSphereHomotopyGroup_zero_spaces]

/-- A product in the homotopy category receives a unique morphism with given components. -/
example {C : SSet.{u}} {x a b : C _⦋0⦌} {p : HomotopyCategory.mk x ⟶ HomotopyCategory.mk a}
    {q : HomotopyCategory.mk x ⟶ HomotopyCategory.mk b} (h : IsHoProduct p q) :
    ∃! k : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x, k ≫ p = p ∧ k ≫ q = q :=
  ⟨𝟙 _, ⟨Category.id_comp p, Category.id_comp q⟩, fun _ hk ↦
    (h x).1 (Prod.ext (hk.1.trans (Category.id_comp p).symm) (hk.2.trans (Category.id_comp q).symm))⟩
