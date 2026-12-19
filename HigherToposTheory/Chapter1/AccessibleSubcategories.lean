module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.CategoryTheory.Presentable.Directed

/-!
# Accessible full subcategories

[HTT Definition A.2.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=836)
(April 2017, printed pp. 818–819). An object property specifies the full
subcategory. Its small family of generators supplies colimit presentations
in the ambient ordinary category.
-/

public section

open CategoryTheory

universe w v u

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C]

/-- A full subcategory is `κ`-accessible if it is closed under small
`κ`-filtered colimits and has a fixed small generating family for those colimits. -/
structure IsKappaAccessibleSubcategory (P : ObjectProperty C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] : Prop where
  /-- A colimit in the ambient category of a small `κ`-filtered diagram of
  objects satisfying `P` also satisfies `P`. -/
  closedUnderColimits (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ] :
    P.IsClosedUnderColimitsOfShape J
  /-- Every object satisfying `P` is a colimit of objects from the same small
  family `G` of objects satisfying `P`. -/
  generators : ∃ G : ObjectProperty C, ObjectProperty.Small.{w} G ∧ G ≤ P ∧
    ∀ X : C, P X → ∃ (J : Type w) (_ : SmallCategory J) (_ : IsCardinalFiltered J κ),
      G.colimitsOfShape J X

/-- A full subcategory is accessible if it is `κ`-accessible for some regular
cardinal `κ`. -/
@[expose] def IsAccessibleSubcategory (P : ObjectProperty C) : Prop :=
  ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), IsKappaAccessibleSubcategory P κ

/-- For both clauses of accessibility, it suffices to test `κ`-directed
posets. Reindexing the original colimit presentation keeps its colimit object. -/
theorem isKappaAccessibleSubcategory_iff_posets (P : ObjectProperty C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] :
    IsKappaAccessibleSubcategory P κ ↔
      (∀ (J : Type w) [PartialOrder J] [IsCardinalFiltered J κ],
        P.IsClosedUnderColimitsOfShape J) ∧
      (∃ G : ObjectProperty C, ObjectProperty.Small.{w} G ∧ G ≤ P ∧
        ∀ X : C, P X → ∃ (J : Type w) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ),
          G.colimitsOfShape J X) := by
  constructor
  · intro h
    refine ⟨fun J _ _ ↦ h.closedUnderColimits J, ?_⟩
    obtain ⟨G, hSmall, hGP, hG⟩ := h.generators
    refine ⟨G, hSmall, hGP, fun X hX ↦ ?_⟩
    obtain ⟨J, _, _, ⟨p⟩⟩ := hG X hX
    obtain ⟨I, hI, hFiltered, e, _⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
    exact ⟨I, hI, hFiltered, ⟨p.reindex e⟩⟩
  · rintro ⟨hClosed, G, hSmall, hGP, hG⟩
    refine ⟨fun J _ _ ↦ ⟨fun X ⟨p⟩ ↦ ?_⟩, ⟨G, hSmall, hGP, fun X hX ↦ ?_⟩⟩
    · obtain ⟨I, _, _, e, _⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
      let := hClosed I
      exact ObjectProperty.colimitsOfShape_le P I X ⟨p.reindex e⟩
    · obtain ⟨J, hJ, hFiltered, hX'⟩ := hG X hX
      let := hJ
      exact ⟨J, inferInstance, hFiltered, hX'⟩

end HigherToposTheory
