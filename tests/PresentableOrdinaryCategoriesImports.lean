module

import HigherToposTheory.Chapter6.PresentableOrdinaryCategories
import Mathlib.CategoryTheory.Presentable.Adjunction

open HigherToposTheory

-- HTT Remark A.1.1.3
example : List Lean.Name :=
  [``isIndAccessible_and_admitsSmallColimits_nerve_iff_isOrdinaryPresentable,
   ``isPresentableQuasicategory_nerve_iff_isLocallyPresentable,
   ``isIndKappaAccessible_and_admitsSmallColimits_nerve_iff,
   ``isIndKappaAccessible_nerve_iff,
   ``isIndAccessible_nerve_iff,
   ``isKappaAccessibleQuasicategory_nerve_iff,
   ``isKappaCompactObject_nerveVertex_iff,
   ``isKappaCompactObject_nerveVertex_iff_isPosetCompact,
   ``admitsSmallColimits_nerve_iff_hasColimitsOfSize,
   ``hasSmallKappaFilteredColimits_nerve_iff,
   ``isColimitDiagram_compactTestCone_nerveCoconeDiagram_iff]

-- The same for categories with small sets of morphisms
example : List Lean.Name :=
  [``isIndAccessible_and_admitsSmallColimits_nerve_largeCategory_iff_isOrdinaryPresentable,
   ``isPresentableQuasicategory_nerve_largeCategory_iff_isLocallyPresentable,
   ``isIndKappaAccessible_and_admitsSmallColimits_nerve_largeCategory_iff,
   ``isIndKappaAccessible_nerve_largeCategory_iff,
   ``isIndAccessible_nerve_largeCategory_iff,
   ``isKappaCompactObject_nerveVertex_largeCategory_iff,
   ``admitsSmallColimits_nerve_largeCategory_iff_hasColimitsOfSize]

section

open CategoryTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)

universe u

-- Both forms can be used together through the public statements: an equivalence of a category with
-- one that has small sets of morphisms transfers the presentability of the nerve.
example {C D : Type (u + 1)} [SmallCategory C] [Category.{u} D] (e : C ≌ D)
    (h : IsIndAccessible.{u} (nerve D) ∧ AdmitsSmallColimits.{u, u + 1} (nerve D)) :
    IsIndAccessible.{u} (nerve C) ∧ AdmitsSmallColimits.{u, u + 1} (nerve C) := by
  rw [isIndAccessible_and_admitsSmallColimits_nerve_largeCategory_iff_isOrdinaryPresentable,
    isOrdinaryPresentable_iff_isLocallyPresentable] at h
  rw [isIndAccessible_and_admitsSmallColimits_nerve_iff_isOrdinaryPresentable,
    isOrdinaryPresentable_iff_isLocallyPresentable]
  obtain ⟨κ, _, _⟩ := h.exists_cardinal
  exact ⟨κ, inferInstance, e.symm.isCardinalLocallyPresentable κ⟩

end
