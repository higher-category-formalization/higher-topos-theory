module

import HigherToposTheory.Chapter4.OrdinaryNerveCones

/-!
Import regression test for `HigherToposTheory.Chapter4.OrdinaryNerveCones`: the public
declarations resolve through the module, and a `module` consumer can turn an ordinary limit cone
into a limit vertex of the Book overcategory of `nerveMap F`.
-/

open CategoryTheory Limits HigherToposTheory

universe u

example : List Lean.Name :=
  [ ``HigherToposTheory.nerveConeDiagram
  , ``HigherToposTheory.opFunctor_map_nerveConeDiagram
  , ``HigherToposTheory.oppositeLimitConeDiagram_nerveConeDiagram
  , ``HigherToposTheory.isLimitDiagram_nerveConeDiagram_iff
  , ``HigherToposTheory.nerveConeDiagram_inr
  , ``HigherToposTheory.nerveConeDiagram_inr_assoc
  , ``HigherToposTheory.nerveConeDiagram_inl
  , ``HigherToposTheory.nerveConeDiagram_inl_assoc
  , ``HigherToposTheory.ordinaryNerveConeLeg
  , ``HigherToposTheory.nerveConeDiagram_leg
  , ``HigherToposTheory.isLimitDiagram_nerveConeDiagram_whisker_iff
  , ``HigherToposTheory.isProductDiagram_nerveConeDiagram_iff
  , ``HigherToposTheory.isProductDiagram_nerveConeDiagram_binaryFan_iff
  , ``HigherToposTheory.isLimitDiagram_nerveConeDiagram_pullbackCone_iff
  , ``HigherToposTheory.isProductDiagram_emptyProductCone_nerve_iff
  ]

-- A limit cone gives a limit vertex of `N(C)_{/N(F)}` whose underlying cone is its nerve.
example {I C : Type u} [SmallCategory I] [SmallCategory C] {F : I ⥤ C} (c : Cone F)
    (h : IsLimit c) :
    IsInfinityLimit (nerveMap F)
      ((simplicialOvercategoryVertexEquiv (nerveMap F)).symm
        ⟨nerveConeDiagram c, nerveConeDiagram_inr c⟩) := by
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  exact (isLimitDiagram_nerveConeDiagram_iff c).2 ⟨h⟩
