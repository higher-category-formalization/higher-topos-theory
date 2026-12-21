module

import HigherToposTheory.Chapter4.OrdinaryNerveCones

/-!
Import regression test for `HigherToposTheory.Chapter4.OrdinaryNerveCones`: the public
declarations resolve through the module, and a `module` consumer can turn an ordinary limit cone
into a limit vertex of the Book overcategory of `nerveMap F`, read off the endpoints of a leg of
the cone diagram, recognize the cone diagram by its three pieces of data, and apply the terminal
object statement to the large category `Type u`, whose nerve lives in `SSet.{u+1}`.
-/

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial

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
  , ``HigherToposTheory.ordinaryNerveConeLeg_source
  , ``HigherToposTheory.ordinaryNerveConeLeg_source_assoc
  , ``HigherToposTheory.ordinaryNerveConeLeg_target
  , ``HigherToposTheory.ordinaryNerveConeLeg_target_assoc
  , ``HigherToposTheory.leftCone_nerve_hom_ext
  , ``HigherToposTheory.eq_nerveConeDiagram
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

-- The leg at `i` of the cone diagram runs from the cone point `c.pt` to `F.obj i`.
example {I C : Type u} [SmallCategory I] [SmallCategory C] {F : I ⥤ C} (c : Cone F) (i : I) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ ordinaryNerveConeLeg i ≫ nerveConeDiagram c =
        SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt) ∧
      SSet.stdSimplex.δ (0 : Fin 2) ≫ ordinaryNerveConeLeg i ≫ nerveConeDiagram c =
        SSet.yonedaEquiv.symm (nerveEquiv.symm i) ≫ nerveMap F :=
  ⟨by rw [ordinaryNerveConeLeg_source_assoc, nerveConeDiagram_inl],
    by rw [ordinaryNerveConeLeg_target_assoc, nerveConeDiagram_inr]⟩

-- Maps out of the left cone that agree on the cone point, the base and the legs are equal.
example {I C : Type u} [SmallCategory I] [SmallCategory C]
    (g₁ g₂ : simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ nerve C)
    (hl : simplicialJoinInl _ _ ≫ g₁ = simplicialJoinInl _ _ ≫ g₂)
    (hr : simplicialJoinInr _ _ ≫ g₁ = simplicialJoinInr _ _ ≫ g₂)
    (hleg : ∀ i, ordinaryNerveConeLeg i ≫ g₁ = ordinaryNerveConeLeg i ≫ g₂) :
    g₁ = g₂ :=
  leftCone_nerve_hom_ext hl hr hleg

-- A map out of the left cone with the cone point, base and legs of `c` is the cone diagram.
example {I C : Type u} [SmallCategory I] [SmallCategory C] {F : I ⥤ C} (c : Cone F)
    (g : simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ nerve C)
    (hl : simplicialJoinInl _ _ ≫ g = SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt))
    (hr : simplicialJoinInr _ _ ≫ g = nerveMap F)
    (hleg : ∀ i, SSet.yonedaEquiv (ordinaryNerveConeLeg i ≫ g) =
      ComposableArrows.mk₁ (c.π.app i)) :
    g = nerveConeDiagram c :=
  eq_nerveConeDiagram c g hl hr hleg

-- The terminal object statement for the large category `Type u`.
example : IsProductDiagram
    (emptyProductCone (C := nerve (Type u)) (nerveEquiv.symm PUnit.{u + 1})) :=
  (isProductDiagram_emptyProductCone_nerve_iff (D := Type u) PUnit.{u + 1}).2
    ⟨Types.isTerminalPUnit⟩
