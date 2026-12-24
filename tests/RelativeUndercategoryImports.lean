module

import HigherToposTheory.Chapter5.AdjunctionUnitInitial
import HigherToposTheory.Chapter5.FixedSourceColimits
import HigherToposTheory.Chapter5.RelativeUndercategorySections

/-! Access to the general results behind HTT Lemma 6.3.3.7 without the chapter on ∞-topoi. -/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

-- Initial objects of `T ×_Y Y^{x/}`
example : List Lean.Name :=
  [``exists_prismExtension, ``fixedSourceComma, ``fixedSourceCommaProjection,
   ``fixedSourceCommaEquiv, ``fixedSourceCommaEquiv_fst, ``fixedSourceCommaEquiv_snd,
   ``fixedSourceCommaEquiv_precomp, ``fixedSourceCommaLift, ``fixedSourceCommaEquiv_lift,
   ``fixedSourceCommaLift_projection, ``fixedSourceComma_hom_ext, ``comp_fixedSourceCommaLift,
   ``isInitial_fixedSourceComma_of_isLeftFibration, ``isInitial_iff_of_homEquiv,
   ``isLeftFibration_fixedSourceCommaProjection, ``isInitial_fixedSourceComma_id,
   ``exists_homotopy_of_isInitial, ``exists_isInitial_fixedSourceComma_of_factorization]

-- The unit of an adjunction and colimits in functor categories
example : List Lean.Name :=
  [``IsQuasicategoryLeftAdjoint.exists_unit_isInitial, ``parametrizedDiagram,
   ``exists_isColimitDiagram_of_isInitial_fatUndercategory,
   ``exists_isColimitDiagram_parametrizedDiagram]

-- The relative undercategory
example : List Lean.Name :=
  [``relativeUndercategory, ``RelativeUndercategoryData, ``RelativeUndercategoryData.restrict,
   ``relativeUndercategoryEquiv, ``relativeUndercategoryProjection,
   ``relativeUndercategoryEquiv_base, ``relativeUndercategoryEquiv_precomp,
   ``comp_relativeUndercategoryEquiv_symm, ``relativeUndercategoryEquiv_symm_projection,
   ``innerFibration_relativeUndercategoryProjection,
   ``isCartesianEdge_relativeUndercategoryProjection,
   ``isCartesianFibration_relativeUndercategoryProjection, ``sectionSpacePoint,
   ``sectionSpaceHomEquiv_const_sectionSpacePoint, ``sectionSpaceFamily,
   ``sectionSpaceHomEquiv_comp_sectionSpaceFamily, ``exists_isInitial_fixedSourceComma_sectionSpace,
   ``isFiberInitial_relativeUndercategoryProjection]

universe u

/-- For an adjunction `f ⊣ g` and an object `c`, the pullback of `C^{c/}` along `g` has an initial
object over `f(c)`. -/
example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (c : (Δ[0] : SSet.{u}) ⟶ C) :
    ∃ z : (Δ[0] : SSet.{u}) ⟶ fixedSourceComma (SSet.yonedaEquiv c) g,
      LeanFormalizations.Quasicategories.IsInitial _ (SSet.yonedaEquiv z) ∧
        z ≫ fixedSourceCommaProjection _ g = c ≫ f :=
  let ⟨_, _, _, hη⟩ := h.exists_unit_isInitial
  ⟨_, hη c, fixedSourceCommaLift_projection _ _ _ _⟩
