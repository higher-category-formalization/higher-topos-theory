module

import HigherToposTheory.Chapter5.LeftExactLimits

open CategoryTheory Limits Opposite HigherToposTheory
open scoped Simplicial

universe u v w

section PublicDeclarationChecks

#check @HigherToposTheory.isLeftExact_iff_op
#check @HigherToposTheory.isKappaLeftExact_lift_iff
#check @HigherToposTheory.isKappaLeftExact_ulift_iff
#check @HigherToposTheory.isKappaLeftExact_comp
#check @HigherToposTheory.isKappaLeftExact_comp_iff_of_categoricalEquivalence
#check @HigherToposTheory.isKappaLeftExact_of_categoricalEquivalence
#check @HigherToposTheory.isKappaLeftExact_comp_iff_of_isCategoricalEquivalence
#check @HigherToposTheory.isKappaLeftExact_of_isCategoricalEquivalence
#check @HigherToposTheory.IsKappaLeftExact.of_functionSpaceIsoClass_eq
#check @HigherToposTheory.isKappaLeftExact_iff_of_functionSpaceIsoClass_eq
#check @HigherToposTheory.isKappaCofiltered_simplicialUndercategory_point
#check @HigherToposTheory.IsKappaLeftExact.isKappaCofiltered_pullback_simplicialUndercategoryProjection
#check @HigherToposTheory.isKappaLeftExact_of_isKappaCofiltered_pullback_simplicialUndercategoryProjection
#check @HigherToposTheory.isKappaLeftExact_iff_isKappaCofiltered_pullback_simplicialUndercategoryProjection
#check @HigherToposTheory.IsKappaLeftExact.isFinal_image
#check @HigherToposTheory.IsKappaLeftExact.isHFinal_image
#check @HigherToposTheory.IsKappaLeftExact.simplicialOvercategoryPostcomp
#check @HigherToposTheory.HasKappaSmallLimits
#check @HigherToposTheory.hasKappaSmallLimits_iff_exists_isLimitDiagram
#check @HigherToposTheory.isKappaClosed_op_iff_hasKappaSmallLimits
#check @HigherToposTheory.IsKappaLeftExact.isInfinityLimit_postcomp
#check @HigherToposTheory.IsKappaLeftExact.isLimitDiagram_postcomp
#check @HigherToposTheory.isKappaLeftExact_of_preservesKappaSmallLimitDiagrams
#check @HigherToposTheory.isKappaLeftExact_of_preservesKappaSmallLimits
#check @HigherToposTheory.isKappaLeftExact_iff_preservesKappaSmallLimits
#check @HigherToposTheory.isKappaLeftExact_iff_preservesKappaSmallLimitDiagrams
#check @HigherToposTheory.hasKappaSmallLimits_aleph0_iff
#check @HigherToposTheory.isLeftExact_iff_isInfinityLimit_postcomp
#check @HigherToposTheory.isLeftExact_iff_isLimitDiagram_postcomp
#check @HigherToposTheory.isLeftExact_iff_isLimitDiagram_postcomp_of_isKappaClosed_op

end PublicDeclarationChecks

namespace LeftExactLimitsImportTests

/-- Multi-step derivation 1: descend `κ`-left exactness across both a cardinal lift and a simplicial
universe lift in independent universes `u, v, w`, induce `κ`-left exactness on Book overcategories
`A_{/p} ⟶ B_{/(p ≫ G)}`, and deduce preservation of both `κ`-small slice limits and H-final objects
in the overcategory. -/
theorem slice_overcategory_limit_and_hFinal_of_lifted
    {K L A B : SSet.{u}} {κ : Cardinal.{v}} {G : A ⟶ B}
    (hG : IsKappaLeftExact ((SSet.uliftFunctor.{w, u}).map G) (Cardinal.lift.{w} κ))
    (hK : HasCardinalLT K.N κ) (p : K ⟶ A)
    (hL : HasCardinalLT L.N κ) {q : L ⟶ simplicialOvercategory p}
    {c : (simplicialOvercategory q) _⦋0⦌} (hc : IsInfinityLimit q c)
    {z : (simplicialOvercategory p) _⦋0⦌} (hz : SimplicialMap.IsHFinal z) :
    IsInfinityLimit (q ≫ simplicialOvercategoryPostcomp p G)
        ((simplicialOvercategoryPostcomp q (simplicialOvercategoryPostcomp p G)).app (op ⦋0⦌) c) ∧
      SimplicialMap.IsHFinal ((simplicialOvercategoryPostcomp p G).app (op ⦋0⦌) z) := by
  have hG₁ : IsKappaLeftExact ((SSet.uliftFunctor.{w, u}).map G) κ :=
    (isKappaLeftExact_lift_iff _ κ).1 hG
  have hG₂ : IsKappaLeftExact G κ :=
    (isKappaLeftExact_ulift_iff G κ).1 hG₁
  have hOver : IsKappaLeftExact (simplicialOvercategoryPostcomp p G) κ :=
    hG₂.simplicialOvercategoryPostcomp hK p
  exact ⟨hOver.isInfinityLimit_postcomp hL hc, hOver.isHFinal_image hz⟩

/-- Multi-step derivation 2: combine opposite `κ`-closedness of `A` with `κ`-small limit-diagram
preservation of `F`, homotopy invariance from `F` to `F'`, and the point-undercategory criterion on
`G` to deduce limit-diagram preservation and `κ`-cofiltered point-undercategory pullbacks for the
composite `F' ≫ G`. -/
theorem composite_limitDiagram_and_pointUndercategory_of_homotopic
    {K A B C : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {κ : Cardinal.{v}} (hA : IsKappaClosed A.op κ)
    {F F' : A ⟶ B} (hHom : SSet.functionSpaceIsoClass F = SSet.functionSpaceIsoClass F')
    (hF : ∀ ⦃J : SSet.{u}⦄, HasCardinalLT J.N κ →
      ∀ ⦃d : simplicialJoin (Δ[0] : SSet.{u}) J ⟶ A⦄, IsLimitDiagram d → IsLimitDiagram (d ≫ F))
    {G : B ⟶ C}
    (hG : ∀ y : C _⦋0⦌, IsKappaCofiltered
      (pullback G (simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))) κ)
    (hK : HasCardinalLT K.N κ) {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A}
    (hq : IsLimitDiagram q) (y : C _⦋0⦌) :
    IsLimitDiagram (q ≫ (F' ≫ G)) ∧
      IsKappaCofiltered
        (pullback (F' ≫ G)
          (simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))) κ := by
  obtain ⟨hκ, hALim⟩ := (isKappaClosed_op_iff_hasKappaSmallLimits A κ).1 hA
  have hFLex : IsKappaLeftExact F κ :=
    (isKappaLeftExact_iff_preservesKappaSmallLimitDiagrams hκ hALim F).2 hF
  have hF'Lex : IsKappaLeftExact F' κ := hFLex.of_functionSpaceIsoClass_eq hHom
  have hGLex : IsKappaLeftExact G κ :=
    isKappaLeftExact_of_isKappaCofiltered_pullback_simplicialUndercategoryProjection hκ G hG
  have hComp : IsKappaLeftExact (F' ≫ G) κ := isKappaLeftExact_comp hF'Lex hGLex
  exact ⟨hComp.isLimitDiagram_postcomp hK hq,
    hComp.isKappaCofiltered_pullback_simplicialUndercategoryProjection y⟩

/-- Multi-step derivation 3: from finite-shape limit existence in `B`, finite slice-limit
preservation of `G : B ⟶ C`, and a categorical equivalence `E : A ⟶ B`, deduce left exactness of
`E ≫ G`, preservation of every finite limit diagram in `A`, and preservation of strongly final
vertices of `A`. -/
theorem finite_limit_and_final_of_categoricalEquivalence_comp
    {K A B C : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {E : A ⟶ B} (hE : SimplicialMap.IsCategoricalEquivalence E)
    (hB : ∀ ⦃J : SSet.{u}⦄, J.Finite → ∀ p : J ⟶ B, ∃ c, IsInfinityLimit p c)
    {G : B ⟶ C}
    (hG : ∀ ⦃J : SSet.{u}⦄, J.Finite →
      ∀ ⦃p : J ⟶ B⦄ ⦃c : (simplicialOvercategory p) _⦋0⦌⦄, IsInfinityLimit p c →
        IsInfinityLimit (p ≫ G) ((simplicialOvercategoryPostcomp p G).app (op ⦋0⦌) c))
    (hK : K.Finite) {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ A} (hq : IsLimitDiagram q)
    {x : A _⦋0⦌} (hx : LeanFormalizations.Quasicategories.IsFinal A x) :
    IsLimitDiagram (q ≫ (E ≫ G)) ∧
      LeanFormalizations.Quasicategories.IsFinal C ((E ≫ G).app (op ⦋0⦌) x) := by
  have hBLim : HasKappaSmallLimits B Cardinal.aleph0.{u} :=
    (hasKappaSmallLimits_aleph0_iff B).2 hB
  have hGLex : IsLeftExact G := (isLeftExact_iff_isInfinityLimit_postcomp hBLim G).2 hG
  have hEGLex : IsLeftExact (E ≫ G) :=
    (isKappaLeftExact_comp_iff_of_isCategoricalEquivalence hE G).2 hGLex
  have hKSmall : HasCardinalLT K.N Cardinal.aleph0.{u} :=
    (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK
  exact ⟨hEGLex.isLimitDiagram_postcomp hKSmall hq, hEGLex.isFinal_image hx⟩

end LeftExactLimitsImportTests
