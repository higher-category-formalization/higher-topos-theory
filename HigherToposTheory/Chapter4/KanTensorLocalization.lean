module

public import HigherToposTheory.Chapter3.EnrichedModel.TensorLocalizationProof
public import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory

/-!
# HTT Lemma A.3.5.14 over Kan complexes

[HTT Lemma A.3.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=914), April 2017,
printed p. 896, for the excellent model category of Kan complexes.

The lemma is proved for every excellent model category `S` in
`Chapter3/EnrichedModel/TensorLocalizationProof` (`weakEquivalence_tensorLocalizationMap`,
`tensorLocalizationLemma`), following the printed proof. This file records its specialization
to `S = sSet` with the Kan model structure.

* `tensorLocalizationTest_kan`: the test of `weakEquivalence_tensorLocalizationMap_iff` for every
  target.
* `weakEquivalence_tensorLocalizationMap_kan` and `tensorLocalizationLemma_kan` take the inputs of
  Proposition A.3.5.5 (`weakEquivalence_tensorLocalizationMap_iff`) as hypotheses.
* `weakEquivalence_tensorLocalizationMap_sSet` and `tensorLocalizationLemma_sSet` state the lemma
  for `S = sSet` with only the printed hypotheses, for an attachment of the walking arrow as in
  Section A.3.5. The walking arrow is cofibrant (`isCofibrant_walkingArrow_kan`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra

universe s

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory

attribute [local instance] kanQuillenModelCategory isMonoidal_weakEquivalences_kan

local instance kanTensorLocalization_isMonoidalModelCategory : IsMonoidalModelCategory SSet.{s} :=
  kanQuillen_isMonoidalModelCategory.{s}

local instance kanTensorLocalization_hasLimitsOfSize : HasLimitsOfSize.{0, 0} SSet.{s} :=
  isExcellentModelCategory_kan.{s}.hasLimitsOfSize₀

local instance kanTensorLocalization_preservesColimits_tensorLeft (X : SSet.{s}) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorLeft X
  preservesColimitsOfSize_shrink _

local instance kanTensorLocalization_preservesColimits_tensorRight (X : SSet.{s}) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorRight X
  preservesColimitsOfSize_shrink _

local instance kanTensorLocalization_enrichedModel : ModelCategory SmallSimplicialCategory.{s} :=
  isExcellentModelCategory_kan.{s}.enrichedModel

local notation "hK" => isExcellentModelCategory_kan
local notation "hWK" => isExcellentModelCategory_kan.enrichedModel_weakEquivalences

/-! ### HTT Lemma A.3.5.14 for simplicial sets -/

section Lemma

variable (hProper : IsLeftProper SmallSimplicialCategory.{s})
  (hInvert : EnrichedInvertibility (V := SSet.{s}))
  {E : SmallSimplicialCategory.{s}} (i : walkingArrow (𝟙_ SSet.{s}) ⟶ E)
  (e : E ⟶ walkingIsomorphism SSet.{s}) (he : i ≫ e = walkingArrowToIsomorphism SSet.{s})
  [Cofibration i] [WeakEquivalence e] [IsCofibrant (walkingArrow.{s} (𝟙_ SSet.{s}))]
  {C : SmallSimplicialCategory.{s}} {W : Type s} (ψ : W → (walkingArrow (𝟙_ SSet.{s}) ⟶ C))
  (D : SmallSimplicialCategory.{s})

omit [IsCofibrant (walkingArrow (𝟙_ SSet))] in
include he in
/-- **HTT Lemma A.3.5.14, over Kan complexes.** The test of
`weakEquivalence_tensorLocalizationMap_iff` for every target `A`. -/
theorem tensorLocalizationTest_kan (A : SmallSimplicialCategory.{s}) :
    TensorLocalizationTest hWK i ψ D A :=
  tensorLocalizationTest_excellent hK i e he inferInstance inferInstance ψ D A

include hProper hInvert he in
/-- **HTT Lemma A.3.5.14, over Kan complexes.** The canonical map
`(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D` is a weak equivalence. -/
theorem weakEquivalence_tensorLocalizationMap_kan :
    WeakEquivalence (tensorLocalizationMap i ψ D) :=
  (weakEquivalence_tensorLocalizationMap_iff hWK i ψ D hProper hInvert e he).2
    (tensorLocalizationTest_kan i e he ψ D)

include hProper hInvert in
omit [Cofibration i] in
/-- HTT Lemma A.3.5.14 for `S = sSet`, in the form `TensorLocalizationLemma`, for an attachment
`i` as in HTT Section A.3.5 (a cofibration followed by a weak equivalence onto the walking
isomorphism), under the remaining inputs of Proposition A.3.5.5. -/
theorem tensorLocalizationLemma_kan : TensorLocalizationLemma SSet.{s} i :=
  fun _ e' _ he' _ D _ ψ' ↦ weakEquivalence_tensorLocalizationMap_kan hProper hInvert i e' he' ψ' D

end Lemma

/-! ### HTT Lemma A.3.5.14 for simplicial sets with only the printed hypotheses -/

section Unconditional

/-- The simplicial walking arrow `[1]` is cofibrant in the model structure of HTT Proposition
A.3.2.4 on simplicial categories. -/
theorem isCofibrant_walkingArrow_kan : IsCofibrant (walkingArrow.{s} (𝟙_ SSet.{s})) :=
  isCofibrant_walkingArrow hK

variable {E : SmallSimplicialCategory.{s}} (i : walkingArrow (𝟙_ SSet.{s}) ⟶ E)

/-- **HTT Lemma A.3.5.14, for `S = sSet` with the Kan model structure.** Only the printed
hypotheses are used, with the convention of HTT Section A.3.5 for the localization: if `i` is a
cofibration and `[1] ⟶ [1]^≃` factors as `i` followed by a weak equivalence `e`, then for all small
simplicial categories `C` and `D` and every family `ψ` of morphisms of `C`, the canonical map
`(C ⊗ D)[W'⁻¹] ⟶ C[W⁻¹] ⊗ D` is a weak equivalence. -/
theorem weakEquivalence_tensorLocalizationMap_sSet
    (e : E ⟶ walkingIsomorphism SSet.{s}) (he : i ≫ e = walkingArrowToIsomorphism SSet.{s})
    [Cofibration i] [WeakEquivalence e]
    {C : SmallSimplicialCategory.{s}} {W : Type s} (ψ : W → (walkingArrow (𝟙_ SSet.{s}) ⟶ C))
    (D : SmallSimplicialCategory.{s}) :
    WeakEquivalence (tensorLocalizationMap i ψ D) :=
  weakEquivalence_tensorLocalizationMap hK i e he inferInstance inferInstance ψ D

/-- **HTT Lemma A.3.5.14, for `S = sSet` with the Kan model structure.** The lemma in the form
`TensorLocalizationLemma`, with no further hypotheses. -/
theorem tensorLocalizationLemma_sSet : TensorLocalizationLemma SSet.{s} i :=
  tensorLocalizationLemma hK i

end Unconditional

end

end HigherToposTheory.EnrichedModel
