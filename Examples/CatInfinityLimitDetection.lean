module

import HigherToposTheory.Chapter3.CatInfinityLimitDetection
import all Examples.LeftConeCofinalReduction
import all Examples.LeftConeDerivedComparison

/-! Moving (nonconstant) positive and negative witnesses for the full,
unconditional **HTT Proposition 3.3.4.2** (`(1) ⇔ (2) ⇔ (3)`) in
`HigherToposTheory/Chapter3/CatInfinityLimitDetection.lean`:

1. **Negative moving witness over `(Δ¹)◁`:** for the moving Cartesian
   fibration `p : X̄ ⟶ (Δ¹)◁` of `Examples/LeftConeCofinalReduction.lean`
   (fiber `Δ⁰` over the cone point, empty fibers over `Δ¹`) and any classifying
   diagram `χ : ((Δ¹)◁)↑ ⟶ Cat∞ᵒᵖ`, condition `(3)` fails, so by
   `classifiedCartesianFibrationLimitConditions_tfae` all three conditions
   `(1)`, `(2)`, and `(3)` fail.
2. **Positive moving witness over `N(Discrete Bool)◁`:** for the nonconstant
   contravariant quasicategory diagram `posQuasi : (OrdinaryLeftCone (Discrete Bool))ᵒᵖ ⥤ SSet.{0}`
   sending `true ↦ Δ⁰`, `false ↦ N(∅)`, `apex ↦ Δ⁰`, its marked unstraightening
   `q : Un⁺_φ(posQuasi♮) ⟶ N(Discrete Bool)◁` is classified by
   `leftConeStrictNerve posQuasi posQuasi_quasicategory`, and by
   `classifiedCartesianFibrationLimitConditions_tfae` all three conditions `(1)`,
   `(2)`, and `(3)` hold. -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace CatInfinityLimitDetectionExamples

noncomputable section

set_option backward.isDefEq.respectTransparency false

-- 1. Negative moving witness over `(Δ¹)◁`: for every classifying diagram `χ` of
-- the moving Cartesian fibration `p` over `(Δ¹)◁`, all three conditions of
-- HTT Proposition 3.3.4.2 fail.
example : ∃ χ : (SSet.uliftFunctor.{1, 0}).obj (simplicialLeftCone (Δ[1] : SSet.{0})) ⟶
      ambientOppositeCatInfinity.{0},
    ClassifiesCartesianFibration LeftConeCofinalReductionExamples.p χ ∧
      ¬ ClassifierLeftConeIsLimit χ ∧
      ¬ IsCartesianEquivalence
          (leftConeRestrictionInclusion LeftConeCofinalReductionExamples.p
            LeftConeCofinalReductionExamples.hp) ∧
      ¬ absoluteCartesianEquivalences
          (naturalBaseChangeMap
            (IsPullback.of_hasPullback LeftConeCofinalReductionExamples.p
              (simplicialLeftConeDiagram.app (Δ[1] : SSet.{0})))
            LeftConeCofinalReductionExamples.hp) := by
  obtain ⟨χ, hχ⟩ := exists_classifiesCartesianFibration LeftConeCofinalReductionExamples.hp
  have hNot3 : ¬ absoluteCartesianEquivalences
      (naturalBaseChangeMap
        (IsPullback.of_hasPullback LeftConeCofinalReductionExamples.p
          (simplicialLeftConeDiagram.app (Δ[1] : SSet.{0})))
        LeftConeCofinalReductionExamples.hp) := fun h ↦
    LeftConeCofinalReductionExamples.not_three_p'
      ((absoluteCartesianEquivalences_leftConeBase_iff_of_isLeftCofinal
        LeftConeCofinalReductionExamples.g isLeftCofinal_initialEndpoint
        LeftConeCofinalReductionExamples.p LeftConeCofinalReductionExamples.hp
        (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
        (IsPullback.of_hasPullback _ _)).1 h)
  have htfae := classifiedCartesianFibrationLimitConditions_tfae
    LeftConeCofinalReductionExamples.p LeftConeCofinalReductionExamples.hp χ hχ
  refine ⟨χ, hχ, fun h1 ↦ hNot3 ((htfae.out 1 3).1 h1),
    fun h2 ↦ hNot3 ((htfae.out 2 3).1 h2), hNot3⟩

-- 2. Positive moving witness over `N(Discrete Bool)◁`: nonconstant fibers
-- (`true ↦ Δ⁰`, `false ↦ N(∅)`, `apex ↦ Δ⁰`), where all three conditions of
-- HTT Proposition 3.3.4.2 hold.
private abbrev posQuasi : (OrdinaryLeftCone (Discrete Bool))ᵒᵖ ⥤ SSet.{0} :=
  LeftConeDerivedComparisonExamples.posDiagram ⋙ MarkedSSet.forget

private theorem posQuasi_quasicategory (z : (OrdinaryLeftCone (Discrete Bool))ᵒᵖ) :
    (posQuasi.obj z).Quasicategory :=
  (LeftConeDerivedComparisonExamples.posDiagram_fibrant z).1

-- `posQuasi` is genuinely nonconstant on `Discrete Bool`.
example : Nonempty (posQuasi.obj (op (Join.right (Discrete.mk true))) _⦋0⦌) ∧
    IsEmpty (posQuasi.obj (op (Join.right (Discrete.mk false))) _⦋0⦌) :=
  ⟨⟨SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))⟩,
    LeftConeDerivedComparisonExamples.isEmpty_emptyMarked (op ⦋0⦌)⟩

-- The unstraightening of `posQuasi` is classified by `leftConeStrictNerve` and
-- satisfies all three equivalent conditions of HTT Proposition 3.3.4.2.
example :
    let R := discreteNaturalMarkedPresheaf posQuasi posQuasi_quasicategory
    let φ := leftConeOrdinaryAugmentation (Discrete Bool)
    let q := unstraighteningProjection φ R
    let hq : IsCartesianFibration q :=
      isCartesianFibration_unstraightening φ R
        (discreteNaturalMarkedPresheaf_isNaturallyMarked posQuasi posQuasi_quasicategory)
    let χ := leftConeStrictNerve posQuasi posQuasi_quasicategory
    ClassifiesCartesianFibration q χ ∧
      ClassifierLeftConeIsLimit χ ∧
      IsCartesianEquivalence (leftConeRestrictionInclusion q hq) ∧
      absoluteCartesianEquivalences
        (naturalBaseChangeMap
          (IsPullback.of_hasPullback q (simplicialLeftConeDiagram.app (nerve (Discrete Bool)))) hq) := by
  intro R φ q hq χ
  have hχ : ClassifiesCartesianFibration q χ :=
    classifiesCartesianFibration_leftConeUnstraightening posQuasi posQuasi_quasicategory
  -- Compare `q` with `leftConeUnstraighteningProjection posDiagram` via natural marking equality.
  let posM := LeftConeDerivedComparisonExamples.posDiagram
  have hposF := LeftConeDerivedComparisonExamples.posDiagram_fibrant
  have hIsoDiag : RelativeNerve.relativeNerveEquivalenceMarkedDiagram posQuasi posQuasi_quasicategory ≅
      posM :=
    NatIso.ofComponents (fun z ↦
      { hom := ⟨𝟙 _, fun {e} _ ↦ by
          rw [Category.comp_id]
          cases z with | op z =>
          cases z with
          | left _ => exact trivial
          | right b =>
            cases b with | mk bv =>
            cases bv
            · exact False.elim ((LeftConeDerivedComparisonExamples.isEmpty_emptyMarked (op ⦋1⦌)).false
                (SSet.yonedaEquiv e))
            · exact trivial⟩
        inv := ⟨𝟙 _, fun {e} _ ↦ by
          rw [Category.comp_id]
          cases z with | op z =>
          cases z with
          | left _ =>
            have hconst : e = SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [hconst]
            exact ((RelativeNerve.relativeNerveEquivalenceMarkedDiagram posQuasi
              posQuasi_quasicategory).obj _).const_mem _
          | right b =>
            cases b with | mk bv =>
            cases bv
            · exact False.elim ((LeftConeDerivedComparisonExamples.isEmpty_emptyMarked (op ⦋1⦌)).false
                (SSet.yonedaEquiv e))
            · have hconst : e = SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) :=
                stdSimplex.isTerminalObj₀.hom_ext _ _
              rw [hconst]
              exact ((RelativeNerve.relativeNerveEquivalenceMarkedDiagram posQuasi
                posQuasi_quasicategory).obj _).const_mem _⟩
        hom_inv_id := MarkedSSet.hom_ext (Category.comp_id _)
        inv_hom_id := MarkedSSet.hom_ext (Category.comp_id _) })
      fun {x y} f ↦ MarkedSSet.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  let eUn := (coherentMarkedUnstraighteningFunctor (leftConeDiscreteLabel (Discrete Bool))).mapIso
    ((discreteMarkedPresheafFunctor (LeftConeCat (Discrete Bool))).mapIso hIsoDiag)
  let eForget := (MarkedSSet.forgetOver (simplicialLeftCone (nerve (Discrete Bool)))).mapIso eUn
  have hEquivQ : CartesianFibrationsEquivalent q (leftConeUnstraighteningProjection posM) :=
    (cartesianFibrationsEquivalent_leftConeUnstraightening_models posQuasi posQuasi_quasicategory).trans
      (.of_iso ((Over.forget _).mapIso eForget) (Over.w eForget.hom))
  -- Condition (2) holds for `posM`, hence for `q`.
  let B := (leftConeIncl (Discrete Bool)).op ⋙ posM
  have hiso : IsIso (colimit.desc B ((Cocone.precompose (𝟙 B)).obj (leftConeCocone posM))) := by
    refine ⟨colimit.ι B (op (Discrete.mk true)), ?_, ?_⟩
    · apply colimit.hom_ext
      rintro ⟨⟨bv⟩⟩
      cases bv
      · exact LeftConeDerivedComparisonExamples.isInitial_emptyMarked.hom_ext _ _
      · rw [colimit.ι_desc_assoc]
        change (𝟙 _ ≫ 𝟙 _) ≫ colimit.ι B (op (Discrete.mk true)) =
          colimit.ι B (op (Discrete.mk true)) ≫ 𝟙 _
        rw [Category.id_comp, Category.id_comp, Category.comp_id]
    · rw [colimit.ι_desc]
      exact Category.id_comp _
  have h2posM : IsCartesianEquivalence
      (leftConeRestrictionInclusion (leftConeUnstraighteningProjection posM)
        (isCartesianFibration_leftConeUnstraighteningProjection posM hposF)) :=
    (absoluteCartesianEquivalences_colimitDesc_iff_isCartesianEquivalence_leftConeRestrictionInclusion
      posM hposF B
      (fun hI₀ ↦ LeftConeDerivedComparisonExamples.discrete_projectiveCofibrant B hI₀)
      (𝟙 B) (fun _ ↦ isCartesianEquivalence_of_isIso (overPointFunctor.map (𝟙 _)))).1
      (isCartesianEquivalence_of_isIso (overPointFunctor.map _))
  have h2 : IsCartesianEquivalence (leftConeRestrictionInclusion q hq) :=
    (isCartesianEquivalence_leftConeRestrictionInclusion_iff_of_equivalent hq
      (isCartesianFibration_leftConeUnstraighteningProjection posM hposF) hEquivQ).2 h2posM
  have htfae := classifiedCartesianFibrationLimitConditions_tfae q hq χ hχ
  exact ⟨hχ, (htfae.out 2 1).1 h2, h2, (htfae.out 2 3).1 h2⟩

end

end CatInfinityLimitDetectionExamples
