module

public import HigherToposTheory.Chapter5.CompactlyGeneratedProofErratum

/-!
# Examples and positive/negative witnesses for the HTT Prop. 5.5.7.10 proof-text erratum (`#4504`)

Demonstrates the proof-text `source:erratum` recorded in
[Hub #4504](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4504)
(crediting Keima Akasaka / `@Yonoha`; work unit
[Hub #4681](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4681))
for [HTT Proposition 5.5.7.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=522)
(April 9, 2017, printed p. 504 / PDF p. 522, final sentence of the proof):

1. **Positive witness (`N(FinSet)` satisfies all hypotheses of Prop. 5.5.7.10 at `κ = ω`)**:
   - `N(FinSet)` is a non-thin small quasicategory (`finSetOne ⟶ finSetTwo` has distinct morphisms)
     that is `ω`-closed (`isKappaClosed_finSetNerve`), idempotent complete
     (`isIdempotentComplete_finSetNerve`), and yields a concrete object `finSetCatRex` of
     `Cat_∞^{Rex(ω)}` on which `Ind_ω` evaluates to `Ind_ω(N(FinSet))`.
2. **Negative refutation of the printed final proof sentence**:
   - Any hypothetical colimit `Q` of the countable discrete diagram of singletons in `N(FinSet)`
     would satisfy `Hom(Q, {0, 1}) ≃ (ℕ → Bool)` (`hom_finSetTwo_equiv_nat_bool_of_isColimit`),
     contradicting finiteness of `Q`.
   - Consequently `N(FinSet)` and `N(FinSet)↑` fail to admit all small colimits, refuting
     `PrintedProofFinalSentence ℵ₀` and `PrintedProofFinalSentenceULift ℵ₀`.
   - At `κ = Order.succ ℵ₀ > ω`, `kappaSmallSetNerve κ` likewise satisfies all hypotheses of
     Proposition 5.5.7.10 (where `Ind_κ` is a categorical equivalence) yet refutes
     `PrintedProofFinalSentence κ` and `PrintedProofFinalSentenceULift κ`.
3. **Positive `Ind_κ(C)` colimit contrast**:
   - In contrast to `C = N(FinSet)` (and `C = kappaSmallSetNerve κ`), `Ind_κ(C)` DOES admit all
     `u`-small colimits (`admitsSmallColimits_indFinSet`, `correctedProofFinalSentence`), is
     `κ`-compactly generated (`isKappaCompactlyGenerated_indFinSet`), and its `κ`-compact
     subcategory `Ind_κ(C)^κ` is `κ`-closed (`indFinSetCompact_isKappaClosed`).
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.CompactlyGeneratedLocalization
open HigherToposTheory.CompactlyGeneratedProofErratum
open scoped Simplicial Cardinal

namespace CompactlyGeneratedProofErratumExample

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

/-! ### 1. Positive witness: `N(FinSet)` satisfies all hypotheses of HTT Prop. 5.5.7.10 -/

/-- `FinSetCat` is genuinely non-thin: the two inclusions `finSetOne ⟶ finSetTwo` are distinct. -/
theorem finSetOne_to_finSetTwo_nontrivial :
    (ULift.up (fun _ : Fin 1 ↦ (0 : Fin 2)) : finSetOne.{u} ⟶ finSetTwo.{u}) ≠
      ULift.up (fun _ : Fin 1 ↦ (1 : Fin 2)) := by
  intro h
  have h0 := congrFun (congrArg ULift.down h) (0 : Fin 1)
  exact Fin.zero_ne_one h0

/-- `N(FinSet)` satisfies all hypotheses of HTT Proposition 5.5.7.10 at `κ = ω`, and is
additionally idempotent complete. -/
theorem finSetNerve_hypotheses :
    IsKappaClosed finSetNerve.{u} Cardinal.aleph0.{u} ∧
      IsIdempotentComplete finSetNerve.{u} :=
  ⟨isKappaClosed_finSetNerve, isIdempotentComplete_finSetNerve⟩

/-- On `finSetCatRex : CatRexObject.{u} ℵ₀`, the Proposition 5.5.7.10 localization functor
`Ind_ω` evaluates (up to isomorphism in `h(Pr^L_ω)`) to `Ind_ω(N(FinSet))`. -/
theorem indKappa_finSet_iso :
    Nonempty
      (HomotopyCategory.mk ((indKappaRexFunctor.{u} Cardinal.aleph0.{u}
          Cardinal.isRegular_aleph0).app (op ⦋0⦌)
          ((coherentNerveVertexEquiv (catRexSimplicial Cardinal.aleph0.{u})).symm
            finSetCatRex.{u})) ≅
        HomotopyCategory.mk
          ((coherentNerveVertexEquiv
              (CompactlyGeneratedLocalization.prLKappaSimplicial Cardinal.aleph0.{u})).symm
            (indObjectsPrLKappa isKappaClosed_finSetNerve))) :=
  indKappaRexFunctor_obj_iso_indObjects Cardinal.isRegular_aleph0 finSetCatRex.{u}
    isKappaClosed_finSetNerve (eqToHom finSetCatRex_carrier.{u}.symm)
    (MorphismProperty.of_isIso (P := categoricalEquivalences) _)

/-! ### 2. Negative refutation of the printed final proof sentence at `κ = ω` -/

/-- At `κ = ω`, `N(FinSet)` admits finite colimits (`IsKappaClosed`), yet has no countable
coproduct of singletons and fails `AdmitsSmallColimits`, refuting the printed final sentence. -/
theorem finSet_refutes_printedProofFinalSentence :
    IsKappaClosed finSetNerve.{u} Cardinal.aleph0.{u} ∧
      ¬ AdmitsColimitsIndexedBy smallShapes.{u, u} finSetNerve.{u} ∧
      ¬ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} finSetNerveULift.{u} ∧
      ¬ PrintedProofFinalSentence Cardinal.aleph0.{u} ∧
      ¬ PrintedProofFinalSentenceULift Cardinal.aleph0.{u} :=
  ⟨isKappaClosed_finSetNerve,
    not_admitsColimitsIndexedBy_smallShapes_finSetNerve,
    not_admitsSmallColimits_finSetNerveULift,
    not_printedProofFinalSentence_aleph0,
    not_printedProofFinalSentenceULift Cardinal.isRegular_aleph0⟩

/-- Direct instantiation of the `#4504` bijection `Hom(Q, {0, 1}) ≃ (ℕ → Bool)` showing why no
colimit of `natSingletonDiagram` can exist in `N(FinSet)`. -/
theorem natSingleton_hom_two_bijection
    {q : simplicialRightCone (nerve (Discrete (ULift.{u} ℕ))) ⟶ finSetNerve.{u}}
    (hbase : simplicialRightConeDiagram.app (nerve (Discrete (ULift.{u} ℕ))) ≫ q =
      natSingletonDiagram.{u})
    (hcol : IsColimitDiagram q) :
    Nonempty ((nerveEquiv (rightConePoint q) ⟶ finSetTwo.{u}) ≃ (ℕ → Bool)) :=
  hom_finSetTwo_equiv_nat_bool_of_isColimit hbase hcol

/-! ### 3. Positive `Ind_ω(N(FinSet))` contrast -/

/-- While `N(FinSet)↑` fails to admit all small colimits, `Ind_ω(N(FinSet))` DOES admit all small
colimits, is `ω`-compactly generated, and its `ω`-compact subcategory `Ind_ω(N(FinSet))^ω` is
`ω`-closed. -/
theorem indFinSet_positive_contrast :
    ¬ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} finSetNerveULift.{u} ∧
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1}
        (indObjects finSetNerve.{u} Cardinal.aleph0.{u} : SSet.{u + 1}) ∧
      HigherToposTheory.IsKappaCompactlyGeneratedQuasicategory.{u, u + 1}
        (indObjects finSetNerve.{u} Cardinal.aleph0.{u} : SSet.{u + 1}) Cardinal.aleph0.{u} ∧
      IsKappaClosed
        (kappaCompactObjectSubcategory.{u + 1, u, u}
          (indObjects finSetNerve.{u} Cardinal.aleph0.{u} : SSet.{u + 1})
          Cardinal.aleph0.{u} : SSet.{u + 1})
        Cardinal.aleph0.{u} :=
  ⟨not_admitsSmallColimits_finSetNerveULift,
    admitsSmallColimits_indFinSet,
    isKappaCompactlyGenerated_indFinSet,
    indFinSetCompact_isKappaClosed⟩

/-! ### 4. Uncountable regular cardinal witness (`κ = Order.succ ℵ₀ > ω`) -/

/-- At `κ = Order.succ ℵ₀ > ω`, `kappaSmallSetNerve κ` is `κ`-closed and idempotent complete
(and `Ind_κ` is a categorical equivalence), yet `kappaSmallSetNerve κ` fails to admit all small
colimits while `Ind_κ(kappaSmallSetNerve κ)` admits all small colimits. -/
theorem aleph1_erratum_and_contrast :
    let κ : Cardinal.{u} := Order.succ Cardinal.aleph0.{u}
    let hκ : κ.IsRegular := Cardinal.isRegular_succ le_rfl
    IsKappaClosed (kappaSmallSetNerve κ) κ ∧
      IsIdempotentComplete (kappaSmallSetNerve κ) ∧
      ¬ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (kappaSmallSetNerveULift κ) ∧
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1}
        (indObjects (kappaSmallSetNerve κ) κ : SSet.{u + 1}) ∧
      ¬ PrintedProofFinalSentence κ ∧
      categoricalEquivalences (indKappaRexFunctor.{u} κ hκ) := by
  let κ : Cardinal.{u} := Order.succ Cardinal.aleph0.{u}
  let hκ : κ.IsRegular := Cardinal.isRegular_succ le_rfl
  exact ⟨isKappaClosed_kappaSmallSetNerve hκ,
    isIdempotentComplete_kappaSmallSetNerve κ,
    not_admitsSmallColimits_kappaSmallSetNerveULift hκ,
    (correctedProofFinalSentence (isKappaClosed_kappaSmallSetNerve hκ)).2.1,
    not_printedProofFinalSentence hκ,
    categoricalEquivalences_indKappaRexFunctor_of_aleph0_lt hκ (Order.lt_succ _)⟩

end

end CompactlyGeneratedProofErratumExample
