module

import HigherToposTheory.Chapter6.NToposCanonicalSetting
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
Examples for `HigherToposTheory.Chapter6.NToposCanonicalSetting`.

For every small ∞-category `A`, the ∞-category `X = P(A)` of presheaves satisfies hypotheses (i)
and (ii) of HTT Proposition 6.4.3.6: it is presentable (HTT Example 5.5.1.8,
`isPresentableQuasicategory_printedPresheaves`), and its small colimits are universal
(`functorSpaces_hasSmallUniversalColimits`). Both are proved on main, not assumed, so
`SiteSheaves.exists_canonicalSetting_of_isPresentable` produces the setting of 6.2.4.6 for `P(A)`:
a regular cardinal `τ`, a small ∞-category `C` with pullbacks, equivalent to the `τ`-compact
presheaves, and a localization `F ⊣ G` with `G` fully faithful. The second example
reads off the right adjoint `G : P(A) → P(C)` and its canonical-topology inputs; the third
specializes to `A = Δ[0]`, where `P(A)` is the ∞-category of spaces.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial

namespace NToposCanonicalSettingExamples

universe u

/-- **The setting of 6.2.4.6 for presheaves.** Hypotheses (i) and (ii) for `P(A)` are discharged
from main, and the first half of the proof of HTT Proposition 6.4.3.6 applies. -/
theorem exists_canonicalSetting_printedPresheaves (A : SSet.{u}) :
    ∃ (τ : Cardinal.{u}) (C : SSet.{u}) (_ : C.Quasicategory)
      (F : presheaves C ⟶ printedPresheaves A) (G : printedPresheaves A ⟶ presheaves C),
      τ.IsRegular ∧ IsQuasicategoryLeftAdjoint F G ∧ SimplicialMap.IsFullyFaithful G ∧
      IsCartesianFibration (arrowEndpoint C 1) ∧
      HigherToposTheory.IsLeftExact (printedYonedaEmbedding C ≫ F) ∧
      MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F) ∧
      ∀ x : (printedPresheaves A) _⦋0⦌,
        essentialImageProperty (printedYonedaEmbedding C ≫ F) (HomotopyCategory.mk x) ↔
          IsKappaCompactObject.{u + 1, u, u} τ x := by
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨τ, C, _, F, G, hτ, -, -, -, hess, adj, hG, hC, hfl, -, hgen, -, -⟩ :=
    SiteSheaves.exists_canonicalSetting_of_isPresentable
      (isPresentableQuasicategory_printedPresheaves A)
      (functorSpaces_hasSmallUniversalColimits _)
  exact ⟨τ, C, inferInstance, F, G, hτ, adj, hG, hC, hfl, hgen, hess⟩

/-- Every `τ`-compact presheaf on `A` is, up to equivalence, a value of `f = F ∘ j`, and `f` is
left exact: `C` is a small model of the `τ`-compact objects of `P(A)`, which are stable under finite
limits by Lemma 6.4.3.5. -/
example (A : SSet.{u}) : ∃ (τ : Cardinal.{u}) (C : SSet.{u}) (_ : C.Quasicategory)
    (F : presheaves C ⟶ printedPresheaves A),
    HigherToposTheory.IsLeftExact (printedYonedaEmbedding C ≫ F) ∧
      ∀ x : (printedPresheaves A) _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ x →
        ∃ c : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌,
          Nonempty (HomotopyCategory.mk ((printedYonedaEmbedding C ≫ F).app (op ⦋0⦌) c) ≅
            HomotopyCategory.mk x) := by
  obtain ⟨τ, C, _, F, -, -, -, -, -, hfl, -, hess⟩ := exists_canonicalSetting_printedPresheaves A
  refine ⟨τ, C, inferInstance, F, hfl, fun x hx ↦ ?_⟩
  obtain ⟨c, ⟨φ⟩⟩ := (hess x).2 hx
  obtain ⟨c, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
  exact ⟨c, ⟨φ⟩⟩

/-- The case `A = Δ[0]`: the ∞-category of spaces, as presheaves on a point. -/
example : ∃ (C : SSet.{0}) (_ : C.Quasicategory)
    (F : presheaves C ⟶ printedPresheaves (Δ[0] : SSet.{0}))
    (G : printedPresheaves (Δ[0] : SSet.{0}) ⟶ presheaves C),
    IsQuasicategoryLeftAdjoint F G ∧ SimplicialMap.IsFullyFaithful G ∧
      IsCartesianFibration (arrowEndpoint C 1) := by
  obtain ⟨-, C, _, F, G, -, adj, hG, hC, -⟩ := exists_canonicalSetting_printedPresheaves Δ[0]
  exact ⟨C, inferInstance, F, G, adj, hG, hC⟩

end NToposCanonicalSettingExamples
