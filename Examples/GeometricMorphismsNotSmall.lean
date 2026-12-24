module

import HigherToposTheory.Chapter6.GeometricMorphismsNotSmall

/-!
# Examples for HTT Warning 6.3.1.12

Non-vacuous positive and negative witnesses for HTT Warning 6.3.1.12:

1. **Non-smallness of `Fun_*(𝒮, 𝒫(N(FinSetᵒᵖ)))` and `Fun^*(𝒫(N(FinSetᵒᵖ)), 𝒮)`**:
   the ∞-category of geometric morphisms from `spaces.{0}` to `classifyingToposOfSets.{0}`
   (and its homotopy category, as well as the `ClosedComplementSubtopos.geometricMorphisms` model
   and the dual `inverseImageFunctors`) is not essentially `0`-small.
2. **Explicit non-equivalent geometric morphisms**:
   `geometricMorphismOfType PEmpty` and `geometricMorphismOfType PUnit` (and `geometricMorphismOfType Bool`
   and `geometricMorphismOfType ℕ`) have non-homotopic pushforwards and inverse images, distinguished
   by evaluating on `universalObject` and taking `spacesπ₀`.
3. **Classical abelian-group witness and additional fact for `Type 0`**:
   neither `AddCommGrpCat.{0}` (cited in Warning 6.3.1.12) nor `Type 0` (additional fact) is
   essentially `0`-small.
4. **Positive contrast (`Fun_*(𝒮, 𝒮)`)**:
   geometric morphisms `spaces.{0} ⟶ spaces.{0}` exist (via `idGeometricMorphismSpaces`),
   every geometric morphism `spaces.{0} ⟶ spaces.{0}` is homotopic to `𝟙 spaces.{0}`, and both
   `Fun_*(𝒮, 𝒮)` and `Fun^*(𝒮, 𝒮)` are essentially `0`-small (as quasicategories and on homotopy
   categories).
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.GeometricMorphismsNotSmall
open scoped Simplicial

namespace HigherToposTheoryExamples.GeometricMorphismsNotSmall

-- 1. Negative witness (HTT Warning 6.3.1.12): `Fun_*(𝒮, 𝒫(N(FinSetᵒᵖ)))` is not essentially small.
example :
    IsInfinityTopos.{0, 1} spaces.{0} ∧
    IsInfinityTopos.{0, 1} classifyingToposOfSets.{0} ∧
    ¬ IsEssentiallySmallQuasicategory.{0} (funLower spaces.{0} classifyingToposOfSets.{0} : SSet.{1}) ∧
    ¬ EssentiallySmall.{0} (funLower spaces.{0} classifyingToposOfSets.{0} : SSet.{1}).HomotopyCategory ∧
    ¬ IsEssentiallySmallQuasicategory.{0}
      (ClosedComplementSubtopos.geometricMorphisms spaces.{0} classifyingToposOfSets.{0} : SSet.{1}) ∧
    ¬ IsEssentiallySmallQuasicategory.{0}
      (inverseImageFunctors classifyingToposOfSets.{0} spaces.{0} : SSet.{1}) :=
  ⟨isInfinityTopos_spaces.{0},
    isInfinityTopos_classifyingToposOfSets.{0},
    not_isEssentiallySmallQuasicategory_funLower.{0},
    not_essentiallySmall_homotopyCategory_funLower.{0},
    not_isEssentiallySmallQuasicategory_closedComplementSubtopos_geometricMorphisms.{0},
    not_isEssentiallySmallQuasicategory_inverseImageFunctors.{0}⟩

-- 2. Non-vacuous distinct geometric morphisms `𝒮 ⟶ 𝒫(N(FinSetᵒᵖ))` recovering `PEmpty`, `PUnit`,
-- `Bool`, and `ℕ` on `spacesπ₀` at `universalObject`.
example :
    ¬ AreHomotopic (geometricMorphismOfType PEmpty.{1}).pushforward
      (geometricMorphismOfType PUnit.{1}).pushforward := by
  intro h
  have hmk := cardinal_eq_of_areHomotopic_pushforward h
  have hne : Cardinal.mk PEmpty.{1} ≠ Cardinal.mk PUnit.{1} := by
    simp
  exact hne hmk

example :
    ¬ AreHomotopic (geometricMorphismOfType Bool).pushforward
      (geometricMorphismOfType ℕ).pushforward := by
  intro h
  obtain ⟨e⟩ := Cardinal.eq.1 (cardinal_eq_of_areHomotopic_pushforward h)
  have : Finite ℕ := Finite.of_equiv Bool e
  exact not_finite ℕ

example :
    Nonempty (spacesπ₀.obj (HomotopyCategory.mk
      ((inverseImageOfType Bool).app (op ⦋0⦌) universalObject)) ≃ Bool) :=
  nonempty_spacesπ₀Equiv_inverseImageOfType Bool

-- 3. Classical abelian-group witness cited in Warning 6.3.1.12, plus the additional fact for Type 0.
example : ¬ EssentiallySmall.{0} AddCommGrpCat.{0} ∧ ¬ EssentiallySmall.{0} (Type 0) :=
  ⟨not_essentiallySmall_addCommGrpCat.{0}, not_essentiallySmall_type.{0}⟩

-- 4. Positive contrast: `Fun_*(𝒮, 𝒮)` and `Fun^*(𝒮, 𝒮)` ARE essentially small and inhabited.
example :
    idGeometricMorphismSpaces.{0}.pushforward = 𝟙 spaces.{0} ∧
    IsEssentiallySmallQuasicategory.{0} (funLower spaces.{0} spaces.{0} : SSet.{1}) ∧
    EssentiallySmall.{0} (funLower spaces.{0} spaces.{0} : SSet.{1}).HomotopyCategory ∧
    IsEssentiallySmallQuasicategory.{0} (inverseImageFunctors spaces.{0} spaces.{0} : SSet.{1}) ∧
    EssentiallySmall.{0} (inverseImageFunctors spaces.{0} spaces.{0} : SSet.{1}).HomotopyCategory :=
  ⟨idGeometricMorphismSpaces_pushforward.{0},
    isEssentiallySmallQuasicategory_funLower_spaces.{0},
    essentiallySmall_homotopyCategory_funLower_spaces.{0},
    isEssentiallySmallQuasicategory_inverseImageFunctors_spaces.{0},
    essentiallySmall_homotopyCategory_inverseImageFunctors_spaces.{0}⟩

-- Any two geometric morphisms `𝒮 ⟶ 𝒮` have homotopic pushforwards and inverse images.
example (φ ψ : GeometricMorphism.{0, 1} spaces.{0} spaces.{0}) :
    AreHomotopic φ.pushforward ψ.pushforward ∧ AreHomotopic φ.inverseImage ψ.inverseImage :=
  ⟨(areHomotopic_pushforward_id_of_spaces φ).trans (areHomotopic_pushforward_id_of_spaces ψ).symm,
    (areHomotopic_inverseImage_id_of_spaces φ).trans
      (areHomotopic_inverseImage_id_of_spaces ψ).symm⟩

end HigherToposTheoryExamples.GeometricMorphismsNotSmall
