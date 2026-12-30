module

public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter4.LeftConeCofinalReduction
public import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
public import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
public import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams

/-!
# Reducing both conditions of HTT 3.3.4.2 (1) ⇔ (2) to nerves

[HTT Proposition 3.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=236)
(April 9, 2017, printed pp. 218–219). Let `p : X̄ ⟶ K◁` be a Cartesian
fibration classified by `χ : K◁ ⟶ Cat∞ᵒᵖ`. Condition (1) says that `χ` is a
limit diagram, and condition (2) that `X♮ ⊆ X̄♮` is a Cartesian equivalence
over `K◁`. The proof of (1) ⇔ (2) begins by replacing `K` with the nerve of a
small category `C`, using a left cofinal map `g : N(C) ⟶ K`
(Proposition 4.2.3.14).

`exists_nerve_leftConeRestrictionInclusion_iff` proves that this replacement
preserves and reflects condition (2). This file proves the same for condition
(1), and that the replaced fibration is classified by the replaced diagram.

The classifier of Definition 3.3.2.2 (`ClassifiesCartesianFibration`) is
defined on the universe lift of the base. So condition (1) for
`χ : (K◁)↑ ⟶ Cat∞ᵒᵖ` is the limit condition for the diagram
`(K↑)◁ ≅ (K◁)↑ ⟶ Cat∞ᵒᵖ` (`ClassifierLeftConeIsLimit`). Its invariance follows
from three facts. The universe lift of a left cofinal map is left cofinal. The
lift commutes with left cones naturally. A limit diagram stays a limit diagram,
and is detected, after restriction along a left cofinal map of indexing
simplicial sets.
-/

public section

open CategoryTheory Limits MorphismProperty SSet Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-- The universe lift of a left cone is natural in the indexing simplicial set. -/
theorem uliftLeftConeIso_naturality {L K : SSet.{u}} (g : L ⟶ K) :
    (SSet.uliftFunctor.{v, u}).map (simplicialLeftConeFunctor.map g) ≫
        (uliftLeftConeIso.{u, v} K).hom =
      (uliftLeftConeIso.{u, v} L).hom ≫
        simplicialLeftConeFunctor.map ((SSet.uliftFunctor.{v, u}).map g) := by
  have h1 := uliftJoinIso_naturality.{u, v} (𝟙 (Δ[0] : SSet.{u})) g
  simp only [uliftLeftConeIso, uliftStdJoinIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [← Category.assoc, h1, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2

/-- The universe lift of a left cofinal map is left cofinal. -/
theorem isLeftCofinal_ulift {L K : SSet.{u}} {g : L ⟶ K} (hg : IsLeftCofinal g) :
    IsLeftCofinal ((SSet.uliftFunctor.{v, u}).map g) := by
  rw [isLeftCofinal_iff_isCofinal_opFunctor] at hg ⊢
  have h : SSet.opFunctor.map ((SSet.uliftFunctor.{v, u}).map g) =
      (uliftOpIso.{u, v} L).hom ≫ (SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map g) ≫
        (uliftOpIso.{u, v} K).inv := rfl
  rw [h]
  exact (isCofinal_of_isIso _).comp
    (((isCofinal_cofinalLift_iff.{u, v} _).2 hg).comp (isCofinal_of_isIso _))

/-- **Condition (1) of HTT Proposition 3.3.4.2.** A diagram
`χ : (K◁)↑ ⟶ Cat∞ᵒᵖ` on the universe lift of a left cone, as in Definition
3.3.2.2, is a limit of its restriction to `K↑`. The lift of `K◁` is identified
with the left cone on `K↑` by `uliftLeftConeIso`. -/
abbrev ClassifierLeftConeIsLimit {K : SSet.{u}}
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u}) : Prop :=
  IsLimitDiagram ((uliftLeftConeIso.{u, u + 1} K).inv ≫ χ)

/-- Condition (1) of **HTT Proposition 3.3.4.2** is preserved and reflected by
restriction along any left cofinal map of indexing simplicial sets. -/
theorem classifierLeftConeIsLimit_comp_iff_of_isLeftCofinal {L K : SSet.{u}} {g : L ⟶ K}
    (hg : IsLeftCofinal g)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u}) :
    ClassifierLeftConeIsLimit χ ↔
      ClassifierLeftConeIsLimit ((SSet.uliftFunctor.{u + 1, u}).map
        (simplicialLeftConeFunctor.map g) ≫ χ) := by
  have hg' := (isLeftCofinal_iff_isCofinal_opFunctor _).1 (isLeftCofinal_ulift.{u, u + 1} hg)
  refine (isLimitDiagram_restrict_iff_of_op_cofinal hg' _).trans ?_
  unfold ClassifierLeftConeIsLimit
  have h : (uliftLeftConeIso.{u, u + 1} L).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeFunctor.map g) =
      simplicialLeftConeFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map g) ≫
        (uliftLeftConeIso.{u, u + 1} K).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact uliftLeftConeIso_naturality g
  have h2 : (uliftLeftConeIso.{u, u + 1} L).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeFunctor.map g) ≫ χ =
      simplicialLeftConeFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map g) ≫
        (uliftLeftConeIso.{u, u + 1} K).inv ≫ χ := by
    rw [← Category.assoc, h, Category.assoc]
  exact (iff_of_eq (congrArg IsLimitDiagram h2)).symm

/-- **HTT Proposition 3.3.4.2**, reduction of (1) ⇔ (2) to nerves (the first
step of the printed proof of (1) ⇔ (2)). Let `p : X̄ ⟶ K◁` be a Cartesian
fibration and `χ : (K◁)↑ ⟶ Cat∞ᵒᵖ` any diagram. There is a small category
`C` and a left cofinal `g : N(C) ⟶ K` such that, for the base change `p'` of
`p` along `g◁ : N(C)◁ ⟶ K◁` and the restriction `χ' = χ ∘ (g◁)↑`:
* `χ` satisfies condition (1) if and only if `χ'` does;
* `p` satisfies condition (2) if and only if `p'` does;
* if `χ` classifies `p`, then `χ'` classifies `p'`.
So (1) ⇔ (2) for `p` follows from (1) ⇔ (2) for `p'` over `N(C)◁`. -/
theorem exists_nerve_classifierLeftCone_reduction {K Xb : SSet.{u}}
    (p : Xb ⟶ simplicialLeftCone K) (hp : IsCartesianFibration p)
    (χ : (SSet.uliftFunctor.{u + 1, u}).obj (simplicialLeftCone K) ⟶
      ambientOppositeCatInfinity.{u}) :
    ∃ (I : Type u) (_ : SmallCategory I) (g : nerve I ⟶ K), IsLeftCofinal g ∧
      (ClassifierLeftConeIsLimit χ ↔
        ClassifierLeftConeIsLimit ((SSet.uliftFunctor.{u + 1, u}).map
          (simplicialLeftConeFunctor.map g) ≫ χ)) ∧
      (MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion p hp) ↔
        MarkedSSet.IsCartesianEquivalence (MarkedSSet.leftConeRestrictionInclusion
          (pullback.snd p (simplicialLeftConeFunctor.map g))
          (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp))) ∧
      (ClassifiesCartesianFibration p χ →
        ClassifiesCartesianFibration (pullback.snd p (simplicialLeftConeFunctor.map g))
          ((SSet.uliftFunctor.{u + 1, u}).map (simplicialLeftConeFunctor.map g) ≫ χ)) := by
  obtain ⟨I, _, g, hg⟩ := exists_isLeftCofinal_nerve K
  refine ⟨I, inferInstance, g, hg, classifierLeftConeIsLimit_comp_iff_of_isLeftCofinal hg χ,
    ?_, fun h ↦ h.of_isPullback (IsPullback.of_hasPullback _ _)⟩
  rw [MarkedSSet.isCartesianEquivalence_leftConeRestrictionInclusion_iff,
    MarkedSSet.isCartesianEquivalence_leftConeRestrictionInclusion_iff]
  exact MarkedSSet.absoluteCartesianEquivalences_leftConeBase_iff_of_isLeftCofinal g hg p hp
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)

end

end HigherToposTheory
