module

import HigherToposTheory.Chapter5.EssentiallySmallSpaces

/-!
# Witnesses and counterexamples for HTT Corollary 5.4.1.5 (Hub `#3405`)

Narrow-import positive witnesses and negative controls exercising the exported theorems of
`HigherToposTheory.Chapter5.EssentiallySmallSpaces`:

* **Connected non-discrete positive witness (`BG (FreeGroup ℕ)` at `κ = ℵ₁`)**:
  `BG (FreeGroup ℕ)` is a connected Kan complex with non-abelian countable `π₁ ≃* FreeGroup ℕ`;
  at `κ = ℵ₁ = Order.succ ℵ₀`, `corollary_5_4_1_5_tfae` yields all six equivalent conditions,
  including `HasKappaSmallHomotopySets`, `IsKappaCompactObject` in `spaces.{0}`, and
  `IsEssentiallyKappaSmall`.
* **Hub `#3405` discrete counterexample (`@ochachacha`)** at `κ = ℵ₁` and at symbolic
  universe `{u}`: `nerve (Discrete κ.out)` is a Kan complex satisfying printed condition (6)
  (`IsEssentiallySmall`) while failing fixed-`κ` conditions (1), (4), (5), and (6_κ).
* **Hub `#3405#issuecomment-7940455631` connected free-group counterexample (`@Yonoha`)** at
  `κ = ℵ₁` and at symbolic universe `{u}`: `BG (FreeGroup κ.out)` is a connected Kan complex
  satisfying printed (6) while failing fixed-`κ` (1), (4), (5), and (6_κ) because `#π₁ = κ`.
* **Hub `#3405#issuecomment-7953709029` ordinary-nerve faithful-comparison bound and finite
  `Bool` controls (`@Yonoha`)**: no faithful functor `SingleObj (Equiv.Perm (Option ℵ₁.out)) ⥤ C`
  lands in an `ℵ₁`-small ordinary nerve, while for `G = Equiv.Perm (Option Bool)` the diagonal
  functor `G ⥤ G × G` maps the two swaps to distinct nondegenerate `1`-simplices whereas the
  constant-one functor keeps the same vertex `F(*)` but degenerates and identifies both swaps.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory
open HigherToposTheory.EssentiallySmallInfinityCategories
open HigherToposTheory.EssentiallySmallSpaces
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Cardinal Simplicial

universe u

/-- Positive non-discrete connected witness: `BG (FreeGroup ℕ)` at `κ = ℵ₁` satisfies all
six fixed-`κ` conditions of corrected HTT Corollary 5.4.1.5. -/
example :
    let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
    Nonempty (π₀ (BG (FreeGroup ℕ))) ∧
      Subsingleton (π₀ (BG (FreeGroup ℕ))) ∧
      HasKappaSmallHomotopySets (BG (FreeGroup ℕ)) κ ∧
      IsKappaCompactObject.{1, 0, 0} κ
        (spaces.ofKan ⟨BG (FreeGroup ℕ), inferInstance⟩) ∧
      IsEssentiallyKappaSmall (BG (FreeGroup ℕ)) κ := by
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  have hκreg : κ.IsRegular := Cardinal.isRegular_succ le_rfl
  have hκ : Cardinal.aleph0.{0} < κ := Order.lt_succ Cardinal.aleph0.{0}
  have hG : HasCardinalLT (FreeGroup ℕ) κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_freeGroup]
    simpa only [Cardinal.mk_denumerable, max_self] using hκ
  have hSmall : IsKappaSmall (BG (FreeGroup ℕ)) κ :=
    isKappaSmall_BG_of_hasCardinalLT hκreg hκ hG
  have h6 : IsEssentiallyKappaSmall (BG (FreeGroup ℕ)) κ :=
    isEssentiallyKappaSmall_of_isKappaSmall hSmall
  have htfae := corollary_5_4_1_5_tfae (BG (FreeGroup ℕ)) hκreg hκ
  exact ⟨nonempty_piZero_BG _, subsingleton_piZero_BG _,
    (htfae.out 6 1).1 h6, (htfae.out 6 5).1 h6, h6⟩

/-- Concrete `κ = ℵ₁` discrete refutation of printed Corollary 5.4.1.5 (6) (`@ochachacha`,
Hub `#3405`): `nerve (Discrete ℵ₁.out)` is essentially small yet violates fixed-`ℵ₁`
(1), (4), (5), and (6_κ). -/
example :
    let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
    IsEssentiallySmall.{0} (nerve (Discrete κ.out)) ∧
      ¬ HasKappaSmallHomotopySets (nerve (Discrete κ.out)) κ ∧
      ¬ IsEssentiallyKappaSmall (nerve (Discrete κ.out)) κ ∧
      ¬ IsKappaCompactObject.{1, 0, 0} κ
          (spaces.ofKan ⟨nerve (Discrete κ.out), kanComplex_nerve_discrete κ.out⟩) ∧
      ¬ (∃ (K : SSet.{0}) (f : K ⟶ nerve (Discrete κ.out)),
          IsKappaSmall K κ ∧ simplicialGeometricWeakEquivalences f) :=
  refute_printed_corollary_5_4_1_5_discrete
    (Cardinal.isRegular_succ le_rfl) (Order.lt_succ Cardinal.aleph0.{0})

/-- Concrete `κ = ℵ₁` connected free-group refutation of printed Corollary 5.4.1.5 (6)
(`@Yonoha`, Hub `#3405#issuecomment-7940455631`). -/
example :
    let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
    Nonempty (π₀ (BG (FreeGroup κ.out))) ∧
      Subsingleton (π₀ (BG (FreeGroup κ.out))) ∧
      IsEssentiallySmall.{0} (BG (FreeGroup κ.out)) ∧
      Cardinal.mk (SimplicialHomotopyGroup (BG (FreeGroup κ.out)) 1
        (bgVertex (FreeGroup κ.out))) = κ ∧
      ¬ HasKappaSmallHomotopySets (BG (FreeGroup κ.out)) κ ∧
      ¬ IsEssentiallyKappaSmall (BG (FreeGroup κ.out)) κ ∧
      ¬ IsKappaCompactObject.{1, 0, 0} κ
          (spaces.ofKan ⟨BG (FreeGroup κ.out), inferInstance⟩) ∧
      ¬ (∃ (K : SSet.{0}) (f : K ⟶ BG (FreeGroup κ.out)),
          IsKappaSmall K κ ∧ simplicialGeometricWeakEquivalences f) :=
  refute_printed_corollary_5_4_1_5_connected
    (Cardinal.isRegular_succ le_rfl) (Order.lt_succ Cardinal.aleph0.{0})

/-- Symbolic-universe `{u}` witness: for every uncountable regular cardinal `κ : Cardinal.{u}`,
both the discrete and connected free-group witnesses refute printed (6) while the corrected
6-way equivalence holds for arbitrary Kan complexes. -/
example {κ : Cardinal.{u}} (hκreg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    IsEssentiallySmall.{u} (BG (FreeGroup κ.out)) ∧
      ¬ HasKappaSmallHomotopySets (BG (FreeGroup κ.out)) κ ∧
      ¬ IsEssentiallyKappaSmall (BG (FreeGroup κ.out)) κ := by
  have h := refute_printed_corollary_5_4_1_5_connected hκreg hκ
  exact ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Ordinary-nerve fixed-cardinal obstruction (`@Yonoha`, Hub `#3405#issuecomment-7953709029`):
no faithful functor `SingleObj (Equiv.Perm (Option κ.out)) ⥤ C` can land in a `κ`-small
ordinary nerve `nerve C`. -/
example {κ : Cardinal.{u}} {C : Type u} [SmallCategory C] (hC : IsKappaSmall (nerve C) κ) :
    ¬ ∃ F : SingleObj (Equiv.Perm (Option κ.out)) ⥤ C, F.Faithful := by
  refine not_exists_faithful_functor_of_isKappaSmall_nerve ?_ hC
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out]
  exact lt_irrefl κ

/-- Finite `Bool` positive and negative controls (`@Yonoha`, Hub `#3405#issuecomment-7953709029`):
diagonal `G ⥤ G × G` yields distinct nondegenerate `1`-simplices and injective `nerveTagSimplex`,
while the constant-one functor keeps the chosen vertex `F(*)` yet degenerates and identifies
both swaps (and fails faithfulness). -/
example :
    Function.Injective (nerveTagSimplex (diagSingleObjFunctor BoolOptionPerm)) ∧
      ¬ Function.Injective (nerveTagSimplex (constOneSingleObjFunctor BoolOptionPerm)) := by
  refine ⟨(injective_nerveTagSimplex_iff_faithful _).2 inferInstance, ?_⟩
  rw [injective_nerveTagSimplex_iff_faithful]
  intro hF
  have h : (optionSwap false : SingleObj.star BoolOptionPerm ⟶ SingleObj.star BoolOptionPerm) =
      optionSwap true :=
    hF.map_injective (X := SingleObj.star BoolOptionPerm) (Y := SingleObj.star BoolOptionPerm) rfl
  exact Bool.false_ne_true (optionSwap_injective h)

example :
    let F := diagSingleObjFunctor BoolOptionPerm
    let eFalse := (nerveMap F).app (op ⦋1⦌) (bgEdge (optionSwap false))
    let eTrue := (nerveMap F).app (op ⦋1⦌) (bgEdge (optionSwap true))
    eFalse ∈ (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).nonDegenerate 1 ∧
      eTrue ∈ (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).nonDegenerate 1 ∧
      eFalse ≠ eTrue :=
  boolDiagFunctor_swaps_nonDegenerate_and_ne

example :
    let F := constOneSingleObjFunctor BoolOptionPerm
    let D := diagSingleObjFunctor BoolOptionPerm
    let v := (nerveMap F).app (op ⦋0⦌) (bgVertex BoolOptionPerm)
    let eFalse := (nerveMap F).app (op ⦋1⦌) (bgEdge (optionSwap false))
    let eTrue := (nerveMap F).app (op ⦋1⦌) (bgEdge (optionSwap true))
    v = (nerveMap D).app (op ⦋0⦌) (bgVertex BoolOptionPerm) ∧
      eFalse = (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).σ 0 v ∧
      eTrue = (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).σ 0 v ∧
      eFalse ∈ (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).degenerate 1 ∧
      eTrue ∈ (nerve (SingleObj (BoolOptionPerm × BoolOptionPerm))).degenerate 1 ∧
      eFalse = eTrue :=
  boolConstOneFunctor_swaps_degenerate_and_eq
