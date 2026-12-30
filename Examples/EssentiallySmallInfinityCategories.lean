module

import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories

/-!
# Witnesses for essentially `κ`-small and essentially small `∞`-categories

Concrete positive and negative witnesses for HTT Definition 5.4.1.3
(`HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories`):

* `nerve (Codiscrete ℕ)` and `nerve (Codiscrete ℵ₁.out)` are essentially `κ`-small
  (with finite minimal models) without being `κ`-small.
* `nerve (Discrete ℕ)` is essentially `ℵ₁`-small and essentially small, but not
  essentially `ℵ₀`-small; `nerve (Discrete ℵ₁.out)` is essentially small, but not
  essentially `ℵ₁`-small; `nerve (Discrete (Type 0))` in `SSet.{1}` is not essentially
  `0`-small.
* `FreeEndomorphism.Nerve` separates condition (4) from condition (3) of HTT
  Proposition 5.4.1.2 at `κ = ℵ₀`, while becoming essentially `ℵ₁`-small and essentially
  small upon enlarging the bound.
* The Cartesian projection `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` illustrates HTT Proposition 5.4.1.4
  for both `IsEssentiallyKappaSmall` and `IsEssentiallySmall`.
-/

open CategoryTheory MonoidalCategory SSet
open CartesianMonoidalCategory (snd)
open HigherToposTheory
open HigherToposTheory.EssentiallySmallInfinityCategories
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

/-- The codiscrete nerve on `ℕ` is essentially `ℵ₀`-small (hence essentially `0`-small)
and its chosen minimal model is finite, yet it is not `ℵ₀`-small itself. -/
example :
    IsEssentiallyKappaSmall (nerve (Codiscrete ℕ)) Cardinal.aleph0.{0} ∧
    ¬ IsKappaSmall (nerve (Codiscrete ℕ)) Cardinal.aleph0.{0} ∧
    IsEssentiallySmall.{0} (nerve (Codiscrete ℕ)) := by
  refine ⟨isEssentiallyKappaSmall_nerve_codiscrete ℕ le_rfl, ?_,
    isEssentiallySmall_nerve_codiscrete ℕ⟩
  apply not_isKappaSmall_nerve_codiscrete_of_not_hasCardinalLT
  rw [hasCardinalLT_aleph0_iff]
  intro _
  exact not_finite ℕ

/-- At the uncountable regular cardinal `ℵ₁ = Order.succ ℵ₀`, the codiscrete nerve on
`ℵ₁.out` is essentially `ℵ₁`-small without being `ℵ₁`-small. -/
example :
    let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
    κ.IsRegular ∧ Cardinal.aleph0 < κ ∧
      IsEssentiallyKappaSmall (nerve (Codiscrete κ.out)) κ ∧
      ¬ IsKappaSmall (nerve (Codiscrete κ.out)) κ := by
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  have hreg : κ.IsRegular := Cardinal.isRegular_succ le_rfl
  have hgt : Cardinal.aleph0 < κ := Order.lt_succ Cardinal.aleph0.{0}
  have : Nonempty κ.out := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_out]
    exact ne_of_gt (Cardinal.aleph0_pos.trans hgt)
  refine ⟨hreg, hgt, isEssentiallyKappaSmall_nerve_codiscrete κ.out hgt.le, ?_⟩
  apply not_isKappaSmall_nerve_codiscrete_of_not_hasCardinalLT
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out]
  exact lt_irrefl κ

/-- `nerve (Discrete ℕ)` is not essentially `ℵ₀`-small, but it is essentially `ℵ₁`-small
and hence essentially `0`-small. -/
example :
    ¬ IsEssentiallyKappaSmall (nerve (Discrete ℕ)) Cardinal.aleph0.{0} ∧
    IsEssentiallyKappaSmall (nerve (Discrete ℕ)) (Order.succ Cardinal.aleph0.{0}) ∧
    IsEssentiallySmall.{0} (nerve (Discrete ℕ)) := by
  have hnot : ¬ IsEssentiallyKappaSmall (nerve (Discrete ℕ)) Cardinal.aleph0.{0} := by
    apply not_isEssentiallyKappaSmall_nerve_discrete_of_not_hasCardinalLT
    rw [hasCardinalLT_aleph0_iff]
    intro _
    exact not_finite ℕ
  have hN : HasCardinalLT (nerve (Discrete ℕ)).N (Order.succ Cardinal.aleph0.{0}) := by
    have hinj : Function.Injective (fun s : (nerve (Discrete ℕ)).N ↦ (s.simplex.obj 0).as) := by
      intro x y h
      obtain ⟨n, x, rfl⟩ := x.mk_surjective
      obtain ⟨m, y, rfl⟩ := y.mk_surjective
      have hdim : ∀ {k : ℕ} (s : (nerve (Discrete ℕ)) _⦋k⦌),
          s ∈ (nerve (Discrete ℕ)).nonDegenerate k → k = 0 := by
        intro k s hs
        cases k with
        | zero => rfl
        | succ k =>
          exfalso
          rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hs
          apply hs
          refine ⟨0, Nat.zero_lt_succ k, SimplexCategory.const ⦋k + 1⦌ ⦋0⦌ 0,
            ComposableArrows.mk₀ (s.obj 0), ?_⟩
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
          · exact Discrete.ext (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le i))))
          · apply Subsingleton.elim
      obtain rfl : n = 0 := hdim x.val x.property
      obtain rfl : m = 0 := hdim y.val y.property
      have hxy : x.val = y.val := CategoryTheory.Functor.ext
        (fun i ↦ by
          cases i with
          | mk val hlt =>
            have hv : val = 0 := Nat.lt_one_iff.mp hlt
            subst hv
            exact Discrete.ext h)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
      have hsub : x = y := Subtype.ext hxy
      subst hsub
      rfl
    have hNat : HasCardinalLT ℕ (Order.succ Cardinal.aleph0.{0}) := by
      rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_denumerable]
      exact Order.lt_succ Cardinal.aleph0.{0}
    exact hNat.of_injective _ hinj
  have hSmall : IsEssentiallyKappaSmall (nerve (Discrete ℕ)) (Order.succ Cardinal.aleph0.{0}) :=
    isEssentiallyKappaSmall_of_isKappaSmall hN
  exact ⟨hnot, hSmall, isEssentiallySmall_of_isEssentiallyKappaSmall hSmall⟩

/-- At the uncountable regular cardinal `ℵ₁ = Order.succ ℵ₀`, `nerve (Discrete ℵ₁.out)` is
not essentially `ℵ₁`-small, yet it is still essentially `0`-small (bounded by `ℵ₂`). -/
example :
    let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
    ¬ IsEssentiallyKappaSmall (nerve (Discrete κ.out)) κ ∧
    IsEssentiallySmall.{0} (nerve (Discrete κ.out)) := by
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  refine ⟨not_isEssentiallyKappaSmall_nerve_discrete_out κ, ?_⟩
  rw [isEssentiallySmall_iff_isEssentiallySmallQuasicategory]
  refine ⟨nerve (Discrete κ.out), fun _ ↦ inferInstance, inferInstance, 𝟙 _,
    SSet.categoricalEquivalences.of_isIso _⟩

/-- `nerve (Discrete (Type 0))` in `SSet.{1}` is a genuinely non-essentially-`0`-small
quasicategory. -/
example :
    (nerve (Discrete (Type 0))).Quasicategory ∧
    ¬ IsEssentiallySmall.{0} (nerve (Discrete (Type 0))) :=
  ⟨inferInstance, not_isEssentiallySmall_nerve_discrete_type⟩

/-- Sharp `κ = ℵ₀` separation of conditions (4) and (3) of HTT Proposition 5.4.1.2:
`FreeEndomorphism.Nerve` has a finite simplicial presentation, is NOT essentially
`ℵ₀`-small, and becomes essentially `ℵ₁`-small (hence essentially `0`-small). -/
example :
    HasKappaSmallPresentation FreeEndomorphism.Nerve Cardinal.aleph0.{0} ∧
    ¬ IsEssentiallyKappaSmall FreeEndomorphism.Nerve Cardinal.aleph0.{0} ∧
    IsEssentiallyKappaSmall FreeEndomorphism.Nerve (Order.succ Cardinal.aleph0.{0}) ∧
    IsEssentiallySmall.{0} FreeEndomorphism.Nerve := by
  have hreg : (Order.succ Cardinal.aleph0.{0}).IsRegular := Cardinal.isRegular_succ le_rfl
  have hgt : Cardinal.aleph0.{0} < Order.succ Cardinal.aleph0.{0} :=
    Order.lt_succ Cardinal.aleph0.{0}
  refine ⟨hasKappaSmallPresentation_freeEndomorphismNerve_aleph0,
    not_isEssentiallyKappaSmall_freeEndomorphismNerve_aleph0, ?_,
    isEssentiallySmall_freeEndomorphismNerve⟩
  exact (isEssentiallyKappaSmall_iff_hasKappaSmallPresentation _ hreg hgt).2
    (hasKappaSmallPresentation_freeEndomorphismNerve_aleph0.mono hgt.le)

/-- Compatibility with HTT Proposition 5.4.1.4: for the Cartesian projection
`Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, both `isEssentiallyKappaSmall_of_cartesianFibration` (at `ℵ₁`)
and `isEssentiallySmall_of_cartesianFibration` apply directly. -/
example :
    IsEssentiallyKappaSmall ((Δ[1] : SSet.{0}) ⊗ Δ[1]) (Order.succ Cardinal.aleph0.{0}) ∧
    IsEssentiallySmall.{0} ((Δ[1] : SSet.{0}) ⊗ Δ[1]) := by
  let I : SSet.{0} := Δ[1]
  have hreg : (Order.succ Cardinal.aleph0.{0}).IsRegular := Cardinal.isRegular_succ le_rfl
  have hgt : Cardinal.aleph0.{0} < Order.succ Cardinal.aleph0.{0} :=
    Order.lt_succ Cardinal.aleph0.{0}
  have hI : IsEssentiallyKappaSmall I (Order.succ Cardinal.aleph0.{0}) :=
    isEssentiallyKappaSmall_of_finite hgt.le
  have hId : IsBifibration (𝟙 (I ⊗ I)) := by
    refine ⟨(isCartesianFibration_of_isIso _).innerFibration, ?_, ?_⟩
    all_goals
      intro n a f sq _
      exact CommSq.HasLift.mk' ⟨f, by simpa only [Category.comp_id] using sq.w.symm, Category.comp_id _⟩
  have hp : IsCartesianFibration (snd I I) := by
    simpa only [Category.id_comp] using hId.isCartesianFibration_snd
  have hFib : ∀ s : I _⦋0⦌,
      IsEssentiallyKappaSmall (Limits.pullback (snd I I) (SSet.const s : (Δ[0] : SSet.{0}) ⟶ I))
        (Order.succ Cardinal.aleph0.{0}) := by
    intro s
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective s
    exact (isEssentiallyKappaSmall_iff_of_iso (productFiberIso I i)).1 hI
  refine ⟨isEssentiallyKappaSmall_of_cartesianFibration hp hreg hgt hI hFib,
    isEssentiallySmall_of_cartesianFibration hp (isEssentiallySmall_of_isEssentiallyKappaSmall hI)
      (fun s ↦ isEssentiallySmall_of_isEssentiallyKappaSmall (hFib s))⟩
