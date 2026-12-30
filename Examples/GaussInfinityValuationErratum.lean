module

import HigherToposTheory.Chapter7.GaussInfinityValuationErratum

/-!
# Concrete witnesses for the HTT `(ZR3)` / Prop. 7.3.6.10 valuation source-erratum

Exercises the exported theorems of `HigherToposTheory.Chapter7.GaussInfinityValuationErratum`
(formalizing `@Yonoha`'s counterexample and exact Gauss-fiber calculation from
[Hub #4075](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4075)
and
[Hub #4075 comment](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4075#issuecomment-8042872912))
with narrow imports (never importing `HigherToposTheory`):

1. **Counterexample witness on `ℚ_2⟨T⟩` and `ℚ_3⟨T⟩`**: `vInf` is continuous, extends `|·|_p` on
   scalars, fails boundedness on `powerBoundedSubring p` (`vInf p (coord p) = (0, -1) < 0`), cannot
   be repaired by any equivalent valuation (`vInf_equiv_not_bounded`), and is excluded from the
   unit-disk rational open `domain (fiberValuation p) 1 [1, coord p]`.
2. **Non-trivial positive contrast at both the origin `(T)` and a degree-2 irreducible
   `h = T² + T + 1 ∈ 𝔽_2[T]`**: both `vZero 2` and `vPrime 2 h` are bounded on `A°`, belong to the
   unit-disk rational open, are pairwise inequivalent to `vInf 2`, and yet calibrate to the exact
   same rank-1 Gauss seminorm `‖·‖₊`.
3. **Arbitrary-rank classification witness**: an explicit rank-3 refinement in
   `WithTop (ℤ ×ₗ (ℤ ×ₗ ℤ))` is classified uniquely by `existsUnique_fiberValuation_isEquiv` and
   detected as unbounded on `A°` iff its unique fiber index is `infPoint 2`.
4. **Exact specialization fibers and two-chart `ℙ¹` cover**: instantiates `boundedFiberHomeo 2`
   (`closure {η}_Spa ≃ₜ |𝔸¹_{𝔽_2}|`), `rawFiberHomeoProj 2` (`closure {η}_raw ≃ₜ |ℙ¹_{𝔽_2}|`),
   `boundedFiber_image_eq_basicOpen`, and the two-chart cover `unitDiskDomain_union_infChartDomain`.
-/

open Filter Set Topology NNReal
open HigherToposTheory.GaussInfinityValuationErratum
open HigherToposTheory.RationalValuationTopology
open HigherToposTheory.CalibratedValuationSpectrum

namespace HigherToposTheory.GaussInfinityValuationErratum.Examples

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Witness 1 (`p = 2`): `vInf 2` is continuous, extends the scalar `2`-adic valuation, fails
boundedness on `A°` (even under any equivalent valuation), and is excluded from the unit-disk
rational open `domain (fiberValuation 2) 1 [1, T]`. -/
example :
    (let _ : TopologicalSpace (WithTop (ℤ ×ₗ ℤ)) := Preorder.topology _;
      Continuous (vInf 2)) ∧
    (∀ a b : ℚ_[2], vInf 2 (scalar 2 a) ≤ vInf 2 (scalar 2 b) ↔
      Padic.addValuation a ≤ Padic.addValuation b) ∧
    vInf 2 (coord 2) = WithTop.some (toLex ((0 : ℤ), (-1 : ℤ))) ∧
    (coord 2 ∈ powerBoundedSubring 2 ∧ ¬ ∀ f ∈ powerBoundedSubring 2, (0 : WithTop (ℤ ×ₗ ℤ)) ≤ vInf 2 f) ∧
    infPoint 2 ∉ domain (fiberValuation 2) 1 [1, coord 2] :=
  ⟨vInf_continuous 2, vInf_scalar_le_iff 2, vInf_coord 2,
    ⟨coord_mem_powerBoundedSubring 2, vInf_not_bounded_on_powerBounded 2⟩,
    not_mem_unitDiskDomain_vInf 2 (fiberValuation 2) (by rw [fiberValuation_inf])⟩

/-- Witness 1b (`p = 3`): the same counterexample holds on `ℚ_3⟨T⟩`, and no equivalent valuation
into any ordered value monoid can repair `v(T) < 0`. -/
example {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ]
    (v' : AddValuation (TateDisk 3) Γ) (heq : v'.IsEquiv (vInf 3)) :
    v' (coord 3) < 0 ∧ ¬ ∀ f ∈ powerBoundedSubring 3, (0 : Γ) ≤ v' f :=
  vInf_equiv_not_bounded 3 v' heq

/-- The quadratic polynomial `T² + T + 1` is irreducible over `𝔽_2` (no roots in `ZMod 2`). -/
private theorem irreducible_quad_zmod2 :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  let h : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : h.natDegree = 2 := by
    dsimp only [h]
    compute_degree!
  have hne : h ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hnoroot : ∀ a : ZMod 2, Polynomial.eval a h ≠ 0 := by
    intro a
    rw [show h = Polynomial.X ^ 2 + Polynomial.X + 1 from rfl,
      Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    fin_cases a <;> decide
  refine ⟨fun hu => by have h0 : h.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  change h = a * b at hab
  have ha0 : a ≠ 0 := fun h0 => hne (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 => hne (by rw [hab, h0, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha1 : a.natDegree = 0
  · left
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_iff_natDegree_eq ha0 |>.mpr ha1)
  · by_cases hb1 : b.natDegree = 0
    · right
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_iff_natDegree_eq hb0 |>.mpr hb1)
    · exfalso
      have ha_deg : a.natDegree = 1 := by omega
      have hroot : ∃ r : ZMod 2, Polynomial.eval r a = 0 := by
        have hlc : a.coeff 1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr ha0
          rwa [Polynomial.leadingCoeff, ha_deg] at this
        let r : ZMod 2 := -a.coeff 0 / a.coeff 1
        refine ⟨r, ?_⟩
        have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
          ext n
          rcases n with _ | _ | n
          · simp
          · simp
          · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
              Polynomial.coeff_C, ite_eq_right (fun hn => by omega),
              ite_eq_right (fun hn => by omega), mul_zero, add_zero]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        conv_lhs => rw [ha_eq]
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_C, show r = -a.coeff 0 / a.coeff 1 from rfl,
          mul_div_cancel₀ _ hlc, neg_add_cancel]
      rcases hroot with ⟨r, hr⟩
      have hhr : Polynomial.eval r h = 0 := by
        rw [hab, Polynomial.eval_mul, hr, zero_mul]
      exact hnoroot r hhr

/-- Witness 2 (moving positive contrast): on `ℚ_2⟨T⟩`, the origin refinement `vZero 2`, the
non-origin degree-2 closed point `closedPoint 2 irreducible_quad_zmod2`, and the bad raw point
`vInf 2` are pairwise inequivalent, the first two lie in `domain (fiberValuation 2) 1 [1, T]`
and are bounded on `A°`, yet all three calibrate to the exact same rank-1 Gauss seminorm `‖·‖₊`. -/
example :
    let xQuad := closedPoint 2 irreducible_quad_zmod2
    (∀ f ∈ powerBoundedSubring 2, (0 : WithTop (ℤ ×ₗ ℤ)) ≤ vZero 2 f) ∧
    (∀ f ∈ powerBoundedSubring 2, (0 : WithTop (ℤ ×ₗ ℤ)) ≤ fiberValuation 2 xQuad f) ∧
    xQuad ∈ domain (fiberValuation 2) 1 [1, coord 2] ∧
    ¬ (vInf 2).IsEquiv (vZero 2) ∧
    ¬ (fiberValuation 2 (infPoint 2)).IsEquiv (fiberValuation 2 xQuad) ∧
    (∀ f : TateDisk 2,
      calibratedSeminorm (G := ℤ ×ₗ ℤ) (vInf 2) (scalar 2) nnNormHom (pUnit 2)
        (vInf_pUnit 2) (vInf_balls_open 2) (scalar_p_nilpotent 2) f =
      calibratedSeminorm (G := ℤ ×ₗ ℤ) (fiberValuation 2 xQuad) (scalar 2) nnNormHom (pUnit 2)
        (fiberValuation_pUnit 2 xQuad) (fiberValuation_balls_open 2 xQuad)
        (scalar_p_nilpotent 2) f) := by
  dsimp only
  let xQuad := closedPoint 2 irreducible_quad_zmod2
  have hne : xQuad ≠ infPoint 2 := some_ne_inf 2 _
  refine ⟨vZero_bounded_on_powerBounded 2,
    (fiberValuation_powerBounded_iff 2 xQuad).mpr hne,
    mem_unitDiskDomain_of_powerBounded 2 (fiberValuation 2)
      ((fiberValuation_powerBounded_iff 2 xQuad).mpr hne),
    not_isEquiv_vInf_vZero 2,
    fun heq => hne.symm ((fiberValuation_isEquiv_iff 2 (infPoint 2) xQuad).mp heq),
    fun f => by rw [calibratedSeminorm_vInf, fiberValuation_calibratedSeminorm]⟩

/-- Witness 3 (arbitrary-rank classification on a rank-3 value group `ℤ ×ₗ (ℤ ×ₗ ℤ)`):
lifting `degreeAddVal 2` into `WithTop (ℤ ×ₗ ℤ)` via the first coordinate produces a rank-3
Gauss refinement `w₃ : AddValuation (TateDisk 2) (WithTop (ℤ ×ₗ (ℤ ×ₗ ℤ)))` that specializes from
`gaussAddVal 2`, and `existsUnique_fiberValuation_isEquiv` classifies it uniquely to `infPoint 2`. -/
example :
    ∃ (w₃ : AddValuation (TateDisk 2) (WithTop (ℤ ×ₗ (ℤ ×ₗ ℤ)))),
      (∀ f, w₃ f = ⊤ ↔ f = 0) ∧
      (∀ f g, w₃ f ≤ w₃ g → gaussAddVal 2 f ≤ gaussAddVal 2 g) ∧
      (∃! x : RawGaussFiber 2, w₃.IsEquiv (fiberValuation 2 x)) ∧
      w₃.IsEquiv (fiberValuation 2 (infPoint 2)) ∧
      ¬ ∀ f ∈ powerBoundedSubring 2, (0 : WithTop (ℤ ×ₗ (ℤ ×ₗ ℤ))) ≤ w₃ f := by
  let emb : ℤ →+o (ℤ ×ₗ ℤ) :=
    { toFun := fun n => toLex (n, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun a b => by
        apply ofLex.injective; ext <;> simp
      monotone' := fun a b hab => by
        rw [Prod.Lex.le_iff]
        rcases lt_or_eq_of_le hab with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, le_rfl⟩ }
  let liftEmb : WithTop ℤ →+o WithTop (ℤ ×ₗ ℤ) :=
    { __ := emb.toAddMonoidHom.withTopMap
      monotone' := emb.toOrderHom.withTopMap.monotone }
  let wPoly : AddValuation (Polynomial (ZMod 2)) (WithTop (ℤ ×ₗ ℤ)) :=
    (degreeAddVal 2).map liftEmb rfl
  have hwPoly_supp : ∀ P : Polynomial (ZMod 2), wPoly P = ⊤ ↔ P = 0 := by
    intro P
    change WithTop.map emb (degreeAddVal 2 P) = ⊤ ↔ P = 0
    rw [WithTop.map_eq_top_iff, degreeAddVal_top_iff]
  let w₃ : AddValuation (TateDisk 2) (WithTop (ℤ ×ₗ (ℤ ×ₗ ℤ))) :=
    gaussRefinement 2 wPoly hwPoly_supp
  have hsupp : ∀ f, w₃ f = ⊤ ↔ f = 0 := gaussRefinement_top_iff 2 wPoly hwPoly_supp
  have href : ∀ f g, w₃ f ≤ w₃ g → gaussAddVal 2 f ≤ gaussAddVal 2 g := by
    intro f g hfg
    by_cases hf : f = 0
    · subst hf
      rw [w₃.map_zero, top_le_iff, hsupp] at hfg
      subst hfg; exact le_rfl
    by_cases hg : g = 0
    · subst hg; simp
    obtain ⟨vf, _, heqf⟩ := gaussRefinement_of_ne_zero 2 wPoly hwPoly_supp hf
    obtain ⟨vg, _, heqg⟩ := gaussRefinement_of_ne_zero 2 wPoly hwPoly_supp hg
    change w₃ f = _ at heqf
    change w₃ g = _ at heqg
    rw [heqf, heqg, WithTop.coe_le_coe, Prod.Lex.le_iff] at hfg
    rw [gaussAddVal_of_ne_zero 2 hf, gaussAddVal_of_ne_zero 2 hg, WithTop.coe_le_coe]
    rcases hfg with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have heq_inf : w₃.IsEquiv (fiberValuation 2 (infPoint 2)) := by
    rw [fiberValuation_inf]
    intro b a
    by_cases ha : a = 0
    · subst ha
      change w₃ 0 ≤ w₃ b ↔ vInf 2 0 ≤ vInf 2 b
      simp only [AddValuation.map_zero, top_le_iff, hsupp]
      exact (gaussRefinement_top_iff 2 (degreeAddVal 2) (degreeAddVal_top_iff 2) b).symm
    by_cases hb : b = 0
    · subst hb
      change w₃ a ≤ w₃ 0 ↔ vInf 2 a ≤ vInf 2 0
      simp
    change w₃ a ≤ w₃ b ↔ vInf 2 a ≤ vInf 2 b
    obtain ⟨va, hva, heqa⟩ := gaussRefinement_of_ne_zero 2 wPoly hwPoly_supp ha
    obtain ⟨vb, hvb, heqb⟩ := gaussRefinement_of_ne_zero 2 wPoly hwPoly_supp hb
    obtain ⟨da, hda, hia⟩ := gaussRefinement_of_ne_zero 2 (degreeAddVal 2) (degreeAddVal_top_iff 2) ha
    obtain ⟨db, hdb, hib⟩ := gaussRefinement_of_ne_zero 2 (degreeAddVal 2) (degreeAddVal_top_iff 2) hb
    change w₃ a = _ at heqa
    change w₃ b = _ at heqb
    change vInf 2 a = _ at hia
    change vInf 2 b = _ at hib
    rw [heqa, heqb, hia, hib, WithTop.coe_le_coe, WithTop.coe_le_coe]
    rw [Prod.Lex.le_iff (x := toLex (gaussInt 2 a, va)),
      Prod.Lex.le_iff (x := toLex (gaussInt 2 a, da))]
    have hva_eq : va = emb da := by
      have h1 : WithTop.some va = WithTop.map emb (degreeAddVal 2 (resPoly 2 ha)) := hva
      rw [← hda] at h1
      exact WithTop.coe_injective h1
    have hvb_eq : vb = emb db := by
      have h1 : WithTop.some vb = WithTop.map emb (degreeAddVal 2 (resPoly 2 hb)) := hvb
      rw [← hdb] at h1
      exact WithTop.coe_injective h1
    have hord : va ≤ vb ↔ da ≤ db := by
      rw [hva_eq, hvb_eq]
      change toLex (da, (0 : ℤ)) ≤ toLex (db, (0 : ℤ)) ↔ da ≤ db
      rw [Prod.Lex.le_iff]
      exact ⟨fun h => by rcases h with hlt | ⟨heq, _⟩; exact hlt.le; exact heq.le,
        fun h => by rcases lt_or_eq_of_le h with hlt | heq; exact Or.inl hlt; exact Or.inr ⟨heq, le_rfl⟩⟩
    exact or_congr Iff.rfl (and_congr Iff.rfl hord)
  refine ⟨w₃, hsupp, href, existsUnique_fiberValuation_isEquiv 2 w₃ hsupp href, heq_inf, ?_⟩
  rw [powerBounded_iff_ne_inf_of_isEquiv 2 w₃ heq_inf]
  exact not_not.mpr rfl

/-- Witness 4: exact specialization closures `closure {η}_Spa ≃ₜ |𝔸¹_{𝔽_2}|` and
`closure {η}_raw ≃ₜ |ℙ¹_{𝔽_2}|`, matching the standard affine open `D_+(X₀)` and covered by the
two rational disk charts `|T| ≤ 1` and `|T⁻¹| ≤ 1`. -/
example :
    closure ({etaPoint 2} : Set (RawGaussFiber 2)) = Set.univ ∧
    closure ({etaBounded 2} : Set (BoundedGaussFiber 2)) = Set.univ ∧
    Nonempty (BoundedGaussFiber 2 ≃ₜ PrimeSpectrum (Polynomial (ZMod 2))) ∧
    Nonempty (RawGaussFiber 2 ≃ₜ ProjLine 2) ∧
    (rawFiberHomeoProj 2) ''
        (Set.range (Subtype.val : BoundedGaussFiber 2 → RawGaussFiber 2)) =
      (ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod 2))
        (MvPolynomial.X (0 : Fin 2)) : Set (ProjLine 2)) ∧
    infPoint 2 ∈ domain (fiberValuation 2) (coord 2) [1, coord 2] ∧
    domain (fiberValuation 2) 1 [1, coord 2] ∪ domain (fiberValuation 2) (coord 2) [1, coord 2] =
      Set.univ :=
  ⟨closure_eta_raw 2, closure_eta_bounded 2, ⟨boundedFiberHomeo 2⟩, ⟨rawFiberHomeoProj 2⟩,
    boundedFiber_image_eq_basicOpen 2, infPoint_mem_infChartDomain 2,
    unitDiskDomain_union_infChartDomain 2⟩

end
end HigherToposTheory.GaussInfinityValuationErratum.Examples
