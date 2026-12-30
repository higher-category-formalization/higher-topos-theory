module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonNormalization
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonDescent
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Relative normalization on the walking arrow

The vertex paths are arbitrary paths over their fixed projections. On each
leg we construct a triangle of twisted arrows by filling inner horns in the
target. Its long side is the original leg, its terminal side the prescribed
path, and its initial side repeats the required outer vertex. The resulting
squares agree on the common long edge of the original section.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet AugmentedSimplexCategory
open LeanFormalizations.Quasicategories SimplicialSquareGluing
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit
noncomputable section
variable {C : SSet.{u}}

local macro "check_index" : tactic => `(tactic| (
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl))

private def d {n : ℕ} (i : Fin (n+2)) (x : (Δ[n+1] : SSet.{u}) ⟶ C) := stdSimplex.δ i ≫ x

private theorem dd {n : ℕ} (i j : Fin (n+2))
    (x : (Δ[n+2] : SSet.{u}) ⟶ C) (h : i ≤ j := by decide) :
    d i (d j.succ x) = d j (d i.castSucc x) := by
  unfold d
  rw [← Category.assoc, stdSimplex.δ_comp_δ h, Category.assoc]

private theorem fill [C.Quasicategory] {n : ℕ} (i : Fin (n+3))
    (f : Fin (n+3) → ((Δ[n+1] : SSet.{u}) ⟶ C))
    (hf : ∀ j k : Fin (n+3), j ≠ i → k ≠ i → (h : j < k) →
      d (k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) h))) (f j) =
      d (j.castPred (ne_of_lt (lt_of_lt_of_le h (Fin.le_last k)))) (f k))
    (hl : 0 < i := by decide) (hr : i < Fin.last _ := by decide) :
    ∃ x : (Δ[n+2] : SSet.{u}) ⟶ C, ∀ j, j ≠ i → d j x = f j := by
  have h := (horn.isCompatible_iff (i := i) (fun j _ ↦ f j)).mpr hf
  obtain ⟨x, hx⟩ := SSet.Quasicategory.hornFilling hl hr h.desc
  refine ⟨x, fun j hj ↦ ?_⟩
  erw [d, ← h.ι_desc j hj, hx, ← Category.assoc, horn.ι_ι]

-- `fillNM` fills the N-dimensional horn missing face M. The compatibility
-- equations and the returned faces are listed in increasing index order.
private theorem fill31 [C.Quasicategory] (a b c : (Δ[2] : SSet.{u}) ⟶ C)
    (e' : d 1 a = d 0 b ∧ d 2 a = d 0 c ∧ d 2 b = d 2 c) :
    ∃ x : (Δ[3] : SSet.{u}) ⟶ C,
      d 0 x = a ∧ d 2 x = b ∧ d 3 x = c := by
  obtain ⟨x, hx⟩ := fill 1 ![a, a, b, c] (by
    intro j k hj hk h
    fin_cases j <;> fin_cases k <;> try exact False.elim (hj rfl)
    all_goals try exact False.elim (hk rfl)
    all_goals try (exfalso; revert h; decide)
    all_goals rcases e' with ⟨e0, e1, e2⟩; assumption)
  exact ⟨x, hx 0 (by decide), hx 2 (by decide), hx 3 (by decide)⟩

private theorem fill32 [C.Quasicategory] (a b c : (Δ[2] : SSet.{u}) ⟶ C)
    (e' : d 0 a = d 0 b ∧ d 2 a = d 0 c ∧ d 2 b = d 1 c) :
    ∃ x : (Δ[3] : SSet.{u}) ⟶ C,
      d 0 x = a ∧ d 1 x = b ∧ d 3 x = c := by
  obtain ⟨x, hx⟩ := fill 2 ![a, b, a, c] (by
    intro j k hj hk h
    fin_cases j <;> fin_cases k <;> try exact False.elim (hj rfl)
    all_goals try exact False.elim (hk rfl)
    all_goals try (exfalso; revert h; decide)
    all_goals rcases e' with ⟨e0, e1, e2⟩; assumption)
  exact ⟨x, hx 0 (by decide), hx 1 (by decide), hx 3 (by decide)⟩

private theorem fill41 [C.Quasicategory] (a b c e : (Δ[3] : SSet.{u}) ⟶ C)
    (e' : d 1 a = d 0 b ∧ d 2 a = d 0 c ∧ d 3 a = d 0 e ∧
      d 2 b = d 2 c ∧ d 3 b = d 2 e ∧ d 3 c = d 3 e) :
    ∃ x : (Δ[4] : SSet.{u}) ⟶ C,
      d 0 x = a ∧ d 2 x = b ∧ d 3 x = c ∧ d 4 x = e := by
  obtain ⟨x, hx⟩ := fill 1 ![a, a, b, c, e] (by
    intro j k hj hk h
    fin_cases j <;> fin_cases k <;> try exact False.elim (hj rfl)
    all_goals try exact False.elim (hk rfl)
    all_goals try (exfalso; revert h; decide)
    all_goals rcases e' with ⟨e0, e1, e2, e3, e4, e5⟩; assumption)
  exact ⟨x, hx 0 (by decide), hx 2 (by decide), hx 3 (by decide), hx 4 (by decide)⟩

private theorem fill42 [C.Quasicategory] (a b c e : (Δ[3] : SSet.{u}) ⟶ C)
    (e' : d 0 a = d 0 b ∧ d 2 a = d 0 c ∧ d 3 a = d 0 e ∧
      d 2 b = d 1 c ∧ d 3 b = d 1 e ∧ d 3 c = d 3 e) :
    ∃ x : (Δ[4] : SSet.{u}) ⟶ C,
      d 0 x = a ∧ d 1 x = b ∧ d 3 x = c ∧ d 4 x = e := by
  obtain ⟨x, hx⟩ := fill 2 ![a, b, a, c, e] (by
    intro j k hj hk h
    fin_cases j <;> fin_cases k <;> try exact False.elim (hj rfl)
    all_goals try exact False.elim (hk rfl)
    all_goals try (exfalso; revert h; decide)
    all_goals rcases e' with ⟨e0, e1, e2, e3, e4, e5⟩; assumption)
  exact ⟨x, hx 0 (by decide), hx 1 (by decide), hx 3 (by decide), hx 4 (by decide)⟩

private theorem fill43 [C.Quasicategory] (a b c e : (Δ[3] : SSet.{u}) ⟶ C)
    (e' : d 0 a = d 0 b ∧ d 1 a = d 0 c ∧ d 3 a = d 0 e ∧
      d 1 b = d 1 c ∧ d 3 b = d 1 e ∧ d 3 c = d 2 e) :
    ∃ x : (Δ[4] : SSet.{u}) ⟶ C,
      d 0 x = a ∧ d 1 x = b ∧ d 2 x = c ∧ d 4 x = e := by
  obtain ⟨x, hx⟩ := fill 3 ![a, b, c, a, e] (by
    intro j k hj hk h
    fin_cases j <;> fin_cases k <;> try exact False.elim (hj rfl)
    all_goals try exact False.elim (hk rfl)
    all_goals try (exfalso; revert h; decide)
    all_goals rcases e' with ⟨e0, e1, e2, e3, e4, e5⟩; assumption)
  exact ⟨x, hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 4 (by decide)⟩

private theorem fill53 [C.Quasicategory] (a b c e f : (Δ[4] : SSet.{u}) ⟶ C)
    (e' : d 0 a = d 0 b ∧ d 1 a = d 0 c ∧ d 3 a = d 0 e ∧
      d 4 a = d 0 f ∧ d 1 b = d 1 c ∧ d 3 b = d 1 e ∧
      d 4 b = d 1 f ∧ d 3 c = d 2 e ∧ d 4 c = d 2 f ∧
      d 4 e = d 4 f) :
    ∃ x : (Δ[5] : SSet.{u}) ⟶ C,
      d 0 x = a ∧ d 1 x = b ∧ d 2 x = c ∧ d 4 x = e ∧ d 5 x = f := by
  obtain ⟨x, hx⟩ := fill 3 ![a, b, c, a, e, f] (by
    intro j k hj hk h
    fin_cases j <;> fin_cases k <;> try exact False.elim (hj rfl)
    all_goals try exact False.elim (hk rfl)
    all_goals try (exfalso; revert h; decide)
    all_goals rcases e' with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩; assumption)
  exact ⟨x, hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 4 (by decide), hx 5 (by decide)⟩

private abbrev dup {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ C) := stdSimplex.σ 0 ≫ x

private theorem d0dup {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ C) : d 0 (dup x) = x := by
  unfold d dup
  erw [← Category.assoc, stdSimplex.δ_comp_σ_self (i := (0 : Fin (n+1))), Category.id_comp]

private theorem d1dup {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ C) : d 1 (dup x) = x := by
  unfold d dup
  erw [← Category.assoc, stdSimplex.δ_comp_σ_succ (i := (0 : Fin (n+1))), Category.id_comp]

private theorem ddup {n : ℕ} (i : Fin (n+2)) (x : (Δ[n+1] : SSet.{u}) ⟶ C)
    (h : 0 < i := by decide) : d i.succ (dup x) = dup (d i x) := by
  unfold d dup
  erw [← Category.assoc, stdSimplex.δ_comp_σ_of_gt (j := (0 : Fin (n+1))) h, Category.assoc]

set_option maxHeartbeats 1200000 in
/-- A relative normalizing triangle in the twisted arrows, in untwisted coordinates.
`0235` is the original leg and `1234` the prescribed path of its tip. We force
`0145` to repeat its first vertex without changing either of those tetrahedra. -/
private theorem exists_leftNormalizingSimplex [C.Quasicategory] (s p : (Δ[3] : SSet.{u}) ⟶ C)
    (h23 : d 0 (d 3 s) = d 2 (d 0 p)) (h02 : d 2 (d 3 s) = d 2 (d 3 p))
    (h34 : d 0 (d 0 p) = dup (d 1 (d 0 (d 0 s)))) :
    ∃ t : (Δ[5] : SSet.{u}) ⟶ C,
      d 1 (d 4 t) = s ∧ d 0 (d 5 t) = p ∧
      d 2 (d 3 t) = dup (d 0 (d 2 (d 3 t))) ∧
      d 3 (d 4 (d 5 t)) = dup (d 2 (d 3 p)) ∧
      d 0 (d 0 (d 0 t)) = dup (d 0 (d 0 s)) := by
  let x012 := dup (d 2 (d 3 p))
  let x014 := dup (d 1 (d 2 p))
  let x345 := dup (d 0 (d 0 s))
  have h23' := (dd 0 2 p).trans h23.symm
  have h01 : d 2 x014 = d 2 x012 := by
    unfold x014 x012
    erw [show d 2 (dup (d 1 (d 2 p))) = _ from ddup 1 _,
      show d 2 (dup (d 2 (d 3 p))) = _ from ddup 1 _]
    exact congrArg dup ((dd 1 1 (d 2 p)).symm.trans (congrArg (d 1) (dd 2 2 p).symm))
  have h34' : d 2 x345 = d 0 (d 0 p) := (ddup 1 _).trans h34.symm
  obtain ⟨x0123, a0, a1, a3⟩ := fill32 (d 3 p) (d 3 s) x012
    ⟨h23', (d0dup _).symm, h02.trans (d1dup _).symm⟩
  obtain ⟨x0124, b0, b2, b3⟩ := fill31 (d 2 p) x014 x012
    ⟨(d0dup _).symm, (dd 2 2 p).symm.trans (d0dup _).symm, h01⟩
  obtain ⟨x0134, c0, c2, c3⟩ := fill31 (d 1 p) x014 (d 2 x0123) (by
    refine ⟨(dd 1 1 p).symm.trans (d0dup _).symm, ?_, ?_⟩
    · exact (dd 1 2 p).symm.trans ((congrArg (d 1) a0.symm).trans (dd 0 1 x0123).symm)
    · exact h01.trans ((congrArg (d 2) a3.symm).trans (dd 2 2 x0123)))
  have h034 : d 2 (d 1 s) = d 2 (d 1 x0134) := by
    have h := dd 1 2 x0134
    erw [c3] at h
    have h' := dd 1 1 x0123
    erw [a1] at h'
    exact (dd 1 2 s).symm.trans (h'.symm.trans h)
  obtain ⟨x0345, e0, e2, e3⟩ := fill31 x345 (d 1 s) (d 1 x0134) (by
    refine ⟨(d1dup _).trans (dd 0 0 s).symm, ?_, h034⟩
    have h := dd 0 0 x0134
    erw [c0] at h
    exact h34'.trans ((dd 0 0 p).symm.trans h.symm))
  -- Only now is the triangle 045 determined. Duplicating its first
  -- vertex gives the normalized leg; the remaining horns keep it fixed.
  let x0145 := dup (d 1 x0345)
  have h04 : d 2 (d 1 x0345) = d 1 (d 1 p) := by
    have h := dd 1 2 x0345
    erw [e3] at h
    have h' := dd 1 1 x0134
    erw [c2] at h'
    exact h.symm.trans (h'.symm.trans ((d1dup _).trans (dd 1 1 p)))
  have h014 : d 3 x0145 = x014 :=
    (ddup 2 _).trans (congrArg dup (h04.trans (dd 1 1 p).symm))
  obtain ⟨x1345, f0, f1, f3⟩ := fill32 x345 (d 1 x0345) (d 1 p)
    ⟨(congrArg (d 0) e0.symm).trans (dd 0 0 x0345).symm,
      h34'.trans (dd 0 0 p).symm, h04⟩
  obtain ⟨x1235, g0, g1, g3⟩ := fill32 (d 0 s) (d 2 x1345) (d 3 p) (by
    refine ⟨?_, (dd 0 2 s).symm.trans h23'.symm, ?_⟩
    · have h := dd 0 1 x1345
      erw [f0] at h
      exact (d1dup _).symm.trans h.symm
    · have h := dd 2 2 x1345
      erw [f3] at h
      exact h.symm.trans (dd 1 2 p).symm)
  obtain ⟨x2345, i0, i2, i3⟩ := fill31 x345 (d 0 s) (d 0 p)
    ⟨d1dup _, h34', (dd 0 2 s).symm.trans h23⟩
  obtain ⟨x01234, j0, j2, j3, j4⟩ := fill41 p x0134 x0124 x0123
    ⟨c0.symm, b0.symm, a0.symm, c2.trans b2.symm, c3, b3.trans a3.symm⟩
  obtain ⟨x01345, k0, k1, k2, k4⟩ := fill43 x1345 x0345 x0145 x0134
    ⟨f0.trans e0.symm, f1.trans (d0dup _).symm, f3.trans c0.symm,
      (d1dup _).symm, e3, h014.trans c2.symm⟩
  obtain ⟨x01235, l0, l1, l2, l4⟩ := fill43 x1235 s (d 3 x01345) x0123 (by
    refine ⟨g0, ?_, g3.trans a0.symm, ?_, a1.symm, ?_⟩
    · have h := dd 0 2 x01345
      erw [k0] at h
      exact g1.trans h.symm
    · have h := dd 1 2 x01345
      erw [k1] at h
      exact e2.symm.trans h.symm
    · have h := dd 3 3 x01345
      erw [k4] at h
      exact h.symm.trans c3)
  obtain ⟨x02345, m0, m1, m3, m4⟩ := fill42 x2345 x0345 s (d 1 x01234) (by
    refine ⟨i0.trans e0.symm, i2, ?_, e2, ?_, ?_⟩
    · have h := dd 0 0 x01234
      erw [j0] at h
      exact i3.trans h.symm
    · have h := dd 1 1 x01234
      erw [j2] at h
      exact e3.trans h
    · have h := dd 1 3 x01234
      erw [j4] at h
      exact a1.symm.trans h)
  obtain ⟨x12345, n0, n1, n3, n4⟩ := fill42 x2345 x1345 x1235 p
    ⟨i0.trans f0.symm, i2.trans g0.symm, i3, g1.symm, f3, g3⟩
  obtain ⟨t, r0, _, r2, r4, r5⟩ := fill53 x12345 x02345 x01345 x01235 x01234
    ⟨n0.trans m0.symm, n1.trans k0.symm, n3.trans l0.symm, n4.trans j0.symm,
      m1.trans k1.symm, m3.trans l1.symm, m4, l2.symm, k4.trans j2.symm, l4.trans j4.symm⟩
  have z := dd 2 2 t
  erw [r2, k2] at z
  refine ⟨t, by erw [r4, l1], by erw [r5, j0], ?_, ?_, ?_⟩
  · erw [z, show d 0 x0145 = _ from d0dup _]
  · erw [r5, j4, a3]
  · erw [r0, n0, i0]

/-! ### Reversal and the two projected blocks

The other leg is obtained by applying the construction to `C.op`. Reversal
exchanges the two blocks but preserves the index of each twisted face.
-/

private def mirror {n : ℕ} : ((Δ[n] : SSet.{u}) ⟶ C) ≃ ((Δ[n] : SSet.{u}) ⟶ C.op) :=
  (SSet.yonedaEquiv.trans opObjEquiv.symm).trans SSet.yonedaEquiv.symm

private theorem mirror_eq {n : ℕ} (x : (Δ[n] : SSet.{u}) ⟶ C) :
    mirror x = (stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map x := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  rw [mirror, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change _ = x.app _ (opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋n⦌).inv))
  have h : opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋n⦌).inv) =
      SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) := by
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    refine DFunLike.ext _ _ fun i ↦ ?_
    change i.rev.rev = i
    exact Fin.rev_rev _
  rw [h, ← SSet.yonedaEquiv_comp, Category.id_comp]

private theorem mirror_pre {m n : ℕ} (f g : (Δ[m] : SSet.{u}) ⟶ Δ[n])
    (x : (Δ[n] : SSet.{u}) ⟶ C)
    (h : g ≫ (stdSimplex.opIso ⦋n⦌).inv = (stdSimplex.opIso ⦋m⦌).inv ≫ opFunctor.map f) :
    mirror (f ≫ x) = g ≫ mirror x := by
  rw [mirror_eq, mirror_eq, Functor.map_comp, ← Category.assoc g, h, Category.assoc]

private abbrev lo : (Δ[1] : SSet.{u}) ⟶ Δ[3] := stdSimplex.map (inl' ⦋1⦌ ⦋1⦌)
private abbrev hi : (Δ[1] : SSet.{u}) ⟶ Δ[3] := stdSimplex.map (inr' ⦋1⦌ ⦋1⦌)
private abbrev front : (Δ[2] : SSet.{u}) ⟶ Δ[5] := stdSimplex.map (inl' ⦋2⦌ ⦋2⦌)
private abbrev back : (Δ[2] : SSet.{u}) ⟶ Δ[5] := stdSimplex.map (inr' ⦋2⦌ ⦋2⦌)
private abbrev tip : (Δ[1] : SSet.{u}) ⟶ Δ[3] :=
  stdSimplex.map (twistedArrowOrdinal.map (SimplexCategory.δ (0 : Fin 2)))
private abbrev side (i : Fin 3) : (Δ[3] : SSet.{u}) ⟶ Δ[5] :=
  stdSimplex.map (twistedArrowOrdinal.map (SimplexCategory.δ i))
private abbrev flatL : (Δ[1] : SSet.{u}) ⟶ Δ[3] := stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ lo
private abbrev flatR : (Δ[1] : SSet.{u}) ⟶ Δ[3] := stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ hi
private abbrev normL : (Δ[3] : SSet.{u}) ⟶ Δ[3] := stdSimplex.σ 0 ≫ stdSimplex.δ 1
private abbrev normR : (Δ[3] : SSet.{u}) ⟶ Δ[3] := stdSimplex.σ 2 ≫ stdSimplex.δ 2

-- The twisted faces are 0235 (the old leg), 1234 (the tip path), and
-- 0145 (the new leg). The last two equations fix the projection on 012
-- and 345, not just on their edges.
private def HasTriangle (s p : (Δ[3] : SSet.{u}) ⟶ C) (b : (Δ[3] : SSet.{u}) ⟶ Δ[3]) :=
  ∃ t : (Δ[5] : SSet.{u}) ⟶ C,
    side 1 ≫ t = s ∧ side 0 ≫ t = p ∧ side 2 ≫ t = (b ≫ side 2) ≫ t ∧
    front ≫ t = (front ≫ aBase) ≫ s ∧ back ≫ t = (back ≫ aBase) ≫ s

private theorem leftTriangle [C.Quasicategory] (s p : (Δ[3] : SSet.{u}) ⟶ C)
    (h : tip ≫ s = tip ≫ p) (hl : lo ≫ p = flatL ≫ s) (hr : hi ≫ p = flatR ≫ s)
    (hs : lo ≫ s = flatL ≫ s) : HasTriangle s p normL := by
  obtain ⟨t, h₁, h₀, h₂, hf, hb⟩ := exists_leftNormalizingSimplex s p
    (by unfold d; rw [← Category.assoc, ← Category.assoc,
        show (stdSimplex.δ 0 ≫ stdSimplex.δ 3 : (Δ[1] : SSet.{u}) ⟶ Δ[3]) = tip by check_index,
        show (stdSimplex.δ 2 ≫ stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[3]) = tip by check_index, h])
    (by unfold d; rw [← Category.assoc, ← Category.assoc,
        show (stdSimplex.δ 2 ≫ stdSimplex.δ 3 : (Δ[1] : SSet.{u}) ⟶ Δ[3]) = lo by check_index, hl, hs])
    (by unfold d dup; simp only [← Category.assoc]
        convert hr using 2 <;> check_index)
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · unfold d at h₁
    rw [← Category.assoc] at h₁
    convert h₁ using 2
    check_index
  · unfold d at h₀
    rw [← Category.assoc] at h₀
    convert h₀ using 2
    check_index
  · have he : d 0 (d 2 (d 3 t)) = d 1 (d 2 (d 3 t)) := by
      conv_lhs => rw [h₂, d0dup]
      conv_rhs => rw [h₂, d1dup]
    rw [he] at h₂
    unfold d dup at h₂
    simp only [← Category.assoc] at h₂
    convert h₂ using 2 <;> check_index
  · unfold d dup at hf
    rw [← Category.assoc (stdSimplex.δ 2),
      show (stdSimplex.δ 2 ≫ stdSimplex.δ 3 : (Δ[1] : SSet.{u}) ⟶ Δ[3]) = lo by check_index, hl] at hf
    rw [show front.{u} ≫ aBase = stdSimplex.σ 1 ≫ lo by check_index, Category.assoc, hs]
    simp only [← Category.assoc] at hf ⊢
    convert hf using 2 <;> check_index
  · unfold d dup at hb
    simp only [← Category.assoc] at hb
    convert hb using 2 <;> check_index

local macro "check_mirror" : tactic => `(tactic| (
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl))

private theorem rightTriangle [C.Quasicategory] (s p : (Δ[3] : SSet.{u}) ⟶ C)
    (h : tip ≫ s = tip ≫ p) (hl : lo ≫ p = flatL ≫ s) (hr : hi ≫ p = flatR ≫ s)
    (hs : hi ≫ s = flatR ≫ s) : HasTriangle s p normR := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨t, h₁, h₀, h₂, hf, hb⟩ := leftTriangle (mirror s) (mirror p)
    (by rw [← mirror_pre tip tip s (by check_mirror), ← mirror_pre tip tip p (by check_mirror), h])
    (by rw [← mirror_pre hi lo p (by check_mirror), ← mirror_pre flatR flatL s (by check_mirror), hr])
    (by rw [← mirror_pre lo hi p (by check_mirror), ← mirror_pre flatL flatR s (by check_mirror), hl])
    (by rw [← mirror_pre hi lo s (by check_mirror), ← mirror_pre flatR flatL s (by check_mirror), hs])
  obtain ⟨t, rfl⟩ := (mirror (C := C) (n := 5)).surjective t
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩ <;> apply mirror.injective
  · rw [mirror_pre _ (side 1) _ (by check_mirror), h₁]
  · rw [mirror_pre _ (side 0) _ (by check_mirror), h₀]
  · rw [mirror_pre _ (side 2) _ (by check_mirror),
      mirror_pre _ (normL ≫ side 2) _ (by check_mirror), h₂]
  · rw [mirror_pre _ back _ (by check_mirror), mirror_pre _ (back ≫ aBase) _ (by check_mirror), hb]
  · rw [mirror_pre _ front _ (by check_mirror), mirror_pre _ (front ≫ aBase) _ (by check_mirror), hf]

/-! ### Turning the two triangles into a relative homotopy -/

private abbrev vertical : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (stdSimplex.σ 0) (𝟙 _)

private theorem vertical_top : stdSimplex.δ 0 ≫ vertical.{u} = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, vertical, lift_snd, Category.comp_id, ι₁_snd, stdSimplex.δ_zero_eq_const]

private theorem snd_vertical : snd _ _ ≫ vertical.{u} = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, vertical, lift_snd, Category.comp_id, Category.id_comp]

private theorem blocks (s p : (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    (hp : p ≫ twistedArrowProjection C =
      stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ s ≫ twistedArrowProjection C) :
    lo ≫ untwistSimplex p = flatL ≫ untwistSimplex s ∧
    hi ≫ untwistSimplex p = flatR ≫ untwistSimplex s := by
  let q := stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ s
  have eq : untwistSimplex q =
      (stdSimplex.map (twistedArrowOrdinal.map (SimplexCategory.σ (0 : Fin 1))) ≫ tip) ≫
        untwistSimplex s := by
    unfold q
    erw [untwist_pre (SimplexCategory.σ (0 : Fin 1)), untwist_face, Category.assoc]
  have e : p ≫ twistedArrowProjection C = q ≫ twistedArrowProjection C := by
    unfold q
    rw [hp, Category.assoc, Category.assoc]
  constructor
  · have h := congrArg (· ≫ prod.fst) e
    rw [Category.assoc, Category.assoc, twistedArrowProjection_fst, untwist_source,
      untwist_source, eq, ← Category.assoc _ (_ ≫ tip)] at h
    exact h.trans (by congr 1; check_index)
  · have h := congrArg (· ≫ prod.snd) e
    rw [Category.assoc, Category.assoc, twistedArrowProjection_snd] at h
    have hh := congrArg (fun f ↦ opObjEquiv (SSet.yonedaEquiv f)) h
    rw [untwist_target, untwist_target, eq, ← Category.assoc _ (_ ≫ tip)] at hh
    exact (SSet.yonedaEquiv.injective hh).trans (by congr 1; check_index)

private def VertexPath (x : (Δ[0] : SSet.{u}) ⟶ twistedArrow C)
    (u : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ twistedArrow C) :=
  ι₁ ≫ u = x ∧ u ≫ twistedArrowProjection C = fst _ _ ≫ x ≫ twistedArrowProjection C

private theorem relativeLeg (s : (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    (b : (Δ[3] : SSet.{u}) ⟶ Δ[3]) {u : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ twistedArrow C}
    (hu : VertexPath (stdSimplex.δ 0 ≫ s) u)
    (ht : ∀ p, tip ≫ untwistSimplex s = tip ≫ p → lo ≫ p = flatL ≫ untwistSimplex s →
      hi ≫ p = flatR ≫ untwistSimplex s → HasTriangle (untwistSimplex s) p b) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ twistedArrow C,
      untwistSimplex (ι₀ ≫ H) = b ≫ untwistSimplex (ι₀ ≫ H) ∧ ι₁ ≫ H = s ∧
      stdSimplex.δ 0 ▷ Δ[1] ≫ H = u ∧
      stdSimplex.δ 1 ▷ Δ[1] ≫ H = fst _ _ ≫ stdSimplex.δ 1 ≫ s ∧
      H ≫ twistedArrowProjection C = fst _ _ ≫ s ≫ twistedArrowProjection C := by
  let p := vertical ≫ u
  have ep : stdSimplex.δ 0 ≫ s = stdSimplex.δ 0 ≫ p := by
    rw [show p = vertical ≫ u from rfl, ← Category.assoc, vertical_top, hu.1]
  have e := congrArg untwistSimplex ep
  rw [untwist_face, untwist_face] at e
  obtain ⟨el, er⟩ := blocks s p (by
    unfold p
    rw [Category.assoc, hu.2, Category.assoc (stdSimplex.δ 0), ← Category.assoc, vertical, lift_fst])
  obtain ⟨x, h₁, h₀, h₂, hf, hb⟩ := ht (untwistSimplex p) e el er
  let t : (Δ[2] : SSet.{u}) ⟶ twistedArrow C := untwistSimplex.symm x
  have tx : untwistSimplex t = x := Equiv.apply_symm_apply _ _
  have hd : stdSimplex.δ 1 ≫ t = s := by
    apply untwistSimplex.injective
    rw [untwist_face, tx]
    exact h₁
  have hp : t ≫ twistedArrowProjection C = stdSimplex.σ 1 ≫ s ≫ twistedArrowProjection C := by
    rw [← Category.assoc]
    have he : untwistSimplex (stdSimplex.σ 1 ≫ s) = aBase ≫ untwistSimplex s :=
      untwist_pre (SimplexCategory.σ (1 : Fin 2)) s
    apply projection_ext <;> rw [tx, he, ← Category.assoc _ aBase]
    · exact hf
    · exact hb
  obtain ⟨H, endH, botH, topH, midH, baseH⟩ := squareOfTriangle _ s t hd hp
  refine ⟨H, ?_, topH, ?_, midH, baseH⟩
  · rw [botH, untwist_face, tx, ← Category.assoc]
    exact h₂
  · have h : stdSimplex.δ 0 ≫ t = p := by
      apply untwistSimplex.injective
      rw [untwist_face, tx]
      exact h₀
    rw [endH, h, show p = vertical ≫ u from rfl, ← Category.assoc, snd_vertical, Category.id_comp]

private theorem relativeSquare [C.Quasicategory]
    {Z E : (Δ[1] : SSet.{u}) ⟶ C} (a : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    (hz : a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
    (he : a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E)
    {u v : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ twistedArrow C}
    (hu : VertexPath (stdSimplex.δ 0 ≫ walkingArrowTwLeft ≫ a) u)
    (hv : VertexPath (stdSimplex.δ 0 ≫ walkingArrowTwRight ≫ a) v) :
    ∃ H : twistedArrow (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ twistedArrow C, IsCutNormalization a H ∧
      (stdSimplex.δ 0 ≫ walkingArrowTwLeft) ▷ Δ[1] ≫ H = u ∧
      (stdSimplex.δ 0 ≫ walkingArrowTwRight) ▷ Δ[1] ≫ H = v := by
  obtain ⟨L, l₀, l₁, lu, lc, lp⟩ := relativeLeg _ normL hu (by
    intro p h hl hr
    apply leftTriangle _ p h hl hr
    have e := untwist_source (walkingArrowTwLeft ≫ a)
    rw [Category.assoc, hz, walkingArrowTwLeft_source_assoc] at e
    unfold flatL lo
    rw [Category.assoc, Category.assoc, ← e, ← Category.assoc (stdSimplex.δ 0),
      show (stdSimplex.δ 0 ≫ stdSimplex.σ 0 : (Δ[0] : SSet.{u}) ⟶ _) = 𝟙 _ by check_index,
      Category.id_comp])
  obtain ⟨R, r₀, r₁, rv, rc, rp⟩ := relativeLeg _ normR hv (by
    intro p h hl hr
    apply rightTriangle _ p h hl hr
    unfold flatR hi
    rw [Category.assoc, Category.assoc, rightConstant a he, ← Category.assoc (stdSimplex.δ 1),
      show (stdSimplex.δ 1 ≫ stdSimplex.σ 0 : (Δ[0] : SSet.{u}) ⟶ _) = 𝟙 _ by check_index,
      Category.id_comp])
  have P : IsPushout (stdSimplex.δ 1 ▷ Δ[1]) (stdSimplex.δ 1 ▷ Δ[1])
      (walkingArrowTwLeft.{u} ▷ Δ[1]) (walkingArrowTwRight ▷ Δ[1]) :=
    (tensorRight Δ[1]).map_isPushout isPushout_walkingArrowTw
  have w : stdSimplex.δ 1 ▷ Δ[1] ≫ L = stdSimplex.δ 1 ▷ Δ[1] ≫ R := by
    rw [lc, rc, ← Category.assoc (stdSimplex.δ 1), isPushout_walkingArrowTw.w, Category.assoc]
  let H := P.desc L R w
  refine ⟨H, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · apply isPushout_walkingArrowTw.hom_ext
    · rw [← Category.assoc, topNat, Category.assoc, P.inl_desc, l₁]
    · rw [← Category.assoc, topNat, Category.assoc, P.inr_desc, r₁]
  · apply P.hom_ext
    · rw [P.inl_desc_assoc, lp, whiskerRight_fst_assoc, Category.assoc]
    · rw [P.inr_desc_assoc, rp, whiskerRight_fst_assoc, Category.assoc]
  · have e : ι₀ ≫ H = walkingArrowEvaluation (walkingArrowSquare (ι₀ ≫ H)) := by
      apply isPushout_walkingArrowTw.hom_ext <;> apply untwistSimplex.injective
      · rw [evaluationLeft, ← Category.assoc, bottomNat, Category.assoc, P.inl_desc]
        exact l₀
      · rw [evaluationRight, ← Category.assoc, bottomNat, Category.assoc, P.inr_desc]
        exact r₀
    rw [e]
    exact cutCompatible_iff_cutNormalized.mp (cutCompatible_twistedCylinder (walkingArrowSquare _))
  · rw [comp_whiskerRight, Category.assoc, P.inl_desc, lu]
  · rw [comp_whiskerRight, Category.assoc, P.inr_desc, rv]

local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

private def tipVertex (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ twistedArrow ∂Δ[1] :=
  SSet.yonedaEquiv.symm ((@SSet.yonedaEquiv (∂Δ[1] : SSet.{u}) ⦋1⦌) (stdSimplex.σ 0 ≫ boundary.ι i))

private theorem tipVertex_one : tipVertex.{u} 1 ≫ tw (boundary 1).ι =
    stdSimplex.δ 0 ≫ walkingArrowTwLeft := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

private theorem tipVertex_zero : tipVertex.{u} 0 ≫ tw (boundary 1).ι =
    stdSimplex.δ 0 ≫ walkingArrowTwRight := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

private theorem boundaryVertexCover {d : SimplexCategoryᵒᵖ}
    (x : (twistedArrow (∂Δ[1] : SSet.{u})).obj d) :
    ∃ i : Fin 2, ∃ y, (tipVertex i).app d y = x := by
  let y : (Δ[0] : SSet.{u}).obj d :=
    stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have h : ¬ Function.Surjective (stdSimplex.asOrderHom x.val) := x.property
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i, y, ?_⟩
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun j ↦ ?_
  specialize hi j
  change (stdSimplex.objEquiv x.val).toOrderHom j ≠ i at hi
  have hu : (stdSimplex.objEquiv ((tipVertex i).app d y).val).toOrderHom j ≠ i := by
    apply Fin.succAbove_ne
  exact (by decide : ∀ a b i : Fin 2, a ≠ i → b ≠ i → a = b) _ _ _ hu hi

private theorem tipVertex_ext {X : SSet.{u}}
    {f g : twistedArrow (∂Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (h : ∀ i : Fin 2, tipVertex i ▷ Δ[1] ≫ f = tipVertex i ▷ Δ[1] ≫ g) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  obtain ⟨i, y, rfl⟩ := boundaryVertexCover x
  exact congrArg (fun a ↦ a.app d (y, t)) (h i)

/-- The walking-arrow lifting problem preserves both prescribed vertex
homotopies on the nose. The proof only needs the endpoint and projection
of the prescribed homotopy, since both tips are zero-dimensional. -/
theorem extendsCutNormalizations_stdSimplex_one [C.Quasicategory]
    {Z E : (Δ[1] : SSet.{u}) ⟶ C} {a : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C}
    (hz : a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
    (he : a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E) :
    ExtendsCutNormalizations (boundary 1).ι a := by
  intro H h
  have v (i : Fin 2) : VertexPath ((tipVertex i ≫ tw (boundary 1).ι) ≫ a)
      (tipVertex i ▷ Δ[1] ≫ H) := by
    constructor
    · rw [← Category.assoc, ← topNat, Category.assoc, h.1, Category.assoc]
    · rw [Category.assoc, h.2.1, whiskerRight_fst_assoc]
      simp only [Category.assoc]
  have l := v 1
  have r := v 0
  rw [tipVertex_one, Category.assoc] at l
  rw [tipVertex_zero, Category.assoc] at r
  obtain ⟨G, hG, hL, hR⟩ := relativeSquare a hz he l r
  refine ⟨G, hG, tipVertex_ext fun i ↦ ?_⟩
  rw [← Category.assoc, ← comp_whiskerRight]
  fin_cases i
  · exact (congrArg (fun f ↦ f ▷ Δ[1] ≫ G) tipVertex_zero).trans hR
  · exact (congrArg (fun f ↦ f ▷ Δ[1] ≫ G) tipVertex_one).trans hL

/-- After the relative edge case only cells of dimension at least two
remain. The source of the diagrams may be any simplicial set. -/
theorem rightTransformationsToEnd_surjective_of_higherCutExtension
    [C.Quasicategory] {K : SSet.{u}} {Z E : K ⟶ C}
    (h : ∀ (n : ℕ) (F G : Δ[n+2] ⟶ C) (a : twistedArrow Δ[n+2] ⟶ twistedArrow C),
      a ≫ twistedArrowSource C = twistedArrowSource _ ≫ F →
      a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map G →
      ExtendsCutNormalizations (boundary (n+2)).ι a)
    (p : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) p) := by
  apply rightTransformationsToEnd_surjective_of_positiveCutExtension _ p
  rintro (_ | n) F G a hF hG
  · exact extendsCutNormalizations_stdSimplex_one hF hG
  · exact h n F G a hF hG

end
end HigherToposTheory.WeakExponentialLimit
