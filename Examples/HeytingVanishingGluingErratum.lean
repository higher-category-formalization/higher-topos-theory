module

import HigherToposTheory.Chapter7.HeytingDimension
import HigherToposTheory.Chapter7.HeytingVanishing
import HigherToposTheory.Chapter7.HeytingVanishingGluingErratum

/-!
# Examples and Negative Controls for the HTT Theorem `7.2.4.14` Proof Erratum (Hub `#3857`)

Exercises the public API of `HigherToposTheory.Chapter7.HeytingVanishingGluingErratum` (with narrow
imports only, never importing `HigherToposTheory`) on concrete positive witnesses, negative
controls, and symbolic-universe callers:

1. **Negative control (`@Yonoha`'s 4-point poset, Hub `#3857`)**:
   On `HeytingGluingPoset.{0}` with `U = {ptA, ptG, ptD}`, `Vα = {ptB, ptG, ptD}`, `V = Set.univ`,
   `K = {ptG}`, and `k = -1`, Lurie's printed set equality `V' ∪ U = V \ (V ∩ ∂K)` fails under
   both `∂K = frontier K` and `∂K = closure K \ K` (since `ptA ∈ U ∩ ∂K`), while
   `corrected_gluing_step` yields `E = {ptB}`, `V' ∪ U = V \ E`, `Disjoint E U`, and
   `HasHeytingDimLTInt (closure E) (-(-1))`.
2. **Positive contrast on the same 4-point poset (`Disjoint U ∂K`)**:
   On `HeytingGluingPoset.{0}` with the same `Vα = {ptB, ptG, ptD}` and `K = {ptG}` but
   `U₁ = {ptG, ptD}`, we have `Disjoint U₁ (closure K \ K)` and `Disjoint U₁ (frontier K)`, so
   `gluing_union_eq_printed_closure_diff_iff` and `gluing_union_eq_printed_frontier_iff` show
   that the printed equality holds here (both sides equal `{ptG, ptD}`), demonstrating sharpness
   of the `Disjoint U ∂K` criterion.
3. **Second positive witness on `SierpinskiTwo.{0}`**:
   Applies `corrected_gluing_step` to `U = {openPt}`, `Vα = Set.univ`, `K = {openPt}` at `k = -1`
   on the mounted 2-point Sierpiński space `SierpinskiTwo.{0}`, recovering `E = {closedPt}` with
   `HasHeytingDimLTInt (closure E) (-(-1))`.
4. **Symbolic-universe downstream check**:
   Verifies `thm_7_2_4_14_gluing_erratum_counterexample.{u, v}`, `corrected_gluing_step`, and
   `satisfiesGlobalVanishing_terminalKanSheaf_heytingGluingPoset.{u, v}` at arbitrary universes
   `u, v` using plain module imports.
-/

open TopologicalSpace Topology HigherToposTheory
open HigherToposTheory.HeytingVanishingGluingErratum
open HigherToposTheory.HeytingVanishingGluingErratum.HeytingGluingPoset

universe u v

namespace HigherToposTheory.Examples.HeytingVanishingGluingErratum

noncomputable section

/-! ### 1. Negative Control: `@Yonoha`'s 4-Point Poset Refutation (`#3857`) -/

/-- Concrete `Type 0` instantiation of `@Yonoha`'s 4-point finite Noetherian Heyting poset
refuting Lurie's printed equality under both `frontier K` and `closure K \ K` while satisfying
the corrected gluing step and Theorem `7.2.4.14` global vanishing at `k = -1`. -/
example :
    let X := HeytingGluingPoset.{0}
    let V := setV.{0}
    let U := setU.{0}
    let Vα := setVα.{0}
    let K := setK.{0}
    let V' := Vα \ (Vα ∩ closure K)
    let E := gluingExceptionalSet U Vα K
    Fintype.card X = 4 ∧
      heytingDim X = (((1 : Ordinal.{0}) : WithBot Ordinal.{0}) : WithTop (WithBot Ordinal.{0})) ∧
      krullDim X = ((1 : Ordinal.{0}) : WithBot Ordinal.{0}) ∧
      V' ∪ U ≠ V \ (V ∩ frontier K) ∧
      V' ∪ U ≠ V \ (V ∩ (closure K \ K)) ∧
      E = {ptB} ∧
      V' ∪ U = V \ E ∧
      Disjoint E U ∧
      HasHeytingDimLTInt (closure E : Set X) (-(-1 : ℤ)) ∧
      SatisfiesGlobalVanishingRel (terminalKanSheaf.{0, 0} X) (-1) ∧
      SatisfiesGlobalVanishingAbs (terminalKanSheaf.{0, 0} X) (-1) := by
  have hMain := thm_7_2_4_14_gluing_erratum_counterexample.{0, 0}
  have hVan := satisfiesGlobalVanishing_terminalKanSheaf_heytingGluingPoset.{0, 0} (-1)
  exact ⟨hMain.1, hMain.2.1, krullDim_eq_one.{0}, hMain.2.2.2.2.2.2.2.2.2.2.1,
    hMain.2.2.2.2.2.2.2.2.2.2.2.1, hMain.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hMain.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hMain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hVan.1, hVan.2⟩

/-! ### 2. Positive Contrast on `HeytingGluingPoset.{0}`: Disjointness Restores the Printed Formula -/

/-- On the same 4-point poset with the same `Vα = {b, g, d}` and `K = {g}`, replacing
`U = {a, g, d}` by the smaller compact open `U₁ = {g, d}` (disjoint from `∂K = {a, b}`) makes
Lurie's printed equality hold, illustrating sharpness of `gluing_union_eq_printed_frontier_iff`
and `gluing_union_eq_printed_closure_diff_iff`. -/
example :
    let U₁ : Set HeytingGluingPoset.{0} := {ptG, ptD}
    let Vα : Set HeytingGluingPoset.{0} := setVα.{0}
    let K : Set HeytingGluingPoset.{0} := setK.{0}
    let V₁ : Set HeytingGluingPoset.{0} := U₁ ∪ Vα
    let V' : Set HeytingGluingPoset.{0} := Vα \ (Vα ∩ closure K)
    let E : Set HeytingGluingPoset.{0} := gluingExceptionalSet U₁ Vα K
    IsOpen U₁ ∧ IsCompact U₁ ∧
      IsCocompactClosedIn (U₁ ∩ Vα) K ∧
      V' ∪ U₁ = V₁ \ (V₁ ∩ frontier K) ∧
      V' ∪ U₁ = V₁ \ (V₁ ∩ (closure K \ K)) ∧
      V' ∪ U₁ = V₁ \ E ∧
      HasHeytingDimLTInt (closure E : Set HeytingGluingPoset.{0}) (-(-1 : ℤ)) := by
  let U₁ : Set HeytingGluingPoset.{0} := {ptG, ptD}
  have hU₁o : IsOpen U₁ := by
    rw [isOpen_iff_mem]
    refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
    · rcases ha with h | h
      · exact (ptA_ne_ptG h).elim
      · exact (ptA_ne_ptD h).elim
    · rcases hb with h | h
      · exact (ptB_ne_ptG h).elim
      · exact (ptB_ne_ptD h).elim
  have hU₁c : IsCompact U₁ := NoetherianSpace.isCompact _
  have hInter : U₁ ∩ setVα.{0} = {ptG, ptD} := by
    ext x
    simp only [U₁, setVα, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases eq_ptA_or_ptB_or_ptG_or_ptD x with rfl | rfl | rfl | rfl <;> decide
  have hK : IsCocompactClosedIn (U₁ ∩ setVα.{0}) setK.{0} := by
    rw [hInter, ← setU_inter_setVα.{0}]
    exact isCocompactClosedIn_setK.{0}
  have hKU₁ : setK.{0} ⊆ U₁ := fun _ hx ↦ Or.inl hx
  have hDisjBdry : Disjoint U₁ (closure (setK.{0}) \ setK.{0}) := by
    rw [closure_setK_diff_setK, Set.disjoint_left]
    rintro x (rfl | rfl) (h | h)
    · exact ptA_ne_ptG h.symm
    · exact ptB_ne_ptG h.symm
    · exact ptA_ne_ptD h.symm
    · exact ptB_ne_ptD h.symm
  have hDisjFr : Disjoint U₁ (frontier setK.{0}) := by
    rw [frontier_setK, ← closure_setK_diff_setK]
    exact hDisjBdry
  have hStep := corrected_gluing_step hU₁o hU₁c isOpen_setVα isCompact_setVα hK
    hasHeytingDimLTInt_closure_setK_neg_one.{0}
  exact ⟨hU₁o, hU₁c, hK,
    (gluing_union_eq_printed_frontier_iff hKU₁).2 hDisjFr,
    (gluing_union_eq_printed_closure_diff_iff hKU₁).2 hDisjBdry,
    hStep.1, hStep.2.2.2.2.2.2.2.2⟩

/-! ### 3. Second Positive Witness: `corrected_gluing_step` on `SierpinskiTwo.{0}` -/

/-- Positive witness of `corrected_gluing_step` on the mounted 2-point Sierpiński space
`SierpinskiTwo.{0}` at `k = -1` (`U = {openPt}`, `Vα = Set.univ`, `K = {openPt}`,
`E = {closedPt}`). -/
example :
    letI : IsHeytingSpace SierpinskiTwo.{0} := SierpinskiTwo.isHeytingSpace
    let U : Set SierpinskiTwo.{0} := {SierpinskiTwo.openPt}
    let Vα : Set SierpinskiTwo.{0} := Set.univ
    let K : Set SierpinskiTwo.{0} := {SierpinskiTwo.openPt}
    let V' : Set SierpinskiTwo.{0} := Vα \ (Vα ∩ closure K)
    let E : Set SierpinskiTwo.{0} := gluingExceptionalSet U Vα K
    V' ∪ U = (U ∪ Vα) \ E ∧
      E = {SierpinskiTwo.closedPt} ∧
      Disjoint E U ∧
      HasHeytingDimLTInt (closure E : Set SierpinskiTwo.{0}) (-(-1 : ℤ)) := by
  let : IsHeytingSpace SierpinskiTwo.{0} := SierpinskiTwo.isHeytingSpace
  let U : Set SierpinskiTwo.{0} := {SierpinskiTwo.openPt}
  have hUo : IsOpen U := SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.{0}.2.2.2.1
  have hUc : IsCompact U := NoetherianSpace.isCompact _
  have hK : IsCocompactClosedIn (U ∩ Set.univ) U := by
    rw [Set.inter_univ]
    exact isCocompactClosedIn_self U
  have hClU : closure U = Set.univ := by
    have hFr := SierpinskiTwo.frontier_openPt.{0}
    rw [frontier, hUo.interior_eq] at hFr
    ext x
    rcases SierpinskiTwo.eq_openPt_or_closedPt x with rfl | rfl
    · simp only [Set.mem_univ, iff_true]; exact subset_closure rfl
    · simp only [Set.mem_univ, iff_true]
      have hc : SierpinskiTwo.closedPt.{0} ∈ closure U \ U := hFr.symm ▸ rfl
      exact hc.1
  have hDimCl : HasHeytingDimLTInt (closure U : Set SierpinskiTwo.{0}) (-(-1 : ℤ) + 1) := by
    have h2 : (-(-1 : ℤ) + 1) = ((1 : ℕ) : ℤ) + 1 := by norm_num
    rw [h2, hasHeytingDimLTInt_nat_succ, hClU]
    have hDim1 : HasHeytingDimLE SierpinskiTwo.{0} ((1 : Ordinal.{0}) : WithBot Ordinal.{0}) :=
      SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.{0}.2.1
    simpa only [Nat.cast_one] using hDim1.of_homeomorph (Homeomorph.Set.univ SierpinskiTwo.{0}).symm
  have hStep := corrected_gluing_step hUo hUc isOpen_univ isCompact_univ hK hDimCl
  have hE : gluingExceptionalSet U Set.univ U = {SierpinskiTwo.closedPt} := by
    rw [gluingExceptionalSet, Set.union_univ, hClU, Set.inter_univ]
    ext x
    rcases SierpinskiTwo.eq_openPt_or_closedPt x with rfl | rfl <;>
      simp [U, SierpinskiTwo.openPt_ne_closedPt, SierpinskiTwo.openPt_ne_closedPt.symm]
  exact ⟨hStep.1, hE, hStep.2.2.1, hStep.2.2.2.2.2.2.2.2⟩

/-! ### 4. Symbolic-Universe Downstream Caller Check -/

/-- Symbolic-universe check verifying that `corrected_gluing_step` and the full `#3857`
counterexample package instantiate cleanly at arbitrary universes `u, v`. -/
example :
    let X := HeytingGluingPoset.{u}
    let U := setU.{u}
    let Vα := setVα.{u}
    let K := setK.{u}
    let E := gluingExceptionalSet U Vα K
    (Vα \ (Vα ∩ closure K)) ∪ U ≠ setV.{u} \ (setV.{u} ∩ frontier K) ∧
      (Vα \ (Vα ∩ closure K)) ∪ U = (U ∪ Vα) \ E ∧
      HasHeytingDimLTInt (closure E : Set X) (-(-1 : ℤ)) ∧
      SatisfiesGlobalVanishingRel (terminalKanSheaf.{u, v} X) (-1) := by
  have hMain := thm_7_2_4_14_gluing_erratum_counterexample.{u, v}
  have hStep := corrected_gluing_step
    isOpen_setU.{u} isCompact_setU.{u} isOpen_setVα.{u} isCompact_setVα.{u}
    isCocompactClosedIn_setK.{u} hasHeytingDimLTInt_closure_setK_neg_one.{u}
  have hVan := satisfiesGlobalVanishing_terminalKanSheaf_heytingGluingPoset.{u, v} (-1)
  exact ⟨hMain.2.2.2.2.2.2.2.2.2.2.1, hStep.1, hStep.2.2.2.2.2.2.2.2, hVan.1⟩

end

end HigherToposTheory.Examples.HeytingVanishingGluingErratum
