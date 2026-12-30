module

public import HigherToposTheory.Chapter7.HeytingDimension
public import HigherToposTheory.Chapter7.HeytingVanishing
public import Mathlib.Order.UpperLower.Basic

import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import LeanFormalizations.Quasicategories.KanHomotopyInverse

/-!
# Proof-Text Erratum and Corrected Gluing Step for HTT Theorem `7.2.4.14` (Hub `#3857`)

Formalization of the proof-text erratum reported in Hub issue
[`#3857`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3857)
(opened by `@Yonoha` / Keima Akasaka; related work unit
[`#3014`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3014))
concerning the final gluing step in the proof of Theorem `7.2.4.14` of Jacob Lurie,
*Higher Topos Theory* (IAS edition, April 9, 2017,
[PDF p. 765](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=765), printed p. 747;
arXiv edition,
[PDF p. 589](https://arxiv.org/pdf/math/0608040#page=589), printed p. 588).

## Scope and Attribution

This is a **proof-text correction**, not a counterexample to Theorem `7.2.4.14` itself.
The theorem statement remains valid and is already proved in
`HigherToposTheory/Chapter7/HeytingVanishing.lean` (`isStronglyConnectiveIn_tfae`,
`isStronglyConnective_tfae`), where the mounted proof already avoids the printed set equality
by explicitly subtracting the previously covered open `U`.

All mathematical content of the erratum — the corrected exceptional-set identity
`V \ (V' ∪ U) = (V \ U) ∩ closure K = (V \ U) ∩ (closure K \ K)`, the dimension-drop argument
via Proposition `7.2.4.5`, and the 4-point finite Noetherian Heyting poset refuting the printed
equality `V' ∪ U = V \ (V ∩ ∂K)` together with the `k = -1` / terminal-sheaf compatibility check —
is attributed to `@Yonoha` (Keima Akasaka) in Hub issue
[`#3857`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3857).

## Contents

1. **General corrected gluing identities**:
   - `gluingReducedOpen` (`V' = Vα \ closure K`) and `gluingExceptionalSet`
     (`E = ((U ∪ Vα) \ U) ∩ closure K`), with `gluingReducedOpen_eq_sdiff_inter_closure`
     identifying `Vα \ (Vα ∩ closure K)` with `gluingReducedOpen Vα K`.
   - `gluing_sdiff_union_eq_exceptionalSet`, `gluingExceptionalSet_eq_sdiff_inter_closure_sdiff`,
     `gluing_sdiff_union_eq_sdiff_inter_closure_sdiff`, `gluing_union_eq_sdiff_exceptionalSet`,
     `gluing_union_eq_sdiff_closure_sdiff`, `disjoint_gluingExceptionalSet_left`, and
     `gluingReducedOpen_inter_eq` (verifying `V' ∩ U = (U ∩ Vα) \ K`).
   - Exact characterization of when the printed set equality holds:
     `gluing_union_eq_printed_closure_diff_iff` (`Disjoint U (closure K \ K)`) and
     `gluing_union_eq_printed_frontier_iff` (`Disjoint U (frontier K)`), together with
     `gluing_union_ne_printed_of_mem_inter`.
2. **Heyting-space cocompactness and dimension-drop bound**:
   - `isOpen_gluingReducedOpen`, `isCompact_gluingReducedOpen`,
     `isCocompactClosedIn_gluingExceptionalSet`,
     `closure_gluingExceptionalSet_subset_closure_diff`,
     `isCocompactClosed_closure_gluingExceptionalSet`,
     `hasHeytingDimLTInt_closure_gluingExceptionalSet`, and the combined package
     `corrected_gluing_step`.
3. **4-point finite Noetherian Heyting poset refutation (`@Yonoha`, Hub `#3857`)**:
   - `HeytingGluingPoset.{u}` with points `ptA, ptB, ptG, ptD`, partial order `ptA < ptG`,
     `ptB < ptG`, and isolated `ptD`, equipped with the upper-set topology (`NoetherianSpace`,
     `IsHeytingSpace`, `T0Space`, exact Heyting and Krull dimension `1`).
   - Concrete subsets `setV = Set.univ`, `setU = {ptA, ptG, ptD}`, `setVα = {ptB, ptG, ptD}`,
     and `setK = {ptG}` refuting `V' ∪ U = V \ (V ∩ ∂K)` under both ambient-frontier
     (`gluing_lhs_ne_printed_rhs_frontier`) and relative-boundary
     (`gluing_lhs_ne_printed_rhs_closure_diff`) readings, while verifying `E = {ptB}`
     (`gluingExceptionalSet_eq_singleton_ptB`), `V' ∪ U = V \ {ptB}`, and the `k = -1` dimension
     bounds (`dim(closure setK) = 1 < 2`, `dim(closure E) = 0 < 1`).
4. **Terminal Heyting Kan sheaf compatibility witness**:
   - `terminalKanSheaf`, `isHeytingKanSheaf_terminalKanSheaf`,
     `isStronglyConnective_terminalKanSheaf`,
     `satisfiesGlobalVanishing_terminalKanSheaf_heytingGluingPoset`, and the full packaged
     counterexample `thm_7_2_4_14_gluing_erratum_counterexample`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.HeytingVanishingGluingErratum

noncomputable section

/-! ### Section 1: General Corrected Gluing Identities -/

/-- The reduced open cover piece `V' = Vα \ closure K` in the gluing step of the proof of
HTT Theorem `7.2.4.14`. -/
@[expose]
def gluingReducedOpen {X : Type u} [TopologicalSpace X] (Vα K : Set X) : Set X :=
  Vα \ closure K

/-- The corrected exceptional subset `E = ((U ∪ Vα) \ U) ∩ closure K` removed from `V = U ∪ Vα`
when gluing `V' = Vα \ closure K` onto the prescribed open `U` (Hub `#3857`). -/
@[expose]
def gluingExceptionalSet {X : Type u} [TopologicalSpace X] (U Vα K : Set X) : Set X :=
  ((U ∪ Vα) \ U) ∩ closure K

@[simp]
theorem gluingReducedOpen_eq_sdiff_inter_closure {X : Type u} [TopologicalSpace X]
    (Vα K : Set X) :
    Vα \ (Vα ∩ closure K) = gluingReducedOpen Vα K := by
  ext x
  simp only [gluingReducedOpen, Set.mem_sdiff, Set.mem_inter_iff]
  tauto

/-- **Hub `#3857` (exact complement identity).** In any topological space `X`, the complement of
`V' ∪ U` inside `V = U ∪ Vα` is `((U ∪ Vα) \ U) ∩ closure K`. -/
theorem gluing_sdiff_union_eq_exceptionalSet {X : Type u} [TopologicalSpace X]
    (U Vα K : Set X) :
    (U ∪ Vα) \ (gluingReducedOpen Vα K ∪ U) = gluingExceptionalSet U Vα K := by
  ext x
  simp only [gluingReducedOpen, gluingExceptionalSet, Set.mem_sdiff, Set.mem_union,
    Set.mem_inter_iff]
  tauto

/-- **Hub `#3857` (boundary-restriction identity).** Whenever `K ⊆ U`, the corrected exceptional
set `((U ∪ Vα) \ U) ∩ closure K` equals `((U ∪ Vα) \ U) ∩ (closure K \ K)`. -/
theorem gluingExceptionalSet_eq_sdiff_inter_closure_sdiff {X : Type u} [TopologicalSpace X]
    {U Vα K : Set X} (hKU : K ⊆ U) :
    gluingExceptionalSet U Vα K = ((U ∪ Vα) \ U) ∩ (closure K \ K) := by
  ext x
  simp only [gluingExceptionalSet, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨⟨hxUV, hxNotU⟩, hxCl⟩
    exact ⟨⟨hxUV, hxNotU⟩, hxCl, fun hxK ↦ hxNotU (hKU hxK)⟩
  · rintro ⟨h, hxCl, _⟩
    exact ⟨h, hxCl⟩

/-- Variant of `gluingExceptionalSet_eq_sdiff_inter_closure_sdiff` using the ambient topological
`frontier K = closure K \ interior K`: since `interior K ⊆ K ⊆ U`, intersecting with `(U ∪ Vα) \ U`
also agrees with `((U ∪ Vα) \ U) ∩ frontier K`. -/
theorem gluingExceptionalSet_eq_sdiff_inter_frontier {X : Type u} [TopologicalSpace X]
    {U Vα K : Set X} (hKU : K ⊆ U) :
    gluingExceptionalSet U Vα K = ((U ∪ Vα) \ U) ∩ frontier K := by
  ext x
  simp only [gluingExceptionalSet, frontier, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨⟨hxUV, hxNotU⟩, hxCl⟩
    exact ⟨⟨hxUV, hxNotU⟩, hxCl, fun hxInt ↦ hxNotU (hKU (interior_subset hxInt))⟩
  · rintro ⟨h, hxCl, _⟩
    exact ⟨h, hxCl⟩

/-- **Hub `#3857` (explicit set-difference identity).** Whenever `K ⊆ U` and
`V' = Vα \ (Vα ∩ closure K)`, the points of `V = U ∪ Vα` omitted by `V' ∪ U` are precisely
`(V \ U) ∩ (closure K \ K)`. -/
theorem gluing_sdiff_union_eq_sdiff_inter_closure_sdiff {X : Type u} [TopologicalSpace X]
    {U Vα K : Set X} (hKU : K ⊆ U) :
    (U ∪ Vα) \ ((Vα \ (Vα ∩ closure K)) ∪ U) = ((U ∪ Vα) \ U) ∩ (closure K \ K) := by
  rw [gluingReducedOpen_eq_sdiff_inter_closure, gluing_sdiff_union_eq_exceptionalSet,
    gluingExceptionalSet_eq_sdiff_inter_closure_sdiff hKU]

/-- **Hub `#3857` (corrected gluing union identity).** `V' ∪ U = V \ E` where
`E = gluingExceptionalSet U Vα K`. -/
theorem gluing_union_eq_sdiff_exceptionalSet {X : Type u} [TopologicalSpace X]
    (U Vα K : Set X) :
    gluingReducedOpen Vα K ∪ U = (U ∪ Vα) \ gluingExceptionalSet U Vα K := by
  ext x
  simp only [gluingReducedOpen, gluingExceptionalSet, Set.mem_union, Set.mem_sdiff,
    Set.mem_inter_iff]
  tauto

/-- **Hub `#3857` (corrected gluing union identity via `closure K \ K`).** Whenever `K ⊆ U`,
`(Vα \ (Vα ∩ closure K)) ∪ U = (U ∪ Vα) \ (((U ∪ Vα) \ U) ∩ (closure K \ K))`. -/
theorem gluing_union_eq_sdiff_closure_sdiff {X : Type u} [TopologicalSpace X]
    {U Vα K : Set X} (hKU : K ⊆ U) :
    (Vα \ (Vα ∩ closure K)) ∪ U = (U ∪ Vα) \ (((U ∪ Vα) \ U) ∩ (closure K \ K)) := by
  rw [gluingReducedOpen_eq_sdiff_inter_closure, gluing_union_eq_sdiff_exceptionalSet,
    gluingExceptionalSet_eq_sdiff_inter_closure_sdiff hKU]

/-- The glued open `V' ∪ U` always retains the entire prescribed open `U`. -/
theorem subset_gluing_union {X : Type u} [TopologicalSpace X] (U Vα K : Set X) :
    U ⊆ gluingReducedOpen Vα K ∪ U :=
  Set.subset_union_right

/-- The corrected exceptional set `E = ((U ∪ Vα) \ U) ∩ closure K` is disjoint from the prescribed
open `U`. -/
theorem disjoint_gluingExceptionalSet_left {X : Type u} [TopologicalSpace X] (U Vα K : Set X) :
    Disjoint (gluingExceptionalSet U Vα K) U := by
  rw [Set.disjoint_left]
  intro x hxE hxU
  exact hxE.1.2 hxU

/-- Overlap identity in the gluing step: when `K` is cocompact closed in `U ∩ Vα`, the Mayer–Vietoris
intersection `V' ∩ U` equals `(U ∩ Vα) \ K`. -/
theorem gluingReducedOpen_inter_eq {X : Type u} [TopologicalSpace X] {U Vα K : Set X}
    (hK : IsCocompactClosedIn (U ∩ Vα) K) :
    gluingReducedOpen Vα K ∩ U = (U ∩ Vα) \ K := by
  ext x
  simp only [gluingReducedOpen, Set.mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨hxVα, hxNotCl⟩, hxU⟩
    exact ⟨⟨hxU, hxVα⟩, fun hxK ↦ hxNotCl (subset_closure hxK)⟩
  · rintro ⟨⟨hxU, hxVα⟩, hxNotK⟩
    refine ⟨⟨hxVα, fun hxCl ↦ hxNotK ?_⟩, hxU⟩
    exact hK.closure_inter_eq ▸ ⟨hxCl, hxU, hxVα⟩

/-- Exact characterization of when the printed set equality `V' ∪ U = V \ (V ∩ B)` holds for a
boundary candidate `B` satisfying `((U ∪ Vα) \ U) ∩ closure K = ((U ∪ Vα) \ U) ∩ B`: it holds if
and only if `U` is disjoint from `B`. -/
theorem gluing_union_eq_printed_iff {X : Type u} [TopologicalSpace X] {U Vα K B : Set X}
    (hB : gluingExceptionalSet U Vα K = ((U ∪ Vα) \ U) ∩ B) :
    (Vα \ (Vα ∩ closure K)) ∪ U = (U ∪ Vα) \ ((U ∪ Vα) ∩ B) ↔ Disjoint U B := by
  rw [gluingReducedOpen_eq_sdiff_inter_closure, gluing_union_eq_sdiff_exceptionalSet, hB]
  constructor
  · intro hEq
    rw [Set.disjoint_left]
    intro x hxU hxB
    have hxLHS : x ∈ (U ∪ Vα) \ (((U ∪ Vα) \ U) ∩ B) :=
      ⟨Or.inl hxU, fun h ↦ h.1.2 hxU⟩
    rw [hEq] at hxLHS
    exact hxLHS.2 ⟨Or.inl hxU, hxB⟩
  · intro hDisj
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨hxUV, hxNot⟩
      refine ⟨hxUV, fun ⟨_, hxB⟩ ↦ ?_⟩
      by_cases hxU : x ∈ U
      · exact Set.disjoint_left.mp hDisj hxU hxB
      · exact hxNot ⟨⟨hxUV, hxU⟩, hxB⟩
    · rintro ⟨hxUV, hxNot⟩
      exact ⟨hxUV, fun ⟨_, hxB⟩ ↦ hxNot ⟨hxUV, hxB⟩⟩

/-- When `K ⊆ U`, the printed equality with the relative boundary `∂K = closure K \ K` holds if
and only if `U` is disjoint from `closure K \ K`. -/
theorem gluing_union_eq_printed_closure_diff_iff {X : Type u} [TopologicalSpace X]
    {U Vα K : Set X} (hKU : K ⊆ U) :
    (Vα \ (Vα ∩ closure K)) ∪ U = (U ∪ Vα) \ ((U ∪ Vα) ∩ (closure K \ K)) ↔
      Disjoint U (closure K \ K) :=
  gluing_union_eq_printed_iff (gluingExceptionalSet_eq_sdiff_inter_closure_sdiff hKU)

/-- When `K ⊆ U`, the printed equality with the ambient frontier `∂K = frontier K` holds if and
only if `U` is disjoint from `frontier K`. -/
theorem gluing_union_eq_printed_frontier_iff {X : Type u} [TopologicalSpace X]
    {U Vα K : Set X} (hKU : K ⊆ U) :
    (Vα \ (Vα ∩ closure K)) ∪ U = (U ∪ Vα) \ ((U ∪ Vα) ∩ frontier K) ↔
      Disjoint U (frontier K) :=
  gluing_union_eq_printed_iff (gluingExceptionalSet_eq_sdiff_inter_frontier hKU)

/-- Any point `x ∈ U ∩ B` witnesses failure of the printed set equality
`(Vα \ (Vα ∩ closure K)) ∪ U = (U ∪ Vα) \ ((U ∪ Vα) ∩ B)`, because `x` belongs to the left-hand
side while being deleted from the right-hand side. -/
theorem gluing_union_ne_printed_of_mem_inter {X : Type u} [TopologicalSpace X]
    {U Vα K B : Set X} {x : X} (hxU : x ∈ U) (hxB : x ∈ B) :
    (Vα \ (Vα ∩ closure K)) ∪ U ≠ (U ∪ Vα) \ ((U ∪ Vα) ∩ B) := by
  intro hEq
  have hxLHS : x ∈ (Vα \ (Vα ∩ closure K)) ∪ U := Or.inr hxU
  rw [hEq] at hxLHS
  exact hxLHS.2 ⟨Or.inl hxU, hxB⟩

/-! ### Section 2: Heyting-Space Cocompactness and Dimension-Drop Bound -/

/-- In a Heyting space `X`, for compact opens `U, Vα` and cocompact closed `K ⊆ U ∩ Vα`, the
reduced cover piece `V' = Vα \ closure K` is open. -/
theorem isOpen_gluingReducedOpen {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    {U Vα K : Set X} (hUo : IsOpen U) (hUc : IsCompact U) (hVαo : IsOpen Vα) (hVαc : IsCompact Vα)
    (hK : IsCocompactClosedIn (U ∩ Vα) K) :
    IsOpen (gluingReducedOpen Vα K) := by
  have hCl : IsCocompactClosed (closure K) :=
    hK.isCocompactClosed_closure (hUo.inter hVαo)
      (IsHeytingSpace.isCompact_inter_of_isOpen hUo hUc hVαo hVαc)
  simpa only [gluingReducedOpen, Set.sdiff_eq] using hVαo.inter hCl.1

/-- In a Heyting space `X`, for compact opens `U, Vα` and cocompact closed `K ⊆ U ∩ Vα`, the
reduced cover piece `V' = Vα \ closure K` is compact. -/
theorem isCompact_gluingReducedOpen {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    {U Vα K : Set X} (hUo : IsOpen U) (hUc : IsCompact U) (hVαo : IsOpen Vα) (hVαc : IsCompact Vα)
    (hK : IsCocompactClosedIn (U ∩ Vα) K) :
    IsCompact (gluingReducedOpen Vα K) := by
  have hCl : IsCocompactClosed (closure K) :=
    hK.isCocompactClosed_closure (hUo.inter hVαo)
      (IsHeytingSpace.isCompact_inter_of_isOpen hUo hUc hVαo hVαc)
  simpa only [gluingReducedOpen, Set.sdiff_eq] using
    IsHeytingSpace.isCompact_inter_of_isOpen hVαo hVαc hCl.1 hCl.2

/-- In a Heyting space `X`, the corrected exceptional set `E = ((U ∪ Vα) \ U) ∩ closure K` is
cocompact closed in `V = U ∪ Vα`. -/
theorem isCocompactClosedIn_gluingExceptionalSet {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {U Vα K : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    (hVαo : IsOpen Vα) (hVαc : IsCompact Vα) (hK : IsCocompactClosedIn (U ∩ Vα) K) :
    IsCocompactClosedIn (U ∪ Vα) (gluingExceptionalSet U Vα K) := by
  refine ⟨fun _ hx ↦ hx.1.1, ?_, ?_⟩
  · rw [← gluing_union_eq_sdiff_exceptionalSet]
    exact (isOpen_gluingReducedOpen hUo hUc hVαo hVαc hK).union hUo
  · rw [← gluing_union_eq_sdiff_exceptionalSet]
    exact (isCompact_gluingReducedOpen hUo hUc hVαo hVαc hK).union hUc

/-- The ambient closure of the corrected exceptional set `E = ((U ∪ Vα) \ U) ∩ closure K` is
contained in the relative boundary `closure K \ K`. -/
theorem closure_gluingExceptionalSet_subset_closure_diff {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {U Vα K : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    (hVαo : IsOpen Vα) (hVαc : IsCompact Vα) (hK : IsCocompactClosedIn (U ∩ Vα) K) :
    closure (gluingExceptionalSet U Vα K) ⊆ closure K \ K := by
  have hBdryClosed : IsClosed (closure K \ K) :=
    (hK.isCocompactClosed_closure_diff (hUo.inter hVαo)
      (IsHeytingSpace.isCompact_inter_of_isOpen hUo hUc hVαo hVαc)).isClosed
  refine closure_minimal ?_ hBdryClosed
  rw [gluingExceptionalSet_eq_sdiff_inter_closure_sdiff (hK.1.trans Set.inter_subset_left)]
  exact Set.inter_subset_right

/-- The ambient closure of the corrected exceptional set `E` is cocompact closed in `X`. -/
theorem isCocompactClosed_closure_gluingExceptionalSet {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {U Vα K : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    (hVαo : IsOpen Vα) (hVαc : IsCompact Vα) (hK : IsCocompactClosedIn (U ∩ Vα) K) :
    IsCocompactClosed (closure (gluingExceptionalSet U Vα K)) :=
  (isCocompactClosedIn_gluingExceptionalSet hUo hUc hVαo hVαc hK).isCocompactClosed_closure
    (hUo.union hVαo) (hUc.union hVαc)

/-- **Hub `#3857` (dimension-drop bound).** If `closure K` has Heyting dimension `< d + 1` in a
Heyting space `X`, then the ambient closure of the corrected exceptional set
`E = ((U ∪ Vα) \ U) ∩ closure K` has Heyting dimension `< d` (via `hasHeytingDimLTInt_closure_diff`
and HTT Proposition `7.2.4.5` for cocompact closed subsets). -/
theorem hasHeytingDimLTInt_closure_gluingExceptionalSet {X : Type u} [TopologicalSpace X]
    [IsHeytingSpace X] {U Vα K : Set X} (hUo : IsOpen U) (hUc : IsCompact U)
    (hVαo : IsOpen Vα) (hVαc : IsCompact Vα) (hK : IsCocompactClosedIn (U ∩ Vα) K) {d : ℤ}
    (hDim : HasHeytingDimLTInt (closure K : Set X) (d + 1)) :
    HasHeytingDimLTInt (closure (gluingExceptionalSet U Vα K) : Set X) d := by
  have hIO : IsOpen (U ∩ Vα) := hUo.inter hVαo
  have hIC : IsCompact (U ∩ Vα) := IsHeytingSpace.isCompact_inter_of_isOpen hUo hUc hVαo hVαc
  exact HasHeytingDimLTInt.of_cocompactClosed_subset
    (isCocompactClosed_closure_gluingExceptionalSet hUo hUc hVαo hVαc hK)
    (hK.isCocompactClosed_closure_diff hIO hIC)
    (closure_gluingExceptionalSet_subset_closure_diff hUo hUc hVαo hVαc hK)
    (hK.hasHeytingDimLTInt_closure_diff hIO hIC hDim)

/-- **Hub `#3857` (complete corrected gluing step for HTT Theorem `7.2.4.14`).** Given compact
opens `U, Vα` covering `V = U ∪ Vα` in a Heyting space `X` and a cocompact closed subset
`K ⊆ U ∩ Vα` with `HasHeytingDimLTInt (closure K) (-k + 1)`, setting
`V' = Vα \ (Vα ∩ closure K)` and `E = gluingExceptionalSet U Vα K` yields:
1. `V' ∪ U = V \ E`,
2. `E = (V \ U) ∩ (closure K \ K)`,
3. `Disjoint E U`,
4. `V' ∩ U = (U ∩ Vα) \ K`,
5. `IsOpen V' ∧ IsCompact V'`,
6. `IsCocompactClosedIn V E`,
7. `IsCocompactClosed (closure E)`,
8. `closure E ⊆ closure K \ K`, and
9. `HasHeytingDimLTInt (closure E) (-k)`. -/
theorem corrected_gluing_step {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]
    {U Vα K : Set X} (hUo : IsOpen U) (hUc : IsCompact U) (hVαo : IsOpen Vα) (hVαc : IsCompact Vα)
    (hK : IsCocompactClosedIn (U ∩ Vα) K) {k : ℤ}
    (hDim : HasHeytingDimLTInt (closure K : Set X) (-k + 1)) :
    let V := U ∪ Vα
    let V' := Vα \ (Vα ∩ closure K)
    let E := gluingExceptionalSet U Vα K
    V' ∪ U = V \ E ∧
      E = (V \ U) ∩ (closure K \ K) ∧
      Disjoint E U ∧
      V' ∩ U = (U ∩ Vα) \ K ∧
      (IsOpen V' ∧ IsCompact V') ∧
      IsCocompactClosedIn V E ∧
      IsCocompactClosed (closure E) ∧
      closure E ⊆ closure K \ K ∧
      HasHeytingDimLTInt (closure E : Set X) (-k) := by
  dsimp only
  rw [gluingReducedOpen_eq_sdiff_inter_closure]
  exact
    ⟨gluing_union_eq_sdiff_exceptionalSet U Vα K,
      gluingExceptionalSet_eq_sdiff_inter_closure_sdiff (hK.1.trans Set.inter_subset_left),
      disjoint_gluingExceptionalSet_left U Vα K,
      gluingReducedOpen_inter_eq hK,
      ⟨isOpen_gluingReducedOpen hUo hUc hVαo hVαc hK,
        isCompact_gluingReducedOpen hUo hUc hVαo hVαc hK⟩,
      isCocompactClosedIn_gluingExceptionalSet hUo hUc hVαo hVαc hK,
      isCocompactClosed_closure_gluingExceptionalSet hUo hUc hVαo hVαc hK,
      closure_gluingExceptionalSet_subset_closure_diff hUo hUc hVαo hVαc hK,
      hasHeytingDimLTInt_closure_gluingExceptionalSet hUo hUc hVαo hVαc hK hDim⟩

/-! ### Section 3: `@Yonoha`'s 4-Point Finite Noetherian Heyting Poset (Hub `#3857`) -/

end

/-- Underlying 4-element inductive type for `@Yonoha`'s finite poset counterexample in Hub `#3857`:
`a < g`, `b < g`, and an isolated point `d`. -/
inductive GluingPosetPt : Type where
  | a
  | b
  | g
  | d
  deriving DecidableEq

namespace GluingPosetPt

instance : Fintype GluingPosetPt where
  elems := {.a, .b, .g, .d}
  complete x := by cases x <;> simp

end GluingPosetPt

/-- Universe-polymorphic carrier of `@Yonoha`'s 4-point finite Noetherian Heyting poset
(`a < g`, `b < g`, isolated `d`, upper-set topology) from Hub `#3857`. -/
@[expose]
def HeytingGluingPoset : Type u := ULift.{u} GluingPosetPt

namespace HeytingGluingPoset

/-- The closed point `a < g` in `HeytingGluingPoset`. -/
@[expose]
def ptA : HeytingGluingPoset.{u} := ULift.up .a

/-- The closed point `b < g` in `HeytingGluingPoset`. -/
@[expose]
def ptB : HeytingGluingPoset.{u} := ULift.up .b

/-- The generic open point `g` (above `a` and `b`) in `HeytingGluingPoset`. -/
@[expose]
def ptG : HeytingGluingPoset.{u} := ULift.up .g

/-- The isolated clopen point `d` in `HeytingGluingPoset`. -/
@[expose]
def ptD : HeytingGluingPoset.{u} := ULift.up .d

instance : DecidableEq HeytingGluingPoset.{u} :=
  fun x y ↦ decidable_of_iff (x.down = y.down) ⟨fun h ↦ by cases x; cases y; cases h; rfl, congrArg ULift.down⟩

instance : Fintype HeytingGluingPoset.{u} :=
  Fintype.ofEquiv GluingPosetPt Equiv.ulift.symm

instance : Finite HeytingGluingPoset.{u} := inferInstance

theorem eq_ptA_or_ptB_or_ptG_or_ptD (x : HeytingGluingPoset.{u}) :
    x = ptA ∨ x = ptB ∨ x = ptG ∨ x = ptD := by
  rcases x with ⟨_ | _ | _ | _⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem ptA_ne_ptB : (ptA : HeytingGluingPoset.{u}) ≠ ptB := fun h ↦ by cases congrArg ULift.down h
theorem ptA_ne_ptG : (ptA : HeytingGluingPoset.{u}) ≠ ptG := fun h ↦ by cases congrArg ULift.down h
theorem ptA_ne_ptD : (ptA : HeytingGluingPoset.{u}) ≠ ptD := fun h ↦ by cases congrArg ULift.down h
theorem ptB_ne_ptG : (ptB : HeytingGluingPoset.{u}) ≠ ptG := fun h ↦ by cases congrArg ULift.down h
theorem ptB_ne_ptD : (ptB : HeytingGluingPoset.{u}) ≠ ptD := fun h ↦ by cases congrArg ULift.down h
theorem ptG_ne_ptD : (ptG : HeytingGluingPoset.{u}) ≠ ptD := fun h ↦ by cases congrArg ULift.down h

theorem up_eq_iff (x y : GluingPosetPt) :
    (ULift.up x : HeytingGluingPoset.{u}) = ULift.up y ↔ x = y :=
  ⟨congrArg ULift.down, congrArg ULift.up⟩

theorem card_eq_four : Fintype.card HeytingGluingPoset.{u} = 4 := by
  exact (Fintype.card_congr (Equiv.ulift : HeytingGluingPoset.{u} ≃ GluingPosetPt)).trans rfl

/-- Partial order on `HeytingGluingPoset`: `a < g`, `b < g`, and `d` incomparable to all other
points. -/
instance : PartialOrder HeytingGluingPoset.{u} where
  le x y := x = y ∨ (x = ptA ∧ y = ptG) ∨ (x = ptB ∧ y = ptG)
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact (ptA_ne_ptG h.symm).elim
      · exact (ptB_ne_ptG h.symm).elim
    · rcases hyz with rfl | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact (ptA_ne_ptG h.symm).elim
      · exact (ptB_ne_ptG h.symm).elim
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rcases hyx with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact h.symm
      · exact (ptA_ne_ptG h.symm).elim
      · exact (ptB_ne_ptG h.symm).elim
    · rcases hyx with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact h.symm
      · exact (ptA_ne_ptG h.symm).elim
      · exact (ptB_ne_ptG h.symm).elim

theorem le_iff (x y : HeytingGluingPoset.{u}) :
    x ≤ y ↔ x = y ∨ (x = ptA ∧ y = ptG) ∨ (x = ptB ∧ y = ptG) :=
  Iff.rfl

theorem ptA_lt_ptG : (ptA : HeytingGluingPoset.{u}) < ptG :=
  lt_of_le_of_ne (Or.inr (Or.inl ⟨rfl, rfl⟩)) ptA_ne_ptG

theorem ptB_lt_ptG : (ptB : HeytingGluingPoset.{u}) < ptG :=
  lt_of_le_of_ne (Or.inr (Or.inr ⟨rfl, rfl⟩)) ptB_ne_ptG

theorem ptD_le_iff (y : HeytingGluingPoset.{u}) : (ptD : HeytingGluingPoset.{u}) ≤ y ↔ y = ptD := by
  rw [le_iff]
  constructor
  · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩)
    · rfl
    · exact (ptA_ne_ptD h.symm).elim
    · exact (ptB_ne_ptD h.symm).elim
  · rintro rfl; exact Or.inl rfl

theorem le_ptD_iff (x : HeytingGluingPoset.{u}) : x ≤ (ptD : HeytingGluingPoset.{u}) ↔ x = ptD := by
  rw [le_iff]
  constructor
  · rintro (rfl | ⟨_, h⟩ | ⟨_, h⟩)
    · rfl
    · exact (ptG_ne_ptD h.symm).elim
    · exact (ptG_ne_ptD h.symm).elim
  · rintro rfl; exact Or.inl rfl

/-- The upper-set (Alexandrov) topology on `HeytingGluingPoset`: a subset is open if and only if
it is an upper set. -/
instance : TopologicalSpace HeytingGluingPoset.{u} where
  IsOpen S := IsUpperSet S
  isOpen_univ := isUpperSet_univ
  isOpen_inter _ _ hs ht := hs.inter ht
  isOpen_sUnion _ h := isUpperSet_sUnion h

theorem isOpen_iff_isUpperSet {S : Set HeytingGluingPoset.{u}} :
    IsOpen S ↔ IsUpperSet S :=
  Iff.rfl

theorem isOpen_iff_mem {S : Set HeytingGluingPoset.{u}} :
    IsOpen S ↔ (ptA ∈ S → ptG ∈ S) ∧ (ptB ∈ S → ptG ∈ S) := by
  rw [isOpen_iff_isUpperSet]
  constructor
  · intro hS
    exact ⟨fun ha ↦ hS ptA_lt_ptG.le ha, fun hb ↦ hS ptB_lt_ptG.le hb⟩
  · rintro ⟨ha, hb⟩ x y hxy hxS
    rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxS
    · exact ha hxS
    · exact hb hxS

theorem isClosed_iff_mem {F : Set HeytingGluingPoset.{u}} :
    IsClosed F ↔ (ptG ∈ F → ptA ∈ F ∧ ptB ∈ F) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem]
  simp only [Set.mem_compl_iff]
  tauto

instance : NoetherianSpace HeytingGluingPoset.{u} :=
  noetherianSpace_iff_isCompact.2 fun s ↦ s.toFinite.isCompact

instance : IsHeytingSpace HeytingGluingPoset.{u} :=
  IsHeytingSpace.of_noetherianSpace HeytingGluingPoset.{u}

instance : T0Space HeytingGluingPoset.{u} where
  t0 x y hxy := by
    have hEq : ∀ S : Set HeytingGluingPoset.{u}, IsOpen S → (x ∈ S ↔ y ∈ S) := fun S hS ↦ by
      rw [← hS.mem_nhds_iff, ← hS.mem_nhds_iff, hxy]
    have hUpper (z : HeytingGluingPoset.{u}) : IsOpen (Set.Ici z) := IsUpperSet.Ici z
    have hxyLe : x ≤ y := (hEq (Set.Ici x) (hUpper x)).mp (Set.mem_Ici.mpr le_rfl)
    have hyxLe : y ≤ x := (hEq (Set.Ici y) (hUpper y)).mpr (Set.mem_Ici.mpr le_rfl)
    exact le_antisymm hxyLe hyxLe

theorem isOpen_singleton_ptG : IsOpen ({ptG} : Set HeytingGluingPoset.{u}) := by
  rw [isOpen_iff_mem]
  simp [ptA_ne_ptG, ptB_ne_ptG]

theorem isClopen_singleton_ptD : IsClopen ({ptD} : Set HeytingGluingPoset.{u}) := by
  refine ⟨?_, ?_⟩
  · rw [isClosed_iff_mem]; simp [ptG_ne_ptD]
  · rw [isOpen_iff_mem]; simp [ptA_ne_ptD, ptB_ne_ptD]

theorem isClosed_singleton_ptA : IsClosed ({ptA} : Set HeytingGluingPoset.{u}) := by
  rw [isClosed_iff_mem]; simp [ptA_ne_ptG.symm]

theorem isClosed_singleton_ptB : IsClosed ({ptB} : Set HeytingGluingPoset.{u}) := by
  rw [isClosed_iff_mem]; simp [ptB_ne_ptG.symm]

/-- Any subset of `{ptA, ptB}` has the discrete topology as a subspace of `HeytingGluingPoset`,
hence has Heyting dimension `≤ 0`. -/
theorem hasHeytingDimLE_zero_of_subset_pair {S : Set HeytingGluingPoset.{u}}
    (hS : S ⊆ {ptA, ptB}) :
    HasHeytingDimLE S ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  rw [hasHeytingDimLE_zero_iff]
  intro W hWo _
  refine ⟨?_, hWo⟩
  rw [isClosed_induced_iff]
  refine ⟨((↑) : S → HeytingGluingPoset.{u}) '' W, ?_, ?_⟩
  · rw [isClosed_iff_mem]
    rintro ⟨⟨x, hxS⟩, _, hxeq⟩
    rcases hS hxS with rfl | rfl
    · exact (ptA_ne_ptG hxeq).elim
    · exact (ptB_ne_ptG hxeq).elim
  · ext x
    simp only [Set.mem_preimage, Set.mem_image, Subtype.coe_inj, exists_eq_right]

/-- For every open subset `W ⊆ HeytingGluingPoset`, `frontier W ⊆ {ptA, ptB}`. -/
theorem frontier_subset_pair_of_isOpen {W : Set HeytingGluingPoset.{u}} (hWo : IsOpen W) :
    frontier W ⊆ ({ptA, ptB} : Set HeytingGluingPoset.{u}) := by
  intro x hx
  have hxCl : x ∈ closure W := hx.1
  have hxNotW : x ∉ W := by simpa only [hWo.interior_eq] using hx.2
  rcases eq_ptA_or_ptB_or_ptG_or_ptD x with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · obtain ⟨y, hyG, hyW⟩ := mem_closure_iff.mp hxCl {ptG} isOpen_singleton_ptG rfl
    exact (hxNotW (Set.mem_singleton_iff.mp hyG ▸ hyW)).elim
  · obtain ⟨y, hyD, hyW⟩ := mem_closure_iff.mp hxCl {ptD} isClopen_singleton_ptD.isOpen rfl
    exact (hxNotW (Set.mem_singleton_iff.mp hyD ▸ hyW)).elim

/-! #### The Concrete Subsets from `@Yonoha` (Hub `#3857`) -/

/-- Ambient open `V = X` in `@Yonoha`'s finite counterexample (Hub `#3857`). -/
@[expose]
def setV : Set HeytingGluingPoset.{u} := Set.univ

/-- Prescribed open `U = {a, g, d}` in `@Yonoha`'s finite counterexample (Hub `#3857`). -/
@[expose]
def setU : Set HeytingGluingPoset.{u} := {ptA, ptG, ptD}

/-- Second cover piece `Vα = {b, g, d}` in `@Yonoha`'s finite counterexample (Hub `#3857`). -/
@[expose]
def setVα : Set HeytingGluingPoset.{u} := {ptB, ptG, ptD}

/-- Cocompact closed subset `K = {g}` of the overlap `U ∩ Vα = {g, d}` (Hub `#3857`). -/
@[expose]
def setK : Set HeytingGluingPoset.{u} := {ptG}

theorem isOpen_setU : IsOpen (setU : Set HeytingGluingPoset.{u}) := by
  rw [isOpen_iff_mem]
  exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun hb ↦ by
    rcases hb with h | h | h
    · exact (ptA_ne_ptB h.symm).elim
    · exact (ptB_ne_ptG h).elim
    · exact (ptB_ne_ptD h).elim⟩

theorem isCompact_setU : IsCompact (setU : Set HeytingGluingPoset.{u}) :=
  NoetherianSpace.isCompact _

theorem setU_ne_univ : (setU : Set HeytingGluingPoset.{u}) ≠ Set.univ := by
  intro h
  have hb : (ptB : HeytingGluingPoset.{u}) ∈ (setU : Set HeytingGluingPoset.{u}) :=
    h.symm ▸ Set.mem_univ (ptB : HeytingGluingPoset.{u})
  rcases hb with h' | h' | h'
  · exact ptA_ne_ptB h'.symm
  · exact ptB_ne_ptG h'
  · exact ptB_ne_ptD h'

theorem setU_nonempty : (setU : Set HeytingGluingPoset.{u}).Nonempty :=
  ⟨ptA, Or.inl rfl⟩

theorem isOpen_setVα : IsOpen (setVα : Set HeytingGluingPoset.{u}) := by
  rw [isOpen_iff_mem]
  exact ⟨fun ha ↦ by
    rcases ha with h | h | h
    · exact (ptA_ne_ptB h).elim
    · exact (ptA_ne_ptG h).elim
    · exact (ptA_ne_ptD h).elim,
    fun _ ↦ Or.inr (Or.inl rfl)⟩

theorem isCompact_setVα : IsCompact (setVα : Set HeytingGluingPoset.{u}) :=
  NoetherianSpace.isCompact _

theorem setVα_ne_univ : (setVα : Set HeytingGluingPoset.{u}) ≠ Set.univ := by
  intro h
  have ha : (ptA : HeytingGluingPoset.{u}) ∈ (setVα : Set HeytingGluingPoset.{u}) :=
    h.symm ▸ Set.mem_univ (ptA : HeytingGluingPoset.{u})
  rcases ha with h' | h' | h'
  · exact ptA_ne_ptB h'
  · exact ptA_ne_ptG h'
  · exact ptA_ne_ptD h'

theorem setVα_nonempty : (setVα : Set HeytingGluingPoset.{u}).Nonempty :=
  ⟨ptB, Or.inl rfl⟩

theorem setU_union_setVα :
    (setU : Set HeytingGluingPoset.{u}) ∪ setVα = setV := by
  ext x
  rcases eq_ptA_or_ptB_or_ptG_or_ptD x with rfl | rfl | rfl | rfl <;>
    simp [setU, setVα, setV]

theorem setU_inter_setVα :
    (setU : Set HeytingGluingPoset.{u}) ∩ setVα = {ptG, ptD} := by
  ext x
  simp only [setU, setVα, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_ptA_or_ptB_or_ptG_or_ptD x with rfl | rfl | rfl | rfl <;> decide

theorem isCocompactClosedIn_setK :
    IsCocompactClosedIn ((setU : Set HeytingGluingPoset.{u}) ∩ setVα) setK := by
  have hDiff : ((setU : Set HeytingGluingPoset.{u}) ∩ setVα) \ setK = {ptD} := by
    rw [setU_inter_setVα]
    ext x
    simp only [setK, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases eq_ptA_or_ptB_or_ptG_or_ptD x with rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_⟩
  · rw [setU_inter_setVα]; rintro x rfl; exact Or.inl rfl
  · rw [hDiff]; exact isClopen_singleton_ptD.isOpen
  · rw [hDiff]; exact NoetherianSpace.isCompact _

theorem setK_nonempty : (setK : Set HeytingGluingPoset.{u}).Nonempty :=
  ⟨ptG, rfl⟩

theorem setK_ne_inter :
    (setK : Set HeytingGluingPoset.{u}) ≠ setU ∩ setVα := by
  intro h
  rw [setU_inter_setVα] at h
  have hd : (ptD : HeytingGluingPoset.{u}) ∈ setK := h.symm ▸ Or.inr rfl
  exact ptG_ne_ptD hd.symm

theorem closure_setK :
    closure (setK : Set HeytingGluingPoset.{u}) = {ptA, ptB, ptG} := by
  have hClosed : IsClosed ({ptA, ptB, ptG} : Set HeytingGluingPoset.{u}) := by
    rw [isClosed_iff_mem]
    intro _
    exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ hClosed
    rintro x rfl
    exact Or.inr (Or.inr rfl)
  · intro x hx
    rw [mem_closure_iff]
    intro O hOo hxO
    rcases hx with rfl | rfl | rfl
    · exact ⟨ptG, (isOpen_iff_mem.mp hOo).1 hxO, rfl⟩
    · exact ⟨ptG, (isOpen_iff_mem.mp hOo).2 hxO, rfl⟩
    · exact ⟨ptG, hxO, rfl⟩

theorem interior_setK :
    interior (setK : Set HeytingGluingPoset.{u}) = {ptG} :=
  isOpen_singleton_ptG.interior_eq

theorem closure_setK_diff_setK :
    closure (setK : Set HeytingGluingPoset.{u}) \ setK = {ptA, ptB} := by
  rw [closure_setK]
  ext x
  simp only [setK, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_ptA_or_ptB_or_ptG_or_ptD x with rfl | rfl | rfl | rfl <;> decide

theorem frontier_setK :
    frontier (setK : Set HeytingGluingPoset.{u}) = {ptA, ptB} := by
  rw [frontier, interior_setK]
  exact closure_setK_diff_setK

theorem gluingReducedOpen_setVα_setK :
    gluingReducedOpen (setVα : Set HeytingGluingPoset.{u}) setK = {ptD} := by
  rw [gluingReducedOpen, closure_setK]
  ext x
  simp only [setVα, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_ptA_or_ptB_or_ptG_or_ptD x with rfl | rfl | rfl | rfl <;> decide

theorem gluing_lhs_eq :
    ((setVα : Set HeytingGluingPoset.{u}) \ (setVα ∩ closure setK)) ∪ setU = {ptA, ptG, ptD} := by
  rw [gluingReducedOpen_eq_sdiff_inter_closure, gluingReducedOpen_setVα_setK]
  ext x
  simp only [setU, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_ptA_or_ptB_or_ptG_or_ptD x with rfl | rfl | rfl | rfl <;> decide

theorem printed_rhs_frontier_eq :
    (setV : Set HeytingGluingPoset.{u}) \ (setV ∩ frontier setK) = {ptG, ptD} := by
  rw [frontier_setK]
  ext x
  simp only [setV, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rcases eq_ptA_or_ptB_or_ptG_or_ptD x with rfl | rfl | rfl | rfl <;> decide

theorem printed_rhs_closure_diff_eq :
    (setV : Set HeytingGluingPoset.{u}) \ (setV ∩ (closure setK \ setK)) = {ptG, ptD} := by
  rw [closure_setK_diff_setK]
  ext x
  simp only [setV, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rcases eq_ptA_or_ptB_or_ptG_or_ptD x with rfl | rfl | rfl | rfl <;> decide

theorem ptA_mem_gluing_lhs :
    (ptA : HeytingGluingPoset.{u}) ∈ (setVα \ (setVα ∩ closure setK)) ∪ setU :=
  Or.inr (Or.inl rfl)

theorem ptA_notMem_printed_rhs_frontier :
    (ptA : HeytingGluingPoset.{u}) ∉ setV \ (setV ∩ frontier setK) := by
  rw [printed_rhs_frontier_eq]
  simp [ptA_ne_ptG, ptA_ne_ptD]

theorem ptA_notMem_printed_rhs_closure_diff :
    (ptA : HeytingGluingPoset.{u}) ∉ setV \ (setV ∩ (closure setK \ setK)) := by
  rw [printed_rhs_closure_diff_eq]
  simp [ptA_ne_ptG, ptA_ne_ptD]

/-- **Hub `#3857` (refutation under ambient frontier).** On `@Yonoha`'s 4-point finite Noetherian
Heyting poset, the printed gluing equality `V' ∪ U = V \ (V ∩ ∂K)` fails with `∂K = frontier K`
because `ptA` lies in `V' ∪ U` but is wrongly deleted from the right-hand side. -/
theorem gluing_lhs_ne_printed_rhs_frontier :
    ((setVα : Set HeytingGluingPoset.{u}) \ (setVα ∩ closure setK)) ∪ setU ≠
      setV \ (setV ∩ frontier setK) := by
  rw [← setU_union_setVα]
  exact gluing_union_ne_printed_of_mem_inter (x := ptA) (Or.inl rfl)
    (by rw [frontier_setK]; exact Or.inl rfl)

/-- **Hub `#3857` (refutation under relative boundary).** On `@Yonoha`'s 4-point finite Noetherian
Heyting poset, the printed gluing equality `V' ∪ U = V \ (V ∩ ∂K)` also fails with the relative
boundary `∂K = closure K \ K`. -/
theorem gluing_lhs_ne_printed_rhs_closure_diff :
    ((setVα : Set HeytingGluingPoset.{u}) \ (setVα ∩ closure setK)) ∪ setU ≠
      setV \ (setV ∩ (closure setK \ setK)) := by
  rw [← setU_union_setVα]
  exact gluing_union_ne_printed_of_mem_inter (x := ptA) (Or.inl rfl)
    (by rw [closure_setK_diff_setK]; exact Or.inl rfl)

/-- On `@Yonoha`'s 4-point poset, the corrected exceptional set `E = ((U ∪ Vα) \ U) ∩ closure K`
is precisely `{ptB}`. -/
theorem gluingExceptionalSet_eq_singleton_ptB :
    gluingExceptionalSet (setU : Set HeytingGluingPoset.{u}) setVα setK = {ptB} := by
  rw [gluingExceptionalSet, setU_union_setVα, closure_setK]
  ext x
  simp only [setV, setU, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rcases eq_ptA_or_ptB_or_ptG_or_ptD x with rfl | rfl | rfl | rfl <;> decide

/-- On `@Yonoha`'s 4-point poset, `V' ∪ U = V \ {ptB}`. -/
theorem gluing_lhs_eq_sdiff_singleton_ptB :
    ((setVα : Set HeytingGluingPoset.{u}) \ (setVα ∩ closure setK)) ∪ setU = setV \ {ptB} := by
  rw [gluingReducedOpen_eq_sdiff_inter_closure, gluing_union_eq_sdiff_exceptionalSet,
    setU_union_setVα, gluingExceptionalSet_eq_singleton_ptB]

/-- On `@Yonoha`'s 4-point poset, the Mayer–Vietoris overlap `V' ∩ U` equals `(U ∩ Vα) \ K = {d}`. -/
theorem gluing_overlap_eq :
    ((setVα : Set HeytingGluingPoset.{u}) \ (setVα ∩ closure setK)) ∩ setU =
      (setU ∩ setVα) \ setK := by
  rw [gluingReducedOpen_eq_sdiff_inter_closure]
  exact gluingReducedOpen_inter_eq isCocompactClosedIn_setK

/-! #### Exact Heyting/Krull Dimensions and `k = -1` Induction Compatibility -/

theorem hasHeytingDimLE_one :
    HasHeytingDimLE HeytingGluingPoset.{u} ((1 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  rw [hasHeytingDimLE_coe_iff]
  intro W hWo _
  exact ⟨((0 : Ordinal.{u}) : WithBot Ordinal.{u}), WithBot.coe_lt_coe.mpr zero_lt_one,
    hasHeytingDimLE_zero_of_subset_pair (frontier_subset_pair_of_isOpen hWo)⟩

theorem not_hasHeytingDimLE_zero :
    ¬ HasHeytingDimLE HeytingGluingPoset.{u} ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  rw [hasHeytingDimLE_zero_iff]
  intro h
  have hFr := (h setK isOpen_singleton_ptG (NoetherianSpace.isCompact _)).frontier_eq
  rw [frontier_setK] at hFr
  have ha : (ptA : HeytingGluingPoset.{u}) ∈ (∅ : Set HeytingGluingPoset.{u}) :=
    hFr ▸ Or.inl rfl
  exact ha

/-- Helper: if `HasHeytingDimLE Y 1` and `¬ HasHeytingDimLE Y 0`, then `heytingDim Y = 1`. -/
private theorem heytingDim_eq_one_of_le_one_not_le_zero {Y : Type u} [TopologicalSpace Y]
    (h1 : HasHeytingDimLE Y ((1 : Ordinal.{u}) : WithBot Ordinal.{u}))
    (h0 : ¬ HasHeytingDimLE Y ((0 : Ordinal.{u}) : WithBot Ordinal.{u})) :
    heytingDim Y = (((1 : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) := by
  apply le_antisymm
  · exact (heytingDim_le_iff Y _).2 h1
  · unfold heytingDim
    split_ifs with hEx
    · refine WithTop.coe_le_coe.mpr ?_
      generalize hμDef : WellFounded.min (wellFounded_lt (α := WithBot Ordinal.{u})) _ hEx = μ
      have hμ : HasHeytingDimLE Y μ :=
        hμDef ▸ WellFounded.min_mem (wellFounded_lt (α := WithBot Ordinal.{u})) _ hEx
      by_contra hLt
      have hLt' : μ < ((1 : Ordinal.{u}) : WithBot Ordinal.{u}) := lt_of_not_ge hLt
      cases μ with
      | bot => exact h0 (hμ.mono bot_le)
      | coe β =>
        have hβ : β < (1 : Ordinal.{u}) := WithBot.coe_lt_coe.mp hLt'
        have hβ0 : β = (0 : Ordinal.{u}) := Order.lt_one_iff.mp hβ
        subst hβ0
        exact h0 hμ
    · exact le_top

/-- Exact Heyting dimension of `HeytingGluingPoset` is `1`. -/
theorem heytingDim_eq_one :
    heytingDim HeytingGluingPoset.{u} =
      (((1 : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) :=
  heytingDim_eq_one_of_le_one_not_le_zero hasHeytingDimLE_one not_hasHeytingDimLE_zero

/-- Exact Krull dimension of `HeytingGluingPoset` is `1`. -/
theorem krullDim_eq_one :
    krullDim HeytingGluingPoset.{u} = ((1 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  have h := heytingDim_eq_krullDim HeytingGluingPoset.{u}
  rw [heytingDim_eq_one] at h
  exact WithTop.coe_injective h.symm

theorem hasHeytingDimLE_closure_setK_one :
    HasHeytingDimLE (closure (setK : Set HeytingGluingPoset.{u}) : Set HeytingGluingPoset.{u})
      ((1 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  have hCl : IsCocompactClosed (closure (setK : Set HeytingGluingPoset.{u})) :=
    ⟨isClosed_closure.isOpen_compl, NoetherianSpace.isCompact _⟩
  exact hasHeytingDimLE_one.of_cocompactClosed hCl

theorem not_hasHeytingDimLE_closure_setK_zero :
    ¬ HasHeytingDimLE (closure (setK : Set HeytingGluingPoset.{u}) : Set HeytingGluingPoset.{u})
      ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  rw [hasHeytingDimLE_zero_iff]
  intro h
  let W : Set (closure (setK : Set HeytingGluingPoset.{u})) := (↑) ⁻¹' setK
  have hWo : IsOpen W := isOpen_singleton_ptG.preimage continuous_subtype_val
  have hWc : IsCompact W := NoetherianSpace.isCompact _
  have hClopen := h W hWo hWc
  have haCl : (ptA : HeytingGluingPoset.{u}) ∈ closure (setK : Set HeytingGluingPoset.{u}) := by
    rw [closure_setK]; exact Or.inl rfl
  let aSub : (closure (setK : Set HeytingGluingPoset.{u}) : Set HeytingGluingPoset.{u}) :=
    ⟨ptA, haCl⟩
  have haNotW : aSub ∉ W := by
    change (ptA : HeytingGluingPoset.{u}) ∉ setK
    exact ptA_ne_ptG
  have haInClosureW : aSub ∈ closure W := by
    rw [mem_closure_iff]
    intro O hOo haO
    rw [isOpen_induced_iff] at hOo
    obtain ⟨O', hO'o, rfl⟩ := hOo
    have hgO' : (ptG : HeytingGluingPoset.{u}) ∈ O' := (isOpen_iff_mem.mp hO'o).1 haO
    exact ⟨⟨ptG, subset_closure rfl⟩, hgO', rfl⟩
  have haW : aSub ∈ W := hClopen.isClosed.closure_eq ▸ haInClosureW
  exact haNotW haW

/-- Exact Heyting dimension of `closure setK = {a, b, g}` is `1`. -/
theorem heytingDim_closure_setK_eq_one :
    heytingDim (closure (setK : Set HeytingGluingPoset.{u}) : Set HeytingGluingPoset.{u}) =
      (((1 : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) :=
  heytingDim_eq_one_of_le_one_not_le_zero
    hasHeytingDimLE_closure_setK_one not_hasHeytingDimLE_closure_setK_zero

/-- At `k = -1`, `closure setK` satisfies the inductive-hypothesis dimension bound
`dim(closure K) < -k + 1 = 2` (Hub `#3857`). -/
theorem hasHeytingDimLTInt_closure_setK_neg_one :
    HasHeytingDimLTInt
      (closure (setK : Set HeytingGluingPoset.{u}) : Set HeytingGluingPoset.{u})
      (-(-1 : ℤ) + 1) := by
  have h2 : (-(-1 : ℤ) + 1) = ((1 : ℕ) : ℤ) + 1 := by norm_num
  rw [h2, hasHeytingDimLTInt_nat_succ]
  simpa only [Nat.cast_one] using hasHeytingDimLE_closure_setK_one

/-- At `k = -1`, the relative boundary `closure setK \ setK = {a, b}` has Heyting dimension
`< -k = 1` (dimension `0`). -/
theorem hasHeytingDimLTInt_closure_diff_setK_neg_one :
    HasHeytingDimLTInt
      (closure (setK : Set HeytingGluingPoset.{u}) \ setK : Set HeytingGluingPoset.{u})
      (-(-1 : ℤ)) :=
  isCocompactClosedIn_setK.hasHeytingDimLTInt_closure_diff
    (isOpen_setU.inter isOpen_setVα) (NoetherianSpace.isCompact _)
    hasHeytingDimLTInt_closure_setK_neg_one

/-- At `k = -1`, the ambient closure of the corrected exceptional set `E = {b}` has Heyting
dimension `< -k = 1` (dimension `0`). -/
theorem hasHeytingDimLTInt_closure_exceptional_neg_one :
    HasHeytingDimLTInt
      (closure (gluingExceptionalSet (setU : Set HeytingGluingPoset.{u}) setVα setK) :
        Set HeytingGluingPoset.{u})
      (-(-1 : ℤ)) :=
  hasHeytingDimLTInt_closure_gluingExceptionalSet
    isOpen_setU isCompact_setU isOpen_setVα isCompact_setVα
    isCocompactClosedIn_setK hasHeytingDimLTInt_closure_setK_neg_one

end HeytingGluingPoset

/-! ### Section 4: Terminal Heyting Kan Sheaf and Packaged Counterexample -/

noncomputable section

/-- The constant terminal sheaf of Kan complexes sending every open subset of `X` to `Δ[0]`. -/
@[expose]
def terminalKanSheaf (X : Type u) [TopologicalSpace X] : (Opens X)ᵒᵖ ⥤ SSet.{v} where
  obj _ := (Δ[0] : SSet.{v})
  map _ := 𝟙 (Δ[0] : SSet.{v})

@[simp]
theorem terminalKanSheaf_obj (X : Type u) [TopologicalSpace X] (U : (Opens X)ᵒᵖ) :
    (terminalKanSheaf.{u, v} X).obj U = (Δ[0] : SSet.{v}) :=
  rfl

@[simp]
theorem terminalKanSheaf_map (X : Type u) [TopologicalSpace X] {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) :
    (terminalKanSheaf.{u, v} X).map f = 𝟙 (Δ[0] : SSet.{v}) :=
  rfl

/-- `terminalKanSheaf X` is a Heyting sheaf of Kan complexes on any topological space `X`. -/
theorem isHeytingKanSheaf_terminalKanSheaf (X : Type u) [TopologicalSpace X] :
    IsHeytingKanSheaf (terminalKanSheaf.{u, v} X) where
  kan _ := kanComplex_standardPoint
  empty_contractible := by
    have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
    refine (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map (Δ[0] : SSet.{v})).2 ?_
    have hEq : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{v}) = 𝟙 (Δ[0] : SSet.{v}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq, CategoryTheory.Functor.map_id]
    infer_instance
  mayerVietoris U W _ _ := by
    have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
    have hComm : CommSq (𝟙 (Δ[0] : SSet.{v})) (𝟙 (Δ[0] : SSet.{v}))
        (𝟙 (Δ[0] : SSet.{v})) (𝟙 (Δ[0] : SSet.{v})) := ⟨rfl⟩
    let R : KanFibrationReplacement (𝟙 (Δ[0] : SSet.{v})) :=
      { obj := (Δ[0] : SSet.{v})
        i := 𝟙 (Δ[0] : SSet.{v})
        p := 𝟙 (Δ[0] : SSet.{v})
        fac := Category.id_comp _
        hasSimplicialHomotopyInverse := hasSimplicialHomotopyInverse_of_isIso (𝟙 _)
        fibration := inferInstance }
    refine (isHomotopyCartesian_iff_exists hComm).2 ⟨R, ?_⟩
    have hIso : IsIso (R.gap hComm) :=
      ⟨⟨stdSimplex.isTerminalObj₀.from _,
        stdSimplex.isTerminalObj₀.hom_ext _ _,
        by apply Limits.pullback.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    exact hasSimplicialHomotopyInverse_of_isIso (R.gap hComm)

/-- `terminalKanSheaf X` is strongly `k`-connective for every `k : ℤ` on any Heyting space `X`. -/
theorem isStronglyConnective_terminalKanSheaf (X : Type u) [TopologicalSpace X] [IsHeytingSpace X]
    (k : ℤ) :
    IsStronglyConnective (terminalKanSheaf.{u, v} X) k := by
  intro U hUc m _
  have hEmpty : IsEmpty (closure (∅ : Set X) : Set X) := by simp
  refine ⟨∅, isCocompactClosedIn_empty U.isOpen hUc, hasHeytingDimLTInt_of_isEmpty _ _,
    PUnit.{u + 1}, fun _ ↦ U, fun _ ↦ le_rfl,
    (Set.iUnion_const (U : Set X)).trans (Set.sdiff_empty (s := (U : Set X))).symm, fun _ ↦ ?_⟩
  exact ⟨stdSimplex.isTerminalObj₀.from Δ[m], stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- On `HeytingGluingPoset`, `terminalKanSheaf` satisfies both global vanishing characterizations
of HTT Theorem `7.2.4.14` for every `k : ℤ`. -/
theorem satisfiesGlobalVanishing_terminalKanSheaf_heytingGluingPoset (k : ℤ) :
    SatisfiesGlobalVanishingRel (terminalKanSheaf.{u, v} HeytingGluingPoset.{u}) k ∧
      SatisfiesGlobalVanishingAbs (terminalKanSheaf.{u, v} HeytingGluingPoset.{u}) k := by
  have hDim : HasHeytingDimLE HeytingGluingPoset.{u} ((1 : ℕ) : Ordinal.{u}) := by
    simpa only [Nat.cast_one] using HeytingGluingPoset.hasHeytingDimLE_one.{u}
  have hTfae := isStronglyConnective_tfae hDim
    (isHeytingKanSheaf_terminalKanSheaf.{u, v} HeytingGluingPoset.{u}) k
  have hStrong := isStronglyConnective_terminalKanSheaf.{u, v} HeytingGluingPoset.{u} k
  exact ⟨(hTfae.out 3 1).mp hStrong, (hTfae.out 3 2).mp hStrong⟩

/-- **Hub `#3857` (complete packaged counterexample for the HTT Theorem `7.2.4.14` gluing step).**
On `@Yonoha`'s 4-point finite Noetherian `T0` Heyting poset `HeytingGluingPoset.{u}` of Heyting
dimension `1`, with proper compact opens `U = {a, g, d}` and `Vα = {b, g, d}` covering `V = X`,
proper cocompact closed `K = {g} ⊆ U ∩ Vα` of closure dimension `1 < -(-1) + 1 = 2`, and the
strongly `(-1)`-connective terminal Heyting Kan sheaf:
1. Lurie's printed set equality `V' ∪ U = V \ (V ∩ ∂K)` fails under both the ambient frontier
   `∂K = frontier K` and the relative boundary `∂K = closure K \ K`;
2. the corrected exceptional set is `E = ((V \ U) ∩ (closure K \ K)) = {b}`, disjoint from `U`,
   satisfying `V' ∪ U = V \ E` and `HasHeytingDimLTInt (closure E) (-(-1))`. -/
theorem thm_7_2_4_14_gluing_erratum_counterexample :
    let X := HeytingGluingPoset.{u}
    let V := HeytingGluingPoset.setV.{u}
    let U := HeytingGluingPoset.setU.{u}
    let Vα := HeytingGluingPoset.setVα.{u}
    let K := HeytingGluingPoset.setK.{u}
    let V' := Vα \ (Vα ∩ closure K)
    let E := gluingExceptionalSet U Vα K
    let F := terminalKanSheaf.{u, v} X
    Fintype.card X = 4 ∧
      heytingDim X = (((1 : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) ∧
      (IsOpen U ∧ IsCompact U ∧ U ≠ Set.univ) ∧
      (IsOpen Vα ∧ IsCompact Vα ∧ Vα ≠ Set.univ) ∧
      U ∪ Vα = V ∧
      IsCocompactClosedIn (U ∩ Vα) K ∧
      HasHeytingDimLTInt (closure K : Set X) (-(-1 : ℤ) + 1) ∧
      heytingDim (closure K : Set X) =
        (((1 : Ordinal.{u}) : WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) ∧
      IsHeytingKanSheaf F ∧
      IsStronglyConnective F (-1) ∧
      V' ∪ U ≠ V \ (V ∩ frontier K) ∧
      V' ∪ U ≠ V \ (V ∩ (closure K \ K)) ∧
      E = {HeytingGluingPoset.ptB} ∧
      V' ∪ U = V \ E ∧
      Disjoint E U ∧
      HasHeytingDimLTInt (closure E : Set X) (-(-1 : ℤ)) := by
  exact
    ⟨HeytingGluingPoset.card_eq_four,
      HeytingGluingPoset.heytingDim_eq_one,
      ⟨HeytingGluingPoset.isOpen_setU, HeytingGluingPoset.isCompact_setU,
        HeytingGluingPoset.setU_ne_univ⟩,
      ⟨HeytingGluingPoset.isOpen_setVα, HeytingGluingPoset.isCompact_setVα,
        HeytingGluingPoset.setVα_ne_univ⟩,
      HeytingGluingPoset.setU_union_setVα,
      HeytingGluingPoset.isCocompactClosedIn_setK,
      HeytingGluingPoset.hasHeytingDimLTInt_closure_setK_neg_one,
      HeytingGluingPoset.heytingDim_closure_setK_eq_one,
      isHeytingKanSheaf_terminalKanSheaf HeytingGluingPoset.{u},
      isStronglyConnective_terminalKanSheaf HeytingGluingPoset.{u} (-1),
      HeytingGluingPoset.gluing_lhs_ne_printed_rhs_frontier,
      HeytingGluingPoset.gluing_lhs_ne_printed_rhs_closure_diff,
      HeytingGluingPoset.gluingExceptionalSet_eq_singleton_ptB,
      by rw [gluingReducedOpen_eq_sdiff_inter_closure, gluing_union_eq_sdiff_exceptionalSet,
          HeytingGluingPoset.setU_union_setVα],
      disjoint_gluingExceptionalSet_left _ _ _,
      HeytingGluingPoset.hasHeytingDimLTInt_closure_exceptional_neg_one⟩

end

end HigherToposTheory.HeytingVanishingGluingErratum
