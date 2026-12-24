module

import HigherToposTheory.Chapter5.SaturatedUndercategories
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-! # Examples for HTT Lemma 5.5.5.11

1. **Positive witness (saturated, NOT strongly saturated):**
   In `C3 = nerve (Fin 3)` (a small complete lattice, hence having all small colimits),
   let `satClass` be the class of arrows `a ≤ b` satisfying `a = b ∨ b = 2` (i.e. identities
   together with `0 → 2` and `1 → 2`, the coCartesian edges of `σ₀ : Δ[2] ⟶ Δ[1]`).
   - `satClass` is **saturated** (`IsSaturated.{0, 0} satClass`) and contains the
     non-equivalence `0 → 2`.
   - `satClass` is **not strongly saturated** (`¬ IsStronglySaturated.{0, 0} satClass`): on
     `0 → 1 → 2`, both `0 → 2` and `1 → 2` belong to `satClass` while `0 → 1` does not,
     violating two-out-of-three. Thus HTT Lemma 5.5.5.11 strictly generalizes HTT Lemma 5.5.4.12.
   - At vertex `0`, `undercategoryFullSubcategory satClass 0` properly omits `0 → 1` while
     containing `0 → 0` and `0 → 2`, is stable under all small colimits in `C3_{0/}`
     (`IsStableUnderSmallColimits`), has all small colimits, and its inclusion into `C3_{0/}`
     preserves and reflects all small colimits.

2. **Negative control (contains all equivalences, NOT saturated):**
   In `Q = nerve (Finset (Fin 2))`, let `nonSatClass` consist of all arrows except
   `∅ → univ`. Then `nonSatClass` contains all equivalences (and both `∅ → {0}` and `∅ → {1}`),
   yet `undercategoryEdgeProp nonSatClass ∅` is **not** stable under small colimits in `Q_{∅/}`:
   the binary coproduct of `∅ → {0}` and `∅ → {1}` has apex `∅ → univ ∉ nonSatClass`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.SaturatedUndercategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{0})

/-- The source element of an edge in the nerve of a partial order. -/
private def edgeSrc {U : Type} [PartialOrder U] (f : I ⟶ nerve U) : U :=
  (SSet.yonedaEquiv f).obj 0

/-- The target element of an edge in the nerve of a partial order. -/
private def edgeTgt {U : Type} [PartialOrder U] (f : I ⟶ nerve U) : U :=
  (SSet.yonedaEquiv f).obj 1

private theorem edgeSrc_le_edgeTgt {U : Type} [PartialOrder U] (f : I ⟶ nerve U) :
    edgeSrc f ≤ edgeTgt f :=
  leOfHom ((SSet.yonedaEquiv f).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

private theorem edgeSrc_eq_app {U : Type} [PartialOrder U] (f : I ⟶ nerve U) :
    edgeSrc f = nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  have h : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) := by
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
  rw [h, stdSimplex.yonedaEquiv_δ_comp]
  rfl

private theorem edgeTgt_eq_app {U : Type} [PartialOrder U] (f : I ⟶ nerve U) :
    edgeTgt f = nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  have h : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) := by
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
  rw [h, stdSimplex.yonedaEquiv_δ_comp]
  rfl

private theorem edge_eq_const_of_src_eq_tgt {U : Type} [PartialOrder U] {f : I ⟶ nerve U}
    (h : edgeSrc f = edgeTgt f) :
    f = SSet.const (show (nerve U) _⦋0⦌ from nerveEquiv.symm (edgeSrc f)) := by
  apply SSet.yonedaEquiv.injective
  have hc : SSet.yonedaEquiv (SSet.const (X := I) (show (nerve U) _⦋0⦌ from nerveEquiv.symm (edgeSrc f))) =
      ComposableArrows.mk₁ (𝟙 (edgeSrc f)) :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  rw [hc]
  exact ComposableArrows.ext₁ rfl h.symm (Subsingleton.elim _ _)

private theorem edgeSrc_eq_edgeTgt_of_isEquivalenceEdge {U : Type} [PartialOrder U]
    {f : I ⟶ nerve U} (hf : IsEquivalenceEdge f) : edgeSrc f = edgeTgt f := by
  have h1 : edgeSrc f ≤ edgeTgt f := edgeSrc_le_edgeTgt f
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct (Edge.mk' (SSet.yonedaEquiv f))).1 hf
  let g : I ⟶ nerve U := SSet.yonedaEquiv.symm inv.inv.edge
  have hg := edgeSrc_le_edgeTgt g
  have hsrc : edgeSrc g = edgeTgt f := by
    change nerveEquiv ((nerve U).δ (1 : Fin 2) (SSet.yonedaEquiv g)) =
      nerveEquiv ((nerve U).δ (0 : Fin 2) (SSet.yonedaEquiv f))
    rw [show SSet.yonedaEquiv g = inv.inv.edge from Equiv.apply_symm_apply _ _, inv.inv.src_eq]
  have htgt : edgeTgt g = edgeSrc f := by
    change nerveEquiv ((nerve U).δ (0 : Fin 2) (SSet.yonedaEquiv g)) =
      nerveEquiv ((nerve U).δ (1 : Fin 2) (SSet.yonedaEquiv f))
    rw [show SSet.yonedaEquiv g = inv.inv.edge from Equiv.apply_symm_apply _ _, inv.inv.tgt_eq]
  rw [hsrc, htgt] at hg
  exact le_antisymm h1 hg

private theorem admitsSmallColimits_nerve_finiteLattice {U : Type} [Fintype U] [Lattice U]
    [BoundedOrder U] : PresheafAmbient.AdmitsSmallColimits.{0, 0} (nerve U) := by
  intro K _ p
  have hU : HasSmallColimits (nerve U) := hasSmallColimits_nerve_iff.2 fun s ↦
    let := Fintype.toCompleteLattice U
    ⟨sSup s, isLUB_sSup s⟩
  exact hU K p

private theorem edgeSrc_edgeOfArrowVertex {U : Type} [PartialOrder U]
    (v : ((ihom I).obj (nerve U)) _⦋0⦌) :
    edgeSrc (edgeOfArrowVertex v) =
      nerveEquiv ((arrowEndpoint (nerve U) 0).app (op ⦋0⦌) v) := by
  rw [edgeSrc_eq_app]
  congr 1
  have h : (edgeOfArrowVertex v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ edgeOfArrowVertex v) := by
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
  rw [h, edgeOfArrowVertex, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    Category.comp_id, stdSimplex.δ_one_eq_const,
    stdSimplex.isTerminalObj₀.hom_ext (SSet.const _ ≫ stdSimplex.isTerminalObj₀.from I) (𝟙 _)]
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ arrowEndpoint (nerve U) 0) = _
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private theorem edgeTgt_edgeOfArrowVertex {U : Type} [PartialOrder U]
    (v : ((ihom I).obj (nerve U)) _⦋0⦌) :
    edgeTgt (edgeOfArrowVertex v) =
      nerveEquiv ((arrowEndpoint (nerve U) 1).app (op ⦋0⦌) v) := by
  rw [edgeTgt_eq_app]
  congr 1
  have h : (edgeOfArrowVertex v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ edgeOfArrowVertex v) := by
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
  rw [h, edgeOfArrowVertex, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    Category.comp_id, stdSimplex.δ_zero_eq_const,
    stdSimplex.isTerminalObj₀.hom_ext (SSet.const _ ≫ stdSimplex.isTerminalObj₀.from I) (𝟙 _)]
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ arrowEndpoint (nerve U) 1) = _
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-! ### Part 1: Positive witness — saturated, NOT strongly saturated on `nerve (Fin 3)` -/

section PositiveWitness

private abbrev C3 := nerve (Fin 3)

/-- The class `satClass` in `nerve (Fin 3)` consisting of all identities together with `0 → 2`
and `1 → 2` (equivalently, the coCartesian edges of `σ₀ : Δ[2] ⟶ Δ[1]`). -/
private def satClass : Set (I ⟶ C3) :=
  {f | edgeSrc f = edgeTgt f ∨ edgeTgt f = 2}

private def edge3 {a b : Fin 3} (h : a ≤ b) : I ⟶ C3 :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE h))

private theorem edgeSrc_edge3 {a b : Fin 3} (h : a ≤ b) : edgeSrc (edge3 h) = a := by
  unfold edgeSrc edge3
  rw [Equiv.apply_symm_apply]
  rfl

private theorem edgeTgt_edge3 {a b : Fin 3} (h : a ≤ b) : edgeTgt (edge3 h) = b := by
  unfold edgeTgt edge3
  rw [Equiv.apply_symm_apply]
  rfl

private theorem isSaturated_satClass : IsSaturated.{0, 0} satClass where
  colimit {K q} _ hq hVert := by
    have hC3 : PresheafAmbient.AdmitsSmallColimits.{0, 0} C3 :=
      admitsSmallColimits_nerve_finiteLattice
    have hEval (i : Fin 2) : IsColimitDiagram (q ≫ arrowEndpoint C3 i) :=
      ((isColimitDiagram_functorSimplicialSet_iff q fun s ↦ by
        obtain ⟨c', hc'base, hc'⟩ := hC3 ((simplicialRightConeDiagram.app K ≫ q) ≫ evalAtVertex s C3)
        exact ⟨c', hc'base, hc'⟩).1 hq) (stdSimplex.obj₀Equiv.symm i)
    have hLUB0 : IsLUB (Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ (q ≫ arrowEndpoint C3 0))))
        (rightConeApex (q ≫ arrowEndpoint C3 0)) :=
      (isColimitDiagram_nerve_iff (q ≫ arrowEndpoint C3 0)).1 (hEval 0)
    have hLUB1 : IsLUB (Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ (q ≫ arrowEndpoint C3 1))))
        (rightConeApex (q ≫ arrowEndpoint C3 1)) :=
      (isColimitDiagram_nerve_iff (q ≫ arrowEndpoint C3 1)).1 (hEval 1)
    change edgeSrc (edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) =
        edgeTgt (edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) ∨
      edgeTgt (edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) = 2
    rw [edgeSrc_edgeOfArrowVertex, edgeTgt_edgeOfArrowVertex]
    have hApex0 : nerveEquiv ((arrowEndpoint C3 0).app (op ⦋0⦌)
        (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) = rightConeApex (q ≫ arrowEndpoint C3 0) := by
      unfold rightConeApex simplicialRightConeVertex
      congr 1
      change ((q ≫ arrowEndpoint C3 0).app (op ⦋0⦌))
        (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{0}))) = _
      congr 1
      rw [← Category.id_comp (simplicialJoinInr K (Δ[0] : SSet.{0})), SSet.yonedaEquiv_comp]
      exact congrArg ((simplicialJoinInr K (Δ[0] : SSet.{0})).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _))
    have hApex1 : nerveEquiv ((arrowEndpoint C3 1).app (op ⦋0⦌)
        (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) = rightConeApex (q ≫ arrowEndpoint C3 1) := by
      unfold rightConeApex simplicialRightConeVertex
      congr 1
      change ((q ≫ arrowEndpoint C3 1).app (op ⦋0⦌))
        (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{0}))) = _
      congr 1
      rw [← Category.id_comp (simplicialJoinInr K (Δ[0] : SSet.{0})), SSet.yonedaEquiv_comp]
      exact congrArg ((simplicialJoinInr K (Δ[0] : SSet.{0})).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _))
    rw [hApex0, hApex1]
    by_cases h2 : ∃ x : K _⦋0⦌,
        posetNerveEval (simplicialJoinInl K Δ[0] ≫ (q ≫ arrowEndpoint C3 1)) x = 2
    · right
      obtain ⟨x, hx⟩ := h2
      have hle : (2 : Fin 3) ≤ rightConeApex (q ≫ arrowEndpoint C3 1) := by
        rw [← hx]
        exact hLUB1.1 ⟨x, rfl⟩
      exact le_antisymm (Fin.le_last _) hle
    · left
      push Not at h2
      have hEq : Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ (q ≫ arrowEndpoint C3 0))) =
          Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ (q ≫ arrowEndpoint C3 1))) := by
        ext u
        simp only [Set.mem_range]
        constructor <;> rintro ⟨x, rfl⟩
        · refine ⟨x, ?_⟩
          have hv := hVert x
          change edgeSrc (edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) =
              edgeTgt (edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) ∨
            edgeTgt (edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) = 2 at hv
          rw [edgeSrc_edgeOfArrowVertex, edgeTgt_edgeOfArrowVertex] at hv
          exact (hv.resolve_right (h2 x)).symm
        · refine ⟨x, ?_⟩
          have hv := hVert x
          change edgeSrc (edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) =
              edgeTgt (edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) ∨
            edgeTgt (edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) = 2 at hv
          rw [edgeSrc_edgeOfArrowVertex, edgeTgt_edgeOfArrowVertex] at hv
          exact hv.resolve_right (h2 x)
      rw [hEq] at hLUB0
      exact hLUB0.unique hLUB1
  equivalence hf := Or.inl (edgeSrc_eq_edgeTgt_of_isEquivalenceEdge hf)
  comp s hf hg := by
    have h01 : edgeSrc (stdSimplex.δ 2 ≫ s) = edgeSrc (stdSimplex.δ 1 ≫ s) := by
      unfold edgeSrc
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
      rfl
    have h12 : edgeTgt (stdSimplex.δ 2 ≫ s) = edgeSrc (stdSimplex.δ 0 ≫ s) := by
      unfold edgeSrc edgeTgt
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
      rfl
    have h23 : edgeTgt (stdSimplex.δ 0 ≫ s) = edgeTgt (stdSimplex.δ 1 ≫ s) := by
      unfold edgeTgt
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
      rfl
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · left; rw [← h01, hf, h12, hg, h23]
    · right; rw [← h23, hg]
    · right; rw [← h23, ← hg, ← h12, hf]
    · right; rw [← h23, hg]
  pushout {s} hsq hs0 := by
    have hC3 : PresheafAmbient.AdmitsSmallColimits.{0, 0} C3 :=
      admitsSmallColimits_nerve_finiteLattice
    rcases hs0 with hs0 | hs0
    · left
      have heq0 : IsEquivalenceEdge (edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
        rw [edge_eq_const_of_src_eq_tgt hs0]
        exact isEquivalenceEdge_const _
      have heq1 : IsEquivalenceEdge (edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
        (isLeast_isStronglySaturated_equivalences hC3).1.pushout hsq heq0
      exact edgeSrc_eq_edgeTgt_of_isEquivalenceEdge heq1
    · right
      have hB : edgeTgt (edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ≤
          edgeTgt (edgeOfArrowVertex (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
        rw [edgeTgt_edgeOfArrowVertex, edgeTgt_edgeOfArrowVertex]
        have hle := edgeSrc_le_edgeTgt (s ≫ arrowEndpoint C3 1)
        rwa [edgeSrc_eq_app, edgeTgt_eq_app] at hle
      rw [hs0] at hB
      exact le_antisymm (Fin.le_last _) hB

/-- `satClass` is **not** strongly saturated: on the triangle `0 → 1 → 2`, both `0 → 2` and
`1 → 2` lie in `satClass`, whereas `0 → 1` does not (violating two-out-of-three). -/
theorem satClass_not_stronglySaturated : ¬ IsStronglySaturated.{0, 0} satClass := by
  intro hSS
  let σ : (Δ[2] : SSet.{0}) ⟶ C3 :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₂
      (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  have hσ : SSet.yonedaEquiv σ = ComposableArrows.mk₂
      (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)) := Equiv.apply_symm_apply _ _
  have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σ = edge3 (by decide : (0 : Fin 3) ≤ 1) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, hσ]
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  have hd0 : stdSimplex.δ (0 : Fin 3) ≫ σ = edge3 (by decide : (1 : Fin 3) ≤ 2) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, hσ]
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σ = edge3 (by decide : (0 : Fin 3) ≤ 2) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, hσ]
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  have h02 : stdSimplex.δ (1 : Fin 3) ≫ σ ∈ satClass := by
    rw [hd1]; exact Or.inr (edgeTgt_edge3 _)
  have h12 : stdSimplex.δ (0 : Fin 3) ≫ σ ∈ satClass := by
    rw [hd0]; exact Or.inr (edgeTgt_edge3 _)
  have h01 : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ satClass := (hSS.twoOfThree σ).2.2 h12 h02
  rw [hd2] at h01
  rcases h01 with h | h
  · rw [edgeSrc_edge3, edgeTgt_edge3] at h; exact (by decide : (0 : Fin 3) ≠ 1) h
  · rw [edgeTgt_edge3] at h; exact (by decide : (1 : Fin 3) ≠ 2) h

/-- **HTT Lemma 5.5.5.11 on a saturated class that is NOT strongly saturated:**
in `C3 = nerve (Fin 3)` at vertex `0`, `undercategoryFullSubcategory satClass (nerveEquiv.symm 0)`
contains the non-equivalence `0 → 2`, omits `0 → 1`, is stable under all small colimits in
`C3_{0/}`, has all small colimits, and its inclusion preserves all small colimits. -/
theorem example_lemma_5_5_5_11_nonStronglySaturated :
    let v0 : C3 _⦋0⦌ := nerveEquiv.symm 0
    IsSaturated.{0, 0} satClass ∧
    ¬ IsStronglySaturated.{0, 0} satClass ∧
    edge3 (by decide : (0 : Fin 3) ≤ 2) ∈ satClass ∧
    edge3 (by decide : (0 : Fin 3) ≤ 1) ∉ satClass ∧
    IsStableUnderSmallColimits.{0} (undercategoryEdgeProp satClass v0) ∧
    PresheafAmbient.AdmitsSmallColimits.{0, 0} (undercategoryFullSubcategory satClass v0 : SSet.{0}) ∧
    PresheafAmbient.PreservesSmallColimits.{0} (undercategoryFullSubcategory satClass v0).ι := by
  intro v0
  have hC3 : PresheafAmbient.AdmitsSmallColimits.{0, 0} C3 :=
    admitsSmallColimits_nerve_finiteLattice
  refine ⟨isSaturated_satClass, satClass_not_stronglySaturated,
    Or.inr (edgeTgt_edge3 _), ?_,
    isSaturated_satClass.isStableUnderSmallColimits_undercategoryEdgeProp v0,
    isSaturated_satClass.admitsSmallColimits_undercategoryFullSubcategory hC3 v0,
    isSaturated_satClass.preservesSmallColimits_undercategoryFullSubcategory_ι hC3 v0⟩
  rintro (h | h)
  · rw [edgeSrc_edge3, edgeTgt_edge3] at h; exact (by decide : (0 : Fin 3) ≠ 1) h
  · rw [edgeTgt_edge3] at h; exact (by decide : (1 : Fin 3) ≠ 2) h

end PositiveWitness

/-! ### Part 2: Negative control — containing equivalences alone does NOT suffice -/

section NegativeControl

private abbrev Sq := Finset (Fin 2)
private abbrev Q := nerve Sq

/-- All arrows of `nerve (Finset (Fin 2))` except the diagonal `∅ → univ`. -/
private def nonSatClass : Set (I ⟶ Q) :=
  {f | ¬ (edgeSrc f = (∅ : Sq) ∧ edgeTgt f = (Finset.univ : Sq))}

/-- `nonSatClass` contains every equivalence edge (since equivalences in a poset have equal
source and target). -/
theorem nonSatClass_contains_equivalences {f : I ⟶ Q} (hf : IsEquivalenceEdge f) :
    f ∈ nonSatClass := by
  rintro ⟨h0, h1⟩
  have h := edgeSrc_eq_edgeTgt_of_isEquivalenceEdge hf
  rw [h0, h1] at h
  exact (by decide : (∅ : Sq) ≠ Finset.univ) h

/-- **Negative control:** although `nonSatClass` contains all equivalences, its undercategory
at `∅` is NOT stable under small colimits (the binary coproduct of `∅ → {0}` and `∅ → {1}`
has apex `∅ → univ ∉ nonSatClass`). Consequently `nonSatClass` is not saturated. -/
theorem nonSatClass_not_stableUnderSmallColimits :
    let v00 : Q _⦋0⦌ := nerveEquiv.symm (∅ : Sq)
    ¬ IsStableUnderSmallColimits.{0} (undercategoryEdgeProp nonSatClass v00) ∧
      ¬ IsSaturated.{0, 0} nonSatClass := by
  intro v00
  suffices h : ¬ IsStableUnderSmallColimits.{0} (undercategoryEdgeProp nonSatClass v00) by
    exact ⟨h, fun hS ↦ h (hS.isStableUnderSmallColimits_undercategoryEdgeProp v00)⟩
  intro hStab
  let K : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool
  let valK : Bool → Sq := fun b ↦ cond b ({(0 : Fin 2)} : Sq) ({(1 : Fin 2)} : Sq)
  let g0 : (Δ[0] : SSet.{0}) ⟶ Q :=
    (nervePosetHomEquiv (Δ[0] : SSet.{0}) Sq).symm ⟨fun _ ↦ (∅ : Sq), fun _ ↦ le_rfl⟩
  let g1 : K ⟶ Q :=
    (nervePosetHomEquiv K Sq).symm ⟨valK, fun _ ↦ le_rfl⟩
  let f₀ : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ Q :=
    (nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) K Sq).symm
      ⟨(g0, g1), fun x _ ↦ by
        have h0 : posetNerveEval g0 x = (∅ : Sq) :=
          congrFun (congrArg Subtype.val (Equiv.apply_symm_apply
            (nervePosetHomEquiv (Δ[0] : SSet.{0}) Sq) _)) x
        rw [h0]
        exact Finset.empty_subset _⟩
  have hf₀_left : simplicialJoinInl (Δ[0] : SSet.{0}) K ≫ f₀ = SSet.const v00 := by
    have hL : simplicialJoinInl (Δ[0] : SSet.{0}) K ≫ f₀ = g0 :=
      congrArg (fun t ↦ t.val.1) (Equiv.apply_symm_apply
        (nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) K Sq) _)
    rw [hL]
    apply (nervePosetHomEquiv (Δ[0] : SSet.{0}) Sq).injective
    apply Subtype.ext
    funext x
    change (∅ : Sq) = nerveEquiv (nerveEquiv.symm (∅ : Sq))
    rw [Equiv.apply_symm_apply]
  have hf₀_right : simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ f₀ = g1 :=
    congrArg (fun t ↦ t.val.2) (Equiv.apply_symm_apply
      (nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) K Sq) _)
  let pAmb : K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) v00) :=
    (simplicialUndercategoryHomEquiv (SSet.const v00) K).symm ⟨f₀, hf₀_left⟩
  have hpRange : Subcomplex.range pAmb ≤ undercategoryFullSubcategory nonSatClass v00 := by
    apply range_le_fullSubcategory_of_vertices
    intro b
    change undercategoryEdge (SSet.HomotopyCategory.objEquiv
      (SSet.HomotopyCategory.mk (pAmb.app (op ⦋0⦌) b))) ∈ nonSatClass
    rw [show SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk _) = _ from
      Equiv.apply_symm_apply _ _]
    rintro ⟨_, htgt⟩
    have hval : edgeTgt (undercategoryEdge (pAmb.app (op ⦋0⦌) b)) = valK b := by
      rw [edgeTgt_eq_app]
      unfold undercategoryEdge
      rw [simplicialUndercategoryVertexEquiv_apply_val]
      have hname : SSet.yonedaEquiv.symm (pAmb.app (op ⦋0⦌) b) =
          (SSet.yonedaEquiv.symm b : (Δ[0] : SSet.{0}) ⟶ K) ≫ pAmb := by
        rw [SSet.yonedaEquiv_symm_comp]
      rw [hname, simplicialUndercategoryHomEquiv_naturality]
      have hval' : (simplicialUndercategoryHomEquiv (SSet.const v00) K pAmb).val = f₀ :=
        congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hval']
      have h0 : stdSimplex.δ (0 : Fin 2) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{0} 0 0).inv =
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i
        rfl
      have happ : (((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.yonedaEquiv.symm b) ≫ f₀).app
          (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1) =
          g1.app (op ⦋0⦌) b := by
        have hcomp : (((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.yonedaEquiv.symm b) ≫ f₀).app
            (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1) =
            SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
              (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
                (𝟙 (Δ[0] : SSet.{0}) ×ₘ SSet.yonedaEquiv.symm b) ≫ f₀) := by
          rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
        rw [hcomp, ← Category.assoc, h0, ← Category.assoc,
          LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc]
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm b ≫
          simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ f₀) = _
        rw [hf₀_right, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (congrArg nerveEquiv happ).trans
        (congrFun (congrArg Subtype.val (Equiv.apply_symm_apply
          (nervePosetHomEquiv K Sq) _)) b)
    rw [hval] at htgt
    cases b
    · exact (by decide : ({(1 : Fin 2)} : Sq) ≠ Finset.univ) htgt
    · exact (by decide : ({(0 : Fin 2)} : Sq) ≠ Finset.univ) htgt
  let p : K ⟶ (undercategoryFullSubcategory nonSatClass v00 : SSet.{0}) :=
    Subcomplex.lift pAmb hpRange
  have hQ : PresheafAmbient.AdmitsSmallColimits.{0, 0} Q :=
    admitsSmallColimits_nerve_finiteLattice
  obtain ⟨c, hcp, hc⟩ := admitsSmallColimits_simplicialUndercategory hQ v00 pAmb
  have hcp' : simplicialRightConeDiagram.app K ≫ c =
      p ≫ (undercategoryFullSubcategory nonSatClass v00).ι := by
    rw [hcp, Subcomplex.lift_ι]
  obtain ⟨c', _, hc'ι⟩ := hStab p c hcp' hc
  have hApexIn : undercategoryEdge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ nonSatClass := by
    have hmem : c.app (op ⦋0⦌) (simplicialRightConeVertex K) ∈
        (undercategoryFullSubcategory nonSatClass v00).obj (op ⦋0⦌) := by
      rw [← hc'ι]
      exact (c'.app (op ⦋0⦌) (simplicialRightConeVertex K)).property
    exact (mem_undercategoryFullSubcategory_vertex _).1 hmem
  have hLUB := (isColimitDiagram_nerve_iff _).1
    ((isColimitDiagram_iff_isColimitDiagram_joinTranspose c).1 hc)
  have hBaseEq : LeanFormalizations.Quasicategories.simplicialJoinInl
        (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{0}) K) Δ[0] ≫
      ((simplicialJoinAssociator (Δ[0] : SSet.{0}) K Δ[0]).hom ≫
        (simplicialUndercategoryHomEquiv (SSet.const v00) (simplicialJoin K Δ[0]) c).val) = f₀ := by
    rw [← Category.assoc, simplicialJoinInl_comp_associator]
    have hnat := simplicialUndercategoryHomEquiv_naturality (SSet.const v00)
      (simplicialRightConeDiagram.app K) c
    change simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{0}) ×ₘ simplicialRightConeDiagram.app K) ≫
      (simplicialUndercategoryHomEquiv (SSet.const v00) (simplicialRightConeFunctor.obj K) c).val = f₀
    rw [← hnat, hcp]
    exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hTgtUniv : edgeTgt (undercategoryEdge (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) =
      (Finset.univ : Sq) := by
    have hApexEq : edgeTgt (undercategoryEdge (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) =
        rightConeApex ((simplicialJoinAssociator (Δ[0] : SSet.{0}) K Δ[0]).hom ≫
          (simplicialUndercategoryHomEquiv (SSet.const v00) (simplicialJoin K Δ[0]) c).val) := by
      rw [edgeTgt_eq_app]
      unfold undercategoryEdge rightConeApex
      rw [simplicialUndercategoryVertexEquiv_apply_val]
      have hname : SSet.yonedaEquiv.symm (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) =
          simplicialRightConePoint.app K ≫ c := by
        unfold simplicialRightConeVertex
        rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
      rw [hname, simplicialUndercategoryHomEquiv_naturality]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{0} 0 0).inv =
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i
        rfl
      have hL : (((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{0}) ×ₘ simplicialRightConePoint.app K) ≫
          (simplicialUndercategoryHomEquiv (SSet.const v00) (simplicialJoin K Δ[0]) c).val).app
          (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1) =
          SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{0}) ×ₘ simplicialRightConePoint.app K) ≫
            (simplicialUndercategoryHomEquiv (SSet.const v00) (simplicialJoin K Δ[0]) c).val) := by
        rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
      have hR : (((simplicialJoinAssociator (Δ[0] : SSet.{0}) K Δ[0]).hom ≫
          (simplicialUndercategoryHomEquiv (SSet.const v00) (simplicialJoin K Δ[0]) c).val).app
          (op ⦋0⦌)) ((LeanFormalizations.Quasicategories.simplicialJoinInr
          (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{0}) K) Δ[0]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) =
          SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInr
            (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{0}) K) Δ[0] ≫
            (simplicialJoinAssociator (Δ[0] : SSet.{0}) K Δ[0]).hom ≫
            (simplicialUndercategoryHomEquiv (SSet.const v00) (simplicialJoin K Δ[0]) c).val) := by
        have hv0 : (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{0}) _⦋0⦌) =
            SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0})) := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
        rw [hv0, ← SSet.yonedaEquiv_comp, Category.id_comp, ← SSet.yonedaEquiv_comp]
      have hMid : stdSimplex.δ (0 : Fin 2) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{0}) ×ₘ simplicialRightConePoint.app K) ≫
          (simplicialUndercategoryHomEquiv (SSet.const v00) (simplicialJoin K Δ[0]) c).val =
          LeanFormalizations.Quasicategories.simplicialJoinInr
            (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{0}) K) Δ[0] ≫
          (simplicialJoinAssociator (Δ[0] : SSet.{0}) K Δ[0]).hom ≫
          (simplicialUndercategoryHomEquiv (SSet.const v00) (simplicialJoin K Δ[0]) c).val := by
        rw [← Category.assoc, h0, ← Category.assoc,
          LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
          ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)]
        congr 1
        change LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{0}) ≫
            LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{0})
              (LeanFormalizations.Quasicategories.simplicialJoin K Δ[0]) =
          LeanFormalizations.Quasicategories.simplicialJoinInr
              (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{0}) K) Δ[0] ≫
            (simplicialJoinAssociator (Δ[0] : SSet.{0}) K Δ[0]).hom
        rw [← simplicialJoinMapInr_comp_associator, ← Category.assoc,
          LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
      exact congrArg nerveEquiv (hL.trans ((congrArg SSet.yonedaEquiv hMid).trans hR.symm))
    rw [hApexEq]
    change IsLUB (Set.range (posetNerveEval
      (LeanFormalizations.Quasicategories.simplicialJoinInl
        (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{0}) K) Δ[0] ≫
        (simplicialJoinAssociator (Δ[0] : SSet.{0}) K Δ[0]).hom ≫
          (simplicialUndercategoryHomEquiv (SSet.const v00) (simplicialJoin K Δ[0]) c).val))) _ at hLUB
    rw [hBaseEq] at hLUB
    have hEval_b (b : Bool) : posetNerveEval f₀ ((simplicialJoinInr (Δ[0] : SSet.{0}) K).app
        (op ⦋0⦌) b) = valK b := by
      change nerveEquiv ((simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ f₀).app (op ⦋0⦌) b) = _
      rw [hf₀_right]
      exact congrFun (congrArg Subtype.val (Equiv.apply_symm_apply
        (nervePosetHomEquiv K Sq) _)) b
    have h0 := hEval_b true ▸ hLUB.1 ⟨(simplicialJoinInr (Δ[0] : SSet.{0}) K).app (op ⦋0⦌) true, rfl⟩
    have h1 := hEval_b false ▸ hLUB.1 ⟨(simplicialJoinInr (Δ[0] : SSet.{0}) K).app (op ⦋0⦌) false, rfl⟩
    apply Finset.eq_univ_iff_forall.2
    intro i
    fin_cases i
    · exact h0 (Finset.mem_singleton_self 0)
    · exact h1 (Finset.mem_singleton_self 1)
  have hSrc00 : edgeSrc (undercategoryEdge (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) =
      (∅ : Sq) := by
    rw [edgeSrc_eq_app]
    have hcomp : (undercategoryEdge (c.app (op ⦋0⦌) (simplicialRightConeVertex K))).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
          undercategoryEdge (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
      rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
    rw [hcomp, undercategoryEdge_source, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  exact hApexIn ⟨hSrc00, hTgtUniv⟩

end NegativeControl

end

end HigherToposTheory.Examples.SaturatedUndercategories
