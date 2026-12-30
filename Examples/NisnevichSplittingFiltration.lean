module

import HigherToposTheory.Chapter7.NisnevichSplittingFiltration
import Mathlib.Topology.Order

/-!
# A genuinely two-step topological splitting filtration

Take the continuous map from discrete `Bool` to the Sierpiński space
`Prop` given by `b ↦ (b = true)`. The Sierpiński topology has opens
`∅`, `{True}` and `univ`. The map has no global continuous section,
but every irreducible component of every closed locus admits a section
on a nonempty relatively open piece.

The Krull dimension is exactly one: the closed irreducible singleton
`{False}` lies strictly inside the irreducible whole space. Applying the
general filtration construction yields two strata with continuous sections,
necessarily with middle closed locus `{False}`.

This witness concerns the underlying topological splitting-filtration prerequisite.
-/

open Set TopologicalSpace Topology Order Filter
open HigherToposTheory.NisnevichSplittingFiltration

namespace HigherToposTheory.Examples.NisnevichSplittingFiltration

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

/-- The continuous map identifying the two discrete points with the two
Sierpiński points. -/
def cover : C(Bool, Prop) := ⟨fun b ↦ b = true, continuous_of_discreteTopology⟩

private lemma prop_eq_false_or_true (x : Prop) : x = False ∨ x = True := by
  by_cases hx : x
  · exact Or.inr (eq_true hx)
  · exact Or.inl (eq_false hx)

private lemma open_eq_univ_of_false_mem {U : Set Prop} (hU : IsOpen U)
    (hF : False ∈ U) : U = univ := by
  have h := hU.mem_nhds hF
  rwa [nhds_false, Filter.mem_top] at h

private lemma closed_eq_univ_of_true_mem {Z : Set Prop} (hZ : IsClosed Z)
    (hT : True ∈ Z) : Z = univ := by
  have hF : False ∈ Z := by
    by_contra h
    have hc := open_eq_univ_of_false_mem hZ.isOpen_compl h
    have hnot : True ∈ Zᶜ := hc ▸ mem_univ _
    exact hnot hT
  exact eq_univ_iff_forall.mpr fun x ↦ by
    rcases prop_eq_false_or_true x with hx | hx
    · rwa [hx]
    · rwa [hx]

/-- A global section would make the closed Sierpiński point open. -/
theorem cover_noSection : ¬ HasSectionOn cover (univ : Set Prop) := by
  rintro ⟨s, hsec⟩
  let zF : (univ : Set Prop) := ⟨False, mem_univ _⟩
  let zT : (univ : Set Prop) := ⟨True, mem_univ _⟩
  have sF : s zF = false := by
    have h := hsec zF
    cases hs : s zF with
    | false => rfl
    | true => simp [cover, zF, hs] at h
  have sT : s zT = true := by
    have h := hsec zT
    cases hs : s zT with
    | true => rfl
    | false => simp [cover, zT, hs] at h
  let s' : C(Prop, Bool) := s.comp ⟨fun x ↦ ⟨x, mem_univ _⟩, continuous_id.subtype_mk _⟩
  let U : Set Prop := s' ⁻¹' {false}
  have hU : IsOpen U := (isOpen_discrete ({false} : Set Bool)).preimage s'.continuous
  have hF : False ∈ U := sF
  have hT : True ∈ U := open_eq_univ_of_false_mem hU hF ▸ mem_univ _
  exact (by decide : true ≠ false) (sT.symm.trans hT)

/-- Every nonempty subset of the two-point space is a singleton or the
whole space, so every irreducible closed set is minimal or maximal. -/
theorem sierpinski_dim_le_one : topologicalKrullDim Prop ≤ 1 := by
  change krullDim (IrreducibleCloseds Prop) ≤ 1
  apply krullDim_le_one_iff.mpr
  intro K
  by_cases hF : False ∈ (K : Set Prop)
  · by_cases hT : True ∈ (K : Set Prop)
    · right
      intro L _ x _
      rcases prop_eq_false_or_true x with hx | hx
      · rwa [hx]
      · rwa [hx]
    · left
      intro L hL
      obtain ⟨x, hx⟩ := L.isIrreducible'.nonempty
      have hFL : False ∈ (L : Set Prop) := by
        rcases prop_eq_false_or_true x with hxF | hxT
        · rwa [← hxF]
        · exact False.elim (hT (hxT ▸ hL hx))
      intro y hy
      rcases prop_eq_false_or_true y with hyF | hyT
      · rwa [hyF]
      · exact False.elim (hT (hyT ▸ hy))
  · left
    intro L hL
    obtain ⟨x, hx⟩ := L.isIrreducible'.nonempty
    have hTL : True ∈ (L : Set Prop) := by
      rcases prop_eq_false_or_true x with hxF | hxT
      · exact False.elim (hF (hxF ▸ hL hx))
      · rwa [← hxT]
    intro y hy
    rcases prop_eq_false_or_true y with hyF | hyT
    · exact False.elim (hF (hyF ▸ hy))
    · rwa [hyT]

/-- The chain is genuinely one-dimensional. The closed irreducible singleton
`{False}` lies strictly in the irreducible closure of `{True}`. -/
theorem sierpinski_dim_eq_one : topologicalKrullDim Prop = 1 := by
  refine le_antisymm sierpinski_dim_le_one ?_
  have hcF : IsClosed ({False} : Set Prop) := by
    have he : ({False} : Set Prop)ᶜ = {True} := by
      ext x
      rcases prop_eq_false_or_true x with hx | hx <;> simp [hx]
    exact isOpen_compl_iff.mp (he ▸ isOpen_singleton_true)
  let a : IrreducibleCloseds Prop := ⟨{False}, isIrreducible_singleton, hcF⟩
  let b : IrreducibleCloseds Prop := ⟨closure {True}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hb : (b : Set Prop) = univ :=
    closed_eq_univ_of_true_mem isClosed_closure (subset_closure (mem_singleton _))
  have hab : a < b := by
    refine lt_of_le_not_ge ?_ ?_
    · intro x _
      change x ∈ (b : Set Prop)
      rw [hb]
      exact mem_univ _
    · intro h
      have ht := h (show True ∈ (b : Set Prop) from hb ▸ mem_univ _)
      exact true_ne_false (mem_singleton_iff.mp ht)
  let q : LTSeries (IrreducibleCloseds Prop) := RelSeries.singleton _ a
  let p := q.snoc b (show q.last < b from hab)
  have hp : ((p.length : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim Prop :=
    le_iSup (fun q : LTSeries (IrreducibleCloseds Prop) ↦ (q.length : WithBot ℕ∞)) p
  simpa [p, q, RelSeries.singleton] using hp

private theorem exists_two_step_filtration :
    ∃ Z : ℕ → Set Prop, Z 0 = univ ∧ (∀ i, IsClosed (Z i)) ∧ Antitone Z ∧
      Z 2 = ∅ ∧ (∀ i, HasSectionOn cover (Z i \ Z (i + 1))) ∧
      (∀ i, ChainLengthBound (Z i) i 1) ∧ (∀ i, HitsComponents (Z i) (Z (i + 1))) := by
  classical
  have : Finite Prop :=
    Finite.of_injective (fun p : Prop ↦ decide p) (by
      intro p q h
      exact propext (by simpa using congrArg (fun b : Bool ↦ b = true) h))
  apply finite_component_splitting_filtration cover (d := 1) sierpinski_dim_le_one
    (fun Z _ ↦ Set.toFinite _)
  intro Z _ _ C
  by_cases h : ∃ z ∈ C.val, (z : Prop) = True
  · let U : Set Z := Subtype.val ⁻¹' {True}
    refine ⟨U, isOpen_singleton_true.preimage continuous_subtype_val, ?_,
      ⟨fun _ ↦ true, continuous_const⟩, ?_⟩
    · obtain ⟨z, hz, hT⟩ := h
      exact ⟨z, hz, hT⟩
    · intro x
      simpa [cover] using x.property.2.symm
  · refine ⟨univ, isOpen_univ, ?_, ⟨fun _ ↦ false, continuous_const⟩, ?_⟩
    · obtain ⟨z, hz⟩ := C.property.1.nonempty
      exact ⟨z, hz, mem_univ _⟩
    · intro x
      rcases prop_eq_false_or_true x.val.val with hx | hx
      · simp [cover, hx]
      · exact False.elim (h ⟨x.val, x.property.1, hx⟩)

/-- Applying the bounded-filtration theorem to this continuous map yields
the two distinct strata `{True}` and `{False}`, with the middle closed locus
forced to be exactly `{False}`. The whole space admits no section. -/
theorem sierpinski_filtration :
    ∃ Z : ℕ → Set Prop,
      Z 0 = univ ∧ Z 1 = {False} ∧ Z 2 = ∅ ∧
      (∀ i, IsClosed (Z i)) ∧ Antitone Z ∧
      (∀ i, HasSectionOn cover (Z i \ Z (i + 1))) ∧
      (∀ i, ChainLengthBound (Z i) i 1) ∧
      (∀ i, HitsComponents (Z i) (Z (i + 1))) := by
  obtain ⟨Z, h0, hc, hmono, h2, hsec, hbound, hhits⟩ := exists_two_step_filtration
  have hne : (Z 1).Nonempty := by
    by_contra h
    have he : Z 1 = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    exact cover_noSection (by simpa only [h0, he, Set.sdiff_empty] using hsec 0)
  have hproper : Z 1 ≠ univ := by
    intro he
    exact cover_noSection (by simpa only [he, h2, Set.sdiff_empty] using hsec 1)
  have hT : True ∉ Z 1 := fun ht ↦ hproper (closed_eq_univ_of_true_mem (hc 1) ht)
  obtain ⟨z, hz⟩ := hne
  have hF : False ∈ Z 1 := by
    rcases prop_eq_false_or_true z with hzF | hzT
    · rwa [← hzF]
    · exact False.elim (hT (hzT ▸ hz))
  have h1 : Z 1 = {False} := by
    ext x
    rcases prop_eq_false_or_true x with hx | hx
    · simp [hx, hF]
    · simp [hx, hT]
  exact ⟨Z, h0, h1, h2, hc, hmono, hsec, hbound, hhits⟩

/-- A proper closed singleton in discrete Bool does not meet the removal
condition on every component. -/
example : IsClosed ({false} : Set Bool) ∧ ({false} : Set Bool) ⊂ univ ∧
    ¬ HitsComponents univ ({false} : Set Bool) :=
  not_hits_proper_singleton (x := false) (y := true) (by decide)

end HigherToposTheory.Examples.NisnevichSplittingFiltration
