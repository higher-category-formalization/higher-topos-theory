module

public import HigherToposTheory.Chapter7.LocallyFiniteSimplicialComplexes
public import Mathlib.Topology.CWComplex.Classical.Basic

import HigherToposTheory.Chapter1.CWSpacesModelEquivalence
import Mathlib.Data.Finset.Preimage
import Mathlib.Topology.LocallyFinite

/-!
# The CW structure on a locally finite simplicial complex

Each closed face uses the standard simplex chart, and the open cells are the points with
exactly that support. Local finiteness of the closed faces gives the CW weak topology on
the existing realization with its product topology.
-/

public section

open Convexity Metric Set Topology
open scoped Classical

namespace HigherToposTheory.LocallyFiniteSimplicialComplexes

noncomputable section

universe u v

variable {A : Type u} (K : SimplicialComplex A)

private abbrev Face (n : ℕ) := {s : Finset A // s ∈ K.simplices ∧ s.card = n + 1}

private def reindexSimplex {V : Type v} {W : Type u} (e : V ≃ W) :
    StdSimplex ℝ V ≃ₜ StdSimplex ℝ W where
  toFun := StdSimplex.map e
  invFun := StdSimplex.map e.symm
  left_inv v := by rw [← StdSimplex.map_comp]; simp
  right_inv v := by rw [← StdSimplex.map_comp]; simp
  continuous_toFun := StdSimplex.continuous_map ℝ e
  continuous_invFun := StdSimplex.continuous_map ℝ e.symm

private def faceIndex {n : ℕ} (s : Face K n) : s.1 ≃ Fin (n + 1) :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe s.1).trans s.2.2)

private def closedFaceChart {n : ℕ} (s : Face K n) :
    closedBall (0 : Fin n → ℝ) 1 ≃ₜ Realization.closedSimplex K s.1 :=
  (CWSpacesModelEquivalence.maxClosedBallToStdSimplex.{u} n).trans
    ((reindexSimplex (faceIndex K s).symm).trans (Realization.closedSimplexHomeomorph K s.2.1))

private theorem closedFaceChart_support_eq_iff {n : ℕ} (s : Face K n)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    (closedFaceChart K s x).1.supportSimplex = s.1 ↔ x.1 ∈ ball (0 : Fin n → ℝ) 1 := by
  simp only [closedFaceChart, Homeomorph.trans_apply]
  rw [Realization.supportSimplex_closedSimplexHomeomorph_eq_iff,
    ← CWSpacesModelEquivalence.maxClosedBallToStdSimplex_positive_iff.{u}]
  let v := CWSpacesModelEquivalence.maxClosedBallToStdSimplex.{u} n x
  let e := faceIndex K s
  have hw (a : s.1) : (v.map e.symm).weights a = v.weights (e a) := by
    simpa only [StdSimplex.weights_map, e.symm_apply_apply] using
      Finsupp.mapDomain_apply_of_injective e.symm.injective v.weights (e a)
  change (∀ a, 0 < (v.map e.symm).weights a) ↔ ∀ j, 0 < v.weights j
  simp only [hw]
  exact ⟨fun h j ↦ by simpa only [e.apply_symm_apply] using h (e.symm j),
    fun h a ↦ h (e a)⟩

private def facePoint {n : ℕ} (s : Face K n) (x : Fin n → ℝ) : Realization K :=
  if h : x ∈ closedBall (0 : Fin n → ℝ) 1 then closedFaceChart K s ⟨x, h⟩
  else closedFaceChart K s ⟨0, mem_closedBall_self zero_le_one⟩

private theorem facePoint_apply_of_mem {n : ℕ} (s : Face K n)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    facePoint K s x.1 = (closedFaceChart K s x).1 := dite_eq_left x.2

private abbrev openFace {n : ℕ} (s : Face K n) :=
  {w : Realization K | w.supportSimplex = s.1}

private def openFaceToClosedFace {n : ℕ} (s : Face K n) (w : openFace K s) :
    Realization.closedSimplex K s.1 :=
  ⟨w.1, Realization.mem_closedSimplex_iff_supportSimplex_subset.2 (by
    rw [w.2])⟩

private def faceMap {n : ℕ} (s : Face K n) : PartialEquiv (Fin n → ℝ) (Realization K) := by
  let e := closedFaceChart K s
  let g := openFaceToClosedFace K s
  refine
    { toFun := facePoint K s
      invFun := fun w ↦ if hw : w ∈ openFace K s then (e.symm (g ⟨w, hw⟩)).1 else 0
      source := ball 0 1
      target := openFace K s
      map_source' := fun x hx ↦ ?_
      map_target' := fun w hw ↦ ?_
      left_inv' := fun x hx ↦ ?_
      right_inv' := fun w hw ↦ ?_ }
  · rw [facePoint_apply_of_mem K s ⟨x, ball_subset_closedBall hx⟩]
    exact (closedFaceChart_support_eq_iff K s _).2 hx
  · rw [dite_eq_left hw]
    apply (closedFaceChart_support_eq_iff K s _).1
    rw [e.apply_symm_apply]
    exact hw
  · let z : closedBall (0 : Fin n → ℝ) 1 := ⟨x, ball_subset_closedBall hx⟩
    have hz : (e z).1 ∈ openFace K s := (closedFaceChart_support_eq_iff K s z).2 hx
    rw [facePoint_apply_of_mem K s z, dite_eq_left hz]
    have : g ⟨(e z).1, hz⟩ = e z := Subtype.ext rfl
    rw [this, e.symm_apply_apply]
  · rw [dite_eq_left hw, facePoint_apply_of_mem K s (e.symm (g ⟨w, hw⟩)), e.apply_symm_apply]
    rfl

private theorem faceMap_image_closedBall {n : ℕ} (s : Face K n) :
    faceMap K s '' closedBall 0 1 = Realization.closedSimplex K s.1 := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    change facePoint K s x ∈ _
    rw [facePoint_apply_of_mem K s ⟨x, hx⟩]
    exact (closedFaceChart K s ⟨x, hx⟩).2
  · intro hw
    let z := (closedFaceChart K s).symm ⟨w, hw⟩
    refine ⟨z.1, z.2, ?_⟩
    change facePoint K s z.1 = w
    rw [facePoint_apply_of_mem K s z, (closedFaceChart K s).apply_symm_apply]

private theorem faceMap_image_ball {n : ℕ} (s : Face K n) :
    faceMap K s '' ball 0 1 = openFace K s := (faceMap K s).image_source_eq_target

private theorem locallyFinite_closedSimplex (hK : K.IsLocallyFinite) :
    LocallyFinite (fun s : K.simplices ↦ Realization.closedSimplex K s.1) := by
  intro w
  obtain ⟨a, ha⟩ := w.supportSimplex_nonempty
  refine ⟨{z | 0 < z.1 a}, (isOpen_lt continuous_const (Realization.continuous_apply a)).mem_nhds
    ((w.supportSimplex_pos_iff a).1 ha), ?_⟩
  apply ((hK a).preimage Subtype.val_injective.injOn).subset
  rintro s ⟨z, hz, hpos⟩
  exact ⟨s.2, (Realization.mem_closedSimplex_iff_supportSimplex_subset.1 hz)
    ((z.supportSimplex_pos_iff a).2 hpos)⟩

private def faceOfSimplex (s : K.simplices) : Face K (s.1.card - 1) :=
  ⟨s.1, s.2, by have := Finset.card_pos.2 (K.nonempty_of_mem s.2); omega⟩

set_option warn.classDefReducibility false in
/-- The product-topology realization of a locally finite simplicial complex has a classical
CW structure, with one cell per nonempty face. -/
def realizationCWComplex (hK : K.IsLocallyFinite) : CWComplex (univ : Set (Realization K)) where
  cell := Face K
  map _ := faceMap K
  source_eq _ _ := rfl
  continuousOn n s := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h (x : closedBall (0 : Fin n → ℝ) 1) :
        (faceMap K s) x.1 = (closedFaceChart K s x).1 := facePoint_apply_of_mem K s x
    exact (continuous_subtype_val.comp (closedFaceChart K s).continuous).congr fun x ↦ (h x).symm
  continuousOn_symm n s := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h (w : openFace K s) :
        (faceMap K s).symm w.1 = ((closedFaceChart K s).symm (openFaceToClosedFace K s w)).1 :=
      dite_eq_left w.2
    have hg : Continuous (openFaceToClosedFace K s) := continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp ((closedFaceChart K s).symm.continuous.comp hg)).congr
      fun w ↦ (h w).symm
  pairwiseDisjoint' := by
    rintro ⟨n, s⟩ - ⟨m, t⟩ - hne
    simp only [Function.onFun, faceMap_image_ball, disjoint_left]
    intro w hs ht
    have hst : s.1 = t.1 := hs.symm.trans ht
    have hnm : n = m := by
      have hsCard := s.2.2
      have htCard := t.2.2
      rw [hst, htCard] at hsCard
      omega
    subst m
    exact hne (congrArg (Sigma.mk n) (Subtype.ext hst))
  mapsTo' n s := by
    refine ⟨fun m ↦ s.1.powerset.preimage (fun t : Face K m ↦ t.1)
      Subtype.val_injective.injOn, ?_⟩
    intro x hx
    let z : closedBall (0 : Fin n → ℝ) 1 := ⟨x, sphere_subset_closedBall hx⟩
    let w := (closedFaceChart K s z).1
    have hw : (faceMap K s) x = w := facePoint_apply_of_mem K s z
    rw [hw]
    have hsub : w.supportSimplex ⊆ s.1 :=
      Realization.mem_closedSimplex_iff_supportSimplex_subset.1 (closedFaceChart K s z).2
    have hne : w.supportSimplex ≠ s.1 := by
      intro he
      have hb := (closedFaceChart_support_eq_iff K s z).1 he
      exact (ne_of_lt (mem_ball.1 hb)) (mem_sphere.1 hx)
    have hlt : w.supportSimplex.card < s.1.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
    let t := faceOfSimplex K ⟨w.supportSimplex, w.supportSimplex_mem⟩
    have hm : w.supportSimplex.card - 1 < n := by
      have hs := s.2.2
      have ht := Finset.card_pos.2 w.supportSimplex_nonempty
      omega
    refine mem_iUnion.2 ⟨w.supportSimplex.card - 1, mem_iUnion.2 ⟨hm, ?_⟩⟩
    refine mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨?_, ?_⟩⟩
    · change t ∈ s.1.powerset.preimage Subtype.val Subtype.val_injective.injOn
      exact Finset.mem_preimage.2 (Finset.mem_powerset.2 hsub)
    · rw [faceMap_image_closedBall]
      exact Realization.mem_closedSimplex_iff_supportSimplex_subset.2 Finset.Subset.rfl
  closed' B _ hB := by
    have hcover : B = ⋃ s : K.simplices, B ∩ Realization.closedSimplex K s.1 := by
      ext w
      simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun h ↦ ⟨⟨w.supportSimplex, w.supportSimplex_mem⟩, h,
        Realization.mem_closedSimplex_iff_supportSimplex_subset.2 Finset.Subset.rfl⟩,
        fun ⟨_, h, _⟩ ↦ h⟩
    rw [hcover]
    apply ((locallyFinite_closedSimplex K hK).subset (fun _ ↦ inter_subset_right)).isClosed_iUnion
    intro s
    simpa only [faceMap_image_closedBall, faceOfSimplex] using hB _ (faceOfSimplex K s)
  union' := by
    ext w
    simp only [mem_univ, iff_true, mem_iUnion]
    refine ⟨_, faceOfSimplex K ⟨w.supportSimplex, w.supportSimplex_mem⟩, ?_⟩
    rw [faceMap_image_closedBall]
    exact Realization.mem_closedSimplex_iff_supportSimplex_subset.2 Finset.Subset.rfl

end

end HigherToposTheory.LocallyFiniteSimplicialComplexes
