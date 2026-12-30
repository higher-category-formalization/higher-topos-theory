module

public import HigherToposTheory.Chapter7.HeytingVanishing
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace
public import Mathlib.SetTheory.Ordinal.Topology

import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import HigherToposTheory.Chapter7.DirectImageSheaves
import HigherToposTheory.Chapter7.HeytingSheafHomotopyDimension

/-!
# Refutation of Non-Spectral Direct-Image Strong Connectivity Preservation (HTT Corollary 7.2.4.15)

Formalizes the counterexample to the non-spectral printed statement of
[HTT Corollary 7.2.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=765)
(April 9, 2017, printed p. 747; Hub erratum `#3856`):

- **`§1` Topological and Heyting-dimension geometry (`B × SierpinskiTwo → SierpinskiTwo`)**:
  Let `B = [0, ω₁]` (`OmegaOneInterval.{u}`, homeomorphic in every universe `u` to
  `Set.Iic (Ordinal.omega.{u} 1)` with its order topology), `V = [0, ω₁)` its open subset of
  countable ordinals, and `Y = SierpinskiTwo.{u}` (`closedPt` and `openPt`). For `X = B × Y` and
  the continuous map `badMap : X → Y` with `badMap⁻¹({openPt}) = V × {openPt}`:
  - `isHeytingSpace_source` and `isHeytingSpace_target`: both `X` and `Y` are Heyting spaces.
  - `hasHeytingDimLE_source_one` and `hasHeytingDimLE_target_one`: both `X` and `Y` have finite
    Heyting dimension `≤ 1`.
  - `continuous_badMap` and `not_isSpectralMap_badMap`: `badMap` is continuous, whereas the
    preimage `W = V × {openPt}` of the compact open `{openPt}` is not compact.
  - `cocompactClosed_image_dim_badMap`: `badMap` satisfies the cocompact-closed dimension condition
    for every `r : ℕ` and every cocompact closed `K ⊆ X` (when `r = 0`, any cocompact closed `K`
    of Heyting dimension `≤ 0` is Hausdorff, hence avoids `B × {openPt}` by specialization, so
    `badMap '' K ⊆ {closedPt}`).
- **`§2` Tail-supported abelian coefficient sheaf and locally trivial torsor with `T(W) = ∅`**:
  Let `G = OmegaOneIndex.{u} →₀ ℤ` with augmentation `aug v = ∑ α, v α`. On `X`,
  `tailSubgroup (b, s)` consists of `v : G` with `aug v = 0` and support bounded below by `b`.
  Over `W = badMap⁻¹({openPt})`, `TailSection W 1` consists of locally constant (i.e. continuous
  into discrete `G`) tail-supported functions `W → G` of augmentation `1`; it is locally inhabited
  on each open slice `[0, α] × {openPt}` by `Finsupp.single α 1`, yet has no global section over
  `W` (`isEmpty_global_tailSection_one`, via countable compactness of `[0, ω₁)`).
- **`§3` Genuine open-cover classifying groupoid stack and failure of strong `0`-connectivity**:
  For any fiberwise subgroup family `H : X → AddSubgroup G` on a topological space `X`,
  `classifyingStack H : (Opens X)ᵒᵖ ⥤ SSet.{u}` assigns to each open `O` the nerve of the
  `1`-groupoid of locally trivial `A_H|_O`-torsors and equivariant isomorphisms:
  - `isSimplicialPresheafSheaf_classifyingStack` and `isSheaf_classifyingStack`: `classifyingStack H`
    satisfies genuine open-cover descent on `Opens X` (both `IsSimplicialPresheafSheaf` and
    `IsSheaf` in `Shv(X)`), hence `IsHeytingKanSheaf (classifyingStack H)`; moreover, direct image
    along any continuous map preserves `IsSheaf`, `IsSimplicialPresheafSheaf`, and
    `IsHeytingKanSheaf`.
  - `isStronglyConnective_classifyingStack_zero`: whenever `X` is a Heyting space of Heyting
    dimension `≤ 1`, `classifyingStack H` is strongly `0`-connective.
  - `not_isStronglyConnective_pushforward_counterexampleStack`: on `X = B × Y`, the pushforward
    `pushforwardSheaf continuous_badMap counterexampleStack` fails to be strongly `0`-connective
    over `{openPt}` because `tailTorsor` is not isomorphic to `trivial` over `W`.
  - `not_forall_pushforwardSheaf_isStronglyConnective_of_continuous`: top-level refutation of the
    non-spectral version of `pushforwardSheaf_isStronglyConnective`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

namespace HeytingPushforwardCounterexample

/-! ### Section 1: Compact Stone × Sierpiński Heyting geometry -/

section StoneSierpinski

theorem t0Space_sierpinskiTwo : T0Space SierpinskiTwo.{u} := by
  refine ⟨fun x y h ↦ ?_⟩
  rw [inseparable_iff_forall_isOpen] at h
  have hOpen : IsOpen ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}) :=
    SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.1
  have hiff := h {SierpinskiTwo.openPt} hOpen
  rcases SierpinskiTwo.eq_openPt_or_closedPt x with rfl | rfl <;>
    rcases SierpinskiTwo.eq_openPt_or_closedPt y with rfl | rfl
  · rfl
  · exact absurd (hiff.mp rfl) SierpinskiTwo.openPt_ne_closedPt.symm
  · exact absurd (hiff.mpr rfl) SierpinskiTwo.openPt_ne_closedPt.symm
  · rfl

theorem openPt_specializes_closedPt :
    (SierpinskiTwo.openPt : SierpinskiTwo.{u}) ⤳ SierpinskiTwo.closedPt := by
  rw [specializes_iff_forall_open]
  intro O hO hClosed
  change O = ∅ ∨ O = {SierpinskiTwo.openPt} ∨ O = Set.univ at hO
  rcases hO with rfl | rfl | rfl
  · exact hClosed.elim
  · exact (SierpinskiTwo.openPt_ne_closedPt.symm hClosed).elim
  · trivial

variable {B : Type u} [TopologicalSpace B]

/-- Closed-point slice `{ b : B | (b, closedPt) ∈ U }` of a subset `U ⊆ B × SierpinskiTwo`. -/
@[expose]
def cSlice (U : Set (B × SierpinskiTwo.{u})) : Set B :=
  { b | (b, SierpinskiTwo.closedPt) ∈ U }

/-- Generic-point slice `{ b : B | (b, openPt) ∈ U }` of a subset `U ⊆ B × SierpinskiTwo`. -/
@[expose]
def gSlice (U : Set (B × SierpinskiTwo.{u})) : Set B :=
  { b | (b, SierpinskiTwo.openPt) ∈ U }

/-- Open subset `(C × SierpinskiTwo) ∪ (D × {openPt})` associated to slices `C, D ⊆ B`. -/
@[expose]
def pairOpen (C D : Set B) : Set (B × SierpinskiTwo.{u}) :=
  (C ×ˢ Set.univ) ∪ (D ×ˢ ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}))

theorem slices_subset {U : Set (B × SierpinskiTwo.{u})} (hU : IsOpen U) :
    cSlice U ⊆ gSlice U := fun b hb ↦
  ((specializes_rfl : b ⤳ b).prod openPt_specializes_closedPt).mem_open hU hb

theorem open_eq_pair {U : Set (B × SierpinskiTwo.{u})} (hU : IsOpen U) :
    U = pairOpen (cSlice U) (gSlice U) := by
  ext ⟨b, s⟩
  rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl
  · simp only [pairOpen, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_singleton_iff, cSlice, gSlice, Set.mem_ofPred_eq]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hc ↦ slices_subset hU hc) id⟩
  · simp [pairOpen, cSlice, gSlice, SierpinskiTwo.openPt_ne_closedPt.symm]

omit [TopologicalSpace B] in
private theorem mem_pair_closedPt (C D : Set B) (b : B) :
    (b, SierpinskiTwo.closedPt) ∈ pairOpen C D ↔ b ∈ C := by
  simp [pairOpen, SierpinskiTwo.openPt_ne_closedPt.symm]

omit [TopologicalSpace B] in
private theorem mem_pair_openPt {C D : Set B} (hCD : C ⊆ D) (b : B) :
    (b, SierpinskiTwo.openPt) ∈ pairOpen C D ↔ b ∈ D := by
  simp only [pairOpen, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun hC ↦ hCD hC) id, Or.inr⟩

private theorem open_slices {U : Set (B × SierpinskiTwo.{u})} (hU : IsOpen U) :
    IsOpen (cSlice U) ∧ IsOpen (gSlice U) :=
  ⟨hU.preimage (continuous_id.prodMk continuous_const),
   hU.preimage (continuous_id.prodMk continuous_const)⟩

private theorem fst_image_eq_gSlice {U : Set (B × SierpinskiTwo.{u})} (hU : IsOpen U) :
    Prod.fst '' U = gSlice U := by
  ext b
  constructor
  · rintro ⟨⟨b, s⟩, hs, rfl⟩
    rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl
    · exact hs
    · exact slices_subset hU hs
  · intro hb
    exact ⟨(b, SierpinskiTwo.openPt), hb, rfl⟩

omit [TopologicalSpace B] in
private theorem fst_image_closedSlice (U : Set (B × SierpinskiTwo.{u})) :
    Prod.fst '' (U ∩ (Set.univ ×ˢ ({SierpinskiTwo.closedPt} : Set SierpinskiTwo.{u}))) =
      cSlice U := by
  ext b
  constructor
  · rintro ⟨⟨b, s⟩, ⟨hb, hs⟩, rfl⟩
    have hsEq : s = SierpinskiTwo.closedPt := hs.2
    subst hsEq
    exact hb
  · intro hb
    exact ⟨(b, SierpinskiTwo.closedPt), ⟨hb, trivial, rfl⟩, rfl⟩

private theorem compact_open_slices [T2Space B] {U : Set (B × SierpinskiTwo.{u})}
    (ho : IsOpen U) (hc : IsCompact U) :
    IsClopen (cSlice U) ∧ IsClopen (gSlice U) ∧ cSlice U ⊆ gSlice U := by
  have hClosedPt : IsClosed ({SierpinskiTwo.closedPt} : Set SierpinskiTwo.{u}) :=
    SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.2.1
  have hc0 := (hc.inter_right (isClosed_univ.prod hClosedPt)).image continuous_fst
  have hc1 := hc.image continuous_fst
  rw [fst_image_closedSlice] at hc0
  rw [fst_image_eq_gSlice ho] at hc1
  exact ⟨⟨hc0.isClosed, (open_slices ho).1⟩,
    ⟨hc1.isClosed, (open_slices ho).2⟩, slices_subset ho⟩

private theorem pair_compact_open [CompactSpace B] {C D : Set B}
    (hC : IsClopen C) (hD : IsClopen D) :
    IsOpen (pairOpen C D) ∧ IsCompact (pairOpen C D) := by
  have hOpenPt : IsOpen ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}) :=
    SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.1
  exact ⟨(hC.2.prod isOpen_univ).union (hD.2.prod hOpenPt),
    (hC.1.isCompact.prod isCompact_univ).union (hD.1.isCompact.prod isCompact_singleton)⟩

/-- Classification of compact open subsets of `B × SierpinskiTwo` for compact Hausdorff `B`. -/
theorem classify_compact_open [T2Space B] [CompactSpace B] (U : Set (B × SierpinskiTwo.{u})) :
    (IsOpen U ∧ IsCompact U) ↔
      ∃ C D : Set B, IsClopen C ∧ IsClopen D ∧ C ⊆ D ∧ U = pairOpen C D := by
  constructor
  · rintro ⟨ho, hc⟩
    obtain ⟨hC, hD, hCD⟩ := compact_open_slices ho hc
    exact ⟨cSlice U, gSlice U, hC, hD, hCD, open_eq_pair ho⟩
  · rintro ⟨C, D, hC, hD, _, rfl⟩
    exact pair_compact_open hC hD

theorem closure_pair {C D : Set B} (hCD : C ⊆ D) (hD : IsClosed D) :
    closure (pairOpen C D) = D ×ˢ (Set.univ : Set SierpinskiTwo.{u}) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (hD.prod isClosed_univ)
    rintro ⟨b, s⟩ (h | h)
    · exact ⟨hCD h.1, trivial⟩
    · exact ⟨h.1, trivial⟩
  · rintro ⟨b, s⟩ hb
    have hOpenMem : (b, SierpinskiTwo.openPt) ∈ pairOpen C D := Or.inr ⟨hb.1, rfl⟩
    rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl
    · exact subset_closure hOpenMem
    · exact ((specializes_rfl : b ⤳ b).prod openPt_specializes_closedPt).mem_closed
        isClosed_closure (subset_closure hOpenMem)

theorem frontier_pair {C D : Set B} (hCD : C ⊆ D) (hC : IsOpen C) (hD : IsClopen D) :
    frontier (pairOpen C D) =
      (D \ C) ×ˢ ({SierpinskiTwo.closedPt} : Set SierpinskiTwo.{u}) := by
  have hOpenPt : IsOpen ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}) :=
    SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.1
  have ho : IsOpen (pairOpen C D) := (hC.prod isOpen_univ).union (hD.2.prod hOpenPt)
  rw [ho.frontier_eq, closure_pair hCD hD.1]
  ext ⟨b, s⟩
  rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl
  · simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_univ, and_true, mem_pair_openPt hCD,
      Set.mem_singleton_iff, SierpinskiTwo.openPt_ne_closedPt, and_false, iff_false, not_and]
    exact fun h hNot ↦ hNot h
  · simp [mem_pair_closedPt]

private def closedSliceHomeo (A : Set B) :
    A ≃ₜ (A ×ˢ ({SierpinskiTwo.closedPt} : Set SierpinskiTwo.{u}) :
      Set (B × SierpinskiTwo.{u})) where
  toFun b := ⟨(b.val, SierpinskiTwo.closedPt), ⟨b.property, rfl⟩⟩
  invFun p := ⟨p.val.1, p.property.1⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.2.symm)
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

private def implicationC (C D E F : Set B) : Set B := (Dᶜ ∪ F) ∩ (Cᶜ ∪ E)
private def implicationD (D F : Set B) : Set B := Dᶜ ∪ F

private theorem implication_pair_spec [CompactSpace B]
    {C D E F : Set B} (hC : IsClopen C) (hD : IsClopen D)
    (hE : IsClopen E) (hF : IsClopen F) (hCD : C ⊆ D) (hEF : E ⊆ F) :
    let H := pairOpen (implicationC C D E F) (implicationD D F)
    IsOpen H ∧ IsCompact H ∧
      ∀ W : Set (B × SierpinskiTwo.{u}), IsOpen W →
        (W ∩ pairOpen C D ⊆ pairOpen E F ↔ W ⊆ H) := by
  dsimp only
  have hDC : IsClopen (implicationD D F) := hD.compl.union hF
  have hCC : IsClopen (implicationC C D E F) := hDC.inter (hC.compl.union hE)
  obtain ⟨ho, hc⟩ := pair_compact_open hCC hDC
  refine ⟨ho, hc, fun W hW ↦ ?_⟩
  have hIC : implicationC C D E F ⊆ implicationD D F := fun _ h ↦ h.1
  constructor
  · intro h ⟨b, s⟩ hw
    have testG (hwG : (b, SierpinskiTwo.openPt) ∈ W) : b ∈ implicationD D F := by
      change b ∈ Dᶜ ∪ F
      by_cases hbD : b ∈ D
      · exact Or.inr ((mem_pair_openPt hEF b).1 (h ⟨hwG, (mem_pair_openPt hCD b).2 hbD⟩))
      · exact Or.inl hbD
    rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl
    · exact (mem_pair_openPt hIC b).2 (testG hw)
    · apply (mem_pair_closedPt _ _ b).2
      have hWg : (b, SierpinskiTwo.openPt) ∈ W := slices_subset hW hw
      refine ⟨testG hWg, ?_⟩
      by_cases hbC : b ∈ C
      · exact Or.inr ((mem_pair_closedPt E F b).1 (h ⟨hw, (mem_pair_closedPt C D b).2 hbC⟩))
      · exact Or.inl hbC
  · intro h ⟨b, s⟩ ⟨hw, hu⟩
    have hh := h hw
    rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl
    · have hbd := (mem_pair_openPt hIC b).1 hh
      have hbD := (mem_pair_openPt hCD b).1 hu
      exact (mem_pair_openPt hEF b).2 (hbd.elim (fun hn ↦ (hn hbD).elim) id)
    · have hbc := (mem_pair_closedPt _ _ b).1 hh
      have hbC := (mem_pair_closedPt C D b).1 hu
      exact (mem_pair_closedPt E F b).2 (hbc.2.elim (fun hn ↦ (hn hbC).elim) id)

private theorem inter_pair [CompactSpace B]
    {C D E F : Set B} (hC : IsClopen C) (hD : IsClopen D)
    (hE : IsClopen E) (hF : IsClopen F) (hCD : C ⊆ D) (hEF : E ⊆ F) :
    IsOpen (pairOpen C D ∩ pairOpen E F) ∧ IsCompact (pairOpen C D ∩ pairOpen E F) := by
  have hCE : C ∩ E ⊆ D ∩ F := fun _ h ↦ ⟨hCD h.1, hEF h.2⟩
  have hEq : pairOpen C D ∩ pairOpen E F = pairOpen (C ∩ E) (D ∩ F) := by
    ext ⟨b, s⟩
    rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl
    · rw [Set.mem_inter_iff, mem_pair_openPt hCD, mem_pair_openPt hEF, mem_pair_openPt hCE,
        Set.mem_inter_iff]
    · rw [Set.mem_inter_iff, mem_pair_closedPt, mem_pair_closedPt, mem_pair_closedPt,
        Set.mem_inter_iff]
  rw [hEq]
  exact pair_compact_open (hC.inter hE) (hD.inter hF)

private theorem compactOpen_basis [CompactSpace B]
    (hB : ∀ V : Set B, IsOpen V → ∀ b ∈ V, ∃ A : Set B, IsClopen A ∧ b ∈ A ∧ A ⊆ V)
    (U : Set (B × SierpinskiTwo.{u})) (hU : IsOpen U)
    (p : B × SierpinskiTwo.{u}) (hp : p ∈ U) :
    ∃ W : Set (B × SierpinskiTwo.{u}), IsOpen W ∧ IsCompact W ∧ p ∈ W ∧ W ⊆ U := by
  rcases p with ⟨b, s⟩
  rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl
  · obtain ⟨A, hA, hbA, hAU⟩ := hB (gSlice U) (open_slices hU).2 b hp
    obtain ⟨ho, hc⟩ := pair_compact_open (C := ∅) isClopen_empty hA
    refine ⟨pairOpen ∅ A, ho, hc, (mem_pair_openPt (Set.empty_subset A) b).2 hbA, ?_⟩
    rintro ⟨x, t⟩ hx
    rcases SierpinskiTwo.eq_openPt_or_closedPt t with rfl | rfl
    · exact hAU ((mem_pair_openPt (Set.empty_subset A) x).1 hx)
    · exact ((mem_pair_closedPt ∅ A x).1 hx).elim
  · obtain ⟨A, hA, hbA, hAU⟩ := hB (cSlice U) (open_slices hU).1 b hp
    obtain ⟨ho, hc⟩ := pair_compact_open hA hA
    refine ⟨pairOpen A A, ho, hc, (mem_pair_closedPt A A b).2 hbA, ?_⟩
    rintro ⟨x, t⟩ hx
    rcases SierpinskiTwo.eq_openPt_or_closedPt t with rfl | rfl
    · exact slices_subset hU (hAU ((mem_pair_openPt (Set.Subset.rfl : A ⊆ A) x).1 hx))
    · exact hAU ((mem_pair_closedPt A A x).1 hx)

/-- For any compact Hausdorff space `B` with a clopen basis, `B × SierpinskiTwo` is a Heyting
space. -/
theorem isHeytingSpace_prod_sierpinskiTwo [CompactSpace B] [T2Space B]
    (hB : ∀ V : Set B, IsOpen V → ∀ b ∈ V, ∃ A : Set B, IsClopen A ∧ b ∈ A ∧ A ⊆ V) :
    IsHeytingSpace (B × SierpinskiTwo.{u}) where
  isTopologicalBasis_compactOpen :=
    isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1)
      (fun p U hp hU ↦ by
        obtain ⟨W, hWo, hWc, hpW, hWU⟩ := compactOpen_basis hB U hU p hp
        exact ⟨W, ⟨hWo, hWc⟩, hpW, hWU⟩)
  compactSpace := inferInstance
  isCompact_inter_of_isOpen U V hUo hUc hVo hVc := by
    obtain ⟨C, D, hC, hD, hCD, rfl⟩ := (classify_compact_open U).1 ⟨hUo, hUc⟩
    obtain ⟨E, F, hE, hF, hEF, rfl⟩ := (classify_compact_open V).1 ⟨hVo, hVc⟩
    exact (inter_pair hC hD hE hF hCD hEF).2
  isCompact_interior_union_compl U V hUo hUc hVo hVc := by
    obtain ⟨E, F, hE, hF, hEF, rfl⟩ := (classify_compact_open U).1 ⟨hUo, hUc⟩
    obtain ⟨C, D, hC, hD, hCD, rfl⟩ := (classify_compact_open V).1 ⟨hVo, hVc⟩
    obtain ⟨hHo, hHc, hSpec⟩ := implication_pair_spec hC hD hE hF hCD hEF
    have hIntEq : interior (pairOpen E F ∪ (pairOpen C D)ᶜ) =
        pairOpen (implicationC C D E F) (implicationD D F) := by
      apply Set.Subset.antisymm
      · refine (hSpec _ isOpen_interior).1 ?_
        rintro x ⟨hxInt, hxCD⟩
        rcases interior_subset hxInt with hxEF | hxNotCD
        · exact hxEF
        · exact (hxNotCD hxCD).elim
      · refine interior_maximal (fun x hxH ↦ ?_) hHo
        by_cases hxCD : x ∈ pairOpen C D
        · exact Or.inl ((hSpec _ hHo).2 Set.Subset.rfl ⟨hxH, hxCD⟩)
        · exact Or.inr hxCD
    rw [hIntEq]
    exact hHc

private theorem totallyDisconnectedSpace_of_clopen_basis [T2Space B]
    (hB : ∀ V : Set B, IsOpen V → ∀ b ∈ V, ∃ A : Set B, IsClopen A ∧ b ∈ A ∧ A ⊆ V) :
    TotallyDisconnectedSpace B := by
  have hTS : TotallySeparatedSpace B :=
    { isTotallySeparated_univ := fun x _ y _ hxy ↦ by
        obtain ⟨A, hA, hxA, hASub⟩ := hB {y}ᶜ isClosed_singleton.isOpen_compl x hxy
        exact ⟨A, Aᶜ, hA.2, hA.compl.2, hxA, fun hyA ↦ hASub hyA rfl,
          fun z _ ↦ Classical.em (z ∈ A), disjoint_compl_right⟩ }
  exact hTS.totallyDisconnectedSpace

/-- For any compact Hausdorff space `B` with a clopen basis, `B × SierpinskiTwo` has Heyting
dimension `≤ 1`. -/
theorem hasHeytingDimLE_prod_sierpinskiTwo_one [CompactSpace B] [T2Space B]
    (hB : ∀ V : Set B, IsOpen V → ∀ b ∈ V, ∃ A : Set B, IsClopen A ∧ b ∈ A ∧ A ⊆ V) :
    HasHeytingDimLE (B × SierpinskiTwo.{u}) ((1 : Ordinal.{u}) : WithBot Ordinal.{u}) := by
  have : TotallyDisconnectedSpace B := totallyDisconnectedSpace_of_clopen_basis hB
  rw [hasHeytingDimLE_coe_iff]
  intro U hUo hUc
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := (classify_compact_open U).1 ⟨hUo, hUc⟩
  refine ⟨((0 : Ordinal.{u}) : WithBot Ordinal.{u}), WithBot.coe_lt_coe.mpr zero_lt_one, ?_⟩
  rw [frontier_pair hCD hC.2 hD]
  have hDCClopen : IsClopen (D \ C) := hD.diff hC
  have hCompDC : CompactSpace (D \ C : Set B) := isCompact_iff_compactSpace.mp hDCClopen.1.isCompact
  have hDimDC : HasHeytingDimLE (D \ C : Set B) ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) :=
    ((isHeytingSpace_t0_dimZero_iff_compact_t2_totallyDisconnected (D \ C : Set B)).2
      ⟨hCompDC, inferInstance, inferInstance⟩).2.2
  exact hDimDC.of_homeomorph (closedSliceHomeo (D \ C))

/-- Every closed `T₁` subspace of `B × SierpinskiTwo` lies in the closed slice `B × {closedPt}`. -/
theorem no_generic_in_closed_T1 (K : Set (B × SierpinskiTwo.{u})) (hK : IsClosed K) [T1Space K] :
    K ⊆ Set.univ ×ˢ ({SierpinskiTwo.closedPt} : Set SierpinskiTwo.{u}) := by
  rintro ⟨b, s⟩ hb
  rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl
  · have hc : (b, SierpinskiTwo.closedPt) ∈ K :=
      ((specializes_rfl : b ⤳ b).prod openPt_specializes_closedPt).mem_closed hK hb
    have hspec : (⟨(b, SierpinskiTwo.openPt), hb⟩ : K) ⤳ ⟨(b, SierpinskiTwo.closedPt), hc⟩ :=
      (subtype_specializes_iff _ _).2 ((specializes_rfl : b ⤳ b).prod openPt_specializes_closedPt)
    have hEq := specializes_iff_eq.1 hspec
    exact (SierpinskiTwo.openPt_ne_closedPt (congrArg (fun x : K ↦ x.val.2) hEq)).elim
  · exact ⟨trivial, rfl⟩

open Classical in
/-- Continuous map `B × SierpinskiTwo → SierpinskiTwo` sending `V × {openPt}` to `openPt` and
everything else to `closedPt`. -/
@[expose]
def sierpinskiSliceMap (V : Set B) (x : B × SierpinskiTwo.{u}) : SierpinskiTwo.{u} :=
  if x.1 ∈ V ∧ x.2 = SierpinskiTwo.openPt then SierpinskiTwo.openPt else SierpinskiTwo.closedPt

omit [TopologicalSpace B] in
theorem sierpinskiSliceMap_preimage_openPt (V : Set B) :
    sierpinskiSliceMap V ⁻¹' ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}) =
      V ×ˢ ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}) := by
  classical
  ext ⟨b, s⟩
  rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl <;>
    simp [sierpinskiSliceMap, SierpinskiTwo.openPt_ne_closedPt.symm]

theorem continuous_sierpinskiSliceMap {V : Set B} (hV : IsOpen V) :
    Continuous (sierpinskiSliceMap V) := by
  rw [continuous_def]
  intro O hO
  change O = ∅ ∨ O = {SierpinskiTwo.openPt} ∨ O = Set.univ at hO
  rcases hO with rfl | rfl | rfl
  · exact isOpen_empty
  · rw [sierpinskiSliceMap_preimage_openPt]
    exact hV.prod SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.1
  · exact isOpen_univ

theorem not_isSpectralMap_sierpinskiSliceMap {V : Set B} (hVnc : ¬ IsCompact V) :
    ¬ IsSpectralMap (sierpinskiSliceMap V) := by
  intro hSpec
  have hOpenPt : IsOpen ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}) :=
    SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.1
  have hCompPre := hSpec.isCompact_preimage_of_isOpen hOpenPt (Set.finite_singleton _).isCompact
  rw [sierpinskiSliceMap_preimage_openPt] at hCompPre
  apply hVnc
  have hProj : Prod.fst '' (V ×ˢ ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u})) = V := by
    ext b
    exact ⟨fun ⟨⟨_, _⟩, h, hEq⟩ ↦ hEq ▸ h.1, fun hb ↦ ⟨(b, SierpinskiTwo.openPt), ⟨hb, rfl⟩, rfl⟩⟩
  rw [← hProj]
  exact hCompPre.image continuous_fst

/-- `sierpinskiSliceMap V` satisfies the cocompact-closed dimension hypothesis of HTT Corollary
`7.2.4.15` for every `r : ℕ`. -/
theorem cocompactClosed_image_dim_sierpinskiSliceMap [CompactSpace B] [T2Space B]
    (hB : ∀ W : Set B, IsOpen W → ∀ b ∈ W, ∃ A : Set B, IsClopen A ∧ b ∈ A ∧ A ⊆ W)
    (V : Set B) (r : ℕ) (K : Set (B × SierpinskiTwo.{u}))
    (hK : IsCocompactClosed K)
    (hDimK : HasHeytingDimLE K ((r : ℕ) : Ordinal.{u})) :
    ∃ L : Set SierpinskiTwo.{u},
      IsCocompactClosed L ∧ sierpinskiSliceMap V '' K ⊆ L ∧
        HasHeytingDimLE L ((r : ℕ) : Ordinal.{u}) := by
  have : IsHeytingSpace (B × SierpinskiTwo.{u}) := isHeytingSpace_prod_sierpinskiTwo hB
  have : T0Space SierpinskiTwo.{u} := t0Space_sierpinskiTwo
  rcases r with _ | r'
  · have : IsHeytingSpace K := IsHeytingSpace.of_cocompactClosed hK
    have : T2Space K := (hasHeytingDimLE_zero_iff_t2Space K).1 hDimK
    refine ⟨{SierpinskiTwo.closedPt}, ?_, ?_,
      SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.2.2.2.2⟩
    · have hCompl : ({SierpinskiTwo.closedPt} : Set SierpinskiTwo.{u})ᶜ =
          {SierpinskiTwo.openPt} := by
        ext s
        rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl <;>
          simp [SierpinskiTwo.openPt_ne_closedPt, SierpinskiTwo.openPt_ne_closedPt.symm]
      rw [IsCocompactClosed, hCompl]
      exact ⟨SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.1,
        (Set.finite_singleton _).isCompact⟩
    · rintro _ ⟨⟨b, s⟩, hbK, rfl⟩
      have hs : s = SierpinskiTwo.closedPt := (no_generic_in_closed_T1 K hK.isClosed hbK).2
      subst hs
      classical
      simp [sierpinskiSliceMap, SierpinskiTwo.openPt_ne_closedPt.symm]
  · refine ⟨Set.univ, isCocompactClosed_univ SierpinskiTwo.{u}, Set.subset_univ _, ?_⟩
    have hDim1 : HasHeytingDimLE (Set.univ : Set SierpinskiTwo.{u})
        ((1 : Ordinal.{u}) : WithBot Ordinal.{u}) :=
      SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.1.of_homeomorph
        (Homeomorph.Set.univ SierpinskiTwo.{u}).symm
    refine hDim1.mono (WithBot.coe_le_coe.mpr ?_)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le r')

end StoneSierpinski

/-! ### Section 2: `[0, ω₁]` topology and the countable-compactness torsor obstruction -/

section OmegaOne

/-- The literal ordinal interval `[0, ω₁] = Set.Iic (Ordinal.omega.{u} 1)` with its stock order
topology from `Ordinal.{u}`. -/
private abbrev RawOmegaOneInterval : Type (u + 1) :=
  Set.Iic (Ordinal.omega.{u} 1)

/-- The index set `[0, ω₁)` shrunk into `Type u`. -/
abbrev OmegaOneIndex : Type u :=
  Shrink.{u} (Set.Iio (Ordinal.omega.{u} 1))

/-- The compact ordinal interval `[0, ω₁]` in `Type u`, packaged as an object of `TopCat.{u}` with
the topology induced from `Set.Iic (Ordinal.omega.{u} 1)` (so `TopologicalSpace` is synthesized via
`TopCat` with zero global instances). -/
@[expose]
def omegaOneIntervalTop : TopCat.{u} :=
  @TopCat.of (Shrink.{u} (Set.Iic (Ordinal.omega.{u} 1)))
    (TopologicalSpace.induced
      (equivShrink.{u} (Set.Iic (Ordinal.omega.{u} 1))).symm inferInstance)

/-- Carrier type of `[0, ω₁]` in universe `u`. -/
abbrev OmegaOneInterval : Type u := omegaOneIntervalTop.{u}

/-- Canonical homeomorphism `Set.Iic (Ordinal.omega.{u} 1) ≃ₜ OmegaOneInterval.{u}`. -/
@[expose]
def omegaOneHomeo : Set.Iic (Ordinal.omega.{u} 1) ≃ₜ OmegaOneInterval.{u} where
  toEquiv := equivShrink.{u} (Set.Iic (Ordinal.omega.{u} 1))
  continuous_toFun := by
    rw [continuous_def]
    intro s hs
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hs
    convert ht using 1
    ext x
    change (equivShrink (Set.Iic (Ordinal.omega.{u} 1))).symm
        (equivShrink (Set.Iic (Ordinal.omega.{u} 1)) x) ∈ t ↔ x ∈ t
    rw [Equiv.symm_apply_apply]
  continuous_invFun := continuous_induced_dom

/-- Source space `X = [0, ω₁] × SierpinskiTwo` of the counterexample in universe `u`. -/
abbrev CounterexampleSource : Type u := OmegaOneInterval.{u} × SierpinskiTwo.{u}

/-- Target space `Y = SierpinskiTwo` of the counterexample in universe `u`. -/
abbrev CounterexampleTarget : Type u := SierpinskiTwo.{u}

/-- The open subset `V = [0, ω₁) ⊆ [0, ω₁]` in universe `u`. -/
@[expose]
def countableOrdinalsSet : Set OmegaOneInterval.{u} :=
  { b | (omegaOneHomeo.symm b).1 < Ordinal.omega.{u} 1 }

/-- The non-spectral continuous projection `π : [0, ω₁] × SierpinskiTwo → SierpinskiTwo` with
`π⁻¹({openPt}) = [0, ω₁) × {openPt}`. -/
@[expose]
def badMap : CounterexampleSource.{u} → CounterexampleTarget.{u} :=
  sierpinskiSliceMap countableOrdinalsSet.{u}

private theorem compactSpace_rawOmegaOneInterval : CompactSpace RawOmegaOneInterval.{u} := by
  have hEq : Set.Iic (Ordinal.omega.{u} 1) = Set.Icc (0 : Ordinal.{u}) (Ordinal.omega.{u} 1) := by
    ext x
    exact ⟨fun hx ↦ ⟨zero_le, hx⟩, fun hx ↦ hx.2⟩
  exact isCompact_iff_compactSpace.mp (hEq ▸ isCompact_Icc)

theorem compactSpace_omegaOneInterval : CompactSpace OmegaOneInterval.{u} := by
  have : CompactSpace RawOmegaOneInterval.{u} := compactSpace_rawOmegaOneInterval
  exact omegaOneHomeo.compactSpace

theorem t2Space_omegaOneInterval : T2Space OmegaOneInterval.{u} :=
  omegaOneHomeo.t2Space

private theorem clopen_basis_rawOmegaOneInterval :
    ∀ V : Set RawOmegaOneInterval.{u}, IsOpen V → ∀ b ∈ V,
      ∃ A : Set RawOmegaOneInterval.{u}, IsClopen A ∧ b ∈ A ∧ A ⊆ V := by
  have hIic (c : RawOmegaOneInterval.{u}) : IsClopen (Set.Iic c) := by
    have hPre : (Set.Iic c : Set RawOmegaOneInterval.{u}) = Subtype.val ⁻¹' Set.Iic c.1 := by
      ext x; rfl
    rw [hPre]
    exact ⟨isClosed_Iic.preimage continuous_subtype_val,
      SuccOrder.isOpen_Iic.preimage continuous_subtype_val⟩
  intro V hV b hbV
  let botPt : RawOmegaOneInterval.{u} := ⟨0, Set.mem_Iic.mpr zero_le⟩
  have hBotLe (x : RawOmegaOneInterval.{u}) : botPt ≤ x :=
    show (0 : Ordinal.{u}) ≤ x.1 from zero_le
  by_cases hb : b = botPt
  · subst hb
    refine ⟨Set.Iic botPt, hIic botPt, Set.mem_Iic.mpr le_rfl, ?_⟩
    intro x hx
    have hxEq : x = botPt := le_antisymm (Set.mem_Iic.mp hx) (hBotLe x)
    exact hxEq ▸ hbV
  · have hlt : botPt < b := lt_of_le_of_ne (hBotLe b) (Ne.symm hb)
    obtain ⟨l, hlb, hlV⟩ := exists_Ioc_subset_of_mem_nhds (hV.mem_nhds hbV) ⟨botPt, hlt⟩
    have hIocEq : Set.Ioc l b = Set.Iic b \ Set.Iic l := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le]
      exact and_comm
    have hIoc : IsClopen (Set.Ioc l b) := by
      rw [hIocEq]
      exact (hIic b).diff (hIic l)
    exact ⟨Set.Ioc l b, hIoc, ⟨hlb, le_rfl⟩, hlV⟩

theorem clopen_basis_omegaOneInterval :
    ∀ V : Set OmegaOneInterval.{u}, IsOpen V → ∀ b ∈ V,
      ∃ A : Set OmegaOneInterval.{u}, IsClopen A ∧ b ∈ A ∧ A ⊆ V := by
  intro V hV b hbV
  obtain ⟨A, hA, hbA, hAV⟩ := clopen_basis_rawOmegaOneInterval
    (omegaOneHomeo ⁻¹' V) (hV.preimage omegaOneHomeo.continuous)
    (omegaOneHomeo.symm b) (by simpa using hbV)
  refine ⟨omegaOneHomeo.symm ⁻¹' A,
    ⟨hA.1.preimage omegaOneHomeo.symm.continuous, hA.2.preimage omegaOneHomeo.symm.continuous⟩,
    hbA, ?_⟩
  intro x hxA
  have hx := hAV hxA
  simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hx

private theorem succ_lt_omega_one {o : Ordinal.{u}} (ho : o < Ordinal.omega.{u} 1) :
    Order.succ o < Ordinal.omega.{u} 1 := by
  have hLim : Order.IsSuccLimit (Ordinal.omega.{u} 1) := by
    rw [← Cardinal.ord_aleph 1]
    exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  exact hLim.succ_lt ho

/-- Ordinal position `< ω₁` of an index `α : OmegaOneIndex.{u}`. -/
@[expose]
def indexOrd (α : OmegaOneIndex.{u}) : Ordinal.{u} :=
  ((equivShrink.{u} (Set.Iio (Ordinal.omega.{u} 1))).symm α).1

theorem indexOrd_lt_omega_one (α : OmegaOneIndex.{u}) :
    indexOrd α < Ordinal.omega.{u} 1 :=
  ((equivShrink.{u} (Set.Iio (Ordinal.omega.{u} 1))).symm α).2

/-- Every finite subset of `[0, ω₁)` is strictly bounded above in `[0, ω₁)`. -/
theorem escapesFinite_omegaOneIndex (S : Finset OmegaOneIndex.{u}) :
    ∃ β : OmegaOneIndex.{u}, ∀ α ∈ S, indexOrd α < indexOrd β := by
  let m : Ordinal.{u} := S.sup indexOrd
  have hm : m < Ordinal.omega.{u} 1 :=
    (Finset.sup_lt_iff (Ordinal.omega_pos 1)).2 fun α _ ↦ indexOrd_lt_omega_one α
  have hSucc : Order.succ m < Ordinal.omega.{u} 1 := succ_lt_omega_one hm
  refine ⟨equivShrink.{u} (Set.Iio (Ordinal.omega.{u} 1)) ⟨Order.succ m, hSucc⟩, fun α hα ↦ ?_⟩
  simp only [indexOrd, Equiv.symm_apply_apply]
  exact Order.lt_succ_of_le (Finset.le_sup (f := indexOrd) hα)

/-- Embedding `[0, ω₁) ↪ [0, ω₁]` sending `α` to its point in `OmegaOneInterval.{u}`. -/
@[expose]
def indexToInterval (α : OmegaOneIndex.{u}) : OmegaOneInterval.{u} :=
  omegaOneHomeo ⟨indexOrd α, Set.mem_Iic.mpr (indexOrd_lt_omega_one α).le⟩

theorem isOpen_countableOrdinalsSet : IsOpen countableOrdinalsSet.{u} := by
  have hEq : countableOrdinalsSet.{u} =
      omegaOneHomeo.symm ⁻¹' (Subtype.val ⁻¹' Set.Iio (Ordinal.omega.{u} 1)) := rfl
  rw [hEq]
  exact (isOpen_Iio.preimage continuous_subtype_val).preimage omegaOneHomeo.symm.continuous

theorem not_isCompact_countableOrdinalsSet : ¬ IsCompact countableOrdinalsSet.{u} := by
  intro hComp
  let sliceOpen (α : OmegaOneIndex.{u}) : Set OmegaOneInterval.{u} :=
    omegaOneHomeo.symm ⁻¹' (Subtype.val ⁻¹' Set.Iic (indexOrd α))
  have hOpen (α : OmegaOneIndex.{u}) : IsOpen (sliceOpen α) :=
    (SuccOrder.isOpen_Iic.preimage continuous_subtype_val).preimage omegaOneHomeo.symm.continuous
  have hCover : countableOrdinalsSet.{u} ⊆ ⋃ α : OmegaOneIndex.{u}, sliceOpen α := by
    intro b hb
    let α : OmegaOneIndex.{u} :=
      equivShrink.{u} (Set.Iio (Ordinal.omega.{u} 1)) ⟨(omegaOneHomeo.symm b).1, hb⟩
    refine Set.mem_iUnion.mpr ⟨α, ?_⟩
    change (omegaOneHomeo.symm b).1 ≤ indexOrd α
    simp [α, indexOrd]
  obtain ⟨S, hSub⟩ := hComp.elim_finite_subcover sliceOpen hOpen hCover
  obtain ⟨β, hβ⟩ := escapesFinite_omegaOneIndex S
  have hβMem : indexToInterval β ∈ countableOrdinalsSet.{u} := by
    change (omegaOneHomeo.symm (omegaOneHomeo _)).1 < Ordinal.omega.{u} 1
    rw [Homeomorph.symm_apply_apply]
    exact indexOrd_lt_omega_one β
  obtain ⟨α, hαS, hβα⟩ := Set.mem_iUnion₂.mp (hSub hβMem)
  change (omegaOneHomeo.symm (indexToInterval β)).1 ≤ indexOrd α at hβα
  simp only [indexToInterval, Homeomorph.symm_apply_apply] at hβα
  exact (not_le_of_gt (hβ α hαS)) hβα

/-- `X = [0, ω₁] × SierpinskiTwo` is a Heyting space. -/
theorem isHeytingSpace_source : IsHeytingSpace CounterexampleSource.{u} := by
  have : CompactSpace OmegaOneInterval.{u} := compactSpace_omegaOneInterval
  have : T2Space OmegaOneInterval.{u} := t2Space_omegaOneInterval
  exact isHeytingSpace_prod_sierpinskiTwo clopen_basis_omegaOneInterval

/-- `Y = SierpinskiTwo` is a Heyting space. -/
theorem isHeytingSpace_target : IsHeytingSpace CounterexampleTarget.{u} :=
  SierpinskiTwo.isHeytingSpace

/-- `X = [0, ω₁] × SierpinskiTwo` has Heyting dimension `≤ 1`. -/
theorem hasHeytingDimLE_source_one :
    HasHeytingDimLE CounterexampleSource.{u} ((1 : ℕ) : Ordinal.{u}) := by
  have : CompactSpace OmegaOneInterval.{u} := compactSpace_omegaOneInterval
  have : T2Space OmegaOneInterval.{u} := t2Space_omegaOneInterval
  simpa using hasHeytingDimLE_prod_sierpinskiTwo_one clopen_basis_omegaOneInterval

/-- `Y = SierpinskiTwo` has Heyting dimension `≤ 1`. -/
theorem hasHeytingDimLE_target_one :
    HasHeytingDimLE CounterexampleTarget.{u} ((1 : ℕ) : Ordinal.{u}) := by
  simpa using SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.{u}.2.1

/-- `badMap : X → Y` is continuous. -/
theorem continuous_badMap : Continuous badMap.{u} :=
  continuous_sierpinskiSliceMap isOpen_countableOrdinalsSet

/-- `badMap : X → Y` is not a spectral map. -/
theorem not_isSpectralMap_badMap : ¬ IsSpectralMap badMap.{u} :=
  not_isSpectralMap_sierpinskiSliceMap not_isCompact_countableOrdinalsSet

/-- `badMap : X → Y` satisfies the printed cocompact-closed dimension bound of HTT Corollary
`7.2.4.15` for every `r : ℕ`. -/
theorem cocompactClosed_image_dim_badMap (r : ℕ) (K : Set CounterexampleSource.{u})
    (hK : IsCocompactClosed K)
    (hDimK : HasHeytingDimLE K ((r : ℕ) : Ordinal.{u})) :
    ∃ L : Set CounterexampleTarget.{u},
      IsCocompactClosed L ∧ badMap.{u} '' K ⊆ L ∧
        HasHeytingDimLE L ((r : ℕ) : Ordinal.{u}) := by
  have : CompactSpace OmegaOneInterval.{u} := compactSpace_omegaOneInterval
  have : T2Space OmegaOneInterval.{u} := t2Space_omegaOneInterval
  exact cocompactClosed_image_dim_sierpinskiSliceMap clopen_basis_omegaOneInterval
    countableOrdinalsSet r K hK hDimK

/-- Free abelian coefficient group `G = ℤ^{(ω₁)}` on `[0, ω₁)`. -/
abbrev CoeffGroup : Type u := OmegaOneIndex.{u} →₀ ℤ

/-- Augmentation homomorphism `ε : ℤ^{(ω₁)} → ℤ` summing all coordinates. -/
@[expose]
def aug (v : CoeffGroup.{u}) : ℤ :=
  v.sum fun _ a ↦ a

@[simp]
theorem aug_zero : aug (0 : CoeffGroup.{u}) = 0 := by simp [aug]

@[simp]
theorem aug_single (α : OmegaOneIndex.{u}) : aug (Finsupp.single α (1 : ℤ)) = 1 := by simp [aug]

theorem aug_add (a b : CoeffGroup.{u}) : aug (a + b) = aug a + aug b :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

theorem aug_neg (a : CoeffGroup.{u}) : aug (-a) = -aug a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← aug_add, neg_add_cancel, aug_zero]

theorem aug_sub (a b : CoeffGroup.{u}) : aug (a - b) = aug a - aug b := by
  rw [sub_eq_add_neg, aug_add, aug_neg, sub_eq_add_neg]

/-- Tail support condition at `b ∈ [0, ω₁]`: `supp(v) ⊆ { α < ω₁ | b ≤ α }`. -/
@[expose]
def TailAt (b : OmegaOneInterval.{u}) (v : CoeffGroup.{u}) : Prop :=
  ∀ α ∈ v.support, (omegaOneHomeo.symm b).1 ≤ indexOrd α

theorem tailAt_zero (b : OmegaOneInterval.{u}) : TailAt b (0 : CoeffGroup.{u}) := by
  intro α hα
  simp at hα

theorem tailAt_add {b : OmegaOneInterval.{u}} {v w : CoeffGroup.{u}}
    (hv : TailAt b v) (hw : TailAt b w) : TailAt b (v + w) := fun α hα ↦
  (Finset.mem_union.mp (Finsupp.support_add hα)).elim (hv α) (hw α)

theorem tailAt_neg {b : OmegaOneInterval.{u}} {v : CoeffGroup.{u}}
    (hv : TailAt b v) : TailAt b (-v) := by
  intro α hα
  rw [Finsupp.support_neg] at hα
  exact hv α hα

theorem tailAt_sub {b : OmegaOneInterval.{u}} {v w : CoeffGroup.{u}}
    (hv : TailAt b v) (hw : TailAt b w) : TailAt b (v - w) := by
  rw [sub_eq_add_neg]
  exact tailAt_add hv (tailAt_neg hw)

/-- Fiberwise subgroup `tailSubgroup (b, s) ≤ ℤ^{(ω₁)}` defining the coefficient sheaf `A`. -/
@[expose]
def tailSubgroup (x : CounterexampleSource.{u}) : AddSubgroup CoeffGroup.{u} where
  carrier := { v | TailAt x.1 v ∧ aug v = 0 }
  zero_mem' := ⟨tailAt_zero x.1, aug_zero⟩
  add_mem' {a b} ha hb := ⟨tailAt_add ha.1 hb.1, by rw [aug_add, ha.2, hb.2, add_zero]⟩
  neg_mem' {a} ha := ⟨tailAt_neg ha.1, by rw [aug_neg, ha.2, neg_zero]⟩

/-- The open generic singleton `{openPt}` of `Y = SierpinskiTwo`. -/
@[expose]
def genericSingletonOpen : Opens CounterexampleTarget.{u} :=
  ⟨{SierpinskiTwo.openPt}, SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.1⟩

/-- The noncompact open preimage `W = π⁻¹({openPt}) = [0, ω₁) × {openPt}` in `X`. -/
@[expose]
def badPreimageOpen : Opens CounterexampleSource.{u} :=
  Opens.comap ⟨badMap.{u}, continuous_badMap⟩ genericSingletonOpen.{u}

theorem mem_badPreimageOpen_iff (x : CounterexampleSource.{u}) :
    x ∈ badPreimageOpen.{u} ↔
      (omegaOneHomeo.symm x.1).1 < Ordinal.omega.{u} 1 ∧ x.2 = SierpinskiTwo.openPt := by
  change badMap x ∈ ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}) ↔ _
  rw [← Set.mem_preimage, badMap, sierpinskiSliceMap_preimage_openPt]
  rfl

/-- Locally constant (i.e. continuous into discrete `ℤ^{(ω₁)}`) tail-supported sections of
augmentation `k` on an open `U ⊆ X`. -/
structure TailSection (U : Opens CounterexampleSource.{u}) (k : ℤ) where
  /-- Underlying function `U → ℤ^{(ω₁)}`. -/
  toFun : U → CoeffGroup.{u}
  /-- Continuity with respect to the discrete topology on `ℤ^{(ω₁)}`. -/
  isLocallyConstant :
    ∀ x : U, ∃ V : Set U, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, toFun y = toFun x
  /-- Tail support bound at every point of `U`. -/
  tail : ∀ x : U, TailAt x.1.1 (toFun x)
  /-- Prescribed augmentation `k` at every point of `U`. -/
  aug_eq : ∀ x : U, aug (toFun x) = k

private theorem finite_range_of_continuous_Iio_omega_one {D : Type v}
    [TopologicalSpace D] [DiscreteTopology D] (f : Set.Iio (Ordinal.omega.{u} 1) → D)
    (hf : Continuous f) :
    (Set.range f).Finite := by
  classical
  by_contra hInf
  let e := Set.Infinite.natEmbedding (Set.range f) hInf
  choose x hx using fun n : ℕ ↦ (e n).property
  let μ : Ordinal.{u} := ⨆ n : ℕ, (x n).1
  have hμ : μ < Ordinal.omega.{u} 1 := Ordinal.iSup_lt_omega_one fun n ↦ (x n).2
  let K : Set (Set.Iio (Ordinal.omega.{u} 1)) :=
    Set.Icc ⟨0, Ordinal.omega_pos 1⟩ ⟨μ, hμ⟩
  have hKImg : ((↑) '' K : Set Ordinal.{u}) = Set.Icc (0 : Ordinal.{u}) μ := by
    ext o
    constructor
    · rintro ⟨⟨o, _⟩, ⟨h0, h1⟩, rfl⟩
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨o, lt_of_le_of_lt h1 hμ⟩, ⟨h0, h1⟩, rfl⟩
  have hKc : IsCompact K :=
    Topology.IsInducing.subtypeVal.isCompact_iff.2 (hKImg ▸ isCompact_Icc)
  have hFin : (f '' K).Finite := (hKc.image hf).finite_of_discrete
  have hInj : Function.Injective (f ∘ x) := fun n m hnm ↦
    e.injective (Subtype.ext ((hx n).symm.trans (hnm.trans (hx m))))
  have hSub : Set.range (f ∘ x) ⊆ f '' K := by
    rintro _ ⟨n, rfl⟩
    exact ⟨x n,
      ⟨show (0 : Ordinal.{u}) ≤ (x n).1 from zero_le,
        Ordinal.le_iSup (fun k : ℕ ↦ (x k).1) n⟩,
      rfl⟩
  exact Set.infinite_range_of_injective hInj (hFin.subset hSub)

/-- **`T(W) = ∅` (§2 no-global-section obstruction).** There is no global augmentation-`1`
tail-supported continuous section on `W = [0, ω₁) × {openPt}`. -/
theorem isEmpty_global_tailSection_one : IsEmpty (TailSection badPreimageOpen.{u} 1) := by
  refine ⟨fun s ↦ ?_⟩
  let g : Set.Iio (Ordinal.omega.{u} 1) → badPreimageOpen.{u} := fun o ↦
    ⟨(omegaOneHomeo ⟨o.1, Set.mem_Iic.mpr o.2.le⟩, SierpinskiTwo.openPt), by
      rw [mem_badPreimageOpen_iff]
      exact ⟨by simpa using Set.mem_Iio.mp o.2, rfl⟩⟩
  have hgCont : Continuous g := by
    have hSub : Continuous (fun o : Set.Iio (Ordinal.omega.{u} 1) ↦
        (⟨o.1, Set.mem_Iic.mpr o.2.le⟩ : Set.Iic (Ordinal.omega.{u} 1))) :=
      continuous_subtype_val.subtype_mk _
    exact ((omegaOneHomeo.continuous.comp hSub).prodMk continuous_const).subtype_mk _
  let f : Set.Iio (Ordinal.omega.{u} 1) → CoeffGroup.{u} := s.toFun ∘ g
  let : TopologicalSpace CoeffGroup.{u} := ⊥
  have : DiscreteTopology CoeffGroup.{u} := ⟨rfl⟩
  have hf : Continuous f := by
    rw [continuous_def]
    intro O _
    rw [isOpen_iff_forall_mem_open]
    intro o ho
    obtain ⟨V, hVo, hgV, hEq⟩ := s.isLocallyConstant (g o)
    refine ⟨g ⁻¹' V, fun o' ho' ↦ ?_, hVo.preimage hgCont, hgV⟩
    change s.toFun (g o') ∈ O
    rw [hEq (g o') ho']
    exact ho
  have hFin := finite_range_of_continuous_Iio_omega_one f hf
  classical
  let S : Finset OmegaOneIndex.{u} := hFin.toFinset.biUnion Finsupp.support
  obtain ⟨β, hβ⟩ := escapesFinite_omegaOneIndex S
  let oβ : Set.Iio (Ordinal.omega.{u} 1) := ⟨indexOrd β, indexOrd_lt_omega_one β⟩
  have hZero : f oβ = 0 := by
    ext γ
    change f oβ γ = 0
    apply Finsupp.notMem_support_iff.mp
    intro hγ
    have hγS : γ ∈ S :=
      Finset.mem_biUnion.mpr ⟨f oβ, hFin.mem_toFinset.mpr ⟨oβ, rfl⟩, hγ⟩
    have hle : indexOrd β ≤ indexOrd γ := by
      have ht := s.tail (g oβ) γ hγ
      simpa only [g, Homeomorph.symm_apply_apply] using ht
    exact (not_le_of_gt (hβ γ hγS)) hle
  have hAug := s.aug_eq (g oβ)
  change aug (f oβ) = 1 at hAug
  rw [hZero, aug_zero] at hAug
  exact (by decide : (0 : ℤ) ≠ 1) hAug

end OmegaOne

/-! ### Section 3: Strict abelian coefficient sheaves, torsor groupoids, and open-cover descent -/

section TorsorStack

variable {X : Type u} [TopologicalSpace X] {G : Type u} [AddCommGroup G]

theorem mem_inf₂ {A B : Opens X} {p : X} (hA : p ∈ A) (hB : p ∈ B) : p ∈ A ⊓ B :=
  ⟨hA, hB⟩

theorem mem_inf₃ {O A B : Opens X} {p : X}
    (hO : p ∈ O) (hA : p ∈ A) (hB : p ∈ B) : p ∈ O ⊓ A ⊓ B :=
  ⟨⟨hO, hA⟩, hB⟩

/-- Sections of the abelian sheaf `A_H` of locally constant `G`-valued functions on `U : Opens X`
taking values in `H x ≤ G` at each `x ∈ U`. -/
structure LocalCoeffSec (H : X → AddSubgroup G) (U : Opens X) where
  /-- Underlying function `U → G`. -/
  toFun : U → G
  /-- Local constancy on `U`. -/
  isLocallyConstant' :
    ∀ x : U, ∃ V : Set U, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, toFun y = toFun x
  /-- Fiberwise subgroup membership at each point of `U`. -/
  mem_subgroup' : ∀ x : U, toFun x ∈ H x.1

namespace LocalCoeffSec

variable {H : X → AddSubgroup G}

@[ext]
theorem ext {U : Opens X} {s t : LocalCoeffSec H U} (h : ∀ x : U, s.toFun x = t.toFun x) :
    s = t := by
  cases s; cases t; simp only [mk.injEq]; exact funext h

/-- Zero section over `U`. -/
@[expose]
def zero (H : X → AddSubgroup G) (U : Opens X) : LocalCoeffSec H U where
  toFun _ := 0
  isLocallyConstant' _ := ⟨Set.univ, isOpen_univ, trivial, fun _ _ ↦ rfl⟩
  mem_subgroup' x := (H x.1).zero_mem

/-- Pointwise sum of two sections over `U`. -/
@[expose]
def add {U : Opens X} (s t : LocalCoeffSec H U) : LocalCoeffSec H U where
  toFun x := s.toFun x + t.toFun x
  isLocallyConstant' x := by
    obtain ⟨V₁, hV₁o, hx₁, h₁⟩ := s.isLocallyConstant' x
    obtain ⟨V₂, hV₂o, hx₂, h₂⟩ := t.isLocallyConstant' x
    exact ⟨V₁ ∩ V₂, hV₁o.inter hV₂o, ⟨hx₁, hx₂⟩,
      fun y ⟨hy₁, hy₂⟩ ↦ by rw [h₁ y hy₁, h₂ y hy₂]⟩
  mem_subgroup' x := (H x.1).add_mem (s.mem_subgroup' x) (t.mem_subgroup' x)

/-- Pointwise negation of a section over `U`. -/
@[expose]
def neg {U : Opens X} (s : LocalCoeffSec H U) : LocalCoeffSec H U where
  toFun x := -s.toFun x
  isLocallyConstant' x := by
    obtain ⟨V, hVo, hx, h⟩ := s.isLocallyConstant' x
    exact ⟨V, hVo, hx, fun y hy ↦ congrArg Neg.neg (h y hy)⟩
  mem_subgroup' x := (H x.1).neg_mem (s.mem_subgroup' x)

/-- Restriction of a section along `V ≤ U`, with definitional identity and composition (`rfl`). -/
@[expose]
def res {V U : Opens X} (h : V ≤ U) (s : LocalCoeffSec H U) : LocalCoeffSec H V where
  toFun x := s.toFun ⟨x.1, h x.2⟩
  isLocallyConstant' x := by
    obtain ⟨W, hWo, hxW, hEq⟩ := s.isLocallyConstant' ⟨x.1, h x.2⟩
    let incl : V → U := fun y ↦ ⟨y.1, h y.2⟩
    have hCont : Continuous incl := continuous_subtype_val.subtype_mk _
    exact ⟨incl ⁻¹' W, hWo.preimage hCont, hxW, fun y hy ↦ hEq (incl y) hy⟩
  mem_subgroup' x := s.mem_subgroup' ⟨x.1, h x.2⟩

/-- Open-cover sheaf gluing of locally constant sections on `U : Opens X`. -/
theorem existsUnique_glue {U : Opens X} {ι : Type u} (V : ι → Opens X)
    (hVU : ∀ i, V i ≤ U) (hCov : ∀ x : U, ∃ i, x.1 ∈ V i)
    (s : ∀ i, LocalCoeffSec H (V i))
    (hCompat : ∀ i j (x : X) (hi : x ∈ V i) (hj : x ∈ V j),
      (s i).toFun ⟨x, hi⟩ = (s j).toFun ⟨x, hj⟩) :
    ∃! f : LocalCoeffSec H U, ∀ i, f.res (hVU i) = s i := by
  classical
  choose ix hix using hCov
  let fFun : U → G := fun x ↦ (s (ix x)).toFun ⟨x.1, hix x⟩
  have hfAgree (i : ι) (y : V i) : fFun ⟨y.1, hVU i y.2⟩ = (s i).toFun y :=
    hCompat (ix ⟨y.1, hVU i y.2⟩) i y.1 (hix ⟨y.1, hVU i y.2⟩) y.2
  have hfLoc (x : U) : ∃ W : Set U, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, fFun y = fFun x := by
    let i := ix x
    obtain ⟨W₀, hW₀o, hxW₀, hEq₀⟩ := (s i).isLocallyConstant' ⟨x.1, hix x⟩
    obtain ⟨O, hOo, rfl⟩ := isOpen_induced_iff.mp hW₀o
    let W : Set U := (↑) ⁻¹' (O ∩ (V i : Set X))
    have hWo : IsOpen W := (hOo.inter (V i).isOpen).preimage continuous_subtype_val
    refine ⟨W, hWo, ⟨hxW₀, hix x⟩, fun y ⟨hyO, hyVi⟩ ↦ ?_⟩
    have hy1 : fFun y = (s i).toFun ⟨y.1, hyVi⟩ := hfAgree i ⟨y.1, hyVi⟩
    have hx1 : fFun x = (s i).toFun ⟨x.1, hix x⟩ := rfl
    rw [hy1, hx1]
    exact hEq₀ ⟨y.1, hyVi⟩ hyO
  let f : LocalCoeffSec H U :=
    { toFun := fFun
      isLocallyConstant' := hfLoc
      mem_subgroup' := fun x ↦ (s (ix x)).mem_subgroup' ⟨x.1, hix x⟩ }
  refine ⟨f, fun i ↦ ext fun y ↦ hfAgree i y, fun g hg ↦ ext fun x ↦ ?_⟩
  exact congrArg (fun t ↦ t.toFun ⟨x.1, hix x⟩) (hg (ix x))

end LocalCoeffSec

/-- Objects of the `A_H|_O`-torsor groupoid over `O : Opens X`: locally trivialized `1`-cocycles
indexed by points of `O`, living in `Type u` with definitional (`rfl`) restriction along `O' ≤ O`. -/
structure TorsorObj (H : X → AddSubgroup G) (O : Opens X) where
  /-- Local trivializing open neighborhood around each `x ∈ O`. -/
  nbhd : ∀ (x : X), x ∈ O → Opens X
  /-- Each `x ∈ O` belongs to `nbhd x hx`. -/
  mem_nbhd : ∀ (x : X) (hx : x ∈ O), x ∈ nbhd x hx
  /-- Transition `1`-cocycle `c(x, y) ∈ A_H(O ⊓ U_x ⊓ U_y)`. -/
  cocycle : ∀ (x : X) (hx : x ∈ O) (y : X) (hy : y ∈ O),
    LocalCoeffSec H (O ⊓ nbhd x hx ⊓ nbhd y hy)
  /-- `1`-cocycle identity `c(x, y) + c(y, z) = c(x, z)` on triple overlaps. -/
  cocycle_add : ∀ (x : X) (hx : x ∈ O) (y : X) (hy : y ∈ O) (z : X) (hz : z ∈ O)
    (p : X) (hpO : p ∈ O) (hpx : p ∈ nbhd x hx) (hpy : p ∈ nbhd y hy) (hpz : p ∈ nbhd z hz),
    (cocycle x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩ +
      (cocycle y hy z hz).toFun ⟨p, mem_inf₃ hpO hpy hpz⟩ =
      (cocycle x hx z hz).toFun ⟨p, mem_inf₃ hpO hpx hpz⟩

namespace TorsorObj

variable {H : X → AddSubgroup G}

theorem cocycle_self {O : Opens X} (P : TorsorObj H O) (x : X) (hx : x ∈ O)
    (p : X) (hpO : p ∈ O) (hpx : p ∈ P.nbhd x hx) :
    (P.cocycle x hx x hx).toFun ⟨p, mem_inf₃ hpO hpx hpx⟩ = 0 := by
  have h := P.cocycle_add x hx x hx x hx p hpO hpx hpx hpx
  exact (add_right_inj _).mp (h.trans (add_zero _).symm)

/-- Restriction of a torsor object along `O' ≤ O`, satisfying `res le_rfl P = P` (`rfl`) and
`res h₂ (res h₁ P) = res (h₂.trans h₁) P` (`rfl`). -/
@[expose]
def res {O' O : Opens X} (h : O' ≤ O) (P : TorsorObj H O) : TorsorObj H O' where
  nbhd x hx := P.nbhd x (h hx)
  mem_nbhd x hx := P.mem_nbhd x (h hx)
  cocycle x hx y hy :=
    (P.cocycle x (h hx) y (h hy)).res
      (inf_le_inf_right _ (inf_le_inf_right _ h))
  cocycle_add x hx y hy z hz p hpO hpx hpy hpz :=
    P.cocycle_add x (h hx) y (h hy) z (h hz) p (h hpO) hpx hpy hpz

/-- The trivial `A_H|_O`-torsor over `O : Opens X`. -/
@[expose]
def trivial (H : X → AddSubgroup G) (O : Opens X) : TorsorObj H O where
  nbhd _ _ := ⊤
  mem_nbhd x _ := Opens.mem_top x
  cocycle _ _ _ _ := LocalCoeffSec.zero H _
  cocycle_add _ _ _ _ _ _ _ _ _ _ _ := add_zero 0

end TorsorObj

/-- Equivariant morphisms (automatically isomorphisms) `P ⟶ Q` between `A_H|_O`-torsors over
`O : Opens X`. -/
structure TorsorHom {H : X → AddSubgroup G} {O : Opens X}
    (P Q : TorsorObj H O) where
  /-- Local difference data `d(x, y) ∈ A_H(O ⊓ U^P_x ⊓ U^Q_y)`. -/
  d : ∀ (x : X) (hx : x ∈ O) (y : X) (hy : y ∈ O),
    LocalCoeffSec H (O ⊓ P.nbhd x hx ⊓ Q.nbhd y hy)
  /-- Left cocycle compatibility with `P`. -/
  left_compat : ∀ (x : X) (hx : x ∈ O) (x' : X) (hx' : x' ∈ O) (y : X) (hy : y ∈ O)
    (p : X) (hpO : p ∈ O) (hpx : p ∈ P.nbhd x hx) (hpx' : p ∈ P.nbhd x' hx')
    (hpy : p ∈ Q.nbhd y hy),
    (P.cocycle x hx x' hx').toFun ⟨p, mem_inf₃ hpO hpx hpx'⟩ +
      (d x' hx' y hy).toFun ⟨p, mem_inf₃ hpO hpx' hpy⟩ =
      (d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩
  /-- Right cocycle compatibility with `Q`. -/
  right_compat : ∀ (x : X) (hx : x ∈ O) (y : X) (hy : y ∈ O) (y' : X) (hy' : y' ∈ O)
    (p : X) (hpO : p ∈ O) (hpx : p ∈ P.nbhd x hx) (hpy : p ∈ Q.nbhd y hy)
    (hpy' : p ∈ Q.nbhd y' hy'),
    (d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩ +
      (Q.cocycle y hy y' hy').toFun ⟨p, mem_inf₃ hpO hpy hpy'⟩ =
      (d x hx y' hy').toFun ⟨p, mem_inf₃ hpO hpx hpy'⟩

namespace TorsorHom

variable {H : X → AddSubgroup G}

@[ext]
theorem ext {O : Opens X} {P Q : TorsorObj H O} {φ ψ : TorsorHom P Q}
    (h : ∀ (x : X) (hx : x ∈ O) (y : X) (hy : y ∈ O), φ.d x hx y hy = ψ.d x hx y hy) :
    φ = ψ := by
  cases φ; cases ψ; simp only [mk.injEq]
  funext x hx y hy; exact h x hx y hy

/-- Identity morphism on `P : TorsorObj H O`. -/
@[expose]
def id {O : Opens X} (P : TorsorObj H O) : TorsorHom P P where
  d x hx y hy := P.cocycle x hx y hy
  left_compat := P.cocycle_add
  right_compat := P.cocycle_add

private theorem comp_glue_compat {O : Opens X} {P Q R : TorsorObj H O}
    (φ : TorsorHom P Q) (ψ : TorsorHom Q R)
    (x : X) (hx : x ∈ O) (z : X) (hz : z ∈ O) :
    let U : Opens X := O ⊓ P.nbhd x hx ⊓ R.nbhd z hz
    let V : O → Opens X := fun y ↦ U ⊓ Q.nbhd y.1 y.2
    let hL (y : O) : V y ≤ O ⊓ P.nbhd x hx ⊓ Q.nbhd y.1 y.2 :=
      fun _ hp ↦ mem_inf₃ hp.1.1.1 hp.1.1.2 hp.2
    let hR (y : O) : V y ≤ O ⊓ Q.nbhd y.1 y.2 ⊓ R.nbhd z hz :=
      fun _ hp ↦ mem_inf₃ hp.1.1.1 hp.2 hp.1.2
    ∀ (y₁ y₂ : O) (p : X) (h₁ : p ∈ V y₁) (h₂ : p ∈ V y₂),
      (LocalCoeffSec.add ((φ.d x hx y₁.1 y₁.2).res (hL y₁))
        ((ψ.d y₁.1 y₁.2 z hz).res (hR y₁))).toFun ⟨p, h₁⟩ =
      (LocalCoeffSec.add ((φ.d x hx y₂.1 y₂.2).res (hL y₂))
        ((ψ.d y₂.1 y₂.2 z hz).res (hR y₂))).toFun ⟨p, h₂⟩ := by
  intro U V hL hR y₁ y₂ p h₁ h₂
  change (φ.d x hx y₁.1 y₁.2).toFun ⟨p, mem_inf₃ h₁.1.1.1 h₁.1.1.2 h₁.2⟩ +
      (ψ.d y₁.1 y₁.2 z hz).toFun ⟨p, mem_inf₃ h₁.1.1.1 h₁.2 h₁.1.2⟩ =
    (φ.d x hx y₂.1 y₂.2).toFun ⟨p, mem_inf₃ h₂.1.1.1 h₂.1.1.2 h₂.2⟩ +
      (ψ.d y₂.1 y₂.2 z hz).toFun ⟨p, mem_inf₃ h₂.1.1.1 h₂.2 h₂.1.2⟩
  have hRc := φ.right_compat x hx y₁.1 y₁.2 y₂.1 y₂.2 p h₁.1.1.1 h₁.1.1.2 h₁.2 h₂.2
  have hLc := ψ.left_compat y₁.1 y₁.2 y₂.1 y₂.2 z hz p h₁.1.1.1 h₁.2 h₂.2 h₁.1.2
  rw [← hLc, ← add_assoc, hRc]

private def compSec {O : Opens X} {P Q R : TorsorObj H O}
    (φ : TorsorHom P Q) (ψ : TorsorHom Q R)
    (x : X) (hx : x ∈ O) (z : X) (hz : z ∈ O) :
    LocalCoeffSec H (O ⊓ P.nbhd x hx ⊓ R.nbhd z hz) :=
  (LocalCoeffSec.existsUnique_glue
    (U := O ⊓ P.nbhd x hx ⊓ R.nbhd z hz)
    (V := fun y : O ↦ (O ⊓ P.nbhd x hx ⊓ R.nbhd z hz) ⊓ Q.nbhd y.1 y.2)
    (fun _ ↦ inf_le_left)
    (fun q ↦ ⟨⟨q.1, q.2.1.1⟩, q.2, Q.mem_nbhd q.1 q.2.1.1⟩)
    (fun y ↦ LocalCoeffSec.add
      ((φ.d x hx y.1 y.2).res (fun _ hp ↦ mem_inf₃ hp.1.1.1 hp.1.1.2 hp.2))
      ((ψ.d y.1 y.2 z hz).res (fun _ hp ↦ mem_inf₃ hp.1.1.1 hp.2 hp.1.2)))
    (comp_glue_compat φ ψ x hx z hz)).choose

private theorem compSec_apply {O : Opens X} {P Q R : TorsorObj H O}
    (φ : TorsorHom P Q) (ψ : TorsorHom Q R)
    (x : X) (hx : x ∈ O) (y : X) (hy : y ∈ O) (z : X) (hz : z ∈ O)
    (p : X) (hpO : p ∈ O) (hpx : p ∈ P.nbhd x hx) (hpy : p ∈ Q.nbhd y hy)
    (hpz : p ∈ R.nbhd z hz) :
    (compSec φ ψ x hx z hz).toFun ⟨p, mem_inf₃ hpO hpx hpz⟩ =
      (φ.d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩ +
        (ψ.d y hy z hz).toFun ⟨p, mem_inf₃ hpO hpy hpz⟩ := by
  have hSpec := (LocalCoeffSec.existsUnique_glue
    (U := O ⊓ P.nbhd x hx ⊓ R.nbhd z hz)
    (V := fun y₀ : O ↦ (O ⊓ P.nbhd x hx ⊓ R.nbhd z hz) ⊓ Q.nbhd y₀.1 y₀.2)
    (fun _ ↦ inf_le_left)
    (fun q ↦ ⟨⟨q.1, q.2.1.1⟩, q.2, Q.mem_nbhd q.1 q.2.1.1⟩)
    (fun y₀ ↦ LocalCoeffSec.add
      ((φ.d x hx y₀.1 y₀.2).res (fun _ hp ↦ mem_inf₃ hp.1.1.1 hp.1.1.2 hp.2))
      ((ψ.d y₀.1 y₀.2 z hz).res (fun _ hp ↦ mem_inf₃ hp.1.1.1 hp.2 hp.1.2)))
    (comp_glue_compat φ ψ x hx z hz)).choose_spec.1 ⟨y, hy⟩
  have hMem : p ∈ (O ⊓ P.nbhd x hx ⊓ R.nbhd z hz) ⊓ Q.nbhd y hy :=
    ⟨mem_inf₃ hpO hpx hpz, hpy⟩
  exact congrArg (fun s ↦ s.toFun ⟨p, hMem⟩) hSpec

/-- Composition of torsor morphisms `φ : P ⟶ Q` and `ψ : Q ⟶ R` via sheaf gluing on `A_H`. -/
def comp {O : Opens X} {P Q R : TorsorObj H O}
    (φ : TorsorHom P Q) (ψ : TorsorHom Q R) : TorsorHom P R where
  d x hx z hz := compSec φ ψ x hx z hz
  left_compat x hx x' hx' z hz p hpO hpx hpx' hpz := by
    have hpy : p ∈ Q.nbhd p hpO := Q.mem_nbhd p hpO
    rw [compSec_apply φ ψ x' hx' p hpO z hz p hpO hpx' hpy hpz,
      compSec_apply φ ψ x hx p hpO z hz p hpO hpx hpy hpz,
      ← add_assoc, φ.left_compat x hx x' hx' p hpO p hpO hpx hpx' hpy]
  right_compat x hx z hz z' hz' p hpO hpx hpz hpz' := by
    have hpy : p ∈ Q.nbhd p hpO := Q.mem_nbhd p hpO
    rw [compSec_apply φ ψ x hx p hpO z hz p hpO hpx hpy hpz,
      compSec_apply φ ψ x hx p hpO z' hz' p hpO hpx hpy hpz',
      add_assoc, ψ.right_compat p hpO z hz z' hz' p hpO hpy hpz hpz']

theorem comp_apply {O : Opens X} {P Q R : TorsorObj H O}
    (φ : TorsorHom P Q) (ψ : TorsorHom Q R)
    (x : X) (hx : x ∈ O) (y : X) (hy : y ∈ O) (z : X) (hz : z ∈ O)
    (p : X) (hpO : p ∈ O) (hpx : p ∈ P.nbhd x hx) (hpy : p ∈ Q.nbhd y hy)
    (hpz : p ∈ R.nbhd z hz) :
    ((φ.comp ψ).d x hx z hz).toFun ⟨p, mem_inf₃ hpO hpx hpz⟩ =
      (φ.d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩ +
        (ψ.d y hy z hz).toFun ⟨p, mem_inf₃ hpO hpy hpz⟩ :=
  compSec_apply φ ψ x hx y hy z hz p hpO hpx hpy hpz

/-- Inverse of a torsor morphism `φ : P ⟶ Q`. -/
def inv {O : Opens X} {P Q : TorsorObj H O} (φ : TorsorHom P Q) : TorsorHom Q P where
  d y hy x hx :=
    (LocalCoeffSec.neg (φ.d x hx y hy)).res (fun _ hp ↦ mem_inf₃ hp.1.1 hp.2 hp.1.2)
  left_compat y hy y' hy' x hx p hpO hpy hpy' hpx := by
    change (Q.cocycle y hy y' hy').toFun ⟨p, mem_inf₃ hpO hpy hpy'⟩ +
        -(φ.d x hx y' hy').toFun ⟨p, mem_inf₃ hpO hpx hpy'⟩ =
      -(φ.d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩
    have hR := φ.right_compat x hx y hy y' hy' p hpO hpx hpy hpy'
    rw [← hR]
    abel
  right_compat y hy x hx x' hx' p hpO hpy hpx hpx' := by
    change -(φ.d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩ +
        (P.cocycle x hx x' hx').toFun ⟨p, mem_inf₃ hpO hpx hpx'⟩ =
      -(φ.d x' hx' y hy).toFun ⟨p, mem_inf₃ hpO hpx' hpy⟩
    have hL := φ.left_compat x hx x' hx' y hy p hpO hpx hpx' hpy
    rw [← hL]
    abel

/-- Restriction of a torsor morphism along `O' ≤ O`, satisfying `res le_rfl φ = φ` (`rfl`) and
`res h₂ (res h₁ φ) = res (h₂.trans h₁) φ` (`rfl`). -/
@[expose]
def res {O' O : Opens X} (h : O' ≤ O) {P Q : TorsorObj H O} (φ : TorsorHom P Q) :
    TorsorHom (P.res h) (Q.res h) where
  d x hx y hy :=
    (φ.d x (h hx) y (h hy)).res (inf_le_inf_right _ (inf_le_inf_right _ h))
  left_compat x hx x' hx' y hy p hpO hpx hpx' hpy :=
    φ.left_compat x (h hx) x' (h hx') y (h hy) p (h hpO) hpx hpx' hpy
  right_compat x hx y hy y' hy' p hpO hpx hpy hpy' :=
    φ.right_compat x (h hx) y (h hy) y' (h hy') p (h hpO) hpx hpy hpy'

theorem id_comp {O : Opens X} {P Q : TorsorObj H O} (φ : TorsorHom P Q) :
    (id P).comp φ = φ := by
  apply ext; intro x hx y hy; apply LocalCoeffSec.ext; rintro ⟨p, hp⟩
  have hpO : p ∈ O := hp.1.1
  have hpx : p ∈ P.nbhd x hx := hp.1.2
  have hpy : p ∈ Q.nbhd y hy := hp.2
  change (((id P).comp φ).d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩ =
    (φ.d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩
  rw [comp_apply (id P) φ x hx x hx y hy p hpO hpx hpx hpy]
  change (P.cocycle x hx x hx).toFun ⟨p, mem_inf₃ hpO hpx hpx⟩ +
      (φ.d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩ = _
  rw [P.cocycle_self x hx p hpO hpx, zero_add]

theorem comp_id {O : Opens X} {P Q : TorsorObj H O} (φ : TorsorHom P Q) :
    φ.comp (id Q) = φ := by
  apply ext; intro x hx y hy; apply LocalCoeffSec.ext; rintro ⟨p, hp⟩
  have hpO : p ∈ O := hp.1.1
  have hpx : p ∈ P.nbhd x hx := hp.1.2
  have hpy : p ∈ Q.nbhd y hy := hp.2
  change ((φ.comp (id Q)).d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩ =
    (φ.d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩
  rw [comp_apply φ (id Q) x hx y hy y hy p hpO hpx hpy hpy]
  change (φ.d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩ +
      (Q.cocycle y hy y hy).toFun ⟨p, mem_inf₃ hpO hpy hpy⟩ = _
  rw [Q.cocycle_self y hy p hpO hpy, add_zero]

theorem comp_assoc {O : Opens X} {P Q R S : TorsorObj H O}
    (φ : TorsorHom P Q) (ψ : TorsorHom Q R) (χ : TorsorHom R S) :
    (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := by
  apply ext; intro x hx w hw; apply LocalCoeffSec.ext; rintro ⟨p, hp⟩
  have hpO : p ∈ O := hp.1.1
  have hpx : p ∈ P.nbhd x hx := hp.1.2
  have hpw : p ∈ S.nbhd w hw := hp.2
  have hpy : p ∈ Q.nbhd p hpO := Q.mem_nbhd p hpO
  have hpz : p ∈ R.nbhd p hpO := R.mem_nbhd p hpO
  change (((φ.comp ψ).comp χ).d x hx w hw).toFun ⟨p, mem_inf₃ hpO hpx hpw⟩ =
    ((φ.comp (ψ.comp χ)).d x hx w hw).toFun ⟨p, mem_inf₃ hpO hpx hpw⟩
  rw [comp_apply (φ.comp ψ) χ x hx p hpO w hw p hpO hpx hpz hpw,
    comp_apply φ ψ x hx p hpO p hpO p hpO hpx hpy hpz,
    comp_apply φ (ψ.comp χ) x hx p hpO w hw p hpO hpx hpy hpw,
    comp_apply ψ χ p hpO p hpO w hw p hpO hpy hpz hpw, add_assoc]

theorem inv_comp {O : Opens X} {P Q : TorsorObj H O} (φ : TorsorHom P Q) :
    (inv φ).comp φ = id Q := by
  apply ext; intro y₁ hy₁ y₂ hy₂; apply LocalCoeffSec.ext; rintro ⟨p, hp⟩
  have hpO : p ∈ O := hp.1.1
  have hpy₁ : p ∈ Q.nbhd y₁ hy₁ := hp.1.2
  have hpy₂ : p ∈ Q.nbhd y₂ hy₂ := hp.2
  have hpx : p ∈ P.nbhd p hpO := P.mem_nbhd p hpO
  change (((inv φ).comp φ).d y₁ hy₁ y₂ hy₂).toFun ⟨p, mem_inf₃ hpO hpy₁ hpy₂⟩ =
    (Q.cocycle y₁ hy₁ y₂ hy₂).toFun ⟨p, mem_inf₃ hpO hpy₁ hpy₂⟩
  rw [comp_apply (inv φ) φ y₁ hy₁ p hpO y₂ hy₂ p hpO hpy₁ hpx hpy₂]
  change -(φ.d p hpO y₁ hy₁).toFun ⟨p, mem_inf₃ hpO hpx hpy₁⟩ +
      (φ.d p hpO y₂ hy₂).toFun ⟨p, mem_inf₃ hpO hpx hpy₂⟩ =
    (Q.cocycle y₁ hy₁ y₂ hy₂).toFun ⟨p, mem_inf₃ hpO hpy₁ hpy₂⟩
  rw [← φ.right_compat p hpO y₁ hy₁ y₂ hy₂ p hpO hpx hpy₁ hpy₂, neg_add_cancel_left]

theorem comp_inv {O : Opens X} {P Q : TorsorObj H O} (φ : TorsorHom P Q) :
    φ.comp (inv φ) = id P := by
  apply ext; intro x₁ hx₁ x₂ hx₂; apply LocalCoeffSec.ext; rintro ⟨p, hp⟩
  have hpO : p ∈ O := hp.1.1
  have hpx₁ : p ∈ P.nbhd x₁ hx₁ := hp.1.2
  have hpx₂ : p ∈ P.nbhd x₂ hx₂ := hp.2
  have hpy : p ∈ Q.nbhd p hpO := Q.mem_nbhd p hpO
  change ((φ.comp (inv φ)).d x₁ hx₁ x₂ hx₂).toFun ⟨p, mem_inf₃ hpO hpx₁ hpx₂⟩ =
    (P.cocycle x₁ hx₁ x₂ hx₂).toFun ⟨p, mem_inf₃ hpO hpx₁ hpx₂⟩
  rw [comp_apply φ (inv φ) x₁ hx₁ p hpO x₂ hx₂ p hpO hpx₁ hpy hpx₂]
  change (φ.d x₁ hx₁ p hpO).toFun ⟨p, mem_inf₃ hpO hpx₁ hpy⟩ +
      -(φ.d x₂ hx₂ p hpO).toFun ⟨p, mem_inf₃ hpO hpx₂ hpy⟩ =
    (P.cocycle x₁ hx₁ x₂ hx₂).toFun ⟨p, mem_inf₃ hpO hpx₁ hpx₂⟩
  rw [← φ.left_compat x₁ hx₁ x₂ hx₂ p hpO p hpO hpx₁ hpx₂ hpy, add_neg_cancel_right]

theorem res_comp {O' O : Opens X} (h : O' ≤ O) {P Q R : TorsorObj H O}
    (φ : TorsorHom P Q) (ψ : TorsorHom Q R) :
    (φ.comp ψ).res h = (φ.res h).comp (ψ.res h) := by
  apply ext; intro x hx z hz; apply LocalCoeffSec.ext; rintro ⟨p, hp⟩
  have hpO' : p ∈ O' := hp.1.1
  have hpx : p ∈ P.nbhd x (h hx) := hp.1.2
  have hpz : p ∈ R.nbhd z (h hz) := hp.2
  have hpO : p ∈ O := h hpO'
  have hpy : p ∈ Q.nbhd p hpO := Q.mem_nbhd p hpO
  change ((φ.comp ψ).d x (h hx) z (h hz)).toFun ⟨p, mem_inf₃ hpO hpx hpz⟩ =
    (((φ.res h).comp (ψ.res h)).d x hx z hz).toFun ⟨p, mem_inf₃ hpO' hpx hpz⟩
  rw [comp_apply φ ψ x (h hx) p hpO z (h hz) p hpO hpx hpy hpz,
    comp_apply (φ.res h) (ψ.res h) x hx p hpO' z hz p hpO' hpx hpy hpz]
  rfl

/-- Local trivialization morphism `trivial H W ⟶ P.res hWO` over any open `W ≤ O ⊓ P.nbhd x₀ hx₀`. -/
def localTrivialization {O W : Opens X} (P : TorsorObj H O) (hWO : W ≤ O)
    (x₀ : X) (hx₀ : x₀ ∈ O) (hW : W ≤ P.nbhd x₀ hx₀) :
    TorsorHom (TorsorObj.trivial H W) (P.res hWO) where
  d _ _ y hy :=
    (P.cocycle x₀ hx₀ y (hWO hy)).res
      (fun _ hp ↦ mem_inf₃ (hWO hp.1.1) (hW hp.1.1) hp.2)
  left_compat _ _ _ _ _ _ _ _ _ _ _ := zero_add _
  right_compat _ _ y hy y' hy' p hpW _ hpy hpy' :=
    P.cocycle_add x₀ hx₀ y (hWO hy) y' (hWO hy') p (hWO hpW) (hW hpW) hpy hpy'

end TorsorHom

/-- Groupoid structure on `TorsorObj H O` (registered locally rather than as a global instance). -/
@[instance_reducible]
def torsorGroupoid (H : X → AddSubgroup G) (O : Opens X) :
    Groupoid (TorsorObj H O) where
  Hom P Q := TorsorHom P Q
  id P := TorsorHom.id P
  comp φ ψ := φ.comp ψ
  id_comp := TorsorHom.id_comp
  comp_id := TorsorHom.comp_id
  assoc := TorsorHom.comp_assoc
  inv φ := φ.inv
  inv_comp := TorsorHom.inv_comp
  comp_inv := TorsorHom.comp_inv

attribute [local instance] torsorGroupoid

/-- Strict restriction functor `TorsorObj H O ⥤ TorsorObj H O'` for `O' ≤ O`. -/
def torsorResFunctor (H : X → AddSubgroup G) {O' O : Opens X} (h : O' ≤ O) :
    TorsorObj H O ⥤ TorsorObj H O' where
  obj P := P.res h
  map φ := φ.res h
  map_id _ := rfl
  map_comp φ ψ := TorsorHom.res_comp h φ ψ

/-- Strict presheaf of `1`-groupoids `(Opens X)ᵒᵖ ⥤ Cat.{u, u}` sending `O` to the groupoid of
`A_H|_O`-torsors. -/
def torsorStackFunctor (H : X → AddSubgroup G) : (Opens X)ᵒᵖ ⥤ Cat.{u, u} where
  obj O := Cat.of (TorsorObj H O.unop)
  map f := (torsorResFunctor H (leOfHom f.unop)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The classifying stack `F(O) = nerve (TorsorObj H O) : (Opens X)ᵒᵖ ⥤ SSet.{u}`. -/
@[expose]
def classifyingStack (H : X → AddSubgroup G) : (Opens X)ᵒᵖ ⥤ SSet.{u} :=
  torsorStackFunctor H ⋙ nerveFunctor

theorem isGroupoid_torsorStackFunctor_obj (H : X → AddSubgroup G) (O : (Opens X)ᵒᵖ) :
    IsGroupoid ((torsorStackFunctor H).obj O) :=
  { all_isIso := fun (φ : TorsorHom _ _) ↦ ⟨⟨φ.inv, φ.comp_inv, φ.inv_comp⟩⟩ }

theorem kanComplex_classifyingStack (H : X → AddSubgroup G) (O : (Opens X)ᵒᵖ) :
    ((classifyingStack H).obj O).KanComplex := by
  have := isGroupoid_torsorStackFunctor_obj H O
  exact kanComplex_nerve_of_isGroupoid ((torsorStackFunctor H).obj O)

/-! #### Descent categories and open-cover stack property -/

/-- Category of descent data for `TorsorObj H` over a subset `S : Set (Opens X)`. -/
private structure SieveSectionObj (H : X → AddSubgroup G) (S : Set (Opens X)) where
  P : ∀ (V : Opens X), V ∈ S → TorsorObj H V
  tr : ∀ {W V : Opens X} (hW : W ∈ S) (hV : V ∈ S) (hle : W ≤ V),
    TorsorHom ((P V hV).res hle) (P W hW)
  tr_id : ∀ (V : Opens X) (hV : V ∈ S), tr hV hV le_rfl = TorsorHom.id (P V hV)
  tr_comp : ∀ {Z W V : Opens X} (hZ : Z ∈ S) (hW : W ∈ S) (hV : V ∈ S)
    (hZW : Z ≤ W) (hWV : W ≤ V),
    ((tr hW hV hWV).res hZW).comp (tr hZ hW hZW) = tr hZ hV (hZW.trans hWV)

private theorem SieveSectionObj.ext {H : X → AddSubgroup G} {S : Set (Opens X)}
    {A B : SieveSectionObj H S} (hP : A.P = B.P)
    (htr : ∀ {W V : Opens X} (hW : W ∈ S) (hV : V ∈ S) (hle : W ≤ V),
      HEq (A.tr hW hV hle) (B.tr hW hV hle)) : A = B := by
  cases A with
  | mk P₁ tr₁ _ _ =>
    cases B with
    | mk P₂ tr₂ _ _ =>
      dsimp only at hP htr
      subst hP
      have : @tr₁ = @tr₂ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
        funext fun _ ↦ funext fun _ ↦ eq_of_heq (htr _ _ _)
      subst this
      rfl

private structure SieveSectionHom {H : X → AddSubgroup G} {S : Set (Opens X)}
    (D₁ D₂ : SieveSectionObj H S) where
  app : ∀ (V : Opens X) (hV : V ∈ S), TorsorHom (D₁.P V hV) (D₂.P V hV)
  naturality : ∀ {W V : Opens X} (hW : W ∈ S) (hV : V ∈ S) (hle : W ≤ V),
    ((app V hV).res hle).comp (D₂.tr hW hV hle) =
      (D₁.tr hW hV hle).comp (app W hW)

private theorem SieveSectionHom.ext {H : X → AddSubgroup G} {S : Set (Opens X)}
    {D₁ D₂ : SieveSectionObj H S} {α β : SieveSectionHom D₁ D₂}
    (h : ∀ V hV, α.app V hV = β.app V hV) : α = β := by
  cases α; cases β; simp only [SieveSectionHom.mk.injEq]; funext V hV; exact h V hV

@[instance_reducible]
private def sieveSectionCategory (H : X → AddSubgroup G) (S : Set (Opens X)) :
    SmallCategory (SieveSectionObj H S) where
  Hom D₁ D₂ := SieveSectionHom D₁ D₂
  id D :=
    { app := fun V hV ↦ TorsorHom.id (D.P V hV)
      naturality := fun {W V} hW hV hle ↦ by
        change (TorsorHom.id ((D.P V hV).res hle)).comp (D.tr hW hV hle) =
          (D.tr hW hV hle).comp (TorsorHom.id (D.P W hW))
        rw [TorsorHom.id_comp, TorsorHom.comp_id] }
  comp α β :=
    { app := fun V hV ↦ (α.app V hV).comp (β.app V hV)
      naturality := fun {W V} hW hV hle ↦ by
        rw [TorsorHom.res_comp, TorsorHom.comp_assoc, β.naturality hW hV hle,
          ← TorsorHom.comp_assoc, α.naturality hW hV hle, TorsorHom.comp_assoc] }
  id_comp _ := SieveSectionHom.ext fun _ _ ↦ TorsorHom.id_comp _
  comp_id _ := SieveSectionHom.ext fun _ _ ↦ TorsorHom.comp_id _
  assoc _ _ _ := SieveSectionHom.ext fun _ _ ↦ TorsorHom.comp_assoc _ _ _

attribute [local instance] sieveSectionCategory

private def restrictSieveSection (H : X → AddSubgroup G) {S T : Set (Opens X)} (h : S ⊆ T) :
    SieveSectionObj H T ⥤ SieveSectionObj H S where
  obj D :=
    { P := fun V hV ↦ D.P V (h hV)
      tr := fun hW hV hle ↦ D.tr (h hW) (h hV) hle
      tr_id := fun V hV ↦ D.tr_id V (h hV)
      tr_comp := fun hZ hW hV hZW hWV ↦ D.tr_comp (h hZ) (h hW) (h hV) hZW hWV }
  map α :=
    { app := fun V hV ↦ α.app V (h hV)
      naturality := fun hW hV hle ↦ α.naturality (h hW) (h hV) hle }
  map_id _ := rfl
  map_comp _ _ := rfl

private def constSieveSection (H : X → AddSubgroup G) (U : Opens X) :
    TorsorObj H U ⥤ SieveSectionObj H (Set.Iic U) where
  obj P :=
    { P := fun _ hV ↦ P.res (Set.mem_Iic.mp hV)
      tr := fun _ _ _ ↦ TorsorHom.id _
      tr_id := fun _ _ ↦ rfl
      tr_comp := fun _ _ _ _ _ ↦ TorsorHom.id_comp _ }
  map φ :=
    { app := fun _ hV ↦ φ.res (Set.mem_Iic.mp hV)
      naturality := fun _ _ _ ↦ (TorsorHom.comp_id _).trans (TorsorHom.id_comp _).symm }
  map_id _ := rfl
  map_comp φ ψ := SieveSectionHom.ext fun _ hV ↦ TorsorHom.res_comp (Set.mem_Iic.mp hV) φ ψ

private def evalTopSieveSection (H : X → AddSubgroup G) (U : Opens X) :
    SieveSectionObj H (Set.Iic U) ⥤ TorsorObj H U where
  obj D := D.P U (Set.mem_Iic.mpr le_rfl)
  map α := α.app U (Set.mem_Iic.mpr le_rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem isEquivalence_constSieveSection (H : X → AddSubgroup G) (U : Opens X) :
    (constSieveSection H U).IsEquivalence := by
  have hUU : U ∈ Set.Iic U := Set.mem_Iic.mpr le_rfl
  let e : TorsorObj H U ≌ SieveSectionObj H (Set.Iic U) :=
    CategoryTheory.Equivalence.mk (constSieveSection H U) (evalTopSieveSection H U)
      (Iso.refl _)
      (NatIso.ofComponents
        (fun D ↦
          { hom :=
              ({ app := fun V hV ↦ D.tr hV hUU (Set.mem_Iic.mp hV)
                 naturality := fun {W V} hW hV hle ↦
                   (D.tr_comp hW hV hUU hle (Set.mem_Iic.mp hV)).trans
                     (TorsorHom.id_comp _).symm } :
                SieveSectionHom ((evalTopSieveSection H U ⋙ constSieveSection H U).obj D) D)
            inv :=
              ({ app := fun V hV ↦ (D.tr hV hUU (Set.mem_Iic.mp hV)).inv
                 naturality := fun {W V} hW hV hle ↦ by
                   have htr := D.tr_comp hW hV hUU hle (Set.mem_Iic.mp hV)
                   change (((D.tr hV hUU (Set.mem_Iic.mp hV)).inv).res hle).comp
                       (TorsorHom.id _) =
                     (D.tr hW hV hle).comp ((D.tr hW hUU (Set.mem_Iic.mp hW)).inv)
                   erw [TorsorHom.comp_id]
                   have h1 : (((D.tr hV hUU (Set.mem_Iic.mp hV)).inv).res hle).comp
                       (((D.tr hV hUU (Set.mem_Iic.mp hV)).res hle).comp (D.tr hW hV hle)) =
                       D.tr hW hV hle := by
                     erw [← TorsorHom.comp_assoc]
                     have hInv : ((D.tr hV hUU (Set.mem_Iic.mp hV)).inv.res hle).comp
                         ((D.tr hV hUU (Set.mem_Iic.mp hV)).res hle) = TorsorHom.id _ := by
                       erw [← TorsorHom.res_comp, TorsorHom.inv_comp]; rfl
                     erw [hInv, TorsorHom.id_comp]
                   rw [htr] at h1
                   have h2 := congrArg
                     (fun t ↦ t.comp ((D.tr hW hUU (Set.mem_Iic.mp hW)).inv)) h1
                   erw [TorsorHom.comp_assoc, TorsorHom.comp_inv, TorsorHom.comp_id] at h2
                   exact h2 } :
                SieveSectionHom D ((evalTopSieveSection H U ⋙ constSieveSection H U).obj D))
            hom_inv_id := SieveSectionHom.ext fun _ _ ↦ TorsorHom.comp_inv _
            inv_hom_id := SieveSectionHom.ext fun _ _ ↦ TorsorHom.inv_comp _ })
        (fun {_ _} (α : SieveSectionHom _ _) ↦
          SieveSectionHom.ext fun _ hV ↦ α.naturality hV hUU (Set.mem_Iic.mp hV)))
  exact e.isEquivalence_functor

/-- Effective open-cover descent for `TorsorObj H`: for any open covering sieve `S` of `U`,
`TorsorObj H U ⥤ SieveSectionObj H S` is an equivalence of categories. -/
private theorem isEquivalence_toSieveSection (H : X → AddSubgroup G) {U : Opens X}
    {S : Set (Opens X)} (hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U)
    (hCov : (U : Set X) ⊆ ⋃ V ∈ S, (V : Set X)) :
    (constSieveSection H U ⋙
      restrictSieveSection H (fun V hV ↦ Set.mem_Iic.mpr (hU V hV))).IsEquivalence := by
  let Φ : TorsorObj H U ⥤ SieveSectionObj H S :=
    constSieveSection H U ⋙
      restrictSieveSection H (fun V hV ↦ Set.mem_Iic.mpr (hU V hV))
  have hFaithful : Φ.Faithful := by
    refine ⟨fun {P Q} (φ₁ φ₂ : TorsorHom P Q) hEq ↦ ?_⟩
    apply TorsorHom.ext; intro x hx y hy; apply LocalCoeffSec.ext; rintro ⟨p, hp⟩
    have hpO : p ∈ U := hp.1.1
    have hpx : p ∈ P.nbhd x hx := hp.1.2
    have hpy : p ∈ Q.nbhd y hy := hp.2
    obtain ⟨V, hVS, hpV⟩ := Set.mem_iUnion₂.mp (hCov hpO)
    have hpPx : p ∈ P.nbhd p hpO := P.mem_nbhd p hpO
    have hpQy : p ∈ Q.nbhd p hpO := Q.mem_nbhd p hpO
    have hV_eq := congrArg (fun (α : SieveSectionHom (Φ.obj P) (Φ.obj Q)) ↦
      (α.app V hVS).d p hpV p hpV) hEq
    have hVal : (φ₁.d p hpO p hpO).toFun ⟨p, mem_inf₃ hpO hpPx hpQy⟩ =
        (φ₂.d p hpO p hpO).toFun ⟨p, mem_inf₃ hpO hpPx hpQy⟩ :=
      congrArg (fun s ↦ s.toFun ⟨p, mem_inf₃ hpV hpPx hpQy⟩) hV_eq
    have hRel (φ : TorsorHom P Q) :
        (φ.d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩ =
          (P.cocycle x hx p hpO).toFun ⟨p, mem_inf₃ hpO hpx hpPx⟩ +
            ((φ.d p hpO p hpO).toFun ⟨p, mem_inf₃ hpO hpPx hpQy⟩ +
              (Q.cocycle p hpO y hy).toFun ⟨p, mem_inf₃ hpO hpQy hpy⟩) := by
      rw [φ.right_compat p hpO p hpO y hy p hpO hpPx hpQy hpy,
        φ.left_compat x hx p hpO y hy p hpO hpx hpPx hpy]
    change (φ₁.d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩ =
      (φ₂.d x hx y hy).toFun ⟨p, mem_inf₃ hpO hpx hpy⟩
    rw [hRel φ₁, hRel φ₂, hVal]
  have hFull : Φ.Full := by
    refine ⟨fun {P Q} (α : SieveSectionHom (Φ.obj P) (Φ.obj Q)) ↦ ?_⟩
    let Idx : Type u := Σ (V : { V : Opens X // V ∈ S }), (V.1 : Set X)
    let Wα (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U) (i : Idx) : Opens X :=
      (U ⊓ P.nbhd x hx ⊓ Q.nbhd y hy) ⊓
        (i.1.1 ⊓ P.nbhd i.2.1 (hU i.1.1 i.1.2 i.2.2) ⊓ Q.nbhd i.2.1 (hU i.1.1 i.1.2 i.2.2))
    let locSec (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U) (i : Idx) :
        LocalCoeffSec H (Wα x hx y hy i) :=
      let hqU : i.2.1 ∈ U := hU i.1.1 i.1.2 i.2.2
      LocalCoeffSec.add
        ((P.cocycle x hx i.2.1 hqU).res
          (fun _ hp ↦ mem_inf₃ hp.1.1.1 hp.1.1.2 hp.2.1.2))
        (LocalCoeffSec.add
          (((α.app i.1.1 i.1.2).d i.2.1 i.2.2 i.2.1 i.2.2).res
            (fun _ hp ↦ hp.2))
          ((Q.cocycle i.2.1 hqU y hy).res
            (fun _ hp ↦ mem_inf₃ hp.1.1.1 hp.2.2 hp.1.2)))
    have hCompatAll (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U)
        (i j : Idx) (p : X) (hi : p ∈ Wα x hx y hy i) (hj : p ∈ Wα x hx y hy j) :
        (locSec x hx y hy i).toFun ⟨p, hi⟩ = (locSec x hx y hy j).toFun ⟨p, hj⟩ := by
      have hpU : p ∈ U := hi.1.1.1
      have hpVi : p ∈ i.1.1 := hi.2.1.1
      have hpVj : p ∈ j.1.1 := hj.2.1.1
      let Vij : Opens X := i.1.1 ⊓ j.1.1
      have hVijS : Vij ∈ S := hS (inf_le_left : Vij ≤ i.1.1) i.1.2
      have hpVij : p ∈ Vij := ⟨hpVi, hpVj⟩
      have hpP : p ∈ P.nbhd p hpU := P.mem_nbhd p hpU
      have hpQ : p ∈ Q.nbhd p hpU := Q.mem_nbhd p hpU
      have hStep (k : Idx) (hk : p ∈ Wα x hx y hy k) (hVijLe : Vij ≤ k.1.1) :
          (locSec x hx y hy k).toFun ⟨p, hk⟩ =
            (P.cocycle x hx p hpU).toFun ⟨p, mem_inf₃ hpU hk.1.1.2 hpP⟩ +
              (((α.app Vij hVijS).d p hpVij p hpVij).toFun ⟨p, mem_inf₃ hpVij hpP hpQ⟩ +
                (Q.cocycle p hpU y hy).toFun ⟨p, mem_inf₃ hpU hpQ hk.1.2⟩) := by
        let hqU : k.2.1 ∈ U := hU k.1.1 k.1.2 k.2.2
        have hpVk : p ∈ k.1.1 := hVijLe hpVij
        have hNat := α.naturality hVijS k.1.2 hVijLe
        have hNatD : ((α.app k.1.1 k.1.2).d p hpVk p hpVk).toFun ⟨p, mem_inf₃ hpVk hpP hpQ⟩ =
            ((α.app Vij hVijS).d p hpVij p hpVij).toFun ⟨p, mem_inf₃ hpVij hpP hpQ⟩ := by
          have h1 := congrArg (fun φ ↦ (φ.d p hpVij p hpVij).toFun ⟨p, mem_inf₃ hpVij hpP hpQ⟩) hNat
          change ((((α.app k.1.1 k.1.2).res hVijLe).comp (TorsorHom.id _)).d p hpVij p hpVij).toFun _ =
            (((TorsorHom.id _).comp (α.app Vij hVijS)).d p hpVij p hpVij).toFun _ at h1
          rwa [TorsorHom.comp_id, TorsorHom.id_comp] at h1
        have hαL := (α.app k.1.1 k.1.2).left_compat k.2.1 k.2.2 p hpVk p hpVk
          p hpVk hk.2.1.2 hpP hpQ
        have hαR := (α.app k.1.1 k.1.2).right_compat k.2.1 k.2.2 k.2.1 k.2.2 p hpVk
          p hpVk hk.2.1.2 hk.2.2 hpQ
        change (P.cocycle x hx k.2.1 hqU).toFun ⟨p, mem_inf₃ hpU hk.1.1.2 hk.2.1.2⟩ +
            (((α.app k.1.1 k.1.2).d k.2.1 k.2.2 k.2.1 k.2.2).toFun
              ⟨p, mem_inf₃ hpVk hk.2.1.2 hk.2.2⟩ +
            (Q.cocycle k.2.1 hqU y hy).toFun ⟨p, mem_inf₃ hpU hk.2.2 hk.1.2⟩) = _
        have hMid : ((α.app k.1.1 k.1.2).d k.2.1 k.2.2 k.2.1 k.2.2).toFun
              ⟨p, mem_inf₃ hpVk hk.2.1.2 hk.2.2⟩ +
            (Q.cocycle k.2.1 hqU y hy).toFun ⟨p, mem_inf₃ hpU hk.2.2 hk.1.2⟩ =
            (P.cocycle k.2.1 hqU p hpU).toFun ⟨p, mem_inf₃ hpU hk.2.1.2 hpP⟩ +
              (((α.app Vij hVijS).d p hpVij p hpVij).toFun ⟨p, mem_inf₃ hpVij hpP hpQ⟩ +
                (Q.cocycle p hpU y hy).toFun ⟨p, mem_inf₃ hpU hpQ hk.1.2⟩) := by
          have hQadd := Q.cocycle_add k.2.1 hqU p hpU y hy p hpU hk.2.2 hpQ hk.1.2
          erw [← hQadd, ← add_assoc, hαR, ← hαL, hNatD, add_assoc]; rfl
        rw [hMid, ← add_assoc, P.cocycle_add x hx k.2.1 hqU p hpU p hpU hk.1.1.2 hk.2.1.2 hpP]
      rw [hStep i hi inf_le_left, hStep j hj inf_le_right]
    have hWCov (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U)
        (p : (U ⊓ P.nbhd x hx ⊓ Q.nbhd y hy : Opens X)) :
        ∃ i : Idx, p.1 ∈ Wα x hx y hy i := by
      obtain ⟨V, hVS, hpV⟩ := Set.mem_iUnion₂.mp (hCov p.2.1.1)
      exact ⟨⟨⟨V, hVS⟩, ⟨p.1, hpV⟩⟩, p.2,
        mem_inf₃ hpV (P.mem_nbhd p.1 p.2.1.1) (Q.mem_nbhd p.1 p.2.1.1)⟩
    let φd (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U) :
        LocalCoeffSec H (U ⊓ P.nbhd x hx ⊓ Q.nbhd y hy) :=
      (LocalCoeffSec.existsUnique_glue (Wα x hx y hy) (fun _ ↦ inf_le_left)
        (hWCov x hx y hy) (locSec x hx y hy) (hCompatAll x hx y hy)).choose
    have hφd_at (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ U)
        (V : Opens X) (hVS : V ∈ S) (p : X) (hpV : p ∈ V)
        (hpx : p ∈ P.nbhd x hx) (hpy : p ∈ Q.nbhd y hy) :
        (φd x hx y hy).toFun ⟨p, mem_inf₃ (hU V hVS hpV) hpx hpy⟩ =
          (P.cocycle x hx p (hU V hVS hpV)).toFun
              ⟨p, mem_inf₃ (hU V hVS hpV) hpx (P.mem_nbhd p _)⟩ +
            (((α.app V hVS).d p hpV p hpV).toFun
                ⟨p, mem_inf₃ hpV (P.mem_nbhd p _) (Q.mem_nbhd p _)⟩ +
              (Q.cocycle p (hU V hVS hpV) y hy).toFun
                ⟨p, mem_inf₃ (hU V hVS hpV) (Q.mem_nbhd p _) hpy⟩) := by
      let i : Idx := ⟨⟨V, hVS⟩, ⟨p, hpV⟩⟩
      have hSpec := (LocalCoeffSec.existsUnique_glue (Wα x hx y hy) (fun _ ↦ inf_le_left)
        (hWCov x hx y hy) (locSec x hx y hy) (hCompatAll x hx y hy)).choose_spec.1 i
      have hMem : p ∈ Wα x hx y hy i :=
        ⟨mem_inf₃ (hU V hVS hpV) hpx hpy,
          mem_inf₃ hpV (P.mem_nbhd p _) (Q.mem_nbhd p _)⟩
      exact congrArg (fun s ↦ s.toFun ⟨p, hMem⟩) hSpec
    let φ : TorsorHom P Q :=
      { d := φd
        left_compat := fun x hx x' hx' y hy p hpU hpx hpx' hpy ↦ by
          obtain ⟨V, hVS, hpV⟩ := Set.mem_iUnion₂.mp (hCov hpU)
          rw [hφd_at x' hx' y hy V hVS p hpV hpx' hpy,
            hφd_at x hx y hy V hVS p hpV hpx hpy, ← add_assoc,
            P.cocycle_add x hx x' hx' p hpU p hpU hpx hpx' (P.mem_nbhd p hpU)]
        right_compat := fun x hx y hy y' hy' p hpU hpx hpy hpy' ↦ by
          obtain ⟨V, hVS, hpV⟩ := Set.mem_iUnion₂.mp (hCov hpU)
          rw [hφd_at x hx y hy V hVS p hpV hpx hpy,
            hφd_at x hx y' hy' V hVS p hpV hpx hpy', add_assoc, add_assoc,
            Q.cocycle_add p hpU y hy y' hy' p hpU (Q.mem_nbhd p hpU) hpy hpy'] }
    refine ⟨φ, show Φ.map φ = α from SieveSectionHom.ext fun V hVS ↦ ?_⟩
    apply TorsorHom.ext; intro x hxV y hyV; apply LocalCoeffSec.ext; rintro ⟨p, hp⟩
    have hpV : p ∈ V := hp.1.1
    have hpx : p ∈ P.nbhd x (hU V hVS hxV) := hp.1.2
    have hpy : p ∈ Q.nbhd y (hU V hVS hyV) := hp.2
    change (φd x (hU V hVS hxV) y (hU V hVS hyV)).toFun
        ⟨p, mem_inf₃ (hU V hVS hpV) hpx hpy⟩ =
      ((α.app V hVS).d x hxV y hyV).toFun ⟨p, mem_inf₃ hpV hpx hpy⟩
    rw [hφd_at x (hU V hVS hxV) y (hU V hVS hyV) V hVS p hpV hpx hpy]
    have hR := (α.app V hVS).right_compat p hpV p hpV y hyV p hpV
      (P.mem_nbhd p _) (Q.mem_nbhd p _) hpy
    have hL := (α.app V hVS).left_compat x hxV p hpV y hyV p hpV
      hpx (P.mem_nbhd p _) hpy
    erw [hR, hL]
  have hEssSurj : Φ.EssSurj := by
    refine ⟨fun D ↦ ?_⟩
    classical
    have hPick : ∀ x ∈ U, ∃ V : Opens X, V ∈ S ∧ x ∈ V := fun x hx ↦
      let ⟨V, hVS, hxV⟩ := Set.mem_iUnion₂.mp (hCov hx)
      ⟨V, hVS, hxV⟩
    let Vof (x : X) (hx : x ∈ U) : Opens X := (hPick x hx).choose
    have hVofS (x : X) (hx : x ∈ U) : Vof x hx ∈ S := (hPick x hx).choose_spec.1
    have hxVof (x : X) (hx : x ∈ U) : x ∈ Vof x hx := (hPick x hx).choose_spec.2
    let W₀Type (Ω : Opens X) (V₁ : Opens X) (hV₁S : V₁ ∈ S) (x₁ : X) (hx₁ : x₁ ∈ V₁)
        (V₂ : Opens X) (hV₂S : V₂ ∈ S) (x₂ : X) (hx₂ : x₂ ∈ V₂) : Opens X :=
      Ω ⊓ (V₁ ⊓ (D.P V₁ hV₁S).nbhd x₁ hx₁) ⊓ (V₂ ⊓ (D.P V₂ hV₂S).nbhd x₂ hx₂)
    let WpFam (Ω : Opens X) (V₁ : Opens X) (hV₁S : V₁ ∈ S) (x₁ : X) (hx₁ : x₁ ∈ V₁)
        (V₂ : Opens X) (hV₂S : V₂ ∈ S) (x₂ : X) (hx₂ : x₂ ∈ V₂)
        (p : W₀Type Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂) : Opens X :=
      W₀Type Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂ ⊓
        ((D.P V₁ hV₁S).nbhd p.1 p.2.1.2.1 ⊓ (D.P V₂ hV₂S).nbhd p.1 p.2.2.1)
    let locTrans (Ω : Opens X) (V₁ : Opens X) (hV₁S : V₁ ∈ S) (x₁ : X) (hx₁ : x₁ ∈ V₁)
        (V₂ : Opens X) (hV₂S : V₂ ∈ S) (x₂ : X) (hx₂ : x₂ ∈ V₂)
        (p : W₀Type Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂) :
        LocalCoeffSec H (WpFam Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂ p) :=
      let hW₁₂S : V₁ ⊓ V₂ ∈ S := hS (inf_le_left : V₁ ⊓ V₂ ≤ V₁) hV₁S
      let ψ₁₂ := (D.tr hW₁₂S hV₁S inf_le_left).comp (D.tr hW₁₂S hV₂S inf_le_right).inv
      let hpW₁₂ : p.1 ∈ V₁ ⊓ V₂ := mem_inf₂ p.2.1.2.1 p.2.2.1
      LocalCoeffSec.add
        (((D.P V₁ hV₁S).cocycle x₁ hx₁ p.1 p.2.1.2.1).res
          (fun _ hq ↦ mem_inf₃ hq.1.1.2.1 hq.1.1.2.2 hq.2.1))
        (LocalCoeffSec.add
          ((ψ₁₂.d p.1 hpW₁₂ p.1 hpW₁₂).res
            (fun _ hq ↦ mem_inf₃ (mem_inf₂ hq.1.1.2.1 hq.1.2.1) hq.2.1 hq.2.2))
          (((D.P V₂ hV₂S).cocycle p.1 p.2.2.1 x₂ hx₂).res
            (fun _ hq ↦ mem_inf₃ hq.1.2.1 hq.2.2 hq.1.2.2)))
    have hCompatTrans (Ω : Opens X) (V₁ : Opens X) (hV₁S : V₁ ∈ S) (x₁ : X) (hx₁ : x₁ ∈ V₁)
        (V₂ : Opens X) (hV₂S : V₂ ∈ S) (x₂ : X) (hx₂ : x₂ ∈ V₂)
        (p₁ p₂ : W₀Type Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂) (q : X)
        (h₁ : q ∈ WpFam Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂ p₁)
        (h₂ : q ∈ WpFam Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂ p₂) :
        (locTrans Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂ p₁).toFun ⟨q, h₁⟩ =
          (locTrans Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂ p₂).toFun ⟨q, h₂⟩ := by
      let hW₁₂S : V₁ ⊓ V₂ ∈ S := hS (inf_le_left : V₁ ⊓ V₂ ≤ V₁) hV₁S
      let ψ₁₂ := (D.tr hW₁₂S hV₁S inf_le_left).comp (D.tr hW₁₂S hV₂S inf_le_right).inv
      have hqV₁ : q ∈ V₁ := h₁.1.1.2.1
      have hqV₂ : q ∈ V₂ := h₁.1.2.1
      have hp₁W : p₁.1 ∈ V₁ ⊓ V₂ := mem_inf₂ p₁.2.1.2.1 p₁.2.2.1
      have hp₂W : p₂.1 ∈ V₁ ⊓ V₂ := mem_inf₂ p₂.2.1.2.1 p₂.2.2.1
      have hqW : q ∈ V₁ ⊓ V₂ := mem_inf₂ hqV₁ hqV₂
      change ((D.P V₁ hV₁S).cocycle x₁ hx₁ p₁.1 p₁.2.1.2.1).toFun
          ⟨q, mem_inf₃ hqV₁ h₁.1.1.2.2 h₁.2.1⟩ +
        ((ψ₁₂.d p₁.1 hp₁W p₁.1 hp₁W).toFun ⟨q, mem_inf₃ hqW h₁.2.1 h₁.2.2⟩ +
          ((D.P V₂ hV₂S).cocycle p₁.1 p₁.2.2.1 x₂ hx₂).toFun
            ⟨q, mem_inf₃ hqV₂ h₁.2.2 h₁.1.2.2⟩) =
        ((D.P V₁ hV₁S).cocycle x₁ hx₁ p₂.1 p₂.2.1.2.1).toFun
          ⟨q, mem_inf₃ hqV₁ h₂.1.1.2.2 h₂.2.1⟩ +
        ((ψ₁₂.d p₂.1 hp₂W p₂.1 hp₂W).toFun ⟨q, mem_inf₃ hqW h₂.2.1 h₂.2.2⟩ +
          ((D.P V₂ hV₂S).cocycle p₂.1 p₂.2.2.1 x₂ hx₂).toFun
            ⟨q, mem_inf₃ hqV₂ h₂.2.2 h₂.1.2.2⟩)
      have hC₁ := (D.P V₁ hV₁S).cocycle_add x₁ hx₁ p₁.1 p₁.2.1.2.1 p₂.1 p₂.2.1.2.1
        q hqV₁ h₁.1.1.2.2 h₁.2.1 h₂.2.1
      have hψL := ψ₁₂.left_compat p₁.1 hp₁W p₂.1 hp₂W p₂.1 hp₂W q hqW h₁.2.1 h₂.2.1 h₂.2.2
      have hψR := ψ₁₂.right_compat p₁.1 hp₁W p₁.1 hp₁W p₂.1 hp₂W q hqW h₁.2.1 h₁.2.2 h₂.2.2
      have hC₂ := (D.P V₂ hV₂S).cocycle_add p₁.1 p₁.2.2.1 p₂.1 p₂.2.2.1 x₂ hx₂
        q hqV₂ h₁.2.2 h₂.2.2 h₁.1.2.2
      erw [← hC₁, add_assoc,
        ← add_assoc (((D.P V₁ hV₁S).cocycle p₁.1 p₁.2.1.2.1 p₂.1 p₂.2.1.2.1).toFun
          ⟨q, mem_inf₃ hqV₁ h₁.2.1 h₂.2.1⟩),
        hψL, ← hψR, add_assoc, hC₂]
    have hWpCov (Ω : Opens X) (V₁ : Opens X) (hV₁S : V₁ ∈ S) (x₁ : X) (hx₁ : x₁ ∈ V₁)
        (V₂ : Opens X) (hV₂S : V₂ ∈ S) (x₂ : X) (hx₂ : x₂ ∈ V₂)
        (q : W₀Type Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂) :
        ∃ p, q.1 ∈ WpFam Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂ p :=
      ⟨q, mem_inf₂ q.2
        (mem_inf₂ ((D.P V₁ hV₁S).mem_nbhd q.1 q.2.1.2.1)
          ((D.P V₂ hV₂S).mem_nbhd q.1 q.2.2.1))⟩
    let gluedTrans (Ω : Opens X) (V₁ : Opens X) (hV₁S : V₁ ∈ S) (x₁ : X) (hx₁ : x₁ ∈ V₁)
        (V₂ : Opens X) (hV₂S : V₂ ∈ S) (x₂ : X) (hx₂ : x₂ ∈ V₂) :
        LocalCoeffSec H (W₀Type Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂) :=
      (LocalCoeffSec.existsUnique_glue
        (WpFam Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂) (fun _ ↦ inf_le_left)
        (hWpCov Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂)
        (locTrans Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂)
        (hCompatTrans Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂)).choose
    have hGluedAt (Ω : Opens X) (V₁ : Opens X) (hV₁S : V₁ ∈ S) (x₁ : X) (hx₁ : x₁ ∈ V₁)
        (V₂ : Opens X) (hV₂S : V₂ ∈ S) (x₂ : X) (hx₂ : x₂ ∈ V₂)
        (q : X) (hqΩ : q ∈ Ω) (hqV₁ : q ∈ V₁) (hqx₁ : q ∈ (D.P V₁ hV₁S).nbhd x₁ hx₁)
        (hqV₂ : q ∈ V₂) (hqx₂ : q ∈ (D.P V₂ hV₂S).nbhd x₂ hx₂) :
        (gluedTrans Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂).toFun
            ⟨q, mem_inf₃ hqΩ (mem_inf₂ hqV₁ hqx₁) (mem_inf₂ hqV₂ hqx₂)⟩ =
          ((D.P V₁ hV₁S).cocycle x₁ hx₁ q hqV₁).toFun
              ⟨q, mem_inf₃ hqV₁ hqx₁ ((D.P V₁ hV₁S).mem_nbhd q hqV₁)⟩ +
            ((((D.tr (hS (inf_le_left : V₁ ⊓ V₂ ≤ V₁) hV₁S) hV₁S inf_le_left).comp
                (D.tr (hS (inf_le_left : V₁ ⊓ V₂ ≤ V₁) hV₁S) hV₂S inf_le_right).inv).d
                  q (mem_inf₂ hqV₁ hqV₂) q (mem_inf₂ hqV₁ hqV₂)).toFun
                    ⟨q, mem_inf₃ (mem_inf₂ hqV₁ hqV₂)
                      ((D.P V₁ hV₁S).mem_nbhd q hqV₁) ((D.P V₂ hV₂S).mem_nbhd q hqV₂)⟩ +
              ((D.P V₂ hV₂S).cocycle q hqV₂ x₂ hx₂).toFun
                ⟨q, mem_inf₃ hqV₂ ((D.P V₂ hV₂S).mem_nbhd q hqV₂) hqx₂⟩) := by
      let qPt : W₀Type Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂ :=
        ⟨q, mem_inf₃ hqΩ (mem_inf₂ hqV₁ hqx₁) (mem_inf₂ hqV₂ hqx₂)⟩
      have hSpec := (LocalCoeffSec.existsUnique_glue
        (WpFam Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂) (fun _ ↦ inf_le_left)
        (hWpCov Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂)
        (locTrans Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂)
        (hCompatTrans Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂)).choose_spec.1 qPt
      have hMem : q ∈ WpFam Ω V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂ qPt :=
        mem_inf₂ qPt.2
          (mem_inf₂ ((D.P V₁ hV₁S).mem_nbhd q hqV₁) ((D.P V₂ hV₂S).mem_nbhd q hqV₂))
      exact congrArg (fun s ↦ s.toFun ⟨q, hMem⟩) hSpec
    have hGluedAdd (Ω₁ Ω₂ Ω₃ : Opens X)
        (V₁ : Opens X) (hV₁S : V₁ ∈ S) (x₁ : X) (hx₁ : x₁ ∈ V₁)
        (V₂ : Opens X) (hV₂S : V₂ ∈ S) (x₂ : X) (hx₂ : x₂ ∈ V₂)
        (V₃ : Opens X) (hV₃S : V₃ ∈ S) (x₃ : X) (hx₃ : x₃ ∈ V₃)
        (q : X) (hq₁ : q ∈ Ω₁) (hq₂ : q ∈ Ω₂) (hq₃ : q ∈ Ω₃)
        (hqV₁ : q ∈ V₁) (hqx₁ : q ∈ (D.P V₁ hV₁S).nbhd x₁ hx₁)
        (hqV₂ : q ∈ V₂) (hqx₂ : q ∈ (D.P V₂ hV₂S).nbhd x₂ hx₂)
        (hqV₃ : q ∈ V₃) (hqx₃ : q ∈ (D.P V₃ hV₃S).nbhd x₃ hx₃) :
        (gluedTrans Ω₁ V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂).toFun
            ⟨q, mem_inf₃ hq₁ (mem_inf₂ hqV₁ hqx₁) (mem_inf₂ hqV₂ hqx₂)⟩ +
          (gluedTrans Ω₂ V₂ hV₂S x₂ hx₂ V₃ hV₃S x₃ hx₃).toFun
            ⟨q, mem_inf₃ hq₂ (mem_inf₂ hqV₂ hqx₂) (mem_inf₂ hqV₃ hqx₃)⟩ =
          (gluedTrans Ω₃ V₁ hV₁S x₁ hx₁ V₃ hV₃S x₃ hx₃).toFun
            ⟨q, mem_inf₃ hq₃ (mem_inf₂ hqV₁ hqx₁) (mem_inf₂ hqV₃ hqx₃)⟩ := by
      rw [hGluedAt Ω₁ V₁ hV₁S x₁ hx₁ V₂ hV₂S x₂ hx₂ q hq₁ hqV₁ hqx₁ hqV₂ hqx₂,
        hGluedAt Ω₂ V₂ hV₂S x₂ hx₂ V₃ hV₃S x₃ hx₃ q hq₂ hqV₂ hqx₂ hqV₃ hqx₃,
        hGluedAt Ω₃ V₁ hV₁S x₁ hx₁ V₃ hV₃S x₃ hx₃ q hq₃ hqV₁ hqx₁ hqV₃ hqx₃]
      have hCancel₂ : ((D.P V₂ hV₂S).cocycle q hqV₂ x₂ hx₂).toFun
            ⟨q, mem_inf₃ hqV₂ ((D.P V₂ hV₂S).mem_nbhd q hqV₂) hqx₂⟩ +
          ((D.P V₂ hV₂S).cocycle x₂ hx₂ q hqV₂).toFun
            ⟨q, mem_inf₃ hqV₂ hqx₂ ((D.P V₂ hV₂S).mem_nbhd q hqV₂)⟩ = 0 := by
        rw [(D.P V₂ hV₂S).cocycle_add q hqV₂ x₂ hx₂ q hqV₂ q hqV₂
          ((D.P V₂ hV₂S).mem_nbhd q hqV₂) hqx₂ ((D.P V₂ hV₂S).mem_nbhd q hqV₂),
          (D.P V₂ hV₂S).cocycle_self q hqV₂ q hqV₂ ((D.P V₂ hV₂S).mem_nbhd q hqV₂)]
      let Z : Opens X := V₁ ⊓ V₂ ⊓ V₃
      have hZS : Z ∈ S := hS (inf_le_left.trans inf_le_left : Z ≤ V₁) hV₁S
      have hqZ : q ∈ Z := mem_inf₃ hqV₁ hqV₂ hqV₃
      have hW₁₂S : V₁ ⊓ V₂ ∈ S := hS inf_le_left hV₁S
      have hW₂₃S : V₂ ⊓ V₃ ∈ S := hS inf_le_left hV₂S
      have hW₁₃S : V₁ ⊓ V₃ ∈ S := hS inf_le_left hV₁S
      let ψ₁₂ := (D.tr hW₁₂S hV₁S inf_le_left).comp (D.tr hW₁₂S hV₂S inf_le_right).inv
      let ψ₂₃ := (D.tr hW₂₃S hV₂S inf_le_left).comp (D.tr hW₂₃S hV₃S inf_le_right).inv
      let ψ₁₃ := (D.tr hW₁₃S hV₁S inf_le_left).comp (D.tr hW₁₃S hV₃S inf_le_right).inv
      have hZ₁₂ : Z ≤ V₁ ⊓ V₂ := inf_le_left
      have hZ₂₃ : Z ≤ V₂ ⊓ V₃ := fun _ hp ↦ mem_inf₂ hp.1.2 hp.2
      have hZ₁₃ : Z ≤ V₁ ⊓ V₃ := fun _ hp ↦ mem_inf₂ hp.1.1 hp.2
      have hResInv {W V : Opens X} (hWS : W ∈ S) (hVS : V ∈ S) (hZW : Z ≤ W) (hWV : W ≤ V) :
          (((D.tr hWS hVS hWV).inv).res hZW) =
            ((D.tr hWS hVS hWV).res hZW).inv := rfl
      have hTrZ {W V : Opens X} (hWS : W ∈ S) (hVS : V ∈ S) (hZW : Z ≤ W) (hWV : W ≤ V) :
          (D.tr hWS hVS hWV).res hZW =
            (D.tr hZS hVS (hZW.trans hWV)).comp (D.tr hZS hWS hZW).inv := by
        have hc := congrArg (fun t ↦ t.comp (D.tr hZS hWS hZW).inv)
          (D.tr_comp hZS hWS hVS hZW hWV)
        rw [TorsorHom.comp_assoc, TorsorHom.comp_inv, TorsorHom.comp_id] at hc
        exact hc
      have hInvComp {O₀ : Opens X} {P₁ P₂ P₃ : TorsorObj H O₀}
          (f : TorsorHom P₁ P₂) (g : TorsorHom P₃ P₂) :
          (f.comp g.inv).inv = g.comp f.inv := by
        have h1 : (f.comp g.inv).comp (g.comp f.inv) = TorsorHom.id P₁ := by
          rw [TorsorHom.comp_assoc, ← TorsorHom.comp_assoc g.inv, TorsorHom.inv_comp,
            TorsorHom.id_comp, TorsorHom.comp_inv]
        have h2 := congrArg (fun t ↦ (f.comp g.inv).inv.comp t) h1
        rw [← TorsorHom.comp_assoc, TorsorHom.inv_comp, TorsorHom.id_comp,
          TorsorHom.comp_id] at h2
        exact h2.symm
      have hψ₁₂Z : ψ₁₂.res hZ₁₂ =
          (D.tr hZS hV₁S (hZ₁₂.trans inf_le_left)).comp
            (D.tr hZS hV₂S (hZ₁₂.trans inf_le_right)).inv := by
        dsimp only [ψ₁₂]
        erw [TorsorHom.res_comp, hResInv, hTrZ hW₁₂S hV₁S hZ₁₂ inf_le_left,
          hTrZ hW₁₂S hV₂S hZ₁₂ inf_le_right, hInvComp, TorsorHom.comp_assoc,
          ← TorsorHom.comp_assoc (D.tr hZS hW₁₂S hZ₁₂).inv, TorsorHom.inv_comp,
          TorsorHom.id_comp]; rfl
      have hψ₂₃Z : ψ₂₃.res hZ₂₃ =
          (D.tr hZS hV₂S (hZ₂₃.trans inf_le_left)).comp
            (D.tr hZS hV₃S (hZ₂₃.trans inf_le_right)).inv := by
        dsimp only [ψ₂₃]
        erw [TorsorHom.res_comp, hResInv, hTrZ hW₂₃S hV₂S hZ₂₃ inf_le_left,
          hTrZ hW₂₃S hV₃S hZ₂₃ inf_le_right, hInvComp, TorsorHom.comp_assoc,
          ← TorsorHom.comp_assoc (D.tr hZS hW₂₃S hZ₂₃).inv, TorsorHom.inv_comp,
          TorsorHom.id_comp]; rfl
      have hψ₁₃Z : ψ₁₃.res hZ₁₃ =
          (D.tr hZS hV₁S (hZ₁₃.trans inf_le_left)).comp
            (D.tr hZS hV₃S (hZ₁₃.trans inf_le_right)).inv := by
        dsimp only [ψ₁₃]
        erw [TorsorHom.res_comp, hResInv, hTrZ hW₁₃S hV₁S hZ₁₃ inf_le_left,
          hTrZ hW₁₃S hV₃S hZ₁₃ inf_le_right, hInvComp, TorsorHom.comp_assoc,
          ← TorsorHom.comp_assoc (D.tr hZS hW₁₃S hZ₁₃).inv, TorsorHom.inv_comp,
          TorsorHom.id_comp]; rfl
      have hψComp : (ψ₁₂.res hZ₁₂).comp (ψ₂₃.res hZ₂₃) = ψ₁₃.res hZ₁₃ := by
        have hZV₂Eq : hZ₂₃.trans inf_le_left = hZ₁₂.trans inf_le_right := Subsingleton.elim _ _
        rw [hψ₁₂Z, hψ₂₃Z, hψ₁₃Z, hZV₂Eq]
        erw [TorsorHom.comp_assoc,
          ← TorsorHom.comp_assoc (D.tr hZS hV₂S (hZ₁₂.trans inf_le_right)).inv,
          TorsorHom.inv_comp, TorsorHom.id_comp]
        rfl
      have hψAdd : (ψ₁₂.d q (mem_inf₂ hqV₁ hqV₂) q (mem_inf₂ hqV₁ hqV₂)).toFun
            ⟨q, mem_inf₃ (mem_inf₂ hqV₁ hqV₂)
              ((D.P V₁ hV₁S).mem_nbhd q hqV₁) ((D.P V₂ hV₂S).mem_nbhd q hqV₂)⟩ +
          (ψ₂₃.d q (mem_inf₂ hqV₂ hqV₃) q (mem_inf₂ hqV₂ hqV₃)).toFun
            ⟨q, mem_inf₃ (mem_inf₂ hqV₂ hqV₃)
              ((D.P V₂ hV₂S).mem_nbhd q hqV₂) ((D.P V₃ hV₃S).mem_nbhd q hqV₃)⟩ =
          (ψ₁₃.d q (mem_inf₂ hqV₁ hqV₃) q (mem_inf₂ hqV₁ hqV₃)).toFun
            ⟨q, mem_inf₃ (mem_inf₂ hqV₁ hqV₃)
              ((D.P V₁ hV₁S).mem_nbhd q hqV₁) ((D.P V₃ hV₃S).mem_nbhd q hqV₃)⟩ := by
        have hApp := TorsorHom.comp_apply (ψ₁₂.res hZ₁₂) (ψ₂₃.res hZ₂₃)
          q hqZ q hqZ q hqZ q hqZ
          ((D.P V₁ hV₁S).mem_nbhd q hqV₁)
          ((D.P V₂ hV₂S).mem_nbhd q hqV₂)
          ((D.P V₃ hV₃S).mem_nbhd q hqV₃)
        rw [hψComp] at hApp
        exact hApp.symm
      have hAlg : ∀ {a b c c' d e f : G},
          c + c' = 0 → b + d = f → a + (b + c) + (c' + (d + e)) = a + (f + e) := by
        intro a b c c' d e f hcc hbd
        subst hbd
        rw [← add_zero (a + (b + d + e)), ← hcc]
        abel
      exact hAlg hCancel₂ hψAdd
    let gluedP : TorsorObj H U :=
      { nbhd := fun x hx ↦
          Vof x hx ⊓ (D.P (Vof x hx) (hVofS x hx)).nbhd x (hxVof x hx)
        mem_nbhd := fun x hx ↦
          mem_inf₂ (hxVof x hx) ((D.P (Vof x hx) (hVofS x hx)).mem_nbhd x (hxVof x hx))
        cocycle := fun x hx y hy ↦
          gluedTrans U (Vof x hx) (hVofS x hx) x (hxVof x hx)
            (Vof y hy) (hVofS y hy) y (hxVof y hy)
        cocycle_add := fun x hx y hy z hz q hqU hqx hqy hqz ↦
          hGluedAdd U U U
            (Vof x hx) (hVofS x hx) x (hxVof x hx)
            (Vof y hy) (hVofS y hy) y (hxVof y hy)
            (Vof z hz) (hVofS z hz) z (hxVof z hz)
            q hqU hqU hqU hqx.1 hqx.2 hqy.1 hqy.2 hqz.1 hqz.2 }
    let ηApp (V : Opens X) (hVS : V ∈ S) : TorsorHom (gluedP.res (hU V hVS)) (D.P V hVS) :=
      { d := fun x hxV y hyV ↦
          (gluedTrans V (Vof x (hU V hVS hxV)) (hVofS x (hU V hVS hxV)) x
              (hxVof x (hU V hVS hxV)) V hVS y hyV).res
            (fun _ hp ↦ mem_inf₃ hp.1.1 hp.1.2 (mem_inf₂ hp.1.1 hp.2))
        left_compat := fun x hxV x' hx'V y hyV q hqV hqx hqx' hqy ↦
          hGluedAdd U V V
            (Vof x (hU V hVS hxV)) (hVofS x (hU V hVS hxV)) x (hxVof x (hU V hVS hxV))
            (Vof x' (hU V hVS hx'V)) (hVofS x' (hU V hVS hx'V)) x' (hxVof x' (hU V hVS hx'V))
            V hVS y hyV
            q (hU V hVS hqV) hqV hqV hqx.1 hqx.2 hqx'.1 hqx'.2 hqV hqy
        right_compat := fun x hxV y hyV y' hy'V q hqV hqx hqy hqy' ↦ by
          have hSelfV : ((D.P V hVS).cocycle y hyV y' hy'V).toFun ⟨q, mem_inf₃ hqV hqy hqy'⟩ =
              (gluedTrans V V hVS y hyV V hVS y' hy'V).toFun
                ⟨q, mem_inf₃ hqV (mem_inf₂ hqV hqy) (mem_inf₂ hqV hqy')⟩ := by
            rw [hGluedAt V V hVS y hyV V hVS y' hy'V q hqV hqV hqy hqV hqy']
            have hIdW : (D.tr (hS (inf_le_left : V ⊓ V ≤ V) hVS) hVS inf_le_left).comp
                (D.tr (hS (inf_le_left : V ⊓ V ≤ V) hVS) hVS inf_le_right).inv =
                TorsorHom.id ((D.P V hVS).res inf_le_left) :=
              TorsorHom.comp_inv (D.tr (hS (inf_le_left : V ⊓ V ≤ V) hVS) hVS inf_le_left)
            have hMid0 :
                ((((D.tr (hS (inf_le_left : V ⊓ V ≤ V) hVS) hVS inf_le_left).comp
                    (D.tr (hS (inf_le_left : V ⊓ V ≤ V) hVS) hVS inf_le_right).inv).d
                      q (mem_inf₂ hqV hqV) q (mem_inf₂ hqV hqV)).toFun
                        ⟨q, mem_inf₃ (mem_inf₂ hqV hqV)
                          ((D.P V hVS).mem_nbhd q hqV) ((D.P V hVS).mem_nbhd q hqV)⟩) = 0 := by
              rw [hIdW]
              exact (D.P V hVS).cocycle_self q hqV q hqV ((D.P V hVS).mem_nbhd q hqV)
            rw [hMid0, zero_add,
              (D.P V hVS).cocycle_add y hyV q hqV y' hy'V q hqV hqy
                ((D.P V hVS).mem_nbhd q hqV) hqy']
          have hGoal := hGluedAdd V V V
            (Vof x (hU V hVS hxV)) (hVofS x (hU V hVS hxV)) x (hxVof x (hU V hVS hxV))
            V hVS y hyV
            V hVS y' hy'V
            q hqV hqV hqV hqx.1 hqx.2 hqV hqy hqV hqy'
          rw [← hSelfV] at hGoal
          exact hGoal }
    have hηNat {W V : Opens X} (hWS : W ∈ S) (hVS : V ∈ S) (hle : W ≤ V) :
        ((ηApp V hVS).res hle).comp (D.tr hWS hVS hle) =
          (TorsorHom.id _).comp (ηApp W hWS) := by
      rw [TorsorHom.id_comp]
      apply TorsorHom.ext; intro x hxW y hyW; apply LocalCoeffSec.ext; rintro ⟨q, hq⟩
      have hqW : q ∈ W := hq.1.1
      have hqx : q ∈ (gluedP.res (hU W hWS)).nbhd x hxW := hq.1.2
      have hqy : q ∈ (D.P W hWS).nbhd y hyW := hq.2
      have hqV : q ∈ V := hle hqW
      have hqPV : q ∈ (D.P V hVS).nbhd q hqV := (D.P V hVS).mem_nbhd q hqV
      change ((((ηApp V hVS).res hle).comp (D.tr hWS hVS hle)).d x hxW y hyW).toFun
          ⟨q, mem_inf₃ hqW hqx hqy⟩ =
        ((ηApp W hWS).d x hxW y hyW).toFun ⟨q, mem_inf₃ hqW hqx hqy⟩
      rw [TorsorHom.comp_apply ((ηApp V hVS).res hle) (D.tr hWS hVS hle)
        x hxW q hqW y hyW q hqW hqx hqPV hqy]
      have hTrEq : ((D.tr hWS hVS hle).d q hqW y hyW).toFun ⟨q, mem_inf₃ hqW hqPV hqy⟩ =
          (gluedTrans W V hVS q hqV W hWS y hyW).toFun
            ⟨q, mem_inf₃ hqW (mem_inf₂ hqV hqPV) (mem_inf₂ hqW hqy)⟩ := by
        rw [hGluedAt W V hVS q hqV W hWS y hyW q hqW hqV hqPV hqW hqy]
        rw [(D.P V hVS).cocycle_self q hqV q hqV hqPV, zero_add]
        have hW'S : V ⊓ W ∈ S := hS inf_le_left hVS
        have hInfEq : V ⊓ W = W := inf_eq_right.mpr hle
        have hψVW : (((D.tr hW'S hVS inf_le_left).comp (D.tr hW'S hWS inf_le_right).inv).d
              q (mem_inf₂ hqV hqW) q (mem_inf₂ hqV hqW)).toFun
              ⟨q, mem_inf₃ (mem_inf₂ hqV hqW) hqPV
                ((D.P W hWS).mem_nbhd q hqW)⟩ =
            ((D.tr hWS hVS hle).d q hqW q hqW).toFun
              ⟨q, mem_inf₃ hqW hqPV ((D.P W hWS).mem_nbhd q hqW)⟩ := by
          have hAux : ∀ (W₀ : Opens X) (hEq : W₀ = W) (hW₀S : W₀ ∈ S)
              (h₁ : W₀ ≤ V) (h₂ : W₀ ≤ W) (hq₀ : q ∈ W₀),
              (((D.tr hW₀S hVS h₁).comp (D.tr hW₀S hWS h₂).inv).d q hq₀ q hq₀).toFun
                  ⟨q, mem_inf₃ hq₀ hqPV ((D.P W hWS).mem_nbhd q (h₂ hq₀))⟩ =
                ((D.tr hWS hVS hle).d q hqW q hqW).toFun
                  ⟨q, mem_inf₃ hqW hqPV ((D.P W hWS).mem_nbhd q hqW)⟩ := by
            rintro W₀ rfl hW₀S h₁ h₂ hq₀
            have hInvId : (TorsorHom.id (D.P W₀ hWS)).inv = TorsorHom.id (D.P W₀ hWS) := by
              have := TorsorHom.inv_comp (TorsorHom.id (D.P W₀ hWS))
              rwa [TorsorHom.comp_id] at this
            have hCompEq : (D.tr hWS hVS hle).comp (D.tr hWS hWS le_rfl).inv =
                D.tr hWS hVS hle := by
              erw [D.tr_id W₀ hWS, hInvId]
              exact TorsorHom.comp_id (D.tr hWS hVS hle)
            exact congrArg
              (fun φ ↦ (φ.d q hqW q hqW).toFun
                ⟨q, mem_inf₃ hqW hqPV ((D.P W₀ hWS).mem_nbhd q hqW)⟩) hCompEq
          exact hAux (V ⊓ W) hInfEq hW'S inf_le_left inf_le_right (mem_inf₂ hqV hqW)
        exact (((D.tr hWS hVS hle).right_compat q hqW q hqW y hyW q hqW hqPV
          ((D.P W hWS).mem_nbhd q hqW) hqy).symm).trans
          (congrArg (· + ((D.P W hWS).cocycle q hqW y hyW).toFun
            ⟨q, mem_inf₃ hqW ((D.P W hWS).mem_nbhd q hqW) hqy⟩) hψVW.symm)
      have hGoalW := hGluedAdd V W W
        (Vof x (hU W hWS hxW)) (hVofS x (hU W hWS hxW)) x (hxVof x (hU W hWS hxW))
        V hVS q hqV
        W hWS y hyW
        q hqV hqW hqW hqx.1 hqx.2 hqV hqPV hqW hqy
      rw [← hTrEq] at hGoalW
      exact hGoalW
    refine ⟨gluedP, ⟨{
      hom :=
        ({ app := ηApp
           naturality := fun hW hV hle ↦ hηNat hW hV hle } :
          SieveSectionHom (Φ.obj gluedP) D)
      inv :=
        ({ app := fun V hVS ↦ (ηApp V hVS).inv
           naturality := fun {W V} hWS hVS hle ↦ by
             have h1 := hηNat hWS hVS hle
             rw [TorsorHom.id_comp] at h1
             have h2 : (((ηApp V hVS).inv).res hle).comp
                 ((((ηApp V hVS).res hle).comp (D.tr hWS hVS hle)).comp (ηApp W hWS).inv) =
                 (((ηApp V hVS).inv).res hle).comp
                   ((ηApp W hWS).comp (ηApp W hWS).inv) :=
               congrArg (fun t ↦ (((ηApp V hVS).inv).res hle).comp (t.comp (ηApp W hWS).inv)) h1
             have hResInvId : (((ηApp V hVS).inv).res hle).comp ((ηApp V hVS).res hle) =
                 TorsorHom.id _ := by
               erw [← TorsorHom.res_comp, TorsorHom.inv_comp]; rfl
             erw [← TorsorHom.comp_assoc, ← TorsorHom.comp_assoc, hResInvId,
               TorsorHom.id_comp, TorsorHom.comp_inv, TorsorHom.comp_id] at h2
             change (((ηApp V hVS).inv).res hle).comp (TorsorHom.id _) =
               (D.tr hWS hVS hle).comp ((ηApp W hWS).inv)
             erw [TorsorHom.comp_id]
             exact h2.symm } :
          SieveSectionHom D (Φ.obj gluedP))
      hom_inv_id := SieveSectionHom.ext fun _ _ ↦ TorsorHom.comp_inv _
      inv_hom_id := SieveSectionHom.ext fun _ _ ↦ TorsorHom.inv_comp _ }⟩⟩
  exact ⟨hFaithful, hFull, hEssSurj⟩

private theorem isEquivalence_restrictSieveSection (H : X → AddSubgroup G) {U : Opens X}
    {S : Set (Opens X)} (hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U)
    (hCov : (U : Set X) ⊆ ⋃ V ∈ S, (V : Set X)) :
    (restrictSieveSection H (fun V hV ↦ Set.mem_Iic.mpr (hU V hV))).IsEquivalence := by
  have := isEquivalence_constSieveSection H U
  have := isEquivalence_toSieveSection H hS hU hCov
  exact Functor.isEquivalence_of_comp_left (constSieveSection H U)
    (restrictSieveSection H (fun V hV ↦ Set.mem_Iic.mpr (hU V hV)))

/-- Helper: extract `V ≤ W_i` for every vertex `i` of a `LeftAdjointSimplex (nerveOfSet S) (op V)`. -/
private theorem le_vertex_of_leftAdjointSimplex {S : Set (Opens X)} {V : Opens X}
    {d : SimplexCategoryᵒᵖ}
    (s : RelativeNerve.LeftAdjointSimplex (nerveOfSet S) (op V) d) (i : Fin (d.unop.len + 1)) :
    V ≤ ((s.simplex.obj i).unop : S).1 := by
  have hLast : V ≤ (s.base.obj (Fin.last d.unop.len)).unop := leOfHom s.hom.unop
  have hOver : (s.base.obj (Fin.last d.unop.len)).unop =
      ((s.simplex.obj (Fin.last d.unop.len)).unop : S).1 := by
    rw [← s.over]; rfl
  have hStep : ((s.simplex.obj (Fin.last d.unop.len)).unop : S).1 ≤
      ((s.simplex.obj i).unop : S).1 :=
    leOfHom (s.simplex.map (homOfLE (Fin.le_last i))).unop
  exact (hOver ▸ hLast).trans hStep

private def stdConstSimp (n : SimplexCategory) (m : ℕ) (k : Fin (n.len + 1)) :
    (stdSimplex.{u}.obj n).obj (op ⦋m⦌) :=
  stdSimplex.objMk.{u} (OrderHom.const _ k)

private def stdEdgeSimp (n : SimplexCategory) {k₁ k₂ : Fin (n.len + 1)} (hk : k₁ ≤ k₂) :
    (stdSimplex.{u}.obj n).obj (op ⦋1⦌) :=
  stdSimplex.objMk.{u}
    { toFun := fun i ↦ if i = 0 then k₁ else k₂
      monotone' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all }

private theorem leftAdjointSimplex_ext {C : Type*} [SmallCategory C] {Y : Over (nerve C)}
    {c : C} {d : SimplexCategoryᵒᵖ} {s₁ s₂ : RelativeNerve.LeftAdjointSimplex Y c d}
    (hSimp : s₁.simplex = s₂.simplex) (hBase : s₁.base = s₂.base)
    (hHom : HEq s₁.hom s₂.hom) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hSimp; cases hBase; cases hHom; rfl

private theorem leftAdjointSimplex_opens_ext {Y : Over (nerve (Opens X)ᵒᵖ)}
    {c : (Opens X)ᵒᵖ} {d : SimplexCategoryᵒᵖ}
    {s₁ s₂ : RelativeNerve.LeftAdjointSimplex Y c d}
    (hSimp : s₁.simplex = s₂.simplex) (hBase : s₁.base = s₂.base) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hSimp; cases hBase
  congr 1
  exact Subsingleton.elim _ _

private theorem natTrans₂_naturality_apply {P Q : (Opens X)ᵒᵖ ⥤ SSet.{u}}
    (α : P ⟶ Q) {V₁ V₂ : (Opens X)ᵒᵖ} (g : V₁ ⟶ V₂) (d : SimplexCategoryᵒᵖ)
    (p : (P.obj V₁).obj d) :
    (α.app V₂).app d ((P.map g).app d p) = (Q.map g).app d ((α.app V₁).app d p) := by
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality g) d) p

private def stackSimplex (H : X → AddSubgroup G) {V : Opens X} {m : ℕ}
    (c : ((classifyingStack H).obj (op V)).obj (op ⦋m⦌)) :
    ComposableArrows (TorsorObj H V) m := c

private theorem eqToHom_id_sandwich {H : X → AddSubgroup G} {O : Opens X}
    {Z Y₁ Y₂ : TorsorObj H O}
    (h₁ : Z = Y₁) (h₂ : Y₁ = Z) (h₃ : Z = Y₂) (h₄ : Y₂ = Z) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ 𝟙 Z ≫ eqToHom h₃) ≫ eqToHom h₄ = TorsorHom.id Z := by
  subst h₁ h₃
  simp only [eqToHom_refl, Category.id_comp]
  rfl

private theorem eqToHom_id_sandwich_res {H : X → AddSubgroup G} {O : Opens X}
    {Z Y₁ Y₂ : TorsorObj H O}
    (h₁ : Z.res le_rfl = Y₁) (h₂ : Y₁ = Z) (h₃ : Z = Y₂) (h₄ : Y₂ = Z) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ 𝟙 Z ≫ eqToHom h₃) ≫ eqToHom h₄ = TorsorHom.id Z :=
  eqToHom_id_sandwich h₁ h₂ h₃ h₄

private theorem eqToHom_self_conj_eq {H : X → AddSubgroup G} {O : Opens X}
    {X₀ Y₀ : TorsorObj H O} (f g : X₀ ⟶ Y₀) (p₁ : X₀ = X₀) (p₂ : Y₀ = Y₀) (h : f = g) :
    f = eqToHom p₁ ≫ g ≫ eqToHom p₂ := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem stackSimplex_σ₀_map (H : X → AddSubgroup G) {V : Opens X}
    (c₀ : ((classifyingStack H).obj (op V)).obj (op ⦋0⦌)) :
    (stackSimplex H (((classifyingStack H).obj (op V)).map
        (SimplexCategory.σ (0 : Fin 1)).op c₀)).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
      𝟙 ((stackSimplex H c₀).obj 0) := by
  have hc₀ : c₀ = ComposableArrows.mk₀ (c₀.obj 0) := ComposableArrows.ext₀ rfl
  rw [hc₀]
  rfl

private theorem torsorRes_eqToHom_sandwich {H : X → AddSubgroup G} {W' W : Opens X}
    (h : W' ≤ W) {X₀ A₀ A₁ X₁ : TorsorObj H W}
    (e₀ : X₀ = A₀) (m : A₀ ⟶ A₁) (e₁ : A₁ = X₁) :
    (torsorResFunctor H h).map (eqToHom e₀ ≫ m ≫ eqToHom e₁) =
      eqToHom (congrArg (TorsorObj.res h) e₀) ≫
        (torsorResFunctor H h).map m ≫
        eqToHom (congrArg (TorsorObj.res h) e₁) := by
  cases e₀; cases e₁
  exact (congrArg (torsorResFunctor H h).map
    ((Category.id_comp _).trans (Category.comp_id _))).trans
    (eqToHom_self_conj_eq _ _ _ _ rfl)

private theorem composableArrows_two_sandwich {H : X → AddSubgroup G} {O : Opens X}
    (c₂ : ComposableArrows (TorsorObj H O) 2)
    {X₀ X₁ X₂ A₀ A₁ B₀ B₁ C₀ C₁ : TorsorObj H O}
    {m₁ : A₀ ⟶ A₁} {m₂ : B₀ ⟶ B₁} {m₃ : C₀ ⟶ C₁}
    (a₀ : X₀ = A₀) (a₁ : A₁ = X₁) (b₀ : X₁ = B₀) (b₁ : B₁ = X₂)
    (d₀ : X₀ = C₀) (d₁ : C₁ = X₂)
    (p₁ : A₀ = c₂.obj 0) (q₁ : c₂.obj 1 = A₁)
    (p₂ : B₀ = c₂.obj 1) (q₂ : c₂.obj 2 = B₁)
    (p₃ : C₀ = c₂.obj 0) (q₃ : c₂.obj 2 = C₁)
    (h₁ : m₁ = eqToHom p₁ ≫ c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom q₁)
    (h₂ : m₂ = eqToHom p₂ ≫ c₂.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom q₂)
    (h₃ : m₃ = eqToHom p₃ ≫ c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom q₃) :
    (eqToHom a₀ ≫ m₁ ≫ eqToHom a₁) ≫ (eqToHom b₀ ≫ m₂ ≫ eqToHom b₁) =
      eqToHom d₀ ≫ m₃ ≫ eqToHom d₁ := by
  subst h₁ h₂ h₃
  cases a₀; cases a₁; cases b₀; cases b₁; cases d₀; cases d₁
  cases p₁; cases q₁; cases p₂; cases q₂; cases p₃; cases q₃
  have hFin : (homOfLE (by decide : (0 : Fin 3) ≤ 1) : (0 : Fin 3) ⟶ 1) ≫
      homOfLE (by decide : (1 : Fin 3) ≤ 2) =
      homOfLE (by decide : (0 : Fin 3) ≤ 2) := Subsingleton.elim _ _
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, ← c₂.map_comp, hFin]

private theorem composableArrows_two_sandwich' {H : X → AddSubgroup G} {O : Opens X}
    (c₂ : ComposableArrows (TorsorObj H O) 2)
    {X₀ X₁ X₂ A₀ A₁ B₀ B₁ C₀ C₁ : TorsorObj H O}
    {m₁ : A₀ ⟶ A₁} {m₂ : B₀ ⟶ B₁} {m₃ : C₀ ⟶ C₁}
    (a₀ : X₀ = A₀) (a₁ : A₁ = X₁) (b₀ : X₁ = B₀) (b₁ : B₁ = X₂)
    (p₁ : A₀ = c₂.obj 0) (q₁ : c₂.obj 1 = A₁)
    (p₂ : B₀ = c₂.obj 1) (q₂ : c₂.obj 2 = B₁)
    (p₃ : C₀ = c₂.obj 0) (q₃ : c₂.obj 2 = C₁)
    (h₁ : m₁ = eqToHom p₁ ≫ c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom q₁)
    (h₂ : m₂ = eqToHom p₂ ≫ c₂.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom q₂)
    (h₃ : m₃ = eqToHom p₃ ≫ c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom q₃) :
    (eqToHom a₀ ≫ m₁ ≫ eqToHom a₁) ≫ (eqToHom b₀ ≫ m₂ ≫ eqToHom b₁) =
      eqToHom (a₀.trans (p₁.trans p₃.symm)) ≫ m₃ ≫
        eqToHom ((q₃.symm.trans q₂).trans b₁) :=
  composableArrows_two_sandwich c₂ a₀ a₁ b₀ b₁ _ _ p₁ q₁ p₂ q₂ p₃ q₃ h₁ h₂ h₃

private theorem torsorHom_comp_four {H : X → AddSubgroup G}
    {O₃ O₂ O₁ : Opens X} (h₂₃ : O₃ ≤ O₂) (h₁₂ : O₂ ≤ O₁)
    {P₁ : TorsorObj H O₁} {P₂ Q₂ : TorsorObj H O₂} {P₃ Q₃ R₃ : TorsorObj H O₃}
    (A : TorsorHom (P₁.res h₁₂) P₂) (B : TorsorHom P₂ Q₂)
    (B' : TorsorHom P₃ Q₃) (C : TorsorHom (Q₂.res h₂₃) Q₃)
    (C' : TorsorHom (P₂.res h₂₃) P₃) (D : TorsorHom Q₃ R₃)
    (E : TorsorHom (P₁.res (h₂₃.trans h₁₂)) P₃) (F : TorsorHom P₃ R₃)
    (hF : F = B'.comp D) (hNat : (B.res h₂₃).comp C = C'.comp B')
    (hTr : (A.res h₂₃).comp C' = E) :
    E.comp F = ((A.comp B).res h₂₃).comp (C.comp D) := by
  subst hF hTr
  rw [TorsorHom.res_comp, TorsorHom.comp_assoc,
    ← TorsorHom.comp_assoc (B.res h₂₃), hNat,
    ← TorsorHom.comp_assoc, ← TorsorHom.comp_assoc, TorsorHom.comp_assoc]
  rfl

private theorem sieveSection_eqToHom_sandwich_app {H : X → AddSubgroup G} {S : Set (Opens X)}
    {A A' B' B : SieveSectionObj H S} (h₁ : A = A') (β : A' ⟶ B') (h₂ : B' = B)
    (V : Opens X) (hV : V ∈ S) :
    (eqToHom h₁ ≫ β ≫ eqToHom h₂).app V hV =
      eqToHom (congrArg (fun D ↦ D.P V hV) h₁) ≫
        β.app V hV ≫
        eqToHom (congrArg (fun D ↦ D.P V hV) h₂) := by
  subst h₁ h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem torsorRes_self_eq {H : X → AddSubgroup G} {O : Opens X} (h : O ≤ O)
    {P Q : TorsorObj H O} (φ : TorsorHom P Q) : φ.res h = φ := rfl

private theorem torsorRes_comp_eq {H : X → AddSubgroup G} {O' O : Opens X} (h : O' ≤ O)
    {P₁ P₂ P₃ : TorsorObj H O} (φ : TorsorHom P₁ P₂) (ψ : TorsorHom P₂ P₃) :
    (φ.comp ψ).res h = (torsorResFunctor H h).map (φ ≫ ψ) := rfl

private theorem eqToHom_double_sandwich {H : X → AddSubgroup G} {O : Opens X}
    {X₀ X₁ X₂ Y₂ Y₁ Y₀ : TorsorObj H O}
    (h₁ : X₀ = X₁) (h₂ : X₁ = X₂) (f : X₂ ⟶ Y₂) (h₃ : Y₂ = Y₁) (h₄ : Y₁ = Y₀) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ f ≫ eqToHom h₃) ≫ eqToHom h₄ =
      eqToHom (h₁.trans h₂) ≫ f ≫ eqToHom (h₃.trans h₄) := by
  subst h₁ h₂ h₃ h₄; simp

private theorem eqToHom_map_heq {H : X → AddSubgroup G} {O : Opens X}
    {X₀ Y₀ X' Y' : TorsorObj H O}
    {c₁ c₂ : ComposableArrows (TorsorObj H O) 1} (hc : c₁ = c₂) (hX : X₀ = X') (hY : Y₀ = Y')
    (h₀ : X₀ = c₁.obj 0) (h₁ : c₁.obj 1 = Y₀)
    (h₀' : X' = c₂.obj 0) (h₁' : c₂.obj 1 = Y') :
    HEq (eqToHom h₀ ≫ c₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom h₁)
      (eqToHom h₀' ≫ c₂.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom h₁') := by
  subst hc hX hY; rfl

private theorem eqToHom_map_sandwich_eq {H : X → AddSubgroup G} {O : Opens X}
    {X₀ X' Y' Y₀ : TorsorObj H O}
    {c₁ c₂ : ComposableArrows (TorsorObj H O) 1} (hc : c₁ = c₂)
    (h₀ : X₀ = c₁.obj 0) (h₁ : c₁.obj 1 = Y₀)
    (p₀ : X₀ = X') (h₀' : X' = c₂.obj 0) (h₁' : c₂.obj 1 = Y') (p₁ : Y' = Y₀) :
    eqToHom h₀ ≫ c₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom h₁ =
      eqToHom p₀ ≫ (eqToHom h₀' ≫ c₂.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
        eqToHom h₁') ≫ eqToHom p₁ := by
  subst hc p₀ p₁ h₀ h₁; simp

private def invSieveSimplex {H : X → AddSubgroup G} {S : Set (Opens X)}
    {n : SimplexCategoryᵒᵖ} (c : ComposableArrows (SieveSectionObj H S) n.unop.len)
    (V : (Opens X)ᵒᵖ) (m : SimplexCategoryᵒᵖ)
    (s' : RelativeNerve.LeftAdjointSimplex (nerveOfSet S) (op V.unop) m)
    (t : (stdSimplex.{u}.obj n.unop).obj m) :
    ComposableArrows (TorsorObj H V.unop) m.unop.len :=
  let k (i : Fin (m.unop.len + 1)) : Fin (n.unop.len + 1) :=
    (stdSimplex.objEquiv t).toOrderHom i
  let W (i : Fin (m.unop.len + 1)) : S := (s'.simplex.obj i).unop
  { obj := fun i ↦
      (((c.obj (k i)).P (W i).1 (W i).2).res
        (le_vertex_of_leftAdjointSimplex s' i))
    map := fun {i₁ i₂} hij ↦
      ((((c.obj (k i₁)).tr (W i₂).2 (W i₁).2
          (leOfHom (s'.simplex.map (homOfLE (leOfHom hij))).unop)).comp
          ((c.map (homOfLE ((stdSimplex.objEquiv t).toOrderHom.monotone
            (leOfHom hij)))).app (W i₂).1 (W i₂).2)).res
        (le_vertex_of_leftAdjointSimplex s' i₂))
    map_id := fun i ↦ by
      have hIdK : homOfLE ((stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom (𝟙 i))) =
          𝟙 (k i) := Subsingleton.elim _ _
      let tr₀ := (c.obj (k i)).tr (W i).2 (W i).2
        (leOfHom (s'.simplex.map (homOfLE (leOfHom (𝟙 i)))).unop)
      let app₀ := (c.map (homOfLE ((stdSimplex.objEquiv t).toOrderHom.monotone
        (leOfHom (𝟙 i))))).app (W i).1 (W i).2
      have hTrId : tr₀ = TorsorHom.id ((c.obj (k i)).P (W i).1 (W i).2) :=
        (c.obj (k i)).tr_id (W i).1 (W i).2
      have hMapId : app₀ = TorsorHom.id ((c.obj (k i)).P (W i).1 (W i).2) := by
        dsimp only [app₀]
        rw [hIdK, c.map_id]
        rfl
      have h1 : tr₀.comp app₀ = TorsorHom.id ((c.obj (k i)).P (W i).1 (W i).2) :=
        (congrArg (fun u ↦ u.comp app₀) hTrId).trans
          ((congrArg ((TorsorHom.id ((c.obj (k i)).P (W i).1 (W i).2)).comp) hMapId).trans
            (TorsorHom.id_comp (TorsorHom.id ((c.obj (k i)).P (W i).1 (W i).2))))
      exact congrArg (TorsorHom.res (le_vertex_of_leftAdjointSimplex s' i)) h1
    map_comp := fun {i₁ i₂ i₃} h₁₂ h₂₃ ↦ by
      let hW₁₂ : (W i₂).1 ≤ (W i₁).1 :=
        leOfHom (s'.simplex.map (homOfLE (leOfHom h₁₂))).unop
      let hW₂₃ : (W i₃).1 ≤ (W i₂).1 :=
        leOfHom (s'.simplex.map (homOfLE (leOfHom h₂₃))).unop
      let hk₁₂ : k i₁ ≤ k i₂ :=
        (stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom h₁₂)
      let hk₂₃ : k i₂ ≤ k i₃ :=
        (stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom h₂₃)
      let A := (c.obj (k i₁)).tr (W i₂).2 (W i₁).2 hW₁₂
      let B := (c.map (homOfLE hk₁₂)).app (W i₂).1 (W i₂).2
      let B' := (c.map (homOfLE hk₁₂)).app (W i₃).1 (W i₃).2
      let C := (c.obj (k i₂)).tr (W i₃).2 (W i₂).2 hW₂₃
      let C' := (c.obj (k i₁)).tr (W i₃).2 (W i₂).2 hW₂₃
      let D := (c.map (homOfLE hk₂₃)).app (W i₃).1 (W i₃).2
      let E := (c.obj (k i₁)).tr (W i₃).2 (W i₁).2 (hW₂₃.trans hW₁₂)
      let F := (c.map (homOfLE (hk₁₂.trans hk₂₃))).app (W i₃).1 (W i₃).2
      have hF : F = B'.comp D := by
        dsimp only [F, B', D]
        have hMapComp : c.map (homOfLE (hk₁₂.trans hk₂₃)) =
            c.map (homOfLE hk₁₂) ≫ c.map (homOfLE hk₂₃) :=
          c.map_comp (homOfLE hk₁₂) (homOfLE hk₂₃)
        rw [hMapComp]
        rfl
      have hNat12 : (B.res hW₂₃).comp C = C'.comp B' :=
        (c.map (homOfLE hk₁₂)).naturality (W i₃).2 (W i₂).2 hW₂₃
      have hTr123 : (A.res hW₂₃).comp C' = E :=
        (c.obj (k i₁)).tr_comp (W i₃).2 (W i₂).2 (W i₁).2 hW₂₃ hW₁₂
      let hV₃ : V.unop ≤ (W i₃).1 := le_vertex_of_leftAdjointSimplex s' i₃
      exact (congrArg (TorsorHom.res hV₃)
        (torsorHom_comp_four hW₂₃ hW₁₂ A B B' C C' D E F hF hNat12 hTr123)).trans
        (TorsorHom.res_comp hV₃ ((A.comp B).res hW₂₃) (C.comp D)) }

private def sieveSimp₀ (S : Set (Opens X)) (V : Opens X) (hV : V ∈ S) :
    ((RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)).obj (op V)).obj (op ⦋0⦌) :=
  (⟨ComposableArrows.mk₀ (op ⟨V, hV⟩), ComposableArrows.mk₀ (op V),
      ComposableArrows.ext₀ rfl, 𝟙 (op V)⟩ :
    RelativeNerve.LeftAdjointSimplex (nerveOfSet S) (op V) (op ⦋0⦌))

private def sieveSimp₁ (S : Set (Opens X)) {W V : Opens X}
    (hW : W ∈ S) (hV : V ∈ S) (hle : W ≤ V) :
    ((RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)).obj (op W)).obj (op ⦋1⦌) :=
  (⟨ComposableArrows.mk₁ (homOfLE (show (⟨W, hW⟩ : S) ≤ ⟨V, hV⟩ from hle)).op,
      ComposableArrows.mk₁ (homOfLE hle).op,
      ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _), 𝟙 (op W)⟩ :
    RelativeNerve.LeftAdjointSimplex (nerveOfSet S) (op W) (op ⦋1⦌))

private def sieveMappingPAt (H : X → AddSubgroup G) (S : Set (Opens X)) (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    (k : Fin (n.len + 1)) (V : Opens X) (hV : V ∈ S) : TorsorObj H V :=
  (stackSimplex H ((α.app (op V)).app (op ⦋0⦌) (sieveSimp₀ S V hV, stdConstSimp n 0 k))).obj 0

private theorem sieveMappingEdge₀ (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    (k : Fin (n.len + 1)) {W V : Opens X} (hW : W ∈ S) (hV : V ∈ S) (hle : W ≤ V) :
    (stackSimplex H ((α.app (op W)).app (op ⦋1⦌)
        (sieveSimp₁ S hW hV hle, stdConstSimp n 1 k))).obj 0 =
      (sieveMappingPAt H S n α k V hV).res hle := by
  let p₁ : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op W)).obj (op ⦋1⦌) :=
    (sieveSimp₁ S hW hV hle, stdConstSimp n 1 k)
  let p₀ : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op V)).obj (op ⦋0⦌) :=
    (sieveSimp₀ S V hV, stdConstSimp n 0 k)
  have hNat₁ := (α.app (op W)).naturality_apply (SimplexCategory.δ (1 : Fin 2)).op p₁
  have hNatV := natTrans₂_naturality_apply α (homOfLE hle).op (op ⦋0⦌) p₀
  have hPair : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op W)).map
        (SimplexCategory.δ (1 : Fin 2)).op p₁ =
      ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).map (homOfLE hle).op).app (op ⦋0⦌) p₀ := by
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₀ rfl
      · exact ComposableArrows.ext₀ rfl
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; rfl
  exact congrArg (fun c ↦ (stackSimplex H c).obj 0)
    (hNat₁.symm.trans ((congrArg ((α.app (op W)).app (op ⦋0⦌)) hPair).trans hNatV))

private theorem sieveMappingEdge₁ (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    (k : Fin (n.len + 1)) {W V : Opens X} (hW : W ∈ S) (hV : V ∈ S) (hle : W ≤ V) :
    (stackSimplex H ((α.app (op W)).app (op ⦋1⦌)
        (sieveSimp₁ S hW hV hle, stdConstSimp n 1 k))).obj 1 =
      sieveMappingPAt H S n α k W hW := by
  let p₁ : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op W)).obj (op ⦋1⦌) :=
    (sieveSimp₁ S hW hV hle, stdConstSimp n 1 k)
  let p₀ : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op W)).obj (op ⦋0⦌) :=
    (sieveSimp₀ S W hW, stdConstSimp n 0 k)
  have hNat₀ := (α.app (op W)).naturality_apply (SimplexCategory.δ (0 : Fin 2)).op p₁
  have hPair : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op W)).map
        (SimplexCategory.δ (0 : Fin 2)).op p₁ = p₀ := by
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₀ rfl
      · exact ComposableArrows.ext₀ rfl
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; rfl
  exact congrArg (fun c ↦ (stackSimplex H c).obj 0)
    (hNat₀.symm.trans (congrArg ((α.app (op W)).app (op ⦋0⦌)) hPair))

private def sieveMappingTrAt (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    (k : Fin (n.len + 1)) {W V : Opens X} (hW : W ∈ S) (hV : V ∈ S) (hle : W ≤ V) :
    ((sieveMappingPAt H S n α k V hV).res hle) ⟶ sieveMappingPAt H S n α k W hW :=
  eqToHom (sieveMappingEdge₀ H S n α k hW hV hle).symm ≫
    ((stackSimplex H ((α.app (op W)).app (op ⦋1⦌)
      (sieveSimp₁ S hW hV hle, stdConstSimp n 1 k))).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))) ≫
    eqToHom (sieveMappingEdge₁ H S n α k hW hV hle)

private theorem sieveMappingHom₀ (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    {k₁ k₂ : Fin (n.len + 1)} (hk : k₁ ≤ k₂) (V : Opens X) (hV : V ∈ S) :
    (stackSimplex H ((α.app (op V)).app (op ⦋1⦌)
        (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk))).obj 0 =
      sieveMappingPAt H S n α k₁ V hV := by
  let p₁ : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op V)).obj (op ⦋1⦌) :=
    (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk)
  have hNat₁ := (α.app (op V)).naturality_apply (SimplexCategory.δ (1 : Fin 2)).op p₁
  have hPair : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op V)).map
        (SimplexCategory.δ (1 : Fin 2)).op p₁ =
      (sieveSimp₀ S V hV, stdConstSimp n 0 k₁) := by
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₀ rfl
      · exact ComposableArrows.ext₀ rfl
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
  exact congrArg (fun c ↦ (stackSimplex H c).obj 0)
    (hNat₁.symm.trans (congrArg ((α.app (op V)).app (op ⦋0⦌)) hPair))

private theorem sieveMappingHom₁ (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    {k₁ k₂ : Fin (n.len + 1)} (hk : k₁ ≤ k₂) (V : Opens X) (hV : V ∈ S) :
    (stackSimplex H ((α.app (op V)).app (op ⦋1⦌)
        (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk))).obj 1 =
      sieveMappingPAt H S n α k₂ V hV := by
  let p₁ : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op V)).obj (op ⦋1⦌) :=
    (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk)
  have hNat₀ := (α.app (op V)).naturality_apply (SimplexCategory.δ (0 : Fin 2)).op p₁
  have hPair : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op V)).map
        (SimplexCategory.δ (0 : Fin 2)).op p₁ =
      (sieveSimp₀ S V hV, stdConstSimp n 0 k₂) := by
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₀ rfl
      · exact ComposableArrows.ext₀ rfl
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
  exact congrArg (fun c ↦ (stackSimplex H c).obj 0)
    (hNat₀.symm.trans (congrArg ((α.app (op V)).app (op ⦋0⦌)) hPair))

private def sieveMappingAppAt (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    {k₁ k₂ : Fin (n.len + 1)} (hk : k₁ ≤ k₂) (V : Opens X) (hV : V ∈ S) :
    sieveMappingPAt H S n α k₁ V hV ⟶ sieveMappingPAt H S n α k₂ V hV :=
  eqToHom (sieveMappingHom₀ H S n α hk V hV).symm ≫
    ((stackSimplex H ((α.app (op V)).app (op ⦋1⦌)
      (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk))).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))) ≫
    eqToHom (sieveMappingHom₁ H S n α hk V hV)

private theorem sieveMappingTr_id (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    (k : Fin (n.len + 1)) (V : Opens X) (hV : V ∈ S) :
    sieveMappingTrAt H S n α k hV hV le_rfl =
      TorsorHom.id (sieveMappingPAt H S n α k V hV) := by
  let evalSimp (V₀ : Opens X) (m : ℕ)
      (p : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op V₀)).obj (op ⦋m⦌)) :
      ComposableArrows (TorsorObj H V₀) m :=
    stackSimplex H ((α.app (op V₀)).app (op ⦋m⦌) p)
  let p₀ : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op V)).obj (op ⦋0⦌) :=
    (sieveSimp₀ S V hV, stdConstSimp n 0 k)
  have hNatσ := (α.app (op V)).naturality_apply (SimplexCategory.σ (0 : Fin 1)).op p₀
  have hPair : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op V)).map
        (SimplexCategory.σ (0 : Fin 1)).op p₀ =
      (sieveSimp₁ S hV hV le_rfl, stdConstSimp n 1 k) := by
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; rfl
  have hDeg : evalSimp V 1 (sieveSimp₁ S hV hV le_rfl, stdConstSimp n 1 k) =
      stackSimplex H (((classifyingStack H).obj (op V)).map
        (SimplexCategory.σ (0 : Fin 1)).op ((α.app (op V)).app (op ⦋0⦌) p₀)) :=
    congrArg (stackSimplex H)
      ((congrArg ((α.app (op V)).app (op ⦋1⦌)) hPair.symm).trans hNatσ)
  have h01 : (evalSimp V 1 (sieveSimp₁ S hV hV le_rfl, stdConstSimp n 1 k)).map
        (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hDeg) ≫
        𝟙 (sieveMappingPAt H S n α k V hV) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hDeg).symm :=
    (Functor.congr_hom hDeg (homOfLE (by decide : (0 : Fin 2) ≤ 1))).trans
      (congrArg (fun u ↦ eqToHom _ ≫ u ≫ eqToHom _)
        (stackSimplex_σ₀_map H ((α.app (op V)).app (op ⦋0⦌) p₀)))
  exact (congrArg (fun u ↦ eqToHom _ ≫ u ≫ eqToHom _) h01).trans
    (eqToHom_id_sandwich_res _ _ _ _)

private theorem sieveMappingTr_comp (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    (k : Fin (n.len + 1)) {Z W V : Opens X}
    (hZ : Z ∈ S) (hW : W ∈ S) (hV : V ∈ S) (hZW : Z ≤ W) (hWV : W ≤ V) :
    ((sieveMappingTrAt H S n α k hW hV hWV).res hZW).comp
        (sieveMappingTrAt H S n α k hZ hW hZW) =
      sieveMappingTrAt H S n α k hZ hV (hZW.trans hWV) := by
  let evalSimp (V₀ : Opens X) (m : ℕ)
      (p : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op V₀)).obj (op ⦋m⦌)) :
      ComposableArrows (TorsorObj H V₀) m :=
    stackSimplex H ((α.app (op V₀)).app (op ⦋m⦌) p)
  let s₂ : ((RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)).obj (op Z)).obj (op ⦋2⦌) :=
    (⟨ComposableArrows.mk₂
        (homOfLE (show (⟨W, hW⟩ : S) ≤ ⟨V, hV⟩ from hWV)).op
        (homOfLE (show (⟨Z, hZ⟩ : S) ≤ ⟨W, hW⟩ from hZW)).op,
      ComposableArrows.mk₂ (homOfLE hWV).op (homOfLE hZW).op,
      ComposableArrows.ext₂ rfl rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _),
      𝟙 (op Z)⟩ :
      RelativeNerve.LeftAdjointSimplex (nerveOfSet S) (op Z) (op ⦋2⦌))
  let p₂ : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op Z)).obj (op ⦋2⦌) :=
    (s₂, stdConstSimp n 2 k)
  let c₂ := evalSimp Z 2 p₂
  have hd₂ : stackSimplex H (((classifyingStack H).obj (op Z)).map
        (SimplexCategory.δ (2 : Fin 3)).op ((α.app (op Z)).app (op ⦋2⦌) p₂)) =
      stackSimplex H (((classifyingStack H).map (homOfLE hZW).op).app (op ⦋1⦌)
        ((α.app (op W)).app (op ⦋1⦌) (sieveSimp₁ S hW hV hWV, stdConstSimp n 1 k))) := by
    let p₁W : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op W)).obj (op ⦋1⦌) :=
      (sieveSimp₁ S hW hV hWV, stdConstSimp n 1 k)
    have hNat₂ := (α.app (op Z)).naturality_apply (SimplexCategory.δ (2 : Fin 3)).op p₂
    have hNatZ := natTrans₂_naturality_apply α (homOfLE hZW).op (op ⦋1⦌) p₁W
    have hPair : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
          (stdSimplex.{u}.obj n)).obj (op Z)).map
          (SimplexCategory.δ (2 : Fin 3)).op p₂ =
        ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
          (stdSimplex.{u}.obj n)).map (homOfLE hZW).op).app (op ⦋1⦌) p₁W := by
      apply Prod.ext
      · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
        · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
        · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
        · exact Subsingleton.elim _ _
      · apply stdSimplex.objEquiv.injective; ext i; rfl
    exact congrArg (stackSimplex H)
      (hNat₂.symm.trans ((congrArg ((α.app (op Z)).app (op ⦋1⦌)) hPair).trans hNatZ))
  have hd₀ : stackSimplex H (((classifyingStack H).obj (op Z)).map
        (SimplexCategory.δ (0 : Fin 3)).op ((α.app (op Z)).app (op ⦋2⦌) p₂)) =
      evalSimp Z 1 (sieveSimp₁ S hZ hW hZW, stdConstSimp n 1 k) := by
    have hNat₀ := (α.app (op Z)).naturality_apply (SimplexCategory.δ (0 : Fin 3)).op p₂
    refine congrArg (stackSimplex H) (hNat₀.symm.trans (congrArg _ ?_))
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; rfl
  have hd₁ : stackSimplex H (((classifyingStack H).obj (op Z)).map
        (SimplexCategory.δ (1 : Fin 3)).op ((α.app (op Z)).app (op ⦋2⦌) p₂)) =
      evalSimp Z 1 (sieveSimp₁ S hZ hV (hZW.trans hWV), stdConstSimp n 1 k) := by
    have hNat₁ := (α.app (op Z)).naturality_apply (SimplexCategory.δ (1 : Fin 3)).op p₂
    refine congrArg (stackSimplex H) (hNat₁.symm.trans (congrArg _ ?_))
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; rfl
  have hSub1 : (torsorResFunctor H hZW).map
        ((evalSimp W 1 (sieveSimp₁ S hW hV hWV, stdConstSimp n 1 k)).map
          (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hd₂).symm ≫
        c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hd₂) :=
    Functor.congr_hom hd₂.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hSub2 : ((evalSimp Z 1 (sieveSimp₁ S hZ hW hZW, stdConstSimp n 1 k)).map
        (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hd₀).symm ≫
        c₂.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hd₀) :=
    Functor.congr_hom hd₀.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hSub3 : ((evalSimp Z 1
        (sieveSimp₁ S hZ hV (hZW.trans hWV), stdConstSimp n 1 k)).map
        (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hd₁).symm ≫
        c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hd₁) :=
    Functor.congr_hom hd₁.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  exact (congrArg (· ≫ sieveMappingTrAt H S n α k hZ hW hZW)
    (torsorRes_eqToHom_sandwich hZW
      (sieveMappingEdge₀ H S n α k hW hV hWV).symm _
      (sieveMappingEdge₁ H S n α k hW hV hWV))).trans
    (composableArrows_two_sandwich c₂ _ _ _ _ _ _ _ _ _ _ _ _ hSub1 hSub2 hSub3)

private def sieveMappingObjAt (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    (k : Fin (n.len + 1)) : SieveSectionObj H S where
  P := sieveMappingPAt H S n α k
  tr := sieveMappingTrAt H S n α k
  tr_id := sieveMappingTr_id H S n α k
  tr_comp := sieveMappingTr_comp H S n α k

private theorem sieveMappingApp_naturality (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    {k₁ k₂ : Fin (n.len + 1)} (hk : k₁ ≤ k₂)
    {W V : Opens X} (hW : W ∈ S) (hV : V ∈ S) (hle : W ≤ V) :
    ((sieveMappingAppAt H S n α hk V hV).res hle).comp
        (sieveMappingTrAt H S n α k₂ hW hV hle) =
      (sieveMappingTrAt H S n α k₁ hW hV hle).comp
        (sieveMappingAppAt H S n α hk W hW) := by
  let evalSimp (V₀ : Opens X) (m : ℕ)
      (p : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op V₀)).obj (op ⦋m⦌)) :
      ComposableArrows (TorsorObj H V₀) m :=
    stackSimplex H ((α.app (op V₀)).app (op ⦋m⦌) p)
  let sA : ((RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)).obj (op W)).obj (op ⦋2⦌) :=
    (⟨ComposableArrows.mk₂
        (homOfLE (show (⟨V, hV⟩ : S) ≤ ⟨V, hV⟩ from le_rfl)).op
        (homOfLE (show (⟨W, hW⟩ : S) ≤ ⟨V, hV⟩ from hle)).op,
      ComposableArrows.mk₂ (homOfLE (le_refl V)).op (homOfLE hle).op,
      ComposableArrows.ext₂ rfl rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _),
      𝟙 (op W)⟩ :
      RelativeNerve.LeftAdjointSimplex (nerveOfSet S) (op W) (op ⦋2⦌))
  let tA : (stdSimplex.{u}.obj n).obj (op ⦋2⦌) :=
    stdSimplex.objMk.{u}
      { toFun := fun i ↦ if i = 0 then k₁ else k₂
        monotone' := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all }
  let sB : ((RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)).obj (op W)).obj (op ⦋2⦌) :=
    (⟨ComposableArrows.mk₂
        (homOfLE (show (⟨W, hW⟩ : S) ≤ ⟨V, hV⟩ from hle)).op
        (homOfLE (show (⟨W, hW⟩ : S) ≤ ⟨W, hW⟩ from le_rfl)).op,
      ComposableArrows.mk₂ (homOfLE hle).op (homOfLE (le_refl W)).op,
      ComposableArrows.ext₂ rfl rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _),
      𝟙 (op W)⟩ :
      RelativeNerve.LeftAdjointSimplex (nerveOfSet S) (op W) (op ⦋2⦌))
  let tB : (stdSimplex.{u}.obj n).obj (op ⦋2⦌) :=
    stdSimplex.objMk.{u}
      { toFun := fun i ↦ if i = 2 then k₂ else k₁
        monotone' := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all }
  let pA : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op W)).obj (op ⦋2⦌) := (sA, tA)
  let pB : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op W)).obj (op ⦋2⦌) := (sB, tB)
  let cA := evalSimp W 2 pA
  let cB := evalSimp W 2 pB
  have hA₂ : stackSimplex H (((classifyingStack H).obj (op W)).map
        (SimplexCategory.δ (2 : Fin 3)).op ((α.app (op W)).app (op ⦋2⦌) pA)) =
      stackSimplex H (((classifyingStack H).map (homOfLE hle).op).app (op ⦋1⦌)
        ((α.app (op V)).app (op ⦋1⦌) (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk))) := by
    let p₁V : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op V)).obj (op ⦋1⦌) :=
      (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk)
    have hNat₂ := (α.app (op W)).naturality_apply (SimplexCategory.δ (2 : Fin 3)).op pA
    have hNatW := natTrans₂_naturality_apply α (homOfLE hle).op (op ⦋1⦌) p₁V
    have hPair : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
          (stdSimplex.{u}.obj n)).obj (op W)).map
          (SimplexCategory.δ (2 : Fin 3)).op pA =
        ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
          (stdSimplex.{u}.obj n)).map (homOfLE hle).op).app (op ⦋1⦌) p₁V := by
      apply Prod.ext
      · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
        · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
        · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
        · exact Subsingleton.elim _ _
      · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
    exact congrArg (stackSimplex H)
      (hNat₂.symm.trans ((congrArg ((α.app (op W)).app (op ⦋1⦌)) hPair).trans hNatW))
  have hA₀ : stackSimplex H (((classifyingStack H).obj (op W)).map
        (SimplexCategory.δ (0 : Fin 3)).op ((α.app (op W)).app (op ⦋2⦌) pA)) =
      evalSimp W 1 (sieveSimp₁ S hW hV hle, stdConstSimp n 1 k₂) := by
    have hNat₀ := (α.app (op W)).naturality_apply (SimplexCategory.δ (0 : Fin 3)).op pA
    refine congrArg (stackSimplex H) (hNat₀.symm.trans (congrArg _ ?_))
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  have hA₁ : stackSimplex H (((classifyingStack H).obj (op W)).map
        (SimplexCategory.δ (1 : Fin 3)).op ((α.app (op W)).app (op ⦋2⦌) pA)) =
      evalSimp W 1 (sieveSimp₁ S hW hV hle, stdEdgeSimp n hk) := by
    have hNat₁ := (α.app (op W)).naturality_apply (SimplexCategory.δ (1 : Fin 3)).op pA
    refine congrArg (stackSimplex H) (hNat₁.symm.trans (congrArg _ ?_))
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  have hB₂ : stackSimplex H (((classifyingStack H).obj (op W)).map
        (SimplexCategory.δ (2 : Fin 3)).op ((α.app (op W)).app (op ⦋2⦌) pB)) =
      evalSimp W 1 (sieveSimp₁ S hW hV hle, stdConstSimp n 1 k₁) := by
    have hNat₂ := (α.app (op W)).naturality_apply (SimplexCategory.δ (2 : Fin 3)).op pB
    refine congrArg (stackSimplex H) (hNat₂.symm.trans (congrArg _ ?_))
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl
  have hB₀ : stackSimplex H (((classifyingStack H).obj (op W)).map
        (SimplexCategory.δ (0 : Fin 3)).op ((α.app (op W)).app (op ⦋2⦌) pB)) =
      evalSimp W 1 (sieveSimp₁ S hW hW le_rfl, stdEdgeSimp n hk) := by
    have hNat₀ := (α.app (op W)).naturality_apply (SimplexCategory.δ (0 : Fin 3)).op pB
    refine congrArg (stackSimplex H) (hNat₀.symm.trans (congrArg _ ?_))
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl
  have hB₁ : stackSimplex H (((classifyingStack H).obj (op W)).map
        (SimplexCategory.δ (1 : Fin 3)).op ((α.app (op W)).app (op ⦋2⦌) pB)) =
      evalSimp W 1 (sieveSimp₁ S hW hV hle, stdEdgeSimp n hk) := by
    have hNat₁ := (α.app (op W)).naturality_apply (SimplexCategory.δ (1 : Fin 3)).op pB
    refine congrArg (stackSimplex H) (hNat₁.symm.trans (congrArg _ ?_))
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl
  have hDiagA : ((evalSimp W 1 (sieveSimp₁ S hW hV hle, stdEdgeSimp n hk)).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hA₁).symm ≫
        cA.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hA₁) :=
    Functor.congr_hom hA₁.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hDiagB : ((evalSimp W 1 (sieveSimp₁ S hW hV hle, stdEdgeSimp n hk)).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hB₁).symm ≫
        cB.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hB₁) :=
    Functor.congr_hom hB₁.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hSubA1 : (torsorResFunctor H hle).map
      ((evalSimp V 1 (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk)).map
        (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hA₂).symm ≫
        cA.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hA₂) :=
    Functor.congr_hom hA₂.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hSubA2 : ((evalSimp W 1 (sieveSimp₁ S hW hV hle, stdConstSimp n 1 k₂)).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hA₀).symm ≫
        cA.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hA₀) :=
    Functor.congr_hom hA₀.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hSubB1 : ((evalSimp W 1 (sieveSimp₁ S hW hV hle, stdConstSimp n 1 k₁)).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hB₂).symm ≫
        cB.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hB₂) :=
    Functor.congr_hom hB₂.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hSubB2 : ((evalSimp W 1 (sieveSimp₁ S hW hW le_rfl, stdEdgeSimp n hk)).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hB₀).symm ≫
        cB.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hB₀) :=
    Functor.congr_hom hB₀.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hL := (congrArg (· ≫ sieveMappingTrAt H S n α k₂ hW hV hle)
    (torsorRes_eqToHom_sandwich hle
      (sieveMappingHom₀ H S n α hk V hV).symm _
      (sieveMappingHom₁ H S n α hk V hV))).trans
    (composableArrows_two_sandwich' cA _ _
      (sieveMappingEdge₀ H S n α k₂ hW hV hle).symm
      (sieveMappingEdge₁ H S n α k₂ hW hV hle)
      _ _ _ _ _ _ hSubA1 hSubA2 hDiagA)
  have hR := composableArrows_two_sandwich' cB
    (sieveMappingEdge₀ H S n α k₁ hW hV hle).symm
    (sieveMappingEdge₁ H S n α k₁ hW hV hle)
    (sieveMappingHom₀ H S n α hk W hW).symm
    (sieveMappingHom₁ H S n α hk W hW)
    _ _ _ _ _ _ hSubB1 hSubB2 hDiagB
  exact hL.trans hR.symm

private theorem sieveMappingMap_id (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    (k : Fin (n.len + 1)) (V : Opens X) (hV : V ∈ S) :
    sieveMappingAppAt H S n α (le_refl k) V hV =
      TorsorHom.id (sieveMappingPAt H S n α k V hV) := by
  let evalSimp (V₀ : Opens X) (m : ℕ)
      (p : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op V₀)).obj (op ⦋m⦌)) :
      ComposableArrows (TorsorObj H V₀) m :=
    stackSimplex H ((α.app (op V₀)).app (op ⦋m⦌) p)
  have hEqSimp : stdEdgeSimp n (le_refl k) = stdConstSimp n 1 k := by
    apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  let p₀ : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op V)).obj (op ⦋0⦌) :=
    (sieveSimp₀ S V hV, stdConstSimp n 0 k)
  have hNatσ := (α.app (op V)).naturality_apply (SimplexCategory.σ (0 : Fin 1)).op p₀
  have hPair : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op V)).map
        (SimplexCategory.σ (0 : Fin 1)).op p₀ =
      (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n (le_refl k)) := by
    rw [hEqSimp]
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; rfl
  have hDeg : evalSimp V 1 (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n (le_refl k)) =
      stackSimplex H (((classifyingStack H).obj (op V)).map
        (SimplexCategory.σ (0 : Fin 1)).op ((α.app (op V)).app (op ⦋0⦌) p₀)) :=
    congrArg (stackSimplex H)
      ((congrArg ((α.app (op V)).app (op ⦋1⦌)) hPair.symm).trans hNatσ)
  have h01 : (evalSimp V 1 (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n (le_refl k))).map
        (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hDeg) ≫
        𝟙 (sieveMappingPAt H S n α k V hV) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hDeg).symm :=
    (Functor.congr_hom hDeg (homOfLE (by decide : (0 : Fin 2) ≤ 1))).trans
      (congrArg (fun u ↦ eqToHom _ ≫ u ≫ eqToHom _)
        (stackSimplex_σ₀_map H ((α.app (op V)).app (op ⦋0⦌) p₀)))
  exact (congrArg (fun u ↦ eqToHom _ ≫ u ≫ eqToHom _) h01).trans
    (eqToHom_id_sandwich _ _ _ _)

private theorem sieveMappingMap_comp (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H)
    {k₁ k₂ k₃ : Fin (n.len + 1)} (hk₁₂ : k₁ ≤ k₂) (hk₂₃ : k₂ ≤ k₃)
    (V : Opens X) (hV : V ∈ S) :
    sieveMappingAppAt H S n α (hk₁₂.trans hk₂₃) V hV =
      (sieveMappingAppAt H S n α hk₁₂ V hV).comp
        (sieveMappingAppAt H S n α hk₂₃ V hV) := by
  let evalSimp (V₀ : Opens X) (m : ℕ)
      (p : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n)).obj (op V₀)).obj (op ⦋m⦌)) :
      ComposableArrows (TorsorObj H V₀) m :=
    stackSimplex H ((α.app (op V₀)).app (op ⦋m⦌) p)
  let s₂c : ((RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)).obj (op V)).obj (op ⦋2⦌) :=
    (⟨ComposableArrows.mk₂
        (homOfLE (show (⟨V, hV⟩ : S) ≤ ⟨V, hV⟩ from le_rfl)).op
        (homOfLE (show (⟨V, hV⟩ : S) ≤ ⟨V, hV⟩ from le_rfl)).op,
      ComposableArrows.mk₂ (homOfLE (le_refl V)).op (homOfLE (le_refl V)).op,
      ComposableArrows.ext₂ rfl rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _),
      𝟙 (op V)⟩ :
      RelativeNerve.LeftAdjointSimplex (nerveOfSet S) (op V) (op ⦋2⦌))
  let t₂c : (stdSimplex.{u}.obj n).obj (op ⦋2⦌) :=
    stdSimplex.objMk.{u}
      { toFun := fun i ↦ if i = 0 then k₁ else if i = 1 then k₂ else k₃
        monotone' := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [hk₁₂.trans hk₂₃] }
  let p₂c : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n)).obj (op V)).obj (op ⦋2⦌) := (s₂c, t₂c)
  let c₂ := evalSimp V 2 p₂c
  have hd₂ : stackSimplex H (((classifyingStack H).obj (op V)).map
        (SimplexCategory.δ (2 : Fin 3)).op ((α.app (op V)).app (op ⦋2⦌) p₂c)) =
      evalSimp V 1 (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk₁₂) := by
    have hNat₂ := (α.app (op V)).naturality_apply (SimplexCategory.δ (2 : Fin 3)).op p₂c
    refine congrArg (stackSimplex H) (hNat₂.symm.trans (congrArg _ ?_))
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  have hd₀ : stackSimplex H (((classifyingStack H).obj (op V)).map
        (SimplexCategory.δ (0 : Fin 3)).op ((α.app (op V)).app (op ⦋2⦌) p₂c)) =
      evalSimp V 1 (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk₂₃) := by
    have hNat₀ := (α.app (op V)).naturality_apply (SimplexCategory.δ (0 : Fin 3)).op p₂c
    refine congrArg (stackSimplex H) (hNat₀.symm.trans (congrArg _ ?_))
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  have hd₁ : stackSimplex H (((classifyingStack H).obj (op V)).map
        (SimplexCategory.δ (1 : Fin 3)).op ((α.app (op V)).app (op ⦋2⦌) p₂c)) =
      evalSimp V 1 (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n (hk₁₂.trans hk₂₃)) := by
    have hNat₁ := (α.app (op V)).naturality_apply (SimplexCategory.δ (1 : Fin 3)).op p₂c
    refine congrArg (stackSimplex H) (hNat₁.symm.trans (congrArg _ ?_))
    apply Prod.ext
    · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      · exact Subsingleton.elim _ _
    · apply stdSimplex.objEquiv.injective; ext i; fin_cases i <;> rfl
  have hSub1 : ((evalSimp V 1 (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk₁₂)).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hd₂).symm ≫
        c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hd₂) :=
    Functor.congr_hom hd₂.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hSub2 : ((evalSimp V 1 (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n hk₂₃)).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hd₀).symm ≫
        c₂.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hd₀) :=
    Functor.congr_hom hd₀.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hSub3 : ((evalSimp V 1
        (sieveSimp₁ S hV hV le_rfl, stdEdgeSimp n (hk₁₂.trans hk₂₃))).map
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
      eqToHom (congrArg (fun d ↦ d.obj 0) hd₁).symm ≫
        c₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫
        eqToHom (congrArg (fun d ↦ d.obj 1) hd₁) :=
    Functor.congr_hom hd₁.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  exact (composableArrows_two_sandwich c₂ _ _ _ _ _ _ _ _ _ _ _ _
    hSub1 hSub2 hSub3).symm

private def sieveMappingHomObj (H : X → AddSubgroup G) (S : Set (Opens X))
    (n : SimplexCategory)
    (α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n) ⟶ classifyingStack H) :
    ComposableArrows (SieveSectionObj H S) n.len where
  obj k := sieveMappingObjAt H S n α k
  map {k₁ k₂} hkHom :=
    ({ app := sieveMappingAppAt H S n α (leOfHom hkHom)
       naturality := sieveMappingApp_naturality H S n α (leOfHom hkHom) } :
      SieveSectionHom (sieveMappingObjAt H S n α k₁) (sieveMappingObjAt H S n α k₂))
  map_id k := SieveSectionHom.ext (sieveMappingMap_id H S n α k)
  map_comp h₁₂ h₂₃ :=
    SieveSectionHom.ext (sieveMappingMap_comp H S n α (leOfHom h₁₂) (leOfHom h₂₃))

private theorem sieveMappingHom_naturality (H : X → AddSubgroup G) (S : Set (Opens X))
    {n₁ n₂ : SimplexCategoryᵒᵖ} (g : n₁ ⟶ n₂) :
    (simplicialPresheafMappingSpace
        (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)) (classifyingStack H)).map g ≫
      TypeCat.ofHom (sieveMappingHomObj H S n₂.unop) =
      TypeCat.ofHom (sieveMappingHomObj H S n₁.unop) ≫
        (nerve (SieveSectionObj H S)).map g := by
  apply ConcreteCategory.hom_ext
  intro α₀
  let α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
      (stdSimplex.{u}.obj n₁.unop) ⟶ classifyingStack H := α₀
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun k₁ k₂ hk ↦ ?_)
  · have hP_eq : ∀ (V : Opens X) (hV : V ∈ S),
        (stackSimplex H ((α.app (op V)).app (op ⦋0⦌)
          (sieveSimp₀ S V hV, (stdSimplex.{u}.map g.unop).app (op ⦋0⦌)
            (stdConstSimp n₂.unop 0 k)))).obj 0 =
        (stackSimplex H ((α.app (op V)).app (op ⦋0⦌)
          (sieveSimp₀ S V hV, stdConstSimp n₁.unop 0 (g.unop.toOrderHom k)))).obj 0 :=
      fun V hV ↦ by
      have hEq0 : (stdSimplex.{u}.map g.unop).app (op ⦋0⦌) (stdConstSimp n₂.unop 0 k) =
          stdConstSimp n₁.unop 0 (g.unop.toOrderHom k) := by
        apply stdSimplex.objEquiv.injective; ext i; rfl
      exact congrArg
        (fun t ↦ (stackSimplex H ((α.app (op V)).app (op ⦋0⦌) (sieveSimp₀ S V hV, t))).obj 0) hEq0
    refine SieveSectionObj.ext (funext fun V ↦ funext fun hV ↦ hP_eq V hV)
      (fun {W V} hW hV hle ↦ by
        have hEqC : (stdSimplex.{u}.map g.unop).app (op ⦋1⦌) (stdConstSimp n₂.unop 1 k) =
            stdConstSimp n₁.unop 1 (g.unop.toOrderHom k) := by
          apply stdSimplex.objEquiv.injective; ext i; rfl
        exact eqToHom_map_heq
          (congrArg (fun t ↦ stackSimplex H ((α.app (op W)).app (op ⦋1⦌)
            (sieveSimp₁ S hW hV hle, t))) hEqC)
          (congrArg (TorsorObj.res hle) (hP_eq V hV)) (hP_eq W hW) _ _ _ _)
  · apply SieveSectionHom.ext
    intro V hV
    rw [sieveSection_eqToHom_sandwich_app]
    have hEqE : (stdSimplex.{u}.map g.unop).app (op ⦋1⦌)
        (stdEdgeSimp n₂.unop (leOfHom hk)) =
        stdEdgeSimp n₁.unop (g.unop.toOrderHom.monotone (leOfHom hk)) := by
      apply stdSimplex.objEquiv.injective
      ext i; fin_cases i <;> rfl
    exact eqToHom_map_sandwich_eq
      (congrArg (fun t ↦ stackSimplex H ((α.app (op V)).app (op ⦋1⦌)
        (sieveSimp₁ S hV hV le_rfl, t))) hEqE)
      _ _ _ _ _ _

private def sieveMappingHom (H : X → AddSubgroup G) (S : Set (Opens X)) :
    simplicialPresheafMappingSpace
      (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)) (classifyingStack H) ⟶
      nerve (SieveSectionObj H S) where
  app n := TypeCat.ofHom (sieveMappingHomObj H S n.unop)
  naturality _ _ g := sieveMappingHom_naturality H S g

private def sieveMappingInv (H : X → AddSubgroup G) (S : Set (Opens X)) :
    nerve (SieveSectionObj H S) ⟶
      simplicialPresheafMappingSpace
        (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)) (classifyingStack H) :=
    { app := fun n ↦ TypeCat.ofHom fun c ↦
        { app := fun V ↦
            { app := fun m ↦ TypeCat.ofHom fun ⟨s, t⟩ ↦
                (invSieveSimplex c V m s t : ((classifyingStack H).obj V).obj m)
              naturality := fun {m₁ m₂} f ↦ by
                apply ConcreteCategory.hom_ext
                rintro ⟨s, t⟩
                show stackSimplex H (V := V.unop) _ = stackSimplex H (V := V.unop) _
                exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
                  eqToHom_self_conj_eq _ _ _ _ rfl }
          naturality := fun {V₁ V₂} f ↦ by
            apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext
            rintro ⟨s, t⟩
            show stackSimplex H (V := V₂.unop) _ = stackSimplex H (V := V₂.unop) _
            exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
              eqToHom_self_conj_eq _ _ _ _ rfl }
      naturality := fun {n₁ n₂} g ↦ by
        apply ConcreteCategory.hom_ext
        intro c
        apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
        apply ConcreteCategory.hom_ext
        rintro ⟨s, t⟩
        show stackSimplex H (V := V.unop) _ = stackSimplex H (V := V.unop) _
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
          eqToHom_self_conj_eq _ _ _ _ rfl }

private theorem sieveMapping_hom_inv_id (H : X → AddSubgroup G) (S : Set (Opens X)) :
    sieveMappingHom H S ≫ sieveMappingInv H S =
      𝟙 (simplicialPresheafMappingSpace
        (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)) (classifyingStack H)) := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext
    intro α₀
    let α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
        (stdSimplex.{u}.obj n.unop) ⟶ classifyingStack H := α₀
    let evalSimp (V : Opens X) (m : ℕ)
        (p : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
          (stdSimplex.{u}.obj n.unop)).obj (op V)).obj (op ⦋m⦌)) :
        ComposableArrows (TorsorObj H V) m :=
      stackSimplex H ((α.app (op V)).app (op ⦋m⦌) p)
    apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext
    rintro ⟨s, t⟩
    let s' : RelativeNerve.LeftAdjointSimplex (nerveOfSet S) (op V.unop) m := s
    show stackSimplex H (V := V.unop) _ = stackSimplex H (V := V.unop) _
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i₁ i₂ hij ↦ ?_)
    · let W_i : S := (s'.simplex.obj i).unop
      let k_i : Fin (n.unop.len + 1) := (stdSimplex.objEquiv t).toOrderHom i
      let vMap : ⦋0⦌ ⟶ m.unop := SimplexCategory.const ⦋0⦌ m.unop i
      have hVle : V.unop ≤ W_i.1 := le_vertex_of_leftAdjointSimplex s' i
      let p_st : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
          (stdSimplex.{u}.obj n.unop)).obj V).obj m := (s, t)
      let p_0 : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
          (stdSimplex.{u}.obj n.unop)).obj (op W_i.1)).obj (op ⦋0⦌) :=
        (sieveSimp₀ S W_i.1 W_i.2, stdConstSimp n.unop 0 k_i)
      have hNatM := (α.app V).naturality_apply vMap.op p_st
      have hNatV := natTrans₂_naturality_apply α (homOfLE hVle).op (op ⦋0⦌) p_0
      have hPairEq : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
            (stdSimplex.{u}.obj n.unop)).obj V).map vMap.op p_st =
          ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
            (stdSimplex.{u}.obj n.unop)).map (homOfLE hVle).op).app (op ⦋0⦌) p_0 := by
        apply Prod.ext
        · refine leftAdjointSimplex_opens_ext ?_ ?_
          · exact ComposableArrows.ext₀ rfl
          · exact ComposableArrows.ext₀ (Functor.congr_obj s'.over i).symm
        · apply stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl
      have h1 : ((classifyingStack H).obj V).map vMap.op ((α.app V).app m p_st) =
          ((classifyingStack H).map (homOfLE hVle).op).app (op ⦋0⦌)
            ((α.app (op W_i.1)).app (op ⦋0⦌) p_0) :=
        hNatM.symm.trans ((congrArg ((α.app V).app (op ⦋0⦌)) hPairEq).trans hNatV)
      exact (congrArg (fun c ↦ (stackSimplex H (V := V.unop) c).obj 0) h1).symm
    · let W₁ : S := (s'.simplex.obj i₁).unop
      let W₂ : S := (s'.simplex.obj i₂).unop
      let k₁ : Fin (n.unop.len + 1) := (stdSimplex.objEquiv t).toOrderHom i₁
      let k₂ : Fin (n.unop.len + 1) := (stdSimplex.objEquiv t).toOrderHom i₂
      have hW₁₂ : W₂.1 ≤ W₁.1 :=
        leOfHom (s'.simplex.map (homOfLE (leOfHom hij))).unop
      have hk₁₂ : k₁ ≤ k₂ :=
        (stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom hij)
      have hVle₂ : V.unop ≤ W₂.1 := le_vertex_of_leftAdjointSimplex s' i₂
      let eMap : ⦋1⦌ ⟶ m.unop :=
        SimplexCategory.mkHom
          { toFun := fun j ↦ if j = 0 then i₁ else i₂
            monotone' := fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;> simp_all [leOfHom hij] }
      let sEdge := sieveSimp₁ S W₂.2 W₁.2 hW₁₂
      let tEdge : (stdSimplex.{u}.obj n.unop).obj (op ⦋1⦌) := stdEdgeSimp n.unop hk₁₂
      let p_st : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
          (stdSimplex.{u}.obj n.unop)).obj V).obj m := (s, t)
      let pEdge : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
          (stdSimplex.{u}.obj n.unop)).obj (op W₂.1)).obj (op ⦋1⦌) := (sEdge, tEdge)
      have hNatE := (α.app V).naturality_apply eMap.op p_st
      have hNatVE := natTrans₂_naturality_apply α (homOfLE hVle₂).op (op ⦋1⦌) pEdge
      have hPairE : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
            (stdSimplex.{u}.obj n.unop)).obj V).map eMap.op p_st =
          ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
            (stdSimplex.{u}.obj n.unop)).map (homOfLE hVle₂).op).app (op ⦋1⦌) pEdge := by
        apply Prod.ext
        · refine leftAdjointSimplex_opens_ext ?_ ?_
          · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
          · exact ComposableArrows.ext₁
              (Functor.congr_obj s'.over i₁).symm
              (Functor.congr_obj s'.over i₂).symm
              (Subsingleton.elim _ _)
        · apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl
      have hEdgeEq : stackSimplex H (V := V.unop)
            (((classifyingStack H).obj V).map eMap.op ((α.app V).app m p_st)) =
          stackSimplex H (V := V.unop)
            (((classifyingStack H).map (homOfLE hVle₂).op).app (op ⦋1⦌)
              ((α.app (op W₂.1)).app (op ⦋1⦌) pEdge)) :=
        congrArg (stackSimplex H (V := V.unop))
          (hNatE.symm.trans ((congrArg ((α.app V).app (op ⦋1⦌)) hPairE).trans hNatVE))
      let sB : ((RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)).obj (op W₂.1)).obj (op ⦋2⦌) :=
        (⟨ComposableArrows.mk₂
            (homOfLE (show W₂ ≤ W₁ from hW₁₂)).op
            (homOfLE (show W₂ ≤ W₂ from le_rfl)).op,
          ComposableArrows.mk₂ (homOfLE hW₁₂).op (homOfLE (le_refl W₂.1)).op,
          ComposableArrows.ext₂ rfl rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _),
          𝟙 (op W₂.1)⟩ :
          RelativeNerve.LeftAdjointSimplex (nerveOfSet S) (op W₂.1) (op ⦋2⦌))
      let tB : (stdSimplex.{u}.obj n.unop).obj (op ⦋2⦌) :=
        stdSimplex.objMk.{u}
          { toFun := fun j ↦ if j = 2 then k₂ else k₁
            monotone' := fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;> simp_all }
      let pB : ((presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S))
          (stdSimplex.{u}.obj n.unop)).obj (op W₂.1)).obj (op ⦋2⦌) := (sB, tB)
      let cB := evalSimp W₂.1 2 pB
      have hB₂ : stackSimplex H (((classifyingStack H).obj (op W₂.1)).map
            (SimplexCategory.δ (2 : Fin 3)).op ((α.app (op W₂.1)).app (op ⦋2⦌) pB)) =
          evalSimp W₂.1 1 (sEdge, stdConstSimp n.unop 1 k₁) := by
        have hNat₂ := (α.app (op W₂.1)).naturality_apply (SimplexCategory.δ (2 : Fin 3)).op pB
        refine congrArg (stackSimplex H) (hNat₂.symm.trans (congrArg _ ?_))
        apply Prod.ext
        · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
          · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
          · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
          · exact Subsingleton.elim _ _
        · apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl
      let sRefl := sieveSimp₁ S W₂.2 W₂.2 le_rfl
      have hB₀ : stackSimplex H (((classifyingStack H).obj (op W₂.1)).map
            (SimplexCategory.δ (0 : Fin 3)).op ((α.app (op W₂.1)).app (op ⦋2⦌) pB)) =
          evalSimp W₂.1 1 (sRefl, tEdge) := by
        have hNat₀ := (α.app (op W₂.1)).naturality_apply (SimplexCategory.δ (0 : Fin 3)).op pB
        refine congrArg (stackSimplex H) (hNat₀.symm.trans (congrArg _ ?_))
        apply Prod.ext
        · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
          · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
          · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
          · exact Subsingleton.elim _ _
        · apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl
      have hB₁ : stackSimplex H (((classifyingStack H).obj (op W₂.1)).map
            (SimplexCategory.δ (1 : Fin 3)).op ((α.app (op W₂.1)).app (op ⦋2⦌) pB)) =
          evalSimp W₂.1 1 pEdge := by
        have hNat₁ := (α.app (op W₂.1)).naturality_apply (SimplexCategory.δ (1 : Fin 3)).op pB
        refine congrArg (stackSimplex H) (hNat₁.symm.trans (congrArg _ ?_))
        apply Prod.ext
        · refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
          · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
          · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
          · exact Subsingleton.elim _ _
        · apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl
      let c_st : ComposableArrows (TorsorObj H V.unop) m.unop.len :=
        stackSimplex H (V := V.unop) ((α.app V).app m p_st)
      have hMap1 : (evalSimp W₂.1 1 (sEdge, stdConstSimp n.unop 1 k₁)).map
          (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
          eqToHom (congrArg (fun d ↦ d.obj 0) hB₂).symm ≫
            cB.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
            eqToHom (congrArg (fun d ↦ d.obj 1) hB₂) :=
        Functor.congr_hom hB₂.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
      have hMap2 : (evalSimp W₂.1 1 (sRefl, tEdge)).map
          (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
          eqToHom (congrArg (fun d ↦ d.obj 0) hB₀).symm ≫
            cB.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫
            eqToHom (congrArg (fun d ↦ d.obj 1) hB₀) :=
        Functor.congr_hom hB₀.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
      have hSubE : c_st.map hij =
          eqToHom (congrArg (fun d ↦ d.obj 0) hEdgeEq) ≫
            (torsorResFunctor H hVle₂).map ((evalSimp W₂.1 1 pEdge).map
              (homOfLE (by decide : (0 : Fin 2) ≤ 1))) ≫
            eqToHom (congrArg (fun d ↦ d.obj 1) hEdgeEq).symm := by
        have hijEq : hij = homOfLE (leOfHom hij) := Subsingleton.elim _ _
        rw [hijEq]
        exact Functor.congr_hom hEdgeEq (homOfLE (by decide : (0 : Fin 2) ≤ 1))
      have hSub3 : (evalSimp W₂.1 1 pEdge).map
          (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
          eqToHom (congrArg (fun d ↦ d.obj 0) hB₁).symm ≫
            cB.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫
            eqToHom (congrArg (fun d ↦ d.obj 1) hB₁) :=
        Functor.congr_hom hB₁.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))
      have hBeforeRes :=
        composableArrows_two_sandwich' cB
          (sieveMappingEdge₀ H S n.unop α k₁ W₂.2 W₁.2 hW₁₂).symm
          (sieveMappingEdge₁ H S n.unop α k₁ W₂.2 W₁.2 hW₁₂)
          (sieveMappingHom₀ H S n.unop α hk₁₂ W₂.1 W₂.2).symm
          (sieveMappingHom₁ H S n.unop α hk₁₂ W₂.1 W₂.2)
          _ _ _ _ _ _ hMap1 hMap2 hSub3
      have hAfterRes :=
        (torsorRes_comp_eq hVle₂
          (sieveMappingTrAt H S n.unop α k₁ W₂.2 W₁.2 hW₁₂)
          (sieveMappingAppAt H S n.unop α hk₁₂ W₂.1 W₂.2)).trans
          ((congrArg (torsorResFunctor H hVle₂).map hBeforeRes).trans
            (torsorRes_eqToHom_sandwich hVle₂ _ _ _))
      refine Eq.trans ?_ (congrArg (fun u ↦ eqToHom _ ≫ u ≫ eqToHom _) hSubE.symm)
      exact hAfterRes.trans
        (eqToHom_double_sandwich _ (congrArg (fun d ↦ d.obj 0) hEdgeEq) _
          (congrArg (fun d ↦ d.obj 1) hEdgeEq).symm _).symm

private theorem sieveMapping_inv_hom_id (H : X → AddSubgroup G) (S : Set (Opens X)) :
    sieveMappingInv H S ≫ sieveMappingHom H S = 𝟙 (nerve (SieveSectionObj H S)) := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext
    intro c
    let c' : ComposableArrows (SieveSectionObj H S) n.unop.len := c
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun k₁ k₂ hk ↦ ?_)
    · refine SieveSectionObj.ext rfl fun {W V} hW hV hle ↦ heq_of_eq ?_
      change sieveMappingTrAt H S n.unop ((sieveMappingInv H S).app n c) k hW hV hle =
        (c'.obj k).tr hW hV hle
      dsimp only [sieveMappingTrAt]
      refine (eqToHom_self_conj_eq _ _ _ _ rfl).symm.trans ?_
      have hIdK : homOfLE
          ((stdSimplex.objEquiv (stdConstSimp.{u} n.unop 1 k)).toOrderHom.monotone
            (leOfHom (homOfLE (by decide : (0 : Fin 2) ≤ 1)))) = 𝟙 k :=
        Subsingleton.elim _ _
      have hAppId : (c'.map (homOfLE
          ((stdSimplex.objEquiv (stdConstSimp.{u} n.unop 1 k)).toOrderHom.monotone
            (leOfHom (homOfLE (by decide : (0 : Fin 2) ≤ 1)))))).app W hW =
          TorsorHom.id ((c'.obj k).P W hW) :=
        (congrArg (fun f ↦ (c'.map f).app W hW) hIdK).trans
          (congrArg (fun φ ↦ φ.app W hW) (c'.map_id k))
      exact (torsorRes_self_eq _ _).trans
        ((congrArg (((c'.obj k).tr hW hV hle).comp) hAppId).trans
          (TorsorHom.comp_id ((c'.obj k).tr hW hV hle)))
    · apply SieveSectionHom.ext
      intro V hV
      rw [sieveSection_eqToHom_sandwich_app]
      refine Eq.trans ?_ (eqToHom_self_conj_eq _ _ _ _ rfl)
      change sieveMappingAppAt H S n.unop ((sieveMappingInv H S).app n c) (leOfHom hk) V hV =
        (c'.map hk).app V hV
      dsimp only [sieveMappingAppAt]
      refine (eqToHom_self_conj_eq _ _ _ _ rfl).symm.trans ?_
      let hk' := homOfLE
        ((stdSimplex.objEquiv (stdEdgeSimp.{u} n.unop (leOfHom hk))).toOrderHom.monotone
          (leOfHom (homOfLE (by decide : (0 : Fin 2) ≤ 1))))
      have hhk : hk' = hk := Subsingleton.elim _ _
      have hTrId : ((c'.obj k₁).tr hV hV
          (leOfHom ((sieveSimp₁ S hV hV le_rfl :
            RelativeNerve.LeftAdjointSimplex (nerveOfSet S) (op V) (op ⦋1⦌)).simplex.map
              (homOfLE (by decide : (0 : Fin 2) ≤ 1))).unop) :
            TorsorHom ((c'.obj k₁).P V hV) ((c'.obj k₁).P V hV)) =
          TorsorHom.id ((c'.obj k₁).P V hV) :=
        (c'.obj k₁).tr_id V hV
      have hAppEq : (c'.map hk').app V hV = (c'.map hk).app V hV :=
        congrArg (fun f ↦ (c'.map f).app V hV) hhk
      exact (torsorRes_self_eq _ _).trans
        ((congrArg
            (fun (u : TorsorHom ((c'.obj k₁).P V hV) ((c'.obj k₁).P V hV)) ↦
              u.comp ((c'.map hk').app V hV))
            hTrId).trans
          ((congrArg ((TorsorHom.id ((c'.obj k₁).P V hV)).comp) hAppEq).trans
            (TorsorHom.id_comp ((c'.map hk).app V hV))))

/-- Explicit isomorphism between `simplicialPresheafMappingSpace (leftAdjointFunctor (nerveOfSet S))`
into `classifyingStack H` and `nerve (SieveSectionObj H S)`. -/
private def sieveMappingSpaceIsoNerve (H : X → AddSubgroup G) (S : Set (Opens X)) :
    simplicialPresheafMappingSpace
      (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet S)) (classifyingStack H) ≅
      nerve (SieveSectionObj H S) where
  hom := sieveMappingHom H S
  inv := sieveMappingInv H S
  hom_inv_id := sieveMapping_hom_inv_id H S
  inv_hom_id := sieveMapping_inv_hom_id H S

private theorem sieveMappingSpaceIsoNerve_naturality (H : X → AddSubgroup G)
    {S T : Set (Opens X)} (h : S ⊆ T) :
    simplicialPresheafMappingPrecomp (classifyingStack H)
        (RelativeNerve.leftAdjointFunctor.map
          (Over.homMk (nerveOfSetMap h) (nerveOfSetMap_hom h) : nerveOfSet S ⟶ nerveOfSet T)) ≫
      (sieveMappingSpaceIsoNerve H S).hom =
      (sieveMappingSpaceIsoNerve H T).hom ≫ nerveMap (restrictSieveSection H h) := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext
  intro α₀
  let α : presheafTensor (RelativeNerve.leftAdjointFunctor.obj (nerveOfSet T))
      (stdSimplex.{u}.obj n.unop) ⟶ classifyingStack H := α₀
  let kMap : nerveOfSet S ⟶ nerveOfSet T :=
    Over.homMk (nerveOfSetMap h) (nerveOfSetMap_hom h)
  have hSimp₀ (V : Opens X) (hV : V ∈ S) :
      ((RelativeNerve.leftAdjointFunctor.map kMap).app (op V)).app (op ⦋0⦌)
        (sieveSimp₀ S V hV) = sieveSimp₀ T V (h hV) := by
    refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
    · exact ComposableArrows.ext₀ rfl
    · exact ComposableArrows.ext₀ rfl
    · exact Subsingleton.elim _ _
  have hSimp₁ {W V : Opens X} (hW : W ∈ S) (hV : V ∈ S) (hle : W ≤ V) :
      ((RelativeNerve.leftAdjointFunctor.map kMap).app (op W)).app (op ⦋1⦌)
        (sieveSimp₁ S hW hV hle) = sieveSimp₁ T (h hW) (h hV) hle := by
    refine leftAdjointSimplex_ext ?_ ?_ (heq_of_eq ?_)
    · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    · exact Subsingleton.elim _ _
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun k₁ k₂ hk ↦ ?_)
  · have hP_eq : ∀ (V : Opens X) (hV : V ∈ S),
        (stackSimplex H ((α.app (op V)).app (op ⦋0⦌)
          (((RelativeNerve.leftAdjointFunctor.map kMap).app (op V)).app (op ⦋0⦌)
            (sieveSimp₀ S V hV), stdConstSimp n.unop 0 k))).obj 0 =
        (stackSimplex H ((α.app (op V)).app (op ⦋0⦌)
          (sieveSimp₀ T V (h hV), stdConstSimp n.unop 0 k))).obj 0 := fun V hV ↦
      congrArg (fun s ↦ (stackSimplex H ((α.app (op V)).app (op ⦋0⦌)
        (s, stdConstSimp n.unop 0 k))).obj 0) (hSimp₀ V hV)
    refine SieveSectionObj.ext (funext fun V ↦ funext fun hV ↦ hP_eq V hV)
      (fun {W V} hW hV hle ↦
        eqToHom_map_heq
          (congrArg (fun s ↦ stackSimplex H ((α.app (op W)).app (op ⦋1⦌)
            (s, stdConstSimp n.unop 1 k))) (hSimp₁ hW hV hle))
          (congrArg (TorsorObj.res hle) (hP_eq V hV)) (hP_eq W hW) _ _ _ _)
  · apply SieveSectionHom.ext
    intro V hV
    rw [sieveSection_eqToHom_sandwich_app]
    exact eqToHom_map_sandwich_eq
      (congrArg (fun s ↦ stackSimplex H ((α.app (op V)).app (op ⦋1⦌)
        (s, stdEdgeSimp n.unop (leOfHom hk)))) (hSimp₁ hV hV le_rfl))
      _ _ _ _ _ _

section ModelInstances

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

private theorem hasTwoOutOfThree_simplicialGeometricWeakEquivalences :
    simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

attribute [local instance] hasTwoOutOfThree_simplicialGeometricWeakEquivalences

/-- **Genuine open-cover descent (`IsSimplicialPresheafSheaf`) for `classifyingStack H`.**
The nerve of the torsor groupoid stack `classifyingStack H : (Opens X)ᵒᵖ ⥤ SSet.{u}` is a strict
simplicial sheaf for arbitrary open covers of every open subset `U : Opens X`. -/
theorem isSimplicialPresheafSheaf_classifyingStack (H : X → AddSubgroup G) :
    IsSimplicialPresheafSheaf
      (fun (U : Opens X) (S : Set (Opens X)) ↦ (U : Set X) ⊆ ⋃ V ∈ S, (V : Set X))
      (classifyingStack H) := by
  intro U S hS hU hCov
  have hSub : S ⊆ Set.Iic U := fun V hV ↦ Set.mem_Iic.mpr (hU V hV)
  let k : nerveOfSet S ⟶ nerveOfSet (Set.Iic U) := Over.homMk (nerveOfSetMap hSub) rfl
  let a := freeDiagramToSieve S hS
  let b : RelativeNerve.leftAdjointFunctor.obj (nerveOfSet (Set.Iic U)) ⟶
      representableSimplicialPresheaf U :=
    freeDiagramToSieve (Set.Iic U) (IsLowerSet.Iic U)
  let := RelativeNerve.isCofibrant_leftAdjointFunctor_obj (nerveOfSet S)
  let := RelativeNerve.isCofibrant_leftAdjointFunctor_obj (nerveOfSet (Set.Iic U))
  let := isCofibrant_representableSimplicialPresheaf U
  let : WeakEquivalence a := weakEquivalence_freeDiagramToSieve S hS
  let : WeakEquivalence b := weakEquivalence_freeDiagramToSieve (Set.Iic U) (IsLowerSet.Iic U)
  have hF := kanComplex_classifyingStack H
  have hb := weakEquivalence_mappingPrecomp hF b
  have hk : a ≫ sieveInclusion hS hU = RelativeNerve.leftAdjointFunctor.map k ≫ b := rfl
  rw [isLocalAtCoveringSieve_iff_of_cofibrant (classifyingStack H) hF hS hU a, hk,
    simplicialPresheafMappingPrecomp_comp]
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ hb ?_
  have : (restrictSieveSection H hSub).IsEquivalence :=
    isEquivalence_restrictSieveSection H hS hU hCov
  have hNerveWeq : simplicialGeometricWeakEquivalences (nerveMap (restrictSieveSection H hSub)) :=
    simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence (restrictSieveSection H hSub)
  have hComm := sieveMappingSpaceIsoNerve_naturality H hSub
  have hFac : simplicialPresheafMappingPrecomp (classifyingStack H)
        (RelativeNerve.leftAdjointFunctor.map k) =
      (sieveMappingSpaceIsoNerve H (Set.Iic U)).hom ≫
        nerveMap (restrictSieveSection H hSub) ≫
        (sieveMappingSpaceIsoNerve H S).inv := by
    rw [← Category.assoc, ← hComm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hFac]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hNerveWeq
      (simplicialGeometricWeakEquivalences.of_isIso _))

end ModelInstances

/-- **`IsSheaf` in `Shv(X)` for `classifyingStack H`.** -/
theorem isSheaf_classifyingStack (H : X → AddSubgroup G) :
    IsSheaf (strictPresheafDiagramOfSpace (classifyingStack H) (kanComplex_classifyingStack H)) :=
  (isSimplicialPresheafSheaf_iff_isSheaf _ (classifyingStack H)
    (kanComplex_classifyingStack H)).1 (isSimplicialPresheafSheaf_classifyingStack H)

/-- **`IsHeytingKanSheaf` for `classifyingStack H`.** -/
theorem isHeytingKanSheaf_classifyingStack (H : X → AddSubgroup G) :
    IsHeytingKanSheaf (classifyingStack H) :=
  (isSheaf_classifyingStack H).isHeytingKanSheaf_strict

/-- Direct image `pushforwardSheaf hπ F` along *any* continuous map `π : X → Y` (not necessarily
spectral) preserves the open-cover `IsSheaf` property of strict Kan presheaves. -/
theorem isSheaf_pushforwardSheaf_of_continuous {Y : Type u} [TopologicalSpace Y]
    {π : X → Y} (hπ : Continuous π) {F : (Opens X)ᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ V, (F.obj V).KanComplex)
    (hs : IsSheaf (strictPresheafDiagramOfSpace F hF)) :
    IsSheaf (strictPresheafDiagramOfSpace (pushforwardSheaf hπ F) (fun _ ↦ hF _)) := by
  let pLift : C(ULift.{u + 1} X, ULift.{u + 1} Y) :=
    ⟨fun x ↦ ULift.up (π x.down), continuous_uliftUp.comp (hπ.comp continuous_uliftDown)⟩
  have hDiagEq : strictPresheafDiagramOfSpace (pushforwardSheaf hπ F) (fun _ ↦ hF _) =
      nerveMap (preimageOpens pLift).monotone.functor.op ≫ strictPresheafDiagramOfSpace F hF := by
    dsimp only [strictPresheafDiagramOfSpace, strictPresheafDiagram, pushforwardSheaf]
    rw [← strictKanDiagramNerve_restrict]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ strictKanDiagramNerve F hF) (uliftNerve_hom_ext fun _ ↦ ?_)
    exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
  rw [hDiagEq]
  exact isSheaf_comp_preimageOpens pLift hs

/-- Direct image `pushforwardSheaf hπ F` along *any* continuous map `π : X → Y` preserves
`IsSimplicialPresheafSheaf` for open covers. -/
theorem isSimplicialPresheafSheaf_pushforwardSheaf_of_continuous {Y : Type u} [TopologicalSpace Y]
    {π : X → Y} (hπ : Continuous π) {F : (Opens X)ᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ V, (F.obj V).KanComplex)
    (hs : IsSimplicialPresheafSheaf
      (fun (U : Opens X) (S : Set (Opens X)) ↦ (U : Set X) ⊆ ⋃ V ∈ S, (V : Set X)) F) :
    IsSimplicialPresheafSheaf
      (fun (U : Opens Y) (S : Set (Opens Y)) ↦ (U : Set Y) ⊆ ⋃ V ∈ S, (V : Set Y))
      (pushforwardSheaf hπ F) :=
  (isSimplicialPresheafSheaf_iff_isSheaf _ (pushforwardSheaf hπ F) (fun _ ↦ hF _)).2
    (isSheaf_pushforwardSheaf_of_continuous hπ hF
      ((isSimplicialPresheafSheaf_iff_isSheaf _ F hF).1 hs))

/-- Direct image `pushforwardSheaf hπ F` of an open-cover sheaf of Kan complexes along *any*
continuous map `π : X → Y` (even non-spectral) is a `IsHeytingKanSheaf` on `Y`. -/
theorem isHeytingKanSheaf_pushforwardSheaf_of_isSheaf {Y : Type u} [TopologicalSpace Y]
    {π : X → Y} (hπ : Continuous π) {F : (Opens X)ᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ V, (F.obj V).KanComplex)
    (hs : IsSheaf (strictPresheafDiagramOfSpace F hF)) :
    IsHeytingKanSheaf (pushforwardSheaf hπ F) :=
  (isSheaf_pushforwardSheaf_of_continuous hπ hF hs).isHeytingKanSheaf_strict

/-- **Strong `0`-connectivity of `classifyingStack H` on any `≤ 1`-dimensional Heyting space.** -/
theorem isStronglyConnective_classifyingStack_zero [IsHeytingSpace X]
    (hDimX : HasHeytingDimLE X ((1 : ℕ) : Ordinal.{u})) (H : X → AddSubgroup G) :
    IsStronglyConnective (classifyingStack H) 0 := by
  intro U hUc m ζ
  rcases m with _ | _ | m'
  · have : IsEmpty (closure (∅ : Set X) : Set X) := by simp
    refine ⟨∅, isCocompactClosedIn_empty U.isOpen hUc, hasHeytingDimLTInt_of_isEmpty _ _,
      PUnit.{u + 1}, fun _ ↦ U, fun _ ↦ le_rfl,
      (Set.iUnion_const (U : Set X)).trans (Set.sdiff_empty (s := (U : Set X))).symm, fun _ ↦ ?_⟩
    let v : ((classifyingStack H).obj (op U)) _⦋0⦌ := ComposableArrows.mk₀ (TorsorObj.trivial H U)
    exact ⟨SSet.yonedaEquiv.symm v, SSet.boundary.hom_ext₀⟩
  · have : IsEmpty (closure (∅ : Set X) : Set X) := by simp
    let v₁ := SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 2) ≫ ζ)
    let v₀ := SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2) ≫ ζ)
    let P₀ : TorsorObj H U := v₁.obj 0
    let P₁ : TorsorObj H U := v₀.obj 0
    let Uα : U → Opens X := fun x ↦ U ⊓ P₀.nbhd x.1 x.2 ⊓ P₁.nbhd x.1 x.2
    have hLe : ∀ x : U, Uα x ≤ U := fun _ ↦ inf_le_left.trans inf_le_left
    have hCov : (⋃ x : U, (Uα x : Set X)) = (U : Set X) \ ∅ := by
      rw [Set.sdiff_empty]
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset fun x ↦ hLe x
      · intro x hxU
        exact Set.mem_iUnion.mpr ⟨⟨x, hxU⟩, mem_inf₃ hxU (P₀.mem_nbhd x hxU) (P₁.mem_nbhd x hxU)⟩
    refine ⟨∅, isCocompactClosedIn_empty U.isOpen hUc, hasHeytingDimLTInt_of_isEmpty _ _,
      U, Uα, hLe, hCov, fun x ↦ ?_⟩
    let α₀ : TorsorHom (TorsorObj.trivial H (Uα x)) (P₀.res (hLe x)) :=
      TorsorHom.localTrivialization P₀ (hLe x) x.1 x.2 (inf_le_left.trans inf_le_right)
    let α₁ : TorsorHom (TorsorObj.trivial H (Uα x)) (P₁.res (hLe x)) :=
      TorsorHom.localTrivialization P₁ (hLe x) x.1 x.2 inf_le_right
    let e : ((classifyingStack H).obj (op (Uα x))) _⦋1⦌ :=
      ComposableArrows.mk₁ (α₀.inv.comp α₁)
    refine ⟨SSet.yonedaEquiv.symm e, ?_⟩
    apply SSet.boundary.hom_ext
    intro i
    fin_cases i
    · apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.boundary.ι_ι, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact ComposableArrows.ext₀ rfl
    · apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.boundary.ι_ι, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact ComposableArrows.ext₀ rfl
  · have hKU : IsCocompactClosedIn (U : Set X) (U : Set X) := isCocompactClosedIn_self (U : Set X)
    have hClCocomp : IsCocompactClosed (closure (U : Set X)) :=
      hKU.isCocompactClosed_closure U.isOpen hUc
    have hDimCl1 : HasHeytingDimLE (closure (U : Set X)) ((1 : ℕ) : Ordinal.{u}) :=
      hDimX.of_cocompactClosed hClCocomp
    have hDimClLT : HasHeytingDimLTInt (closure (U : Set X) : Set X)
        (((m' + 2 : ℕ) : ℤ) - 0) :=
      ((hasHeytingDimLTInt_nat_succ 1).2 hDimCl1).mono (by omega)
    refine ⟨(U : Set X), hKU, hDimClLT, PEmpty.{u + 1}, PEmpty.elim, fun a ↦ a.elim, ?_,
      fun a ↦ a.elim⟩
    rw [Set.sdiff_self]
    exact Set.iUnion_of_empty _

/-- On any Heyting space `Y` of Heyting dimension `≤ 1`, every presheaf assigning a nonempty value
to every open set (in particular `pushforwardSheaf hπ (classifyingStack H)`) is strongly
`(-1)`-connective. -/
theorem isStronglyConnective_neg_one_of_dim_one {Y : Type u} [TopologicalSpace Y]
    [IsHeytingSpace Y] (hDimY : HasHeytingDimLE Y ((1 : ℕ) : Ordinal.{u}))
    {F : (Opens Y)ᵒᵖ ⥤ SSet.{u}} (hNonempty : ∀ U : Opens Y, Nonempty (F.obj (op U) _⦋0⦌)) :
    IsStronglyConnective F (-1) := by
  intro U hUc m _
  rcases m with _ | m'
  · have : IsEmpty (closure (∅ : Set Y) : Set Y) := by simp
    obtain ⟨v⟩ := hNonempty U
    refine ⟨∅, isCocompactClosedIn_empty U.isOpen hUc, hasHeytingDimLTInt_of_isEmpty _ _,
      PUnit.{u + 1}, fun _ ↦ U, fun _ ↦ le_rfl,
      (Set.iUnion_const (U : Set Y)).trans (Set.sdiff_empty (s := (U : Set Y))).symm,
      fun _ ↦ ⟨SSet.yonedaEquiv.symm v, SSet.boundary.hom_ext₀⟩⟩
  · have hKU : IsCocompactClosedIn (U : Set Y) (U : Set Y) := isCocompactClosedIn_self (U : Set Y)
    have hDimCl1 : HasHeytingDimLE (closure (U : Set Y)) ((1 : ℕ) : Ordinal.{u}) :=
      hDimY.of_cocompactClosed (hKU.isCocompactClosed_closure U.isOpen hUc)
    have hDimClLT : HasHeytingDimLTInt (closure (U : Set Y) : Set Y)
        (((m' + 1 : ℕ) : ℤ) - (-1)) :=
      ((hasHeytingDimLTInt_nat_succ 1).2 hDimCl1).mono (by omega)
    refine ⟨(U : Set Y), hKU, hDimClLT, PEmpty.{u + 1}, PEmpty.elim, fun a ↦ a.elim, ?_,
      fun a ↦ a.elim⟩
    rw [Set.sdiff_self]
    exact Set.iUnion_of_empty _

end TorsorStack

/-! ### Section 4: Counterexample instantiation at `k = 0` on `[0, ω₁] × SierpinskiTwo → SierpinskiTwo` -/

section CounterexampleInstantiation

attribute [local instance] torsorGroupoid

/-- The counterexample torsor classifying stack `F : (Opens X)ᵒᵖ ⥤ SSet.{u}` on
`X = [0, ω₁] × SierpinskiTwo`. -/
@[expose]
def counterexampleStack : (Opens CounterexampleSource.{u})ᵒᵖ ⥤ SSet.{u} :=
  classifyingStack tailSubgroup.{u}

/-- Strict open-cover simplicial sheaf property for `counterexampleStack`. -/
theorem isSimplicialPresheafSheaf_counterexampleStack :
    IsSimplicialPresheafSheaf
      (fun (U : Opens CounterexampleSource.{u}) (S : Set (Opens CounterexampleSource.{u})) ↦
        (U : Set CounterexampleSource.{u}) ⊆ ⋃ V ∈ S, (V : Set CounterexampleSource.{u}))
      counterexampleStack.{u} :=
  isSimplicialPresheafSheaf_classifyingStack tailSubgroup.{u}

/-- `IsSheaf` in `Shv(X)` for `counterexampleStack`. -/
theorem isSheaf_counterexampleStack :
    IsSheaf (strictPresheafDiagramOfSpace counterexampleStack.{u}
      (kanComplex_classifyingStack tailSubgroup.{u})) :=
  isSheaf_classifyingStack tailSubgroup.{u}

/-- `IsHeytingKanSheaf` for `counterexampleStack`. -/
theorem isHeytingKanSheaf_counterexampleStack :
    IsHeytingKanSheaf counterexampleStack.{u} :=
  isHeytingKanSheaf_classifyingStack tailSubgroup.{u}

/-- `counterexampleStack` is strongly `0`-connective on `X`. -/
theorem isStronglyConnective_counterexampleStack :
    IsStronglyConnective counterexampleStack.{u} 0 := by
  have : IsHeytingSpace CounterexampleSource.{u} := isHeytingSpace_source
  exact isStronglyConnective_classifyingStack_zero hasHeytingDimLE_source_one tailSubgroup.{u}

/-- Direct image `π_* F` of `counterexampleStack` along `badMap` is a strict open-cover simplicial
sheaf on `Y = SierpinskiTwo`. -/
theorem isSimplicialPresheafSheaf_pushforward_counterexampleStack :
    IsSimplicialPresheafSheaf
      (fun (U : Opens CounterexampleTarget.{u}) (S : Set (Opens CounterexampleTarget.{u})) ↦
        (U : Set CounterexampleTarget.{u}) ⊆ ⋃ V ∈ S, (V : Set CounterexampleTarget.{u}))
      (pushforwardSheaf continuous_badMap counterexampleStack.{u}) :=
  isSimplicialPresheafSheaf_pushforwardSheaf_of_continuous continuous_badMap
    (kanComplex_classifyingStack tailSubgroup.{u})
    isSimplicialPresheafSheaf_counterexampleStack

/-- Direct image `π_* F` of `counterexampleStack` along `badMap` satisfies `IsSheaf` in `Shv(Y)`. -/
theorem isSheaf_pushforward_counterexampleStack :
    IsSheaf (strictPresheafDiagramOfSpace
      (pushforwardSheaf continuous_badMap counterexampleStack.{u})
      (fun _ ↦ kanComplex_classifyingStack tailSubgroup.{u} _)) :=
  isSheaf_pushforwardSheaf_of_continuous continuous_badMap
    (kanComplex_classifyingStack tailSubgroup.{u}) isSheaf_counterexampleStack

/-- Direct image `π_* F` of `counterexampleStack` along `badMap` is a `IsHeytingKanSheaf` on `Y`. -/
theorem isHeytingKanSheaf_pushforward_counterexampleStack :
    IsHeytingKanSheaf (pushforwardSheaf continuous_badMap counterexampleStack.{u}) :=
  isHeytingKanSheaf_pushforwardSheaf_of_isSheaf continuous_badMap
    (kanComplex_classifyingStack tailSubgroup.{u}) isSheaf_counterexampleStack

private def indexOfBadPreimage (x : CounterexampleSource.{u}) (hx : x ∈ badPreimageOpen.{u}) :
    OmegaOneIndex.{u} :=
  equivShrink.{u} (Set.Iio (Ordinal.omega.{u} 1))
    ⟨(omegaOneHomeo.symm x.1).1, ((mem_badPreimageOpen_iff x).1 hx).1⟩

private theorem indexOrd_indexOfBadPreimage (x : CounterexampleSource.{u})
    (hx : x ∈ badPreimageOpen.{u}) :
    indexOrd (indexOfBadPreimage x hx) = (omegaOneHomeo.symm x.1).1 := by
  simp [indexOrd, indexOfBadPreimage]

private def initialSliceOpen (α : OmegaOneIndex.{u}) : Opens CounterexampleSource.{u} :=
  ⟨(omegaOneHomeo.symm ⁻¹' (Subtype.val ⁻¹' Set.Iic (indexOrd α))) ×ˢ
      ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}),
    ((SuccOrder.isOpen_Iic.preimage continuous_subtype_val).preimage
      omegaOneHomeo.symm.continuous).prod
      SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.2.1⟩

/-- The locally trivial augmentation-`1` tail torsor `T` over `W = [0, ω₁) × {openPt}`. -/
def tailTorsor : TorsorObj tailSubgroup.{u} badPreimageOpen.{u} where
  nbhd x hx := initialSliceOpen (indexOfBadPreimage x hx)
  mem_nbhd x hx := by
    refine ⟨?_, ((mem_badPreimageOpen_iff x).1 hx).2⟩
    change (omegaOneHomeo.symm x.1).1 ≤ indexOrd (indexOfBadPreimage x hx)
    rw [indexOrd_indexOfBadPreimage]
  cocycle x hx y hy :=
    { toFun := fun _ ↦
        Finsupp.single (indexOfBadPreimage x hx) 1 - Finsupp.single (indexOfBadPreimage y hy) 1
      isLocallyConstant' := fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, fun _ _ ↦ rfl⟩
      mem_subgroup' := fun p ↦ by
        refine ⟨tailAt_sub (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_), ?_⟩
        · have hSupp := Finsupp.support_single_subset hγ
          rw [Finset.mem_singleton] at hSupp
          subst hSupp
          exact p.2.1.2.1
        · have hSupp := Finsupp.support_single_subset hγ
          rw [Finset.mem_singleton] at hSupp
          subst hSupp
          exact p.2.2.1
        · rw [aug_sub, aug_single, aug_single, sub_self] }
  cocycle_add x hx y hy z hz _ _ _ _ _ := by
    change (Finsupp.single (indexOfBadPreimage x hx) (1 : ℤ) -
        Finsupp.single (indexOfBadPreimage y hy) 1) +
      (Finsupp.single (indexOfBadPreimage y hy) 1 -
        Finsupp.single (indexOfBadPreimage z hz) 1) =
      Finsupp.single (indexOfBadPreimage x hx) 1 -
        Finsupp.single (indexOfBadPreimage z hz) 1
    abel

/-- Bijection between torsor morphisms `trivial ⟶ tailTorsor` over `W` and global augmentation-`1`
tail sections `TailSection W 1`. -/
def homTrivialTailTorsorEquivSection :
    TorsorHom (TorsorObj.trivial tailSubgroup.{u} badPreimageOpen.{u}) tailTorsor.{u} ≃
      TailSection badPreimageOpen.{u} 1 where
  toFun φ :=
    { toFun := fun p ↦
        Finsupp.single (indexOfBadPreimage p.1 p.2) 1 +
          (φ.d p.1 p.2 p.1 p.2).toFun
            ⟨p.1, mem_inf₃ p.2 (Opens.mem_top p.1) (tailTorsor.mem_nbhd p.1 p.2)⟩
      isLocallyConstant := fun p ↦ by
        let U_p : Opens CounterexampleSource.{u} :=
          badPreimageOpen.{u} ⊓ ⊤ ⊓ tailTorsor.nbhd p.1 p.2
        have hpUp : p.1 ∈ U_p :=
          mem_inf₃ p.2 (Opens.mem_top p.1) (tailTorsor.mem_nbhd p.1 p.2)
        obtain ⟨V₀, hV₀o, hpV₀, hEq₀⟩ := (φ.d p.1 p.2 p.1 p.2).isLocallyConstant' ⟨p.1, hpUp⟩
        obtain ⟨O, hOo, rfl⟩ := isOpen_induced_iff.mp hV₀o
        let V : Set badPreimageOpen.{u} := (↑) ⁻¹' (O ∩ (U_p : Set CounterexampleSource.{u}))
        have hVo : IsOpen V := (hOo.inter U_p.isOpen).preimage continuous_subtype_val
        refine ⟨V, hVo, ⟨hpV₀, hpUp⟩, fun q ⟨hqO, hqUp⟩ ↦ ?_⟩
        have hL := φ.left_compat p.1 p.2 q.1 q.2 p.1 p.2 q.1 q.2
          (Opens.mem_top q.1) (Opens.mem_top q.1) hqUp.2
        change 0 + (φ.d q.1 q.2 p.1 p.2).toFun ⟨q.1, hqUp⟩ =
          (φ.d p.1 p.2 p.1 p.2).toFun ⟨q.1, hqUp⟩ at hL
        rw [zero_add] at hL
        have hR := φ.right_compat q.1 q.2 q.1 q.2 p.1 p.2 q.1 q.2 (Opens.mem_top q.1)
          (tailTorsor.mem_nbhd q.1 q.2) hqUp.2
        change (φ.d q.1 q.2 q.1 q.2).toFun
            ⟨q.1, mem_inf₃ q.2 (Opens.mem_top q.1) (tailTorsor.mem_nbhd q.1 q.2)⟩ +
          (Finsupp.single (indexOfBadPreimage q.1 q.2) 1 -
            Finsupp.single (indexOfBadPreimage p.1 p.2) 1) =
          (φ.d q.1 q.2 p.1 p.2).toFun ⟨q.1, hqUp⟩ at hR
        have hConst : (φ.d p.1 p.2 p.1 p.2).toFun ⟨q.1, hqUp⟩ =
            (φ.d p.1 p.2 p.1 p.2).toFun ⟨p.1, hpUp⟩ := hEq₀ ⟨q.1, hqUp⟩ hqO
        have hRearr : Finsupp.single (indexOfBadPreimage q.1 q.2) (1 : ℤ) +
            (φ.d q.1 q.2 q.1 q.2).toFun
              ⟨q.1, mem_inf₃ q.2 (Opens.mem_top q.1) (tailTorsor.mem_nbhd q.1 q.2)⟩ =
            Finsupp.single (indexOfBadPreimage p.1 p.2) 1 +
              (φ.d q.1 q.2 p.1 p.2).toFun ⟨q.1, hqUp⟩ := by
          rw [← hR]; abel
        rw [hRearr, hL, hConst]
      tail := fun p ↦ by
        refine tailAt_add (fun γ hγ ↦ ?_)
          ((φ.d p.1 p.2 p.1 p.2).mem_subgroup'
            ⟨p.1, mem_inf₃ p.2 (Opens.mem_top p.1) (tailTorsor.mem_nbhd p.1 p.2)⟩).1
        have hSupp := Finsupp.support_single_subset hγ
        rw [Finset.mem_singleton] at hSupp
        subst hSupp
        rw [indexOrd_indexOfBadPreimage p.1 p.2]
      aug_eq := fun p ↦ by
        rw [aug_add, aug_single,
          ((φ.d p.1 p.2 p.1 p.2).mem_subgroup'
            ⟨p.1, mem_inf₃ p.2 (Opens.mem_top p.1) (tailTorsor.mem_nbhd p.1 p.2)⟩).2,
          add_zero] }
  invFun s :=
    { d := fun _ _ y hy ↦
        { toFun := fun q ↦
            s.toFun ⟨q.1, q.2.1.1⟩ - Finsupp.single (indexOfBadPreimage y hy) 1
          isLocallyConstant' := fun q ↦ by
            obtain ⟨V₀, hV₀o, hqV₀, hEq₀⟩ := s.isLocallyConstant ⟨q.1, q.2.1.1⟩
            let incl : (badPreimageOpen.{u} ⊓ ⊤ ⊓ tailTorsor.nbhd y hy : Opens _) →
                badPreimageOpen.{u} := fun r ↦ ⟨r.1, r.2.1.1⟩
            have hCont : Continuous incl := continuous_subtype_val.subtype_mk _
            exact ⟨incl ⁻¹' V₀, hV₀o.preimage hCont, hqV₀,
              fun r hr ↦ congrArg (· - _) (hEq₀ (incl r) hr)⟩
          mem_subgroup' := fun q ↦ by
            refine ⟨tailAt_sub (s.tail ⟨q.1, q.2.1.1⟩) (fun γ hγ ↦ ?_), ?_⟩
            · have hSupp := Finsupp.support_single_subset hγ
              rw [Finset.mem_singleton] at hSupp
              subst hSupp
              exact q.2.2.1
            · rw [aug_sub, s.aug_eq ⟨q.1, q.2.1.1⟩, aug_single, sub_self] }
      left_compat := fun _ _ _ _ _ _ _ _ _ _ _ ↦ zero_add _
      right_compat := fun _ _ y hy y' hy' q hqW _ _ _ ↦ by
        change (s.toFun ⟨q, hqW⟩ - Finsupp.single (indexOfBadPreimage y hy) (1 : ℤ)) +
            (Finsupp.single (indexOfBadPreimage y hy) 1 -
              Finsupp.single (indexOfBadPreimage y' hy') 1) =
          s.toFun ⟨q, hqW⟩ - Finsupp.single (indexOfBadPreimage y' hy') 1
        abel }
  left_inv φ := by
    apply TorsorHom.ext; intro x hx y hy; apply LocalCoeffSec.ext; rintro ⟨q, hq⟩
    have hqW : q ∈ badPreimageOpen.{u} := hq.1.1
    have hqy : q ∈ tailTorsor.nbhd y hy := hq.2
    have hL := φ.left_compat x hx q hqW y hy q hqW
      (Opens.mem_top q) (Opens.mem_top q) hqy
    change 0 + (φ.d q hqW y hy).toFun ⟨q, mem_inf₃ hqW (Opens.mem_top q) hqy⟩ =
      (φ.d x hx y hy).toFun ⟨q, mem_inf₃ hqW (Opens.mem_top q) hqy⟩ at hL
    rw [zero_add] at hL
    have hR := φ.right_compat q hqW q hqW y hy q hqW (Opens.mem_top q)
      (tailTorsor.mem_nbhd q hqW) hqy
    change (φ.d q hqW q hqW).toFun
        ⟨q, mem_inf₃ hqW (Opens.mem_top q) (tailTorsor.mem_nbhd q hqW)⟩ +
      (Finsupp.single (indexOfBadPreimage q hqW) 1 -
        Finsupp.single (indexOfBadPreimage y hy) 1) =
      (φ.d q hqW y hy).toFun ⟨q, mem_inf₃ hqW (Opens.mem_top q) hqy⟩ at hR
    change (Finsupp.single (indexOfBadPreimage q hqW) (1 : ℤ) +
        (φ.d q hqW q hqW).toFun
          ⟨q, mem_inf₃ hqW (Opens.mem_top q) (tailTorsor.mem_nbhd q hqW)⟩) -
        Finsupp.single (indexOfBadPreimage y hy) 1 =
      (φ.d x hx y hy).toFun ⟨q, mem_inf₃ hqW (Opens.mem_top q) hqy⟩
    rw [← hL, ← hR]
    abel
  right_inv s := by
    cases s
    simp only [TailSection.mk.injEq]
    funext p
    abel

/-- `tailTorsor` is not isomorphic to `trivial` over `W = [0, ω₁) × {openPt}`. -/
theorem isEmpty_hom_trivial_tailTorsor :
    IsEmpty (TorsorHom (TorsorObj.trivial tailSubgroup.{u} badPreimageOpen.{u}) tailTorsor.{u}) :=
  have : IsEmpty (TailSection badPreimageOpen.{u} 1) := isEmpty_global_tailSection_one
  homTrivialTailTorsorEquivSection.isEmpty

private def boundaryOneFromVertices {Y : SSet.{u}} (v₀ v₁ : Y _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ Y where
  app := fun ⟨⟨n⟩⟩ ↦ TypeCat.ofHom fun (x : (∂Δ[1] : SSet.{u}) _⦋n⦌) ↦
    if stdSimplex.asOrderHom x.1 0 = 0 then
      (SSet.yonedaEquiv.symm v₀).app (op ⦋n⦌) (stdSimplex.const.{u} 0 0 (op ⦋n⦌))
    else
      (SSet.yonedaEquiv.symm v₁).app (op ⦋n⦌) (stdSimplex.const.{u} 0 0 (op ⦋n⦌))
  naturality := fun ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ f ↦ by
    ext x
    have hConst : ∀ (s : (∂Δ[1] : SSet.{u}) _⦋n⦌) (i j : Fin (n + 1)),
        stdSimplex.asOrderHom s.1 i = stdSimplex.asOrderHom s.1 j := by
      intro s i j
      have hNotSurj : ¬ Function.Surjective (stdSimplex.asOrderHom s.1) := s.2
      have hHit : ∀ (a c b : Fin 2), a ≠ c → b = a ∨ b = c := by decide
      by_contra hne
      apply hNotSurj
      intro b
      rcases hHit _ _ b hne with hba | hbc
      · exact ⟨i, hba.symm⟩
      · exact ⟨j, hbc.symm⟩
    have hVal : stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map f x).1 0 =
        stdSimplex.asOrderHom x.1 0 :=
      hConst x (f.unop.toOrderHom 0) 0
    change (if stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map f x).1 0 = 0 then _ else _) =
      Y.map f (if stdSimplex.asOrderHom x.1 0 = 0 then _ else _)
    rw [hVal]
    have hEq0 : (Δ[0] : SSet.{u}).map f (stdSimplex.const.{u} 0 0 (op ⦋n⦌)) =
        stdSimplex.const.{u} 0 0 (op ⦋m⦌) := by
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      exact Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans (Nat.lt_one_iff.mp (Fin.isLt _)).symm)
    split_ifs
    · have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm v₀) f
        (stdSimplex.const.{u} 0 0 (op ⦋n⦌))
      rwa [hEq0] at hnat
    · have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm v₁) f
        (stdSimplex.const.{u} 0 0 (op ⦋n⦌))
      rwa [hEq0] at hnat

/-- **Failure of strong `0`-connectivity under non-spectral pushforward (`k = 0`).**
On `X = [0, ω₁] × SierpinskiTwo → Y = SierpinskiTwo`, `counterexampleStack` is a strongly
`0`-connective open-cover sheaf of Kan complexes, whereas its direct image along `badMap` is NOT
strongly `0`-connective. -/
theorem not_isStronglyConnective_pushforward_counterexampleStack :
    ¬ IsStronglyConnective (pushforwardSheaf continuous_badMap counterexampleStack.{u}) 0 := by
  intro hStrong
  have hUgComp : IsCompact (genericSingletonOpen.{u} : Set CounterexampleTarget.{u}) :=
    (Set.finite_singleton _).isCompact
  let vTriv : ((pushforwardSheaf continuous_badMap counterexampleStack.{u}).obj
      (op genericSingletonOpen.{u})) _⦋0⦌ :=
    ComposableArrows.mk₀ (TorsorObj.trivial tailSubgroup.{u} badPreimageOpen.{u})
  let vTail : ((pushforwardSheaf continuous_badMap counterexampleStack.{u}).obj
      (op genericSingletonOpen.{u})) _⦋0⦌ :=
    ComposableArrows.mk₀ tailTorsor.{u}
  let ζ := boundaryOneFromVertices vTriv vTail
  obtain ⟨K, hK, hDimK, ι, Uα, hLe, hCov, hExt⟩ :=
    hStrong genericSingletonOpen.{u} hUgComp 1 ζ
  have hKEmpty : K = ∅ := by
    by_contra hKNe
    obtain ⟨y, hyK⟩ := Set.nonempty_iff_ne_empty.mpr hKNe
    have hyEq : y = SierpinskiTwo.openPt := hK.1 hyK
    subst hyEq
    have hKSub : ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}) ⊆ K :=
      Set.singleton_subset_iff.mpr hyK
    have hKEq : K = {SierpinskiTwo.openPt} := Set.Subset.antisymm hK.1 hKSub
    subst hKEq
    have hClUniv : closure ({SierpinskiTwo.openPt} : Set SierpinskiTwo.{u}) = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro z _
      rw [mem_closure_iff]
      intro O hO hzO
      change O = ∅ ∨ O = {SierpinskiTwo.openPt} ∨ O = Set.univ at hO
      rcases hO with rfl | rfl | rfl
      · exact hzO.elim
      · exact ⟨SierpinskiTwo.openPt, rfl, rfl⟩
      · exact ⟨SierpinskiTwo.openPt, trivial, rfl⟩
    rw [hClUniv] at hDimK
    have hDim0Univ : HasHeytingDimLE (Set.univ : Set SierpinskiTwo.{u})
        ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) :=
      (hasHeytingDimLTInt_nat_succ 0).1 (by simpa using hDimK)
    have hDim0 : HasHeytingDimLE SierpinskiTwo.{u} ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) :=
      hDim0Univ.of_homeomorph (Homeomorph.Set.univ SierpinskiTwo.{u})
    exact SierpinskiTwo.sierpinskiTwo_heytingDim_counterexample.2.2.1 hDim0
  rw [hKEmpty, Set.sdiff_empty] at hCov
  have hMem : SierpinskiTwo.openPt ∈ ⋃ α, (Uα α : Set CounterexampleTarget.{u}) := by
    rw [hCov]; rfl
  obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hMem
  have hUαEq : Uα α = genericSingletonOpen.{u} :=
    le_antisymm (hLe α) (fun _ hz ↦ (hz : _ = SierpinskiTwo.openPt) ▸ hα)
  obtain ⟨η, hη⟩ := hExt α
  let η' : (Δ[1] : SSet.{u}) ⟶
      (pushforwardSheaf continuous_badMap counterexampleStack.{u}).obj
        (op genericSingletonOpen.{u}) :=
    η ≫ (pushforwardSheaf continuous_badMap counterexampleStack.{u}).map
      (eqToHom hUαEq.symm).op
  have hη' : (boundary 1).ι ≫ η' = ζ := by
    dsimp only [η']
    rw [← Category.assoc, hη, Category.assoc, ← Functor.map_comp]
    have hId : (homOfLE (hLe α)).op ≫ (eqToHom hUαEq.symm).op =
        𝟙 (op genericSingletonOpen.{u}) := Subsingleton.elim _ _
    rw [hId, CategoryTheory.Functor.map_id, Category.comp_id]
  let c₁Raw := SSet.yonedaEquiv η'
  let c₁ : ComposableArrows (TorsorObj tailSubgroup.{u} badPreimageOpen.{u}) 1 :=
    stackSimplex tailSubgroup.{u} c₁Raw
  have hConstId : stdSimplex.const.{u} 0 0 (op ⦋0⦌) =
      stdSimplex.objMk.{u} (m := op ⦋0⦌) .id := by
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    exact Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans (Nat.lt_one_iff.mp (Fin.isLt _)).symm)
  have hc₀ : c₁.obj 0 = TorsorObj.trivial tailSubgroup.{u} badPreimageOpen.{u} := by
    let x₀ : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2),
        by simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
    have hApp := congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⟶ _ ↦ φ.app (op ⦋0⦌) x₀) hη'
    have hx₀ : (boundary 1).ι.app (op ⦋0⦌) x₀ =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) := by
      apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
    have hL : ((boundary 1).ι ≫ η').app (op ⦋0⦌) x₀ =
        ((pushforwardSheaf continuous_badMap counterexampleStack.{u}).obj
          (op genericSingletonOpen.{u})).δ (1 : Fin 2) c₁Raw := by
      rw [NatTrans.comp_app, types_comp_apply, hx₀, ← SSet.yonedaEquiv_comp,
        stdSimplex.yonedaEquiv_δ_comp]
    have hR : ζ.app (op ⦋0⦌) x₀ = vTriv := by
      have h0 : stdSimplex.asOrderHom x₀.1 0 = 0 := rfl
      dsimp only [ζ, boundaryOneFromVertices]
      change (if stdSimplex.asOrderHom x₀.1 0 = 0 then
          (SSet.yonedaEquiv.symm vTriv).app (op ⦋0⦌) (stdSimplex.const.{u} 0 0 (op ⦋0⦌))
        else (SSet.yonedaEquiv.symm vTail).app (op ⦋0⦌) (stdSimplex.const.{u} 0 0 (op ⦋0⦌))) = vTriv
      simp only [h0, ↓reduceIte]
      rw [hConstId]
      exact SSet.yonedaEquiv.apply_symm_apply vTriv
    rw [hL, hR] at hApp
    exact congrArg (fun d ↦ (stackSimplex tailSubgroup.{u} d).obj 0) hApp
  have hc₁ : c₁.obj 1 = tailTorsor.{u} := by
    let x₁ : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm (1 : Fin 2),
        by simp [boundary_obj_eq_univ 0 1 (by omega)]⟩
    have hApp := congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⟶ _ ↦ φ.app (op ⦋0⦌) x₁) hη'
    have hx₁ : (boundary 1).ι.app (op ⦋0⦌) x₁ =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) := by
      apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
    have hL : ((boundary 1).ι ≫ η').app (op ⦋0⦌) x₁ =
        ((pushforwardSheaf continuous_badMap counterexampleStack.{u}).obj
          (op genericSingletonOpen.{u})).δ (0 : Fin 2) c₁Raw := by
      rw [NatTrans.comp_app, types_comp_apply, hx₁, ← SSet.yonedaEquiv_comp,
        stdSimplex.yonedaEquiv_δ_comp]
    have hR : ζ.app (op ⦋0⦌) x₁ = vTail := by
      have h1 : stdSimplex.asOrderHom x₁.1 0 ≠ 0 := by decide
      dsimp only [ζ, boundaryOneFromVertices]
      change (if stdSimplex.asOrderHom x₁.1 0 = 0 then
          (SSet.yonedaEquiv.symm vTriv).app (op ⦋0⦌) (stdSimplex.const.{u} 0 0 (op ⦋0⦌))
        else (SSet.yonedaEquiv.symm vTail).app (op ⦋0⦌) (stdSimplex.const.{u} 0 0 (op ⦋0⦌))) = vTail
      simp only [h1, ↓reduceIte]
      rw [hConstId]
      exact SSet.yonedaEquiv.apply_symm_apply vTail
    rw [hL, hR] at hApp
    exact congrArg (fun d ↦ (stackSimplex tailSubgroup.{u} d).obj 0) hApp
  let hom : TorsorHom (TorsorObj.trivial tailSubgroup.{u} badPreimageOpen.{u}) tailTorsor.{u} :=
    (eqToHom hc₀.symm : TorsorObj.trivial tailSubgroup.{u} badPreimageOpen.{u} ⟶ c₁.obj 0) ≫
      c₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
      (eqToHom hc₁ : c₁.obj 1 ⟶ tailTorsor.{u})
  exact isEmpty_hom_trivial_tailTorsor.false hom

/-- **Sharpness at `k = -1`.** The same non-spectral direct image
`pushforwardSheaf continuous_badMap counterexampleStack` *is* strongly `(-1)`-connective. -/
theorem isStronglyConnective_pushforward_counterexampleStack_neg_one :
    IsStronglyConnective (pushforwardSheaf continuous_badMap counterexampleStack.{u}) (-1) := by
  have : IsHeytingSpace CounterexampleTarget.{u} := isHeytingSpace_target
  refine isStronglyConnective_neg_one_of_dim_one hasHeytingDimLE_target_one fun U ↦ ?_
  exact ⟨ComposableArrows.mk₀ (TorsorObj.trivial tailSubgroup.{u}
    (Opens.comap ⟨badMap.{u}, continuous_badMap⟩ U))⟩

end CounterexampleInstantiation

end HeytingPushforwardCounterexample

open HeytingPushforwardCounterexample in
/-- The space `[0, ω₁)` with the ordinal subspace topology admits no closed embedding into a
dependent product of discrete spaces. This is the topological obstruction used toward
[HTT Remark 7.1.6.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734).
Every coordinate has finite image, and closedness of the range makes the range compact by
Tychonoff's theorem.

The argument is due to Yonoha in
[Hub #4069](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4069#issuecomment-8024519043),
with the ordinal specialization discussed in
[a follow-up](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4069#issuecomment-8038101907). -/
theorem not_isClosedEmbedding_Iio_omega_one_discrete_product
    {ι : Type v} {D : ι → Type w} [∀ i, TopologicalSpace (D i)] [∀ i, DiscreteTopology (D i)]
    (f : Set.Iio (Ordinal.omega.{u} 1) → ∀ i, D i) : ¬ IsClosedEmbedding f := by
  intro hf
  have hRange : IsCompact (Set.range f) := by
    refine (Pi.isCompact_iff_of_isClosed hf.isClosed_range).2 fun i ↦ ?_
    rw [← Set.range_comp]
    exact (finite_range_of_continuous_Iio_omega_one _
      ((continuous_apply i).comp hf.continuous)).isCompact
  have hUniv : IsCompact (Set.univ : Set (Set.Iio (Ordinal.omega.{u} 1))) :=
    hf.isEmbedding.isCompact_iff.2 (by simpa only [Set.image_univ] using hRange)
  let g : Set.Iio (Ordinal.omega.{u} 1) → OmegaOneInterval.{u} :=
    omegaOneHomeo ∘ Set.inclusion Set.Iio_subset_Iic_self
  have hg : Continuous g := omegaOneHomeo.continuous.comp (continuous_inclusion _)
  have hgRange : Set.range g = countableOrdinalsSet.{u} := by
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      change (omegaOneHomeo.symm (omegaOneHomeo _)).1 < Ordinal.omega.{u} 1
      rw [Homeomorph.symm_apply_apply]
      exact a.2
    · intro hb
      refine ⟨⟨(omegaOneHomeo.symm b).1, hb⟩, ?_⟩
      exact omegaOneHomeo.apply_symm_apply b
  exact not_isCompact_countableOrdinalsSet (by
    simpa only [Set.image_univ, hgRange] using hUniv.image hg)

/-- **HTT Corollary `7.2.4.15` (refutation of the printed non-spectral statement; Hub `#3856`).**
Dropping `IsSpectralMap π` to `Continuous π` in `pushforwardSheaf_isStronglyConnective` makes the
conclusion false at `k = 0`, even when `F` (and hence `pushforwardSheaf hπ F`) satisfies genuine
open-cover sheaf descent (`IsSimplicialPresheafSheaf` and `IsSheaf` in `Shv(X)`) as well as
`IsHeytingKanSheaf`, and `π` satisfies the printed cocompact-closed dimension bound for every
`r : ℕ`. -/
theorem not_forall_pushforwardSheaf_isStronglyConnective_of_continuous :
    ¬ (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
        [IsHeytingSpace X] [IsHeytingSpace Y]
        (nX nY : ℕ),
        HasHeytingDimLE X (nX : Ordinal.{u}) →
        HasHeytingDimLE Y (nY : Ordinal.{u}) →
        ∀ (π : X → Y) (hπ : Continuous π),
        (∀ (r : ℕ) (K : Set X), IsCocompactClosed K →
          HasHeytingDimLE K (r : Ordinal.{u}) →
          ∃ L : Set Y, IsCocompactClosed L ∧ π '' K ⊆ L ∧
            HasHeytingDimLE L (r : Ordinal.{u})) →
        ∀ (F : (Opens X)ᵒᵖ ⥤ SSet.{u}) (hKan : ∀ V, (F.obj V).KanComplex),
        IsSimplicialPresheafSheaf
          (fun (U : Opens X) (S : Set (Opens X)) ↦ (U : Set X) ⊆ ⋃ V ∈ S, (V : Set X)) F →
        IsSheaf (strictPresheafDiagramOfSpace F hKan) →
        IsHeytingKanSheaf F →
        ∀ (k : ℤ), IsStronglyConnective F k →
        IsStronglyConnective (pushforwardSheaf hπ F) k) := by
  intro hAll
  have : IsHeytingSpace HeytingPushforwardCounterexample.CounterexampleSource.{u} :=
    HeytingPushforwardCounterexample.isHeytingSpace_source
  have : IsHeytingSpace HeytingPushforwardCounterexample.CounterexampleTarget.{u} :=
    HeytingPushforwardCounterexample.isHeytingSpace_target
  exact HeytingPushforwardCounterexample.not_isStronglyConnective_pushforward_counterexampleStack
    (hAll
      HeytingPushforwardCounterexample.CounterexampleSource.{u}
      HeytingPushforwardCounterexample.CounterexampleTarget.{u}
      1 1
      HeytingPushforwardCounterexample.hasHeytingDimLE_source_one
      HeytingPushforwardCounterexample.hasHeytingDimLE_target_one
      HeytingPushforwardCounterexample.badMap.{u}
      HeytingPushforwardCounterexample.continuous_badMap
      HeytingPushforwardCounterexample.cocompactClosed_image_dim_badMap
      HeytingPushforwardCounterexample.counterexampleStack.{u}
      (HeytingPushforwardCounterexample.kanComplex_classifyingStack
        HeytingPushforwardCounterexample.tailSubgroup.{u})
      HeytingPushforwardCounterexample.isSimplicialPresheafSheaf_counterexampleStack
      HeytingPushforwardCounterexample.isSheaf_counterexampleStack
      HeytingPushforwardCounterexample.isHeytingKanSheaf_counterexampleStack
      0
      HeytingPushforwardCounterexample.isStronglyConnective_counterexampleStack)

end

end HigherToposTheory
