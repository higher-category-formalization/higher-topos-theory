module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentStages

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits Opposite SSet HigherToposTheory
  LeanFormalizations.Quasicategories MorphismProperty
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories.TwistedAttachment.Lower

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem region_mono {S R : Set (Lower n)} (h : S ⊆ R) :
    region.{u} S ≤ region.{u} R := by
  apply sup_le
  · exact le_sup_left
  · apply iSup_le
    intro p
    exact (le_iSup (fun q : R ↦ Subcomplex.range q.val.cell) ⟨p, h p.property⟩).trans le_sup_right

theorem region_empty : region.{u} (∅ : Set (Lower n)) = twistedBoundary := by
  apply le_antisymm _ le_sup_left
  apply sup_le le_rfl
  apply iSup_le
  exact fun p ↦ p.property.elim

theorem region_insert (s : Lower n) (S : Set (Lower n)) :
    region.{u} S ⊔ Subcomplex.range s.cell = region (insert s S) := by
  apply le_antisymm
  · exact sup_le (region_mono (Set.subset_insert _ _))
      ((le_iSup (fun q : (insert s S : Set _) ↦ Subcomplex.range q.val.cell)
        ⟨s, Set.mem_insert _ _⟩).trans le_sup_right)
  · apply sup_le (le_sup_left.trans le_sup_left)
    apply iSup_le
    intro p
    rcases Set.mem_insert_iff.mp p.property with he | hp
    · exact he.symm ▸ (le_sup_right : Subcomplex.range s.cell ≤ _)
    · exact ((le_iSup (fun q : S ↦ Subcomplex.range q.val.cell)
        ⟨p.val, hp⟩).trans le_sup_right).trans le_sup_left

theorem region_step (s : Lower n) (S : Set (Lower n))
    (hbefore : ∀ p, p.rank < s.rank → p ∈ S)
    (hbound : ∀ p ∈ S, p.rank ≤ s.rank) (hn : s ∉ S) :
    leftAnodyneExtensions
      (Subcomplex.homOfLE (region_mono.{u} (Set.subset_insert s S))) := by
  let A := region.{u} S
  let H := horn.{u} s.dim s.pivotIndex
  have hH : A.preimage s.cell = H := region_preimage s S hbefore hbound hn
  have hRange : Subcomplex.range (H.ι ≫ s.cell) ≤ A := by
    rw [Subcomplex.range_comp, show Subcomplex.range H.ι = H from Subfunctor.range_ι H,
      Subcomplex.image_le_iff, hH]
  have hp := isPushout_attachSimplex s.cell (region_insert s S) hH hRange
    ((le_iSup (fun q : (insert s S : Set _) ↦ Subcomplex.range q.val.cell)
      ⟨s, Set.mem_insert _ _⟩).trans le_sup_right) (region_mono (Set.subset_insert s S))
  have hHorn (d : ℕ) (i : Fin (d+1)) (hi : i < Fin.last d) :
      leftHornInclusions (horn.{u} d i).ι := by
    cases d with
    | zero =>
      have he : i = Fin.last 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
      exact (hi.ne he).elim
    | succ d => exact leftHornInclusions.intro i hi
  change leftFibrations.llp _
  exact leftFibrations.llp.of_isPushout hp.flip (le_llp_rlp leftHornInclusions _ (hHorn _ _ (Fin.lt_last_iff_ne_last.mpr s.pivotIndex_ne_last)))

noncomputable abbrev regionInclusion (S : Set (Lower n)) :
    (twistedBoundary.{u} (n := n)).toSSet ⟶ (region.{u} S).toSSet :=
  Subcomplex.homOfLE (S₁ := twistedBoundary) (S₂ := region S) le_sup_left

private abbrev Downward (S : Finset (Lower n)) :=
  ∀ p ∈ S, ∀ q, q.rank < p.rank → q ∈ S

theorem leftAnodyneExtensions_region_finite (S : Finset (Lower n)) (hS : Downward S) :
    leftAnodyneExtensions (regionInclusion.{u} (S : Set (Lower n))) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨s, hs, he⟩ := Finset.mem_image.mp
        (Finset.max'_mem (S.image rank) (hne.image rank))
      have hmax : ∀ q ∈ S, q.rank ≤ s.rank := by
        intro q hq
        exact he.symm ▸ Finset.le_max' _ _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      have h₀ : Downward (S.erase s) := by
        intro p hp q hq
        have hp' := Finset.mem_of_mem_erase hp
        exact Finset.mem_erase.mpr ⟨fun he ↦ (hmax p hp').not_gt (he ▸ hq), hS p hp' q hq⟩
      have h₁ := ih (S.erase s) (Finset.erase_ssubset hs) h₀
      have h₂ := region_step.{u} s (S.erase s : Set (Lower n))
        (fun q hq ↦ Finset.mem_erase.mpr ⟨fun he ↦ lt_irrefl s.rank (he ▸ hq), hS s hs q hq⟩)
        (fun q hq ↦ hmax q (Finset.mem_of_mem_erase hq)) (Finset.notMem_erase _ _)
      have hcomp := leftFibrations.llp.comp_mem _ _ h₁ h₂
      have hc : leftAnodyneExtensions (regionInclusion.{u} (insert s (S.erase s : Set _))) := by
        change leftFibrations.llp _
        convert hcomp using 1
        exact (Subcomplex.homOfLE_comp _ _).symm
      have heq : insert s (S.erase s : Set _) = (S : Set _) := by
        rw [← Finset.coe_insert, Finset.insert_erase hs]
      exact (congrArg (fun R ↦ leftAnodyneExtensions (regionInclusion.{u} R)) heq).mp hc
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst S
      let P := fun A : (T (Δ[n] : SSet.{u})).Subcomplex ↦
        ∀ h : twistedBoundary ≤ A, leftAnodyneExtensions (Subcomplex.homOfLE h)
      have hid : P twistedBoundary := fun _ ↦ leftFibrations.llp.id_mem _
      have hEmpty : leftAnodyneExtensions (regionInclusion.{u} (∅ : Set (Lower n))) :=
        ((congrArg P (region_empty.{u} (n := n))).mpr hid)
          (show (twistedBoundary.{u} (n := n)) ≤ region (∅ : Set (Lower n)) from le_sup_left)
      exact (congrArg (fun R ↦ leftAnodyneExtensions (regionInclusion.{u} R))
        (Finset.coe_empty : (↑(∅ : Finset (Lower n)) : Set (Lower n)) = ∅)).mpr hEmpty

/-- The whole off-row region, before the fixed endpoint row is attached. -/
noncomputable def offRowRegion (n : ℕ) : (T (Δ[n] : SSet.{u})).Subcomplex :=
  region Set.univ

theorem mem_offRowRegion_iff {d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) :
    x ∈ (offRowRegion n).obj (op ⦋d⦌) ↔
      (∃ v, v ∉ intervalChainSupport (chain x)) ∨ (0, 0) ∉ chain x := by
  rw [offRowRegion, mem_region_iff]
  constructor
  · rintro (h | ⟨p, _, hp⟩)
    · exact Or.inl h
    · exact Or.inr (fun h ↦ p.upper_offRow.off (hp h))
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hbound : ∃ v, v ∉ intervalChainSupport (chain x)
      · exact Or.inl hbound
      · push Not at hbound
        obtain ⟨p, _, hp⟩ := exists_pair ⟨chain_nested x, chain_valid x, hbound, h⟩
        exact Or.inr ⟨p, trivial, hp⟩

/-- The actual twisted boundary inclusion into the region before the
last row is left anodyne in every degree. -/
theorem leftAnodyneExtensions_offRowRegion (n : ℕ) :
    leftAnodyneExtensions (regionInclusion.{u} (Set.univ : Set (Lower n))) := by
  classical
  let : Finite (Lower n) := Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype (Lower n) := Fintype.ofFinite _
  have he : (↑(Finset.univ : Finset (Lower n)) : Set (Lower n)) = Set.univ := Finset.coe_univ
  exact (congrArg (fun R ↦ leftAnodyneExtensions (regionInclusion.{u} R)) he).mp
    (leftAnodyneExtensions_region_finite _ (fun _ _ _ _ ↦ Finset.mem_univ _))

end HigherToposTheory.AdjointFunctorCategories.TwistedAttachment.Lower
