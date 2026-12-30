module

import HigherToposTheory.Chapter7.IrreducibleSpaceShape
import HigherToposTheory.Chapter7.SpectralValuativeQuotient

/-!
# Witnesses and non-examples for `SpectralValuativeQuotient`

1. **Sierpiński space (`Prop`)**: A genuine Mathlib `SpectralSpace` satisfying
   `GenerizationsChain`. Its two distinct points collapse to a single compact
   Hausdorff quotient point with a contractible, irreducible fiber; the constant
   map `Prop → Bool` gives a two-point irreducible `TopCat` pullback over `false`
   and an empty pullback over `true` (showing the range hypothesis cannot be dropped).
2. **Disjoint union of two Sierpiński spaces (`Bool × Prop`)**: A genuine 4-point
   `SpectralSpace` satisfying `GenerizationsChain` whose separated quotient has
   two genuinely distinct points (homeomorphic to `Bool` via
   `homeomorphOfSeparatingSurjective`), each with a non-singleton two-point
   irreducible and contractible fiber.
3. **Three-point non-valuative space (`VSpace`)**: Two distinct generic points
   specializing to a common closed point violate `GenerizationsChain`.
4. **HTT Lemma 7.3.6.11 compatibility check**: Passing `actualPullback_irreducible`
   directly to `IrreducibleSpaceShape.shapeFunctor_eq_id` on the actual `TopCat`
   pullback fiber (without claiming affinoid comparison, base-change stalks, or
   HTT Proposition 7.3.6.10).
-/

open Set Topology CategoryTheory CategoryTheory.Limits
open HigherToposTheory HigherToposTheory.SpectralValuativeQuotient

namespace SpectralValuativeQuotientExamples

noncomputable section

/-! ### 1. Sierpiński space (`Prop`) as a spectral valuative space -/

private theorem sier_spec (p : Prop) : True ⤳ p := by
  by_cases h : p
  · rw [eq_true h]
  · rw [eq_false h, specializes_iff_nhds, nhds_false]
    exact le_top

private theorem sier_chain : GenerizationsChain Prop := by
  intro x a b _ _
  by_cases h : a
  · left
    rw [eq_true h]
    exact sier_spec b
  · right
    rw [eq_false h, specializes_iff_nhds, nhds_false]
    exact le_top

private theorem sier_sober : GenericExists Prop := by
  intro s hir hc
  by_cases ht : True ∈ s
  · refine ⟨True, ?_⟩
    apply le_antisymm (closure_minimal (singleton_subset_iff.mpr ht) hc)
    exact fun p _ ↦ (sier_spec p).mem_closure
  · obtain ⟨p, hp⟩ := hir.nonempty
    have hf : False ∈ s := by
      by_cases h : p
      · exact False.elim (ht (eq_true h ▸ hp))
      · exact eq_false h ▸ hp
    refine ⟨False, ?_⟩
    apply le_antisymm (closure_minimal (singleton_subset_iff.mpr hf) hc)
    intro a ha
    by_cases h : a
    · exact False.elim (ht (eq_true h ▸ ha))
    · rw [eq_false h]
      exact subset_closure (mem_singleton _)

private local instance instT0Prop : T0Space Prop :=
  (t0Space_iff_inseparable _).mpr fun x y h ↦ by
    have z := (inseparable_iff_forall_isOpen.mp h) _ isOpen_singleton_true
    simpa using z

private local instance instSpectralProp : SpectralSpace Prop where
  toT0Space := instT0Prop
  toCompactSpace := inferInstance
  toQuasiSober := genericExists_iff_quasiSober.mp sier_sober
  toQuasiSeparatedSpace := ⟨fun _ _ _ _ _ _ ↦ Set.toFinite _ |>.isCompact⟩
  toPrespectralSpace := PrespectralSpace.of_isTopologicalBasis
    TopologicalSpace.isTopologicalBasis_opens fun _ _ ↦ (Set.toFinite _).isCompact

private abbrev pointTest : C(Prop, Bool) := ContinuousMap.const _ false

/-- Sierpiński space is a genuine Mathlib `SpectralSpace` whose separated quotient
collapses `True ≠ False` into a compact Hausdorff space with contractible fiber;
the actual `TopCat` pullback of `pointTest` has a non-singleton irreducible fiber
over `false` and is empty over `true`. -/
example :
    (True : Prop) ≠ False ∧
      proj (genericExists_of_quasiSober (X := Prop)) sier_chain True =
        proj (genericExists_of_quasiSober (X := Prop)) sier_chain False ∧
      CompactSpace (Space (genericExists_of_quasiSober (X := Prop)) sier_chain) ∧
      T2Space (Space (genericExists_of_quasiSober (X := Prop)) sier_chain) ∧
      ContractibleSpace {x : Prop //
        proj (genericExists_of_quasiSober (X := Prop)) sier_chain x =
          proj (genericExists_of_quasiSober (X := Prop)) sier_chain False} ∧
      IrreducibleSpace (pullback (nativeMap pointTest) (pointMap false) : TopCat) ∧
      (∃ a b : {x : Prop // pointTest x = false}, a ≠ b) ∧
      IsEmpty (pullback (nativeMap pointTest) (pointMap true) : TopCat) := by
  have hct := spectral_quotient_compact_t2 (X := Prop) sier_chain
  have hsep : ∀ a b : Prop, pointTest a = pointTest b →
      proj (genericExists_of_quasiSober (X := Prop)) sier_chain a =
        proj (genericExists_of_quasiSober (X := Prop)) sier_chain b :=
    fun a b _ ↦ (proj_spec _ _ (sier_spec a)).symm.trans (proj_spec _ _ (sier_spec b))
  refine ⟨true_ne_false, proj_spec _ _ (sier_spec False), hct.1, hct.2,
    contractible_fiber _ _ _,
    actualPullback_irreducible _ _ pointTest hsep false ⟨True, rfl⟩,
    ⟨⟨True, rfl⟩, ⟨False, rfl⟩, fun h ↦ true_ne_false (congrArg Subtype.val h)⟩,
    ⟨fun x ↦ Bool.noConfusion ((fiberHomeo pointTest true x).property : false = true)⟩⟩

/-! ### 2. Four-point spectral valuative space (`Bool × Prop`) with two-point quotient -/

private theorem prod_spec_iff (x y : Bool × Prop) : x ⤳ y ↔ x.1 = y.1 ∧ x.2 ⤳ y.2 := by
  rw [specializes_iff_mem_closure, ← Set.singleton_prod_singleton, closure_prod_eq,
    Set.mem_prod, ← specializes_iff_mem_closure, ← specializes_iff_mem_closure,
    specializes_iff_eq]

private theorem twoSier_chain : GenerizationsChain (Bool × Prop) := by
  intro x a b ha hb
  rw [prod_spec_iff] at ha hb
  rcases sier_chain ha.2 hb.2 with h | h
  · left
    exact (prod_spec_iff a b).mpr ⟨ha.1.trans hb.1.symm, h⟩
  · right
    exact (prod_spec_iff b a).mpr ⟨hb.1.trans ha.1.symm, h⟩

private theorem twoSier_sober : GenericExists (Bool × Prop) := by
  intro s hir hc
  obtain ⟨x₀, hx₀⟩ := hir.nonempty
  have hconst : ∀ z ∈ s, z.1 = x₀.1 := by
    intro z hz
    by_contra hne
    have hopen1 : IsOpen (Prod.fst ⁻¹' ({x₀.1} : Set Bool) : Set (Bool × Prop)) :=
      (isOpen_discrete _).preimage continuous_fst
    have hopen2 : IsOpen (Prod.fst ⁻¹' ({z.1} : Set Bool) : Set (Bool × Prop)) :=
      (isOpen_discrete _).preimage continuous_fst
    obtain ⟨w, -, hw1, hw2⟩ := hir.2 _ _ hopen1 hopen2 ⟨x₀, hx₀, rfl⟩ ⟨z, hz, rfl⟩
    exact hne (hw2.symm.trans hw1)
  let s₂ : Set Prop := Prod.snd '' s
  have hs₂_irred : IsIrreducible s₂ := hir.image Prod.snd continuous_snd.continuousOn
  have hs₂_closed : IsClosed s₂ := by
    have hpre : s₂ = (fun p : Prop ↦ (x₀.1, p)) ⁻¹' s := by
      ext p
      constructor
      · rintro ⟨⟨b, q⟩, hbq, rfl⟩
        have hb : b = x₀.1 := hconst (b, q) hbq
        simpa [hb] using hbq
      · intro hp
        exact ⟨(x₀.1, p), hp, rfl⟩
    rw [hpre]
    exact hc.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨p, hp⟩ := sier_sober s₂ hs₂_irred hs₂_closed
  refine ⟨(x₀.1, p), ?_⟩
  ext ⟨b, q⟩
  constructor
  · intro hmem
    have hspec : (x₀.1, p) ⤳ (b, q) := specializes_iff_mem_closure.mpr hmem
    rw [prod_spec_iff] at hspec
    have hq : q ∈ s₂ := hp ▸ specializes_iff_mem_closure.mp hspec.2
    obtain ⟨⟨b', q'⟩, hmem', rfl⟩ := hq
    have hb' : b' = x₀.1 := hconst (b', q') hmem'
    have heq : (b, q') = (b', q') := Prod.ext (hspec.1.symm.trans hb'.symm) rfl
    exact heq ▸ hmem'
  · intro hmem
    have hb : b = x₀.1 := hconst (b, q) hmem
    have hq : q ∈ closure ({p} : Set Prop) := hp.symm ▸ ⟨(b, q), hmem, rfl⟩
    have hspec : (x₀.1, p) ⤳ (b, q) :=
      (prod_spec_iff _ _).mpr ⟨hb.symm, specializes_iff_mem_closure.mpr hq⟩
    exact specializes_iff_mem_closure.mp hspec

private local instance instSpectralTwoSier : SpectralSpace (Bool × Prop) where
  toT0Space := inferInstance
  toCompactSpace := inferInstance
  toQuasiSober := genericExists_iff_quasiSober.mp twoSier_sober
  toQuasiSeparatedSpace := ⟨fun _ _ _ _ _ _ ↦ (Set.toFinite _).isCompact⟩
  toPrespectralSpace := PrespectralSpace.of_isTopologicalBasis
    TopologicalSpace.isTopologicalBasis_opens fun _ _ ↦ (Set.toFinite _).isCompact

private abbrev fstMap : C(Bool × Prop, Bool) := ⟨Prod.fst, continuous_fst⟩

/-- On `Bool × Prop`, the separated quotient has two genuinely distinct points
(homeomorphic to `Bool`), each fiber has two distinct points, and each categorical
point-pullback is irreducible and contractible. -/
example :
    let H := genericExists_of_quasiSober (X := Bool × Prop)
    proj H twoSier_chain (false, False) ≠ proj H twoSier_chain (true, False) ∧
      proj H twoSier_chain (false, True) = proj H twoSier_chain (false, False) ∧
      proj H twoSier_chain (true, True) = proj H twoSier_chain (true, False) ∧
      Nonempty (Space H twoSier_chain ≃ₜ Bool) ∧
      IrreducibleSpace (pullback (nativeMap fstMap) (pointMap false) : TopCat) ∧
      ContractibleSpace (pullback (nativeMap fstMap) (pointMap false) : TopCat) ∧
      (∃ a b : {x : Bool × Prop // fstMap x = false}, a ≠ b) := by
  intro H
  have hsep : ∀ a b : Bool × Prop, fstMap a = fstMap b →
      proj H twoSier_chain a = proj H twoSier_chain b := by
    intro a b hab
    have h1 : (a.1, True) ⤳ a := (prod_spec_iff _ _).mpr ⟨rfl, sier_spec a.2⟩
    have h2 : (a.1, True) ⤳ b := (prod_spec_iff _ _).mpr ⟨hab, sier_spec b.2⟩
    exact (proj_spec H twoSier_chain h1).symm.trans (proj_spec H twoSier_chain h2)
  have hne : proj H twoSier_chain (false, False) ≠ proj H twoSier_chain (true, False) := by
    intro h
    have hval := congrArg (lift H twoSier_chain fstMap) h
    exact Bool.false_ne_true hval
  have heqF : proj H twoSier_chain (false, True) = proj H twoSier_chain (false, False) :=
    proj_spec H twoSier_chain ((prod_spec_iff _ _).mpr ⟨rfl, sier_spec False⟩)
  have heqT : proj H twoSier_chain (true, True) = proj H twoSier_chain (true, False) :=
    proj_spec H twoSier_chain ((prod_spec_iff _ _).mpr ⟨rfl, sier_spec False⟩)
  have hsurj : Function.Surjective fstMap := fun b ↦ ⟨(b, True), rfl⟩
  refine ⟨hne, heqF, heqT, ⟨homeomorphOfSeparatingSurjective H twoSier_chain fstMap hsurj hsep⟩,
    actualPullback_irreducible H twoSier_chain fstMap hsep false ⟨(false, True), rfl⟩,
    actualPullback_contractible H twoSier_chain fstMap hsep false ⟨(false, True), rfl⟩,
    ⟨⟨(false, True), rfl⟩, ⟨(false, False), rfl⟩, fun h ↦
      true_ne_false (congrArg (fun z : {x : Bool × Prop // fstMap x = false} ↦ z.1.2) h)⟩⟩

/-! ### 3. Non-valuative three-point space (`VSpace`) -/

/-- Three-point "V" space with two distinct generic points `left`, `right` specializing
to a common closed point `bot`. -/
private inductive VSpace : Type
  | left | right | bot
  deriving DecidableEq

private local instance : TopologicalSpace VSpace where
  IsOpen s := VSpace.bot ∈ s → s = Set.univ
  isOpen_univ := fun _ ↦ rfl
  isOpen_inter s t hs ht h := by
    rw [hs h.1, ht h.2, Set.inter_univ]
  isOpen_sUnion S hS h := by
    obtain ⟨t, htS, hbt⟩ := h
    exact Set.eq_univ_of_subset (Set.subset_sUnion_of_mem htS) (hS t htS hbt)

private theorem vSpace_not_chain : ¬ GenerizationsChain VSpace := by
  intro hchain
  have hlb : VSpace.left ⤳ VSpace.bot := by
    rw [specializes_iff_forall_open]
    intro U hU hbot
    rw [hU hbot]
    trivial
  have hrb : VSpace.right ⤳ VSpace.bot := by
    rw [specializes_iff_forall_open]
    intro U hU hbot
    rw [hU hbot]
    trivial
  rcases hchain hlb hrb with hlr | hrl
  · have hopen : IsOpen ({VSpace.right} : Set VSpace) := by
      intro hbot
      cases hbot
    have hmem := hlr.mem_open hopen (Set.mem_singleton VSpace.right)
    cases hmem
  · have hopen : IsOpen ({VSpace.left} : Set VSpace) := by
      intro hbot
      cases hbot
    have hmem := hrl.mem_open hopen (Set.mem_singleton VSpace.left)
    cases hmem

/-! ### 4. Downstream interface check with HTT Lemma 7.3.6.11 (`IrreducibleSpaceShape`) -/

/-- `actualPullback_irreducible` directly supplies the `[IrreducibleSpace]` hypothesis
of `HigherToposTheory.IrreducibleSpaceShape.shapeFunctor_eq_id` on the actual `TopCat`
pullback fiber. -/
example :
    let H := genericExists_of_quasiSober (X := Bool × Prop)
    let hsep : ∀ a b : Bool × Prop, fstMap a = fstMap b →
        proj H twoSier_chain a = proj H twoSier_chain b := fun a b hab ↦
      (proj_spec H twoSier_chain ((prod_spec_iff (a.1, True) a).mpr ⟨rfl, sier_spec a.2⟩)).symm.trans
        (proj_spec H twoSier_chain ((prod_spec_iff (a.1, True) b).mpr ⟨hab, sier_spec b.2⟩))
    let P : Type 0 := (pullback (nativeMap fstMap) (pointMap false) : TopCat)
    letI : IrreducibleSpace P :=
      actualPullback_irreducible H twoSier_chain fstMap hsep false ⟨(false, True), rfl⟩
    IrreducibleSpaceShape.shapeFunctor P = 𝟙 spaces.{0} := by
  intro H hsep P
  let : IrreducibleSpace P :=
    actualPullback_irreducible H twoSier_chain fstMap hsep false ⟨(false, True), rfl⟩
  exact IrreducibleSpaceShape.shapeFunctor_eq_id P

end

end SpectralValuativeQuotientExamples
