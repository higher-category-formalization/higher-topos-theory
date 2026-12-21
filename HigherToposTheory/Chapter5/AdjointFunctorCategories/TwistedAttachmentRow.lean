module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentFiltration

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits Opposite SSet HigherToposTheory
  LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories.TwistedAttachment

set_option backward.isDefEq.respectTransparency false

open Lower

/-- The row at a fixed right endpoint, as a simplex of the original
twisted simplex. -/
def firstRow (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ T (Δ[n] : SSet.{u}) :=
  SSet.yonedaEquiv.symm (simplexOfLabels (fun i ↦ (0, i))
    (fun _ _ h ↦ ⟨le_rfl, h⟩) (fun i ↦ Fin.zero_le i))

theorem label_firstRow {n d : ℕ} (x : (Δ[n] : SSet.{u}) _⦋d⦌) (i : Fin (d+1)) :
    label ((firstRow n).app (op ⦋d⦌) x) i = (0, (stdSimplex.objEquiv x).toOrderHom i) := by
  rw [firstRow, SSet.yonedaEquiv_symm_app, label_map, label_simplexOfLabels]

abbrev sourceZero (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}).op :=
  (stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm 0))

theorem firstRow_src (n : ℕ) :
    firstRow.{u} n ≫ src (Δ[n] : SSet.{u}) = sourceZero n := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro i
  have h := label_fst_eq_src ((firstRow n).app (op ⦋d⦌) x) i.rev
  rw [label_firstRow, Fin.rev_rev] at h
  exact h.symm

theorem firstRow_tgt (n : ℕ) :
    firstRow.{u} n ≫ tgt (Δ[n] : SSet.{u}) = 𝟙 _ := by
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro i
  have h := label_snd_eq_tgt ((firstRow n).app (op ⦋d⦌) x) i
  rw [label_firstRow] at h
  exact h.symm

instance firstRow_mono (n : ℕ) : Mono (firstRow.{u} n) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨k⟩⟩
  rw [mono_iff_injective]
  intro x y h
  change (firstRow n).app (op ⦋k⦌) x = (firstRow n).app (op ⦋k⦌) y at h
  apply stdSimplex.ext
  intro i
  have hi := congrArg (fun z ↦ label z i) h
  rw [label_firstRow, label_firstRow] at hi
  exact congrArg Prod.snd hi

theorem mem_firstRow_range_iff {n d : ℕ} (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) :
    x ∈ (Subcomplex.range (firstRow n)).obj (op ⦋d⦌) ↔
      ∀ v ∈ chain x, v.1 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ v hv
    obtain ⟨i, rfl⟩ := (mem_chain _ _).mp hv
    rw [label_firstRow]
  · intro h
    let a : Fin (d+1) →o Fin (n+1) := ⟨fun i ↦ (label x i).2,
      fun _ _ hij ↦ (precedes_label x hij).2⟩
    refine ⟨stdSimplex.objMk a, label_ext (fun i ↦ ?_)⟩
    rw [label_firstRow]
    change (0, (label x i).2) = label x i
    exact Prod.ext (h _ ((mem_chain _ _).mpr ⟨i, rfl⟩)).symm rfl

theorem firstRow_cover (n : ℕ) :
    offRowRegion.{u} n ⊔ Subcomplex.range (firstRow n) = ⊤ := by
  apply top_unique
  rintro ⟨⟨d⟩⟩ x _
  rw [Subfunctor.max_obj, Set.mem_union, mem_offRowRegion_iff, mem_firstRow_range_iff]
  by_cases hx : (0,0) ∈ chain x
  · right
    intro v hv
    rcases chain_nested x (0,0) hx v hv with ha | ha
    · exact le_antisymm ha.1 (Fin.zero_le _)
    · exact le_antisymm ((chain_valid x v hv).trans ha.2) (Fin.zero_le _)
  · exact Or.inl (Or.inr hx)

theorem firstRow_preimage (n : ℕ) :
    (offRowRegion.{u} n).preimage (firstRow n) = boundary n := by
  ext ⟨⟨d⟩⟩ x
  change (firstRow n).app (op ⦋d⦌) x ∈ (offRowRegion n).obj (op ⦋d⦌) ↔ _
  rw [mem_offRowRegion_iff, mem_boundary_iff_notMem_range]
  let y := (firstRow n).app (op ⦋d⦌) x
  constructor
  · rintro (⟨v, hv⟩ | hoff)
    · refine ⟨v, ?_⟩
      rintro ⟨i, hi⟩
      have hvi : label y i = (0,v) := (label_firstRow x i).trans (congrArg (Prod.mk 0) hi)
      exact hv (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(0,v), (mem_chain y _).mpr ⟨i,hvi⟩, rfl⟩))
    · refine ⟨0, ?_⟩
      rintro ⟨i, hi⟩
      exact hoff ((mem_chain y _).mpr ⟨i, (label_firstRow x i).trans (congrArg (Prod.mk 0) hi)⟩)
  · rintro ⟨v, hv⟩
    by_cases h : v = 0
    · right
      subst v
      intro he
      obtain ⟨i, hi⟩ := (mem_chain y _).mp he
      exact hv ⟨i, congrArg Prod.snd ((label_firstRow x i).symm.trans hi)⟩
    · left
      refine ⟨v, ?_⟩
      intro he
      rcases Finset.mem_union.mp he with hl | hr
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨i, rfl⟩ := (mem_chain y _).mp hz
        exact h (congrArg Prod.fst (label_firstRow x i))
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨i, rfl⟩ := (mem_chain y _).mp hz
        exact hv ⟨i, (congrArg Prod.snd (label_firstRow x i)).symm⟩

theorem firstRow_boundary_range (n : ℕ) :
    Subcomplex.range ((boundary.{u} n).ι ≫ firstRow n) ≤ offRowRegion n := by
  rw [Subcomplex.range_comp, show Subcomplex.range (boundary.{u} n).ι = boundary n from
    Subfunctor.range_ι _, Subcomplex.image_le_iff, firstRow_preimage]

noncomputable abbrev firstRowBoundary (n : ℕ) : (boundary.{u} n).toSSet ⟶ (offRowRegion n).toSSet :=
  (offRowRegion n).lift ((boundary n).ι ≫ firstRow n) (firstRow_boundary_range n)

/-- The remaining fixed row attaches by an actual pushout along its full
boundary, in every dimension. -/
theorem isPushout_firstRow (n : ℕ) :
    IsPushout (boundary.{u} n).ι (firstRowBoundary n) (firstRow n) (offRowRegion n).ι := by
  have hp := isPushout_attachSimplex (firstRow.{u} n) (firstRow_cover n)
    (firstRow_preimage n) (firstRow_boundary_range n) le_top le_top
  let e : (⊤ : (T (Δ[n] : SSet.{u})).Subcomplex).toSSet ≅ T (Δ[n] : SSet.{u}) :=
    asIso (⊤ : (T (Δ[n] : SSet.{u})).Subcomplex).ι
  refine hp.of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm ?_ ?_ ?_ ?_
  · simp
  · simp
  · apply (cancel_mono e.hom).mp
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Subcomplex.lift_ι (firstRow.{u} n) (le_top : Subcomplex.range (firstRow n) ≤ (⊤ : (T (Δ[n] : SSet.{u})).Subcomplex))
  · apply (cancel_mono e.hom).mp
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Subcomplex.homOfLE_ι (le_top : offRowRegion.{u} n ≤ (⊤ : (T (Δ[n] : SSet.{u})).Subcomplex))

end HigherToposTheory.AdjointFunctorCategories.TwistedAttachment
