module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentCoordinates
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories.TwistedAttachment

private abbrev LexVertex (n : ℕ) := (Fin (n+1))ᵒᵈ ×ₗ Fin (n+1)

private def vertexLex {n : ℕ} : Vertex n ≃ LexVertex n :=
  ⟨fun v ↦ toLex (OrderDual.toDual v.1, v.2),
    fun v ↦ (OrderDual.ofDual (ofLex v).1, (ofLex v).2),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem lex_of_precedes {n : ℕ} {x y : Vertex n} (h : precedes x y) :
    vertexLex x ≤ vertexLex y :=
  Prod.Lex.toLex_le_toLex'.mpr ⟨h.1, fun _ ↦ h.2⟩

noncomputable def chainEnum {n : ℕ} (s : Finset (Vertex n)) :
    Fin s.card → Vertex n :=
  fun k ↦ vertexLex.symm ((s.map vertexLex.toEmbedding).orderEmbOfFin (Finset.card_map _) k)

theorem chainEnum_mem {n : ℕ} (s : Finset (Vertex n)) (i : Fin s.card) :
    chainEnum s i ∈ s := by
  have he := (s.map vertexLex.toEmbedding).orderEmbOfFin_mem (Finset.card_map _) i
  obtain ⟨v, hv, h⟩ := Finset.mem_map.mp he
  simpa [chainEnum, ← h] using hv

theorem chainEnum_injective {n : ℕ} (s : Finset (Vertex n)) :
    Function.Injective (chainEnum s) :=
  vertexLex.symm.injective.comp ((s.map vertexLex.toEmbedding).orderEmbOfFin _).injective

theorem chainEnum_surj {n : ℕ} (s : Finset (Vertex n)) (v : Vertex n) (hv : v ∈ s) :
    ∃ i, chainEnum s i = v := by
  have h : vertexLex v ∈ (s.map vertexLex.toEmbedding : Set (LexVertex n)) :=
    Finset.mem_map.mpr ⟨v, hv, rfl⟩
  rw [← (s.map vertexLex.toEmbedding).range_orderEmbOfFin (Finset.card_map _)] at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, vertexLex.symm_apply_eq.mpr hi⟩

theorem chainEnum_precedes_iff {n : ℕ} {s : Finset (Vertex n)} (hs : OffRow s)
    (i j : Fin s.card) :
    precedes (chainEnum s i) (chainEnum s j) ↔ i ≤ j := by
  have hle : (vertexLex (chainEnum s i) ≤ vertexLex (chainEnum s j)) ↔ i ≤ j := by
    simpa only [chainEnum, Equiv.apply_symm_apply] using
      ((s.map vertexLex.toEmbedding).orderEmbOfFin (Finset.card_map _)).le_iff_le (a := i) (b := j)
  refine ⟨fun h ↦ hle.mp (lex_of_precedes h), fun h ↦ ?_⟩
  rcases hs.nested _ (chainEnum_mem s i) _ (chainEnum_mem s j) with hij | hji
  · exact hij
  · have hji' := (hle.mpr h).antisymm (lex_of_precedes hji)
    have hEq := chainEnum_injective s (vertexLex.injective hji')
    simpa only [hEq] using hji

namespace Lower

variable {n : ℕ}

abbrev dim (s : Lower n) := s.val.card

theorem upper_card (s : Lower n) : s.upper.card = s.dim + 1 :=
  Finset.card_insert_of_notMem s.pivot_notMem

noncomputable def upperLabel (s : Lower n) (i : Fin (s.dim + 1)) : Vertex n :=
  chainEnum s.upper (i.cast s.upper_card.symm)

theorem upperLabel_surj (s : Lower n) (v : Vertex n) (hv : v ∈ s.upper) :
    ∃ i, s.upperLabel i = v := by
  obtain ⟨i, hi⟩ := chainEnum_surj s.upper v hv
  exact ⟨i.cast s.upper_card, hi⟩

theorem upperLabel_precedes_iff (s : Lower n) (i j : Fin (s.dim + 1)) :
    precedes (s.upperLabel i) (s.upperLabel j) ↔ i ≤ j :=
  chainEnum_precedes_iff s.upper_offRow _ _

theorem upperLabel_injective (s : Lower n) : Function.Injective s.upperLabel :=
  (chainEnum_injective s.upper).comp (Fin.cast_injective _)

theorem upperLabel_mem (s : Lower n) (i : Fin (s.dim + 1)) :
    s.upperLabel i ∈ s.upper :=
  chainEnum_mem s.upper _

noncomputable def upperSimplex (s : Lower n) : (T (Δ[n] : SSet.{u})) _⦋s.dim⦌ :=
  simplexOfLabels s.upperLabel (fun i j hij ↦ (s.upperLabel_precedes_iff i j).mpr hij)
    (fun i ↦ s.upper_offRow.valid _ (s.upperLabel_mem i))

@[simp] theorem upperSimplex_label (s : Lower n) (i : Fin (s.dim + 1)) :
    label s.upperSimplex.{u} i = s.upperLabel i :=
  label_simplexOfLabels _ _ _ _

theorem upperSimplex_chain (s : Lower n) : chain s.upperSimplex.{u} = s.upper := by
  ext v
  rw [mem_chain]
  simp only [upperSimplex_label]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ s.upperLabel_mem i, fun hv ↦ s.upperLabel_surj v hv⟩

noncomputable def cell (s : Lower n) : (Δ[s.dim] : SSet.{u}) ⟶ T (Δ[n] : SSet.{u}) :=
  SSet.yonedaEquiv.symm s.upperSimplex

theorem mem_range_cell {d : ℕ} (s : Lower n) (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) :
    x ∈ (Subcomplex.range s.cell).obj (op ⦋d⦌) ↔ chain x ⊆ s.upper := by
  rw [cell, cellRange x _ (fun i j h ↦ (s.upperLabel_precedes_iff i j).mp (by
    simpa only [upperSimplex_label] using h)), s.upperSimplex_chain]

theorem label_cell_app {d : ℕ} (s : Lower n) (x : (Δ[s.dim] : SSet.{u}) _⦋d⦌)
    (i : Fin (d+1)) :
    label (s.cell.app (op ⦋d⦌) x) i = s.upperLabel ((stdSimplex.objEquiv x).toOrderHom i) := by
  change label ((SSet.yonedaEquiv.symm s.upperSimplex).app (op ⦋d⦌) x) i = _
  rw [SSet.yonedaEquiv_symm_app, label_map, upperSimplex_label]

instance cell_mono (s : Lower n) : Mono s.cell.{u} := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨k⟩⟩
  rw [mono_iff_injective]
  intro x y h
  change (s.cell.app (op ⦋k⦌) x) = (s.cell.app (op ⦋k⦌) y) at h
  apply stdSimplex.ext
  intro i
  have hi := congrArg (fun z ↦ label z i) h
  rw [label_cell_app, label_cell_app] at hi
  exact s.upperLabel_injective hi

noncomputable def pivotIndex (s : Lower n) : Fin (s.dim + 1) :=
  (s.upperLabel_surj s.offRow.pivot (Finset.mem_insert_self _ _)).choose

theorem upperLabel_pivotIndex (s : Lower n) : s.upperLabel s.pivotIndex = s.offRow.pivot :=
  (s.upperLabel_surj s.offRow.pivot (Finset.mem_insert_self _ _)).choose_spec

theorem pivotIndex_ne_last (s : Lower n) : s.pivotIndex ≠ Fin.last s.dim := by
  obtain ⟨j, hj⟩ := s.upperLabel_surj _ (Finset.mem_insert_of_mem s.offRow.step_mem)
  have hp := s.offRow.pivot_precedes_step
  have h := (s.upperLabel_precedes_iff s.pivotIndex j).mp (by rw [s.upperLabel_pivotIndex, hj]; exact hp.1)
  have hn : s.pivotIndex ≠ j := fun e ↦ hp.2 ((s.upperLabel_pivotIndex.symm.trans
    (congrArg s.upperLabel e)).trans hj)
  exact ne_of_lt ((lt_of_le_of_ne h hn).trans_le (Fin.le_last j))

end Lower

end HigherToposTheory.AdjointFunctorCategories.TwistedAttachment
