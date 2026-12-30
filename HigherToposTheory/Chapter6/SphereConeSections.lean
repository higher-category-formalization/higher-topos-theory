module

public import HigherToposTheory.Chapter6.SphereConeConnectivity
import all HigherToposTheory.Chapter6.SphereConeConnectivity
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter1.SimplicialJoin

/-!
# Sections of sphere evaluations

The constant cone determines a section of the last-vertex leg of a limiting
sphere cone. We retain it in the slice, as an edge *from the identity*.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories (boundaryLastVertex exists_edge_of_homotopyCategory_hom)

universe u

namespace HigherToposTheory

noncomputable section

variable {D : SSet.{u}} [D.Quasicategory] {v a : D _⦋0⦌} {k : ℕ}

local notation "P" => Δ[0]
local notation "S" => (∂Δ[k + 1] : SSet)

/-- The diagonal gives a section of any chosen limiting sphere leg. -/
theorem sphereCone_section (q : simplicialJoin P S ⟶ D)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v)
    (hl : IsLimitDiagram q) (ev : Edge a v)
    (he : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge k ≫ q) :
    Nonempty (Edge (overcategoryVertex (Edge.id v)) (overcategoryVertex ev)) := by
  let p := (SSet.const v : S ⟶ D)
  let := quasicategory_simplicialOvercategory p
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩
  have hc : IsInfinityLimit p c := by
    unfold c
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hl
  obtain ⟨t⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hc)).isTerminal_homotopyCategory
  have hid : SSet.yonedaEquiv.symm (Edge.id v).edge = sphereEvaluationEdge k ≫ SSet.const v := by
    rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const, SSet.comp_const]
  let d := (simplicialOvercategoryVertexEquiv p).symm ⟨SSet.const v, SSet.comp_const _ v⟩
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (t.from (HomotopyCategory.mk d))
  rw [← sphereCone_restrict q hq ev he,
    ← sphereCone_restrict (SSet.const v) (SSet.comp_const _ v) (Edge.id v) hid]
  exact ⟨e.map (simplicialOvercategoryRestrict (SSet.const (boundaryLastVertex k))
    (SSet.comp_const _ v))⟩

/-- When `v` is final the leg itself is invertible, since the apex, too, is
final by closure of `(-2)`-truncated objects under limits. -/
theorem sphereCone_isIso_of_final (q : simplicialJoin P S ⟶ D)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const v)
    (hl : IsLimitDiagram q) (ev : Edge a v)
    (he : SSet.yonedaEquiv.symm ev.edge = sphereEvaluationEdge k ≫ q)
    (hv : IsTruncatedObject (-2) v) : IsIso (HomotopyCategory.homMk ev) := by
  have hδ : stdSimplex.δ (1 : Fin 2) ≫ sphereEvaluationEdge.{u} k = simplicialJoinInl P _ := by
    let i := simplicialJoinStdIso.{u} 0 0
    have hi : stdSimplex.δ (1 : Fin 2) ≫ i.inv = simplicialJoinInl P P :=
      (Iso.comp_inv_eq i).2
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.symm
    change _ ≫ i.inv ≫ simplicialJoinBifunctor.map
      (𝟙 P ×ₘ SSet.const (boundaryLastVertex k)) = _
    rw [← Category.assoc, hi, simplicialJoinInl_naturality, Category.id_comp]
  have ha : SSet.yonedaEquiv (simplicialJoinInl P S ≫ q) = a := by
    rw [← hδ, Category.assoc, ← he, stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply, ev.src_eq]
  rw [← isTruncatedMorphism_neg_two_iff_isIso,
    ← isTruncatedObject_source_iff_isTruncatedMorphism hv, ← ha]
  exact hl.isTruncatedObject (by rw [hq]; intro w; simpa using hv)

end

end HigherToposTheory
