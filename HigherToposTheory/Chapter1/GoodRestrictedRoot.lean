module

public import HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion
public import HigherToposTheory.Chapter1.CompactCellSubtrees
public import Mathlib.CategoryTheory.Limits.Comma
import all HigherToposTheory.Chapter1.CellTreePairDescent
import all HigherToposTheory.Chapter1.CellTreeTransfiniteRetracts
import HigherToposTheory.Chapter1.CellTreeResidual
import HigherToposTheory.Chapter1.LowerSubtreeUnion
import HigherToposTheory.Chapter1.LowerCellSubtrees
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Good restricted roots of compact cell trees

Apply the accessible-subcategory criterion to the actual inclusion arrows from
the intersections with the fixed lower subtree. Cobase change the restricted
arrow to that subtree by the canonical lower-subtree union pushout.
-/

public section

open CategoryTheory Limits MorphismProperty Set

universe w v u

namespace HigherToposTheory.CellTree

noncomputable section

variable {C : Type u} [Category.{v} C] {R : C} {A : Type w} [PartialOrder A] [WellFoundedLT A]
  {G : MorphismProperty C}

section CellMembership

variable [HasColimitsOfSize.{w,w} C] (T : CellTree G R A)

/-- Membership of an actual lower-subtree comparison uses only its new cells. -/
theorem inclusion_mem_of_cells {S : MorphismProperty C} [IsWeaklySaturated.{w} S]
    {D E : Set A} (hD : IsLowerSet D) (hE : IsLowerSet E) (hDE : D ⊆ E)
    (hCells : ∀ a ∈ E \ D, S (T.cell a)) : S (inclusion T.diagram hDE).right := by
  let K : Set ↥(Dᶜ) := {a | a.val ∈ E}
  have hK : IsLowerSet K := fun _ _ h hb ↦ hE h hb
  let T' := (T.residual hD).lowerSubtree hK
  let T'' : CellTree S (colimit (restrict T.diagram D)).right K :=
    { diagram := T'.diagram
      cellSource := T'.cellSource
      cellTarget := T'.cellTarget
      cell := T'.cell
      cell_mem := fun a ↦ hCells a.val.val ⟨a.property, a.val.property⟩
      attach := T'.attach
      cellMap := T'.cellMap
      isPushout := T'.isPushout }
  let e : (Set.univ : Set K) ≃o K :=
    { toEquiv := Equiv.subtypeUnivEquiv (fun _ ↦ Set.mem_univ _)
      map_rel_iff' := Iff.rfl }
  let c := residualCocone T.diagram hDE hE (R := K) (fun _ ↦ Iff.rfl)
  let hc := isColimit_residualCocone T.diagram hDE hE hD (R := K) (fun _ ↦ Iff.rfl)
  let h : IsColimit (c.whisker e.equivalence.functor) :=
    (Functor.Final.isColimitWhiskerEquiv e.equivalence.functor c).symm hc
  let cmp : colimit (restrict T''.diagram Set.univ) ≅ c.pt :=
    (colimit.isColimit _).coconePointUniqueUpToIso h
  have hm : S (colimit (restrict T''.diagram Set.univ)).hom :=
    weakSaturation_le le_rfl _ T''.root_mem_weakSaturation
  let : IsIso cmp.hom.right := (Under.forget _).map_isIso cmp.hom
  have hw := Under.w cmp.hom
  change S c.pt.hom
  rw [← hw]
  exact (S.cancel_right_of_respectsIso _ cmp.hom.right).2 hm

end CellMembership

section Accessibility

variable [IsLocallyPresentable.{w} C] {κ τ : Cardinal.{w}} [Fact κ.IsRegular] [Fact τ.IsRegular]

local instance : HasColimitsOfSize.{w,w} (Arrow C) where
  has_colimits_of_shape _ := Arrow.hasColimitsOfShape

private def isColimit_underArrows {J : Type w} [SmallCategory J] [IsConnected J]
    {F : J ⥤ Arrow (Under R)} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((Under.forget R).mapArrow.mapCocone c) := by
  change IsColimit (C := Comma (𝟭 C) (𝟭 C)) _
  apply Comma.fstSndJointlyReflectColimit
  · exact isColimitOfPreserves (Arrow.leftFunc ⋙ Under.forget R) hc
  · exact isColimitOfPreserves (Arrow.rightFunc ⋙ Under.forget R) hc

/-- Given a compact-root tree and a fixed lower subtree of arbitrary size, a
small seed in a larger good subtree is contained in a small lower subset whose
union with the fixed subtree is again good. The membership in the cofibration
class is needed only for the cells off the fixed lower subtree. -/
theorem exists_small_good_union_of_containsSmallFilteredSubcolimits
    {T : CellTree G R A} (hT : T.IsKappaGood τ) (hR : IsCardinalPresentable R τ)
    {S W : MorphismProperty C} [IsWeaklySaturated.{w} S]
    [IsWeaklySaturated.{w} (S ⊓ W)] [W.RespectsIso]
    (hW : ContainsSmallFilteredSubcolimits (fun a : Arrow C ↦ W a.hom) κ τ)
    {D E seed : Set A} (hD : IsLowerSet D) (hE : IsLowerSet E) (hDE : D ⊆ E)
    (hCells : ∀ a ∈ E \ D, S (T.cell a))
    (hGood : W (inclusion T.diagram hDE).right) (hSeed : seed ⊆ E)
    (hSmall : HasCardinalLT seed τ) :
    ∃ K : Set A, seed ⊆ K ∧ K ⊆ E ∧ IsLowerSet K ∧ HasCardinalLT K τ ∧
      W (inclusion T.diagram (Set.subset_union_left : D ⊆ D ∪ K)).right := by
  let J := SmallLowerSet A τ
  let : IsCardinalFiltered J τ := isCardinalFiltered_smallLowerSet
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J τ
  let : IsDirectedOrder J := IsFiltered.isDirectedOrder J
  let : IsConnected J := IsFiltered.isConnected J
  let stage (j : J) : Set A := E ∩ (j.val : Set A)
  have mono : Monotone stage := fun _ _ h ↦ Set.inter_subset_inter_right E h
  have hLower (j : J) : IsLowerSet (stage j) := hE.inter j.val.lower'
  have small (j : J) : HasCardinalLT (stage j) τ :=
    j.property.of_injective _ (inclusion_injective Set.inter_subset_right)
  let F := stagePairs T.diagram D stage mono ⋙ (Under.forget R).mapArrow
  let hd (j : J) : D ∩ stage j ⊆ D := Set.inter_subset_left
  let he (j : J) : stage j ⊆ E := Set.inter_subset_left
  have cover (a : E) : ∃ j : J, a.val ∈ stage j :=
    ⟨⟨LowerSet.Iic a.val, hasCardinalLT_Iic _ (hT.predecessors a.val)⟩, a.property, le_rfl⟩
  let c := stagePairCocone T.diagram D stage mono hDE hd he
  have hc : IsColimit c :=
    isColimit_stagePairCocone T.diagram D stage mono hDE hd he
      (fun a ↦ by
        obtain ⟨j, hj⟩ := cover ⟨a.val, hDE a.property⟩
        exact ⟨j, a.property, hj⟩)
      cover
  have hCompact (j : J) : IsCardinalPresentable (F.obj j) τ := by
    let : IsCardinalPresentable (colimit (restrict T.diagram (D ∩ stage j))).right τ :=
      compact_tree_colimit G τ hT hR
        ((small j).of_injective _ (inclusion_injective Set.inter_subset_right))
    let : IsCardinalPresentable (colimit (restrict T.diagram (stage j))).right τ :=
      compact_tree_colimit G τ hT hR (small j)
    change IsCardinalPresentable (Arrow.mk (inclusion T.diagram (Set.inter_subset_right :
      D ∩ stage j ⊆ stage j)).right) τ
    exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) _
  let j₀ := smallLowerClosure hT.predecessors hSmall
  obtain ⟨L, hjL, hL, hLf, hWL⟩ := hW J F hCompact _
    (isColimit_underArrows hc) hGood {j₀}
    (hasCardinalLT_of_finite _ _ (Fact.out : τ.IsRegular).aleph0_le)
  let : IsFiltered L := isFiltered_of_isCardinalFiltered L κ
  let : IsDirectedOrder L := IsFiltered.isDirectedOrder L
  let : IsConnected L := IsFiltered.isConnected L
  let K := ⋃ j : L, stage j.val
  have hKE : K ⊆ E := Set.iUnion_subset (fun _ ↦ Set.inter_subset_left)
  have hK : IsLowerSet K := isLowerSet_iUnion (fun j ↦ hLower j.val)
  have hKS : HasCardinalLT K τ := hasCardinalLT_iUnion _ hL (fun j ↦ small j.val)
  let hDK : D ∩ K ⊆ K := Set.inter_subset_right
  let right (j : L) : stage j.val ⊆ K := Set.subset_iUnion (fun j : L ↦ stage j.val) j
  let left (j : L) : D ∩ stage j.val ⊆ D ∩ K := Set.inter_subset_inter_right D (right j)
  have mono' : Monotone (fun j : L ↦ stage j.val) := fun _ _ h ↦ mono h
  let c' := stagePairCocone T.diagram D (fun j : L ↦ stage j.val) mono' hDK left right
  have hc' : IsColimit c' :=
    isColimit_stagePairCocone T.diagram D _ mono' hDK left right
      (fun a ↦ by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp a.property.2
        exact ⟨j, a.property.1, hj⟩)
      (fun a ↦ Set.mem_iUnion.mp a.property)
  let e : colimit (restrict F L) ≅ Arrow.mk (inclusion T.diagram hDK).right :=
    (colimit.isColimit _).coconePointUniqueUpToIso (isColimit_underArrows hc')
  have hw : W (inclusion T.diagram hDK).right := (W.arrow_iso_iff e).1 hWL
  have hs : S (inclusion T.diagram hDK).right :=
    T.inclusion_mem_of_cells (hD.inter hK) hK hDK (fun a ha ↦
      hCells a ⟨hKE ha.1, fun hd ↦ ha.2 ⟨hd, ha.1⟩⟩)
  have hp := (isPushout_lowerUnion T.diagram hD hK).map (Under.forget R)
  have hGoodK : W (inclusion T.diagram (Set.subset_union_left : D ⊆ D ∪ K)).right :=
    ((S ⊓ W).of_isPushout hp ⟨hs, hw⟩).2
  refine ⟨K, ?_, hKE, hK, hKS, hGoodK⟩
  intro a ha
  exact Set.mem_iUnion.mpr ⟨⟨j₀, hjL (Set.mem_singleton _)⟩, hSeed ha, subset_lowerClosure ha⟩

end Accessibility

end

end HigherToposTheory.CellTree
