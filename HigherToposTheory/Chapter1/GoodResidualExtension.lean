module

public import HigherToposTheory.Chapter1.GoodSubtreeExhaustion
import all HigherToposTheory.Chapter1.GoodSubtreeExhaustion
public import HigherToposTheory.Chapter1.CellTreeResidual

/-!
# Good enlargement in a residual cell tree

The paired compact colimits for an encompassing tree restrict to the actual
colimit under the base of the residual tree.
-/

public section

open CategoryTheory Limits MorphismProperty Set

universe w v u

namespace HigherToposTheory.CellTree

noncomputable section

variable {C : Type u} [Category.{v} C] [IsLocallyPresentable.{w} C]
  {R : C} {A : Type w} [PartialOrder A] [WellFoundedLT A]
  {G S W : MorphismProperty C} [IsWeaklySaturated.{w} S] [IsWeaklySaturated.{w} (S ⊓ W)]
  [W.RespectsIso]

local instance : HasColimitsOfSize.{w,w} (Arrow C) where
  has_colimits_of_shape _ := Arrow.hasColimitsOfShape

variable (T : CellTree G R A) {D : Set A} (hD : IsLowerSet D)
  (hCells : ∀ a ∉ D, S (T.cell a))

/-- The residual tree with the original labels read in the class valid outside its base. -/
@[expose] def residualOfCells : CellTree S (colimit (restrict T.diagram D)).right ↥(Dᶜ) :=
  let U := T.residual hD
  { diagram := U.diagram
    cellSource := U.cellSource
    cellTarget := U.cellTarget
    cell := U.cell
    cell_mem := fun a ↦ hCells a.val a.property
    attach := U.attach
    cellMap := U.cellMap
    isPushout := U.isPushout }

private abbrev absolute (D : Set A) (B : Set ↥(Dᶜ)) : Set A :=
  D ∪ Subtype.val '' B

include hD in
omit [WellFoundedLT A] in
private theorem lower_absolute {B : Set ↥(Dᶜ)} (hB : IsLowerSet B) :
    IsLowerSet (absolute D B) := by
  intro a b hab hb
  rcases hb with hb | ⟨b', hb', eq⟩
  · exact Or.inl (hD hab hb)
  · by_cases hb : b ∈ D
    · exact Or.inl hb
    · have hbb : b ≤ b'.val := by rw [eq]; exact hab
      exact Or.inr ⟨⟨b, hb⟩, hB hbb hb', rfl⟩

private def residualAbsoluteIso {B : Set ↥(Dᶜ)} (hB : IsLowerSet B) :
    colimit (restrict (T.residualOfCells hD hCells).diagram B) ≅
      Under.mk (inclusion T.diagram (Set.subset_union_left : D ⊆ absolute D B)).right := by
  let c := residualCocone T.diagram Set.subset_union_left (lower_absolute hD hB)
    (R := B) (fun a ↦ by
      have ha : a.val ∉ D := a.property
      simp [ha])
  let hc := isColimit_residualCocone T.diagram Set.subset_union_left (lower_absolute hD hB)
    hD (R := B) (fun a ↦ by
      have ha : a.val ∉ D := a.property
      simp [ha])
  exact (colimit.isColimit (restrict (T.residualOfCells hD hCells).diagram B)).coconePointUniqueUpToIso hc

omit [IsWeaklySaturated S] [IsWeaklySaturated (S ⊓ W)] in
private theorem good_residual_iff {B : Set ↥(Dᶜ)} (hB : IsLowerSet B) :
    (T.residualOfCells hD hCells).Good W B ↔
      W (inclusion T.diagram (Set.subset_union_left : D ⊆ absolute D B)).right := by
  let e := T.residualAbsoluteIso hD hCells hB
  let : IsIso e.hom.right := (Under.forget _).map_isIso e.hom
  rw [show (inclusion T.diagram (Set.subset_union_left : D ⊆ absolute D B)).right =
    (colimit (restrict (T.residualOfCells hD hCells).diagram B)).hom ≫ e.hom.right from
      (Under.w e.hom).symm, W.cancel_right_of_respectsIso]
  exact ⟨And.right, fun h ↦ ⟨hB, h⟩⟩

variable {κ τ : Cardinal.{w}} [Fact κ.IsRegular] [Fact τ.IsRegular]

/-- The good-subtree enlargement of observation (ii) on the actual
residual diagram. The compactness bound is on the root of the encompassing
tree, while the root of the residual diagram is unrestricted. -/
theorem residual_extendGood (hT : T.IsKappaGood τ) (hR : IsCardinalPresentable R τ)
    (hW : ContainsSmallFilteredSubcolimits (fun a : Arrow C ↦ W a.hom) κ τ) :
    (T.residualOfCells hD hCells).ExtendGood W τ := by
  intro E seed hE hSE hsmall
  let E' := absolute D E
  let seed' : Set A := Subtype.val '' seed
  have hseed' : HasCardinalLT seed' τ :=
    hsmall.of_surjective (fun a ↦ (⟨a.val.val, ⟨a.val, a.property, rfl⟩⟩ : seed'))
      (fun ⟨_, a, ha, he⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext he⟩)
  have hSE' : seed' ⊆ E' := fun _ ⟨a, ha, he⟩ ↦ Or.inr ⟨a, hSE ha, he⟩
  obtain ⟨K, hSK, hKE, hK, hsmallK, hGood⟩ :=
    exists_small_good_union_of_containsSmallFilteredSubcolimits hT hR hW hD
      (lower_absolute hD hE.1) Set.subset_union_left (fun a ha ↦ hCells a ha.2)
      ((T.good_residual_iff hD hCells hE.1).1 hE) hSE' hseed'
  let K' : Set ↥(Dᶜ) := Subtype.val ⁻¹' K
  have hK' : IsLowerSet K' := fun _ _ h hb ↦ hK h hb
  have hEq : absolute D K' = D ∪ K := by
    ext a
    constructor
    · rintro (ha | ⟨b, hb, rfl⟩)
      · exact Or.inl ha
      · exact Or.inr hb
    · rintro (ha | ha)
      · exact Or.inl ha
      · by_cases h : a ∈ D
        · exact Or.inl h
        · exact Or.inr ⟨⟨a, h⟩, ha, rfl⟩
  refine ⟨K', (fun a ha ↦ hSK ⟨a, ha, rfl⟩), ?_, ?_, ?_⟩
  · intro a ha
    rcases hKE ha with h | ⟨a', ha', eq⟩
    · exact (a.property h).elim
    · exact Subtype.ext eq ▸ ha'
  · exact hsmallK.of_injective (fun a ↦ (⟨a.val.val, a.property⟩ : K))
      (fun _ _ eq ↦ Subtype.ext (Subtype.ext (congrArg (fun (b : K) ↦ b.val) eq)))
  · apply (T.good_residual_iff hD hCells hK').2
    exact (T.inclusionMem_congr _ _ hEq).2 hGood

end

end HigherToposTheory.CellTree
