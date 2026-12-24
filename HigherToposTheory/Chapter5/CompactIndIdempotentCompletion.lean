module

public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories

import all HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter5.IndKanExtension
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.SmallFilteredIdempotentCompleteness
import HigherToposTheory.Chapter5.SmallIdempotentCompletion
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Compact Ind-objects as the idempotent completion

[HTT Lemma 5.4.2.4, printed p. 424](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=442).

Let `C` be a small quasicategory and `κ` a regular cardinal. The literal
Yoneda map into the full subcategory of `κ`-compact objects of `Ind_κ(C)` is
an idempotent completion, and this full subcategory is essentially small.

The proof follows the book. `Ind_κ(C)` has small `κ`-filtered colimits, so it
is idempotent complete by Remark 5.3.1.10, and the compact objects are stable
under retracts. Full faithfulness comes from Proposition 5.1.3.1. A compact
object `X` is the apex of the Yoneda density cone of Lemma 5.1.5.3, a small
`κ`-filtered colimit in `Ind_κ(C)`. Compactness factors the identity of `X`
through one of its legs, so `X` is a retract of a Yoneda vertex. Essential
smallness then follows from Remark 5.1.4.10.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The apex of a small `κ`-filtered colimit cone is a retract of one of the
base vertices of the cone whenever it is `κ`-compact. The retraction is the
actual cone leg. -/
theorem IsKappaCompactObject.exists_retract_filteredConeVertex
    {X K : SSet.{u}} [X.Quasicategory] [FunctorToTypes.Small.{w} K] {κ : Cardinal.{v}}
    {x : X _⦋0⦌} (hx : IsKappaCompactObject.{u, v, w} κ x)
    (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ X)
    (hc : IsColimitDiagram c) (hy : simplicialRightConePoint.app K ≫ c = SSet.const x) :
    ∃ k : K _⦋0⦌, Nonempty (Retract (HomotopyCategory.mk x)
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) := by
  obtain ⟨k, T, h₀, h₁⟩ := hx.exists_triangle_along_filteredConeLeg hK c hc hy (Edge.id x)
  let σ := SSet.yonedaEquiv T
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, h, hσ⟩ := Edge.CompStruct.exists_of_simplex σ
  have hleg : e₁₂.edge = SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (SSet.const k) ≫ c) := by
    rw [← h.d₀, hσ, ← stdSimplex.yonedaEquiv_δ_comp, h₀]
  have hid : e₀₂.edge = (Edge.id x).edge := by
    rw [← h.d₁, hσ, ← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  have hbase : (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
      simplicialRightConeFunctor.map (SSet.const k)) =
        SSet.const k ≫ simplicialRightConeDiagram.app K :=
    (simplicialRightConeDiagram.naturality (SSet.const k)).symm
  have h₁₀ : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
      (simplicialJoinStdIso 0 0).inv = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    apply (Iso.comp_inv_eq _).2
    rw [simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    ext i; fin_cases i; rfl
  have h₁₂ : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      ((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫ c) =
      (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ≫ simplicialRightConeDiagram.app K ≫ c := by
    rw [← Category.assoc, h₁₀, ← Category.assoc _ _ c, hbase, Category.assoc]
  have hx₁ : x₁ = (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k := by
    rw [← e₁₂.src_eq, hleg, ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, h₁₂,
      SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  have hx₀ : x₀ = x := by rw [← e₀₂.src_eq, hid, (Edge.id x).src_eq]
  have hx₂ : x₂ = x := by rw [← e₀₂.tgt_eq, hid, (Edge.id x).tgt_eq]
  subst x₀ x₁ x₂
  have t : Edge.CompStruct e₀₁ e₁₂ (Edge.id x) := h.ofEq rfl rfl hid
  exact ⟨k, ⟨⟨HomotopyCategory.homMk e₀₁, HomotopyCategory.homMk e₁₂,
    (HomotopyCategory.homMk_comp_homMk t).trans (HomotopyCategory.homMk_id x)⟩⟩⟩

/-- A retract between images of two vertices of a full subcategory is a
retract in the full subcategory. -/
private theorem nonempty_retract_of_fullSubcategory {D : SSet.{u}} [D.Quasicategory]
    (P : ObjectProperty D.HomotopyCategory) {a b : (fullSubcategory D P : SSet.{u}) _⦋0⦌}
    (r : Retract (HomotopyCategory.mk ((fullSubcategory D P).ι.app (op ⦋0⦌) a))
      (HomotopyCategory.mk ((fullSubcategory D P).ι.app (op ⦋0⦌) b))) :
    Nonempty (Retract (HomotopyCategory.mk a) (HomotopyCategory.mk b)) := by
  let F := mapHomotopyCategory (fullSubcategory D P).ι
  obtain ⟨hF⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  change Retract (F.obj (HomotopyCategory.mk a)) (F.obj (HomotopyCategory.mk b)) at r
  refine ⟨⟨hF.preimage r.i, hF.preimage r.r, hF.map_injective ?_⟩⟩
  rw [F.map_comp, hF.map_preimage, hF.map_preimage, F.map_id]
  exact r.retract

variable (C : SSet.{u}) [C.Quasicategory]

/-- The full subcategory of `Ind_κ(C)` spanned by its `κ`-compact objects.
Compactness is tested against small `κ`-filtered colimits. -/
abbrev compactIndObjects (κ : Cardinal.{v}) : (indObjects C κ : SSet.{u + 1}).Subcomplex :=
  fullSubcategory (indObjects C κ : SSet.{u + 1})
    (fun z ↦ IsKappaCompactObject.{u + 1, v, u} κ (HomotopyCategory.objEquiv z))

/-- The literal Yoneda map `j : C ⟶ Ind_κ(C)`, corestricted to the full
subcategory of `κ`-compact objects using Proposition 5.3.5.5. -/
def printedCompactIndYoneda {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ (compactIndObjects C κ : SSet.{u + 1}) :=
  Subcomplex.lift (printedIndYoneda C hκ)
    (range_le_fullSubcategory_of_vertices _ _ fun a ↦
      isKappaCompactObject_printedIndYonedaVertex hκ a.down)

@[reassoc (attr := simp)]
theorem printedCompactIndYoneda_ι {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    printedCompactIndYoneda C hκ ≫ (compactIndObjects C κ).ι = printedIndYoneda C hκ :=
  Subcomplex.lift_ι _ _

/-- The image of an original vertex in the compact objects of `Ind_κ(C)`. -/
abbrev printedCompactIndYonedaVertex {κ : Cardinal.{v}} (hκ : κ.IsRegular) (a : C _⦋0⦌) :
    (compactIndObjects C κ : SSet.{u + 1}) _⦋0⦌ :=
  (printedCompactIndYoneda C hκ).app (op ⦋0⦌) (ULift.up a)

set_option backward.isDefEq.respectTransparency false in
/-- The corestricted Yoneda map is fully faithful. -/
theorem printedCompactIndYoneda_isFullyFaithful {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    SimplicialMap.IsFullyFaithful (printedCompactIndYoneda C hκ) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let f := printedCompactIndYoneda C hκ
  let j := (compactIndObjects C κ).ι
  have hfj : SimplicialMap.IsFullyFaithful (f ≫ j) :=
    (printedCompactIndYoneda_ι C hκ).symm ▸ printedIndYoneda_isFullyFaithful C hκ
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  let f₁ := LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y
  let j₁ := LeanFormalizations.Quasicategories.rightMappingSpaceMap j
    (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  let : IsIso j₁ := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  have hm := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    (f ≫ j)).1 hfj x y
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hm
  exact (hasSimplicialHomotopyInverse_comp_isIso_iff f₁ j₁).1 hm

/-- `Ind_κ(C)` is idempotent complete, by Remark 5.3.1.10. -/
private theorem isIdempotentComplete_indObjects {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsIdempotentComplete (indObjects C κ : SSet.{u + 1}) := by
  have h := hasSmallKappaFilteredColimits_indObjects C hκ
  refine HasKappaFilteredColimitsIn.isIdempotentComplete.{u + 1, u, v}
    ⟨h.quasicategory, hκ, fun {I} hI p ↦ ?_⟩
  let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj I) := fun d ↦
    small_of_injective (f := ULift.down) ULift.down_injective
  exact h.exists_colimit ((isKappaFiltered_iff_shared _ _).2
    ((isKappaFiltered_ulift_iff I κ).2 ((isKappaFiltered_iff_shared _ _).1 hI))) p

/-- The compact objects of `Ind_κ(C)` form an idempotent complete full subcategory. -/
theorem isIdempotentComplete_compactIndObjects {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsIdempotentComplete (compactIndObjects C κ : SSet.{u + 1}) := by
  let P : ObjectProperty (indObjects C κ : SSet.{u + 1}).HomotopyCategory :=
    fun z ↦ IsKappaCompactObject.{u + 1, v, u} κ (HomotopyCategory.objEquiv z)
  let : P.IsStableUnderRetracts := ⟨fun {x y} r hy ↦ by
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact IsKappaCompactObject.of_retract r hy⟩
  exact (isIdempotentComplete_indObjects C hκ).fullSubcategory P

set_option backward.isDefEq.respectTransparency false in
/-- Every `κ`-compact object of `Ind_κ(C)` is a retract of a Yoneda vertex.
The retraction is a leg of the Yoneda density cone in `Ind_κ(C)`. -/
theorem exists_retract_printedCompactIndYonedaVertex {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (x : (compactIndObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    ∃ a : C _⦋0⦌, Nonempty (Retract (HomotopyCategory.mk x)
      (HomotopyCategory.mk (printedCompactIndYonedaVertex C hκ a))) := by
  let X := x.val
  let ι := (indObjects C κ).ι
  have hx : IsKappaCompactObject.{u + 1, v, u} κ X :=
    (mem_fullSubcategory_obj_zero _ _).1 x.property
  let K := printedYonedaDensityIndex C X.val
  let c := indYonedaDensityCone C κ hκ X
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C X.val
  have hK : IsKappaFiltered K κ :=
    (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension X.val).2
      ((mem_indObjects_obj_zero C κ X.val).1 X.property)
  have hy : simplicialRightConePoint.app K ≫ c = SSet.const X := by
    apply (cancel_mono ι).1
    rw [Category.assoc, indYonedaDensityCone_ι, printedYonedaDensityCone_apex, SSet.const_comp]
    rfl
  obtain ⟨k, ⟨r⟩⟩ := hx.exists_retract_filteredConeVertex hK c
    (isColimitDiagram_indYonedaDensityCone C κ hκ X) hy
  let a := printedYonedaDensityVertex k
  refine ⟨a, nonempty_retract_of_fullSubcategory _ ?_⟩
  have hv : ι.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) =
      ι.app (op ⦋0⦌) ((compactIndObjects C κ).ι.app (op ⦋0⦌)
        (printedCompactIndYonedaVertex C hκ a)) := by
    have hd : simplicialRightConeDiagram.app K ≫ c ≫ ι = printedYonedaDensityDiagram C X.val := by
      rw [indYonedaDensityCone_ι, printedYonedaDensityCone_diagram]
    have hj := congrArg (fun f ↦ f.app (op ⦋0⦌) (ULift.up a)) (printedCompactIndYoneda_ι C hκ)
    change (simplicialRightConeDiagram.app K ≫ c ≫ ι).app (op ⦋0⦌) k = _
    rw [hd]
    dsimp only at hj
    change _ = ι.app (op ⦋0⦌) (((printedCompactIndYoneda C hκ) ≫ (compactIndObjects C κ).ι).app
      (op ⦋0⦌) (ULift.up a))
    rw [hj, printedIndYonedaVertex_ι]
    rfl
  rw [Subtype.ext hv] at r
  exact r

/-- **HTT Lemma 5.4.2.4.** The literal Yoneda map into the compact objects of
`Ind_κ(C)` exhibits an idempotent completion of `C`. -/
theorem printedCompactIndYoneda_isIdempotentCompletion {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsIdempotentCompletion (printedCompactIndYoneda C hκ) :=
  ⟨printedCompactIndYoneda_isFullyFaithful C hκ, isIdempotentComplete_compactIndObjects C hκ,
    fun x ↦ by
      obtain ⟨a, h⟩ := exists_retract_printedCompactIndYonedaVertex C hκ x
      exact ⟨ULift.up a, h⟩⟩

/-- **HTT Lemma 5.4.2.4.** The compact objects of `Ind_κ(C)` form a
quasicategory that is essentially small in the universe of `C`, by Remark 5.1.4.10. -/
theorem compactIndObjects_essentiallySmall {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsEssentiallySmallQuasicategory.{u} (compactIndObjects C κ : SSet.{u + 1}) :=
  (IsIdempotentCompletion.locallySmall_and_essentiallySmall C
    (printedCompactIndYoneda_isIdempotentCompletion C hκ)).2

/-- **HTT Lemma 5.4.2.4.** The literal Yoneda map into the full subcategory of
`κ`-compact objects of `Ind_κ(C)` is an idempotent completion, and this full
subcategory is essentially small. -/
theorem printedCompactIndYoneda_isIdempotentCompletion_and_essentiallySmall
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsIdempotentCompletion (printedCompactIndYoneda C hκ) ∧
      IsEssentiallySmallQuasicategory.{u} (compactIndObjects C κ : SSet.{u + 1}) :=
  ⟨printedCompactIndYoneda_isIdempotentCompletion C hκ, compactIndObjects_essentiallySmall C hκ⟩

end

end HigherToposTheory
