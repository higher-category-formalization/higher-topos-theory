module

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter6.RelativeHomotopyBoundaryIncidence
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter6.SpacesVsSetSheaves
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Example: Original-space geometric boundary comparison for `δ` on a triangle with nontrivial `π₁`

We instantiate `IsInfinityTopos.exists_originalTriangleBoundary_compare_δMap` (and
`OriginalTriangleBoundary.exists_compare_δMap` / `exists_compare_δMap_disc`) in `spaces.{u}` on
the concrete composable triangle

```
Bool --boolToBZ2--> B(ℤ/2) --collapseBZ2--> *
```

where `B(ℤ/2)` is not `0`-truncated (`π₁(B(ℤ/2)) ≅ ℤ/2`) and all three morphisms `f`, `g`, `h = g ∘ f`
are non-equivalences. For every degree `i : ℕ` (and concretely at `i = 0`, where `δ₁` maps from
`f^* π₁(B(ℤ/2))` to `π₀(f)`), we exhibit:

1. a `RelativeHomotopyTriangleSequence σ`,
2. concrete sphere truncations `τ`, `υ`, evaluated source product `P`, associated slice pullback
   `F` along `boolToBZ2`, and an `OriginalTriangleBoundary σ τ P υ (typedSlicePullback _ F)`,
3. commuting comparison isomorphisms in both `ho(spaces_{/Bool})` (with target basepoint
   compatibility) and `Disc(spaces_{/Bool})` identifying `B.boundary` / `B.discEdge` with
   `L.δMap i`.

The degree-zero example also compares both neighboring arrows using the same endpoint
isomorphisms for all three maps.
-/

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open HigherToposTheory.SpacesVsSetSheaves
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.RelativeHomotopyDeltaComparison

noncomputable section

/-- The two-point discrete Kan complex in `KanCat.{u}`. -/
abbrev boolSpace : KanCat.{u} := discreteKan (ULift.{u} Bool)

/-- The unique 0-simplex of `B(ℤ/2)`. -/
def bz2Basepoint : classifyingSpaceZMod2.{u}.obj _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star ZMod2Group.{u})

/-- Constant map `Bool ⟶ B(ℤ/2)` sending both points to the basepoint of `B(ℤ/2)`. -/
def boolToBZ2 : boolSpace.{u} ⟶ classifyingSpaceZMod2.{u} :=
  ⟨SSet.const bz2Basepoint.{u}⟩

/-- Collapse `B(ℤ/2) ⟶ *` in `KanCat.{u}`. -/
def collapseBZ2 : classifyingSpaceZMod2.{u} ⟶ onePointSpace.{u} :=
  ⟨(Functor.isTerminalConst _ Types.isTerminalPUnit).from _⟩

/-- Collapse `Bool ⟶ *` in `KanCat.{u}` (equal to `boolToBZ2 ≫ collapseBZ2`). -/
def collapseBool : boolSpace.{u} ⟶ onePointSpace.{u} :=
  boolToBZ2 ≫ collapseBZ2

/-- Composable triangle `σ` in `spaces.{u}` for composable morphisms in `KanCat.{u}`. -/
def spacesCompStruct {X Y Z : KanCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Edge.CompStruct (spacesEdgeOfHom f) (spacesEdgeOfHom g) (spacesEdgeOfHom (f ≫ g)) := by
  let N := ordinaryToSimplicialNerve KanCat.{u}
  let s : (nerve KanCat.{u}) _⦋2⦌ := ComposableArrows.mk₂ f g
  refine ⟨N.app (op ⦋2⦌) s, ?_, ?_, ?_⟩
  · change spaces.{u}.δ 2 (N.app (op ⦋2⦌) s) = N.app (op ⦋1⦌) (ComposableArrows.mk₁ f)
    rw [← SSet.δ_naturality_apply N 2 s]
    exact congrArg (N.app (op ⦋1⦌)) (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl)
      (fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact Category.comp_id f))
  · change spaces.{u}.δ 0 (N.app (op ⦋2⦌) s) = N.app (op ⦋1⦌) (ComposableArrows.mk₁ g)
    rw [← SSet.δ_naturality_apply N 0 s]
    exact congrArg (N.app (op ⦋1⦌)) (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl)
      (fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl))
  · change spaces.{u}.δ 1 (N.app (op ⦋2⦌) s) = N.app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g))
    rw [← SSet.δ_naturality_apply N 1 s]
    exact congrArg (N.app (op ⦋1⦌)) (ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl)
      (fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl))

private theorem not_isIso_homMk_spacesEdgeOfHom_of_not_bijective_mapπ₀
    {X Y : KanCat.{u}} (p : X ⟶ Y) (h : ¬ Function.Bijective (mapπ₀ p.hom)) :
    ¬ IsIso (homMk (spacesEdgeOfHom p)) := by
  intro hIso
  have hBij : Function.Bijective (spacesπ₀.map (homMk (spacesEdgeOfHom p))) :=
    (isIso_iff_bijective _).1 inferInstance
  have hMap : ∀ c : X.obj.π₀,
      spacesπ₀.map (homMk (spacesEdgeOfHom p)) c = mapπ₀ p.hom c := fun c ↦ by
    change mapπ₀ (spacesHom (spacesEdgeOfHom p)).hom c = mapπ₀ p.hom c
    rw [spacesHom_spacesEdgeOfHom p]
    rfl
  refine h ⟨fun a b hab ↦ hBij.1 ((hMap a).trans (hab.trans (hMap b).symm)), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hBij.2 y
  exact ⟨x, (hMap x).symm.trans hx⟩

/-- `B(ℤ/2)` is not `0`-truncated in `spaces.{u}`. -/
theorem not_isTruncatedObject_zero_bz2 :
    ¬ IsTruncatedObject 0 (spaces.ofKan classifyingSpaceZMod2.{u}) := by
  intro htr
  let : classifyingSpaceZMod2.{u}.obj.KanComplex := classifyingSpaceZMod2.{u}.property
  exact not_isHomotopyTruncated_zero_classifyingSpaceZMod2
    ((isTruncatedObject_spaces_iff 0 classifyingSpaceZMod2.{u}.obj).1 htr)

/-- `Bool ⟶ B(ℤ/2)` is not an equivalence in `spaces.{u}`. -/
theorem not_isIso_boolToBZ2 : ¬ IsIso (homMk (spacesEdgeOfHom boolToBZ2.{u})) := by
  apply not_isIso_homMk_spacesEdgeOfHom_of_not_bijective_mapπ₀
  intro hBij
  have hEq : π₀.mk (X := boolSpace.{u}.obj) (⟨true⟩ : ULift.{u} Bool) =
      π₀.mk (X := boolSpace.{u}.obj) (⟨false⟩ : ULift.{u} Bool) := by
    apply hBij.1
    rw [mapπ₀_mk, mapπ₀_mk]
    rfl
  have hVal := congrArg (π₀.lift (X := boolSpace.{u}.obj) (fun b ↦ b)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) hEq
  simp at hVal

/-- `B(ℤ/2) ⟶ *` is not an equivalence in `spaces.{u}`. -/
theorem not_isIso_collapseBZ2 : ¬ IsIso (homMk (spacesEdgeOfHom collapseBZ2.{u})) := by
  intro hIso
  have hPt : IsTruncatedObject 0 (spaces.ofKan onePointSpace.{u}) :=
    isTruncatedObject_zero_of_isFinal isFinal_onePointSpace.{u}
  have hBZ2 : IsTruncatedObject 0 (spaces.ofKan classifyingSpaceZMod2.{u}) :=
    (isTruncatedObject_iff_of_iso (asIso (homMk (spacesEdgeOfHom collapseBZ2.{u}))) 0).2 hPt
  exact not_isTruncatedObject_zero_bz2 hBZ2

/-- `Bool ⟶ *` is not an equivalence in `spaces.{u}`. -/
theorem not_isIso_collapseBool : ¬ IsIso (homMk (spacesEdgeOfHom collapseBool.{u})) := by
  apply not_isIso_homMk_spacesEdgeOfHom_of_not_bijective_mapπ₀
  intro hBij
  have hEq : π₀.mk (X := boolSpace.{u}.obj) (⟨true⟩ : ULift.{u} Bool) =
      π₀.mk (X := boolSpace.{u}.obj) (⟨false⟩ : ULift.{u} Bool) := by
    apply hBij.1
    rw [mapπ₀_mk, mapπ₀_mk]
    rfl
  have hVal := congrArg (π₀.lift (X := boolSpace.{u}.obj) (fun b ↦ b)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) hEq
  simp at hVal

/-- Concrete moving witness of the original-space geometric boundary comparison for `δ` in every
degree `i : ℕ` on `Bool --boolToBZ2--> B(ℤ/2) --collapseBZ2--> *` in `spaces.{u}`. -/
theorem exists_nontrivial_deltaBoundaryComparison_spaces (i : ℕ) :
    let σ := spacesCompStruct boolToBZ2.{u} collapseBZ2.{u}
    letI : (pointSlice spaces.{u} (spaces.ofKan boolSpace.{u})).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (truncatedObjects 0 (pointSlice spaces.{u} (spaces.ofKan boolSpace.{u})) :
        SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    let a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌ :=
      overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))
    ¬ IsTruncatedObject 0 (spaces.ofKan classifyingSpaceZMod2.{u}) ∧
    ¬ IsIso (homMk (spacesEdgeOfHom boolToBZ2.{u})) ∧
    ¬ IsIso (homMk (spacesEdgeOfHom collapseBZ2.{u})) ∧
    ¬ IsIso (homMk (spacesEdgeOfHom collapseBool.{u})) ∧
    ∃ (L : RelativeHomotopyTriangleSequence σ)
      (τ : SphereTruncation (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u})) (i + 1))
      (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
      (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
      (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge) 0))
      (_ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge)).IsAssociatedRight F)
      (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback (spacesEdgeOfHom boolToBZ2.{u}) F))
      (s' : Edge ((typedSlicePullback (spacesEdgeOfHom boolToBZ2.{u}) F).app (op ⦋0⦌)
          ((sphereSliceProjection (spacesEdgeOfHom collapseBZ2.{u})).app (op ⦋0⦌) τ.object))
          (L.pullObj (i + 1)).obj)
      (t' : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object) (L.relObj i).obj)
      (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id (spaces.ofKan boolSpace.{u}))) ≅
          HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀))
      (sDisc : Edge (discreteVertex B.sourceTruncated)
          (discreteObj (L.isTruncatedObject_pull (i + 1))))
      (tDisc : Edge (discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
          (discreteObj (L.isTruncatedObject_rel i))),
      IsIso (homMk s') ∧ IsIso (homMk t') ∧
      homMk B.boundary ≫ homMk t' = homMk s' ≫ homMk (L.δMap i).edge ∧
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫
          homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk (L.relObj i).point ∧
      Nonempty sDisc.InvStruct ∧ Nonempty tDisc.InvStruct ∧
      homMk B.discEdge ≫ homMk tDisc =
        homMk sDisc ≫ homMk (discreteEdgeOf (L.δMap i).edge
          (L.isTruncatedObject_pull (i + 1)) (L.isTruncatedObject_rel i)) := by
  intro σ
  let : (pointSlice spaces.{u} (spaces.ofKan boolSpace.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (truncatedObjects 0 (pointSlice spaces.{u} (spaces.ofKan boolSpace.{u})) :
      SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L⟩ := IsInfinityTopos.exists_relativeHomotopyTriangleSequence isInfinityTopos_spaces.{u} σ
  obtain ⟨τ, P, υ, F, hF, B, s', t', eId, sDisc, tDisc, hs', ht', hBdry, hPt,
    hsD, htD, hDisc⟩ := isInfinityTopos_spaces.{u}.exists_originalTriangleBoundary_compare_δMap L i
  exact ⟨not_isTruncatedObject_zero_bz2, not_isIso_boolToBZ2, not_isIso_collapseBZ2,
    not_isIso_collapseBool, L, τ, P, υ, F, hF, B, s', t', eId, sDisc, tDisc,
    hs', ht', hBdry, hPt, hsD, htD, hDisc⟩

/-- Degree-0 specialization (`δ₁ : f^* π₁(B(ℤ/2)) ⟶ π₀(f)`) of the original-space geometric
boundary comparison on `Bool ⟶ B(ℤ/2) ⟶ *`. -/
example :
    let σ := spacesCompStruct boolToBZ2.{u} collapseBZ2.{u}
    letI : (pointSlice spaces.{u} (spaces.ofKan boolSpace.{u})).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (truncatedObjects 0 (pointSlice spaces.{u} (spaces.ofKan boolSpace.{u})) :
        SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (L : RelativeHomotopyTriangleSequence σ)
      (τ : SphereTruncation (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u})) 1)
      (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
      (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0)
      (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge) 0))
      (_ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge)).IsAssociatedRight F)
      (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback (spacesEdgeOfHom boolToBZ2.{u}) F))
      (sDisc : Edge (discreteVertex B.sourceTruncated)
          (discreteObj (L.isTruncatedObject_pull 1)))
      (tDisc : Edge (discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
          (discreteObj (L.isTruncatedObject_rel 0))),
      Nonempty sDisc.InvStruct ∧ Nonempty tDisc.InvStruct ∧
      homMk B.discEdge ≫ homMk tDisc =
        homMk sDisc ≫ homMk (discreteEdgeOf (L.δMap 0).edge
          (L.isTruncatedObject_pull 1) (L.isTruncatedObject_rel 0)) := by
  obtain ⟨_, _, _, _, L, τ, P, υ, F, hF, B, _, _, _, sDisc, tDisc,
    _, _, _, _, hsD, htD, hDisc⟩ := exists_nontrivial_deltaBoundaryComparison_spaces.{u} 0
  exact ⟨L, τ, P, υ, F, hF, B, sDisc, tDisc, hsD, htD, hDisc⟩

/-- The original boundary and its two reflected incident maps on
`Bool ⟶ B(ℤ/2) ⟶ *`, using one pair of comparisons in the discrete slice at `Bool`. -/
theorem moving_hemisphere_incidence_spaces :
    let σ := spacesCompStruct boolToBZ2.{u} collapseBZ2.{u}
    letI : (pointSlice spaces.{u} (spaces.ofKan boolSpace.{u})).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (truncatedObjects 0 (pointSlice spaces.{u} (spaces.ofKan boolSpace.{u})) :
        SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ¬ IsTruncatedObject 0 (spaces.ofKan classifyingSpaceZMod2.{u}) ∧
    ¬ IsIso (homMk (spacesEdgeOfHom boolToBZ2.{u})) ∧
    ∃ (L : RelativeHomotopyTriangleSequence σ)
      (τ : SphereTruncation (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u})) 1)
      (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
      (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0)
      (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge) 0))
      (_ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm
          (spacesEdgeOfHom boolToBZ2.{u}).edge)).IsAssociatedRight F)
      (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback (spacesEdgeOfHom boolToBZ2.{u}) F))
      (sD : Edge (discreteVertex B.sourceTruncated) (discreteVertex (L.isTruncatedObject_pull 1)))
      (tD : Edge (discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
        (discreteVertex (L.isTruncatedObject_rel 0)))
      (outgoing : Edge (discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
        (discreteVertex (L.isTruncatedObject_comp 0)))
      (incoming : Edge (discreteVertex (L.isTruncatedObject_comp 1)) (discreteVertex B.sourceTruncated)),
      IsIso (homMk sD) ∧ IsIso (homMk tD) ∧
      homMk incoming ≫ homMk sD = homMk (discreteEdge (L.jMap 1).edge
        (L.isTruncatedObject_comp 1) (L.isTruncatedObject_pull 1)) ∧
      homMk B.discEdge ≫ homMk tD = homMk sD ≫ homMk (discreteEdge (L.δMap 0).edge
        (L.isTruncatedObject_pull 1) (L.isTruncatedObject_rel 0)) ∧
      homMk outgoing = homMk tD ≫ homMk (discreteEdge (L.iMap 0).edge
        (L.isTruncatedObject_rel 0) (L.isTruncatedObject_comp 0)) := by
  let : (pointSlice spaces.{u} (spaces.ofKan boolSpace.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (truncatedObjects 0 (pointSlice spaces.{u} (spaces.ofKan boolSpace.{u})) :
      SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨hn, hf, _, _, L, τ, P, υ, F, hF, B, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    exists_nontrivial_deltaBoundaryComparison_spaces.{u} 0
  obtain ⟨s', t', _, _, outgoing, incoming, hs, ht, hδ, hI, hJ, _, _, _, _⟩ :=
    B.exists_compare_δMap_and_incidentMaps_disc L
  let hS := B.sourceTruncated
  let hT := OriginalTriangleBoundary.targetTruncated _ υ
  exact ⟨hn, hf, L, τ, P, υ, F, hF, B, discreteEdge s' hS _, discreteEdge t' hT _,
    discreteEdge outgoing hT _, discreteEdge incoming _ hS, hs, ht, hJ, hδ, hI⟩

end

end HigherToposTheory.Examples.RelativeHomotopyDeltaComparison
