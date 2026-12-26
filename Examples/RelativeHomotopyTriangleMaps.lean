module

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import HigherToposTheory.Chapter6.RelativeHomotopyTriangleMaps
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter6.SpacesVsSetSheaves
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Example: Direct map identifications for a composable triangle with nontrivial `π₁` (HTT Remark 6.5.1.5)

We instantiate `IsInfinityTopos.exists_relativeHomotopyTriangleSequence` in `spaces.{u}` on a
concrete composable pair of morphisms involving the classifying space `B(ℤ/2)` (which is not
`0`-truncated, `π₁(B(ℤ/2)) ≅ ℤ/2`), where every morphism in the triangle is a genuine
non-equivalence:

* `f : Bool ⟶ B(ℤ/2)` sends both points of `Bool` to the unique vertex of `B(ℤ/2)`,
* `g : B(ℤ/2) ⟶ *` collapses `B(ℤ/2)` to the point,
* `h = g ∘ f : Bool ⟶ *` collapses `Bool` to the point.

We verify:
1. `¬ IsTruncatedObject 0 (spaces.ofKan classifyingSpaceZMod2.{u})`,
2. `¬ IsIso (homMk f)`, `¬ IsIso (homMk g)`, and `¬ IsIso (homMk h)`,
3. a full `RelativeHomotopyTriangleSequence σ` in `pointSlice spaces.{u} (spaces.ofKan Bool)`
   exposing:
   - the defining `0`-truncation squares for `iMap n`, `jMap n`, and `δMap n` in `ho(spaces_{/Bool})`,
   - the explicit hemisphere-pushout restriction factorization of `triangleRawδ σ L.seq n`,
   - the forgetful slice-projection cone identification of `L.iMap n`,
   - the `cotensorComponentsMap` identification of `L.jMap n` (`exists_jMap_eq_cotensorComponentsMap_spaces`),
   - and canonical uniqueness up to commuting pointed isomorphism in `Disc(spaces_{/Bool})`.
-/

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open HigherToposTheory
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open HigherToposTheory.SpacesVsSetSheaves
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.RelativeHomotopyTriangleMaps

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

/-- Composable triangle `σ : Edge.CompStruct (spacesEdgeOfHom f) (spacesEdgeOfHom g) (spacesEdgeOfHom (f ≫ g))`
in `spaces.{u}` for any composable morphisms `f, g` in `KanCat.{u}`. -/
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

/-- `Bool ⟶ B(ℤ/2)` is not an equivalence in `spaces.{u}` (its `π₀`-map is not injective). -/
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

/-- `B(ℤ/2) ⟶ *` is not an equivalence in `spaces.{u}` (`*` is `0`-truncated while `B(ℤ/2)` is not). -/
theorem not_isIso_collapseBZ2 : ¬ IsIso (homMk (spacesEdgeOfHom collapseBZ2.{u})) := by
  intro hIso
  have hPt : IsTruncatedObject 0 (spaces.ofKan onePointSpace.{u}) :=
    isTruncatedObject_zero_of_isFinal isFinal_onePointSpace.{u}
  have hBZ2 : IsTruncatedObject 0 (spaces.ofKan classifyingSpaceZMod2.{u}) :=
    (isTruncatedObject_iff_of_iso (asIso (homMk (spacesEdgeOfHom collapseBZ2.{u}))) 0).2 hPt
  exact not_isTruncatedObject_zero_bz2 hBZ2

/-- `Bool ⟶ *` is not an equivalence in `spaces.{u}` (its `π₀`-map is not injective). -/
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

/-- Concrete moving witness of `RelativeHomotopyTriangleSequence` on the composable pair
`Bool --boolToBZ2--> B(ℤ/2) --collapseBZ2--> *` in `spaces.{u}`:
all three morphisms are non-equivalences, `B(ℤ/2)` is not `0`-truncated, and `L` directly exposes
the `0`-truncation squares for `iMap`, `jMap`, `δMap`, the forgetful-projection identification of
`iMap`, and canonical uniqueness in `Disc(spaces_{/Bool})`. -/
theorem exists_nontrivial_relativeHomotopyTriangleSequence_spaces :
    let σ := spacesCompStruct boolToBZ2.{u} collapseBZ2.{u}
    ∃ (L : RelativeHomotopyTriangleSequence σ),
      ¬ IsTruncatedObject 0 (spaces.ofKan classifyingSpaceZMod2.{u}) ∧
      ¬ IsIso (homMk (spacesEdgeOfHom boolToBZ2.{u})) ∧
      ¬ IsIso (homMk (spacesEdgeOfHom collapseBZ2.{u})) ∧
      ¬ IsIso (homMk (spacesEdgeOfHom collapseBool.{u})) ∧
      (∀ n : ℕ, homMk (triangleRelTruncEdge σ L.seq n) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq n).symm) ≫
          homMk (L.iMap n).edge ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq n)) =
        triangleRawI σ L.seq n ≫ homMk (triangleCompTruncEdge σ L.seq n)) ∧
      (∀ n : ℕ, homMk (triangleCompTruncEdge σ L.seq n) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq n).symm) ≫
          homMk (L.jMap n).edge ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq n)) =
        triangleRawJ σ L.seq n ≫ homMk (trianglePullTruncEdge σ L.seq n)) ∧
      (∀ n : ℕ, homMk (trianglePullTruncEdge σ L.seq (n + 1)) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq (n + 1)).symm) ≫
          homMk (L.δMap n).edge ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq n)) =
        triangleRawδ σ L.seq n ≫ homMk (triangleRelTruncEdge σ L.seq n)) ∧
      (∀ L' : RelativeHomotopyTriangleSequence σ,
        letI : (simplicialOvercategory (SSet.const (spaces.ofKan boolSpace.{u}) :
            (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
          quasicategory_simplicialOvercategory _
        letI : (truncatedObjects 0 (simplicialOvercategory (SSet.const (spaces.ofKan boolSpace.{u}) :
            (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) : SSet.{u + 1}).Quasicategory :=
          fullSubcategory_quasicategory _
        Nonempty (HomotopyCategory.mk (discreteObj (L.isTruncatedObject_rel 0)) ≅
          HomotopyCategory.mk (discreteObj (L'.isTruncatedObject_rel 0)))) := by
  intro σ
  obtain ⟨L⟩ := IsInfinityTopos.exists_relativeHomotopyTriangleSequence isInfinityTopos_spaces.{u} σ
  refine ⟨L, not_isTruncatedObject_zero_bz2, not_isIso_boolToBZ2, not_isIso_collapseBZ2,
    not_isIso_collapseBool, L.iMap_truncation_square, L.jMap_truncation_square,
    L.δMap_truncation_square, fun L' ↦ ?_⟩
  obtain ⟨eRel, -, -, -⟩ := L.exists_iso_disc L'
  exact ⟨eRel 0⟩

/-- Concrete witness of `RelativeHomotopyTriangleSequence.exists_jMap_eq_cotensorComponentsMap` on
the nontrivial composable triangle `Bool --boolToBZ2--> B(ℤ/2) --collapseBZ2--> *` in `spaces.{u}`:
all hypotheses (the slice pullback `P_e` along `triangleEdgeInSlice σ` and a sphere homotopy group
`(t_g, b_g)` at `v_g` in `spaces_{/*}`) are met concretely, and `L.seq.jMap n` agrees with
`cotensorComponentsMap (triangleEdgeInSlice σ)` in `ho(ArrowsOver (triangleEdgeInSlice σ))`. -/
theorem exists_jMap_eq_cotensorComponentsMap_spaces (n : ℕ) :
    let σ := spacesCompStruct boolToBZ2.{u} collapseBZ2.{u}
    let Xz := simplicialOvercategory (SSet.const (spaces.ofKan onePointSpace.{u}) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
    letI : Xz.Quasicategory := quasicategory_simplicialOvercategory _
    let hXz := isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces.{u}
      (spaces.ofKan onePointSpace.{u})
    let e := triangleEdgeInSlice σ
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex (spacesEdgeOfHom collapseBool.{u})) :
        (Δ[0] : SSet.{u + 1}) ⟶ Xz)).Quasicategory := quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u})) :
        (Δ[0] : SSet.{u + 1}) ⟶ Xz)).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ (L : RelativeHomotopyTriangleSequence σ)
      (P_e : SlicePullback
        (SSet.const (overcategoryVertex (spacesEdgeOfHom collapseBool.{u})) :
          (Δ[0] : SSet.{u + 1}) ⟶ Xz)
        (SSet.const (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u})) :
          (Δ[0] : SSet.{u + 1}) ⟶ Xz)
        (SSet.yonedaEquiv.symm e.edge))
      (t_g : (simplicialOvercategory (SSet.const (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u})) :
        (Δ[0] : SSet.{u + 1}) ⟶ Xz)) _⦋0⦌)
      (b_g : Edge (overcategoryVertex (Edge.id (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u})))) t_g)
      (hb_g : IsSphereHomotopyGroup n (boundaryLastVertex n) b_g)
      (c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ Xz)
      (hc₀ : simplicialJoinInr _ _ ≫ c₀ =
        SSet.const (overcategoryVertex (spacesEdgeOfHom collapseBool.{u})))
      (hc₁ : simplicialJoinInr _ _ ≫ c₁ =
        SSet.const (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u})))
      (_ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁)
      (σ₀ : Edge (cotensorEvaluation c₀ hc₀ (boundaryLastVertex n)) (L.seq.domObj n).obj)
      (hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge))
      (σ₁ : Edge (cotensorEvaluation c₁ hc₁ (boundaryLastVertex n)) t_g)
      (_ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₁.edge))
      (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id (overcategoryVertex (spacesEdgeOfHom collapseBool.{u})))) ≅
        HomotopyCategory.mk (P_e.functor.app (op ⦋0⦌)
          (overcategoryVertex (Edge.id (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u}))))))
      (ePull : HomotopyCategory.mk (L.seq.pullObj n).obj ≅
        HomotopyCategory.mk (P_e.functor.app (op ⦋0⦌) t_g)),
      (L.jMap n).edge.edge = ((L.seq.jMap n).edge.map (triangleSliceEquiv (spacesEdgeOfHom collapseBool.{u}))).edge ∧
      homMk (L.seq.pullObj n).point ≫ ePull.hom =
        eId.hom ≫ (mapHomotopyCategory P_e.functor).map (homMk b_g) ∧
      homotopyCategoryMap (ArrowsOver.ofSource e) (homMk (L.seq.jMap n).edge ≫ ePull.hom) ≫
          homMk (P_e.overEdge t_g) =
        cotensorComponentsMap e hXz.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁
          (boundaryLastVertex n) hσ₀ σ₁ hb_g.isTruncatedObject := by
  intro σ Xz hXz e
  let : Xz.Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex (spacesEdgeOfHom collapseBool.{u})) :
      (Δ[0] : SSet.{u + 1}) ⟶ Xz)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u})) :
      (Δ[0] : SSet.{u + 1}) ⟶ Xz)).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨L⟩ := IsInfinityTopos.exists_relativeHomotopyTriangleSequence isInfinityTopos_spaces.{u} σ
  obtain ⟨P_e⟩ := nonempty_slicePullback hXz.connectivityAmbient.isCartesianFibration e
  obtain ⟨Sg⟩ := RelativeHomotopySeq.nonempty_of_isInfinityTopos hXz
    (Edge.id (overcategoryVertex (spacesEdgeOfHom collapseBZ2.{u})))
  have hb_g : IsSphereHomotopyGroup n (boundaryLastVertex n) (Sg.domObj n).point :=
    Sg.isSphereHomotopyGroup_dom n
  obtain ⟨c₀, c₁, hc₀, hc₁, hlim₀, hlim₁, σ₀, hσ₀, σ₁, hσ₁, eId, ePull, hEq, hPt, hJ⟩ :=
    L.exists_jMap_eq_cotensorComponentsMap isInfinityTopos_spaces.{u} n P_e
      (Sg.domObj n).point hb_g
  exact ⟨L, P_e, (Sg.domObj n).obj, (Sg.domObj n).point, hb_g,
    c₀, c₁, hc₀, hc₁, hlim₀, hlim₁, σ₀, hσ₀, σ₁, hσ₁, eId, ePull, hEq, hPt, hJ⟩

end

end HigherToposTheory.Examples.RelativeHomotopyTriangleMaps
