module

public import HigherToposTheory.Chapter7.CellLikeArbitraryBaseConverse
public import HigherToposTheory.Chapter7.CoherentSpaceProperGlobalSections
public import HigherToposTheory.Chapter7.ConnectedPointedObjects
public import HigherToposTheory.Chapter7.HypercompleteCompactObjects
public import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback
public import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
public import HigherToposTheory.Chapter7.OpenSubsetSlices
public import HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Witness for the arbitrary-base cell-like converse (HTT Remark 7.3.6.7)

We exhibit a genuinely moving proper geometric morphism
`p : Shv(S × P) ⟶ Shv(P)` over a **non-hypercomplete** sheaf ∞-topos `Shv(P)` **without enough
points**, where:

* `P = ULift.{1} (ULift.{0} PseudoSphere)` is the infinite pseudosphere of
  `Chapter7/NonHypercompleteNoetherianSpace.lean`, so `Shv(P)` is neither hypercomplete nor has
  enough points (none of the earlier enough-points / hypercomplete converses apply to `p`).
* `S = ULift.{1} Sierpinski` is the two-point Sierpiński space, which has trivial sheaf shape, is
  finite coherent and locally compact, and is non-trivial (`Shv(S × P) ⟶ Shv(P)` is NOT a
  categorical equivalence).
* `p = sheafGeometricMorphism ContinuousMap.snd : Shv(S × P) ⟶ Shv(P)` is proper, and every slice
  `Shv(S × P)_{/p^* U} ⟶ Shv(P)_{/U}` is a shape equivalence.
* Applying the unconditional
  `CellLikeArbitraryBaseConverse.isToposCellLike_iff_forall_isShapeEquivalence_slice_of_sheavesOfSpace`
  concludes `IsToposCellLike IsProperGeometricMorphism p` with NO external filtered-colimit input
  (filtered-colimit preservation of `p_*` is derived internally from properness via
  `ProperFilteredColimits.isKappaContinuousOfSize_of_isProperGeometricMorphism`).
* We also directly instantiate `CellLikeArbitraryBaseConverse.isIso_unit_of_isTruncatedObject_neg_one`
  (unconditional, with no filtered-colimit hypothesis) on a nontrivial open subterminal of `Shv(P)`.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet TopologicalSpace Topology
open HigherToposTheory
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeShapeEquivalence
open HigherToposTheory.CellLikeToposFibres
open HigherToposTheory.CellLikeSliceShapeEquivalence
open HigherToposTheory.CellLikeArbitraryBaseConverse
open HigherToposTheory.SliceClassification
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.CellLikeArbitraryBaseConverse

/-! ### The two-point Sierpiński space `S` and the non-hypercomplete base `P` -/

/-- The two-point Sierpiński space: `closedPt` (`isOpenPt = false`) is a closed point and `openPt`
(`isOpenPt = true`) is an open dense point. -/
@[ext] structure Sierpinski : Type where
  /-- Whether the point is the open dense point. -/
  isOpenPt : Bool
  deriving DecidableEq

noncomputable section

namespace Sierpinski

/-- The closed point of `Sierpinski`. -/
def closedPt : Sierpinski := ⟨false⟩

/-- The open dense point of `Sierpinski`. -/
def openPt : Sierpinski := ⟨true⟩

instance : Finite Sierpinski :=
  Finite.of_equiv Bool
    { toFun := Sierpinski.mk
      invFun := Sierpinski.isOpenPt
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Partial order with `closedPt < openPt`; the upper sets are `∅`, `{openPt}`, and `univ`. -/
instance : PartialOrder Sierpinski where
  le a b := a.isOpenPt ≤ b.isOpenPt
  le_refl a := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm a b hab hba := Sierpinski.ext (le_antisymm hab hba)

instance : TopologicalSpace Sierpinski := Topology.upperSet Sierpinski

instance : Topology.IsUpperSet Sierpinski := ⟨rfl⟩

theorem isOpen_iff_isUpperSet {U : Set Sierpinski} : IsOpen U ↔ IsUpperSet U := Iff.rfl

theorem isOpen_singleton_openPt : IsOpen ({Sierpinski.openPt} : Set Sierpinski) := by
  rw [isOpen_iff_isUpperSet]
  intro a b hab ha
  rcases ha with rfl
  exact Sierpinski.ext (Bool.eq_true_of_true_le hab)

theorem specializes_openPt (y : Sierpinski) : Sierpinski.openPt ⤳ y := by
  rw [specializes_iff_forall_open]
  intro U hU hy
  exact (isOpen_iff_isUpperSet.1 hU) (Bool.le_true y.isOpenPt) hy

end Sierpinski

/-- Lifted two-point Sierpiński space in `Type 1`. -/
abbrev SierpinskiSpace : Type 1 := ULift.{1} Sierpinski

/-- Lifted infinite pseudosphere in `Type 1` (`Shv(BaseSpace)` is not hypercomplete and does not
have enough points). -/
abbrev BaseSpace : Type 1 := ULift.{1} (ULift.{0} PseudoSphere)

instance : Finite SierpinskiSpace := Finite.of_equiv Sierpinski Equiv.ulift.symm

instance : NoetherianSpace SierpinskiSpace :=
  ((noetherianSpace_tfae _).out 1 3).2 fun s ↦ (Set.toFinite s).isCompact

theorem isLocallyCompactHTT_sierpinskiSpace : IsLocallyCompactHTT SierpinskiSpace := by
  intro U hU x hx
  exact ⟨U, (Set.toFinite U).isCompact, Set.Subset.rfl, U, hU, hx, Set.Subset.rfl⟩

/-- `Shv(BaseSpace)` is not hypercomplete. -/
theorem hypercompletion_sheavesOfSpace_baseSpace_ne_top :
    hypercompletion (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}) ≠ ⊤ :=
  hypercompletion_sheavesOfSpace_pseudoSphere_ne_top.{0}

/-- `Shv(BaseSpace)` does not have enough points. -/
theorem not_hasEnoughPoints_sheavesOfSpace_baseSpace :
    ¬ HasEnoughPoints (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}) :=
  not_hasEnoughPoints_sheavesOfSpace_pseudoSphere.{0}

/-! ### `SierpinskiSpace` has trivial sheaf shape -/

theorem hasTrivialSheafShape_sierpinskiSpace : HasTrivialSheafShape SierpinskiSpace := by
  let pt : Type 1 := ULift.{1} PUnit.{1}
  let j : C(pt, SierpinskiSpace) := ContinuousMap.const pt (ULift.up Sierpinski.openPt)
  let q : C(SierpinskiSpace, pt) := ContinuousMap.const SierpinskiSpace (ULift.up PUnit.unit)
  have hqj : ∀ x : pt, q (j x) = x := fun x ↦ Subsingleton.elim _ _
  have hjq : ∀ y : SierpinskiSpace, j (q y) ⤳ y := fun y ↦ by
    rw [specializes_iff_forall_open]
    intro U hU hy
    exact (Sierpinski.specializes_openPt y.down).mem_open (hU.preimage continuous_uliftUp) hy
  let : ((ihom (nerve (Opens pt)ᵒᵖ)).obj spaces.{0}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (Opens SierpinskiSpace)ᵒᵖ)).obj spaces.{0}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hPre := isQuasicategoryLeftAdjoint_pre_nerveMap_op_of_ge
    (D := spaces.{0}) (preimageOpens q) (preimageOpens j)
    (fun U y hy ↦ (hjq y).mem_open U.isOpen hy)
    (fun W ↦ Opens.ext (Set.ext fun x ↦ by
      change q (j x) ∈ W ↔ x ∈ W
      rw [hqj]))
  have hs {Z W : Type 1} [TopologicalSpace Z] [TopologicalSpace W] (f : C(Z, W)) :
      AreHomotopic ((sheavesOfSpace Z spaces.{0}).ι ≫
        (pre (nerveMap (preimageOpens f).monotone.functor.op)).app spaces.{0})
        (sheafDirectImage f spaces.{0} ≫ (sheavesOfSpace W spaces.{0}).ι) :=
    sheafDirectImage_ι f spaces.{0} ▸ AreHomotopic.refl _
  have hAdj : IsQuasicategoryLeftAdjoint (sheafDirectImage j spaces.{0})
      (sheafDirectImage q spaces.{0}) :=
    isQuasicategoryLeftAdjoint_of_fullyFaithful
      (isFullyFaithful_fullSubcategory_ι _) (isFullyFaithful_fullSubcategory_ι _)
      hPre (hs j) (hs q)
  have hComp : sheafDirectImage j spaces.{0} ≫ sheafDirectImage q spaces.{0} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hEq : q.comp j = ContinuousMap.id pt := ContinuousMap.ext hqj
    rw [hEq, sheafDirectImage_id]
  have hff_j : SimplicialMap.IsFullyFaithful (sheafDirectImage j spaces.{0}) :=
    hAdj.isFullyFaithful_iff_areHomotopic_id.2 (hComp ▸ AreHomotopic.refl _)
  have hff_q : SimplicialMap.IsFullyFaithful (sheafPullback q) :=
    isFullyFaithful_of_common_rightAdjoint hAdj (sheafPullback_isLeftAdjoint q) hff_j
  exact (hasTrivialSheafShape_iff_isFullyFaithful_sheafPullback q).2 hff_q

/-! ### The moving proper geometric morphism `p : Shv(S × P) ⟶ Shv(P)` -/

/-- The projection `SierpinskiSpace × BaseSpace ⟶ BaseSpace`. -/
def projMap : C(SierpinskiSpace × BaseSpace, BaseSpace) := ContinuousMap.snd

/-- The geometric morphism `p : Shv(S × P) ⟶ Shv(P)` induced by projection onto the
non-hypercomplete base `P`. -/
def projGeometricMorphism :
    GeometricMorphism.{0, 1}
      (sheavesOfSpace (SierpinskiSpace × BaseSpace) spaces.{0} : SSet.{1})
      (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}) :=
  sheafGeometricMorphism projMap

/-- `p : Shv(S × P) ⟶ Shv(P)` is proper, as the base change in `RTop` of the proper global
sections morphism `Γ_S : Shv(S) ⟶ 𝒮`. -/
theorem isProperGeometricMorphism_proj :
    IsProperGeometricMorphism projGeometricMorphism := by
  obtain ⟨σ, _, hLeft, hRight, _, hpb⟩ :=
    LocallyCompactProductToposPullback.exists_isPullbackSquare_locallyCompactProduct_spaces
      (X := SierpinskiSpace) (Y := BaseSpace) isLocallyCompactHTT_sierpinskiSpace
  have hΓS : IsProperGeometricMorphism (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) :=
    CoherentSpaceProperGlobalSections.isProperGeometricMorphism_of_sheavesOfSpace_to_spaces
      SierpinskiSpace (sheafGlobalSectionsGeometricMorphism SierpinskiSpace)
  exact isProperGeometricMorphism_of_isPullbackSquare σ hpb hLeft hRight hΓS

/-- Every slice morphism `Shv(S × P)_{/p^* U} ⟶ Shv(P)_{/U}` is a shape equivalence. -/
theorem forall_isShapeEquivalence_slice_proj :
    ∀ (U : (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}) _⦋0⦌)
      (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism projGeometricMorphism U) q_U := by
  obtain ⟨σ, hTop, hLeft, hRight, hBot, hpb⟩ :=
    LocallyCompactProductToposPullback.exists_isPullbackSquare_locallyCompactProduct_spaces
      (X := SierpinskiSpace) (Y := BaseSpace) isLocallyCompactHTT_sierpinskiSpace
  have hΓS : IsProperGeometricMorphism (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) :=
    CoherentSpaceProperGlobalSections.isProperGeometricMorphism_of_sheavesOfSpace_to_spaces
      SierpinskiSpace (sheafGlobalSectionsGeometricMorphism SierpinskiSpace)
  have hff : SimplicialMap.IsFullyFaithful
      (sheafGlobalSectionsGeometricMorphism SierpinskiSpace).inverseImage :=
    (hasTrivialSheafShape_iff_isFullyFaithful SierpinskiSpace).1
      hasTrivialSheafShape_sierpinskiSpace
  have hSlices : ∀ (U : spaces.{0} _⦋0⦌)
      (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}),
      ToposShape.IsShapeEquivalence
        (sliceGeometricMorphism (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) U) q_U :=
    fun U q_U ↦ isShapeEquivalence_sliceGeometricMorphism_of_isFullyFaithful
      (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) hff U q_U
  exact forall_isShapeEquivalence_slice_of_isToposFiberProduct hΓS hSlices
    ⟨σ, hpb, hTop, hBot, hLeft, hRight⟩

/-- **Main witness (unconditional HTT Remark 7.3.6.7 converse on a non-hypercomplete base without
enough points).** Applying the unconditional
`isToposCellLike_iff_forall_isShapeEquivalence_slice_of_sheavesOfSpace` deduces that
`p : Shv(S × P) ⟶ Shv(P)` is cell-like with no external filtered-colimit input. -/
theorem isToposCellLike_proj :
    IsToposCellLike IsProperGeometricMorphism projGeometricMorphism :=
  (isToposCellLike_iff_forall_isShapeEquivalence_slice_of_sheavesOfSpace
    isProperGeometricMorphism_proj
    (generatesUnderSmallColimits_univ _)).2 fun U _ q_U ↦
      forall_isShapeEquivalence_slice_proj U q_U

/-- **Genuinely moving witness:** `p : Shv(S × P) ⟶ Shv(P)` is NOT a categorical equivalence.
The open subterminal `W = {openPt} × P` is non-initial in `Shv(S × P)`, whereas `p_*(W)` has empty
support and is therefore isomorphic to `p_*(∅)` in `Shv(P)`. -/
theorem not_categoricalEquivalences_proj_pushforward :
    ¬ SSet.categoricalEquivalences projGeometricMorphism.pushforward := by
  intro heq
  let : (sheavesOfSpace (SierpinskiSpace × BaseSpace) spaces.{0} : SSet.{1}).Quasicategory :=
    projGeometricMorphism.sourceTopos.quasicategory
  let : (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}).Quasicategory :=
    projGeometricMorphism.targetTopos.quasicategory
  let W : Opens (SierpinskiSpace × BaseSpace) :=
    ⟨{z | z.1.down = Sierpinski.openPt},
      Sierpinski.isOpen_singleton_openPt.preimage (continuous_uliftDown.comp continuous_fst)⟩
  have hW_ne : W ≠ ⊥ := by
    intro h
    have hmem : (ULift.up Sierpinski.openPt, ULift.up (ULift.up (⟨0, true⟩ : PseudoSphere))) ∈ W :=
      rfl
    rw [h] at hmem
    exact hmem
  let F := projGeometricMorphism.pushforward.app (op ⦋0⦌) (openSubterminal W)
  let G := projGeometricMorphism.pushforward.app (op ⦋0⦌)
    (openSubterminal (⊥ : Opens (SierpinskiSpace × BaseSpace)))
  have hF_trunc : IsTruncatedObject (-1) F :=
    SpaceSheafSubterminalOpens.isTruncatedObject_directImage projMap
      (isTruncatedObject_openSubterminal W)
  have hG_trunc : IsTruncatedObject (-1) G :=
    SpaceSheafSubterminalOpens.isTruncatedObject_directImage projMap
      (isTruncatedObject_openSubterminal ⊥)
  have hF_supp : SpaceSheafSubterminalOpens.sectionSupport F = ⊥ := by
    refine Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_)
    have hV := (SpaceSheafSubterminalOpens.nonempty_sheafSections_iff_le_support hF_trunc
      (SpaceSheafSubterminalOpens.sectionSupport F)).2 le_rfl
    change Nonempty ((sheafSections ((sheafDirectImage projMap spaces.{0}).app (op ⦋0⦌)
      (openSubterminal W)) (SpaceSheafSubterminalOpens.sectionSupport F)) _⦋0⦌) at hV
    rw [sheafSections, sheafValue_sheafDirectImage] at hV
    have hle : preimageOpens projMap (SpaceSheafSubterminalOpens.sectionSupport F) ≤ W :=
      nonempty_sheafSections_openSubterminal_iff.1 hV
    have hbad : (ULift.up Sierpinski.closedPt, y) ∈ W := hle hy
    exact Bool.false_ne_true (congrArg Sierpinski.isOpenPt hbad)
  have hG_supp : SpaceSheafSubterminalOpens.sectionSupport G = ⊥ := by
    refine Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_)
    have hV := (SpaceSheafSubterminalOpens.nonempty_sheafSections_iff_le_support hG_trunc
      (SpaceSheafSubterminalOpens.sectionSupport G)).2 le_rfl
    change Nonempty ((sheafSections ((sheafDirectImage projMap spaces.{0}).app (op ⦋0⦌)
      (openSubterminal ⊥)) (SpaceSheafSubterminalOpens.sectionSupport G)) _⦋0⦌) at hV
    rw [sheafSections, sheafValue_sheafDirectImage] at hV
    have hle : preimageOpens projMap (SpaceSheafSubterminalOpens.sectionSupport G) ≤ ⊥ :=
      nonempty_sheafSections_openSubterminal_iff.1 hV
    exact hle (show (ULift.up Sierpinski.closedPt, y) ∈
      preimageOpens projMap (SpaceSheafSubterminalOpens.sectionSupport G) from hy)
  obtain ⟨isoF⟩ := SpaceSheafSubterminalOpens.nonempty_iso_openSubterminal hF_trunc
  obtain ⟨isoG⟩ := SpaceSheafSubterminalOpens.nonempty_iso_openSubterminal hG_trunc
  rw [hF_supp] at isoF
  rw [hG_supp] at isoG
  have isoFG : (mapHomotopyCategory projGeometricMorphism.pushforward).obj
      (HomotopyCategory.mk (openSubterminal W)) ≅
      (mapHomotopyCategory projGeometricMorphism.pushforward).obj
      (HomotopyCategory.mk (openSubterminal (⊥ : Opens (SierpinskiSpace × BaseSpace)))) :=
    isoF.symm ≪≫ isoG
  have hEquiv : (mapHomotopyCategory projGeometricMorphism.pushforward).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      heq).isEquivalence_mapHomotopyCategory
  let E := (mapHomotopyCategory projGeometricMorphism.pushforward).asEquivalence
  have isoWbot : HomotopyCategory.mk (openSubterminal W) ≅
      HomotopyCategory.mk (openSubterminal (⊥ : Opens (SierpinskiSpace × BaseSpace))) :=
    E.unitIso.app _ ≪≫ E.inverse.mapIso isoFG ≪≫ (E.unitIso.app _).symm
  obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom isoWbot.hom
  have hWle : W ≤ ⊥ :=
    nonempty_sheafSections_openSubterminal_iff.1
      (nonempty_sheafSections_of_edge e W (nonempty_sheafSections_openSubterminal_iff.2 le_rfl))
  exact hW_ne (le_bot_iff.1 hWle)

/-! ### Unconditional unit-invertibility witness on a nontrivial open subterminal -/

/-- A proper nonempty open subset of `BaseSpace`: the smallest neighbourhood of `⟨0, true⟩`. -/
def baseOpenU0 : Opens BaseSpace :=
  ⟨{x | x.down.down ≤ (⟨0, true⟩ : PseudoSphere)},
    (PseudoSphere.isOpen_iff_isLowerSet.2 (IsLowerSet.Iic _)).preimage
      (continuous_uliftDown.comp continuous_uliftDown)⟩

/-- Direct unconditional instantiation of `isIso_unit_of_isTruncatedObject_neg_one` (requiring no
filtered-colimit hypothesis) on the proper nonempty open subterminal `openSubterminal baseOpenU0` of
`Shv(BaseSpace)`. -/
theorem isIso_unit_nontrivial_openSubterminal_baseSpace
    (adj_p : mapHomotopyCategory projGeometricMorphism.inverseImage ⊣
      mapHomotopyCategory projGeometricMorphism.pushforward) :
    baseOpenU0 ≠ ⊥ ∧ baseOpenU0 ≠ ⊤ ∧
      IsIso (adj_p.unit.app (HomotopyCategory.mk (openSubterminal baseOpenU0))) := by
  refine ⟨?_, ?_, isIso_unit_of_isTruncatedObject_neg_one isProperGeometricMorphism_proj
    forall_isShapeEquivalence_slice_proj adj_p (isTruncatedObject_openSubterminal baseOpenU0)⟩
  · intro h
    have hmem : (ULift.up (ULift.up (⟨0, true⟩ : PseudoSphere))) ∈ baseOpenU0 :=
      show (⟨0, true⟩ : PseudoSphere) ≤ ⟨0, true⟩ from le_rfl
    rw [h] at hmem
    exact hmem
  · intro h
    have hmem : (ULift.up (ULift.up (⟨0, false⟩ : PseudoSphere))) ∈ baseOpenU0 := by
      rw [h]
      trivial
    rcases hmem with h1 | h2
    · cases h1
    · exact Nat.not_lt_zero 0 h2

/-! ### Moving nonterminal slice-chart fixtures for `isIso_unit_of_etale_locally_constant` -/

/-- The discrete two-vertex indexing simplicial set `discreteKan (ULift.{1} Bool)`. -/
abbrev pairIndex : SSet.{1} := (discreteKan (ULift.{1} Bool)).obj

instance small_pairIndex : FunctorToTypes.Small.{0} pairIndex := fun _ ↦
  small_of_injective (f := ULift.down) fun _ _ h ↦ ULift.ext h

/-- The discrete two-object diagram `pairIndex ⟶ Y` sending `false ↦ V₁` and `true ↦ V₂`. -/
def discretePairDiagram {Y : SSet.{1}} (V₁ V₂ : Y _⦋0⦌) : pairIndex ⟶ Y where
  app d := TypeCat.ofHom fun b : ULift.{1} Bool ↦
    Y.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (if b.down then V₂ else V₁)
  naturality d₁ d₂ f := by
    ext b
    have hcomp : Y.map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op ≫ Y.map f =
        Y.map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op := by
      rw [← Y.map_comp]
      congr 1
    exact (ConcreteCategory.congr_hom hcomp (if b.down then V₂ else V₁)).symm

private theorem discretePairDiagram_app_zero {Y : SSet.{1}} (V₁ V₂ : Y _⦋0⦌) (b : ULift.{1} Bool) :
    (discretePairDiagram V₁ V₂).app (op ⦋0⦌) b = if b.down then V₂ else V₁ := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (if b.down then V₂ else V₁) = _
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext
    ext i
    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  rw [hid, op_id, Y.map_id]
  rfl

private theorem not_isFinal_spaces_discreteKan {A : Type 0} {a b : A} (hab : a ≠ b) :
    ¬ LeanFormalizations.Quasicategories.IsFinal spaces.{0} (spaces.ofKan (discreteKan A)) := by
  intro hfin
  have hsub := subsingleton_π₀_of_isFinal_spaces hfin
  rw [spaces.vertexEquiv_ofKan] at hsub
  let label : π₀ (discreteKan A).obj → A :=
    π₀.lift id fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq
  exact hab (congrArg label (hsub.elim (π₀.mk a) (π₀.mk b)))

private theorem not_isFinal_constantSheaf_discreteKan
    {X : Type 1} [TopologicalSpace X] [Small.{0} X] (x₀ : X)
    {A : Type 0} {a b : A} (hab : a ≠ b) :
    ¬ LeanFormalizations.Quasicategories.IsFinal (sheavesOfSpace X spaces.{0} : SSet.{1})
      ((sheafGlobalSectionsGeometricMorphism X).inverseImage.app (op ⦋0⦌)
        (spaces.ofKan (discreteKan A))) := by
  intro hfin
  let pt : Type 1 := ULift.{1} PUnit.{1}
  let qX := sheafGlobalSectionsGeometricMorphism X
  let qPt := sheafGlobalSectionsGeometricMorphism pt
  let g : GeometricMorphism.{0, 1}
      (sheavesOfSpace pt spaces.{0} : SSet.{1})
      (sheavesOfSpace X spaces.{0} : SSet.{1}) :=
    sheafGeometricMorphism (ContinuousMap.const pt x₀)
  let : (sheavesOfSpace X spaces.{0} : SSet.{1}).Quasicategory := qX.sourceTopos.quasicategory
  let : (sheavesOfSpace pt spaces.{0} : SSet.{1}).Quasicategory := qPt.sourceTopos.quasicategory
  have hfin_pt : LeanFormalizations.Quasicategories.IsFinal
      (sheavesOfSpace pt spaces.{0} : SSet.{1})
      (g.inverseImage.app (op ⦋0⦌) (qX.inverseImage.app (op ⦋0⦌)
        (spaces.ofKan (discreteKan A)))) :=
    g.leftExact.isFinal_image hfin
  have hcomp : AreHomotopic (g.comp qX).inverseImage qPt.inverseImage :=
    (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage (g.comp qX) qPt).1
      (areHomotopic_pushforward_spaces (g.comp qX) qPt)
  obtain ⟨iso1⟩ := hcomp.nonempty_iso_app (spaces.ofKan (discreteKan A))
  have hfin_pt' : LeanFormalizations.Quasicategories.IsFinal
      (sheavesOfSpace pt spaces.{0} : SSet.{1})
      (qPt.inverseImage.app (op ⦋0⦌) (spaces.ofKan (discreteKan A))) :=
    (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso iso1).1
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hfin_pt))
  have hfin_sp : LeanFormalizations.Quasicategories.IsFinal spaces.{0}
      (qPt.pushforward.app (op ⦋0⦌) (qPt.inverseImage.app (op ⦋0⦌)
        (spaces.ofKan (discreteKan A)))) :=
    qPt.adjunction.isFinal_map hfin_pt'
  have hEq : AreHomotopic (qPt.inverseImage ≫ qPt.pushforward) (𝟙 spaces.{0}) := by
    have htriv : HasTrivialSheafShape pt := by
      rw [hasTrivialSheafShape_iff_isFullyFaithful]
      have hΓeq : SimplicialMap.IsCategoricalEquivalence (sheafGlobalSections pt spaces.{0}) :=
        isCategoricalEquivalence_sheafGlobalSections
      exact (isFullyFaithful_iff_of_rightAdjoint_comp hΓeq
        (isQuasicategoryLeftAdjoint_of_iso (Iso.refl (sheavesOfSpace pt spaces.{0} : SSet.{1})))
        (by rw [Iso.refl_inv, Category.id_comp]; exact constantSheafFunctor_isLeftAdjoint pt)).1
        ((SimplicialMap.isGeometricEquivalence_iff (𝟙 _)).1
          (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 _))).1
    exact (hasTrivialSheafShape_iff_areHomotopic pt).1 htriv
  obtain ⟨iso2⟩ := hEq.nonempty_iso_app (spaces.ofKan (discreteKan A))
  have hfin_A : LeanFormalizations.Quasicategories.IsFinal spaces.{0}
      (spaces.ofKan (discreteKan A)) :=
    (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso iso2).1
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hfin_sp))
  exact not_isFinal_spaces_discreteKan hab hfin_A

set_option backward.isDefEq.respectTransparency false in
/-- **Fixture 1 (moving Sierpiński projection over nonhypercomplete `Shv(BaseSpace)` with two
nonterminal charts `V₁ = Δ Bool` and `V₂ = Δ (Fin 3)`).** Reuses `projGeometricMorphism` and
exercises `isIso_unit_of_etale_locally_constant` on `F = Δ Bool` covered by the coproduct of two
nonterminal charts `Δ Bool` and `Δ (Fin 3)`, split through the `true` section into `Δ Bool`. -/
theorem isIso_unit_etale_locally_constant_nonterminal_charts_baseSpace
    (adj_p : mapHomotopyCategory projGeometricMorphism.inverseImage ⊣
      mapHomotopyCategory projGeometricMorphism.pushforward) :
    let qP := sheafGlobalSectionsGeometricMorphism BaseSpace
    let V₁ := qP.inverseImage.app (op ⦋0⦌) (spaces.ofKan (discreteKan Bool))
    let V₂ := qP.inverseImage.app (op ⦋0⦌) (spaces.ofKan (discreteKan (Fin 3)))
    ¬ LeanFormalizations.Quasicategories.IsFinal (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}) V₁ ∧
    ¬ LeanFormalizations.Quasicategories.IsFinal (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1}) V₂ ∧
    IsIso (adj_p.unit.app (HomotopyCategory.mk V₁)) := by
  let ShvP : SSet.{1} := (sheavesOfSpace BaseSpace spaces.{0} : SSet.{1})
  let : ShvP.Quasicategory := projGeometricMorphism.targetTopos.quasicategory
  let qP := sheafGlobalSectionsGeometricMorphism BaseSpace
  let K_bool : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Bool)
  let K_fin3 : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan (Fin 3))
  let V₁ : ShvP _⦋0⦌ := qP.inverseImage.app (op ⦋0⦌) K_bool
  let V₂ : ShvP _⦋0⦌ := qP.inverseImage.app (op ⦋0⦌) K_fin3
  refine ⟨not_isFinal_constantSheaf_discreteKan (ULift.up (ULift.up ⟨0, true⟩)) Bool.false_ne_true,
    not_isFinal_constantSheaf_discreteKan (ULift.up (ULift.up ⟨0, true⟩))
      (by decide : (0 : Fin 3) ≠ 1), ?_⟩
  let D : pairIndex ⟶ ShvP := discretePairDiagram V₁ V₂
  obtain ⟨c, hDc, hc⟩ := projGeometricMorphism.targetTopos.admitsSmallColimits D
  let W : ShvP _⦋0⦌ := c.app (op ⦋0⦌) (simplicialRightConeVertex pairIndex)
  -- Final object `t = Δ(*)` in `ShvP`.
  have hPt_fin : LeanFormalizations.Quasicategories.IsFinal spaces.{0}
      (spaces.ofKan onePointSpace.{0}) := isFinal_onePointSpace
  let t : ShvP _⦋0⦌ := qP.inverseImage.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{0})
  have ht : LeanFormalizations.Quasicategories.IsFinal ShvP t :=
    qP.leftExact.isFinal_image hPt_fin
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (ht'.from (HomotopyCategory.mk W))
  -- Split `e : W ⟶ t` via `true : * ⟶ Bool` composed with the `false`-chart leg `V₁ ⟶ W`.
  let s_bool : Edge (spaces.ofKan onePointSpace.{0}) K_bool :=
    spacesEdge (discreteKanPoint true)
  let s_V1 : Edge t V₁ := s_bool.map qP.inverseImage
  let leg_V1_map : (Δ[1] : SSet.{1}) ⟶ ShvP :=
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const (ULift.up false : pairIndex _⦋0⦌) ×ₘ
        𝟙 (Δ[0] : SSet.{1})) ≫ c
  have hleg_src : ShvP.δ 1 (SSet.yonedaEquiv leg_V1_map) = V₁ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
      rw [Iso.comp_inv_eq]
      exact (congrArg SSet.stdSimplex.map (by decide :
        SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)).trans
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
    rw [show stdSimplex.δ (1 : Fin 2) ≫ leg_V1_map =
      SSet.const (ULift.up false : pairIndex _⦋0⦌) ≫ D by
        dsimp only [leg_V1_map]
        rw [← Category.assoc, ← Category.assoc, h0, simplicialJoinInl_naturality, Category.assoc,
          ← hDc]
        rfl]
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
    exact discretePairDiagram_app_zero V₁ V₂ (ULift.up false)
  have hleg_tgt : ShvP.δ 0 (SSet.yonedaEquiv leg_V1_map) = W := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] := by
      rw [Iso.comp_inv_eq]
      exact (congrArg SSet.stdSimplex.map (by decide :
        SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).trans
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm
    rw [show stdSimplex.δ (0 : Fin 2) ≫ leg_V1_map = simplicialRightConePoint.app pairIndex ≫ c by
        dsimp only [leg_V1_map]
        rw [← Category.assoc, ← Category.assoc, h1, simplicialJoinInr_naturality, Category.id_comp]
        rfl]
    rw [SSet.yonedaEquiv_comp]
    rfl
  let leg_V1 : Edge V₁ W := Edge.mk (SSet.yonedaEquiv leg_V1_map) hleg_src hleg_tgt
  obtain ⟨s_W, hs_W⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (SSet.HomotopyCategory.homMk s_V1 ≫ SSet.HomotopyCategory.homMk leg_V1)
  have he : IsEffectiveEpimorphism e :=
    projGeometricMorphism.targetTopos.connectivityAmbient.isEffectiveEpimorphism_of_split
      (s := s_W) (p := e) (ht'.hom_ext _ _)
  refine isIso_unit_of_etale_locally_constant isProperGeometricMorphism_proj
    forall_isShapeEquivalence_slice_proj adj_p (HomotopyCategory.mk V₁) c hc ht e he fun k ↦ ?_
  let U := (simplicialRightConeDiagram.app pairIndex ≫ c).app (op ⦋0⦌) k
  obtain ⟨π, hπ, -⟩ :=
    IsInfinityTopos.exists_geometricMorphism_slice projGeometricMorphism.targetTopos U
  let : (sliceOver U).Quasicategory := π.sourceTopos.quasicategory
  let qU := π.comp qP
  exact ⟨π, hπ, qU, HomotopyCategory.mk K_bool, ⟨Iso.refl _⟩⟩

/-! ### Fixture 2: Varying-value non-constant sheaf on `Shv(ULift Bool)` -/

/-- The discrete two-point topological space `ULift.{1} Bool`. -/
abbrev BoolSpace : Type 1 := ULift.{1} Bool

/-- The singleton open `{false}` in `BoolSpace`. -/
def openFalse : Opens BoolSpace := ⟨{x | x.down = false}, isOpen_discrete _⟩

/-- The singleton open `{true}` in `BoolSpace`. -/
def openTrue : Opens BoolSpace := ⟨{x | x.down = true}, isOpen_discrete _⟩

/-- The moving projection `SierpinskiSpace × BoolSpace ⟶ BoolSpace`. -/
def projBoolMap : C(SierpinskiSpace × BoolSpace, BoolSpace) := ContinuousMap.snd

/-- The geometric morphism `p_bool : Shv(S × Bool) ⟶ Shv(Bool)`. -/
def projBoolGeometricMorphism :
    GeometricMorphism.{0, 1}
      (sheavesOfSpace (SierpinskiSpace × BoolSpace) spaces.{0} : SSet.{1})
      (sheavesOfSpace BoolSpace spaces.{0} : SSet.{1}) :=
  sheafGeometricMorphism projBoolMap

theorem isProperGeometricMorphism_projBool :
    IsProperGeometricMorphism projBoolGeometricMorphism := by
  obtain ⟨σ, _, hLeft, hRight, _, hpb⟩ :=
    LocallyCompactProductToposPullback.exists_isPullbackSquare_locallyCompactProduct_spaces
      (X := SierpinskiSpace) (Y := BoolSpace) isLocallyCompactHTT_sierpinskiSpace
  have hΓS : IsProperGeometricMorphism (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) :=
    CoherentSpaceProperGlobalSections.isProperGeometricMorphism_of_sheavesOfSpace_to_spaces
      SierpinskiSpace (sheafGlobalSectionsGeometricMorphism SierpinskiSpace)
  exact isProperGeometricMorphism_of_isPullbackSquare σ hpb hLeft hRight hΓS

theorem forall_isShapeEquivalence_slice_projBool :
    ∀ (U : (sheavesOfSpace BoolSpace spaces.{0} : SSet.{1}) _⦋0⦌)
      (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism projBoolGeometricMorphism U) q_U := by
  obtain ⟨σ, hTop, hLeft, hRight, hBot, hpb⟩ :=
    LocallyCompactProductToposPullback.exists_isPullbackSquare_locallyCompactProduct_spaces
      (X := SierpinskiSpace) (Y := BoolSpace) isLocallyCompactHTT_sierpinskiSpace
  have hΓS : IsProperGeometricMorphism (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) :=
    CoherentSpaceProperGlobalSections.isProperGeometricMorphism_of_sheavesOfSpace_to_spaces
      SierpinskiSpace (sheafGlobalSectionsGeometricMorphism SierpinskiSpace)
  have hff : SimplicialMap.IsFullyFaithful
      (sheafGlobalSectionsGeometricMorphism SierpinskiSpace).inverseImage :=
    (hasTrivialSheafShape_iff_isFullyFaithful SierpinskiSpace).1
      hasTrivialSheafShape_sierpinskiSpace
  have hSlices : ∀ (U : spaces.{0} _⦋0⦌)
      (q_U : GeometricMorphism.{0, 1} (sliceOver U) spaces.{0}),
      ToposShape.IsShapeEquivalence
        (sliceGeometricMorphism (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) U) q_U :=
    fun U q_U ↦ isShapeEquivalence_sliceGeometricMorphism_of_isFullyFaithful
      (sheafGlobalSectionsGeometricMorphism SierpinskiSpace) hff U q_U
  exact forall_isShapeEquivalence_slice_of_isToposFiberProduct hΓS hSlices
    ⟨σ, hpb, hTop, hBot, hLeft, hRight⟩

/-- Helper: for a singleton open `U` of `BoolSpace`, build the equivalence geometric morphism
`q_U : sliceOver (openSubterminal U) ⟶ spaces.{0}` whose pushforward is
`sliceProj ≫ sheafOpenRestriction U ≫ sheafGlobalSections U`. -/
private theorem singletonOpenSliceToSpaces (U : Opens BoolSpace) [Subsingleton U] [Nonempty U] :
    ∃ q_U : GeometricMorphism.{0, 1}
        (sliceOver (openSubterminal U :
          (sheavesOfSpace BoolSpace spaces.{0} : SSet.{1}) _⦋0⦌)) spaces.{0},
      q_U.pushforward =
        simplicialOvercategoryProjection (SSet.const (openSubterminal U) :
          (Δ[0] : SSet.{1}) ⟶ (sheavesOfSpace BoolSpace spaces.{0} : SSet.{1})) ≫
        sheafOpenRestriction (j := ⟨((↑) : U → BoolSpace), continuous_subtype_val⟩)
          U.isOpenEmbedding' spaces.{0} ≫
        sheafGlobalSections U spaces.{0} ∧
      AreHomotopic (q_U.pushforward ≫ q_U.inverseImage) (𝟙 _) := by
  let ShvB : SSet.{1} := (sheavesOfSpace BoolSpace spaces.{0} : SSet.{1})
  let hShvB : IsInfinityTopos.{0, 1} ShvB := isInfinityTopos_sheavesOfSpace BoolSpace
  let : ShvB.Quasicategory := hShvB.quasicategory
  let : (sliceOver (openSubterminal U : ShvB _⦋0⦌)).Quasicategory :=
    (isInfinityTopos_simplicialOvercategory hShvB (openSubterminal U)).quasicategory
  let : (sheavesOfSpace U spaces.{0} : SSet.{1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace U).quasicategory
  let e1 := simplicialOvercategoryProjection (SSet.const (openSubterminal U) :
      (Δ[0] : SSet.{1}) ⟶ ShvB) ≫
    sheafOpenRestriction (j := ⟨((↑) : U → BoolSpace), continuous_subtype_val⟩)
      U.isOpenEmbedding' spaces.{0}
  have he1 : SSet.categoricalEquivalences e1 :=
    categoricalEquivalences_slice_openSubterminal U
  have he2 : SSet.categoricalEquivalences (sheafGlobalSections U spaces.{0}) :=
    (isCategoricalEquivalence_sheafGlobalSections (X := U)).categoricalEquivalences
  let E := e1 ≫ sheafGlobalSections U spaces.{0}
  have hE : SSet.categoricalEquivalences E :=
    SSet.categoricalEquivalences.comp_mem _ _ he1 he2
  obtain ⟨invE, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse E).1 hE
  have h1' : AreHomotopic (E ≫ invE) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1
  have h2' : AreHomotopic (invE ≫ E) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2
  have hinvE_eq : SimplicialMap.IsCategoricalEquivalence invE :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      ((categoricalEquivalences_iff_exists_inverse invE).2 ⟨E, h2, h1⟩)
  refine ⟨⟨isInfinityTopos_simplicialOvercategory hShvB (openSubterminal U),
    isInfinityTopos_spaces.{0}, E, invE,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id h2' h1',
    isLeftExact_of_isCategoricalEquivalence hinvE_eq⟩, Category.assoc _ _ _, h1'⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Fixture 2 (varying-value follow-up on `Shv(ULift Bool)`).** On the discrete two-point space
`BoolSpace`, the non-constant sheaf `F := (j_true)_*(Δ Bool)` (which has sections `*` over `{false}`
and `Bool` over `{true}`, matching `1 ⊔ openSubterminal {true}`) is trivialized over the two
nonterminal singleton open charts `openSubterminal {false}` and `openSubterminal {true}` to
**distinct** constant spaces (`A_false` final, `A_true` non-final), and
`isIso_unit_of_etale_locally_constant` detects invertibility of the unit of the moving Sierpiński
projection `projBoolGeometricMorphism` at `F`. -/
theorem isIso_unit_etale_locally_constant_varying_boolSpace
    (adj_p : mapHomotopyCategory projBoolGeometricMorphism.inverseImage ⊣
      mapHomotopyCategory projBoolGeometricMorphism.pushforward) :
    let ShvB : SSet.{1} := (sheavesOfSpace BoolSpace spaces.{0} : SSet.{1})
    ∃ (F : ShvB _⦋0⦌) (A_false A_true : spaces.{0} _⦋0⦌),
      ¬ LeanFormalizations.Quasicategories.IsFinal ShvB (openSubterminal openFalse) ∧
      ¬ LeanFormalizations.Quasicategories.IsFinal ShvB (openSubterminal openTrue) ∧
      LeanFormalizations.Quasicategories.IsFinal spaces.{0} A_false ∧
      ¬ LeanFormalizations.Quasicategories.IsFinal spaces.{0} A_true ∧
      IsIso (adj_p.unit.app (HomotopyCategory.mk F)) := by
  let ShvB : SSet.{1} := (sheavesOfSpace BoolSpace spaces.{0} : SSet.{1})
  let hShvB : IsInfinityTopos.{0, 1} ShvB := projBoolGeometricMorphism.targetTopos
  let : ShvB.Quasicategory := hShvB.quasicategory
  -- Nonterminal singleton opens `{false}` and `{true}`:
  have hFalse_nonfinal : ¬ LeanFormalizations.Quasicategories.IsFinal ShvB
      (openSubterminal openFalse) := by
    intro hf
    obtain ⟨v⟩ := nonempty_sheafSections_of_isFinal hf openTrue
    have hle : openTrue ≤ openFalse := nonempty_sheafSections_openSubterminal_iff.1 ⟨v⟩
    have hbad : (ULift.up true : BoolSpace) ∈ openFalse := hle rfl
    exact Bool.false_ne_true hbad.symm
  have hTrue_nonfinal : ¬ LeanFormalizations.Quasicategories.IsFinal ShvB
      (openSubterminal openTrue) := by
    intro hf
    obtain ⟨v⟩ := nonempty_sheafSections_of_isFinal hf openFalse
    have hle : openFalse ≤ openTrue := nonempty_sheafSections_openSubterminal_iff.1 ⟨v⟩
    have hbad : (ULift.up false : BoolSpace) ∈ openTrue := hle rfl
    exact Bool.false_ne_true hbad
  -- Construct `F := (j_true)_*(Δ_{pt} Bool)` in `Shv(BoolSpace)`.
  let pt : Type 1 := ULift.{1} PUnit.{1}
  let j_true : C(pt, BoolSpace) := ContinuousMap.const pt (ULift.up true)
  let K_bool : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Bool)
  let F : ShvB _⦋0⦌ := (sheafDirectImage j_true spaces.{0}).app (op ⦋0⦌)
    ((constantSheafFunctor pt).app (op ⦋0⦌) K_bool)
  -- Build the cover `W := openSubterminal openFalse ⊔ openSubterminal openTrue` and `e : W ⟶ ⊤`.
  let DW : pairIndex ⟶ ShvB :=
    discretePairDiagram (openSubterminal openFalse) (openSubterminal openTrue)
  obtain ⟨cW, hDW, hcW⟩ := hShvB.admitsSmallColimits DW
  let W : ShvB _⦋0⦌ := cW.app (op ⦋0⦌) (simplicialRightConeVertex pairIndex)
  let t : ShvB _⦋0⦌ := openSubterminal (⊤ : Opens BoolSpace)
  have ht : LeanFormalizations.Quasicategories.IsFinal ShvB t := isFinal_openSubterminal_top
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (ht'.from (HomotopyCategory.mk W))
  -- Helper: cone leg from `b : pairIndex _⦋0⦌` to `W`.
  have mkLeg (b : ULift.{1} Bool) :
      Edge (if b.down then openSubterminal openTrue else openSubterminal openFalse) W := by
    let legMap : (Δ[1] : SSet.{1}) ⟶ ShvB :=
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const b ×ₘ 𝟙 (Δ[0] : SSet.{1})) ≫ cW
    have hsrc : ShvB.δ 1 (SSet.yonedaEquiv legMap) =
        (if b.down then openSubterminal openTrue else openSubterminal openFalse) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
        rw [Iso.comp_inv_eq]
        exact (congrArg SSet.stdSimplex.map (by decide :
          SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)).trans
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
      rw [show stdSimplex.δ (1 : Fin 2) ≫ legMap = SSet.const b ≫ DW by
          dsimp only [legMap]
          rw [← Category.assoc, ← Category.assoc, h0, simplicialJoinInl_naturality, Category.assoc,
            ← hDW]
          rfl]
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      exact discretePairDiagram_app_zero (openSubterminal openFalse) (openSubterminal openTrue) b
    have htgt : ShvB.δ 0 (SSet.yonedaEquiv legMap) = W := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] := by
        rw [Iso.comp_inv_eq]
        exact (congrArg SSet.stdSimplex.map (by decide :
          SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).trans
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm
      rw [show stdSimplex.δ (0 : Fin 2) ≫ legMap = simplicialRightConePoint.app pairIndex ≫ cW by
          dsimp only [legMap]
          rw [← Category.assoc, ← Category.assoc, h1, simplicialJoinInr_naturality,
            Category.id_comp]
          rfl]
      rw [SSet.yonedaEquiv_comp]
      rfl
    exact Edge.mk (SSet.yonedaEquiv legMap) hsrc htgt
  have he : IsEffectiveEpimorphism e := by
    refine isEffectiveEpimorphism_of_forall_exists_nonempty_sheafSections ht e fun x ↦ ?_
    cases hx : x.down with
    | false =>
      exact ⟨openFalse, hx,
        nonempty_sheafSections_of_edge (mkLeg (ULift.up false)) openFalse
          (nonempty_sheafSections_openSubterminal_iff.2 le_rfl)⟩
    | true =>
      exact ⟨openTrue, hx,
        nonempty_sheafSections_of_edge (mkLeg (ULift.up true)) openTrue
          (nonempty_sheafSections_openSubterminal_iff.2 le_rfl)⟩
  -- Build the two singleton slice charts and compute `A_false` (final) and `A_true` (non-final).
  have : Subsingleton openFalse := ⟨fun a b ↦ Subtype.ext (ULift.ext (a.2.trans b.2.symm))⟩
  have : Nonempty openFalse := ⟨⟨ULift.up false, rfl⟩⟩
  have : Subsingleton openTrue := ⟨fun a b ↦ Subtype.ext (ULift.ext (a.2.trans b.2.symm))⟩
  have : Nonempty openTrue := ⟨⟨ULift.up true, rfl⟩⟩
  obtain ⟨π_false, hπ_false, -⟩ :=
    IsInfinityTopos.exists_geometricMorphism_slice hShvB (openSubterminal openFalse)
  obtain ⟨π_true, hπ_true, -⟩ :=
    IsInfinityTopos.exists_geometricMorphism_slice hShvB (openSubterminal openTrue)
  obtain ⟨q_false, hq_false_eq, hq_false_inv⟩ := singletonOpenSliceToSpaces openFalse
  obtain ⟨q_true, hq_true_eq, hq_true_inv⟩ := singletonOpenSliceToSpaces openTrue
  let A_false : spaces.{0} _⦋0⦌ :=
    q_false.pushforward.app (op ⦋0⦌) (π_false.inverseImage.app (op ⦋0⦌) F)
  let A_true : spaces.{0} _⦋0⦌ :=
    q_true.pushforward.app (op ⦋0⦌) (π_true.inverseImage.app (op ⦋0⦌) F)
  -- Helper: `q_U.pushforward (π_U.inverseImage F) ≅ sheafValue F U`.
  have hValIso (U : Opens BoolSpace) [Subsingleton U] [Nonempty U]
      (πU : GeometricMorphism.{0, 1} (sliceOver (openSubterminal U : ShvB _⦋0⦌)) ShvB)
      (hπU : IsQuasicategoryLeftAdjoint (sliceProj (openSubterminal U : ShvB _⦋0⦌)) πU.inverseImage)
      (qU : GeometricMorphism.{0, 1} (sliceOver (openSubterminal U : ShvB _⦋0⦌)) spaces.{0})
      (hqU : qU.pushforward =
        simplicialOvercategoryProjection (SSet.const (openSubterminal U) : (Δ[0] : SSet.{1}) ⟶ ShvB) ≫
        sheafOpenRestriction (j := ⟨((↑) : U → BoolSpace), continuous_subtype_val⟩)
          U.isOpenEmbedding' spaces.{0} ≫
        sheafGlobalSections U spaces.{0}) :
      Nonempty (HomotopyCategory.mk (qU.pushforward.app (op ⦋0⦌) (πU.inverseImage.app (op ⦋0⦌) F)) ≅
        HomotopyCategory.mk (sheafValue F U)) := by
    have hH : AreHomotopic (πU.inverseImage ≫ qU.pushforward)
        (sheafOpenRestriction (j := ⟨((↑) : U → BoolSpace), continuous_subtype_val⟩)
          U.isOpenEmbedding' spaces.{0} ≫ sheafGlobalSections U spaces.{0}) := by
      rw [hqU, ← Category.assoc, ← Category.assoc]
      exact (areHomotopic_slicePullback_openSubterminal U hπU).comp_right
        (sheafGlobalSections U spaces.{0})
    obtain ⟨iso⟩ := hH.nonempty_iso_app F
    have hval : (sheafOpenRestriction (j := ⟨((↑) : U → BoolSpace), continuous_subtype_val⟩)
        U.isOpenEmbedding' spaces.{0} ≫ sheafGlobalSections U spaces.{0}).app (op ⦋0⦌) F =
        sheafValue F U := by
      change (sheafOpenRestriction (j := ⟨((↑) : U → BoolSpace), continuous_subtype_val⟩)
        U.isOpenEmbedding' spaces.{0} ≫ sheafEvaluation spaces.{0} (⊤ : Opens U)).app (op ⦋0⦌) F =
        sheafValue F U
      have himg : imageOpens (j := ⟨((↑) : U → BoolSpace), continuous_subtype_val⟩)
          U.isOpenEmbedding' ⊤ = U :=
        Opens.ext (by ext x; simp [imageOpens])
      rw [sheafOpenRestriction_sheafEvaluation, himg, sheafEvaluation_app_vertex]
      rfl
    exact ⟨iso ≪≫ eqToIso (congrArg HomotopyCategory.mk hval)⟩
  -- `A_false` is final (`F(openFalse) = (Δ_{pt} Bool)(⊥)` is final).
  have hA_false_final : LeanFormalizations.Quasicategories.IsFinal spaces.{0} A_false := by
    obtain ⟨iso⟩ := hValIso openFalse π_false hπ_false q_false hq_false_eq
    have hpre : preimageOpens j_true openFalse = ⊥ :=
      Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun _ h ↦ Bool.false_ne_true h.symm)
    have hbot : LeanFormalizations.Quasicategories.IsFinal spaces.{0} (sheafValue F openFalse) := by
      rw [sheafValue_sheafDirectImage, hpre]
      exact (isSheaf_sheafDiagram _).isFinal_bot
    exact (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso iso.symm).1
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hbot))
  -- `A_true` is non-final (`F(openTrue) = (Δ_{pt} Bool)(⊤) ≅ discreteKan Bool`).
  have hA_true_nonfinal : ¬ LeanFormalizations.Quasicategories.IsFinal spaces.{0} A_true := by
    intro hfin
    obtain ⟨iso⟩ := hValIso openTrue π_true hπ_true q_true hq_true_eq
    have hpre : preimageOpens j_true openTrue = ⊤ :=
      Opens.ext (Set.eq_univ_iff_forall.2 fun _ ↦ rfl)
    have hfin1 : LeanFormalizations.Quasicategories.IsFinal spaces.{0}
        ((constantSheafFunctor pt ≫ sheafGlobalSections pt spaces.{0}).app (op ⦋0⦌) K_bool) := by
      have hval : sheafValue F openTrue =
          (constantSheafFunctor pt ≫ sheafGlobalSections pt spaces.{0}).app (op ⦋0⦌) K_bool := by
        rw [sheafValue_sheafDirectImage, hpre]
        exact (sheafGlobalSections_app_vertex _).symm
      rw [← hval]
      exact (SimplicialMap.isHFinal_iff_isFinal _).1
        ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso iso).1
          ((SimplicialMap.isHFinal_iff_isFinal _).2 hfin))
    have htriv : HasTrivialSheafShape pt := by
      rw [hasTrivialSheafShape_iff_isFullyFaithful]
      have hΓeq : SimplicialMap.IsCategoricalEquivalence (sheafGlobalSections pt spaces.{0}) :=
        isCategoricalEquivalence_sheafGlobalSections
      exact (isFullyFaithful_iff_of_rightAdjoint_comp hΓeq
        (isQuasicategoryLeftAdjoint_of_iso (Iso.refl (sheavesOfSpace pt spaces.{0} : SSet.{1})))
        (by rw [Iso.refl_inv, Category.id_comp]; exact constantSheafFunctor_isLeftAdjoint pt)).1
        ((SimplicialMap.isGeometricEquivalence_iff (𝟙 _)).1
          (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 _))).1
    obtain ⟨iso2⟩ := ((hasTrivialSheafShape_iff_areHomotopic pt).1 htriv).nonempty_iso_app K_bool
    have hfin_bool : LeanFormalizations.Quasicategories.IsFinal spaces.{0} K_bool :=
      (SimplicialMap.isHFinal_iff_isFinal _).1
        ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso iso2).1
          ((SimplicialMap.isHFinal_iff_isFinal _).2 hfin1))
    exact not_isFinal_spaces_discreteKan Bool.false_ne_true hfin_bool
  -- Apply `isIso_unit_of_etale_locally_constant`!
  refine ⟨F, A_false, A_true, hFalse_nonfinal, hTrue_nonfinal, hA_false_final, hA_true_nonfinal, ?_⟩
  refine isIso_unit_of_etale_locally_constant isProperGeometricMorphism_projBool
    forall_isShapeEquivalence_slice_projBool adj_p (HomotopyCategory.mk F) cW hcW ht e he fun k ↦ ?_
  have hk_eq : (simplicialRightConeDiagram.app pairIndex ≫ cW).app (op ⦋0⦌) k =
      if k.down then openSubterminal openTrue else openSubterminal openFalse := by
    rw [hDW]
    exact discretePairDiagram_app_zero (openSubterminal openFalse) (openSubterminal openTrue) k
  cases hk : k.down with
  | false =>
    have hU : (simplicialRightConeDiagram.app pairIndex ≫ cW).app (op ⦋0⦌) k =
        openSubterminal openFalse := by rw [hk_eq, hk]; rfl
    rw [hU]
    let : (sliceOver (openSubterminal openFalse : ShvB _⦋0⦌)).Quasicategory :=
      π_false.sourceTopos.quasicategory
    obtain ⟨iso_counit⟩ := hq_false_inv.nonempty_iso_app (π_false.inverseImage.app (op ⦋0⦌) F)
    exact ⟨π_false, hπ_false, q_false, HomotopyCategory.mk A_false, ⟨iso_counit.symm⟩⟩
  | true =>
    have hU : (simplicialRightConeDiagram.app pairIndex ≫ cW).app (op ⦋0⦌) k =
        openSubterminal openTrue := by rw [hk_eq, hk]; rfl
    rw [hU]
    let : (sliceOver (openSubterminal openTrue : ShvB _⦋0⦌)).Quasicategory :=
      π_true.sourceTopos.quasicategory
    obtain ⟨iso_counit⟩ := hq_true_inv.nonempty_iso_app (π_true.inverseImage.app (op ⦋0⦌) F)
    exact ⟨π_true, hπ_true, q_true, HomotopyCategory.mk A_true, ⟨iso_counit.symm⟩⟩

end

end HigherToposTheory.Examples.CellLikeArbitraryBaseConverse
