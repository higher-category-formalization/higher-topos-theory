module

import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.ConnectiveObjects
import HigherToposTheory.Chapter7.ClassicalProperBaseChangeBridge
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter7.DirectImageStalks
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.StalkwiseEquivalences
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Examples for Classical Proper Base Change Bridge (HTT Remark 7.3.1.19)

1. **Positive witness (proper map of finite compact Hausdorff spaces pulled back to a point)**:
   For `p : Bool ⊕ Unit → Bool` collapsing `Bool` to `false` and sending `Unit` to `true`,
   we verify `IsProperMap p`, pullback stability (`T2Space`, `LocallyCompactSpace`,
   `IsProperMap`), apply `pointFiber_eilenbergMacLane_stalk_formula` and
   `pointFiber_cohomology_stalk_equiv` to a nontrivial degree-`0` Eilenberg–MacLane sheaf
   (a skyscraper sheaf of `Bool` with two distinct global sections), and apply
   `pointFiber_eilenbergMacLane_stalk_formula` to final degree-`n` Eilenberg–MacLane objects
   for every `n : ℕ`.
2. **Negative witness (dropping properness breaks base change)**:
   For the non-proper open inclusion `p : (0, 1) ↪ [0, 1]` pulled back along the closed point
   inclusion `{0} ↪ [0, 1]` (fiber `∅`), we prove `¬ IsProperMap p` and
   `¬ IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square spaces.{0} ...))`.
-/

open CategoryTheory Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory
open HigherToposTheory.ClassicalProperBaseChangeBridge
open HigherToposTheory.CompactOrOpen (sheavesToKSheaves)
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality (kSheafEvaluation)
open scoped Simplicial

namespace ClassicalProperBaseChangeBridgeExamples

noncomputable section

/-! ### Positive witness: proper map of compact Hausdorff spaces and stalk formula -/

section PositiveWitness

private abbrev PosX := Bool ⊕ PUnit.{1}
private abbrev PosY := Bool

private instance : TopologicalSpace PosX := ⊥
private instance : DiscreteTopology PosX := ⟨rfl⟩
private instance : TopologicalSpace PosY := ⊥
private instance : DiscreteTopology PosY := ⟨rfl⟩

private def posP : C(PosX, PosY) :=
  ⟨Sum.elim (fun _ ↦ false) (fun _ ↦ true), continuous_of_discreteTopology⟩

private theorem posP_isProperMap : IsProperMap posP :=
  posP.continuous.isProperMap

/-- Pullback stability for `posP` along the point `false : Bool`. -/
example :
    T2Space (PullbackSpace posP (pointInclusion (false : PosY))) ∧
      LocallyCompactSpace (PullbackSpace posP (pointInclusion (false : PosY))) ∧
      IsProperMap (pullbackFst posP (pointInclusion (false : PosY))) :=
  ⟨inferInstance,
    locallyCompactSpace_pullbackSpace posP (pointInclusion (false : PosY)),
    isProperMap_pullbackFst posP_isProperMap (pointInclusion (false : PosY))⟩

/-- A split epimorphism to a final object in an ∞-topos makes the source `0`-connective. -/
private theorem isNConnectiveObject_zero_of_section {X : SSet.{1}}
    (hX : IsInfinityTopos.{0, 1} X) {t K : X _⦋0⦌} (ht : IsFinal X t) (s : Edge t K) :
    IsNConnectiveObject (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) K := by
  have := hX.connectivityAmbient.quasicategory
  obtain ⟨e, he0, he1⟩ := ht.exists_hom K
  let f : Edge K t := Edge.mk e he0 he1
  obtain ⟨hTerm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  have hcomp : homMk s ≫ homMk f = homMk (Edge.id t) := hTerm.hom_ext _ _
  have hid : IsEffectiveEpimorphism (Edge.id t) :=
    (isNConnective_zero_iff (Edge.id t)).1
      (isNConnective_of_isIso (Edge.id t) (by rw [HomotopyCategory.homMk_id]; infer_instance) 0)
  have hf : IsEffectiveEpimorphism f :=
    hX.connectivityAmbient.isEffectiveEpimorphism_of_comp hcomp hid
  exact (isNConnectiveObject_iff ht f).2 ((isNConnective_zero_iff f).2 hf)

/-- The skyscraper sheaf of `Bool` at `.inr ()` on `ULift PosX` is a nontrivial degree-`0`
Eilenberg–MacLane object, and satisfies the unconditional stalk formula at `true : PosY` with
two distinct cohomology classes. -/
example :
    ∃ (K : (sheavesOfSpace (ULift.{1} PosX) spaces.{0} : SSet.{1}) _⦋0⦌)
      (s : Edge (openSubterminal (⊤ : Opens (ULift.{1} PosX))) K),
      IsEilenbergMacLaneObject 0 (arrowVertexOfEdge s) ∧
      (∃ a b : (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} PosX))) ⟶
          HomotopyCategory.mk K), a ≠ b) ∧
      CompactSpace (posP ⁻¹' {(true : PosY)} : Set PosX) ∧
      IsEilenbergMacLaneObject 0
        (arrowVertexOfEdge (s.map (sheafPullback
          (uliftContinuousMap.{0, 1} (fiberInclusion posP true))))) ∧
      Nonempty (
        (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} PUnit.{1}))) ⟶
          HomotopyCategory.mk
            ((sheafPullback (uliftContinuousMap.{0, 1} (pointInclusion (true : PosY)))).app
              (op ⦋0⦌)
              ((sheafDirectImage (uliftContinuousMap.{0, 1} posP) spaces.{0}).app
                (op ⦋0⦌) K))) ≃
        (HomotopyCategory.mk
            (openSubterminal (⊤ : Opens (ULift.{1} (posP ⁻¹' {(true : PosY)} : Set PosX)))) ⟶
          HomotopyCategory.mk
            ((sheafPullback (uliftContinuousMap.{0, 1} (fiberInclusion posP true))).app
              (op ⦋0⦌) K))) := by
  let x₀ : ULift.{1} PosX := ULift.up (Sum.inr PUnit.unit)
  let K := skyscraperSheaf x₀ Bool
  obtain ⟨sF, hsF⟩ := exists_edge_skyscraperSheaf
    (openSubterminal (⊤ : Opens (ULift.{1} PosX))) x₀ Bool
    (fun _ _ _ ↦ false) (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨sT, hsT⟩ := exists_edge_skyscraperSheaf
    (openSubterminal (⊤ : Opens (ULift.{1} PosX))) x₀ Bool
    (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ rfl)
  have hne : homMk sF ≠ homMk sT := by
    intro h
    have htop := (homMk_eq_iff_skyscraperSheaf.1 h) ⊤ trivial
    obtain ⟨v⟩ :=
      nonempty_sheafSections_openSubterminal_iff.2 (le_rfl : (⊤ : Opens (ULift.{1} PosX)) ≤ ⊤)
    have h1 := hsF ⊤ trivial (π₀.mk v)
    have h2 := hsT ⊤ trivial (π₀.mk v)
    rw [htop] at h1
    exact Bool.false_ne_true (h1.symm.trans h2)
  have hEM : IsEilenbergMacLaneObject 0 (arrowVertexOfEdge sF) :=
    (isEilenbergMacLaneObject_arrowVertexOfEdge_iff sF).2
      ⟨isFinal_openSubterminal_top,
        isTruncatedObject_skyscraperSheaf x₀ Bool,
        isNConnectiveObject_zero_of_section (isInfinityTopos_sheavesOfSpace _)
          isFinal_openSubterminal_top sF⟩
  obtain ⟨adjI⟩ :=
    (sheafPullback_isLeftAdjoint
      (uliftContinuousMap.{0, 1} (pointInclusion (true : PosY)))).nonempty_adjunction
  obtain ⟨adjJ⟩ :=
    (sheafPullback_isLeftAdjoint
      (uliftContinuousMap.{0, 1} (fiberInclusion posP true))).nonempty_adjunction
  obtain ⟨adjP'⟩ :=
    (sheafPullback_isLeftAdjoint
      (uliftContinuousMap.{0, 1} (fiberToPoint posP true))).nonempty_adjunction
  have hStalk := pointFiber_eilenbergMacLane_stalk_formula posP_isProperMap true adjI adjJ hEM
  exact ⟨K, sF, hEM, ⟨homMk sF, homMk sT, hne⟩, hStalk.1, hStalk.2.1,
    ⟨pointFiber_cohomology_stalk_equiv posP_isProperMap true adjI adjJ adjP'
      isFinal_openSubterminal_top isFinal_openSubterminal_top K⟩⟩

/-- For every degree `n : ℕ`, both the final object on `ULift PosX` and its pullback along
`fiberInclusion posP false` are degree-`n` Eilenberg–MacLane objects. -/
example (n : ℕ) :
    let t := openSubterminal (⊤ : Opens (ULift.{1} PosX))
    let e := Edge.id t
    IsEilenbergMacLaneObject n (arrowVertexOfEdge e) ∧
      IsEilenbergMacLaneObject n
        (arrowVertexOfEdge (e.map (sheafPullback
          (uliftContinuousMap.{0, 1} (fiberInclusion posP false))))) := by
  let t := openSubterminal (⊤ : Opens (ULift.{1} PosX))
  let e := Edge.id t
  have hEM : IsEilenbergMacLaneObject n (arrowVertexOfEdge e) :=
    (isEilenbergMacLaneObject_arrowVertexOfEdge_iff e).2
      ⟨isFinal_openSubterminal_top,
        ((isTruncatedObject_neg_two_iff_isFinal t).2 isFinal_openSubterminal_top).mono (by omega),
        isNConnectiveObject_of_isFinal isFinal_openSubterminal_top _⟩
  obtain ⟨adjI⟩ :=
    (sheafPullback_isLeftAdjoint
      (uliftContinuousMap.{0, 1} (pointInclusion (false : PosY)))).nonempty_adjunction
  obtain ⟨adjJ⟩ :=
    (sheafPullback_isLeftAdjoint
      (uliftContinuousMap.{0, 1} (fiberInclusion posP false))).nonempty_adjunction
  exact ⟨hEM, (pointFiber_eilenbergMacLane_stalk_formula posP_isProperMap false adjI adjJ hEM).2.1⟩

end PositiveWitness

/-! ### Negative witness: dropping properness breaks base change -/

section NegativeWitness

private abbrev NegX := ULift.{1} (Set.Ioo (0 : ℝ) 1)
private abbrev NegY := ULift.{1} (Set.Icc (0 : ℝ) 1)
private abbrev NegZ := ULift.{1} PUnit.{1}
private abbrev NegW := ULift.{1} PEmpty.{1}

private def negP : C(NegX, NegY) :=
  ⟨fun x ↦ ULift.up ⟨x.down.1, le_of_lt x.down.2.1, le_of_lt x.down.2.2⟩,
    continuous_uliftUp.comp ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)⟩

private def negI : C(NegZ, NegY) :=
  ⟨fun _ ↦ ULift.up ⟨0, le_rfl, zero_le_one⟩, continuous_const⟩

private def negP' : C(NegW, NegZ) :=
  ⟨fun w ↦ PEmpty.elim w.down, continuous_of_discreteTopology⟩

private def negI' : C(NegW, NegX) :=
  ⟨fun w ↦ PEmpty.elim w.down, continuous_of_discreteTopology⟩

private theorem negSquare_comm (w : NegW) : negP (negI' w) = negI (negP' w) :=
  PEmpty.elim w.down

/-- Every open neighborhood of `0` in `NegY = ULift [0, 1]` meets `NegX = ULift (0, 1)`. -/
private theorem exists_mem_negP_preimage {U : Set NegY} (hU : IsOpen U)
    (h0 : (ULift.up ⟨0, le_rfl, zero_le_one⟩ : NegY) ∈ U) :
    ∃ x : NegX, negP x ∈ U := by
  have hU' : IsOpen ((ULift.up : Set.Icc (0 : ℝ) 1 → NegY) ⁻¹' U) :=
    hU.preimage continuous_uliftUp
  rw [isOpen_induced_iff] at hU'
  obtain ⟨V, hV, hVU⟩ := hU'
  have h0V : (0 : ℝ) ∈ V := by
    have : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈
        (ULift.up : Set.Icc (0 : ℝ) 1 → NegY) ⁻¹' U := h0
    rwa [← hVU] at this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 h0V
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht0 : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htV : t ∈ V := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let x : NegX := ULift.up ⟨t, ht0, ht1⟩
  refine ⟨x, ?_⟩
  have hmem : (⟨t, le_of_lt ht0, le_of_lt ht1⟩ : Set.Icc (0 : ℝ) 1) ∈
      (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' V := htV
  rw [hVU] at hmem
  exact hmem

/-- The open inclusion `(0, 1) ↪ [0, 1]` is NOT proper (its image is not closed). -/
private theorem negP_not_isProperMap : ¬ IsProperMap negP := by
  intro hp
  have hClosed : IsClosed (Set.range negP) := hp.isClosedMap.isClosed_range
  let y₀ : NegY := ULift.up ⟨0, le_rfl, zero_le_one⟩
  have hNotMem : y₀ ∉ Set.range negP := by
    rintro ⟨x, hx⟩
    have h0 : x.down.1 = 0 := congrArg (fun z : NegY ↦ z.down.1) hx
    exact (ne_of_gt x.down.2.1) h0
  have hMemClosure : y₀ ∈ closure (Set.range negP) := by
    rw [mem_closure_iff]
    intro U hU hy₀
    obtain ⟨x, hx⟩ := exists_mem_negP_preimage hU hy₀
    exact ⟨negP x, hx, ⟨x, rfl⟩⟩
  rw [hClosed.closure_eq] at hMemClosure
  exact hNotMem hMemClosure

/-- Every sheaf on an empty space is final. -/
private theorem isFinal_of_isEmpty_space {W : Type 1} [TopologicalSpace W] [IsEmpty W]
    (H : (sheavesOfSpace W spaces.{0} : SSet.{1}) _⦋0⦌) :
    IsFinal (sheavesOfSpace W spaces.{0} : SSet.{1}) H := by
  let t := openSubterminal (⊤ : Opens W)
  have ht : IsFinal (sheavesOfSpace W spaces.{0} : SSet.{1}) t := isFinal_openSubterminal_top
  obtain ⟨e, he0, he1⟩ := ht.exists_hom H
  let f : Edge H t := Edge.mk e he0 he1
  have hfIso : IsIso (homMk f) := by
    refine isIso_homMk_of_forall_mem_basis (B := Set.univ)
      (Opens.isBasis_iff_cover.2 fun U ↦ ⟨{U}, Set.subset_univ _, sSup_singleton.symm⟩)
      (fun _ _ _ _ ↦ trivial) fun U _ ↦ ?_
    have hEmpty : IsCoveringSieve U (∅ : Set (Opens W)) :=
      ⟨fun _ _ _ h ↦ h.elim, fun _ h ↦ h.elim, fun w _ ↦ isEmptyElim w⟩
    have : IsEmpty (posetSubBelow (· ∈ (∅ : Set (Opens W))) U) := ⟨fun a ↦ a.2.2⟩
    have hFinH : IsFinal spaces.{0} (sheafValue H U) :=
      (isFinal_iff_isLimitDiagram_posetCone_empty (· ∈ (∅ : Set (Opens W)))
        (sheafDiagram H) U).2 (isSheaf_sheafDiagram H U ∅ hEmpty)
    have hFinT : IsFinal spaces.{0} (sheafValue t U) :=
      (isFinal_iff_isLimitDiagram_posetCone_empty (· ∈ (∅ : Set (Opens W)))
        (sheafDiagram t) U).2 (isSheaf_sheafDiagram t U ∅ hEmpty)
    obtain ⟨hTermH⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinH)).isTerminal_homotopyCategory
    obtain ⟨hTermT⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinT)).isTerminal_homotopyCategory
    have hEq : homMk (sheafValueMap f U) = (hTermH.uniqueUpToIso hTermT).hom :=
      hTermT.hom_ext _ _
    rw [hEq]
    infer_instance
  exact (isTruncatedObject_neg_two_iff_isFinal H).1
    ((isTruncatedObject_iff_of_iso (asIso (homMk f)) (-2)).2
      ((isTruncatedObject_neg_two_iff_isFinal t).2 ht))

/-- Dropping properness breaks proper base change: the pullback square of locally compact
Hausdorff spaces with open inclusion `(0, 1) ↪ [0, 1]` and closed point `{0} ↪ [0, 1]` is NOT
left adjointable on `Shv(-)`. -/
example :
    LocallyCompactSpace NegX ∧ T2Space NegX ∧
      LocallyCompactSpace NegY ∧ T2Space NegY ∧
      ¬ IsProperMap negP ∧
      ¬ IsLeftAdjointableSquare
          (strictSquareIso (sheafDirectImage_square spaces.{0} negSquare_comm)) := by
  have hLCX : LocallyCompactSpace NegX := by
    have : LocallyCompactSpace (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace
    exact (Homeomorph.ulift.{1, 0} :
      NegX ≃ₜ Set.Ioo (0 : ℝ) 1).isClosedEmbedding.locallyCompactSpace
  have hLCY : LocallyCompactSpace NegY := by
    have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    have : CompactSpace NegY :=
      (Homeomorph.ulift.{1, 0} : NegY ≃ₜ Set.Icc (0 : ℝ) 1).symm.compactSpace
    infer_instance
  have : LocallyCompactSpace (Set.Icc (0 : ℝ) 1) :=
    have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    inferInstance
  refine ⟨hLCX, inferInstance, hLCY, inferInstance, negP_not_isProperMap, ?_⟩
  intro hAdj
  obtain ⟨adjI⟩ := (sheafPullback_isLeftAdjoint negI).nonempty_adjunction
  obtain ⟨adjI'⟩ := (sheafPullback_isLeftAdjoint negI').nonempty_adjunction
  let F : (sheavesOfSpace NegX spaces.{0} : SSet.{1}) _⦋0⦌ := openSubterminal (⊥ : Opens NegX)
  let pF := (sheafDirectImage negP spaces.{0}).app (op ⦋0⦌) F
  let tY := openSubterminal (⊤ : Opens NegY)
  have htY : IsFinal (sheavesOfSpace NegY spaces.{0} : SSet.{1}) tY := isFinal_openSubterminal_top
  obtain ⟨u, hu0, hu1⟩ := htY.exists_hom pF
  let f : Edge pF tY := Edge.mk u hu0 hu1
  -- On `W = ∅`, every sheaf is final, so `p'_*(i'^* F)` is final in `Shv(Z)`.
  have hFinW : IsFinal (sheavesOfSpace NegW spaces.{0} : SSet.{1})
      ((sheafPullback negI').app (op ⦋0⦌) F) :=
    isFinal_of_isEmpty_space _
  have hFinP' : IsFinal (sheavesOfSpace NegZ spaces.{0} : SSet.{1})
      ((sheafDirectImage negP' spaces.{0}).app (op ⦋0⦌) ((sheafPullback negI').app (op ⦋0⦌) F)) :=
    isFinal_pushforward (sheafGeometricMorphism negP') hFinW
  -- By the Beck–Chevalley isomorphism, `i^*(p_* F)` is final in `Shv(Z)`, as is `i^*(tY)`.
  let eBC := pushPullObjIso adjI adjI' hAdj F
  have hFinIP : IsFinal (sheavesOfSpace NegZ spaces.{0} : SSet.{1})
      ((sheafPullback negI).app (op ⦋0⦌) pF) :=
    (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_iff_of_iso eBC (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinP'))
  have hFinIT : IsFinal (sheavesOfSpace NegZ spaces.{0} : SSet.{1})
      ((sheafPullback negI).app (op ⦋0⦌) tY) :=
    isFinal_inverseImage (sheafGeometricMorphism negI) htY
  -- Hence `i^*(f)` is a morphism between final objects, so it is an isomorphism in `Shv(Z)`.
  have hfIsoI : IsIso (homMk (f.map (sheafPullback negI))) := by
    obtain ⟨hTerm1⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinIP)).isTerminal_homotopyCategory
    obtain ⟨hTerm2⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinIT)).isTerminal_homotopyCategory
    have hEq : homMk (f.map (sheafPullback negI)) = (hTerm1.uniqueUpToIso hTerm2).hom :=
      hTerm2.hom_ext _ _
    rw [hEq]
    infer_instance
  -- By uniqueness of left adjoints to `negI_*`, `sheafInverseImage` also inverts `f`.
  have hNegIClosed : IsClosedEmbedding negI :=
    negI.continuous.isClosedEmbedding fun _ _ _ ↦ Subsingleton.elim _ _
  let invI := sheafInverseImage hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
    hNegIClosed.injective
  obtain ⟨adjInvI⟩ := (sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces hNegIClosed).nonempty_adjunction
  have hfIsoInv : IsIso (homMk (f.map invI)) :=
    (NatIso.isIso_map_iff (adjI.leftAdjointUniq adjInvI) (homMk f)).1 hfIsoI
  -- Passing to global sections identifies `invI ≫ Γ` with `kSheafEvaluation (pointCompact y₀)`.
  let y₀ : NegY := ULift.up ⟨0, le_rfl, zero_le_one⟩
  have hEvalEq : invI ≫ sheafGlobalSections NegZ spaces.{0} =
      sheavesToKSheaves NegY spaces.{0} hasLeftExactFilteredColimits_spaces ≫
        kSheafEvaluation spaces.{0} (pointCompact y₀) := by
    have h1 := sheafInverseImage_sheafEvaluation hasLeftExactFilteredColimits_spaces
      admitsSmallLimits_spaces hNegIClosed.injective (⊤ : Opens NegZ) isCompact_univ
    have hImg : imageCompacts negI ⟨(⊤ : Opens NegZ), isCompact_univ⟩ = pointCompact y₀ := by
      apply Subtype.ext
      ext y
      constructor
      · rintro ⟨_, _, rfl⟩
        exact Set.mem_singleton y₀
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        exact ⟨ULift.up PUnit.unit, trivial, hy.symm⟩
    rw [hImg] at h1
    exact h1
  have hfIsoK : IsIso (homMk (f.map
      (sheavesToKSheaves NegY spaces.{0} hasLeftExactFilteredColimits_spaces ≫
        kSheafEvaluation spaces.{0} (pointCompact y₀)))) := by
    have h1 : IsIso (homMk (f.map (invI ≫ sheafGlobalSections NegZ spaces.{0}))) := by
      change IsIso ((mapHomotopyCategory (sheafGlobalSections NegZ spaces.{0})).map
        (homMk (f.map invI)))
      infer_instance
    exact hEvalEq ▸ h1
  -- Therefore `f` is a stalk equivalence at `y₀`, hence inverted by `(pointOfSpace y₀).inverseImage`.
  have hStalkEq : IsStalkEquivalence f y₀ :=
    (isStalkEquivalence_iff_isIso_kSheafEvaluation f y₀).2 hfIsoK
  have hPtIso : IsIso (homMk (f.map (pointOfSpace y₀).inverseImage)) :=
    (isIso_map_pointOfSpace_iff f y₀).2 hStalkEq
  -- Test against `skyscraperSheaf y₀ Bool ≅ (pointOfSpace y₀).pushforward a`.
  obtain ⟨a, ⟨eSky⟩⟩ := nonempty_iso_skyscraperSheaf_pushforward y₀ Bool
  obtain ⟨adjPt⟩ := (pointOfSpace y₀).adjunction.nonempty_adjunction
  -- `tY` has two distinct morphisms to `skyscraperSheaf y₀ Bool`.
  obtain ⟨gFalse, hgFalse⟩ := exists_edge_skyscraperSheaf tY y₀ Bool
    (fun _ _ _ ↦ false) (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨gTrue, hgTrue⟩ := exists_edge_skyscraperSheaf tY y₀ Bool
    (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ rfl)
  have hne : homMk gFalse ≠ homMk gTrue := by
    intro h
    have htop := (homMk_eq_iff_skyscraperSheaf.1 h) ⊤ trivial
    obtain ⟨v⟩ := nonempty_sheafSections_openSubterminal_iff.2 (le_rfl : (⊤ : Opens NegY) ≤ ⊤)
    have h1 := hgFalse ⊤ trivial (π₀.mk v)
    have h2 := hgTrue ⊤ trivial (π₀.mk v)
    rw [htop] at h1
    exact Bool.false_ne_true (h1.symm.trans h2)
  -- Yet precomposition with `f` is injective on maps into `skyscraperSheaf y₀ Bool`,
  -- while all maps `p_* F ⟶ skyscraperSheaf y₀ Bool` are equal because `p_* F` is empty near `y₀`.
  have hCompEq : homMk f ≫ homMk gFalse = homMk f ≫ homMk gTrue := by
    obtain ⟨e₁, he₁⟩ := exists_edge_of_homotopyCategory_hom (homMk f ≫ homMk gFalse)
    obtain ⟨e₂, he₂⟩ := exists_edge_of_homotopyCategory_hom (homMk f ≫ homMk gTrue)
    have hEqEdge : homMk e₁ = homMk e₂ := by
      refine homMk_eq_iff_skyscraperSheaf.2 fun V hV ↦ funext fun c ↦ ?_
      obtain ⟨x, hx⟩ := exists_mem_negP_preimage V.2 hV
      have hNotBot : ¬ (preimageOpens negP V ≤ (⊥ : Opens NegX)) := fun hle ↦ hle hx
      have hEmptySec : ¬ Nonempty ((sheafSections pF V) _⦋0⦌) := by
        rw [sheafSections, sheafValue_sheafDirectImage]
        exact fun h ↦ hNotBot (nonempty_sheafSections_openSubterminal_iff.1 h)
      obtain ⟨v, rfl⟩ := π₀.mk_surjective c
      exact (hEmptySec ⟨v⟩).elim
    exact he₁.symm.trans (hEqEdge.trans he₂)
  -- Transport along `eSky` and `(pointOfSpace y₀).adjunction` to cancel `homMk f`.
  have hCompA : homMk f ≫ (homMk gFalse ≫ eSky.hom) = homMk f ≫ (homMk gTrue ≫ eSky.hom) := by
    rw [← Category.assoc, ← Category.assoc, hCompEq]
  have hSymm :
      (adjPt.homEquiv (HomotopyCategory.mk pF) (HomotopyCategory.mk a)).symm
          (homMk f ≫ (homMk gFalse ≫ eSky.hom)) =
        (adjPt.homEquiv (HomotopyCategory.mk pF) (HomotopyCategory.mk a)).symm
          (homMk f ≫ (homMk gTrue ≫ eSky.hom)) :=
    congrArg _ hCompA
  rw [adjPt.homEquiv_naturality_left_symm, adjPt.homEquiv_naturality_left_symm] at hSymm
  have hCancel :
      (adjPt.homEquiv (HomotopyCategory.mk tY) (HomotopyCategory.mk a)).symm
          (homMk gFalse ≫ eSky.hom) =
        (adjPt.homEquiv (HomotopyCategory.mk tY) (HomotopyCategory.mk a)).symm
          (homMk gTrue ≫ eSky.hom) :=
    (cancel_epi (homMk (f.map (pointOfSpace y₀).inverseImage))).1 hSymm
  have hEqA : homMk gFalse ≫ eSky.hom = homMk gTrue ≫ eSky.hom :=
    (adjPt.homEquiv (HomotopyCategory.mk tY) (HomotopyCategory.mk a)).symm.injective hCancel
  exact hne ((cancel_mono eSky.hom).1 hEqA)

end NegativeWitness

end

end ClassicalProperBaseChangeBridgeExamples
