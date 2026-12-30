module

public import HigherToposTheory.Chapter4.FiberwiseKanExtensionMaps
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLeftExact

import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.FiberwiseKanExtension
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.PointedSectionSpaces
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan

/-!
# Fibers, pointwise limit formula, and unit transformation of the plus construction

Formalization of [HTT Remark 6.2.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=598)
and [HTT Remark 6.2.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=599)
(April 9, 2017, printed pp. 580–581):

- `isCocartesianFibration_sieveProjection`: the sieve projection `π : C⁺ ⟶ Cov(C)` is a coCartesian
  fibration.
- `plusFiberComparison`: for every vertex `y = (c, R)` of `Cov(C)`, the strict fiber
  `Fiber (projection J) y` is categorically equivalent to `R.subcomplex ⊆ C_{/c}`, commuting with
  the source projection `e : C⁺ ⟶ C`.
- `maxSection` and `maxPlusSection`: the strict sections `s : C ⟶ Cov(C)` (`c ↦ (c, ⊤)`) and
  `s⁺ : C ⟶ C⁺` (`c ↦ (id_c, ⊤)`), with `s⁺(c)` final in `Fiber (projection J) (s(c))`.
- `projectionRightExtensionModel`: an explicit pointwise right Kan extension functor homotopic to
  `projectionRightExtension J`, equipped with a strict cylinder counit whose fiber restriction is a
  limit diagram in `spaces.{u}` (HTT Remark 6.2.2.10) and whose restriction along `s⁺` exhibits
  `s^* ∘ π_* ≃ (s⁺)^*` (HTT Remark 6.2.2.13).
- `plusUnit` and `plusUnitAt`: a chosen, non-canonical natural transformation
  `𝟙 ⟶ CoveringSievePlus.plus J` in `End(presheaves C)` (HTT Remark 6.2.2.13); the canonical
  unit is `CoveringSievePlus.plusUnit`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open HigherToposTheory.CoveringSievePlus
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.LeftKanExtension
open HigherToposTheory.FullInclusionKanExtension (terminalSectionSpaceIso)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev U := SSet.uliftFunctor.{u + 1, u}

/-! ### Section 1: CoCartesian fibration `projection J : C⁺ ⟶ Cov(C)` and maximal sections -/

private theorem innerFibration_of_isCocartesianFibration {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) : InnerFibration p := by
  have hop : IsCartesianFibration (opFunctor.map p) := isCartesianFibration_op_of_isCocartesian hp
  have hin : InnerFibration (opFunctor.map p) := hop.innerFibration
  exact (innerFibration_iff p).2
    ((innerFibrations_iff_op_innerFibrations p).2 (mem_innerFibrations (opFunctor.map p)))

private theorem isIso_homMk_opEdge_iff_local {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : C.Edge a b) :
    IsIso (HomotopyCategory.homMk (opEdge e)) ↔ IsIso (HomotopyCategory.homMk e) := by
  let : C.op.Quasicategory := quasicategory_op
  have hedge : (opEdge e).edge = (edgeToOpFlip e).edge := rfl
  have h1 : IsIso (HomotopyCategory.homMk (opEdge e)) ↔
      IsIso (HomotopyCategory.homMk (edgeToOpFlip e)) :=
    ⟨isIso_homMk_of_edge_eq (opEdge e) (edgeToOpFlip e) hedge,
      isIso_homMk_of_edge_eq (edgeToOpFlip e) (opEdge e) hedge.symm⟩
  rw [h1, ← opToOpHomotopy_map_homMk e]
  have : (opToOpHomotopy C).IsEquivalence := (opHomotopyEquiv C).isEquivalence_inverse
  refine ⟨fun _ ↦ ?_, fun _ ↦ Functor.map_isIso (opToOpHomotopy C) (HomotopyCategory.homMk e).op⟩
  have hOp : IsIso (HomotopyCategory.homMk e).op :=
    isIso_of_reflects_iso (HomotopyCategory.homMk e).op (opToOpHomotopy C)
  exact isIso_of_op (HomotopyCategory.homMk e)

/-- An edge in the arrow simplicial set `Fun(Δ¹, C)` is coCartesian for target evaluation
`arrowEndpoint C 1` if and only if its source edge is an equivalence in `C`. -/
theorem isCocartesianEdge_arrowEndpoint_one_iff {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    IsCocartesianEdge (arrowEndpoint C 1) e ↔
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (e ≫ arrowEndpoint C 0)))) := by
  let : C.op.Quasicategory := quasicategory_op
  let k := lift (arrowEndpoint C 1) (arrowEndpoint C 0)
  have h := ((isBifibration_iff_bifibrationOp k).1
    (isBifibration_arrowEndpoint C)).isCartesianEdge_snd_iff (opEdgeMap e)
  have ht : bifibrationOp k ≫ snd C.op C.op = opFunctor.map (arrowEndpoint C 1) := by
    rw [bifibrationOp_snd]
    exact congrArg opFunctor.map (CartesianMonoidalCategory.lift_fst _ _)
  have hs : bifibrationOp k ≫ fst C.op C.op = opFunctor.map (arrowEndpoint C 0) := by
    rw [bifibrationOp_fst]
    exact congrArg opFunctor.map (CartesianMonoidalCategory.lift_snd _ _)
  rw [ht, hs, ← opEdgeMap_comp] at h
  have h1 : IsCocartesianEdge (arrowEndpoint C 1) e ↔
      IsCartesianEdge (opFunctor.map (arrowEndpoint C 1)) (opEdgeMap e) := by
    rw [isCocartesianEdge_iff_shared, isCartesianEdge_iff_shared]
    exact (isCocartesianEdge_iff_isCartesianEdge_op (arrowEndpoint C 1) e)
  rw [h1, h]
  let f := e ≫ arrowEndpoint C 0
  have heq : (opEdge (Edge.mk' (SSet.yonedaEquiv f))).edge = SSet.yonedaEquiv (opEdgeMap f) := by
    rw [opEdgeMap, opEdge_edge, Edge.mk'_edge, yonedaEquiv_map_op]
  exact ⟨fun hi ↦ (isIso_homMk_opEdge_iff_local _).1
      (isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (opEdgeMap f)))
        (opEdge (Edge.mk' (SSet.yonedaEquiv f))) heq.symm hi),
    fun hi ↦ isIso_homMk_of_edge_eq (opEdge (Edge.mk' (SSet.yonedaEquiv f)))
      (Edge.mk' (SSet.yonedaEquiv (opEdgeMap f))) heq
      ((isIso_homMk_opEdge_iff_local _).2 hi)⟩

/-- Every vertex of `Δ[n + 2]` lies in every horn `Λ[n + 2, k]`. -/
private theorem const_vertex_mem_horn {n : ℕ} (k : Fin (n + 3))
    (v : (Δ[n + 2] : SSet.{u}) _⦋0⦌) :
    Subcomplex.range (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[n + 2]) ≤ horn (n + 2) k := by
  rintro ⟨d⟩ _ ⟨a, rfl⟩
  rw [SSet.horn_obj]
  intro huniv
  let m : Fin (n + 3) := stdSimplex.obj₀Equiv v
  have hne : ∃ r : Fin (n + 3), r ≠ k ∧ r ≠ m := by
    by_cases h0 : (⟨0, by omega⟩ : Fin (n + 3)) ≠ k ∧ (⟨0, by omega⟩ : Fin (n + 3)) ≠ m
    · exact ⟨⟨0, by omega⟩, h0.1, h0.2⟩
    · by_cases h1 : (⟨1, by omega⟩ : Fin (n + 3)) ≠ k ∧ (⟨1, by omega⟩ : Fin (n + 3)) ≠ m
      · exact ⟨⟨1, by omega⟩, h1.1, h1.2⟩
      · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
        · intro hk2
          have hkv : k.val = 2 := congrArg Fin.val hk2.symm
          have h0m : m.val = 0 := by
            by_contra hm0
            apply h0
            exact ⟨fun h ↦ by have h' := congrArg Fin.val h; change 0 = k.val at h'; omega,
              fun h ↦ hm0 (by have h' := congrArg Fin.val h; change 0 = m.val at h'; exact h'.symm)⟩
          have h1m : m.val = 1 := by
            by_contra hm1
            apply h1
            exact ⟨fun h ↦ by have h' := congrArg Fin.val h; change 1 = k.val at h'; omega,
              fun h ↦ hm1 (by have h' := congrArg Fin.val h; change 1 = m.val at h'; exact h'.symm)⟩
          omega
        · intro hm2
          have hmv : m.val = 2 := congrArg Fin.val hm2.symm
          have h0k : k.val = 0 := by
            by_contra hk0
            apply h0
            exact ⟨fun h ↦ hk0 (by have h' := congrArg Fin.val h; change 0 = k.val at h'; exact h'.symm),
              fun h ↦ by have h' := congrArg Fin.val h; change 0 = m.val at h'; omega⟩
          have h1k : k.val = 1 := by
            by_contra hk1
            apply h1
            exact ⟨fun h ↦ hk1 (by have h' := congrArg Fin.val h; change 1 = k.val at h'; exact h'.symm),
              fun h ↦ by have h' := congrArg Fin.val h; change 1 = m.val at h'; omega⟩
          omega
  obtain ⟨r, hrk, hrm⟩ := hne
  have hr : r ∈ Set.range (stdSimplex.asOrderHom
      ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[n + 2]).app (op d) a)) ∪ {k} := by
    rw [huniv]; trivial
  rcases hr with ⟨t, ht⟩ | hrk'
  · exact hrm (by
      have hconst : (stdSimplex.asOrderHom
          ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[n + 2]).app (op d) a)) t = m := rfl
      exact ht.symm.trans hconst)
  · exact hrk hrk'

/-- If `q : E ⟶ S` is a coCartesian fibration and `P` is a full subcategory of `E` closed under
targets of `q`-coCartesian edges, then `q` restricts to a coCartesian fibration on
`fullSubcategory E P`. -/
private theorem isCocartesianFibration_fullSubcategory {E S : SSet.{u}} {q : E ⟶ S}
    (hq : IsCocartesianFibration q) (P : ObjectProperty E.HomotopyCategory)
    (hclosed : ∀ (e : (Δ[1] : SSet.{u}) ⟶ E), IsCocartesianEdge q e →
      P (HomotopyCategory.mk (edgeVertex e 0)) → P (HomotopyCategory.mk (edgeVertex e 1))) :
    IsCocartesianFibration ((fullSubcategory E P).ι ≫ q) := by
  let i := (fullSubcategory E P).ι
  have hInner : InnerFibration (i ≫ q) := by
    let : InnerFibration q := innerFibration_of_isCocartesianFibration hq
    rw [innerFibration_iff]
    rintro _ _ _ @⟨n, k, h0, hn⟩
    refine ⟨fun {f g} sq ↦ ?_⟩
    have sqE : CommSq (f ≫ i) (horn (n + 2) k).ι q g := ⟨by rw [Category.assoc, sq.w]⟩
    have hL : sqE.HasLift := (mem_innerFibrations q _ ⟨k, h0, hn⟩).sq_hasLift sqE
    obtain ⟨l⟩ := hL.exists_lift
    have hrange : Subcomplex.range l.l ≤ fullSubcategory E P := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      let j : (Δ[0] : SSet.{u}) ⟶ horn (n + 2) k :=
        Subcomplex.lift (SSet.const v) (const_vertex_mem_horn k v)
      have hj : j ≫ (horn (n + 2) k).ι = SSet.const v := Subcomplex.lift_ι _ _
      have hEq : (j ≫ f ≫ i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = l.l.app (op ⦋0⦌) v := by
        have h1 : j ≫ f ≫ i = SSet.const v ≫ l.l := by
          rw [← hj, Category.assoc, l.fac_left]
        have h2 := ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
        simpa [SSet.const_comp] using h2
      rw [← hEq]
      exact (mem_fullSubcategory_obj_zero P _).1 ((j ≫ f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).2
    refine ⟨⟨⟨Subcomplex.lift l.l hrange, ?_, ?_⟩⟩⟩
    · apply (cancel_mono i).1
      rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
    · rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right]
  rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
  refine ⟨hInner, fun g x hx ↦ ?_⟩
  obtain ⟨_, hex⟩ := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq
  obtain ⟨e, he0, heg, heCo⟩ := hex g (x ≫ i) (by rw [Category.assoc]; exact hx)
  have hv0 : edgeVertex e 0 = (x ≫ i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ E ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) he0
    simpa [edgeVertex, stdSimplex.δ_one_eq_const] using h
  have hP0 : P (HomotopyCategory.mk (edgeVertex e 0)) := by
    rw [hv0]
    exact (mem_fullSubcategory_obj_zero P _).1 (x.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).2
  have hP1 : P (HomotopyCategory.mk (edgeVertex e 1)) := hclosed e heCo hP0
  have hrange : Subcomplex.range e ≤ fullSubcategory E P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hveq : v = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv v) :=
      (stdSimplex.obj₀Equiv.symm_apply_apply v).symm
    rw [hveq]
    have hfin : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t ↦ by fin_cases t <;> simp
    rcases hfin (stdSimplex.obj₀Equiv v) with h0 | h1
    · rw [h0]; exact hP0
    · rw [h1]; exact hP1
  let e' : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory E P : SSet.{u}) := Subcomplex.lift e hrange
  refine ⟨e', ?_, ?_, ?_⟩
  · apply (cancel_mono i).1
    rw [Category.assoc, Subcomplex.lift_ι, he0]
  · rw [← Category.assoc, Subcomplex.lift_ι, heg]
  · rw [isCocartesianEdge_iff_hasLift_firstOuterHorn]
    intro n d c sq hd
    have sqE : CommSq (d ≫ i) (horn (0 + n + 2) 0).ι q c := ⟨by rw [Category.assoc, sq.w]⟩
    have hdE : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ d ≫ i = e := by
      rw [← Category.assoc, hd, Subcomplex.lift_ι]
    obtain ⟨l⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn q e).1 heCo n sqE hdE).exists_lift
    have hrl : Subcomplex.range l.l ≤ fullSubcategory E P := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      let j : (Δ[0] : SSet.{u}) ⟶ horn (0 + n + 2) 0 :=
        Subcomplex.lift (SSet.const v) (const_vertex_mem_horn 0 v)
      have hj : j ≫ (horn (0 + n + 2) 0).ι = SSet.const v := Subcomplex.lift_ι _ _
      have hEq : (j ≫ d ≫ i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = l.l.app (op ⦋0⦌) v := by
        have h1 : j ≫ d ≫ i = SSet.const v ≫ l.l := by
          rw [← hj, Category.assoc, l.fac_left]
        have h2 := ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
        simpa [SSet.const_comp] using h2
      rw [← hEq]
      exact (mem_fullSubcategory_obj_zero P _).1 ((j ≫ d).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).2
    refine ⟨⟨⟨Subcomplex.lift l.l hrl, ?_, ?_⟩⟩⟩
    · apply (cancel_mono i).1
      rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
    · rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right]

/-- **HTT Remark 6.2.2.10 (coCartesian fibration).** The sieve projection
`π : C⁺ ⟶ Cov(C)` (`CoveringSievePlus.projection J`) is a coCartesian fibration. -/
theorem isCocartesianFibration_sieveProjection {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsCocartesianFibration (CoveringSievePlus.projection J) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let q := pullback.snd (arrowEndpoint C 1) (covForget J)
  have hq : IsCocartesianFibration q :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) (covForget J))
      (isCocartesianFibration_arrowEndpoint_one C)
  refine isCocartesianFibration_fullSubcategory hq (CoveringSievePlus.objects J) ?_
  intro e he h0
  let p₁ := pullback.fst (arrowEndpoint C 1) (covForget J)
  have he_arr : IsCocartesianEdge (arrowEndpoint C 1) (e ≫ p₁) := by
    have hpb := IsPullback.of_hasPullback (arrowEndpoint C 1) (covForget J)
    have hcart_q : IsCartesianEdge (opFunctor.map q) (opEdgeMap e) := by
      rw [isCartesianEdge_iff_shared, ← isCocartesianEdge_iff_isCartesianEdge_op]
      exact (isCocartesianEdge_iff_shared q e).1 he
    have hcart_p : IsCartesianFibration (opFunctor.map (arrowEndpoint C 1)) :=
      isCartesianFibration_op_of_isCocartesian (isCocartesianFibration_arrowEndpoint_one C)
    -- Base change of Cartesian edges for a Cartesian fibration:
    have hcart_e : IsCartesianEdge (opFunctor.map (arrowEndpoint C 1))
        (opEdgeMap e ≫ opFunctor.map p₁) :=
      (hcart_p.isCartesianEdge_iff_of_isPullback (hpb.map opFunctor) (opEdgeMap e)).1 hcart_q
    rw [← opEdgeMap_comp] at hcart_e
    rw [isCocartesianEdge_iff_shared, isCocartesianEdge_iff_isCartesianEdge_op,
      ← isCartesianEdge_iff_shared]
    exact hcart_e
  have hIsoSrc : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv ((e ≫ p₁) ≫ arrowEndpoint C 0)))) :=
    (isCocartesianEdge_arrowEndpoint_one_iff (e ≫ p₁)).1 he_arr
  let x₀ := edgeVertex e 0
  let x₁ := edgeVertex e 1
  let eA : ((ihom (Δ[1] : SSet.{u})).obj C).Edge (CoveringSievePlus.arrow J x₀)
      (CoveringSievePlus.arrow J x₁) := (edgeOfMap e).map p₁
  have hSq : HomotopyCategory.homMk (eA.map (arrowEndpoint C 0)) ≫
      HomotopyCategory.homMk (evaluatedEdge (CoveringSievePlus.arrow J x₁)) =
      HomotopyCategory.homMk (evaluatedEdge (CoveringSievePlus.arrow J x₀)) ≫
      HomotopyCategory.homMk (eA.map (arrowEndpoint C 1)) := by
    have hnat := ArrowHomotopyComparison.evaluatedEdge_naturality (HomotopyCategory.homMk eA)
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hnat
    exact hnat
  let J_h := infinityGrothendieckTopologyEquivHomotopy C J
  let prCov : covInfinityCat J ⟶ nerve (CovCat J_h) :=
    pullback.snd (nerveAdjunction.unit.app C) (nerveMap (CovCat.forget J_h))
  let eCov : (nerve (CovCat J_h)) _⦋1⦌ := SSet.yonedaEquiv (e ≫ q ≫ prCov)
  have hobj0 : eCov.obj 0 = chosenCover J (cover J x₀) := by
    have h1 : (nerve (CovCat J_h)).δ 1 eCov = prCov.app (op ⦋0⦌) (cover J x₀) := by
      rw [show eCov = SSet.yonedaEquiv (e ≫ q ≫ prCov) from rfl, edge_δ_one]; rfl
    change nerveEquiv ((nerve (CovCat J_h)).δ 1 eCov) = _
    rw [h1]; rfl
  have hobj1 : eCov.obj 1 = chosenCover J (cover J x₁) := by
    have h0' : (nerve (CovCat J_h)).δ 0 eCov = prCov.app (op ⦋0⦌) (cover J x₁) := by
      rw [show eCov = SSet.yonedaEquiv (e ≫ q ≫ prCov) from rfl, edge_δ_zero]; rfl
    change nerveEquiv ((nerve (CovCat J_h)).δ 0 eCov) = _
    rw [h0']; rfl
  let φ : chosenCover J (cover J x₀) ⟶ chosenCover J (cover J x₁) :=
    eqToHom hobj0.symm ≫ eCov.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom hobj1
  have hUnit : e ≫ q ≫ prCov ≫ nerveMap (CovCat.forget J_h) =
      e ≫ p₁ ≫ arrowEndpoint C 1 ≫ nerveAdjunction.unit.app C := by
    have hcond1 : prCov ≫ nerveMap (CovCat.forget J_h) = covForget J ≫ nerveAdjunction.unit.app C :=
      (pullback.condition (f := nerveAdjunction.unit.app C)
        (g := nerveMap (CovCat.forget J_h))).symm
    have hcond2 : q ≫ covForget J = p₁ ≫ arrowEndpoint C 1 :=
      (pullback.condition (f := arrowEndpoint C 1) (g := covForget J)).symm
    rw [hcond1, ← Category.assoc q, hcond2, Category.assoc]
  let eC : C.Edge ((arrowEndpoint C 1).app (op ⦋0⦌) (CoveringSievePlus.arrow J x₀))
      ((arrowEndpoint C 1).app (op ⦋0⦌) (CoveringSievePlus.arrow J x₁)) := eA.map (arrowEndpoint C 1)
  have hUnitEdge : (nerveAdjunction.unit.app C).app (op ⦋1⦌) eC.edge =
      ComposableArrows.mk₁ (HomotopyCategory.homMk eC) := by
    let ι : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
    let f : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm eC.edge
    have hf : f.app (op ⦋1⦌) ι = eC.edge := SSet.yonedaEquiv_symm_app_id eC.edge
    have hsub : ∀ a b : (Δ[1] : SSet.{u}).HomotopyCategory, Subsingleton (a ⟶ b) := by
      intro a b
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨eu, rfl⟩ := exists_edge_of_homotopyCategory_hom u
      obtain ⟨ev, rfl⟩ := exists_edge_of_homotopyCategory_hom v
      congr 1; apply Edge.ext; refine stdSimplex.ext _ _ fun j ↦ ?_
      fin_cases j
      · exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) (eu.src_eq.trans ev.src_eq.symm)
      · exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) (eu.tgt_eq.trans ev.tgt_eq.symm)
    have hΔ : (nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) ι =
        ComposableArrows.mk₁ (HomotopyCategory.homMk (Edge.mk' ι)) := by
      have hobj (i : Fin 2) : ((nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) ι).obj i =
          HomotopyCategory.mk ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ι) := by
        have hn := congrArg nerveEquiv
          ((nerveAdjunction.unit.app (Δ[1] : SSet.{u})).naturality_apply
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ι)
        exact hn.symm.trans (nerveAdjunction_unit_vertex _)
      refine ComposableArrows.ext₁ ?_ ?_ (Subsingleton.elim _ _)
      · refine (hobj 0).trans ?_; rw [← SimplexCategory.δ_one_eq_const]; rfl
      · refine (hobj 1).trans ?_; rw [← SimplexCategory.δ_zero_eq_const]; rfl
    have hnat : (nerveAdjunction.unit.app C).app (op ⦋1⦌) (f.app (op ⦋1⦌) ι) =
        (nerveMap (SSet.mapHomotopyCategory f)).app (op ⦋1⦌)
          ((nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) ι) :=
      ConcreteCategory.congr_hom (congr_app (nerveAdjunction.unit.naturality f) (op ⦋1⦌)) ι
    rw [hf, hΔ, nerveMap_app_mk₁, SSet.mapHomotopyCategory_map_homMk] at hnat
    rw [hnat]
    have hmap : ((Edge.mk' ι).map f).edge = eC.edge := hf
    have haux : ∀ {a b a' b' : C _⦋0⦌} (ha : a = a') (hb : b = b')
        (ed₁ : C.Edge a b) (ed₂ : C.Edge a' b'), ed₁.edge = ed₂.edge →
        ComposableArrows.mk₁ (HomotopyCategory.homMk ed₁) =
          ComposableArrows.mk₁ (HomotopyCategory.homMk ed₂) := by
      rintro _ _ _ _ rfl rfl ed₁ ed₂ h; rw [Edge.ext h]
    exact haux (((Edge.mk' ι).map f).src_eq.symm.trans ((congrArg (C.δ 1) hmap).trans eC.src_eq))
      (((Edge.mk' ι).map f).tgt_eq.symm.trans ((congrArg (C.δ 0) hmap).trans eC.tgt_eq)) _ _ hmap
  have hU1 : (nerveMap (CovCat.forget J_h)).app (op ⦋1⦌) eCov =
      ComposableArrows.mk₁ (HomotopyCategory.homMk eC) := by
    rw [← hUnitEdge]
    have hy := congrArg SSet.yonedaEquiv hUnit
    exact hy
  have hφ_eq :
      eqToHom ((congrArg HomotopyCategory.mk (arrow_target J x₀)).trans
        (chosenCover_obj J (cover J x₀)).symm) ≫ φ.hom =
      HomotopyCategory.homMk eC ≫
        eqToHom ((congrArg HomotopyCategory.mk (arrow_target J x₁)).trans
          (chosenCover_obj J (cover J x₁)).symm) := by
    have hCast : ∀ {z₁ z₂ : ComposableArrows C.HomotopyCategory 1} (hz : z₁ = z₂)
        {a b : C.HomotopyCategory} (ha₁ : a = z₁.obj 0) (hb₁ : z₁.obj 1 = b)
        (ha₂ : a = z₂.obj 0) (hb₂ : z₂.obj 1 = b),
        eqToHom ha₁ ≫ z₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom hb₁ =
          eqToHom ha₂ ≫ z₂.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom hb₂ := by
      rintro z _ rfl a b _ _ _ _; simp
    have h1 := hCast hU1
      (a := HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) (CoveringSievePlus.arrow J x₀)))
      (b := (chosenCover J (cover J x₁)).obj)
      ((congrArg HomotopyCategory.mk (arrow_target J x₀)).trans
        ((chosenCover_obj J (cover J x₀)).symm.trans (congrArg CovCat.obj hobj0.symm)))
      (congrArg CovCat.obj hobj1)
      rfl
      ((congrArg HomotopyCategory.mk (arrow_target J x₁)).trans
        (chosenCover_obj J (cover J x₁)).symm)
    have hLHS :
        eqToHom ((congrArg HomotopyCategory.mk (arrow_target J x₀)).trans
          ((chosenCover_obj J (cover J x₀)).symm.trans (congrArg CovCat.obj hobj0.symm))) ≫
        ((nerveMap (CovCat.forget J_h)).app (op ⦋1⦌) eCov).map
          (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
        eqToHom (congrArg CovCat.obj hobj1) =
        eqToHom ((congrArg HomotopyCategory.mk (arrow_target J x₀)).trans
          (chosenCover_obj J (cover J x₀)).symm) ≫ φ.hom := by
      dsimp only [φ]
      rw [← eqToHom_trans_assoc ((congrArg HomotopyCategory.mk (arrow_target J x₀)).trans
          (chosenCover_obj J (cover J x₀)).symm) (congrArg CovCat.obj hobj0.symm)]
      congr 1
      change eqToHom (congrArg (CovCat.forget J_h).obj hobj0.symm) ≫
        (CovCat.forget J_h).map (eCov.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) ≫
        eqToHom (congrArg (CovCat.forget J_h).obj hobj1) =
        (CovCat.forget J_h).map (eqToHom hobj0.symm ≫
          eCov.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom hobj1)
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rw [hLHS] at h1
    change _ = eqToHom rfl ≫ HomotopyCategory.homMk eC ≫ _ at h1
    simpa only [eqToHom_refl, Category.id_comp] using h1
  have hIn0 : arrowInCover J x₀ := h0
  have hMemPull : (chosenCover J (cover J x₁)).sieve
      ((HomotopyCategory.homMk (evaluatedEdge (CoveringSievePlus.arrow J x₀)) ≫
        eqToHom ((congrArg HomotopyCategory.mk (arrow_target J x₀)).trans
          (chosenCover_obj J (cover J x₀)).symm)) ≫ φ.hom) :=
    φ.le_pullback _ hIn0
  rw [Category.assoc, hφ_eq, ← Category.assoc, ← hSq, Category.assoc] at hMemPull
  have hIso0 : IsIso (HomotopyCategory.homMk (eA.map (arrowEndpoint C 0))) := by
    have hedge : (Edge.mk' (SSet.yonedaEquiv ((e ≫ p₁) ≫ arrowEndpoint C 0))).edge =
        (eA.map (arrowEndpoint C 0)).edge := by
      simp [Edge.map_edge, eA, edgeOfMap, SSet.yonedaEquiv_comp]
    exact isIso_homMk_of_edge_eq _ (eA.map (arrowEndpoint C 0)) hedge hIsoSrc
  have hMem1 := (chosenCover J (cover J x₁)).sieve.downward_closed hMemPull
    (inv (HomotopyCategory.homMk (eA.map (arrowEndpoint C 0))))
  rw [IsIso.inv_hom_id_assoc] at hMem1
  exact hMem1

/-! ### Section 2: Maximal sections `s : C ⟶ Cov(C)` and `s⁺ : C ⟶ C⁺`, and fiber comparison -/

/-- The maximal-sieve section functor `hC ⥤ Cov(hC)` sending `c ↦ (c, ⊤)`. -/
@[expose]
def CovCat.maxSectionFunctor {C : Type u} [SmallCategory.{u} C]
    (J : CategoryTheory.GrothendieckTopology C) : C ⥤ CovCat J where
  obj c := ⟨c, ⊤, J.top_mem c⟩
  map f := ⟨f, by rw [Sieve.pullback_top]⟩
  map_id _ := CovCat.Hom.ext rfl
  map_comp _ _ := CovCat.Hom.ext rfl

/-- The maximal-sieve section `s : C ⟶ Cov(C)` (`c ↦ (c, ⊤)`) of HTT Remark 6.2.2.13. -/
@[expose]
def maxSection {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    C ⟶ covInfinityCat J :=
  pullback.lift (𝟙 C)
    (nerveAdjunction.unit.app C ≫
      nerveMap (CovCat.maxSectionFunctor (infinityGrothendieckTopologyEquivHomotopy C J)))
    (by
      have hcomp : nerveMap (CovCat.maxSectionFunctor (infinityGrothendieckTopologyEquivHomotopy C J)) ≫
          nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)) =
          𝟙 (nerve C.HomotopyCategory) := by
        apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
        refine ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ by simp; rfl)
      rw [Category.id_comp, Category.assoc, hcomp]
      exact (Category.comp_id (nerveAdjunction.unit.app C)).symm)

@[reassoc (attr := simp)]
theorem maxSection_covForget {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    maxSection J ≫ covForget J = 𝟙 C :=
  pullback.lift_fst _ _ _

theorem chosenCover_maxSection {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (c : C _⦋0⦌) :
    chosenCover J ((maxSection J).app (op ⦋0⦌) c) =
      ⟨HomotopyCategory.mk c, ⊤, (infinityGrothendieckTopologyEquivHomotopy C J).top_mem _⟩ := by
  let J_h := infinityGrothendieckTopologyEquivHomotopy C J
  unfold chosenCover
  have h1 : (pullback.snd (nerveAdjunction.unit.app C) (nerveMap (CovCat.forget J_h))).app (op ⦋0⦌)
      ((maxSection J).app (op ⦋0⦌) c) =
    (nerveMap (CovCat.maxSectionFunctor J_h)).app (op ⦋0⦌)
      ((nerveAdjunction.unit.app C).app (op ⦋0⦌) c) := by
    have hcomp : maxSection J ≫ pullback.snd (nerveAdjunction.unit.app C)
        (nerveMap (CovCat.forget J_h)) =
      nerveAdjunction.unit.app C ≫ nerveMap (CovCat.maxSectionFunctor J_h) :=
      pullback.lift_snd _ _ _
    exact ConcreteCategory.congr_hom (congr_app hcomp (op ⦋0⦌)) c
  rw [h1]
  exact congrArg (CovCat.maxSectionFunctor J_h).obj (nerveAdjunction_unit_vertex c)

/-- The constant-identity arrow map `C ⟶ Fun(Δ¹, C)` sending `c ↦ id_c`. -/
@[expose]
def identityArrowMap (C : SSet.{u}) : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (snd (Δ[1] : SSet.{u}) C)

@[reassoc (attr := simp)]
theorem identityArrowMap_endpoint (C : SSet.{u}) (i : Fin 2) :
    identityArrowMap C ≫ arrowEndpoint C i = 𝟙 C := by
  rw [identityArrowMap, curry_arrowEndpoint]
  simp [leftCylinderEndpoint]

/-- The maximal-sieve section `s⁺ : C ⟶ C⁺` (`c ↦ (id_c, ⊤)`) of HTT Remark 6.2.2.13. -/
@[expose]
def maxPlusSection {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    C ⟶ plusSite J :=
  Subcomplex.lift
    (pullback.lift (identityArrowMap C) (maxSection J) (by simp))
    (by
      apply range_le_fullSubcategory_of_vertices
      intro c
      change arrowInCover J _
      unfold arrowInCover
      have hcov : cover J ((pullback.lift (identityArrowMap C) (maxSection J) (by simp)).app (op ⦋0⦌) c) =
          (maxSection J).app (op ⦋0⦌) c :=
        ConcreteCategory.congr_hom (congr_app (pullback.lift_snd (identityArrowMap C)
          (maxSection J) (by simp)) (op ⦋0⦌)) c
      have htop : (chosenCover J (cover J
          ((pullback.lift (identityArrowMap C) (maxSection J) (by simp)).app (op ⦋0⦌) c))).sieve = ⊤ := by
        rw [hcov, chosenCover_maxSection]
      have hmem : ∀ (X : CovCat (infinityGrothendieckTopologyEquivHomotopy C J)),
          X.sieve = ⊤ → ∀ {d : C.HomotopyCategory} (f : d ⟶ X.obj), X.sieve f := by
        intro X hX _ _; rw [hX]; trivial
      exact hmem _ htop _)

@[reassoc (attr := simp)]
theorem maxPlusSection_projection {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    maxPlusSection J ≫ CoveringSievePlus.projection J = maxSection J := by
  unfold maxPlusSection CoveringSievePlus.projection
  rw [Subcomplex.lift_ι_assoc, pullback.lift_snd]

@[reassoc (attr := simp)]
theorem maxPlusSection_source {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    maxPlusSection J ≫ CoveringSievePlus.source J = 𝟙 C := by
  unfold maxPlusSection CoveringSievePlus.source
  rw [Subcomplex.lift_ι_assoc, pullback.lift_fst_assoc, identityArrowMap_endpoint]

/-- The homotopy sieve on `HomotopyCategory.mk ((covForget J).app (op ⦋0⦌) y)` selected by `y`. -/
@[expose]
def coverHomotopySieve {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    Sieve (HomotopyCategory.mk ((covForget J).app (op ⦋0⦌) y)) :=
  (chosenCover J y).sieve.pullback (eqToHom (chosenCover_obj J y).symm)

/-- The `ObjectSieve` on `(covForget J).app (op ⦋0⦌) y` selected by `y : (covInfinityCat J) _⦋0⦌`. -/
@[expose]
def coverObjectSieve {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    ObjectSieve ((covForget J).app (op ⦋0⦌) y) :=
  sieveEquivObjectSieve ((covForget J).app (op ⦋0⦌) y) (coverHomotopySieve J y)

theorem coverObjectSieve_mem {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    coverObjectSieve J y ∈ J.sieves ((covForget J).app (op ⦋0⦌) y) := by
  let J_h := infinityGrothendieckTopologyEquivHomotopy C J
  exact J_h.pullback_stable (eqToHom (chosenCover_obj J y).symm) (chosenCover J y).mem

theorem coverObjectSieve_maxSection {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (c : C _⦋0⦌) :
    coverObjectSieve J ((maxSection J).app (op ⦋0⦌) c) = ⊤ := by
  ext x
  simp only [InfinitySieve.top_obj, iff_true]
  change (chosenCover J ((maxSection J).app (op ⦋0⦌) c)).sieve _
  have htop : (chosenCover J ((maxSection J).app (op ⦋0⦌) c)).sieve = ⊤ := by
    rw [chosenCover_maxSection]
  have hmem : ∀ (X : CovCat (infinityGrothendieckTopologyEquivHomotopy C J)),
      X.sieve = ⊤ → ∀ {d : C.HomotopyCategory} (f : d ⟶ X.obj), X.sieve f := by
    intro X hX _ _; rw [hX]; trivial
  exact hmem _ htop _

/-- Strict isomorphism between the fiber of `arrowPullback J ⟶ covInfinityCat J` over `y` and
the fixed-target arrow fiber `Fun(Δ¹, C)_{ρ(y)}`. -/
private def arrowPullbackFiberIsoTargetFiber {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    FiberwiseKanMap.Fiber (pullback.snd (arrowEndpoint C 1) (covForget J)) y ≅
      pullback (arrowEndpoint C 1)
        (SSet.const ((covForget J).app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ C) := by
  have hpb := (IsPullback.of_hasPullback (pullback.snd (arrowEndpoint C 1) (covForget J))
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)).paste_horiz
    (IsPullback.of_hasPullback (arrowEndpoint C 1) (covForget J))
  rw [SSet.const_comp] at hpb
  exact hpb.isoPullback

/-- The comparison map `C_{/ρ(y)} ⟶ Fiber (arrowPullback J ⟶ Cov(C)) y`. -/
private def overToArrowPullbackFiber {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    simplicialOvercategory (SSet.const ((covForget J).app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      FiberwiseKanMap.Fiber (pullback.snd (arrowEndpoint C 1) (covForget J)) y :=
  overcategoryToFixedTargetArrowFiber (SSet.const ((covForget J).app (op ⦋0⦌) y)) ≫
    (arrowPullbackFiberIsoTargetFiber J y).inv

private theorem overToArrowPullbackFiber_categoricalEquivalence {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    SSet.categoricalEquivalences (overToArrowPullbackFiber J y) :=
  SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)
    (SSet.categoricalEquivalences.of_isIso _)

private theorem overToArrowPullbackFiber_arrow {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    overToArrowPullbackFiber J y ≫
      FiberwiseKanMap.fiberIn (pullback.snd (arrowEndpoint C 1) (covForget J)) y ≫
      pullback.fst (arrowEndpoint C 1) (covForget J) =
    overcategoryArrow (SSet.const ((covForget J).app (op ⦋0⦌) y)) := by
  let c := (covForget J).app (op ⦋0⦌) y
  have hpb := (IsPullback.of_hasPullback (pullback.snd (arrowEndpoint C 1) (covForget J))
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)).paste_horiz
    (IsPullback.of_hasPullback (arrowEndpoint C 1) (covForget J))
  rw [SSet.const_comp] at hpb
  have hinv : (arrowPullbackFiberIsoTargetFiber J y).inv ≫
      FiberwiseKanMap.fiberIn (pullback.snd (arrowEndpoint C 1) (covForget J)) y ≫
      pullback.fst (arrowEndpoint C 1) (covForget J) =
      pullback.fst (arrowEndpoint C 1) (SSet.const c) := by
    dsimp only [arrowPullbackFiberIsoTargetFiber]
    rw [Iso.inv_comp_eq]
    exact hpb.isoPullback_hom_fst.symm
  dsimp only [overToArrowPullbackFiber, overcategoryArrow]
  rw [Category.assoc, hinv]

private theorem evaluatedEdge_eq_arrowVertexEdge {C : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    (evaluatedEdge v).edge = (arrowVertexEdge v).edge := by
  rw [ArrowHomotopyComparison.evaluatedEdge_edge_uncurry]
  rfl

private theorem mem_coverObjectSieve_iff_arrowInCover {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const ((covForget J).app (op ⦋0⦌) y) :
      (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (coverObjectSieve J y).obj (HomotopyCategory.mk v) ↔
      arrowInCover J ((FiberwiseKanMap.fiberIn
        (pullback.snd (arrowEndpoint C 1) (covForget J)) y).app (op ⦋0⦌)
        ((overToArrowPullbackFiber J y).app (op ⦋0⦌) v)) := by
  let c := (covForget J).app (op ⦋0⦌) y
  let x := (FiberwiseKanMap.fiberIn (pullback.snd (arrowEndpoint C 1) (covForget J)) y).app (op ⦋0⦌)
    ((overToArrowPullbackFiber J y).app (op ⦋0⦌) v)
  have hcov : cover J x = y := by
    have hc := ConcreteCategory.congr_hom (congr_app
      (pullback.condition (f := pullback.snd (arrowEndpoint C 1) (covForget J))
        (g := SSet.const y)) (op ⦋0⦌)) ((overToArrowPullbackFiber J y).app (op ⦋0⦌) v)
    simpa [cover, x, FiberwiseKanMap.fiberIn, SSet.const_app] using hc
  have harrow : CoveringSievePlus.arrow J x = (overcategoryArrow (SSet.const c)).app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (congr_app (overToArrowPullbackFiber_arrow J y) (op ⦋0⦌)) v
  have hedge : (evaluatedEdge (CoveringSievePlus.arrow J x)).edge = (overVertexEdgeStruct c v).edge := by
    rw [harrow, evaluatedEdge_eq_arrowVertexEdge, arrowVertexEdge_overcategoryArrow]
  rw [coverObjectSieve, sieveEquivObjectSieve_apply_obj, overHomotopyFunctor_obj_mk]
  change (chosenCover J y).sieve (HomotopyCategory.homMk (overVertexEdgeStruct c v) ≫
      eqToHom (chosenCover_obj J y).symm) ↔
    (chosenCover J (cover J x)).sieve (HomotopyCategory.homMk (evaluatedEdge (CoveringSievePlus.arrow J x)) ≫
      eqToHom ((congrArg HomotopyCategory.mk (arrow_target J x)).trans
        (chosenCover_obj J (cover J x)).symm))
  have haux : ∀ {y' : (covInfinityCat J) _⦋0⦌} (hy : y' = y)
      {a₁ a₂ b₁ b₂ : C _⦋0⦌} (hb₁ : b₁ = (covForget J).app (op ⦋0⦌) y')
      (hb₂ : b₂ = (covForget J).app (op ⦋0⦌) y)
      (e₁ : C.Edge a₁ b₁) (e₂ : C.Edge a₂ b₂),
      e₁.edge = e₂.edge →
      ((chosenCover J y).sieve (HomotopyCategory.homMk e₂ ≫
          eqToHom ((congrArg HomotopyCategory.mk hb₂).trans (chosenCover_obj J y).symm)) ↔
        (chosenCover J y').sieve (HomotopyCategory.homMk e₁ ≫
          eqToHom ((congrArg HomotopyCategory.mk hb₁).trans (chosenCover_obj J y').symm))) := by
    rintro _ rfl a₁ a₂ b₁ b₂ rfl rfl e₁ e₂ he
    have ha : a₁ = a₂ := e₁.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e₂.src_eq)
    subst ha
    rw [Edge.ext he]
  have h := haux hcov (arrow_target J x) rfl (evaluatedEdge (CoveringSievePlus.arrow J x))
    (overVertexEdgeStruct c v) hedge
  simpa only [eqToHom_refl, Category.id_comp] using h

/-- **HTT Remark 6.2.2.10 (fiber comparison).** The canonical categorical equivalence from the
sieve subcomplex `(coverObjectSieve J y).subcomplex ⊆ C_{/ρ(y)}` to the strict fiber of
`CoveringSievePlus.projection J` over `y`. -/
def plusFiberComparison {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    ((coverObjectSieve J y).subcomplex : SSet.{u}) ⟶
      FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y := by
  let R := coverObjectSieve J y
  let f : (R.subcomplex : SSet.{u}) ⟶ arrowPullback J :=
    R.subcomplex.ι ≫ overToArrowPullbackFiber J y ≫
      FiberwiseKanMap.fiberIn (pullback.snd (arrowEndpoint C 1) (covForget J)) y
  have hrange : Subcomplex.range f ≤ fullSubcategory (arrowPullback J) (objects J) := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    exact (mem_coverObjectSieve_iff_arrowInCover J y v.val).1
      ((R.mem_subcomplex_obj_zero v.val).1 v.property)
  refine pullback.lift (Subcomplex.lift f hrange) (stdSimplex.isTerminalObj₀.from _) ?_
  rw [CoveringSievePlus.projection, Subcomplex.lift_ι_assoc]
  dsimp only [f, FiberwiseKanMap.fiberIn]
  rw [Category.assoc, Category.assoc,
    pullback.condition (f := pullback.snd (arrowEndpoint C 1) (covForget J))
      (g := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)),
    SSet.comp_const]
  exact (SSet.comp_const _ y).symm

theorem plusFiberComparison_source {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    plusFiberComparison J y ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
        CoveringSievePlus.source J =
      (coverObjectSieve J y).subcomplex.ι ≫
        simplicialOvercategoryProjection (SSet.const ((covForget J).app (op ⦋0⦌) y)) := by
  unfold plusFiberComparison CoveringSievePlus.source
  dsimp only [FiberwiseKanMap.fiberIn]
  rw [pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc]
  have h1 : (overToArrowPullbackFiber J y ≫
      pullback.fst (pullback.snd (arrowEndpoint C 1) (covForget J)) (FiberwiseKanMap.point y)) ≫
      pullback.fst (arrowEndpoint C 1) (covForget J) =
      overcategoryArrow (SSet.const ((covForget J).app (op ⦋0⦌) y)) := by
    rw [Category.assoc]
    exact overToArrowPullbackFiber_arrow J y
  rw [Category.assoc (coverObjectSieve J y).subcomplex.ι,
    ← Category.assoc (overToArrowPullbackFiber J y ≫ _), h1, overcategoryArrow_source]

/-- The strict fiber `Fiber (projection J) y` is isomorphic to a full subcategory of
`Fiber (pullback.snd (arrowEndpoint C 1) (covForget J)) y`. -/
private def plusFiberIsoFullSubcategory {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y ≅
      (fullSubcategory (FiberwiseKanMap.Fiber (pullback.snd (arrowEndpoint C 1) (covForget J)) y)
        (fun z ↦ objects J ((SSet.mapHomotopyCategory
          (FiberwiseKanMap.fiberIn (pullback.snd (arrowEndpoint C 1) (covForget J)) y)).obj z)) :
        SSet.{u}) := by
  let q := pullback.snd (arrowEndpoint C 1) (covForget J)
  let Fy := FiberwiseKanMap.Fiber q y
  let Py : ObjectProperty Fy.HomotopyCategory := fun z ↦
    objects J ((SSet.mapHomotopyCategory (FiberwiseKanMap.fiberIn q y)).obj z)
  let ιPlus := (fullSubcategory (arrowPullback J) (objects J)).ι
  let toFy : FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y ⟶ Fy :=
    pullback.lift (FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫ ιPlus)
      (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [Category.assoc]
        exact (pullback.condition (f := CoveringSievePlus.projection J)
          (g := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J))).trans
          (by rw [SSet.comp_const]; exact (SSet.comp_const _ y).symm))
  let hom : FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y ⟶ (fullSubcategory Fy Py : SSet.{u}) :=
    Subcomplex.lift toFy (by
      apply range_le_fullSubcategory_of_vertices
      intro z
      change objects J (HomotopyCategory.mk ((FiberwiseKanMap.fiberIn q y).app (op ⦋0⦌)
        (toFy.app (op ⦋0⦌) z)))
      have h1 : (FiberwiseKanMap.fiberIn q y).app (op ⦋0⦌) (toFy.app (op ⦋0⦌) z) =
          ιPlus.app (op ⦋0⦌) ((FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y).app (op ⦋0⦌) z) := by
        have hcomp : toFy ≫ FiberwiseKanMap.fiberIn q y =
            FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫ ιPlus :=
          pullback.lift_fst _ _ _
        exact ConcreteCategory.congr_hom (congr_app hcomp (op ⦋0⦌)) z
      rw [h1]
      exact (mem_fullSubcategory_obj_zero (objects J) _).1
        ((FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y).app (op ⦋0⦌) z).property)
  let inv : (fullSubcategory Fy Py : SSet.{u}) ⟶ FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y :=
    pullback.lift
      (Subcomplex.lift ((fullSubcategory Fy Py).ι ≫ FiberwiseKanMap.fiberIn q y) (by
        apply range_le_fullSubcategory_of_vertices
        intro z
        exact (mem_fullSubcategory_obj_zero Py _).1 z.property))
      (stdSimplex.isTerminalObj₀.from _)
      (by
        rw [CoveringSievePlus.projection, Subcomplex.lift_ι_assoc, Category.assoc]
        dsimp only [FiberwiseKanMap.fiberIn]
        rw [pullback.condition (f := q) (g := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)),
          SSet.comp_const]
        exact (SSet.comp_const _ y).symm)
  refine ⟨hom, inv, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply (cancel_mono ιPlus).1
      calc (hom ≫ inv) ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫ ιPlus
          = hom ≫ (inv ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y) ≫ ιPlus := by
            simp only [Category.assoc]
        _ = hom ≫ (fullSubcategory Fy Py).ι ≫ FiberwiseKanMap.fiberIn q y := by
            dsimp only [inv, FiberwiseKanMap.fiberIn]
            rw [pullback.lift_fst, Subcomplex.lift_ι]
        _ = toFy ≫ FiberwiseKanMap.fiberIn q y := by
            rw [← Category.assoc]; exact congrArg (· ≫ FiberwiseKanMap.fiberIn q y) (Subcomplex.lift_ι _ _)
        _ = FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫ ιPlus :=
            pullback.lift_fst _ _ _
        _ = (𝟙 _ ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y) ≫ ιPlus := by
            simp only [Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply (cancel_mono (fullSubcategory Fy Py).ι).1
    apply pullback.hom_ext
    · calc (inv ≫ hom) ≫ (fullSubcategory Fy Py).ι ≫ FiberwiseKanMap.fiberIn q y
          = inv ≫ (hom ≫ (fullSubcategory Fy Py).ι) ≫ FiberwiseKanMap.fiberIn q y := by
            simp only [Category.assoc]
        _ = inv ≫ toFy ≫ FiberwiseKanMap.fiberIn q y := by
            rw [Subcomplex.lift_ι]
        _ = inv ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫ ιPlus := by
            dsimp only [toFy, FiberwiseKanMap.fiberIn]
            rw [pullback.lift_fst]
        _ = (fullSubcategory Fy Py).ι ≫ FiberwiseKanMap.fiberIn q y := by
            dsimp only [inv, FiberwiseKanMap.fiberIn]
            rw [← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι]
        _ = (𝟙 _ ≫ (fullSubcategory Fy Py).ι) ≫ FiberwiseKanMap.fiberIn q y := by
            simp only [Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option maxHeartbeats 600000 in
/-- **HTT Remark 6.2.2.10 (fiber equivalence).** `plusFiberComparison J y` is a categorical
equivalence from `(coverObjectSieve J y).subcomplex` to `Fiber (projection J) y`. -/
theorem categoricalEquivalences_plusFiberComparison {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (y : (covInfinityCat J) _⦋0⦌) :
    SSet.categoricalEquivalences (plusFiberComparison J y) := by
  let q := pullback.snd (arrowEndpoint C 1) (covForget J)
  let Fy := FiberwiseKanMap.Fiber q y
  let Py : ObjectProperty Fy.HomotopyCategory := fun z ↦
    objects J ((SSet.mapHomotopyCategory (FiberwiseKanMap.fiberIn q y)).obj z)
  let c := (covForget J).app (op ⦋0⦌) y
  let R := coverObjectSieve J y
  let f := overToArrowPullbackFiber J y
  have hf : SSet.categoricalEquivalences f := overToArrowPullbackFiber_categoricalEquivalence J y
  let : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (arrowPullback J).Quasicategory := arrowPullback_quasicategory J
  let : InnerFibration q := innerFibration_of_isCocartesianFibration
    (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) (covForget J))
      (isCocartesianFibration_arrowEndpoint_one C))
  let : InnerFibration (pullback.snd q (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)) :=
    ⟨innerFibrations.of_isPullback
      (IsPullback.of_hasPullback q (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J))
      (mem_innerFibrations q)⟩
  let : Fy.Quasicategory := quasicategory_of_innerFibration
    (pullback.snd q (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J))
  let : (R.subcomplex : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (fullSubcategory Fy Py : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let g : (R.subcomplex : SSet.{u}) ⟶ (fullSubcategory Fy Py : SSet.{u}) :=
    plusFiberComparison J y ≫ (plusFiberIsoFullSubcategory J y).hom
  have hg_ι : g ≫ (fullSubcategory Fy Py).ι = R.subcomplex.ι ≫ f := by
    apply pullback.hom_ext
    · calc (g ≫ (fullSubcategory Fy Py).ι) ≫ FiberwiseKanMap.fiberIn q y
          = plusFiberComparison J y ≫
              ((plusFiberIsoFullSubcategory J y).hom ≫ (fullSubcategory Fy Py).ι) ≫
              FiberwiseKanMap.fiberIn q y := by simp only [g, Category.assoc]
        _ = plusFiberComparison J y ≫
              FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
              (fullSubcategory (arrowPullback J) (objects J)).ι := by
            dsimp only [plusFiberIsoFullSubcategory, FiberwiseKanMap.fiberIn]
            rw [Subcomplex.lift_ι, pullback.lift_fst]
        _ = (R.subcomplex.ι ≫ f) ≫ FiberwiseKanMap.fiberIn q y := by
            dsimp only [plusFiberComparison, FiberwiseKanMap.fiberIn, R, f]
            rw [← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hg_cat : SSet.categoricalEquivalences g := by
    have hff_g : ∀ x₁ x₂, HasSimplicialHomotopyInverse
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap g x₁ x₂) := by
      intro x₁ x₂
      have hf_rms := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).1 hf).2
        (R.subcomplex.ι.app (op ⦋0⦌) x₁) (R.subcomplex.ι.app (op ⦋0⦌) x₂)
      have hR_iso : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap R.subcomplex.ι x₁ x₂) :=
        isIso_rightMappingSpaceMap_fullSubcategory_ι R.obj x₁ x₂
      have hP_iso : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory Fy Py).ι
          (g.app (op ⦋0⦌) x₁) (g.app (op ⦋0⦌) x₂)) :=
        isIso_rightMappingSpaceMap_fullSubcategory_ι Py (g.app (op ⦋0⦌) x₁) (g.app (op ⦋0⦌) x₂)
      have hcomp : LeanFormalizations.Quasicategories.rightMappingSpaceMap g x₁ x₂ ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory Fy Py).ι
            (g.app (op ⦋0⦌) x₁) (g.app (op ⦋0⦌) x₂) =
          LeanFormalizations.Quasicategories.rightMappingSpaceMap R.subcomplex.ι x₁ x₂ ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap f
            (R.subcomplex.ι.app (op ⦋0⦌) x₁) (R.subcomplex.ι.app (op ⦋0⦌) x₂) ≫
          eqToHom (by
            have h1 := ConcreteCategory.congr_hom (congr_app hg_ι (op ⦋0⦌)) x₁
            have h2 := ConcreteCategory.congr_hom (congr_app hg_ι (op ⦋0⦌)) x₂
            change ((fullSubcategory Fy Py).ι.app (op ⦋0⦌)) (g.app (op ⦋0⦌) x₁) =
              f.app (op ⦋0⦌) (R.subcomplex.ι.app (op ⦋0⦌) x₁) at h1
            change ((fullSubcategory Fy Py).ι.app (op ⦋0⦌)) (g.app (op ⦋0⦌) x₂) =
              f.app (op ⦋0⦌) (R.subcomplex.ι.app (op ⦋0⦌) x₂) at h2
            rw [h1, h2]) := by
        have hLHS := (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp g (fullSubcategory Fy Py).ι x₁ x₂).symm
        have hRHS := (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp R.subcomplex.ι f x₁ x₂).symm
        rw [hLHS, ← Category.assoc, hRHS]
        have hgen : ∀ {u₁ u₂ : (R.subcomplex : SSet.{u}) ⟶ Fy} (h : u₁ = u₂),
            LeanFormalizations.Quasicategories.rightMappingSpaceMap u₁ x₁ x₂ =
              LeanFormalizations.Quasicategories.rightMappingSpaceMap u₂ x₁ x₂ ≫
              eqToHom (by rw [h]) := by
          rintro _ _ rfl; simp
        exact hgen hg_ι
      let : (LeanFormalizations.Quasicategories.rightMappingSpace x₁ x₂).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x₁ x₂
      let : (LeanFormalizations.Quasicategories.rightMappingSpace (g.app (op ⦋0⦌) x₁)
          (g.app (op ⦋0⦌) x₂)).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      let : (LeanFormalizations.Quasicategories.rightMappingSpace
          ((fullSubcategory Fy Py).ι.app (op ⦋0⦌) (g.app (op ⦋0⦌) x₁))
          ((fullSubcategory Fy Py).ι.app (op ⦋0⦌) (g.app (op ⦋0⦌) x₂))).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      let : (LeanFormalizations.Quasicategories.rightMappingSpace
          (R.subcomplex.ι.app (op ⦋0⦌) x₁) (R.subcomplex.ι.app (op ⦋0⦌) x₂)).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      let : (LeanFormalizations.Quasicategories.rightMappingSpace
          (f.app (op ⦋0⦌) (R.subcomplex.ι.app (op ⦋0⦌) x₁))
          (f.app (op ⦋0⦌) (R.subcomplex.ι.app (op ⦋0⦌) x₂))).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hf_rms ⊢
      have hIsoComp : IsIso (toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap g x₁ x₂ ≫
            LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory Fy Py).ι
              (g.app (op ⦋0⦌) x₁) (g.app (op ⦋0⦌) x₂))) := by
        rw [hcomp, Functor.map_comp, Functor.map_comp]
        infer_instance
      rw [Functor.map_comp] at hIsoComp
      exact IsIso.of_isIso_comp_right _
        (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (fullSubcategory Fy Py).ι (g.app (op ⦋0⦌) x₁) (g.app (op ⦋0⦌) x₂)))
    have hess_g : (SSet.mapHomotopyCategory g).EssSurj := by
      let : (SSet.mapHomotopyCategory f).IsEquivalence :=
        isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
      refine ⟨fun w ↦ ?_⟩
      obtain ⟨z₀, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory f)
        ((SSet.mapHomotopyCategory (fullSubcategory Fy Py).ι).obj w)
      obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z₀
      have hv_mk : HomotopyCategory.objEquiv.symm v = HomotopyCategory.mk v :=
        HomotopyCategory.objEquiv.injective (by simp)
      rw [hv_mk, mapHomotopyCategory_obj_mk] at iso
      have hw_obj : Py ((SSet.mapHomotopyCategory (fullSubcategory Fy Py).ι).obj w) := by
        obtain ⟨u, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective w
        have hu_mk : HomotopyCategory.objEquiv.symm u = HomotopyCategory.mk u :=
          HomotopyCategory.objEquiv.injective (Equiv.apply_symm_apply _ u)
        rw [hu_mk, mapHomotopyCategory_obj_mk]
        exact (mem_fullSubcategory_obj_zero Py _).1 u.property
      have hPy_iso : ∀ {a b : Fy.HomotopyCategory}, (a ≅ b) → Py b → Py a := by
        intro a b e hb
        obtain ⟨a₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
        obtain ⟨b₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b
        have ha_mk : HomotopyCategory.objEquiv.symm a₀ = HomotopyCategory.mk a₀ :=
          HomotopyCategory.objEquiv.injective (Equiv.apply_symm_apply _ a₀)
        have hb_mk : HomotopyCategory.objEquiv.symm b₀ = HomotopyCategory.mk b₀ :=
          HomotopyCategory.objEquiv.injective (Equiv.apply_symm_apply _ b₀)
        rw [ha_mk] at e ⊢
        rw [hb_mk] at e hb
        obtain ⟨ec, _⟩ := exists_edge_of_homotopyCategory_hom e.hom
        let ea := ec.map (FiberwiseKanMap.fiberIn q y)
        let eaA := ea.map (pullback.fst (arrowEndpoint C 1) (covForget J))
        have hSq : HomotopyCategory.homMk (eaA.map (arrowEndpoint C 0)) ≫
            HomotopyCategory.homMk (evaluatedEdge (CoveringSievePlus.arrow J
              ((FiberwiseKanMap.fiberIn q y).app (op ⦋0⦌) b₀))) =
            HomotopyCategory.homMk (evaluatedEdge (CoveringSievePlus.arrow J
              ((FiberwiseKanMap.fiberIn q y).app (op ⦋0⦌) a₀))) ≫
            HomotopyCategory.homMk (eaA.map (arrowEndpoint C 1)) := by
          have hnat := ArrowHomotopyComparison.evaluatedEdge_naturality (HomotopyCategory.homMk eaA)
          rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hnat
          exact hnat
        have hq_edge : (ea.map q).edge = (covInfinityCat J).σ 0 y := by
          have h1 : SSet.yonedaEquiv.symm (ea.map q).edge =
              SSet.yonedaEquiv.symm ec.edge ≫ FiberwiseKanMap.fiberIn q y ≫ q := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            rfl
          dsimp only [FiberwiseKanMap.fiberIn] at h1
          rw [pullback.condition (f := q) (g := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)),
            SSet.comp_const] at h1
          have h2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (ea.map q).edge) =
              SSet.yonedaEquiv (SSet.const y : (Δ[1] : SSet.{u}) ⟶ covInfinityCat J) :=
            congrArg SSet.yonedaEquiv h1
          rw [Equiv.apply_symm_apply, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
            stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const] at h2
          exact h2
        have htgt_edge : (eaA.map (arrowEndpoint C 1)).edge = C.σ 0 c := by
          have h1 : (eaA.map (arrowEndpoint C 1)).edge = ((ea.map q).map (covForget J)).edge := by
            have hc := ConcreteCategory.congr_hom
              (congr_app (pullback.condition (f := arrowEndpoint C 1) (g := covForget J)) (op ⦋1⦌))
              ea.edge
            simpa [Edge.map_edge, eaA] using hc
          rw [h1, Edge.map_edge, hq_edge]
          exact ConcreteCategory.congr_hom ((covForget J).naturality (SimplexCategory.σ (0 : Fin 1)).op) y
        let xa := (FiberwiseKanMap.fiberIn q y).app (op ⦋0⦌) a₀
        let xb := (FiberwiseKanMap.fiberIn q y).app (op ⦋0⦌) b₀
        have hcova : cover J xa = y := by
          have hc := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q)
            (g := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J))) (op ⦋0⦌)) a₀
          simpa [cover, xa, FiberwiseKanMap.fiberIn, SSet.const_app] using hc
        have hcovb : cover J xb = y := by
          have hc := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := q)
            (g := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J))) (op ⦋0⦌)) b₀
          simpa [cover, xb, FiberwiseKanMap.fiberIn, SSet.const_app] using hc
        have hid_tgt : HomotopyCategory.homMk (eaA.map (arrowEndpoint C 1)) =
            eqToHom ((congrArg HomotopyCategory.mk ((arrow_target J xa).trans (congrArg _ hcova))).trans
              (congrArg HomotopyCategory.mk ((arrow_target J xb).trans (congrArg _ hcovb))).symm) := by
          have haux : ∀ {u v : C _⦋0⦌} (hu : u = c) (hv : v = c) (ed : C.Edge u v),
              ed.edge = C.σ 0 c → HomotopyCategory.homMk ed =
                eqToHom ((congrArg HomotopyCategory.mk hu).trans (congrArg HomotopyCategory.mk hv).symm) := by
            rintro _ _ rfl rfl ed he
            have : ed = Edge.id c := Edge.ext he
            rw [this, eqToHom_refl, HomotopyCategory.homMk_id]
          exact haux ((arrow_target J xa).trans (congrArg _ hcova))
            ((arrow_target J xb).trans (congrArg _ hcovb)) (eaA.map (arrowEndpoint C 1)) htgt_edge
        have hEq : HomotopyCategory.homMk (eaA.map (arrowEndpoint C 0)) ≫
            (HomotopyCategory.homMk (evaluatedEdge (CoveringSievePlus.arrow J xb)) ≫
              eqToHom ((congrArg HomotopyCategory.mk (arrow_target J xb)).trans
                (chosenCover_obj J (cover J xb)).symm)) ≫
            eqToHom (congrArg (fun z ↦ (chosenCover J z).obj) (hcovb.trans hcova.symm)) =
            HomotopyCategory.homMk (evaluatedEdge (CoveringSievePlus.arrow J xa)) ≫
              eqToHom ((congrArg HomotopyCategory.mk (arrow_target J xa)).trans
                (chosenCover_obj J (cover J xa)).symm) := by
          rw [← Category.assoc, ← Category.assoc, hSq, Category.assoc, Category.assoc, hid_tgt,
            eqToHom_trans, eqToHom_trans]
        have hb' : (chosenCover J (cover J xb)).sieve
            (HomotopyCategory.homMk (evaluatedEdge (CoveringSievePlus.arrow J xb)) ≫
              eqToHom ((congrArg HomotopyCategory.mk (arrow_target J xb)).trans
                (chosenCover_obj J (cover J xb)).symm)) := hb
        have hb'' : (chosenCover J (cover J xa)).sieve
            ((HomotopyCategory.homMk (evaluatedEdge (CoveringSievePlus.arrow J xb)) ≫
              eqToHom ((congrArg HomotopyCategory.mk (arrow_target J xb)).trans
                (chosenCover_obj J (cover J xb)).symm)) ≫
              eqToHom (congrArg (fun z ↦ (chosenCover J z).obj) (hcovb.trans hcova.symm))) := by
          have hgen : ∀ {z₁ z₂ : (covInfinityCat J) _⦋0⦌} (hz : z₁ = z₂)
              {d : C.HomotopyCategory} (f : d ⟶ (chosenCover J z₁).obj),
              (chosenCover J z₁).sieve f →
              (chosenCover J z₂).sieve (f ≫ eqToHom (congrArg (fun z ↦ (chosenCover J z).obj) hz)) := by
            rintro _ _ rfl _ f hf; simpa using hf
          exact hgen (hcovb.trans hcova.symm) _ hb'
        have ha' := (chosenCover J (cover J xa)).sieve.downward_closed hb''
          (HomotopyCategory.homMk (eaA.map (arrowEndpoint C 0)))
        change (chosenCover J (cover J xa)).sieve
          (HomotopyCategory.homMk (evaluatedEdge (CoveringSievePlus.arrow J xa)) ≫
            eqToHom ((congrArg HomotopyCategory.mk (arrow_target J xa)).trans
              (chosenCover_obj J (cover J xa)).symm))
        rw [← hEq]
        exact ha'
      have hvR : R.obj (HomotopyCategory.mk v) := by
        rw [mem_coverObjectSieve_iff_arrowInCover J y v]
        exact hPy_iso iso hw_obj
      let v' : (R.subcomplex : SSet.{u}) _⦋0⦌ := ⟨v, (R.mem_subcomplex_obj_zero v).2 hvR⟩
      obtain ⟨ffI⟩ := (isFullyFaithful_fullSubcategory_ι Py).ordinary
      refine ⟨HomotopyCategory.mk v', ⟨ffI.preimageIso ?_⟩⟩
      have hObj : (SSet.mapHomotopyCategory (fullSubcategory Fy Py).ι).obj
          ((SSet.mapHomotopyCategory g).obj (HomotopyCategory.mk v')) =
          HomotopyCategory.mk (f.app (op ⦋0⦌) v) := by
        rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk]
        congr 1
        exact ConcreteCategory.congr_hom (congr_app hg_ι (op ⦋0⦌)) v'
      exact (eqToIso hObj) ≪≫ iso
    exact (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse g).2 ⟨hess_g, hff_g⟩
  exact SSet.categoricalEquivalences.of_postcomp (plusFiberComparison J y)
    (plusFiberIsoFullSubcategory J y).hom (SSet.categoricalEquivalences.of_isIso _) hg_cat

/-- The vertex `(id_c, ⊤)` in the strict fiber `Fiber (projection J) (maxSection J c)`. -/
def maxPlusSectionFiberVertex {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (c : C _⦋0⦌) :
    (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J)
      ((maxSection J).app (op ⦋0⦌) c)) _⦋0⦌ :=
  SSet.yonedaEquiv
    (pullback.lift (SSet.const ((maxPlusSection J).app (op ⦋0⦌) c)) (𝟙 Δ[0]) (by
      rw [SSet.const_comp, Category.id_comp]
      congr 1
      exact ConcreteCategory.congr_hom (congr_app (maxPlusSection_projection J) (op ⦋0⦌)) c))

theorem maxPlusSectionFiberVertex_fiberIn {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (c : C _⦋0⦌) :
    (FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J)
        ((maxSection J).app (op ⦋0⦌) c)).app (op ⦋0⦌) (maxPlusSectionFiberVertex J c) =
      (maxPlusSection J).app (op ⦋0⦌) c := by
  unfold maxPlusSectionFiberVertex
  have h := congrArg SSet.yonedaEquiv
    (pullback.lift_fst (f := CoveringSievePlus.projection J)
      (g := FiberwiseKanMap.point ((maxSection J).app (op ⦋0⦌) c))
      (SSet.const ((maxPlusSection J).app (op ⦋0⦌) c)) (𝟙 (Δ[0] : SSet.{u})) (by
        rw [SSet.const_comp, Category.id_comp]
        congr 1
        exact ConcreteCategory.congr_hom (congr_app (maxPlusSection_projection J) (op ⦋0⦌)) c))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
  exact h

/-- **HTT Remark 6.2.2.13 (finality in maximal fiber).** The vertex `s⁺(c) = (id_c, ⊤)` is a
final object of the strict fiber `Fiber (projection J) (s(c))`. -/
theorem isFinal_maxPlusSectionFiberVertex {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (c : C _⦋0⦌) :
    IsFinal (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J)
        ((maxSection J).app (op ⦋0⦌) c))
      (maxPlusSectionFiberVertex J c) := by
  let y := (maxSection J).app (op ⦋0⦌) c
  have hc : (covForget J).app (op ⦋0⦌) y = c :=
    ConcreteCategory.congr_hom (congr_app (maxSection_covForget J) (op ⦋0⦌)) c
  let c' := (covForget J).app (op ⦋0⦌) y
  let R := coverObjectSieve J y
  have hR_top : R = ⊤ := coverObjectSieve_maxSection J c
  let idOver : (simplicialOvercategory (SSet.const c' : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
    overcategoryVertex (Edge.id c')
  let idR : (R.subcomplex : SSet.{u}) _⦋0⦌ := ⟨idOver, by
    rw [R.mem_subcomplex_obj_zero, hR_top]; trivial⟩
  have hR_iso : IsIso R.subcomplex.ι := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [CategoryTheory.isIso_iff_bijective]
    refine ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
    rw [InfinitySieve.subcomplex, mem_fullSubcategory_obj, hR_top]
    intro _; trivial
  let : (simplicialOvercategory (SSet.const c' : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (R.subcomplex : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  let : InnerFibration (CoveringSievePlus.projection J) :=
    innerFibration_of_isCocartesianFibration (isCocartesianFibration_sieveProjection J)
  let : InnerFibration (pullback.snd (CoveringSievePlus.projection J)
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)) :=
    ⟨innerFibrations.of_isPullback
      (IsPullback.of_hasPullback (CoveringSievePlus.projection J)
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J))
      (mem_innerFibrations _)⟩
  let : (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (CoveringSievePlus.projection J)
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J))
  have hFin_idR : IsFinal (R.subcomplex : SSet.{u}) idR := by
    have h1 := (isFinal_overcategoryVertex_id c').map_iso (asIso R.subcomplex.ι).symm
    have h2 : ((asIso R.subcomplex.ι).symm.hom.app (op ⦋0⦌)) idOver = idR := by
      apply Subtype.ext
      change (R.subcomplex.ι.app (op ⦋0⦌)) (((asIso R.subcomplex.ι).inv.app (op ⦋0⦌)) idOver) = idOver
      exact ConcreteCategory.congr_hom (congr_app (asIso R.subcomplex.ι).inv_hom_id (op ⦋0⦌)) idOver
    rwa [h2] at h1
  have hFin_img : IsFinal (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y)
      ((plusFiberComparison J y).app (op ⦋0⦌) idR) := by
    rw [← SimplicialMap.isHFinal_iff_isFinal] at hFin_idR ⊢
    exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (categoricalEquivalences_plusFiberComparison J y)) idR).2 hFin_idR
  have hEq : (plusFiberComparison J y).app (op ⦋0⦌) idR = maxPlusSectionFiberVertex J c := by
    let ιPlus := (fullSubcategory (arrowPullback J) (objects J)).ι
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply (cancel_mono ιPlus).1
      apply pullback.hom_ext
      · have hLHS : SSet.yonedaEquiv.symm ((plusFiberComparison J y).app (op ⦋0⦌) idR) ≫
            FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
            ιPlus ≫ pullback.fst (arrowEndpoint C 1) (covForget J) =
            SSet.const ((overcategoryArrow (SSet.const c')).app (op ⦋0⦌) idOver) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
          have h1 := ConcreteCategory.congr_hom (congr_app
            (show plusFiberComparison J y ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
                ιPlus ≫ pullback.fst (arrowEndpoint C 1) (covForget J) =
              R.subcomplex.ι ≫ overcategoryArrow (SSet.const c') by
              unfold plusFiberComparison
              dsimp only [FiberwiseKanMap.fiberIn]
              rw [pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc]
              have h2 : (overToArrowPullbackFiber J y ≫
                  pullback.fst (pullback.snd (arrowEndpoint C 1) (covForget J)) (FiberwiseKanMap.point y)) ≫
                  pullback.fst (arrowEndpoint C 1) (covForget J) =
                  overcategoryArrow (SSet.const c') := by
                rw [Category.assoc]
                exact overToArrowPullbackFiber_arrow J y
              rw [Category.assoc (R.subcomplex.ι)]
              exact congrArg (R.subcomplex.ι ≫ ·) h2) (op ⦋0⦌)) idR
          exact h1
        have hRHS : SSet.yonedaEquiv.symm (maxPlusSectionFiberVertex J c) ≫
            FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
            ιPlus ≫ pullback.fst (arrowEndpoint C 1) (covForget J) =
            SSet.const ((identityArrowMap C).app (op ⦋0⦌) c) := by
          unfold maxPlusSectionFiberVertex
          dsimp only [FiberwiseKanMap.fiberIn]
          rw [Equiv.symm_apply_apply, pullback.lift_fst_assoc, SSet.const_comp]
          congr 1
          have h1 : maxPlusSection J ≫ ιPlus ≫ pullback.fst (arrowEndpoint C 1) (covForget J) =
              identityArrowMap C := by
            unfold maxPlusSection
            rw [Subcomplex.lift_ι_assoc, pullback.lift_fst]
          exact ConcreteCategory.congr_hom (congr_app h1 (op ⦋0⦌)) c
        change SSet.yonedaEquiv.symm ((plusFiberComparison J y).app (op ⦋0⦌) idR) ≫
            FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
            ιPlus ≫ pullback.fst (arrowEndpoint C 1) (covForget J) =
          SSet.yonedaEquiv.symm (maxPlusSectionFiberVertex J c) ≫
            FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
            ιPlus ≫ pullback.fst (arrowEndpoint C 1) (covForget J)
        rw [hLHS, hRHS]
        congr 1
        apply SSet.yonedaEquiv.symm.injective
        apply uncurry_injective
        let eΔ : (Δ[1] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) :=
          { hom := lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1])
            inv := fst Δ[1] Δ[0]
            hom_inv_id := by simp
            inv_hom_id := by
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
        have hEdgeEq : (arrowVertexEdge ((overcategoryArrow (SSet.const c')).app (op ⦋0⦌) idOver)).edge =
            (arrowVertexEdge ((identityArrowMap C).app (op ⦋0⦌) c)).edge := by
          rw [arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex, Edge.id_edge]
          change C.σ 0 ((covForget J).app (op ⦋0⦌) y) = _
          rw [hc]
          have h2 : SSet.yonedaEquiv.symm ((identityArrowMap C).app (op ⦋0⦌) c) =
              SSet.const c ≫ identityArrowMap C := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          change C.σ 0 c = SSet.yonedaEquiv (eΔ.hom ≫
            uncurry (SSet.yonedaEquiv.symm ((identityArrowMap C).app (op ⦋0⦌) c)))
          rw [h2, identityArrowMap, ← curry_natural_left, uncurry_curry]
          have h3 : eΔ.hom ≫ ((Δ[1] : SSet.{u}) ◁ SSet.const c) ≫ snd Δ[1] C =
              stdSimplex.σ (0 : Fin 1) ≫ SSet.const c := by
            simp [eΔ, SSet.comp_const]
          rw [h3, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
        have hEq1 : eΔ.hom ≫ uncurry (SSet.yonedaEquiv.symm
            ((overcategoryArrow (SSet.const c')).app (op ⦋0⦌) idOver)) =
            eΔ.hom ≫ uncurry (SSet.yonedaEquiv.symm ((identityArrowMap C).app (op ⦋0⦌) c)) :=
          SSet.yonedaEquiv.injective hEdgeEq
        have hEq2 := congrArg (eΔ.inv ≫ ·) hEq1
        simpa only [Iso.inv_hom_id_assoc] using hEq2
      · simp only [Category.assoc]
        have hLHS : SSet.yonedaEquiv.symm ((plusFiberComparison J y).app (op ⦋0⦌) idR) ≫
            FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
            ιPlus ≫ pullback.snd (arrowEndpoint C 1) (covForget J) = SSet.const y := by
          change _ ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
            CoveringSievePlus.projection J = _
          dsimp only [FiberwiseKanMap.fiberIn]
          rw [pullback.condition, SSet.comp_const, SSet.comp_const]
        have hRHS : SSet.yonedaEquiv.symm (maxPlusSectionFiberVertex J c) ≫
            FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
            ιPlus ≫ pullback.snd (arrowEndpoint C 1) (covForget J) = SSet.const y := by
          change _ ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
            CoveringSievePlus.projection J = _
          dsimp only [FiberwiseKanMap.fiberIn]
          rw [pullback.condition, SSet.comp_const, SSet.comp_const]
        change SSet.yonedaEquiv.symm ((plusFiberComparison J y).app (op ⦋0⦌) idR) ≫
            FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
            ιPlus ≫ pullback.snd (arrowEndpoint C 1) (covForget J) =
          SSet.yonedaEquiv.symm (maxPlusSectionFiberVertex J c) ≫
            FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y ≫
            ιPlus ≫ pullback.snd (arrowEndpoint C 1) (covForget J)
        rw [hLHS, hRHS]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rwa [hEq] at hFin_img

end

end HigherToposTheory
