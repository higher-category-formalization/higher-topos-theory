module

import HigherToposTheory.Chapter5.ProductPreservingCompactGeneration
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.ConnectiveObjects
import HigherToposTheory.Chapter6.GeometricMorphismTruncation
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.ClassicalProperBaseChangeUnconditional
import HigherToposTheory.Chapter7.ClosedSubtoposSheaves
import HigherToposTheory.Chapter7.DirectImageSheaves
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InverseImageSheaves
import HigherToposTheory.Chapter7.LeftAdjointableSquares
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UnitInterval

/-!
# Examples and Negative Control for Unconditional Classical Proper Base Change (HTT Remark 7.3.1.19)

1. **Positive witness 1 (non-injective proper map pulled back along a non-embedding base map)**:
   `pFin : Fin 3 → Bool` (`0 ↦ false, 1 ↦ true, 2 ↦ true`, non-injective proper map) pulled back
   along `qFin : Fin 3 → Bool` (`0 ↦ false, 1 ↦ false, 2 ↦ true`, `¬ Topology.IsEmbedding qFin`,
   NOT covered by `ClosedBaseChange` or `LocallyClosedBaseChange`). We invoke:
   - `unconditional_truncatedObjects_baseChange` for every truncation level `k : ℤ`;
   - `unconditional_eilenbergMacLane_baseChange` and `unconditional_cohomology_baseChange_equiv`
     (plus `PullbackSpace` forms) on a nontrivial degree-`0` Eilenberg–MacLane skyscraper sheaf
     of `Bool` with two distinct global sections, and on final degree-`n` Eilenberg–MacLane
     objects for every `n : ℕ`.
2. **Positive witness 2 (non-trivial compactly generated coefficient `C = P(Δ[1]) ≠ spaces` over
   both non-embedding finite maps and the connected compact Hausdorff interval `I × I → I, I → *`)**:
   Using `isKappaCompactlyGeneratedQuasicategory_printedPresheaves (Δ[1] : SSet.{0})`, we invoke
   `isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isPullback`,
   `isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_pullbackSpace`, and
   `isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isUniversallyClosed`.
3. **Negative control (dropping properness breaks base change)**:
   For the non-proper open inclusion `negP : ℕ ↪ OnePoint ℕ` between locally compact Hausdorff
   spaces pulled back along `negQ : PUnit → OnePoint ℕ` at `∞` (`X' = PEmpty`), we prove
   `¬ IsProperMap negP` and
   `¬ IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square spaces.{0} ...))`.
4. **Symbolic-universe downstream usability check**:
   Instantiates `isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isPullback` and
   `unconditional_truncatedObjects_baseChange` at a symbolic universe `u`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory
open HigherToposTheory.ClassicalProperBaseChangeBridge
open HigherToposTheory.ClassicalProperBaseChangeUnconditional
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ProperBaseChangeGeneral
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SpaceSheafSubterminalOpens
open HigherToposTheory.TopologicalProperMaps
open scoped Simplicial unitInterval

noncomputable section

namespace HigherToposTheoryExamples.ClassicalProperBaseChangeUnconditional

/-! ### Positive Witness 1: Non-embedding arbitrary-base classical proper base change -/

section FiniteNonEmbedding

private def pFin : C(Fin 3, Bool) :=
  ⟨fun i ↦ decide (i ≠ 0), continuous_of_discreteTopology⟩

private def qFin : C(Fin 3, Bool) :=
  ⟨fun i ↦ decide (i = 2), continuous_of_discreteTopology⟩

private abbrev X'Fin : Type 0 := { z : Fin 3 × Fin 3 // pFin z.1 = qFin z.2 }

private def q'Fin : C(X'Fin, Fin 3) := ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩
private def p'Fin : C(X'Fin, Fin 3) := ⟨fun z ↦ z.1.2, continuous_snd.comp continuous_subtype_val⟩

private theorem pFin_proper : IsProperMap pFin := pFin.continuous.isProperMap

private theorem pFin_not_injective : ¬ Function.Injective pFin := by
  intro h
  have : (1 : Fin 3) = 2 := h rfl
  exact absurd this (by decide)

private theorem qFin_not_embedding : ¬ Topology.IsEmbedding qFin := by
  intro h
  have : (0 : Fin 3) = 1 := h.injective rfl
  exact absurd this (by decide)

private theorem fin_isPullback :
    CategoryTheory.IsPullback (TopCat.ofHom q'Fin) (TopCat.ofHom p'Fin)
      (TopCat.ofHom pFin) (TopCat.ofHom qFin) := by
  have hW : TopCat.ofHom q'Fin ≫ TopCat.ofHom pFin = TopCat.ofHom p'Fin ≫ TopCat.ofHom qFin := by
    ext z; exact z.2
  refine ⟨⟨hW⟩, ⟨PullbackCone.IsLimit.mk hW
    (fun s ↦ TopCat.ofHom ⟨fun a ↦ ⟨(s.fst a, s.snd a),
        congrArg (fun f : s.pt ⟶ TopCat.of Bool ↦ f a) s.condition⟩,
      Continuous.subtype_mk (s.fst.hom.continuous.prodMk s.snd.hom.continuous) _⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun s m hm₁ hm₂ ↦ ?_)⟩⟩
  ext a
  · exact congrArg Fin.val (congrArg (fun f : s.pt ⟶ TopCat.of (Fin 3) ↦ f a) hm₁)
  · exact congrArg Fin.val (congrArg (fun f : s.pt ⟶ TopCat.of (Fin 3) ↦ f a) hm₂)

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

-- Unconditional truncated-sheaf proper base change for every `k : ℤ` along a non-embedding `qFin`.
example (k : ℤ) :
    ¬ Function.Injective pFin ∧
    ¬ Topology.IsEmbedding qFin ∧
    let pu := uliftContinuousMap.{0, 1} pFin
    let qu := uliftContinuousMap.{0, 1} qFin
    let p'u := uliftContinuousMap.{0, 1} p'Fin
    let q'u := uliftContinuousMap.{0, 1} q'Fin
    let hComm : ∀ w : ULift.{1} X'Fin, pu (q'u w) = qu (p'u w) :=
      fun w ↦ congrArg ULift.up ((isPullback_topCat_data fin_isPullback).1 w.down)
    let PX' := truncatedObjectProperty k (sheavesOfSpace (ULift.{1} X'Fin) spaces.{0} : SSet.{1})
    let PX := truncatedObjectProperty k (sheavesOfSpace (ULift.{1} (Fin 3)) spaces.{0} : SSet.{1})
    let PY' := truncatedObjectProperty k (sheavesOfSpace (ULift.{1} (Fin 3)) spaces.{0} : SSet.{1})
    let PY := truncatedObjectProperty k (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1})
    let η := strictSquareIso (sheafDirectImage_square spaces.{0} hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage q'u spaces.{0}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q'u) k x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage pu spaces.{0}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism pu) k x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage p'u spaces.{0}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p'u) k x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory (sheafDirectImage qu spaces.{0}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism qu) k x.property)) :=
  ⟨pFin_not_injective, qFin_not_embedding,
    unconditional_truncatedObjects_baseChange pFin_proper fin_isPullback k⟩

-- Unconditional arbitrary-base Eilenberg–MacLane and cohomology base change for a nontrivial
-- degree-0 Eilenberg–MacLane skyscraper sheaf of `Bool` with two distinct global sections,
-- pulled back along the non-embedding `qFin`.
example :
    ∃ (K : (sheavesOfSpace (ULift.{1} (Fin 3)) spaces.{0} : SSet.{1}) _⦋0⦌)
      (s : Edge (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))) K),
      IsEilenbergMacLaneObject 0 (arrowVertexOfEdge s) ∧
      (∃ a b : (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))) ⟶
          HomotopyCategory.mk K), a ≠ b) ∧
      IsEilenbergMacLaneObject 0
        (arrowVertexOfEdge (s.map (sheafPullback (uliftContinuousMap.{0, 1} q'Fin)))) ∧
      Nonempty (
        (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))) ⟶
          HomotopyCategory.mk
            ((sheafPullback (uliftContinuousMap.{0, 1} qFin)).app (op ⦋0⦌)
              ((sheafDirectImage (uliftContinuousMap.{0, 1} pFin) spaces.{0}).app (op ⦋0⦌) K))) ≃
        (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} X'Fin))) ⟶
          HomotopyCategory.mk
            ((sheafPullback (uliftContinuousMap.{0, 1} q'Fin)).app (op ⦋0⦌) K))) ∧
      Nonempty (
        (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))) ⟶
          HomotopyCategory.mk
            ((sheafPullback (uliftContinuousMap.{0, 1} qFin)).app (op ⦋0⦌)
              ((sheafDirectImage (uliftContinuousMap.{0, 1} pFin) spaces.{0}).app (op ⦋0⦌) K))) ≃
        (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} (PullbackSpace pFin qFin)))) ⟶
          HomotopyCategory.mk
            ((sheafPullback (uliftContinuousMap.{0, 1} (pullbackSnd pFin qFin))).app
              (op ⦋0⦌) K))) := by
  let x₀ : ULift.{1} (Fin 3) := ULift.up 2
  let K := skyscraperSheaf x₀ Bool
  obtain ⟨sF, hsF⟩ := exists_edge_skyscraperSheaf
    (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))) x₀ Bool
    (fun _ _ _ ↦ false) (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨sT, hsT⟩ := exists_edge_skyscraperSheaf
    (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))) x₀ Bool
    (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ rfl)
  have hne : homMk sF ≠ homMk sT := by
    intro h
    have htop := (homMk_eq_iff_skyscraperSheaf.1 h) ⊤ trivial
    obtain ⟨v⟩ :=
      nonempty_sheafSections_openSubterminal_iff.2 (le_rfl : (⊤ : Opens (ULift.{1} (Fin 3))) ≤ ⊤)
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
  obtain ⟨adjQ⟩ := (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} qFin)).nonempty_adjunction
  obtain ⟨adjQ'⟩ := (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} q'Fin)).nonempty_adjunction
  obtain ⟨adjP'⟩ := (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} p'Fin)).nonempty_adjunction
  obtain ⟨adjSnd⟩ :=
    (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} (pullbackSnd pFin qFin))).nonempty_adjunction
  obtain ⟨adjFst⟩ :=
    (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} (pullbackFst pFin qFin))).nonempty_adjunction
  have hBase := unconditional_eilenbergMacLane_baseChange pFin_proper fin_isPullback adjQ adjQ' hEM
  exact ⟨K, sF, hEM, ⟨homMk sF, homMk sT, hne⟩, hBase.1,
    ⟨unconditional_cohomology_baseChange_equiv pFin_proper fin_isPullback adjQ adjQ' adjP'
      isFinal_openSubterminal_top isFinal_openSubterminal_top K⟩,
    ⟨unconditional_pullbackSpace_cohomology_baseChange_equiv pFin qFin pFin_proper
      adjQ adjSnd adjFst isFinal_openSubterminal_top isFinal_openSubterminal_top K⟩⟩

-- For every degree `n : ℕ`, arbitrary-base Eilenberg–MacLane base change holds on final objects.
example (n : ℕ) :
    let t := openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))
    let e := Edge.id t
    IsEilenbergMacLaneObject n (arrowVertexOfEdge e) ∧
      IsEilenbergMacLaneObject n
        (arrowVertexOfEdge (e.map (sheafPullback
          (uliftContinuousMap.{0, 1} (pullbackSnd pFin qFin))))) := by
  let t := openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))
  let e := Edge.id t
  have hEM : IsEilenbergMacLaneObject n (arrowVertexOfEdge e) :=
    (isEilenbergMacLaneObject_arrowVertexOfEdge_iff e).2
      ⟨isFinal_openSubterminal_top,
        ((isTruncatedObject_neg_two_iff_isFinal t).2 isFinal_openSubterminal_top).mono (by omega),
        isNConnectiveObject_of_isFinal isFinal_openSubterminal_top _⟩
  obtain ⟨adjQ⟩ := (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} qFin)).nonempty_adjunction
  obtain ⟨adjSnd⟩ :=
    (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} (pullbackSnd pFin qFin))).nonempty_adjunction
  exact ⟨hEM,
    (unconditional_pullbackSpace_eilenbergMacLane_baseChange pFin qFin pFin_proper
      adjQ adjSnd hEM).1⟩

end FiniteNonEmbedding

/-! ### Positive Witness 2: Compactly generated `Shv(-; C)` base change for `C = P(Δ[1]) ≠ S` -/

section CompactlyGeneratedCoefficients

private abbrev ArrowPresheaves : SSet.{1} := printedPresheaves (Δ[1] : SSet.{0})

private theorem isCompactlyGenerated_arrowPresheaves :
    IsCompactlyGeneratedQuasicategory.{0, 1} ArrowPresheaves :=
  isKappaCompactlyGeneratedQuasicategory_printedPresheaves (Δ[1] : SSet.{0})
    Cardinal.isRegular_aleph0

-- Compactly generated `Shv(-; P(Δ[1]))` proper base change along non-embedding `qFin`.
example :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{0, 1} pFin) (i := uliftContinuousMap.{0, 1} qFin)
      (p' := uliftContinuousMap.{0, 1} p'Fin) (i' := uliftContinuousMap.{0, 1} q'Fin)
      ArrowPresheaves fun w ↦ congrArg ULift.up ((isPullback_topCat_data fin_isPullback).1 w.down))) ∧
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{0, 1} pFin) (i := uliftContinuousMap.{0, 1} qFin)
      (p' := uliftContinuousMap.{0, 1} (pullbackFst pFin qFin))
      (i' := uliftContinuousMap.{0, 1} (pullbackSnd pFin qFin))
      ArrowPresheaves fun w ↦ congrArg ULift.up (pullbackSpace_comm pFin qFin w.down))) :=
  ⟨isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isPullback
      pFin_proper fin_isPullback isCompactlyGenerated_arrowPresheaves,
    isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_pullbackSpace
      pFin qFin pFin_proper isCompactlyGenerated_arrowPresheaves⟩

private def pI : C(I, PUnit.{1}) := ContinuousMap.const I PUnit.unit
private def qI : C(I, PUnit.{1}) := ContinuousMap.const I PUnit.unit
private def q'I : C(I × I, I) := ContinuousMap.fst
private def p'I : C(I × I, I) := ContinuousMap.snd

private theorem pI_proper : IsProperMap pI := pI.continuous.isProperMap

private theorem qI_not_injective : ¬ Function.Injective qI := by
  intro h
  have : (0 : I) = 1 := h rfl
  exact zero_ne_one (congrArg Subtype.val this)

private theorem interval_isPullback :
    CategoryTheory.IsPullback (TopCat.ofHom q'I) (TopCat.ofHom p'I)
      (TopCat.ofHom pI) (TopCat.ofHom qI) := by
  have hW : TopCat.ofHom q'I ≫ TopCat.ofHom pI = TopCat.ofHom p'I ≫ TopCat.ofHom qI := by
    ext _
  refine ⟨⟨hW⟩, ⟨PullbackCone.IsLimit.mk hW
    (fun s ↦ TopCat.ofHom ⟨fun a ↦ (s.fst a, s.snd a),
      s.fst.hom.continuous.prodMk s.snd.hom.continuous⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun s m hm₁ hm₂ ↦ ?_)⟩⟩
  ext a
  · exact congrArg Subtype.val (congrArg (fun f : s.pt ⟶ TopCat.of I ↦ f a) hm₁)
  · exact congrArg Subtype.val (congrArg (fun f : s.pt ⟶ TopCat.of I ↦ f a) hm₂)

-- Non-discrete connected compact Hausdorff interval base change with `C = P(Δ[1])` and
-- `IsUniversallyClosed` (HTT Definition 7.3.1.14).
example :
    ¬ Function.Injective qI ∧
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{0, 1} pI) (i := uliftContinuousMap.{0, 1} qI)
      (p' := uliftContinuousMap.{0, 1} p'I) (i' := uliftContinuousMap.{0, 1} q'I)
      ArrowPresheaves fun w ↦
        congrArg ULift.up ((isPullback_topCat_data interval_isPullback).1 w.down))) :=
  ⟨qI_not_injective,
    isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isUniversallyClosed
      ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom pI)).2 pI_proper)
      interval_isPullback isCompactlyGenerated_arrowPresheaves⟩

end CompactlyGeneratedCoefficients

/-! ### Negative Control: Dropping properness on `p : ℕ ↪ OnePoint ℕ` breaks base change -/

section NonProperNegativeControl

private def negP : C(ℕ, OnePoint ℕ) := ⟨(↑), OnePoint.continuous_coe⟩
private def negQ : C(PUnit.{1}, OnePoint ℕ) := ContinuousMap.const PUnit.{1} OnePoint.infty
private def negQ' : C(PEmpty.{1}, ℕ) := ⟨PEmpty.elim, continuous_of_discreteTopology⟩
private def negP' : C(PEmpty.{1}, PUnit.{1}) := ⟨PEmpty.elim, continuous_of_discreteTopology⟩

private theorem neg_comm (x' : PEmpty.{1}) : negP (negQ' x') = negQ (negP' x') := x'.elim

private theorem neg_isPullback :
    CategoryTheory.IsPullback (TopCat.ofHom negQ') (TopCat.ofHom negP')
      (TopCat.ofHom negP) (TopCat.ofHom negQ) := by
  have hW : TopCat.ofHom negQ' ≫ TopCat.ofHom negP = TopCat.ofHom negP' ≫ TopCat.ofHom negQ := by
    ext x'; exact x'.elim
  have hEmp : ∀ (s : PullbackCone (TopCat.ofHom negP) (TopCat.ofHom negQ)) (a : s.pt), False := by
    intro s a
    have h : ((s.fst a : ℕ) : OnePoint ℕ) = OnePoint.infty :=
      congrArg (fun f : s.pt ⟶ TopCat.of (OnePoint ℕ) ↦ f a) s.condition
    exact OnePoint.coe_ne_infty (s.fst a) h
  refine ⟨⟨hW⟩, ⟨PullbackCone.IsLimit.mk hW
    (fun s ↦ TopCat.ofHom ⟨fun a ↦ (hEmp s a).elim, continuous_def.2 fun U _ ↦ by
      have hEq : (fun a ↦ (hEmp s a).elim : s.pt → PEmpty.{1}) ⁻¹' U = ∅ := by
        ext a; exact (hEmp s a).elim
      rw [hEq]; exact isOpen_empty⟩)
    (fun s ↦ by ext a; exact (hEmp s a).elim)
    (fun s ↦ by ext a)
    (fun s m _ _ ↦ by ext a; exact (hEmp s a).elim)⟩⟩

private theorem negP_not_proper : ¬ IsProperMap negP := by
  intro hp
  have hComp : IsCompact (Set.univ : Set ℕ) := by
    have hPre : negP ⁻¹' (Set.univ : Set (OnePoint ℕ)) = Set.univ := rfl
    rw [← hPre]
    exact hp.isCompact_preimage isCompact_univ
  exact Set.infinite_univ hComp.finite_of_discrete

private theorem exists_mem_negP_preimage {U : Opens (ULift.{1, 0} (OnePoint ℕ))} (hU : U ≠ ⊥) :
    ∃ n : ULift.{1, 0} ℕ, uliftContinuousMap.{0, 1} negP n ∈ U := by
  have hNonempty : (ULift.up ⁻¹' (U : Set (ULift.{1, 0} (OnePoint ℕ)))).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hU
    apply Opens.ext
    ext ⟨y⟩
    have hy : y ∉ ULift.up ⁻¹' (U : Set (ULift.{1, 0} (OnePoint ℕ))) := by
      rw [h]; exact Set.notMem_empty y
    exact ⟨fun hyU ↦ (hy hyU).elim, False.elim⟩
  have hOpen : IsOpen (ULift.up ⁻¹' (U : Set (ULift.{1, 0} (OnePoint ℕ)))) :=
    U.isOpen.preimage continuous_uliftUp
  obtain ⟨n, hn⟩ := (OnePoint.denseRange_coe (X := ℕ)).exists_mem_open hOpen hNonempty
  exact ⟨ULift.up n, hn⟩

/-- **Negative control**: dropping `IsProperMap p` breaks proper base change even when all four
spaces are locally compact Hausdorff and form a genuine pullback square in `TopCat`. -/
example :
    LocallyCompactSpace PEmpty.{1} ∧ T2Space PEmpty.{1} ∧
    LocallyCompactSpace ℕ ∧ T2Space ℕ ∧
    LocallyCompactSpace PUnit.{1} ∧ T2Space PUnit.{1} ∧
    LocallyCompactSpace (OnePoint ℕ) ∧ T2Space (OnePoint ℕ) ∧
    Nonempty (CategoryTheory.IsPullback (TopCat.ofHom negQ') (TopCat.ofHom negP')
      (TopCat.ofHom negP) (TopCat.ofHom negQ)) ∧
    ¬ IsProperMap negP ∧
    ¬ IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{0, 1} negP) (i := uliftContinuousMap.{0, 1} negQ)
      (p' := uliftContinuousMap.{0, 1} negP') (i' := uliftContinuousMap.{0, 1} negQ')
      spaces.{0} fun w ↦ congrArg ULift.up (neg_comm w.down))) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ⟨neg_isPullback⟩,
    negP_not_proper, ?_⟩
  intro hAdj
  let pL := uliftContinuousMap.{0, 1} negP
  let qL := uliftContinuousMap.{0, 1} negQ
  let p'L := uliftContinuousMap.{0, 1} negP'
  let q'L := uliftContinuousMap.{0, 1} negQ'
  obtain ⟨adjQ⟩ := (sheafPullback_isLeftAdjoint qL).nonempty_adjunction
  obtain ⟨adjQ'⟩ := (sheafPullback_isLeftAdjoint q'L).nonempty_adjunction
  let F : (sheavesOfSpace (ULift.{1, 0} ℕ) spaces.{0} : SSet.{1}) _⦋0⦌ :=
    openSubterminal (⊥ : Opens (ULift.{1, 0} ℕ))
  let pF := (sheafDirectImage pL spaces.{0}).app (op ⦋0⦌) F
  let botY' : (sheavesOfSpace (ULift.{1, 0} PUnit.{1}) spaces.{0} : SSet.{1}) _⦋0⦌ :=
    openSubterminal (⊥ : Opens (ULift.{1, 0} PUnit.{1}))
  have hTruncPF : IsTruncatedObject (-1) pF :=
    (sheafGeometricMorphism pL).isTruncatedObject_pushforward (-1) F
      (isTruncatedObject_openSubterminal ⊥)
  have hEmptyPF : ∀ U : Opens (ULift.{1, 0} (OnePoint ℕ)), U ≠ ⊥ →
      ¬ Nonempty ((sheafSections pF U) _⦋0⦌) := by
    intro U hU hSec
    obtain ⟨n, hn⟩ := exists_mem_negP_preimage hU
    rw [sheafSections, sheafValue_sheafDirectImage] at hSec
    exact (nonempty_sheafSections_openSubterminal_iff.1 hSec : preimageOpens pL U ≤ ⊥) hn
  have hSupp : sectionSupport pF = ⊥ := by
    by_contra hne
    exact hEmptyPF (sectionSupport pF) hne
      ((nonempty_sheafSections_iff_le_support hTruncPF (sectionSupport pF)).2 le_rfl)
  obtain ⟨eBot⟩ := nonempty_iso_openSubterminal hTruncPF
  rw [hSupp] at eBot
  obtain ⟨eToQ⟩ := nonempty_edge_openSubterminal
    (U := (⊥ : Opens (ULift.{1, 0} (OnePoint ℕ))))
    (F := (sheafDirectImage qL spaces.{0}).app (op ⦋0⦌) botY') fun V hV ↦ by
      have hVbot : V = ⊥ := le_bot_iff.1 hV
      subst hVbot
      exact (isSheaf_sheafDiagram _).isFinal_bot
  let φ : HomotopyCategory.mk pF ⟶
      HomotopyCategory.mk ((sheafDirectImage qL spaces.{0}).app (op ⦋0⦌) botY') :=
    eBot.inv ≫ homMk eToQ
  let ψ : HomotopyCategory.mk ((sheafPullback qL).app (op ⦋0⦌) pF) ⟶ HomotopyCategory.mk botY' :=
    (adjQ.homEquiv (HomotopyCategory.mk pF) (HomotopyCategory.mk botY')).symm φ
  have hIsoBC : IsIso (pushPullTransform adjQ adjQ'
      (strictSquareIso (sheafDirectImage_square spaces.{0}
        (fun w ↦ congrArg ULift.up (neg_comm w.down)))).hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform adjQ adjQ' _).1 hAdj
  let χ : HomotopyCategory.mk
      ((sheafDirectImage p'L spaces.{0}).app (op ⦋0⦌) ((sheafPullback q'L).app (op ⦋0⦌) F)) ⟶
      HomotopyCategory.mk botY' :=
    (asIso (pushPullTransform adjQ adjQ'
      (strictSquareIso (sheafDirectImage_square spaces.{0}
        (fun w ↦ congrArg ULift.up (neg_comm w.down)))).hom)).inv.app (HomotopyCategory.mk F) ≫ ψ
  obtain ⟨eContra, -⟩ := exists_edge_of_homotopyCategory_hom χ
  have hSecTop : Nonempty ((sheafSections
      ((sheafDirectImage p'L spaces.{0}).app (op ⦋0⦌) ((sheafPullback q'L).app (op ⦋0⦌) F))
      (⊤ : Opens (ULift.{1, 0} PUnit.{1}))) _⦋0⦌) := by
    rw [sheafSections, sheafValue_sheafDirectImage]
    have hPreBot : preimageOpens p'L (⊤ : Opens (ULift.{1, 0} PUnit.{1})) = ⊥ := by
      apply Opens.ext
      ext x
      exact x.down.elim
    rw [hPreBot]
    exact nonempty_vertex_of_isFinal_spaces (isSheaf_sheafDiagram _).isFinal_bot
  have hBotTop : (⊤ : Opens (ULift.{1, 0} PUnit.{1})) ≤ ⊥ :=
    nonempty_sheafSections_openSubterminal_iff.1
      (nonempty_sheafSections_of_edge eContra ⊤ hSecTop)
  exact hBotTop (Opens.mem_top (ULift.up PUnit.unit))

end NonProperNegativeControl

/-! ### Symbolic-universe downstream usability check -/

section SymbolicUniverse

universe u

example {X' X Y' Y : Type u}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsCompactlyGeneratedQuasicategory.{u, u + 1} C) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} p) (i := uliftContinuousMap.{u, u + 1} q)
      (p' := uliftContinuousMap.{u, u + 1} p') (i' := uliftContinuousMap.{u, u + 1} q')
      C fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down))) :=
  isLeftAdjointableSquare_sheafDirectImage_compactlyGenerated_of_isPullback hp hPB hC

example {X' X Y' Y : Type u}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (k : ℤ) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let qu := uliftContinuousMap.{u, u + 1} q
    let p'u := uliftContinuousMap.{u, u + 1} p'
    let q'u := uliftContinuousMap.{u, u + 1} q'
    let hComm : ∀ w : ULift.{u + 1} X', pu (q'u w) = qu (p'u w) :=
      fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down)
    let PX' := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} X') spaces.{u} : SSet.{u + 1})
    let PX := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
    let PY' := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1})
    let PY := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})
    let η := strictSquareIso (sheafDirectImage_square spaces.{u} hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage q'u spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q'u) k x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage pu spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism pu) k x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage p'u spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p'u) k x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory (sheafDirectImage qu spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism qu) k x.property)) :=
  unconditional_truncatedObjects_baseChange hp hPB k

end SymbolicUniverse

end HigherToposTheoryExamples.ClassicalProperBaseChangeUnconditional
