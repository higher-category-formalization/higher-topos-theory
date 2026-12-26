module

import HigherToposTheory.Chapter6.GeometricMorphismTruncation
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.ClosedSubtoposSheaves
import HigherToposTheory.Chapter7.DirectImageSheaves
import HigherToposTheory.Chapter7.InverseImageSheaves
import HigherToposTheory.Chapter7.LeftAdjointableSquares
import HigherToposTheory.Chapter7.ProperBaseChangeGeneral
import HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UnitInterval

/-!
# Examples and Negative Control for HTT Corollary 7.3.1.18

1. **Positive witness 1 (non-injective, non-embedding finite proper base change)**:
   `p : Fin 3 → Bool` (`0 ↦ false, 1 ↦ true, 2 ↦ true`, non-injective proper map) pulled back along
   `q : Fin 3 → Bool` (`0 ↦ false, 1 ↦ false, 2 ↦ true`, non-injective, hence NOT an embedding and
   NOT covered by `ClosedBaseChange` or `LocallyClosedBaseChange`). The fiber product `X'` has 4
   points. We invoke `isLeftAdjointableSquare_sheafDirectImage_of_isPullback`,
   `isLeftAdjointableSquare_sheafDirectImage_pullbackSubtype`, and
   `exists_isPullbackSquare_sheafDirectImage_of_t35Space_small`.
2. **Positive witness 2 (non-discrete, connected compact Hausdorff base change)**:
   `p : I → PUnit` (`I = unitInterval`) pulled back along `q : I → PUnit` (collapsing the entire
   connected interval `[0, 1]` to a point; non-injective), with fiber product `I × I`. We invoke
   `isLeftAdjointableSquare_sheafDirectImage_of_isUniversallyClosed`.
3. **Negative control (dropping properness breaks left adjointability)**:
   Pulling back the non-proper open inclusion `p : ℕ ↪ OnePoint ℕ` (between locally compact
   Hausdorff spaces) along the closed point `q : PUnit → OnePoint ℕ` at `∞` gives a genuine
   `TopCat.IsPullback` square with `X' = PEmpty`, yet we prove unconditionally that
   `¬ IsProperMap p` and
   `¬ IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square ...))`
   by testing the Beck–Chevalley mate on the initial sheaf `openSubterminal ⊥` on `ℕ`.
4. **Symbolic-universe downstream usability check**:
   Instantiates `isLeftAdjointableSquare_sheafDirectImage_of_isPullback` at a symbolic universe `u`
   from a normal downstream `module`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet TopologicalSpace Topology
open HigherToposTheory
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ProperBaseChangeGeneral
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SpaceSheafSubterminalOpens
open HigherToposTheory.TopologicalProperMaps
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial unitInterval

noncomputable section

namespace HigherToposTheoryExamples.ProperBaseChangeGeneral

/-! ### Positive Witness 1: Non-injective proper map pulled back along a non-embedding base map -/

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

-- Non-embedding base change holds unconditionally (via `TopCat.IsPullback` and subtype forms),
-- with both `pFin` non-injective and `qFin` not an embedding.
example :
    ¬ Function.Injective pFin ∧
    ¬ Topology.IsEmbedding qFin ∧
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{0, 1} pFin) (i := uliftContinuousMap.{0, 1} qFin)
      (p' := uliftContinuousMap.{0, 1} p'Fin) (i' := uliftContinuousMap.{0, 1} q'Fin)
      spaces.{0} fun w ↦ congrArg ULift.up ((isPullback_topCat_data fin_isPullback).1 w.down))) :=
  ⟨pFin_not_injective, qFin_not_embedding,
    isLeftAdjointableSquare_sheafDirectImage_of_isPullback pFin_proper fin_isPullback⟩

example :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{0, 1} pFin) (i := uliftContinuousMap.{0, 1} qFin)
      (p' := uliftContinuousMap.{0, 1} p'Fin) (i' := uliftContinuousMap.{0, 1} q'Fin)
      spaces.{0} fun w ↦ congrArg ULift.up w.down.2)) :=
  isLeftAdjointableSquare_sheafDirectImage_pullbackSubtype pFin qFin pFin_proper

-- Direct `rTop` pullback square witness for the same non-embedding base map.
example :
    ∃ (sq : (Δ[1] : SSet.{2}) ⊗ Δ[1] ⟶ rTop.{0}),
      squareTopEdge sq =
        geometricMorphismEdge (sheafGeometricMorphism (uliftContinuousMap.{0, 1} q'Fin)) ∧
      squareLeftEdge sq =
        geometricMorphismEdge (sheafGeometricMorphism (uliftContinuousMap.{0, 1} p'Fin)) ∧
      squareRightEdge sq =
        geometricMorphismEdge (sheafGeometricMorphism (uliftContinuousMap.{0, 1} pFin)) ∧
      squareBottomEdge sq =
        geometricMorphismEdge (sheafGeometricMorphism (uliftContinuousMap.{0, 1} qFin)) ∧
      IsPullbackSquare sq := by
  have : T35Space (ULift.{1, 0} (Fin 3)) := Homeomorph.ulift.isEmbedding.t35Space
  refine exists_isPullbackSquare_sheafDirectImage_of_t35Space_small
    (isProperMap_uliftContinuousMap pFin_proper)
    (fun w ↦ congrArg ULift.up w.down.2) ?_ ?_
  · let eProd : ULift.{1, 0} (Fin 3) × ULift.{1, 0} (Fin 3) ≃ₜ Fin 3 × Fin 3 :=
      Homeomorph.prodCongr Homeomorph.ulift Homeomorph.ulift
    have hEq : (fun x' : ULift.{1, 0} X'Fin ↦
        (uliftContinuousMap.{0, 1} q'Fin x', uliftContinuousMap.{0, 1} p'Fin x')) =
        eProd.symm ∘ Subtype.val ∘ Homeomorph.ulift := rfl
    rw [hEq]
    exact eProd.symm.isEmbedding.comp
      (Topology.IsEmbedding.subtypeVal.comp Homeomorph.ulift.isEmbedding)
  · intro x y' hxy
    exact ⟨ULift.up ⟨(x.down, y'.down), congrArg ULift.down hxy⟩, rfl, rfl⟩

end FiniteNonEmbedding

/-! ### Positive Witness 2: Non-discrete connected interval `I × I → I, I → *` -/

section ConnectedInterval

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

-- Non-discrete connected compact Hausdorff spaces with `IsUniversallyClosed` (HTT Def 7.3.1.14).
example :
    ¬ Function.Injective qI ∧
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{0, 1} pI) (i := uliftContinuousMap.{0, 1} qI)
      (p' := uliftContinuousMap.{0, 1} p'I) (i' := uliftContinuousMap.{0, 1} q'I)
      spaces.{0} fun w ↦ congrArg ULift.up ((isPullback_topCat_data interval_isPullback).1 w.down))) :=
  ⟨qI_not_injective,
    isLeftAdjointableSquare_sheafDirectImage_of_isUniversallyClosed
      ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom pI)).2 pI_proper)
      interval_isPullback⟩

end ConnectedInterval

/-! ### Negative Control: Dropping properness on `p : ℕ ↪ OnePoint ℕ` breaks left adjointability -/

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

-- Every nonempty open subset of `OnePoint ℕ` meets `ℕ` (by `OnePoint.denseRange_coe`).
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

/-- **Negative control for HTT Corollary 7.3.1.18**: all four spaces are locally compact Hausdorff
and form a genuine pullback square in `TopCat`, yet `p : ℕ ↪ OnePoint ℕ` is not proper and the
sheaf direct-image square is NOT left adjointable. -/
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
  -- Step 1: `p_* F` is `(-1)`-truncated with empty support (`sectionSupport pF = ⊥`), so by
  -- `nonempty_iso_openSubterminal` it is isomorphic to `openSubterminal ⊥` on `OnePoint ℕ`.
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
  -- Step 2: `openSubterminal ⊥` maps to `q_* (openSubterminal ⊥)` in `Shv(OnePoint ℕ)`, hence
  -- by adjunction `q^* ⊣ q_*` we obtain a morphism `q^*(p_* F) ⟶ openSubterminal ⊥` in `Shv(*)`.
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
  -- Step 3: Composing with the inverse Beck–Chevalley isomorphism gives an edge
  -- `p'_*(q'^* F) ⟶ openSubterminal ⊥` in `Shv(*)`, which is impossible on global sections `⊤`:
  -- `(p'_*(q'^* F))(⊤) = (q'^* F)(⊥)` is final (nonempty), whereas `(openSubterminal ⊥)(⊤)` is empty.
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

-- Verify that the main public theorems infer cleanly at a symbolic universe `u` from a
-- separate normal `module`.
example {X' X Y' Y : Type u}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q)) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} p) (i := uliftContinuousMap.{u, u + 1} q)
      (p' := uliftContinuousMap.{u, u + 1} p') (i' := uliftContinuousMap.{u, u + 1} q')
      spaces.{u} fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down))) :=
  isLeftAdjointableSquare_sheafDirectImage_of_isPullback hp hPB

end SymbolicUniverse

end HigherToposTheoryExamples.ProperBaseChangeGeneral
