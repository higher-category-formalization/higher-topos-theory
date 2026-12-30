module

import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.ConnectiveObjects
import HigherToposTheory.Chapter6.GeometricMorphismTruncation
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.ClassicalProperBaseChangeWrappers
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
# Examples and Negative Control for Section 1 Proper Base Change Wrappers (HTT Remark 7.3.1.19, partial)

Exercises all four Deliverable 1 wrapper families of
`HigherToposTheory.Chapter7.ClassicalProperBaseChangeWrappers` on moving/non-trivial topological
pullbacks, plus a negative non-proper contrast and a symbolic-universe check:

1. **Positive witness 1 — non-injective proper map along a non-embedding base map (`Fin 3 → Bool`)**:
   - **Family (1) `u`-small `Type 1` `TopCat.IsPullback` forms** on `ULift.{1, 0}` spaces:
     invokes `unconditional_truncatedObjects_baseChange_of_isPullback_t35Space_small`,
     `unconditional_eilenbergMacLane_baseChange_of_isPullback_t35Space_small`,
     `unconditional_cohomology_baseChange_equiv_of_isPullback_t35Space_small`, and
     `unconditional_homotopySheaf_inverseImage_baseChange_of_isPullback_t35Space_small` (using a
     nontrivial degree-`0` skyscraper EM sheaf of `Bool` with two distinct global sections and a
     genuine `IsRelativeSphereHomotopyGroup` witness from
     `IsInfinityTopos.exists_isRelativeSphereHomotopyGroup`).
   - **Family (2) `IsUniversallyClosed` variants** (both `u`-small `Type 1` and `Type 0`):
     invokes all eight `*_of_isUniversallyClosed*` wrappers on the same non-embedding square.
   - **Family (3) `Type u` homotopy-sheaf form**:
     invokes `unconditional_homotopySheaf_inverseImage_baseChange` on the nontrivial skyscraper
     sheaf in every homotopy degree `m : ℕ`.
   - **Family (4) `PullbackSpace` truncated and homotopy-sheaf variants**:
     invokes `unconditional_pullbackSpace_truncatedObjects_baseChange` (for every `k : ℤ`) and
     `unconditional_pullbackSpace_homotopySheaf_inverseImage_baseChange` (for every `m : ℕ`).
2. **Positive witness 2 — connected compact Hausdorff interval square (`I × I → I`, `I → PUnit`)**:
   Exercises `unconditional_truncatedObjects_baseChange_of_isUniversallyClosed`,
   `unconditional_homotopySheaf_inverseImage_baseChange`,
   `unconditional_pullbackSpace_truncatedObjects_baseChange`, and
   `unconditional_pullbackSpace_homotopySheaf_inverseImage_baseChange` on a non-discrete connected
   moving topological pullback (`¬ Function.Injective qI`) with a nontrivial skyscraper sheaf.
3. **Negative control — non-proper open inclusion `ℕ ↪ OnePoint ℕ` pulled back at `∞`**:
   Proves `¬ IsUniversallyClosed (TopCat.ofHom negP)` and `¬ IsProperMap negP`, and shows that the
   spaces-valued direct-image square fails left adjointability even though all four spaces are
   locally compact Hausdorff and form a genuine `TopCat.IsPullback` square.
4. **Symbolic-universe downstream usability check**:
   Instantiates representative wrappers from all four families at a symbolic universe `u`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory
open HigherToposTheory.ClassicalProperBaseChangeBridge
open HigherToposTheory.ClassicalProperBaseChangeUnconditional
open HigherToposTheory.ClassicalProperBaseChangeWrappers
open HigherToposTheory.ProperBaseChangeGeneral
open HigherToposTheory.SpaceSheafSubterminalOpens
open HigherToposTheory.TopologicalProperMaps
open scoped Simplicial unitInterval

noncomputable section

namespace HigherToposTheoryExamples.ClassicalProperBaseChangeWrappers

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

/-- Canonical `0`-simplex of `∂Δ[m + 1]` at vertex `0`. -/
private def boundaryBaseVertex (m : ℕ) : (∂Δ[m + 1] : SSet.{1}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (0 : Fin (m + 2)), by
    rw [boundary_obj_eq_univ 0 (m + 1)]
    trivial⟩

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

private theorem pFin_universallyClosed : IsUniversallyClosed (TopCat.ofHom pFin) :=
  (isUniversallyClosed_iff_isProperMap (TopCat.ofHom pFin)).2 pFin_proper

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

-- Lifted `0`-small `Type 1` pullback square in `TopCat.{1}`.
private def pFinU : C(ULift.{1, 0} (Fin 3), ULift.{1, 0} Bool) := uliftContinuousMap.{0, 1} pFin
private def qFinU : C(ULift.{1, 0} (Fin 3), ULift.{1, 0} Bool) := uliftContinuousMap.{0, 1} qFin
private def q'FinU : C(ULift.{1, 0} X'Fin, ULift.{1, 0} (Fin 3)) := uliftContinuousMap.{0, 1} q'Fin
private def p'FinU : C(ULift.{1, 0} X'Fin, ULift.{1, 0} (Fin 3)) := uliftContinuousMap.{0, 1} p'Fin

private theorem pFinU_proper : IsProperMap pFinU := isProperMap_uliftContinuousMap pFin_proper

private theorem pFinU_universallyClosed : IsUniversallyClosed (TopCat.ofHom pFinU) :=
  (isUniversallyClosed_iff_isProperMap (TopCat.ofHom pFinU)).2 pFinU_proper

private theorem finU_isPullback :
    CategoryTheory.IsPullback (TopCat.ofHom q'FinU) (TopCat.ofHom p'FinU)
      (TopCat.ofHom pFinU) (TopCat.ofHom qFinU) := by
  have hW : TopCat.ofHom q'FinU ≫ TopCat.ofHom pFinU =
      TopCat.ofHom p'FinU ≫ TopCat.ofHom qFinU := by
    ext ⟨z⟩; exact z.2
  refine ⟨⟨hW⟩, ⟨PullbackCone.IsLimit.mk hW
    (fun s ↦ TopCat.ofHom ⟨fun a ↦ ULift.up ⟨((s.fst a).down, (s.snd a).down),
        congrArg ULift.down (congrArg (fun f : s.pt ⟶ TopCat.of (ULift.{1, 0} Bool) ↦ f a)
          s.condition)⟩,
      continuous_uliftUp.comp (Continuous.subtype_mk
        ((continuous_uliftDown.comp s.fst.hom.continuous).prodMk
          (continuous_uliftDown.comp s.snd.hom.continuous)) _)⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun s m hm₁ hm₂ ↦ ?_)⟩⟩
  ext a
  · exact congrArg Fin.val (congrArg ULift.down
      (congrArg (fun f : s.pt ⟶ TopCat.of (ULift.{1, 0} (Fin 3)) ↦ f a) hm₁))
  · exact congrArg Fin.val (congrArg ULift.down
      (congrArg (fun f : s.pt ⟶ TopCat.of (ULift.{1, 0} (Fin 3)) ↦ f a) hm₂))

-- Family (1) + Family (2) (small `Type 1` `TopCat.IsPullback` & `IsUniversallyClosed`):
-- truncated-sheaf base change for every `k : ℤ`.
example (k : ℤ) :
    ¬ Function.Injective pFin ∧
    ¬ Topology.IsEmbedding qFin ∧
    let hComm := (isPullback_topCat_data finU_isPullback).1
    let PX' := truncatedObjectProperty k (sheavesOfSpace (ULift.{1, 0} X'Fin) spaces.{0} : SSet.{1})
    let PX := truncatedObjectProperty k (sheavesOfSpace (ULift.{1, 0} (Fin 3)) spaces.{0} : SSet.{1})
    let PY' := truncatedObjectProperty k (sheavesOfSpace (ULift.{1, 0} (Fin 3)) spaces.{0} : SSet.{1})
    let PY := truncatedObjectProperty k (sheavesOfSpace (ULift.{1, 0} Bool) spaces.{0} : SSet.{1})
    let η := strictSquareIso (sheafDirectImage_square spaces.{0} hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage q'FinU spaces.{0}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q'FinU) k x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage pFinU spaces.{0}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism pFinU) k x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage p'FinU spaces.{0}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p'FinU) k x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory (sheafDirectImage qFinU spaces.{0}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism qFinU) k x.property)) := by
  have : T35Space (ULift.{1, 0} (Fin 3)) := Homeomorph.ulift.isEmbedding.t35Space
  have _h1 := unconditional_truncatedObjects_baseChange_of_isPullback_t35Space_small
    pFinU_proper finU_isPullback k
  have h2 := unconditional_truncatedObjects_baseChange_of_isUniversallyClosed_t35Space_small
    pFinU_universallyClosed finU_isPullback k
  exact ⟨pFin_not_injective, qFin_not_embedding, h2⟩

-- Family (2) (`Type 0` `IsUniversallyClosed`) and Family (4) (`PullbackSpace` truncated):
-- truncated-sheaf base change for every `k : ℤ`.
example (k : ℤ) :
    (let pu := uliftContinuousMap.{0, 1} pFin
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
             (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism qu) k x.property))) ∧
    (let pu := uliftContinuousMap.{0, 1} pFin
     let qu := uliftContinuousMap.{0, 1} qFin
     let p'u := uliftContinuousMap.{0, 1} (pullbackFst pFin qFin)
     let q'u := uliftContinuousMap.{0, 1} (pullbackSnd pFin qFin)
     let hComm : ∀ w : ULift.{1} (PullbackSpace pFin qFin), pu (q'u w) = qu (p'u w) :=
       fun w ↦ congrArg ULift.up (pullbackSpace_comm pFin qFin w.down)
     let PX' := truncatedObjectProperty k
       (sheavesOfSpace (ULift.{1} (PullbackSpace pFin qFin)) spaces.{0} : SSet.{1})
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
             (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism qu) k x.property))) :=
  ⟨unconditional_truncatedObjects_baseChange_of_isUniversallyClosed
      pFin_universallyClosed fin_isPullback k,
    unconditional_pullbackSpace_truncatedObjects_baseChange pFin qFin pFin_proper k⟩

-- All four families on a nontrivial degree-0 Eilenberg–MacLane skyscraper sheaf of `Bool` with two
-- distinct global sections, plus genuine `IsRelativeSphereHomotopyGroup` witnesses in every degree
-- `m : ℕ`: exercises EM, cohomology, and homotopy-sheaf wrappers across small `TopCat.IsPullback`,
-- `IsUniversallyClosed` (small & `Type 0`), `Type 0` homotopy-sheaf, and `PullbackSpace`
-- homotopy-sheaf.
example (m : ℕ) :
    ∃ (K : (sheavesOfSpace (ULift.{1} (Fin 3)) spaces.{0} : SSet.{1}) _⦋0⦌)
      (s : Edge (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))) K),
      IsEilenbergMacLaneObject 0 (arrowVertexOfEdge s) ∧
      (∃ a b : (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))) ⟶
          HomotopyCategory.mk K), a ≠ b) ∧
      IsEilenbergMacLaneObject 0 (arrowVertexOfEdge (s.map (sheafPullback q'FinU))) ∧
      Nonempty (
        (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))) ⟶
          HomotopyCategory.mk
            ((sheafPullback qFinU).app (op ⦋0⦌)
              ((sheafDirectImage pFinU spaces.{0}).app (op ⦋0⦌) K))) ≃
        (HomotopyCategory.mk (openSubterminal (⊤ : Opens (ULift.{1} X'Fin))) ⟶
          HomotopyCategory.mk ((sheafPullback q'FinU).app (op ⦋0⦌) K))) ∧
      ∃ (u : (simplicialOvercategory
          (SSet.const ((sheafDirectImage pFinU spaces.{0}).app (op ⦋0⦌)
            (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3))))) :
            (Δ[0] : SSet.{1}) ⟶ (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}))) _⦋0⦌)
        (b : Edge (overcategoryVertex (Edge.id ((sheafDirectImage pFinU spaces.{0}).app (op ⦋0⦌)
          (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3))))))) u),
        IsRelativeSphereHomotopyGroup
          ((s.map (sheafDirectImage pFinU spaces.{0})).map (sheafPullback qFinU)) m
          (boundaryBaseVertex m)
          ((b.map (pointSliceMap (sheafPullback qFinU)
            ((sheafDirectImage pFinU spaces.{0}).app (op ⦋0⦌)
              (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3))))))).ofEq
            (pointSliceMap_id (sheafPullback qFinU)
              ((sheafDirectImage pFinU spaces.{0}).app (op ⦋0⦌)
                (openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))))) rfl) := by
  have : T35Space (ULift.{1, 0} (Fin 3)) := Homeomorph.ulift.isEmbedding.t35Space
  let x₀ : ULift.{1} (Fin 3) := ULift.up 2
  let t := openSubterminal (⊤ : Opens (ULift.{1} (Fin 3)))
  let K := skyscraperSheaf x₀ Bool
  obtain ⟨sF, hsF⟩ := exists_edge_skyscraperSheaf t x₀ Bool
    (fun _ _ _ ↦ false) (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨sT, hsT⟩ := exists_edge_skyscraperSheaf t x₀ Bool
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
  obtain ⟨adjQ⟩ := (sheafPullback_isLeftAdjoint qFinU).nonempty_adjunction
  obtain ⟨adjQ'⟩ := (sheafPullback_isLeftAdjoint q'FinU).nonempty_adjunction
  obtain ⟨adjP'⟩ := (sheafPullback_isLeftAdjoint p'FinU).nonempty_adjunction
  obtain ⟨adjSnd⟩ :=
    (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} (pullbackSnd pFin qFin))).nonempty_adjunction
  obtain ⟨u, b, hb⟩ := (isInfinityTopos_sheavesOfSpace (ULift.{1} Bool)).exists_isRelativeSphereHomotopyGroup
    (sF.map (sheafDirectImage pFinU spaces.{0})) m (boundaryBaseVertex m)
  -- Family (1): small `TopCat.IsPullback` EM, cohomology, homotopy-sheaf.
  have hEM1 := unconditional_eilenbergMacLane_baseChange_of_isPullback_t35Space_small
    pFinU_proper finU_isPullback adjQ adjQ' hEM
  let eCoh1 := unconditional_cohomology_baseChange_equiv_of_isPullback_t35Space_small
    pFinU_proper finU_isPullback adjQ adjQ' adjP'
    isFinal_openSubterminal_top isFinal_openSubterminal_top K
  have hHS1 := unconditional_homotopySheaf_inverseImage_baseChange_of_isPullback_t35Space_small
    pFinU_proper finU_isPullback adjQ adjQ' sF m hb
  -- Family (2): `IsUniversallyClosed` EM, cohomology, homotopy-sheaf (small and `Type 0`).
  have _hEM2s := unconditional_eilenbergMacLane_baseChange_of_isUniversallyClosed_t35Space_small
    pFinU_universallyClosed finU_isPullback adjQ adjQ' hEM
  let _eCoh2s := unconditional_cohomology_baseChange_equiv_of_isUniversallyClosed_t35Space_small
    pFinU_universallyClosed finU_isPullback adjQ adjQ' adjP'
    isFinal_openSubterminal_top isFinal_openSubterminal_top K
  have _hHS2s := unconditional_homotopySheaf_inverseImage_baseChange_of_isUniversallyClosed_t35Space_small
    pFinU_universallyClosed finU_isPullback adjQ adjQ' sF m hb
  have _hEM2 := unconditional_eilenbergMacLane_baseChange_of_isUniversallyClosed
    pFin_universallyClosed fin_isPullback adjQ adjQ' hEM
  let _eCoh2 := unconditional_cohomology_baseChange_equiv_of_isUniversallyClosed
    pFin_universallyClosed fin_isPullback adjQ adjQ' adjP'
    isFinal_openSubterminal_top isFinal_openSubterminal_top K
  have _hHS2 := unconditional_homotopySheaf_inverseImage_baseChange_of_isUniversallyClosed
    pFin_universallyClosed fin_isPullback adjQ adjQ' sF m hb
  -- Family (3): `Type 0` homotopy-sheaf form.
  have _hHS3 := unconditional_homotopySheaf_inverseImage_baseChange
    pFin_proper fin_isPullback adjQ adjQ' sF m hb
  -- Family (4): `PullbackSpace` homotopy-sheaf form.
  have _hHS4 := unconditional_pullbackSpace_homotopySheaf_inverseImage_baseChange
    pFin qFin pFin_proper adjQ adjSnd sF m hb
  exact ⟨K, sF, hEM, ⟨homMk sF, homMk sT, hne⟩, hEM1.1, ⟨eCoh1⟩, u, b, hHS1.1⟩

end FiniteNonEmbedding

/-! ### Positive Witness 2: Connected compact Hausdorff interval pullback (`I × I → I, I → PUnit`) -/

section ConnectedInterval

private def pI : C(I, PUnit.{1}) := ContinuousMap.const I PUnit.unit
private def qI : C(I, PUnit.{1}) := ContinuousMap.const I PUnit.unit
private def q'I : C(I × I, I) := ContinuousMap.fst
private def p'I : C(I × I, I) := ContinuousMap.snd

private theorem pI_proper : IsProperMap pI := pI.continuous.isProperMap

private theorem pI_universallyClosed : IsUniversallyClosed (TopCat.ofHom pI) :=
  (isUniversallyClosed_iff_isProperMap (TopCat.ofHom pI)).2 pI_proper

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

-- Non-discrete connected interval witness exercising `IsUniversallyClosed`, `Type 0` homotopy-sheaf,
-- and `PullbackSpace` truncated + homotopy-sheaf wrappers on a moving topological pullback.
example (k : ℤ) (m : ℕ) :
    ¬ Function.Injective qI ∧
    (let pu := uliftContinuousMap.{0, 1} pI
     let qu := uliftContinuousMap.{0, 1} qI
     let p'u := uliftContinuousMap.{0, 1} (pullbackFst pI qI)
     let q'u := uliftContinuousMap.{0, 1} (pullbackSnd pI qI)
     let hComm : ∀ w : ULift.{1} (PullbackSpace pI qI), pu (q'u w) = qu (p'u w) :=
       fun w ↦ congrArg ULift.up (pullbackSpace_comm pI qI w.down)
     let PX' := truncatedObjectProperty k
       (sheavesOfSpace (ULift.{1} (PullbackSpace pI qI)) spaces.{0} : SSet.{1})
     let PX := truncatedObjectProperty k (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1})
     let PY' := truncatedObjectProperty k (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1})
     let PY := truncatedObjectProperty k (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1})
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
             (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism qu) k x.property))) ∧
    ∃ (K : (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1}) _⦋0⦌)
      (s : Edge (openSubterminal (⊤ : Opens (ULift.{1} I))) K)
      (u : (simplicialOvercategory
          (SSet.const ((sheafDirectImage (uliftContinuousMap.{0, 1} pI) spaces.{0}).app (op ⦋0⦌)
            (openSubterminal (⊤ : Opens (ULift.{1} I)))) :
            (Δ[0] : SSet.{1}) ⟶ (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1}))) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id
          ((sheafDirectImage (uliftContinuousMap.{0, 1} pI) spaces.{0}).app (op ⦋0⦌)
            (openSubterminal (⊤ : Opens (ULift.{1} I)))))) u),
      IsRelativeSphereHomotopyGroup
        ((s.map (sheafDirectImage (uliftContinuousMap.{0, 1} pI) spaces.{0})).map
          (sheafPullback (uliftContinuousMap.{0, 1} qI))) m
        (boundaryBaseVertex m)
        ((b.map (pointSliceMap (sheafPullback (uliftContinuousMap.{0, 1} qI))
          ((sheafDirectImage (uliftContinuousMap.{0, 1} pI) spaces.{0}).app (op ⦋0⦌)
            (openSubterminal (⊤ : Opens (ULift.{1} I)))))).ofEq
          (pointSliceMap_id (sheafPullback (uliftContinuousMap.{0, 1} qI))
            ((sheafDirectImage (uliftContinuousMap.{0, 1} pI) spaces.{0}).app (op ⦋0⦌)
              (openSubterminal (⊤ : Opens (ULift.{1} I))))) rfl) := by
  have _hTruncUC := unconditional_truncatedObjects_baseChange_of_isUniversallyClosed
    pI_universallyClosed interval_isPullback k
  let t := openSubterminal (⊤ : Opens (ULift.{1} I))
  let K := skyscraperSheaf (ULift.up (0 : I)) Bool
  obtain ⟨s, -⟩ := exists_edge_skyscraperSheaf t (ULift.up (0 : I)) Bool
    (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨adjQ⟩ := (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} qI)).nonempty_adjunction
  obtain ⟨adjQ'⟩ := (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} q'I)).nonempty_adjunction
  obtain ⟨adjSnd⟩ :=
    (sheafPullback_isLeftAdjoint (uliftContinuousMap.{0, 1} (pullbackSnd pI qI))).nonempty_adjunction
  obtain ⟨u, b, hb⟩ :=
    (isInfinityTopos_sheavesOfSpace (ULift.{1} PUnit.{1})).exists_isRelativeSphereHomotopyGroup
      (s.map (sheafDirectImage (uliftContinuousMap.{0, 1} pI) spaces.{0})) m (boundaryBaseVertex m)
  have _hHS := unconditional_homotopySheaf_inverseImage_baseChange
    pI_proper interval_isPullback adjQ adjQ' s m hb
  have hHSPB := unconditional_pullbackSpace_homotopySheaf_inverseImage_baseChange
    pI qI pI_proper adjQ adjSnd s m hb
  exact ⟨qI_not_injective,
    unconditional_pullbackSpace_truncatedObjects_baseChange pI qI pI_proper k,
    K, s, u, b, hHSPB.1⟩

end ConnectedInterval

/-! ### Negative Control: Non-proper open inclusion `ℕ ↪ OnePoint ℕ` pulled back at `∞` -/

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

private theorem negP_not_universallyClosed : ¬ IsUniversallyClosed (TopCat.ofHom negP) :=
  fun h ↦ negP_not_proper ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom negP)).1 h)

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

/-- **Negative control**: dropping properness / universal closedness breaks proper base change even
when all four spaces are locally compact Hausdorff and form a genuine `TopCat.IsPullback` square. -/
example :
    LocallyCompactSpace PEmpty.{1} ∧ T2Space PEmpty.{1} ∧
    LocallyCompactSpace ℕ ∧ T2Space ℕ ∧
    LocallyCompactSpace PUnit.{1} ∧ T2Space PUnit.{1} ∧
    LocallyCompactSpace (OnePoint ℕ) ∧ T2Space (OnePoint ℕ) ∧
    Nonempty (CategoryTheory.IsPullback (TopCat.ofHom negQ') (TopCat.ofHom negP')
      (TopCat.ofHom negP) (TopCat.ofHom negQ)) ∧
    ¬ IsProperMap negP ∧
    ¬ IsUniversallyClosed (TopCat.ofHom negP) ∧
    ¬ IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{0, 1} negP) (i := uliftContinuousMap.{0, 1} negQ)
      (p' := uliftContinuousMap.{0, 1} negP') (i' := uliftContinuousMap.{0, 1} negQ')
      spaces.{0} fun w ↦ congrArg ULift.up (neg_comm w.down))) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ⟨neg_isPullback⟩,
    negP_not_proper, negP_not_universallyClosed, ?_⟩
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

/-! ### Symbolic-Universe Downstream Usability Check -/

section SymbolicUniverse

universe u

example {X' X Y' Y : Type (u + 1)}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y] [T35Space X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (k : ℤ) :=
  unconditional_truncatedObjects_baseChange_of_isUniversallyClosed_t35Space_small hp hPB k

example {X' X Y' Y : Type u}
    [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (k : ℤ) :=
  unconditional_truncatedObjects_baseChange_of_isUniversallyClosed hp hPB k

example {X Y' Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X]
    (p : C(X, Y)) (q : C(Y', Y)) (hp : IsProperMap p) (k : ℤ) :=
  unconditional_pullbackSpace_truncatedObjects_baseChange p q hp k

end SymbolicUniverse

end HigherToposTheoryExamples.ClassicalProperBaseChangeWrappers
