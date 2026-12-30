module

public import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
public import HigherToposTheory.Chapter6.LocalicPresheafCharacterization
public import HigherToposTheory.Chapter7.CellLikeSliceShapeEquivalence
public import HigherToposTheory.Chapter7.ClosedSubtoposLocalization
public import HigherToposTheory.Chapter7.InverseImageSheaves

import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.FullSubcategoryBoundarySections
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherToposTheory.Chapter5.ColimitDiagramRestriction
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter5.PrintedPresheafDensity
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedPresheaves
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.InfinityToposDescent
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.TopologicalLocalizations
import HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback.LocalicRepresentability
import HigherToposTheory.Chapter7.ProperFilteredColimits
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.InitialObjects
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout

/-!
# Cell-like proper morphisms via slice shape equivalences: arbitrary-base converse (HTT Remark 7.3.6.7)

This module advances the converse of
[HTT Remark 7.3.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=801)
(April 9, 2017 IAS edition, printed p. 783, PDF p. 801) beyond bases with enough points and
beyond hypercomplete bases.

## Mathematical summary

For a proper geometric morphism `p_* : X ⟶ Y` of ∞-topoi, `CellLikeSliceShapeEquivalence`
proves that the slice shape-equivalence condition (`∀ U, X_{/p^* U} ⟶ Y_{/U}` is a shape
equivalence) is equivalent to invertibility of the adjunction unit `η_p : F ⟶ p_* p^* F` on
all constant sheaves `F = q^* K`, and is stable under pullback along any geometric morphism
`g : Y' ⟶ Y`.

Here we prove:
1. **Open–closed recollement conservativity (all ∞-topoi, no hypercompleteness):** for every
   `(-1)`-truncated (subterminal) object `U` of an ∞-topos `Y`, the open slice morphism
   `π_U : Y_{/U} ⟶ Y` and the closed complement immersion `i_U : Y \ U ⟶ Y` have jointly
   conservative inverse images, sending `U` to a final object and an initial object respectively.
2. **Finite subterminal stratification and constant-sheaf reduction:** for any finite family of
   subterminal objects of `Y`, iterating open–closed recollement produces a finite jointly
   conservative family of geometric morphisms `h_i : Z_i ⟶ Y` sending each subterminal in the
   family to either an initial or a final object. Any colimit of a diagram landing in initial and
   final objects of an ∞-topos `Z` is isomorphic to a constant sheaf `q_Z^* M`.
3. **Unit invertibility on finite colimits of subterminals (unconditional, no filtered colimits):**
   for any proper geometric morphism `p : X ⟶ Y` satisfying the slice shape-equivalence condition
   (over an arbitrary ∞-topos `Y`), the adjunction unit `η_p(F) : F ⟶ p_* p^* F` is an
   equivalence on every colimit `F` of a diagram of `(-1)`-truncated objects with finitely many
   vertices (in particular on every `(-1)`-truncated object `U` of `Y`).
4. **Unconditional filtered-colimit extension to arbitrary small colimits of subterminals:**
   combining proper filtered-colimit preservation
   (`ProperFilteredColimits.isKappaContinuousOfSize_of_isProperGeometricMorphism`, HTT Remark
   7.3.1.5) with decomposing a small diagram `K` into the filtered poset of its finite subcomplexes
   (`SmallSubcomplex K ℵ₀`, HTT Corollaries 4.2.3.10–4.2.3.11) shows unconditionally that `η_p(F)`
   is an equivalence on every small colimit `F` of `(-1)`-truncated objects of `Y`.
5. **Unconditional converse theorems beyond hypercompleteness and enough points:**
   - Every ∞-topos `Y` in which every object is a small colimit of `(-1)`-truncated objects
     satisfies the full biconditional of HTT Remark 7.3.6.7 (including colimit-generating sets `A`),
     with no external filtered-colimit hypothesis.
   - Every `0`-localic ∞-topos (`IsLocalic.{u, u + 1} 0 Y`) — including all pointless locales and
     all non-hypercomplete `0`-localic ∞-topoi — satisfies the full biconditional unconditionally.
   - Every topological sheaf ∞-topos `Shv(T)` (`{T : Type (u + 1)} [TopologicalSpace T] [Small.{u} T]`)
     satisfies the full biconditional unconditionally with NO separation, paracompactness,
     covering-dimension, enough-points, or hypercompleteness hypotheses on `T`.
   - Every ∞-topos `Y` covered by a jointly conservative family of geometric morphisms from
     subterminal-generated ∞-topoi satisfies the converse unconditionally (strictly generalizing
     `CellLikeSliceShapeEquivalence.isToposCellLike_of_forall_isShapeEquivalence_slice_of_jointlyConservative`,
     covering non-localic non-hypercomplete bases such as `Fun(K, Shv(T))`).
6. **Effective-epimorphism slice conservativity and locally constant / locally subterminal
   descent (all ∞-topoi, unconditional):**
   - For any effective epimorphism `U ⟶ t` to a final object `t` of an ∞-topos `Y`, the étale
     slice pullback `π_U^* : Y ⟶ Y_{/U}` is conservative
     (`isIso_of_isIso_sliceInverseImage_of_isEffectiveEpimorphism`).
   - Consequently, over any ∞-topos `Y`, the unit `η_p` of a proper geometric morphism with
     slice shape equivalences is unconditionally invertible on every locally constant object
     (`isIso_unit_of_locally_constant`) and every locally subterminal-generated object
     (`isIso_unit_of_locally_subterminal_colimit`), and `p` is unconditionally cell-like whenever
     `Y` admits an effective epimorphism `U ⟶ t` with `Y_{/U}` subterminal-generated
     (`isToposCellLike_of_forall_isShapeEquivalence_slice_of_effectiveEpi_subterminal`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeProperMorphisms
open HigherToposTheory.CellLikeSliceShapeEquivalence
open HigherToposTheory.ClosedComplementLocality
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ClosedSubtoposLocalization
open HigherToposTheory.DiagramDecomposition
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.SaturatedPushoutSquares
open HigherToposTheory.SliceClassification
open HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial arrowEndpoint boundaryFirstVertex boundaryLastVertex
    exists_edge_of_homotopyCategory_hom isInitial_iff_boundary leftMappingSpace
    leftMappingSpaceOpIso simplicialJoinCutTerms simplicialJoinDegreeEquiv
    simplicialJoinDegreeEquiv_map simplicialJoinDegreeEquiv_mk
    simplicialJoin_map_mem_range_iff simplicialJoin_map_mono
    simplicialJoin_subcomplex_isPushout toKanHomotopyCategory)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk homMk_id)
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct Cardinal

universe u

namespace HigherToposTheory.CellLikeArbitraryBaseConverse

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Open–Closed Recollement Joint Conservativity -/

section OpenClosedRecollement

variable {X : SSet.{u + 1}}

private abbrev arr {x y : X _⦋0⦌} (e : Edge x y) : (Δ[1] : SSet.{u + 1}) ⟶ X :=
  SSet.yonedaEquiv.symm e.edge

private theorem mem_of_eq {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} {f g : (Δ[1] : SSet.{u + 1}) ⟶ X}
    (h : f = g) (hg : g ∈ S) : f ∈ S :=
  h ▸ hg

private theorem exists_edge (f : (Δ[1] : SSet.{u + 1}) ⟶ X) :
    ∃ (x y : X _⦋0⦌) (e : Edge x y), arr e = f :=
  ⟨_, _, Edge.mk' (SSet.yonedaEquiv f), Equiv.symm_apply_apply _ f⟩

private theorem eq_of_arr_eq {x y x' y' : X _⦋0⦌} {e : Edge x y} {e' : Edge x' y'}
    (h : arr e = arr e') : x = x' ∧ y = y' ∧ HEq e e' := by
  have h' : e.edge = e'.edge := SSet.yonedaEquiv.symm.injective h
  obtain rfl : x = x' := by rw [← e.src_eq, h', e'.src_eq]
  obtain rfl : y = y' := by rw [← e.tgt_eq, h', e'.tgt_eq]
  exact ⟨rfl, rfl, heq_of_eq (Edge.ext h')⟩

private theorem arr_app_one {a b : X _⦋0⦌} (e : Edge a b) :
    (arr e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
  have h := congrArg SSet.yonedaEquiv ((stdSimplex.δ_comp_yonedaEquiv_symm
    e.edge (0 : Fin 2)).trans (congrArg SSet.yonedaEquiv.symm e.tgt_eq))
  rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h

private theorem arr_app_zero {a b : X _⦋0⦌} (e : Edge a b) :
    (arr e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
  have h := congrArg SSet.yonedaEquiv ((stdSimplex.δ_comp_yonedaEquiv_symm
    e.edge (1 : Fin 2)).trans (congrArg SSet.yonedaEquiv.symm e.src_eq))
  rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] at h

private theorem exists_isSquareWithSides (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) :
    ∃ (x a b c : X _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (ac : Edge a c) (bc : Edge b c),
      IsSquareWithSides s xa xb ac bc := by
  have ends {x y : X _⦋0⦌} (e : Edge x y) (f : (Δ[1] : SSet.{u + 1}) ⟶ X) (h : arr e = f) :
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    subst h
    exact ⟨arr_app_zero e, arr_app_one e⟩
  obtain ⟨x, a, xa, hxa⟩ := exists_edge (arrowSquareHorizontal 0 ≫ s)
  obtain ⟨x', b, xb, hxb⟩ := exists_edge (arrowSquareVertical 0 ≫ s)
  obtain ⟨a', c, ac, hac⟩ := exists_edge (arrowSquareVertical 1 ≫ s)
  obtain ⟨b', c', bc, hbc⟩ := exists_edge (arrowSquareHorizontal 1 ≫ s)
  obtain rfl : x = x' := (ends xa _ hxa).1.symm.trans (ends xb _ hxb).1
  obtain rfl : a = a' := (ends xa _ hxa).2.symm.trans (ends ac _ hac).1
  obtain rfl : b = b' := (ends xb _ hxb).2.symm.trans (ends bc _ hbc).1
  obtain rfl : c = c' := (ends ac _ hac).2.symm.trans (ends bc _ hbc).2
  exact ⟨x, a, b, c, xa, xb, ac, bc, hxa, hxb, hac, hbc⟩

private theorem sides_uncurry (F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (i : Fin 2) :
    arrowSquareHorizontal i ≫ uncurry F =
        arrowVertexEquiv X (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) ∧
      arrowSquareVertical i ≫ uncurry F = F ≫ arrowEndpoint X i := by
  constructor
  · change _ = edgeOfArrowVertex (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))
    have hconst : SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
        SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ F := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    unfold edgeOfArrowVertex
    rw [hconst, uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, SSet.comp_const]
    rfl
  · rw [← curry_uncurry F, LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry]
    rfl

private theorem arrowEndpoint_symm_arr {a b : X _⦋0⦌} (e : Edge a b) :
    (arrowEndpoint X 0).app (op ⦋0⦌) ((arrowVertexEquiv X).symm (arr e)) = a ∧
      (arrowEndpoint X 1).app (op ⦋0⦌) ((arrowVertexEquiv X).symm (arr e)) = b := by
  let v := (arrowVertexEquiv X).symm (arr e)
  have h : (arrowVertexEdge v).edge = e.edge := by
    change SSet.yonedaEquiv (arrowVertexEquiv X ((arrowVertexEquiv X).symm (arr e))) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨by rw [← (arrowVertexEdge v).src_eq, h, e.src_eq],
    by rw [← (arrowVertexEdge v).tgt_eq, h, e.tgt_eq]⟩

private theorem isEquivalenceEdge_arr_iff {Y : SSet.{u + 1}} [Y.Quasicategory]
    (F : X ⟶ Y) {x y : X _⦋0⦌} (e : Edge x y) :
    IsEquivalenceEdge (arr e ≫ F) ↔ IsIso (homMk (e.map F)) := by
  have h : (Edge.mk' (SSet.yonedaEquiv (arr e ≫ F))).edge = (e.map F).edge := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [IsEquivalenceEdge, isIso_homMk_iff_nonempty_invStruct, isIso_homMk_iff_nonempty_invStruct]
  exact ⟨fun ⟨i⟩ ↦ ⟨i.ofEq h⟩, fun ⟨i⟩ ↦ ⟨i.ofEq h.symm⟩⟩

private theorem exists_triangle [X.Quasicategory] {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (h : homMk e ≫ homMk f = homMk g) :
    ∃ t : (Δ[2] : SSet.{u + 1}) ⟶ X,
      stdSimplex.δ 2 ≫ t = arr e ∧ stdSimplex.δ 0 ≫ t = arr f ∧ stdSimplex.δ 1 ≫ t = arr g := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
  refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]

private theorem mem_comp [X.Quasicategory] {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : IsStronglySaturated.{u + 1, u} S) {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (h : homMk e ≫ homMk f = homMk g) (he : arr e ∈ S) (hf : arr f ∈ S) :
    arr g ∈ S := by
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle h
  rw [← h₁]
  exact (hS.twoOfThree t).1 (h₂ ▸ he) (h₀ ▸ hf)

private theorem mem_right [X.Quasicategory] {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : IsStronglySaturated.{u + 1, u} S) {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (h : homMk e ≫ homMk f = homMk g) (he : arr e ∈ S) (hg : arr g ∈ S) :
    arr f ∈ S := by
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle h
  rw [← h₀]
  exact (hS.twoOfThree t).2.1 (h₂ ▸ he) (h₁ ▸ hg)

private theorem isWeaklyContractible_of_trivialKan_terminal {A : SSet.{u + 1}}
    (h : trivialKanFibrations (terminal.from A)) : IsWeaklyContractible A := by
  let e := terminalIsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀.{u + 1})
  change simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from A)
  rw [show stdSimplex.isTerminalObj₀.from A = terminal.from A ≫ e.hom from
    stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations h)
    (simplicialGeometricWeakEquivalences.of_isIso _)

private theorem trivialKan_terminal_of_kan_isWeaklyContractible {A : SSet.{u + 1}}
    [A.KanComplex] (h : IsWeaklyContractible A) :
    trivialKanFibrations (terminal.from A) := by
  have h0 : trivialKanFibrations (stdSimplex.isTerminalObj₀.from A) :=
    (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex A).2 h
  let e := terminalIsTerminal.uniqueUpToIso (stdSimplex.isTerminalObj₀.{u + 1})
  let a : Arrow.mk (terminal.from A) ≅ Arrow.mk (stdSimplex.isTerminalObj₀.from A) :=
    Arrow.isoMk (Iso.refl A) e (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (trivialKanFibrations.arrow_mk_iso_iff a).2 h0

private theorem isWeaklyContractible_rightMappingSpace_op_iff_left [X.Quasicategory]
    (x y : X _⦋0⦌) :
    IsWeaklyContractible (LeanFormalizations.Quasicategories.rightMappingSpace
        (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) ↔
      IsWeaklyContractible (leftMappingSpace x y) := by
  let e2 := leftMappingSpaceOpIso x y
  have h2 := isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso e2.hom)
  exact h2.symm.trans (isWeaklyContractible_op_iff (leftMappingSpace x y))

private theorem isWeaklyContractible_iff_of_homotopyIso {A B : SSet.{u + 1}}
    (f : A ⟶ B) (hf : IsIso (toKanHomotopyCategory.map f)) :
    IsWeaklyContractible A ↔ IsWeaklyContractible B := by
  have h1 : IsWeaklyContractible A ↔
      IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from A)) :=
    isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map A
  have h2 : IsWeaklyContractible B ↔
      IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from B)) :=
    isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map B
  rw [h1, h2]
  have hcomp : toKanHomotopyCategory.map f ≫
      toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from B) =
      toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from A) := by
    rw [← Functor.map_comp]
    exact congrArg toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [← hcomp]
  exact isIso_comp_left_iff _ _

private theorem isWeaklyContractible_leftMappingSpace_adj_iff
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    (c : C _⦋0⦌) (d : D _⦋0⦌) :
    IsWeaklyContractible (leftMappingSpace c (g.app (op ⦋0⦌) d)) ↔
      IsWeaklyContractible (leftMappingSpace (f.app (op ⦋0⦌) c) d) := by
  let _ := hη c d
  have h := isWeaklyContractible_iff_of_homotopyIso (η.mappingSpaceComparison c d) inferInstance
  exact (isWeaklyContractible_rightMappingSpace_op_iff_left c (g.app (op ⦋0⦌) d)).symm.trans
    (h.symm.trans (isWeaklyContractible_rightMappingSpace_op_iff_left (f.app (op ⦋0⦌) c) d))

private theorem isFinal_iff_forall_isWeaklyContractible [X.Quasicategory] (x : X _⦋0⦌) :
    IsFinal X x ↔ ∀ z : X _⦋0⦌, IsWeaklyContractible (leftMappingSpace z x) := by
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  refine forall_congr' fun z ↦ ?_
  rw [isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace]
  let e : Arrow.mk (terminal.from (rightMappingSpace z x)) ≅
      Arrow.mk (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace z x)) :=
    Arrow.isoMk (rightMappingSpaceIso z x) (Iso.refl _) (terminalIsTerminal.hom_ext _ _)
  rw [trivialKanFibrations.arrow_mk_iso_iff e]
  let : (LeanFormalizations.Quasicategories.rightMappingSpace z x).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z x
  exact ⟨isWeaklyContractible_of_trivialKan_terminal,
    trivialKan_terminal_of_kan_isWeaklyContractible⟩

private theorem isIso_homMk_of_isFinal {C : SSet.{u + 1}} [C.Quasicategory] {a b : C _⦋0⦌}
    (ha : IsFinal C a) (hb : IsFinal C b) (e : Edge a b) : IsIso (homMk e) := by
  obtain ⟨ha'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ha).isTerminal_homotopyCategory
  obtain ⟨hb'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hb).isTerminal_homotopyCategory
  exact ⟨ha'.from _, ha'.hom_ext _ _, hb'.hom_ext _ _⟩

private theorem isInitial_map_of_isLeftAdjoint {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint f g) {x : C _⦋0⦌} (hx : IsInitial C x) :
    IsInitial D (f.app (op ⦋0⦌) x) := by
  let c : simplicialRightCone (⊥_ SSet.{u + 1}) ⟶ C := SSet.const x
  have hapex : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫ c) = x := by
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u + 1})) c).2
      (hapex.symm ▸ hx)
  have hfc := adj.isColimitDiagram_comp c hc
  have hapex' : SSet.yonedaEquiv
      (simplicialJoinInr (⊥_ SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫ c ≫ f) =
      f.app (op ⦋0⦌) x := by
    rw [← Category.assoc, SSet.comp_const, SSet.const_comp, SSet.yonedaEquiv_const]
  exact hapex' ▸ (isColimitDiagram_iff_isInitial_of_isInitial
    (initialIsInitial (C := SSet.{u + 1})) (c ≫ f)).1 hfc

private theorem isTrivialOn_self_of_subterminal [X.Quasicategory] {U : X _⦋0⦌}
    (hU : IsTruncatedObject (-1) U) : isTrivialOn X U (HomotopyCategory.mk U) := by
  change isTrivialOn X U (HomotopyCategory.objEquiv.symm U)
  rw [ClosedComplementSubtopos.isTrivialOn_iff_exists_originalProductCone]
  exact HigherToposTheory.isTrivialOn_iff_exists_originalProductCone.1
    ((HigherToposTheory.isTrivialOn_iff_of_subterminal hU).2 ⟨𝟙 _⟩)

private theorem isTrivialOn_iff_isFinal_slice [X.Quasicategory] {U : X _⦋0⦌}
    {r : X ⟶ sliceOver U} (hadj : IsQuasicategoryLeftAdjoint (sliceProj U) r) (z : X _⦋0⦌) :
    isTrivialOn X U (HomotopyCategory.mk z) ↔ IsFinal (sliceOver U) (r.app (op ⦋0⦌) z) := by
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hadj
  rw [isFinal_iff_forall_isWeaklyContractible]
  constructor
  · intro h a
    exact (isWeaklyContractible_leftMappingSpace_adj_iff η hη a z).2 (h _ ⟨structEdge U a⟩)
  · rintro h V ⟨e⟩
    have h' := (isWeaklyContractible_leftMappingSpace_adj_iff η hη
      (overcategoryVertex e) z).1 (h _)
    rwa [simplicialOvercategoryProjection_overcategoryVertex] at h'

/-- If `U` is `(-1)`-truncated in an ∞-topos `X`, then `π_U^* U` is final in `X_{/U}`. -/
theorem isFinal_sliceInverseImage_of_isTruncatedObject
    (hX : IsInfinityTopos.{u, u + 1} X) {U : X _⦋0⦌}
    (hU : IsTruncatedObject (-1) U)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage) :
    IsFinal (sliceOver U) (π_U.inverseImage.app (op ⦋0⦌) U) := by
  let : X.Quasicategory := hX.quasicategory
  exact (isTrivialOn_iff_isFinal_slice hπ_U U).1 (isTrivialOn_self_of_subterminal hU)

private theorem small_initial_sset : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun k ↦ by
  let f := initialIsInitial.to ((SimplicialObject.const (Type (u + 1))).obj PEmpty)
  let g : (⊥_ SSet.{u + 1}).obj k → PEmpty.{u + 1} := fun x ↦ (f.app k x).elim
  exact small_of_injective (f := g) (fun x ↦ (f.app k x).elim)

/-- For any object `U` of an ∞-topos `X`, the closed complement inverse image `i_U^* : X ⟶ X \ U`
sends `U` to an initial object of `X \ U`. -/
theorem isInitial_closedSubtoposInverseImage
    (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌)
    {L : X ⟶ (closedSubtopos X U : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (closedSubtopos X U).ι) :
    IsInitial (closedSubtopos X U : SSet.{u + 1}) (L.app (op ⦋0⦌) U) := by
  let : X.Quasicategory := hX.quasicategory
  have : (closedSubtopos X U : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := small_initial_sset
  exact (range_le_closedSubtopos_iff_isInitial
    ((isInfinityTopos_closedSubtopos hX U).hasSmallUniversalColimits_anyUniverse _) U hL).1
    (by
      intro d x hx
      rcases hx with ⟨y, rfl⟩
      exact y.property)

private theorem isPullbackSquare_const_side (hX : IsInfinityTopos.{u, u + 1} X)
    {A B : X _⦋0⦌} (e : Edge A B) :
    ∃ s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X, IsPullbackSquare s ∧
      IsSquareWithSides s e (Edge.id A) (Edge.id B) e := by
  let : X.Quasicategory := hX.quasicategory
  let hC := hX.connectivityAmbient.isCartesianFibration
  let : InnerFibration (arrowEndpoint X 1) := hC.innerFibration
  let v := (arrowVertexEquiv X).symm (arr e)
  let F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := SSet.const v
  have hF : IsCartesianEdge (arrowEndpoint X 1) F :=
    isPCartesianEdge_const (arrowEndpoint X 1) v
  have hh (i : Fin 2) : arrowSquareHorizontal i ≫ uncurry F = arr e := by
    rw [(sides_uncurry F i).1]
    exact (arrowVertexEquiv X).apply_symm_apply _
  have hid (a : X _⦋0⦌) : arr (Edge.id a) = SSet.const a := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  have hv (i : Fin 2) : arrowSquareVertical i ≫ uncurry F =
      SSet.const ((arrowEndpoint X i).app (op ⦋0⦌) v) := by
    rw [(sides_uncurry F i).2, SSet.const_comp]
  exact ⟨uncurry F, (isCartesianEdge_arrowTarget_iff_isPullbackSquare F).1 hF, (hh 0).symm,
    (hid A).trans ((congrArg SSet.const (arrowEndpoint_symm_arr e).1.symm).trans (hv 0).symm),
    (hid B).trans ((congrArg SSet.const (arrowEndpoint_symm_arr e).2.symm).trans (hv 1).symm),
    (hh 1).symm⟩

private theorem isIso_of_mem_awayClass_of_isTrivialOn (hX : IsInfinityTopos.{u, u + 1} X)
    {o : X _⦋0⦌} (ho : IsInitial X o) {V A B : X _⦋0⦌} {e : Edge A B}
    (he : arr e ∈ awayClass.{u + 1, u} o V)
    (hA : isTrivialOn X V (HomotopyCategory.mk A))
    (hB : isTrivialOn X V (HomotopyCategory.mk B)) : IsIso (homMk e) := by
  let : X.Quasicategory := hX.quasicategory
  have hloc : IsLocalizationMorphism (isTrivialOn X V) (arr e) := by
    refine (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2 ⟨?_, fun z hz ↦ ?_⟩
    · exact hB
    · exact ((isLocal_iff_nativePrecomposition _ _).1
        ((isTrivialOn_iff_isLocal_awayClass
          (fun _ h p ↦ let := h; hX.admitsSmallColimits p) ho V z).1 hz)) (arr e) he
  obtain ⟨g, hg⟩ := (hloc.bijective_homMk_comp hA).2 (𝟙 _)
  refine ⟨g, hg, (hloc.bijective_homMk_comp hB).1 ?_⟩
  change homMk e ≫ g ≫ homMk e = homMk e ≫ 𝟙 _
  rw [← Category.assoc, show homMk e ≫ g = 𝟙 _ from hg, Category.id_comp, Category.comp_id]

private theorem isHoProduct_structEdge_counit_local [X.Quasicategory] (U : X _⦋0⦌)
    {r : X ⟶ sliceOver U} (ε : SSet.Homotopy (r ≫ sliceProj U) (𝟙 X))
    (hε : ∀ (a : (sliceOver U) _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
      fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
        ((mapHomotopyCategory (sliceProj U)).map g ≫ homMk (homEdge ε x) :
          HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x))
    (x : X _⦋0⦌) :
    IsHoProduct (homMk (structEdge U (r.app (op ⦋0⦌) x))) (homMk (homEdge ε x)) := by
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  have exists_eq_structEdge {w : X _⦋0⦌} (f : HomotopyCategory.mk w ⟶ HomotopyCategory.mk U) :
      ∃ (a : (sliceOver U) _⦋0⦌) (h : (sliceProj U).app (op ⦋0⦌) a = w),
        eqToHom (congrArg HomotopyCategory.mk h) ≫ f = homMk (structEdge U a) := by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    refine ⟨overcategoryVertex e, simplicialOvercategoryProjection_overcategoryVertex e, ?_⟩
    have key {a b c : X _⦋0⦌} (e : Edge a c) (e' : Edge b c) (h : a = b) (he : e.edge = e'.edge) :
        eqToHom (congrArg HomotopyCategory.mk h) ≫ homMk e' = homMk e := by
      subst h
      rw [Edge.ext he, eqToHom_refl, Category.id_comp]
    exact key _ _ (simplicialOvercategoryProjection_overcategoryVertex e)
      (overVertexEdgeStruct_overcategoryVertex e)
  have exists_sliceHom {a b : (sliceOver U) _⦋0⦌}
      (k : HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) a) ⟶
        HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) b))
      (h : k ≫ homMk (structEdge U b) = homMk (structEdge U a)) :
      ∃ e : Edge a b, homMk (e.map (sliceProj U)) = k := by
    obtain ⟨φ, hφ⟩ := (overHomotopyFunctor U).map_surjective
      (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk b) (Over.homMk k h)
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    refine ⟨e, ?_⟩
    rw [overHomotopyFunctor_map_homMk] at hφ
    exact congrArg CommaMorphism.left hφ
  let q := homMk (structEdge U (r.app (op ⦋0⦌) x))
  intro w
  constructor
  · intro k₁ k₂ h
    obtain ⟨a, rfl, ha⟩ := exists_eq_structEdge (k₁ ≫ q)
    rw [eqToHom_refl, Category.id_comp] at ha
    obtain ⟨e₁, rfl⟩ := exists_sliceHom k₁ ha
    obtain ⟨e₂, rfl⟩ := exists_sliceHom k₂ ((congrArg Prod.fst h).symm.trans ha)
    exact congrArg (mapHomotopyCategory (sliceProj U)).map
      ((hε a x).1 (a₁ := homMk e₁) (a₂ := homMk e₂) (congrArg Prod.snd h))
  · rintro ⟨f, g⟩
    obtain ⟨a, rfl, ha⟩ := exists_eq_structEdge f
    rw [eqToHom_refl, Category.id_comp] at ha
    obtain ⟨k, hk⟩ := (hε a x).2 g
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom k
    exact ⟨homMk (e.map (sliceProj U)), Prod.ext ((overEdge_comp_homMk U e).trans ha.symm) hk⟩

private theorem isPullbackSquare_counit_nat (hX : IsInfinityTopos.{u, u + 1} X) {U : X _⦋0⦌}
    {r : X ⟶ sliceOver U} (ε : SSet.Homotopy (r ≫ sliceProj U) (𝟙 X))
    (hε : ∀ (a : (sliceOver U) _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
      fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
        ((mapHomotopyCategory (sliceProj U)).map g ≫ homMk (homEdge ε x) :
          HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x))
    {x y : X _⦋0⦌} (e : Edge x y) :
    IsPullbackSquare ((arr e ▷ (Δ[1] : SSet.{u + 1})) ≫ ε.h) := by
  let : X.Quasicategory := hX.quasicategory
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  let hC := hX.connectivityAmbient.isCartesianFibration
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨ut, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk U))
  obtain ⟨yt, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk y))
  obtain ⟨s, hs, hs'⟩ := isPullbackSquare_counit U ε hC hε ht y ut yt
  have h := (isSquareWithSides_homotopy ε e).swap
  rw [← isPullbackSquare_swap] at hs ⊢
  refine isPullbackSquare_of_comp_isHoProduct hC h hs'.swap hs ht ?_
  have hq : homMk (e.map (r ≫ sliceProj U)) ≫ homMk (structEdge U (r.app (op ⦋0⦌) y)) =
      homMk (structEdge U (r.app (op ⦋0⦌) x)) := overEdge_comp_homMk U (e.map r)
  exact hq ▸ (isHoProduct_structEdge_counit_local U ε hε x).symm

/-- **Open–closed recollement joint conservativity (all ∞-topoi, no hypercompleteness).**
Let `X` be an ∞-topos and let `U` be a `(-1)`-truncated (subterminal) object of `X`. Then the open
slice inverse image `π_U^* : X ⟶ X_{/U}` and the closed complement inverse image
`i_U^* : X ⟶ X \ U` are jointly conservative on edges of `X`. -/
theorem isIso_of_open_and_closed_recollement
    (hX : IsInfinityTopos.{u, u + 1} X) {U : X _⦋0⦌}
    (hU : IsTruncatedObject (-1) U)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    {L : X ⟶ (closedSubtopos X U : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (closedSubtopos X U).ι)
    {A B : X _⦋0⦌} (e : Edge A B)
    (hOpen : IsIso (homMk (e.map π_U.inverseImage)))
    (hClosed : IsIso (homMk (e.map L))) :
    IsIso (homMk e) := by
  let : X.Quasicategory := hX.quasicategory
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  have : (closedSubtopos X U : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨o, ho⟩ := hasInitialObject_of_admitsSmallColimits hX.admitsSmallColimits
  have hTrivU : isTrivialOn X U (HomotopyCategory.mk U) := isTrivialOn_self_of_subterminal hU
  have he : arr e ∈ awayClass.{u + 1, u} o U := by
    rw [← invertedArrows_eq_awayClass hX ho U hL]
    have heq : (e.map L).edge = (Edge.mk' (SSet.yonedaEquiv (arr e ≫ L))).edge := by
      rw [Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (isIso_homMk_iff_nonempty_invStruct _).1 (isIso_homMk_of_edge_eq _ _ heq hClosed)
  let r := π_U.inverseImage
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ_U
  obtain ⟨ε, -, hε⟩ := exists_counit η hη
  have hPush : ∀ d : (Λ[2, 0] : SSet.{u + 1}) ⟶ X,
      ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ X,
        simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q := fun d ↦ by
    have : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun m ↦ by
      have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj m) :=
        Finite.of_injective (fun s ↦ s.val) Subtype.val_injective
      infer_instance
    exact hX.admitsSmallColimits d
  let hC := hX.connectivityAmbient.isCartesianFibration
  have hGe : IsIso (homMk (e.map (r ≫ sliceProj U))) :=
    Functor.map_isIso (mapHomotopyCategory (sliceProj U)) (homMk (e.map r))
  obtain ⟨M, hM⟩ := exists_square_of_comp_eq (e.map (r ≫ sliceProj U))
    (structEdge U (r.app (op ⦋0⦌) A)) (structEdge U (r.app (op ⦋0⦌) B)) (Edge.id U) (by
      rw [homMk_id, Category.comp_id]
      exact overEdge_comp_homMk U (e.map r))
  have hMpb : IsPullbackSquare M := by
    obtain ⟨s₂, hs₂, hs₂'⟩ := isPullbackSquare_const_side hX (structEdge U (r.app (op ⦋0⦌) B))
    rw [← isPullbackSquare_swap]
    refine isPullbackSquare_of_comp_isIso hC hM.swap hs₂' hs₂ ?_ ?_
    · have h₁ : IsIso (homMk (Edge.id ((sliceProj U).app (op ⦋0⦌) (r.app (op ⦋0⦌) B)))) := by
        rw [homMk_id]; infer_instance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hGe h₁
    · have h₁ : IsIso (homMk (Edge.id U)) := by rw [homMk_id]; infer_instance
      exact IsIso.comp_isIso
  let N := (arr e ▷ (Δ[1] : SSet.{u + 1})) ≫ ε.h
  have hN : IsSquareWithSides N (e.map (r ≫ sliceProj U)) (homEdge ε A) (homEdge ε B) e :=
    isSquareWithSides_homotopy ε e
  have hNpb : IsPullbackSquare N := isPullbackSquare_counit_nat hX ε hε e
  have hcart {T : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hT : IsPullbackSquare T) :
      IsCartesianEdge (arrowEndpoint X 1) (curry T) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2 (by rwa [uncurry_curry])
  have hvert {T : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (i : Fin 2) :
      arrowVertexEquiv X ((curry T).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
        arrowSquareHorizontal i ≫ T := by
    rw [← (sides_uncurry (curry T) i).1, uncurry_curry]
  have hev {T : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (i : Fin 2) :
      curry T ≫ arrowEndpoint X i = arrowSquareVertical i ≫ T := by
    rw [← (sides_uncurry (curry T) i).2, uncurry_curry]
  obtain ⟨s, hs, h₁, h₂⟩ := exists_isPushoutSquare
    (fun d ↦ exists_colimitDiagram_functorSimplicialSet d fun _ ↦ hPush _)
    (curry M) (curry N) (by
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const ((arrowVertexEquiv X).injective ?_)
      exact (hvert 0).trans ((hM.left.symm.trans hN.left).trans (hvert 0).symm))
  obtain ⟨hC₁, -⟩ := hX.hasCartesianArrowPushouts s hs (h₁ ▸ hcart hMpb) (h₂ ▸ hcart hNpb)
  obtain ⟨hs₀, hs₁⟩ := (isPushoutSquare_arrow_iff hPush s).1 hs
  have hside (i : Fin 2) : arrowSquareHorizontal 0 ≫ s ≫ arrowEndpoint X i =
        arrowSquareVertical i ≫ M ∧
      arrowSquareVertical 0 ≫ s ≫ arrowEndpoint X i = arrowSquareVertical i ≫ N := by
    rw [← Category.assoc, h₁, ← Category.assoc, h₂, hev, hev]
    exact ⟨rfl, rfl⟩
  have hW := isStronglySaturated_awayClass.{u + 1, u} o U
  let Kset : Set ((Δ[1] : SSet.{u + 1}) ⟶ X) := {f | IsEquivalenceEdge (f ≫ r)}
  have hKer : IsStronglySaturated.{u + 1, u} Kset :=
    isStronglySaturated_equivalenceKernel r hX.admitsSmallColimits
      (isInfinityTopos_simplicialOvercategory hX U).admitsSmallColimits
      (fun {_} _ c hc ↦ π_U.adjunction.isColimitDiagram_comp c hc)
  have hCounitIso (z : X _⦋0⦌) : IsIso (homMk ((homEdge ε z).map r)) := by
    obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
    obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
    obtain ⟨ut, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk U))
    obtain ⟨zt, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk z))
    obtain ⟨sq, hsq, hsq'⟩ := isPullbackSquare_counit U ε hC hε ht z ut zt
    have hsqr : IsPullbackSquare (sq ≫ r) := by
      have h := hπ_U.isLimitDiagram_comp _ hsq
      rwa [Category.assoc] at h
    exact isIso_top_of_isPullbackSquare (hsq'.comp r) hsqr
      (isIso_homMk_of_isFinal ((isTrivialOn_iff_isFinal_slice hπ_U U).1 hTrivU)
        (π_U.leftExact.isFinal_image ht) _)
  have hPushRefl {z c : X _⦋0⦌} {sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X}
      (hsq : IsPushoutSquare sq) {ac : Edge U c} {bc : Edge z c}
      (hq : IsSquareWithSides sq (structEdge U (r.app (op ⦋0⦌) z)) (homEdge ε z) ac bc) :
      arr bc ∈ awayClass.{u + 1, u} o U ∧ isTrivialOn X U (HomotopyCategory.mk c) := by
    constructor
    · have hm := right_mem_of_isPushoutSquare hW hsq
        (mem_of_eq hq.left.symm (mem_awayClass_of_edge ho _ (Edge.id U)))
      exact mem_of_eq hq.right hm
    · have hm := bottom_mem_of_isPushoutSquare hKer hsq
        (mem_of_eq (S := Kset) hq.top.symm ((isEquivalenceEdge_arr_iff r _).2 (hCounitIso z)))
      have hIsoAc : IsIso (homMk (ac.map r)) :=
        (isEquivalenceEdge_arr_iff r _).1 (mem_of_eq (S := Kset) hq.bottom hm)
      rw [isTrivialOn_iff_isFinal_slice hπ_U, ← SimplicialMap.isHFinal_iff_isFinal,
        ← SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (homMk (ac.map r))),
        SimplicialMap.isHFinal_iff_isFinal]
      exact (isTrivialOn_iff_isFinal_slice hπ_U U).1 hTrivU
  obtain ⟨_, _, _, c₀, xa₀, xb₀, ac₀, bc₀, q₀⟩ := exists_isSquareWithSides (s ≫ arrowEndpoint X 0)
  obtain ⟨_, _, _, c₁, xa₁, xb₁, ac₁, bc₁, q₁⟩ := exists_isSquareWithSides (s ≫ arrowEndpoint X 1)
  obtain ⟨rfl, rfl, h⟩ := eq_of_arr_eq (q₀.left.trans ((hside 0).1.trans hM.top.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨-, rfl, h⟩ := eq_of_arr_eq (q₀.top.trans ((hside 0).2.trans hN.top.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨rfl, rfl, h⟩ := eq_of_arr_eq (q₁.left.trans ((hside 1).1.trans hM.bottom.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨-, rfl, h⟩ := eq_of_arr_eq (q₁.top.trans ((hside 1).2.trans hN.bottom.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨m₀, t₀⟩ := hPushRefl hs₀ q₀
  obtain ⟨m₁, t₁⟩ := hPushRefl hs₁ q₁
  let T := uncurry (arrowSquareHorizontal 1 ≫ s)
  have hT : IsPullbackSquare T := (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hC₁
  obtain ⟨_, _, _, _, xa, xb, ac, l, q⟩ := exists_isSquareWithSides T
  have hleft : arrowSquareHorizontal 0 ≫ T = arr e := by
    rw [(sides_uncurry _ 0).1]
    have : (arrowSquareHorizontal 1 ≫ s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (curry N).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      rw [← h₂]; rfl
    refine (congrArg (arrowVertexEquiv X) this).trans ?_
    rw [hvert]
    exact hN.right.symm
  have hend (i : Fin 2) : arrowSquareVertical i ≫ T =
      arrowSquareHorizontal 1 ≫ s ≫ arrowEndpoint X i := by
    rw [(sides_uncurry _ i).2, Category.assoc]
  obtain ⟨rfl, rfl, h⟩ := eq_of_arr_eq (q.left.trans hleft)
  obtain rfl := eq_of_heq h
  obtain ⟨-, rfl, h⟩ := eq_of_arr_eq (q.top.trans ((hend 0).trans q₀.right.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨-, rfl, h⟩ := eq_of_arr_eq (q.bottom.trans ((hend 1).trans q₁.right.symm))
  obtain rfl := eq_of_heq h
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (homMk xa ≫ homMk ac)
  have hl : arr l ∈ awayClass.{u + 1, u} o _ :=
    mem_right hW ((homMk_comp_eq_of_square q.left q.top q.bottom q.right).symm.trans hg.symm)
      m₀ (mem_comp hW hg.symm he m₁)
  rw [← isPullbackSquare_swap] at hT
  exact isIso_top_of_isPullbackSquare q.swap hT
    (isIso_of_mem_awayClass_of_isTrivialOn hX ho hl t₀ t₁)

end OpenClosedRecollement

/-! ### Section 2: Finite Stratification and Constant-Sheaf Reduction -/

section FiniteStratification

/-- **Finite subterminal stratification.** Given any ∞-topos `Y` and any finite list `L` of
`(-1)`-truncated objects of `Y`, there exists a finite jointly conservative family of geometric
morphisms `h_i : Z_i ⟶ Y` such that for every `i` and every `U ∈ L`, `h_i^*(U)` is either initial
or final in `Z_i`. -/
theorem exists_jointlyConservative_stratification {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) (L : List (Y _⦋0⦌))
    (hL : ∀ U ∈ L, IsTruncatedObject (-1) U) :
    ∃ (ι : Type) (_ : Finite ι) (Zi : ι → SSet.{u + 1})
      (h : ∀ i, GeometricMorphism.{u, u + 1} (Zi i) Y),
      (∀ ⦃A B : Y _⦋0⦌⦄ (e : Edge A B),
        (∀ i, IsIso (homMk (e.map (h i).inverseImage))) → IsIso (homMk e)) ∧
      ∀ i, ∀ U ∈ L,
        IsInitial (Zi i) ((h i).inverseImage.app (op ⦋0⦌) U) ∨
          IsFinal (Zi i) ((h i).inverseImage.app (op ⦋0⦌) U) := by
  suffices ∀ (n : ℕ) {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) (L : List (Y _⦋0⦌)),
      L.length = n → (∀ U ∈ L, IsTruncatedObject (-1) U) →
      ∃ (ι : Type) (_ : Finite ι) (Zi : ι → SSet.{u + 1})
        (h : ∀ i, GeometricMorphism.{u, u + 1} (Zi i) Y),
        (∀ ⦃A B : Y _⦋0⦌⦄ (e : Edge A B),
          (∀ i, IsIso (homMk (e.map (h i).inverseImage))) → IsIso (homMk e)) ∧
        ∀ i, ∀ U ∈ L,
          IsInitial (Zi i) ((h i).inverseImage.app (op ⦋0⦌) U) ∨
            IsFinal (Zi i) ((h i).inverseImage.app (op ⦋0⦌) U) from
    this L.length hY L rfl hL
  intro n
  induction n with
  | zero =>
    intro Y hY L hlen _
    rcases L with _ | ⟨_, _⟩
    · let : Y.Quasicategory := hY.quasicategory
      let : Y.op.Quasicategory := quasicategory_op
      let idGM : GeometricMorphism.{u, u + 1} Y Y :=
        { sourceTopos := hY
          targetTopos := hY
          pushforward := 𝟙 Y
          inverseImage := 𝟙 Y
          adjunction := isQuasicategoryLeftAdjoint_of_iso (Iso.refl Y)
          leftExact := (isKappaLeftExact_iff_op _ _).2
            (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map (𝟙 Y))) }
      refine ⟨PUnit, inferInstance, fun _ ↦ Y, fun _ ↦ idGM, ?_, fun _ _ hU ↦ nomatch hU⟩
      intro A B e he
      exact he PUnit.unit
    · cases hlen
  | succ n ih =>
    intro Y hY L hlen hL
    rcases L with _ | ⟨U, rest⟩
    · cases hlen
    · have hrest_len : rest.length = n := Nat.succ.inj hlen
      let : Y.Quasicategory := hY.quasicategory
      have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
      have : (closedSubtopos Y U : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
      have hU : IsTruncatedObject (-1) U := hL U (List.mem_cons_self ..)
      obtain ⟨π_U, hπ_U, -⟩ := hY.exists_geometricMorphism_slice U
      obtain ⟨jL, hjL, hjL_lex⟩ := isGeometricMorphism_closedSubtopos_ι hY U
      let i_U : GeometricMorphism.{u, u + 1} (closedSubtopos Y U : SSet.{u + 1}) Y :=
        { sourceTopos := isInfinityTopos_closedSubtopos hY U
          targetTopos := hY
          pushforward := (closedSubtopos Y U).ι
          inverseImage := jL
          adjunction := hjL
          leftExact := hjL_lex }
      have hU_open : IsFinal (sliceOver U) (π_U.inverseImage.app (op ⦋0⦌) U) :=
        isFinal_sliceInverseImage_of_isTruncatedObject hY hU hπ_U
      have hU_closed : IsInitial (closedSubtopos Y U : SSet.{u + 1})
          (i_U.inverseImage.app (op ⦋0⦌) U) :=
        isInitial_closedSubtoposInverseImage hY U hjL
      have hYfin : ∀ ⦃K : SSet.{u + 1}⦄, K.Finite → ∀ p : K ⟶ Y, ∃ c, IsInfinityLimit p c :=
        admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hY.admitsFiniteColimits_op
      have hRestOpen : ∀ V ∈ rest.map (π_U.inverseImage.app (op ⦋0⦌)),
          IsTruncatedObject (-1) V := by
        intro V hV
        obtain ⟨W, hW, rfl⟩ := List.mem_map.1 hV
        exact π_U.leftExact.isTruncatedObject_map hYfin (-1)
          (hL W (List.mem_cons_of_mem U hW))
      have hRestClosed : ∀ V ∈ rest.map (i_U.inverseImage.app (op ⦋0⦌)),
          IsTruncatedObject (-1) V := by
        intro V hV
        obtain ⟨W, hW, rfl⟩ := List.mem_map.1 hV
        exact i_U.leftExact.isTruncatedObject_map hYfin (-1)
          (hL W (List.mem_cons_of_mem U hW))
      obtain ⟨ι₁, hF₁, Z₁, h₁, hcons₁, hinit₁⟩ :=
        ih π_U.sourceTopos (rest.map (π_U.inverseImage.app (op ⦋0⦌)))
          (by simp [hrest_len]) hRestOpen
      obtain ⟨ι₂, hF₂, Z₂, h₂, hcons₂, hinit₂⟩ :=
        ih i_U.sourceTopos (rest.map (i_U.inverseImage.app (op ⦋0⦌)))
          (by simp [hrest_len]) hRestClosed
      have hSumFin : Finite (ι₁ ⊕ ι₂) := by
        have := hF₁
        have := hF₂
        obtain ⟨n₁, ⟨e₁⟩⟩ := Finite.exists_equiv_fin ι₁
        obtain ⟨n₂, ⟨e₂⟩⟩ := Finite.exists_equiv_fin ι₂
        exact Finite.of_equiv (Fin (n₁ + n₂)) ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv).symm
      refine ⟨ι₁ ⊕ ι₂, hSumFin, Sum.elim Z₁ Z₂,
        fun s ↦ Sum.casesOn s (fun i ↦ (h₁ i).comp π_U) (fun j ↦ (h₂ j).comp i_U), ?_, ?_⟩
      · intro A B e he
        refine isIso_of_open_and_closed_recollement hY hU hπ_U hjL e ?_ ?_
        · refine hcons₁ (e.map π_U.inverseImage) fun i ↦ ?_
          exact he (Sum.inl i)
        · refine hcons₂ (e.map i_U.inverseImage) fun j ↦ ?_
          exact he (Sum.inr j)
      · intro s V hV
        rcases List.mem_cons.1 hV with hEq | hW
        · subst hEq
          rcases s with i | j
          · right
            let : (Z₁ i).Quasicategory := (h₁ i).sourceTopos.quasicategory
            exact (h₁ i).leftExact.isFinal_image hU_open
          · left
            let : (Z₂ j).Quasicategory := (h₂ j).sourceTopos.quasicategory
            exact isInitial_map_of_isLeftAdjoint (h₂ j).adjunction hU_closed
        · rcases s with i | j
          · exact hinit₁ i _ (List.mem_map_of_mem hW)
          · exact hinit₂ j _ (List.mem_map_of_mem hW)

/-- Relative skeletal extension lemma for initial vertices: if `i : A ⟶ B` is a monomorphism
surjective on `0`-simplices and `f : A ⟶ Z` maps the `0`-th vertex of every missing nondegenerate
simplex of `B` to an initial vertex of `Z`, then `f` extends along `i` to `g : B ⟶ Z`. -/
private theorem exists_extension_of_mono_of_isInitial {A B Z : SSet.{u + 1}}
    (i : A ⟶ B) [Mono i] (f : A ⟶ Z)
    (h0 : Function.Surjective (i.app (op ⦋0⦌)))
    (hfirst : ∀ (d : ℕ) (c : SSet.relativeCellComplexOfMono.Cell i (d + 1)),
      ∃ a₀ : A _⦋0⦌,
        i.app (op ⦋0⦌) a₀ = B.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ 0).op c.simplex ∧
        IsInitial Z (f.app (op ⦋0⦌) a₀)) :
    ∃ g : B ⟶ Z, i ≫ g = f := by
  let rcc := SSet.relativeCellComplexOfMono i
  let isoBot : (SSet.skeletonOfMono i 0 : SSet.{u + 1}) ≅ A :=
    SSet.Subcomplex.eqToIso (SSet.skeletonOfMono_zero i) ≪≫
      (asIso (SSet.Subcomplex.toRange i)).symm
  have hisoBot_inv_ι : isoBot.inv ≫ (SSet.skeletonOfMono i 0).ι = i := by
    dsimp [isoBot]; simp
  let advance : (d : ℕ) →
      (prev : { step : (SSet.skeletonOfMono i d : SSet.{u + 1}) ⟶ Z //
        isoBot.inv ≫ SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le d)) ≫
          step = f }) →
      { next : (SSet.skeletonOfMono i (d + 1) : SSet.{u + 1}) ⟶ Z //
        SSet.relativeCellComplexOfMono.r i d ≫ next = prev.1 ∧
        isoBot.inv ≫ SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1))) ≫
          next = f } := fun d prev ↦
    match d with
    | 0 =>
      let hempty : IsEmpty (SSet.relativeCellComplexOfMono.Cell i 0) :=
        ⟨fun c ↦ c.notMem (h0 c.simplex)⟩
      let next : (SSet.skeletonOfMono i 1 : SSet.{u + 1}) ⟶ Z :=
        (SSet.relativeCellComplexOfMono.isPushout i 0).desc prev.1
          (Sigma.desc fun c ↦ (hempty.false c).elim) (by ext c)
      have hdesc : SSet.relativeCellComplexOfMono.r i 0 ≫ next = prev.1 :=
        (SSet.relativeCellComplexOfMono.isPushout i 0).inl_desc _ _ _
      ⟨next, hdesc, by
        have hcomp : SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le 1)) =
            SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le 0)) ≫
              SSet.relativeCellComplexOfMono.r i 0 := rfl
        rw [hcomp, Category.assoc, hdesc, prev.2]⟩
    | d + 1 =>
      have hcell : ∀ c : SSet.relativeCellComplexOfMono.Cell i (d + 1),
          ∃ ψ : Δ[d + 1] ⟶ Z,
            ∂Δ[d + 1].ι ≫ ψ = c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (d + 1) ≫
              prev.1 := by
        intro c
        obtain ⟨a₀, ha₀_eq, ha₀_init⟩ := hfirst d c
        apply (isInitial_iff_boundary.1 ha₀_init) d
          (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (d + 1) ≫ prev.1)
        let z : (SSet.skeletonOfMono i (d + 1) : SSet.{u + 1}) _⦋0⦌ :=
          (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (d + 1)).app (op ⦋0⦌)
            (boundaryFirstVertex d)
        let w : (SSet.skeletonOfMono i (d + 1) : SSet.{u + 1}) _⦋0⦌ :=
          (isoBot.inv ≫
            SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1)))).app
              (op ⦋0⦌) a₀
        have hzw : z = w := by
          apply Subtype.ext
          have hz : z.val =
              (c.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t i (d + 1) ≫
                (SSet.skeletonOfMono i (d + 1)).ι).app (op ⦋0⦌) (boundaryFirstVertex d) := rfl
          have hw : w.val = i.app (op ⦋0⦌) a₀ := by
            have hwi : isoBot.inv ≫
                SSet.Subcomplex.homOfLE
                  ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1))) ≫
                (SSet.skeletonOfMono i (d + 1)).ι = i := by
              rw [SSet.Subcomplex.homOfLE_ι, hisoBot_inv_ι]
            exact ConcreteCategory.congr_hom (congr_app hwi (op ⦋0⦌)) a₀
          rw [hz, hw, ha₀_eq]
          rw [SSet.relativeCellComplexOfMono.Cell.ι_t_ι_eq_ι_l_b_ι,
            SSet.relativeCellComplexOfMono.Cell.ι_b_ι]
          rfl
        change prev.1.app (op ⦋0⦌) z = f.app (op ⦋0⦌) a₀
        rw [hzw]
        exact ConcreteCategory.congr_hom (congr_app prev.2 (op ⦋0⦌)) a₀
      let next : (SSet.skeletonOfMono i (d + 2) : SSet.{u + 1}) ⟶ Z :=
        (SSet.relativeCellComplexOfMono.isPushout i (d + 1)).desc prev.1
          (Sigma.desc fun c ↦ (hcell c).choose)
          (by
            ext c : 1
            rw [SSet.relativeCellComplexOfMono.Cell.ι_l_assoc, Sigma.ι_comp_desc]
            exact ((hcell c).choose_spec).symm)
      have hdesc : SSet.relativeCellComplexOfMono.r i (d + 1) ≫ next = prev.1 :=
        (SSet.relativeCellComplexOfMono.isPushout i (d + 1)).inl_desc _ _ _
      ⟨next, hdesc, by
        have hcomp : SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 2))) =
            SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le (d + 1))) ≫
              SSet.relativeCellComplexOfMono.r i (d + 1) := rfl
        rw [hcomp, Category.assoc, hdesc, prev.2]⟩
  let build : (d : ℕ) →
      { step : (SSet.skeletonOfMono i d : SSet.{u + 1}) ⟶ Z //
        isoBot.inv ≫ SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (Nat.zero_le d)) ≫
          step = f } :=
    Nat.rec ⟨isoBot.hom ≫ f, by change isoBot.inv ≫ 𝟙 _ ≫ isoBot.hom ≫ f = f; simp⟩
      (fun d prev ↦ ⟨(advance d prev).1, (advance d prev).2.2⟩)
  have hbuild_step : ∀ d : ℕ,
      SSet.relativeCellComplexOfMono.r i d ≫ (build (d + 1)).1 = (build d).1 :=
    fun d ↦ (advance d (build d)).2.1
  have hbuild_le : ∀ {m n : ℕ} (h : m ≤ n),
      SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone h) ≫ (build n).1 = (build m).1 := by
    intro m n h
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp h
      change 𝟙 _ ≫ (build 0).1 = (build 0).1
      exact Category.id_comp _
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · change 𝟙 _ ≫ (build (n + 1)).1 = (build (n + 1)).1
        exact Category.id_comp _
      · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
        have hcomp : SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone h) =
            SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone hle) ≫
              SSet.relativeCellComplexOfMono.r i n := rfl
        rw [hcomp, Category.assoc, hbuild_step n, ih hle]
  let cocone : Cocone rcc.F :=
    { pt := Z
      ι :=
        { app := fun d ↦ (build d).1
          naturality := fun m n h ↦ by
            change SSet.Subcomplex.homOfLE ((SSet.skeletonOfMono i).monotone (leOfHom h)) ≫
              (build n).1 = (build m).1 ≫ 𝟙 Z
            rw [Category.comp_id]
            exact hbuild_le (leOfHom h) } }
  let g : B ⟶ Z := rcc.isColimit.desc cocone
  refine ⟨g, ?_⟩
  have hfac0 : (SSet.skeletonOfMono i 0).ι ≫ g = (build 0).1 := rcc.isColimit.fac cocone 0
  have hbuild0 : (build 0).1 = isoBot.hom ≫ f := rfl
  calc
    i ≫ g = (isoBot.inv ≫ (SSet.skeletonOfMono i 0).ι) ≫ g := by rw [hisoBot_inv_ι]
    _ = isoBot.inv ≫ ((SSet.skeletonOfMono i 0).ι ≫ g) := by rw [Category.assoc]
    _ = isoBot.inv ≫ (build 0).1 := by rw [hfac0]
    _ = isoBot.inv ≫ (isoBot.hom ≫ f) := by rw [hbuild0]
    _ = f := by simp

private theorem mem_range_terminalAugmentation_of_eq_star {A B : SSet.{u + 1}} (f : A ⟶ B)
    {d : AugmentedSimplexCategoryᵒᵖ} (hd : d = op WithInitial.star)
    (y : (LeanFormalizations.Quasicategories.terminalAugmentation.obj B).obj d) :
    y ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map f).app d) := by
  subst hd
  rcases y with ⟨⟩
  exact ⟨PUnit.unit, rfl⟩

private theorem mem_range_terminalAugmentation_id {A : SSet.{u + 1}}
    (d : AugmentedSimplexCategoryᵒᵖ)
    (y : (LeanFormalizations.Quasicategories.terminalAugmentation.obj A).obj d) :
    y ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map (𝟙 A)).app d) :=
  ⟨y, by
    have h := NatTrans.congr_app
      (CategoryTheory.Functor.map_id LeanFormalizations.Quasicategories.terminalAugmentation A) d
    exact ConcreteCategory.congr_hom (CC := fun T : Type (u + 1) ↦ T) h y⟩

/-- The `0`-th vertex of a join simplex with positive cut `c.val = p + 1` comes from `simplicialJoinInl`
applied to the `0`-th vertex of the left factor. -/
private theorem simplicialJoin_map_const_zero {K L : SSet.{u + 1}} {m p : ℕ}
    (c : Fin (m + 2)) (hc : c.val = p + 1)
    (q : LeanFormalizations.Quasicategories.simplicialJoinCutTerms K L (op ⦋m⦌) c) :
    ∃ v : K _⦋0⦌,
      (simplicialJoin K L).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op
          (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K L (op ⦋m⦌) ⟨c, q⟩) =
        (simplicialJoinInl K L).app (op ⦋0⦌) v ∧
      ∀ (x : K _⦋p⦌), HEq q.1 x → v = K.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0).op x := by
  let j := LeanFormalizations.Quasicategories.joinCutObject (WithInitial.of ⦋m⦌) c
  have hj1 : j.left.1 = op (WithInitial.of ⦋p⦌) := by
    have hL := congrArg Prod.fst
      (LeanFormalizations.Quasicategories.joinCutObject_left (WithInitial.of ⦋m⦌) c)
    rw [hL, hc]
    rfl
  let x0 : K _⦋p⦌ :=
    cast (congrArg (fun a ↦ (LeanFormalizations.Quasicategories.terminalAugmentation.obj K).obj a)
      hj1) q.1
  refine ⟨K.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0).op x0, ?_, fun x hx ↦ ?_⟩
  · rw [LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv_mk]
    let J := LeanFormalizations.Quasicategories.augmentedJoinBifunctor.obj
      (LeanFormalizations.Quasicategories.terminalAugmentation.obj K,
       LeanFormalizations.Quasicategories.terminalAugmentation.obj L)
    let u := LeanFormalizations.Quasicategories.augmentedOrdinalSum.lanUnit.app
      (LeanFormalizations.Quasicategories.terminalAugmentation.obj K ⊠
       LeanFormalizations.Quasicategories.terminalAugmentation.obj L)
    let f1 : WithInitial.of ⦋0⦌ ⟶ j.left.1.unop :=
      (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0)) ≫
        eqToHom (congrArg Opposite.unop hj1.symm)
    let f2 : WithInitial.star ⟶ j.left.2.unop := WithInitial.starInitial.to _
    let φ : j.left ⟶ (op (WithInitial.of ⦋0⦌), op WithInitial.star) := (f1.op, f2.op)
    have hsum : (LeanFormalizations.Quasicategories.augmentedOrdinalSum.map φ) =
        j.hom ≫ (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)).op := by
      apply Quiver.Hom.unop_inj
      change (f1 ⊗ₘ f2 : WithInitial.of ⦋0⦌ ⟶ j.left.1.unop ⊗ j.left.2.unop) =
        AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) ≫ j.hom.unop
      have hval_eqToHom : ∀ {X Y : AugmentedSimplexCategory} (e : X = Y)
          (k : Fin (AugmentedSimplexCategory.vertexCount X)),
          (AugmentedSimplexCategory.homOrderHomEquiv X Y (eqToHom e) k).val = k.val := by
        rintro X _ rfl k; simp
      have hval_const0 : ∀ {k : ℕ}
          (t : Fin (AugmentedSimplexCategory.vertexCount (WithInitial.of ⦋0⦌))),
          (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋0⦌) (WithInitial.of ⦋k⦌)
            (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0)) t).val =
          0 := fun _ ↦ rfl
      apply (AugmentedSimplexCategory.homOrderHomEquiv _ _).injective
      ext i
      have hL : (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋0⦌)
          (j.left.1.unop ⊗ j.left.2.unop)
          (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) ≫
            j.hom.unop) i).val = 0 := by
        obtain ⟨A, B, e, hj_eq⟩ :=
          LeanFormalizations.Quasicategories.joinCutObject_eq_mk (WithInitial.of ⦋m⦌) c
        have hjhom : ∀ (j' : CostructuredArrow LeanFormalizations.Quasicategories.augmentedOrdinalSum
            (op (WithInitial.of ⦋m⦌))),
            j' = CostructuredArrow.mk (Y := (op A, op B)) (eqToHom e).op →
            (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋0⦌)
              (j'.left.1.unop ⊗ j'.left.2.unop)
              (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) ≫
                j'.hom.unop) i).val = 0 := by
          rintro j' rfl
          change (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋0⦌) (A ⊗ B)
            (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) ≫
              eqToHom e) i).val = 0
          rw [AugmentedSimplexCategory.homOrderHomEquiv_comp, OrderHom.comp_coe,
            Function.comp_apply]
          exact (hval_eqToHom e _).trans (hval_const0 i)
        exact hjhom j hj_eq
      have hR : (AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋0⦌)
          (j.left.1.unop ⊗ j.left.2.unop) (f1 ⊗ₘ f2) i).val = 0 := by
        have hinl_id : AugmentedSimplexCategory.inl (WithInitial.of ⦋0⦌) WithInitial.star =
            𝟙 (WithInitial.of ⦋0⦌) := by
          apply (AugmentedSimplexCategory.homOrderHomEquiv _ _).injective
          ext k
          have h1 := ((AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋0⦌)
            (WithInitial.of ⦋0⦌ ⊗ WithInitial.star)
            (AugmentedSimplexCategory.inl (WithInitial.of ⦋0⦌) WithInitial.star)) k).isLt
          have h2 := ((AugmentedSimplexCategory.homOrderHomEquiv (WithInitial.of ⦋0⦌)
            (WithInitial.of ⦋0⦌ ⊗ WithInitial.star) (𝟙 (WithInitial.of ⦋0⦌))) k).isLt
          change _ < 1 at h1 h2
          omega
        have hcomp : f1 ⊗ₘ f2 = f1 ≫ AugmentedSimplexCategory.inl j.left.1.unop j.left.2.unop := by
          calc f1 ⊗ₘ f2 = 𝟙 (WithInitial.of ⦋0⦌) ≫ (f1 ⊗ₘ f2) := (Category.id_comp _).symm
            _ = AugmentedSimplexCategory.inl (WithInitial.of ⦋0⦌) WithInitial.star ≫
                (f1 ⊗ₘ f2) := by rw [hinl_id]
            _ = f1 ≫ AugmentedSimplexCategory.inl j.left.1.unop j.left.2.unop :=
                AugmentedSimplexCategory.inl_comp_tensorHom f1 f2
        rw [hcomp, AugmentedSimplexCategory.homOrderHomEquiv_comp, OrderHom.comp_coe,
          Function.comp_apply, AugmentedSimplexCategory.homOrderHomEquiv_inl_val]
        dsimp [f1]
        rw [AugmentedSimplexCategory.homOrderHomEquiv_comp, OrderHom.comp_coe, Function.comp_apply]
        exact (hval_eqToHom (congrArg Opposite.unop hj1.symm) _).trans (hval_const0 i)
      exact hR.trans hL.symm
    have hnat := ConcreteCategory.congr_hom (CC := fun T : Type (u + 1) ↦ T)
      (u.naturality φ) q
    have hcompJ : J.map (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)).op
        (J.map j.hom (u.app j.left q)) =
        J.map (j.hom ≫ (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)).op)
          (u.app j.left q) :=
      (ConcreteCategory.congr_hom (CC := fun T : Type (u + 1) ↦ T)
        (J.map_comp j.hom
          (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)).op)
        (u.app j.left q)).symm
    change J.map (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)).op
        (J.map j.hom (u.app j.left q)) = _
    rw [hcompJ, ← hsum]
    have h1 := hnat.symm
    change J.map (LeanFormalizations.Quasicategories.augmentedOrdinalSum.map φ) (u.app j.left q) =
      u.app (op (WithInitial.of ⦋0⦌), op WithInitial.star)
        (((LeanFormalizations.Quasicategories.terminalAugmentation.obj K).map f1.op q.1),
         ((LeanFormalizations.Quasicategories.terminalAugmentation.obj L).map f2.op q.2)) at h1
    have hq1_aux : ∀ (a : AugmentedSimplexCategoryᵒᵖ) (ha : a = op (WithInitial.of ⦋p⦌))
        (y : (LeanFormalizations.Quasicategories.terminalAugmentation.obj K).obj a),
        (LeanFormalizations.Quasicategories.terminalAugmentation.obj K).map
          ((AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0) ≫
            eqToHom (congrArg Opposite.unop ha.symm)).op) y =
        K.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0).op
          (cast (congrArg (fun t ↦
            (LeanFormalizations.Quasicategories.terminalAugmentation.obj K).obj t) ha) y) := by
      rintro _ rfl y
      rw [eqToHom_refl, Category.comp_id]
      rfl
    have hq1 : (LeanFormalizations.Quasicategories.terminalAugmentation.obj K).map f1.op q.1 =
        K.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0).op x0 :=
      hq1_aux j.left.1 hj1 q.1
    have hq2 : (LeanFormalizations.Quasicategories.terminalAugmentation.obj L).map f2.op q.2 =
        PUnit.unit := rfl
    exact h1.trans (by rw [hq1, hq2]; rfl)
  · have : x0 = x := eq_of_heq ((cast_heq _ _).trans hx)
    rw [this]

/-- In a nontrivial ∞-topos `Z`, if a diagram `D : K ⟶ Z` maps every vertex to an initial or final
object, and `K'` is the full subcomplex of `K` on vertices mapped to final objects, then
restriction `Z_{D/} ⟶ Z_{(D|_{K'})/}` is a trivial Kan fibration. -/
private theorem trivialKanFibrations_restrict_finalSubcomplex {Z K : SSet.{u + 1}}
    (D : K ⟶ Z)
    (hD : ∀ k : K _⦋0⦌, IsInitial Z (D.app (op ⦋0⦌) k) ∨ IsFinal Z (D.app (op ⦋0⦌) k))
    (hNoEdge : ∀ (t o : Z _⦋0⦌), IsFinal Z t → IsInitial Z o → ¬ Nonempty (Edge t o)) :
    let K' : K.Subcomplex :=
      { obj := fun d ↦ {s | ∀ i : Fin (d.unop.len + 1),
          IsFinal Z (D.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op s))}
        map := fun α s hs i ↦ by
          have h := hs (α.unop.toOrderHom i)
          have hcomp : SimplexCategory.const ⦋0⦌ _ i ≫ α.unop =
              SimplexCategory.const ⦋0⦌ _ (α.unop.toOrderHom i) := by
            ext j; fin_cases j; rfl
          have hmap : K.map (SimplexCategory.const ⦋0⦌ _ i).op (K.map α s) =
              K.map (SimplexCategory.const ⦋0⦌ _ (α.unop.toOrderHom i)).op s := by
            rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop α, ← op_comp, hcomp]
            rfl
          rw [hmap]
          exact h }
    trivialKanFibrations (simplicialUndercategoryChange D K'.ι (𝟙 Z) (by rw [Category.comp_id])) := by
  intro K'
  let res := simplicialUndercategoryChange D K'.ι (𝟙 Z) (by rw [Category.comp_id])
  apply (trivialKanFibrations_iff res).2
  intro n
  constructor
  intro a b sq
  let a' := simplicialUndercategoryHomEquiv D (∂Δ[n] : SSet.{u + 1}) a
  let b' := simplicialUndercategoryHomEquiv (K'.ι ≫ D) (Δ[n] : SSet.{u + 1}) b
  have hagree :
      simplicialJoinBifunctor.map (𝟙 (K' : SSet.{u + 1}) ×ₘ (∂Δ[n]).ι) ≫ b'.val =
      simplicialJoinBifunctor.map (K'.ι ×ₘ 𝟙 (∂Δ[n] : SSet.{u + 1})) ≫ a'.val := by
    have hsq := congrArg (fun f ↦ (simplicialUndercategoryHomEquiv (K'.ι ≫ D)
        (∂Δ[n] : SSet.{u + 1}) f).val) sq.w
    have hL : (simplicialUndercategoryHomEquiv (K'.ι ≫ D) (∂Δ[n] : SSet.{u + 1})
        (a ≫ res)).val =
        simplicialJoinBifunctor.map (K'.ι ×ₘ 𝟙 (∂Δ[n] : SSet.{u + 1})) ≫ a'.val := by
      have h1 := simplicialUndercategoryHomEquiv_change D K'.ι (𝟙 Z) (by rw [Category.comp_id]) a
      simpa [res, a'] using h1
    have hR : (simplicialUndercategoryHomEquiv (K'.ι ≫ D) (∂Δ[n] : SSet.{u + 1})
        ((∂Δ[n]).ι ≫ b)).val =
        simplicialJoinBifunctor.map (𝟙 (K' : SSet.{u + 1}) ×ₘ (∂Δ[n]).ι) ≫ b'.val := by
      simpa [b'] using simplicialUndercategoryHomEquiv_naturality (K'.ι ≫ D) (∂Δ[n]).ι b
    exact hR.symm.trans (hsq.symm.trans hL)
  let Q : (simplicialJoin K (Δ[n] : SSet.{u + 1})).Subcomplex :=
    Subcomplex.range (simplicialJoinBifunctor.map (K'.ι ×ₘ 𝟙 (Δ[n] : SSet.{u + 1}))) ⊔
      Subcomplex.range (simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι))
  have hPush := simplicialJoin_subcomplex_isPushout K' (∂Δ[n]) (Q := Q) rfl
  let f : (Q : SSet.{u + 1}) ⟶ Z := hPush.desc b'.val a'.val hagree
  have hf_left : Q.lift (simplicialJoinBifunctor.map (K'.ι ×ₘ 𝟙 Δ[n])) le_sup_left ≫ f = b'.val :=
    hPush.inl_desc _ _ _
  have hf_right : Q.lift (simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι)) le_sup_right ≫ f = a'.val :=
    hPush.inr_desc _ _ _
  have h0 : Function.Surjective (Q.ι.app (op ⦋0⦌)) := by
    intro s
    obtain ⟨⟨c, q⟩, rfl⟩ :=
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K Δ[n] (op ⦋0⦌)).surjective s
    fin_cases c
    · have hmem : LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K Δ[n] (op ⦋0⦌)
          ⟨0, q⟩ ∈ Q.obj (op ⦋0⦌) := by
        left
        change _ ∈ Set.range _
        refine (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
          K'.ι (𝟙 Δ[n]) (op ⦋0⦌) 0 q).2 ⟨?_, mem_range_terminalAugmentation_id _ q.2⟩
        exact mem_range_terminalAugmentation_of_eq_star K'.ι
          (congrArg Prod.fst
            (LeanFormalizations.Quasicategories.joinCutObject_left (WithInitial.of ⦋0⦌) 0)) q.1
      exact ⟨⟨_, hmem⟩, rfl⟩
    · have hmem : LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K Δ[n] (op ⦋0⦌)
          ⟨1, q⟩ ∈ Q.obj (op ⦋0⦌) := by
        right
        change _ ∈ Set.range _
        refine (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
          (𝟙 K) (∂Δ[n]).ι (op ⦋0⦌) 1 q).2 ⟨mem_range_terminalAugmentation_id _ q.1, ?_⟩
        exact mem_range_terminalAugmentation_of_eq_star (∂Δ[n]).ι
          (congrArg Prod.snd
            (LeanFormalizations.Quasicategories.joinCutObject_left (WithInitial.of ⦋0⦌) 1)) q.2
      exact ⟨⟨_, hmem⟩, rfl⟩
  have hfirst : ∀ (d : ℕ) (c : SSet.relativeCellComplexOfMono.Cell Q.ι (d + 1)),
      ∃ a₀ : (Q : SSet.{u + 1}) _⦋0⦌,
        Q.ι.app (op ⦋0⦌) a₀ =
          (simplicialJoin K Δ[n]).map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ 0).op c.simplex ∧
        IsInitial Z (f.app (op ⦋0⦌) a₀) := by
    intro d cell
    obtain ⟨⟨cut, q⟩, hσ⟩ :=
      (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K Δ[n]
        (op ⦋d + 1⦌)).surjective cell.simplex
    have hnotQ : LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv K Δ[n] (op ⦋d + 1⦌)
        ⟨cut, q⟩ ∉ Q.obj (op ⦋d + 1⦌) := by
      intro hm
      exact cell.notMem ⟨⟨_, hm⟩, hσ⟩
    have hcut_pos : 0 < cut.val := by
      by_contra h0c
      have hcz : cut.val = 0 := Nat.eq_zero_of_not_pos h0c
      apply hnotQ
      left
      change _ ∈ Set.range _
      refine (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
        K'.ι (𝟙 Δ[n]) (op ⦋d + 1⦌) cut q).2 ⟨?_, mem_range_terminalAugmentation_id _ q.2⟩
      exact mem_range_terminalAugmentation_of_eq_star K'.ι (by
        have h := congrArg Prod.fst
          (LeanFormalizations.Quasicategories.joinCutObject_left (WithInitial.of ⦋d + 1⦌) cut)
        rw [h, hcz]; rfl) q.1
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcut_pos)
    obtain ⟨v, hv_eq, hv_spec⟩ := simplicialJoin_map_const_zero cut hp q
    have hj1 : (LeanFormalizations.Quasicategories.joinCutObject
        (WithInitial.of ⦋d + 1⦌) cut).left.1 = op (WithInitial.of ⦋p⦌) := by
      have h := congrArg Prod.fst
        (LeanFormalizations.Quasicategories.joinCutObject_left (WithInitial.of ⦋d + 1⦌) cut)
      rw [h, hp]; rfl
    let x : K _⦋p⦌ :=
      cast (congrArg (fun t ↦ (LeanFormalizations.Quasicategories.terminalAugmentation.obj K).obj t)
        hj1) q.1
    have hv_x : v = K.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ 0).op x :=
      hv_spec x (cast_heq _ _).symm
    have hx_not_K' : x ∉ K'.obj (op ⦋p⦌) := by
      intro hxK'
      apply hnotQ
      left
      change _ ∈ Set.range _
      refine (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
        K'.ι (𝟙 Δ[n]) (op ⦋d + 1⦌) cut q).2 ⟨?_, mem_range_terminalAugmentation_id _ q.2⟩
      have hq1 : ∀ (a : AugmentedSimplexCategoryᵒᵖ) (ha : a = op (WithInitial.of ⦋p⦌))
          (y : (LeanFormalizations.Quasicategories.terminalAugmentation.obj K).obj a),
          cast (congrArg (fun t ↦
            (LeanFormalizations.Quasicategories.terminalAugmentation.obj K).obj t) ha) y ∈
            K'.obj (op ⦋p⦌) →
          y ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map K'.ι).app a) := by
        rintro _ rfl y hy
        exact ⟨⟨y, hy⟩, rfl⟩
      exact hq1 _ hj1 q.1 hxK'
    have hnotFinal_v : ¬ IsFinal Z (D.app (op ⦋0⦌) v) := by
      intro hFin_v
      have hnotAll : ∃ i : Fin (p + 1),
          ¬ IsFinal Z (D.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ i).op x)) := by
        by_contra hAll
        push Not at hAll
        exact hx_not_K' hAll
      obtain ⟨i, hi⟩ := hnotAll
      have hi_init : IsInitial Z (D.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ i).op x)) :=
        (hD _).resolve_right hi
      let α : ⦋1⦌ ⟶ ⦋p⦌ := SimplexCategory.mkHom
        ⟨fun k ↦ if k = 0 then 0 else i, fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> simp_all⟩
      let eK : Edge v (K.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ i).op x) :=
        Edge.mk (K.map α.op x)
          (by
            rw [hv_x]
            change K.map (SimplexCategory.δ (1 : Fin 2)).op (K.map α.op x) = _
            rw [← Functor.map_comp_apply]
            have : SimplexCategory.δ (1 : Fin 2) ≫ α = SimplexCategory.const ⦋0⦌ ⦋p⦌ 0 := by
              ext k; fin_cases k; rfl
            rw [← op_comp, this])
          (by
            change K.map (SimplexCategory.δ (0 : Fin 2)).op (K.map α.op x) = _
            rw [← Functor.map_comp_apply]
            have : SimplexCategory.δ (0 : Fin 2) ≫ α = SimplexCategory.const ⦋0⦌ ⦋p⦌ i := by
              ext k; fin_cases k; rfl
            rw [← op_comp, this])
      exact hNoEdge _ _ hFin_v hi_init ⟨eK.map D⟩
    have hv_init : IsInitial Z (D.app (op ⦋0⦌) v) := (hD v).resolve_right hnotFinal_v
    let w : (simplicialJoin K (∂Δ[n] : SSet.{u + 1})) _⦋0⦌ :=
      (simplicialJoinInl K (∂Δ[n] : SSet.{u + 1})).app (op ⦋0⦌) v
    let a₀ : (Q : SSet.{u + 1}) _⦋0⦌ :=
      (Q.lift (simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι)) le_sup_right).app (op ⦋0⦌) w
    refine ⟨a₀, ?_, ?_⟩
    · have h1 : Q.ι.app (op ⦋0⦌) a₀ =
          (simplicialJoinInl K (Δ[n] : SSet.{u + 1})).app (op ⦋0⦌) v := by
        change (Q.lift (simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι)) le_sup_right ≫ Q.ι).app
          (op ⦋0⦌) w = _
        rw [Subcomplex.lift_ι]
        have hnat := ConcreteCategory.congr_hom (congr_app
          (simplicialJoinInl_naturality (𝟙 K) (∂Δ[n]).ι) (op ⦋0⦌)) v
        simpa [w] using hnat
      rw [h1, ← hσ, hv_eq]
    · have hf_val : f.app (op ⦋0⦌) a₀ = D.app (op ⦋0⦌) v := by
        have h1 : f.app (op ⦋0⦌) a₀ = a'.val.app (op ⦋0⦌) w :=
          ConcreteCategory.congr_hom (congr_app hf_right (op ⦋0⦌)) w
        have h2 : a'.val.app (op ⦋0⦌) w = D.app (op ⦋0⦌) v :=
          ConcreteCategory.congr_hom (congr_app a'.property (op ⦋0⦌)) v
        exact h1.trans h2
      rw [hf_val]
      exact hv_init
  obtain ⟨g, hg⟩ := exists_extension_of_mono_of_isInitial Q.ι f h0 hfirst
  have hg_inl : simplicialJoinInl K Δ[n] ≫ g = D := by
    have hcomp : simplicialJoinInl K (∂Δ[n] : SSet.{u + 1}) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι) = simplicialJoinInl K Δ[n] := by
      rw [simplicialJoinInl_naturality, Category.id_comp]
    rw [← hcomp, Category.assoc]
    have hlift : simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι) ≫ g = a'.val := by
      have : simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι) =
          Q.lift (simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι)) le_sup_right ≫ Q.ι :=
        (Subcomplex.lift_ι _ _).symm
      rw [this, Category.assoc, hg, hf_right]
    rw [hlift, a'.property]
  let l : (Δ[n] : SSet.{u + 1}) ⟶ simplicialUndercategory D :=
    (simplicialUndercategoryHomEquiv D Δ[n]).symm ⟨g, hg_inl⟩
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv D (∂Δ[n] : SSet.{u + 1})).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    have hl : ((simplicialUndercategoryHomEquiv D Δ[n]) l).val = g :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hl]
    have : simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι) =
        Q.lift (simplicialJoinBifunctor.map (𝟙 K ×ₘ (∂Δ[n]).ι)) le_sup_right ≫ Q.ι :=
      (Subcomplex.lift_ι _ _).symm
    rw [this, Category.assoc, hg, hf_right]
  · apply (simplicialUndercategoryHomEquiv (K'.ι ≫ D) Δ[n]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change]
    have hl : ((simplicialUndercategoryHomEquiv D Δ[n]) l).val = g :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hl, Category.comp_id]
    have : simplicialJoinBifunctor.map (K'.ι ×ₘ 𝟙 Δ[n]) =
        Q.lift (simplicialJoinBifunctor.map (K'.ι ×ₘ 𝟙 Δ[n])) le_sup_left ≫ Q.ι :=
      (Subcomplex.lift_ι _ _).symm
    rw [this, Category.assoc, hg, hf_left]

/-- Any two diagrams landing in the final objects of a simplicial set `Z` are homotopic. -/
private theorem areHomotopic_of_forall_isFinal {K Z : SSet.{u + 1}} [Z.Quasicategory]
    (f g : K ⟶ Z) (hf : ∀ k : K _⦋0⦌, IsFinal Z (f.app (op ⦋0⦌) k))
    (hg : ∀ k : K _⦋0⦌, IsFinal Z (g.app (op ⦋0⦌) k))
    (hfin : ∃ t : Z _⦋0⦌, IsFinal Z t) :
    AreHomotopic f g := by
  let P : ObjectProperty Z.HomotopyCategory := fun x ↦ IsFinal Z (HomotopyCategory.objEquiv x)
  let Zf := fullSubcategory Z P
  have htriv : trivialKanFibrations (terminal.from (Zf : SSet.{u + 1})) := by
    have hEq : terminal.from (Zf : SSet.{u + 1}) = Zf.ι ≫ terminal.from Z :=
      terminal.hom_ext _ _
    rw [hEq]
    refine trivialKanFibrations_fullSubcategoryProjection (terminal.from Z) P ?_ ?_
    · intro x
      obtain ⟨t, ht⟩ := hfin
      refine ⟨⟨t, (mem_fullSubcategory_obj_zero P t).2 ht⟩,
        SSet.yonedaEquiv.symm.injective (terminal.hom_ext _ _)⟩
    · intro m φ ψ sq
      have hlast : IsFinal Z ((φ ≫ Zf.ι).app (op ⦋0⦌) (boundaryLastVertex m)) :=
        (mem_fullSubcategory_obj_zero P _).1 (φ.app (op ⦋0⦌) (boundaryLastVertex m)).property
      obtain ⟨l, hl⟩ := hlast m (φ ≫ Zf.ι) rfl
      exact CommSq.HasLift.mk' ⟨l, hl, terminal.hom_ext _ _⟩
  have hrlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (terminal.from (Zf : SSet.{u + 1})) := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact htriv
  let f' : K ⟶ (Zf : SSet.{u + 1}) :=
    Subcomplex.lift f (range_le_fullSubcategory_of_vertices P f hf)
  let g' : K ⟶ (Zf : SSet.{u + 1}) :=
    Subcomplex.lift g (range_le_fullSubcategory_of_vertices P g hg)
  let i : K ⊗ (∂Δ[1] : SSet.{u + 1}) ⟶ K ⊗ (Δ[1] : SSet.{u + 1}) := K ◁ (∂Δ[1]).ι
  have hi_mono : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro x y hxy
    change (x.1, x.2.val) = (y.1, y.2.val) at hxy
    exact Prod.ext (Prod.mk.inj hxy).1 (Subtype.ext (Prod.mk.inj hxy).2)
  have hbd_const : ∀ {d : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u + 1}).obj d)
      (a b : Fin (d.unop.len + 1)),
      stdSimplex.asOrderHom s.val a = stdSimplex.asOrderHom s.val b := by
    intro d s a b
    by_contra hne
    have hsurj : Function.Surjective (stdSimplex.asOrderHom s.val) := by
      intro k
      fin_cases k
      · by_cases ha : stdSimplex.asOrderHom s.val a = 0
        · exact ⟨a, ha⟩
        · have ha1 : stdSimplex.asOrderHom s.val a = 1 := by
            generalize stdSimplex.asOrderHom s.val a = v at ha; fin_cases v <;> simp_all
          have hb0 : stdSimplex.asOrderHom s.val b = 0 := by
            generalize stdSimplex.asOrderHom s.val b = v at hne; fin_cases v <;> simp_all
          exact ⟨b, hb0⟩
      · by_cases ha : stdSimplex.asOrderHom s.val a = 1
        · exact ⟨a, ha⟩
        · have ha0 : stdSimplex.asOrderHom s.val a = 0 := by
            generalize stdSimplex.asOrderHom s.val a = v at ha; fin_cases v <;> simp_all
          have hb1 : stdSimplex.asOrderHom s.val b = 1 := by
            generalize stdSimplex.asOrderHom s.val b = v at hne; fin_cases v <;> simp_all
          exact ⟨b, hb1⟩
    exact s.property hsurj
  let fg : K ⊗ (∂Δ[1] : SSet.{u + 1}) ⟶ (Zf : SSet.{u + 1}) :=
    { app := fun d ↦ TypeCat.ofHom fun p ↦
        if stdSimplex.asOrderHom p.2.val 0 = 0 then f'.app d p.1 else g'.app d p.1
      naturality := fun d₁ d₂ α ↦ by
        ext ⟨k, s⟩
        have hval : stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u + 1}).map α s).val 0 =
            stdSimplex.asOrderHom s.val 0 := by
          have h1 : stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u + 1}).map α s).val 0 =
              stdSimplex.asOrderHom s.val (α.unop.toOrderHom 0) := rfl
          rw [h1, hbd_const s (α.unop.toOrderHom 0) 0]
        change (if stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u + 1}).map α s).val 0 = 0 then
            f'.app d₂ (K.map α k) else g'.app d₂ (K.map α k)) =
          (Zf : SSet.{u + 1}).map α
            (if stdSimplex.asOrderHom s.val 0 = 0 then f'.app d₁ k else g'.app d₁ k)
        rw [hval]
        split_ifs
        · exact ConcreteCategory.congr_hom (f'.naturality α) k
        · exact ConcreteCategory.congr_hom (g'.naturality α) k }
  have : HasLiftingProperty i (terminal.from (Zf : SSet.{u + 1})) :=
    hrlp i (MorphismProperty.monomorphisms.infer_property i)
  let sq : CommSq fg i (terminal.from (Zf : SSet.{u + 1}))
      (terminal.from (K ⊗ Δ[1])) := ⟨terminal.hom_ext _ _⟩
  let H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ Z := sq.lift ≫ Zf.ι
  have hmem0 : stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∈
      (boundary 1 : (Δ[1] : SSet.{u + 1}).Subcomplex).obj (op ⦋0⦌) := by
    intro hsurj
    obtain ⟨j, hj⟩ := hsurj 1
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    exact Fin.zero_ne_one hj
  have hmem1 : stdSimplex.obj₀Equiv.symm (1 : Fin 2) ∈
      (boundary 1 : (Δ[1] : SSet.{u + 1}).Subcomplex).obj (op ⦋0⦌) := by
    intro hsurj
    obtain ⟨j, hj⟩ := hsurj 0
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    exact Fin.zero_ne_one hj.symm
  have hH0 : SSet.ι₀ ≫ H = f := by
    let v0 : (∂Δ[1] : SSet.{u + 1}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, hmem0⟩
    let s0 : K ⟶ K ⊗ (∂Δ[1] : SSet.{u + 1}) := lift (𝟙 K) (SSet.const v0)
    have hsi : s0 ≫ i = SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s0, i, v0]
    have hfg0 : s0 ≫ fg = f' := by
      ext d k
      have h0v : stdSimplex.asOrderHom ((SSet.const (X := K) v0).app d k).val 0 = 0 := by
        simp [SSet.const_app, v0]; rfl
      change (if stdSimplex.asOrderHom ((SSet.const (X := K) v0).app d k).val 0 = 0
        then f'.app d k else g'.app d k) = f'.app d k
      rw [h0v]; simp
    rw [← hsi, Category.assoc, show i ≫ H = fg ≫ Zf.ι by
      rw [← Category.assoc, sq.fac_left], ← Category.assoc, hfg0, Subcomplex.lift_ι]
  have hH1 : SSet.ι₁ ≫ H = g := by
    let v1 : (∂Δ[1] : SSet.{u + 1}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 1, hmem1⟩
    let s1 : K ⟶ K ⊗ (∂Δ[1] : SSet.{u + 1}) := lift (𝟙 K) (SSet.const v1)
    have hsi : s1 ≫ i = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s1, i, v1]
    have hfg1 : s1 ≫ fg = g' := by
      ext d k
      have h1v : stdSimplex.asOrderHom ((SSet.const (X := K) v1).app d k).val 0 = 1 := by
        simp [SSet.const_app, v1]; rfl
      change (if stdSimplex.asOrderHom ((SSet.const (X := K) v1).app d k).val 0 = 0
        then f'.app d k else g'.app d k) = g'.app d k
      rw [h1v]; simp
    rw [← hsi, Category.assoc, show i ≫ H = fg ≫ Zf.ι by
      rw [← Category.assoc, sq.fac_left], ← Category.assoc, hfg1, Subcomplex.lift_ι]
  exact areHomotopic_of_homotopy
    { h := H, h₀ := hH0, h₁ := hH1,
      rel := ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u + 1}))).hom_ext _ _ } fun k ↦
      isIso_homMk_of_isFinal (hf k) (hg k) _

/-- **Constant-sheaf reduction for initial/final diagrams.** Let `Z` be an ∞-topos with terminal
geometric morphism `q : Z ⟶ 𝒮`. If `D : K ⟶ Z` is a small diagram every vertex of which is
either initial or final in `Z`, then any colimit apex of `D` is isomorphic in `hZ` to a constant
sheaf `q^* M` for some space `M ∈ 𝒮`. -/
theorem exists_iso_constant_of_forall_isInitial_or_isFinal {Z K : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) [FunctorToTypes.Small.{u} K]
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u})
    (D : K ⟶ Z) (c : simplicialRightCone K ⟶ Z)
    (hDc : simplicialRightConeDiagram.app K ≫ c = D) (hc : IsColimitDiagram c)
    (hD : ∀ k : K _⦋0⦌, IsInitial Z (D.app (op ⦋0⦌) k) ∨ IsFinal Z (D.app (op ⦋0⦌) k)) :
    ∃ M : spaces.{u} _⦋0⦌,
      Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk M)) := by
  let : Z.Quasicategory := hZ.quasicategory
  let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.quasicategory
  obtain ⟨tS, htS⟩ := isInfinityTopos_spaces.{u}.connectivityAmbient.exists_isFinal
  have hqtS : IsFinal Z (q.inverseImage.app (op ⦋0⦌) tS) := q.leftExact.isFinal_image htS
  by_cases hTriv : ∃ (t o : Z _⦋0⦌), IsFinal Z t ∧ IsInitial Z o ∧ Nonempty (Edge t o)
  · -- Case 1: `Z` is trivial (admits a morphism from a final object to an initial object).
    obtain ⟨t, o, ht, ho, ⟨eto⟩⟩ := hTriv
    have : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := small_initial_sset
    have hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u + 1}) Z :=
      hZ.hasSmallUniversalColimits_anyUniverse _
    have ht_init : IsInitial Z t := by
      have h1 := isInitial_of_edge_to_isInitial hUniv (arr eto) (by rw [arr_app_one]; exact ho)
      rwa [arr_app_zero] at h1
    let x := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
    obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
    obtain ⟨ex, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk x))
    have hx_init : IsInitial Z x := by
      have h1 := isInitial_of_edge_to_isInitial hUniv (arr ex) (by rw [arr_app_one]; exact ht_init)
      rwa [arr_app_zero] at h1
    obtain ⟨eqt, -⟩ := exists_edge_of_homotopyCategory_hom
      (ht'.from (HomotopyCategory.mk (q.inverseImage.app (op ⦋0⦌) tS)))
    have hqtS_init : IsInitial Z (q.inverseImage.app (op ⦋0⦌) tS) := by
      have h1 := isInitial_of_edge_to_isInitial hUniv (arr eqt) (by rw [arr_app_one]; exact ht_init)
      rwa [arr_app_zero] at h1
    obtain ⟨hx'⟩ := (SimplicialMap.isHInitial_of_isInitial hx_init).isInitial_homotopyCategory
    obtain ⟨hq'⟩ := (SimplicialMap.isHInitial_of_isInitial hqtS_init).isInitial_homotopyCategory
    exact ⟨tS, ⟨hx'.uniqueUpToIso hq'⟩⟩
  · -- Case 2: `Z` is nontrivial. Restrict to the full subcomplex `K'` on final-mapped vertices.
    push Not at hTriv
    let K' : K.Subcomplex :=
      { obj := fun d ↦ {s | ∀ i : Fin (d.unop.len + 1),
          IsFinal Z (D.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op s))}
        map := fun α s hs i ↦ by
          have h := hs (α.unop.toOrderHom i)
          have hcomp : SimplexCategory.const ⦋0⦌ _ i ≫ α.unop =
              SimplexCategory.const ⦋0⦌ _ (α.unop.toOrderHom i) := by
            ext j; fin_cases j; rfl
          have hmap : K.map (SimplexCategory.const ⦋0⦌ _ i).op (K.map α s) =
              K.map (SimplexCategory.const ⦋0⦌ _ (α.unop.toOrderHom i)).op s := by
            rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop α, ← op_comp, hcomp]
            rfl
          rw [hmap]
          exact h }
    have hK'small : FunctorToTypes.Small.{u} (K' : SSet.{u + 1}) := fun d ↦
      small_of_injective (f := fun s : (K' : SSet.{u + 1}).obj d ↦ s.val) Subtype.val_injective
    have hres : trivialKanFibrations
        (simplicialUndercategoryChange D K'.ι (𝟙 Z) (by rw [Category.comp_id])) :=
      trivialKanFibrations_restrict_finalSubcomplex D hD
        (fun t o ht ho hne ↦ (hTriv t o ht ho).false hne.some)
    let res := simplicialUndercategoryChange D K'.ι (𝟙 Z) (by rw [Category.comp_id])
    let c₀ : (simplicialUndercategory D) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv D).symm ⟨c, hDc⟩
    have hc₀ : SimplicialMap.IsHInitial c₀ := by
      apply (isInfinityColimit_iff_isHInitial D c₀).1
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hc
    have hres_rlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp res := by
      rwa [SSet.rlp_monomorphisms]
    have hc'₀ : SimplicialMap.IsHInitial (res.app (op ⦋0⦌) c₀) :=
      (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
        (.of_rlp_monomorphisms hres_rlp) c₀).2 hc₀
    let c' : simplicialRightCone (K' : SSet.{u + 1}) ⟶ Z :=
      (simplicialUndercategoryVertexEquiv (K'.ι ≫ D) (res.app (op ⦋0⦌) c₀)).val
    have hc'_colim : IsColimitDiagram c' :=
      (isInfinityColimit_iff_isColimitDiagram _ _).1
        ((isInfinityColimit_iff_isHInitial _ _).2 hc'₀)
    have hc'_base : simplicialRightConeDiagram.app (K' : SSet.{u + 1}) ≫ c' = K'.ι ≫ D :=
      (simplicialUndercategoryVertexEquiv (K'.ι ≫ D) (res.app (op ⦋0⦌) c₀)).property
    have hc'_apex : c'.app (op ⦋0⦌) (simplicialRightConeVertex (K' : SSet.{u + 1})) =
        c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      have hproj := ConcreteCategory.congr_hom
        (congr_app (simplicialUndercategoryChange_projection D K'.ι (𝟙 Z)
          (by rw [Category.comp_id])) (op ⦋0⦌)) c₀
      have hL : (simplicialUndercategoryProjection (K'.ι ≫ D)).app (op ⦋0⦌)
          (res.app (op ⦋0⦌) c₀) =
          c'.app (op ⦋0⦌) (simplicialRightConeVertex (K' : SSet.{u + 1})) := by
        have h := congrArg SSet.yonedaEquiv
          (simplicialUndercategoryProjection_homEquiv (K'.ι ≫ D)
            (SSet.yonedaEquiv.symm (res.app (op ⦋0⦌) c₀)))
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          ← simplicialUndercategoryVertexEquiv_apply_val] at h
        exact h.trans (SSet.yonedaEquiv_comp _ _)
      have hR : (simplicialUndercategoryProjection D).app (op ⦋0⦌) c₀ =
          c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
        have h := congrArg SSet.yonedaEquiv
          (simplicialUndercategoryProjection_homEquiv D (SSet.yonedaEquiv.symm c₀))
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          ← simplicialUndercategoryVertexEquiv_apply_val] at h
        have hv : (simplicialUndercategoryVertexEquiv D c₀).val = c :=
          congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        rw [hv] at h
        exact h.trans (SSet.yonedaEquiv_comp _ _)
      rw [← hL, ← hR]
      simpa [res] using hproj
    -- Build the constant colimit cone in `spaces.{u}` on `K'` at `tS`.
    obtain ⟨cS, hcS_base, hcS_colim⟩ :=
      isInfinityTopos_spaces.{u}.admitsSmallColimits (K := (K' : SSet.{u + 1}))
        (SSet.const tS : (K' : SSet.{u + 1}) ⟶ spaces.{u})
    let M : spaces.{u} _⦋0⦌ := cS.app (op ⦋0⦌) (simplicialRightConeVertex (K' : SSet.{u + 1}))
    have hqcS_colim : IsColimitDiagram (cS ≫ q.inverseImage) :=
      q.adjunction.isColimitDiagram_comp cS hcS_colim
    have hbase_hom : AreHomotopic (simplicialRightConeDiagram.app (K' : SSet.{u + 1}) ≫ c')
        (simplicialRightConeDiagram.app (K' : SSet.{u + 1}) ≫ (cS ≫ q.inverseImage)) := by
      rw [hc'_base, ← Category.assoc, hcS_base, SSet.const_comp]
      refine areHomotopic_of_forall_isFinal (K'.ι ≫ D)
        (SSet.const (q.inverseImage.app (op ⦋0⦌) tS)) (fun k ↦ ?_) (fun k ↦ ?_) ⟨_, hqtS⟩
      · have hk := k.property 0
        have hconst0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
        simpa [hconst0] using hk
      · simpa [SSet.const_app, SimplexCategory.const_eq_id] using hqtS
    have hcone_hom : AreHomotopic c' (cS ≫ q.inverseImage) :=
      areHomotopic_of_isColimitDiagram_of_areHomotopic_base hc'_colim hqcS_colim hbase_hom
    obtain ⟨iso⟩ := hcone_hom.nonempty_iso_app (simplicialRightConeVertex (K' : SSet.{u + 1}))
    refine ⟨M, ⟨?_⟩⟩
    rw [← hc'_apex]
    exact iso

end FiniteStratification

/-! ### Section 3: Unit Invertibility on Finite Colimits of Subterminals -/

section FiniteSubterminalColimits

variable {X Y : SSet.{u + 1}}

/-- **Unit invertibility on finite colimits of subterminals (arbitrary ∞-topos `Y`, no filtered
colimits needed).** Let `p : X ⟶ Y` be a proper geometric morphism such that every slice
`X_{/p^* U} ⟶ Y_{/U}` is a shape equivalence. Then for any small diagram `D : K ⟶ Y` with finitely
many vertices all of which are `(-1)`-truncated, the unit `η_p` is an isomorphism at the colimit
apex of `D`. -/
theorem isIso_unit_of_finite_subterminal_colimit
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (h : ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U)
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [Finite (K _⦋0⦌)]
    (D : K ⟶ Y) (c : simplicialRightCone K ⟶ Y)
    (hDc : simplicialRightConeDiagram.app K ≫ c = D) (hc : IsColimitDiagram c)
    (hD : ∀ k : K _⦋0⦌, IsTruncatedObject (-1) (D.app (op ⦋0⦌) k)) :
    IsIso (adj_p.unit.app
      (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))) := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  let : Fintype (K _⦋0⦌) := Fintype.ofFinite (K _⦋0⦌)
  let L : List (Y _⦋0⦌) := (Finset.univ : Finset (K _⦋0⦌)).toList.map (D.app (op ⦋0⦌))
  have hL : ∀ U ∈ L, IsTruncatedObject (-1) U := by
    intro U hU
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hU
    exact hD k
  obtain ⟨ι, _, Zi, g, hcons, hstrat⟩ :=
    exists_jointlyConservative_stratification p.targetTopos L hL
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    (adj_p.unit.app (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))))
  rw [← he]
  refine hcons e fun i ↦ ?_
  obtain ⟨X', g', p', hpb⟩ := CellLikeToposFibres.exists_isToposFiberProduct p (g i)
  obtain ⟨σ, hσ, hT, hB, hL', hR⟩ := id hpb
  have : X'.Quasicategory := p'.sourceTopos.quasicategory
  have : (Zi i).Quasicategory := p'.targetTopos.quasicategory
  obtain ⟨q_i⟩ := IsInfinityTopos.nonempty_geometricMorphism_to_spaces (g i).sourceTopos
  obtain ⟨adj_p'⟩ := p'.adjunction.nonempty_adjunction
  have hconst_i : ∀ M : spaces.{u}.HomotopyCategory,
      IsIso (adj_p'.unit.app ((mapHomotopyCategory q_i.inverseImage).obj M)) := by
    obtain ⟨q⟩ := IsInfinityTopos.nonempty_geometricMorphism_to_spaces p.targetTopos
    exact forall_isIso_unit_constant_of_isToposFiberProduct hp q adj_p
      ((forall_isShapeEquivalence_slice_iff_forall_isIso_unit_constant p q adj_p).1 h) hpb
      q_i adj_p'
  have hci : IsColimitDiagram (c ≫ (g i).inverseImage) :=
    (g i).adjunction.isColimitDiagram_comp c hc
  have hDi : ∀ k : K _⦋0⦌,
      IsInitial (Zi i) ((D ≫ (g i).inverseImage).app (op ⦋0⦌) k) ∨
        IsFinal (Zi i) ((D ≫ (g i).inverseImage).app (op ⦋0⦌) k) := fun k ↦
    hstrat i (D.app (op ⦋0⦌) k) (List.mem_map.2 ⟨k, Finset.mem_toList.2 (Finset.mem_univ k), rfl⟩)
  obtain ⟨M, ⟨iso⟩⟩ := exists_iso_constant_of_forall_isInitial_or_isFinal
    (g i).sourceTopos q_i (D ≫ (g i).inverseImage) (c ≫ (g i).inverseImage)
    (by rw [← Category.assoc, hDc]) hci hDi
  have hunit_i : IsIso (adj_p'.unit.app
      ((mapHomotopyCategory (g i).inverseImage).obj
        (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K))))) :=
    (NatTrans.isIso_app_iff_of_iso adj_p'.unit iso).2 (hconst_i (HomotopyCategory.mk M))
  have hmap_i := (isIso_map_unit_app_iff_of_isPullbackSquare hp hσ hT hB hL' hR adj_p adj_p'
    (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))).2 hunit_i
  rwa [← he] at hmap_i

/-- **Subterminal unit invertibility (arbitrary ∞-topos `Y`).** For any proper geometric morphism
`p : X ⟶ Y` satisfying the slice shape-equivalence hypothesis, the unit `U ⟶ p_* p^* U` is an
equivalence for every `(-1)`-truncated object `U` of `Y`. -/
theorem isIso_unit_of_isTruncatedObject_neg_one
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (h : ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U)
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    {U : Y _⦋0⦌} (hU : IsTruncatedObject (-1) U) :
    IsIso (adj_p.unit.app (HomotopyCategory.mk U)) := by
  let : Y.Quasicategory := p.targetTopos.quasicategory
  let K : SSet.{u + 1} := Δ[0]
  have : FunctorToTypes.Small.{u} K := fun d ↦ by
    have : Finite (K.obj d) := Finite.of_injective _ stdSimplex.objEquiv.injective
    infer_instance
  have : Finite (K _⦋0⦌) := Finite.of_injective _ stdSimplex.objEquiv.injective
  let c : simplicialRightCone K ⟶ Y := SSet.const U
  have hσ_eq : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    apply SimplexCategory.Hom.ext
    ext i
    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl
      (isWeaklyContractible_stdSimplex ⦋0⦌) c (fun z ↦ by
        refine isIso_homMk_of_edge_eq (Edge.id U) _ ?_ (by rw [homMk_id]; infer_instance)
        rw [Edge.mk'_edge, SSet.comp_const, Edge.id_edge, SSet.const_app]
        exact congrArg (fun f ↦ Y.map f.op U) hσ_eq)).2 fun z ↦ by
      refine isIso_homMk_of_edge_eq (Edge.id U) _ ?_ (by rw [homMk_id]; infer_instance)
      rw [Edge.mk'_edge, Edge.id_edge, SSet.const_app]
      exact congrArg (fun f ↦ Y.map f.op U) hσ_eq
  have hc_apex : c.app (op ⦋0⦌) (simplicialRightConeVertex K) = U := by
    simp [c, SSet.const_app, SimplexCategory.const_eq_id]
  rw [← hc_apex]
  exact isIso_unit_of_finite_subterminal_colimit hp h adj_p (SSet.const U) c
    (SSet.comp_const _ _) hc (fun _ ↦ by simpa [SSet.const_app, SimplexCategory.const_eq_id] using hU)

end FiniteSubterminalColimits

/-! ### Section 4: Filtered Colimit Extension to Arbitrary Small Colimits of Subterminals -/

section SmallSubterminalColimits

variable {X Y : SSet.{u + 1}}

/-- If `p.pushforward` preserves small filtered colimits, then the unit `η_p` is an isomorphism
at the colimit of any small filtered diagram on whose vertices `η_p` is an isomorphism. -/
theorem isIso_unit_of_isColimitDiagram_filtered
    {p : GeometricMorphism.{u, u + 1} X Y}
    (hp_filt : IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{u})
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaFiltered K Cardinal.aleph0.{u})
    (c : simplicialRightCone K ⟶ Y) (hc : IsColimitDiagram c)
    (hvert : ∀ k : K _⦋0⦌,
      IsIso (adj_p.unit.app
        (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)))) :
    IsIso (adj_p.unit.app
      (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))) := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 p.adjunction
  obtain ⟨ε, htri, hbij⟩ := SliceClassification.exists_counit η hη
  have hcomp_colim : IsColimitDiagram (c ≫ p.inverseImage ≫ p.pushforward) := by
    rw [← Category.assoc]
    exact hp_filt.preserves_colimit hK (c ≫ p.inverseImage)
      (p.adjunction.isColimitDiagram_comp c hc)
  have hη_iso_iff (y : Y _⦋0⦌) :
      IsIso (homMk (homEdge η y)) ↔ IsIso (adj_p.unit.app (HomotopyCategory.mk y)) := by
    let x := p.inverseImage.app (op ⦋0⦌) y
    let L := mapHomotopyCategory p.inverseImage
    let R := mapHomotopyCategory p.pushforward
    let e : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x :=
      (adj_p.homEquiv (HomotopyCategory.mk y) (HomotopyCategory.mk x)).symm (homMk (homEdge η y))
    have he_unit : adj_p.unit.app (HomotopyCategory.mk y) ≫ R.map e = homMk (homEdge η y) := by
      have h1 := (adj_p.homEquiv (HomotopyCategory.mk y) (HomotopyCategory.mk x)).apply_symm_apply
        (homMk (homEdge η y))
      rw [Adjunction.homEquiv_unit] at h1
      exact h1
    let f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x :=
      L.map (adj_p.unit.app (HomotopyCategory.mk y)) ≫ homMk (homEdge ε x)
    have hnat (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x) :
        L.map (R.map g) ≫ homMk (homEdge ε x) = homMk (homEdge ε x) ≫ g := by
      obtain ⟨eg₀, heg₀⟩ := exists_edge_of_homotopyCategory_hom g
      let eg : Edge x x := Edge.mk eg₀.edge eg₀.src_eq eg₀.tgt_eq
      have heg : homMk eg = g := heg₀
      rw [← heg]
      have h1 := SliceClassification.homEdge_naturality ε eg
      have hid : eg.map (𝟙 X) = eg := Edge.ext rfl
      have hcomp : eg.map (p.pushforward ≫ p.inverseImage) = (eg.map p.pushforward).map p.inverseImage := rfl
      rw [hid, hcomp] at h1
      simpa only [L, R, mapHomotopyCategory_map_homMk] using h1
    have hfe : f ≫ e = 𝟙 (HomotopyCategory.mk x) := by
      calc f ≫ e = L.map (adj_p.unit.app (HomotopyCategory.mk y)) ≫
            (homMk (homEdge ε x) ≫ e) := Category.assoc _ _ _
        _ = L.map (adj_p.unit.app (HomotopyCategory.mk y)) ≫
            (L.map (R.map e) ≫ homMk (homEdge ε x)) := by rw [← hnat e]
        _ = L.map (adj_p.unit.app (HomotopyCategory.mk y) ≫ R.map e) ≫
            homMk (homEdge ε x) := by rw [← Category.assoc, ← L.map_comp]
        _ = L.map (homMk (homEdge η y)) ≫ homMk (homEdge ε x) := by rw [he_unit]
        _ = 𝟙 (HomotopyCategory.mk x) := htri y
    have hef : e ≫ f = 𝟙 (HomotopyCategory.mk x) := by
      have hR_eq : adj_p.unit.app (HomotopyCategory.mk y) ≫ R.map (e ≫ f) =
          adj_p.unit.app (HomotopyCategory.mk y) := by
        apply (hbij y x).1
        dsimp only
        calc L.map (adj_p.unit.app (HomotopyCategory.mk y) ≫ R.map (e ≫ f)) ≫
              homMk (homEdge ε x)
            = L.map (adj_p.unit.app (HomotopyCategory.mk y)) ≫
                (L.map (R.map (e ≫ f)) ≫ homMk (homEdge ε x)) := by
              rw [L.map_comp, Category.assoc]
          _ = L.map (adj_p.unit.app (HomotopyCategory.mk y)) ≫
                (homMk (homEdge ε x) ≫ (e ≫ f)) := by rw [hnat (e ≫ f)]
          _ = (f ≫ e) ≫ f := by simp only [f, Category.assoc]
          _ = f := by rw [hfe, Category.id_comp]
      have h1 : (adj_p.homEquiv (HomotopyCategory.mk y) (HomotopyCategory.mk x)) (e ≫ f) =
          (adj_p.homEquiv (HomotopyCategory.mk y) (HomotopyCategory.mk x))
            (𝟙 (HomotopyCategory.mk x)) := by
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
        exact hR_eq.trans ((Category.comp_id _).symm.trans
          (congrArg (adj_p.unit.app (HomotopyCategory.mk y) ≫ ·)
            (R.map_id (HomotopyCategory.mk x)).symm))
      exact (adj_p.homEquiv (HomotopyCategory.mk y) (HomotopyCategory.mk x)).injective h1
    have : IsIso e := ⟨⟨f, hef, hfe⟩⟩
    have : IsIso (R.map e) := Functor.map_isIso R e
    rw [← he_unit]
    exact isIso_comp_right_iff (adj_p.unit.app (HomotopyCategory.mk y)) (R.map e)
  let H : SSet.Homotopy c (c ≫ p.inverseImage ≫ p.pushforward) :=
    { h := (c ▷ Δ[1]) ≫ η.h
      h₀ := by
        change SSet.ι₀ ≫ (c ▷ Δ[1]) ≫ η.h = c
        have hι : SSet.ι₀ ≫ (c ▷ (Δ[1] : SSet.{u + 1})) = c ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hι, Category.assoc, η.h₀, Category.comp_id]
      h₁ := by
        change SSet.ι₁ ≫ (c ▷ Δ[1]) ≫ η.h = c ≫ p.inverseImage ≫ p.pushforward
        have hι : SSet.ι₁ ≫ (c ▷ (Δ[1] : SSet.{u + 1})) = c ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [← Category.assoc, hι, Category.assoc, η.h₁]
      rel := ((SSet.Subcomplex.isInitialBot (X := simplicialRightCone K)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u + 1}))).hom_ext _ _ }
  let x := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
  let c_η := c ≫ p.inverseImage ≫ p.pushforward
  have hH_iso : IsIso (homMk (homEdge H (simplicialRightConeVertex K))) := by
    let : (functorSimplicialSet (simplicialRightCone K) Y).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let : (functorSimplicialSet (simplicialJoin K (Δ[0] : SSet.{u + 1})) Y).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let : (functorSimplicialSet K Y).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : ((ihom (simplicialRightCone K)).obj Y).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
    let res : (ihom (simplicialRightCone K)).obj Y ⟶ (ihom K).obj Y :=
      (pre (simplicialRightConeDiagram.app K)).app Y
    have hH_res : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (curry H.h ≫ res)))) := by
      rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
      intro k
      have hedge : ((Edge.mk' (SSet.yonedaEquiv (curry H.h ≫ res))).map
          (evalAtVertex k Y)).edge =
          (homEdge η ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)).edge := by
        rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply, homEdge_yoneda, Category.assoc]
        have h1 : curry H.h ≫ res =
            curry (((simplicialRightConeDiagram.app K ≫ c) ▷ Δ[1]) ≫ η.h) := by
          apply uncurry_injective
          change uncurry (curry ((c ▷ Δ[1]) ≫ η.h) ≫ (pre (simplicialRightConeDiagram.app K)).app Y) = _
          rw [uncurry_pre_app, uncurry_curry, uncurry_curry, ← Category.assoc, ← comp_whiskerRight]
        rw [← Category.assoc, h1, comp_evalAtVertex, uncurry_curry, ← Category.assoc]
        have hlift : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
            ((simplicialRightConeDiagram.app K ≫ c) ▷ Δ[1]) =
            lift (SSet.const ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))
              (𝟙 (Δ[1] : SSet.{u + 1})) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
        rw [hlift]
      exact isIso_homMk_of_edge_eq _ _ hedge.symm ((hη_iso_iff _).2 (hvert k))
    let E := colimitDiagrams K Y
    have hE_qcat : (E : SSet.{u + 1}).Quasicategory := by
      refine ⟨fun {n i} f h0 hn ↦ ?_⟩
      obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling (σ₀ := f ≫ E.ι) h0 hn
      have hg_mem : Subcomplex.range g ≤ E := by
        rintro ⟨⟨m⟩⟩ _ ⟨y, rfl⟩
        rw [mem_colimitDiagrams]
        intro v
        have hv_mem : g.app (op ⦋0⦌) ((Δ[n + 2] : SSet.{u + 1}).map v.op y) ∈ E.obj (op ⦋0⦌) := by
          let j : Fin (n + 3) := stdSimplex.obj₀Equiv ((Δ[n + 2] : SSet.{u + 1}).map v.op y)
          have hhorn : stdSimplex.obj₀Equiv.symm j ∈ (horn (n + 2) i).obj (op ⦋0⦌) := by
            rw [horn_obj]
            intro hset
            have hsub : (Set.univ : Set (Fin (n + 3))) ⊆ ({j, i} : Finset (Fin (n + 3))) := by
              intro k _
              have hk : k ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm j)) ∪ {i} := by
                rw [hset]; trivial
              rcases hk with ⟨t, ht⟩ | rfl
              · have ht0 : t = 0 := Fin.eq_zero t
                subst ht0
                have hkj : k = j := ht.symm
                simp [hkj]
              · simp
            have hcard : Fintype.card (Fin (n + 3)) ≤ ({j, i} : Finset (Fin (n + 3))).card := by
              calc Fintype.card (Fin (n + 3)) = (Finset.univ : Finset (Fin (n + 3))).card := rfl
                _ ≤ ({j, i} : Finset (Fin (n + 3))).card :=
                    Finset.card_le_card fun k _ ↦ hsub (Set.mem_univ k)
            have hle : ({j, i} : Finset (Fin (n + 3))).card ≤ 2 := Finset.card_le_two
            simp only [Fintype.card_fin] at hcard
            omega
          have hy_eq : (Δ[n + 2] : SSet.{u + 1}).map v.op y = stdSimplex.obj₀Equiv.symm j :=
            (Equiv.symm_apply_apply stdSimplex.obj₀Equiv _).symm
          rw [hy_eq]
          have hfg := (ConcreteCategory.congr_hom (congr_app hg (op ⦋0⦌))
            ⟨stdSimplex.obj₀Equiv.symm j, hhorn⟩).symm
          change g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
            (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, hhorn⟩).val at hfg
          rw [hfg]
          exact (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, hhorn⟩).property
        have hnat := (ConcreteCategory.congr_hom (g.naturality v.op) y).symm
        change (functorSimplicialSet (simplicialJoin K Δ[0]) Y).map v.op (g.app (op ⦋m⦌) y) =
          g.app (op ⦋0⦌) ((Δ[n + 2] : SSet.{u + 1}).map v.op y) at hnat
        rw [hnat]
        exact (mem_colimitDiagrams_vertex _).1 hv_mem
      refine ⟨Subcomplex.lift g hg_mem, (cancel_mono E.ι).1 ?_⟩
      rw [Category.assoc, Subcomplex.lift_ι, hg]
    have hResEquiv : SSet.categoricalEquivalences (colimitDiagramRestriction K Y) :=
      LiteralColimitPreservingPresentability.categoricalEquivalences_colimitDiagramRestriction
        (fun d ↦ p.targetTopos.admitsSmallColimits d)
    let eH : Edge ((functorSimplicialSetVertexEquiv (simplicialRightCone K) Y).symm c)
        ((functorSimplicialSetVertexEquiv (simplicialRightCone K) Y).symm c_η) :=
      (functorSimplicialSetEdgeEquiv c c_η).symm H
    let fH : (Δ[1] : SSet.{u + 1}) ⟶ functorSimplicialSet (simplicialRightCone K) Y :=
      SSet.yonedaEquiv.symm eH.edge
    have hfH_eq : fH = curry H.h := by
      apply uncurry_injective
      rw [uncurry_curry]
      change functorSimplicialSetSimplexEquiv (simplicialRightCone K) Y ⦋1⦌ eH.edge = H.h
      exact congrArg SSet.RelativeMorphism.Homotopy.h
        ((functorSimplicialSetEdgeEquiv c c_η).apply_symm_apply H)
    have hfH_mem : Subcomplex.range fH ≤ E := by
      rintro ⟨⟨m⟩⟩ _ ⟨y, rfl⟩
      rw [mem_colimitDiagrams]
      intro v
      have hnat := ConcreteCategory.congr_hom (fH.naturality v.op) y
      change (functorSimplicialSet (simplicialJoin K Δ[0]) Y).map v.op (fH.app (op ⦋m⦌) y) =
        fH.app (op ⦋0⦌) ((Δ[1] : SSet.{u + 1}).map v.op y) at hnat
      rw [hnat]
      obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u + 1}).map v.op y)
      rw [← hi]
      fin_cases i
      · change IsColimitDiagram (functorSimplicialSetVertexEquiv (simplicialRightCone K) Y
          (fH.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        have hv0 : fH.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            (functorSimplicialSetVertexEquiv (simplicialRightCone K) Y).symm c := by
          have h : fH.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
              SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ fH) := by
            rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
          rw [h, SSet.stdSimplex.yonedaEquiv_δ_comp fH 1, Equiv.apply_symm_apply]
          exact eH.src_eq
        rw [hv0, Equiv.apply_symm_apply]
        exact hc
      · change IsColimitDiagram (functorSimplicialSetVertexEquiv (simplicialRightCone K) Y
          (fH.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
        have hv1 : fH.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            (functorSimplicialSetVertexEquiv (simplicialRightCone K) Y).symm c_η := by
          have h : fH.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
              SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ fH) := by
            rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
          rw [h, SSet.stdSimplex.yonedaEquiv_δ_comp fH 0, Equiv.apply_symm_apply]
          exact eH.tgt_eq
        rw [hv1, Equiv.apply_symm_apply]
        exact hcomp_colim
    let fH' : (Δ[1] : SSet.{u + 1}) ⟶ (E : SSet.{u + 1}) := Subcomplex.lift fH hfH_mem
    let e' := Edge.mk' (SSet.yonedaEquiv fH')
    have hmap_res : (e'.map (colimitDiagramRestriction K Y)).edge =
        (Edge.mk' (SSet.yonedaEquiv (curry H.h ≫ res))).edge := by
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
        FunctorFilteredColimits.colimitDiagramRestriction_eq]
      change SSet.yonedaEquiv (fH' ≫ E.ι ≫ res) = SSet.yonedaEquiv (curry H.h ≫ res)
      rw [← Category.assoc, Subcomplex.lift_ι, hfH_eq]
    have hIso_map : IsIso ((mapHomotopyCategory (colimitDiagramRestriction K Y)).map (homMk e')) := by
      rw [mapHomotopyCategory_map_homMk]
      exact isIso_homMk_of_edge_eq _ _ hmap_res.symm hH_res
    have : (mapHomotopyCategory (colimitDiagramRestriction K Y)).IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        hResEquiv).isEquivalence_mapHomotopyCategory
    have hIso_e' : IsIso (homMk e') :=
      isIso_of_reflects_iso (homMk e') (mapHomotopyCategory (colimitDiagramRestriction K Y))
    let evApex : (E : SSet.{u + 1}) ⟶ Y :=
      E.ι ≫ (evalAtVertex (simplicialRightConeVertex K) Y :
        functorSimplicialSet (simplicialRightCone K) Y ⟶ Y)
    have hIso_eval : IsIso ((mapHomotopyCategory evApex).map (homMk e')) :=
      Functor.map_isIso _ _
    rw [mapHomotopyCategory_map_homMk] at hIso_eval
    have hedge_apex : (e'.map evApex).edge =
        (homEdge H (simplicialRightConeVertex K)).edge := by
      rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
      dsimp only [evApex]
      rw [← Category.assoc, Subcomplex.lift_ι, hfH_eq]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply, homEdge_yoneda, comp_evalAtVertex, uncurry_curry]
    exact isIso_homMk_of_edge_eq _ _ hedge_apex hIso_eval
  have hcomp_eq : (homEdge H (simplicialRightConeVertex K)).edge = (homEdge η x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, homEdge_yoneda]
    dsimp only [H, x]
    rw [← Category.assoc]
    have hlift : lift (SSet.const (simplicialRightConeVertex K)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        (c ▷ Δ[1]) = lift (SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))
          (𝟙 (Δ[1] : SSet.{u + 1})) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    rw [hlift]
  exact (hη_iso_iff x).1 (isIso_homMk_of_edge_eq _ _ hcomp_eq hH_iso)

/-- **Unconditional filtered-colimit closure of unit invertibility for proper morphisms.**
If `p : X ⟶ Y` is a proper geometric morphism (HTT Definition 7.3.1.4), then `p_*` preserves small
filtered colimits by `ProperFilteredColimits.isKappaContinuousOfSize_of_isProperGeometricMorphism`
(HTT Remark 7.3.1.5), so the unit `η_p` is an isomorphism at the colimit of any small filtered
diagram on whose vertices `η_p` is an isomorphism. -/
theorem isIso_unit_of_isColimitDiagram_filtered_of_isProper
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hK : IsKappaFiltered K Cardinal.aleph0.{u})
    (c : simplicialRightCone K ⟶ Y) (hc : IsColimitDiagram c)
    (hvert : ∀ k : K _⦋0⦌,
      IsIso (adj_p.unit.app
        (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)))) :
    IsIso (adj_p.unit.app
      (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))) :=
  isIso_unit_of_isColimitDiagram_filtered
    (ProperFilteredColimits.isKappaContinuousOfSize_of_isProperGeometricMorphism p hp)
    adj_p hK c hc hvert

private theorem small_smallSubcomplex_aleph0 (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    Small.{u} (SmallSubcomplex K Cardinal.aleph0.{u}) := by
  have hKN : Small.{u} K.N :=
    small_of_injective (β := Σ n : ℕ, K _⦋n⦌) (f := fun s ↦ ⟨s.dim, s.simplex⟩) fun s t h ↦ by
      apply (SSet.N.ext_iff s t).2
      have hS : ∀ {a b : K.S}, a.dim = b.dim → HEq a.simplex b.simplex → a = b := by
        rintro ⟨x⟩ ⟨y⟩ hdim hsimp
        dsimp at hdim hsimp
        subst hdim
        cases eq_of_heq hsimp
        rfl
      exact hS (congrArg Sigma.fst h) (Sigma.mk.inj_iff.1 h).2
  have hFinKN : Small.{u} (Finset K.N) :=
    small_of_injective (β := Finset (Shrink.{u} K.N))
      (f := fun s ↦ s.map (equivShrink.{u} K.N).toEmbedding)
      (Finset.map_injective _)
  let toFinset (A : SmallSubcomplex K Cardinal.aleph0.{u}) : Finset K.N :=
    have hFinA : Finite (A.val : SSet.{u + 1}).N := by
      have : (A.val : SSet.{u + 1}).Finite :=
        (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff (A.val : SSet.{u + 1})).1
          A.property
      infer_instance
    let S : Set K.N := {x | x.simplex ∈ A.val.obj (op ⦋x.dim⦌)}
    have hFinS : S.Finite := by
      have : Finite S := Finite.of_injective
        (f := fun x : S ↦ (SSet.N.mk ⟨x.val.simplex, x.property⟩
          ((SSet.Subcomplex.mem_nonDegenerate_iff A.val _).2 x.val.nonDegenerate) :
            (A.val : SSet.{u + 1}).N))
        fun x y h ↦ Subtype.ext ((SSet.N.ext_iff _ _).2
          (congrArg (fun z : (A.val : SSet.{u + 1}).N ↦ SSet.S.map A.val.ι z.toS) h))
      exact Set.toFinite S
    hFinS.toFinset
  refine small_of_injective (f := toFinset) fun A B hAB ↦ Subtype.ext ?_
  have hSet : ∀ x : K.N, x.simplex ∈ A.val.obj (op ⦋x.dim⦌) ↔
      x.simplex ∈ B.val.obj (op ⦋x.dim⦌) := by
    intro x
    have := congrArg (fun s : Finset K.N ↦ x ∈ s) hAB
    simpa [toFinset] using this
  apply le_antisymm <;> rw [SSet.Subcomplex.le_iff_contains_nonDegenerate] <;>
    intro n x hx
  · exact (hSet (SSet.N.mk x.val x.property)).1 hx
  · exact (hSet (SSet.N.mk x.val x.property)).2 hx

private theorem small_nerve_of_partialOrder (I : Type (u + 1)) [PartialOrder I] [Small.{u} I] :
    FunctorToTypes.Small.{u} (nerve I) := by
  intro d
  let n := d.unop
  have hd : d = op n := rfl
  rw [hd]
  refine small_of_injective (β := Fin (n.len + 1) → I) (f := fun σ i ↦ σ.obj i) fun σ τ h ↦ ?_
  exact ComposableArrows.ext (fun i ↦ congrFun h i) (fun _ _ ↦ Subsingleton.elim _ _)

/-- **Unit invertibility on arbitrary small colimits of subterminals (unconditional).** Let
`p : X ⟶ Y` be a proper geometric morphism such that every slice `X_{/p^* U} ⟶ Y_{/U}` is a shape
equivalence. Then for any small diagram `D : K ⟶ Y` all of whose vertices are `(-1)`-truncated,
the unit `η_p` is an isomorphism at the colimit apex of `D`. -/
theorem isIso_unit_of_small_subterminal_colimit
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (h : ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U)
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (D : K ⟶ Y) (c : simplicialRightCone K ⟶ Y)
    (hDc : simplicialRightConeDiagram.app K ≫ c = D) (hc : IsColimitDiagram c)
    (hD : ∀ k : K _⦋0⦌, IsTruncatedObject (-1) (D.app (op ⦋0⦌) k)) :
    IsIso (adj_p.unit.app
      (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))) := by
  let : Y.Quasicategory := p.targetTopos.quasicategory
  have hY_aleph0 : IsKappaClosed Y Cardinal.aleph0.{u} := by
    refine ⟨p.targetTopos.quasicategory, Cardinal.isRegular_aleph0, fun {A} hA q ↦ ?_⟩
    have : A.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff A).1 hA
    have : FunctorToTypes.Small.{u} A := fun d ↦ inferInstance
    obtain ⟨cA, hcA_base, hcA_colim⟩ := p.targetTopos.admitsSmallColimits q
    refine ⟨(simplicialUndercategoryVertexEquiv q).symm ⟨cA, hcA_base⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hcA_colim
  let F := subcomplexDiagram (smallSubcomplexFamily K Cardinal.aleph0.{u})
  obtain ⟨r, hprefix, hstage⟩ := exists_smallSubcomplexDecompositionExtension hY_aleph0 D
  obtain ⟨hnd, hdeg⟩ := smallSubcomplexFamily_simplexLiftConditions K Cardinal.isRegular_aleph0
  let x := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
  let c₀ : (simplicialUndercategory D) _⦋0⦌ := (simplicialUndercategoryVertexEquiv D).symm ⟨c, hDc⟩
  have hc₀_proj : (simplicialUndercategoryProjection D).app (op ⦋0⦌) c₀ = x := by
    have h1 := congrArg SSet.yonedaEquiv
      (simplicialUndercategoryProjection_homEquiv D (SSet.yonedaEquiv.symm c₀))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      ← simplicialUndercategoryVertexEquiv_apply_val] at h1
    have hv : (simplicialUndercategoryVertexEquiv D c₀).val = c :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [hv] at h1
    exact h1.trans (SSet.yonedaEquiv_comp _ _)
  have hc₀_init : SimplicialMap.IsHInitial c₀ := by
    apply (isInfinityColimit_iff_isHInitial D c₀).1
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hc
  obtain ⟨c_n, hc_n_proj, hc_n_init⟩ :=
    (exists_colimit_at_iff_of_simplexLiftConditions F D r hprefix hstage hnd hdeg x).1
      ⟨c₀, hc₀_proj, hc₀_init⟩
  let d_n := nerveInclusion F ≫ r
  let cn_cone : simplicialRightCone (nerve (SmallSubcomplex K Cardinal.aleph0.{u})) ⟶ Y :=
    (simplicialUndercategoryVertexEquiv d_n c_n).val
  have hcn_base : simplicialRightConeDiagram.app _ ≫ cn_cone = d_n :=
    (simplicialUndercategoryVertexEquiv d_n c_n).property
  have hcn_colim : IsColimitDiagram cn_cone :=
    (isInfinityColimit_iff_isColimitDiagram d_n c_n).1
      ((isInfinityColimit_iff_isHInitial d_n c_n).2 hc_n_init)
  have hcn_apex : cn_cone.app (op ⦋0⦌) (simplicialRightConeVertex _) = x := by
    have h1 := congrArg SSet.yonedaEquiv
      (simplicialUndercategoryProjection_homEquiv d_n (SSet.yonedaEquiv.symm c_n))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      ← simplicialUndercategoryVertexEquiv_apply_val] at h1
    rw [← hc_n_proj, h1]
    exact (SSet.yonedaEquiv_comp _ _).symm
  have : Small.{u} (SmallSubcomplex K Cardinal.aleph0.{u}) := small_smallSubcomplex_aleph0 K
  have : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex K Cardinal.aleph0.{u})) :=
    small_nerve_of_partialOrder (SmallSubcomplex K Cardinal.aleph0.{u})
  change IsIso (adj_p.unit.app (HomotopyCategory.mk x))
  rw [← hcn_apex]
  refine isIso_unit_of_isColimitDiagram_filtered
    (ProperFilteredColimits.isKappaContinuousOfSize_of_isProperGeometricMorphism p hp) adj_p
    (SmallSubcomplex.isKappaFiltered_nerve Cardinal.isRegular_aleph0) cn_cone hcn_colim fun v ↦ ?_
  let A : SmallSubcomplex K Cardinal.aleph0.{u} := v.obj 0
  have hv_eq : v = ComposableArrows.mk₀ A := ComposableArrows.ext₀ rfl
  have hvert_eq : (simplicialRightConeDiagram.app _ ≫ cn_cone).app (op ⦋0⦌) v =
      (coneMap F A ≫ r).app (op ⦋0⦌) (simplicialRightConeVertex (F.obj A).left) := by
    rw [hcn_base]
    change r.app (op ⦋0⦌) ((nerveInclusion F).app (op ⦋0⦌) v) =
      r.app (op ⦋0⦌) ((coneMap F A).app (op ⦋0⦌) (simplicialRightConeVertex (F.obj A).left))
    rw [hv_eq, coneMap_vertex F A]
    rfl
  rw [hvert_eq]
  have hFinA : (A.val : SSet.{u + 1}).Finite :=
    (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff (A.val : SSet.{u + 1})).1
      A.property
  have : FunctorToTypes.Small.{u} ((F.obj A).left) := fun d ↦ by
    change Small.{u} ((A.val : SSet.{u + 1}).obj d)
    infer_instance
  have : Finite ((F.obj A).left _⦋0⦌) := by
    change Finite ((A.val : SSet.{u + 1}) _⦋0⦌)
    infer_instance
  have hbaseA : simplicialRightConeDiagram.app (F.obj A).left ≫ (coneMap F A ≫ r) =
      (F.obj A).hom ≫ D := by
    rw [← Category.assoc, simplicialRightConeDiagram_coneMap F A, Category.assoc, hprefix]
  exact isIso_unit_of_finite_subterminal_colimit hp h adj_p ((F.obj A).hom ≫ D)
    (coneMap F A ≫ r) hbaseA (hstage A) fun k ↦ hD (((F.obj A).hom).app (op ⦋0⦌) k)

end SmallSubterminalColimits

/-! ### Section 5: Main Converse Theorems (Subterminal-Generated, `0`-Localic, and Topological Bases) -/

section MainConverse

variable {X Y : SSet.{u + 1}}

/-- Every representable presheaf on a small `0`-category `C` is `(-1)`-truncated in `𝒫(C)`. -/
private theorem isTruncatedObject_neg_one_printedYonedaVertex {C : SSet.{u}} [C.Quasicategory]
    (hC0 : IsNCategory 0 C) (a : C _⦋0⦌) :
    IsTruncatedObject (-1) (printedYonedaVertex a) := by
  refine (isTruncatedObject_printedPresheaves_iff (printedYonedaVertex a) (-1)).2 fun b ↦ ?_
  rw [← isHomotopyTruncated_rightMappingSpace_printedYonedaVertex_iff]
  have hrm : ∀ x y : C _⦋0⦌,
      IsHomotopyTruncated (-1) (rightMappingSpace x y) := by
    have h0 : ∀ x y : C _⦋0⦌,
        IsHomotopyTruncated ((0 : ℤ) - 1) (rightMappingSpace x y) :=
      ((tfae_categoricalEquivalence_isNCategory (C := C) (n := 0) (by omega)).out 2 3).1
        (show ∃ (D : SSet.{u}) (f : D ⟶ C),
            IsNCategory 0 D ∧ SimplicialMap.IsCategoricalEquivalence f from
          ⟨C, 𝟙 C, hC0, SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 C)⟩)
    simpa using h0
  have hU : IsTruncatedObject (-1)
      (C := (SSet.uliftFunctor.{u + 1, u}).obj C) (ULift.up a) :=
    (isTruncatedObject_uliftFunctor_iff.{u, u + 1} a).2 fun x ↦ hrm x a
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
        (printedYonedaEmbedding C)).1 (printedYonedaEmbedding_isFullyFaithful (A := C))
        (ULift.up b : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌)
        (ULift.up a : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌))) (-1)).1 (hU (ULift.up b))

/-- If `Y` is a left-exact localization of `𝒫(C)` for a small `0`-category `C`, then every object
of `Y` is isomorphic in `hY` to a small colimit of `(-1)`-truncated objects of `Y`. -/
theorem exists_small_subterminal_colimit_of_leftExactLocalization
    {C : SSet.{u}} [C.Quasicategory] (hC0 : IsNCategory 0 C)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ Y}
    {G : Y ⟶ PresheafAmbient.presheaves.{u, u + 1} C}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hLex : IsLeftExact L) (F : Y _⦋0⦌) :
    let : Y.Quasicategory := hY.quasicategory
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K) (D : K ⟶ Y)
      (c : simplicialRightCone K ⟶ Y),
      simplicialRightConeDiagram.app K ≫ c = D ∧
      IsColimitDiagram c ∧
      (∀ k : K _⦋0⦌, IsTruncatedObject (-1) (D.app (op ⦋0⦌) k)) ∧
      Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        HomotopyCategory.mk F) := by
  let : Y.Quasicategory := hY.quasicategory
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let e : printedPresheaves C ≅ PresheafAmbient.presheaves.{u, u + 1} C :=
    (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).symm
  let L' : printedPresheaves C ⟶ Y := e.hom ≫ L
  let G' : Y ⟶ printedPresheaves C := G ≫ e.inv
  have hAdj' : IsQuasicategoryLeftAdjoint L' G' :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso e) hAdj
  have hLex' : IsLeftExact L' :=
    (isLeftExact_of_isIso e.hom).comp hLex
  have hG' : SimplicialMap.IsFullyFaithful G' :=
    SimplicialMap.IsFullyFaithful.comp hG
      ((isQuasicategoryLeftAdjoint_of_iso e.symm).isFullyFaithful_iff_areHomotopic_id.2
        (e.inv_hom_id ▸ AreHomotopic.refl _))
  obtain ⟨adj'⟩ := hAdj'.nonempty_adjunction
  obtain ⟨ffG'⟩ := hG'.ordinary
  have : (mapHomotopyCategory G').Full := ffG'.full
  have : (mapHomotopyCategory G').Faithful := ffG'.faithful
  have : IsIso (adj'.counit.app (HomotopyCategory.mk F)) := inferInstance
  let P : (printedPresheaves C) _⦋0⦌ := G'.app (op ⦋0⦌) F
  let K := printedYonedaDensityIndex C P
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C P
  refine ⟨K, inferInstance, printedYonedaDensityDiagram C P ≫ L',
    printedYonedaDensityCone C P ≫ L', ?_, ?_, fun k ↦ ?_, ⟨?_⟩⟩
  · rw [← Category.assoc, printedYonedaDensityCone_diagram]
  · exact hAdj'.isColimitDiagram_comp _ (isColimitDiagram_printedYonedaDensityCone C P)
  · have htr : IsTruncatedObject (-1) ((printedYonedaDensityDiagram C P).app (op ⦋0⦌) k) := by
      change IsTruncatedObject (-1) (printedYonedaVertex
        (((PointwiseKanExtension.linkProjection (printedYonedaEmbedding C)
          (SSet.const (X := (Δ[0] : SSet.{u + 1})) P)).app (op ⦋0⦌) k).down))
      exact isTruncatedObject_neg_one_printedYonedaVertex hC0 _
    exact hLex'.isTruncatedObject_map (presheaves_hasFiniteLimits C) (-1) htr
  · have hapex : (printedYonedaDensityCone C P).app (op ⦋0⦌) (simplicialRightConeVertex K) = P := by
      have h1 := printedYonedaDensityCone_apex C P
      exact (SSet.yonedaEquiv_comp (simplicialRightConePoint.app K)
        (printedYonedaDensityCone C P)).symm.trans
        ((congrArg SSet.yonedaEquiv h1).trans (SSet.yonedaEquiv_const P))
    have hapexL : (printedYonedaDensityCone C P ≫ L').app (op ⦋0⦌)
        (simplicialRightConeVertex K) = L'.app (op ⦋0⦌) P := by
      change L'.app (op ⦋0⦌) ((printedYonedaDensityCone C P).app (op ⦋0⦌)
        (simplicialRightConeVertex K)) = L'.app (op ⦋0⦌) P
      rw [hapex]
    rw [hapexL]
    exact asIso (adj'.counit.app (HomotopyCategory.mk F))

/-- Every object of a `0`-localic ∞-topos is isomorphic in `hY` to a small colimit of
`(-1)`-truncated objects. -/
theorem exists_small_subterminal_colimit_of_isLocalic_zero
    (hY : IsLocalic.{u, u + 1} 0 Y) (F : Y _⦋0⦌) :
    let : Y.Quasicategory := hY.1.quasicategory
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K) (D : K ⟶ Y)
      (c : simplicialRightCone K ⟶ Y),
      simplicialRightConeDiagram.app K ≫ c = D ∧
      IsColimitDiagram c ∧
      (∀ k : K _⦋0⦌, IsTruncatedObject (-1) (D.app (op ⦋0⦌) k)) ∧
      Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        HomotopyCategory.mk F) := by
  let : Y.Quasicategory := hY.1.quasicategory
  obtain ⟨C, _, hC0, _, L, hL⟩ := (localicPresheafCharacterization.{u, u + 1} 0 Y).1 hY
  obtain ⟨G, hAdj, hG⟩ := hL.1
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
      (functorSimplicialSet_quasicategory _ _)
  have hFin : ∀ (A : SSet.{u + 1}) [A.Finite]
      (p : A ⟶ PresheafAmbient.presheaves.{u, u + 1} C), ∃ c, IsInfinityLimit p c :=
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, u + 1} C)
  have hLex : IsLeftExact L := isLeftExact_of_isTopologicalLocalization L hFin hL
  exact exists_small_subterminal_colimit_of_leftExactLocalization hC0 hY.1 hAdj hG hLex F

/-- Every object of `Shv(T)` for ANY small topological space `T` (no separation, compactness,
dimension, enough-points, or hypercompleteness assumptions) is isomorphic in `hShv(T)` to a small
colimit of `(-1)`-truncated objects. -/
theorem exists_small_subterminal_colimit_sheavesOfSpace
    {T : Type (u + 1)} [TopologicalSpace T] [Small.{u} T]
    (F : (sheavesOfSpace T spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let : (sheavesOfSpace T spaces.{u} : SSet.{u + 1}).Quasicategory :=
      (isInfinityTopos_sheavesOfSpace T).quasicategory
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (D : K ⟶ (sheavesOfSpace T spaces.{u} : SSet.{u + 1}))
      (c : simplicialRightCone K ⟶ (sheavesOfSpace T spaces.{u} : SSet.{u + 1})),
      simplicialRightConeDiagram.app K ≫ c = D ∧
      IsColimitDiagram c ∧
      (∀ k : K _⦋0⦌, IsTruncatedObject (-1) (D.app (op ⦋0⦌) k)) ∧
      Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        HomotopyCategory.mk F) := by
  let : (sheavesOfSpace T spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace T).quasicategory
  let A := nerve (LocallyCompactProductToposPullback.OpensSmall T)
  have hA0 : IsNCategory 0 A := isNCategory_zero_nerve _
  let : A.Quasicategory := hA0.quasicategory
  let : ((ihom (nerve (TopologicalSpace.Opens T)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} A).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
      (functorSimplicialSet_quasicategory _ _)
  let e := LocallyCompactProductToposPullback.opensPresheavesIso T
  obtain ⟨a, ha, halex⟩ := exists_leftAdjoint_sheavesOfSpace_ι T
  have hAdj : IsQuasicategoryLeftAdjoint (e.hom ≫ a) ((sheavesOfSpace T spaces.{u}).ι ≫ e.inv) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso e) ha
  have hG : SimplicialMap.IsFullyFaithful ((sheavesOfSpace T spaces.{u}).ι ≫ e.inv) :=
    SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _)
      ((isQuasicategoryLeftAdjoint_of_iso e.symm).isFullyFaithful_iff_areHomotopic_id.2
        (e.inv_hom_id ▸ AreHomotopic.refl _))
  have hLex : IsLeftExact (e.hom ≫ a) :=
    (isLeftExact_of_isIso e.hom).comp halex
  exact exists_small_subterminal_colimit_of_leftExactLocalization hA0
    (isInfinityTopos_sheavesOfSpace T) hAdj hG hLex F

/-- **HTT Remark 7.3.6.7 converse for subterminal-generated ∞-topoi (unconditional).** Let
`p : X ⟶ Y` be a proper geometric morphism. If every object of `Y` is a small colimit of
`(-1)`-truncated objects and every slice `X_{/p^* U} ⟶ Y_{/U}` is a shape equivalence, then `p` is
cell-like. -/
theorem isToposCellLike_of_forall_isShapeEquivalence_slice_of_exists_subterminal_colimit
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (hsub : let : Y.Quasicategory := p.targetTopos.quasicategory
      ∀ F : Y _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
        (D : K ⟶ Y) (c : simplicialRightCone K ⟶ Y),
        simplicialRightConeDiagram.app K ≫ c = D ∧
        IsColimitDiagram c ∧
        (∀ k : K _⦋0⦌, IsTruncatedObject (-1) (D.app (op ⦋0⦌) k)) ∧
        Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
          HomotopyCategory.mk F))
    (h : ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U) :
    IsToposCellLike IsProperGeometricMorphism p := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  refine ⟨hp, ?_⟩
  obtain ⟨adj_p⟩ := p.adjunction.nonempty_adjunction
  refine (p.adjunction.isFullyFaithful_iff_isIso_unit adj_p).2 fun F ↦ ?_
  induction F using HomotopyCategory.rec with
  | mk F =>
    obtain ⟨K, _, D, c, hDc, hc, hD, ⟨iso⟩⟩ := hsub F
    exact (NatTrans.isIso_app_iff_of_iso adj_p.unit iso).1
      (isIso_unit_of_small_subterminal_colimit hp h adj_p D c hDc hc hD)

/-- **HTT Remark 7.3.6.7 biconditional (with colimit-generating set `A`) for subterminal-generated
∞-topoi (unconditional).** -/
theorem isToposCellLike_iff_forall_isShapeEquivalence_slice_of_exists_subterminal_colimit
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (hsub : let : Y.Quasicategory := p.targetTopos.quasicategory
      ∀ F : Y _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
        (D : K ⟶ Y) (c : simplicialRightCone K ⟶ Y),
        simplicialRightConeDiagram.app K ≫ c = D ∧
        IsColimitDiagram c ∧
        (∀ k : K _⦋0⦌, IsTruncatedObject (-1) (D.app (op ⦋0⦌) k)) ∧
        Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
          HomotopyCategory.mk F))
    {A : Set (Y _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{u} A) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ U ∈ A, ∀ q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U := by
  constructor
  · intro hcl U _ q_U
    exact isShapeEquivalence_sliceGeometricMorphism_of_isToposCellLike p hcl U q_U
  · intro h
    exact isToposCellLike_of_forall_isShapeEquivalence_slice_of_exists_subterminal_colimit hp
      hsub ((forall_isShapeEquivalence_slice_iff_of_generatesUnderSmallColimits p hA).1 h)

/-- **HTT Remark 7.3.6.7 for arbitrary `0`-localic ∞-topoi (unconditional, no hypercompleteness,
no enough points).** Let `Y` be ANY `0`-localic ∞-topos (including all pointless locales and all
non-hypercomplete `0`-localic ∞-topoi), let `p : X ⟶ Y` be a proper geometric morphism, and let `A`
generate `Y` under small colimits. Then `p` is cell-like if and only if `X_{/p^* U} ⟶ Y_{/U}` is a
shape equivalence for all `U ∈ A`. -/
theorem isToposCellLike_iff_forall_isShapeEquivalence_slice_of_isLocalic_zero
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (hY : IsLocalic.{u, u + 1} 0 Y)
    {A : Set (Y _⦋0⦌)} (hA : GeneratesUnderSmallColimits.{u} A) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ U ∈ A, ∀ q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U :=
  isToposCellLike_iff_forall_isShapeEquivalence_slice_of_exists_subterminal_colimit hp
    (exists_small_subterminal_colimit_of_isLocalic_zero hY) hA

/-- **HTT Remark 7.3.6.7 for arbitrary topological spaces `Shv(T)` (unconditional, no separation,
no paracompactness, no covering dimension, no enough points, no hypercompleteness).** Let `T` be
ANY `u`-small topological space, let `p : X ⟶ Shv(T)` be a proper geometric morphism, and let `A`
generate `Shv(T)` under small colimits. Then `p` is cell-like if and only if
`X_{/p^* U} ⟶ Shv(T)_{/U}` is a shape equivalence for all `U ∈ A`. -/
theorem isToposCellLike_iff_forall_isShapeEquivalence_slice_of_sheavesOfSpace
    {T : Type (u + 1)} [TopologicalSpace T] [Small.{u} T]
    {p : GeometricMorphism.{u, u + 1} X (sheavesOfSpace T spaces.{u} : SSet.{u + 1})}
    (hp : IsProperGeometricMorphism p)
    {A : Set ((sheavesOfSpace T spaces.{u} : SSet.{u + 1}) _⦋0⦌)}
    (hA : GeneratesUnderSmallColimits.{u} A) :
    IsToposCellLike IsProperGeometricMorphism p ↔
      ∀ U ∈ A, ∀ q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u},
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U :=
  isToposCellLike_iff_forall_isShapeEquivalence_slice_of_exists_subterminal_colimit hp
    exists_small_subterminal_colimit_sheavesOfSpace hA

/-- **HTT Remark 7.3.6.7 converse for bases covered by subterminal-generated ∞-topoi
(unconditional).** If `Y` admits a jointly conservative family of geometric morphisms
`g_i : Z_i ⟶ Y` from subterminal-generated ∞-topoi `Z_i` (for instance `0`-localic or topological
sheaf ∞-topoi, such as vertex evaluations `Shv(T) ⟶ Fun(K, Shv(T))`), then any proper geometric
morphism `p : X ⟶ Y` whose slices are shape equivalences is cell-like. This strictly generalizes
`CellLikeSliceShapeEquivalence.isToposCellLike_of_forall_isShapeEquivalence_slice_of_jointlyConservative`
beyond hypercomplete bases. -/
theorem isToposCellLike_of_forall_isShapeEquivalence_slice_of_jointlyConservative_subterminal
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    {ι : Type*} (Zi : ι → SSet.{u + 1}) (g : ∀ i, GeometricMorphism.{u, u + 1} (Zi i) Y)
    (hcons : ∀ ⦃A B : Y _⦋0⦌⦄ (e : Y.Edge A B),
      (let : Y.Quasicategory := p.targetTopos.quasicategory
       ∀ i, let : (Zi i).Quasicategory := (g i).sourceTopos.quasicategory
         IsIso (homMk (e.map (g i).inverseImage))) →
      let : Y.Quasicategory := p.targetTopos.quasicategory
      IsIso (homMk e))
    (hsub : ∀ i, let : (Zi i).Quasicategory := (g i).sourceTopos.quasicategory
      ∀ F : (Zi i) _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
        (D : K ⟶ Zi i) (c : simplicialRightCone K ⟶ Zi i),
        simplicialRightConeDiagram.app K ≫ c = D ∧
        IsColimitDiagram c ∧
        (∀ k : K _⦋0⦌, IsTruncatedObject (-1) (D.app (op ⦋0⦌) k)) ∧
        Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
          HomotopyCategory.mk F))
    (h : ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U) :
    IsToposCellLike IsProperGeometricMorphism p := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  refine ⟨hp, ?_⟩
  obtain ⟨adj_p⟩ := p.adjunction.nonempty_adjunction
  refine (p.adjunction.isFullyFaithful_iff_isIso_unit adj_p).2 fun F ↦ ?_
  induction F using HomotopyCategory.rec with
  | mk F =>
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (adj_p.unit.app (HomotopyCategory.mk F))
    rw [← he]
    refine hcons e fun i ↦ ?_
    obtain ⟨X', g', p', hpb⟩ := CellLikeToposFibres.exists_isToposFiberProduct p (g i)
    obtain ⟨σ, hσ, hT, hB, hL', hR⟩ := id hpb
    let : X'.Quasicategory := p'.sourceTopos.quasicategory
    let : (Zi i).Quasicategory := p'.targetTopos.quasicategory
    have hp' : IsProperGeometricMorphism p' :=
      isProperGeometricMorphism_of_isPullbackSquare σ hσ hL' hR hp
    have h_i : ∀ (U : (Zi i) _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
        ToposShape.IsShapeEquivalence (sliceGeometricMorphism p' U) q_U :=
      forall_isShapeEquivalence_slice_of_isToposFiberProduct hp h hpb
    have hcl_i : IsToposCellLike IsProperGeometricMorphism p' :=
      isToposCellLike_of_forall_isShapeEquivalence_slice_of_exists_subterminal_colimit
        hp' (hsub i) h_i
    obtain ⟨adj_p'⟩ := p'.adjunction.nonempty_adjunction
    have hunit_i : IsIso (adj_p'.unit.app
        ((mapHomotopyCategory (g i).inverseImage).obj (HomotopyCategory.mk F))) :=
      (p'.adjunction.isFullyFaithful_iff_isIso_unit adj_p').1 hcl_i.2 _
    have hmap_i := (isIso_map_unit_app_iff_of_isPullbackSquare hp hσ hT hB hL' hR adj_p adj_p'
      (HomotopyCategory.mk F)).2 hunit_i
    rwa [← he, mapHomotopyCategory_map_homMk] at hmap_i

end MainConverse

/-! ### Section 6: Effective-Epimorphism Slice Conservativity and Locally Constant Descent -/

section EffectiveEpiDescent

variable {X Y : SSet.{u + 1}}

/-- **Effective-epimorphism slice conservativity (all ∞-topoi, no hypercompleteness).**
If `ut : Edge U t` is an effective epimorphism to a final object `t` of an ∞-topos `X`, then the
étale slice inverse image `π_U^* : X ⟶ X_{/U}` is conservative on edges of `X`. -/
theorem isIso_of_isIso_sliceInverseImage_of_isEffectiveEpimorphism
    (hX : IsInfinityTopos.{u, u + 1} X) {U t : X _⦋0⦌} (ht : IsFinal X t)
    {ut : Edge U t} (hut : IsEffectiveEpimorphism ut)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    {A B : X _⦋0⦌} (e : Edge A B)
    (hOpen : IsIso (homMk (e.map π_U.inverseImage))) :
    IsIso (homMk e) := by
  let : X.Quasicategory := hX.quasicategory
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  let r := π_U.inverseImage
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ_U
  obtain ⟨ε, -, hε⟩ := exists_counit η hη
  have hGe : IsIso (homMk (e.map (r ≫ sliceProj U))) :=
    Functor.map_isIso (mapHomotopyCategory (sliceProj U)) (homMk (e.map r))
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨bt, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk B))
  obtain ⟨sq, hsq, hsq'⟩ := isPullbackSquare_counit U ε
    hX.connectivityAmbient.isCartesianFibration hε ht B ut bt
  have hεB : IsEffectiveEpimorphism (homEdge ε B) :=
    IsEffectiveEpimorphism.baseChange_of_isPullbackSquare
      hX.connectivityAmbient.hasUniversalColimitsOfShape
      hX.connectivityAmbient.exists_isInfinityColimit
      ((isPullbackSquare_swap sq).2 hsq)
      hsq'.swap.right.symm hsq'.swap.left.symm hut
  let N := (arr e ▷ (Δ[1] : SSet.{u + 1})) ≫ ε.h
  have hN : IsSquareWithSides N (e.map (r ≫ sliceProj U)) (homEdge ε A) (homEdge ε B) e :=
    isSquareWithSides_homotopy ε e
  have hNpb : IsPullbackSquare N := isPullbackSquare_counit_nat hX ε hε e
  exact isIso_of_pullbackSquare_effectiveEpimorphism
    hX.connectivityAmbient.hasUniversalColimitsOfShape
    hX.connectivityAmbient.exists_isInfinityColimit
    hNpb hN.left.symm hN.right.symm hN.bottom.symm hεB hGe

/-- **Unit invertibility on objects trivialized to constant sheaves along a jointly conservative
family (unconditional, arbitrary ∞-topos).** Let `p : X ⟶ Y` be a proper geometric morphism over
an arbitrary ∞-topos `Y` whose slices are shape equivalences. If `{g_i : Z_i ⟶ Y}` is a jointly
conservative family of geometric morphisms such that each `g_i^*(F)` is isomorphic in `h(Z_i)` to
a constant sheaf `q_i^*(K_i)` (with `K_i` allowed to vary with `i`), then the unit
`η_p(F) : F ⟶ p_* p^* F` is an isomorphism. -/
theorem isIso_unit_of_jointlyConservative_constant
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (h : ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U)
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    {ι : Type*} (Zi : ι → SSet.{u + 1}) (g : ∀ i, GeometricMorphism.{u, u + 1} (Zi i) Y)
    (hcons : ∀ ⦃A B : Y _⦋0⦌⦄ (e : Y.Edge A B),
      (let : Y.Quasicategory := p.targetTopos.quasicategory
       ∀ i, let : (Zi i).Quasicategory := (g i).sourceTopos.quasicategory
         IsIso (homMk (e.map (g i).inverseImage))) →
      let : Y.Quasicategory := p.targetTopos.quasicategory
      IsIso (homMk e))
    {F : Y _⦋0⦌}
    (hconst : ∀ i, ∃ (q_i : GeometricMorphism.{u, u + 1} (Zi i) spaces.{u})
      (K_i : spaces.{u} _⦋0⦌),
      let : (Zi i).Quasicategory := (g i).sourceTopos.quasicategory
      Nonempty (HomotopyCategory.mk ((g i).inverseImage.app (op ⦋0⦌) F) ≅
        HomotopyCategory.mk (q_i.inverseImage.app (op ⦋0⦌) K_i))) :
    IsIso (adj_p.unit.app (HomotopyCategory.mk F)) := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (adj_p.unit.app (HomotopyCategory.mk F))
  rw [← he]
  refine hcons e fun i ↦ ?_
  obtain ⟨X', g', p', hpb⟩ := CellLikeToposFibres.exists_isToposFiberProduct p (g i)
  obtain ⟨σ, hσ, hT, hB, hL', hR⟩ := id hpb
  let : X'.Quasicategory := p'.sourceTopos.quasicategory
  let : (Zi i).Quasicategory := p'.targetTopos.quasicategory
  obtain ⟨adj_p'⟩ := p'.adjunction.nonempty_adjunction
  obtain ⟨q⟩ := IsInfinityTopos.nonempty_geometricMorphism_to_spaces p.targetTopos
  obtain ⟨q_i, K_i, ⟨iso⟩⟩ := hconst i
  have hconst_i : IsIso (adj_p'.unit.app
      ((mapHomotopyCategory q_i.inverseImage).obj (HomotopyCategory.mk K_i))) :=
    forall_isIso_unit_constant_of_isToposFiberProduct hp q adj_p
      ((forall_isShapeEquivalence_slice_iff_forall_isIso_unit_constant p q adj_p).1 h) hpb
      q_i adj_p' (HomotopyCategory.mk K_i)
  have hunit_i : IsIso (adj_p'.unit.app
      ((mapHomotopyCategory (g i).inverseImage).obj (HomotopyCategory.mk F))) :=
    (NatTrans.isIso_app_iff_of_iso adj_p'.unit iso).2 hconst_i
  have hmap := (isIso_map_unit_app_iff_of_isPullbackSquare hp hσ hT hB hL' hR adj_p adj_p'
    (HomotopyCategory.mk F)).2 hunit_i
  rwa [← he, mapHomotopyCategory_map_homMk] at hmap

/-- **Unit invertibility on locally constant objects (unconditional, arbitrary ∞-topos).**
Let `p : X ⟶ Y` be a proper geometric morphism over an arbitrary ∞-topos `Y` whose slices are shape
equivalences. If `F : Y _⦋0⦌` is locally constant — i.e., there exists an effective epimorphism
`U ⟶ t` to a final object `t` of `Y` such that `π_U^*(F)` is isomorphic in `h(Y_{/U})` to a
constant sheaf `q_U^*(K)` — then the unit `η_p(F) : F ⟶ p_* p^* F` is an isomorphism. -/
theorem isIso_unit_of_locally_constant
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (h : ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U)
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    {F U t : Y _⦋0⦌} (ht : IsFinal Y t) {ut : Edge U t} (hut : IsEffectiveEpimorphism ut)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u})
    {K : spaces.{u} _⦋0⦌}
    (hiso : let : (sliceOver U).Quasicategory := π_U.sourceTopos.quasicategory
      Nonempty (HomotopyCategory.mk (π_U.inverseImage.app (op ⦋0⦌) F) ≅
        HomotopyCategory.mk (q_U.inverseImage.app (op ⦋0⦌) K))) :
    IsIso (adj_p.unit.app (HomotopyCategory.mk F)) :=
  isIso_unit_of_jointlyConservative_constant hp h adj_p
    (fun _ : Unit ↦ sliceOver U) (fun _ ↦ π_U)
    (fun _ _ e he ↦
      isIso_of_isIso_sliceInverseImage_of_isEffectiveEpimorphism p.targetTopos ht hut hπ_U e
        (he ()))
    (fun _ ↦ ⟨q_U, K, hiso⟩)

/-- **Unit invertibility on locally subterminal-generated objects (unconditional, arbitrary
∞-topos).** Let `p : X ⟶ Y` be a proper geometric morphism over an arbitrary ∞-topos `Y` whose
slices are shape equivalences. If there exists an effective epimorphism `U ⟶ t` to a final object
`t` of `Y` such that `π_U^*(F)` is a small colimit of `(-1)`-truncated objects in `Y_{/U}`, then
the unit `η_p(F) : F ⟶ p_* p^* F` is an isomorphism. -/
theorem isIso_unit_of_locally_subterminal_colimit
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    (h : ∀ (U : Y _⦋0⦌) (q_U : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q_U)
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    {F U t : Y _⦋0⦌} (ht : IsFinal Y t) {ut : Edge U t} (hut : IsEffectiveEpimorphism ut)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (D : K ⟶ sliceOver U) (c : simplicialRightCone K ⟶ sliceOver U)
    (hDc : simplicialRightConeDiagram.app K ≫ c = D) (hc : IsColimitDiagram c)
    (hD : let : (sliceOver U).Quasicategory := π_U.sourceTopos.quasicategory
      ∀ k : K _⦋0⦌, IsTruncatedObject (-1) (D.app (op ⦋0⦌) k))
    (hiso : let : (sliceOver U).Quasicategory := π_U.sourceTopos.quasicategory
      Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        HomotopyCategory.mk (π_U.inverseImage.app (op ⦋0⦌) F))) :
    IsIso (adj_p.unit.app (HomotopyCategory.mk F)) := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  let : (sliceOver U).Quasicategory := π_U.sourceTopos.quasicategory
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (adj_p.unit.app (HomotopyCategory.mk F))
  rw [← he]
  refine isIso_of_isIso_sliceInverseImage_of_isEffectiveEpimorphism p.targetTopos ht hut hπ_U e ?_
  obtain ⟨X', g', p', hpb⟩ := CellLikeToposFibres.exists_isToposFiberProduct p π_U
  obtain ⟨σ, hσ, hT, hB, hL', hR⟩ := id hpb
  let : X'.Quasicategory := p'.sourceTopos.quasicategory
  have hp' : IsProperGeometricMorphism p' :=
    isProperGeometricMorphism_of_isPullbackSquare σ hσ hL' hR hp
  have h_U : ∀ (V : (sliceOver U) _⦋0⦌) (q_V : GeometricMorphism.{u, u + 1} (sliceOver V) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p' V) q_V :=
    forall_isShapeEquivalence_slice_of_isToposFiberProduct hp h hpb
  obtain ⟨adj_p'⟩ := p'.adjunction.nonempty_adjunction
  obtain ⟨iso⟩ := hiso
  have hunit_U : IsIso (adj_p'.unit.app
      ((mapHomotopyCategory π_U.inverseImage).obj (HomotopyCategory.mk F))) :=
    (NatTrans.isIso_app_iff_of_iso adj_p'.unit iso).1
      (isIso_unit_of_small_subterminal_colimit hp' h_U adj_p' D c hDc hc hD)
  have hmap := (isIso_map_unit_app_iff_of_isPullbackSquare hp hσ hT hB hL' hR adj_p adj_p'
    (HomotopyCategory.mk F)).2 hunit_U
  rwa [← he, mapHomotopyCategory_map_homMk] at hmap

/-- **HTT Remark 7.3.6.7 converse for bases with a subterminal-generated étale cover
(unconditional).** If `Y` admits an effective epimorphism `U ⟶ t` to a final object `t` such that
every object of `Y_{/U}` is a small colimit of `(-1)`-truncated objects (for instance, `Y_{/U}` is
`0`-localic, as for stacks/gerbes over arbitrary non-hypercomplete `0`-localic ∞-topoi), then any
proper geometric morphism `p : X ⟶ Y` whose slices are shape equivalences is cell-like. -/
theorem isToposCellLike_of_forall_isShapeEquivalence_slice_of_effectiveEpi_subterminal
    {p : GeometricMorphism.{u, u + 1} X Y} (hp : IsProperGeometricMorphism p)
    {U t : Y _⦋0⦌} (ht : IsFinal Y t) {ut : Edge U t} (hut : IsEffectiveEpimorphism ut)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (hsub : let : (sliceOver U).Quasicategory := π_U.sourceTopos.quasicategory
      ∀ F : (sliceOver U) _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
        (D : K ⟶ sliceOver U) (c : simplicialRightCone K ⟶ sliceOver U),
        simplicialRightConeDiagram.app K ≫ c = D ∧
        IsColimitDiagram c ∧
        (∀ k : K _⦋0⦌, IsTruncatedObject (-1) (D.app (op ⦋0⦌) k)) ∧
        Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
          HomotopyCategory.mk F))
    (h : ∀ (V : Y _⦋0⦌) (q_V : GeometricMorphism.{u, u + 1} (sliceOver V) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p V) q_V) :
    IsToposCellLike IsProperGeometricMorphism p :=
  isToposCellLike_of_forall_isShapeEquivalence_slice_of_jointlyConservative_subterminal hp
    (fun _ : Unit ↦ sliceOver U) (fun _ ↦ π_U)
    (fun _ _ e he ↦
      isIso_of_isIso_sliceInverseImage_of_isEffectiveEpimorphism p.targetTopos ht hut hπ_U e
        (he ()))
    (fun _ ↦ hsub) h

/-! ### Étale-locally-constant unit detection over arbitrary small effective-epi colimit covers -/

private theorem evaluatedEdge_edge_eq' {C : SSet.{u + 1}}
    (v : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌) :
    (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v).edge =
      (arrowVertexEdge v).edge :=
  (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry v).trans
    (arrowVertexEdge_edge_eq v).symm

private theorem eq_of_evaluatedEdge' {C : SSet.{u + 1}}
    {v w : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌}
    (h : (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v).edge =
      (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge w).edge) :
    v = w := by
  rw [evaluatedEdge_edge_eq', evaluatedEdge_edge_eq', arrowVertexEdge_edge_eq,
    arrowVertexEdge_edge_eq] at h
  exact (arrowVertexEquiv C).injective (SSet.yonedaEquiv.injective h)

private theorem arr_app_zero' {C : SSet.{u + 1}} {x y : C _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
  have h : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) := by
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  rw [h, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact e.src_eq

private theorem arr_app_one' {C : SSet.{u + 1}} {x y : C _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
  have h : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  rw [h, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact e.tgt_eq

/-- Package a square `s : Δ¹ ⊗ Δ¹ ⟶ C` with prescribed sides as an edge of `Fun(Δ¹, C)`. -/
private theorem exists_edge_of_sides' {C : SSet.{u + 1}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) :
    ∃ (v w : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌) (F : Edge v w),
      (IsPullbackSquare s ↔ IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F.edge)) ∧
      xa.edge = (arrowVertexEdge v).edge ∧ bc.edge = (arrowVertexEdge w).edge ∧
      xb.edge = (F.map (arrowEndpoint C 0)).edge ∧ ac.edge = (F.map (arrowEndpoint C 1)).edge := by
  let g : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C := curry s
  let v : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌ :=
    ((ihom (Δ[1] : SSet.{u + 1})).obj C).δ 1 (SSet.yonedaEquiv g)
  let w : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌ :=
    ((ihom (Δ[1] : SSet.{u + 1})).obj C).δ 0 (SSet.yonedaEquiv g)
  let F : Edge v w := Edge.mk (SSet.yonedaEquiv g) rfl rfl
  have hFg : SSet.yonedaEquiv.symm F.edge = g := Equiv.symm_apply_apply _ g
  have hF0 : v = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← arr_app_zero' F, hFg]
  have hF1 : w = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← arr_app_one' F, hFg]
  refine ⟨v, w, F, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFg, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
  · rw [hF0, arrowVertexEdge_edge_eq, ← (sides_uncurry g 0).1, uncurry_curry]
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv xa.edge).symm.trans
      (congrArg SSet.yonedaEquiv h.left)
  · rw [hF1, arrowVertexEdge_edge_eq, ← (sides_uncurry g 1).1, uncurry_curry]
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv bc.edge).symm.trans
      (congrArg SSet.yonedaEquiv h.right)
  · change xb.edge = (arrowEndpoint C 0).app (op ⦋1⦌) (SSet.yonedaEquiv g)
    rw [← SSet.yonedaEquiv_comp, ← (sides_uncurry g 0).2, uncurry_curry]
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv xb.edge).symm.trans
      (congrArg SSet.yonedaEquiv h.top)
  · change ac.edge = (arrowEndpoint C 1).app (op ⦋1⦌) (SSet.yonedaEquiv g)
    rw [← SSet.yonedaEquiv_comp, ← (sides_uncurry g 1).2, uncurry_curry]
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv ac.edge).symm.trans
      (congrArg SSet.yonedaEquiv h.bottom)

/-- Uniqueness of Cartesian lifts in `h(Fun(Δ¹, C))` up to isomorphism over an isomorphism `j` in
the base `hC`. -/
private theorem exists_iso_of_isCartesianHom_of_iso_base {C : SSet.{u + 1}} [C.Quasicategory]
    {v₁ v₂ w : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌}
    {φ₁ : HomotopyCategory.mk v₁ ⟶ HomotopyCategory.mk w}
    {φ₂ : HomotopyCategory.mk v₂ ⟶ HomotopyCategory.mk w}
    (hφ₁ : IsCartesianHom (arrowEndpoint C 1) φ₁)
    (hφ₂ : IsCartesianHom (arrowEndpoint C 1) φ₂)
    {j : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v₁) ⟶
      HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v₂)}
    [IsIso j] (hj : j ≫ targetMap φ₂ = targetMap φ₁) :
    ∃ θ : HomotopyCategory.mk v₁ ≅ HomotopyCategory.mk v₂,
      targetMap θ.hom = j ∧ θ.hom ≫ φ₂ = φ₁ := by
  let p₁ := arrowEndpoint C 1
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : InnerFibration p₁ := arrowTarget_innerFibration
  obtain ⟨f₁, rfl⟩ := exists_homMk_eq φ₁
  obtain ⟨f₂, rfl⟩ := exists_homMk_eq φ₂
  have hf₁ : IsCartesianEdge p₁ (SSet.yonedaEquiv.symm f₁.edge) :=
    (isCartesianHom_homMk_iff f₁).1 hφ₁
  have hf₂ : IsCartesianEdge p₁ (SSet.yonedaEquiv.symm f₂.edge) :=
    (isCartesianHom_homMk_iff f₂).1 hφ₂
  obtain ⟨je, rfl⟩ := exists_edge_of_homotopyCategory_hom j
  have hj' : homMk je ≫ homMk (f₂.map p₁) = homMk (f₁.map p₁) := by
    simpa only [targetMap, mapHomotopyCategory_map_homMk] using hj
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hj'
  have hfg : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f₁.edge =
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f₂.edge := by
    rw [f₁.δ_zero_yonedaEquiv_symm, f₂.δ_zero_yonedaEquiv_symm]
  have hc₀ : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
      SSet.yonedaEquiv.symm f₂.edge ≫ p₁ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, SSet.yonedaEquiv_symm_comp]; rfl
  have hc₁ : stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
      SSet.yonedaEquiv.symm f₁.edge ≫ p₁ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, SSet.yonedaEquiv_symm_comp]; rfl
  obtain ⟨σ, hσ₀, hσ₁, hσp⟩ := hf₂.exists_triangle (SSet.yonedaEquiv.symm f₁.edge) hfg
    (SSet.yonedaEquiv.symm t.simplex) hc₀ hc₁
  have hd₀ : ((ihom (Δ[1] : SSet.{u + 1})).obj C).δ 0 (SSet.yonedaEquiv σ) = f₂.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₀, Equiv.apply_symm_apply]
  have hd₁ : ((ihom (Δ[1] : SSet.{u + 1})).obj C).δ 1 (SSet.yonedaEquiv σ) = f₁.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₁, Equiv.apply_symm_apply]
  let g_edge : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋1⦌ :=
    ((ihom (Δ[1] : SSet.{u + 1})).obj C).δ 2 (SSet.yonedaEquiv σ)
  have hg_src : ((ihom (Δ[1] : SSet.{u + 1})).obj C).δ 1 g_edge = v₁ := by
    have := SSet.δ_comp_δ_apply (S := (ihom (Δ[1] : SSet.{u + 1})).obj C)
      (i := (1 : Fin 2)) (j := (1 : Fin 2)) (le_refl _) (SSet.yonedaEquiv σ)
    simpa [g_edge, hd₁, f₁.src_eq] using this
  have hg_tgt : ((ihom (Δ[1] : SSet.{u + 1})).obj C).δ 0 g_edge = v₂ := by
    have := SSet.δ_comp_δ_apply (S := (ihom (Δ[1] : SSet.{u + 1})).obj C)
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) (SSet.yonedaEquiv σ)
    simpa [g_edge, hd₀, f₂.src_eq] using this
  let g : Edge v₁ v₂ := Edge.mk g_edge hg_src hg_tgt
  have hcomp : homMk g ≫ homMk f₂ = homMk f₁ :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv σ) rfl hd₀ hd₁)
  have hgp : (g.map p₁).edge = je.edge := by
    change p₁.app (op ⦋1⦌) (((ihom (Δ[1] : SSet.{u + 1})).obj C).δ 2 (SSet.yonedaEquiv σ)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hσp,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂]
  have htarget : targetMap (homMk g) = homMk je := by
    change (mapHomotopyCategory p₁).map (homMk g) = homMk je
    rw [mapHomotopyCategory_map_homMk]
    exact congrArg homMk (Edge.ext hgp)
  have hg_cart : IsCartesianHom p₁ (homMk g) := by
    rw [← hφ₂.comp_iff, hcomp]
    exact hφ₁
  have hg_iso : IsIso (homMk g) := hg_cart.isIso (by
    change IsIso (targetMap (homMk g))
    rw [htarget]
    infer_instance)
  exact ⟨asIso (homMk g), htarget, hcomp⟩

/-- The canonical leg edge `Δ¹ ⟶ K ⋆ Δ⁰` from a vertex `k : K₀` to the cone vertex. -/
private def coneLegEdge (K : SSet.{u + 1}) (k : K _⦋0⦌) :
    (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone K :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))

private theorem coneLegEdge_at_zero (K : SSet.{u + 1}) (k : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ coneLegEdge K k =
      SSet.const k ≫ simplicialRightConeDiagram.app K := by
  have h : stdSimplex.δ (1 : Fin 2) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    exact (congrArg SSet.stdSimplex.map (by decide :
      SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)).trans
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
  rw [coneLegEdge, ← Category.assoc, h, simplicialJoinInl_naturality]
  rfl

private theorem coneLegEdge_at_one (K : SSet.{u + 1}) (k : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ coneLegEdge K k = simplicialRightConePoint.app K := by
  have h : stdSimplex.δ (0 : Fin 2) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    exact (congrArg SSet.stdSimplex.map (by decide :
      SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).trans
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm
  rw [coneLegEdge, ← Category.assoc, h]
  exact (simplicialJoinInr_naturality (SSet.const k) (𝟙 (Δ[0] : SSet.{u + 1}))).trans
    (Category.id_comp _)

/-- **Joint conservativity of an arbitrary small effective-epimorphism colimit cover of slice
pullbacks (all ∞-topoi, no hypercompleteness).** Let `c : K ⋆ Δ⁰ ⟶ Y` be a small colimit cone
with apex `W` and an effective epimorphism `e : W ⟶ t` to a final object `t` of an ∞-topos `Y`.
If a morphism `a : A ⟶ B` in `Y` pulls back to an isomorphism in `Y_{/U_k}` for every vertex
`k : K₀` (with `U_k = c(k)`), then `a` is an isomorphism in `Y`. -/
theorem isIso_of_forall_isIso_sliceInverseImage_of_isColimitDiagram_effectiveEpi
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ Y) (hc : IsColimitDiagram c)
    {t : Y _⦋0⦌} (ht : IsFinal Y t)
    (e : Y.Edge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) t)
    (he : IsEffectiveEpimorphism e)
    (π : ∀ k : K _⦋0⦌, GeometricMorphism.{u, u + 1}
      (sliceOver ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) Y)
    (hπ : ∀ k : K _⦋0⦌, IsQuasicategoryLeftAdjoint
      (sliceProj ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) (π k).inverseImage)
    {A B : Y _⦋0⦌} (a : Edge A B)
    (ha : ∀ k : K _⦋0⦌,
      let : (sliceOver ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)).Quasicategory :=
        (π k).sourceTopos.quasicategory
      IsIso (homMk (a.map (π k).inverseImage))) :
    IsIso (homMk a) := by
  let : Y.Quasicategory := hY.quasicategory
  let ArrY := (ihom (Δ[1] : SSet.{u + 1})).obj Y
  let : ArrY.Quasicategory := functorSimplicialSet_quasicategory _ _
  let p₀ := arrowEndpoint Y 0
  let p₁ := arrowEndpoint Y 1
  have hC : IsCartesianFibration p₁ := hY.connectivityAmbient.isCartesianFibration
  have : InnerFibration p₁ := hC.innerFibration
  let W := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨bt, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk B))
  -- Step 1: Pull back `e : W ⟶ t` along `bt : B ⟶ t` to get `p_B : BW ⟶ B` (effective epi)
  -- and `p_W : BW ⟶ W`.
  let v_e : ArrY _⦋0⦌ := (arrowVertexEquiv Y).symm (arr e)
  have hv_e_edge : (arrowVertexEdge v_e).edge = e.edge := by
    rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hv_e_0 : p₀.app (op ⦋0⦌) v_e = W := (arrowVertexEdge v_e).src_eq.symm.trans
    ((congrArg (Y.δ 1) hv_e_edge).trans e.src_eq)
  have hv_e_1 : p₁.app (op ⦋0⦌) v_e = t := (arrowVertexEdge v_e).tgt_eq.symm.trans
    ((congrArg (Y.δ 0) hv_e_edge).trans e.tgt_eq)
  obtain ⟨F_BW, hF_BW_tgt, hF_BW_p1, hF_BW_cart⟩ :=
    hC.2 (arr bt) (SSet.const v_e) (by
      rw [bt.δ_zero_yonedaEquiv_symm, SSet.const_comp, hv_e_1, SSet.yonedaEquiv_symm_zero]; rfl)
  have hF_BW_edge_tgt : ArrY.δ 0 (SSet.yonedaEquiv F_BW) = v_e := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hF_BW_tgt, SSet.yonedaEquiv_const]
  let v_BW : ArrY _⦋0⦌ := ArrY.δ 1 (SSet.yonedaEquiv F_BW)
  let E_BW : Edge v_BW v_e := Edge.mk (SSet.yonedaEquiv F_BW) rfl hF_BW_edge_tgt
  have hE_BW_cart : IsCartesianEdge p₁ (arr E_BW) := by
    change IsCartesianEdge p₁ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv F_BW))
    rwa [Equiv.symm_apply_apply]
  have hsq_BW : IsPullbackSquare (uncurry (arr E_BW)) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hE_BW_cart
  have hE_BW_p1 : (E_BW.map p₁).edge = bt.edge := by
    change p₁.app (op ⦋1⦌) (SSet.yonedaEquiv F_BW) = _
    rw [← SSet.yonedaEquiv_comp, hF_BW_p1, Equiv.apply_symm_apply]
  have hv_BW_1 : p₁.app (op ⦋0⦌) v_BW = B :=
    (E_BW.map p₁).src_eq.symm.trans ((congrArg (Y.δ 1) hE_BW_p1).trans bt.src_eq)
  let BW : Y _⦋0⦌ := p₀.app (op ⦋0⦌) v_BW
  let p_B : Edge BW B := Edge.mk (arrowVertexEdge v_BW).edge (arrowVertexEdge v_BW).src_eq
    ((arrowVertexEdge v_BW).tgt_eq.trans hv_BW_1)
  let p_W : Edge BW W := Edge.mk (E_BW.map p₀).edge (E_BW.map p₀).src_eq
    ((E_BW.map p₀).tgt_eq.trans hv_e_0)
  have hp_B_eff : IsEffectiveEpimorphism p_B := by
    refine IsEffectiveEpimorphism.baseChange_of_isPullbackSquare
      hY.connectivityAmbient.hasUniversalColimitsOfShape
      hY.connectivityAmbient.exists_isInfinityColimit hsq_BW ?_ ?_ he
    · change arrowSquareHorizontal 1 ≫ uncurry (arr E_BW) = arr e
      rw [(sides_uncurry (arr E_BW) 1).1, arr_app_one' E_BW, Equiv.apply_symm_apply]
    · change arrowSquareHorizontal 0 ≫ uncurry (arr E_BW) = arr p_B
      rw [(sides_uncurry (arr E_BW) 0).1, arr_app_zero' E_BW]
      exact SSet.yonedaEquiv.injective
        ((arrowVertexEdge_edge_eq v_BW).symm.trans (Equiv.apply_symm_apply _ _).symm)
  -- Step 2: Pull back `a : A ⟶ B` along `p_B : BW ⟶ B` to get `a_W : AW ⟶ BW`.
  let v_a : ArrY _⦋0⦌ := (arrowVertexEquiv Y).symm (arr a)
  have hv_a_edge : (arrowVertexEdge v_a).edge = a.edge := by
    rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hv_a_1 : p₁.app (op ⦋0⦌) v_a = B := (arrowVertexEdge v_a).tgt_eq.symm.trans
    ((congrArg (Y.δ 0) hv_a_edge).trans a.tgt_eq)
  obtain ⟨F_a, hF_a_tgt, hF_a_p1, hF_a_cart⟩ :=
    hC.2 (arr p_B) (SSet.const v_a) (by
      rw [p_B.δ_zero_yonedaEquiv_symm, SSet.const_comp, hv_a_1, SSet.yonedaEquiv_symm_zero])
  have hF_a_edge_tgt : ArrY.δ 0 (SSet.yonedaEquiv F_a) = v_a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hF_a_tgt, SSet.yonedaEquiv_const]
  let v_aW : ArrY _⦋0⦌ := ArrY.δ 1 (SSet.yonedaEquiv F_a)
  let E_a : Edge v_aW v_a := Edge.mk (SSet.yonedaEquiv F_a) rfl hF_a_edge_tgt
  have hE_a_cart : IsCartesianEdge p₁ (arr E_a) := by
    change IsCartesianEdge p₁ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv F_a))
    rwa [Equiv.symm_apply_apply]
  have hsq_a : IsPullbackSquare (uncurry (arr E_a)) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hE_a_cart
  have hE_a_p1 : (E_a.map p₁).edge = p_B.edge := by
    change p₁.app (op ⦋1⦌) (SSet.yonedaEquiv F_a) = _
    rw [← SSet.yonedaEquiv_comp, hF_a_p1, Equiv.apply_symm_apply]
  have hv_aW_1 : p₁.app (op ⦋0⦌) v_aW = BW :=
    (E_a.map p₁).src_eq.symm.trans ((congrArg (Y.δ 1) hE_a_p1).trans p_B.src_eq)
  let AW : Y _⦋0⦌ := p₀.app (op ⦋0⦌) v_aW
  let a_W : Edge AW BW := Edge.mk (arrowVertexEdge v_aW).edge (arrowVertexEdge v_aW).src_eq
    ((arrowVertexEdge v_aW).tgt_eq.trans hv_aW_1)
  -- By effective-epi descent on `sq_a`, it suffices to prove `IsIso (homMk a_W)`.
  suffices haW : IsIso (homMk a_W) by
    refine isIso_of_pullbackSquare_effectiveEpimorphism
      hY.connectivityAmbient.hasUniversalColimitsOfShape
      hY.connectivityAmbient.exists_isInfinityColimit hsq_a ?_ ?_ ?_ hp_B_eff haW
    · change arrowSquareHorizontal 0 ≫ uncurry (arr E_a) = arr a_W
      rw [(sides_uncurry (arr E_a) 0).1, arr_app_zero' E_a]
      exact SSet.yonedaEquiv.injective
        ((arrowVertexEdge_edge_eq v_aW).symm.trans (Equiv.apply_symm_apply _ _).symm)
    · change arrowSquareHorizontal 1 ≫ uncurry (arr E_a) = arr a
      rw [(sides_uncurry (arr E_a) 1).1, arr_app_one' E_a, Equiv.apply_symm_apply]
    · change arrowSquareVertical 1 ≫ uncurry (arr E_a) = arr p_B
      rw [(sides_uncurry (arr E_a) 1).2]
      exact (SSet.yonedaEquiv_symm_comp E_a.edge p₁).trans (congrArg SSet.yonedaEquiv.symm hE_a_p1)
  -- Step 3: Pull back `c` along `p_W : BW ⟶ W` to get `β`, then pull back `β ≫ p₀` along `a_W`
  -- to get `α`.
  let v_pW : ArrY _⦋0⦌ := (arrowVertexEquiv Y).symm (arr p_W)
  have hv_pW_edge : (arrowVertexEdge v_pW).edge = p_W.edge := by
    rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hv_pW_0 : p₀.app (op ⦋0⦌) v_pW = BW := (arrowVertexEdge v_pW).src_eq.symm.trans
    ((congrArg (Y.δ 1) hv_pW_edge).trans p_W.src_eq)
  have hv_pW_1 : p₁.app (op ⦋0⦌) v_pW = W := (arrowVertexEdge v_pW).tgt_eq.symm.trans
    ((congrArg (Y.δ 0) hv_pW_edge).trans p_W.tgt_eq)
  have hf1 : SSet.const v_pW ≫ p₁ = simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ c := by
    rw [SSet.const_comp, hv_pW_1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    rfl
  obtain ⟨β, hβ_cart, hβ₁, hβ_apex, hβ₀⟩ :=
    hY.exists_isColimitDiagram_pullback (K := K) hc (SSet.const v_pW) hf1
  have hf2 : SSet.const v_aW ≫ p₁ =
      simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ (β ≫ p₀) := by
    rw [SSet.const_comp, hv_aW_1, ← Category.assoc, hβ_apex, SSet.const_comp, hv_pW_0]
  obtain ⟨α, hα_cart, hα₁, hα_apex, hα₀⟩ :=
    hY.exists_isColimitDiagram_pullback (K := K) hβ₀ (SSet.const v_aW) hf2
  -- By `isIso_apex_of_isColimitDiagram`, it suffices to show `α` is an iso on every vertex `k`.
  have hApexIso : IsIso (homMk (arrowVertexEdge (SSet.yonedaEquiv
      (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ α)))) → IsIso (homMk a_W) := by
    intro hI
    have hedge : (arrowVertexEdge (SSet.yonedaEquiv
        (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ α))).edge = a_W.edge := by
      rw [hα_apex, SSet.yonedaEquiv_const]; rfl
    exact isIso_homMk_of_edge_eq _ _ hedge hI
  refine hApexIso (HigherToposTheory.isIso_apex_of_isColimitDiagram α hα₀ (hα₁.symm ▸ hβ₀)
    fun k ↦ ?_)
  -- Step 4: Per vertex `k : K₀`, compare `α(k)` with `π_k^*(a)` via two Cartesian-lift comparisons.
  let U : Y _⦋0⦌ := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
  have : (sliceOver U).Quasicategory := (π k).sourceTopos.quasicategory
  let r_k := (π k).inverseImage
  obtain ⟨η_k, hη_k⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 (hπ k)
  obtain ⟨ε_k, -, hε_k⟩ := exists_counit η_k hη_k
  -- Extract the Cartesian edge `ψ_β : v_βk ⟶ v_pW` from `coneLegEdge K k ≫ β`.
  let legβ : (Δ[1] : SSet.{u + 1}) ⟶ ArrY := coneLegEdge K k ≫ β
  have hlegβ_cart : IsCartesianEdge p₁ legβ :=
    (isCartesianTransformation_iff_cartesianEdges β).1 hβ_cart (coneLegEdge K k)
  let v_βk : ArrY _⦋0⦌ := (simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k
  have hlegβ_src : ArrY.δ 1 (SSet.yonedaEquiv legβ) = v_βk := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, show stdSimplex.δ (1 : Fin 2) ≫ legβ =
      SSet.const k ≫ (simplicialRightConeDiagram.app K ≫ β) by
        rw [← Category.assoc, ← Category.assoc, coneLegEdge_at_zero],
      SSet.const_comp, SSet.yonedaEquiv_const]; rfl
  have hlegβ_tgt : ArrY.δ 0 (SSet.yonedaEquiv legβ) = v_pW := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, show stdSimplex.δ (0 : Fin 2) ≫ legβ =
      SSet.const v_pW by
        rw [← Category.assoc, coneLegEdge_at_one]; exact hβ_apex,
      SSet.yonedaEquiv_const]
  let E_βk : Edge v_βk v_pW := Edge.mk (SSet.yonedaEquiv legβ) hlegβ_src hlegβ_tgt
  have hψ_β : IsCartesianHom p₁ (homMk E_βk) :=
    (isCartesianHom_homMk_iff E_βk).2 (by
      change IsCartesianEdge p₁ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv legβ))
      rwa [Equiv.symm_apply_apply])
  -- Build the swapped Cartesian morphism `φ_BW_swap : v_pW ⟶ v_bt` from `sq_BW.swap`.
  let sq_BW_swap : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y := (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫
    uncurry (arr E_BW)
  have hsq_BW_swap : IsPullbackSquare sq_BW_swap := (isPullbackSquare_swap _).2 hsq_BW
  have hBW_sides : IsSquareWithSides sq_BW_swap p_W p_B e bt := by
    have h00 : arrowSquareHorizontal 0 ≫ uncurry (arr E_BW) = arr p_B := by
      rw [(sides_uncurry (arr E_BW) 0).1, arr_app_zero' E_BW]
      exact SSet.yonedaEquiv.injective
        ((arrowVertexEdge_edge_eq v_BW).symm.trans (Equiv.apply_symm_apply _ _).symm)
    have h01 : arrowSquareHorizontal 1 ≫ uncurry (arr E_BW) = arr e := by
      rw [(sides_uncurry (arr E_BW) 1).1, arr_app_one' E_BW, Equiv.apply_symm_apply]
    have h10 : arrowSquareVertical 0 ≫ uncurry (arr E_BW) = arr p_W := by
      rw [(sides_uncurry (arr E_BW) 0).2]
      exact SSet.yonedaEquiv_symm_comp E_BW.edge p₀
    have h11 : arrowSquareVertical 1 ≫ uncurry (arr E_BW) = arr bt := by
      rw [(sides_uncurry (arr E_BW) 1).2]
      exact (SSet.yonedaEquiv_symm_comp E_BW.edge p₁).trans
        (congrArg SSet.yonedaEquiv.symm hE_BW_p1)
    exact (IsSquareWithSides.mk h00.symm h10.symm h11.symm h01.symm).swap
  obtain ⟨v_pW', v_bt, E_BW_sw, hE_BW_sw_pb, hv_pW'_eq, hv_bt_eq, hpB_sw, -⟩ :=
    exists_edge_of_sides' hBW_sides
  obtain rfl : v_pW' = v_pW := eq_of_evaluatedEdge'
    ((evaluatedEdge_edge_eq' v_pW').trans (hv_pW'_eq.symm.trans (hv_pW_edge.symm.trans
      (evaluatedEdge_edge_eq' v_pW).symm)))
  have hφ_BW_sw : IsCartesianHom p₁ (homMk E_BW_sw) :=
    (isCartesianHom_homMk_iff E_BW_sw).2 (hE_BW_sw_pb.1 hsq_BW_swap)
  -- Build the counit product Cartesian morphism `φ_εB : v_εU ⟶ v_bt` from `isPullbackSquare_counit`.
  obtain ⟨ut, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk U))
  obtain ⟨sq_ε, hsq_ε, hsq_ε_sides⟩ := isPullbackSquare_counit U ε_k hC hε_k ht B ut bt
  obtain ⟨v_εU, v_bt', E_εB, hE_εB_pb, hv_εU_eq, hv_bt'_eq, hεB_src, -⟩ :=
    exists_edge_of_sides' hsq_ε_sides
  obtain rfl : v_bt = v_bt' := eq_of_evaluatedEdge'
    ((evaluatedEdge_edge_eq' v_bt).trans (hv_bt_eq.symm.trans (hv_bt'_eq.trans
      (evaluatedEdge_edge_eq' v_bt').symm)))
  have hφ_εB : IsCartesianHom p₁ (homMk E_εB) :=
    (isCartesianHom_homMk_iff E_εB).2 (hE_εB_pb.1 hsq_ε)
  -- Both `v_βk` and `v_εU` have target `U`, and their maps to `t = p₁ v_bt` agree since `t` is final.
  have hv_βk_1 : p₁.app (op ⦋0⦌) v_βk = U := by
    change (simplicialRightConeDiagram.app K ≫ β ≫ p₁).app (op ⦋0⦌) k = U
    rw [hβ₁]
  have hv_εU_1 : p₁.app (op ⦋0⦌) v_εU = U :=
    (arrowVertexEdge v_εU).tgt_eq.symm.trans
      ((congrArg (Y.δ 0) hv_εU_eq.symm).trans (structEdge U (r_k.app (op ⦋0⦌) B)).tgt_eq)
  have hv_bt_1 : p₁.app (op ⦋0⦌) v_bt = t :=
    (arrowVertexEdge v_bt).tgt_eq.symm.trans ((congrArg (Y.δ 0) hv_bt_eq.symm).trans bt.tgt_eq)
  have hjU : eqToHom (congrArg HomotopyCategory.mk (hv_βk_1.trans hv_εU_1.symm)) ≫
      targetMap (homMk E_εB) = targetMap (homMk E_βk ≫ homMk E_BW_sw) := by
    have ht_bt : IsFinal Y (p₁.app (op ⦋0⦌) v_bt) := hv_bt_1.symm ▸ ht
    obtain ⟨ht_bt'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht_bt).isTerminal_homotopyCategory
    exact ht_bt'.hom_ext _ _
  have hcomp_β_cart : IsCartesianHom p₁ (homMk E_βk ≫ homMk E_BW_sw) :=
    (hφ_BW_sw.comp_iff).2 hψ_β
  obtain ⟨θ₁, -, hθ₁_comp⟩ := exists_iso_of_isCartesianHom_of_iso_base hcomp_β_cart hφ_εB hjU
  -- Extract `σ_B := sourceMap θ₁.hom : B_k ≅ π_!(π_k^* B)` intertwining `b_k ≫ p_B` and `ε_B`.
  have hσ_B_eq : sourceMap θ₁.hom ≫ sourceMap (homMk E_εB) =
      sourceMap (homMk E_βk) ≫ sourceMap (homMk E_BW_sw) := by
    have := congrArg (mapHomotopyCategory p₀).map hθ₁_comp
    simpa only [sourceMap, Functor.map_comp] using this
  -- Extract the Cartesian edge `ψ_α : v_αk ⟶ v_aW` from `coneLegEdge K k ≫ α`.
  let legα : (Δ[1] : SSet.{u + 1}) ⟶ ArrY := coneLegEdge K k ≫ α
  have hlegα_cart : IsCartesianEdge p₁ legα :=
    (isCartesianTransformation_iff_cartesianEdges α).1 hα_cart (coneLegEdge K k)
  let v_αk : ArrY _⦋0⦌ := (simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k
  have hlegα_src : ArrY.δ 1 (SSet.yonedaEquiv legα) = v_αk := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, show stdSimplex.δ (1 : Fin 2) ≫ legα =
      SSet.const k ≫ (simplicialRightConeDiagram.app K ≫ α) by
        rw [← Category.assoc, ← Category.assoc, coneLegEdge_at_zero],
      SSet.const_comp, SSet.yonedaEquiv_const]; rfl
  have hlegα_tgt : ArrY.δ 0 (SSet.yonedaEquiv legα) = v_aW := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, show stdSimplex.δ (0 : Fin 2) ≫ legα =
      SSet.const v_aW by
        rw [← Category.assoc, coneLegEdge_at_one]; exact hα_apex,
      SSet.yonedaEquiv_const]
  let E_αk : Edge v_αk v_aW := Edge.mk (SSet.yonedaEquiv legα) hlegα_src hlegα_tgt
  have hψ_α : IsCartesianHom p₁ (homMk E_αk) :=
    (isCartesianHom_homMk_iff E_αk).2 (by
      change IsCartesianEdge p₁ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv legα))
      rwa [Equiv.symm_apply_apply])
  have hφ_a : IsCartesianHom p₁ (homMk E_a) :=
    (isCartesianHom_homMk_iff E_a).2 hE_a_cart
  have hcomp_α_cart : IsCartesianHom p₁ (homMk E_αk ≫ homMk E_a) :=
    (hφ_a.comp_iff).2 hψ_α
  -- Build the counit naturality Cartesian morphism `φ_Na : v_aε ⟶ v_a` from `isPullbackSquare_counit_nat`.
  let N_k := (arr a ▷ (Δ[1] : SSet.{u + 1})) ≫ ε_k.h
  have hN_k_sides : IsSquareWithSides N_k (a.map (r_k ≫ sliceProj U))
      (homEdge ε_k A) (homEdge ε_k B) a := isSquareWithSides_homotopy ε_k a
  have hN_k_pb : IsPullbackSquare N_k := isPullbackSquare_counit_nat hY ε_k hε_k a
  obtain ⟨v_aε, v_a', E_Na, hE_Na_pb, hv_aε_eq, hv_a'_eq, -, hNa_bot⟩ :=
    exists_edge_of_sides' hN_k_sides
  obtain rfl : v_a' = v_a := eq_of_evaluatedEdge'
    ((evaluatedEdge_edge_eq' v_a').trans (hv_a'_eq.symm.trans (hv_a_edge.symm.trans
      (evaluatedEdge_edge_eq' v_a).symm)))
  have hφ_Na : IsCartesianHom p₁ (homMk E_Na) :=
    (isCartesianHom_homMk_iff E_Na).2 (hE_Na_pb.1 hN_k_pb)
  -- Match the target objects and base maps of `E_αk ≫ E_a` and `E_Na` via `sourceMap θ₁.hom`.
  have hv_αk_1 : p₁.app (op ⦋0⦌) v_αk = p₀.app (op ⦋0⦌) v_βk := by
    change (simplicialRightConeDiagram.app K ≫ α ≫ p₁).app (op ⦋0⦌) k =
      (simplicialRightConeDiagram.app K ≫ β ≫ p₀).app (op ⦋0⦌) k
    rw [hα₁]
  have hv_εU_0 : p₀.app (op ⦋0⦌) v_εU = (sliceProj U).app (op ⦋0⦌) (r_k.app (op ⦋0⦌) B) :=
    (arrowVertexEdge v_εU).src_eq.symm.trans
      ((congrArg (Y.δ 1) hv_εU_eq.symm).trans (structEdge U (r_k.app (op ⦋0⦌) B)).src_eq)
  have hv_aε_1 : p₁.app (op ⦋0⦌) v_aε = (sliceProj U).app (op ⦋0⦌) (r_k.app (op ⦋0⦌) B) :=
    (arrowVertexEdge v_aε).tgt_eq.symm.trans
      ((congrArg (Y.δ 0) hv_aε_eq.symm).trans (a.map (r_k ≫ sliceProj U)).tgt_eq)
  have hv_bt_0 : p₀.app (op ⦋0⦌) v_bt = B :=
    (arrowVertexEdge v_bt).src_eq.symm.trans ((congrArg (Y.δ 1) hv_bt_eq.symm).trans bt.src_eq)
  have hE_αk_p1_eq : (E_αk.map p₁).edge = (E_βk.map p₀).edge := by
    change p₁.app (op ⦋1⦌) (SSet.yonedaEquiv (coneLegEdge K k ≫ α)) =
      p₀.app (op ⦋1⦌) (SSet.yonedaEquiv (coneLegEdge K k ≫ β))
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hα₁]
  have hE_a_p1_eq : (E_a.map p₁).edge = (E_BW_sw.map p₀).edge := hE_a_p1.trans hpB_sw
  have hE_Na_p1_eq : (E_Na.map p₁).edge = (E_εB.map p₀).edge := hNa_bot.symm.trans hεB_src
  -- Build the base isomorphism `j_B : p₁ v_αk ⟶ p₁ v_aε` from `sourceMap θ₁.hom`.
  let j_B : HomotopyCategory.mk (p₁.app (op ⦋0⦌) v_αk) ⟶
      HomotopyCategory.mk (p₁.app (op ⦋0⦌) v_aε) :=
    eqToHom (congrArg HomotopyCategory.mk hv_αk_1) ≫ sourceMap θ₁.hom ≫
      eqToHom (congrArg HomotopyCategory.mk (hv_εU_0.trans hv_aε_1.symm))
  have : IsIso (sourceMap θ₁.hom) := Functor.map_isIso (mapHomotopyCategory p₀) θ₁.hom
  have : IsIso j_B := inferInstance
  have hEqEdge {x₁ y₁ x₂ y₂ : Y _⦋0⦌} (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂)
      (hx : x₁ = x₂) (hy : y₁ = y₂) (he : e₁.edge = e₂.edge) :
      eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e₂ =
        homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hy) := by
    subst hx hy
    rw [Edge.ext he, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hj_B : j_B ≫ targetMap (homMk E_Na) = targetMap (homMk E_αk ≫ homMk E_a) := by
    have h1 : eqToHom (congrArg HomotopyCategory.mk (hv_εU_0.trans hv_aε_1.symm)) ≫
        targetMap (homMk E_Na) = sourceMap (homMk E_εB) ≫
          eqToHom (congrArg HomotopyCategory.mk (hv_bt_0.trans hv_a_1.symm)) := by
      change _ ≫ (mapHomotopyCategory p₁).map (homMk E_Na) =
        (mapHomotopyCategory p₀).map (homMk E_εB) ≫ _
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      exact hEqEdge (E_εB.map p₀) (E_Na.map p₁) (hv_εU_0.trans hv_aε_1.symm)
        (hv_bt_0.trans hv_a_1.symm) hE_Na_p1_eq.symm
    have h2 : eqToHom (congrArg HomotopyCategory.mk hv_αk_1) ≫ sourceMap (homMk E_βk) =
        targetMap (homMk E_αk) ≫ eqToHom (congrArg HomotopyCategory.mk (hv_aW_1.trans hv_pW_0.symm)) := by
      change _ ≫ (mapHomotopyCategory p₀).map (homMk E_βk) =
        (mapHomotopyCategory p₁).map (homMk E_αk) ≫ _
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      exact hEqEdge (E_αk.map p₁) (E_βk.map p₀) hv_αk_1 (hv_aW_1.trans hv_pW_0.symm) hE_αk_p1_eq
    have h3 : eqToHom (congrArg HomotopyCategory.mk (hv_aW_1.trans hv_pW_0.symm)) ≫
        sourceMap (homMk E_BW_sw) = targetMap (homMk E_a) ≫
          eqToHom (congrArg HomotopyCategory.mk (hv_a_1.trans hv_bt_0.symm)) := by
      change _ ≫ (mapHomotopyCategory p₀).map (homMk E_BW_sw) =
        (mapHomotopyCategory p₁).map (homMk E_a) ≫ _
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
      exact hEqEdge (E_a.map p₁) (E_BW_sw.map p₀) (hv_aW_1.trans hv_pW_0.symm)
        (hv_a_1.trans hv_bt_0.symm) hE_a_p1_eq
    calc j_B ≫ targetMap (homMk E_Na)
        = eqToHom (congrArg HomotopyCategory.mk hv_αk_1) ≫ sourceMap θ₁.hom ≫
            (eqToHom (congrArg HomotopyCategory.mk (hv_εU_0.trans hv_aε_1.symm)) ≫
              targetMap (homMk E_Na)) := by simp only [j_B, Category.assoc]
      _ = eqToHom (congrArg HomotopyCategory.mk hv_αk_1) ≫
            (sourceMap θ₁.hom ≫ sourceMap (homMk E_εB)) ≫
              eqToHom (congrArg HomotopyCategory.mk (hv_bt_0.trans hv_a_1.symm)) := by
          rw [h1]; simp only [Category.assoc]
      _ = (eqToHom (congrArg HomotopyCategory.mk hv_αk_1) ≫ sourceMap (homMk E_βk)) ≫
            sourceMap (homMk E_BW_sw) ≫
              eqToHom (congrArg HomotopyCategory.mk (hv_bt_0.trans hv_a_1.symm)) := by
          rw [hσ_B_eq]; simp only [Category.assoc]
      _ = targetMap (homMk E_αk) ≫
            (eqToHom (congrArg HomotopyCategory.mk (hv_aW_1.trans hv_pW_0.symm)) ≫
              sourceMap (homMk E_BW_sw)) ≫
              eqToHom (congrArg HomotopyCategory.mk (hv_bt_0.trans hv_a_1.symm)) := by
          rw [h2]; simp only [Category.assoc]
      _ = targetMap (homMk E_αk) ≫ targetMap (homMk E_a) := by
          rw [h3]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = targetMap (homMk E_αk ≫ homMk E_a) := (Functor.map_comp _ _ _).symm
  obtain ⟨θ₂, -, -⟩ := exists_iso_of_isCartesianHom_of_iso_base hcomp_α_cart hφ_Na hj_B
  -- `θ₂ : v_αk ≅ v_aε` in `h(ArrY)` transports `IsIso (arrowClass v_aε)` to `IsIso (arrowClass v_αk)`.
  have hGe_k : IsIso (homMk (a.map (r_k ≫ sliceProj U))) :=
    Functor.map_isIso (mapHomotopyCategory (sliceProj U)) (homMk (a.map r_k))
  have hv_aε_iso : IsIso (arrowClass v_aε) :=
    isIso_homMk_of_edge_eq (a.map (r_k ≫ sliceProj U)) _
      (hv_aε_eq.trans (evaluatedEdge_edge_eq' v_aε).symm) hGe_k
  have : IsIso (sourceMap θ₂.hom) := Functor.map_isIso (mapHomotopyCategory p₀) θ₂.hom
  have : IsIso (targetMap θ₂.hom) := Functor.map_isIso (mapHomotopyCategory p₁) θ₂.hom
  have hcomm := sourceMap_comp_arrowClass θ₂.hom
  have hcomp_iso : IsIso (arrowClass v_αk ≫ targetMap θ₂.hom) := by
    rw [← hcomm]
    infer_instance
  have hv_αk_iso : IsIso (arrowClass v_αk) :=
    (isIso_comp_right_iff (arrowClass v_αk) (targetMap θ₂.hom)).1 hcomp_iso
  exact isIso_homMk_of_edge_eq _ _ (evaluatedEdge_edge_eq' v_αk) hv_αk_iso

/-- **Étale-locally-constant unit detection on arbitrary bases (unconditional, HTT Remark 7.3.6.7).**
Let `p : X ⟶ Y` be a proper geometric morphism over an arbitrary ∞-topos `Y` whose slices
`X_{/p^* U} ⟶ Y_{/U}` are shape equivalences, and let `F : Y.HomotopyCategory`. If there exists a
small colimit cone `c : K ⋆ Δ⁰ ⟶ Y` whose apex admits an effective epimorphism `e : W ⟶ t` to a
final object `t` of `Y` such that on every chart `U_k = c(k)` (`k : K₀`), the slice pullback
`π_k^*(F)` is isomorphic in `h(Y_{/U_k})` to a constant sheaf `q_k^*(A_k)` (with `A_k` allowed to
vary with `k`), then the adjunction unit `adj_p.unit.app F` is an isomorphism. -/
theorem isIso_unit_of_etale_locally_constant
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    {p : GeometricMorphism.{u, u + 1} X Y}
    (hp : IsProperGeometricMorphism p)
    (hshape : ∀ (U : Y _⦋0⦌)
        (q : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p U) q)
    (adj_p : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    (F : Y.HomotopyCategory)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ Y) (hc : IsColimitDiagram c)
    {t : Y _⦋0⦌} (ht : IsFinal Y t)
    (e : Y.Edge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) t)
    (he : IsEffectiveEpimorphism e)
    (hcharts : ∀ k : K _⦋0⦌,
      let U := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
      ∃ (π : GeometricMorphism.{u, u + 1} (sliceOver U) Y)
        (_ : IsQuasicategoryLeftAdjoint (sliceProj U) π.inverseImage)
        (q : GeometricMorphism.{u, u + 1} (sliceOver U) spaces.{u})
        (A : spaces.{u}.HomotopyCategory),
        Nonempty ((mapHomotopyCategory π.inverseImage).obj F ≅
          (mapHomotopyCategory q.inverseImage).obj A)) :
    IsIso (adj_p.unit.app F) := by
  induction F using HomotopyCategory.rec with
  | mk F =>
    let U : K _⦋0⦌ → Y _⦋0⦌ := fun k ↦ (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
    let π : ∀ k : K _⦋0⦌, GeometricMorphism.{u, u + 1} (sliceOver (U k)) Y :=
      fun k ↦ (hcharts k).choose
    have hπ : ∀ k : K _⦋0⦌, IsQuasicategoryLeftAdjoint (sliceProj (U k)) (π k).inverseImage :=
      fun k ↦ (hcharts k).choose_spec.choose
    refine isIso_unit_of_jointlyConservative_constant hp hshape adj_p
      (fun k : K _⦋0⦌ ↦ sliceOver (U k)) π
      (fun _ _ a ha ↦
        isIso_of_forall_isIso_sliceInverseImage_of_isColimitDiagram_effectiveEpi
          p.targetTopos c hc ht e he π hπ a ha)
      (fun k ↦ ?_)
    obtain ⟨q, A, ⟨iso⟩⟩ := (hcharts k).choose_spec.choose_spec
    induction A using HomotopyCategory.rec with
    | mk A => exact ⟨q, A, ⟨iso⟩⟩

end EffectiveEpiDescent

end

end HigherToposTheory.CellLikeArbitraryBaseConverse
