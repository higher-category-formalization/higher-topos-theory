module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.SharpMappingCoherentExtensions
public import HigherToposTheory.Chapter4.Cofinality

import HigherToposTheory.Chapter1.EquivalenceCore
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.ConcreteJoin
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-!
# Colimits and limits of equivalence diagrams over weakly contractible shapes

This module formalizes
[HTT Corollary 4.4.4.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=320)
(April 9, 2017, printed p. 302, PDF p. 320) and its dual for limits:

Let `C` be an ∞-category, let `K` be a weakly contractible simplicial set, and let `p : K ⟶ C`
be a diagram carrying every edge of `K` to an equivalence in `C` (an edge whose class in
`C.HomotopyCategory` is an isomorphism). Then:

1. **Colimit existence** (`exists_isColimitDiagram_of_isWeaklyContractible`,
   `exists_isInfinityColimit_of_isWeaklyContractible`): `p` has a colimit in `C`.
2. **Colimit characterization** (`isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible`,
   `isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl`,
   `isInfinityColimit_iff_forall_isIso_edge_of_isWeaklyContractible`): an arbitrary extension
   `pBar : K ⋆ Δ[0] ⟶ C` of `p` is a colimit diagram if and only if `pBar` carries every edge of
   `K ⋆ Δ[0]` to an equivalence in `C`.
3. **Dual for limits** (`exists_isLimitCone_of_isWeaklyContractible`,
   `exists_isInfinityLimit_of_isWeaklyContractible`,
   `isLimitCone_iff_forall_isIso_edge_of_isWeaklyContractible`): `p` has a limit in `C`, and an
   extension `pBar : Δ[0] ⋆ K ⟶ C` of `p` is a limit cone if and only if `pBar` carries every
   edge of `Δ[0] ⋆ K` to an equivalence in `C`.

### Proof overview

Rather than passing through Corollary 4.4.4.9, we give a direct, self-contained proof:
- Factor `p : K ⟶ C` through the Kan complex `Z = SSet.equivalenceCore C`
  (`isGreatest_equivalences_equivalenceCore`).
- Factor `K ⟶ Δ[0]` as a right anodyne map `i : K ⟶ W` followed by a right fibration
  `q : W ⟶ Δ[0]`. Since `Δ[0]` is a Kan complex and `K` is weakly contractible, `q` is a trivial
  Kan fibration, so `p' : K ⟶ Z` extends to `W ⟶ Z` and is homotopic via a coherent-isomorphism
  cylinder `H' : K ⊗ SSet.coherentIso ⟶ Z` to a constant map `SSet.const z₀`.
- The endpoints `coherentEndpoint K x₀, coherentEndpoint K x₁ : K ⟶ K ⊗ SSet.coherentIso` are
  both right anodyne (hence cofinal) and left anodyne (hence left-cofinal).
  Lifting the constant colimit cone at `z₀` along the trivial Kan fibration `Z_{H'/} ⟶ Z_{p₀'/}`
  and restricting along the `x₁`-endpoint yields a colimit `c_colim'` of `p'` in `Z` whose image
  `c_colim` in `C_{p/}` is a colimit of `p` in `C`, establishing (1).
- For (2): any extension `pBar` sending all edges of `K ⋆ Δ[0]` to equivalences lifts to `Z_{p'/}`,
  where `c_colim'` is initial in the Kan complex `Z_{p'/}`, hence isomorphic to `pBar` in
  `h(Z_{p'/})` and thus in `h(C_{p/})`, so `pBar` is a colimit diagram by
  `SimplicialMap.isHInitial_iff_of_homotopyCategoryIso`. Conversely, if `pBar` is a colimit
  diagram, then `c_colim` and `pBar` are both initial in `C_{p/}`, giving an equivalence edge
  `e : c_colim ⟶ pBar` in `C_{p/}`. Decomposing every 1-simplex of `K ⋆ Δ[0]` via
  `concreteJoinIso` into left, right, or mixed edges and applying 2-out-of-3 on the 2-simplex
  `Δ[0] ⋆ Δ[1] ≅ Δ[2]` shows every edge of `K ⋆ Δ[0]` maps to an equivalence in `C`.
- The limit statements follow by the exact dual argument using left anodyne maps,
  `leftJoinExtensions`, and the 2-simplex `Δ[1] ⋆ Δ[0] ≅ Δ[2]`.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
  (IsLeftCofinal rightAnodyneExtensions rightFibrations leftAnodyneExtensions leftFibrations
   rightAnodyneExtensions_le_anodyneExtensions leftAnodyneExtensions_le_anodyneExtensions
   fibration_of_rightFibrations_of_kanComplex fibration_of_leftFibrations_of_kanComplex
   isLeftCofinal_of_rlp_monomorphisms isLeftCofinal_comp_iff_of_leftAnodyne
   rlp_monomorphisms_joinExtensionsRestrict_of_rightAnodyne
   rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne
   pointUndercategoryIdentity isInitial_pointUndercategoryIdentity
   pointOvercategoryIdentity isFinal_pointOvercategoryIdentity)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- Endpoint inclusion `K ⟶ K ⊗ SSet.coherentIso` at a vertex `x` of `SSet.coherentIso`. -/
@[expose]
def coherentEndpoint (K : SSet.{u}) (x : SSet.coherentIso.{u} _⦋0⦌) :
    K ⟶ K ⊗ SSet.coherentIso :=
  CartesianMonoidalCategory.lift (𝟙 K) (SSet.const x : K ⟶ SSet.coherentIso)

/-! ### Private helpers: weak contractibility, coherent cylinders, and 1-simplices of joins -/

private theorem simplicialGeometricWeakEquivalences_of_left_comp {X Y Z : SSet.{u}}
    {i : X ⟶ Y} {q : Y ⟶ Z}
    (hi : simplicialGeometricWeakEquivalences i)
    (hiq : simplicialGeometricWeakEquivalences (i ≫ q)) :
    simplicialGeometricWeakEquivalences q := by
  have e : (toTop.map q).hom.comp (toTop.map i).hom = (toTop.map (i ≫ q)).hom := by
    rw [toTop.map_comp, TopCat.hom_comp]
  change IsWeakHomotopyEquivalence (toTop.map q).hom
  rw [← IsWeakHomotopyEquivalence.comp_right_iff hi, e]
  exact hiq

private theorem simplicialGeometricWeakEquivalences_of_right_comp {X Y Z : SSet.{u}}
    {i : X ⟶ Y} {q : Y ⟶ Z}
    (hq : simplicialGeometricWeakEquivalences q)
    (hiq : simplicialGeometricWeakEquivalences (i ≫ q)) :
    simplicialGeometricWeakEquivalences i := by
  have e : (toTop.map q).hom.comp (toTop.map i).hom = (toTop.map (i ≫ q)).hom := by
    rw [toTop.map_comp, TopCat.hom_comp]
  change IsWeakHomotopyEquivalence (toTop.map i).hom
  rw [← IsWeakHomotopyEquivalence.comp_left_iff hq, e]
  exact hiq

private theorem isCofinal_terminal_of_isWeaklyContractible {K : SSet.{u}}
    (hK : IsWeaklyContractible K) :
    IsCofinal (SSet.stdSimplex.isTerminalObj₀.from K) := by
  let t := SSet.stdSimplex.isTerminalObj₀.from K
  let F := factorizationData rightAnodyneExtensions rightFibrations t
  have hi : IsRightAnodyne F.i := (isRightAnodyne_iff_rightAnodyneExtensions F.i).2 F.hi
  have hi_weq : simplicialGeometricWeakEquivalences F.i :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ F.hi)
  have hq_weq : simplicialGeometricWeakEquivalences F.p :=
    simplicialGeometricWeakEquivalences_of_left_comp hi_weq (F.fac.symm ▸ hK)
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hq_fib : Fibration F.p := fibration_of_rightFibrations_of_kanComplex F.p F.hp
  have hZ_kan : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hq_triv : trivialKanFibrations F.p := by
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
    exact rlp_monomorphisms_of_simplicialGeometricWeakEquivalences F.p hq_weq
  exact (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations t).2
    ⟨F.Z, F.i, F.p, hi, hq_triv, F.fac⟩

private theorem isLeftCofinal_terminal_of_isWeaklyContractible {K : SSet.{u}}
    (hK : IsWeaklyContractible K) :
    IsLeftCofinal (SSet.stdSimplex.isTerminalObj₀.from K) := by
  let t := SSet.stdSimplex.isTerminalObj₀.from K
  let F := factorizationData leftAnodyneExtensions leftFibrations t
  have hi_weq : simplicialGeometricWeakEquivalences F.i :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ F.hi)
  have hq_weq : simplicialGeometricWeakEquivalences F.p :=
    simplicialGeometricWeakEquivalences_of_left_comp hi_weq (F.fac.symm ▸ hK)
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hq_fib : Fibration F.p := fibration_of_leftFibrations_of_kanComplex F.p F.hp
  have hZ_kan : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hq_rlp : (monomorphisms SSet.{u}).rlp F.p :=
    rlp_monomorphisms_of_simplicialGeometricWeakEquivalences F.p hq_weq
  change IsLeftCofinal t
  rw [← F.fac]
  exact (isLeftCofinal_comp_iff_of_leftAnodyne F.hi F.p).2
    (isLeftCofinal_of_rlp_monomorphisms hq_rlp)

private theorem kanComplex_coherentIso : SSet.coherentIso.{u}.KanComplex :=
  (isFibrant_iff _).2
    ((SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
        SSet.coherentIso.rlp_terminal_from))

private theorem isWeaklyContractible_coherentIso : IsWeaklyContractible SSet.coherentIso.{u} := by
  have : SSet.coherentIso.{u}.KanComplex := kanComplex_coherentIso
  exact (isWeaklyContractible_iff_shared _).2
    ((LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms _).2
      SSet.coherentIso.rlp_terminal_from)

private theorem simplicialGeometricWeakEquivalences_const_coherentIso
    (x : SSet.coherentIso.{u} _⦋0⦌) :
    simplicialGeometricWeakEquivalences (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) := by
  let i : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso := SSet.const x
  have hsec : i ≫ SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso = 𝟙 (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hid : simplicialGeometricWeakEquivalences (𝟙 (Δ[0] : SSet.{u})) := by
    have : IsCofinal (𝟙 (Δ[0] : SSet.{u})) := by
      rw [isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations]
      exact ⟨Δ[0], 𝟙 Δ[0], 𝟙 Δ[0],
        (isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightFibrations.llp.id_mem _),
        MorphismProperty.of_isIso _ _, Category.id_comp _⟩
    exact simplicialGeometricWeakEquivalences_of_isCofinal this
  exact simplicialGeometricWeakEquivalences_of_right_comp isWeaklyContractible_coherentIso
    (hsec.symm ▸ hid)

private theorem isRightAnodyne_const_coherentIso (x : SSet.coherentIso.{u} _⦋0⦌) :
    IsRightAnodyne (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) := by
  let i : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso := SSet.const x
  have hsec : i ≫ SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso = 𝟙 (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have : Mono i := by
    have : IsSplitMono i := ⟨⟨{ retraction := SSet.stdSimplex.isTerminalObj₀.from _, id := hsec }⟩⟩
    infer_instance
  have hi_weq := simplicialGeometricWeakEquivalences_const_coherentIso x
  let F := factorizationData rightAnodyneExtensions rightFibrations i
  have hFi_weq : simplicialGeometricWeakEquivalences F.i :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ F.hi)
  have hFq_weq : simplicialGeometricWeakEquivalences F.p :=
    simplicialGeometricWeakEquivalences_of_left_comp hFi_weq (F.fac.symm ▸ hi_weq)
  have : SSet.coherentIso.{u}.KanComplex := kanComplex_coherentIso
  have hFq_fib : Fibration F.p := fibration_of_rightFibrations_of_kanComplex F.p F.hp
  have hFZ_kan : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hFq_triv : trivialKanFibrations F.p := by
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
    exact rlp_monomorphisms_of_simplicialGeometricWeakEquivalences F.p hFq_weq
  have hi_cof : IsCofinal i :=
    (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations i).2
      ⟨F.Z, F.i, F.p, (isRightAnodyne_iff_rightAnodyneExtensions _).2 F.hi, hFq_triv, F.fac⟩
  exact (isCofinal_iff_isRightAnodyne_of_mono i).1 hi_cof

private theorem isLeftAnodyne_const_coherentIso (x : SSet.coherentIso.{u} _⦋0⦌) :
    IsLeftAnodyne (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) := by
  let i : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso := SSet.const x
  have hsec : i ≫ SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso = 𝟙 (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have : Mono i := by
    have : IsSplitMono i := ⟨⟨{ retraction := SSet.stdSimplex.isTerminalObj₀.from _, id := hsec }⟩⟩
    infer_instance
  have hi_weq := simplicialGeometricWeakEquivalences_const_coherentIso x
  let F := factorizationData leftAnodyneExtensions leftFibrations i
  have hFi_weq : simplicialGeometricWeakEquivalences F.i :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ F.hi)
  have hFq_weq : simplicialGeometricWeakEquivalences F.p :=
    simplicialGeometricWeakEquivalences_of_left_comp hFi_weq (F.fac.symm ▸ hi_weq)
  have : SSet.coherentIso.{u}.KanComplex := kanComplex_coherentIso
  have hFq_fib : Fibration F.p := fibration_of_leftFibrations_of_kanComplex F.p F.hp
  have hFZ_kan : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hFq_rlp : (monomorphisms SSet.{u}).rlp F.p :=
    rlp_monomorphisms_of_simplicialGeometricWeakEquivalences F.p hFq_weq
  have hsq : CommSq F.i i F.p (𝟙 SSet.coherentIso) := ⟨by rw [F.fac, Category.comp_id]⟩
  have := hFq_rlp i (monomorphisms.infer_property i)
  have hret : RetractArrow i F.i :=
    { i := Arrow.homMk (𝟙 Δ[0]) hsq.lift (by simp [hsq.fac_left])
      r := Arrow.homMk (𝟙 Δ[0]) F.p (by simp [F.fac])
      retract := CommaMorphism.ext (by simp) (by simp [hsq.fac_right]) }
  exact (isLeftAnodyne_iff_leftAnodyneExtensions i).2 (leftFibrations.llp.of_retract hret F.hi)

/-- Identification of `coherentEndpoint K x` with an iso followed by `K ◁ SSet.const x`. -/
private theorem coherentEndpoint_eq_whiskerLeft (K : SSet.{u}) (x : SSet.coherentIso.{u} _⦋0⦌) :
    coherentEndpoint K x =
      (CartesianMonoidalCategory.lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) :
          K ⟶ K ⊗ (Δ[0] : SSet.{u})) ≫
        (K ◁ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [coherentEndpoint]
  · simp [coherentEndpoint, SSet.comp_const]

private theorem isIso_lift_id_fromPoint (K : SSet.{u}) :
    IsIso (CartesianMonoidalCategory.lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) :
      K ⟶ K ⊗ (Δ[0] : SSet.{u})) := by
  refine ⟨CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u}), ?_, ?_⟩
  · simp
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem rightAnodyneExtensions_coherentEndpoint (K : SSet.{u})
    (x : SSet.coherentIso.{u} _⦋0⦌) :
    rightAnodyneExtensions (coherentEndpoint K x) := by
  rw [coherentEndpoint_eq_whiskerLeft]
  have := isIso_lift_id_fromPoint K
  have h1 : IsRightAnodyne (K ◁ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) :=
    IsRightAnodyne.whiskerLeft (isRightAnodyne_const_coherentIso x) K
  exact rightFibrations.llp.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 h1)

private theorem isCofinal_coherentEndpoint (K : SSet.{u}) (x : SSet.coherentIso.{u} _⦋0⦌) :
    IsCofinal (coherentEndpoint K x) := by
  have h : IsRightAnodyne (coherentEndpoint K x) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2 (rightAnodyneExtensions_coherentEndpoint K x)
  have : Mono (coherentEndpoint K x) :=
    anodyneExtensions_le_monomorphisms _
      (rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_coherentEndpoint K x))
  exact (isCofinal_iff_isRightAnodyne_of_mono _).2 h

private theorem leftAnodyneExtensions_coherentEndpoint (K : SSet.{u})
    (x : SSet.coherentIso.{u} _⦋0⦌) :
    leftAnodyneExtensions (coherentEndpoint K x) := by
  rw [coherentEndpoint_eq_whiskerLeft]
  have := isIso_lift_id_fromPoint K
  have h1 : IsLeftAnodyne (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) :=
    isLeftAnodyne_const_coherentIso x
  have hop : IsRightAnodyne
      (SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) :=
    (isLeftAnodyne_iff_op_isRightAnodyne _).1 h1
  have hwhop : IsRightAnodyne
      (K.op ◁ SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) :=
    IsRightAnodyne.whiskerLeft hop K.op
  have hwhop' : IsRightAnodyne
      (SSet.opFunctor.map (K ◁ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso))) := by
    let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    let e1 : (K ⊗ (Δ[0] : SSet.{u})).op ≅ K.op ⊗ (Δ[0] : SSet.{u}).op :=
      CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor K Δ[0]
    let e2 : (K ⊗ SSet.coherentIso.{u}).op ≅ K.op ⊗ SSet.coherentIso.{u}.op :=
      CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor K SSet.coherentIso
    have hnat : SSet.opFunctor.map (K ◁ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) ≫
        e2.hom = e1.hom ≫
          (K.op ◁ SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [e1, e2, ← Functor.map_comp]
      · simp [e1, e2, ← Functor.map_comp]
    have hiso : Arrow.mk
          (SSet.opFunctor.map (K ◁ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso))) ≅
        Arrow.mk
          (K.op ◁ SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) :=
      Arrow.isoMk e1 e2 hnat.symm
    rw [isRightAnodyne_iff_rightAnodyneExtensions] at hwhop ⊢
    exact (rightFibrations.llp.arrow_mk_iso_iff hiso).2 hwhop
  have hwhisk : leftAnodyneExtensions
      (K ◁ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) :=
    (isLeftAnodyne_iff_leftAnodyneExtensions _).1
      ((isLeftAnodyne_iff_op_isRightAnodyne _).2 hwhop')
  exact leftFibrations.llp.comp_mem _ _ (MorphismProperty.of_isIso _ _) hwhisk

private theorem isLeftCofinal_coherentEndpoint (K : SSet.{u}) (x : SSet.coherentIso.{u} _⦋0⦌) :
    IsLeftCofinal (coherentEndpoint K x) :=
  LeanFormalizations.Quasicategories.isLeftCofinal_of_leftAnodyne
    (leftAnodyneExtensions_coherentEndpoint K x)

/-- Helper: constant right cone over a weakly contractible shape is a colimit diagram. -/
private theorem isColimitDiagram_const_of_isWeaklyContractible' {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (x : C _⦋0⦌) :
    IsColimitDiagram (SSet.const x : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) := by
  let t : K ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from K
  have ht : IsCofinal t := isCofinal_terminal_of_isWeaklyContractible hK
  let p₀ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let c₀ : (simplicialUndercategory p₀) _⦋0⦌ := pointUndercategoryIdentity x
  have hc₀_init : IsInfinityColimit p₀ c₀ := isInitial_pointUndercategoryIdentity x
  have hrest_init := (ht.isInitial_simplicialUndercategoryRestrict_iff p₀ c₀).1 hc₀_init
  let c : (simplicialUndercategory (t ≫ p₀)) _⦋0⦌ :=
    (simplicialUndercategoryChange (r := t ≫ p₀) p₀ t (𝟙 C) (by simp)).app (op ⦋0⦌) c₀
  have hc_eq : c = (simplicialUndercategoryVertexEquiv (t ≫ p₀)).symm
      ⟨SSet.const x, by rw [SSet.comp_const, SSet.comp_const]⟩ := by
    rw [simplicialUndercategoryVertexEquiv_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply (simplicialUndercategoryHomEquiv (t ≫ p₀) Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    have hcomp : SSet.yonedaEquiv.symm c =
        SSet.yonedaEquiv.symm c₀ ≫
          simplicialUndercategoryChange (r := t ≫ p₀) p₀ t (𝟙 C) (by simp) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hcomp, simplicialUndercategoryHomEquiv_change, Category.comp_id]
    have hc₀_val : (simplicialUndercategoryHomEquiv p₀ Δ[0] (SSet.yonedaEquiv.symm c₀)).val =
        SSet.const x := by
      rw [simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply]
      change (pointUndercategoryIdentity x).right = SSet.const x
      have hop := LeanFormalizations.Quasicategories.oppositePointUndercategoryIso_app_right
        x (op ⦋0⦌) (SSet.opObjEquiv.symm (pointUndercategoryIdentity x))
      rw [LeanFormalizations.Quasicategories.oppositePointUndercategoryIso_app_identity,
        LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right,
        Equiv.apply_symm_apply] at hop
      let e₁ := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
        ((Iso.refl (Δ[0] : SSet.{u})).prod (SSet.stdSimplex.opIso ⦋0⦌).symm)
      let e₂ := (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso Δ[0] ⦋0⦌).symm
      have h1 : e₂.hom ≫ SSet.opFunctor.map (pointUndercategoryIdentity x).right =
          SSet.const (SSet.opObjEquiv.symm x) := by
        have h := congrArg (e₁.inv ≫ ·) hop.symm
        dsimp only [Opposite.unop_op] at h
        change e₁.inv ≫ e₁.hom ≫ e₂.hom ≫
            SSet.opFunctor.map (pointUndercategoryIdentity x).right =
          e₁.inv ≫ SSet.const (SSet.opObjEquiv.symm x) at h
        rwa [Iso.inv_hom_id_assoc, SSet.comp_const] at h
      have hop_map : SSet.opFunctor.map (pointUndercategoryIdentity x).right =
          SSet.opFunctor.map (SSet.const x) := by
        have h := congrArg (e₂.inv ≫ ·) h1
        rw [Iso.inv_hom_id_assoc, SSet.comp_const] at h
        exact h.trans (by ext d s; rfl)
      let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
      exact SSet.opFunctor.map_injective hop_map
    rw [hc₀_val, SSet.comp_const]
  have hcolim_val : (simplicialUndercategoryVertexEquiv (t ≫ p₀) c).val = SSet.const x := by
    rw [hc_eq, Equiv.apply_symm_apply]
  have hcolim : IsColimitDiagram (simplicialUndercategoryVertexEquiv (t ≫ p₀) c).val :=
    (isInfinityColimit_iff_isColimitDiagram (t ≫ p₀) c).1 hrest_init
  rwa [hcolim_val] at hcolim

/-- Helper: constant left cone over a weakly contractible shape is a limit cone. -/
private theorem isLimitCone_const_of_isWeaklyContractible' {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (x : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsLimitCone (SSet.const x : K ⟶ C)
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
          (SSet.const x : K ⟶ C) ⦋0⦌).symm
        ⟨SSet.const x, SSet.comp_const _ _⟩) := by
  let t : K ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from K
  have ht : IsLeftCofinal t := isLeftCofinal_terminal_of_isWeaklyContractible hK
  let p₀ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  have hlim₀ : LeanFormalizations.Quasicategories.IsLimitCone p₀ (pointOvercategoryIdentity x) :=
    isFinal_pointOvercategoryIdentity x
  have hlim_shared : LeanFormalizations.Quasicategories.IsLimitCone (t ≫ p₀)
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict t p₀).app (op ⦋0⦌)
        (pointOvercategoryIdentity x)) :=
    (ht.isLimitCone_iff p₀ (pointOvercategoryIdentity x)).1 hlim₀
  have hp_eq : t ≫ p₀ = SSet.const x := SSet.comp_const t x
  have hlim_to : LeanFormalizations.Quasicategories.IsLimitCone (SSet.const x : K ⟶ C)
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo t hp_eq).app (op ⦋0⦌)
        (pointOvercategoryIdentity x)) :=
    LeanFormalizations.Quasicategories.IsFinal.map_iso hlim_shared
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hp_eq))
  have hcone_eq :
      (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo t hp_eq).app (op ⦋0⦌)
        (pointOvercategoryIdentity x) =
      (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
          (SSet.const x : K ⟶ C) ⦋0⦌).symm
        ⟨SSet.const x, SSet.comp_const _ _⟩ := by
    apply Under.UnderMorphism.ext
    rw [LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_app_right,
      LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right]
    exact SSet.comp_const (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ t)) x
  rwa [hcone_eq] at hlim_to

/-- Classification of 1-simplices of `simplicialJoin L Y`: every edge lies in `L`, lies in `Y`,
or is the unique mixed edge from a vertex `x : L _⦋0⦌` to a vertex `y : Y _⦋0⦌`. -/
private theorem simplicialJoin_edge_cases {L Y : SSet.{u}}
    (σ : (simplicialJoin L Y) _⦋1⦌) :
    (∃ eL : L _⦋1⦌, (simplicialJoinInl L Y).app (op ⦋1⦌) eL = σ) ∨
    (∃ eY : Y _⦋1⦌, (simplicialJoinInr L Y).app (op ⦋1⦌) eY = σ) ∨
    (∃ (x : L _⦋0⦌) (y : Y _⦋0⦌),
      SSet.yonedaEquiv (((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.const x ×ₘ SSet.const y)) : (Δ[1] : SSet.{u}) ⟶ simplicialJoin L Y) = σ) := by
  let e := DiagramDecomposition.concreteJoinIso L Y
  rcases hs : e.hom.app (op ⦋1⦌) σ with ⟨sh, hlen, data⟩
  cases sh with
  | leftOnly k =>
    simp only [DiagramDecompositionRetraction.Assembly.Shape.total,
      DiagramDecompositionRetraction.Assembly.Shape.frontCount,
      DiagramDecompositionRetraction.Assembly.Shape.backCount] at hlen
    have hk : k = 1 := by omega
    subst hk
    left
    refine ⟨data, ?_⟩
    apply (CategoryTheory.mono_iff_injective (e.hom.app (op ⦋1⦌))).1 inferInstance
    rw [hs]
    change (simplicialJoinInl L Y ≫ DiagramDecomposition.concreteJoinComparison L Y).app (op ⦋1⦌) data = _
    rw [DiagramDecomposition.simplicialJoinInl_concreteJoinComparison]
    rfl
  | rightOnly l =>
    simp only [DiagramDecompositionRetraction.Assembly.Shape.total,
      DiagramDecompositionRetraction.Assembly.Shape.frontCount,
      DiagramDecompositionRetraction.Assembly.Shape.backCount] at hlen
    have hl : l = 1 := by omega
    subst hl
    right; left
    refine ⟨data, ?_⟩
    apply (CategoryTheory.mono_iff_injective (e.hom.app (op ⦋1⦌))).1 inferInstance
    rw [hs]
    change (simplicialJoinInr L Y ≫ DiagramDecomposition.concreteJoinComparison L Y).app (op ⦋1⦌) data = _
    rw [DiagramDecomposition.simplicialJoinInr_concreteJoinComparison]
    rfl
  | mixed k l =>
    simp only [DiagramDecompositionRetraction.Assembly.Shape.total,
      DiagramDecompositionRetraction.Assembly.Shape.frontCount,
      DiagramDecompositionRetraction.Assembly.Shape.backCount] at hlen
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk; subst hl
    right; right
    let x : L _⦋0⦌ := data.1
    let y : Y _⦋0⦌ := data.2
    refine ⟨x, y, ?_⟩
    let m1 : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0] :=
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv
    let m2 : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ simplicialJoin L Y :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.const x ×ₘ SSet.const y)
    let m : (Δ[1] : SSet.{u}) ⟶ simplicialJoin L Y := m1 ≫ m2
    apply (CategoryTheory.mono_iff_injective (e.hom.app (op ⦋1⦌))).1 inferInstance
    apply SSet.yonedaEquiv.symm.injective
    have hm_inl : SSet.stdSimplex.δ (1 : Fin 2) ≫ m ≫ e.hom =
        SSet.const x ≫ DiagramDecomposition.concreteJoinInl := by
      let inl0 : (Δ[0] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0] :=
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]
      let inlLY : L ⟶ simplicialJoin L Y := simplicialJoinInl L Y
      have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ m1 = inl0 := by
        change SSet.stdSimplex.δ (1 : Fin 2) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
          LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]
        rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have h1 : inl0 ≫ m2 = SSet.const x ≫ inlLY :=
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
          (SSet.const x) (SSet.const y)
      calc
        SSet.stdSimplex.δ (1 : Fin 2) ≫ m ≫ e.hom
            = (SSet.stdSimplex.δ (1 : Fin 2) ≫ m1) ≫ m2 ≫ e.hom := by
              simp only [m, Category.assoc]
        _ = (inl0 ≫ m2) ≫ e.hom := by
              rw [h0, Category.assoc]
        _ = SSet.const x ≫ inlLY ≫ e.hom := by
              rw [h1, Category.assoc]
        _ = SSet.const x ≫ DiagramDecomposition.concreteJoinInl :=
              congrArg (SSet.const x ≫ ·)
                DiagramDecomposition.simplicialJoinInl_concreteJoinComparison
    have hm_inr : SSet.stdSimplex.δ (0 : Fin 2) ≫ m ≫ e.hom =
        SSet.const y ≫ DiagramDecomposition.concreteJoinInr := by
      let inr0 : (Δ[0] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0] :=
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]
      let inrLY : Y ⟶ simplicialJoin L Y := simplicialJoinInr L Y
      have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ m1 = inr0 := by
        change SSet.stdSimplex.δ (0 : Fin 2) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
          LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]
        rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have h1 : inr0 ≫ m2 = SSet.const y ≫ inrLY :=
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
          (SSet.const x) (SSet.const y)
      calc
        SSet.stdSimplex.δ (0 : Fin 2) ≫ m ≫ e.hom
            = (SSet.stdSimplex.δ (0 : Fin 2) ≫ m1) ≫ m2 ≫ e.hom := by
              simp only [m, Category.assoc]
        _ = (inr0 ≫ m2) ≫ e.hom := by
              rw [h0, Category.assoc]
        _ = SSet.const y ≫ inrLY ≫ e.hom := by
              rw [h1, Category.assoc]
        _ = SSet.const y ≫ DiagramDecomposition.concreteJoinInr :=
              congrArg (SSet.const y ≫ ·)
                DiagramDecomposition.simplicialJoinInr_concreteJoinComparison
    have hinl_eq : SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ := by
      ext i; fin_cases i; rfl
    have hinr_eq : SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ := by
      ext i; fin_cases i; rfl
    have hs_inl : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫
        SSet.yonedaEquiv.symm (e.hom.app (op ⦋1⦌) σ) =
        SSet.const x ≫ DiagramDecomposition.concreteJoinInl := by
      apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const, hs]
      refine (DiagramDecomposition.CutFamily.Simplex.restrict_inl_mixed
        (D := DiagramDecomposition.joinFamily L Y) data hlen).trans ?_
      change (⟨.leftOnly 0, rfl, L.map (𝟙 ⦋0⦌).op x⟩ :
        (DiagramDecomposition.joinFamily L Y).Simplex 0) = _
      rw [op_id, Functor.map_id_apply]
      rfl
    have hs_inr : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫
        SSet.yonedaEquiv.symm (e.hom.app (op ⦋1⦌) σ) =
        SSet.const y ≫ DiagramDecomposition.concreteJoinInr := by
      apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const, hs]
      refine (DiagramDecomposition.CutFamily.Simplex.restrict_inr_mixed
        (D := DiagramDecomposition.joinFamily L Y) data hlen).trans ?_
      change (⟨.rightOnly 0, _, Y.map (𝟙 ⦋0⦌).op y⟩ :
        (DiagramDecomposition.joinFamily L Y).Simplex 0) = _
      rw [op_id, Functor.map_id_apply]
      rfl
    have hm_eq : SSet.yonedaEquiv.symm (e.hom.app (op ⦋1⦌) (SSet.yonedaEquiv m)) = m ≫ e.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact (SSet.yonedaEquiv_comp m e.hom).symm
    change SSet.yonedaEquiv.symm (e.hom.app (op ⦋1⦌) (SSet.yonedaEquiv m)) = _
    rw [hm_eq]
    have hu := DiagramDecomposition.uniqueMixedSimplices_concreteJoin (L := L) (Y := Y)
      (p := 0) (q := 0) (SSet.const x) (SSet.const y)
    exact hu.unique
      ⟨by rw [← hinl_eq]; exact hm_inl, by rw [← hinr_eq]; exact hm_inr⟩
      ⟨hs_inl, hs_inr⟩

/-- Degenerate 1-simplex in `C` is an equivalence (`IsIso` in `C.HomotopyCategory`). -/
private theorem isIso_homMk_degenerate {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.σ 0 x))) := by
  have h : C.σ 0 x ∈ (SSet.equivalenceCore C).obj (op ⦋1⦌) := by
    have h1 : (SSet.Edge.id x).edge ∈ (SSet.equivalenceCore C).obj (op ⦋1⦌) :=
      (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
        (SSet.Edge.id x)).mpr (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
    exact h1
  exact (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (SSet.Edge.mk' (C.σ 0 x))).mp h

/-- Every edge in a Kan complex `Z` is an equivalence in `Z.HomotopyCategory`. -/
private theorem isIso_homMk_of_kanComplex {Z : SSet.{u}} [Z.KanComplex] (e : Z _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)) := by
  obtain ⟨g, hg⟩ := (bijective_comp_equivalenceCore_ι Z Z).2 (𝟙 Z)
  have hmem : e ∈ (SSet.equivalenceCore Z).obj (op ⦋1⦌) := by
    have h1 := congrArg (fun f ↦ f.app (op ⦋1⦌) e) hg
    change (g.app (op ⦋1⦌) e).1 = e at h1
    rw [← h1]
    exact (g.app (op ⦋1⦌) e).2
  exact (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (SSet.Edge.mk' e)).mp hmem

/-- A simplicial map `f : X ⟶ Y` between quasicategories preserves equivalence edges. -/
private theorem isIso_homMk_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) {e : X _⦋1⦌}
    (he : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e))) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (f.app (op ⦋1⦌) e))) := by
  have hinv := (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (SSet.Edge.mk' e)).mpr he
  have hinv' : (f.app (op ⦋1⦌) e) ∈ (SSet.equivalenceCore Y).obj (op ⦋1⦌) := by
    have h1 := congrArg (fun g ↦ g.app (op ⦋1⦌) ⟨e, hinv⟩) (SSet.equivalenceCoreMap_ι f)
    change ((SSet.equivalenceCore Y).ι.app (op ⦋1⦌)
      ((SSet.equivalenceCoreMap f).app (op ⦋1⦌) ⟨e, hinv⟩)) = f.app (op ⦋1⦌) e at h1
    rw [← h1]
    exact ((SSet.equivalenceCoreMap f).app (op ⦋1⦌) ⟨e, hinv⟩).2
  exact (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (SSet.Edge.mk' (f.app (op ⦋1⦌) e))).mp hinv'

/-- Being a quasicategory is invariant under simplicial isomorphism. -/
private theorem quasicategory_of_iso {X Y : SSet.{u}} [X.Quasicategory] (e : X ≅ Y) :
    Y.Quasicategory where
  hornFilling' _ _ σ₀ h₀ hₙ := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h₀ hₙ (σ₀ ≫ e.inv)
    exact ⟨σ ≫ e.hom, by rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id,
      Category.comp_id]⟩

/-- 2-out-of-3 on a 2-simplex: if `d₂` and `d₀` are equivalences in `C`, then `d₁` is too. -/
private theorem isIso_homMk_δ1_of_twoSimplex {C : SSet.{u}} [C.Quasicategory] (σ₂ : C _⦋2⦌)
    (hd₂ : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.δ 2 σ₂))))
    (hd₀ : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.δ 0 σ₂)))) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.δ 1 σ₂))) := by
  let e₀₁ : SSet.Edge (C.δ 1 (C.δ 2 σ₂)) (C.δ 0 (C.δ 2 σ₂)) := SSet.Edge.mk' (C.δ 2 σ₂)
  have h01 : C.δ 1 (C.δ 0 σ₂) = C.δ 0 (C.δ 2 σ₂) :=
    (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ (X := C) (n := 0) (i := 0) (j := 1) (by decide)) σ₂).symm
  have h10 : C.δ 1 (C.δ 1 σ₂) = C.δ 1 (C.δ 2 σ₂) :=
    (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ (X := C) (n := 0) (i := 1) (j := 1) (by decide)) σ₂).symm
  have h00 : C.δ 0 (C.δ 1 σ₂) = C.δ 0 (C.δ 0 σ₂) :=
    ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ (X := C) (n := 0) (i := 0) (j := 0) (by decide)) σ₂
  let e₁₂ : SSet.Edge (C.δ 0 (C.δ 2 σ₂)) (C.δ 0 (C.δ 0 σ₂)) :=
    (SSet.Edge.mk' (C.δ 0 σ₂)).ofEq h01 rfl
  let e₀₂ : SSet.Edge (C.δ 1 (C.δ 2 σ₂)) (C.δ 0 (C.δ 0 σ₂)) :=
    (SSet.Edge.mk' (C.δ 1 σ₂)).ofEq h10 h00
  have he₁₂_iso : IsIso (SSet.HomotopyCategory.homMk e₁₂) :=
    (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk e₁₂).mp
      ((LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
        (SSet.Edge.mk' (C.δ 0 σ₂))).mpr hd₀)
  let t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ :=
    SSet.Edge.CompStruct.ofTruncated
      { simplex := σ₂
        d₂ := rfl
        d₀ := rfl
        d₁ := rfl }
  have he₀₂_iso : IsIso (SSet.HomotopyCategory.homMk e₀₂) := by
    rw [← SSet.HomotopyCategory.homMk_comp_homMk t]
    infer_instance
  exact (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
    (SSet.Edge.mk' (C.δ 1 σ₂))).mp
    ((LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk e₀₂).mpr he₀₂_iso)

/-- Two maps `Δ[1] ⟶ Δ[2]` are equal when they agree on both vertices `δ 1` and `δ 0`. -/
private theorem stdSimplex_one_to_two_ext {f g : (Δ[1] : SSet.{u}) ⟶ Δ[2]}
    (h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ f = SSet.stdSimplex.δ (1 : Fin 2) ≫ g)
    (h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ f = SSet.stdSimplex.δ (0 : Fin 2) ≫ g) :
    f = g := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  · have h := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) h0
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
    exact h
  · have h := congrArg (fun m ↦ SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv m)) h1
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
    exact h

/-- Face identities for `simplicialJoinStdIso 0 1 : Δ[0] ⋆ Δ[1] ≅ Δ[2]`. -/
private theorem δ2_comp_simplicialJoinStdIso_zero_one_inv :
    SSet.stdSimplex.δ (2 : Fin 3) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) := by
  rw [Iso.comp_inv_eq]
  apply stdSimplex_one_to_two_ext
  · have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h0,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  · have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h0,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl

private theorem δ1_comp_simplicialJoinStdIso_zero_one_inv :
    SSet.stdSimplex.δ (1 : Fin 3) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) := by
  rw [Iso.comp_inv_eq]
  apply stdSimplex_one_to_two_ext
  · have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h0,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  · have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h0,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl

private theorem δ0_comp_simplicialJoinStdIso_zero_one_inv :
    SSet.stdSimplex.δ (0 : Fin 3) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 1).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
  rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl

/-- Face identities for `simplicialJoinStdIso 1 0 : Δ[1] ⋆ Δ[0] ≅ Δ[2]`. -/
private theorem δ2_comp_simplicialJoinStdIso_one_zero_inv :
    SSet.stdSimplex.δ (2 : Fin 3) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl

private theorem δ0_comp_simplicialJoinStdIso_one_zero_inv :
    SSet.stdSimplex.δ (0 : Fin 3) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq]
  apply stdSimplex_one_to_two_ext
  · have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h0,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  · have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h0,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl

private theorem δ1_comp_simplicialJoinStdIso_one_zero_inv :
    SSet.stdSimplex.δ (1 : Fin 3) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [Iso.comp_inv_eq]
  apply stdSimplex_one_to_two_ext
  · have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h0,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl
  · have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, h0,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro j; fin_cases j; rfl

/-! ### Factorization through `equivalenceCore` and coherent-isomorphism homotopy -/

/-- If a diagram `p : K ⟶ C` in an ∞-category `C` carries every edge of `K` to an equivalence in
`C`, then `p` factors through the equivalence core `SSet.equivalenceCore C`. -/
theorem exists_lift_equivalenceCore_of_forall_isIso_edge {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e)))) :
    ∃ p' : K ⟶ (SSet.equivalenceCore C : SSet.{u}), p' ≫ (SSet.equivalenceCore C).ι = p := by
  have hrange : SSet.Subcomplex.range p ≤ SSet.equivalenceCore C := by
    refine (isGreatest_equivalences_equivalenceCore C).2 ?_
    rintro ⟨y, ⟨e, rfl⟩⟩
    exact hp e
  exact ⟨SSet.Subcomplex.lift p hrange, SSet.Subcomplex.lift_ι p hrange⟩

/-- For any Kan complex `Z`, any weakly contractible simplicial set `K`, and any map `p : K ⟶ Z`,
there exist a vertex `z₀ : Z _⦋0⦌` and a coherent-isomorphism homotopy
`H : K ⊗ SSet.coherentIso ⟶ Z` from `SSet.const z₀` to `p`. -/
theorem exists_coherentIsoHomotopy_const_of_isWeaklyContractible {K Z : SSet.{u}} [Z.KanComplex]
    (hK : IsWeaklyContractible K) (p : K ⟶ Z) :
    ∃ (z₀ : Z _⦋0⦌) (H : K ⊗ SSet.coherentIso.{u} ⟶ Z),
      coherentEndpoint K SSet.coherentIso.x₀ ≫ H = SSet.const z₀ ∧
      coherentEndpoint K SSet.coherentIso.x₁ ≫ H = p := by
  let t : K ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from K
  let F := factorizationData rightAnodyneExtensions rightFibrations t
  have hi_anod : SSet.anodyneExtensions F.i :=
    rightAnodyneExtensions_le_anodyneExtensions _ F.hi
  have hi_weq : simplicialGeometricWeakEquivalences F.i :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions hi_anod
  have hq_weq : simplicialGeometricWeakEquivalences F.p :=
    simplicialGeometricWeakEquivalences_of_left_comp hi_weq (F.fac.symm ▸ hK)
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hq_fib : Fibration F.p := fibration_of_rightFibrations_of_kanComplex F.p F.hp
  have hZ_kan : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hq_rlp : (monomorphisms SSet.{u}).rlp F.p :=
    rlp_monomorphisms_of_simplicialGeometricWeakEquivalences F.p hq_weq
  -- Extend `p : K ⟶ Z` along the Kan anodyne map `F.i : K ⟶ F.Z`.
  have hZ_fib : Fibration (terminal.from Z) := (isFibrant_iff Z).1 inferInstance
  have hlift_p : HasLiftingProperty F.i (terminal.from Z) :=
    hi_anod (terminal.from Z) ((SSet.modelCategoryQuillen.fibration_iff (terminal.from Z)).1 hZ_fib)
  have hsq_p : CommSq p F.i (terminal.from Z) (terminal.from F.Z) := ⟨terminal.hom_ext _ _⟩
  let pW : F.Z ⟶ Z := hsq_p.lift
  have hpW : F.i ≫ pW = p := hsq_p.fac_left
  -- Choose a section `s : Δ[0] ⟶ F.Z` of the trivial Kan fibration `F.p : F.Z ⟶ Δ[0]`.
  obtain ⟨w₀, _⟩ := surjective_app_of_rlp_monomorphisms hq_rlp (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  let s : (Δ[0] : SSet.{u}) ⟶ F.Z := SSet.const w₀
  -- Build a `SSet.coherentIso`-homotopy `HW : F.Z ⊗ SSet.coherentIso ⟶ F.Z` via the subcomplex
  -- `A₀ ⊔ A₁` of `F.Z ⊗ SSet.coherentIso` spanned by the two endpoints.
  let A₀ : (F.Z ⊗ SSet.coherentIso.{u}).Subcomplex :=
    SSet.Subcomplex.range (coherentEndpoint F.Z SSet.coherentIso.x₀)
  let A₁ : (F.Z ⊗ SSet.coherentIso.{u}).Subcomplex :=
    SSet.Subcomplex.range (coherentEndpoint F.Z SSet.coherentIso.x₁)
  let A : (F.Z ⊗ SSet.coherentIso.{u}).Subcomplex := A₀ ⊔ A₁
  have hdisj : ∀ (n : SimplexCategoryᵒᵖ) (u : (F.Z ⊗ SSet.coherentIso.{u}).obj n),
      u ∈ A₀.obj n → u ∈ A₁.obj n → False := by
    rintro n u ⟨w₁, rfl⟩ ⟨w₂, hw⟩
    have hsnd := congrArg ((CartesianMonoidalCategory.snd F.Z SSet.coherentIso).app n) hw
    have hcomp (x : SSet.coherentIso.{u} _⦋0⦌) (w : F.Z.obj n) :
        (CartesianMonoidalCategory.snd F.Z SSet.coherentIso).app n
          ((coherentEndpoint F.Z x).app n w) =
          (SSet.const x : F.Z ⟶ SSet.coherentIso).app n w := by
      have h1 := congrArg (fun g ↦ g.app n w)
        (CartesianMonoidalCategory.lift_snd (𝟙 F.Z) (SSet.const x : F.Z ⟶ SSet.coherentIso))
      exact h1
    rw [hcomp, hcomp] at hsnd
    let θ : ⦋0⦌ ⟶ n.unop := SimplexCategory.const ⦋0⦌ n.unop 0
    have h0 := congrArg (SSet.coherentIso.map θ.op) hsnd
    have hc (x : SSet.coherentIso.{u} _⦋0⦌) (w : F.Z.obj n) :
        SSet.coherentIso.map θ.op ((SSet.const x : F.Z ⟶ SSet.coherentIso).app n w) = x := by
      have hn := NatTrans.naturality_apply (SSet.const x : F.Z ⟶ SSet.coherentIso) θ.op w
      rw [← hn]
      have h1 : (SSet.yonedaEquiv.symm (F.Z.map θ.op w) : (Δ[0] : SSet.{u}) ⟶ F.Z) ≫
          SSet.const x = SSet.const x := SSet.comp_const _ x
      have h2 := congrArg SSet.yonedaEquiv h1
      rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h2
    rw [hc, hc] at h0
    exact coherentIso_x₀_ne_x₁ h0.symm
  classical
  let top : (A : SSet.{u}) ⟶ F.Z :=
    { app := fun n ↦ TypeCat.ofHom fun u ↦
        let w := (CartesianMonoidalCategory.fst F.Z SSet.coherentIso).app n u.1
        if u.1 ∈ A₀.obj n then (F.p ≫ s).app n w else w
      naturality := fun {n m} f ↦ by
        ext u
        dsimp only [TypeCat.Fun.toFun_apply, types_comp_apply]
        by_cases hu : u.1 ∈ A₀.obj n
        · have hu' : (F.Z ⊗ SSet.coherentIso.{u}).map f u.1 ∈ A₀.obj m := A₀.map f hu
          change (if (F.Z ⊗ SSet.coherentIso.{u}).map f u.1 ∈ A₀.obj m then _ else _) =
            F.Z.map f (if u.1 ∈ A₀.obj n then _ else _)
          rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hu')),
            ite_eq_left_iff.2 (fun h ↦ False.elim (h hu))]
          exact NatTrans.naturality_apply
            (CartesianMonoidalCategory.fst F.Z SSet.coherentIso ≫ F.p ≫ s) f u.1
        · have hu₁ : u.1 ∈ A₁.obj n := u.2.resolve_left hu
          have hu₁' : (F.Z ⊗ SSet.coherentIso.{u}).map f u.1 ∈ A₁.obj m := A₁.map f hu₁
          have hu' : (F.Z ⊗ SSet.coherentIso.{u}).map f u.1 ∉ A₀.obj m :=
            fun h ↦ hdisj m _ h hu₁'
          change (if (F.Z ⊗ SSet.coherentIso.{u}).map f u.1 ∈ A₀.obj m then _ else _) =
            F.Z.map f (if u.1 ∈ A₀.obj n then _ else _)
          rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hu' h)),
            ite_eq_right_iff.2 (fun h ↦ False.elim (hu h))]
          exact NatTrans.naturality_apply (CartesianMonoidalCategory.fst F.Z SSet.coherentIso) f u.1 }
  have hlift_H : HasLiftingProperty A.ι F.p := hq_rlp _ (monomorphisms.infer_property _)
  have hsq_H : CommSq top A.ι F.p (SSet.stdSimplex.isTerminalObj₀.from _) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let HW : F.Z ⊗ SSet.coherentIso.{u} ⟶ F.Z := hsq_H.lift
  have hHW₀ : coherentEndpoint F.Z SSet.coherentIso.x₀ ≫ HW = F.p ≫ s := by
    ext n w
    have hmem : (coherentEndpoint F.Z SSet.coherentIso.x₀).app n w ∈ A.obj n :=
      Or.inl ⟨w, rfl⟩
    have hfac := congrArg (fun g ↦ g.app n ⟨(coherentEndpoint F.Z SSet.coherentIso.x₀).app n w, hmem⟩)
      hsq_H.fac_left
    have hfst : (CartesianMonoidalCategory.fst F.Z SSet.coherentIso).app n
        ((coherentEndpoint F.Z SSet.coherentIso.x₀).app n w) = w :=
      congrArg (fun g ↦ g.app n w)
        (CartesianMonoidalCategory.lift_fst (𝟙 F.Z)
          (SSet.const SSet.coherentIso.x₀ : F.Z ⟶ SSet.coherentIso))
    have hin : (coherentEndpoint F.Z SSet.coherentIso.x₀).app n w ∈ A₀.obj n := ⟨w, rfl⟩
    change HW.app n ((coherentEndpoint F.Z SSet.coherentIso.x₀).app n w) = (F.p ≫ s).app n w
    have hfac' : HW.app n ((coherentEndpoint F.Z SSet.coherentIso.x₀).app n w) =
        top.app n ⟨(coherentEndpoint F.Z SSet.coherentIso.x₀).app n w, hmem⟩ := hfac
    rw [hfac']
    change (if (coherentEndpoint F.Z SSet.coherentIso.x₀).app n w ∈ A₀.obj n then _ else _) = _
    rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hin)), hfst]
  have hHW₁ : coherentEndpoint F.Z SSet.coherentIso.x₁ ≫ HW = 𝟙 F.Z := by
    ext n w
    have hmem : (coherentEndpoint F.Z SSet.coherentIso.x₁).app n w ∈ A.obj n :=
      Or.inr ⟨w, rfl⟩
    have hfac := congrArg (fun g ↦ g.app n ⟨(coherentEndpoint F.Z SSet.coherentIso.x₁).app n w, hmem⟩)
      hsq_H.fac_left
    have hfst : (CartesianMonoidalCategory.fst F.Z SSet.coherentIso).app n
        ((coherentEndpoint F.Z SSet.coherentIso.x₁).app n w) = w :=
      congrArg (fun g ↦ g.app n w)
        (CartesianMonoidalCategory.lift_fst (𝟙 F.Z)
          (SSet.const SSet.coherentIso.x₁ : F.Z ⟶ SSet.coherentIso))
    have hnotin : (coherentEndpoint F.Z SSet.coherentIso.x₁).app n w ∉ A₀.obj n :=
      fun h ↦ hdisj n _ h ⟨w, rfl⟩
    change HW.app n ((coherentEndpoint F.Z SSet.coherentIso.x₁).app n w) = w
    have hfac' : HW.app n ((coherentEndpoint F.Z SSet.coherentIso.x₁).app n w) =
        top.app n ⟨(coherentEndpoint F.Z SSet.coherentIso.x₁).app n w, hmem⟩ := hfac
    rw [hfac']
    change (if (coherentEndpoint F.Z SSet.coherentIso.x₁).app n w ∈ A₀.obj n then _ else _) = _
    rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hnotin h)), hfst]
  let z₀ : Z _⦋0⦌ := SSet.yonedaEquiv (s ≫ pW)
  refine ⟨z₀, (F.i ▷ SSet.coherentIso.{u}) ≫ HW ≫ pW, ?_, ?_⟩
  · have hnat : coherentEndpoint K SSet.coherentIso.x₀ ≫ (F.i ▷ SSet.coherentIso.{u}) =
        F.i ≫ coherentEndpoint F.Z SSet.coherentIso.x₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [coherentEndpoint]
      · simp [coherentEndpoint, SSet.comp_const]
    rw [← Category.assoc, hnat, Category.assoc, ← Category.assoc (coherentEndpoint _ _), hHW₀,
      Category.assoc, ← Category.assoc F.i, F.fac]
    have hs : s ≫ pW = SSet.const z₀ := by
      rw [← SSet.yonedaEquiv_symm_zero]
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv (s ≫ pW)).symm
    rw [hs, SSet.comp_const]
  · have hnat : coherentEndpoint K SSet.coherentIso.x₁ ≫ (F.i ▷ SSet.coherentIso.{u}) =
        F.i ≫ coherentEndpoint F.Z SSet.coherentIso.x₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [coherentEndpoint]
      · simp [coherentEndpoint, SSet.comp_const]
    rw [← Category.assoc, hnat, Category.assoc, ← Category.assoc (coherentEndpoint _ _), hHW₁,
      Category.id_comp, hpW]

/-- Effect of `simplicialUndercategoryChange` on a vertex under `simplicialUndercategoryVertexEquiv`. -/
private theorem simplicialUndercategoryVertexEquiv_change {A K C D : SSet.{u}}
    {r : A ⟶ D} (p : K ⟶ C) (i : A ⟶ K) (q : C ⟶ D) (h : i ≫ p ≫ q = r)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    (simplicialUndercategoryVertexEquiv r
      ((simplicialUndercategoryChange (r := r) p i q h).app (op ⦋0⦌) c)).val =
    simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialUndercategoryVertexEquiv p c).val ≫ q := by
  let f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C := (simplicialUndercategoryVertexEquiv p c).val
  have hf : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ f = p :=
    (simplicialUndercategoryVertexEquiv p c).property
  have hc : c = (simplicialUndercategoryVertexEquiv p).symm ⟨f, hf⟩ :=
    (Equiv.symm_apply_apply (simplicialUndercategoryVertexEquiv p) c).symm
  have hmem : simplicialJoinInl A (Δ[0] : SSet.{u}) ≫
      (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f ≫ q) = r := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, ← Category.assoc _ f,
      hf, h]
  have hch : (simplicialUndercategoryChange (r := r) p i q h).app (op ⦋0⦌) c =
      (simplicialUndercategoryVertexEquiv r).symm
        ⟨simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ f ≫ q, hmem⟩ := by
    rw [simplicialUndercategoryVertexEquiv_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply (simplicialUndercategoryHomEquiv r Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    have hcomp : SSet.yonedaEquiv.symm ((simplicialUndercategoryChange (r := r) p i q h).app (op ⦋0⦌) c) =
        SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryChange (r := r) p i q h := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hcomp, simplicialUndercategoryHomEquiv_change]
    have hval : (simplicialUndercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c)).val = f := by
      rw [hc, simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
    rw [hval]
  rw [hch, Equiv.apply_symm_apply]

/-! ### Core construction: a colimit diagram factoring through `equivalenceCore C` -/

private theorem exists_colimit_in_equivalenceCore {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (p' : K ⟶ (SSet.equivalenceCore C : SSet.{u})) :
    ∃ cZ : (simplicialUndercategory p') _⦋0⦌,
      IsInfinityColimit p' cZ ∧
      IsInfinityColimit (p' ≫ (SSet.equivalenceCore C).ι)
        ((simplicialUndercategoryPostcomp p' (SSet.equivalenceCore C).ι).app (op ⦋0⦌) cZ) := by
  let Z : SSet.{u} := SSet.equivalenceCore C
  have : Z.KanComplex := equivalenceCore_kanComplex C
  obtain ⟨z₀, H', hH₀, hH₁⟩ :=
    exists_coherentIsoHomotopy_const_of_isWeaklyContractible hK p'
  let ι₀ := coherentEndpoint K SSet.coherentIso.x₀
  let ι₁ := coherentEndpoint K SSet.coherentIso.x₁
  let c₀ : (simplicialUndercategory (ι₀ ≫ H')) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv (ι₀ ≫ H')).symm
      ⟨SSet.const z₀, by rw [SSet.comp_const, hH₀]⟩
  have hc₀_colim : IsInfinityColimit (ι₀ ≫ H') c₀ := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    have hval : (simplicialUndercategoryVertexEquiv (ι₀ ≫ H') c₀).val = SSet.const z₀ := by
      dsimp only [c₀]; rw [Equiv.apply_symm_apply]
    rw [hval]
    exact isColimitDiagram_const_of_isWeaklyContractible' hK z₀
  have hrlp : (monomorphisms SSet.{u}).rlp
      (LeanFormalizations.Quasicategories.joinExtensionsRestrict ι₀ H') :=
    rlp_monomorphisms_joinExtensionsRestrict_of_rightAnodyne ι₀
      (rightAnodyneExtensions_coherentEndpoint K SSet.coherentIso.x₀) H'
  obtain ⟨cH_raw, hcH⟩ := surjective_app_of_rlp_monomorphisms hrlp (op ⦋0⦌) c₀
  let cH : (simplicialUndercategory H') _⦋0⦌ := cH_raw
  have hch_eq : (simplicialUndercategoryChange (r := ι₀ ≫ H') H' ι₀ (𝟙 Z)
      (by rw [Category.comp_id])).app (op ⦋0⦌) cH = c₀ := by
    apply (simplicialUndercategoryVertexEquiv (ι₀ ≫ H')).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_change, Category.comp_id]
    have hcH_right : ((LeanFormalizations.Quasicategories.joinExtensionsRestrict ι₀ H').app
        (op ⦋0⦌) cH).right = c₀.right := congrArg Under.Hom.right hcH
    have h1 := simplicialUndercategoryHomEquiv_stdSimplex_right (ι₀ ≫ H') ⦋0⦌
      (SSet.yonedaEquiv.symm c₀)
    have h2 := simplicialUndercategoryHomEquiv_stdSimplex_right H' ⦋0⦌
      (SSet.yonedaEquiv.symm cH)
    rw [Equiv.apply_symm_apply] at h1 h2
    have h3 : (simplicialUndercategoryVertexEquiv H' cH).val = cH.right := by
      have hv : cH = (simplicialUndercategoryVertexEquiv H').symm
          (simplicialUndercategoryVertexEquiv H' cH) := (Equiv.symm_apply_apply _ _).symm
      rw [← h2]
      conv_rhs => rw [hv, simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
    have h4 : (simplicialUndercategoryVertexEquiv (ι₀ ≫ H') c₀).val = c₀.right := by
      have hv : c₀ = (simplicialUndercategoryVertexEquiv (ι₀ ≫ H')).symm
          (simplicialUndercategoryVertexEquiv (ι₀ ≫ H') c₀) := (Equiv.symm_apply_apply _ _).symm
      rw [← h1]
      conv_rhs => rw [hv, simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
    rw [h3, h4]
    exact hcH_right
  have hcH_Z : IsInfinityColimit H' cH := by
    have hiff := (isCofinal_coherentEndpoint K SSet.coherentIso.x₀).isInitial_simplicialUndercategoryRestrict_iff H' cH
    exact hiff.2 (by rwa [hch_eq])
  let c₁ : (simplicialUndercategory (ι₁ ≫ H')) _⦋0⦌ :=
    (simplicialUndercategoryChange (r := ι₁ ≫ H') H' ι₁ (𝟙 Z) (by rw [Category.comp_id])).app
      (op ⦋0⦌) cH
  have hc₁_Z : IsInfinityColimit (ι₁ ≫ H') c₁ :=
    ((isCofinal_coherentEndpoint K SSet.coherentIso.x₁).isInitial_simplicialUndercategoryRestrict_iff
      H' cH).1 hcH_Z
  let ιZ : Z ⟶ C := (SSet.equivalenceCore C).ι
  let cH_C : (simplicialUndercategory (H' ≫ ιZ)) _⦋0⦌ :=
    (simplicialUndercategoryPostcomp H' ιZ).app (op ⦋0⦌) cH
  have hcH_C : IsInfinityColimit (H' ≫ ιZ) cH_C := by
    have hiff := (isCofinal_coherentEndpoint K SSet.coherentIso.x₀).isInitial_simplicialUndercategoryRestrict_iff
      (H' ≫ ιZ) cH_C
    apply hiff.2
    change IsInfinityColimit (ι₀ ≫ H' ≫ ιZ) _
    rw [isInfinityColimit_iff_isColimitDiagram,
      simplicialUndercategoryVertexEquiv_change, Category.comp_id]
    dsimp only [cH_C]
    rw [simplicialUndercategoryVertexEquiv_postcomp]
    have hrest_val : simplicialJoinBifunctor.map (ι₀ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialUndercategoryVertexEquiv H' cH).val = SSet.const z₀ := by
      have h1 := simplicialUndercategoryVertexEquiv_change (r := ι₀ ≫ H') H' ι₀ (𝟙 Z)
        (by rw [Category.comp_id]) cH
      rw [hch_eq, Category.comp_id] at h1
      have h3 : (simplicialUndercategoryVertexEquiv (ι₀ ≫ H') c₀).val = SSet.const z₀ := by
        dsimp only [c₀]; rw [Equiv.apply_symm_apply]
      rw [h3] at h1
      exact h1.symm
    rw [← Category.assoc, hrest_val, SSet.const_comp]
    exact isColimitDiagram_const_of_isWeaklyContractible' hK (ιZ.app (op ⦋0⦌) z₀)
  let cZ : (simplicialUndercategory p') _⦋0⦌ :=
    (simplicialUndercategoryChange (r := p') H' ι₁ (𝟙 Z) (by rw [Category.comp_id]; exact hH₁)).app
      (op ⦋0⦌) cH
  have hcZ_Z : IsInfinityColimit p' cZ := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    dsimp only [cZ]
    rw [simplicialUndercategoryVertexEquiv_change, Category.comp_id]
    have h1 := (isInfinityColimit_iff_isColimitDiagram (ι₁ ≫ H') c₁).1 hc₁_Z
    dsimp only [c₁] at h1
    rwa [simplicialUndercategoryVertexEquiv_change, Category.comp_id] at h1
  have hcZ_C : IsInfinityColimit (p' ≫ ιZ)
      ((simplicialUndercategoryPostcomp p' ιZ).app (op ⦋0⦌) cZ) := by
    have hc₁_C : IsInfinityColimit (ι₁ ≫ H' ≫ ιZ)
        ((simplicialUndercategoryChange (r := ι₁ ≫ H' ≫ ιZ) (H' ≫ ιZ) ι₁ (𝟙 C) (by simp)).app
          (op ⦋0⦌) cH_C) :=
      ((isCofinal_coherentEndpoint K SSet.coherentIso.x₁).isInitial_simplicialUndercategoryRestrict_iff
        (H' ≫ ιZ) cH_C).1 hcH_C
    rw [isInfinityColimit_iff_isColimitDiagram] at hc₁_C ⊢
    rw [simplicialUndercategoryVertexEquiv_postcomp]
    dsimp only [cZ]
    rw [simplicialUndercategoryVertexEquiv_change, Category.comp_id, Category.assoc]
    rw [simplicialUndercategoryVertexEquiv_change, Category.comp_id] at hc₁_C
    dsimp only [cH_C] at hc₁_C
    rwa [simplicialUndercategoryVertexEquiv_postcomp] at hc₁_C
  exact ⟨cZ, hcZ_Z, hcZ_C⟩

/-! ### HTT Corollary 4.4.4.10 (Colimits) -/

/-- **HTT Corollary 4.4.4.10(1) (April 9, 2017, printed p. 302, PDF p. 320).**
Let `C` be an ∞-category, let `K` be a weakly contractible simplicial set, and let `p : K ⟶ C`
carry every edge of `K` to an equivalence in `C`. Then `p` admits an ∞-colimit in `C`. -/
theorem exists_isInfinityColimit_of_isWeaklyContractible {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e)))) :
    ∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c := by
  obtain ⟨p', rfl⟩ := exists_lift_equivalenceCore_of_forall_isIso_edge p hp
  obtain ⟨cZ, _, hcC⟩ := exists_colimit_in_equivalenceCore hK p'
  exact ⟨_, hcC⟩

/-- **HTT Corollary 4.4.4.10(1) (diagram form).**
Under the hypotheses of Corollary 4.4.4.10, `p` extends to a colimit diagram `K ⋆ Δ[0] ⟶ C`. -/
theorem exists_isColimitDiagram_of_isWeaklyContractible {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e)))) :
    ∃ pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar = p ∧ IsColimitDiagram pBar := by
  obtain ⟨c, hc⟩ := exists_isInfinityColimit_of_isWeaklyContractible hK p hp
  exact ⟨(simplicialUndercategoryVertexEquiv p c).val,
    (simplicialUndercategoryVertexEquiv p c).property,
    (isInfinityColimit_iff_isColimitDiagram p c).1 hc⟩

/-- **HTT Corollary 4.4.4.10(2) (April 9, 2017, printed p. 302, PDF p. 320).**
Let `C` be an ∞-category, let `K` be a weakly contractible simplicial set, and let `p : K ⟶ C`
carry every edge of `K` to an equivalence in `C`. Then an arbitrary extension
`pBar : K ⋆ Δ[0] ⟶ C` of `p` is a colimit diagram if and only if `pBar` carries every edge of
`K ⋆ Δ[0]` to an equivalence in `C`. -/
theorem isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
    {K C : SSet.{u}} [C.Quasicategory] (hK : IsWeaklyContractible K)
    (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e))))
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hExt : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar = p) :
    IsColimitDiagram pBar ↔
      ∀ e : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋1⦌,
        IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (pBar.app (op ⦋1⦌) e))) := by
  let Z : SSet.{u} := SSet.equivalenceCore C
  have : Z.KanComplex := equivalenceCore_kanComplex C
  obtain ⟨p', hp'⟩ := exists_lift_equivalenceCore_of_forall_isIso_edge p hp
  subst hp'
  obtain ⟨cZ, hcZ_Z, hcZ_C⟩ := exists_colimit_in_equivalenceCore hK p'
  let ιZ : Z ⟶ C := (SSet.equivalenceCore C).ι
  let cColim : (simplicialUndercategory (p' ≫ ιZ)) _⦋0⦌ :=
    (simplicialUndercategoryPostcomp p' ιZ).app (op ⦋0⦌) cZ
  let cBar : (simplicialUndercategory (p' ≫ ιZ)) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv (p' ≫ ιZ)).symm ⟨pBar, hExt⟩
  have hcolim_iff : IsColimitDiagram pBar ↔ IsInfinityColimit (p' ≫ ιZ) cBar := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    dsimp only [cBar]
    rw [Equiv.apply_symm_apply]
  rw [hcolim_iff]
  constructor
  · intro hcBar
    have : (simplicialUndercategory (p' ≫ ιZ)).Quasicategory :=
      quasicategory_simplicialUndercategory (p' ≫ ιZ)
    have : (LeanFormalizations.Quasicategories.joinExtensions (p' ≫ ιZ)).Quasicategory :=
      quasicategory_simplicialUndercategory (p' ≫ ιZ)
    obtain ⟨hInit₁⟩ := ((isInfinityColimit_iff_isHInitial _ _).1 hcZ_C).isInitial_homotopyCategory
    obtain ⟨hInit₂⟩ := ((isInfinityColimit_iff_isHInitial _ _).1 hcBar).isInitial_homotopyCategory
    obtain ⟨e, he_src, he_tgt⟩ := hcZ_C.exists_hom cBar
    have he_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)) := by
      have hsrc : SSet.HomotopyCategory.mk ((simplicialUndercategory (p' ≫ ιZ)).δ 1 e) =
          SSet.HomotopyCategory.mk cColim := congrArg SSet.HomotopyCategory.mk he_src
      have htgt : SSet.HomotopyCategory.mk ((simplicialUndercategory (p' ≫ ιZ)).δ 0 e) =
          SSet.HomotopyCategory.mk cBar := congrArg SSet.HomotopyCategory.mk he_tgt
      have hI1 : Limits.IsInitial
          (SSet.HomotopyCategory.mk ((simplicialUndercategory (p' ≫ ιZ)).δ 1 e)) :=
        hInit₁.ofIso (eqToIso hsrc.symm)
      have hI2 : Limits.IsInitial
          (SSet.HomotopyCategory.mk ((simplicialUndercategory (p' ≫ ιZ)).δ 0 e)) :=
        hInit₂.ofIso (eqToIso htgt.symm)
      have huniq : SSet.HomotopyCategory.homMk (SSet.Edge.mk' e) = (hI1.uniqueUpToIso hI2).hom :=
        hI1.hom_ext _ _
      rw [huniq]
      infer_instance
    have hproj_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk'
        ((LeanFormalizations.Quasicategories.joinExtensionsProjection (p' ≫ ιZ)).app (op ⦋1⦌) e))) :=
      isIso_homMk_map (LeanFormalizations.Quasicategories.joinExtensionsProjection (p' ≫ ιZ)) he_iso
    let E : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C :=
      (LeanFormalizations.Quasicategories.joinExtensionsSimplexEquiv (p' ≫ ιZ) ⦋1⦌ e).val
    have hE_d1 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) ≫ E =
        (simplicialUndercategoryVertexEquiv (p' ≫ ιZ) cColim).val := by
      have h2 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 K ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) ≫ E = cColim.right :=
        congrArg (fun v ↦
          (LeanFormalizations.Quasicategories.joinExtensionsSimplexEquiv (p' ≫ ιZ) ⦋0⦌ v).val) he_src
      have h3 := simplicialUndercategoryHomEquiv_stdSimplex_right (p' ≫ ιZ) ⦋0⦌
        (SSet.yonedaEquiv.symm cColim)
      rw [Equiv.apply_symm_apply] at h3
      have h4 : (simplicialUndercategoryHomEquiv (p' ≫ ιZ) Δ[0]
          (SSet.yonedaEquiv.symm cColim)).val =
          (simplicialUndercategoryVertexEquiv (p' ≫ ιZ) cColim).val := by
        have hv : cColim = (simplicialUndercategoryVertexEquiv (p' ≫ ιZ)).symm
            (simplicialUndercategoryVertexEquiv (p' ≫ ιZ) cColim) :=
          (Equiv.symm_apply_apply _ _).symm
        conv_lhs => rw [hv, simplicialUndercategoryVertexEquiv_symm_apply,
          Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      exact h2.trans (h3.symm.trans h4)
    have hE_d0 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫ E = pBar := by
      have h2 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 K ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫ E = cBar.right :=
        congrArg (fun v ↦
          (LeanFormalizations.Quasicategories.joinExtensionsSimplexEquiv (p' ≫ ιZ) ⦋0⦌ v).val) he_tgt
      have h3 := simplicialUndercategoryHomEquiv_stdSimplex_right (p' ≫ ιZ) ⦋0⦌
        (SSet.yonedaEquiv.symm cBar)
      rw [Equiv.apply_symm_apply] at h3
      have h4 : (simplicialUndercategoryHomEquiv (p' ≫ ιZ) Δ[0]
          (SSet.yonedaEquiv.symm cBar)).val = pBar := by
        dsimp only [cBar]
        rw [simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
          Equiv.apply_symm_apply]
      exact h2.trans (h3.symm.trans h4)
    intro σ
    rcases simplicialJoin_edge_cases σ with ⟨eK, rfl⟩ | ⟨e0, rfl⟩ | ⟨k, y0, rfl⟩
    · have h : pBar.app (op ⦋1⦌) ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋1⦌) eK) =
          (p' ≫ ιZ).app (op ⦋1⦌) eK :=
        congrArg (fun g ↦ g.app (op ⦋1⦌) eK) hExt
      rw [h]
      exact hp eK
    · have he0 : e0 = (Δ[0] : SSet.{u}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0) := by
        apply SSet.stdSimplex.ext; intro i; exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm
      rw [he0]
      have hnat : pBar.app (op ⦋1⦌)
          ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋1⦌)
            ((Δ[0] : SSet.{u}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0))) =
          C.σ 0 (pBar.app (op ⦋0⦌)
            ((simplicialJoinInr K (Δ[0] : SSet.{u})).app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm 0))) := by
        have h1 := NatTrans.naturality_apply (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ pBar)
          (SimplexCategory.σ (0 : Fin 1)).op (SSet.stdSimplex.obj₀Equiv.symm 0)
        exact h1
      rw [hnat]
      exact isIso_homMk_degenerate _
    · have hy0 : SSet.const y0 = 𝟙 (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hy0]
      let τ : (Δ[2] : SSet.{u}) ⟶ C :=
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ E
      let σ₂ := SSet.yonedaEquiv τ
      have hd₂ : C.δ 2 σ₂ = SSet.yonedaEquiv
          ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (simplicialUndercategoryVertexEquiv (p' ≫ ιZ) cColim).val) := by
        dsimp only [σ₂, τ]
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
          δ2_comp_simplicialJoinStdIso_zero_one_inv, Category.assoc, Category.assoc,
          ← Functor.map_comp_assoc, CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]
        have hsplit : ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) =
            ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              (𝟙 K ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) := by
          rw [CategoryTheory.prod_comp, Category.comp_id, Category.id_comp]
        rw [hsplit, Functor.map_comp, Category.assoc, hE_d1]
      have hd₁ : C.δ 1 σ₂ = pBar.app (op ⦋1⦌) (SSet.yonedaEquiv
          (((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :
              (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (Δ[0] : SSet.{u}))) := by
        dsimp only [σ₂, τ]
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
          δ1_comp_simplicialJoinStdIso_zero_one_inv, Category.assoc, Category.assoc,
          ← Functor.map_comp_assoc, CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]
        have hsplit : ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) =
            ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              (𝟙 K ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) := by
          rw [CategoryTheory.prod_comp, Category.comp_id, Category.id_comp]
        rw [hsplit, Functor.map_comp, Category.assoc, hE_d0]
        let g1 : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0] :=
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv
        let g2 : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ simplicialJoin K (Δ[0] : SSet.{u}) :=
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))
        change SSet.yonedaEquiv (g1 ≫ g2 ≫ pBar) = pBar.app (op ⦋1⦌) (SSet.yonedaEquiv (g1 ≫ g2))
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
      have hd₀ : C.δ 0 σ₂ =
          (LeanFormalizations.Quasicategories.joinExtensionsProjection (p' ≫ ιZ)).app (op ⦋1⦌) e := by
        dsimp only [σ₂, τ]
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
          δ0_comp_simplicialJoinStdIso_zero_one_inv,
          LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
        rfl
      have hd₂_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.δ 2 σ₂))) := by
        rw [hd₂]
        dsimp only [cColim]
        rw [simplicialUndercategoryVertexEquiv_postcomp]
        let f1 : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0] :=
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv
        let f2 : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ simplicialJoin K (Δ[0] : SSet.{u}) :=
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))
        let f3 : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Z :=
          (simplicialUndercategoryVertexEquiv p' cZ).val
        have hmap : SSet.yonedaEquiv (f1 ≫ f2 ≫ f3 ≫ ιZ) =
            ιZ.app (op ⦋1⦌) (SSet.yonedaEquiv (f1 ≫ f2 ≫ f3)) := by
          have hcomp : f1 ≫ f2 ≫ f3 ≫ ιZ = (f1 ≫ f2 ≫ f3) ≫ ιZ := by
            rw [Category.assoc, Category.assoc]
          rw [hcomp, SSet.yonedaEquiv_comp]
        change IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk'
          (SSet.yonedaEquiv (f1 ≫ f2 ≫ f3 ≫ ιZ))))
        rw [hmap]
        exact isIso_homMk_map ιZ (isIso_homMk_of_kanComplex _)
      have hd₀_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.δ 0 σ₂))) := by
        rw [hd₀]; exact hproj_iso
      rw [← hd₁]
      exact isIso_homMk_δ1_of_twoSimplex σ₂ hd₂_iso hd₀_iso
  · intro hpBar
    obtain ⟨pBarZ, hpBarZ⟩ := exists_lift_equivalenceCore_of_forall_isIso_edge pBar hpBar
    have hpBarZ_inl : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBarZ = p' := by
      apply (cancel_mono ιZ).1
      rw [Category.assoc, hpBarZ, hExt]
    let cBarZ : (simplicialUndercategory p') _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv p').symm ⟨pBarZ, hpBarZ_inl⟩
    have hcBar_eq : cBar = (simplicialUndercategoryPostcomp p' ιZ).app (op ⦋0⦌) cBarZ := by
      apply (simplicialUndercategoryVertexEquiv (p' ≫ ιZ)).injective
      apply Subtype.ext
      dsimp only [cBar]
      rw [Equiv.apply_symm_apply, simplicialUndercategoryVertexEquiv_postcomp]
      dsimp only [cBarZ]
      rw [Equiv.apply_symm_apply, hpBarZ]
    have hlf : leftFibrations (LeanFormalizations.Quasicategories.joinExtensionsProjection p') :=
      LeanFormalizations.Quasicategories.leftFibrations_joinExtensionsProjection p'
    have hfib : Fibration (LeanFormalizations.Quasicategories.joinExtensionsProjection p') :=
      fibration_of_leftFibrations_of_kanComplex _ hlf
    have : (LeanFormalizations.Quasicategories.joinExtensions p').KanComplex :=
      isFibrant_of_fibration (LeanFormalizations.Quasicategories.joinExtensionsProjection p')
    have : (simplicialUndercategory p').KanComplex := this
    obtain ⟨eZ, heZ_src, heZ_tgt⟩ := hcZ_Z.exists_hom cBarZ
    have heZ_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' eZ)) :=
      isIso_homMk_of_kanComplex eZ
    have : (simplicialUndercategory (p' ≫ ιZ)).Quasicategory :=
      quasicategory_simplicialUndercategory (p' ≫ ιZ)
    have : (simplicialUndercategory p').Quasicategory :=
      quasicategory_simplicialUndercategory p'
    let eC := (simplicialUndercategoryPostcomp p' ιZ).app (op ⦋1⦌) eZ
    have heC_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' eC)) :=
      isIso_homMk_map (simplicialUndercategoryPostcomp p' ιZ) heZ_iso
    have heC_src : (simplicialUndercategory (p' ≫ ιZ)).δ 1 eC = cColim :=
      (NatTrans.naturality_apply (simplicialUndercategoryPostcomp p' ιZ)
        (SimplexCategory.δ (1 : Fin 2)).op eZ).symm.trans
        (congrArg ((simplicialUndercategoryPostcomp p' ιZ).app (op ⦋0⦌)) heZ_src)
    have heC_tgt : (simplicialUndercategory (p' ≫ ιZ)).δ 0 eC = cBar := by
      rw [hcBar_eq]
      exact (NatTrans.naturality_apply (simplicialUndercategoryPostcomp p' ιZ)
        (SimplexCategory.δ (0 : Fin 2)).op eZ).symm.trans
        (congrArg ((simplicialUndercategoryPostcomp p' ιZ).app (op ⦋0⦌)) heZ_tgt)
    let isoC : SSet.HomotopyCategory.mk cColim ≅ SSet.HomotopyCategory.mk cBar :=
      eqToIso (congrArg SSet.HomotopyCategory.mk heC_src.symm) ≪≫
        asIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' eC)) ≪≫
        eqToIso (congrArg SSet.HomotopyCategory.mk heC_tgt)
    rw [isInfinityColimit_iff_isHInitial]
    exact (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso isoC).1
      ((isInfinityColimit_iff_isHInitial _ _).1 hcZ_C)

/-- Standalone form of HTT Corollary 4.4.4.10(2) phrased directly on `pBar : K ⋆ Δ[0] ⟶ C`. -/
theorem isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl
    {K C : SSet.{u}} [C.Quasicategory] (hK : IsWeaklyContractible K)
    (pBar : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (hp : ∀ e : K _⦋1⦌, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk'
      ((simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar).app (op ⦋1⦌) e)))) :
    IsColimitDiagram pBar ↔
      ∀ e : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋1⦌,
        IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (pBar.app (op ⦋1⦌) e))) :=
  isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hK
    (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ pBar) hp pBar rfl

/-- Undercategory-vertex form of HTT Corollary 4.4.4.10(2). -/
theorem isInfinityColimit_iff_forall_isIso_edge_of_isWeaklyContractible
    {K C : SSet.{u}} [C.Quasicategory] (hK : IsWeaklyContractible K)
    (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e))))
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔
      ∀ e : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋1⦌,
        IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk'
          ((simplicialUndercategoryVertexEquiv p c).val.app (op ⦋1⦌) e))) :=
  (isInfinityColimit_iff_isColimitDiagram p c).trans
    (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hK p hp
      (simplicialUndercategoryVertexEquiv p c).val
      (simplicialUndercategoryVertexEquiv p c).property)

/-! ### Dual of HTT Corollary 4.4.4.10 (Limits) -/

/-- Dual core construction: a limit cone in `Z = equivalenceCore C` whose image in `C` is a limit
cone of `p' ≫ (equivalenceCore C).ι`. -/
private theorem exists_limit_in_equivalenceCore {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (p' : K ⟶ (SSet.equivalenceCore C : SSet.{u})) :
    ∃ cZ : (LeanFormalizations.Quasicategories.leftJoinExtensions p') _⦋0⦌,
      LeanFormalizations.Quasicategories.IsLimitCone p' cZ ∧
      LeanFormalizations.Quasicategories.IsLimitCone (p' ≫ (SSet.equivalenceCore C).ι)
        (((LeanFormalizations.Quasicategories.leftJoinExtensionsArrow K).map
            (Under.homMk (SSet.equivalenceCore C).ι rfl :
              Under.mk p' ⟶ Under.mk (p' ≫ (SSet.equivalenceCore C).ι))).left.app (op ⦋0⦌) cZ) := by
  let Z : SSet.{u} := SSet.equivalenceCore C
  have : Z.KanComplex := equivalenceCore_kanComplex C
  obtain ⟨z₀, H', hH₀, hH₁⟩ :=
    exists_coherentIsoHomotopy_const_of_isWeaklyContractible hK p'
  let ι₀ := coherentEndpoint K SSet.coherentIso.x₀
  let ι₁ := coherentEndpoint K SSet.coherentIso.x₁
  let ιZ : Z ⟶ C := (SSet.equivalenceCore C).ι
  let c₀Const : (LeanFormalizations.Quasicategories.leftJoinExtensions (SSet.const z₀ : K ⟶ Z)) _⦋0⦌ :=
    (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv (SSet.const z₀ : K ⟶ Z) ⦋0⦌).symm
      ⟨SSet.const z₀, SSet.comp_const _ _⟩
  have hc₀_const : LeanFormalizations.Quasicategories.IsLimitCone (SSet.const z₀ : K ⟶ Z) c₀Const :=
    isLimitCone_const_of_isWeaklyContractible' hK z₀
  let c₀ : (LeanFormalizations.Quasicategories.leftJoinExtensions (ι₀ ≫ H')) _⦋0⦌ :=
    (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv (ι₀ ≫ H') ⦋0⦌).symm
      ⟨SSet.const z₀, by rw [SSet.comp_const, hH₀]⟩
  have hc₀_lim : LeanFormalizations.Quasicategories.IsLimitCone (ι₀ ≫ H') c₀ := by
    have hiso := LeanFormalizations.Quasicategories.IsFinal.map_iso hc₀_const
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hH₀.symm))
    have heq : (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
        hH₀.symm)).hom.app (op ⦋0⦌) c₀Const = c₀ := by
      have hcast : ∀ {q₁ q₂ : K ⟶ Z} (hq : q₁ = q₂)
          (h₁ : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ SSet.const z₀ = q₁)
          (h₂ : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ SSet.const z₀ = q₂),
          (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hq)).hom.app (op ⦋0⦌)
            ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv q₁ ⦋0⦌).symm
              ⟨SSet.const z₀, h₁⟩) =
          (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv q₂ ⦋0⦌).symm
            ⟨SSet.const z₀, h₂⟩ := by
        intro q₁ q₂ hq _ _; subst hq; simp
      exact hcast hH₀.symm _ _
    rwa [heq] at hiso
  have hrlp : (monomorphisms SSet.{u}).rlp
      (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict ι₀ H') :=
    rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne ι₀
      (leftAnodyneExtensions_coherentEndpoint K SSet.coherentIso.x₀) H'
  obtain ⟨cH, hcH⟩ := surjective_app_of_rlp_monomorphisms hrlp (op ⦋0⦌) c₀
  have hcH_Z : LeanFormalizations.Quasicategories.IsLimitCone H' cH :=
    ((isLeftCofinal_coherentEndpoint K SSet.coherentIso.x₀).isLimitCone_iff H' cH).2
      (by rwa [hcH])
  let cZ : (LeanFormalizations.Quasicategories.leftJoinExtensions p') _⦋0⦌ :=
    (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo ι₁ hH₁).app (op ⦋0⦌) cH
  have hcZ_Z : LeanFormalizations.Quasicategories.IsLimitCone p' cZ := by
    have hc₁_Z := ((isLeftCofinal_coherentEndpoint K SSet.coherentIso.x₁).isLimitCone_iff H' cH).1 hcH_Z
    exact LeanFormalizations.Quasicategories.IsFinal.map_iso hc₁_Z
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hH₁))
  let postMap {L : SSet.{u}} (q : L ⟶ Z) :
      LeanFormalizations.Quasicategories.leftJoinExtensions q ⟶
        LeanFormalizations.Quasicategories.leftJoinExtensions (q ≫ ιZ) :=
    ((LeanFormalizations.Quasicategories.leftJoinExtensionsArrow L).map
      (Under.homMk ιZ rfl : Under.mk q ⟶ Under.mk (q ≫ ιZ))).left
  let cH_C : (LeanFormalizations.Quasicategories.leftJoinExtensions (H' ≫ ιZ)) _⦋0⦌ :=
    (postMap H').app (op ⦋0⦌) cH
  have hcH_C : LeanFormalizations.Quasicategories.IsLimitCone (H' ≫ ιZ) cH_C := by
    apply ((isLeftCofinal_coherentEndpoint K SSet.coherentIso.x₀).isLimitCone_iff (H' ≫ ιZ) cH_C).2
    have hH₀C : ι₀ ≫ H' ≫ ιZ = SSet.const (ιZ.app (op ⦋0⦌) z₀) := by
      rw [← Category.assoc, hH₀, SSet.const_comp]
    have hconstC : LeanFormalizations.Quasicategories.IsLimitCone
        (SSet.const (ιZ.app (op ⦋0⦌) z₀) : K ⟶ C)
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
            (SSet.const (ιZ.app (op ⦋0⦌) z₀) : K ⟶ C) ⦋0⦌).symm
          ⟨SSet.const (ιZ.app (op ⦋0⦌) z₀), SSet.comp_const _ _⟩) :=
      isLimitCone_const_of_isWeaklyContractible' hK (ιZ.app (op ⦋0⦌) z₀)
    have hiso := LeanFormalizations.Quasicategories.IsFinal.map_iso hconstC
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hH₀C.symm))
    have heq : (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
        hH₀C.symm)).hom.app (op ⦋0⦌)
          ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
              (SSet.const (ιZ.app (op ⦋0⦌) z₀) : K ⟶ C) ⦋0⦌).symm
            ⟨SSet.const (ιZ.app (op ⦋0⦌) z₀), SSet.comp_const _ _⟩) =
        (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict ι₀ (H' ≫ ιZ)).app (op ⦋0⦌)
          cH_C := by
      apply Under.UnderMorphism.ext
      have hL : ((eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
          hH₀C.symm)).hom.app (op ⦋0⦌)
            ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv
                (SSet.const (ιZ.app (op ⦋0⦌) z₀) : K ⟶ C) ⦋0⦌).symm
              ⟨SSet.const (ιZ.app (op ⦋0⦌) z₀), SSet.comp_const _ _⟩)).right =
          SSet.const (ιZ.app (op ⦋0⦌) z₀) := by
        have hcast : ∀ {q₁ q₂ : K ⟶ C} (hq : q₁ = q₂)
            (h₁ : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ SSet.const (ιZ.app (op ⦋0⦌) z₀) = q₁),
            ((eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hq)).hom.app (op ⦋0⦌)
              ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv q₁ ⦋0⦌).symm
                ⟨SSet.const (ιZ.app (op ⦋0⦌) z₀), h₁⟩)).right =
            SSet.const (ιZ.app (op ⦋0⦌) z₀) := by
          intro q₁ q₂ hq _; subst hq; rfl
        exact hcast hH₀C.symm _
      have hR : ((LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict ι₀ (H' ≫ ιZ)).app
          (op ⦋0⦌) cH_C).right = SSet.const (ιZ.app (op ⦋0⦌) z₀) := by
        have h1 := LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_app_right
          ι₀ (rfl : ι₀ ≫ H' ≫ ιZ = ι₀ ≫ H' ≫ ιZ) (op ⦋0⦌) cH_C
        have h2 : ((LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo
            ι₀ (rfl : ι₀ ≫ H' ≫ ιZ = ι₀ ≫ H' ≫ ιZ)).app (op ⦋0⦌) cH_C).right =
            ((LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict ι₀ (H' ≫ ιZ)).app
              (op ⦋0⦌) cH_C).right := by
          simp [LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo]
        rw [← h2, h1]
        have h3 : cH_C.right = cH.right ≫ ιZ := rfl
        have h4 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ ι₀) ≫ cH.right = SSet.const z₀ := by
          have h5 := LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_app_right
            ι₀ (rfl : ι₀ ≫ H' = ι₀ ≫ H') (op ⦋0⦌) cH
          have h6 : ((LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo
              ι₀ (rfl : ι₀ ≫ H' = ι₀ ≫ H')).app (op ⦋0⦌) cH).right = c₀.right := by
            simp [LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo, hcH]
          rw [h6] at h5
          exact h5.symm
        change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ ι₀) ≫ cH_C.right = _
        rw [h3]
        exact (Category.assoc
          (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ ι₀))
          (cH.right : simplicialJoin (Δ[0] : SSet.{u}) (K ⊗ SSet.coherentIso.{u}) ⟶ Z)
          ιZ).symm.trans ((congrArg (· ≫ ιZ) h4).trans (SSet.const_comp _ _))
      rw [hL, hR]
    rwa [heq] at hiso
  have hH₁C : ι₁ ≫ H' ≫ ιZ = p' ≫ ιZ := by rw [← Category.assoc, hH₁]
  have hc₁_C := ((isLeftCofinal_coherentEndpoint K SSet.coherentIso.x₁).isLimitCone_iff (H' ≫ ιZ) cH_C).1 hcH_C
  have hcZ_C_to : LeanFormalizations.Quasicategories.IsLimitCone (p' ≫ ιZ)
      ((LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo ι₁ hH₁C).app (op ⦋0⦌) cH_C) :=
    LeanFormalizations.Quasicategories.IsFinal.map_iso hc₁_C
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hH₁C))
  have hcZ_C_eq :
      (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo ι₁ hH₁C).app (op ⦋0⦌) cH_C =
      (postMap p').app (op ⦋0⦌) cZ := by
    apply Under.UnderMorphism.ext
    rw [LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_app_right]
    have h1 : cH_C.right = cH.right ≫ ιZ := rfl
    have h2 : cZ.right = LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ ι₁) ≫ cH.right :=
      LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo_app_right ι₁ hH₁ (op ⦋0⦌) cH
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ ι₁) ≫ cH_C.right = cZ.right ≫ ιZ
    rw [h1, h2]
    exact (Category.assoc _ _ _).symm
  rw [hcZ_C_eq] at hcZ_C_to
  exact ⟨cZ, hcZ_Z, hcZ_C_to⟩

/-- **Dual of HTT Corollary 4.4.4.10(1) (shared limit-cone form).**
Let `C` be an ∞-category, let `K` be a weakly contractible simplicial set, and let `p : K ⟶ C`
carry every edge of `K` to an equivalence in `C`. Then `p` has a limit cone in `C`. -/
theorem exists_isLimitCone_of_isWeaklyContractible {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e)))) :
    ∃ c : (LeanFormalizations.Quasicategories.leftJoinExtensions p) _⦋0⦌,
      LeanFormalizations.Quasicategories.IsLimitCone p c := by
  obtain ⟨p', rfl⟩ := exists_lift_equivalenceCore_of_forall_isIso_edge p hp
  obtain ⟨cZ, _, hcC⟩ := exists_limit_in_equivalenceCore hK p'
  exact ⟨_, hcC⟩

/-- **Dual of HTT Corollary 4.4.4.10(1) (Book overcategory form).**
Under the hypotheses of Corollary 4.4.4.10, `p` admits an ∞-limit in `simplicialOvercategory p`. -/
theorem exists_isInfinityLimit_of_isWeaklyContractible {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e)))) :
    ∃ c : (simplicialOvercategory p) _⦋0⦌, IsInfinityLimit p c := by
  obtain ⟨c, hc⟩ := exists_isLimitCone_of_isWeaklyContractible hK p hp
  refine ⟨(simplicialOvercategoryIsoShared p).inv.app (op ⦋0⦌) c, ?_⟩
  rw [isInfinityLimit_iff_isLimitCone]
  have heq : (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌)
      ((simplicialOvercategoryIsoShared p).inv.app (op ⦋0⦌) c) = c :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialOvercategoryIsoShared p).inv_hom_id (op ⦋0⦌)) c
  rwa [heq]

/-- **Dual of HTT Corollary 4.4.4.10(2) (limit-cone characterization).**
Let `C` be an ∞-category, let `K` be a weakly contractible simplicial set, and let `p : K ⟶ C`
carry every edge of `K` to an equivalence in `C`. Then an arbitrary left-cone extension
`pBar : Δ[0] ⋆ K ⟶ C` of `p` is a limit cone if and only if `pBar` carries every edge of
`Δ[0] ⋆ K` to an equivalence in `C`. -/
theorem isLimitCone_iff_forall_isIso_edge_of_isWeaklyContractible
    {K C : SSet.{u}} [C.Quasicategory] (hK : IsWeaklyContractible K)
    (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e))))
    (pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hExt : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ pBar = p) :
    LeanFormalizations.Quasicategories.IsLimitCone p
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p ⦋0⦌).symm
          ⟨pBar, hExt⟩) ↔
      ∀ e : (simplicialJoin (Δ[0] : SSet.{u}) K) _⦋1⦌,
        IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (pBar.app (op ⦋1⦌) e))) := by
  let Z : SSet.{u} := SSet.equivalenceCore C
  have : Z.KanComplex := equivalenceCore_kanComplex C
  obtain ⟨p', hp'⟩ := exists_lift_equivalenceCore_of_forall_isIso_edge p hp
  subst hp'
  obtain ⟨cZ, hcZ_Z, hcZ_C⟩ := exists_limit_in_equivalenceCore hK p'
  let ιZ : Z ⟶ C := (SSet.equivalenceCore C).ι
  let post : LeanFormalizations.Quasicategories.leftJoinExtensions p' ⟶
      LeanFormalizations.Quasicategories.leftJoinExtensions (p' ≫ ιZ) :=
    ((LeanFormalizations.Quasicategories.leftJoinExtensionsArrow K).map
      (Under.homMk ιZ rfl : Under.mk p' ⟶ Under.mk (p' ≫ ιZ))).left
  let cLim : (LeanFormalizations.Quasicategories.leftJoinExtensions (p' ≫ ιZ)) _⦋0⦌ :=
    post.app (op ⦋0⦌) cZ
  let cBar : (LeanFormalizations.Quasicategories.leftJoinExtensions (p' ≫ ιZ)) _⦋0⦌ :=
    (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv (p' ≫ ιZ) ⦋0⦌).symm
      ⟨pBar, hExt⟩
  let isoSh := simplicialOvercategoryIsoShared (p' ≫ ιZ)
  have : (simplicialOvercategory (p' ≫ ιZ)).Quasicategory :=
    quasicategory_simplicialOvercategory (p' ≫ ιZ)
  have : (LeanFormalizations.Quasicategories.leftJoinExtensions (p' ≫ ιZ)).Quasicategory :=
    quasicategory_of_iso isoSh
  have hlim_to_book (v : (LeanFormalizations.Quasicategories.leftJoinExtensions (p' ≫ ιZ)) _⦋0⦌) :
      LeanFormalizations.Quasicategories.IsLimitCone (p' ≫ ιZ) v ↔
        IsInfinityLimit (p' ≫ ιZ) (isoSh.inv.app (op ⦋0⦌) v) := by
    rw [isInfinityLimit_iff_isLimitCone]
    have heq : isoSh.hom.app (op ⦋0⦌) (isoSh.inv.app (op ⦋0⦌) v) = v :=
      ConcreteCategory.congr_hom (NatTrans.congr_app isoSh.inv_hom_id (op ⦋0⦌)) v
    rw [heq]
  constructor
  · intro hcBar
    have hBar_book := (hlim_to_book cBar).1 hcBar
    have hLim_book := (hlim_to_book cLim).1 hcZ_C
    obtain ⟨hTerm₁⟩ := ((isInfinityLimit_iff_isHFinal _ _).1 hBar_book).isTerminal_homotopyCategory
    obtain ⟨hTerm₂⟩ := ((isInfinityLimit_iff_isHFinal _ _).1 hLim_book).isTerminal_homotopyCategory
    obtain ⟨e, he_src, he_tgt⟩ := hcZ_C.exists_hom cBar
    let eBook := isoSh.inv.app (op ⦋1⦌) e
    have heBook_src : (simplicialOvercategory (p' ≫ ιZ)).δ 1 eBook =
        isoSh.inv.app (op ⦋0⦌) cBar :=
      (NatTrans.naturality_apply isoSh.inv (SimplexCategory.δ (1 : Fin 2)).op e).symm.trans
        (congrArg (isoSh.inv.app (op ⦋0⦌)) he_src)
    have heBook_tgt : (simplicialOvercategory (p' ≫ ιZ)).δ 0 eBook =
        isoSh.inv.app (op ⦋0⦌) cLim :=
      (NatTrans.naturality_apply isoSh.inv (SimplexCategory.δ (0 : Fin 2)).op e).symm.trans
        (congrArg (isoSh.inv.app (op ⦋0⦌)) he_tgt)
    have heBook_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' eBook)) := by
      have hT1 : Limits.IsTerminal
          (SSet.HomotopyCategory.mk ((simplicialOvercategory (p' ≫ ιZ)).δ 1 eBook)) :=
        hTerm₁.ofIso (eqToIso (congrArg SSet.HomotopyCategory.mk heBook_src.symm))
      have hT2 : Limits.IsTerminal
          (SSet.HomotopyCategory.mk ((simplicialOvercategory (p' ≫ ιZ)).δ 0 eBook)) :=
        hTerm₂.ofIso (eqToIso (congrArg SSet.HomotopyCategory.mk heBook_tgt.symm))
      have huniq : SSet.HomotopyCategory.homMk (SSet.Edge.mk' eBook) =
          (hT1.uniqueUpToIso hT2).hom := hT2.hom_ext _ _
      rw [huniq]
      infer_instance
    have he_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' e)) := by
      have heq : isoSh.hom.app (op ⦋1⦌) eBook = e :=
        ConcreteCategory.congr_hom (NatTrans.congr_app isoSh.inv_hom_id (op ⦋1⦌)) e
      rw [← heq]
      exact isIso_homMk_map isoSh.hom heBook_iso
    have hproj_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk'
        ((LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (p' ≫ ιZ)).app
          (op ⦋1⦌) e))) :=
      isIso_homMk_map (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (p' ≫ ιZ))
        he_iso
    let E : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ C :=
      (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv (p' ≫ ιZ) ⦋1⦌ e).val
    have hE_d1 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ E = pBar :=
      congrArg (fun v ↦
        (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv (p' ≫ ιZ) ⦋0⦌ v).val) he_src
    have hE_d0 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ E = cZ.right ≫ ιZ :=
      congrArg (fun v ↦
        (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv (p' ≫ ιZ) ⦋0⦌ v).val) he_tgt
    intro σ
    rcases simplicialJoin_edge_cases σ with ⟨e0, rfl⟩ | ⟨eK, rfl⟩ | ⟨y0, k, rfl⟩
    · have he0 : e0 = (Δ[0] : SSet.{u}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0) := by
        apply SSet.stdSimplex.ext; intro i; exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm
      rw [he0]
      have hnat : pBar.app (op ⦋1⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋1⦌)
            ((Δ[0] : SSet.{u}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0))) =
          C.σ 0 (pBar.app (op ⦋0⦌)
            ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌)
              (SSet.stdSimplex.obj₀Equiv.symm 0))) := by
        have h1 := NatTrans.naturality_apply (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ pBar)
          (SimplexCategory.σ (0 : Fin 1)).op (SSet.stdSimplex.obj₀Equiv.symm 0)
        exact h1
      rw [hnat]
      exact isIso_homMk_degenerate _
    · have h : pBar.app (op ⦋1⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋1⦌) eK) =
          (p' ≫ ιZ).app (op ⦋1⦌) eK :=
        congrArg (fun g ↦ g.app (op ⦋1⦌) eK) hExt
      rw [h]
      exact hp eK
    · have hy0 : SSet.const y0 = 𝟙 (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hy0]
      let τ : (Δ[2] : SSet.{u}) ⟶ C :=
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.const k) ≫ E
      let σ₂ := SSet.yonedaEquiv τ
      have hd₂ : C.δ 2 σ₂ =
          (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (p' ≫ ιZ)).app
            (op ⦋1⦌) e := by
        dsimp only [σ₂, τ]
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
          δ2_comp_simplicialJoinStdIso_one_zero_inv,
          LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
        rfl
      have hd₀ : C.δ 0 σ₂ = SSet.yonedaEquiv
          ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k) ≫
            cZ.right ≫ ιZ) := by
        dsimp only [σ₂, τ]
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
          δ0_comp_simplicialJoinStdIso_one_zero_inv, Category.assoc, Category.assoc,
          ← Functor.map_comp_assoc, CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]
        have hsplit : (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)) =
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)) ≫
              (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) := by
          rw [CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]
        rw [hsplit, Functor.map_comp, Category.assoc, hE_d0]
        rfl
      have hd₁ : C.δ 1 σ₂ = pBar.app (op ⦋1⦌) (SSet.yonedaEquiv
          (((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k)) :
              (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) K)) := by
        dsimp only [σ₂, τ]
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc,
          δ1_comp_simplicialJoinStdIso_one_zero_inv, Category.assoc, Category.assoc,
          ← Functor.map_comp_assoc, CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]
        have hsplit : (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)) =
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)) ≫
              (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) := by
          rw [CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]
        rw [hsplit, Functor.map_comp, Category.assoc, hE_d1]
        let g1 : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0] :=
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv
        let g2 : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ simplicialJoin (Δ[0] : SSet.{u}) K :=
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k)
        change SSet.yonedaEquiv (g1 ≫ g2 ≫ pBar) = pBar.app (op ⦋1⦌) (SSet.yonedaEquiv (g1 ≫ g2))
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
      have hd₂_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.δ 2 σ₂))) := by
        rw [hd₂]; exact hproj_iso
      have hd₀_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.δ 0 σ₂))) := by
        rw [hd₀]
        let f1 : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) Δ[0] :=
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv
        let f2 : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ simplicialJoin (Δ[0] : SSet.{u}) K :=
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const k)
        let f3 : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ Z := cZ.right
        have hmap : SSet.yonedaEquiv (f1 ≫ f2 ≫ f3 ≫ ιZ) =
            ιZ.app (op ⦋1⦌) (SSet.yonedaEquiv (f1 ≫ f2 ≫ f3)) := by
          have hcomp : f1 ≫ f2 ≫ f3 ≫ ιZ = (f1 ≫ f2 ≫ f3) ≫ ιZ := by
            rw [Category.assoc, Category.assoc]
          rw [hcomp, SSet.yonedaEquiv_comp]
        change IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk'
          (SSet.yonedaEquiv (f1 ≫ f2 ≫ f3 ≫ ιZ))))
        rw [hmap]
        exact isIso_homMk_map ιZ (isIso_homMk_of_kanComplex _)
      rw [← hd₁]
      exact isIso_homMk_δ1_of_twoSimplex σ₂ hd₂_iso hd₀_iso
  · intro hpBar
    obtain ⟨pBarZ, hpBarZ⟩ := exists_lift_equivalenceCore_of_forall_isIso_edge pBar hpBar
    have hpBarZ_inr : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ pBarZ = p' := by
      apply (cancel_mono ιZ).1
      rw [Category.assoc, hpBarZ, hExt]
    let cBarZ : (LeanFormalizations.Quasicategories.leftJoinExtensions p') _⦋0⦌ :=
      (LeanFormalizations.Quasicategories.leftJoinExtensionsSimplexEquiv p' ⦋0⦌).symm
        ⟨pBarZ, hpBarZ_inr⟩
    have hrfZ : rightFibrations
        (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p') :=
      LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection p'
    have hfibZ : Fibration (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p') :=
      fibration_of_rightFibrations_of_kanComplex _ hrfZ
    have : (LeanFormalizations.Quasicategories.leftJoinExtensions p').KanComplex :=
      isFibrant_of_fibration (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p')
    obtain ⟨eZ, heZ_src, heZ_tgt⟩ := hcZ_Z.exists_hom cBarZ
    have heZ_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' eZ)) :=
      isIso_homMk_of_kanComplex eZ
    let eC := post.app (op ⦋1⦌) eZ
    have heC_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' eC)) :=
      isIso_homMk_map post heZ_iso
    have hpost_bar : post.app (op ⦋0⦌) cBarZ = cBar := by
      apply Under.UnderMorphism.ext
      exact hpBarZ
    have heC_src :
        (LeanFormalizations.Quasicategories.leftJoinExtensions (p' ≫ ιZ)).δ 1 eC = cBar := by
      rw [← hpost_bar]
      exact (NatTrans.naturality_apply post (SimplexCategory.δ (1 : Fin 2)).op eZ).symm.trans
        (congrArg (post.app (op ⦋0⦌)) heZ_src)
    have heC_tgt :
        (LeanFormalizations.Quasicategories.leftJoinExtensions (p' ≫ ιZ)).δ 0 eC = cLim :=
      (NatTrans.naturality_apply post (SimplexCategory.δ (0 : Fin 2)).op eZ).symm.trans
        (congrArg (post.app (op ⦋0⦌)) heZ_tgt)
    let eBook := isoSh.inv.app (op ⦋1⦌) eC
    have heBook_iso : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' eBook)) :=
      isIso_homMk_map isoSh.inv heC_iso
    have heBook_src : (simplicialOvercategory (p' ≫ ιZ)).δ 1 eBook =
        isoSh.inv.app (op ⦋0⦌) cBar :=
      (NatTrans.naturality_apply isoSh.inv (SimplexCategory.δ (1 : Fin 2)).op eC).symm.trans
        (congrArg (isoSh.inv.app (op ⦋0⦌)) heC_src)
    have heBook_tgt : (simplicialOvercategory (p' ≫ ιZ)).δ 0 eBook =
        isoSh.inv.app (op ⦋0⦌) cLim :=
      (NatTrans.naturality_apply isoSh.inv (SimplexCategory.δ (0 : Fin 2)).op eC).symm.trans
        (congrArg (isoSh.inv.app (op ⦋0⦌)) heC_tgt)
    let isoBook : SSet.HomotopyCategory.mk (isoSh.inv.app (op ⦋0⦌) cBar) ≅
        SSet.HomotopyCategory.mk (isoSh.inv.app (op ⦋0⦌) cLim) :=
      eqToIso (congrArg SSet.HomotopyCategory.mk heBook_src.symm) ≪≫
        asIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' eBook)) ≪≫
        eqToIso (congrArg SSet.HomotopyCategory.mk heBook_tgt)
    rw [hlim_to_book, isInfinityLimit_iff_isHFinal]
    exact (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso isoBook).2
      ((isInfinityLimit_iff_isHFinal _ _).1 ((hlim_to_book cLim).1 hcZ_C))

/-- **Dual of HTT Corollary 4.4.4.10(1) (Book limit-diagram form).**
Under the hypotheses of Corollary 4.4.4.10, `p` extends to a limit diagram `Δ[0] ⋆ K ⟶ C`. -/
theorem exists_isLimitDiagram_of_isWeaklyContractible {K C : SSet.{u}} [C.Quasicategory]
    (hK : IsWeaklyContractible K) (p : K ⟶ C)
    (hp : ∀ e : K _⦋1⦌, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (p.app (op ⦋1⦌) e)))) :
    ∃ pBar : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ pBar = p ∧ IsLimitDiagram pBar := by
  obtain ⟨c, hc⟩ := exists_isInfinityLimit_of_isWeaklyContractible hK p hp
  exact ⟨(simplicialOvercategoryVertexEquiv p c).val,
    (simplicialOvercategoryVertexEquiv p c).property,
    (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩

end

end HigherToposTheory
