module

public import HigherToposTheory.Chapter7.CellLikeProperMorphisms
public import HigherToposTheory.Chapter7.CoherentSpaceProperGlobalSections
public import HigherToposTheory.Chapter7.InductiveAndInverseLimitDim
public import HigherToposTheory.Chapter7.IrreducibleSpaceShape
public import HigherToposTheory.Chapter7.ProperGeometricMorphismComposition
public import HigherToposTheory.Chapter7.ProperTopologicalMaps
public import HigherToposTheory.Chapter7.SpectralValuativeQuotient

import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter7.DirectImageSheaves
import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback
import HigherToposTheory.Chapter7.SheafLimitEquivalence

/-!
# Bounded qcqs spectral valuative cell-like quotient (toward HTT Remark 7.3.6.13)

This module formalizes the bounded quasi-compact quasi-separated (qcqs) spectral valuative
topos-theoretic receiver toward
[HTT Remark 7.3.6.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=804)
(April 9, 2017, printed p. 786, PDF p. 804) and
[HTT Proposition 7.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802)
(printed p. 784, PDF p. 802), tracked on Hub `#4087` and `#3675`:

1. **Irreducible-space sheaf shape bridge (HTT Lemma 7.3.6.11 → standard `HasTrivialSheafShape`)**:
   - `openSheavesIsoStandard`: literal simplicial isomorphism
     `IrreducibleSpaceShape.OpenSheaves X ≅ sheavesOfSpace (ULift.{u + 1} X) spaces.{u}`
     commuting strictly in all simplicial degrees with global sections
     (`openSheavesIsoStandard_hom_globalSections`, `openSheavesIsoStandard_hom_ι`,
     `openSheavesIsoStandard_inv_ι`).
   - `hasTrivialSheafShape_ulift_of_irreducible`: every irreducible topological space `X : Type u`
     satisfies the standard `HasTrivialSheafShape (ULift.{u + 1} X)`.
2. **Coherent-source properness without Hausdorffness on the source**:
   - `isProperGeometricMorphism_fst_coherent_small`, `isProperGeometricMorphism_snd_coherent`:
     for a coherent space `T` (`CompactSpace`, `QuasiSeparatedSpace`, `PrespectralSpace`) and a
     locally compact space `B`, the product projection induces a proper geometric morphism
     (combining HTT Corollary 7.3.5.3, Proposition 7.3.1.11, and Proposition 7.3.1.6(3)).
   - `isProperGeometricMorphism_of_coherent_to_locallyCompact_t2`: for any coherent space `T`,
     any locally compact Hausdorff space `B`, and any continuous map `p : C(T, B)`, the induced
     geometric morphism `p_* : Shv(ULift T) ⟶ Shv(ULift B)` is proper (factoring through the
     closed graph embedding `T ↪ T × B` and `snd : T × B → B`, using HTT Proposition 7.3.1.6(4)).
3. **Open-chart separated-quotient embeddings and finite compact-chart dimension bound**:
   - `genericExists_of_isOpen`, `generizationsChain_of_isOpen`, `val_center_open_eq`: open
     subspaces of a sober valuative space inherit `GenericExists` and `GenerizationsChain` with
     unchanged maximal generizations.
   - `openChartQuotientMap`, `openChartQuotientMap_injective`, `range_openChartQuotientMap`,
     `isClosedEmbedding_openChartQuotientMap`: the canonical map from an open chart's intrinsic
     separated quotient into the ambient separated quotient is a continuous injection with range
     `proj '' U`, and a closed embedding whenever the chart quotient is compact and the ambient
     quotient is Hausdorff.
   - `hasCoveringDimLE_of_finite_compact_charts`: finite compact-chart covering-dimension bound
     `HasCoveringDimLE B (Finset.univ.sup d)` via `HasCoveringDimLE.iUnion_finset_isClosed`.
4. **Bounded qcqs spectral valuative cell-like quotient theorem**:
   - `isProperGeometricMorphism_spectralValuativeQuotient` and
     `hasFiberwiseTrivialShape_spectralValuativeQuotient`: unconditionally for every
     `SpectralSpace T` with `GenerizationsChain T`, the separated quotient map
     `p = SpectralValuativeQuotient.projMap` induces a proper geometric morphism with fiberwise
     trivial sheaf shape.
   - `isToposCellLike_spectralValuativeQuotient_of_hasCoveringDimLE`,
     `isToposCellLike_spectralValuativeQuotient_of_finite_open_charts`, and
     `isToposCellLike_of_separating_surjective_t2`: whenever the separated quotient has finite
     covering dimension — in particular whenever `T` is covered by finitely many open charts `U_i`
     whose intrinsic separated quotients are compact of finite covering dimension `d_i` (with no
     saturation hypothesis on `U_i`, no separation on `T`, and no hypercompleteness on `Shv(T)`) —
     the geometric morphism `p_* : Shv(ULift T) ⟶ Shv(ULift B)` is cell-like
     (`IsToposCellLike IsProperGeometricMorphism`, i.e., proper with fully faithful `p^*`).

## Attribution

- The sheaf-model comparison roadmap for `openSheavesIsoStandard` and
  `hasTrivialSheafShape_ulift_of_irreducible` follows the source-level design by `Yonoha` on Hub
  `#4087`
  (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8042108188`).
- The finite compact-chart covering-dimension adapter `hasCoveringDimLE_of_finite_compact_charts`
  and the open-chart maximal-generization embedding (`openChartQuotientMap`,
  `range_openChartQuotientMap`) follow the source-level sketches by `Yonoha` on Hub `#4087`
  (`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8024808990`,
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8027757890`).

## Scope boundary

This module proves the bounded qcqs topological and ∞-topos-theoretic cell-like quotient theorem.
It does **not** construct adic/Berkovich rigid analytic spaces or identify rigid affinoid charts
with `SpectralValuativeQuotient.Space`; `docs/ledger.csv` row `7.3.6.13` remains `planned`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite
  SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open HigherToposTheory.IrreducibleSpaceShape
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ProperGeometricMorphismComposition
open HigherToposTheory.ProperTopologicalMaps
open HigherToposTheory.LocallyCompactProductToposPullback
open HigherToposTheory.CoherentSpaceProperGlobalSections
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeProperMorphisms
open HigherToposTheory.SpectralValuativeQuotient
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.SpectralValuativeCellLike

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Irreducible-space sheaf shape bridge (HTT Lemma 7.3.6.11 → `HasTrivialSheafShape`) -/

section IrreducibleBridge

variable (X : Type u) [TopologicalSpace X]

/-- Order isomorphism between `ULift.{u + 1} (Opens X)` and `Opens (ULift.{u + 1} X)`. -/
@[expose] def liftedOpensOrderIso : ULift.{u + 1} (Opens X) ≃o Opens (ULift.{u + 1} X) where
  toFun U := Opens.comap ⟨ULift.down, continuous_uliftDown⟩ U.down
  invFun V := ULift.up (Opens.comap ⟨ULift.up, continuous_uliftUp⟩ V)
  left_inv U := by
    apply ULift.ext
    ext x
    rfl
  right_inv V := by
    ext ⟨x⟩
    rfl
  map_rel_iff' := by
    intro U V
    constructor
    · intro h x hx
      exact h (show ULift.up.{u + 1} x ∈
        Opens.comap ⟨ULift.down, continuous_uliftDown⟩ U.down from hx)
    · intro h ⟨x⟩ hx
      exact h hx

@[simp] theorem liftedOpensOrderIso_top :
    liftedOpensOrderIso X ⟨⊤⟩ = ⊤ := by
  ext ⟨x⟩
  rfl

/-- Simplicial isomorphism between the poset nerve `OpenIndex X` and
`nerve (Opens (ULift.{u + 1} X))`. -/
@[expose] def liftedOpensNerveIso :
    OpenIndex X ≅ nerve (Opens (ULift.{u + 1} X)) :=
  NecklaceCubes.nerveIsoOfOrderIso (liftedOpensOrderIso X)

/-- Simplicial isomorphism between the standard contravariant open-poset nerve
`nerve (Opens (ULift.{u + 1} X))ᵒᵖ` and `(OpenIndex X).op`. -/
@[expose] def openIndexOpIso :
    nerve (Opens (ULift.{u + 1} X))ᵒᵖ ≅ (OpenIndex X).op :=
  nerveOpIso (Opens (ULift.{u + 1} X)) ≪≫ SSet.opFunctor.mapIso (liftedOpensNerveIso X).symm

private theorem presheafOp_openIndexOpIso (F : (OpenIndex X).op ⟶ spaces.{u}) :
    presheafOp ((openIndexOpIso X).hom ≫ F) =
      (liftedOpensNerveIso X).inv ≫ oppositeDiagram X F := by
  unfold presheafOp oppositeDiagram openIndexOpIso nerveOpOpIso
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.symm_hom, SSet.opFunctor.map_comp, Category.assoc]
  rw [← SSet.opFunctor.map_comp_assoc, Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp]
  have hnat : (liftedOpensNerveIso X).inv ≫
      (SSet.opFunctorCompOpFunctorIso.app (OpenIndex X)).inv =
      (SSet.opFunctorCompOpFunctorIso.app (nerve (Opens (ULift.{u + 1} X)))).inv ≫
        SSet.opFunctor.map (SSet.opFunctor.map (liftedOpensNerveIso X).inv) :=
    (SSet.opFunctorCompOpFunctorIso.inv).naturality (liftedOpensNerveIso X).inv
  rw [← Category.assoc, ← hnat, Category.assoc]

private theorem nerve_poset_hom_ext_local {P : Type (u + 1)} [PartialOrder P]
    {K : SSet.{u + 1}} {f g : K ⟶ nerve P}
    (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  refine CategoryTheory.Functor.ext (F := f.app d x) (G := g.app d x)
    (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  let v : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop i
  have hv := (f.naturality_apply v.op x).symm.trans ((h _).trans (g.naturality_apply v.op x))
  exact congrArg (fun z : ComposableArrows P 0 ↦ z.obj 0) hv

/-- Transport a `CoveringOpenSieve X U` along `liftedOpensOrderIso X` to a standard covering sieve
on `Opens (ULift.{u + 1} X)`. -/
private def transportSieve {U : Opens X} (S : CoveringOpenSieve X U) :
    Set (Opens (ULift.{u + 1} X)) :=
  {W | ((liftedOpensOrderIso X).symm W).down ∈ S.members}

private theorem isCoveringSieve_transportSieve {U : Opens X} (S : CoveringOpenSieve X U) :
    IsCoveringSieve (liftedOpensOrderIso X ⟨U⟩) (transportSieve X S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W hVW hW
    exact S.downward ((liftedOpensOrderIso X).symm.monotone hVW) hW
  · intro W hW
    have hle : (liftedOpensOrderIso X).symm W ≤ ⟨U⟩ := S.le_open hW
    simpa using (liftedOpensOrderIso X).monotone hle
  · rintro ⟨x⟩ hx
    obtain ⟨V, hV, hxV⟩ := S.covers x hx
    exact Set.mem_iUnion₂.mpr ⟨liftedOpensOrderIso X ⟨V⟩, by simpa [transportSieve] using hV, hxV⟩

/-- Order isomorphism between the lifted sieve members `posetSubBelow (· ∈ transportSieve X S) _`
and `ULift.{u + 1} S.members`. -/
private def transportSieveSubIso {U : Opens X} (S : CoveringOpenSieve X U) :
    posetSubBelow (· ∈ transportSieve X S) (liftedOpensOrderIso X ⟨U⟩) ≃o
      ULift.{u + 1} S.members where
  toFun W := ULift.up ⟨((liftedOpensOrderIso X).symm W.1).down, W.2.2⟩
  invFun V :=
    ⟨liftedOpensOrderIso X ⟨V.down.1⟩,
      (liftedOpensOrderIso X).monotone (S.le_open V.down.2),
      by simp [transportSieve]⟩
  left_inv W := by
    apply Subtype.ext
    exact (liftedOpensOrderIso X).apply_symm_apply W.1
  right_inv V := by
    apply ULift.ext
    apply Subtype.ext
    have h := (liftedOpensOrderIso X).symm_apply_apply ⟨V.down.1⟩
    exact congrArg ULift.down h
  map_rel_iff' := by
    intro W₁ W₂
    change ((liftedOpensOrderIso X).symm W₁.1).down ≤ ((liftedOpensOrderIso X).symm W₂.1).down ↔
      W₁.1 ≤ W₂.1
    exact (liftedOpensOrderIso X).symm.le_iff_le

private theorem openCone_comp_liftedOpensNerveIso {U : Opens X} (S : CoveringOpenSieve X U) :
    simplicialJoinBifunctor.map
        ((NecklaceCubes.nerveIsoOfOrderIso (transportSieveSubIso X S)).hom ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) ≫
      S.openCone ≫ (liftedOpensNerveIso X).hom =
      posetRightCone (· ∈ transportSieve X S) (liftedOpensOrderIso X ⟨U⟩) := by
  apply nerve_poset_hom_ext_local
  intro z
  rcases simplicialJoin_vertex_mem_range
      (nerve (posetSubBelow (· ∈ transportSieve X S) (liftedOpensOrderIso X ⟨U⟩)))
      (Δ[0] : SSet.{u + 1}) z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have hL : simplicialJoinInl _ _ ≫
        simplicialJoinBifunctor.map
          ((NecklaceCubes.nerveIsoOfOrderIso (transportSieveSubIso X S)).hom ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫
        S.openCone ≫ (liftedOpensNerveIso X).hom =
        (NecklaceCubes.nerveIsoOfOrderIso (transportSieveSubIso X S)).hom ≫
          nerveMap S.includeOpens ≫ (liftedOpensNerveIso X).hom := by
      rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality,
        Category.assoc, ← Category.assoc (simplicialJoinInl _ _)]
      dsimp only [CoveringOpenSieve.openCone]
      rw [nerveCoconeDiagram_inl]
    have hR : simplicialJoinInl _ _ ≫
        posetRightCone (· ∈ transportSieve X S) (liftedOpensOrderIso X ⟨U⟩) =
        nerveMap (posetSubBelowCovIncl (· ∈ transportSieve X S) (liftedOpensOrderIso X ⟨U⟩)) :=
      posetRightCone_inl _ _
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) x
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) x
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine ComposableArrows.ext₀ ?_
    exact (liftedOpensOrderIso X).apply_symm_apply (x.obj 0).1
  · have hL : simplicialJoinInr _ _ ≫
        simplicialJoinBifunctor.map
          ((NecklaceCubes.nerveIsoOfOrderIso (transportSieveSubIso X S)).hom ×ₘ
            𝟙 (Δ[0] : SSet.{u + 1})) ≫
        S.openCone ≫ (liftedOpensNerveIso X).hom =
        SSet.const (posetVertex (liftedOpensOrderIso X ⟨U⟩)) := by
      rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality,
        Category.id_comp, ← Category.assoc (simplicialJoinInr _ _)]
      dsimp only [CoveringOpenSieve.openCone]
      rw [nerveCoconeDiagram_inr]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
      rfl
    have hR : simplicialJoinInr _ _ ≫
        posetRightCone (· ∈ transportSieve X S) (liftedOpensOrderIso X ⟨U⟩) =
        SSet.const (posetVertex (liftedOpensOrderIso X ⟨U⟩)) :=
      posetRightCone_inr _ _
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) y
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌)) y
    exact h1.trans h2.symm

/-- Transport a standard covering sieve on `ULift.{u + 1} X` back to a `CoveringOpenSieve X`. -/
private def untransportSieve {U' : Opens (ULift.{u + 1} X)} {S' : Set (Opens (ULift.{u + 1} X))}
    (hS' : IsCoveringSieve U' S') :
    CoveringOpenSieve X ((liftedOpensOrderIso X).symm U').down where
  members := Set.ofPred fun V : Opens X ↦ liftedOpensOrderIso X ⟨V⟩ ∈ S'
  le_open {V} hV := by
    have hle := hS'.2.1 _ hV
    exact (liftedOpensOrderIso X).symm.monotone hle
  downward {V W} hVW hW :=
    hS'.1 ((liftedOpensOrderIso X).monotone (show (⟨V⟩ : ULift.{u + 1} (Opens X)) ≤ ⟨W⟩ from hVW))
      hW
  covers x hx := by
    have hx' : ULift.up x ∈ (U' : Set (ULift.{u + 1} X)) := hx
    obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp (hS'.2.2 hx')
    refine ⟨((liftedOpensOrderIso X).symm W).down, ?_, hxW⟩
    show liftedOpensOrderIso X ((liftedOpensOrderIso X).symm W) ∈ S'
    rw [(liftedOpensOrderIso X).apply_symm_apply W]
    exact hW

private theorem posetRightCone_comp_presheafOp_openIndexOpIso
    (F : (OpenIndex X).op ⟶ spaces.{u}) {U : Opens X} (S : CoveringOpenSieve X U) :
    posetRightCone (· ∈ transportSieve X S) (liftedOpensOrderIso X ⟨U⟩) ≫
      presheafOp ((openIndexOpIso X).hom ≫ F) =
      simplicialJoinBifunctor.map
        ((NecklaceCubes.nerveIsoOfOrderIso (transportSieveSubIso X S)).hom ×ₘ
          𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (S.openCone ≫ oppositeDiagram X F) := by
  rw [← openCone_comp_liftedOpensNerveIso X S, presheafOp_openIndexOpIso X F]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- A presheaf `F : (OpenIndex X).op ⟶ spaces.{u}` satisfies `IrreducibleSpaceShape.IsOpenSheaf X F`
if and only if its transport `(openIndexOpIso X).hom ≫ F` satisfies the standard sheaf condition
`IsSheaf`. -/
theorem isOpenSheaf_iff_isSheaf (F : (OpenIndex X).op ⟶ spaces.{u}) :
    IsOpenSheaf X F ↔ IsSheaf ((openIndexOpIso X).hom ≫ F) := by
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  rw [isSheaf_iff_isColimitDiagram_op]
  constructor
  · intro hF U' S' hS'
    let U : Opens X := ((liftedOpensOrderIso X).symm U').down
    let S : CoveringOpenSieve X U := untransportSieve X hS'
    have hU : liftedOpensOrderIso X ⟨U⟩ = U' :=
      (liftedOpensOrderIso X).apply_symm_apply U'
    have hS : transportSieve X S = S' := by
      ext W
      show liftedOpensOrderIso X ((liftedOpensOrderIso X).symm W) ∈ S' ↔ W ∈ S'
      rw [(liftedOpensOrderIso X).apply_symm_apply W]
    have hTrans :
        IsColimitDiagram (posetRightCone (· ∈ transportSieve X S) (liftedOpensOrderIso X ⟨U⟩) ≫
          presheafOp ((openIndexOpIso X).hom ≫ F)) := by
      rw [posetRightCone_comp_presheafOp_openIndexOpIso X F S]
      exact (isColimitDiagram_restrict_iff
        (isCofinal_of_isIso (NecklaceCubes.nerveIsoOfOrderIso (transportSieveSubIso X S)).hom)
        (S.openCone ≫ oppositeDiagram X F)).1 (hF U S)
    rw [← hU, ← hS]
    exact hTrans
  · intro hF U S
    have hTrans :
        IsColimitDiagram (posetRightCone (· ∈ transportSieve X S) (liftedOpensOrderIso X ⟨U⟩) ≫
          presheafOp ((openIndexOpIso X).hom ≫ F)) :=
      hF (liftedOpensOrderIso X ⟨U⟩) (transportSieve X S) (isCoveringSieve_transportSieve X S)
    rw [posetRightCone_comp_presheafOp_openIndexOpIso X F S] at hTrans
    exact (isColimitDiagram_restrict_iff
      (isCofinal_of_isIso (NecklaceCubes.nerveIsoOfOrderIso (transportSieveSubIso X S)).hom)
      (S.openCone ≫ oppositeDiagram X F)).2 hTrans

/-- Literal simplicial isomorphism between `IrreducibleSpaceShape.OpenSheaves X` and the standard
∞-category of sheaves of spaces `sheavesOfSpace (ULift.{u + 1} X) spaces.{u}`. -/
def openSheavesIsoStandard :
    (OpenSheaves X : SSet.{u + 1}) ≅ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) where
  hom := fullSubcategoryPre (openIndexOpIso X).hom (fun F hF ↦ by
    rw [mem_sheavesOfSpace_vertex, ← isOpenSheaf_iff_isSheaf X F]
    have hF' := (mem_fullSubcategory_obj_zero _ _).1 hF
    have hObj : SSet.HomotopyCategory.objEquiv
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv (OpenIndex X).op spaces.{u} F)) =
        functionSpaceVertexEquiv (OpenIndex X).op spaces.{u} F := rfl
    rw [hObj, Equiv.symm_apply_apply] at hF'
    exact hF')
  inv := fullSubcategoryPre (openIndexOpIso X).inv (fun G hG ↦ by
    rw [mem_sheavesOfSpace_vertex] at hG
    rw [mem_fullSubcategory_obj_zero]
    have hObj : SSet.HomotopyCategory.objEquiv
        (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv (OpenIndex X).op spaces.{u}
          ((openIndexOpIso X).inv ≫ G))) =
        functionSpaceVertexEquiv (OpenIndex X).op spaces.{u} ((openIndexOpIso X).inv ≫ G) := rfl
    rw [hObj, Equiv.symm_apply_apply, isOpenSheaf_iff_isSheaf, ← Category.assoc, Iso.hom_inv_id,
      Category.id_comp]
    exact hG)
  hom_inv_id := by
    apply (cancel_mono (OpenSheaves X).ι).1
    dsimp only [OpenSheaves]
    rw [Category.assoc, fullSubcategoryPre_ι, fullSubcategoryPre_ι_assoc,
      ← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι).1
    dsimp only [OpenSheaves]
    rw [Category.assoc, fullSubcategoryPre_ι, fullSubcategoryPre_ι_assoc,
      ← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]

/-- Characterizing ambient precomposition equation for `(openSheavesIsoStandard X).hom`. -/
@[reassoc]
theorem openSheavesIsoStandard_hom_ι :
    (openSheavesIsoStandard X).hom ≫ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι =
      (OpenSheaves X).ι ≫ (pre (openIndexOpIso X).hom).app spaces.{u} :=
  fullSubcategoryPre_ι _ _

/-- Characterizing ambient precomposition equation for `(openSheavesIsoStandard X).inv`. -/
@[reassoc]
theorem openSheavesIsoStandard_inv_ι :
    (openSheavesIsoStandard X).inv ≫ (OpenSheaves X).ι =
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
        (pre (openIndexOpIso X).inv).app spaces.{u} :=
  fullSubcategoryPre_ι _ _

private theorem openIndexOpIso_hom_top :
    (openIndexOpIso X).hom.app (op ⦋0⦌) (posetOpVertex (⊤ : Opens (ULift.{u + 1} X))) =
      SSet.opObjEquiv.symm (nerveVertex (⟨⊤⟩ : ULift.{u + 1} (Opens X))) := by
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  change (liftedOpensNerveIso X).inv.app (op ⦋0⦌)
      (SSet.opObjEquiv ((nerveOpIso (Opens (ULift.{u + 1} X))).hom.app (op ⦋0⦌)
        (posetOpVertex (⊤ : Opens (ULift.{u + 1} X))))) =
    nerveVertex (⟨⊤⟩ : ULift.{u + 1} (Opens X))
  refine ComposableArrows.ext₀ ?_
  have h1 : (SSet.opObjEquiv ((nerveOpIso (Opens (ULift.{u + 1} X))).hom.app (op ⦋0⦌)
      (posetOpVertex (⊤ : Opens (ULift.{u + 1} X))))).obj 0 = ⊤ :=
    nerveOpIso_hom_app_obj (Opens (ULift.{u + 1} X)) (posetOpVertex ⊤) 0
  change (liftedOpensOrderIso X).symm
      ((SSet.opObjEquiv ((nerveOpIso (Opens (ULift.{u + 1} X))).hom.app (op ⦋0⦌)
        (posetOpVertex (⊤ : Opens (ULift.{u + 1} X))))).obj 0) =
    ⟨⊤⟩
  rw [h1]
  apply ULift.ext
  ext x
  rfl

/-- All-degree strict compatibility of `openSheavesIsoStandard` with global sections. -/
theorem openSheavesIsoStandard_hom_globalSections :
    (openSheavesIsoStandard X).hom ≫ sheafGlobalSections (ULift.{u + 1} X) spaces.{u} =
      globalSectionsToSpaces X := by
  have hL : (openSheavesIsoStandard X).hom ≫ sheafGlobalSections (ULift.{u + 1} X) spaces.{u} =
      (OpenSheaves X).ι ≫
        evalAtVertex (SSet.opObjEquiv.symm (nerveVertex (⟨⊤⟩ : ULift.{u + 1} (Opens X))))
          spaces.{u} := by
    rw [sheafGlobalSections, sheafEvaluation, openSheavesIsoStandard_hom_ι_assoc,
      evalAtVertex_pre, openIndexOpIso_hom_top]
  have hR : globalSectionsToSpaces X =
      (OpenSheaves X).ι ≫
        evalAtVertex (SSet.opObjEquiv.symm (nerveVertex (⟨⊤⟩ : ULift.{u + 1} (Opens X))))
          spaces.{u} := by
    rw [globalSectionsToSpaces, evaluatePoint, pointSheafArrow,
      ← Category.assoc, globalSections_ι_assoc, arrowEndpoint_eq_evalAtVertex]
    change (OpenSheaves X).ι ≫
        (pre (SSet.opFunctor.map (nerveMap (pointPreimage X)))).app spaces.{u} ≫
        (pre pointOpenIntervalIso.{u}.hom).app spaces.{u} ≫
        evalAtVertex (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) spaces.{u} = _
    rw [evalAtVertex_pre, evalAtVertex_pre]
    have hV : (SSet.opFunctor.map (nerveMap (pointPreimage X))).app (op ⦋0⦌)
        (pointOpenIntervalIso.{u}.hom.app (op ⦋0⦌)
          (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) =
        SSet.opObjEquiv.symm (nerveVertex (⟨⊤⟩ : ULift.{u + 1} (Opens X))) := by
      have h0 : stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) =
          SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := rfl
      rw [h0, pointOpenIntervalIso_start]
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      change (nerveMap (pointPreimage X)).app (op ⦋0⦌)
          (nerveVertex (⟨⊤⟩ : ULift.{u + 1} (Opens Point.{u}))) =
        nerveVertex (⟨⊤⟩ : ULift.{u + 1} (Opens X))
      refine ComposableArrows.ext₀ ?_
      apply ULift.ext
      ext x
      rfl
    rw [hV]
  exact hL.trans hR.symm

/-- **HTT Lemma 7.3.6.11 bridged to the standard sheaf topos.** Every irreducible topological space
`X : Type u` has trivial sheaf shape `HasTrivialSheafShape (ULift.{u + 1} X)`. -/
theorem hasTrivialSheafShape_ulift_of_irreducible [IrreducibleSpace X] :
    HasTrivialSheafShape (ULift.{u + 1} X) := by
  let e := openSheavesIsoStandard X
  let c : spaces.{u} ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
    spacePullback X ≫ e.hom
  have heAdj : IsQuasicategoryLeftAdjoint e.hom e.inv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (e.hom_inv_id ▸ AreHomotopic.refl _) (e.inv_hom_id ▸ AreHomotopic.refl _)
  have hcAdj' : IsQuasicategoryLeftAdjoint c (e.inv ≫ globalSectionsToSpaces X) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ (spacePullback_isLeftAdjoint X) heAdj
  have hInv : e.inv ≫ globalSectionsToSpaces X =
      sheafGlobalSections (ULift.{u + 1} X) spaces.{u} := by
    rw [← openSheavesIsoStandard_hom_globalSections X, ← Category.assoc, e.inv_hom_id,
      Category.id_comp]
  have hcAdj : IsQuasicategoryLeftAdjoint c (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}) :=
    hInv ▸ hcAdj'
  have hcShape : c ≫ sheafGlobalSections (ULift.{u + 1} X) spaces.{u} = 𝟙 spaces.{u} := by
    dsimp only [c]
    rw [Category.assoc, openSheavesIsoStandard_hom_globalSections X]
    exact shapeFunctor_eq_id X
  have hcFF : SimplicialMap.IsFullyFaithful c :=
    (IsQuasicategoryLeftAdjoint.isFullyFaithful_iff_areHomotopic_id hcAdj).2
      (hcShape ▸ AreHomotopic.refl _)
  exact (hasTrivialSheafShape_iff_isFullyFaithful (ULift.{u + 1} X)).2
    (isFullyFaithful_of_common_rightAdjoint hcAdj
      (constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} X)) hcFF)

end IrreducibleBridge

/-! ### Section 2: Proper geometric morphisms from coherent spaces to locally compact Hausdorff spaces -/

section CoherentProperness

private theorem isClosedEmbedding_graph {T B : Type u} [TopologicalSpace T] [TopologicalSpace B]
    [T2Space B] (p : C(T, B)) :
    IsClosedEmbedding ((ContinuousMap.id T).prodMk p) := by
  let g : T → T × B := (ContinuousMap.id T).prodMk p
  refine Topology.IsClosedEmbedding.mk ?_ ?_
  · exact ⟨Topology.IsInducing.of_comp (continuous_id.prodMk p.continuous) continuous_fst
      Topology.IsInducing.id, fun _ _ h ↦ congrArg Prod.fst h⟩
  · have hRange : Set.range g =
        (fun z : T × B ↦ (p z.1, z.2)) ⁻¹' Set.diagonal B := by
      ext ⟨t, b⟩
      constructor
      · rintro ⟨t', ht'⟩
        have h1 : t' = t := congrArg Prod.fst ht'
        have h2 : p t' = b := congrArg Prod.snd ht'
        subst h1
        exact h2
      · intro h
        exact ⟨t, Prod.ext rfl h⟩
    rw [hRange]
    exact isClosed_diagonal.preimage ((p.continuous.comp continuous_fst).prodMk continuous_snd)

private theorem squareLeftEdge_braiding_rTop (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    ProperGeometricMorphisms.squareLeftEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) =
      ProperGeometricMorphisms.squareTopEdge σ := by
  dsimp only [ProperGeometricMorphisms.squareLeftEdge, ProperGeometricMorphisms.squareTopEdge]
  rw [← Category.assoc]
  refine congrArg (· ≫ σ) ?_
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftCylinderEndpoint, SSet.ι₀]

private theorem squareRightEdge_braiding_rTop (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    ProperGeometricMorphisms.squareRightEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) =
      ProperGeometricMorphisms.squareBottomEdge σ := by
  dsimp only [ProperGeometricMorphisms.squareRightEdge, ProperGeometricMorphisms.squareBottomEdge]
  rw [← Category.assoc]
  refine congrArg (· ≫ σ) ?_
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftCylinderEndpoint, SSet.ι₁]

private theorem isProperGeometricMorphism_of_homeomorph_comp_small
    {X X' Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    [Small.{u} X] [Small.{u} X'] [Small.{u} Y]
    (e : X ≃ₜ X') (p : C(X, Y)) (q : C(X', Y)) (hcomp : q.comp (e : C(X, X')) = p)
    (hq : IsProperGeometricMorphism (sheafGeometricMorphism q)) :
    IsProperGeometricMorphism (sheafGeometricMorphism p) := by
  have he1 : sheafDirectImage (e : C(X, X')) spaces.{u} ≫
      sheafDirectImage (e.symm : C(X', X)) spaces.{u} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hc : (e.symm : C(X', X)).comp (e : C(X, X')) = ContinuousMap.id X := by
      ext x; exact e.symm_apply_apply x
    rw [hc, sheafDirectImage_id]
  have he2 : sheafDirectImage (e.symm : C(X', X)) spaces.{u} ≫
      sheafDirectImage (e : C(X, X')) spaces.{u} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hc : (e : C(X, X')).comp (e.symm : C(X', X)) = ContinuousMap.id X' := by
      ext x; exact e.apply_symm_apply x
    rw [hc, sheafDirectImage_id]
  have : IsIso (sheafGeometricMorphism (e : C(X, X'))).pushforward :=
    ⟨sheafDirectImage (e.symm : C(X', X)) spaces.{u}, he1, he2⟩
  have heProper : IsProperGeometricMorphism (sheafGeometricMorphism (e : C(X, X'))) :=
    isProperGeometricMorphism_of_equivalence _
      (SSet.categoricalEquivalences.of_isIso _)
  have hcompProper :
      IsProperGeometricMorphism
        ((sheafGeometricMorphism (e : C(X, X'))).comp (sheafGeometricMorphism q)) :=
    isProperGeometricMorphism_comp heProper hq
  have hPush : ((sheafGeometricMorphism (e : C(X, X'))).comp
      (sheafGeometricMorphism q)).pushforward = (sheafGeometricMorphism p).pushforward := by
    change sheafDirectImage (e : C(X, X')) spaces.{u} ≫ sheafDirectImage q spaces.{u} =
      sheafDirectImage p spaces.{u}
    rw [← sheafDirectImage_comp, hcomp]
  exact (isProperGeometricMorphism_iff_of_areHomotopic (hPush ▸ AreHomotopic.refl _)).1 hcompProper

/-- For a `u`-small locally compact space `B` and a `u`-small coherent space `T` (compact,
quasi-separated, prespectral — no Hausdorffness required on `T`), the first projection
`B × T → B` induces a proper geometric morphism `Shv(B × T) ⟶ Shv(B)`. -/
theorem isProperGeometricMorphism_fst_coherent_small
    (B T : Type (u + 1)) [TopologicalSpace B] [TopologicalSpace T]
    [Small.{u} B] [Small.{u} T] [LocallyCompactSpace B]
    [CompactSpace T] [QuasiSeparatedSpace T] [PrespectralSpace T] :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (ContinuousMap.fst : C(B × T, B))) := by
  have hLC : IsLocallyCompactHTT B :=
    (isLocallyCompactHTT_iff_locallyCompactSpace B).2 inferInstance
  obtain ⟨σ, hTop, -, -, hBot, hPB⟩ :=
    exists_isPullbackSquare_locallyCompactProduct_spaces (X := B) (Y := T) hLC
  have hPB' : IsPullbackSquare ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) :=
    (isPullbackSquare_swap σ).2 hPB
  have hLeft' : ProperGeometricMorphisms.squareLeftEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) =
      geometricMorphismEdge (sheafGeometricMorphism (ContinuousMap.fst : C(B × T, B))) :=
    (squareLeftEdge_braiding_rTop σ).trans hTop
  have hRight' : ProperGeometricMorphisms.squareRightEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) =
      geometricMorphismEdge (CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism T) :=
    (squareRightEdge_braiding_rTop σ).trans hBot
  exact isProperGeometricMorphism_of_isPullbackSquare _ hPB' hLeft' hRight'
    (isProperGeometricMorphism_of_sheavesOfSpace_to_spaces T _)

/-- For a `u`-small coherent space `T` and a `u`-small locally compact space `B`, the second
projection `T × B → B` induces a proper geometric morphism `Shv(T × B) ⟶ Shv(B)`. -/
theorem isProperGeometricMorphism_snd_coherent_small
    (T B : Type (u + 1)) [TopologicalSpace T] [TopologicalSpace B]
    [Small.{u} T] [Small.{u} B] [LocallyCompactSpace B]
    [CompactSpace T] [QuasiSeparatedSpace T] [PrespectralSpace T] :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (ContinuousMap.snd : C(T × B, B))) :=
  isProperGeometricMorphism_of_homeomorph_comp_small (Homeomorph.prodComm T B)
    (ContinuousMap.snd : C(T × B, B)) (ContinuousMap.fst : C(B × T, B))
    (by ext ⟨t, b⟩; rfl) (isProperGeometricMorphism_fst_coherent_small B T)

private def uliftProdHomeo (T B : Type u) [TopologicalSpace T] [TopologicalSpace B] :
    ULift.{u + 1} (T × B) ≃ₜ ULift.{u + 1} T × ULift.{u + 1} B where
  toFun p := (ULift.up p.down.1, ULift.up p.down.2)
  invFun q := ULift.up (q.1.down, q.2.down)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_uliftUp.comp (continuous_fst.comp continuous_uliftDown)).prodMk
      (continuous_uliftUp.comp (continuous_snd.comp continuous_uliftDown))
  continuous_invFun :=
    continuous_uliftUp.comp
      ((continuous_uliftDown.comp continuous_fst).prodMk
        (continuous_uliftDown.comp continuous_snd))

private theorem quasiSeparatedSpace_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [QuasiSeparatedSpace A] (e : A ≃ₜ B) :
    QuasiSeparatedSpace B := by
  refine ⟨fun U V hUo hUc hVo hVc ↦ ?_⟩
  have hInt : IsCompact (e ⁻¹' U ∩ e ⁻¹' V) :=
    QuasiSeparatedSpace.inter_isCompact _ _
      (hUo.preimage e.continuous) (e.isClosedEmbedding.isCompact_preimage hUc)
      (hVo.preimage e.continuous) (e.isClosedEmbedding.isCompact_preimage hVc)
  have hImg : e '' (e ⁻¹' U ∩ e ⁻¹' V) = U ∩ V := by
    rw [← Set.preimage_inter, Set.image_preimage_eq _ e.surjective]
  rw [← hImg]
  exact hInt.image e.continuous

private theorem prespectralSpace_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [PrespectralSpace A] (e : A ≃ₜ B) :
    PrespectralSpace B := by
  let S : Set (Set A) := Set.ofPred fun U : Set A ↦ IsOpen U ∧ IsCompact U
  refine PrespectralSpace.of_isTopologicalBasis (B := (fun s : Set A ↦ e '' s) '' S) ?_ ?_
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, ⟨hUo, _⟩, rfl⟩
      exact e.isOpenMap U hUo
    · intro b V hbV hVo
      obtain ⟨U, ⟨hUo, hUc⟩, hUmem, hUsub⟩ :=
        PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open
          (show e.symm b ∈ e ⁻¹' V by simpa using hbV) (hVo.preimage e.continuous)
      refine ⟨e '' U, ⟨U, ⟨hUo, hUc⟩, rfl⟩, ⟨e.symm b, hUmem, e.apply_symm_apply b⟩, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      exact hUsub ha
  · rintro _ ⟨U, ⟨_, hUc⟩, rfl⟩
    exact hUc.image e.continuous

/-- For any coherent space `T : Type u` and locally compact space `B : Type u`, the second
projection `T × B → B` induces a proper geometric morphism `Shv(ULift (T × B)) ⟶ Shv(ULift B)`. -/
theorem isProperGeometricMorphism_snd_coherent
    (T B : Type u) [TopologicalSpace T] [TopologicalSpace B]
    [CompactSpace T] [QuasiSeparatedSpace T] [PrespectralSpace T]
    [LocallyCompactSpace B] :
    IsProperGeometricMorphism
      (sheafGeometricMorphism
        (uliftContinuousMap.{u, u + 1} (ContinuousMap.snd : C(T × B, B)))) := by
  have : CompactSpace (ULift.{u + 1} T) := Homeomorph.ulift.symm.compactSpace
  have : QuasiSeparatedSpace (ULift.{u + 1} T) :=
    quasiSeparatedSpace_of_homeomorph Homeomorph.ulift.symm
  have : PrespectralSpace (ULift.{u + 1} T) :=
    prespectralSpace_of_homeomorph Homeomorph.ulift.symm
  have : LocallyCompactSpace (ULift.{u + 1} B) :=
    Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace
  exact isProperGeometricMorphism_of_homeomorph_comp_small (uliftProdHomeo T B)
    (uliftContinuousMap.{u, u + 1} (ContinuousMap.snd : C(T × B, B)))
    (ContinuousMap.snd : C(ULift.{u + 1} T × ULift.{u + 1} B, ULift.{u + 1} B))
    (by ext ⟨⟨t, b⟩⟩; rfl)
    (isProperGeometricMorphism_snd_coherent_small (ULift.{u + 1} T) (ULift.{u + 1} B))

/-- **Coherent-source properness.** Every continuous map `p : C(T, B)` from a coherent space
`T : Type u` (`CompactSpace`, `QuasiSeparatedSpace`, `PrespectralSpace` — no Hausdorffness
required on `T`) to a locally compact Hausdorff space `B : Type u` induces a proper geometric
morphism `p_* : Shv(ULift T) ⟶ Shv(ULift B)` (HTT Definition 7.3.1.4).

Proof: factor `p = snd ∘ γ` where `γ : T → T × B` is the closed graph embedding (proper by
HTT 7.3.2.9/7.3.2.12 via `isProperGeometricMorphism_of_isClosedEmbedding`) and `snd : T × B → B`
is proper as the pullback of `Γ_T : Shv(T) ⟶ 𝒮` (HTT Corollary 7.3.5.3) along `Shv(B) ⟶ 𝒮`
(HTT Proposition 7.3.1.11), then compose via HTT Proposition 7.3.1.6(4). -/
theorem isProperGeometricMorphism_of_coherent_to_locallyCompact_t2
    {T B : Type u} [TopologicalSpace T] [TopologicalSpace B]
    [CompactSpace T] [QuasiSeparatedSpace T] [PrespectralSpace T]
    [LocallyCompactSpace B] [T2Space B] (p : C(T, B)) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) := by
  let γ : C(T, T × B) := (ContinuousMap.id T).prodMk p
  have hγ : IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} γ)) :=
    isProperGeometricMorphism_of_isClosedEmbedding (isClosedEmbedding_graph p)
  have hsnd : IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (ContinuousMap.snd : C(T × B, B)))) :=
    isProperGeometricMorphism_snd_coherent T B
  have hcomp : IsProperGeometricMorphism
      ((sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} γ)).comp
        (sheafGeometricMorphism
          (uliftContinuousMap.{u, u + 1} (ContinuousMap.snd : C(T × B, B))))) :=
    isProperGeometricMorphism_comp hγ hsnd
  have hPush :
      ((sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} γ)).comp
        (sheafGeometricMorphism
          (uliftContinuousMap.{u, u + 1} (ContinuousMap.snd : C(T × B, B))))).pushforward =
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)).pushforward := by
    change sheafDirectImage (uliftContinuousMap.{u, u + 1} γ) spaces.{u} ≫
        sheafDirectImage
          (uliftContinuousMap.{u, u + 1} (ContinuousMap.snd : C(T × B, B))) spaces.{u} =
      sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}
    rw [← sheafDirectImage_comp]
    congr 1
  exact (isProperGeometricMorphism_iff_of_areHomotopic (hPush ▸ AreHomotopic.refl _)).1 hcomp

end CoherentProperness

/-! ### Section 3: Open-chart separated-quotient embeddings and finite compact-chart dimension -/

section OpenChartQuotients

variable {T : Type u} [TopologicalSpace T]

/-- An open subspace `U` of a space satisfying `GenericExists` inherits `GenericExists`. -/
theorem genericExists_of_isOpen (H : GenericExists T) {U : Set T} (hU : IsOpen U) :
    GenericExists U := by
  intro s hs hsc
  obtain ⟨g, hg⟩ := H (closure ((Subtype.val : U → T) '' s))
    (hs.image Subtype.val continuous_subtype_val.continuousOn).closure isClosed_closure
  obtain ⟨x, hx⟩ := hs.nonempty
  have hxg : g ⤳ x.1 := by
    rw [specializes_iff_mem_closure, hg]
    exact subset_closure ⟨x, hx, rfl⟩
  have hgU : g ∈ U := hxg.mem_open hU x.2
  refine ⟨⟨g, hgU⟩, ?_⟩
  apply Set.Subset.antisymm
  · refine hsc.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ?_)
    rw [← hsc.closure_eq, IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    show g ∈ closure ((Subtype.val : U → T) '' s)
    rw [← hg]
    exact subset_closure (Set.mem_singleton g)
  · intro y hy
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    show y.1 ∈ closure ((Subtype.val : U → T) '' {⟨g, hgU⟩})
    rw [Set.image_singleton, hg]
    exact subset_closure ⟨y, hy, rfl⟩

/-- An open subspace `U` of a space satisfying `GenerizationsChain` inherits
`GenerizationsChain`. -/
theorem generizationsChain_of_isOpen (L : GenerizationsChain T) {U : Set T} (_hU : IsOpen U) :
    GenerizationsChain U := by
  intro x a b ha hb
  have ha' : a.1 ⤳ x.1 := (subtype_specializes_iff a x).mp ha
  have hb' : b.1 ⤳ x.1 := (subtype_specializes_iff b x).mp hb
  rcases L ha' hb' with h | h
  · exact Or.inl ((subtype_specializes_iff a b).mpr h)
  · exact Or.inr ((subtype_specializes_iff b a).mpr h)

/-- In a `T0Space` with `GenericExists` and `GenerizationsChain`, the maximal generization of a
point in an open subset `U` computed inside `U` agrees with its ambient maximal generization in
`T`. -/
theorem val_center_open_eq [T0Space T] (H : GenericExists T) (L : GenerizationsChain T)
    {U : Set T} (hU : IsOpen U) (x : U) :
    (center (genericExists_of_isOpen H hU) (generizationsChain_of_isOpen L hU) x).1 =
      center H L x.1 := by
  let gU := center (genericExists_of_isOpen H hU) (generizationsChain_of_isOpen L hU) x
  have hgUx : gU.1 ⤳ x.1 :=
    (subtype_specializes_iff gU x).mp (center_self _ _ x)
  refine center_unique H L x.1 gU.1 hgUx (fun a ha ↦ ?_)
  have haU : a ∈ U := ha.mem_open hU x.2
  have haSub : (⟨a, haU⟩ : U) ⤳ x := (subtype_specializes_iff ⟨a, haU⟩ x).mpr ha
  exact (subtype_specializes_iff gU ⟨a, haU⟩).mp (center_spec _ _ x haSub)

/-- The canonical continuous map from the intrinsic separated quotient `[U]` of an open subspace
`U ⊆ T` into the ambient separated quotient `[T]`, induced by `proj H L ∘ Subtype.val`. -/
@[expose] def openChartQuotientMap [T0Space T] (H : GenericExists T) (L : GenerizationsChain T)
    {U : Set T} (hU : IsOpen U) :
    C(Space (genericExists_of_isOpen H hU) (generizationsChain_of_isOpen L hU), Space H L) where
  toFun := Quotient.lift (fun x : U ↦ proj H L x.1) (by
    intro x y hxy
    apply (proj_eq H L).mpr
    rw [← val_center_open_eq H L hU x, ← val_center_open_eq H L hU y]
    exact congrArg Subtype.val hxy)
  continuous_toFun := continuous_quot_lift _ ((proj_cont H L).comp continuous_subtype_val)

@[simp] theorem openChartQuotientMap_proj [T0Space T] (H : GenericExists T)
    (L : GenerizationsChain T) {U : Set T} (hU : IsOpen U) (x : U) :
    openChartQuotientMap H L hU (proj (genericExists_of_isOpen H hU)
      (generizationsChain_of_isOpen L hU) x) = proj H L x.1 := rfl

/-- For every open subspace `U ⊆ T`, `openChartQuotientMap H L hU : [U] → [T]` is injective. -/
theorem openChartQuotientMap_injective [T0Space T] (H : GenericExists T)
    (L : GenerizationsChain T) {U : Set T} (hU : IsOpen U) :
    Function.Injective (openChartQuotientMap H L hU) := by
  intro q₁ q₂ hq
  obtain ⟨x, rfl⟩ := proj_surj _ _ q₁
  obtain ⟨y, rfl⟩ := proj_surj _ _ q₂
  have hc : center H L x.1 = center H L y.1 := (proj_eq H L).mp hq
  apply (proj_eq _ _).mpr
  apply Subtype.ext
  rw [val_center_open_eq H L hU x, val_center_open_eq H L hU y]
  exact hc

/-- The image of `openChartQuotientMap H L hU : [U] → [T]` is precisely `proj H L '' U`. -/
theorem range_openChartQuotientMap [T0Space T] (H : GenericExists T)
    (L : GenerizationsChain T) {U : Set T} (hU : IsOpen U) :
    Set.range (openChartQuotientMap H L hU) = proj H L '' U := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := proj_surj _ _ q
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨proj _ _ ⟨x, hx⟩, rfl⟩

/-- When the intrinsic separated quotient `[U]` is compact and `[T]` is Hausdorff,
`openChartQuotientMap H L hU : [U] → [T]` is a closed embedding onto `proj H L '' U`. -/
theorem isClosedEmbedding_openChartQuotientMap [T0Space T] (H : GenericExists T)
    (L : GenerizationsChain T) {U : Set T} (hU : IsOpen U)
    [CompactSpace (Space (genericExists_of_isOpen H hU) (generizationsChain_of_isOpen L hU))]
    [T2Space (Space H L)] :
    IsClosedEmbedding (openChartQuotientMap H L hU) :=
  (openChartQuotientMap H L hU).continuous.isClosedEmbedding
    (openChartQuotientMap_injective H L hU)

/-- **Finite compact-chart covering-dimension bound.** If a compact Hausdorff space `B` is covered
by the ranges of finitely many continuous injections `e i : Q i → B` from compact spaces `Q i` of
covering dimension `≤ d i`, then `HasCoveringDimLE B (Finset.univ.sup d)`. -/
theorem hasCoveringDimLE_of_finite_compact_charts
    {I : Type v} {B : Type u} {Q : I → Type u} [Fintype I]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [∀ i, TopologicalSpace (Q i)] [∀ i, CompactSpace (Q i)]
    (e : ∀ i, Q i → B) (he : ∀ i, Continuous (e i))
    (hinj : ∀ i, Function.Injective (e i))
    (hcover : ∀ y : B, ∃ i, ∃ x : Q i, e i x = y)
    (d : I → ℕ) (hd : ∀ i, HasCoveringDimLE (Q i) (d i)) :
    HasCoveringDimLE B (Finset.univ.sup d) := by
  classical
  have hclosed (i : I) : IsClosed (Set.range (e i)) :=
    ((he i).isClosedEmbedding (hinj i)).isClosed_range
  have hCov : (⋃ i ∈ (Finset.univ : Finset I), Set.range (e i)) = Set.univ := by
    ext y
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨i, x, hx⟩ := hcover y
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨Finset.mem_univ i, ⟨x, hx⟩⟩⟩
  refine HasCoveringDimLE.iUnion_finset_isClosed
    Finset.univ (fun i ↦ Set.range (e i))
    (fun i _ ↦ hclosed i) hCov (fun i hi ↦ ?_)
  exact ((hd i).of_homeomorph
    ((he i).isClosedEmbedding (hinj i)).isEmbedding.toHomeomorph).mono
    (Finset.le_sup (f := d) hi)

end OpenChartQuotients

/-! ### Section 4: Bounded qcqs spectral valuative cell-like quotient theorem (toward HTT 7.3.6.13) -/

section SpectralValuativeCellLikeTheorem

variable {T : Type u} [TopologicalSpace T] [SpectralSpace T] (L : GenerizationsChain T)

/-- Unconditional properness of the separated-quotient geometric morphism
`p_* : Shv(ULift T) ⟶ Shv(ULift [T])` for every spectral valuative space `T`. -/
theorem isProperGeometricMorphism_spectralValuativeQuotient :
    IsProperGeometricMorphism
      (sheafGeometricMorphism
        (uliftContinuousMap.{u, u + 1} (projMap (genericExists_of_quasiSober (X := T)) L))) := by
  have hCT := spectral_quotient_compact_t2 (X := T) L
  have : CompactSpace (Space (genericExists_of_quasiSober (X := T)) L) := hCT.1
  have : T2Space (Space (genericExists_of_quasiSober (X := T)) L) := hCT.2
  exact isProperGeometricMorphism_of_coherent_to_locallyCompact_t2
    (projMap (genericExists_of_quasiSober (X := T)) L)

/-- Unconditional fiberwise trivial sheaf shape of the separated quotient map `projMap` of every
spectral valuative space `T`. -/
theorem hasFiberwiseTrivialShape_spectralValuativeQuotient :
    HasFiberwiseTrivialShape (projMap (genericExists_of_quasiSober (X := T)) L) := by
  intro q
  have : IrreducibleSpace (projMap (genericExists_of_quasiSober (X := T)) L ⁻¹' {q}) :=
    irreducible_fiber (genericExists_of_quasiSober (X := T)) L q
  exact hasTrivialSheafShape_ulift_of_irreducible
    (projMap (genericExists_of_quasiSober (X := T)) L ⁻¹' {q})

/-- **Spectral valuative cell-like quotient theorem (finite-dimensional target).**
Let `T : Type u` be a spectral space whose generizations form a chain, and suppose its compact
Hausdorff separated quotient `B = Space _ L` has covering dimension `≤ n`. Then the geometric
morphism `p_* : Shv(ULift T) ⟶ Shv(ULift B)` is cell-like (`IsToposCellLike
IsProperGeometricMorphism`), i.e., proper in the sense of HTT Definition 7.3.1.4 with fully
faithful left adjoint `p^*`. -/
theorem isToposCellLike_spectralValuativeQuotient_of_hasCoveringDimLE {n : ℕ}
    (hDim : HasCoveringDimLE (Space (genericExists_of_quasiSober (X := T)) L) n) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism
        (uliftContinuousMap.{u, u + 1} (projMap (genericExists_of_quasiSober (X := T)) L))) := by
  have hCT := spectral_quotient_compact_t2 (X := T) L
  have : CompactSpace (Space (genericExists_of_quasiSober (X := T)) L) := hCT.1
  have : T2Space (Space (genericExists_of_quasiSober (X := T)) L) := hCT.2
  exact (isToposCellLike_iff_hasFiberwiseTrivialShape hDim
    (isProperGeometricMorphism_spectralValuativeQuotient L)).2
    (hasFiberwiseTrivialShape_spectralValuativeQuotient L)

/-- **Bounded qcqs spectral valuative cell-like quotient theorem with finite open charts (toward
HTT Remark 7.3.6.13, Hub `#4087`).**
Let `T : Type u` be a spectral space whose generizations form a chain, covered by finitely many
open charts `U i` (`i : ι`, `[Fintype ι]`, not assumed saturated under `proj`!) whose intrinsic
separated quotients `Q i = Space (genericExists_of_isOpen _ (U i).2) (generizationsChain_of_isOpen L (U i).2)`
are compact of covering dimension `≤ d i`. Then:
1. The ambient separated quotient `B = Space _ L` has covering dimension `≤ Finset.univ.sup d`;
2. The geometric morphism `p_* : Shv(ULift T) ⟶ Shv(ULift B)` is cell-like
   (`IsToposCellLike IsProperGeometricMorphism`, i.e., proper with fully faithful `p^*`). -/
theorem isToposCellLike_spectralValuativeQuotient_of_finite_open_charts
    {ι : Type v} [Fintype ι] (U : ι → Opens T) (hCov : (⋃ i, (U i : Set T)) = Set.univ)
    (hComp : ∀ i, CompactSpace
      (Space (genericExists_of_isOpen (genericExists_of_quasiSober (X := T)) (U i).2)
        (generizationsChain_of_isOpen L (U i).2)))
    (d : ι → ℕ)
    (hd : ∀ i, HasCoveringDimLE
      (Space (genericExists_of_isOpen (genericExists_of_quasiSober (X := T)) (U i).2)
        (generizationsChain_of_isOpen L (U i).2)) (d i)) :
    HasCoveringDimLE (Space (genericExists_of_quasiSober (X := T)) L) (Finset.univ.sup d) ∧
      IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism
          (uliftContinuousMap.{u, u + 1} (projMap (genericExists_of_quasiSober (X := T)) L))) := by
  have hCT := spectral_quotient_compact_t2 (X := T) L
  have : CompactSpace (Space (genericExists_of_quasiSober (X := T)) L) := hCT.1
  have : T2Space (Space (genericExists_of_quasiSober (X := T)) L) := hCT.2
  let H := genericExists_of_quasiSober (X := T)
  have hDim : HasCoveringDimLE (Space H L) (Finset.univ.sup d) :=
    hasCoveringDimLE_of_finite_compact_charts
      (Q := fun i ↦ Space (genericExists_of_isOpen H (U i).2)
        (generizationsChain_of_isOpen L (U i).2))
      (fun i ↦ openChartQuotientMap H L (U i).2)
      (fun i ↦ (openChartQuotientMap H L (U i).2).continuous)
      (fun i ↦ openChartQuotientMap_injective H L (U i).2)
      (fun y ↦ by
        obtain ⟨x, rfl⟩ := proj_surj H L y
        have hx : x ∈ ⋃ i, (U i : Set T) := by rw [hCov]; trivial
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
        exact ⟨i, proj _ _ ⟨x, hxi⟩, rfl⟩)
      d hd
  exact ⟨hDim, isToposCellLike_spectralValuativeQuotient_of_hasCoveringDimLE L hDim⟩

/-- **Separating surjective Hausdorff target corollary.**
If `q : C(T, Y)` is any surjective continuous map from a spectral valuative space `T : Type u` to
a Hausdorff space `Y : Type u` separating maximal-generization classes (e.g., an identification
with a Berkovich space) and `Y` has covering dimension `≤ n`, then `q_* : Shv(ULift T) ⟶
Shv(ULift Y)` is cell-like (`IsToposCellLike IsProperGeometricMorphism`). -/
theorem isToposCellLike_of_separating_surjective_t2
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] (q : C(T, Y))
    (hsurj : Function.Surjective q)
    (hsep : ∀ a b : T, q a = q b →
      proj (genericExists_of_quasiSober (X := T)) L a =
        proj (genericExists_of_quasiSober (X := T)) L b)
    {n : ℕ} (hDim : HasCoveringDimLE Y n) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q)) := by
  let H := genericExists_of_quasiSober (X := T)
  let e : Space H L ≃ₜ Y := homeomorphOfSeparatingSurjective H L q hsurj hsep
  have : CompactSpace Y := e.compactSpace
  have hProper : IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q)) :=
    isProperGeometricMorphism_of_coherent_to_locallyCompact_t2 q
  refine (isToposCellLike_iff_hasFiberwiseTrivialShape hDim hProper).2 fun y ↦ ?_
  have hEqFib : q ⁻¹' {y} = projMap H L ⁻¹' {e.symm y} := by
    ext x
    change q x = y ↔ proj H L x = e.symm y
    rw [← homeomorphOfSeparatingSurjective_proj H L q hsurj hsep x]
    exact (Equiv.eq_symm_apply e.toEquiv).symm
  let hHomeo : (q ⁻¹' {y} : Type u) ≃ₜ (projMap H L ⁻¹' {e.symm y} : Type u) :=
    Homeomorph.setCongr hEqFib
  have : IrreducibleSpace (projMap H L ⁻¹' {e.symm y}) := irreducible_fiber H L (e.symm y)
  have : IrreducibleSpace (q ⁻¹' {y}) := hHomeo.irreducibleSpace_iff.mpr inferInstance
  exact hasTrivialSheafShape_ulift_of_irreducible (q ⁻¹' {y})

end SpectralValuativeCellLikeTheorem

end

end HigherToposTheory.SpectralValuativeCellLike
