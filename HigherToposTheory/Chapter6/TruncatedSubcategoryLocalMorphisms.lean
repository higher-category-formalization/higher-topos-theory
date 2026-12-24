module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
public import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
public import HigherToposTheory.Chapter6.UniversalColimitsClassification
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.ConnectiveTruncatedOrthogonality
import HigherToposTheory.Chapter6.EffectiveEpimorphismDescent
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SpacesArrowPushouts
import HigherToposTheory.Chapter6.SpacesUniversalColimits
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter7.InfinityToposConnectiveTruncatedFactorization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InitialSourceMonomorphisms
import HigherToposTheory.Chapter7.LocalizedColimitCones
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import all HigherToposTheory.Chapter5.AdjointFunctorPairings
import all HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.SliceCounitSquares
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPresentation
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# Locality of `(n - 2)`-truncated morphisms in `τ≤n 𝒴`

Formalization of
[HTT Proposition 6.4.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=670)
(April 9, 2017, printed p. 652):

> Let `𝒴` be an `∞`-topos and let `𝒳 = τ≤n 𝒴`, `0 ≤ n ≤ ∞`. Then the class of
> `(n - 2)`-truncated morphisms in `𝒳` is local.

We establish this unconditionally for every `∞`-topos `𝒴` (`IsInfinityTopos.{u, u + 1} 𝒴`) and
every degree `-1 ≤ m` and `-2 ≤ k ≤ m - 1` (covering both `𝒳 = τ≤n 𝒴` at `k = n - 2` and the
sharper `n`-topos case `𝒳 = τ≤(n - 1) 𝒴` at `k = n - 2`, as well as `n = ∞`), formulated via
the pushout/coproduct/pullback locality criterion of HTT Lemma 6.1.3.7(3) (`IsLocalMorphismClass`),
together with the exact arrow/slice pullback identifications (`truncatedArrowPullbackIso`,
`truncatedSliceIso`) and the truncation-base-change equivalence
([HTT Lemma 7.2.1.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740),
`categoricalEquivalences_slicePullback_truncated`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint arrowEndpoint_postcomp exists_edge_of_homotopyCategory_hom
    toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory.TruncatedSubcategoryLocalMorphisms

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Helper utilities -/

private theorem isTruncatedMorphism_of_edge_eq {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {a b a' b' : C _⦋0⦌} {f : Edge a b} {f' : Edge a' b'} (h : f.edge = f'.edge) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k f' := by
  obtain rfl : a = a' := f.src_eq.symm.trans ((congrArg (C.δ 1) h).trans f'.src_eq)
  obtain rfl : b = b' := f.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans f'.tgt_eq)
  rw [Edge.ext h]

private theorem arrowVertexEquiv_map {A B : SSet.{u}} (g : A ⟶ B)
    (v : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋0⦌) :
    arrowVertexEquiv B (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) v) =
      arrowVertexEquiv A v ≫ g := by
  change uncurry' ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) v)) =
    uncurry' ((SSet.unitHomEquiv _).symm v) ≫ g
  have h1 : (SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌) v) =
      (SSet.unitHomEquiv _).symm v ≫ (ihom (Δ[1] : SSet.{u})).map g := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change _ = (((ihom (Δ[1] : SSet.{u})).map g).app (op ⦋0⦌))
      (((SSet.unitHomEquiv _).symm v).app (op ⦋0⦌) PUnit.unit)
    have hv : ((SSet.unitHomEquiv _).symm v).app (op ⦋0⦌) PUnit.unit = v :=
      (SSet.unitHomEquiv _).apply_symm_apply v
    rw [hv]
  rw [h1]
  simp only [uncurry', uncurry_natural_right, Category.assoc]

private theorem arrowVertexEquiv_mem_truncatedEdges_iff {A : SSet.{u}} [A.Quasicategory] {k : ℤ}
    (v : ((ihom (Δ[1] : SSet.{u})).obj A) _⦋0⦌) :
    arrowVertexEquiv A v ∈ truncatedEdges A k ↔ IsTruncatedMorphism k (arrowVertexEdge v) :=
  isTruncatedMorphism_of_edge_eq (arrowVertexEdge_edge_eq v).symm

private theorem const_app_zero {A B : SSet.{u}} (b : B _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const b : A ⟶ B).app (op ⦋0⦌) a = b := by
  have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm a) b)
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h

/-! ### Section 1: Truncation stability and identification of `𝒪^k_{τ≤m 𝒴}` -/

section TruncationStability

variable {Y : SSet.{u}} [Y.Quasicategory]

/-- **Domain truncation stability (HTT Lemma 5.5.6.14).** If `k ≤ m`, `v` is `m`-truncated in `Y`,
and `f : u ⟶ v` is a `k`-truncated morphism in `Y`, then `u` is also `m`-truncated in `Y`. -/
theorem isTruncatedObject_source_of_isTruncatedMorphism {m k : ℤ} (hkm : k ≤ m)
    {u v : Y _⦋0⦌} (hv : IsTruncatedObject m v) {f : Edge u v} (hf : IsTruncatedMorphism k f) :
    IsTruncatedObject m u :=
  (isTruncatedObject_source_iff_isTruncatedMorphism hv f).2 (hf.mono hkm)

/-- Specialization of domain truncation stability to `(n - 2)`-truncated morphisms with
`n`-truncated codomain (`n ≥ 0`). -/
theorem isTruncatedObject_source_of_sub_two {n : ℕ} {u v : Y _⦋0⦌}
    (hv : IsTruncatedObject (n : ℤ) v) {f : Edge u v}
    (hf : IsTruncatedMorphism ((n : ℤ) - 2) f) :
    IsTruncatedObject (n : ℤ) u :=
  isTruncatedObject_source_of_isTruncatedMorphism (by omega) hv hf

/-- The inclusion of a full subcategory reflects `k`-truncated morphisms. -/
theorem isTruncatedMorphism_of_fullSubcategory {P : ObjectProperty Y.HomotopyCategory}
    [(fullSubcategory Y P : SSet.{u}).Quasicategory]
    {k : ℤ} {a b : (fullSubcategory Y P : SSet.{u}) _⦋0⦌} (f : Edge a b)
    (hf : IsTruncatedMorphism k (f.map (fullSubcategory Y P).ι)) :
    IsTruncatedMorphism k f := by
  let F := (fullSubcategory Y P).ι
  have hff : SimplicialMap.IsFullyFaithful F := isFullyFaithful_fullSubcategory_ι P
  have hInv :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap F).1
      hff
  intro x
  have hnat := rightMappingSpacePostcompose_naturality_in_homotopyCategory F x f
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x a).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x a
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x b
  have : (LeanFormalizations.Quasicategories.rightMappingSpace (F.app (op ⦋0⦌) x)
      (F.app (op ⦋0⦌) a)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have : (LeanFormalizations.Quasicategories.rightMappingSpace (F.app (op ⦋0⦌) x)
      (F.app (op ⦋0⦌) b)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have hEdgeEq {Z : SSet.{u}} [Z.Quasicategory] (z : Z _⦋0⦌) {c d : Z _⦋0⦌} (g : Edge c d) :
      toKanHomotopyCategory.map (edgePostcompose z g) =
        toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose z g) := by
    rw [edgePostcompose, Functor.map_comp, ← map_source_comp_postcompose,
      ← Category.assoc, ← Functor.map_comp,
      LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection_comp,
      toKanHomotopyCategory.map_id, Category.id_comp]
  have hsq : Nonempty (SSet.Homotopy
      (edgePostcompose x f ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap F x b)
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap F x a ≫
        edgePostcompose (F.app (op ⦋0⦌) x) (f.map F))) := by
    rw [← toKanHomotopyCategory_map_eq_iff_homotopy]
    simp only [Functor.map_comp, hEdgeEq]
    exact hnat.symm
  exact (isTruncatedKanMap_iff_of_homotopySquare (hInv x a) (hInv x b) hsq k).2
    (hf (F.app (op ⦋0⦌) x))

/-- **Intrinsic truncated morphisms in `τ≤m Y`.** Let `Y` have finite limits. A morphism in
`τ≤m Y` is `k`-truncated in `τ≤m Y` if and only if its image in `Y` is `k`-truncated in `Y`. -/
theorem isTruncatedMorphism_truncatedObjects_iff (hY : AdmitsFiniteColimits Y.op)
    {m k : ℤ} [(truncatedObjects m Y : SSet.{u}).Quasicategory]
    {a b : (truncatedObjects m Y : SSet.{u}) _⦋0⦌} (f : Edge a b) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k (f.map (truncatedObjects m Y).ι) := by
  refine ⟨fun hf ↦ ?_, isTruncatedMorphism_of_fullSubcategory f⟩
  exact (isLeftExact_truncatedObjects_ι hY m).isTruncatedMorphism_map
    (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (admitsFiniteColimits_op_truncatedObjects hY m) K p) k f hf

/-- The class of `k`-truncated morphisms in any quasicategory is pullback-stable
(HTT Notation 6.1.3.4 / Proposition 5.5.6.16). -/
theorem isPullbackStableArrowClass_truncatedEdges (C : SSet.{u}) [C.Quasicategory] (k : ℤ) :
    IsPullbackStableArrowClass (truncatedEdges C k) := by
  intro F hlim ht
  have hEquiv (i : Fin 2) :
      IsTruncatedMorphism k (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) ↔
        arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ F)) ∈ truncatedEdges C k := by
    have hpt : stdSimplex.δ i.rev ≫ F = SSet.const (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
      fin_cases i
      · change stdSimplex.δ (1 : Fin 2) ≫ F = _
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
        rfl
      · change stdSimplex.δ (0 : Fin 2) ≫ F = _
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
        rfl
    rw [hpt, SSet.yonedaEquiv_const]
    exact (arrowVertexEquiv_mem_truncatedEdges_iff _).symm
  exact (hEquiv 0).1 (hlim.isTruncatedMorphism_of_pullback ((hEquiv 1).2 ht))

/-- The arrow subcategory of `k`-truncated morphisms in `C`. -/
abbrev truncatedArrowSubcategory (C : SSet.{u}) [C.Quasicategory] (k : ℤ) :
    ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  arrowClassFullSubcategory (truncatedEdges C k)

/-- Target evaluation on `k`-truncated morphisms in `C`. -/
abbrev truncatedArrowTarget (C : SSet.{u}) [C.Quasicategory] (k : ℤ) :
    (truncatedArrowSubcategory C k : SSet.{u}) ⟶ C :=
  arrowClassTarget (truncatedEdges C k)

private def ihomSubcomplexLift {A B : SSet.{u}} (P : B.Subcomplex)
    (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj B)
    (hf : ∀ (d : SimplexCategoryᵒᵖ) (x : ((Δ[1] : SSet.{u}) ⊗ A).obj d),
      (uncurry f).app d x ∈ P.obj d) :
    A ⟶ (ihom (Δ[1] : SSet.{u})).obj (P : SSet.{u}) :=
  curry (Subcomplex.lift (uncurry f) (by
    rintro d _ ⟨x, rfl⟩
    exact hf d x))

private theorem ihomSubcomplexLift_comp {A B : SSet.{u}} (P : B.Subcomplex)
    (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj B)
    (hf : ∀ (d : SimplexCategoryᵒᵖ) (x : ((Δ[1] : SSet.{u}) ⊗ A).obj d),
      (uncurry f).app d x ∈ P.obj d) :
    ihomSubcomplexLift P f hf ≫ (ihom (Δ[1] : SSet.{u})).map P.ι = f := by
  apply uncurry_injective
  rw [uncurry_natural_right, ihomSubcomplexLift, uncurry_curry, Subcomplex.lift_ι]

private theorem ihom_map_mono {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Mono ((ihom (Δ[1] : SSet.{u})).map i) := by
  refine ⟨fun {Z} g h hgh ↦ ?_⟩
  apply uncurry_injective
  apply (cancel_mono i).1
  rw [← uncurry_natural_right, ← uncurry_natural_right, hgh]

private theorem truncatedArrowPullback_mem_truncatedObjects {m k : ℤ} (hkm : k ≤ m)
    (d : SimplexCategoryᵒᵖ)
    (x : ((Δ[1] : SSet.{u}) ⊗
      pullback (truncatedArrowTarget Y k) (truncatedObjects m Y).ι).obj d) :
    (uncurry (pullback.fst (truncatedArrowTarget Y k) (truncatedObjects m Y).ι ≫
        (truncatedArrowSubcategory Y k).ι)).app d x ∈ (truncatedObjects m Y).obj d := by
  rcases d with ⟨d⟩
  rcases x with ⟨t, p⟩
  let pbFst := pullback.fst (truncatedArrowTarget Y k) (truncatedObjects m Y).ι ≫
    (truncatedArrowSubcategory Y k).ι
  intro v
  let vP := (pullback (truncatedArrowTarget Y k) (truncatedObjects m Y).ι).map v.op p
  let vA := (pullback.fst (truncatedArrowTarget Y k) (truncatedObjects m Y).ι).app (op ⦋0⦌) vP
  let vX := (pullback.snd (truncatedArrowTarget Y k) (truncatedObjects m Y).ι).app (op ⦋0⦌) vP
  have hTarget : (arrowEndpoint Y 1).app (op ⦋0⦌) vA.val = vX.val :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := truncatedArrowTarget Y k)
        (g := (truncatedObjects m Y).ι)) (op ⦋0⦌)) vP
  have hTruncTgt : IsTruncatedObject m ((arrowEndpoint Y 1).app (op ⦋0⦌) vA.val) :=
    hTarget.symm ▸ isTruncatedObject_val vX
  have hTruncArr : IsTruncatedMorphism k (arrowVertexEdge vA.val) :=
    (arrowVertexEquiv_mem_truncatedEdges_iff vA.val).1
      ((mem_fullSubcategory_obj_zero _ _).1 vA.property)
  have hTruncSrc : IsTruncatedObject m ((arrowEndpoint Y 0).app (op ⦋0⦌) vA.val) :=
    isTruncatedObject_source_of_isTruncatedMorphism hkm hTruncTgt hTruncArr
  have hEval : Y.map v.op ((uncurry pbFst).app (op d) (t, p)) =
      (uncurry pbFst).app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map v.op t, vP) := by
    let tp : ((Δ[1] : SSet.{u}) ⊗
      pullback (truncatedArrowTarget Y k) (truncatedObjects m Y).ι).obj (op d) := (t, p)
    exact (NatTrans.naturality_apply (uncurry pbFst) v.op tp).symm
  change IsTruncatedObject m (Y.map v.op ((uncurry pbFst).app (op d) (t, p)))
  rw [hEval]
  obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective ((Δ[1] : SSet.{u}).map v.op t)
  rw [← hj]
  have hApp : (uncurry pbFst).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j, vP) =
      (arrowEndpoint Y j).app (op ⦋0⦌) vA.val := by
    have hc := ConcreteCategory.congr_hom
      (NatTrans.congr_app (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm j) pbFst) (op ⦋0⦌)) vP
    exact hc.symm
  rw [hApp]
  fin_cases j
  · exact hTruncSrc
  · exact hTruncTgt

private def truncatedArrowPullbackHom (hY : AdmitsFiniteColimits Y.op) {m k : ℤ}
    [(truncatedObjects m Y : SSet.{u}).Quasicategory] :
    (truncatedArrowSubcategory (truncatedObjects m Y : SSet.{u}) k : SSet.{u}) ⟶
      pullback (truncatedArrowTarget Y k) (truncatedObjects m Y).ι :=
  let f : (truncatedArrowSubcategory (truncatedObjects m Y : SSet.{u}) k : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj Y :=
    (truncatedArrowSubcategory (truncatedObjects m Y : SSet.{u}) k).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (truncatedObjects m Y).ι
  have hfRange : Subcomplex.range f ≤ truncatedArrowSubcategory Y k := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change arrowVertexEquiv Y (f.app (op ⦋0⦌) v) ∈ truncatedEdges Y k
    have hv : IsTruncatedMorphism k (arrowVertexEdge v.val) :=
      (arrowVertexEquiv_mem_truncatedEdges_iff v.val).1
        ((mem_fullSubcategory_obj_zero _ _).1 v.property)
    have hvY : IsTruncatedMorphism k ((arrowVertexEdge v.val).map (truncatedObjects m Y).ι) :=
      (isTruncatedMorphism_truncatedObjects_iff hY _).1 hv
    have hfv : arrowVertexEquiv Y (f.app (op ⦋0⦌) v) =
        arrowVertexEquiv (truncatedObjects m Y : SSet.{u}) v.val ≫ (truncatedObjects m Y).ι :=
      arrowVertexEquiv_map (truncatedObjects m Y).ι v.val
    rw [arrowVertexEquiv_mem_truncatedEdges_iff]
    refine (isTruncatedMorphism_of_edge_eq
      (f := (arrowVertexEdge v.val).map (truncatedObjects m Y).ι) ?_).1 hvY
    rw [arrowVertexEdge_edge_eq, hfv, Edge.map_edge, arrowVertexEdge_edge_eq, SSet.yonedaEquiv_comp]
  pullback.lift (Subcomplex.lift f hfRange)
    (truncatedArrowTarget (truncatedObjects m Y : SSet.{u}) k) (by
      change Subcomplex.lift f hfRange ≫ (truncatedArrowSubcategory Y k).ι ≫ arrowEndpoint Y 1 =
        (truncatedArrowSubcategory (truncatedObjects m Y : SSet.{u}) k).ι ≫
          arrowEndpoint (truncatedObjects m Y : SSet.{u}) 1 ≫ (truncatedObjects m Y).ι
      rw [Subcomplex.lift_ι_assoc]
      simp only [f, Category.assoc, arrowEndpoint_postcomp])

private theorem ihomSubcomplexLift_app_zero {A B : SSet.{u}} (P : B.Subcomplex)
    (f : A ⟶ (ihom (Δ[1] : SSet.{u})).obj B)
    (hf : ∀ (d : SimplexCategoryᵒᵖ) (x : ((Δ[1] : SSet.{u}) ⊗ A).obj d),
      (uncurry f).app d x ∈ P.obj d)
    (p : A _⦋0⦌) :
    ((ihom (Δ[1] : SSet.{u})).map P.ι).app (op ⦋0⦌) ((ihomSubcomplexLift P f hf).app (op ⦋0⦌) p) =
      f.app (op ⦋0⦌) p :=
  congrArg (fun g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj B ↦ g.app (op ⦋0⦌) p)
    (ihomSubcomplexLift_comp P f hf)

private def truncatedArrowPullbackInv (hY : AdmitsFiniteColimits Y.op) {m k : ℤ} (hkm : k ≤ m)
    [(truncatedObjects m Y : SSet.{u}).Quasicategory] :
    pullback (truncatedArrowTarget Y k) (truncatedObjects m Y).ι ⟶
      (truncatedArrowSubcategory (truncatedObjects m Y : SSet.{u}) k : SSet.{u}) :=
  let pbFst := pullback.fst (truncatedArrowTarget Y k) (truncatedObjects m Y).ι ≫
    (truncatedArrowSubcategory Y k).ι
  let gLift := ihomSubcomplexLift (truncatedObjects m Y) pbFst
    (truncatedArrowPullback_mem_truncatedObjects hkm)
  have hgRange : Subcomplex.range gLift ≤
      truncatedArrowSubcategory (truncatedObjects m Y : SSet.{u}) k := by
    apply range_le_fullSubcategory_of_vertices
    intro p
    change arrowVertexEquiv (truncatedObjects m Y : SSet.{u}) (gLift.app (op ⦋0⦌) p) ∈
      truncatedEdges (truncatedObjects m Y : SSet.{u}) k
    rw [arrowVertexEquiv_mem_truncatedEdges_iff]
    refine (isTruncatedMorphism_truncatedObjects_iff hY _).2 ?_
    have hA : ((ihom (Δ[1] : SSet.{u})).map (truncatedObjects m Y).ι).app (op ⦋0⦌)
        (gLift.app (op ⦋0⦌) p) =
        ((pullback.fst (truncatedArrowTarget Y k) (truncatedObjects m Y).ι).app (op ⦋0⦌) p).val :=
      ihomSubcomplexLift_app_zero (truncatedObjects m Y) pbFst
        (truncatedArrowPullback_mem_truncatedObjects hkm) p
    have hvA : IsTruncatedMorphism k
        (arrowVertexEdge ((pullback.fst (truncatedArrowTarget Y k)
          (truncatedObjects m Y).ι).app (op ⦋0⦌) p).val) :=
      (arrowVertexEquiv_mem_truncatedEdges_iff _).1
        ((mem_fullSubcategory_obj_zero _ _).1
          ((pullback.fst (truncatedArrowTarget Y k) (truncatedObjects m Y).ι).app (op ⦋0⦌) p).property)
    refine (isTruncatedMorphism_of_edge_eq ?_).2 hvA
    rw [Edge.map_edge, arrowVertexEdge_edge_eq, arrowVertexEdge_edge_eq, ← hA,
      arrowVertexEquiv_map, SSet.yonedaEquiv_comp]
  Subcomplex.lift gLift hgRange

/-- **Exact identification of `𝒪^k_{τ≤m Y}` (when `k ≤ m`).** Let `Y` have finite limits and
`k ≤ m`. The full subcategory `𝒪^k_{τ≤m Y} ⊆ Fun(Δ¹, τ≤m Y)` of `k`-truncated morphisms in
`τ≤m Y` is strictly isomorphic over `τ≤m Y` to the pullback `𝒪^k_Y ×_Y τ≤m Y`. -/
def truncatedArrowPullbackIso (hY : AdmitsFiniteColimits Y.op) {m k : ℤ} (hkm : k ≤ m)
    [(truncatedObjects m Y : SSet.{u}).Quasicategory] :
    (truncatedArrowSubcategory (truncatedObjects m Y : SSet.{u}) k : SSet.{u}) ≅
      pullback (truncatedArrowTarget Y k) (truncatedObjects m Y).ι where
  hom := truncatedArrowPullbackHom hY
  inv := truncatedArrowPullbackInv hY hkm
  hom_inv_id := by
    have : Mono ((ihom (Δ[1] : SSet.{u})).map (truncatedObjects m Y).ι) :=
      ihom_map_mono (truncatedObjects m Y).ι
    apply (cancel_mono (truncatedArrowSubcategory (truncatedObjects m Y : SSet.{u}) k).ι).1
    apply (cancel_mono ((ihom (Δ[1] : SSet.{u})).map (truncatedObjects m Y).ι)).1
    dsimp only [truncatedArrowPullbackHom, truncatedArrowPullbackInv]
    rw [Category.id_comp, Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc,
      ihomSubcomplexLift_comp, pullback.lift_fst_assoc, Subcomplex.lift_ι]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply (cancel_mono (truncatedArrowSubcategory Y k).ι).1
      dsimp only [truncatedArrowPullbackHom, truncatedArrowPullbackInv]
      rw [Category.id_comp, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
        Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, ihomSubcomplexLift_comp]
    · apply (cancel_mono (truncatedObjects m Y).ι).1
      dsimp only [truncatedArrowPullbackHom, truncatedArrowPullbackInv, truncatedArrowTarget,
        arrowClassTarget]
      rw [Category.id_comp, Category.assoc, Category.assoc, pullback.lift_snd_assoc]
      rw [Category.assoc (arrowClassFullSubcategory _).ι,
        ← arrowEndpoint_postcomp (truncatedObjects m Y).ι, ← Category.assoc, ← Category.assoc,
        Subcomplex.lift_ι, ihomSubcomplexLift_comp]
      exact pullback.condition (f := truncatedArrowTarget Y k) (g := (truncatedObjects m Y).ι)

@[reassoc (attr := simp)]
theorem truncatedArrowPullbackIso_hom_snd (hY : AdmitsFiniteColimits Y.op) {m k : ℤ}
    (hkm : k ≤ m) [(truncatedObjects m Y : SSet.{u}).Quasicategory] :
    (truncatedArrowPullbackIso hY hkm).hom ≫
        pullback.snd (truncatedArrowTarget Y k) (truncatedObjects m Y).ι =
      truncatedArrowTarget (truncatedObjects m Y : SSet.{u}) k :=
  pullback.lift_snd _ _ _

/-- **Exact identification of truncated slices (when `k ≤ m`).** Let `Y` have finite limits,
`k ≤ m`, and `V` be an `m`-truncated object of `Y`. Then the `k`-truncated objects of
`(τ≤m Y)_{/V}` are strictly isomorphic to the `k`-truncated objects of `Y_{/V}`. -/
def truncatedSliceIso (hY : AdmitsFiniteColimits Y.op) {m k : ℤ} (hkm : k ≤ m)
    [(truncatedObjects m Y : SSet.{u}).Quasicategory]
    (V : (truncatedObjects m Y : SSet.{u}) _⦋0⦌) :
    (truncatedObjects k (simplicialOvercategory (SSet.const V :
        (Δ[0] : SSet.{u}) ⟶ (truncatedObjects m Y : SSet.{u}))) : SSet.{u}) ≅
      (truncatedObjects k (simplicialOvercategory (SSet.const V.val :
        (Δ[0] : SSet.{u}) ⟶ Y)) : SSet.{u}) := by
  let X : SSet.{u} := (truncatedObjects m Y : SSet.{u})
  let ι : X ⟶ Y := (truncatedObjects m Y).ι
  let Sx := simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u}) ⟶ X)
  let Sy := simplicialOvercategory (SSet.const V.val : (Δ[0] : SSet.{u}) ⟶ Y)
  letI : Sx.Quasicategory := quasicategory_simplicialOvercategory _
  letI : Sy.Quasicategory := quasicategory_simplicialOvercategory _
  let Φ : Sx ⟶ Sy := pointSliceMap ι V
  have hΦ_mono : Mono Φ := by
    refine ⟨fun {Z} a b hab ↦ ?_⟩
    apply (simplicialOvercategoryHomEquiv (SSet.const V) Z).injective
    apply Subtype.ext
    apply (cancel_mono ι).1
    have h1 := congrArg (fun g ↦ (simplicialOvercategoryHomEquiv (SSet.const V.val) Z g).val) hab
    simpa only [Φ, pointSliceMap, simplicialOvercategoryHomEquiv_change, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp] using h1
  have hTrunc_iff (w : Sx _⦋0⦌) :
      IsTruncatedObject k w ↔ IsTruncatedObject k (Φ.app (op ⦋0⦌) w) := by
    have h1 : w = overcategoryVertex (overVertexEdgeStruct V w) :=
      (overcategoryVertex_overVertexEdgeStruct V w).symm
    have h2 : Φ.app (op ⦋0⦌) w = overcategoryVertex ((overVertexEdgeStruct V w).map ι) := by
      conv_lhs => rw [h1]
      exact pointSliceMap_overcategoryVertex ι (overVertexEdgeStruct V w)
    rw [h2, ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
    conv_lhs => rw [h1]
    rw [← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
    exact isTruncatedMorphism_truncatedObjects_iff hY (overVertexEdgeStruct V w)
  have hHomRange : Subcomplex.range ((truncatedObjects k Sx).ι ≫ Φ) ≤ truncatedObjects k Sy := by
    apply range_le_fullSubcategory_of_vertices
    intro w
    exact (hTrunc_iff w.val).1 (isTruncatedObject_val w)
  let hom : (truncatedObjects k Sx : SSet.{u}) ⟶ (truncatedObjects k Sy : SSet.{u}) :=
    Subcomplex.lift ((truncatedObjects k Sx).ι ≫ Φ) hHomRange
  have hInvCone : ∀ (w : (truncatedObjects k Sy : SSet.{u}) _⦋0⦌),
      IsTruncatedObject m
        ((simplicialOvercategoryProjection (SSet.const V.val)).app (op ⦋0⦌) w.val) := by
    intro w
    have hw : IsTruncatedMorphism k (overVertexEdgeStruct V.val w.val) :=
      (isTruncatedMorphism_iff_isTruncatedObject_overcategory k _).2
        (by rw [overcategoryVertex_overVertexEdgeStruct]; exact isTruncatedObject_val w)
    exact isTruncatedObject_source_of_isTruncatedMorphism hkm (isTruncatedObject_val V) hw
  let T := (truncatedObjects k Sy : SSet.{u})
  let cY : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ Y :=
    (simplicialOvercategoryHomEquiv (SSet.const V.val) T (truncatedObjects k Sy).ι).val
  have hcY_inr : simplicialJoinInr T (Δ[0] : SSet.{u}) ≫ cY = SSet.const V.val :=
    (simplicialOvercategoryHomEquiv (SSet.const V.val) T (truncatedObjects k Sy).ι).property
  have hcY_range : Subcomplex.range cY ≤ truncatedObjects m Y := by
    apply simplicialJoin_range_le_fullSubcategory
    · apply range_le_fullSubcategory_of_vertices
      intro w
      have hproj : simplicialJoinInl T (Δ[0] : SSet.{u}) ≫ cY =
          (truncatedObjects k Sy).ι ≫ simplicialOvercategoryProjection (SSet.const V.val) :=
        (simplicialOvercategoryProjection_homEquiv (SSet.const V.val) (truncatedObjects k Sy).ι).symm
      have hw' : (simplicialJoinInl T (Δ[0] : SSet.{u}) ≫ cY).app (op ⦋0⦌) w =
          (simplicialOvercategoryProjection (SSet.const V.val)).app (op ⦋0⦌) w.val :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hproj (op ⦋0⦌)) w
      change IsTruncatedObject m ((simplicialJoinInl T (Δ[0] : SSet.{u}) ≫ cY).app (op ⦋0⦌) w)
      rw [hw']
      exact hInvCone w
    · apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : (simplicialJoinInr T (Δ[0] : SSet.{u}) ≫ cY).app (op ⦋0⦌) v = V.val :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hcY_inr (op ⦋0⦌)) v).trans
          (const_app_zero V.val v)
      change IsTruncatedObject m ((simplicialJoinInr T (Δ[0] : SSet.{u}) ≫ cY).app (op ⦋0⦌) v)
      rw [hv]
      exact isTruncatedObject_val V
  let cX : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ X := Subcomplex.lift cY hcY_range
  have hcX_inr : simplicialJoinInr T (Δ[0] : SSet.{u}) ≫ cX = SSet.const V := by
    apply (cancel_mono ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hcY_inr, SSet.const_comp]
    rfl
  let gX : T ⟶ Sx := (simplicialOvercategoryHomEquiv (SSet.const V) T).symm ⟨cX, hcX_inr⟩
  have hgX_Φ : gX ≫ Φ = (truncatedObjects k Sy).ι := by
    apply (simplicialOvercategoryHomEquiv (SSet.const V.val) T).injective
    apply Subtype.ext
    rw [show Φ = pointSliceMap ι V from rfl, pointSliceMap, simplicialOvercategoryHomEquiv_change,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    dsimp only [gX]
    rw [Equiv.apply_symm_apply]
    exact Subcomplex.lift_ι cY hcY_range
  have hgX_range : Subcomplex.range gX ≤ truncatedObjects k Sx := by
    apply range_le_fullSubcategory_of_vertices
    intro w
    refine (hTrunc_iff (gX.app (op ⦋0⦌) w)).2 ?_
    have hw : Φ.app (op ⦋0⦌) (gX.app (op ⦋0⦌) w) = w.val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hgX_Φ (op ⦋0⦌)) w
    rw [hw]
    exact isTruncatedObject_val w
  let inv : (truncatedObjects k Sy : SSet.{u}) ⟶ (truncatedObjects k Sx : SSet.{u}) :=
    Subcomplex.lift gX hgX_range
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (cancel_mono (truncatedObjects k Sx).ι).1
    apply (cancel_mono Φ).1
    rw [Category.id_comp, Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, hgX_Φ,
      Subcomplex.lift_ι]
  · apply (cancel_mono (truncatedObjects k Sy).ι).1
    rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      hgX_Φ]

end TruncationStability

/-! ### Section 2: Universal colimits, pushout descent, and disjoint coproducts in an `∞`-topos -/

section InfinityToposDescent

private theorem isPushoutSquare_arrow_iff {C : SSet.{u}} [C.Quasicategory]
    (hPush : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ c = d ∧ IsColimitDiagram c)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    IsPushoutSquare s ↔
      IsPushoutSquare (s ≫ arrowEndpoint C 0) ∧ IsPushoutSquare (s ≫ arrowEndpoint C 1) := by
  have h := isColimitDiagram_functorSimplicialSet_iff (K := (Λ[2, 0] : SSet.{u}))
    (S := (Δ[1] : SSet.{u})) (D := C) (horn20RightConeIsoSquare.hom ≫ s) (fun _ ↦ hPush _)
  have ev (i : Fin 2) :
      evalAtVertex (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) C = arrowEndpoint C i := rfl
  have ht (i : Fin 2) :
      IsColimitDiagram ((horn20RightConeIsoSquare.hom ≫ s) ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm i) C) ↔
        IsPushoutSquare (s ≫ arrowEndpoint C i) := by
    rw [ev i, Category.assoc]
    rfl
  constructor
  · intro hs
    have h' := h.1 hs
    exact ⟨(ht 0).1 (h' _), (ht 1).1 (h' _)⟩
  · rintro ⟨h₀, h₁⟩
    refine h.2 fun v ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact (ht 0).2 h₀
    · exact (ht 1).2 h₁

private theorem isPushoutSquare_functorSpaces_arrow_iff (K : SSet.{u + 1})
    (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom K).obj spaces.{u})) :
    IsPushoutSquare s ↔
      ∀ x : K _⦋0⦌,
        IsPushoutSquare (s ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex x spaces.{u})) := by
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun d ↦
    small_of_injective (f := fun v : (Λ[2, 0] : SSet.{u + 1}).obj d ↦ SSet.stdSimplex.objEquiv v.val)
      (fun _ _ e ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective e))
  have hPushD : ∀ d : (Λ[2, 0] : SSet.{u + 1}) ⟶ D,
      ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ D,
        simplicialRightConeDiagram.app _ ≫ c = d ∧ IsColimitDiagram c :=
    fun d ↦ exists_colimitDiagram_functorSpaces d
  rw [isPushoutSquare_arrow_iff hPushD s]
  have hpt (i : Fin 2) :
      IsPushoutSquare (s ≫ arrowEndpoint D i) ↔
        ∀ x : K _⦋0⦌,
          IsPushoutSquare ((s ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex x spaces.{u})) ≫
            arrowEndpoint spaces.{u} i) := by
    rw [IsPushoutSquare, isColimitDiagram_functorSpaces_iff]
    refine forall_congr' fun x ↦ ?_
    have heq : (horn20RightConeIsoSquare.hom ≫ s ≫ arrowEndpoint D i) ≫ evalAtVertex x spaces.{u} =
        horn20RightConeIsoSquare.hom ≫
          (s ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex x spaces.{u})) ≫
            arrowEndpoint spaces.{u} i := by
      simp only [Category.assoc]
      congr 2
    exact Iff.of_eq (congrArg IsColimitDiagram heq)
  rw [hpt 0, hpt 1, ← forall_and]
  exact forall_congr' fun x ↦ (isPushoutSquare_spaceArrows_iff _).symm

private theorem isCartesianEdge_functorSpaces_arrow_iff (K : SSet.{u + 1})
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom K).obj spaces.{u})) :
    IsCartesianEdge (arrowEndpoint ((ihom K).obj spaces.{u}) 1) e ↔
      ∀ x : K _⦋0⦌, IsCartesianEdge (arrowEndpoint spaces.{u} 1)
        (e ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex x spaces.{u})) := by
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram]
  have hFin : (Λ[2, 2] : SSet.{u + 1}).Finite := inferInstance
  have hLim : IsLimitDiagram (arrowCoherentSquare e) ↔
      ∀ x : K _⦋0⦌, IsLimitDiagram (arrowCoherentSquare e ≫ evalAtVertex x spaces.{u}) := by
    refine ⟨fun h x ↦ (presheaves.isLeftExact_value K x).isLimitDiagram_postcomp hFin h,
      fun h ↦ isLimitDiagram_functor_of_pointwise _ h⟩
  rw [hLim]
  refine forall_congr' fun x ↦ ?_
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram, arrowCoherentSquare_postcomp]

/-- The horizontal edge at vertical coordinate `i : Fin 2` of the square `Δ[1] ⊗ Δ[1]`. -/
abbrev squareHorizontal (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))

/-- The vertical edge at horizontal coordinate `i : Fin 2` of the square `Δ[1] ⊗ Δ[1]`. -/
abbrev squareVertical (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

private theorem functorSpaces_arrowPushoutDescent (K : SSet.{u + 1})
    (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom K).obj spaces.{u}))
    (hs : IsPushoutSquare s)
    (hN : IsCartesianEdge (arrowEndpoint ((ihom K).obj spaces.{u}) 1)
      (squareHorizontal 0 ≫ s))
    (hW : IsCartesianEdge (arrowEndpoint ((ihom K).obj spaces.{u}) 1)
      (squareVertical 0 ≫ s)) :
    IsCartesianEdge (arrowEndpoint ((ihom K).obj spaces.{u}) 1)
        (squareHorizontal 1 ≫ s) ∧
      IsCartesianEdge (arrowEndpoint ((ihom K).obj spaces.{u}) 1)
        (squareVertical 1 ≫ s) := by
  rw [isCartesianEdge_functorSpaces_arrow_iff, isCartesianEdge_functorSpaces_arrow_iff, ← forall_and]
  intro x
  have hS := (isPushoutSquare_functorSpaces_arrow_iff K s).1 hs x
  have hNx := (isCartesianEdge_functorSpaces_arrow_iff K _).1 hN x
  have hWx := (isCartesianEdge_functorSpaces_arrow_iff K _).1 hW x
  rw [Category.assoc] at hNx hWx ⊢
  exact originalArrowPushout _ hS hNx hWx

/-- **Universal small colimits in an `∞`-topos (HTT Proposition 6.1.3.10(1)).** -/
theorem isInfinityTopos_hasSmallUniversalColimits {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    HasSmallUniversalColimits.{u + 1, u} Y := by
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hY
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : C.op.Quasicategory := quasicategory_op
  let : K.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C.op).2 inferInstance
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : Y.Quasicategory := by obtain ⟨M, -, -⟩ := hAdj; exact M.targetQuasicategory
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  change PresheafAmbient.presheaves.{u, u + 1} C ≅ D at e
  have he : IsLeftExact e.inv := by
    let : D.op.Quasicategory := quasicategory_op
    let : (PresheafAmbient.presheaves.{u, u + 1} C).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.inv))
  have hAdj' : IsQuasicategoryLeftAdjoint (e.inv ≫ L) (R ≫ e.hom) :=
    IsQuasicategoryLeftAdjoint.of_endpointIso hAdj e.symm (Iso.refl Y) (by simp) (by simp)
  have hR' : SimplicialMap.IsFullyFaithful (R ≫ e.hom) :=
    SimplicialMap.IsFullyFaithful.comp hR ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1
  have hColimD : ∀ (J : SSet.{u + 1}) [FunctorToTypes.Small.{u} J] (d : J ⟶ D),
      ∃ c, IsInfinityColimit d c := fun J _ d ↦ by
    obtain ⟨q, hq, hc⟩ := exists_colimitDiagram_functorSpaces d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  exact hAdj'.hasUniversalColimits_smallShapes_of_leftExact hR' (he.comp hL) hColimD
    (fun J _ ↦ functorSpaces_hasSmallUniversalColimits K J)

private theorem isCartesianEdge_iff_of_areHomotopic_arrow {C : SSet.{u}} [C.Quasicategory]
    {e₁ e₂ : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C} (h : AreHomotopic e₁ e₂) :
    IsCartesianEdge (arrowEndpoint C 1) e₁ ↔ IsCartesianEdge (arrowEndpoint C 1) e₂ := by
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram, isCartesianEdge_arrowTarget_iff_isLimitDiagram]
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨H, h₀, h₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let J : SSet.{u} := SSet.coherentIso.{u}
  let H' : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⊗ J ⟶ C :=
    ((cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ▷ J) ≫
      (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) J).hom ≫ uncurry H
  have hend (x : J _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
      (hx : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H = e) :
      lift (𝟙 (simplicialLeftCone (Λ[2, 2] : SSet.{u}))) (SSet.const x) ≫ H' =
        arrowCoherentSquare e := by
    rw [arrowCoherentSquare_eq, ← hx, uncurry_natural_left]
    dsimp only [H']
    simp only [← Category.assoc]
    congr 1
  have hSq : AreHomotopic (arrowCoherentSquare e₁) (arrowCoherentSquare e₂) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H'
        (hend SSet.coherentIso.x₀ e₁ h₀) (hend SSet.coherentIso.x₁ e₂ h₁))
  exact isLimitDiagram_iff_of_areHomotopic hSq

private theorem δ_zero_comp_join00_inv :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
  apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j
  rfl

private theorem δ_one_comp_join00_inv :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
  apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j
  rfl

private theorem horn20RightCone_topEdge :
    horn₂₀.ι₀₁ ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom =
      squareHorizontal 0 := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

private theorem horn20RightCone_leftEdge :
    horn₂₀.ι₀₂ ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom =
      squareVertical 0 := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

private theorem horn20RightCone_bottomEdge :
    (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map ((stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        horn20RightConeIsoSquare.hom =
      squareHorizontal 1 := by
  apply (cancel_mono squareIsoNerve.hom).1
  apply SSet.yonedaEquiv.injective
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  have hEval (f : (Δ[1] : SSet.{u}) ⟶ nerve SquarePoset.{u}) (k : Fin 2) :
      (SSet.yonedaEquiv (stdSimplex.δ k.rev ≫ f)).obj 0 = (SSet.yonedaEquiv f).obj k := by
    rw [stdSimplex.yonedaEquiv_δ_comp]
    fin_cases k <;> rfl
  rw [← hEval, ← hEval]
  congr 1
  congr 1
  fin_cases i
  · change stdSimplex.δ (1 : Fin 2) ≫ _ = _
    calc
      stdSimplex.δ (1 : Fin 2) ≫
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map ((stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₂) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            horn20RightConeIsoSquare.hom) ≫ squareIsoNerve.hom
        = stdSimplex.δ (0 : Fin 2) ≫
            (horn₂₀.ι₀₂ ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
              horn20RightConeIsoSquare.hom) ≫ squareIsoNerve.hom := by
            rw [← Category.assoc, ← Category.assoc, ← Category.assoc, δ_one_comp_join00_inv,
              ← Category.assoc, simplicialJoinInl_naturality]
            simp only [Category.assoc]
      _ = stdSimplex.δ (0 : Fin 2) ≫ squareVertical 0 ≫ squareIsoNerve.hom := by
            rw [horn20RightCone_leftEdge]
      _ = (stdSimplex.δ (1 : Fin 2) ≫ squareHorizontal 1) ≫ squareIsoNerve.hom := by
            apply SSet.yonedaEquiv.injective
            apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
            intro j; fin_cases j; rfl
  · change stdSimplex.δ (0 : Fin 2) ≫ _ = _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, δ_zero_comp_join00_inv,
      ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, Category.assoc,
      horn20RightConeIsoSquare_hom_inr]
    apply SSet.yonedaEquiv.injective
    apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
    intro j; fin_cases j; rfl

private theorem horn20RightCone_rightEdge :
    (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map ((stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        horn20RightConeIsoSquare.hom =
      squareVertical 1 := by
  apply (cancel_mono squareIsoNerve.hom).1
  apply SSet.yonedaEquiv.injective
  apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  have hEval (f : (Δ[1] : SSet.{u}) ⟶ nerve SquarePoset.{u}) (k : Fin 2) :
      (SSet.yonedaEquiv (stdSimplex.δ k.rev ≫ f)).obj 0 = (SSet.yonedaEquiv f).obj k := by
    rw [stdSimplex.yonedaEquiv_δ_comp]
    fin_cases k <;> rfl
  rw [← hEval, ← hEval]
  congr 1
  congr 1
  fin_cases i
  · change stdSimplex.δ (1 : Fin 2) ≫ _ = _
    calc
      stdSimplex.δ (1 : Fin 2) ≫
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map ((stdSimplex.δ (0 : Fin 2) ≫ horn₂₀.ι₀₁) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            horn20RightConeIsoSquare.hom) ≫ squareIsoNerve.hom
        = stdSimplex.δ (0 : Fin 2) ≫
            (horn₂₀.ι₀₁ ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
              horn20RightConeIsoSquare.hom) ≫ squareIsoNerve.hom := by
            rw [← Category.assoc, ← Category.assoc, ← Category.assoc, δ_one_comp_join00_inv,
              ← Category.assoc, simplicialJoinInl_naturality]
            simp only [Category.assoc]
      _ = stdSimplex.δ (0 : Fin 2) ≫ squareHorizontal 0 ≫ squareIsoNerve.hom := by
            rw [horn20RightCone_topEdge]
      _ = (stdSimplex.δ (1 : Fin 2) ≫ squareVertical 1) ≫ squareIsoNerve.hom := by
            apply SSet.yonedaEquiv.injective
            apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
            intro j; fin_cases j; rfl
  · change stdSimplex.δ (0 : Fin 2) ≫ _ = _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, δ_zero_comp_join00_inv,
      ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, Category.assoc,
      horn20RightConeIsoSquare_hom_inr]
    apply SSet.yonedaEquiv.injective
    apply CategoryTheory.Functor.ext _ (fun _ _ _ ↦ Subsingleton.elim _ _)
    intro j; fin_cases j; rfl

private theorem δ_comp_simplicialJoinStdIso_zero_one (k : Fin 3) :
    match k with
    | 0 => stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})
    | 1 => stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2))
    | 2 => stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
  have eq_of_ends {f g : (Δ[1] : SSet.{u}) ⟶ Δ[2]}
      (h0 : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g)
      (h1 : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g) : f = g := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    have hv (m : Fin 2) (h : stdSimplex.δ m.rev ≫ f = stdSimplex.δ m.rev ≫ g) :
        (SSet.yonedaEquiv f) m = (SSet.yonedaEquiv g) m := by
      have h' := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv a) 0) h
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h'
      fin_cases m <;> exact h'
    fin_cases j
    · exact hv 0 h0
    · exact hv 1 h1
  fin_cases k
  · apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    fin_cases j <;> rfl
  · apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    apply eq_of_ends
    · rw [← Category.assoc, ← Category.assoc, δ_one_comp_join00_inv,
        simplicialJoinInl_naturality, Category.id_comp, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    · rw [← Category.assoc, ← Category.assoc, δ_zero_comp_join00_inv,
        simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  · apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    apply eq_of_ends
    · rw [← Category.assoc, ← Category.assoc, δ_one_comp_join00_inv,
        simplicialJoinInl_naturality, Category.id_comp, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    · rw [← Category.assoc, ← Category.assoc, δ_zero_comp_join00_inv,
        simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl

private theorem isCartesianEdge_coneLeg_iff_of_same_base {K E Y : SSet.{u}}
    [Y.Quasicategory] (p : E ⟶ Y) [InnerFibration p]
    {q₁ q₂ : simplicialRightCone K ⟶ E}
    (hbase : simplicialRightConeDiagram.app K ≫ q₁ = simplicialRightConeDiagram.app K ≫ q₂)
    (h₁ : IsColimitDiagram q₁) (h₂ : IsColimitDiagram q₂)
    (v : (Δ[0] : SSet.{u}) ⟶ K) :
    IsCartesianEdge p ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q₁) ↔
      IsCartesianEdge p ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q₂) := by
  let : E.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨Q, hQ₀, hQ₁⟩ := exists_joinInterval_of_isColimitDiagram q₁ q₂ hbase rfl h₁
  have hApexIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ Q)))) :=
    apexEquivalence_of_colimitCones Q (hQ₀.symm ▸ h₁) (hQ₁.symm ▸ h₂)
  let σ : (Δ[2] : SSet.{u}) ⟶ E :=
    (simplicialJoinStdIso 0 1).inv ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ Q
  have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = simplicialJoinInr K Δ[1] ≫ Q := by
    dsimp only [σ]
    rw [← Category.assoc, δ_comp_simplicialJoinStdIso_zero_one 0, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp]
  have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q₁ := by
    dsimp only [σ]
    rw [← Category.assoc, δ_comp_simplicialJoinStdIso_zero_one 2, Category.assoc,
      ← Functor.map_comp_assoc, prod_comp, Category.id_comp, Category.comp_id, ← hQ₀]
    change _ = _ ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q
    rw [← Functor.map_comp_assoc, prod_comp, Category.comp_id, Category.id_comp]
  have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q₂ := by
    dsimp only [σ]
    rw [← Category.assoc, δ_comp_simplicialJoinStdIso_zero_one 1, Category.assoc,
      ← Functor.map_comp_assoc, prod_comp, Category.id_comp, Category.comp_id, ← hQ₁]
    change _ = _ ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q
    rw [← Functor.map_comp_assoc, prod_comp, Category.comp_id, Category.id_comp]
  have hg : IsPCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
    have hpc := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ Q)))).1 hApexIso).1
    simpa only [hδ₀, Edge.mk'_edge, Equiv.symm_apply_apply] using hpc
  have hkey := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p σ hg
  rw [hδ₂, hδ₁, isPCartesianEdge_iff_shared, isPCartesianEdge_iff_shared,
    ← isCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared] at hkey
  exact hkey

private theorem isCartesianEdge_postcomp_of_preservesPullbacks {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (F : X ⟶ Y)
    (hF : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      IsLimitDiagram c → IsLimitDiagram (c ≫ F))
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (he : IsCartesianEdge (arrowEndpoint X 1) e) :
    IsCartesianEdge (arrowEndpoint Y 1) (e ≫ (ihom (Δ[1] : SSet.{u})).map F) := by
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram] at he ⊢
  rw [arrowCoherentSquare_postcomp]
  exact hF _ he

private theorem isPushoutSquare_arrow_of_functorSpaces {K : SSet.{u + 1}}
    (d : (Λ[2, 0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom K).obj spaces.{u})) :
    ∃ s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom K).obj spaces.{u}),
      simplicialRightConeDiagram.app _ ≫ horn20RightConeIsoSquare.hom ≫ s = d ∧
        IsPushoutSquare s := by
  let D := (ihom K).obj spaces.{u}
  let eIso : (ihom (Δ[1] : SSet.{u + 1})).obj D ≅ (ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u} :=
    { hom := curry ((α_ K (Δ[1] : SSet.{u + 1}) _).hom ≫
        (K ◁ (uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj D)))) ≫ uncurry (𝟙 D))
      inv := curry (curry ((α_ K (Δ[1] : SSet.{u + 1}) _).inv ≫
        uncurry (𝟙 ((ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u}))))
      hom_inv_id := by
        apply uncurry_injective
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
          associator_inv_naturality_right_assoc, ← uncurry_natural_left, Category.comp_id,
          uncurry_curry, Iso.inv_hom_id_assoc]
        rfl
      inv_hom_id := by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, associator_naturality_right_assoc]
        have h1 : (Δ[1] : SSet.{u + 1}) ◁ curry (curry ((α_ K (Δ[1] : SSet.{u + 1}) _).inv ≫
            uncurry (𝟙 ((ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u})))) ≫
            uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj D)) =
          curry ((α_ K (Δ[1] : SSet.{u + 1}) _).inv ≫
            uncurry (𝟙 ((ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u}))) := by
          rw [← uncurry_natural_left, Category.comp_id, uncurry_curry]
        rw [← Category.assoc (K ◁ _), ← whiskerLeft_comp, h1, ← uncurry_natural_left,
          Category.comp_id, uncurry_curry, Iso.hom_inv_id_assoc] }
  let L : SSet.{u + 1} := (Λ[2, 0] : SSet.{u + 1})
  let : FunctorToTypes.Small.{u} L := fun a ↦
    small_of_injective (f := fun v : L.obj a ↦ SSet.stdSimplex.objEquiv v.val)
      (fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h))
  obtain ⟨c, hcbase, hc⟩ := exists_colimitDiagram_functorSpaces (K := L)
    (S := K ⊗ (Δ[1] : SSet.{u + 1})) (d ≫ eIso.hom)
  let s := horn20RightConeIsoSquare.inv ≫ c ≫ eIso.inv
  refine ⟨s, ?_, ?_⟩
  · dsimp only [s]
    rw [Iso.hom_inv_id_assoc]
    change (simplicialRightConeDiagram.app L ≫ c) ≫ eIso.inv = d
    rw [hcbase, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · refine (isPushoutSquare_functorSpaces_arrow_iff K s).2 fun x ↦ ?_
    rw [isPushoutSquare_spaceArrows_iff]
    have hEv (i : Fin 2) :
        eIso.inv ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex x spaces.{u}) ≫
          arrowEndpoint spaces.{u} i =
        evalAtVertex (x, stdSimplex.obj₀Equiv.symm i) spaces.{u} := by
      apply SSet.hom_ext
      intro a
      apply ConcreteCategory.hom_ext
      intro z
      rfl
    have hSide (i : Fin 2) :
        IsPushoutSquare ((s ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex x spaces.{u})) ≫
          arrowEndpoint spaces.{u} i) := by
      have hpt := (isColimitDiagram_functorSpaces_iff c).1 hc (x, stdSimplex.obj₀Equiv.symm i)
      have heq : horn20RightConeIsoSquare.hom ≫
          (s ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex x spaces.{u})) ≫
            arrowEndpoint spaces.{u} i =
          c ≫ evalAtVertex (x, stdSimplex.obj₀Equiv.symm i) spaces.{u} := by
        calc
          horn20RightConeIsoSquare.hom ≫
              (s ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex x spaces.{u})) ≫
                arrowEndpoint spaces.{u} i
            = (horn20RightConeIsoSquare.hom ≫ horn20RightConeIsoSquare.inv) ≫ c ≫
                eIso.inv ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex x spaces.{u}) ≫
                  arrowEndpoint spaces.{u} i := by
                simp only [s, Category.assoc]
          _ = c ≫ evalAtVertex (x, stdSimplex.obj₀Equiv.symm i) spaces.{u} := by
                rw [Iso.hom_inv_id, Category.id_comp, hEv i]
      exact (congrArg IsColimitDiagram heq).mpr hpt
    exact ⟨hSide 0, hSide 1⟩

private theorem isEquivalenceCylinder_arrow_of_homotopy {A Y : SSet.{u}} [Y.Quasicategory]
    {F G : Y ⟶ Y} (H : SSet.Homotopy F G)
    (hH : ∀ y : Y _⦋0⦌, IsIso (homMk (SliceClassification.homEdge H y)))
    (base : A ⟶ (ihom (Δ[1] : SSet.{u})).obj Y) :
    let : ((ihom (Δ[1] : SSet.{u})).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
    EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder
      (curry ((α_ (Δ[1] : SSet.{u}) A Δ[1]).inv ≫ (uncurry base ▷ Δ[1]) ≫ H.h)) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let E₀ : A ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj Y :=
    curry ((α_ (Δ[1] : SSet.{u}) A Δ[1]).inv ≫ (uncurry base ▷ Δ[1]) ≫ H.h)
  rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
  intro v
  let H' : SSet.Homotopy (base ≫ (ihom (Δ[1] : SSet.{u})).map F)
      (base ≫ (ihom (Δ[1] : SSet.{u})).map G) :=
    { h := E₀
      h₀ := by
        apply uncurry_injective
        dsimp only [E₀]
        change uncurry (SSet.ι₀ ≫ curry ((α_ (Δ[1] : SSet.{u}) A Δ[1]).inv ≫ (uncurry base ▷ Δ[1]) ≫ H.h)) =
          uncurry (base ≫ (ihom (Δ[1] : SSet.{u})).map F)
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h0 : ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫ (α_ (Δ[1] : SSet.{u}) A Δ[1]).inv ≫
            (uncurry base ▷ Δ[1]) = uncurry base ≫ SSet.ι₀ := by
          apply SSet.hom_ext; intro a; apply ConcreteCategory.hom_ext; rintro ⟨t, x⟩; rfl
        rw [← Category.assoc, ← Category.assoc, Category.assoc ((Δ[1] : SSet.{u}) ◁ SSet.ι₀),
          h0, Category.assoc, H.h₀]
      h₁ := by
        apply uncurry_injective
        dsimp only [E₀]
        change uncurry (SSet.ι₁ ≫ curry ((α_ (Δ[1] : SSet.{u}) A Δ[1]).inv ≫ (uncurry base ▷ Δ[1]) ≫ H.h)) =
          uncurry (base ≫ (ihom (Δ[1] : SSet.{u})).map G)
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h1 : ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫ (α_ (Δ[1] : SSet.{u}) A Δ[1]).inv ≫
            (uncurry base ▷ Δ[1]) = uncurry base ≫ SSet.ι₁ := by
          apply SSet.hom_ext; intro a; apply ConcreteCategory.hom_ext; rintro ⟨t, x⟩; rfl
        rw [← Category.assoc, ← Category.assoc, Category.assoc ((Δ[1] : SSet.{u}) ◁ SSet.ι₁),
          h1, Category.assoc, H.h₁]
      rel := ((SSet.Subcomplex.isInitialBot (X := A)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  have hIsoV : IsIso (homMk (SliceClassification.homEdge H' v)) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff
      (P := (Δ[1] : SSet.{u})) (Q := Y) (homMk (SliceClassification.homEdge H' v))).2 fun t ↦ ?_
    let y : Y _⦋0⦌ := (uncurry base).app (op ⦋0⦌) (t, v)
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 (hH y)
    refine (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (SliceClassification.homEdge H y).edge =
      SSet.yonedaEquiv.symm ((SliceClassification.homEdge H' v).map (evalAtVertex t Y)).edge
    rw [SliceClassification.homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      SliceClassification.homEdge_yoneda]
    change lift (SSet.const y) (𝟙 _) ≫ H.h = (lift (SSet.const v) (𝟙 _) ≫ E₀) ≫ evalAtVertex t Y
    rw [Category.assoc, comp_evalAtVertex]
    dsimp only [E₀]
    rw [uncurry_curry, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · change SSet.const y = lift (SSet.const v) (𝟙 _) ≫
        (lift (SSet.const t) (fst A (Δ[1] : SSet.{u})) ≫ uncurry base)
      rw [← Category.assoc]
      have hLift : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫
          lift (SSet.const t) (fst A (Δ[1] : SSet.{u})) =
          SSet.const (Y := Δ[1] ⊗ A) (t, v) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, SSet.comp_const, SSet.const_comp]; rfl
        · simp only [Category.assoc, lift_snd, SSet.const_comp]; rfl
      rw [hLift, SSet.const_comp]
    · simp
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIsoV
  refine (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  rw [SliceClassification.homEdge_yoneda]
  dsimp only [Edge.mk'_edge, cylinderEdge, H']
  rw [Equiv.symm_apply_apply]

private theorem areHomotopic_of_isEquivalenceCylinder {A C : SSet.{u}} [C.Quasicategory]
    (E : A ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (hE : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder E) :
    AreHomotopic (SSet.ι₀ ≫ E) (SSet.ι₁ ≫ E) := by
  let H : SSet.Homotopy (SSet.ι₀ ≫ E) (SSet.ι₁ ≫ E) :=
    { h := E
      h₀ := rfl
      h₁ := rfl
      rel := ((SSet.Subcomplex.isInitialBot (X := A)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  refine SliceClassification.areHomotopic_of_homotopy H fun v ↦ ?_
  have hv := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff E).1 hE v
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hv
  refine (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  dsimp only [Edge.mk'_edge, cylinderEdge]
  rw [Equiv.symm_apply_apply, SliceClassification.homEdge_yoneda]

private theorem areHomotopic_precomp {A B C : SSet.{u}} [C.Quasicategory]
    (f : A ⟶ B) {g₁ g₂ : B ⟶ C} (h : AreHomotopic g₁ g₂) :
    AreHomotopic (f ≫ g₁) (f ≫ g₂) := by
  obtain ⟨H, h₀, h₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hPre (x : SSet.coherentIso.{u} _⦋0⦌) :
      lift (𝟙 A) (SSet.const x) ≫ (f ▷ SSet.coherentIso.{u}) = f ≫ lift (𝟙 B) (SSet.const x) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder
      ((f ▷ _) ≫ H) ?_ ?_)
  · rw [← Category.assoc, hPre, Category.assoc, h₀]
  · rw [← Category.assoc, hPre, Category.assoc, h₁]

set_option maxHeartbeats 400000 in
/-- **Pushout descent of Cartesian transformations in an `∞`-topos
(HTT Proposition 6.1.3.10(2)).** -/
theorem isInfinityTopos_arrowPushoutDescent {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y)
    (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y)
    (hs : IsPushoutSquare s)
    (hN : IsCartesianEdge (arrowEndpoint Y 1) (squareHorizontal 0 ≫ s))
    (hW : IsCartesianEdge (arrowEndpoint Y 1) (squareVertical 0 ≫ s)) :
    IsCartesianEdge (arrowEndpoint Y 1) (squareHorizontal 1 ≫ s) ∧
      IsCartesianEdge (arrowEndpoint Y 1) (squareVertical 1 ≫ s) := by
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hY
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : C.op.Quasicategory := quasicategory_op
  let : K.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C.op).2 inferInstance
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : Y.Quasicategory := by obtain ⟨M, -, -⟩ := hAdj; exact M.targetQuasicategory
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  change PresheafAmbient.presheaves.{u, u + 1} C ≅ D at e
  have he : IsLeftExact e.inv := by
    let : D.op.Quasicategory := quasicategory_op
    let : (PresheafAmbient.presheaves.{u, u + 1} C).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.inv))
  let L' : D ⟶ Y := e.inv ≫ L
  let R' : Y ⟶ D := R ≫ e.hom
  have hAdj' : IsQuasicategoryLeftAdjoint L' R' :=
    IsQuasicategoryLeftAdjoint.of_endpointIso hAdj e.symm (Iso.refl Y) (by simp [L']) (by simp [R'])
  have hR' : SimplicialMap.IsFullyFaithful R' :=
    SimplicialMap.IsFullyFaithful.comp hR ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1
  have hL' : IsLeftExact L' := he.comp hL
  -- Pushout of the span `s|_{Λ²₀} ≫ R'` in `Fun(Δ¹, D)`.
  let d : (Λ[2, 0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj D :=
    simplicialRightConeDiagram.app _ ≫ horn20RightConeIsoSquare.hom ≫ s ≫
      (ihom (Δ[1] : SSet.{u + 1})).map R'
  obtain ⟨s', hs'base, hs'⟩ := isPushoutSquare_arrow_of_functorSpaces d
  have hs'N : squareHorizontal 0 ≫ s' =
      squareHorizontal 0 ≫ s ≫ (ihom (Δ[1] : SSet.{u + 1})).map R' := by
    rw [← horn20RightCone_topEdge, Category.assoc, Category.assoc]
    exact congrArg (horn₂₀.ι₀₁ ≫ ·) hs'base
  have hs'W : squareVertical 0 ≫ s' =
      squareVertical 0 ≫ s ≫ (ihom (Δ[1] : SSet.{u + 1})).map R' := by
    rw [← horn20RightCone_leftEdge, Category.assoc, Category.assoc]
    exact congrArg (horn₂₀.ι₀₂ ≫ ·) hs'base
  have hR'Lim : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ Y,
      IsLimitDiagram c → IsLimitDiagram (c ≫ R') :=
    fun c hc ↦ hAdj'.isLimitDiagram_comp c hc
  have hN' : IsCartesianEdge (arrowEndpoint D 1) (squareHorizontal 0 ≫ s') := by
    rw [hs'N, ← Category.assoc]
    exact isCartesianEdge_postcomp_of_preservesPullbacks R' hR'Lim _ hN
  have hW' : IsCartesianEdge (arrowEndpoint D 1) (squareVertical 0 ≫ s') := by
    rw [hs'W, ← Category.assoc]
    exact isCartesianEdge_postcomp_of_preservesPullbacks R' hR'Lim _ hW
  obtain ⟨hS', hE'⟩ := functorSpaces_arrowPushoutDescent K s' hs' hN' hW'
  -- Apply `L'` to `s'`.
  let sL := s' ≫ (ihom (Δ[1] : SSet.{u + 1})).map L'
  have hL'Lim : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ D,
      IsLimitDiagram c → IsLimitDiagram (c ≫ L') :=
    fun c hc ↦ hL'.isLimitDiagram_postcomp inferInstance hc
  have hSL : IsCartesianEdge (arrowEndpoint Y 1) (squareHorizontal 1 ≫ sL) := by
    dsimp only [sL]
    rw [← Category.assoc]
    exact isCartesianEdge_postcomp_of_preservesPullbacks L' hL'Lim _ hS'
  have hEL : IsCartesianEdge (arrowEndpoint Y 1) (squareVertical 1 ≫ sL) := by
    dsimp only [sL]
    rw [← Category.assoc]
    exact isCartesianEdge_postcomp_of_preservesPullbacks L' hL'Lim _ hE'
  -- `sL` is a pushout square in `Fun(Δ¹, Y)` because `L'` preserves pushouts.
  have hPushY : ∀ a : (Λ[2, 0] : SSet.{u + 1}) ⟶ Y,
      ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ Y,
        simplicialRightConeDiagram.app _ ≫ c = a ∧ IsColimitDiagram c := by
    let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun a ↦
      small_of_injective (f := fun v : (Λ[2, 0] : SSet.{u + 1}).obj a ↦ SSet.stdSimplex.objEquiv v.val)
        (fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h))
    exact IsLocalizationFunctor.hasColimitsOfShape ⟨R', hAdj', hR'⟩
      (fun a ↦ exists_colimitDiagram_functorSpaces a)
  have hPushD : ∀ a : (Λ[2, 0] : SSet.{u + 1}) ⟶ D,
      ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ D,
        simplicialRightConeDiagram.app _ ≫ c = a ∧ IsColimitDiagram c := by
    let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun a ↦
      small_of_injective (f := fun v : (Λ[2, 0] : SSet.{u + 1}).obj a ↦ SSet.stdSimplex.objEquiv v.val)
        (fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h))
    exact fun a ↦ exists_colimitDiagram_functorSpaces a
  have hsL : IsPushoutSquare sL := by
    obtain ⟨hs'₀, hs'₁⟩ := (isPushoutSquare_arrow_iff hPushD s').1 hs'
    have hEnd (j : Fin 2) : (ihom (Δ[1] : SSet.{u + 1})).map L' ≫ arrowEndpoint Y j =
        arrowEndpoint D j ≫ L' := by
      change (ihom (Δ[1] : SSet.{u + 1})).map L' ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) Y =
        evalAtVertex (stdSimplex.obj₀Equiv.symm j) D ≫ L'
      rw [comp_evalAtVertex, ← Category.id_comp ((ihom (Δ[1] : SSet.{u + 1})).map L'),
        uncurry_natural_right, ← Category.assoc, ← comp_evalAtVertex, Category.id_comp]
    refine (isPushoutSquare_arrow_iff hPushY sL).2 ⟨?_, ?_⟩
    · dsimp only [sL]
      rw [IsPushoutSquare, Category.assoc, hEnd 0, ← Category.assoc, ← Category.assoc]
      exact hAdj'.isColimitDiagram_comp _ hs'₀
    · dsimp only [sL]
      rw [IsPushoutSquare, Category.assoc, hEnd 1, ← Category.assoc, ← Category.assoc]
      exact hAdj'.isColimitDiagram_comp _ hs'₁
  -- Build the counit equivalence cylinder directly on the base horn `Λ[2, 0]`.
  let : D.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj'.op
  let i := simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1})
  let : Mono i := LeanFormalizations.Quasicategories.mono_inl _ _
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let base := i ≫ horn20RightConeIsoSquare.hom ≫ s
  let E₀ : (Λ[2, 0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
    curry ((α_ (Δ[1] : SSet.{u + 1}) _ Δ[1]).inv ≫ (uncurry base ▷ Δ[1]) ≫ η.opCounit.h)
  have hE₀0 : SSet.ι₀ ≫ E₀ = i ≫ horn20RightConeIsoSquare.hom ≫ sL := by
    have hEq : i ≫ horn20RightConeIsoSquare.hom ≫ sL =
        base ≫ (ihom (Δ[1] : SSet.{u + 1})).map (R' ≫ L') := by
      calc
        i ≫ horn20RightConeIsoSquare.hom ≫ sL
          = (simplicialRightConeDiagram.app _ ≫ horn20RightConeIsoSquare.hom ≫ s') ≫
              (ihom (Δ[1] : SSet.{u + 1})).map L' := by
              simp only [i, sL, Category.assoc]
              rfl
        _ = d ≫ (ihom (Δ[1] : SSet.{u + 1})).map L' := by rw [hs'base]
        _ = base ≫ (ihom (Δ[1] : SSet.{u + 1})).map (R' ≫ L') := by
              simp only [d, base, i, Category.assoc, Functor.map_comp]
              rfl
    rw [hEq]
    apply uncurry_injective
    dsimp only [E₀]
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
    have h0 : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₀) ≫ (α_ (Δ[1] : SSet.{u + 1}) _ Δ[1]).inv ≫
        (uncurry base ▷ Δ[1]) = uncurry base ≫ SSet.ι₀ := by
      apply SSet.hom_ext; intro a; apply ConcreteCategory.hom_ext; rintro ⟨t, v⟩
      rfl
    calc
      ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₀) ≫
          (α_ (Δ[1] : SSet.{u + 1}) _ Δ[1]).inv ≫ (uncurry base ▷ Δ[1]) ≫ η.opCounit.h
        = (((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₀) ≫
            (α_ (Δ[1] : SSet.{u + 1}) _ Δ[1]).inv ≫ (uncurry base ▷ Δ[1])) ≫ η.opCounit.h := by
            simp only [Category.assoc]
      _ = uncurry base ≫ SSet.ι₀ ≫ η.opCounit.h := by rw [h0, Category.assoc]
      _ = uncurry base ≫ R' ≫ L' := by rw [η.opCounit.h₀]
  have hE₀1 : SSet.ι₁ ≫ E₀ = base := by
    apply uncurry_injective
    dsimp only [E₀]
    rw [uncurry_natural_left, uncurry_curry]
    have h1 : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₁) ≫ (α_ (Δ[1] : SSet.{u + 1}) _ Δ[1]).inv ≫
        (uncurry base ▷ Δ[1]) = uncurry base ≫ SSet.ι₁ := by
      apply SSet.hom_ext; intro a; apply ConcreteCategory.hom_ext; rintro ⟨t, v⟩
      rfl
    calc
      ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₁) ≫
          (α_ (Δ[1] : SSet.{u + 1}) _ Δ[1]).inv ≫ (uncurry base ▷ Δ[1]) ≫ η.opCounit.h
        = (((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₁) ≫
            (α_ (Δ[1] : SSet.{u + 1}) _ Δ[1]).inv ≫ (uncurry base ▷ Δ[1])) ≫ η.opCounit.h := by
            simp only [Category.assoc]
      _ = uncurry base ≫ SSet.ι₁ ≫ η.opCounit.h := by rw [h1, Category.assoc]
      _ = uncurry base := by rw [η.opCounit.h₁, Category.comp_id]
  have hE₀cyl : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder E₀ := by
    refine isEquivalenceCylinder_arrow_of_homotopy η.opCounit (fun y ↦ ?_) base
    have hpt := η.isEquivalenceCylinder_whisker_opCounit hη hR' (𝟙 Y)
    rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff] at hpt
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 (hpt y)
    refine (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    rw [SliceClassification.homEdge_yoneda]
    dsimp only [Edge.mk'_edge, cylinderEdge]
    rw [Equiv.symm_apply_apply, MonoidalCategory.id_whiskerRight, Category.id_comp]
  obtain ⟨E, hE0, hEbase, hEinv⟩ :=
    LeanFormalizations.Quasicategories.exists_equivalenceCylinder_extension_of_mono
      i (horn20RightConeIsoSquare.hom ≫ sL) E₀ hE₀0
      ((isIso_homMk_iff_nonempty_invStruct _).1 hE₀cyl)
  have hE : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder E :=
    (isIso_homMk_iff_nonempty_invStruct _).2 hEinv
  have hq₁ : IsColimitDiagram (SSet.ι₁ ≫ E) :=
    (colimitDiagram_iff_of_equivalenceCylinder E hE).1 (hE0.symm ▸ hsL)
  have hbase' : i ≫ (SSet.ι₁ ≫ E) = i ≫ (horn20RightConeIsoSquare.hom ≫ s) := by
    rw [← SSet.ι₁_comp_assoc, hEbase, hE₀1]
  have hHomCone : AreHomotopic (horn20RightConeIsoSquare.hom ≫ sL) (SSet.ι₁ ≫ E) :=
    hE0 ▸ areHomotopic_of_isEquivalenceCylinder E hE
  have hHomEdge (v : (Δ[0] : SSet.{u + 1}) ⟶ Λ[2, 0]) :
      AreHomotopic ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          horn20RightConeIsoSquare.hom ≫ sL)
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ (SSet.ι₁ ≫ E)) := by
    have h := areHomotopic_precomp ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) hHomCone
    simpa only [Category.assoc] using h
  let : InnerFibration (arrowEndpoint Y 1) := arrowTarget_innerFibration
  have hBot (t : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y) :
      (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map ((stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          horn20RightConeIsoSquare.hom ≫ t =
        squareHorizontal 1 ≫ t := by
    calc
      (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map ((stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          horn20RightConeIsoSquare.hom ≫ t
        = ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map ((stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
            horn20RightConeIsoSquare.hom) ≫ t := by simp only [Category.assoc]
      _ = squareHorizontal 1 ≫ t := by rw [horn20RightCone_bottomEdge]
  have hRight (t : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y) :
      (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map ((stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          horn20RightConeIsoSquare.hom ≫ t =
        squareVertical 1 ≫ t := by
    calc
      (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map ((stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          horn20RightConeIsoSquare.hom ≫ t
        = ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map ((stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
            horn20RightConeIsoSquare.hom) ≫ t := by simp only [Category.assoc]
      _ = squareVertical 1 ≫ t := by rw [horn20RightCone_rightEdge]
  constructor
  · have h1 := (isCartesianEdge_iff_of_areHomotopic_arrow (hHomEdge (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂))).1
      (by rw [hBot]; exact hSL)
    have h2 := (isCartesianEdge_coneLeg_iff_of_same_base (arrowEndpoint Y 1) hbase' hq₁ hs
      (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂)).1 h1
    rwa [hBot] at h2
  · have h1 := (isCartesianEdge_iff_of_areHomotopic_arrow (hHomEdge (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁))).1
      (by rw [hRight]; exact hEL)
    have h2 := (isCartesianEdge_coneLeg_iff_of_same_base (arrowEndpoint Y 1) hbase' hq₁ hs
      (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁)).1 h1
    rwa [hRight] at h2

private theorem isPullbackSquare_fst_local {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPullbackSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  let w : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry (fst _ _ ≫ e)
  have h : curry (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) = SSet.const (SSet.yonedaEquiv w) := by
    have h₁ : curry (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ w := by
      rw [← curry_natural_left]
      simp
    rw [h₁, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})),
      ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [← uncurry_curry (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e),
    ← isCartesianEdge_arrowTarget_iff_isPullbackSquare, h]
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  exact isPCartesianEdge_const _ _

private theorem isPushoutSquare_op_iff_local {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare σ ↔ IsPullbackSquare (squareOpIso.inv ≫ opFunctor.map σ) := by
  let eC : (C.op).op ≅ C := SSet.opEquivalence.counitIso.app C
  let eSq : (((Δ[1] : SSet.{u}) ⊗ Δ[1]).op).op ≅ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    SSet.opEquivalence.counitIso.app ((Δ[1] : SSet.{u}) ⊗ Δ[1])
  let : C.op.Quasicategory := quasicategory_op
  let : (C.op).op.Quasicategory := quasicategory_op
  rw [isPullbackSquare_iff_isPushoutSquare_op, IsPushoutSquare, IsPushoutSquare,
    ← isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso eC.hom)]
  have hSq : squareOpIso.inv ≫ opFunctor.map (squareOpIso.inv ≫ opFunctor.map σ) ≫ eC.hom = σ := by
    have hNat : opFunctor.map (opFunctor.map σ) ≫ eC.hom = eSq.hom ≫ σ :=
      SSet.opEquivalence.counitIso.hom.naturality σ
    rw [Functor.map_comp, Category.assoc, hNat, ← Category.assoc, ← Category.assoc]
    have hInv : squareOpIso.inv ≫ opFunctor.map squareOpIso.inv ≫ eSq.hom =
        𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) := by
      have hStd : (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso.{u} ⦋1⦌).inv ≫
          (SSet.opEquivalence.counitIso.app (Δ[1] : SSet.{u})).hom = 𝟙 (Δ[1] : SSet.{u}) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
      apply CartesianMonoidalCategory.hom_ext
      · calc
          (squareOpIso.inv ≫ opFunctor.map squareOpIso.inv ≫ eSq.hom) ≫ fst _ _
            = fst _ _ ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv ≫
                opFunctor.map (stdSimplex.opIso.{u} ⦋1⦌).inv ≫
                (SSet.opEquivalence.counitIso.app (Δ[1] : SSet.{u})).hom := by
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
          _ = fst _ _ := by rw [hStd, Category.comp_id]
          _ = 𝟙 _ ≫ fst _ _ := (Category.id_comp _).symm
      · calc
          (squareOpIso.inv ≫ opFunctor.map squareOpIso.inv ≫ eSq.hom) ≫ snd _ _
            = snd _ _ ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv ≫
                opFunctor.map (stdSimplex.opIso.{u} ⦋1⦌).inv ≫
                (SSet.opEquivalence.counitIso.app (Δ[1] : SSet.{u})).hom := by
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
          _ = snd _ _ := by rw [hStd, Category.comp_id]
          _ = 𝟙 _ ≫ snd _ _ := (Category.id_comp _).symm
    rw [Category.assoc squareOpIso.inv, hInv, Category.id_comp]
  rw [Category.assoc, Category.assoc, hSq]

private theorem isPushoutSquare_fst_local {C : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPushoutSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isPushoutSquare_op_iff_local]
  have hEq : squareOpIso.inv ≫ opFunctor.map (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) =
      fst (Δ[1] : SSet.{u}) Δ[1] ≫ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    rfl
  rw [hEq]
  exact isPullbackSquare_fst_local _

private theorem isPushoutSquare_swap_local {C : SSet.{u}} [C.Quasicategory]
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} :
    IsPushoutSquare ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) ↔ IsPushoutSquare σ := by
  let : C.op.Quasicategory := quasicategory_op
  rw [isPushoutSquare_op_iff_local, isPushoutSquare_op_iff_local]
  have hEq : squareOpIso.inv ≫ opFunctor.map ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ squareOpIso.inv ≫ opFunctor.map σ := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    rfl
  rw [hEq]
  exact isPullbackSquare_swap _

/-- **Disjoint binary coproducts in an `∞`-topos (HTT Proposition 6.1.3.19(iii)).**
Given a pushout square `σ : Δ[1] ⊗ Δ[1] ⟶ Y` whose upper-left vertex `(0, 0)` is initial in `Y`,
`σ` is also a pullback square and its bottom and right edges are monomorphisms. -/
theorem isInfinityTopos_hasDisjointCoproducts {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y)
    (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y) (hPush : IsPushoutSquare σ)
    (hInit : LeanFormalizations.Quasicategories.IsInitial Y
      (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))) :
    IsPullbackSquare σ ∧
      (let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
       IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (squareVertical 1 ≫ σ))) ∧
       IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (squareHorizontal 1 ≫ σ)))) := by
  let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
  have hUniv := isInfinityTopos_hasSmallUniversalColimits hY
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun d ↦
    have : IsEmpty ((⊥_ SSet.{u + 1}).obj d) :=
      ⟨fun x ↦ ((initialIsInitial.to ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})).app d x).property⟩
    ⟨PEmpty, ⟨Equiv.equivOfIsEmpty ((⊥_ SSet.{u + 1}).obj d) PEmpty⟩⟩
  have hUnivEmpty : HasUniversalColimitsOfShape (⊥_ SSet.{u + 1}) Y := hUniv (⊥_ SSet.{u + 1})
  have hCartY : IsCartesianFibration (arrowEndpoint Y 1) := hUnivEmpty.1
  have hPushY : ∀ a : (Λ[2, 0] : SSet.{u + 1}) ⟶ Y,
      ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ Y,
        simplicialRightConeDiagram.app _ ≫ c = a ∧ IsColimitDiagram c := by
    obtain ⟨C, hC, L, R, hAdj, hR, -, -⟩ := hY
    let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
      uliftFunctorSelfIso.{u + 1} _
    let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
    let D := (ihom K).obj spaces.{u}
    let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
    let : Y.Quasicategory := by obtain ⟨M, -, -⟩ := hAdj; exact M.targetQuasicategory
    let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
      obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
    change PresheafAmbient.presheaves.{u, u + 1} C ≅ D at e
    have hAdj' : IsQuasicategoryLeftAdjoint (e.inv ≫ L) (R ≫ e.hom) :=
      IsQuasicategoryLeftAdjoint.of_endpointIso hAdj e.symm (Iso.refl Y) (by simp) (by simp)
    have hR' : SimplicialMap.IsFullyFaithful (R ≫ e.hom) :=
      SimplicialMap.IsFullyFaithful.comp hR ((SimplicialFunctor.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1
    let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun a ↦
      small_of_injective (f := fun v : (Λ[2, 0] : SSet.{u + 1}).obj a ↦ SSet.stdSimplex.objEquiv v.val)
        (fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h))
    exact IsLocalizationFunctor.hasColimitsOfShape ⟨R ≫ e.hom, hAdj', hR'⟩
      (fun a ↦ exists_colimitDiagram_functorSpaces a)
  -- Helper proving `IsPullbackSquare τ` and `IsMonomorphism` on `squareVertical 1 ≫ τ`.
  have key (τ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y) (hτPush : IsPushoutSquare τ)
      (hτInit : LeanFormalizations.Quasicategories.IsInitial Y
        (τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))) :
      IsPullbackSquare τ ∧
        IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (squareVertical 1 ≫ τ))) := by
    let p : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶
        (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
      lift (snd _ _ ≫ fst _ _)
        (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ MonomorphismCriteria.squareMin)
    let s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y := curry (p ≫ τ)
    have hs0 : s ≫ arrowEndpoint Y 0 =
        fst (Δ[1] : SSet.{u + 1}) Δ[1] ≫ squareHorizontal 0 ≫ τ := by
      change s ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Y = _
      rw [comp_evalAtVertex]
      dsimp only [s, p]
      rw [uncurry_curry, ← Category.assoc, ← Category.assoc]
      congr 1
    have hs1 : s ≫ arrowEndpoint Y 1 = τ := by
      change s ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Y = _
      rw [comp_evalAtVertex]
      dsimp only [s, p]
      rw [uncurry_curry, ← Category.assoc]
      convert Category.id_comp τ
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro z
      apply Prod.ext
      · rfl
      · apply stdSimplex.ext
        intro j
        change min (1 : Fin 2) _ = _
        exact min_eq_right (Fin.le_last _)
    have hsPush : IsPushoutSquare s := by
      refine (isPushoutSquare_arrow_iff hPushY s).2 ⟨?_, ?_⟩
      · rw [hs0]
        exact isPushoutSquare_fst_local _
      · rw [hs1]
        exact hτPush
    have hN : IsCartesianEdge (arrowEndpoint Y 1) (squareHorizontal 0 ≫ s) := by
      rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
      have heq : uncurry (squareHorizontal 0 ≫ s) =
          snd (Δ[1] : SSet.{u + 1}) Δ[1] ≫ squareHorizontal 0 ≫ τ := by
        dsimp only [s, p]
        rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
        congr 1
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro z
        apply Prod.ext
        · rfl
        · apply stdSimplex.ext
          intro j
          change min _ (0 : Fin 2) = 0
          exact min_eq_right (Fin.zero_le _)
      rw [heq, ← isPullbackSquare_swap]
      have hswap : (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫
          snd (Δ[1] : SSet.{u + 1}) Δ[1] ≫ squareHorizontal 0 ≫ τ =
          fst (Δ[1] : SSet.{u + 1}) Δ[1] ≫ squareHorizontal 0 ≫ τ := by
        rw [← Category.assoc, braiding_hom_snd]
      rw [hswap]
      exact isPullbackSquare_fst_local _
    have hW : IsCartesianEdge (arrowEndpoint Y 1) (squareVertical 0 ≫ s) := by
      have heq : squareVertical 0 ≫ s = minSquare (squareVertical 0 ≫ τ) := by
        apply uncurry_injective
        dsimp only [s, p, minSquare]
        rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
        congr 1
      rw [heq]
      have hMono := isMonomorphism_of_isInitialSource hUnivEmpty
        (Edge.mk' (SSet.yonedaEquiv (squareVertical 0 ≫ τ))) (by
          change LeanFormalizations.Quasicategories.IsInitial Y
            (Y.δ 1 (SSet.yonedaEquiv (squareVertical 0 ≫ τ)))
          rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
            ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
          exact hτInit)
      have hCart := (isMonomorphism_iff_isCartesianEdge_minSquare hCartY _).1 hMono
      simpa only [Edge.mk'_edge, Equiv.symm_apply_apply] using hCart
    obtain ⟨hS, hE⟩ := isInfinityTopos_arrowPushoutDescent hY s hsPush hN hW
    constructor
    · rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare] at hS
      have heq : uncurry (squareHorizontal 1 ≫ s) =
          (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ τ := by
        dsimp only [s, p]
        rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
        congr 1
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro z
        apply Prod.ext
        · rfl
        · apply stdSimplex.ext
          intro j
          change min _ (1 : Fin 2) = _
          exact min_eq_left (Fin.le_last _)
      rw [heq, isPullbackSquare_swap] at hS
      exact hS
    · have heq : squareVertical 1 ≫ s = minSquare (squareVertical 1 ≫ τ) := by
        apply uncurry_injective
        dsimp only [s, p, minSquare]
        rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
        congr 1
      rw [heq] at hE
      refine (isMonomorphism_iff_isCartesianEdge_minSquare hCartY _).2 ?_
      simpa only [Edge.mk'_edge, Equiv.symm_apply_apply] using hE
  obtain ⟨hPb, hMonoV⟩ := key σ hPush hInit
  have hSwapPush : IsPushoutSquare ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ σ) :=
    isPushoutSquare_swap_local.2 hPush
  have hSwapInit : LeanFormalizations.Quasicategories.IsInitial Y
      (((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ σ).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := hInit
  obtain ⟨-, hMonoH⟩ := key ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ σ) hSwapPush hSwapInit
  have hVertSwap : squareVertical 1 ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom =
      squareHorizontal 1 := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [squareVertical, squareHorizontal]
  rw [← Category.assoc, hVertSwap] at hMonoH
  exact ⟨hPb, hMonoV, hMonoH⟩

end InfinityToposDescent

/-! ### Section 3: Effective-epimorphism descent and pushout descent of `k`-truncated morphisms in an `∞`-topos -/

section TruncatedDescent

open HigherToposTheory.DisjointCoproductPullback
open HigherToposTheory.TruncatedCoproductMorphisms

private theorem lift_const_comp_uncurry {A X : SSet.{u}}
    (s : A ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (b : A _⦋0⦌) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const b) ≫ uncurry s =
      arrowVertexEquiv X (s.app (op ⦋0⦌) b) := by
  dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, uncurry']
  have hConst : (SSet.unitHomEquiv _).symm (s.app (op ⦋0⦌) b) =
      (SSet.unitHomEquiv _).symm b ≫ s := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z
    exact (NatTrans.naturality_apply s (SimplexCategory.const n.unop ⦋0⦌ 0).op b).symm
  rw [hConst, uncurry_natural_left, ← Category.assoc]
  congr 1

private theorem yonedaEquiv_δ_comp_eq_app {X : SSet.{u}} (s : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ s) =
      s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i.rev) := by
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

private theorem δ_two_comp_join01_inv :
    stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso.{u} 0 1).hom := by
    rw [← Category.assoc, ← Category.assoc, δ_one_comp_join00_inv,
      simplicialJoinInl_naturality, Category.id_comp, simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso.{u} 0 1).hom := by
    rw [← Category.assoc, ← Category.assoc, δ_zero_comp_join00_inv,
      simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
  fin_cases j
  · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv a) 0) h0
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hm
    exact hm
  · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv a) 0) h1
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hm
    exact hm

private theorem δ_one_comp_join10_inv :
    stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso.{u} 1 0).hom := by
    rw [← Category.assoc, ← Category.assoc, δ_one_comp_join00_inv,
      simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso.{u} 1 0).hom := by
    rw [← Category.assoc, ← Category.assoc, δ_zero_comp_join00_inv,
      simplicialJoinInr_naturality, Category.id_comp, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
  fin_cases j
  · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv a) 0) h0
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hm
    exact hm
  · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv a) 0) h1
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hm
    exact hm

private theorem δ_zero_comp_join10_inv :
    stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 1 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso.{u} 1 0).hom := by
    rw [← Category.assoc, ← Category.assoc, δ_one_comp_join00_inv,
      simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso.{u} 1 0).hom := by
    rw [← Category.assoc, ← Category.assoc, δ_zero_comp_join00_inv,
      simplicialJoinInr_naturality, Category.id_comp, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
  fin_cases j
  · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv a) 0) h0
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hm
    exact hm
  · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv a) 0) h1
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hm
    exact hm

private theorem δ_two_comp_cospanConeTriangle_ι₁₂ :
    stdSimplex.δ (2 : Fin 3) ≫
      LeanFormalizations.Quasicategories.cospanConeTriangle
        (SSet.horn₂₂.ι₁₂ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) =
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) := by
  change (stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) = _
  rw [δ_two_comp_join01_inv, Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

private theorem δ_one_comp_join01_inv :
    stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso.{u} 0 1).hom := by
    rw [← Category.assoc, ← Category.assoc, δ_one_comp_join00_inv,
      simplicialJoinInl_naturality, Category.id_comp, simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso.{u} 0 1).hom := by
    rw [← Category.assoc, ← Category.assoc, δ_zero_comp_join00_inv,
      simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
  fin_cases j
  · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv a) 0) h0
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hm
    exact hm
  · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[2] ↦ (SSet.yonedaEquiv a) 0) h1
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hm
    exact hm

private theorem join00_v₁_comp_cospanConeProductIso :
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)) ≫
      cospanConeProductIso.hom =
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [← Category.assoc, ← δ_two_comp_cospanConeTriangle_ι₁₂, Category.assoc,
    cospanConeProductIso_triangleOne]
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
  · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl

private theorem cechAugmentationEdge_eq_yonedaEquiv_symm {X : SSet.{u}}
    (V : AugmentedSimplicialObjectIn X) :
    cechAugmentationEdge V = SSet.yonedaEquiv.symm (V.app (op ⦋1⦌) augmentationEdge) := by
  rw [cechAugmentationEdge, augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc,
    ← SSet.yonedaEquiv_symm_comp]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hSrc : augmentedSimplicialObjectIndex.{u}.δ 1
      (SSet.yonedaEquiv (cechDegreeZeroInclusion.{u} ≫ simplicialObjectAugmentationIso.hom)) =
      augmentedSimplexVertex 0 := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    change SSet.yonedaEquiv
      (((stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv) ≫
        simplicialJoinBifunctor.map (SSet.const _ ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        simplicialObjectAugmentationIso.hom) = _
    rw [δ_one_comp_join00_inv, simplicialJoinInl_naturality, Category.assoc,
      simplicialObjectAugmentationIso_inl, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    apply ComposableArrows.ext₀
    change (raisedInclusion.obj (((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)))).obj 0)) = _
    rw [nerveOpIso_inv_app]
    rfl
  have hTgt : augmentedSimplicialObjectIndex.{u}.δ 0
      (SSet.yonedaEquiv (cechDegreeZeroInclusion.{u} ≫ simplicialObjectAugmentationIso.hom)) =
      augmentedEmptyVertex := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    change SSet.yonedaEquiv
      (((stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv) ≫
        simplicialJoinBifunctor.map (SSet.const _ ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        simplicialObjectAugmentationIso.hom) = _
    rw [δ_zero_comp_join00_inv, simplicialJoinInr_naturality, Category.id_comp,
      simplicialObjectAugmentationIso_inr]
    rfl
  have hL : (SSet.yonedaEquiv (cechDegreeZeroInclusion.{u} ≫ simplicialObjectAugmentationIso.hom)).left =
      augmentationEdge.left :=
    congrArg (fun x : ComposableArrows _ 0 ↦ x.obj 0) (hSrc.trans augmentationEdge_δ_one.symm)
  have hR : (SSet.yonedaEquiv (cechDegreeZeroInclusion.{u} ≫ simplicialObjectAugmentationIso.hom)).right =
      augmentationEdge.right :=
    congrArg (fun x : ComposableArrows _ 0 ↦ x.obj 0) (hTgt.trans augmentationEdge_δ_zero.symm)
  refine ComposableArrows.ext₁ hL hR ?_
  have hUniq : ∀ {a b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (h : b = augmentationEdge.right)
      (f g : a ⟶ b), f = g := by
    intro a b hb f g
    subst hb
    apply Quiver.Hom.unop_inj
    rcases f.unop with ⟨f''⟩
    rcases g.unop with ⟨g''⟩
    exact congrArg ULift.up (Subsingleton.elim (α := WithInitial.star ⟶ _) f'' g'')
  exact hUniq hR _ _

private theorem δ_one_comp_σ_zero :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl

private theorem δ_zero_comp_σ_zero :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl

private theorem δ_two_comp_σ_zero :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl

private theorem horn₂₂_ι₀₂_comp_ι :
    horn₂₂.ι₀₂ ≫ (horn.{u} (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι = stdSimplex.δ (1 : Fin 3) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl

private theorem horn₂₂_ι₁₂_comp_ι :
    horn₂₂.ι₁₂ ≫ (horn.{u} (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι = stdSimplex.δ (0 : Fin 3) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl

private theorem lastOuterHornFinalEdge_zero_eq :
    LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 0 = horn₂₂.ι₁₂ := by
  apply (cancel_mono (horn.{u} (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι).1
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl

private theorem yonedaEquiv_δ_one_squareVertical_one :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ squareVertical.{u} (1 : Fin 2)) =
      (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) := by
  apply Prod.ext <;> apply stdSimplex.obj₀Equiv.injective <;> rfl

private theorem yonedaEquiv_δ_one_squareHorizontal_one :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ squareHorizontal.{u} (1 : Fin 2)) =
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
  apply Prod.ext <;> apply stdSimplex.obj₀Equiv.injective <;> rfl

private theorem rightConeEdge_comp_horn20RightConeIsoSquare_eq_vertical
    (k : (Λ[2, 0] : SSet.{u}) _⦋0⦌) (hk : stdSimplex.obj₀Equiv k.val = (1 : Fin 3)) :
    ((simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      horn20RightConeIsoSquare.hom = squareVertical 1 := by
  have hkEq : SSet.const k = stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₁ := by
    apply SSet.yonedaEquiv.injective
    apply Subtype.ext
    apply stdSimplex.obj₀Equiv.injective
    rw [SSet.yonedaEquiv_const, hk]
    rfl
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ ((simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        horn20RightConeIsoSquare.hom =
      stdSimplex.δ (1 : Fin 2) ≫ squareVertical 1 := by
    rw [← Category.assoc, ← Category.assoc, δ_one_comp_join00_inv,
      simplicialJoinInl_naturality, Category.assoc, hkEq, Category.assoc]
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ ((simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        horn20RightConeIsoSquare.hom =
      stdSimplex.δ (0 : Fin 2) ≫ squareVertical 1 := by
    rw [← Category.assoc, ← Category.assoc, δ_zero_comp_join00_inv,
      simplicialJoinInr_naturality, Category.id_comp]
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, horn20RightConeIsoSquare_hom_inr]
    apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
    fin_cases j
    · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] ↦
          (SSet.yonedaEquiv (a ≫ fst _ _)) 0) h0
      simp only [Category.assoc, stdSimplex.yonedaEquiv_δ_comp] at hm
      exact hm
    · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] ↦
          (SSet.yonedaEquiv (a ≫ fst _ _)) 0) h1
      simp only [Category.assoc, stdSimplex.yonedaEquiv_δ_comp] at hm
      exact hm
  · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
    fin_cases j
    · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] ↦
          (SSet.yonedaEquiv (a ≫ snd _ _)) 0) h0
      simp only [Category.assoc, stdSimplex.yonedaEquiv_δ_comp] at hm
      exact hm
    · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] ↦
          (SSet.yonedaEquiv (a ≫ snd _ _)) 0) h1
      simp only [Category.assoc, stdSimplex.yonedaEquiv_δ_comp] at hm
      exact hm

private theorem rightConeEdge_comp_horn20RightConeIsoSquare_eq_horizontal
    (k : (Λ[2, 0] : SSet.{u}) _⦋0⦌) (hk : stdSimplex.obj₀Equiv k.val = (2 : Fin 3)) :
    ((simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      horn20RightConeIsoSquare.hom = squareHorizontal 1 := by
  have hkEq : SSet.const k = stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₂ := by
    apply SSet.yonedaEquiv.injective
    apply Subtype.ext
    apply stdSimplex.obj₀Equiv.injective
    rw [SSet.yonedaEquiv_const, hk]
    rfl
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ ((simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        horn20RightConeIsoSquare.hom =
      stdSimplex.δ (1 : Fin 2) ≫ squareHorizontal 1 := by
    rw [← Category.assoc, ← Category.assoc, δ_one_comp_join00_inv,
      simplicialJoinInl_naturality, Category.assoc, hkEq, Category.assoc]
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ ((simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        horn20RightConeIsoSquare.hom =
      stdSimplex.δ (0 : Fin 2) ≫ squareHorizontal 1 := by
    rw [← Category.assoc, ← Category.assoc, δ_zero_comp_join00_inv,
      simplicialJoinInr_naturality, Category.id_comp]
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, horn20RightConeIsoSquare_hom_inr]
    apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
  apply CartesianMonoidalCategory.hom_ext
  · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
    fin_cases j
    · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] ↦
          (SSet.yonedaEquiv (a ≫ fst _ _)) 0) h0
      simp only [Category.assoc, stdSimplex.yonedaEquiv_δ_comp] at hm
      exact hm
    · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] ↦
          (SSet.yonedaEquiv (a ≫ fst _ _)) 0) h1
      simp only [Category.assoc, stdSimplex.yonedaEquiv_δ_comp] at hm
      exact hm
  · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
    fin_cases j
    · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] ↦
          (SSet.yonedaEquiv (a ≫ snd _ _)) 0) h0
      simp only [Category.assoc, stdSimplex.yonedaEquiv_δ_comp] at hm
      exact hm
    · have hm := congrArg (fun a : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] ↦
          (SSet.yonedaEquiv (a ≫ snd _ _)) 0) h1
      simp only [Category.assoc, stdSimplex.yonedaEquiv_δ_comp] at hm
      exact hm

private theorem δ_one_comp_δ_two :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl

private theorem δ_zero_comp_δ_two :
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl

private theorem δ_zero_comp_δ_one :
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl

private theorem isEffectiveEpimorphism_of_pullbackSquare_arrow {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y)
    (s : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y)
    (hs : IsLimitDiagram (arrowCoherentSquare s))
    (hCover : IsEffectiveEpimorphism (Edge.mk' (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 1)))) :
    IsEffectiveEpimorphism (Edge.mk' (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 0))) := by
  let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
  have hPb : IsPullbackSquare (uncurry s) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare s).1
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram s).2 hs)
  let e₀ : Edge
      ((arrowEndpoint Y 0).app (op ⦋0⦌) (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      ((arrowEndpoint Y 0).app (op ⦋0⦌) (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
    Edge.mk (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 0))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
        yonedaEquiv_δ_comp_eq_app]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
        yonedaEquiv_δ_comp_eq_app]; rfl)
  let e₁ : Edge
      ((arrowEndpoint Y 1).app (op ⦋0⦌) (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      ((arrowEndpoint Y 1).app (op ⦋0⦌) (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
    Edge.mk (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 1))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
        yonedaEquiv_δ_comp_eq_app]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
        yonedaEquiv_δ_comp_eq_app]; rfl)
  have hSq : IsSquareWithSides (uncurry s)
      (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      e₀ e₁
      (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
    constructor
    · rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
      exact (lift_const_comp_uncurry s _).symm
    · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 0)) = _
      rw [Equiv.symm_apply_apply]
      change (s ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Y) = _
      rw [comp_evalAtVertex]
    · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 1)) = _
      rw [Equiv.symm_apply_apply]
      change (s ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Y) = _
      rw [comp_evalAtVertex]
    · rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
      exact (lift_const_comp_uncurry s _).symm
  exact (isNConnective_zero_iff e₀).1
    (hY.connectivityAmbient.isNConnective_of_isPullbackSquare
      ((isPullbackSquare_swap _).2 hPb) hSq.swap
      ((isNConnective_zero_iff e₁).2 hCover))

set_option maxHeartbeats 600000 in
private theorem exists_diagonalEdge_of_cartesian {Y : SSet.{u}} [Y.Quasicategory]
    (hCart : IsCartesianFibration (arrowEndpoint Y 1))
    (s : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y)
    (hs : IsLimitDiagram (arrowCoherentSquare s)) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y,
      IsLimitDiagram (arrowCoherentSquare d) ∧
      d ≫ arrowEndpoint Y 0 = s ≫ arrowEndpoint Y 0 ∧
      (∃ a : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y,
        IsLimitDiagram (arrowCoherentSquare a) ∧
        a ≫ arrowEndpoint Y 1 = s ≫ arrowEndpoint Y 0 ∧
        a ≫ arrowEndpoint Y 0 = d ≫ arrowEndpoint Y 1) ∧
      ∀ (k : ℤ) (_ : -1 ≤ k) (i : Fin 2),
        IsTruncatedMorphism k (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) ↔
          IsTruncatedMorphism (k - 1)
            (arrowVertexEdge (d.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
  obtain ⟨g, hgP, hgT, hgC⟩ :=
    HigherToposTheory.TruncatedCoproductMorphisms.exists_pointwiseCartesianLift hCart s s rfl
  let a : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y :=
    g ≫ (ihom (Δ[1] : SSet.{u})).map (arrowEndpoint Y 0)
  have haT : a ≫ arrowEndpoint Y 1 = s ≫ arrowEndpoint Y 0 := by
    dsimp only [a]
    rw [Category.assoc, arrowEndpoint_postcomp (arrowEndpoint Y 0), ← Category.assoc, hgT]
  have haS : a ≫ arrowEndpoint Y 0 = (g ≫ arrowEndpoint ((ihom (Δ[1] : SSet.{u})).obj Y) 0) ≫
      arrowEndpoint Y 0 := by
    dsimp only [a]
    have hEnd0 : (ihom (Δ[1] : SSet.{u})).map (arrowEndpoint Y 0) ≫ arrowEndpoint Y 0 =
        arrowEndpoint ((ihom (Δ[1] : SSet.{u})).obj Y) 0 ≫ arrowEndpoint Y 0 := by
      change (ihom (Δ[1] : SSet.{u})).map (arrowEndpoint Y 0) ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Y =
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) ((ihom (Δ[1] : SSet.{u})).obj Y) ≫
          arrowEndpoint Y 0
      rw [comp_evalAtVertex, ← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map _),
        uncurry_natural_right, ← Category.assoc, ← comp_evalAtVertex, Category.id_comp]
    rw [Category.assoc, hEnd0, ← Category.assoc]
  have haCart : IsLimitDiagram (arrowCoherentSquare a) := by
    rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram,
      isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    have h1 : IsPullbackSquare (uncurry g ≫ arrowEndpoint Y 1) := by
      rw [← uncurry_natural_right, hgP]
      exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare s).1
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram s).2 hs)
    have hSides : ∀ b : Fin 2, IsCartesianEdge (arrowEndpoint Y 1)
        (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm b)) ≫ uncurry g) := by
      intro b
      rw [lift_const_comp_uncurry]
      exact hgC (stdSimplex.obj₀Equiv.symm b)
    have hSrc := isPullbackSquare_source_of_isCartesianEdge_sides hSides h1
    rwa [← uncurry_natural_right] at hSrc
  -- Construct the diagonal `d` together with the retraction `transposeCylinder d ≫ transposeCylinder a ~ 𝟙`.
  let D := (ihom (Δ[1] : SSet.{u})).obj Y
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let F := diagramSquare g
  let sq := arrowCoherentSquare F
  let f := SSet.Edge.mk' (SSet.yonedaEquiv (SSet.transposeCylinder s))
  have hf : SSet.yonedaEquiv.symm f.edge = SSet.transposeCylinder s :=
    (congrArg SSet.yonedaEquiv.symm (SSet.Edge.mk'_edge _)).trans (Equiv.symm_apply_apply _ _)
  have hsq : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ sq =
      cospanDiag f :=
    coherentSquare_cospan F f (by rw [hf, diagramSquare_endpoint, hgP])
      (by rw [hf, diagramSquare_target, hgT])
  have hsqx (x : (Δ[1] : SSet.{u}) _⦋0⦌) : IsLimitDiagram (sq ≫ evalAtVertex x Y) := by
    have he : arrowCoherentSquare (F ≫ (ihom (Δ[1] : SSet.{u})).map (evalAtVertex x Y)) =
        sq ≫ evalAtVertex x Y := by
      simp only [sq, arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]
    rw [← he, diagramSquare_eval]
    exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 (hgC x)
  let v := (simplicialOvercategoryVertexEquiv (cospanDiag f)).symm ⟨sq, hsq⟩
  have hv : IsInfinityLimit (cospanDiag f) v := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact isLimitDiagram_functor_of_pointwise sq hsqx
  obtain ⟨e, he₀, he₁⟩ := IsFinal.exists_hom hv (selfPullbackVertex f)
  let E : (simplicialOvercategory (cospanDiag f)).Edge (selfPullbackVertex f) v :=
    SSet.Edge.mk e he₀ he₁
  let π := simplicialOvercategoryProjection (cospanDiag f)
  let u : (Δ[1] : SSet.{u}) ⟶ D := SSet.yonedaEquiv.symm (E.map π).edge
  let d : (Δ[1] : SSet.{u}) ⟶ D := SSet.transposeCylinder u
  have hd₀ : d ≫ arrowEndpoint Y 0 = s ≫ arrowEndpoint Y 0 := by
    apply diagramPoint_injective
    have hd1 := transpose_at_face d 1
    rw [SSet.transposeCylinder_twice] at hd1
    change stdSimplex.δ (1 : Fin 2) ≫ u = diagramPoint (d ≫ arrowEndpoint Y 0) at hd1
    rw [← hd1]
    change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (E.map π).edge = _
    rw [(E.map π).δ_one_yonedaEquiv_symm, selfPullbackVertex_projection,
      ← f.δ_one_yonedaEquiv_symm, hf, transpose_at_face]
    rfl
  have hd₁ : d ≫ arrowEndpoint Y 1 = a ≫ arrowEndpoint Y 0 := by
    rw [haS]
    apply diagramPoint_injective
    have hd0 := transpose_at_face d 0
    rw [SSet.transposeCylinder_twice] at hd0
    change stdSimplex.δ (0 : Fin 2) ≫ u = diagramPoint (d ≫ arrowEndpoint Y 1) at hd0
    rw [← hd0]
    change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (E.map π).edge = _
    rw [(E.map π).δ_zero_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_comp,
      show SSet.yonedaEquiv.symm v ≫ π =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫ sq from
        coneVertex_projection sq hsq]
    change _ ≫ arrowCoherentSquare (diagramSquare g) = _
    rw [coherentSquare_apex, diagramSquare_endpoint, transpose_at_face, Category.assoc]
    change diagramPoint (g ≫ (ihom Interval).map (arrowEndpoint Y 0) ≫ arrowEndpoint Y 0) = _
    rw [arrowEndpoint_map (arrowEndpoint Y 0) 0, ← Category.assoc]
  -- Show `d` is a pullback square by 2-of-3 in `D = Fun(Δ¹, Y)` using `u ≫ transposeCylinder a ~ 𝟙`.
  have hdCart : IsLimitDiagram (arrowCoherentSquare d) := by
    let : InnerFibration (arrowEndpoint Y 1) := arrowTarget_innerFibration
    rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram,
      isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    have hSwap : uncurry d = (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry u := by
      dsimp only [d, SSet.transposeCylinder]
      rw [uncurry_curry]
    rw [hSwap, isPullbackSquare_swap, ← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    let Q := (simplicialOvercategoryHomEquiv (cospanDiag f) Δ[1] (SSet.yonedaEquiv.symm E.edge)).val
    let v₁ : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 2] : SSet.{u}) := stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₁₂
    let σ : (Δ[2] : SSet.{u}) ⟶ D :=
      (simplicialJoinStdIso 1 0).inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ v₁) ≫ Q
    have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = u := by
      have h1 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) := by
        apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      dsimp only [σ]
      rw [← Category.assoc, h1, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
      change simplicialJoinInl Δ[1] Λ[2, 2] ≫ Q = SSet.yonedaEquiv.symm (E.map π).edge
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact (simplicialOvercategoryProjection_homEquiv (cospanDiag f)
        (SSet.yonedaEquiv.symm E.edge)).symm
    have hFace (i : Fin 2) :
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫ Q =
          (simplicialOvercategoryVertexEquiv (cospanDiag f)
            ((simplicialOvercategory (cospanDiag f)).δ i E.edge)).val := by
      rw [simplicialOvercategoryVertexEquiv_apply_val]
      have hE : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm E.edge =
          SSet.yonedaEquiv.symm ((simplicialOvercategory (cospanDiag f)).δ i E.edge) := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hNat := simplicialOvercategoryHomEquiv_naturality (cospanDiag f) (stdSimplex.δ i)
        (SSet.yonedaEquiv.symm E.edge)
      exact hNat.symm.trans (congrArg (fun x ↦ (simplicialOvercategoryHomEquiv (cospanDiag f) Δ[0] x).val) hE)
    have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
        SSet.const (SSet.yonedaEquiv (diagramPoint (s ≫ arrowEndpoint Y 0))) := by
      dsimp only [σ]
      rw [← Category.assoc, δ_one_comp_join10_inv, Category.assoc, ← Functor.map_comp_assoc,
        prod_comp, Category.comp_id, Category.id_comp]
      have hQ0 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫
          Q = selfPullbackCone f := by
        rw [hFace 1, E.src_eq]
        unfold selfPullbackVertex
        exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (cospanDiag f)).apply_symm_apply _)
      have hLeft : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ v₁) ≫ Q =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₁) ≫ selfPullbackCone f := by
        calc
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ v₁) ≫ Q
            = (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₁) ≫
                simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u}))) ≫ Q := by
                rw [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
          _ = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₁) ≫ selfPullbackCone f := by
                rw [Category.assoc, hQ0]
      rw [hLeft, ← Category.assoc, ← δ_two_comp_cospanConeTriangle_ι₁₂, Category.assoc]
      dsimp only [selfPullbackCone]
      rw [LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc, ← Category.assoc,
        δ_two_comp_σ_zero, SSet.const_comp]
      congr 1
    have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.transposeCylinder a := by
      dsimp only [σ]
      rw [← Category.assoc, δ_zero_comp_join10_inv, Category.assoc, ← Functor.map_comp_assoc,
        prod_comp, Category.comp_id, Category.id_comp]
      have hQ1 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫
          Q = sq := by
        rw [hFace 0, E.tgt_eq]
        exact congrArg Subtype.val ((simplicialOvercategoryVertexEquiv (cospanDiag f)).apply_symm_apply _)
      have hRight : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ v₁) ≫ Q =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₁) ≫ sq := by
        calc
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ v₁) ≫ Q
            = (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₁) ≫
                simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u}))) ≫ Q := by
                rw [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
          _ = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₁) ≫ sq := by
                rw [Category.assoc, hQ1]
      rw [hRight, ← Category.assoc]
      calc
        ((simplicialJoinStdIso.{u} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₁)) ≫ sq
          = ((simplicialJoinStdIso.{u} 0 0).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ v₁) ≫
              cospanConeProductIso.hom) ≫ asCylinder F := by
              dsimp only [sq, arrowCoherentSquare]
              simp only [Category.assoc]
        _ = lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
              asCylinder F := by
              rw [join00_v₁_comp_cospanConeProductIso]
        _ = SSet.transposeCylinder a := by
              rw [cylinder_horizontal 0, diagramSquare_endpoint g 0]
    have hCart0 : IsPCartesianEdge (arrowEndpoint Y 1) (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
      rw [hδ₀, isPCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared,
        isCartesianEdge_arrowTarget_iff_isPullbackSquare]
      dsimp only [SSet.transposeCylinder]
      rw [uncurry_curry, isPullbackSquare_swap, ← isCartesianEdge_arrowTarget_iff_isPullbackSquare,
        isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      exact haCart
    have hCart1 : IsPCartesianEdge (arrowEndpoint Y 1) (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
      rw [hδ₁]
      exact isPCartesianEdge_const (arrowEndpoint Y 1) _
    have hCart2 := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
      (arrowEndpoint Y 1) σ hCart0).2 hCart1
    rwa [hδ₂, isPCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared] at hCart2
  refine ⟨d, hdCart, hd₀, ⟨a, haCart, haT, hd₁.symm⟩, fun k hk i ↦ ?_⟩
  let x := (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)
  let r := evalAtVertex x Y
  let f' := f.map r
  let P := mapOvercategory (cospanDiag_comp f r)
  have hsq' : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (Λ[2, 2] : SSet.{u}) ≫
      (sq ≫ r) = cospanDiag f' := by
    rw [← Category.assoc, hsq, cospanDiag_comp]
  let v' := (simplicialOvercategoryVertexEquiv (cospanDiag f')).symm ⟨sq ≫ r, hsq'⟩
  have hv' : IsInfinityLimit (cospanDiag f') v' := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hsqx x
  have hP₀ : P.app (op ⦋0⦌) (selfPullbackVertex f) = selfPullbackVertex f' := by
    unfold selfPullbackVertex
    rw [mapOvercategory_vertex (cospanDiag_comp f r) (selfPullbackCone f)
      (simplicialJoinInr_selfPullbackCone f) (by
        rw [← Category.assoc]
        exact (congrArg (· ≫ r) (simplicialJoinInr_selfPullbackCone f)).trans (cospanDiag_comp f r))]
    congr 1
    exact Subtype.ext (selfPullbackCone_comp f r)
  have hP₁ : P.app (op ⦋0⦌) v = v' := mapOvercategory_vertex (cospanDiag_comp f r) sq hsq hsq'
  let E' : (simplicialOvercategory (cospanDiag f')).Edge (selfPullbackVertex f') v' :=
    SSet.Edge.mk (E.map P).edge ((E.map P).src_eq.trans hP₀) ((E.map P).tgt_eq.trans hP₁)
  have hFP : SSet.yonedaEquiv.symm f'.edge = arrowVertexEquiv Y (s.app (op ⦋0⦌) x) := by
    rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hf, transpose_at_vertex]
  have hEP : SSet.yonedaEquiv.symm
      (E'.map (simplicialOvercategoryProjection (cospanDiag f'))).edge =
      arrowVertexEquiv Y (d.app (op ⦋0⦌) x) := by
    change SSet.yonedaEquiv.symm
      ((E.map P).map (simplicialOvercategoryProjection (cospanDiag f'))).edge = _
    rw [SSet.Edge.map_edge, SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      ← SSet.yonedaEquiv_symm_comp, Category.assoc, mapOvercategory_projection, ← Category.assoc]
    have hU : SSet.yonedaEquiv.symm E.edge ≫ π = u := by
      change _ = SSet.yonedaEquiv.symm (E.map π).edge
      rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    rw [hU, ← transpose_at_vertex]
    change u ≫ r = SSet.transposeCylinder (SSet.transposeCylinder u) ≫ r
    rw [SSet.transposeCylinder_twice]
  rw [← truncatedEdge_arrowVertex, ← truncatedEdge_arrowVertex, ← hFP, ← hEP,
    truncatedEdge_edge, truncatedEdge_edge]
  exact isTruncatedMorphism_iff_diagonal hk f' hv' E'

/-- **Effective-epimorphism descent of `k`-truncated morphisms in an `∞`-topos
(HTT Proposition 6.2.3.17, scoped locally under `TruncatedSubcategoryLocalMorphisms`).** -/
private theorem isTruncatedMorphism_of_effectiveEpimorphism_pullback {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) (d : ℕ) :
    ∀ (s : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y),
      IsLimitDiagram (arrowCoherentSquare s) →
      IsEffectiveEpimorphism (Edge.mk' (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 1))) →
      (let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
       IsTruncatedMorphism ((d : ℤ) - 2)
         (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) →
      (let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
       IsTruncatedMorphism ((d : ℤ) - 2)
         (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) := by
  induction d with
  | zero =>
    intro s hs hCover hf'
    let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
    have hUniv := isInfinityTopos_hasSmallUniversalColimits hY
    let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := small_simplexCategoryNerve_op
    have hCover' : HasEffectiveCechNerve (s ≫ arrowEndpoint Y 1) := by
      obtain ⟨V, hCech, hRes⟩ := hCover
      refine ⟨V, hCech.1, ⟨rfl, hRes⟩, ?_⟩
      rw [cechAugmentationEdge_eq_yonedaEquiv_symm, hCech.2]
      exact Equiv.symm_apply_apply _ _
    have hIso0 : IsIso (homMk (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) :=
      (isTruncatedMorphism_neg_two_iff_isIso _).1 (by simpa using hf')
    have hIso1 := isIso_of_effectiveEpimorphism_pullback (hUniv _)
      hY.connectivityAmbient.exists_isInfinityColimit s hs hCover' hIso0
    simpa using (isTruncatedMorphism_neg_two_iff_isIso _).2 hIso1
  | succ d ih =>
    intro s hs hCover hf'
    let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
    have hCartY : IsCartesianFibration (arrowEndpoint Y 1) :=
      hY.connectivityAmbient.isCartesianFibration
    obtain ⟨diag, hdiagLim, -, ⟨a, haLim, haT, haS⟩, hTr⟩ :=
      exists_diagonalEdge_of_cartesian hCartY s hs
    have hk : (-1 : ℤ) ≤ ((d + 1 : ℕ) : ℤ) - 2 := by omega
    have hkSub : (((d + 1 : ℕ) : ℤ) - 2) - 1 = (d : ℤ) - 2 := by omega
    have hDiag0 : IsTruncatedMorphism ((d : ℤ) - 2)
        (arrowVertexEdge (diag.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
      rw [← hkSub]
      exact (hTr _ hk 0).1 hf'
    have hCoverX : IsEffectiveEpimorphism (Edge.mk' (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 0))) :=
      isEffectiveEpimorphism_of_pullbackSquare_arrow hY s hs hCover
    have hCoverDiag : IsEffectiveEpimorphism
        (Edge.mk' (SSet.yonedaEquiv (diag ≫ arrowEndpoint Y 1))) := by
      have haCover : IsEffectiveEpimorphism
          (Edge.mk' (SSet.yonedaEquiv (a ≫ arrowEndpoint Y 1))) := by
        rw [haT]; exact hCoverX
      rw [← haS]; exact isEffectiveEpimorphism_of_pullbackSquare_arrow hY a haLim haCover
    have hDiag1 := ih diag hdiagLim hCoverDiag hDiag0
    exact (hTr _ hk 1).2 (by rwa [hkSub])

set_option maxHeartbeats 600000 in
/-- In an `∞`-topos `Y`, given a pushout square `q : Δ¹ ⊗ Δ¹ ⟶ Y`, the canonical morphism
from the binary coproduct of the two intermediate vertices `q(1, 0) ⨿ q(0, 1)` to the pushout
`q(1, 1)` is an effective epimorphism, and comes with a coproduct cocone `c` and witnessing
`2`-simplices for the two summand inclusions. -/
private theorem exists_effectiveEpimorphism_coproduct_to_pushout {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y)
    (q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y) (hq : IsPushoutSquare q) :
    ∃ (c : CoproductShape (ULift.{u + 1} (Fin 2)) ⟶ Y)
      (p : (Δ[1] : SSet.{u + 1}) ⟶ Y)
      (τ : ULift.{u + 1} (Fin 2) → ((Δ[2] : SSet.{u + 1}) ⟶ Y)),
      IsColimitDiagram c ∧
      stdSimplex.δ (1 : Fin 2) ≫ p = simplicialJoinInr _ _ ≫ c ∧
      stdSimplex.δ (0 : Fin 2) ≫ p =
        SSet.const (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)) ∧
      (∀ i : ULift.{u + 1} (Fin 2),
        stdSimplex.δ (2 : Fin 3) ≫ τ i = summand c i ∧
        stdSimplex.δ (0 : Fin 3) ≫ τ i = p ∧
        stdSimplex.δ (1 : Fin 3) ≫ τ i =
          if i.down = 0 then squareVertical 1 ≫ q else squareHorizontal 1 ≫ q) ∧
      IsEffectiveEpimorphism (Edge.mk' (SSet.yonedaEquiv p)) := by
  let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
  let I := ULift.{u + 1} (Fin 2)
  let x₁₁ : Y _⦋0⦌ := q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
  let leg : I → ((Δ[1] : SSet.{u + 1}) ⟶ Y) :=
    fun i ↦ if i.down = 0 then squareVertical 1 ≫ q else squareHorizontal 1 ≫ q
  have hLegTgt (i : I) : stdSimplex.δ (0 : Fin 2) ≫ leg i = SSet.const x₁₁ := by
    dsimp only [leg]
    split_ifs
    · rw [← Category.assoc]
      have hConst : stdSimplex.δ (0 : Fin 2) ≫ squareVertical (1 : Fin 2) =
          SSet.const (Y := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
            (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
        apply CartesianMonoidalCategory.hom_ext <;>
        · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [hConst, SSet.const_comp]
    · rw [← Category.assoc]
      have hConst : stdSimplex.δ (0 : Fin 2) ≫ squareHorizontal (1 : Fin 2) =
          SSet.const (Y := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
            (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
        apply CartesianMonoidalCategory.hom_ext <;>
        · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [hConst, SSet.const_comp]
  obtain ⟨b, hbInr, hbSummand⟩ := exists_cone_of_legs (SSet.const x₁₁) leg hLegTgt
  let d : nerve (Discrete I) ⟶ Y := simplicialJoinInl _ _ ≫ b
  have hSmallI : FunctorToTypes.Small.{u} (nerve (Discrete I)) := by
    intro n
    refine small_of_injective (f := fun f : (nerve (Discrete I)).obj n ↦ (f.obj 0).as.down) ?_
    intro f g hfg
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hf : f.obj 0 = f.obj j := Discrete.ext (Discrete.eq_of_hom (f.map (homOfLE (Fin.zero_le j))))
    have hg : g.obj 0 = g.obj j := Discrete.ext (Discrete.eq_of_hom (g.map (homOfLE (Fin.zero_le j))))
    rw [← hf, ← hg]
    exact Discrete.ext (ULift.ext hfg)
  let : FunctorToTypes.Small.{u} (nerve (Discrete I)) := hSmallI
  obtain ⟨c, hcBase, hcColim⟩ := hY.admitsSmallColimits d
  let vc := (simplicialUndercategoryVertexEquiv d).symm ⟨c, hcBase⟩
  let vb := (simplicialUndercategoryVertexEquiv d).symm ⟨b, rfl⟩
  have hvcInit : LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory d) vc := by
    change IsInfinityColimit d vc
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hcColim
  obtain ⟨e, he₀, he₁⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hvcInit vb
  let E : (simplicialUndercategory d).Edge vc vb := Edge.mk e he₀ he₁
  let π := simplicialUndercategoryProjection d
  let p : (Δ[1] : SSet.{u + 1}) ⟶ Y := SSet.yonedaEquiv.symm (E.map π).edge
  let Q := (simplicialUndercategoryHomEquiv d (Δ[1] : SSet.{u + 1}) (SSet.yonedaEquiv.symm E.edge)).val
  have hQFace (i : Fin 2) :
      simplicialJoinBifunctor.map (𝟙 (nerve (Discrete I)) ×ₘ stdSimplex.δ i) ≫ Q =
        (simplicialUndercategoryVertexEquiv d ((simplicialUndercategory d).δ i E.edge)).val := by
    rw [simplicialUndercategoryVertexEquiv_apply_val]
    have hE : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm E.edge =
        SSet.yonedaEquiv.symm ((simplicialUndercategory d).δ i E.edge) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hNat := simplicialUndercategoryHomEquiv_naturality d (stdSimplex.δ i)
      (SSet.yonedaEquiv.symm E.edge)
    exact hNat.symm.trans (congrArg (fun x ↦ (simplicialUndercategoryHomEquiv d Δ[0] x).val) hE)
  have hQ0 : simplicialJoinBifunctor.map (𝟙 (nerve (Discrete I)) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q = c := by
    rw [hQFace 1, E.src_eq]
    exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv d).apply_symm_apply _)
  have hQ1 : simplicialJoinBifunctor.map (𝟙 (nerve (Discrete I)) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q = b := by
    rw [hQFace 0, E.tgt_eq]
    exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv d).apply_symm_apply _)
  have hQInr : simplicialJoinInr (nerve (Discrete I)) (Δ[1] : SSet.{u + 1}) ≫ Q = p := by
    change simplicialJoinInr _ _ ≫ Q = SSet.yonedaEquiv.symm (E.map π).edge
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact (simplicialUndercategoryProjection_homEquiv d (SSet.yonedaEquiv.symm E.edge)).symm
  have hpSrc : stdSimplex.δ (1 : Fin 2) ≫ p = simplicialJoinInr (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ≫ c := by
    rw [← hQInr, ← Category.assoc, ← simplicialJoinInr_naturality (𝟙 (nerve (Discrete I))),
      Category.assoc, hQ0]
  have hpTgt : stdSimplex.δ (0 : Fin 2) ≫ p = SSet.const x₁₁ := by
    rw [← hQInr, ← Category.assoc, ← simplicialJoinInr_naturality (𝟙 (nerve (Discrete I))),
      Category.assoc, hQ1, hbInr]
  let τ : I → ((Δ[2] : SSet.{u + 1}) ⟶ Y) := fun i ↦
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ Q
  have hτ (i : I) :
      stdSimplex.δ (2 : Fin 3) ≫ τ i = summand c i ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ i = p ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ i = leg i := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [τ]
      rw [← Category.assoc, δ_two_comp_join01_inv, Category.assoc, ← Functor.map_comp_assoc,
        prod_comp, Category.id_comp, Category.comp_id]
      have hFact : simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q =
          simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c := by
        calc
          simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q
            = (simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                simplicialJoinBifunctor.map (𝟙 (nerve (Discrete I)) ×ₘ stdSimplex.δ (1 : Fin 2))) ≫ Q := by
                rw [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
          _ = simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c := by
                rw [Category.assoc, hQ0]
      rw [hFact]
      rfl
    · have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) := by
        apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      dsimp only [τ]
      rw [← Category.assoc, h0, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, hQInr]
    · dsimp only [τ]
      rw [← Category.assoc, δ_one_comp_join01_inv, Category.assoc, ← Functor.map_comp_assoc,
        prod_comp, Category.id_comp, Category.comp_id]
      have hFact : simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q =
          simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ b := by
        calc
          simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q
            = (simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
                simplicialJoinBifunctor.map (𝟙 (nerve (Discrete I)) ×ₘ stdSimplex.δ (0 : Fin 2))) ≫ Q := by
                rw [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
          _ = simplicialJoinBifunctor.map (discreteNerveVertex I i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ b := by
                rw [Category.assoc, hQ1]
      rw [hFact]
      exact hbSummand i
  -- Prove `p` is an effective epimorphism via `isEffectiveEpimorphism_of_injective` and
  -- `IsColimitDiagram.homMk_eq_of_isTruncatedObject` on the pushout square `q`.
  have hpEff : IsEffectiveEpimorphism (Edge.mk' (SSet.yonedaEquiv p)) := by
    let pE : Edge (SSet.yonedaEquiv (simplicialJoinInr (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ≫ c)) x₁₁ :=
      Edge.mk (SSet.yonedaEquiv p)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hpSrc])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hpTgt, SSet.yonedaEquiv_const])
    change IsEffectiveEpimorphism pE
    refine hY.connectivityAmbient.isEffectiveEpimorphism_of_injective pE fun T hT a b hab ↦ ?_
    obtain ⟨aE, rfl⟩ := exists_edge_of_homotopyCategory_hom a
    obtain ⟨bE, rfl⟩ := exists_edge_of_homotopyCategory_hom b
    let qCone : simplicialJoin (Λ[2, 0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ⟶ Y :=
      horn20RightConeIsoSquare.hom ≫ q
    have hApex : colimitConeApex qCone = x₁₁ := by
      change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.hom ≫ q) = _
      have hInr : simplicialJoinInr (Λ[2, 0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          horn20RightConeIsoSquare.hom =
          SSet.const (Y := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
            (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
        apply (cancel_mono squareIsoNerve.hom).1
        rw [Category.assoc, horn20RightConeIsoSquare_hom_inr]
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro z
        apply CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [← Category.assoc, hInr, SSet.const_comp, SSet.yonedaEquiv_const]
    let eApex : HomotopyCategory.mk (colimitConeApex qCone) ≅ HomotopyCategory.mk x₁₁ :=
      eqToIso (congrArg HomotopyCategory.mk hApex)
    obtain ⟨a', ha'⟩ := exists_edge_of_homotopyCategory_hom (eApex.hom ≫ homMk aE)
    obtain ⟨b', hb'⟩ := exists_edge_of_homotopyCategory_hom (eApex.hom ≫ homMk bE)
    suffices hAB : homMk a' = homMk b' by
      rw [ha', hb'] at hAB
      exact (cancel_epi eApex.hom).1 hAB
    refine hq.homMk_eq_of_isTruncatedObject hT fun k ↦ ?_
    have hkVal : (stdSimplex.obj₀Equiv k.val : Fin 3) = 0 ∨
        (stdSimplex.obj₀Equiv k.val : Fin 3) = 1 ∨
        (stdSimplex.obj₀Equiv k.val : Fin 3) = 2 := by
      generalize stdSimplex.obj₀Equiv k.val = j
      fin_cases j <;> simp
    have hLegEq (i : I) (k' : (Λ[2, 0] : SSet.{u + 1}) _⦋0⦌)
        (hKL : SSet.yonedaEquiv.symm (colimitConeLeg qCone k').edge = leg i) :
        homMk (colimitConeLeg qCone k') ≫ homMk a' =
          homMk (colimitConeLeg qCone k') ≫ homMk b' := by
      let cLeg : Edge (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ summand c i))
          (SSet.yonedaEquiv (simplicialJoinInr (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ≫ c)) :=
        Edge.mk (SSet.yonedaEquiv (summand c i))
          (by rw [← stdSimplex.yonedaEquiv_δ_comp])
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, summand_target])
      have hδ112 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      have hLegSrc : stdSimplex.δ (1 : Fin 2) ≫ leg i = stdSimplex.δ (1 : Fin 2) ≫ summand c i := by
        calc
          stdSimplex.δ (1 : Fin 2) ≫ leg i
            = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ i := by rw [(hτ i).2.2]
          _ = (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3)) ≫ τ i := by rw [← Category.assoc]
          _ = (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫ τ i := by rw [hδ112]
          _ = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ τ i := by rw [Category.assoc]
          _ = stdSimplex.δ (1 : Fin 2) ≫ summand c i := by rw [(hτ i).1]
      let lLeg : Edge (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ summand c i)) x₁₁ :=
        Edge.mk (SSet.yonedaEquiv (leg i))
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, hLegSrc])
          (by rw [← stdSimplex.yonedaEquiv_δ_comp, hLegTgt, SSet.yonedaEquiv_const])
      have hTri : homMk cLeg ≫ homMk pE = homMk lLeg := by
        refine HomotopyCategory.homMk_comp_homMk
          { simplex := SSet.yonedaEquiv (τ i)
            d₂ := by
              change Y.δ 2 (SSet.yonedaEquiv (τ i)) = SSet.yonedaEquiv (summand c i)
              rw [← stdSimplex.yonedaEquiv_δ_comp, (hτ i).1]
            d₀ := by
              change Y.δ 0 (SSet.yonedaEquiv (τ i)) = SSet.yonedaEquiv p
              rw [← stdSimplex.yonedaEquiv_δ_comp, (hτ i).2.1]
            d₁ := by
              change Y.δ 1 (SSet.yonedaEquiv (τ i)) = SSet.yonedaEquiv (leg i)
              rw [← stdSimplex.yonedaEquiv_δ_comp, (hτ i).2.2] }
      have hLeg : (colimitConeLeg qCone k').edge = SSet.yonedaEquiv (leg i) := by
        rw [← hKL, Equiv.apply_symm_apply]
      have hSrcEq : qCone.app (op ⦋0⦌) ((simplicialJoinInl (Λ[2, 0] : SSet.{u + 1}) Δ[0]).app (op ⦋0⦌) k') =
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ summand c i) := by
        have h1 := (colimitConeLeg qCone k').src_eq
        rw [hLeg, ← stdSimplex.yonedaEquiv_δ_comp, hLegSrc] at h1
        exact h1.symm
      have hCompApex : homMk (colimitConeLeg qCone k') ≫ eApex.hom =
          eqToHom (congrArg HomotopyCategory.mk hSrcEq) ≫ homMk lLeg := by
        have hGen : ∀ {x₁ x₂ y₁ y₂ : Y _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
            (u : Edge x₁ y₁) (v : Edge x₂ y₂), u.edge = v.edge →
            homMk u ≫ eqToHom (congrArg HomotopyCategory.mk hy) =
              eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk v := by
          rintro x₁ _ y₁ _ rfl rfl u v huv
          simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
          exact congrArg homMk (Edge.ext huv)
        exact hGen hSrcEq hApex (colimitConeLeg qCone k') lLeg hLeg
      change homMk pE ≫ homMk aE = homMk pE ≫ homMk bE at hab
      rw [ha', hb', ← Category.assoc, ← Category.assoc, hCompApex, ← hTri,
        Category.assoc, Category.assoc, Category.assoc, Category.assoc, hab]
    have hLeg1 : ∀ k' : (Λ[2, 0] : SSet.{u + 1}) _⦋0⦌,
        stdSimplex.obj₀Equiv k'.val = (1 : Fin 3) →
        SSet.yonedaEquiv.symm (colimitConeLeg qCone k').edge = leg ⟨0⟩ := by
      intro k' hk'
      rw [colimitConeLeg_edge, Equiv.symm_apply_apply]
      dsimp only [qCone, leg]
      simp only [↓reduceIte]
      calc
        ((simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          simplicialJoinBifunctor.map (SSet.const k' ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) ≫
            horn20RightConeIsoSquare.hom ≫ q
          = (((simplicialJoinStdIso.{u + 1} 0 0).inv ≫
              simplicialJoinBifunctor.map (SSet.const k' ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) ≫
              horn20RightConeIsoSquare.hom) ≫ q := by simp only [Category.assoc]
        _ = squareVertical 1 ≫ q := by
              rw [rightConeEdge_comp_horn20RightConeIsoSquare_eq_vertical k' hk']
    have hLeg2 : ∀ k' : (Λ[2, 0] : SSet.{u + 1}) _⦋0⦌,
        stdSimplex.obj₀Equiv k'.val = (2 : Fin 3) →
        SSet.yonedaEquiv.symm (colimitConeLeg qCone k').edge = leg ⟨1⟩ := by
      intro k' hk'
      rw [colimitConeLeg_edge, Equiv.symm_apply_apply]
      dsimp only [qCone, leg]
      simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      calc
        ((simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          simplicialJoinBifunctor.map (SSet.const k' ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) ≫
            horn20RightConeIsoSquare.hom ≫ q
          = (((simplicialJoinStdIso.{u + 1} 0 0).inv ≫
              simplicialJoinBifunctor.map (SSet.const k' ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))) ≫
              horn20RightConeIsoSquare.hom) ≫ q := by simp only [Category.assoc]
        _ = squareHorizontal 1 ≫ q := by
              rw [rightConeEdge_comp_horn20RightConeIsoSquare_eq_horizontal k' hk']
    rcases hkVal with hk0 | hk1 | hk2
    · let k1 : (Λ[2, 0] : SSet.{u + 1}) _⦋0⦌ :=
        horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
      let e01 : (Λ[2, 0] : SSet.{u + 1}).Edge k k1 :=
        Edge.mk (SSet.yonedaEquiv horn₂₀.ι₀₁)
          (by
            apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective
            rw [hk0]; rfl)
          (by
            apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl)
      have hFact := homMk_map_comp_homMk_colimitConeLeg qCone e01
      rw [← hFact, Category.assoc, Category.assoc]
      congr 1
      exact hLegEq ⟨0⟩ k1 (hLeg1 k1 rfl)
    · exact hLegEq ⟨0⟩ k (hLeg1 k hk1)
    · exact hLegEq ⟨1⟩ k (hLeg2 k hk2)
  exact ⟨c, p, τ, hcColim, hpSrc, hpTgt, hτ, hpEff⟩

set_option maxHeartbeats 600000 in
/-- **Pushout descent of `k`-truncated morphisms in an `∞`-topos (`-2 ≤ k`).**
Given a square `q : Δ¹ ⊗ Δ¹ ⟶ Fun(Δ¹, Y)` whose target and source squares in `Y` are pushouts
and whose north and west edges are Cartesian for `arrowEndpoint Y 1`, if the arrows at `(1, 0)`
and `(0, 1)` are `k`-truncated, then the pushout arrow at `(1, 1)` is `k`-truncated. -/
private theorem isTruncatedMorphism_pushout_of_cartesian {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) {k : ℤ} (hk : -2 ≤ k)
    (q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y)
    (hPushT : IsPushoutSquare (q ≫ arrowEndpoint Y 1))
    (hPushS : IsPushoutSquare (q ≫ arrowEndpoint Y 0))
    (hCartH : IsCartesianEdge (arrowEndpoint Y 1) (squareHorizontal 0 ≫ q))
    (hCartV : IsCartesianEdge (arrowEndpoint Y 1) (squareVertical 0 ≫ q))
    (h10 : let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
      IsTruncatedMorphism k (arrowVertexEdge (q.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0))))
    (h01 : let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
      IsTruncatedMorphism k (arrowVertexEdge (q.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)))) :
    let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
    IsTruncatedMorphism k (arrowVertexEdge (q.app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1))) := by
  let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
  let D := (ihom (Δ[1] : SSet.{u + 1})).obj Y
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : InnerFibration (arrowEndpoint Y 1) := arrowTarget_innerFibration
  have hCartY : IsCartesianFibration (arrowEndpoint Y 1) := hY.connectivityAmbient.isCartesianFibration
  -- By pushout descent in `Y` (HTT 6.1.3.10(2)), south and east edges of `q` are Cartesian.
  have hPushArr : IsPushoutSquare q := by
    rw [IsPushoutSquare]
    have hPushY : ∀ a : (Λ[2, 0] : SSet.{u + 1}) ⟶ Y,
        ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ Y,
          simplicialRightConeDiagram.app _ ≫ c = a ∧ IsColimitDiagram c := by
      let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun a ↦
        small_of_injective (f := fun v : (Λ[2, 0] : SSet.{u + 1}).obj a ↦ SSet.stdSimplex.objEquiv v.val)
          (fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h))
      exact fun a ↦ hY.admitsSmallColimits a
    refine (isColimitDiagram_functorSimplicialSet_iff (K := (Λ[2, 0] : SSet.{u + 1}))
      (horn20RightConeIsoSquare.hom ≫ q) (fun _ ↦ hPushY _)).2 fun x ↦ ?_
    have hx : x = stdSimplex.obj₀Equiv.symm 0 ∨ x = stdSimplex.obj₀Equiv.symm 1 := by
      have hj : stdSimplex.obj₀Equiv x = (0 : Fin 2) ∨ stdSimplex.obj₀Equiv x = (1 : Fin 2) := by
        generalize stdSimplex.obj₀Equiv x = j
        fin_cases j <;> simp
      rcases hj with hj | hj
      · left; exact stdSimplex.obj₀Equiv.injective (hj.trans (Equiv.apply_symm_apply _ _).symm)
      · right; exact stdSimplex.obj₀Equiv.injective (hj.trans (Equiv.apply_symm_apply _ _).symm)
    rcases hx with rfl | rfl
    · rw [Category.assoc]; exact hPushS
    · rw [Category.assoc]; exact hPushT
  obtain ⟨hSouth, hEast⟩ := isInfinityTopos_arrowPushoutDescent hY q hPushArr hCartH hCartV
  -- Effective epimorphism `p : q₁(1,0) ⨿ q₁(0,1) → q₁(1,1)` with coproduct cocone `c` and `2`-simplices `τ`.
  obtain ⟨c, p, τ, hcColim, hpSrc, hpTgt, hτ, hpEff⟩ :=
    exists_effectiveEpimorphism_coproduct_to_pushout hY (q ≫ arrowEndpoint Y 1) hPushT
  let I := ULift.{u + 1} (Fin 2)
  let q11 : D _⦋0⦌ := q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
  have hq11Tgt : SSet.const q11 ≫ arrowEndpoint Y 1 = stdSimplex.δ (0 : Fin 2) ≫ p := by
    rw [hpTgt, SSet.const_comp]
    rfl
  obtain ⟨s, hsTgt, hsProj, hsCart⟩ := hCartY.2 p (SSet.const q11) hq11Tgt
  let w : (Δ[0] : SSet.{u + 1}) ⟶ D := stdSimplex.δ (1 : Fin 2) ≫ s
  have hwProj : w ≫ arrowEndpoint Y 1 = simplicialJoinInr _ _ ≫ c := by
    dsimp only [w]
    rw [Category.assoc, hsProj, hpSrc]
  -- Lift each summand inclusion `summand c i` to a Cartesian edge ending at `w`.
  have hLiftSummand (i : I) : ∃ l : (Δ[1] : SSet.{u + 1}) ⟶ D,
      stdSimplex.δ (0 : Fin 2) ≫ l = w ∧
      l ≫ arrowEndpoint Y 1 = summand c i ∧
      IsCartesianEdge (arrowEndpoint Y 1) l := by
    refine hCartY.2 (summand c i) w ?_
    rw [hwProj, summand_target]
  choose l hlTgt hlProj hlCart using hLiftSummand
  obtain ⟨cp, hcpInr, hcpSummand⟩ := exists_cone_of_legs w l hlTgt
  have hcpT : cp ≫ arrowEndpoint Y 1 = c := by
    refine cone_ext_of_legs (⟨0⟩ : I) _ _ fun i ↦ ?_
    rw [summand_comp, hcpSummand i, hlProj i]
  have hcpCart : IsCartesianTransformation cp :=
    HigherToposTheory.TruncatedCoproductMorphisms.cartesianTransformation_of_summands
      hCartY cp ⟨0⟩ (fun i ↦ by rw [hcpSummand i]; exact hlCart i)
  have hSmallI : FunctorToTypes.Small.{u} (nerve (Discrete I)) := by
    intro n
    refine small_of_injective (f := fun f : (nerve (Discrete I)).obj n ↦ (f.obj 0).as.down) ?_
    intro f g hfg
    refine CategoryTheory.Functor.ext (fun j ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hf : f.obj 0 = f.obj j := Discrete.ext (Discrete.eq_of_hom (f.map (homOfLE (Fin.zero_le j))))
    have hg : g.obj 0 = g.obj j := Discrete.ext (Discrete.eq_of_hom (g.map (homOfLE (Fin.zero_le j))))
    rw [← hf, ← hg]
    exact Discrete.ext (ULift.ext hfg)
  let : FunctorToTypes.Small.{u} (nerve (Discrete I)) := hSmallI
  have hUniv := isInfinityTopos_hasSmallUniversalColimits hY
  have hExistI : ∀ d : nerve (Discrete I) ⟶ Y, ∃ col, IsInfinityColimit d col := fun d ↦ by
    obtain ⟨col, hBase, hCol⟩ := hY.admitsSmallColimits d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨col, hBase⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have hcpS : IsColimitDiagram (cp ≫ arrowEndpoint Y 0) :=
    HigherToposTheory.TruncatedCoproductMorphisms.isColimitDiagram_source
      hExistI (hUniv (nerve (Discrete I))) cp hcpCart (hcpT.symm ▸ hcColim)
  -- Each summand vertex of `cp` is `k`-truncated by comparing Cartesian lifts over `q(1,1)`.
  have hcpSummandTrunc (i : I) :
      IsTruncatedMorphism k (arrowVertexEdge (summandVertex cp i)) := by
    -- Fill `Λ[2, 1]` with `d₂ = l i` and `d₀ = s` over `τ i` (via inner fibration `arrowEndpoint Y 1`).
    let horn1 : (Λ[2, 1] : SSet.{u + 1}) ⟶ D :=
      horn₂₁.isPushout.desc (l i) s (by rw [hlTgt i])
    have hHorn1Sq : CommSq horn1 (horn (2 : ℕ) (1 : Fin 3)).ι (arrowEndpoint Y 1) (τ i) := by
      constructor
      apply horn₂₁.isPushout.hom_ext
      · rw [← Category.assoc, horn₂₁.isPushout.inl_desc, hlProj i, ← Category.assoc]
        have hι : horn₂₁.ι₀₁ ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
        rw [hι, (hτ i).1]
      · rw [← Category.assoc, horn₂₁.isPushout.inr_desc, hsProj, ← Category.assoc]
        have hι : horn₂₁.ι₁₂ ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
        rw [hι, (hτ i).2.1]
    have hLift1 : hHorn1Sq.HasLift :=
      ((innerFibration_iff (arrowEndpoint Y 1)).1 inferInstance
        (horn.{u + 1} 2 (1 : Fin 3)).ι ⟨(1 : Fin 3), by decide, by decide⟩).sq_hasLift hHorn1Sq
    let σ := hLift1.exists_lift.some.l
    have hσ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = l i := by
      have h := hLift1.exists_lift.some.fac_left
      have hι : horn₂₁.ι₀₁ ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (2 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [← hι, Category.assoc, h, horn₂₁.isPushout.inl_desc]
    have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = s := by
      have h := hLift1.exists_lift.some.fac_left
      have hι : horn₂₁.ι₁₂ ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [← hι, Category.assoc, h, horn₂₁.isPushout.inr_desc]
    have hσProj : σ ≫ arrowEndpoint Y 1 = τ i := hLift1.exists_lift.some.fac_right
    let m : (Δ[1] : SSet.{u + 1}) ⟶ D := stdSimplex.δ (1 : Fin 3) ≫ σ
    have hmCart : IsCartesianEdge (arrowEndpoint Y 1) m := by
      rw [isCartesianEdge_iff_shared, ← isPCartesianEdge_iff_shared]
      refine (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
        (arrowEndpoint Y 1) σ ?_).1 ?_
      · rw [hσ₀, isPCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared]; exact hsCart
      · rw [hσ₂, isPCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared]; exact hlCart i
    have hmProj : m ≫ arrowEndpoint Y 1 =
        if i.down = 0 then squareVertical 1 ≫ q ≫ arrowEndpoint Y 1
        else squareHorizontal 1 ≫ q ≫ arrowEndpoint Y 1 := by
      dsimp only [m]
      rw [Category.assoc, hσProj, (hτ i).2.2]
    let si : (Δ[1] : SSet.{u + 1}) ⟶ D :=
      if i.down = 0 then squareVertical 1 ≫ q else squareHorizontal 1 ≫ q
    have hsiCart : IsCartesianEdge (arrowEndpoint Y 1) si := by
      dsimp only [si]; split_ifs; exact hEast; exact hSouth
    have hsiProj : si ≫ arrowEndpoint Y 1 = m ≫ arrowEndpoint Y 1 := by
      rw [hmProj]; dsimp only [si]; split_ifs <;> rw [Category.assoc]
    have hsiTgt : stdSimplex.δ (0 : Fin 2) ≫ si = stdSimplex.δ (0 : Fin 2) ≫ m := by
      have hmTgt : stdSimplex.δ (0 : Fin 2) ≫ m = SSet.const q11 := by
        dsimp only [m]
        rw [← Category.assoc, δ_zero_comp_δ_one, Category.assoc, hσ₀, hsTgt]
      rw [hmTgt]
      dsimp only [si]
      split_ifs
      · rw [← Category.assoc]
        have hConst : stdSimplex.δ (0 : Fin 2) ≫ squareVertical (1 : Fin 2) =
            SSet.const (Y := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
              (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
          apply CartesianMonoidalCategory.hom_ext <;>
          · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        rw [hConst, SSet.const_comp]
      · rw [← Category.assoc]
        have hConst : stdSimplex.δ (0 : Fin 2) ≫ squareHorizontal (1 : Fin 2) =
            SSet.const (Y := (Δ[1] : SSet.{u + 1}) ⊗ Δ[1])
              (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
          apply CartesianMonoidalCategory.hom_ext <;>
          · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        rw [hConst, SSet.const_comp]
    -- Lift `Λ[2, 2]` with `d₀ = si` and `d₁ = m` over `stdSimplex.σ 0 ≫ (si ≫ arrowEndpoint Y 1)`.
    let horn2 : (Λ[2, 2] : SSet.{u + 1}) ⟶ D := horn₂₂.isPushout.desc m si hsiTgt.symm
    let base2 : (Δ[2] : SSet.{u + 1}) ⟶ Y := stdSimplex.σ (0 : Fin 2) ≫ si ≫ arrowEndpoint Y 1
    have hHorn2Sq : CommSq horn2 (horn (0 + 0 + 2) (Fin.last (0 + 0 + 2))).ι
        (arrowEndpoint Y 1) base2 := by
      constructor
      apply horn₂₂.isPushout.hom_ext
      · rw [← Category.assoc, horn₂₂.isPushout.inl_desc, ← hsiProj, ← Category.assoc,
          horn₂₂_ι₀₂_comp_ι]
        dsimp only [base2]
        rw [← Category.assoc, δ_one_comp_σ_zero, Category.id_comp]
      · rw [← Category.assoc, horn₂₂.isPushout.inr_desc, ← Category.assoc, horn₂₂_ι₁₂_comp_ι]
        dsimp only [base2]
        rw [← Category.assoc, δ_zero_comp_σ_zero, Category.id_comp]
    have hFinalEdge : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge 0 ≫ horn2 = si := by
      rw [lastOuterHornFinalEdge_zero_eq, horn₂₂.isPushout.inr_desc]
    have hLift2 : hHorn2Sq.HasLift :=
      (isCartesianEdge_iff_hasLift_lastOuterHorn (arrowEndpoint Y 1) si).1 hsiCart 0 hHorn2Sq hFinalEdge
    let ρ := hLift2.exists_lift.some.l
    have hρ₀ : stdSimplex.δ (0 : Fin 3) ≫ ρ = si := by
      have h := hLift2.exists_lift.some.fac_left
      rw [← horn₂₂_ι₁₂_comp_ι, Category.assoc, h, horn₂₂.isPushout.inr_desc]
    have hρ₁ : stdSimplex.δ (1 : Fin 3) ≫ ρ = m := by
      have h := hLift2.exists_lift.some.fac_left
      rw [← horn₂₂_ι₀₂_comp_ι, Category.assoc, h, horn₂₂.isPushout.inl_desc]
    let hComp : (Δ[1] : SSet.{u + 1}) ⟶ D := stdSimplex.δ (2 : Fin 3) ≫ ρ
    have hhCart : IsCartesianEdge (arrowEndpoint Y 1) hComp := by
      rw [isCartesianEdge_iff_shared, ← isPCartesianEdge_iff_shared]
      refine (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
        (arrowEndpoint Y 1) ρ ?_).2 ?_
      · rw [hρ₀, isPCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared]; exact hsiCart
      · rw [hρ₁, isPCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared]; exact hmCart
    have hSrcEq : hComp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = summandVertex cp i := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ hComp = stdSimplex.δ (1 : Fin 2) ≫ l i := by
        dsimp only [hComp]
        rw [← Category.assoc, δ_one_comp_δ_two, Category.assoc, hρ₁]
        dsimp only [m]
        rw [← Category.assoc, ← δ_one_comp_δ_two, Category.assoc, hσ₂]
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [yonedaEquiv_δ_comp_eq_app, ← hcpSummand i] at h2
      exact h2
    have hTgtTrunc : IsTruncatedMorphism k
        (arrowVertexEdge (hComp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ hComp = stdSimplex.δ (1 : Fin 2) ≫ si := by
        dsimp only [hComp]
        rw [← Category.assoc, δ_zero_comp_δ_two, Category.assoc, hρ₀]
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [yonedaEquiv_δ_comp_eq_app] at h2
      dsimp only [si] at h2
      split_ifs at h2 with hi
      · rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_δ_one_squareVertical_one] at h2
        exact h2.symm ▸ h10
      · rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_δ_one_squareHorizontal_one] at h2
        exact h2.symm ▸ h01
    have hTgtMem : arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ hComp)) ∈
        truncatedEdges Y k := by
      rw [yonedaEquiv_δ_comp_eq_app hComp 0]
      exact (truncatedEdge_arrowVertex k _).2 hTgtTrunc
    have hPb := isPullbackStableArrowClass_truncatedEdges Y k hComp
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram hComp).1 hhCart) hTgtMem
    rw [yonedaEquiv_δ_comp_eq_app hComp 1] at hPb
    have hPb' : IsTruncatedMorphism k
        (arrowVertexEdge (hComp.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
      (truncatedEdge_arrowVertex k _).1 hPb
    rwa [hSrcEq] at hPb'
  -- By HTT Lemma 6.4.4.4 (`isTruncatedMorphism_coproduct`), `w = apexVertex cp` is `k`-truncated!
  have hSmallEmpty : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun a ↦
    have : IsEmpty ((⊥_ SSet.{u + 1}).obj a) :=
      ⟨fun x ↦ ((initialIsInitial.to ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})).app a x).property⟩
    ⟨PEmpty, ⟨Equiv.equivOfIsEmpty ((⊥_ SSet.{u + 1}).obj a) PEmpty⟩⟩
  have hInitial : HasInitialObject Y := by
    let : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := hSmallEmpty
    obtain ⟨c0, _, hc0⟩ := hY.admitsSmallColimits (initial.to Y)
    exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial
      (initialIsInitial (C := SSet.{u + 1})) c0).1 hc0⟩
  have hPushouts : AdmitsPushouts Y := by
    let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun a ↦
      small_of_injective (f := fun v : (Λ[2, 0] : SSet.{u + 1}).obj a ↦ SSet.stdSimplex.objEquiv v.val)
        (fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h))
    exact fun a ↦ hY.admitsSmallColimits a
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := hSmallEmpty
  have hDisj : HasDisjointCoproducts Y := by
    intro σ hInit hPush
    have hUL : upperLeftCorner σ =
        σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
      dsimp only [upperLeftCorner]
      rw [SSet.yonedaEquiv_comp]
      congr 1
      apply Prod.ext <;> apply stdSimplex.obj₀Equiv.injective <;> rfl
    exact (isInfinityTopos_hasDisjointCoproducts hY σ hPush (hUL ▸ hInit)).1
  have hwTrunc : IsTruncatedMorphism k (arrowVertexEdge (apexVertex cp)) :=
    HigherToposTheory.TruncatedCoproductMorphisms.isTruncatedMorphism_coproduct
      hExistI hInitial hPushouts (hUniv (⊥_ SSet.{u + 1})) (hUniv (nerve (Discrete I)))
      hDisj hk cp hcpS (hcpT.symm ▸ hcColim) hcpSummandTrunc
  -- Finally, descend `k`-truncation along the effective epimorphism `p` via `s : w → q11`!
  have hs0 : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = apexVertex cp := by
    have h := congrArg SSet.yonedaEquiv hcpInr
    change s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev 1)) = _
    rw [← yonedaEquiv_δ_comp_eq_app s 1]
    exact h.symm
  have hs1 : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = q11 := by
    have h := congrArg SSet.yonedaEquiv hsTgt
    change s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev 0)) = _
    rw [← yonedaEquiv_δ_comp_eq_app s 0, h, SSet.yonedaEquiv_const]
  have hDeg : (((k + 2).toNat : ℤ) - 2) = k := by omega
  have hDesc := isTruncatedMorphism_of_effectiveEpimorphism_pullback hY (k + 2).toNat s
    ((isCartesianEdge_arrowTarget_iff_isLimitDiagram s).1 hsCart)
    (by rw [hsProj]; exact hpEff)
    (by rwa [hDeg, hs0])
  rwa [hDeg, hs1] at hDesc

end TruncatedDescent

/-! ### Section 4: Truncation base-change equivalence (HTT Lemma 7.2.1.13) -/

section TruncationBaseChange

private theorem isIso_toKanHomotopyCategory_of_isIso_toSimplicialGeometric
    {A B : SSet.{u}} (m : A ⟶ B)
    (hm : IsIso (toSimplicialGeometricHomotopyCategory.map m)) :
    IsIso (toKanHomotopyCategory.map m) := by
  let L := Localization.lift toKanHomotopyCategory.{u}
    (fun _ _ f hf ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf)
    toSimplicialGeometricHomotopyCategory.{u}
  let e : toSimplicialGeometricHomotopyCategory.{u} ⋙ L ≅ toKanHomotopyCategory.{u} :=
    Localization.fac toKanHomotopyCategory.{u}
      (fun _ _ f hf ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf)
      toSimplicialGeometricHomotopyCategory.{u}
  have hNat : L.map (toSimplicialGeometricHomotopyCategory.map m) ≫ e.hom.app B =
      e.hom.app A ≫ toKanHomotopyCategory.map m := e.hom.naturality m
  have hL : IsIso (L.map (toSimplicialGeometricHomotopyCategory.map m)) := inferInstance
  have hComp : IsIso (e.hom.app A ≫ toKanHomotopyCategory.map m) := by
    rw [← hNat]
    infer_instance
  exact IsIso.of_isIso_comp_left (e.hom.app A) (toKanHomotopyCategory.map m)

private theorem isIso_rightMappingSpacePostcompose_op_of_isIso_nativePrecomposition
    {C : SSet.{u}} [C.Quasicategory] {a b z : C _⦋0⦌} (e : Edge a b)
    (h : IsIso (LocalEquivalences.nativePrecomposition z (SSet.yonedaEquiv.symm e.edge))) :
    let : C.op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
        (SSet.opObjEquiv.symm z) (opEdge e))) := by
  let : C.op.Quasicategory := quasicategory_op
  let Q := toSimplicialGeometricHomotopyCategory.{u}
  let H := SimplicialGeometricHomotopyCategory.{u}
  let z' := SSet.opObjEquiv.symm z
  let m := LeanFormalizations.Quasicategories.rightMappingSpacePostcompose z' (opEdge e)
  have hφ : IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
      (SimplicialMap.homotopyEnrichmentVertex C z)) := by
    have aux (f : (Δ[1] : SSet.{u}) ⟶ C) {a' b' : C _⦋0⦌} (e' : Edge a' b')
        (ha : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a')
        (hb : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b')
        (he : SSet.yonedaEquiv.symm e'.edge = f)
        (hf : IsIso (LocalEquivalences.nativePrecomposition z f)) :
        IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e')
          (SimplicialMap.homotopyEnrichmentVertex C z)) := by
      subst a' b'
      have he' : e' = edgeOfSimplicialMap f := Edge.ext
        ((Equiv.apply_symm_apply _ _).symm.trans (congrArg SSet.yonedaEquiv he))
      subst e'
      have hRaw : homotopyEnrichmentEdge (edgeOfSimplicialMap f) =
          SimplicialMap.homotopyEnrichmentEdge f := by
        rw [homotopyEnrichmentEdge_formula,
          SimplicialMap.homotopyEnrichmentEdge_eq f geometricIntervalPoint]
        have cmp (g : (Δ[1] : SSet.{u}) ⟶ C) (hg : g = f)
            (ha' : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
              f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
            (hb' : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
              f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :
            geometricIntervalEdgePoint g ha' hb' =
              geometricIntervalPoint ≫ homotopyHomMap f rfl rfl := by
          subst g; rfl
        exact cmp _ (Equiv.symm_apply_apply _ _) _ _
      change IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (homotopyEnrichmentEdge (edgeOfSimplicialMap f)))
        (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex C z)))
      rw [hRaw]
      exact (isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight z f).1 hf
    exact aux (SSet.yonedaEquiv.symm e.edge) e (edgeYoneda_source e) (edgeYoneda_target e) rfl h
  have hpost := rightMappingSpaceHomotopyIso_postcompose z' (opEdge e)
  have k := geometricHomOppositeIso_postcompose (c := z) (homotopyEnrichmentEdge (opEdge e))
  rw [geometricHomOppositeIso_edge] at k
  have w : Q.map m ≫ ((rightMappingSpaceHomotopyIso z' _) ≪≫ geometricHomOppositeIso a z).hom =
      ((rightMappingSpaceHomotopyIso z' _) ≪≫ geometricHomOppositeIso b z).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e)
          (SimplicialMap.homotopyEnrichmentVertex C z) := by
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hpost, k]
  have hQm : IsIso (Q.map m) := by
    have : IsIso (Q.map m ≫ ((rightMappingSpaceHomotopyIso z' _) ≪≫ geometricHomOppositeIso a z).hom) := by
      rw [w]; infer_instance
    exact IsIso.of_isIso_comp_right (Q.map m)
      ((rightMappingSpaceHomotopyIso z' _) ≪≫ geometricHomOppositeIso a z).hom
  exact isIso_toKanHomotopyCategory_of_isIso_toSimplicialGeometric m hQm

private theorem isFullyFaithful_of_isFullyFaithful_op {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {F : A ⟶ B}
    (hF : SimplicialMap.IsFullyFaithful (opFunctor.map F)) :
    SimplicialMap.IsFullyFaithful F := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  refine (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory F).2 fun x y ↦ ?_
  have hOp : IsIso (homotopyHomMap (opFunctor.map F)
      (x := SSet.opObjEquiv.symm y) (y := SSet.opObjEquiv.symm x)
      (x' := SSet.opObjEquiv.symm (F.app (op ⦋0⦌) y))
      (y' := SSet.opObjEquiv.symm (F.app (op ⦋0⦌) x)) rfl rfl) :=
    (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory
      (opFunctor.map F)).1 hF (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
  have hNat := geometricHomOppositeIso_naturality F x y
  have hComp : IsIso ((geometricHomOppositeIso x y).hom ≫ homotopyHomMap F rfl rfl) := by
    rw [← hNat]; infer_instance
  exact IsIso.of_isIso_comp_left (geometricHomOppositeIso x y).hom (homotopyHomMap F rfl rfl)

private theorem isSquareWithSides_homMk_comp_eq {C : SSet.{u}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) :
    homMk xa ≫ homMk ac = homMk xb ≫ homMk bc := by
  let d : Edge x c := Edge.mk (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ s))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
          stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [h0, Category.assoc, ← h.left, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact xa.src_eq)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
          stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
        · simp
      rw [h1, Category.assoc, ← h.bottom, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact ac.tgt_eq)
  let t1 : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let t2 : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  have ht1 : homMk xa ≫ homMk ac = homMk d := by
    refine HomotopyCategory.homMk_comp_homMk
      { simplex := SSet.yonedaEquiv (t1 ≫ s)
        d₂ := by
          change C.δ 2 (SSet.yonedaEquiv (t1 ≫ s)) = xa.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h2 : stdSimplex.δ (2 : Fin 3) ≫ t1 =
              lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
            apply CartesianMonoidalCategory.hom_ext <;>
              (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
          rw [h2, ← h.left, Equiv.apply_symm_apply]
        d₀ := by
          change C.δ 0 (SSet.yonedaEquiv (t1 ≫ s)) = ac.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h0 : stdSimplex.δ (0 : Fin 3) ≫ t1 =
              lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
            apply CartesianMonoidalCategory.hom_ext <;>
              (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
          rw [h0, ← h.bottom, Equiv.apply_symm_apply]
        d₁ := by
          change C.δ 1 (SSet.yonedaEquiv (t1 ≫ s)) = d.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h1 : stdSimplex.δ (1 : Fin 3) ≫ t1 =
              lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
            apply CartesianMonoidalCategory.hom_ext <;>
              (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
          rw [h1]; rfl }
  have ht2 : homMk xb ≫ homMk bc = homMk d := by
    refine HomotopyCategory.homMk_comp_homMk
      { simplex := SSet.yonedaEquiv (t2 ≫ s)
        d₂ := by
          change C.δ 2 (SSet.yonedaEquiv (t2 ≫ s)) = xb.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h2 : stdSimplex.δ (2 : Fin 3) ≫ t2 =
              lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) := by
            apply CartesianMonoidalCategory.hom_ext <;>
              (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
          rw [h2, ← h.top, Equiv.apply_symm_apply]
        d₀ := by
          change C.δ 0 (SSet.yonedaEquiv (t2 ≫ s)) = bc.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h0 : stdSimplex.δ (0 : Fin 3) ≫ t2 =
              lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
            apply CartesianMonoidalCategory.hom_ext <;>
              (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
          rw [h0, ← h.right, Equiv.apply_symm_apply]
        d₁ := by
          change C.δ 1 (SSet.yonedaEquiv (t2 ≫ s)) = d.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h1 : stdSimplex.δ (1 : Fin 3) ≫ t2 =
              lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
            apply CartesianMonoidalCategory.hom_ext <;>
              (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl)
          rw [h1]; rfl }
  exact ht1.trans ht2.symm

/-- Right triangle identity in `HomotopyCategory` from the left triangle identity and counit
universality (`SliceClassification.exists_counit`). -/
private theorem right_triangle_of_exists_counit {A X : SSet.{u}} [A.Quasicategory] [X.Quasicategory]
    {l : A ⟶ X} {r : X ⟶ A} (η : AdjunctionUnitTransformation l r)
    (ε : SSet.Homotopy (r ≫ l) (𝟙 X))
    (hηε : ∀ a : A _⦋0⦌, (homMk ((SliceClassification.homEdge η a).map l) ≫
        homMk (SliceClassification.homEdge ε (l.app (op ⦋0⦌) a)) :
      HomotopyCategory.mk (l.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk (l.app (op ⦋0⦌) a)) = 𝟙 _)
    (hε : ∀ (a : A _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
      fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
        ((mapHomotopyCategory l).map g ≫ homMk (SliceClassification.homEdge ε x) :
          HomotopyCategory.mk (l.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x))
    (x : X _⦋0⦌) :
    (homMk (η.component (r.app (op ⦋0⦌) x)) ≫
        homMk ((SliceClassification.homEdge ε x).map r) :
      HomotopyCategory.mk (r.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x)) = 𝟙 _ := by
  apply (hε (r.app (op ⦋0⦌) x) x).1
  have hNatSq := SliceClassification.isSquareWithSides_homotopy ε (SliceClassification.homEdge ε x)
  have hNat : homMk ((SliceClassification.homEdge ε x).map (r ≫ l)) ≫
        homMk (SliceClassification.homEdge ε x) =
      homMk (SliceClassification.homEdge ε ((r ≫ l).app (op ⦋0⦌) x)) ≫
        homMk ((SliceClassification.homEdge ε x).map (𝟙 X)) :=
    isSquareWithSides_homMk_comp_eq hNatSq
  have hMapId : (SliceClassification.homEdge ε x).map (𝟙 X) = SliceClassification.homEdge ε x := by
    apply Edge.ext; rfl
  rw [hMapId] at hNat
  have hComp : (mapHomotopyCategory l).map
      (homMk (η.component (r.app (op ⦋0⦌) x)) ≫
        homMk ((SliceClassification.homEdge ε x).map r)) =
      homMk ((SliceClassification.homEdge η (r.app (op ⦋0⦌) x)).map l) ≫
        homMk ((SliceClassification.homEdge ε x).map (r ≫ l)) := by
    rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
    rfl
  change (mapHomotopyCategory l).map
      (homMk (η.component (r.app (op ⦋0⦌) x)) ≫
        homMk ((SliceClassification.homEdge ε x).map r)) ≫
      homMk (SliceClassification.homEdge ε x) =
    (mapHomotopyCategory l).map (𝟙 (HomotopyCategory.mk (r.app (op ⦋0⦌) x))) ≫
      homMk (SliceClassification.homEdge ε x)
  rw [hComp, Category.assoc, hNat, ← Category.assoc]
  have hTriL : homMk ((SliceClassification.homEdge η (r.app (op ⦋0⦌) x)).map l) ≫
      homMk (SliceClassification.homEdge ε ((r ≫ l).app (op ⦋0⦌) x)) =
      𝟙 (HomotopyCategory.mk ((r ≫ l).app (op ⦋0⦌) x)) := hηε (r.app (op ⦋0⦌) x)
  rw [hTriL, CategoryTheory.Functor.map_id]
  rfl

/-- Generic adjunction mapping-space comparison: for any adjunction `l ⊣ r` with unit `η` and
counit `ε`, if precomposition with `ε_x : l(r(x)) ⟶ x` into `y` is an equivalence in
`KanHomotopyCategory`, then `r : Map(x, y) ⟶ Map(r(x), r(y))` is an equivalence in
`KanHomotopyCategory`. Factored over abstract quasicategories `A, X` to keep elaboration fast. -/
private theorem isIso_rightMappingSpaceMap_of_isIso_counitPostcompose
    {A X : SSet.{u}} [A.Quasicategory] [X.Quasicategory]
    {l : A ⟶ X} {r : X ⟶ A}
    (η : AdjunctionUnitTransformation l r) (hη : η.IsUnit)
    (ε : SSet.Homotopy (r ≫ l) (𝟙 X))
    (hηε : ∀ a : A _⦋0⦌, (homMk ((SliceClassification.homEdge η a).map l) ≫
        homMk (SliceClassification.homEdge ε (l.app (op ⦋0⦌) a)) :
      HomotopyCategory.mk (l.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk (l.app (op ⦋0⦌) a)) = 𝟙 _)
    (hε : ∀ (a : A _⦋0⦌) (x : X _⦋0⦌), Function.Bijective
      fun g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) x) ↦
        ((mapHomotopyCategory l).map g ≫ homMk (SliceClassification.homEdge ε x) :
          HomotopyCategory.mk (l.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk x))
    (x y : X _⦋0⦌)
    (hPostIso : let : X.op.Quasicategory := quasicategory_op
      IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
          (SSet.opObjEquiv.symm y) (opEdge (SliceClassification.homEdge ε x))))) :
    let : X.op.Quasicategory := quasicategory_op
    let : A.op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map r)
        (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x))) := by
  let : X.op.Quasicategory := quasicategory_op
  let : A.op.Quasicategory := quasicategory_op
  let K := toKanHomotopyCategory.{u}
  have hUnitIso : IsIso (K.map (η.mappingSpaceComparison (r.app (op ⦋0⦌) x) y)) :=
    hη (r.app (op ⦋0⦌) x) y
  have hNat := rightMappingSpacePostcompose_naturality_in_homotopyCategory
    (opFunctor.map r) (SSet.opObjEquiv.symm y) (opEdge (SliceClassification.homEdge ε x))
  have hTri := right_triangle_of_exists_counit η ε hηε hε x
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk (η.component (r.app (op ⦋0⦌) x)) ≫ homMk ((SliceClassification.homEdge ε x).map r) =
        homMk (Edge.id (r.app (op ⦋0⦌) x)) by
      rw [HomotopyCategory.homMk_id]; exact hTri)
  let tOp : Edge.CompStruct
      ((opEdge (SliceClassification.homEdge ε x)).map (opFunctor.map r))
      (opEdge (η.component (r.app (op ⦋0⦌) x)))
      (Edge.id (SSet.opObjEquiv.symm (r.app (op ⦋0⦌) x))) :=
    SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm t.simplex)
      (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (2 : Fin 3).rev = 0 from rfl,
        t.d₀]; rfl)
      (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 3).rev = 2 from rfl,
        t.d₂, opEdge_edge])
      (by
        simp only [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 3).rev = 1 from rfl,
          t.d₁, SSet.Edge.id_edge]
        exact (SSet.op_σ (X := A) 0 (SSet.opObjEquiv.symm _)).symm)
  have hCompPost :
      K.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
          (SSet.opObjEquiv.symm (r.app (op ⦋0⦌) y))
          ((opEdge (SliceClassification.homEdge ε x)).map (opFunctor.map r))) ≫
        K.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
          (SSet.opObjEquiv.symm (r.app (op ⦋0⦌) y))
          (opEdge (η.component (r.app (op ⦋0⦌) x)))) = 𝟙 _ :=
    (rightMappingSpacePostcompose_comp_in_homotopyCategory
      (SSet.opObjEquiv.symm (r.app (op ⦋0⦌) y)) tOp).trans
      (rightMappingSpacePostcompose_id_in_homotopyCategory
        (SSet.opObjEquiv.symm (r.app (op ⦋0⦌) y))
        (SSet.opObjEquiv.symm (r.app (op ⦋0⦌) x)))
  have hEq : K.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
        (SSet.opObjEquiv.symm y) (opEdge (SliceClassification.homEdge ε x))) ≫
      K.map (η.mappingSpaceComparison (r.app (op ⦋0⦌) x) y) =
    K.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map r)
        (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) := by
    dsimp only [AdjunctionUnitTransformation.mappingSpaceComparison]
    rw [K.map_comp, ← Category.assoc]
    have h1 := congrArg (· ≫ K.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose
        (SSet.opObjEquiv.symm (r.app (op ⦋0⦌) y))
        (opEdge (η.component (r.app (op ⦋0⦌) x))))) hNat.symm
    exact h1.trans ((Category.assoc _ _ _).trans (by erw [hCompPost, Category.comp_id]; rfl))
  rw [← hEq]
  infer_instance

private theorem isFullyFaithful_sliceRightAdjoint_truncated {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) {U t : Y _⦋0⦌}
    (ht : IsFinal Y t) (ut : Edge U t)
    {m k : ℤ} (_hm : -1 ≤ m) (hkm : k ≤ m)
    (hut : IsNConnective (connectivityDegreeOfInt (m + 1)) ut)
    (r : Y ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y))
    (hrAdj : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)) r)
    (hrTrunc : let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
      let : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      ∀ x : Y _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (r.app (op ⦋0⦌) x)) :
    let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
    let : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    SimplicialMap.IsFullyFaithful (truncatedObjectsMap r k hrTrunc) := by
  let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
  let S := simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  let : S.Quasicategory := quasicategory_simplicialOvercategory _
  let : Y.op.Quasicategory := quasicategory_op
  let : S.op.Quasicategory := quasicategory_op
  let l := simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  let rk := truncatedObjectsMap r k hrTrunc
  let : (truncatedObjects k Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k S : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k Y : SSet.{u + 1}).op.Quasicategory := quasicategory_op
  let : (truncatedObjects k S : SSet.{u + 1}).op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation l r).1 hrAdj
  obtain ⟨ε, hηε, hε⟩ := SliceClassification.exists_counit η hη
  have hCartY : IsCartesianFibration (arrowEndpoint Y 1) :=
    hY.connectivityAmbient.isCartesianFibration
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  have hMapIso (x y : Y _⦋0⦌) (hy : IsTruncatedObject k y) :
      IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map r)
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x))) := by
    obtain ⟨xt, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk x))
    obtain ⟨sq, hsqPb, hsqSides⟩ := SliceClassification.isPullbackSquare_counit U ε hCartY hε ht x ut xt
    have hεConn : IsNConnective (connectivityDegreeOfInt (m + 1)) (SliceClassification.homEdge ε x) :=
      hY.connectivityAmbient.isNConnective_of_isPullbackSquare
        ((isPullbackSquare_swap sq).2 hsqPb) hsqSides.swap hut
    have hPostIso := isIso_rightMappingSpacePostcompose_op_of_isIso_nativePrecomposition
      (SliceClassification.homEdge ε x)
      (hY.connectivityAmbient.isIso_nativePrecomposition (SliceClassification.homEdge ε x)
        hεConn (hy.mono hkm))
    exact isIso_rightMappingSpaceMap_of_isIso_counitPostcompose η hη ε hηε hε x y hPostIso
  -- Transport along the fully faithful full-subcategory inclusions `τ≤k Y ↪ Y` and `τ≤k S ↪ S`.
  apply isFullyFaithful_of_isFullyFaithful_op
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
  intro y' x'
  obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective y'
  obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective x'
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      ((opFunctor.map rk).app (op ⦋0⦌) (SSet.opObjEquiv.symm y))
      ((opFunctor.map rk).app (op ⦋0⦌) (SSet.opObjEquiv.symm x))).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan]
  let iY := (truncatedObjects k Y).ι
  let iS := (truncatedObjects k S).ι
  have hiY : SimplicialMap.IsFullyFaithful (opFunctor.map iY) :=
    fun a b ↦ HigherToposTheory.isIso_op_enrichedMap (isFullyFaithful_fullSubcategory_ι _) a b
  have hiS : SimplicialMap.IsFullyFaithful (opFunctor.map iS) :=
    fun a b ↦ HigherToposTheory.isIso_op_enrichedMap (isFullyFaithful_fullSubcategory_ι _) a b
  have hiYIso : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map iY)
        (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x))) := by
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        ((opFunctor.map iY).app (op ⦋0⦌) (SSet.opObjEquiv.symm y))
        ((opFunctor.map iY).app (op ⦋0⦌) (SSet.opObjEquiv.symm x))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        (opFunctor.map iY)).1 hiY _ _)
  have hiSIso : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map iS)
        ((opFunctor.map rk).app (op ⦋0⦌) (SSet.opObjEquiv.symm y))
        ((opFunctor.map rk).app (op ⦋0⦌) (SSet.opObjEquiv.symm x)))) := by
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        ((opFunctor.map iS).app (op ⦋0⦌) ((opFunctor.map rk).app (op ⦋0⦌) (SSet.opObjEquiv.symm y)))
        ((opFunctor.map iS).app (op ⦋0⦌) ((opFunctor.map rk).app (op ⦋0⦌) (SSet.opObjEquiv.symm x)))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        (opFunctor.map iS)).1 hiS _ _)
  have hSq : opFunctor.map rk ≫ opFunctor.map iS = opFunctor.map iY ≫ opFunctor.map r := by
    rw [← opFunctor.map_comp, ← opFunctor.map_comp, truncatedObjectsMap_ι]
  have hrIso : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map r)
        ((opFunctor.map iY).app (op ⦋0⦌) (SSet.opObjEquiv.symm y))
        ((opFunctor.map iY).app (op ⦋0⦌) (SSet.opObjEquiv.symm x)))) :=
    hMapIso x.val y.val (isTruncatedObject_val y)
  have hCompIso : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map rk ≫ opFunctor.map iS)
        (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x))) := by
    rw [hSq, LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Functor.map_comp]
    infer_instance
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Functor.map_comp] at hCompIso
  exact IsIso.of_isIso_comp_right
    (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map rk)
        (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)))
    (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map iS)
        ((opFunctor.map rk).app (op ⦋0⦌) (SSet.opObjEquiv.symm y))
        ((opFunctor.map rk).app (op ⦋0⦌) (SSet.opObjEquiv.symm x))))

/-- Lifting an isomorphism in `HomotopyCategory C` between two vertices of a full subcategory
`fullSubcategory C P` to an isomorphism in `HomotopyCategory (fullSubcategory C P)`. -/
private theorem nonempty_iso_fullSubcategory_of_iso {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory}
    {a b : (fullSubcategory C P : SSet.{u}) _⦋0⦌}
    (i : HomotopyCategory.mk a.val ≅ HomotopyCategory.mk b.val) :
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) := by
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom i.hom
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom i.inv
  have hRangeEdge : ∀ {x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌} (e : Edge x.val y.val),
      e.edge ∈ (fullSubcategory C P).obj (op ⦋1⦌) := fun {x y} e v ↦ by
    obtain ⟨j, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
    fin_cases j
    · have h0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
        ext k; fin_cases k; rfl
      change P (HomotopyCategory.mk (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge))
      rw [h0]
      change P (HomotopyCategory.mk (C.δ 1 e.edge))
      rw [e.src_eq]
      exact (mem_fullSubcategory_obj_zero P _).1 x.property
    · have h1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
        ext k; fin_cases k; rfl
      change P (HomotopyCategory.mk (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge))
      rw [h1]
      change P (HomotopyCategory.mk (C.δ 0 e.edge))
      rw [e.tgt_eq]
      exact (mem_fullSubcategory_obj_zero P _).1 y.property
  let f' : Edge a b := Edge.mk ⟨f.edge, hRangeEdge f⟩ (Subtype.ext f.src_eq) (Subtype.ext f.tgt_eq)
  let g' : Edge b a := Edge.mk ⟨g.edge, hRangeEdge g⟩ (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)
  have hCompRange : ∀ {x y z : (fullSubcategory C P : SSet.{u}) _⦋0⦌}
      {e₁ : Edge x.val y.val} {e₂ : Edge y.val z.val} {e₃ : Edge x.val z.val}
      (t : Edge.CompStruct e₁ e₂ e₃),
      t.simplex ∈ (fullSubcategory C P).obj (op ⦋2⦌) := fun {x y z e₁ e₂ e₃} t v ↦ by
    obtain ⟨j, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
    fin_cases j
    · have h0 : C.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op t.simplex = x.val := by
        have h1 : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
          ext k; fin_cases k; rfl
        rw [h1, op_comp, Functor.map_comp]
        change C.δ 1 (C.δ 2 t.simplex) = x.val
        have hd₂ : C.δ 2 t.simplex = e₁.edge := t.d₂
        rw [hd₂, e₁.src_eq]
      change P (HomotopyCategory.mk (C.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op t.simplex))
      rw [h0]
      exact (mem_fullSubcategory_obj_zero P _).1 x.property
    · have h1 : C.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op t.simplex = y.val := by
        have h1' : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
          ext k; fin_cases k; rfl
        rw [h1', op_comp, Functor.map_comp]
        change C.δ 0 (C.δ 2 t.simplex) = y.val
        have hd₂ : C.δ 2 t.simplex = e₁.edge := t.d₂
        rw [hd₂, e₁.tgt_eq]
      change P (HomotopyCategory.mk (C.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op t.simplex))
      rw [h1]
      exact (mem_fullSubcategory_obj_zero P _).1 y.property
    · have h2 : C.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op t.simplex = z.val := by
        have h2' : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
          ext k; fin_cases k; rfl
        rw [h2', op_comp, Functor.map_comp]
        change C.δ 0 (C.δ 0 t.simplex) = z.val
        have hd₀ : C.δ 0 t.simplex = e₂.edge := t.d₀
        rw [hd₀, e₂.tgt_eq]
      change P (HomotopyCategory.mk (C.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op t.simplex))
      rw [h2]
      exact (mem_fullSubcategory_obj_zero P _).1 z.property
  obtain ⟨t1⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk f ≫ homMk g = homMk (Edge.id a.val) by
      rw [HomotopyCategory.homMk_id, hf, hg, i.hom_inv_id])
  obtain ⟨t2⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk g ≫ homMk f = homMk (Edge.id b.val) by
      rw [HomotopyCategory.homMk_id, hf, hg, i.inv_hom_id])
  have hfg : homMk f' ≫ homMk g' = 𝟙 (HomotopyCategory.mk a) := by
    rw [← HomotopyCategory.homMk_id]
    refine HomotopyCategory.homMk_comp_homMk
      { simplex := ⟨t1.simplex, hCompRange t1⟩
        d₂ := Subtype.ext (show C.δ 2 t1.simplex = f.edge from t1.d₂)
        d₀ := Subtype.ext (show C.δ 0 t1.simplex = g.edge from t1.d₀)
        d₁ := Subtype.ext (show C.δ 1 t1.simplex = (Edge.id a.val).edge from t1.d₁) }
  have hgf : homMk g' ≫ homMk f' = 𝟙 (HomotopyCategory.mk b) := by
    rw [← HomotopyCategory.homMk_id]
    refine HomotopyCategory.homMk_comp_homMk
      { simplex := ⟨t2.simplex, hCompRange t2⟩
        d₂ := Subtype.ext (show C.δ 2 t2.simplex = g.edge from t2.d₂)
        d₀ := Subtype.ext (show C.δ 0 t2.simplex = f.edge from t2.d₀)
        d₁ := Subtype.ext (show C.δ 1 t2.simplex = (Edge.id b.val).edge from t2.d₁) }
  exact ⟨{ hom := homMk f', inv := homMk g', hom_inv_id := hfg, inv_hom_id := hgf }⟩

set_option maxHeartbeats 600000 in
/-- **HTT Lemma 7.2.1.13 (final-target slice form).** Let `Y` be an `∞`-topos, `t` a final object,
and `U → t` an `(m + 1)`-connective morphism (`-1 ≤ m`). Then for every `-2 ≤ k ≤ m - 1`, the right
adjoint `r : Y ⟶ Y_{/U}` to the slice projection restricts to a categorical equivalence
`τ≤k Y ≃ τ≤k(Y_{/U})`. -/
private theorem categoricalEquivalences_sliceRightAdjoint_truncated {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) {U t : Y _⦋0⦌}
    (ht : IsFinal Y t) (ut : Edge U t)
    {m k : ℤ} (hm : -1 ≤ m) (hk : -2 ≤ k) (hkm : k ≤ m - 1)
    (hut : IsNConnective (connectivityDegreeOfInt (m + 1)) ut)
    (r : Y ⟶ simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y))
    (hrAdj : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)) r)
    (hrTrunc : let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
      let : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      ∀ x : Y _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (r.app (op ⦋0⦌) x)) :
    let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
    let : (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    categoricalEquivalences (truncatedObjectsMap r k hrTrunc) := by
  let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
  let S := simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  let : S.Quasicategory := quasicategory_simplicialOvercategory _
  let l := simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  let rk := truncatedObjectsMap r k hrTrunc
  have hFF : SimplicialMap.IsFullyFaithful rk :=
    isFullyFaithful_sliceRightAdjoint_truncated hY ht ut hm (by omega) hut r hrAdj hrTrunc
  refine categoricalEquivalences_of_isFullyFaithful hFF ⟨fun W ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (HomotopyCategory.objEquiv (X := (truncatedObjects k S : SSet.{u + 1}))).symm.surjective W
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  let : (truncatedObjects k Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k S : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hRkVal : ∀ x : (truncatedObjects k Y : SSet.{u + 1}) _⦋0⦌,
      (rk.app (op ⦋0⦌) x).val = r.app (op ⦋0⦌) x.val := fun x ↦ by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (truncatedObjectsMap_ι r k hrTrunc) (op ⦋0⦌)) x
    exact h
  -- Case 1: `k = -2` (both `w` and `r(t)` are final objects of `S`).
  by_cases hk2 : k = -2
  · subst hk2
    have htTrunc : IsTruncatedObject (-2) t := (isTruncatedObject_neg_two_iff_isFinal t).2 ht
    let tObj : (truncatedObjects (-2) Y : SSet.{u + 1}) _⦋0⦌ :=
      ⟨t, (mem_fullSubcategory_obj_zero _ _).2 htTrunc⟩
    have hwFin : IsFinal S w.val := (isTruncatedObject_neg_two_iff_isFinal w.val).1 (isTruncatedObject_val w)
    have hrtFin : IsFinal S (r.app (op ⦋0⦌) t) :=
      (isTruncatedObject_neg_two_iff_isFinal _).1 (hrTrunc t htTrunc)
    obtain ⟨hwT⟩ := ((SimplicialMap.isHFinal_iff_isFinal w.val).2 hwFin).isTerminal_homotopyCategory
    obtain ⟨hrtT⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hrtFin).isTerminal_homotopyCategory
    exact ⟨HomotopyCategory.mk tObj,
      nonempty_iso_fullSubcategory_of_iso (a := rk.app (op ⦋0⦌) tObj) (b := w)
        (eqToIso (congrArg HomotopyCategory.mk (hRkVal tObj)) ≪≫ hrtT.uniqueUpToIso hwT)⟩
  -- Case 2: `-1 ≤ k ≤ m - 1`.
  have hk1 : -1 ≤ k := by omega
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation l r).1 hrAdj
  obtain ⟨ε, hηε, hε⟩ := SliceClassification.exists_counit η hη
  have hCartY : IsCartesianFibration (arrowEndpoint Y 1) :=
    hY.connectivityAmbient.isCartesianFibration
  have hS : IsInfinityTopos.{u, u + 1} S := isInfinityTopos_simplicialOvercategory hY U
  -- Take a `k`-truncation `τ : l(w) → z` in `Y` via the `(k+1)`-connective / `k`-truncated factorization
  -- of `l(w) → t`.
  obtain ⟨lwt, -⟩ := exists_edge_of_homotopyCategory_hom
    (ht'.from (HomotopyCategory.mk (l.app (op ⦋0⦌) w.val)))
  obtain ⟨z, τ, pz, -, hτConn, hpzTrunc⟩ :=
    hY.exists_connective_truncated_factorization hk lwt
  have hzTrunc : IsTruncatedObject k z := by
    have htTrunc : IsTruncatedObject k t :=
      ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono hk
    exact (isTruncatedObject_source_iff_isTruncatedMorphism htTrunc pz).2 hpzTrunc
  -- Form `u : w → r(z)` in `S` representing `η_w ≫ r(τ)`.
  obtain ⟨u, huEq⟩ := exists_edge_of_homotopyCategory_hom
    (homMk (η.component w.val) ≫ homMk (τ.map r))
  -- `u` is `k`-truncated in `S` since both `w.val` and `r(z)` are `k`-truncated objects of `S`.
  have huTrunc : IsTruncatedMorphism k u :=
    (isTruncatedObject_source_iff_isTruncatedMorphism (hrTrunc z hzTrunc) u).1
      (isTruncatedObject_val w)
  -- `u` is `(k + 1)`-connective in `S` iff `u.map l` is `(k + 1)`-connective in `Y`.
  have huConn : IsNConnective (connectivityDegreeOfInt (k + 1)) u := by
    rw [isNConnective_iff_map_sliceProjection (SSet.const U)
      hY.connectivityAmbient.exists_isInfinityColimit]
    have hDegOfNat : ∀ n : ℕ, connectivityDegreeOfInt (n : ℤ) =
        ((n : WithTop ℕ) : WithBot (WithTop ℕ)) := fun n ↦ rfl
    have hDegEq : connectivityDegreeOfInt (k + 1) =
        (((k + 1).toNat : WithTop ℕ) : WithBot (WithTop ℕ)) := by
      have h1 : k + 1 = ((k + 1).toNat : ℤ) := by omega
      conv_lhs => rw [h1]
      exact hDegOfNat _
    have hDegEq2 : connectivityDegreeOfInt (k + 2) =
        ((((k + 1).toNat + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) := by
      have h2 : k + 2 = (((k + 1).toNat + 1 : ℕ) : ℤ) := by omega
      conv_lhs => rw [h2]
      exact hDegOfNat _
    -- First factor: `(η_w).map l` is `(k + 1)`-connective since `(η_w).map l ≫ ε_{l w} = id`
    -- and `ε_{l w}` is `(m + 1)`-connective, hence `(k + 2)`-connective.
    obtain ⟨lwToT, -⟩ := exists_edge_of_homotopyCategory_hom
      (ht'.from (HomotopyCategory.mk (l.app (op ⦋0⦌) w.val)))
    obtain ⟨sqε, hsqεPb, hsqεSides⟩ :=
      SliceClassification.isPullbackSquare_counit U ε hCartY hε ht (l.app (op ⦋0⦌) w.val) ut lwToT
    have hεConnM : IsNConnective (connectivityDegreeOfInt (m + 1))
        (SliceClassification.homEdge ε (l.app (op ⦋0⦌) w.val)) :=
      hY.connectivityAmbient.isNConnective_of_isPullbackSquare
        ((isPullbackSquare_swap sqε).2 hsqεPb) hsqεSides.swap hut
    have hεConnK2 : IsNConnective (connectivityDegreeOfInt (k + 2))
        (SliceClassification.homEdge ε (l.app (op ⦋0⦌) w.val)) := by
      refine hεConnM.mono ?_
      have h1 : k + 2 = ((k + 2).toNat : ℤ) := by omega
      have h2 : m + 1 = ((m + 1).toNat : ℤ) := by omega
      have hle : (k + 2).toNat ≤ (m + 1).toNat := by omega
      conv_lhs => rw [h1]
      conv_rhs => rw [h2]
      rw [hDegOfNat, hDegOfNat]
      exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hle)
    have hηlConn : IsNConnective (connectivityDegreeOfInt (k + 1)) ((η.component w.val).map l) := by
      rw [hDegEq]
      rw [hDegEq2] at hεConnK2
      have hIdEq : homMk ((η.component w.val).map l) ≫
          homMk (SliceClassification.homEdge ε (l.app (op ⦋0⦌) w.val)) =
          homMk (Edge.id (l.app (op ⦋0⦌) w.val)) := by
        rw [HomotopyCategory.homMk_id]; exact hηε w.val
      exact hY.connectivityAmbient.isNConnective_of_comp_of_succ hIdEq hεConnK2
        (isNConnective_of_isIso _ (by rw [HomotopyCategory.homMk_id]; infer_instance) _)
    -- Second factor: `τ.map (r ≫ l)` is a pullback of `τ` by `isPullbackSquare_counit_naturality`,
    -- hence `(k + 1)`-connective.
    have hrlτConn : IsNConnective (connectivityDegreeOfInt (k + 1)) ((τ.map r).map l) := by
      have hPbNat := SliceClassification.isPullbackSquare_counit_naturality U ε hCartY ⟨t, ht⟩ hε τ
      have hSidesNat := SliceClassification.isSquareWithSides_homotopy ε τ
      have hMapEq : ((τ.map r).map l) = τ.map (r ≫ l) := by apply Edge.ext; rfl
      have hτId : τ.map (𝟙 Y) = τ := by apply Edge.ext; rfl
      rw [hMapEq]
      exact hY.connectivityAmbient.isNConnective_of_isPullbackSquare hPbNat hSidesNat
        (hτId.symm ▸ hτConn)
    -- Compose the two `(k + 1)`-connective factors.
    have huMapEq : homMk ((η.component w.val).map l) ≫ homMk ((τ.map r).map l) = homMk (u.map l) := by
      have h := congrArg (mapHomotopyCategory l).map huEq.symm
      simpa only [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk] using h
    exact hY.connectivityAmbient.isNConnective_comp huMapEq hηlConn hrlτConn
  have huIso : IsIso (homMk u) :=
    hS.connectivityAmbient.isIso_homMk_of_isNConnective_of_isTruncatedMorphism huConn huTrunc
  let zObj : (truncatedObjects k Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨z, (mem_fullSubcategory_obj_zero _ _).2 hzTrunc⟩
  exact ⟨HomotopyCategory.mk zObj,
    nonempty_iso_fullSubcategory_of_iso (a := rk.app (op ⦋0⦌) zObj) (b := w)
      (eqToIso (congrArg HomotopyCategory.mk (hRkVal zObj)) ≪≫ (asIso (homMk u)).symm)⟩

set_option maxHeartbeats 600000 in
/-- **HTT Lemma 7.2.1.13 (general slice-pullback form).** Let `Y` be an `∞`-topos, `-1 ≤ m`,
`-2 ≤ k ≤ m - 1`, and let `τ : Δ¹ ⟶ Y` be an `(m + 1)`-connective morphism (for instance, an
`m`-truncation `X → τ≤m X`). Then any pullback functor
`g : Y_{/τ(1)} ⟶ Y_{/τ(0)}` preserves `k`-truncated objects and restricts to a categorical
equivalence `τ≤k(Y_{/τ(1)}) ≃ τ≤k(Y_{/τ(0)})`. -/
theorem categoricalEquivalences_slicePullback_truncated {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {m k : ℤ} (hm : -1 ≤ m) (hk : -2 ≤ k) (hkm : k ≤ m - 1)
    (τ : (Δ[1] : SSet.{u + 1}) ⟶ Y)
    (hτ : IsNConnective (connectivityDegreeOfInt (m + 1)) (Edge.mk' (SSet.yonedaEquiv τ)))
    (g : simplicialOvercategory (edgeEndpointPoint τ 1) ⟶
      simplicialOvercategory (edgeEndpointPoint τ 0))
    (hg : (slicePullbackCorrespondence τ).IsAssociatedRight g) :
    let : (simplicialOvercategory (edgeEndpointPoint τ 1)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeEndpointPoint τ 0)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ hgTrunc : (∀ x : (simplicialOvercategory (edgeEndpointPoint τ 1)) _⦋0⦌,
        IsTruncatedObject k x → IsTruncatedObject k (g.app (op ⦋0⦌) x)),
      categoricalEquivalences (truncatedObjectsMap g k hgTrunc) := by
  let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
  let y := edgeVertex τ 0
  let z := edgeVertex τ 1
  have hEy0 : edgeEndpointPoint τ 0 = SSet.const y := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have hEy1 : edgeEndpointPoint τ 1 = SSet.const z := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  let Yz := simplicialOvercategory (edgeEndpointPoint τ 1)
  let Yy := simplicialOvercategory (edgeEndpointPoint τ 0)
  let : Yz.Quasicategory := quasicategory_simplicialOvercategory _
  let : Yy.Quasicategory := quasicategory_simplicialOvercategory _
  let hYzIso : Yz ≅ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Y) :=
    eqToIso (congrArg simplicialOvercategory hEy1)
  have hYz : IsInfinityTopos.{u, u + 1} Yz :=
    (isInfinityTopos_simplicialOvercategory hY z).of_categoricalEquivalences
      (categoricalEquivalences.of_isIso hYzIso.inv)
  have hCartY : IsCartesianFibration (arrowEndpoint Y 1) :=
    hY.connectivityAmbient.isCartesianFibration
  -- First, `g` is right adjoint to a left functor `q : Yy ⟶ Yz`, so `g` is left exact and
  -- preserves `k`-truncated objects.
  have hAdjG : ∃ q : Yy ⟶ Yz, IsQuasicategoryLeftAdjoint q g := by
    let M := slicePullbackCorrespondence τ
    have hp : IsCartesianFibration M.projection :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hCartY
    have hc : IsCocartesianFibration M.projection :=
      isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (isCocartesianFibration_arrowEndpoint_one Y)
    let : (simplicialOvercategory τ).Quasicategory := quasicategory_simplicialOvercategory τ
    have ha : categoricalEquivalences (overEdgeToSource τ) := categoricalEquivalences_overEdgeToSource τ
    obtain ⟨s, h1, h2⟩ := exists_homotopyInverse ha
    have hs : categoricalEquivalences s := (categoricalEquivalences_iff_exists_inverse s).2 ⟨_,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h2,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1⟩
    let N := M.rechart (overEdgeToSource τ) (𝟙 Yz) ha (categoricalEquivalences.id_mem _)
    have hf : N.IsAssociatedLeft (overEdgeToTarget τ) :=
      isAssociatedLeft_rechart_of_overEdge τ (𝟙 _) (overEdgeToSource τ) (𝟙 _) ha
        (categoricalEquivalences.id_mem _) (overEdgeToTarget τ) (Category.id_comp _)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    obtain ⟨r₀, hr₀⟩ := N.exists_isAssociatedRight hp
    have hfr₀ : IsQuasicategoryLeftAdjoint (overEdgeToTarget τ) r₀ :=
      ⟨{ toIntervalCorrespondence := N
         sourceQuasicategory := inferInstance
         targetQuasicategory := inferInstance
         cartesian := hp
         cocartesian := hc }, hf, hr₀⟩
    have hr₀g : AreHomotopic (r₀ ≫ overEdgeToSource τ) g := by
      have h := M.areHomotopic_rechart_right hp ha (categoricalEquivalences.id_mem _) hg hr₀
      rwa [Category.id_comp] at h
    refine ⟨s ≫ overEdgeToTarget τ, hfr₀.of_categoricalEquivalences hs
      (categoricalEquivalences.id_mem _) (by simp [AreHomotopic.refl]) ?_⟩
    have hComp1 : AreHomotopic (g ≫ s) (r₀ ≫ overEdgeToSource τ ≫ s) := by
      have h := hr₀g.symm.comp_right s
      simpa only [Category.assoc] using h
    have hComp2 : AreHomotopic (r₀ ≫ overEdgeToSource τ ≫ s) (𝟙 Yz ≫ r₀) := by
      have h := h1.comp_left r₀
      simpa only [Category.comp_id, Category.id_comp] using h
    exact hComp1.trans hComp2
  have hgTrunc : ∀ x : Yz _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (g.app (op ⦋0⦌) x) := by
    obtain ⟨q, hq⟩ := hAdjG
    have hFinYz : AdmitsFiniteColimits Yz.op := IsInfinityTopos.admitsFiniteColimits_op hYz
    have hLexG : IsLeftExact g := (isLeftExact_iff_preservesFiniteLimitDiagrams
      hFinYz g).2 fun _ _ c hc ↦ hq.isLimitDiagram_comp c hc
    intro x hx
    exact hLexG.isTruncatedObject_map
      (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hFinYz K p) k hx
  refine ⟨hgTrunc, ?_⟩
  -- Work inside the `∞`-topos `Yz' = Y_{/z}` at `U' := overcategoryVertex τ` and final `t' := id_z`.
  let Yz' := simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  let : Yz'.Quasicategory := quasicategory_simplicialOvercategory _
  have hYz' : IsInfinityTopos.{u, u + 1} Yz' := isInfinityTopos_simplicialOvercategory hY z
  let τE : Edge y z := Edge.mk (SSet.yonedaEquiv τ)
    (by
      change Y.δ 1 (SSet.yonedaEquiv τ) = edgeVertex τ 0
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← edgeEndpointPoint_zero, hEy0, SSet.yonedaEquiv_const])
    (by
      change Y.δ 0 (SSet.yonedaEquiv τ) = edgeVertex τ 1
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← edgeEndpointPoint_one, hEy1, SSet.yonedaEquiv_const])
  let U' : Yz' _⦋0⦌ := overcategoryVertex τE
  let t' : Yz' _⦋0⦌ := overcategoryVertex (Edge.id z)
  have ht' : IsFinal Yz' t' := isFinal_overcategoryVertex_id z
  obtain ⟨ut', hut'0, hut'1⟩ := ht'.exists_hom U'
  let utE : Edge U' t' := Edge.mk ut' hut'0 hut'1
  have hutE : IsNConnective (connectivityDegreeOfInt (m + 1)) utE := by
    rw [isNConnective_iff_map_sliceProjection (SSet.const z)
      hY.connectivityAmbient.exists_isInfinityColimit,
      isNConnective_map_overcategoryProjection_iff utE]
    exact (isNConnective_iff_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv τ)) (f' := τE) rfl _).1 hτ
  -- Obtain the right adjoint `r' : Yz' ⟶ Yz'_{/U'}` to the projection `l' : Yz'_{/U'} ⟶ Yz'`.
  let S' := simplicialOvercategory (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ Yz')
  let : S'.Quasicategory := quasicategory_simplicialOvercategory _
  let l' := simplicialOvercategoryProjection (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ Yz')
  obtain ⟨r', hr'Adj, -⟩ := exists_rightAdjoint_simplicialOvercategoryProjection
    hYz'.connectivityAmbient.isCartesianFibration ⟨t', ht'⟩ U'
  have hr'Trunc : ∀ x : Yz' _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (r'.app (op ⦋0⦌) x) := by
    have hFinYz' : AdmitsFiniteColimits Yz'.op := IsInfinityTopos.admitsFiniteColimits_op hYz'
    have hLexR' : IsLeftExact r' := (isLeftExact_iff_preservesFiniteLimitDiagrams
      hFinYz' r').2 fun _ _ c hc ↦ hr'Adj.isLimitDiagram_comp c hc
    intro x hx
    exact hLexR'.isTruncatedObject_map
      (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hFinYz' K p) k hx
  have hr'Equiv : categoricalEquivalences (truncatedObjectsMap r' k hr'Trunc) :=
    categoricalEquivalences_sliceRightAdjoint_truncated hYz' ht' utE hm hk hkm hutE r' hr'Adj hr'Trunc
  -- Compare `S' = (Y_{/z})_{/U'}` with `Yy = Y_{/y}` via the trivial Kan fibration
  -- `p : S' ⟶ Y_{/y}` induced by the right fibration `Y_{/z} ⟶ Y`.
  let projZ := simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  have hProjZ_U' : SSet.const U' ≫ projZ = edgeEndpointPoint τ 0 := by
    rw [SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex τE, hEy0]
  let p : S' ⟶ Yy :=
    simplicialOvercategoryPostcomp (SSet.const U') projZ ≫
      eqToHom (congrArg simplicialOvercategory hProjZ_U')
  have hpTriv : trivialKanFibrations p := by
    have h1 := (isRightFibration_simplicialOvercategoryProjection
      (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Y)).trivialKanFibrations_simplicialOvercategoryPostcomp_point
      (SSet.const U')
    exact trivialKanFibrations.comp_mem _ _ h1 (trivialKanFibrations.of_isIso _)
  have hpCat : categoricalEquivalences p :=
    categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms])
  -- Construct `ψ : S' ⟶ simplicialOvercategory τ` with `ψ ≫ overEdgeToSource τ = p`
  -- and `ψ ≫ overEdgeToTarget τ = l' ≫ hYzIso.inv`.
  let : (simplicialOvercategory τ).Quasicategory := quasicategory_simplicialOvercategory τ
  let hJoinAssoc : simplicialJoin S' (Δ[1] : SSet.{u + 1}) ≅
      simplicialJoin (simplicialJoin S' (Δ[0] : SSet.{u + 1})) (Δ[0] : SSet.{u + 1}) :=
    (simplicialJoinBifunctor.mapIso ((Iso.refl S').prod (simplicialJoinStdIso.{u + 1} 0 0).symm)) ≪≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator S' Δ[0] Δ[0]).symm
  let fS' : simplicialJoin S' (Δ[0] : SSet.{u + 1}) ⟶ Yz' :=
    (simplicialOvercategoryHomEquiv (SSet.const U') S' (𝟙 S')).val
  have hfS'_inr : LeanFormalizations.Quasicategories.simplicialJoinInr S' (Δ[0] : SSet.{u + 1}) ≫ fS' =
      SSet.const U' :=
    (simplicialOvercategoryHomEquiv (SSet.const U') S' (𝟙 S')).property
  let gS' : simplicialJoin (simplicialJoin S' (Δ[0] : SSet.{u + 1})) (Δ[0] : SSet.{u + 1}) ⟶ Y :=
    (simplicialOvercategoryHomEquiv (SSet.const z) (simplicialJoin S' (Δ[0] : SSet.{u + 1})) fS').val
  let ψMap : simplicialJoin S' (Δ[1] : SSet.{u + 1}) ⟶ Y := hJoinAssoc.hom ≫ gS'
  have hψBase : LeanFormalizations.Quasicategories.simplicialJoinInr S' (Δ[1] : SSet.{u + 1}) ≫ ψMap = τ := by
    dsimp only [ψMap, hJoinAssoc]
    change (LeanFormalizations.Quasicategories.simplicialJoinInr S' (Δ[1] : SSet.{u + 1}) ≫
      simplicialJoinBifunctor.map (𝟙 S' ×ₘ (simplicialJoinStdIso.{u + 1} 0 0).inv) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator S' Δ[0] Δ[0]).inv) ≫ gS' = τ
    rw [← Category.assoc]
    have h1 : LeanFormalizations.Quasicategories.simplicialJoinInr S' (Δ[1] : SSet.{u + 1}) ≫
        simplicialJoinBifunctor.map (𝟙 S' ×ₘ (simplicialJoinStdIso.{u + 1} 0 0).inv) =
        (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr S' (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) :=
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 S') _
    rw [h1, Category.assoc, Category.assoc,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)]
    have h2 : LeanFormalizations.Quasicategories.simplicialJoinInr S'
          (simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0]) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinAssociator S' Δ[0] Δ[0]).inv =
        simplicialJoinBifunctor.map
          (LeanFormalizations.Quasicategories.simplicialJoinInr S' (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 Δ[0]) := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinAssociator S' Δ[0] Δ[0]).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator S' Δ[0] Δ[0]).symm
    rw [h2]
    have h3 : simplicialJoinBifunctor.map
          (LeanFormalizations.Quasicategories.simplicialJoinInr S' (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 Δ[0]) ≫ gS' =
        (simplicialOvercategoryVertexEquiv (SSet.const z) U').val := by
      have hNat := simplicialOvercategoryHomEquiv_naturality (SSet.const z)
        (LeanFormalizations.Quasicategories.simplicialJoinInr S' (Δ[0] : SSet.{u + 1})) fS'
      rw [hfS'_inr] at hNat
      exact hNat.symm.trans (by
        have hV := simplicialOvercategoryVertexEquiv_apply_val (SSet.const z) U'
        rw [SSet.yonedaEquiv_symm_zero] at hV
        exact hV.symm)
    rw [h3]
    apply SSet.yonedaEquiv.injective
    exact overVertexEdgeStruct_overcategoryVertex τE
  let ψ : S' ⟶ simplicialOvercategory τ := (simplicialOvercategoryHomEquiv τ S').symm ⟨ψMap, hψBase⟩
  have hψSrc : ψ ≫ overEdgeToSource τ = p := by
    apply (simplicialOvercategoryHomEquiv (edgeEndpointPoint τ 0) S').injective
    apply Subtype.ext
    dsimp only [overEdgeToSource]
    rw [simplicialOvercategoryHomEquiv_restrict, Equiv.apply_symm_apply]
    dsimp only [p]
    have hEqC : ∀ {a b : (Δ[0] : SSet.{u + 1}) ⟶ Y} (hab : a = b)
        (x : S' ⟶ simplicialOvercategory a),
        (simplicialOvercategoryHomEquiv b S' (x ≫ eqToHom (congrArg simplicialOvercategory hab))).val =
        (simplicialOvercategoryHomEquiv a S' x).val := by
      rintro a _ rfl x; simp
    rw [hEqC hProjZ_U', ← Category.id_comp (simplicialOvercategoryPostcomp (SSet.const U') projZ),
      simplicialOvercategoryHomEquiv_postcomp]
    have hFace0 : simplicialJoinBifunctor.map (𝟙 S' ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ hJoinAssoc.hom =
        LeanFormalizations.Quasicategories.simplicialJoinInl (simplicialJoin S' (Δ[0] : SSet.{u + 1})) Δ[0] := by
      change simplicialJoinBifunctor.map (𝟙 S' ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        simplicialJoinBifunctor.map (𝟙 S' ×ₘ (simplicialJoinStdIso.{u + 1} 0 0).inv) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinAssociator S' Δ[0] Δ[0]).inv = _
      rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id,
        δ_one_comp_join00_inv]
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinAssociator S' Δ[0] Δ[0]).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator S' Δ[0] Δ[0]).symm
    rw [← Category.assoc, hFace0]
    exact (simplicialOvercategoryProjection_homEquiv (SSet.const z) fS').symm
  have hψTgt : ψ ≫ overEdgeToTarget τ = l' ≫ hYzIso.inv := by
    apply (simplicialOvercategoryHomEquiv (edgeEndpointPoint τ 1) S').injective
    apply Subtype.ext
    dsimp only [overEdgeToTarget]
    rw [simplicialOvercategoryHomEquiv_restrict, Equiv.apply_symm_apply]
    have hEqC : ∀ {a b : (Δ[0] : SSet.{u + 1}) ⟶ Y} (hab : a = b)
        (x : S' ⟶ simplicialOvercategory b),
        (simplicialOvercategoryHomEquiv a S' (x ≫ (eqToIso (congrArg simplicialOvercategory hab)).inv)).val =
        (simplicialOvercategoryHomEquiv b S' x).val := by
      rintro a _ rfl x; simp
    dsimp only [hYzIso]
    rw [hEqC hEy1 l']
    have hFace1 : simplicialJoinBifunctor.map (𝟙 S' ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ hJoinAssoc.hom =
        simplicialJoinBifunctor.map
          (LeanFormalizations.Quasicategories.simplicialJoinInl S' (Δ[0] : SSet.{u + 1}) ×ₘ 𝟙 Δ[0]) := by
      change simplicialJoinBifunctor.map (𝟙 S' ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        simplicialJoinBifunctor.map (𝟙 S' ×ₘ (simplicialJoinStdIso.{u + 1} 0 0).inv) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinAssociator S' Δ[0] Δ[0]).inv = _
      rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id,
        δ_zero_comp_join00_inv]
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinAssociator S' Δ[0] Δ[0]).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator S' Δ[0] Δ[0]).symm
    rw [← Category.assoc, hFace1]
    have hNat := simplicialOvercategoryHomEquiv_naturality (SSet.const z)
      (LeanFormalizations.Quasicategories.simplicialJoinInl S' (Δ[0] : SSet.{u + 1})) fS'
    have hL' : LeanFormalizations.Quasicategories.simplicialJoinInl S' (Δ[0] : SSet.{u + 1}) ≫ fS' = l' :=
      (simplicialOvercategoryProjection_homEquiv (SSet.const U') (𝟙 S')).symm.trans (Category.id_comp l')
    rw [hL'] at hNat
    exact hNat.symm
  -- Since `ψ ≫ overEdgeToSource τ = p` and both `p` and `overEdgeToSource τ` are categorical
  -- equivalences, `ψ` is a categorical equivalence!
  have hψCat : categoricalEquivalences ψ :=
    categoricalEquivalences.of_postcomp _ (overEdgeToSource τ)
      (categoricalEquivalences_overEdgeToSource τ) (hψSrc.symm ▸ hpCat)
  -- Now deduce `AreHomotopic (hYzIso.hom ≫ r' ≫ p) g` by uniqueness of right adjoints!
  let M := slicePullbackCorrespondence τ
  have hpM : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hCartY
  have hcM : IsCocartesianFibration M.projection :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCocartesianFibration_arrowEndpoint_one Y)
  let N := M.rechart (overEdgeToSource τ) (𝟙 Yz)
    (categoricalEquivalences_overEdgeToSource τ) (categoricalEquivalences.id_mem _)
  have hfN : N.IsAssociatedLeft (overEdgeToTarget τ) :=
    isAssociatedLeft_rechart_of_overEdge τ (𝟙 _) (overEdgeToSource τ) (𝟙 _)
      (categoricalEquivalences_overEdgeToSource τ) (categoricalEquivalences.id_mem _)
      (overEdgeToTarget τ) (Category.id_comp _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨r₀, hr₀⟩ := N.exists_isAssociatedRight hpM
  have hfr₀ : IsQuasicategoryLeftAdjoint (overEdgeToTarget τ) r₀ :=
    ⟨{ toIntervalCorrespondence := N
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hpM
       cocartesian := hcM }, hfN, hr₀⟩
  have hr₀g : AreHomotopic (r₀ ≫ overEdgeToSource τ) g := by
    have h := M.areHomotopic_rechart_right hpM (categoricalEquivalences_overEdgeToSource τ)
      (categoricalEquivalences.id_mem _) hg hr₀
    rwa [Category.id_comp] at h
  obtain ⟨ψInv, hψ1, hψ2⟩ := exists_homotopyInverse hψCat
  have hAdj1 : IsQuasicategoryLeftAdjoint (l' ≫ hYzIso.inv) (hYzIso.hom ≫ r') :=
    hr'Adj.of_endpointIso (Iso.refl S') hYzIso
      (Category.id_comp _)
      (Category.comp_id r').symm
  have hAdj2 : IsQuasicategoryLeftAdjoint (l' ≫ hYzIso.inv) (r₀ ≫ ψInv) := by
    refine hfr₀.of_categoricalEquivalences hψCat (categoricalEquivalences.id_mem _) ?_ ?_
    · rw [hψTgt, Category.comp_id]; exact AreHomotopic.refl _
    · rw [Category.id_comp]
      have h := hψ2.comp_left r₀
      simpa only [Category.assoc, Category.comp_id] using h
  have hR'Hom : AreHomotopic (hYzIso.hom ≫ r') (r₀ ≫ ψInv) := hAdj1.areHomotopic_rightAdjoint hAdj2
  have hGHom : AreHomotopic (hYzIso.hom ≫ r' ≫ p) g := by
    have h1 : AreHomotopic (hYzIso.hom ≫ r' ≫ p) (r₀ ≫ ψInv ≫ p) := by
      have h := hR'Hom.comp_right p
      simpa only [Category.assoc] using h
    have h2 : AreHomotopic (r₀ ≫ ψInv ≫ p) (r₀ ≫ overEdgeToSource τ) := by
      rw [← hψSrc]
      have h := (hψ2.comp_right (overEdgeToSource τ)).comp_left r₀
      simpa only [Category.assoc, Category.id_comp] using h
    exact (h1.trans h2).trans hr₀g
  -- Restrict the homotopy `hYzIso.hom ≫ r' ≫ p ≃ g` to `τ≤k`!
  have hpTrunc : ∀ x : S' _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (p.app (op ⦋0⦌) x) :=
    fun x hx ↦ (isTruncatedObject_iff_of_categoricalEquivalence hpCat x).2 hx
  have hIsoTrunc : ∀ x : Yz _⦋0⦌, IsTruncatedObject k x →
      IsTruncatedObject k (hYzIso.hom.app (op ⦋0⦌) x) :=
    fun x hx ↦ (isTruncatedObject_iff_of_categoricalEquivalence
      (categoricalEquivalences.of_isIso hYzIso.hom) x).2 hx
  have hIsoInvTrunc : ∀ x : Yz' _⦋0⦌, IsTruncatedObject k x →
      IsTruncatedObject k (hYzIso.inv.app (op ⦋0⦌) x) :=
    fun x hx ↦ (isTruncatedObject_iff_of_categoricalEquivalence
      (categoricalEquivalences.of_isIso hYzIso.inv) x).2 hx
  let compK : (truncatedObjects k Yz : SSet.{u + 1}) ⟶ (truncatedObjects k Yy : SSet.{u + 1}) :=
    truncatedObjectsMap hYzIso.hom k hIsoTrunc ≫
      truncatedObjectsMap r' k hr'Trunc ≫
      truncatedObjectsMap p k hpTrunc
  have hCompCat : categoricalEquivalences compK := by
    have h1Iso : IsIso (truncatedObjectsMap hYzIso.hom k hIsoTrunc) :=
      ⟨truncatedObjectsMap hYzIso.inv k hIsoInvTrunc, by
        apply (cancel_mono (truncatedObjects k Yz).ι).1
        rw [Category.assoc, truncatedObjectsMap_ι, ← Category.assoc, truncatedObjectsMap_ι,
          Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp], by
        apply (cancel_mono (truncatedObjects k Yz').ι).1
        rw [Category.assoc, truncatedObjectsMap_ι, ← Category.assoc, truncatedObjectsMap_ι,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]⟩
    have h1 : categoricalEquivalences (truncatedObjectsMap hYzIso.hom k hIsoTrunc) :=
      categoricalEquivalences.of_isIso _
    have h3 : categoricalEquivalences (truncatedObjectsMap p k hpTrunc) := by
      obtain ⟨pInv, hp1, hp2⟩ := exists_homotopyInverse hpCat
      have hpInvCat : categoricalEquivalences pInv := (categoricalEquivalences_iff_exists_inverse pInv).2 ⟨p,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hp2,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hp1⟩
      have hpInvTrunc : ∀ x : Yy _⦋0⦌, IsTruncatedObject k x → IsTruncatedObject k (pInv.app (op ⦋0⦌) x) :=
        fun x hx ↦ (isTruncatedObject_iff_of_categoricalEquivalence hpInvCat x).2 hx
      refine (categoricalEquivalences_iff_exists_inverse _).2 ⟨truncatedObjectsMap pInv k hpInvTrunc, ?_, ?_⟩
      · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        exact areHomotopic_fullSubcategory_of_comp_ι (by
          rw [Category.assoc, truncatedObjectsMap_ι, ← Category.assoc, truncatedObjectsMap_ι,
            Category.assoc, Category.id_comp]
          exact (hp1.comp_left _).trans (by rw [Category.comp_id]; exact AreHomotopic.refl _))
      · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        exact areHomotopic_fullSubcategory_of_comp_ι (by
          rw [Category.assoc, truncatedObjectsMap_ι, ← Category.assoc, truncatedObjectsMap_ι,
            Category.assoc, Category.id_comp]
          exact (hp2.comp_left _).trans (by rw [Category.comp_id]; exact AreHomotopic.refl _))
    exact categoricalEquivalences.comp_mem _ _ h1 (categoricalEquivalences.comp_mem _ _ hr'Equiv h3)
  have hHomK : AreHomotopic compK (truncatedObjectsMap g k hgTrunc) :=
    areHomotopic_fullSubcategory_of_comp_ι (by
      have hLHS : compK ≫ (truncatedObjects k Yy).ι =
          (truncatedObjects k Yz).ι ≫ hYzIso.hom ≫ r' ≫ p := by
        dsimp only [compK]
        rw [Category.assoc, Category.assoc, truncatedObjectsMap_ι, ← Category.assoc _ _ p,
          truncatedObjectsMap_ι, Category.assoc, ← Category.assoc _ _ (r' ≫ p),
          truncatedObjectsMap_ι, Category.assoc]
      rw [hLHS, truncatedObjectsMap_ι]
      exact hGHom.comp_left _)
  let : (truncatedObjects k Yz : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k Yy : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨invK, hinv1, hinv2⟩ := exists_homotopyInverse hCompCat
  refine (categoricalEquivalences_iff_exists_inverse _).2 ⟨invK, ?_, ?_⟩
  · exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hHomK.symm.comp_right invK).trans hinv1)
  · exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hHomK.symm.comp_left invK).trans hinv2)

end TruncationBaseChange

/-! ### Section 5: Locality of `(n - 2)`-truncated morphisms in `τ≤n 𝒴` (HTT Proposition 6.4.4.7) -/

section LocalMorphismClass

/-- **Local class of morphisms (HTT Definition 6.1.3.8 / Lemma 6.1.3.7(3)).**
A class `S` of morphisms in a quasicategory `C` is `u`-local if it is:
1. stable under pullback (`IsPullbackStableArrowClass S`);
2. closed under `u`-small coproducts; and
3. satisfies pushout descent: for every pushout square of morphisms in `C` (i.e., pushout on source
   and target) whose north and west squares are Cartesian for target evaluation (pullbacks) and
   whose `(0,0)`, `(1,0)`, `(0,1)` morphisms lie in `S`, the south and east squares are Cartesian
   and the `(1,1)` morphism lies in `S`. -/
@[expose] def IsLocalMorphismClass {C : SSet.{v}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) : Prop :=
  IsPullbackStableArrowClass S ∧
  (∀ (I : Type v) [Small.{u} I]
      (q : HigherToposTheory.TruncatedCoproductMorphisms.CoproductArrow I C),
      IsColimitDiagram (q ≫ arrowEndpoint C 0) →
      IsColimitDiagram (q ≫ arrowEndpoint C 1) →
      (∀ i : I,
        arrowVertexEquiv C
          (HigherToposTheory.TruncatedCoproductMorphisms.summandVertex q i) ∈ S) →
      arrowVertexEquiv C (HigherToposTheory.TruncatedCoproductMorphisms.apexVertex q) ∈ S) ∧
  (∀ q : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{v})).obj C,
      IsPushoutSquare (q ≫ arrowEndpoint C 0) →
      IsPushoutSquare (q ≫ arrowEndpoint C 1) →
      IsCartesianEdge (arrowEndpoint C 1) (squareHorizontal 0 ≫ q) →
      IsCartesianEdge (arrowEndpoint C 1) (squareVertical 0 ≫ q) →
      arrowVertexEquiv C
        (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) ∈ S →
      arrowVertexEquiv C
        (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) ∈ S →
      arrowVertexEquiv C
        (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) ∈ S →
      IsCartesianEdge (arrowEndpoint C 1) (squareHorizontal 1 ≫ q) ∧
      IsCartesianEdge (arrowEndpoint C 1) (squareVertical 1 ≫ q) ∧
      arrowVertexEquiv C
        (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)) ∈ S)

private theorem isIso_homMk_of_edge_eq {C : SSet.{u}} [C.Quasicategory]
    {a b a' b' : C _⦋0⦌} {f : Edge a b} {f' : Edge a' b'} (h : f.edge = f'.edge) :
    IsIso (homMk f) ↔ IsIso (homMk f') := by
  obtain rfl : a = a' := f.src_eq.symm.trans ((congrArg (C.δ 1) h).trans f'.src_eq)
  obtain rfl : b = b' := f.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans f'.tgt_eq)
  rw [Edge.ext h]

private theorem homMk_id_ofEq_comp {C : SSet.{u}} [C.Quasicategory]
    {a b c : C _⦋0⦌} (h : a = b) (e : Edge b c) :
    homMk ((Edge.id a).ofEq rfl h) ≫ homMk e = homMk (e.ofEq h.symm rfl) := by
  cases h
  have h1 : (Edge.id a).ofEq rfl rfl = Edge.id a := Edge.ext rfl
  have h2 : e.ofEq rfl rfl = e := Edge.ext rfl
  rw [h1, h2, HomotopyCategory.homMk_id, Category.id_comp]

private theorem arrowEndpoint_natural {A B : SSet.{u}} (f : A ⟶ B) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ arrowEndpoint B i = arrowEndpoint A i ≫ f := by
  dsimp only [arrowEndpoint]
  have h : (ihom (Δ[1] : SSet.{u})).map f ≫
      LeanFormalizations.Quasicategories.leftCylinderEndpoint i ((ihom Δ[1]).obj B) =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint i ((ihom Δ[1]).obj A) ≫
        ((Δ[1] : SSet.{u}) ◁ (ihom (Δ[1] : SSet.{u})).map f) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
  rw [← Category.assoc, h, Category.assoc]
  exact congrArg (LeanFormalizations.Quasicategories.leftCylinderEndpoint i ((ihom Δ[1]).obj A) ≫ ·)
    ((ihom.ev (Δ[1] : SSet.{u})).naturality f)

private theorem isCartesianEdge_coneLeg_iff_of_joinInterval {K E Y : SSet.{u}}
    [Y.Quasicategory] (p : E ⟶ Y) [InnerFibration p]
    (Q : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ E)
    (hApex : IsCartesianEdge p (simplicialJoinInr K (Δ[1] : SSet.{u}) ≫ Q))
    (v : (Δ[0] : SSet.{u}) ⟶ K) :
    IsCartesianEdge p ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q) ↔
      IsCartesianEdge p ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q) := by
  let : E.Quasicategory := quasicategory_of_innerFibration p
  let σ : (Δ[2] : SSet.{u}) ⟶ E :=
    (simplicialJoinStdIso 0 1).inv ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ Q
  have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = simplicialJoinInr K Δ[1] ≫ Q := by
    dsimp only [σ]
    rw [← Category.assoc, δ_comp_simplicialJoinStdIso_zero_one 0, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp]
  have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q := by
    dsimp only [σ]
    rw [← Category.assoc, δ_comp_simplicialJoinStdIso_zero_one 2, Category.assoc,
      ← Functor.map_comp_assoc, prod_comp, Category.id_comp, Category.comp_id,
      ← Functor.map_comp_assoc, prod_comp, Category.comp_id, Category.id_comp]
  have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q := by
    dsimp only [σ]
    rw [← Category.assoc, δ_comp_simplicialJoinStdIso_zero_one 1, Category.assoc,
      ← Functor.map_comp_assoc, prod_comp, Category.id_comp, Category.comp_id,
      ← Functor.map_comp_assoc, prod_comp, Category.comp_id, Category.id_comp]
  have hg : IsPCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
    rw [hδ₀, isPCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared]
    exact hApex
  have hkey := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p σ hg
  rw [hδ₂, hδ₁, isPCartesianEdge_iff_shared, isPCartesianEdge_iff_shared,
    ← isCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared] at hkey
  exact hkey

private theorem isIso_of_bijective_comp {C : Type*} [Category C] {a b : C} (f : a ⟶ b)
    (hf : ∀ z : C, Function.Bijective fun (g : b ⟶ z) ↦ f ≫ g) : IsIso f := by
  obtain ⟨g, hg⟩ := (hf a).2 (𝟙 a)
  dsimp only at hg
  refine ⟨⟨g, hg, (hf b).1 ?_⟩⟩
  dsimp only
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

private theorem isIso_map_truncationReflector_iff_isNConnective {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {m : ℤ} (hm : -2 ≤ m)
    {L : Y ⟶ (truncatedObjects m Y : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L (truncatedObjects m Y).ι)
    {x y : Y _⦋0⦌} (hy : IsTruncatedObject m y) (u : Edge x y) :
    let : (truncatedObjects m Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    IsIso (homMk (u.map L)) ↔ IsNConnective (connectivityDegreeOfInt (m + 1)) u := by
  let X := (truncatedObjects m Y : SSet.{u + 1})
  let ι := (truncatedObjects m Y).ι
  let : X.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨adj⟩ := hAdj.nonempty_adjunction
  obtain ⟨hιFull⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty m Y)).ordinary
  have : (mapHomotopyCategory ι).Full := hιFull.full
  have : (mapHomotopyCategory ι).Faithful := hιFull.faithful
  have hCounitIso : IsIso adj.counit := adj.counit_isIso_of_R_fully_faithful
  obtain ⟨t, τ, hτLoc, hτConn⟩ := hY.exists_isLocalizationMorphism_truncated hm x
  have ht : IsTruncatedObject m t :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ).1 hτLoc).1
  obtain ⟨φ, hφ⟩ := (hτLoc.bijective_homMk_comp hy).2 (homMk u)
  dsimp only at hφ
  have hτLIso : IsIso (homMk (τ.map L)) := by
    rw [← mapHomotopyCategory_map_homMk]
    apply isIso_of_bijective_comp
    intro z
    induction z using HomotopyCategory.rec with | mk z => ?_
    have hBij : Function.Bijective fun (g : HomotopyCategory.mk t ⟶
        (mapHomotopyCategory ι).obj (HomotopyCategory.mk z)) ↦ homMk τ ≫ g :=
      hτLoc.bijective_homMk_comp (isTruncatedObject_val z)
    have hEq : (fun g : (mapHomotopyCategory L).obj (HomotopyCategory.mk t) ⟶ HomotopyCategory.mk z ↦
          (mapHomotopyCategory L).map (homMk τ) ≫ g) =
        (adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk z)).symm ∘
          (fun g ↦ homMk τ ≫ g) ∘
          (adj.homEquiv (HomotopyCategory.mk t) (HomotopyCategory.mk z)) := by
      funext g
      change (mapHomotopyCategory L).map (homMk τ) ≫ g =
        (adj.homEquiv _ _).symm (homMk τ ≫ adj.homEquiv _ _ g)
      rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    change Function.Bijective (fun g : (mapHomotopyCategory L).obj (HomotopyCategory.mk t) ⟶
      HomotopyCategory.mk z ↦ (mapHomotopyCategory L).map (homMk τ) ≫ g)
    rw [hEq]
    exact (Equiv.bijective _).comp (hBij.comp (Equiv.bijective _))
  have hMapEq : homMk (u.map L) = homMk (τ.map L) ≫ (mapHomotopyCategory L).map φ := by
    have h1 := congrArg (mapHomotopyCategory L).map hφ.symm
    simpa only [Functor.map_comp, mapHomotopyCategory_map_homMk] using h1
  have hIso1 : IsIso (homMk (u.map L)) ↔ IsIso ((mapHomotopyCategory L).map φ) := by
    rw [hMapEq]
    exact ⟨fun _ ↦ IsIso.of_isIso_comp_left (homMk (τ.map L)) _, fun _ ↦ inferInstance⟩
  let t' : X _⦋0⦌ := ⟨t, (mem_fullSubcategory_obj_zero _ t).2 ht⟩
  let y' : X _⦋0⦌ := ⟨y, (mem_fullSubcategory_obj_zero _ y).2 hy⟩
  obtain ⟨φ₀, hφ₀⟩ := (mapHomotopyCategory ι).map_surjective
    (X := HomotopyCategory.mk t') (Y := HomotopyCategory.mk y') φ
  have hIso2 : IsIso ((mapHomotopyCategory L).map φ) ↔ IsIso φ := by
    rw [← hφ₀]
    have hNat := adj.counit.naturality φ₀
    dsimp only [Functor.comp_map, Functor.id_map] at hNat
    have hL : IsIso ((mapHomotopyCategory L).map ((mapHomotopyCategory ι).map φ₀)) ↔ IsIso φ₀ := by
      constructor
      · intro h
        have hComp : IsIso ((adj.counit.app (HomotopyCategory.mk t')) ≫ φ₀) := by
          rw [← hNat]
          exact @IsIso.comp_isIso _ _ _ _ _ _ _ h (NatIso.isIso_app_of_isIso adj.counit _)
        exact IsIso.of_isIso_comp_left (adj.counit.app (HomotopyCategory.mk t')) φ₀
      · intro _; infer_instance
    exact hL.trans ⟨fun _ ↦ inferInstance,
      fun _ ↦ isIso_of_fully_faithful (mapHomotopyCategory ι) φ₀⟩
  have hIso3 : IsIso φ ↔ IsNConnective (connectivityDegreeOfInt (m + 1)) u := by
    constructor
    · intro hφIso
      exact (isNConnective_iff_of_commSq (Iso.refl _) (asIso φ)
        (hφ.trans (Category.id_comp _).symm) _).1 hτConn
    · intro huConn
      have huLoc : IsLocalizationMorphism (truncatedObjectProperty m Y)
          (SSet.yonedaEquiv.symm u.edge) :=
        (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ u).2
          ⟨hy, fun _ hz ↦ hY.connectivityAmbient.isIso_nativePrecomposition u huConn hz⟩
      obtain ⟨ψ, hψ⟩ := (huLoc.bijective_homMk_comp ht).2 (homMk τ)
      dsimp only at hψ
      refine ⟨⟨ψ, (hτLoc.bijective_homMk_comp ht).1 ?_, (huLoc.bijective_homMk_comp hy).1 ?_⟩⟩
      · dsimp only; rw [← Category.assoc, hφ, hψ, Category.comp_id]
      · dsimp only; rw [← Category.assoc, hψ, hφ, Category.comp_id]
  exact hIso1.trans (hIso2.trans hIso3)

private theorem isColimitDiagram_truncatedObjects_iff_isNConnective
    {Y K : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {m : ℤ} (hm : -2 ≤ m)
    {d : K ⟶ (truncatedObjects m Y : SSet.{u + 1})}
    {c : simplicialRightCone K ⟶ Y}
    (_hcBase : simplicialRightConeDiagram.app K ≫ c = d ≫ (truncatedObjects m Y).ι)
    (hc : IsColimitDiagram c)
    {c₀ : simplicialRightCone K ⟶ (truncatedObjects m Y : SSet.{u + 1})}
    (_hc₀Base : simplicialRightConeDiagram.app K ≫ c₀ = d)
    (Q : simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ Y)
    (hQBase : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) ≫ Q = d ≫ (truncatedObjects m Y).ι)
    (hQ₀ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q = c)
    (hQ₁ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q =
      c₀ ≫ (truncatedObjects m Y).ι) :
    let : (truncatedObjects m Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    IsColimitDiagram c₀ ↔
      IsNConnective (connectivityDegreeOfInt (m + 1))
        (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ Q))) := by
  let X := (truncatedObjects m Y : SSet.{u + 1})
  let ι := (truncatedObjects m Y).ι
  let : X.Quasicategory := fullSubcategory_quasicategory _
  let : Y.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨L, hAdj⟩ := hY.isReflectiveSubcategory_truncated hm
  have hιFF : SimplicialMap.IsFullyFaithful ι := isFullyFaithful_fullSubcategory_ι _
  have hιLHom : AreHomotopic (ι ≫ L) (𝟙 X) := by
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
    have hEqCyl : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder (η.opCounit.h) := by
      have h := η.isEquivalenceCylinder_whisker_opCounit hη hιFF (𝟙 X)
      simpa only [MonoidalCategory.id_whiskerRight, Category.id_comp] using h
    have h := areHomotopic_of_isEquivalenceCylinder η.opCounit.h hEqCyl
    rwa [η.opCounit.h₀, η.opCounit.h₁] at h
  have hColimEquiv : IsColimitDiagram c₀ ↔ IsColimitDiagram (c₀ ≫ ι ≫ L) := by
    have h := isColimitDiagram_comp_iff_of_areHomotopic hιLHom c₀
    rw [Category.comp_id] at h
    exact h.symm
  let dL : K ⟶ X := d ≫ ι ≫ L
  let : (simplicialUndercategory dL).Quasicategory := quasicategory_simplicialUndercategory dL
  have hQBaseL : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) ≫ (Q ≫ L) = dL := by
    rw [← Category.assoc, hQBase, Category.assoc]
  let EMap : (Δ[1] : SSet.{u + 1}) ⟶ simplicialUndercategory dL :=
    (simplicialUndercategoryHomEquiv dL Δ[1]).symm ⟨Q ≫ L, hQBaseL⟩
  let e0 := (simplicialUndercategory dL).δ 1 (SSet.yonedaEquiv EMap)
  let e1 := (simplicialUndercategory dL).δ 0 (SSet.yonedaEquiv EMap)
  let E : Edge e0 e1 := Edge.mk' (SSet.yonedaEquiv EMap)
  have hE0 : (simplicialUndercategoryVertexEquiv dL e0).val = c ≫ L := by
    rw [simplicialUndercategoryVertexEquiv_apply_val]
    have h1 : SSet.yonedaEquiv.symm e0 = stdSimplex.δ (1 : Fin 2) ≫ EMap := by
      dsimp only [e0]
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    rw [h1, simplicialUndercategoryHomEquiv_naturality]
    dsimp only [EMap]
    rw [Equiv.apply_symm_apply, ← Category.assoc, hQ₀]
  have hE1 : (simplicialUndercategoryVertexEquiv dL e1).val = c₀ ≫ ι ≫ L := by
    rw [simplicialUndercategoryVertexEquiv_apply_val]
    have h1 : SSet.yonedaEquiv.symm e1 = stdSimplex.δ (0 : Fin 2) ≫ EMap := by
      dsimp only [e1]
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    rw [h1, simplicialUndercategoryHomEquiv_naturality]
    dsimp only [EMap]
    rw [Equiv.apply_symm_apply, ← Category.assoc, hQ₁, Category.assoc]
  have hInit0 : SimplicialMap.IsHInitial e0 := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram, hE0]
    exact hAdj.isColimitDiagram_comp c hc
  have hInit1Iff : IsColimitDiagram (c₀ ≫ ι ≫ L) ↔ SimplicialMap.IsHInitial e1 := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram, hE1]
  have hInitIsoIff : SimplicialMap.IsHInitial e1 ↔ IsIso (homMk E) := by
    constructor
    · intro hInit1
      obtain ⟨i0⟩ := hInit0.isInitial_homotopyCategory
      obtain ⟨i1⟩ := hInit1.isInitial_homotopyCategory
      have hEq : homMk E = (i0.uniqueUpToIso i1).hom := i0.hom_ext _ _
      rw [hEq]; infer_instance
    · intro hIso
      exact (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (homMk E))).1 hInit0
  let π := simplicialUndercategoryProjection dL
  have hLeftIsoIff : IsIso (homMk E) ↔ IsIso (homMk (E.map π)) :=
    ⟨fun _ ↦ by
      rw [← mapHomotopyCategory_map_homMk]
      exact Functor.map_isIso (mapHomotopyCategory π) (homMk E),
     fun h ↦ isIso_homMk_of_isLeftFibration π (isLeftFibration_simplicialUndercategoryProjection dL) E h⟩
  let u := Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ Q))
  have hProjEq : (E.map π).edge = (u.map L).edge := by
    rw [Edge.map_edge, Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
      ← SSet.yonedaEquiv_comp, Category.assoc]
    congr 1
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [EMap]
    rw [Equiv.apply_symm_apply]
  have hEdgeIsoEq : IsIso (homMk (E.map π)) ↔ IsIso (homMk (u.map L)) :=
    isIso_homMk_of_edge_eq hProjEq
  have huTgtTrunc : IsTruncatedObject m
      (Y.δ 0 (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ Q))) := by
    have h0 : Y.δ 0 (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ Q)) =
        ι.app (op ⦋0⦌) (colimitConeApex c₀) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have hFace : stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K (Δ[1] : SSet.{u + 1}) =
          simplicialRightConePoint.app K ≫
            simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) := by
        simpa only [simplicialRightConePoint] using
          (simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2))).symm
      rw [hFace, Category.assoc, hQ₁, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    rw [h0]
    exact isTruncatedObject_val (colimitConeApex c₀)
  exact hColimEquiv.trans (hInit1Iff.trans (hInitIsoIff.trans (hLeftIsoIff.trans
    (hEdgeIsoEq.trans (isIso_map_truncationReflector_iff_isNConnective hY hm hAdj huTgtTrunc u)))))

set_option maxHeartbeats 600000 in
private theorem exists_cartesianEdge_descent_of_isNConnective
    {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {m k : ℤ} (hm : -1 ≤ m) (hk : -2 ≤ k) (hkm : k ≤ m - 1)
    (τ : (Δ[1] : SSet.{u + 1}) ⟶ Y)
    (hτ : IsNConnective (connectivityDegreeOfInt (m + 1)) (Edge.mk' (SSet.yonedaEquiv τ)))
    (v₀ : ((ihom (Δ[1] : SSet.{u + 1})).obj Y) _⦋0⦌)
    (hv₀Tgt : (arrowEndpoint Y 1).app (op ⦋0⦌) v₀ =
      τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    (hv₀Trunc : IsTruncatedMorphism k (arrowVertexEdge v₀)) :
    ∃ e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y,
      e ≫ arrowEndpoint Y 1 = τ ∧
      e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₀ ∧
      IsCartesianEdge (arrowEndpoint Y 1) e ∧
      IsTruncatedMorphism k (arrowVertexEdge (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
  have hCartY : IsCartesianFibration (arrowEndpoint Y 1) :=
    hY.connectivityAmbient.isCartesianFibration
  let : InnerFibration (arrowEndpoint Y 1) := hCartY.innerFibration
  let y := τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let z := τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have hEnd0 : edgeEndpointPoint τ 0 = SSet.const y := rfl
  have hEnd1 : edgeEndpointPoint τ 1 = SSet.const z := rfl
  let Yy := simplicialOvercategory (edgeEndpointPoint τ 0)
  let Yz := simplicialOvercategory (edgeEndpointPoint τ 1)
  let : Yy.Quasicategory := quasicategory_simplicialOvercategory _
  let : Yz.Quasicategory := quasicategory_simplicialOvercategory _
  let : (truncatedObjects k Yy : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (truncatedObjects k Yz : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let M := slicePullbackCorrespondence τ
  have hpM : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hCartY
  obtain ⟨g, hg⟩ := M.exists_isAssociatedRight hpM
  obtain ⟨hgTrunc, hgCat⟩ := categoricalEquivalences_slicePullback_truncated hY hm hk hkm τ hτ g hg
  -- Represent `v₀` directly as an object `a` of `Yy = Y_{/y}` via `overcategoryVertex`!
  let f₀ : Edge ((arrowEndpoint Y 0).app (op ⦋0⦌) v₀) y :=
    (arrowVertexEdge v₀).ofEq rfl hv₀Tgt
  let a : Yy _⦋0⦌ := overcategoryVertex f₀
  have haTrunc : IsTruncatedObject k a :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory k f₀).1
      ((isTruncatedMorphism_of_edge_eq (f := arrowVertexEdge v₀) (f' := f₀) rfl).1 hv₀Trunc)
  -- `overcategoryArrow (SSet.const y)` sends `a` directly to `v₀`!
  have haArrow : (overcategoryArrow (edgeEndpointPoint τ 0)).app (op ⦋0⦌) a = v₀ := by
    have hEdge : (arrowVertexEdge ((overcategoryArrow (SSet.const y)).app (op ⦋0⦌) a)).edge =
        (arrowVertexEdge v₀).edge := by
      rw [arrowVertexEdge_overcategoryArrow a]
      change (overVertexEdgeStruct y (overcategoryVertex f₀)).edge = (arrowVertexEdge v₀).edge
      rw [overVertexEdgeStruct_overcategoryVertex f₀]
      rfl
    apply (arrowVertexEquiv Y).injective
    apply SSet.yonedaEquiv.injective
    exact hEdge
  -- Lift `a ∈ τ≤k(Yy)` to `bK ∈ τ≤k(Yz)` via homotopy inverse of `truncatedObjectsMap g k hgTrunc`.
  obtain ⟨gKInv, -, hgK2⟩ := exists_homotopyInverse hgCat
  let aK : (truncatedObjects k Yy : SSet.{u + 1}) _⦋0⦌ :=
    ⟨a, (mem_fullSubcategory_obj_zero _ a).2 haTrunc⟩
  let bK : (truncatedObjects k Yz : SSet.{u + 1}) _⦋0⦌ := gKInv.app (op ⦋0⦌) aK
  have hbTrunc : IsTruncatedObject k bK.val := isTruncatedObject_val bK
  -- Extract an isomorphism `g(bK.val) ≅ a` in `Yy` from `hgK2`.
  obtain ⟨HK, hHK0, hHK1⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hgK2)
  let hCoher : SSet.coherentIso ⟶ Yy :=
    lift (SSet.const aK) (𝟙 SSet.coherentIso) ≫ HK ≫ (truncatedObjects k Yy).ι
  have hCoher0 : hCoher.app (op ⦋0⦌) SSet.coherentIso.x₀ = g.app (op ⦋0⦌) bK.val := by
    have h1 : SSet.const (X := Δ[0]) SSet.coherentIso.x₀ ≫ hCoher =
        SSet.const (X := Δ[0]) aK ≫ (gKInv ≫ truncatedObjectsMap g k hgTrunc) ≫
          (truncatedObjects k Yy).ι := by
      dsimp only [hCoher]
      rw [← Category.assoc, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
      have hLift : lift (SSet.const (X := Δ[0]) aK) (SSet.const (X := Δ[0]) SSet.coherentIso.x₀) =
          SSet.const (X := Δ[0]) aK ≫ lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [hLift, Category.assoc, Category.assoc, ← Category.assoc _ HK _, hHK0]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Category.assoc, truncatedObjectsMap_ι,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
    exact h2
  have hCoher1 : hCoher.app (op ⦋0⦌) SSet.coherentIso.x₁ = a := by
    have h1 : SSet.const (X := Δ[0]) SSet.coherentIso.x₁ ≫ hCoher =
        SSet.const (X := Δ[0]) aK ≫ (truncatedObjects k Yy).ι := by
      dsimp only [hCoher]
      rw [← Category.assoc, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
      have hLift : lift (SSet.const (X := Δ[0]) aK) (SSet.const (X := Δ[0]) SSet.coherentIso.x₁) =
          SSet.const (X := Δ[0]) aK ≫ lift (𝟙 _) (SSet.const SSet.coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [hLift, Category.assoc, Category.assoc, ← Category.assoc _ HK _, hHK1, Category.id_comp]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h2
    exact h2
  have hβIso : IsIso (homMk (SSet.coherentIso.hom.map hCoher)) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom.map hCoher⟩
  let hIsoYy : HomotopyCategory.mk a ≅ HomotopyCategory.mk (g.app (op ⦋0⦌) bK.val) :=
    (eqToIso (congrArg HomotopyCategory.mk hCoher0.symm) ≪≫
      asIso (homMk (SSet.coherentIso.hom.map hCoher)) ≪≫
      eqToIso (congrArg HomotopyCategory.mk hCoher1)).symm
  obtain ⟨αYy, hαYy⟩ := exists_edge_of_homotopyCategory_hom hIsoYy.hom
  have hαYyIso : IsIso (homMk αYy) := by rw [hαYy]; infer_instance
  let α : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
    SSet.yonedaEquiv.symm αYy.edge ≫ overcategoryArrow (edgeEndpointPoint τ 0)
  have hαOver : α ≫ arrowEndpoint Y 1 = stdSimplex.σ (0 : Fin 1) ≫ edgeEndpointPoint τ 0 := by
    dsimp only [α, overcategoryArrow]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ edgeEndpointPoint τ 0) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hαIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv α))) := by
    have h := Functor.map_isIso
      (mapHomotopyCategory (overcategoryArrow (edgeEndpointPoint τ 0))) (homMk αYy)
    rw [mapHomotopyCategory_map_homMk] at h
    exact (isIso_homMk_of_edge_eq (by
      dsimp only [α]
      rw [Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])).1 h
  -- Extract the Cartesian edge `e_b` of `arrowEndpoint Y 1` over `τ` from `hg` at `bK.val`.
  obtain ⟨H, hH⟩ := hg
  let e_b : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
    lift (SSet.const bK.val) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H.hom ≫
      pullback.fst (arrowEndpoint Y 1) τ
  have hebOver : e_b ≫ arrowEndpoint Y 1 = τ := by
    dsimp only [e_b]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
    change (lift (SSet.const bK.val) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H.hom ≫ M.projection) ≫ τ = τ
    rw [H.over, lift_snd, Category.id_comp]
  have hebCart : IsCartesianEdge (arrowEndpoint Y 1) e_b := by
    have h1 : IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge bK.val ≫ H.hom) :=
      hH bK.val
    let fPb : (Δ[1] : SSet.{u + 1}) ⟶ pullback (arrowEndpoint Y 1) τ :=
      IntervalCorrespondence.intervalEdge bK.val ≫ H.hom
    have hfPbOver : fPb ≫ pullback.snd (arrowEndpoint Y 1) τ = 𝟙 (Δ[1] : SSet.{u + 1}) := by
      dsimp only [fPb, IntervalCorrespondence.intervalEdge]
      change lift (SSet.const bK.val) (𝟙 _) ≫ H.hom ≫ M.projection = 𝟙 _
      rw [H.over, lift_snd]
    let : (pullback (arrowEndpoint Y 1) τ).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint Y 1) τ)
    -- Lift `τ` to an `arrowEndpoint Y 1`-Cartesian edge `eLift` with the same target as `e_b`.
    obtain ⟨eLift, heLiftTgt, heLiftOver, heLiftCart⟩ :=
      hCartY.2 τ (stdSimplex.δ (0 : Fin 2) ≫ e_b) (by rw [Category.assoc, hebOver])
    let eLiftPb : (Δ[1] : SSet.{u + 1}) ⟶ pullback (arrowEndpoint Y 1) τ :=
      pullback.lift eLift (𝟙 (Δ[1] : SSet.{u + 1})) (by rw [heLiftOver, Category.id_comp])
    have heLiftPbCart : IsCartesianEdge M.projection eLiftPb :=
      isCartesianEdge_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint Y 1) τ) eLiftPb
        (by rwa [pullback.lift_fst])
    have hTgtEq : (pullback (arrowEndpoint Y 1) τ).δ 0 (SSet.yonedaEquiv eLiftPb) =
        (pullback (arrowEndpoint Y 1) τ).δ 0 (SSet.yonedaEquiv fPb) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
        ← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, heLiftTgt, Category.assoc]
        rfl
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, hfPbOver,
          Category.comp_id]
    let eLiftEdge : Edge ((pullback (arrowEndpoint Y 1) τ).δ 1 (SSet.yonedaEquiv eLiftPb))
        ((pullback (arrowEndpoint Y 1) τ).δ 0 (SSet.yonedaEquiv fPb)) :=
      (Edge.mk' (SSet.yonedaEquiv eLiftPb)).ofEq rfl hTgtEq
    let fPbEdge := Edge.mk' (SSet.yonedaEquiv fPb)
    have hProjEdgeEq : (eLiftEdge.map M.projection).edge = (fPbEdge.map M.projection).edge := by
      rw [Edge.map_edge, Edge.map_edge]
      change M.projection.app (op ⦋1⦌) (SSet.yonedaEquiv eLiftPb) =
        M.projection.app (op ⦋1⦌) (SSet.yonedaEquiv fPb)
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      change eLiftPb ≫ pullback.snd (arrowEndpoint Y 1) τ = fPb ≫ pullback.snd (arrowEndpoint Y 1) τ
      rw [pullback.lift_snd, hfPbOver]
    have hSrcProj : M.projection.app (op ⦋0⦌)
          ((pullback (arrowEndpoint Y 1) τ).δ 1 (SSet.yonedaEquiv fPb)) =
        M.projection.app (op ⦋0⦌)
          ((pullback (arrowEndpoint Y 1) τ).δ 1 (SSet.yonedaEquiv eLiftPb)) :=
      ((fPbEdge.map M.projection).src_eq.symm.trans
        (congrArg ((Δ[1] : SSet.{u + 1}).δ 1) hProjEdgeEq.symm)).trans
        (eLiftEdge.map M.projection).src_eq
    have heLiftEdgeCart : IsCartesianEdge M.projection (SSet.yonedaEquiv.symm eLiftEdge.edge) :=
      (Equiv.symm_apply_apply SSet.yonedaEquiv eLiftPb).symm ▸ heLiftPbCart
    obtain ⟨φ, hφComp, hφProj⟩ := heLiftEdgeCart.exists_edge_factorization fPbEdge
      ((Edge.id _).ofEq rfl hSrcProj) (by
        rw [homMk_id_ofEq_comp hSrcProj (eLiftEdge.map M.projection)]
        exact congrArg homMk (Edge.ext hProjEdgeEq))
    let : InnerFibration M.projection := hpM.innerFibration
    have hφCart : cartesianMorphisms M.projection (homMk φ) := by
      refine (cartesianMorphisms_comp_iff
        ((cartesianMorphisms_homMk_iff eLiftEdge).2 heLiftEdgeCart)).1 ?_
      rw [hφComp, cartesianMorphisms_homMk_iff]
      simpa only [fPbEdge, Edge.mk'_edge, Equiv.symm_apply_apply] using h1
    have hφProjIso : IsIso ((mapHomotopyCategory M.projection).map (homMk φ)) := by
      rw [mapHomotopyCategory_map_homMk, hφProj]
      refine (isIso_homMk_of_edge_eq (f := Edge.id _) (f' := (Edge.id _).ofEq rfl hSrcProj) rfl).1 ?_
      rw [HomotopyCategory.homMk_id]; infer_instance
    have hφIso : IsIso (homMk φ) :=
      (isIso_iff_cartesianMorphisms (p := M.projection) (homMk φ)).2 ⟨hφCart, hφProjIso⟩
    have hMapFst : homMk (φ.map (pullback.fst (arrowEndpoint Y 1) τ)) ≫
        homMk (eLiftEdge.map (pullback.fst (arrowEndpoint Y 1) τ)) =
        homMk (fPbEdge.map (pullback.fst (arrowEndpoint Y 1) τ)) := by
      have h := congrArg (mapHomotopyCategory (pullback.fst (arrowEndpoint Y 1) τ)).map hφComp
      simpa only [Functor.map_comp, mapHomotopyCategory_map_homMk] using h
    have hφFstIso : IsIso (homMk (φ.map (pullback.fst (arrowEndpoint Y 1) τ))) := by
      rw [← mapHomotopyCategory_map_homMk]
      exact Functor.map_isIso (mapHomotopyCategory (pullback.fst (arrowEndpoint Y 1) τ)) (homMk φ)
    have heLiftFstCart : cartesianMorphisms (arrowEndpoint Y 1)
        (homMk (eLiftEdge.map (pullback.fst (arrowEndpoint Y 1) τ))) := by
      rw [cartesianMorphisms_homMk_iff]
      have hEq : SSet.yonedaEquiv.symm (eLiftEdge.map (pullback.fst (arrowEndpoint Y 1) τ)).edge =
          eLift := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, Edge.map_edge]
        change (pullback.fst (arrowEndpoint Y 1) τ).app (op ⦋1⦌) (SSet.yonedaEquiv eLiftPb) = _
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
      rwa [hEq]
    have hRes := (cartesianMorphisms_isIso_comp_iff (p := arrowEndpoint Y 1)
      (homMk (φ.map (pullback.fst (arrowEndpoint Y 1) τ)))
      (homMk (eLiftEdge.map (pullback.fst (arrowEndpoint Y 1) τ)))).2 heLiftFstCart
    rw [hMapFst, cartesianMorphisms_homMk_iff] at hRes
    have hEq : SSet.yonedaEquiv.symm (fPbEdge.map (pullback.fst (arrowEndpoint Y 1) τ)).edge = e_b := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.map_edge]
      change (pullback.fst (arrowEndpoint Y 1) τ).app (op ⦋1⦌) (SSet.yonedaEquiv fPb) = _
      rw [← SSet.yonedaEquiv_comp]
      rfl
    rwa [hEq] at hRes
  have hInvFst (i : Fin 2) :
      (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint Y 1) τ i).inv ≫
          pullback.fst (pullback.snd (arrowEndpoint Y 1) τ)
            (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          pullback.fst (arrowEndpoint Y 1) τ =
        pullback.fst (arrowEndpoint Y 1) (edgeEndpointPoint τ i) := by
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  have hebSrc : stdSimplex.δ (1 : Fin 2) ≫ e_b =
      SSet.const ((overcategoryArrow (edgeEndpointPoint τ 0)).app (op ⦋0⦌)
        (g.app (op ⦋0⦌) bK.val)) := by
    dsimp only [e_b, overcategoryArrow]
    rw [← Category.assoc, ← Category.assoc]
    have hFace : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const bK.val) (𝟙 (Δ[1] : SSet.{u + 1})) =
        SSet.const bK.val ≫ IntervalCorrespondence.intervalFace
          (simplicialOvercategory (edgeEndpointPoint τ 1)) 0 := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, IntervalCorrespondence.intervalFace,
          lift_fst, Category.comp_id, SSet.comp_const]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc,
          IntervalCorrespondence.intervalFace, lift_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hFace, Category.assoc, Category.assoc, ← Category.assoc _ H.hom _, H.atSource]
    dsimp only [M, slicePullbackCorrespondence]
    rw [← Category.assoc, ← Category.assoc, SSet.const_comp, Category.assoc, Category.assoc,
      Category.assoc, hInvFst 0, SSet.const_comp]
  have hebTgtTrunc : IsTruncatedMorphism k
      (arrowVertexEdge (e_b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
    have hTgt : stdSimplex.δ (0 : Fin 2) ≫ e_b =
        SSet.const ((overcategoryArrow (edgeEndpointPoint τ 1)).app (op ⦋0⦌) bK.val) := by
      dsimp only [e_b, overcategoryArrow]
      rw [← Category.assoc, ← Category.assoc]
      have hFace : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const bK.val) (𝟙 (Δ[1] : SSet.{u + 1})) =
          SSet.const bK.val ≫ IntervalCorrespondence.intervalFace
            (simplicialOvercategory (edgeEndpointPoint τ 1)) 1 := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.assoc, IntervalCorrespondence.intervalFace,
            lift_fst, Category.comp_id, SSet.comp_const]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc,
            IntervalCorrespondence.intervalFace, lift_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [hFace, Category.assoc, Category.assoc, ← Category.assoc _ H.hom _, H.atTarget]
      dsimp only [M, slicePullbackCorrespondence]
      rw [Category.assoc, Category.assoc, hInvFst 1, SSet.const_comp]
    have hV : e_b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (overcategoryArrow (edgeEndpointPoint τ 1)).app (op ⦋0⦌) bK.val := by
      have h := congrArg SSet.yonedaEquiv hTgt
      rw [yonedaEquiv_δ_comp_eq_app e_b 0, SSet.yonedaEquiv_const] at h
      exact h
    rw [hV]
    refine (isTruncatedMorphism_of_edge_eq (arrowVertexEdge_overcategoryArrow bK.val)).2 ?_
    let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hbEq : overcategoryVertex (overVertexEdgeStruct z bK.val) = bK.val :=
      overcategoryVertex_overVertexEdgeStruct z bK.val
    have hbTrunc' : IsTruncatedObject k
        (bK.val : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌) :=
      hbTrunc
    exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory k
      (overVertexEdgeStruct z bK.val)).2 (hbEq.symm ▸ hbTrunc')
  -- Compose `α` (vertical equivalence over `y`) and `e_b` (Cartesian over `τ`) via a `Λ[2, 1]` lift!
  have hMatch : stdSimplex.δ (0 : Fin 2) ≫ α = stdSimplex.δ (1 : Fin 2) ≫ e_b := by
    rw [hebSrc]
    dsimp only [α]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, αYy.tgt_eq,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    rfl
  let hMap : (horn (2 : ℕ) (1 : Fin 3) : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
    SSet.horn₂₁.isPushout.desc α e_b hMatch
  have hSqComm : hMap ≫ arrowEndpoint Y 1 =
      (horn (2 : ℕ) (1 : Fin 3)).ι ≫ stdSimplex.σ (0 : Fin 2) ≫ τ := by
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, hαOver, ← Category.assoc,
        ← Category.assoc]
      have hι01 : SSet.horn₂₁.ι₀₁ ≫ (horn (2 : ℕ) (1 : Fin 3)).ι = stdSimplex.δ (2 : Fin 3) :=
        horn.ι_ι (1 : Fin 3) 2 (by decide)
      rw [hι01]
      have hSimp : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [hSimp, Category.assoc]
      congr 1
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, hebOver, ← Category.assoc,
        ← Category.assoc]
      have hι12 : SSet.horn₂₁.ι₁₂ ≫ (horn (2 : ℕ) (1 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) :=
        horn.ι_ι (1 : Fin 3) 0 (by decide)
      rw [hι12]
      have hSimp : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [hSimp, Category.id_comp]
  have : HasLiftingProperty (horn (2 : ℕ) (1 : Fin 3)).ι (arrowEndpoint Y 1) :=
    arrowTarget_innerFibration.mem _
      (horn_ι_mem_innerHornInclusions (by decide : (0 : Fin 3) < 1)
        (by decide : (1 : Fin 3) < Fin.last 2))
  have hLift : CommSq hMap (horn (2 : ℕ) (1 : Fin 3)).ι (arrowEndpoint Y 1)
      (stdSimplex.σ (0 : Fin 2) ≫ τ) := ⟨hSqComm⟩
  let σ₂ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y := hLift.lift
  let e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y := stdSimplex.δ (1 : Fin 3) ≫ σ₂
  have hσ₂d₂ : stdSimplex.δ (2 : Fin 3) ≫ σ₂ = α := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, hLift.fac_left,
      SSet.horn₂₁.isPushout.inl_desc]
  have hσ₂d₀ : stdSimplex.δ (0 : Fin 3) ≫ σ₂ = e_b := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, hLift.fac_left,
      SSet.horn₂₁.isPushout.inr_desc]
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · dsimp only [e]
    rw [Category.assoc, hLift.fac_right, ← Category.assoc]
    have hSimp : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [hSimp, Category.id_comp]
  · have h0 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const v₀ := by
      dsimp only [e]
      rw [← Category.assoc]
      have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [hSimp, Category.assoc, hσ₂d₂]
      dsimp only [α]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, αYy.src_eq,
        SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      change SSet.const ((overcategoryArrow (edgeEndpointPoint τ 0)).app (op ⦋0⦌) a) = SSet.const v₀
      rw [haArrow]
    have h := congrArg SSet.yonedaEquiv h0
    rw [yonedaEquiv_δ_comp_eq_app e 1, SSet.yonedaEquiv_const] at h
    exact h
  · have hαCart : IsPCartesianEdge (arrowEndpoint Y 1) (stdSimplex.δ (2 : Fin 3) ≫ σ₂) := by
      rw [hσ₂d₂]
      have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint Y 1)
        (Edge.mk' (SSet.yonedaEquiv α))).1 hαIso).1
      simpa only [Edge.mk'_edge, Equiv.symm_apply_apply] using h
    have hebPCart : IsPCartesianEdge (arrowEndpoint Y 1) (stdSimplex.δ (0 : Fin 3) ≫ σ₂) := by
      rw [hσ₂d₀, isPCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared]
      exact hebCart
    have hLong := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
      (arrowEndpoint Y 1) σ₂ hebPCart).1 hαCart
    rwa [isPCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared] at hLong
  · have h1 : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (0 : Fin 2) ≫ e_b := by
      dsimp only [e]
      rw [← Category.assoc]
      have hSimp : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [hSimp, Category.assoc, hσ₂d₀]
    have h := congrArg SSet.yonedaEquiv h1
    rw [yonedaEquiv_δ_comp_eq_app e 0, yonedaEquiv_δ_comp_eq_app e_b 0] at h
    change IsTruncatedMorphism k (arrowVertexEdge (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.rev 0))))
    rwa [h]

private theorem isColimitDiagram_arrow_iff {K C : SSet.{u}} [C.Quasicategory]
    (hColim : ∀ d : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    IsColimitDiagram q ↔
      IsColimitDiagram (q ≫ arrowEndpoint C 0) ∧ IsColimitDiagram (q ≫ arrowEndpoint C 1) := by
  have h := isColimitDiagram_functorSimplicialSet_iff (K := K) (S := (Δ[1] : SSet.{u}))
    (D := C) q (fun _ ↦ hColim _)
  have ev (i : Fin 2) : evalAtVertex (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) C =
      arrowEndpoint C i := rfl
  constructor
  · intro hq
    exact ⟨(ev 0) ▸ (h.1 hq) (stdSimplex.obj₀Equiv.symm 0),
      (ev 1) ▸ (h.1 hq) (stdSimplex.obj₀Equiv.symm 1)⟩
  · rintro ⟨h0, h1⟩
    refine h.2 fun v ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact h0
    · exact h1

private theorem admitsColimitsOfShape_truncatedObjects {Y K : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) [FunctorToTypes.Small.{u} K] {m : ℤ} (hm : -2 ≤ m)
    (d : K ⟶ (truncatedObjects m Y : SSet.{u + 1})) :
    ∃ c : simplicialRightCone K ⟶ (truncatedObjects m Y : SSet.{u + 1}),
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c := by
  let : (truncatedObjects m Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hAdj⟩ := hY.isReflectiveSubcategory_truncated hm
  obtain ⟨cY, hcYBase, hcY⟩ := hY.admitsSmallColimits (d ≫ (truncatedObjects m Y).ι)
  obtain ⟨-, -, -, E, -, -, -, hBase, hColim⟩ :=
    hAdj.localizationColimit (isFullyFaithful_fullSubcategory_ι _) d cY hcYBase hcY
  exact ⟨SSet.ι₁ ≫ E, hBase, hColim⟩

private theorem lift_truncatedObjects_arrow {Y A : SSet.{u + 1}} [Y.Quasicategory] {m : ℤ}
    (f : A ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y)
    (hf : ∀ (a : A _⦋0⦌) (i : Fin 2),
      IsTruncatedObject m ((arrowEndpoint Y i).app (op ⦋0⦌) (f.app (op ⦋0⦌) a))) :
    ∃ f₀ : A ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (truncatedObjects m Y : SSet.{u + 1}),
      f₀ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (truncatedObjects m Y).ι = f := by
  have hRange : Subcomplex.range (uncurry f) ≤ truncatedObjects m Y := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨i, a⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    have hEq : (uncurry f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j, a) =
        (arrowEndpoint Y j).app (op ⦋0⦌) (f.app (op ⦋0⦌) a) := by
      have h1 : SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm j, a) ≫ uncurry f =
          SSet.const (X := Δ[0]) a ≫ f ≫ arrowEndpoint Y j := by
        change SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm j, a) ≫ uncurry f =
          SSet.const (X := Δ[0]) a ≫ f ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) Y
        rw [comp_evalAtVertex (stdSimplex.obj₀Equiv.symm j) f, ← Category.assoc]
        apply congrArg (· ≫ uncurry f)
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const] <;> rfl
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const] at h2
      exact h2
    rw [hEq]
    exact hf a j
  let f₀ : A ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (truncatedObjects m Y : SSet.{u + 1}) :=
    curry (Subcomplex.lift (uncurry f) hRange)
  refine ⟨f₀, ?_⟩
  have hUnc : uncurry (f₀ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (truncatedObjects m Y).ι) =
      uncurry f := by
    dsimp only [f₀]
    rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
  rw [← curry_uncurry (f₀ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (truncatedObjects m Y).ι),
    hUnc, curry_uncurry]

set_option maxHeartbeats 600000 in
/-- Unified left-fibration descent for colimits in `Fun(Δ¹, τ≤m Y)`: given a diagram `d₀` and
cocone `q` in `Fun(Δ¹, τ≤m Y)` whose source and target are colimits in `τ≤m Y`, and a colimit
cone `c` of `d₀ ≫ ιArr` in `Fun(Δ¹, Y)` whose apex arrow is `k`-truncated (`-2 ≤ k ≤ m - 1`),
there exists a colimit cone `c'` of `d₀` in `Fun(Δ¹, τ≤m Y)` with `k`-truncated apex connected to
`c` by a join interval `Q` in `Fun(Δ¹, Y)` whose apex edge is Cartesian for `arrowEndpoint Y 1`. -/
private theorem exists_colimitCone_descent_truncatedObjects
    {Y K : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) [FunctorToTypes.Small.{u} K]
    {m k : ℤ} (hm : -1 ≤ m) (hk : -2 ≤ k) (hkm : k ≤ m - 1)
    {d₀ : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (truncatedObjects m Y : SSet.{u + 1})}
    {q : simplicialRightCone K ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj (truncatedObjects m Y : SSet.{u + 1})}
    (hqBase : simplicialRightConeDiagram.app K ≫ q = d₀)
    (_hqS : let : (truncatedObjects m Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
      IsColimitDiagram (q ≫ arrowEndpoint (truncatedObjects m Y : SSet.{u + 1}) 0))
    (hqT : let : (truncatedObjects m Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
      IsColimitDiagram (q ≫ arrowEndpoint (truncatedObjects m Y : SSet.{u + 1}) 1))
    {c : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y}
    (hcBase : simplicialRightConeDiagram.app K ≫ c =
      d₀ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (truncatedObjects m Y).ι)
    (hcS : IsColimitDiagram (c ≫ arrowEndpoint Y 0))
    (hcT : IsColimitDiagram (c ≫ arrowEndpoint Y 1))
    (hcApex : IsTruncatedMorphism k (arrowVertexEdge (colimitConeApex c))) :
    let X := (truncatedObjects m Y : SSet.{u + 1})
    let : X.Quasicategory := fullSubcategory_quasicategory _
    ∃ (c' : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (Q : simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y),
      simplicialRightConeDiagram.app K ≫ c' = d₀ ∧
      IsColimitDiagram c' ∧
      simplicialJoinInl K (Δ[1] : SSet.{u + 1}) ≫ Q =
        d₀ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (truncatedObjects m Y).ι ∧
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q = c ∧
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q =
        c' ≫ (ihom (Δ[1] : SSet.{u + 1})).map (truncatedObjects m Y).ι ∧
      IsCartesianEdge (arrowEndpoint Y 1) (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ Q) ∧
      IsTruncatedMorphism k (arrowVertexEdge (colimitConeApex
        (c' ≫ (ihom (Δ[1] : SSet.{u + 1})).map (truncatedObjects m Y).ι))) := by
  let X := (truncatedObjects m Y : SSet.{u + 1})
  let ι := (truncatedObjects m Y).ι
  let ιArr := (ihom (Δ[1] : SSet.{u + 1})).map ι
  let : X.Quasicategory := fullSubcategory_quasicategory _
  have hm2 : -2 ≤ m := by omega
  have hkm' : k ≤ m := by omega
  have hEndComm (i : Fin 2) : ιArr ≫ arrowEndpoint Y i = arrowEndpoint X i ≫ ι :=
    arrowEndpoint_natural ι i
  -- Step 1: Compare `c ≫ arrowEndpoint Y 1` and `q ≫ arrowEndpoint X 1 ≫ ι` via `Q_T`; its apex
  -- edge `u_T` is `(m + 1)`-connective.
  have hBaseT : simplicialRightConeDiagram.app K ≫ (c ≫ arrowEndpoint Y 1) =
      simplicialRightConeDiagram.app K ≫ ((q ≫ arrowEndpoint X 1) ≫ ι) := by
    rw [← Category.assoc, hcBase, Category.assoc, hEndComm, ← Category.assoc,
      ← Category.assoc, ← Category.assoc, hqBase]
  obtain ⟨QT, hQT0Raw, hQT1Raw⟩ := exists_joinInterval_of_isColimitDiagram
    (c ≫ arrowEndpoint Y 1) ((q ≫ arrowEndpoint X 1) ≫ ι) hBaseT rfl hcT
  have hQT0 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ QT =
      c ≫ arrowEndpoint Y 1 := hQT0Raw
  have hQT1 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ QT =
      (q ≫ arrowEndpoint X 1) ≫ ι := hQT1Raw
  have hQTBase : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) ≫ QT = (d₀ ≫ arrowEndpoint X 1) ≫ ι := by
    have h1 : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) =
        simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) :=
      (simplicialJoinInl_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2))).symm
    rw [h1, Category.assoc, hQT0, ← Category.assoc]
    change (simplicialRightConeDiagram.app K ≫ c) ≫ arrowEndpoint Y 1 = _
    rw [hcBase, Category.assoc, hEndComm, Category.assoc]
  let uT : (Δ[1] : SSet.{u + 1}) ⟶ Y := simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ QT
  have huTConn : IsNConnective (connectivityDegreeOfInt (m + 1)) (Edge.mk' (SSet.yonedaEquiv uT)) :=
    (isColimitDiagram_truncatedObjects_iff_isNConnective hY hm2
      (by rw [← Category.assoc, hcBase, Category.assoc, hEndComm, Category.assoc]) hcT
      (by rw [← Category.assoc, hqBase]) QT hQTBase hQT0 hQT1).1 hqT
  -- Step 2: Descend `colimitConeApex c` along `uT` to a Cartesian edge `e` with `k`-truncated target.
  have hv₀Tgt : (arrowEndpoint Y 1).app (op ⦋0⦌) (colimitConeApex c) =
      uT.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ uT =
        simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ c ≫ arrowEndpoint Y 1 := by
      dsimp only [uT]
      rw [← Category.assoc]
      have hFace : stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr K (Δ[1] : SSet.{u + 1}) =
          simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
            simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) :=
        (simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2))).symm
      rw [hFace, Category.assoc, hQT0]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [yonedaEquiv_δ_comp_eq_app uT 1, ← Category.assoc, SSet.yonedaEquiv_comp] at h2
    exact h2.symm
  obtain ⟨e, heOver, heSrc, heCart, heTgtTrunc⟩ :=
    exists_cartesianEdge_descent_of_isNConnective hY hm hk hkm uT huTConn
      (colimitConeApex c) hv₀Tgt hcApex
  -- Step 3: Lift `e` starting at `c` along the left fibration `Fun(Δ¹, Y)_{d₀ ≫ ιArr /} ⟶ Fun(Δ¹, Y)`.
  let dY : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y := d₀ ≫ ιArr
  let vc : (simplicialUndercategory dY) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv dY).symm ⟨c, hcBase⟩
  let π := simplicialUndercategoryProjection dY
  have hvcProj : (SSet.const vc : (Δ[0] : SSet.{u + 1}) ⟶ simplicialUndercategory dY) ≫ π =
      SSet.const (colimitConeApex c) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have h1 : SSet.const vc = (simplicialUndercategoryHomEquiv dY Δ[0]).symm ⟨c, hcBase⟩ := by
      apply SSet.yonedaEquiv.injective
      dsimp only [vc]
      rw [SSet.yonedaEquiv_const, simplicialUndercategoryVertexEquiv_symm_apply]
    rw [h1, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    rfl
  let h10 : (Δ[1] : SSet.{u + 1}).Subcomplex := horn (1 : ℕ) (0 : Fin 2)
  let i0 : (h10 : SSet.{u + 1}) ⟶ (Δ[0] : SSet.{u + 1}) :=
    stdSimplex.isTerminalObj₀.from _
  have hHornIso : h10.ι = i0 ≫ stdSimplex.δ (1 : Fin 2) := by
    ext n x
    apply stdSimplex.ext; intro a
    have hx := x.property
    simp only [h10, horn_obj, Set.mem_ofPred_eq] at hx
    change (stdSimplex.asOrderHom x.val) a = 0
    rcases Fin.eq_zero_or_eq_succ ((stdSimplex.asOrderHom x.val) a) with h0 | ⟨j, hj⟩
    · exact h0
    · exfalso
      have h1 : (stdSimplex.asOrderHom x.val) a = 1 := by
        rw [hj]; exact congrArg Fin.succ (Subsingleton.elim j 0)
      apply hx
      apply Set.eq_univ_iff_forall.2; intro b
      fin_cases b
      · exact Or.inr rfl
      · exact Or.inl ⟨a, h1⟩
  have hHornSq : CommSq (i0 ≫ SSet.const vc) h10.ι π e := by
    constructor
    rw [Category.assoc, hvcProj, hHornIso, Category.assoc]
    congr 1
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, heSrc]
  have : HasLiftingProperty h10.ι π :=
    isLeftFibration_simplicialUndercategoryProjection dY 0 (0 : Fin 2) (by decide)
  let E : (Δ[1] : SSet.{u + 1}) ⟶ simplicialUndercategory dY := hHornSq.lift
  let Q : simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
    (simplicialUndercategoryHomEquiv dY Δ[1] E).val
  have hQBase : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) ≫ Q = dY :=
    (simplicialUndercategoryHomEquiv dY Δ[1] E).property
  have hQApex : simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ Q = e := by
    dsimp only [Q]
    rw [← simplicialUndercategoryProjection_homEquiv]
    exact hHornSq.fac_right
  have hQ0 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q = c := by
    have hE0 : stdSimplex.δ (1 : Fin 2) ≫ E = SSet.const vc := by
      let v0 : (Δ[0] : SSet.{u + 1}) ⟶ (h10 : SSet.{u + 1}) :=
        Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
          rintro n _ ⟨y, rfl⟩
          simp only [h10, horn_obj, Set.mem_ofPred_eq]
          intro h
          have hmem := Set.eq_univ_iff_forall.1 h (1 : Fin 2)
          rcases hmem with ⟨a, ha⟩ | h0
          · have hZero : (stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app n y)) a = 0 := by
              change Fin.succAbove (1 : Fin 2) ((stdSimplex.asOrderHom y) a) = 0
              rw [Fin.eq_zero ((stdSimplex.asOrderHom y) a)]
              rfl
            rw [hZero] at ha; exact absurd ha (by decide)
          · exact absurd h0 (by decide))
      have hv0ι : v0 ≫ h10.ι = stdSimplex.δ (1 : Fin 2) := Subcomplex.lift_ι _ _
      have hv0i : v0 ≫ i0 = 𝟙 (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.hom_ext _ _
      calc stdSimplex.δ (1 : Fin 2) ≫ E = v0 ≫ h10.ι ≫ E := by
            rw [← Category.assoc, hv0ι]
        _ = v0 ≫ i0 ≫ SSet.const vc := by rw [hHornSq.fac_left]
        _ = SSet.const vc := by rw [← Category.assoc, hv0i, Category.id_comp]
    have h := simplicialUndercategoryHomEquiv_naturality dY (stdSimplex.δ (1 : Fin 2)) E
    rw [hE0] at h
    have hvc : (simplicialUndercategoryHomEquiv dY Δ[0] (SSet.const vc)).val = c := by
      have h1 : SSet.const vc = (simplicialUndercategoryHomEquiv dY Δ[0]).symm ⟨c, hcBase⟩ := by
        apply SSet.yonedaEquiv.injective
        dsimp only [vc]
        rw [SSet.yonedaEquiv_const, simplicialUndercategoryVertexEquiv_symm_apply]
      rw [h1, Equiv.apply_symm_apply]
    exact h.symm.trans hvc
  -- Step 4: Show `c'Y := face 1 of Q` factors through `ιArr : Fun(Δ¹, τ≤m Y) ⟶ Fun(Δ¹, Y)`.
  let c'Y : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q
  have hc'YApex : colimitConeApex c'Y = e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    dsimp only [colimitConeApex, c'Y]
    rw [← Category.assoc]
    have hFace : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) =
        stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K (Δ[1] : SSet.{u + 1}) :=
      simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2))
    change SSet.yonedaEquiv ((simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2))) ≫ Q) = _
    rw [hFace, Category.assoc, hQApex, yonedaEquiv_δ_comp_eq_app e 0]
    rfl
  have heTgt1Trunc : IsTruncatedObject m
      ((arrowEndpoint Y 1).app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
    have h1 : (arrowEndpoint Y 1).app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
        ι.app (op ⦋0⦌) (colimitConeApex (q ≫ arrowEndpoint X 1)) := by
      have h := congrArg (fun f : (Δ[1] : SSet.{u + 1}) ⟶ Y ↦
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) heOver
      change (arrowEndpoint Y 1).app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
        uT.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) at h
      rw [h]
      have h2 : stdSimplex.δ (0 : Fin 2) ≫ uT =
          simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ (q ≫ arrowEndpoint X 1) ≫ ι := by
        dsimp only [uT]
        rw [← Category.assoc]
        have hFace : stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K (Δ[1] : SSet.{u + 1}) =
            simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
              simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) :=
          (simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2))).symm
        rw [hFace, Category.assoc, hQT1]
      have h3 := congrArg SSet.yonedaEquiv h2
      rw [yonedaEquiv_δ_comp_eq_app uT 0, ← Category.assoc, SSet.yonedaEquiv_comp] at h3
      exact h3
    rw [h1]
    exact isTruncatedObject_val _
  have heTgt0Trunc : IsTruncatedObject m
      ((arrowEndpoint Y 0).app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
    isTruncatedObject_source_of_isTruncatedMorphism hkm' heTgt1Trunc heTgtTrunc
  have hc'YBase : simplicialRightConeDiagram.app K ≫ c'Y = d₀ ≫ ιArr := by
    dsimp only [c'Y]
    rw [← Category.assoc]
    have h1 : simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) =
        simplicialJoinInl K (Δ[1] : SSet.{u + 1}) :=
      simplicialJoinInl_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2))
    change (simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2))) ≫ Q = _
    rw [h1, hQBase]
  have hc'YRange (i : Fin 2) :
      Subcomplex.range (c'Y ≫ arrowEndpoint Y i) ≤ truncatedObjects m Y := by
    apply simplicialJoin_range_le_fullSubcategory
    · apply range_le_fullSubcategory_of_vertices
      intro k0
      have hEq : (simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ c'Y ≫ arrowEndpoint Y i).app
          (op ⦋0⦌) k0 =
          ι.app (op ⦋0⦌) ((arrowEndpoint X i).app (op ⦋0⦌) (d₀.app (op ⦋0⦌) k0)) := by
        rw [← Category.assoc]
        change ((simplicialRightConeDiagram.app K ≫ c'Y) ≫ arrowEndpoint Y i).app (op ⦋0⦌) k0 = _
        rw [hc'YBase, Category.assoc, hEndComm i]
        rfl
      change IsTruncatedObject m
        ((simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ c'Y ≫ arrowEndpoint Y i).app (op ⦋0⦌) k0)
      rw [hEq]
      exact isTruncatedObject_val _
    · apply range_le_fullSubcategory_of_vertices
      intro v0
      obtain rfl : v0 = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      have hEq : (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ c'Y ≫ arrowEndpoint Y i).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (arrowEndpoint Y i).app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
        rw [← hc'YApex]
        dsimp only [colimitConeApex]
        rw [← Category.assoc]
        change (arrowEndpoint Y i).app (op ⦋0⦌)
          ((simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ c'Y).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
        congr 1
        have hId0 : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) = stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
        rw [← hId0, ← SSet.yonedaEquiv_comp, Category.id_comp]
        rfl
      change IsTruncatedObject m
        ((simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ c'Y ≫ arrowEndpoint Y i).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))
      rw [hEq]
      fin_cases i
      · exact heTgt0Trunc
      · exact heTgt1Trunc
  obtain ⟨c', hc'⟩ := lift_truncatedObjects_arrow c'Y (fun w i ↦ by
    have hMem : (c'Y ≫ arrowEndpoint Y i).app (op ⦋0⦌) w ∈ (truncatedObjects m Y).obj (op ⦋0⦌) :=
      hc'YRange i (op ⦋0⦌) ⟨w, rfl⟩
    exact (mem_fullSubcategory_obj_zero _ _).1 hMem)
  have : Mono ιArr := ihom_map_mono ι
  have hc'Base : simplicialRightConeDiagram.app K ≫ c' = d₀ := by
    apply (cancel_mono ιArr).1
    rw [Category.assoc, hc', hc'YBase]
  have hc'Q1 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q = c' ≫ ιArr :=
    hc'.symm
  -- Step 5: Both source and target of `c'` are colimits in `τ≤m Y` by `isColimitDiagram_truncatedObjects_iff_isNConnective`!
  have hc'T : IsColimitDiagram (c' ≫ arrowEndpoint X 1) := by
    refine (isColimitDiagram_truncatedObjects_iff_isNConnective hY hm2
      (by rw [← Category.assoc, hcBase, Category.assoc, hEndComm, Category.assoc]) hcT
      (by rw [← Category.assoc, hc'Base]) (Q ≫ arrowEndpoint Y 1)
      (by rw [← Category.assoc, hQBase, Category.assoc, hEndComm, Category.assoc])
      (by rw [← Category.assoc, hQ0])
      (by rw [← Category.assoc, hc'Q1, Category.assoc, hEndComm, Category.assoc])).2 ?_
    rw [← Category.assoc, hQApex, heOver]
    exact huTConn
  have hc'S : IsColimitDiagram (c' ≫ arrowEndpoint X 0) := by
    refine (isColimitDiagram_truncatedObjects_iff_isNConnective hY hm2
      (by rw [← Category.assoc, hcBase, Category.assoc, hEndComm, Category.assoc]) hcS
      (by rw [← Category.assoc, hc'Base]) (Q ≫ arrowEndpoint Y 0)
      (by rw [← Category.assoc, hQBase, Category.assoc, hEndComm, Category.assoc])
      (by rw [← Category.assoc, hQ0])
      (by rw [← Category.assoc, hc'Q1, Category.assoc, hEndComm, Category.assoc])).2 ?_
    rw [← Category.assoc, hQApex]
    have hPb : IsPullbackSquare (uncurry e) :=
      (isCartesianEdge_arrowTarget_iff_isPullbackSquare e).1 heCart
    have hEndApp (i j : Fin 2) :
        Y.δ j (SSet.yonedaEquiv (e ≫ arrowEndpoint Y i)) =
          (arrowEndpoint Y i).app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j.rev)) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_δ_comp_eq_app (e ≫ arrowEndpoint Y i) j]
      rfl
    have hSlice (j : Fin 2) :
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ uncurry e =
          SSet.yonedaEquiv.symm (arrowVertexEdge (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))).edge := by
      have h2 : SSet.const (X := 𝟙_ SSet.{u + 1}) (stdSimplex.obj₀Equiv.symm j) ≫ e =
          SSet.const (X := 𝟙_ SSet.{u + 1}) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
        rw [SSet.const_comp]
      have h3 : (ρ_ (Δ[1] : SSet.{u + 1})).inv ≫
          ((Δ[1] : SSet.{u + 1}) ◁ SSet.const (X := 𝟙_ SSet.{u + 1}) (stdSimplex.obj₀Equiv.symm j)) =
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [← h3, Category.assoc, ← uncurry_natural_left, h2]
      rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
      rfl
    have hSides : IsSquareWithSides (uncurry e)
        ((arrowVertexEdge (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).ofEq
          (hEndApp 0 1).symm (hEndApp 1 1).symm)
        (Edge.mk' (SSet.yonedaEquiv (e ≫ arrowEndpoint Y 0)))
        (Edge.mk' (SSet.yonedaEquiv (e ≫ arrowEndpoint Y 1)))
        ((arrowVertexEdge (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).ofEq
          (hEndApp 0 0).symm (hEndApp 1 0).symm) := by
      constructor
      · exact (hSlice 0).symm
      · rw [Edge.mk'_edge, Equiv.symm_apply_apply]
        exact (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0) e).symm
      · rw [Edge.mk'_edge, Equiv.symm_apply_apply]
        exact (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1) e).symm
      · exact (hSlice 1).symm
    exact hY.connectivityAmbient.isNConnective_of_isPullbackSquare
      ((isPullbackSquare_swap (uncurry e)).2 hPb) hSides.swap
      (by rw [heOver]; exact huTConn)
  have hc'Colim : IsColimitDiagram c' :=
    (isColimitDiagram_arrow_iff (admitsColimitsOfShape_truncatedObjects hY hm2) c').2 ⟨hc'S, hc'T⟩
  refine ⟨c', Q, hc'Base, hc'Colim, hQBase, hQ0, hc'.symm, ?_, ?_⟩
  · rw [hQApex]; exact heCart
  · rw [hc', hc'YApex]; exact heTgtTrunc

set_option maxHeartbeats 800000 in
/-- **Unconditional locality of `k`-truncated morphisms in `τ≤m 𝒴` for `-1 ≤ m` and
`-2 ≤ k ≤ m - 1`.**
This single theorem simultaneously yields **HTT Proposition 6.4.4.7** (`m = n`, `k = n - 2`,
for every `n : ℕ`) and its sharper `n`-topos variant (`m = n - 1`, `k = n - 2`). -/
theorem isLocalMorphismClass_truncatedEdges_of_le {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {m k : ℤ} (hm : -1 ≤ m) (hk : -2 ≤ k) (hkm : k ≤ m - 1) :
    let : (truncatedObjects m Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    IsLocalMorphismClass.{u, u + 1} (truncatedEdges (truncatedObjects m Y : SSet.{u + 1}) k) := by
  let X := (truncatedObjects m Y : SSet.{u + 1})
  let ι := (truncatedObjects m Y).ι
  let ιArr := (ihom (Δ[1] : SSet.{u + 1})).map ι
  let : X.Quasicategory := fullSubcategory_quasicategory _
  have hm2 : -2 ≤ m := by omega
  have hEndComm (i : Fin 2) : ιArr ≫ arrowEndpoint Y i = arrowEndpoint X i ≫ ι :=
    arrowEndpoint_natural ι i
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have hYCart : IsCartesianFibration (arrowEndpoint Y 1) :=
    hY.connectivityAmbient.isCartesianFibration
  let : InnerFibration (arrowEndpoint Y 1) := arrowTarget_innerFibration
  -- Helper: an edge `e` of `Fun(Δ¹, τ≤m Y)` is Cartesian iff `e ≫ ιArr` is Cartesian in `Fun(Δ¹, Y)`.
  have hCartIff (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
      IsCartesianEdge (arrowEndpoint X 1) e ↔ IsCartesianEdge (arrowEndpoint Y 1) (e ≫ ιArr) := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare,
      isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    have hUnc : uncurry (e ≫ ιArr) = uncurry e ≫ ι := by
      dsimp only [ιArr]
      rw [uncurry_natural_right]
    rw [hUnc]
    change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ uncurry e) ↔
      IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ uncurry e ≫ ι)
    rw [← Category.assoc]
    refine ⟨fun h ↦ h.comp_truncatedObjects_ι hY.admitsFiniteColimits_op, fun h ↦ ?_⟩
    exact HigherToposTheory.isLimitDiagram_of_fullSubcategory (truncatedObjectProperty m Y) _ h
  -- Helper: `truncatedEdges X k` agrees with `truncatedEdges Y k` via `ιArr`.
  have hMemIff (v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌) :
      arrowVertexEquiv X v ∈ truncatedEdges X k ↔
        IsTruncatedMorphism k (arrowVertexEdge (ιArr.app (op ⦋0⦌) v)) := by
    rw [arrowVertexEquiv_mem_truncatedEdges_iff]
    refine (isTruncatedMorphism_truncatedObjects_iff hY.admitsFiniteColimits_op
      (arrowVertexEdge v)).trans ?_
    apply isTruncatedMorphism_of_edge_eq
    exact congrArg SSet.yonedaEquiv (arrowVertexEquiv_map ι v).symm
  -- Helper: smallness of `nerve (Discrete I)` and `Λ[2, 0]` and `⊥_`.
  have hSmallEmpty : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun a ↦
    have : IsEmpty ((⊥_ SSet.{u + 1}).obj a) :=
      ⟨fun x ↦ ((initialIsInitial.to ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})).app a x).property⟩
    ⟨PEmpty, ⟨Equiv.equivOfIsEmpty ((⊥_ SSet.{u + 1}).obj a) PEmpty⟩⟩
  have hSmallHorn : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun a ↦
    small_of_injective (f := fun v : (Λ[2, 0] : SSet.{u + 1}).obj a ↦ SSet.stdSimplex.objEquiv v.val)
      (fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h))
  have hUniv := isInfinityTopos_hasSmallUniversalColimits hY
  have hInitial : HasInitialObject Y := by
    let : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := hSmallEmpty
    obtain ⟨c0, _, hc0⟩ := hY.admitsSmallColimits (initial.to Y)
    exact ⟨_, (isColimitDiagram_iff_isInitial_of_isInitial
      (initialIsInitial (C := SSet.{u + 1})) c0).1 hc0⟩
  have hPushouts : AdmitsPushouts Y := by
    let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := hSmallHorn
    exact fun a ↦ hY.admitsSmallColimits a
  have hDisj : HigherToposTheory.DisjointCoproductPullback.HasDisjointCoproducts Y := by
    intro σ hInit hPush
    have hUL : HigherToposTheory.DisjointCoproductPullback.upperLeftCorner σ =
        σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
      dsimp only [HigherToposTheory.DisjointCoproductPullback.upperLeftCorner]
      rw [SSet.yonedaEquiv_comp]
      congr 1
      apply Prod.ext <;> apply stdSimplex.obj₀Equiv.injective <;> rfl
    exact (isInfinityTopos_hasDisjointCoproducts hY σ hPush (hUL ▸ hInit)).1
  refine ⟨isPullbackStableArrowClass_truncatedEdges X k, ?_, ?_⟩
  · -- Part 2: Stability under `u`-small coproducts.
    intro I hSmallI q hq0 hq1 hSummands
    let K := nerve (Discrete I)
    have hSmallK : FunctorToTypes.Small.{u} K := fun a ↦ by
      refine small_of_injective (f := fun x : K.obj a ↦
        ((x.obj ⟨0, Nat.zero_lt_succ _⟩).as : I)) ?_
      intro x y hxy
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      have h0 : x.obj i = x.obj ⟨0, Nat.zero_lt_succ _⟩ :=
        Discrete.ext (Discrete.eq_of_hom (x.map (homOfLE (Nat.zero_le _)))).symm
      have h1 : y.obj i = y.obj ⟨0, Nat.zero_lt_succ _⟩ :=
        Discrete.ext (Discrete.eq_of_hom (y.map (homOfLE (Nat.zero_le _)))).symm
      rw [h0, h1]
      exact Discrete.ext hxy
    let : FunctorToTypes.Small.{u} K := hSmallK
    let d₀ : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := simplicialRightConeDiagram.app K ≫ q
    have hYColimK : ∀ d : K ⟶ Y, ∃ c : simplicialRightCone K ⟶ Y,
        simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c :=
      fun d ↦ hY.admitsSmallColimits d
    obtain ⟨c, hcBase, hcColim⟩ :=
      exists_colimitDiagram_functorSimplicialSet (K := K) (S := (Δ[1] : SSet.{u + 1})) (D := Y)
        (d₀ ≫ ιArr) (fun _ ↦ hYColimK _)
    have ⟨hcS, hcT⟩ := (isColimitDiagram_arrow_iff hYColimK c).1 hcColim
    have hExistI : ∀ d : K ⟶ Y, ∃ c, IsInfinityColimit d c := fun d ↦ by
      obtain ⟨c', hB', hc'⟩ := hYColimK d
      refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c', hB'⟩, ?_⟩
      rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    have hcApex : IsTruncatedMorphism k (arrowVertexEdge (colimitConeApex c)) := by
      let : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := hSmallEmpty
      refine HigherToposTheory.TruncatedCoproductMorphisms.isTruncatedMorphism_coproduct
        hExistI hInitial hPushouts (hUniv (⊥_ SSet.{u + 1})) (hUniv K) hDisj hk c hcS hcT
        (fun i ↦ ?_)
      have hSumEq : HigherToposTheory.TruncatedCoproductMorphisms.summandVertex c i =
          ιArr.app (op ⦋0⦌) (HigherToposTheory.TruncatedCoproductMorphisms.summandVertex q i) := by
        rw [HigherToposTheory.TruncatedCoproductMorphisms.summandVertex_eq,
          HigherToposTheory.TruncatedCoproductMorphisms.summandVertex_eq]
        exact congrArg (fun f : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y ↦
          f.app (op ⦋0⦌) (SSet.yonedaEquiv (HigherToposTheory.discreteNerveVertex I i))) hcBase
      rw [hSumEq]
      exact (hMemIff _).1 (hSummands i)
    obtain ⟨c', -, hc'Base, hc'Colim, -, -, -, -, hc'Apex⟩ :=
      exists_colimitCone_descent_truncatedObjects hY hm hk hkm rfl hq0 hq1 hcBase hcS hcT hcApex
    have hqColim : IsColimitDiagram q :=
      (isColimitDiagram_arrow_iff (admitsColimitsOfShape_truncatedObjects hY hm2) q).2 ⟨hq0, hq1⟩
    obtain ⟨Q', hQ'0Raw, hQ'1Raw⟩ := exists_joinInterval_of_isColimitDiagram c' q hc'Base rfl hc'Colim
    have hQ'0 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q' = c' := hQ'0Raw
    have hQ'1 : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q' = q := hQ'1Raw
    have hApexIso := apexEquivalence_of_colimitCones Q' (hQ'0Raw.symm ▸ hc'Colim) (hQ'1Raw.symm ▸ hqColim)
    let hEdge : Edge (colimitConeApex c') (colimitConeApex q) :=
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ Q'))).ofEq
        (by
          dsimp only [colimitConeApex]
          change _ = SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ c')
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have hFace : stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr K (Δ[1] : SSet.{u + 1}) =
              simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
                simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) :=
            (simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2))).symm
          rw [hFace, Category.assoc, hQ'0])
        (by
          dsimp only [colimitConeApex]
          change _ = SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ q)
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have hFace : stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K (Δ[1] : SSet.{u + 1}) =
              simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
                simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) :=
            (simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2))).symm
          rw [hFace, Category.assoc, hQ'1])
    have hIsoE : IsIso (homMk hEdge) :=
      (isIso_homMk_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ Q')))
        (f' := hEdge) rfl).1 hApexIso
    have hIsoY : IsIso (homMk (hEdge.map ιArr)) := by
      rw [← mapHomotopyCategory_map_homMk]
      exact Functor.map_isIso (mapHomotopyCategory ιArr) (homMk hEdge)
    have hc'ApexEq : colimitConeApex (c' ≫ ιArr) = ιArr.app (op ⦋0⦌) (colimitConeApex c') := by
      dsimp only [colimitConeApex]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rw [hc'ApexEq] at hc'Apex
    obtain ⟨eInv, heInv⟩ := exists_edge_of_homotopyCategory_hom (asIso (homMk (hEdge.map ιArr))).inv
    have heInvIso : IsIso (homMk eInv) := by rw [heInv]; infer_instance
    have heInvCart : IsCartesianEdge (arrowEndpoint Y 1) (SSet.yonedaEquiv.symm eInv.edge) := by
      have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint Y 1)
        eInv).1 heInvIso).1
      rwa [isPCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared] at h
    have hqApexMem : arrowVertexEquiv Y (ιArr.app (op ⦋0⦌) (colimitConeApex q)) ∈ truncatedEdges Y k := by
      have hPb := isPullbackStableArrowClass_truncatedEdges Y k (SSet.yonedaEquiv.symm eInv.edge)
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 heInvCart)
        (by
          rw [stdSimplex.δ_comp_yonedaEquiv_symm, eInv.tgt_eq, SSet.yonedaEquiv_symm_zero,
            SSet.yonedaEquiv_const]
          exact (arrowVertexEquiv_mem_truncatedEdges_iff (k := k) _).2 hc'Apex)
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, eInv.src_eq, SSet.yonedaEquiv_symm_zero,
        SSet.yonedaEquiv_const] at hPb
      exact hPb
    exact (hMemIff _).2 ((arrowVertexEquiv_mem_truncatedEdges_iff (k := k) _).1 hqApexMem)
  · -- Part 3: Pushout descent.
    intro qSq hqS hqT hN hW h00 h10 h01
    let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := hSmallHorn
    let q : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      horn20RightConeIsoSquare.hom ≫ qSq
    let d₀ : (Λ[2, 0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ q
    have hq0Colim : IsColimitDiagram (q ≫ arrowEndpoint X 0) := by
      dsimp only [q]; rw [Category.assoc]; exact hqS
    have hq1Colim : IsColimitDiagram (q ≫ arrowEndpoint X 1) := by
      dsimp only [q]; rw [Category.assoc]; exact hqT
    have hYColimHorn : ∀ d : (Λ[2, 0] : SSet.{u + 1}) ⟶ Y,
        ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u + 1}) ⟶ Y,
          simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ c = d ∧ IsColimitDiagram c :=
      fun d ↦ hY.admitsSmallColimits d
    obtain ⟨c, hcBase, hcColim⟩ :=
      exists_colimitDiagram_functorSimplicialSet (K := (Λ[2, 0] : SSet.{u + 1}))
        (S := (Δ[1] : SSet.{u + 1})) (D := Y) (d₀ ≫ ιArr) (fun _ ↦ hYColimHorn _)
    have ⟨hcS, hcT⟩ := (isColimitDiagram_arrow_iff hYColimHorn c).1 hcColim
    let cSq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
      horn20RightConeIsoSquare.inv ≫ c
    have hcSqEq : horn20RightConeIsoSquare.hom ≫ cSq = c := by
      dsimp only [cSq]; rw [Iso.hom_inv_id_assoc]
    have hcSqPush : IsPushoutSquare cSq := by
      change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ cSq)
      rw [hcSqEq]; exact hcColim
    have hBaseMatch : simplicialJoinInl (Λ[2, 0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
        horn20RightConeIsoSquare.hom ≫ cSq =
        simplicialJoinInl (Λ[2, 0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          horn20RightConeIsoSquare.hom ≫ (qSq ≫ ιArr) := by
      rw [hcSqEq]
      change simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u + 1}) ≫ c = _
      rw [hcBase]
      dsimp only [d₀, q]
      rw [Category.assoc, Category.assoc]
      rfl
    have hNW_H : squareHorizontal 0 ≫ cSq = (squareHorizontal 0 ≫ qSq) ≫ ιArr := by
      rw [← horn20RightCone_topEdge, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, hBaseMatch]
    have hNW_V : squareVertical 0 ≫ cSq = (squareVertical 0 ≫ qSq) ≫ ιArr := by
      rw [← horn20RightCone_leftEdge, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, hBaseMatch]
    have hcN : IsCartesianEdge (arrowEndpoint Y 1) (squareHorizontal 0 ≫ cSq) := by
      rw [hNW_H]; exact (hCartIff _).1 hN
    have hcW : IsCartesianEdge (arrowEndpoint Y 1) (squareVertical 0 ≫ cSq) := by
      rw [hNW_V]; exact (hCartIff _).1 hW
    have ⟨hcSouth, hcEast⟩ := isInfinityTopos_arrowPushoutDescent hY cSq hcSqPush hcN hcW
    have hc00 : IsTruncatedMorphism k (arrowVertexEdge
        (cSq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))) := by
      have hEq : cSq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) =
          ιArr.app (op ⦋0⦌) (qSq.app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
        have h := congrArg (fun f : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj Y ↦
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hNW_H
        exact h
      rw [hEq]; exact (hMemIff _).1 h00
    have hc10 : IsTruncatedMorphism k (arrowVertexEdge
        (cSq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0))) := by
      have hEq : cSq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) =
          ιArr.app (op ⦋0⦌) (qSq.app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) := by
        have h := congrArg (fun f : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj Y ↦
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hNW_H
        exact h
      rw [hEq]; exact (hMemIff _).1 h10
    have hc01 : IsTruncatedMorphism k (arrowVertexEdge
        (cSq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1))) := by
      have hEq : cSq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) =
          ιArr.app (op ⦋0⦌) (qSq.app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) := by
        have h := congrArg (fun f : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj Y ↦
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hNW_V
        exact h
      rw [hEq]; exact (hMemIff _).1 h01
    have hcSqPushS : IsPushoutSquare (cSq ≫ arrowEndpoint Y 0) := by
      change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ cSq ≫ arrowEndpoint Y 0)
      rw [← Category.assoc, hcSqEq]; exact hcS
    have hcSqPushT : IsPushoutSquare (cSq ≫ arrowEndpoint Y 1) := by
      change IsColimitDiagram (horn20RightConeIsoSquare.hom ≫ cSq ≫ arrowEndpoint Y 1)
      rw [← Category.assoc, hcSqEq]; exact hcT
    have hc11 : IsTruncatedMorphism k (arrowVertexEdge
        (cSq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1))) :=
      isTruncatedMorphism_pushout_of_cartesian hY hk cSq hcSqPushT hcSqPushS hcN hcW hc10 hc01
    have hcApexEq11 : colimitConeApex c =
        cSq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
      have h1 : simplicialJoinInr (Λ[2, 0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫ c =
          SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) ≫ cSq := by
        rw [← hcSqEq, ← Category.assoc]
        congr 1
        apply (cancel_mono squareIsoNerve.hom).1
        rw [Category.assoc, horn20RightConeIsoSquare_hom_inr]
        apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp (SSet.const _), SSet.yonedaEquiv_const] at h2
      exact h2
    obtain ⟨c', Q, hc'Base, hc'Colim, -, hQ0, hQ1, hQCart, hc'Apex⟩ :=
      exists_colimitCone_descent_truncatedObjects hY hm hk hkm rfl hq0Colim hq1Colim
        hcBase hcS hcT (hcApexEq11.symm ▸ hc11)
    have hqColim : IsColimitDiagram q :=
      (isColimitDiagram_arrow_iff (admitsColimitsOfShape_truncatedObjects hY hm2) q).2
        ⟨hq0Colim, hq1Colim⟩
    let k1 : (Λ[2, 0] : SSet.{u + 1}) _⦋0⦌ :=
      (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₁).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hk1 : stdSimplex.obj₀Equiv k1.val = (1 : Fin 3) := rfl
    let k2 : (Λ[2, 0] : SSet.{u + 1}) _⦋0⦌ :=
      (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₀.ι₀₂).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hk2 : stdSimplex.obj₀Equiv k2.val = (2 : Fin 3) := rfl
    have hqSouth : IsCartesianEdge (arrowEndpoint X 1) (squareHorizontal 1 ≫ qSq) := by
      have hLegC : IsCartesianEdge (arrowEndpoint Y 1)
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k2 ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c) := by
        rw [← hcSqEq, ← Category.assoc, ← Category.assoc,
          rightConeEdge_comp_horn20RightConeIsoSquare_eq_horizontal k2 hk2]
        exact hcSouth
      have hLegC'Y : IsCartesianEdge (arrowEndpoint Y 1)
          (((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k2 ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c') ≫ ιArr) := by
        rw [Category.assoc, Category.assoc]
        have h := (isCartesianEdge_coneLeg_iff_of_joinInterval (arrowEndpoint Y 1) Q hQCart
          (SSet.const k2)).1
        rw [hQ0, hQ1] at h
        exact h hLegC
      have hLegC' : IsCartesianEdge (arrowEndpoint X 1)
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k2 ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c') :=
        (hCartIff _).2 hLegC'Y
      have hLegQ : IsCartesianEdge (arrowEndpoint X 1)
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k2 ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ q) :=
        (isCartesianEdge_coneLeg_iff_of_same_base (arrowEndpoint X 1) hc'Base hc'Colim hqColim
          (SSet.const k2)).1 hLegC'
      dsimp only [q] at hLegQ
      rwa [← Category.assoc, ← Category.assoc,
        rightConeEdge_comp_horn20RightConeIsoSquare_eq_horizontal k2 hk2] at hLegQ
    have hqEast : IsCartesianEdge (arrowEndpoint X 1) (squareVertical 1 ≫ qSq) := by
      have hLegC : IsCartesianEdge (arrowEndpoint Y 1)
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k1 ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c) := by
        rw [← hcSqEq, ← Category.assoc, ← Category.assoc,
          rightConeEdge_comp_horn20RightConeIsoSquare_eq_vertical k1 hk1]
        exact hcEast
      have hLegC'Y : IsCartesianEdge (arrowEndpoint Y 1)
          (((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k1 ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c') ≫ ιArr) := by
        rw [Category.assoc, Category.assoc]
        have h := (isCartesianEdge_coneLeg_iff_of_joinInterval (arrowEndpoint Y 1) Q hQCart
          (SSet.const k1)).1
        rw [hQ0, hQ1] at h
        exact h hLegC
      have hLegC' : IsCartesianEdge (arrowEndpoint X 1)
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k1 ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c') :=
        (hCartIff _).2 hLegC'Y
      have hLegQ : IsCartesianEdge (arrowEndpoint X 1)
          ((simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (SSet.const k1 ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ q) :=
        (isCartesianEdge_coneLeg_iff_of_same_base (arrowEndpoint X 1) hc'Base hc'Colim hqColim
          (SSet.const k1)).1 hLegC'
      dsimp only [q] at hLegQ
      rwa [← Category.assoc, ← Category.assoc,
        rightConeEdge_comp_horn20RightConeIsoSquare_eq_vertical k1 hk1] at hLegQ
    obtain ⟨Q', hQ'0Raw, hQ'1Raw⟩ := exists_joinInterval_of_isColimitDiagram c' q hc'Base rfl hc'Colim
    have hQ'0 : simplicialJoinBifunctor.map (𝟙 (Λ[2, 0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Q' = c' := hQ'0Raw
    have hQ'1 : simplicialJoinBifunctor.map (𝟙 (Λ[2, 0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Q' = q := hQ'1Raw
    have hApexIso := apexEquivalence_of_colimitCones Q' (hQ'0Raw.symm ▸ hc'Colim) (hQ'1Raw.symm ▸ hqColim)
    let hEdge : Edge (colimitConeApex c') (colimitConeApex q) :=
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr (Λ[2, 0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫ Q'))).ofEq
        (by
          dsimp only [colimitConeApex]
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have hFace : stdSimplex.δ (1 : Fin 2) ≫
                simplicialJoinInr (Λ[2, 0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) =
              simplicialJoinInr (Λ[2, 0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
                simplicialJoinBifunctor.map (𝟙 (Λ[2, 0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (1 : Fin 2)) :=
            (simplicialJoinInr_naturality (𝟙 (Λ[2, 0] : SSet.{u + 1})) (stdSimplex.δ (1 : Fin 2))).symm
          rw [hFace, Category.assoc, hQ'0]; rfl)
        (by
          dsimp only [colimitConeApex]
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have hFace : stdSimplex.δ (0 : Fin 2) ≫
                simplicialJoinInr (Λ[2, 0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) =
              simplicialJoinInr (Λ[2, 0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
                simplicialJoinBifunctor.map (𝟙 (Λ[2, 0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) :=
            (simplicialJoinInr_naturality (𝟙 (Λ[2, 0] : SSet.{u + 1})) (stdSimplex.δ (0 : Fin 2))).symm
          rw [hFace, Category.assoc, hQ'1]; rfl)
    have hIsoE : IsIso (homMk hEdge) :=
      (isIso_homMk_of_edge_eq
        (f := Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr (Λ[2, 0] : SSet.{u + 1}) Δ[1] ≫ Q')))
        (f' := hEdge) rfl).1 hApexIso
    have hIsoY : IsIso (homMk (hEdge.map ιArr)) := by
      rw [← mapHomotopyCategory_map_homMk]
      exact Functor.map_isIso (mapHomotopyCategory ιArr) (homMk hEdge)
    have hc'ApexEq : colimitConeApex (c' ≫ ιArr) = ιArr.app (op ⦋0⦌) (colimitConeApex c') := by
      dsimp only [colimitConeApex]
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rw [hc'ApexEq] at hc'Apex
    obtain ⟨eInv, heInv⟩ := exists_edge_of_homotopyCategory_hom (asIso (homMk (hEdge.map ιArr))).inv
    have heInvIso : IsIso (homMk eInv) := by rw [heInv]; infer_instance
    have heInvCart : IsCartesianEdge (arrowEndpoint Y 1) (SSet.yonedaEquiv.symm eInv.edge) := by
      have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint Y 1)
        eInv).1 heInvIso).1
      rwa [isPCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared] at h
    have hqApexMem : arrowVertexEquiv Y (ιArr.app (op ⦋0⦌) (colimitConeApex q)) ∈ truncatedEdges Y k := by
      have hPb := isPullbackStableArrowClass_truncatedEdges Y k (SSet.yonedaEquiv.symm eInv.edge)
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 heInvCart)
        (by
          rw [stdSimplex.δ_comp_yonedaEquiv_symm, eInv.tgt_eq, SSet.yonedaEquiv_symm_zero,
            SSet.yonedaEquiv_const]
          exact (arrowVertexEquiv_mem_truncatedEdges_iff (k := k) _).2 hc'Apex)
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, eInv.src_eq, SSet.yonedaEquiv_symm_zero,
        SSet.yonedaEquiv_const] at hPb
      exact hPb
    have hqApexTrunc : IsTruncatedMorphism k (arrowVertexEdge (ιArr.app (op ⦋0⦌) (colimitConeApex q))) :=
      (arrowVertexEquiv_mem_truncatedEdges_iff (k := k) _).1 hqApexMem
    have hqApexEq11 : colimitConeApex q =
        qSq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
      have h1 : simplicialJoinInr (Λ[2, 0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫ q =
          SSet.const (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) ≫ qSq := by
        dsimp only [q]
        rw [← Category.assoc]
        congr 1
        apply (cancel_mono squareIsoNerve.hom).1
        rw [Category.assoc, horn20RightConeIsoSquare_hom_inr]
        apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp (SSet.const _), SSet.yonedaEquiv_const] at h2
      exact h2
    rw [hqApexEq11] at hqApexTrunc
    exact ⟨hqSouth, hqEast, (hMemIff _).2 hqApexTrunc⟩

/-- **HTT Proposition 6.4.4.7** (finite `n : ℕ`): let `𝒴` be an `∞`-topos and let `𝒳 = τ≤n 𝒴`.
Then the class of `(n - 2)`-truncated morphisms in `𝒳` is local. -/
theorem proposition_6_4_4_7 {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ) :
    let : (truncatedObjects (n : ℤ) Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    IsLocalMorphismClass.{u, u + 1}
      (truncatedEdges (truncatedObjects (n : ℤ) Y : SSet.{u + 1}) ((n : ℤ) - 2)) :=
  isLocalMorphismClass_truncatedEdges_of_le hY (m := (n : ℤ)) (k := (n : ℤ) - 2)
    (by omega) (by omega) (by omega)

/-- **HTT Proposition 6.4.4.7 (`n = ∞`)**: in any `∞`-topos `𝒴`, the class of all morphisms
(`Set.univ`) is local. -/
theorem proposition_6_4_4_7_top {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    IsLocalMorphismClass.{u, u + 1} (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ Y)) := by
  refine ⟨fun _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial, ?_⟩
  intro q hq0 hq1 hN hW _ _ _
  have hPush : IsPushoutSquare q :=
    (isPushoutSquare_arrow_iff (fun d ↦ by
      let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{u + 1}) := fun a ↦
        small_of_injective (f := fun v : (Λ[2, 0] : SSet.{u + 1}).obj a ↦ SSet.stdSimplex.objEquiv v.val)
          (fun _ _ h ↦ Subtype.ext (SSet.stdSimplex.objEquiv.injective h))
      exact hY.admitsSmallColimits d) q).2 ⟨hq0, hq1⟩
  have ⟨hS, hE⟩ := isInfinityTopos_arrowPushoutDescent hY q hPush hN hW
  exact ⟨hS, hE, trivial⟩

/-- **Sharper `n`-topos form of HTT Proposition 6.4.4.7**: for any `∞`-topos `𝒴` and `n : ℕ`,
the class of `(n - 2)`-truncated morphisms in the `n`-topos `τ≤(n - 1) 𝒴` is local. -/
theorem proposition_6_4_4_7_nTopos {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ) :
    let : (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    IsLocalMorphismClass.{u, u + 1}
      (truncatedEdges (truncatedObjects ((n : ℤ) - 1) Y : SSet.{u + 1}) ((n : ℤ) - 2)) :=
  isLocalMorphismClass_truncatedEdges_of_le hY (m := (n : ℤ) - 1) (k := (n : ℤ) - 2)
    (by omega) (by omega) (by omega)

end LocalMorphismClass

end

end HigherToposTheory.TruncatedSubcategoryLocalMorphisms
