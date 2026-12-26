module

public import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.JoyalNotRightProper
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter6.InfinitySubobjects
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import HigherToposTheory.Chapter7.ArrowsOverEdge
import HigherToposTheory.Chapter7.ArrowsOverEdgeFibres
import HigherToposTheory.Chapter7.EckmannHiltonGroupObjects
import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
-- `import all` is required because `BandedGerbeCompatibility.constantSliceGrpObj` /
-- `pullbackConstantSliceAtFinalIso` and `HomotopyGroupMapLaws.SlicePullback.compIso` / `idIso`
-- expose internal slice-pullback constructions needed for naturality and banding transport.
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces

/-!
# Slice pullback descent and slice-level Eilenberg–MacLane naturality for HTT Lemma 7.2.2.24

This module develops the slice-pullback descent and slice-level naturality infrastructure needed to
derive the canonical banding of `K(A, n)` and complete the exact printed statement of
[HTT Lemma 7.2.2.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=750) (April 9, 2017,
printed pp. 732–733) in any `∞`-topos `X` for all `n = m + 1 ≥ 1` (including `n = 1`):

1. **Section 1 (`EffectiveEpiSlicePullback`)** — conservativity and faithfulness on `0`-truncated
   objects of slice pullback `P.functor : X_{/z} ⟶ X_{/t}` along any effective epimorphism
   `e : t ⟶ z`, together with preservation of finite products by `P.functor` and detection of
   `IsMonHom` along effective epimorphisms.
2. **Section 2 (`SlicePullbackNaturalityAndConstantPullback`)** — naturality and `IsMonHom`
   compatibility of `SlicePullback.compIso`, `SlicePullback.idIso`, pullback along an equivalence,
   the square comparison `slicePullbackFibreSquareNatIso`, and the canonical group-object
   isomorphism `(!_K)^*(v) ≅ K × A` in `h(X_{/K})`.
3. **Section 3 (`SliceNaturalityOfFiberIso`)** — slice-level comparison of family slice pullbacks
   with pointwise evaluation (`cube_slice_comparison`) and `EMSliceNaturalData`, packaging
   `PureProp72212Input` together with slice-level naturality of `fiberIso` on edges of `EM_{m+1}(X)`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.PointedGroupEMDefinition
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge arrowVertexOfEdge_eq
    arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one boundaryLastVertex
    exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory.BandedGerbeSliceDescent

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-! ## Section 1: Conservativity, faithfulness, and monoid-hom detection along effective epis -/

section EffectiveEpiSlicePullback

omit [X.Quasicategory] in
theorem isCategoricalEquivalence_sliceProjection_of_isFinal
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) := by
  have htriv : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalence_of_rlp_monomorphisms htriv)

/-- Every point `p : t ⟶ z` from a final object `t` into an `(m + 1)`-gerbe `z` in an `∞`-topos
`X` is an effective epimorphism. -/
theorem isEffectiveEpimorphism_point_of_isGerbe (hX : IsInfinityTopos.{u, u + 1} X)
    {m : ℕ} {t z : X _⦋0⦌} (ht : IsFinal X t) (hz : IsGerbe (m + 1) z) (p : Edge t z) :
    IsEffectiveEpimorphism p := by
  have h1 : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) z :=
    isNConnectiveObject_one_of_isGerbe_succ hz
  obtain ⟨t', s, ht', hs⟩ := (isNConnectiveObject_iff_exists).1 h1
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
  obtain ⟨hterm'⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht')).isTerminal_homotopyCategory
  let iso : HomotopyCategory.mk t ≅ HomotopyCategory.mk t' :=
    { hom := hterm'.from _
      inv := hterm.from _
      hom_inv_id := hterm.hom_ext _ _
      inv_hom_id := hterm'.hom_ext _ _ }
  obtain ⟨h, hh⟩ : ∃ h : Edge t t', homMk h = iso.hom :=
    exists_edge_of_homotopyCategory_hom iso.hom
  have hcomp : homMk p ≫ homMk s = homMk h := hterm'.hom_ext _ _
  have hIsoH : IsIso (homMk h) := by
    rw [hh]
    exact Iso.isIso_hom iso
  have h0 : IsNConnective ((0 : ℕ) : WithTop ℕ) p :=
    hX.connectivityAmbient.isNConnective_of_comp_of_succ hcomp hs
      (isNConnective_of_isIso h hIsoH _)
  exact (isNConnective_zero_iff p).1 h0

/-- **Conservativity of slice pullback along an effective epimorphism.** If `e : t ⟶ z` is an
effective epimorphism in an `∞`-topos `X`, `P` is a slice pullback along `e`, and a morphism
`φ : a ⟶ b` in `h(X_{/z})` pulls back to an isomorphism `P.functor(φ)` in `h(X_{/t})`, then `φ`
is an isomorphism in `h(X_{/z})`. -/
theorem isIso_of_slicePullback_effectiveEpimorphism (hX : IsInfinityTopos.{u, u + 1} X)
    {t z : X _⦋0⦌} {e : Edge t z} (he : IsEffectiveEpimorphism e)
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {a b : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b)
    (hφ : IsIso ((SSet.mapHomotopyCategory P.functor).map φ)) :
    IsIso φ := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨σ, rfl⟩ : ∃ σ : Edge a b, homMk σ = φ := exists_edge_of_homotopyCategory_hom φ
  have hIsoPt : IsIso (homMk ((σ.map P.functor).map (simplicialOvercategoryProjection _))) := by
    have h1 : homMk ((σ.map P.functor).map (simplicialOvercategoryProjection _)) =
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map
          ((SSet.mapHomotopyCategory P.functor).map (homMk σ)) := rfl
    rw [h1]
    exact Functor.map_isIso _ _
  have hTruncPt : IsTruncatedMorphism (-2)
      ((σ.map P.functor).map (simplicialOvercategoryProjection _)) :=
    (isTruncatedMorphism_neg_two_iff_isIso _).2 hIsoPt
  have hTruncPz : IsTruncatedMorphism (-2) (σ.map (simplicialOvercategoryProjection _)) :=
    isTruncatedMorphism_of_slicePullback
      hX.connectivityAmbient.hasUniversalColimitsOfShape
      hX.connectivityAmbient.exists_isInfinityColimit he P (-2) σ hTruncPt
  have hTrunc : IsTruncatedMorphism (-2) σ :=
    ((isRightFibration_simplicialOvercategoryProjection _).isTruncatedMorphism_map_iff (-2) σ).2
      hTruncPz
  exact (isTruncatedMorphism_neg_two_iff_isIso σ).1 hTrunc

/-- **Conservativity of `slicePullbackFibreFunctor` along an effective epimorphism from a final
object.** -/
theorem isIso_of_slicePullbackFibreFunctor_effectiveEpimorphism (hX : IsInfinityTopos.{u, u + 1} X)
    {t z : X _⦋0⦌} (ht : IsFinal X t) {e : Edge t z} (he : IsEffectiveEpimorphism e)
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {a b : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b)
    (hφ : IsIso ((slicePullbackFibreFunctor P).map φ)) :
    IsIso φ := by
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hEqv := isCategoricalEquivalence_sliceProjection_of_isFinal ht
  have : (SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).IsEquivalence :=
    hEqv.isEquivalence_mapHomotopyCategory
  have hComp : (slicePullbackFibreFunctor P).map φ =
      (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).map
        ((SSet.mapHomotopyCategory P.functor).map φ) := by
    obtain ⟨σ, rfl⟩ : ∃ σ : Edge a b, homMk σ = φ := exists_edge_of_homotopyCategory_hom φ
    rfl
  have hIsoMap : IsIso ((SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).map
      ((SSet.mapHomotopyCategory P.functor).map φ)) := hComp ▸ hφ
  have hPφ : IsIso ((SSet.mapHomotopyCategory P.functor).map φ) :=
    isIso_of_reflects_iso _ (SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)))
  exact isIso_of_slicePullback_effectiveEpimorphism hX he P φ hPφ

set_option maxHeartbeats 400000 in
/-- **Faithfulness of slice pullback along an effective epimorphism on `0`-truncated targets.**
If `e : t ⟶ z` is an effective epimorphism in an `∞`-topos `X`, `P` is a slice pullback along `e`,
and `b` is a `0`-truncated object of `X_{/z}`, then `P.functor` is faithful on morphisms into `b`. -/
theorem injective_map_slicePullback_of_isTruncatedObject_zero (hX : IsInfinityTopos.{u, u + 1} X)
    {t z : X _⦋0⦌} {e : Edge t z} (he : IsEffectiveEpimorphism e)
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {a b : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (hb : IsTruncatedObject 0 b)
    {f g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b}
    (hfg : (SSet.mapHomotopyCategory P.functor).map f =
      (SSet.mapHomotopyCategory P.functor).map g) :
    f = g := by
  let Dz := simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let Dt := simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Dz.Quasicategory := quasicategory_simplicialOvercategory _
  let : Dt.Quasicategory := quasicategory_simplicialOvercategory _
  have hCocart : IsCocartesianFibration (ArrowsOver.toInterval e) :=
    isCocartesianFibration_of_isPullback
      (IsPullback.of_hasPullback (arrowEndpoint X 1) (SSet.yonedaEquiv.symm e.edge))
      (isCocartesianFibration_arrowEndpoint_one X)
  obtain ⟨_, hLift⟩ := (isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hCocart
  let u₀ : (ArrowsOver e) _⦋0⦌ := (ArrowsOver.ofSource e).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)
  have hu₀ : (SSet.const u₀ : (Δ[0] : SSet.{u + 1}) ⟶ ArrowsOver e) ≫ ArrowsOver.toInterval e =
      stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u + 1}) := by
    rw [Category.comp_id]
    have h1 : (SSet.const u₀ : (Δ[0] : SSet.{u + 1}) ⟶ ArrowsOver e) =
        (SSet.const (P.functor.app (op ⦋0⦌) a) : (Δ[0] : SSet.{u + 1}) ⟶ Dt) ≫
          ArrowsOver.ofSource e := by
      rw [SSet.const_comp]
    rw [h1, Category.assoc, ArrowsOver.ofSource_toInterval, SSet.comp_const]
    exact stdSimplex.δ_one_eq_const.symm
  obtain ⟨Kmap, hK0, hKint, hKcocart⟩ := hLift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const u₀) hu₀
  let K1_arrow : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌ :=
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ Kmap ≫ ArrowsOver.toArrow e)
  have hK1_tgt : (arrowEndpoint X 1).app (op ⦋0⦌) K1_arrow = z := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ Kmap ≫ ArrowsOver.toArrow e ≫ arrowEndpoint X 1 =
        SSet.const z := by
      rw [pullback.condition, ← Category.assoc Kmap, hKint, Category.id_comp]
      rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_const] at h2
    have h3 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ Kmap ≫ ArrowsOver.toArrow e ≫
        arrowEndpoint X 1) = (arrowEndpoint X 1).app (op ⦋0⦌) K1_arrow := by
      dsimp only [K1_arrow]
      rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)),
        ← Category.assoc (stdSimplex.δ (0 : Fin 2) ≫ Kmap), SSet.yonedaEquiv_comp, Category.assoc]
    exact h3.symm.trans h2
  let a' : Dz _⦋0⦌ := overcategoryVertex ((arrowVertexEdge K1_arrow).ofEq rfl hK1_tgt)
  have hK_tgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ Kmap) =
      (ArrowsOver.ofTarget e).app (op ⦋0⦌) a' := by
    have hArr : stdSimplex.δ (0 : Fin 2) ≫ Kmap ≫ ArrowsOver.toArrow e =
        (SSet.const a' : (Δ[0] : SSet.{u + 1}) ⟶ Dz) ≫ ArrowsOver.ofTarget e ≫ ArrowsOver.toArrow e := by
      rw [ArrowsOver.ofTarget_toArrow, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      change K1_arrow = (overcategoryArrow (SSet.const z)).app (op ⦋0⦌) a'
      apply (arrowVertexEquiv X).injective
      apply SSet.yonedaEquiv.injective
      change (arrowVertexEdge K1_arrow).edge =
        (arrowVertexEdge ((overcategoryArrow (SSet.const z)).app (op ⦋0⦌) a')).edge
      rw [arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex]
      rfl
    have hInt : stdSimplex.δ (0 : Fin 2) ≫ Kmap ≫ ArrowsOver.toInterval e =
        (SSet.const a' : (Δ[0] : SSet.{u + 1}) ⟶ Dz) ≫ ArrowsOver.ofTarget e ≫ ArrowsOver.toInterval e := by
      rw [hKint, Category.comp_id, ArrowsOver.ofTarget_toInterval, SSet.comp_const]
      exact stdSimplex.δ_zero_eq_const
    have hEq : stdSimplex.δ (0 : Fin 2) ≫ Kmap =
        (SSet.const a' : (Δ[0] : SSet.{u + 1}) ⟶ Dz) ≫ ArrowsOver.ofTarget e := by
      apply pullback.hom_ext
      · simpa only [Category.assoc] using hArr
      · simpa only [Category.assoc] using hInt
    rw [hEq, SSet.const_comp, SSet.yonedaEquiv_const]
  have hK_src : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ Kmap) = u₀ := by
    rw [hK0, SSet.yonedaEquiv_const]
  let K : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a))
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌) a') :=
    Edge.mk (SSet.yonedaEquiv Kmap)
      ((stdSimplex.yonedaEquiv_δ_comp Kmap (1 : Fin 2)).symm.trans hK_src)
      ((stdSimplex.yonedaEquiv_δ_comp Kmap (0 : Fin 2)).symm.trans hK_tgt)
  have hK_cocart : IsCocartesianEdge (ArrowsOver.toInterval e) (SSet.yonedaEquiv.symm K.edge) := by
    change IsCocartesianEdge (ArrowsOver.toInterval e) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv Kmap))
    rw [Equiv.symm_apply_apply]
    exact hKcocart
  obtain ⟨ε, hε⟩ := (ArrowsOver.bijective_homMk_comp_ofTarget K hK_cocart a).2
    (homMk (P.overEdge a))
  obtain ⟨eε, rfl⟩ : ∃ eε : Edge a' a, homMk eε = ε := exists_edge_of_homotopyCategory_hom ε
  have hA : (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofSource e).app (op ⦋0⦌)
      (P.functor.app (op ⦋0⦌) a)) =
      (simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source e) (op ⦋0⦌)) _
  have hB : (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofTarget e).app (op ⦋0⦌) a') =
      (simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) a' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source e) (op ⦋0⦌)) a'
  have hC : (ArrowsOver.source e).app (op ⦋0⦌) ((ArrowsOver.ofTarget e).app (op ⦋0⦌) a) =
      (simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source e) (op ⦋0⦌)) a
  let K' : Edge ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a))
      ((simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) a') :=
    (K.map (ArrowsOver.source e)).ofEq hA hB
  have hε_src : homMk K' ≫ homMk (eε.map (simplicialOvercategoryProjection (SSet.const z))) =
      homMk (P.edge a) := by
    dsimp only at hε
    have h1 := congrArg (homotopyCategoryMap (ArrowsOver.source e)) hε
    rw [homotopyCategoryMap_comp, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk,
      homotopyCategoryMap_homMk, homotopyCategoryMap_homMk] at h1
    have hEq_P : ((P.overEdge a).map (ArrowsOver.source e)).edge = (P.edge a).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, P.yonedaEquiv_symm_overEdge,
        Category.assoc, SlicePullback.overMap, ArrowsOver.source,
        ← Category.assoc (pullback.lift _ _ _), pullback.lift_fst]
      exact (P.yonedaEquiv_symm_edge a).symm
    have hEq_ε : ((eε.map (ArrowsOver.ofTarget e)).map (ArrowsOver.source e)).edge =
        (eε.map (simplicialOvercategoryProjection (SSet.const z))).edge := by
      change ((ArrowsOver.ofTarget e ≫ ArrowsOver.source e).app (op ⦋1⦌)) eε.edge = _
      rw [ArrowsOver.ofTarget_source e]
      rfl
    have hKey {x₁ x₂ y₁ y₂ w₁ w₂ : X _⦋0⦌}
        (hx : x₁ = x₂) (hy : y₁ = y₂) (hw : w₁ = w₂)
        {ab₁ : Edge x₁ y₁} {ab₂ : Edge x₂ y₂} (hab : ab₁.edge = ab₂.edge)
        {bc₁ : Edge y₁ w₁} {bc₂ : Edge y₂ w₂} (hbc : bc₁.edge = bc₂.edge)
        {ac₁ : Edge x₁ w₁} {ac₂ : Edge x₂ w₂} (hac : ac₁.edge = ac₂.edge)
        (h : homMk ab₁ ≫ homMk bc₁ = homMk ac₁) :
        homMk ab₂ ≫ homMk bc₂ = homMk ac₂ := by
      subst hx hy hw
      rw [← Edge.ext hab, ← Edge.ext hbc, ← Edge.ext hac]
      exact h
    exact hKey hA hB hC rfl hEq_ε hEq_P h1
  have hEpi_proj : IsEffectiveEpimorphism (eε.map (simplicialOvercategoryProjection (SSet.const z))) :=
    isEffectiveEpimorphism_of_comp
      hX.connectivityAmbient.hasUniversalColimitsOfShape
      hX.connectivityAmbient.exists_isInfinityColimit hε_src
      (P.isEffectiveEpimorphism_edge
        hX.connectivityAmbient.hasUniversalColimitsOfShape
        hX.connectivityAmbient.exists_isInfinityColimit he a)
  have hEpi : IsEffectiveEpimorphism eε :=
    (isEffectiveEpimorphism_iff_map_sliceProjection (SSet.const z)
      hX.connectivityAmbient.exists_isInfinityColimit eε).2 hEpi_proj
  have hCompEq : homMk eε ≫ f = homMk eε ≫ g := by
    apply (ArrowsOver.bijective_homMk_comp_ofTarget K hK_cocart b).1
    dsimp only at hε ⊢
    rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp, ← Category.assoc, ← Category.assoc, hε]
    obtain ⟨ef, rfl⟩ : ∃ ef : Edge a b, homMk ef = f := exists_edge_of_homotopyCategory_hom f
    obtain ⟨eg, rfl⟩ : ∃ eg : Edge a b, homMk eg = g := exists_edge_of_homotopyCategory_hom g
    rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk,
      P.homMk_overEdge_naturality ef, P.homMk_overEdge_naturality eg]
    have hf' : homMk ((ef.map P.functor).map (ArrowsOver.ofSource e)) =
        homotopyCategoryMap (ArrowsOver.ofSource e)
          ((SSet.mapHomotopyCategory P.functor).map (homMk ef)) := rfl
    have hg' : homMk ((eg.map P.functor).map (ArrowsOver.ofSource e)) =
        homotopyCategoryMap (ArrowsOver.ofSource e)
          ((SSet.mapHomotopyCategory P.functor).map (homMk eg)) := rfl
    rw [hf', hg', hfg]
  exact hEpi.injective_homMk_comp hb hCompEq

/-- **Faithfulness of `slicePullbackFibreFunctor` on `0`-truncated targets.** -/
theorem injective_map_slicePullbackFibreFunctor_of_isTruncatedObject_zero
    (hX : IsInfinityTopos.{u, u + 1} X)
    {t z : X _⦋0⦌} (ht : IsFinal X t) {e : Edge t z} (he : IsEffectiveEpimorphism e)
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {a b : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (hb : IsTruncatedObject 0 b)
    {f g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b}
    (hfg : (slicePullbackFibreFunctor P).map f = (slicePullbackFibreFunctor P).map g) :
    f = g := by
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hEqv := isCategoricalEquivalence_sliceProjection_of_isFinal ht
  have : (SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).IsEquivalence :=
    hEqv.isEquivalence_mapHomotopyCategory
  have hmap (u : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
      (slicePullbackFibreFunctor P).map u =
        (SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).map
          ((SSet.mapHomotopyCategory P.functor).map u) := by
    obtain ⟨σ, rfl⟩ : ∃ σ : Edge a b, homMk σ = u := exists_edge_of_homotopyCategory_hom u
    rfl
  rw [hmap f, hmap g] at hfg
  have hPfg := (SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).map_injective hfg
  exact injective_map_slicePullback_of_isTruncatedObject_zero hX he P hb hPfg

/-- Every slice pullback functor `h(X_{/z}) ⥤ h(X_{/y})` preserves finite products. -/
theorem preservesFiniteProducts_slicePullbackFunctor (hX : IsInfinityTopos.{u, u + 1} X)
    {y z : X _⦋0⦌} {e : Edge y z}
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge)) :
    PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) := by
  let Sz := simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let Sy := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Sz.Quasicategory := quasicategory_simplicialOvercategory _
  let : Sy.Quasicategory := quasicategory_simplicialOvercategory _
  let hSz : IsInfinityTopos.{u, u + 1} Sz := isInfinityTopos_simplicialOvercategory hX z
  have hPres (n : ℕ) :
      PreservesLimitsOfShape (Discrete (Fin n)) (SSet.mapHomotopyCategory P.functor) := by
    let J := ULift.{u + 1} (Fin n)
    have : Finite J := Finite.of_equiv (Fin n) Equiv.ulift.symm
    let eJ : Discrete J ≌ Discrete (Fin n) := Discrete.equivalence Equiv.ulift
    have hPresJ : PreservesLimitsOfShape (Discrete J) (SSet.mapHomotopyCategory P.functor) := by
      refine ⟨fun {K} ↦ ?_⟩
      let w : J → Sz _⦋0⦌ := fun j ↦ HomotopyCategory.objEquiv (K.obj ⟨j⟩)
      obtain ⟨q, hq, hlim⟩ := hSz.connectivityAmbient.exists_isProductDiagram w
      have hw (j : J) : (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j) = w j := by
        rw [hq, discreteDiagram_app_zero]
      have hlimF : IsProductDiagram (q ≫ P.functor) := P.isLimitDiagram_comp_functor hlim
      obtain ⟨hFan⟩ := hlim.nonempty_isLimit_fan
      obtain ⟨hFanF⟩ := hlimF.nonempty_isLimit_fan
      let D : Discrete J ⥤ Sz.HomotopyCategory :=
        Discrete.functor fun j ↦ HomotopyCategory.mk
          ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j))
      let isoD : D ≅ K := Discrete.natIso fun j ↦
        eqToIso (by
          dsimp only [D, Discrete.functor_obj, Discrete.functor_obj_eq_as]
          rw [hw j.as]
          exact HomotopyCategory.objEquiv.symm_apply_apply _)
      let c₀ : Cone D := Fan.mk (HomotopyCategory.mk (limitConeApex q)) fun j : J ↦
        homMk (limitConeLeg q (discreteVertex j))
      have hc₀ : IsLimit c₀ := hFan
      let DF : Discrete J ⥤ Sy.HomotopyCategory :=
        Discrete.functor fun j ↦ HomotopyCategory.mk
          ((simplicialJoinInr _ _ ≫ (q ≫ P.functor)).app (op ⦋0⦌) (discreteVertex j))
      let isoDF : D ⋙ SSet.mapHomotopyCategory P.functor ≅ DF :=
        Discrete.natIso fun j ↦ eqToIso (by
          dsimp only [D, DF, Functor.comp_obj, Discrete.functor_obj, Discrete.functor_obj_eq_as]
          change HomotopyCategory.mk (P.functor.app (op ⦋0⦌)
            ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j.as))) = _
          rw [← Category.assoc]
          rfl)
      have hMapLim : IsLimit ((SSet.mapHomotopyCategory P.functor).mapCone c₀) := by
        refine (IsLimit.postcomposeHomEquiv isoDF
          ((SSet.mapHomotopyCategory P.functor).mapCone c₀)).1 ?_
        refine IsLimit.ofIsoLimit hFanF (Cone.ext (eqToIso (by
          change HomotopyCategory.mk (limitConeApex (q ≫ P.functor)) =
            HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (limitConeApex q))
          congr 1)) fun j ↦ ?_)
        dsimp only [Cone.postcompose, Functor.mapCone_pt, Functor.mapCone_π_app, c₀, Fan.mk_pt,
          Fan.mk_π_app, isoDF, Discrete.natIso_hom_app]
        have hEdgeEq {a a' b b' : Sy _⦋0⦌} (ha : a = a') (hb : b = b')
            {e₁ : Edge a b} {e₂ : Edge a' b'} (he : e₁.edge = e₂.edge) :
            homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
              eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
          subst ha hb
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact congrArg homMk (Edge.ext he)
        have hleg_edge : (limitConeLeg (q ≫ P.functor) (discreteVertex j.as)).edge =
            ((limitConeLeg q (discreteVertex j.as)).map P.functor).edge := by
          apply SSet.yonedaEquiv.symm.injective
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
          change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) =
            SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ P.functor
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.assoc, Category.assoc]
        have h1 := hEdgeEq
          (show limitConeApex (q ≫ P.functor) = P.functor.app (op ⦋0⦌) (limitConeApex q) by
            change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (q ≫ P.functor)) =
              P.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))
            rw [← Category.assoc, SSet.yonedaEquiv_comp])
          (show (simplicialJoinInr _ _ ≫ q ≫ P.functor).app (op ⦋0⦌) (discreteVertex j.as) =
              P.functor.app (op ⦋0⦌) ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j.as)) by
            rw [← Category.assoc]; rfl)
          hleg_edge
        exact h1.trans (by
          change eqToHom _ ≫ homotopyCategoryMap P.functor (homMk (limitConeLeg q (discreteVertex j.as))) ≫
            eqToHom _ = _
          simp only [homotopyCategoryMap, eqToIso]
          rfl)
      have hPresD : PreservesLimit D (SSet.mapHomotopyCategory P.functor) :=
        preservesLimit_of_preserves_limit_cone hc₀ hMapLim
      exact preservesLimit_of_iso_diagram (SSet.mapHomotopyCategory P.functor) isoD
    exact preservesLimitsOfShape_of_equiv eJ (SSet.mapHomotopyCategory P.functor)
  exact ⟨hPres⟩

/-- Any natural isomorphism between finite-product-preserving functors on Cartesian monoidal
categories (equipped with `Functor.Monoidal.ofChosenFiniteProducts`) automatically induces
monoid homomorphisms on every `MonObj`. -/
theorem isMonHom_of_natIso_cartesian {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    {F G : C ⥤ D} [PreservesFiniteProducts F] [PreservesFiniteProducts G]
    (γ : F ≅ G) (x : C) [MonObj x] :
    letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
    letI : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
    letI : MonObj (F.obj x) := F.monObjObj x
    letI : MonObj (G.obj x) := G.monObjObj x
    IsMonHom (γ.hom.app x) := by
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  let : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
  let : MonObj (F.obj x) := F.monObjObj x
  let : MonObj (G.obj x) := G.monObjObj x
  have hε : Functor.LaxMonoidal.ε F ≫ γ.hom.app (𝟙_ C) = Functor.LaxMonoidal.ε G := by
    have hLim := isLimitOfPreserves G (CartesianMonoidalCategory.isTerminalTensorUnit (C := C))
    exact hLim.hom_ext fun j ↦ j.as.elim
  have hμ : Functor.LaxMonoidal.μ F x x ≫ γ.hom.app (x ⊗ x) =
      (γ.hom.app x ⊗ₘ γ.hom.app x) ≫ Functor.LaxMonoidal.μ G x x := by
    have hLim := isLimitOfPreserves G (tensorProductIsBinaryProduct x x)
    refine hLim.hom_ext fun j ↦ ?_
    rcases j with ⟨_ | _⟩
    · change (Functor.LaxMonoidal.μ F x x ≫ γ.hom.app (x ⊗ x)) ≫ G.map (fst x x) =
        ((γ.hom.app x ⊗ₘ γ.hom.app x) ≫ Functor.LaxMonoidal.μ G x x) ≫ G.map (fst x x)
      rw [Category.assoc, ← γ.hom.naturality (fst x x), ← Category.assoc,
        Functor.Monoidal.μ_fst, Category.assoc, Functor.Monoidal.μ_fst, tensorHom_fst]
    · change (Functor.LaxMonoidal.μ F x x ≫ γ.hom.app (x ⊗ x)) ≫ G.map (snd x x) =
        ((γ.hom.app x ⊗ₘ γ.hom.app x) ≫ Functor.LaxMonoidal.μ G x x) ≫ G.map (snd x x)
      rw [Category.assoc, ← γ.hom.naturality (snd x x), ← Category.assoc,
        Functor.Monoidal.μ_snd, Category.assoc, Functor.Monoidal.μ_snd, tensorHom_snd]
  exact
    { one_hom := by
        change (Functor.LaxMonoidal.ε F ≫ F.map η[x]) ≫ γ.hom.app x =
          Functor.LaxMonoidal.ε G ≫ G.map η[x]
        rw [Category.assoc, γ.hom.naturality η[x], ← Category.assoc, hε]
      mul_hom := by
        change (Functor.LaxMonoidal.μ F x x ≫ F.map μ[x]) ≫ γ.hom.app x =
          (γ.hom.app x ⊗ₘ γ.hom.app x) ≫ Functor.LaxMonoidal.μ G x x ≫ G.map μ[x]
        rw [Category.assoc, γ.hom.naturality μ[x], ← Category.assoc, hμ, Category.assoc] }

/-- Composition of monoid homomorphisms (explicit, avoiding typeclass search). -/
theorem isMonHom_comp_explicit {C : Type*} [Category C] [MonoidalCategory C]
    {a b c : C} [MonObj a] [MonObj b] [MonObj c]
    {f : a ⟶ b} {g : b ⟶ c} (hf : IsMonHom f) (hg : IsMonHom g) :
    IsMonHom (f ≫ g) where
  one_hom := by rw [← Category.assoc, hf.one_hom, hg.one_hom]
  mul_hom := by
    rw [← Category.assoc, hf.mul_hom, Category.assoc, hg.mul_hom, ← Category.assoc,
      tensorHom_comp_tensorHom]

/-- A monoidal functor sends monoid homomorphisms to monoid homomorphisms (explicit). -/
theorem isMonHom_map_explicit {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal]
    {a b : C} [MonObj a] [MonObj b] {f : a ⟶ b} (hf : IsMonHom f) :
    letI : MonObj (F.obj a) := F.monObjObj a
    letI : MonObj (F.obj b) := F.monObjObj b
    IsMonHom (F.map f) := by
  let : MonObj (F.obj a) := F.monObjObj a
  let : MonObj (F.obj b) := F.monObjObj b
  exact
    { one_hom := by
        change (Functor.LaxMonoidal.ε F ≫ F.map η[a]) ≫ F.map f = Functor.LaxMonoidal.ε F ≫ F.map η[b]
        rw [Category.assoc, ← Functor.map_comp, hf.one_hom]
      mul_hom := by
        change (Functor.LaxMonoidal.μ F a a ≫ F.map μ[a]) ≫ F.map f =
          (F.map f ⊗ₘ F.map f) ≫ Functor.LaxMonoidal.μ F b b ≫ F.map μ[b]
        rw [Category.assoc, ← Functor.map_comp, hf.mul_hom, Functor.map_comp,
          ← Functor.LaxMonoidal.μ_natural_assoc] }

/-- Inverse of a monoid isomorphism is a monoid homomorphism (explicit). -/
theorem isMonHom_inv_explicit {C : Type*} [Category C] [MonoidalCategory C]
    {a b : C} [MonObj a] [MonObj b] (e : a ≅ b) (he : IsMonHom e.hom) :
    IsMonHom e.inv where
  one_hom := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, he.one_hom]
  mul_hom := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, he.mul_hom, ← Category.assoc, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]

/-- Comparing `(𝟭 C).monObjObj x` (from `ofChosenFiniteProducts (𝟭 C)`) with the given `MonObj x`. -/
theorem isMonHom_id_of_idFunctor_cartesian {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (x : C) [MonObj x] :
    @IsMonHom _ _ _ ((𝟭 C).obj x) x
      (@Functor.monObjObj _ _ _ _ _ _ (𝟭 C)
        (Functor.Monoidal.ofChosenFiniteProducts (𝟭 C)).toLaxMonoidal x _)
      inferInstance (𝟙 x) := by
  let hIdM : (𝟭 C).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (𝟭 C)
  have hε : @Functor.LaxMonoidal.ε _ _ _ _ _ _ (𝟭 C) hIdM.toLaxMonoidal = 𝟙 (𝟙_ C) :=
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  have hμ : @Functor.LaxMonoidal.μ _ _ _ _ _ _ (𝟭 C) hIdM.toLaxMonoidal x x = 𝟙 (x ⊗ x) := by
    apply CartesianMonoidalCategory.hom_ext
    · change @Functor.LaxMonoidal.μ _ _ _ _ _ _ (𝟭 C) hIdM.toLaxMonoidal x x ≫ (𝟭 C).map (fst x x) =
        𝟙 (x ⊗ x) ≫ fst x x
      rw [@Functor.Monoidal.μ_fst _ _ _ _ _ _ (𝟭 C) hIdM x x, Category.id_comp]; rfl
    · change @Functor.LaxMonoidal.μ _ _ _ _ _ _ (𝟭 C) hIdM.toLaxMonoidal x x ≫ (𝟭 C).map (snd x x) =
        𝟙 (x ⊗ x) ≫ snd x x
      rw [@Functor.Monoidal.μ_snd _ _ _ _ _ _ (𝟭 C) hIdM x x, Category.id_comp]; rfl
  exact @IsMonHom.mk _ _ _ ((𝟭 C).obj x) x
    (@Functor.monObjObj _ _ _ _ _ _ (𝟭 C) hIdM.toLaxMonoidal x _) inferInstance (𝟙 x)
    (by
      change (@Functor.LaxMonoidal.ε _ _ _ _ _ _ (𝟭 C) hIdM.toLaxMonoidal ≫ η[x]) ≫ 𝟙 x = η[x]
      rw [hε, Category.id_comp, Category.comp_id])
    (by
      change (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (𝟭 C) hIdM.toLaxMonoidal x x ≫ μ[x]) ≫ 𝟙 x =
        (𝟙 x ⊗ₘ 𝟙 x) ≫ μ[x]
      rw [hμ, Category.comp_id, id_tensorHom_id, Category.id_comp]
      exact Category.id_comp μ[x])

/-- Comparing the iterated `MonObj` structure `G.monObjObj (F.obj x)` with the composite
`ofChosenFiniteProducts (F ⋙ G)` structure on `G.obj (F.obj x)`. -/
theorem isMonHom_id_comp_ofChosenFiniteProducts {C D E : Type*} [Category C] [Category D] [Category E]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] [CartesianMonoidalCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [PreservesFiniteProducts F] [PreservesFiniteProducts G]
    (x : C) [MonObj x] :
    letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
    letI : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
    letI : PreservesFiniteProducts (F ⋙ G) := inferInstance
    letI : (F ⋙ G).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (F ⋙ G)
    letI m₁ : MonObj (G.obj (F.obj x)) :=
      @Functor.monObjObj _ _ _ _ _ _ G (Functor.Monoidal.ofChosenFiniteProducts G).toLaxMonoidal
        (F.obj x) (@Functor.monObjObj _ _ _ _ _ _ F
          (Functor.Monoidal.ofChosenFiniteProducts F).toLaxMonoidal x _)
    letI m₂ : MonObj ((F ⋙ G).obj x) :=
      @Functor.monObjObj _ _ _ _ _ _ (F ⋙ G)
        (Functor.Monoidal.ofChosenFiniteProducts (F ⋙ G)).toLaxMonoidal x _
    @IsMonHom _ _ _ (G.obj (F.obj x)) ((F ⋙ G).obj x) m₁ m₂ (𝟙 (G.obj (F.obj x))) := by
  let hFM : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  let hGM : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts G
  let hFG : PreservesFiniteProducts (F ⋙ G) := inferInstance
  let hFGM : (F ⋙ G).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (F ⋙ G)
  have hε : @Functor.LaxMonoidal.ε _ _ _ _ _ _ G hGM.toLaxMonoidal ≫
      G.map (@Functor.LaxMonoidal.ε _ _ _ _ _ _ F hFM.toLaxMonoidal) =
      @Functor.LaxMonoidal.ε _ _ _ _ _ _ (F ⋙ G) hFGM.toLaxMonoidal := by
    have hLim := isLimitOfPreserves (F ⋙ G) (CartesianMonoidalCategory.isTerminalTensorUnit (C := C))
    exact hLim.hom_ext fun j ↦ j.as.elim
  have hμ : @Functor.LaxMonoidal.μ _ _ _ _ _ _ G hGM.toLaxMonoidal (F.obj x) (F.obj x) ≫
      G.map (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F hFM.toLaxMonoidal x x) =
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ (F ⋙ G) hFGM.toLaxMonoidal x x := by
    have hLim := isLimitOfPreserves (F ⋙ G) (tensorProductIsBinaryProduct x x)
    refine hLim.hom_ext fun j ↦ ?_
    rcases j with ⟨_ | _⟩
    · change (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G hGM.toLaxMonoidal (F.obj x) (F.obj x) ≫
          G.map (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F hFM.toLaxMonoidal x x)) ≫
        G.map (F.map (fst x x)) =
        @Functor.LaxMonoidal.μ _ _ _ _ _ _ (F ⋙ G) hFGM.toLaxMonoidal x x ≫
          (F ⋙ G).map (fst x x)
      rw [Category.assoc, ← Functor.map_comp,
        @Functor.Monoidal.μ_fst _ _ _ _ _ _ F hFM x x,
        @Functor.Monoidal.μ_fst _ _ _ _ _ _ G hGM (F.obj x) (F.obj x),
        @Functor.Monoidal.μ_fst _ _ _ _ _ _ (F ⋙ G) hFGM x x]
      rfl
    · change (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G hGM.toLaxMonoidal (F.obj x) (F.obj x) ≫
          G.map (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F hFM.toLaxMonoidal x x)) ≫
        G.map (F.map (snd x x)) =
        @Functor.LaxMonoidal.μ _ _ _ _ _ _ (F ⋙ G) hFGM.toLaxMonoidal x x ≫
          (F ⋙ G).map (snd x x)
      rw [Category.assoc, ← Functor.map_comp,
        @Functor.Monoidal.μ_snd _ _ _ _ _ _ F hFM x x,
        @Functor.Monoidal.μ_snd _ _ _ _ _ _ G hGM (F.obj x) (F.obj x),
        @Functor.Monoidal.μ_snd _ _ _ _ _ _ (F ⋙ G) hFGM x x]
      rfl
  let m₁ : MonObj (G.obj (F.obj x)) :=
    @Functor.monObjObj _ _ _ _ _ _ G hGM.toLaxMonoidal
      (F.obj x) (@Functor.monObjObj _ _ _ _ _ _ F hFM.toLaxMonoidal x _)
  let m₂ : MonObj ((F ⋙ G).obj x) :=
    @Functor.monObjObj _ _ _ _ _ _ (F ⋙ G) hFGM.toLaxMonoidal x _
  exact @IsMonHom.mk _ _ _ (G.obj (F.obj x)) ((F ⋙ G).obj x) m₁ m₂ (𝟙 (G.obj (F.obj x)))
    (by
      change (@Functor.LaxMonoidal.ε _ _ _ _ _ _ G hGM.toLaxMonoidal ≫
          G.map (@Functor.LaxMonoidal.ε _ _ _ _ _ _ F hFM.toLaxMonoidal ≫ F.map η[x])) ≫ 𝟙 _ =
        @Functor.LaxMonoidal.ε _ _ _ _ _ _ (F ⋙ G) hFGM.toLaxMonoidal ≫ (F ⋙ G).map η[x]
      rw [Category.comp_id, Functor.map_comp, ← Category.assoc, hε]; rfl)
    (by
      change (@Functor.LaxMonoidal.μ _ _ _ _ _ _ G hGM.toLaxMonoidal (F.obj x) (F.obj x) ≫
          G.map (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F hFM.toLaxMonoidal x x ≫ F.map μ[x])) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ @Functor.LaxMonoidal.μ _ _ _ _ _ _ (F ⋙ G) hFGM.toLaxMonoidal x x ≫
          (F ⋙ G).map μ[x]
      rw [Category.comp_id, id_tensorHom_id, Category.id_comp, Functor.map_comp,
        ← Category.assoc, hμ]; rfl)

/-- **Detection of `IsMonHom` along an effective epimorphism into a `0`-truncated target.**
If `e : t ⟶ z` is an effective epimorphism from a final object `t`, `b` is `0`-truncated in
`X_{/z}`, and `φ : a ⟶ b` pulls back under `slicePullbackFibreFunctor P` to a monoid homomorphism
in `hX`, then `φ` is a monoid homomorphism in `h(X_{/z})`. -/
theorem isMonHom_of_slicePullback_effectiveEpimorphism (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {t z : X _⦋0⦌} (ht : IsFinal X t) {e : Edge t z} (he : IsEffectiveEpimorphism e)
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    {a b : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (hb : IsTruncatedObject 0 b)
    [MonObj (HomotopyCategory.mk a)] [MonObj (HomotopyCategory.mk b)]
    (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b)
    (hφ :
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX ht P
      letI : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk a)
      letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk b)
      IsMonHom ((slicePullbackFibreFunctor P).map φ)) :
    IsMonHom φ := by
  let : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX ht P
  let : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : MonObj ((slicePullbackFibreFunctor P).obj (HomotopyCategory.mk a)) :=
    (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk a)
  let : MonObj ((slicePullbackFibreFunctor P).obj (HomotopyCategory.mk b)) :=
    (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk b)
  refine ⟨?_, ?_⟩
  · apply injective_map_slicePullbackFibreFunctor_of_isTruncatedObject_zero hX ht he P hb
    have h1 : Functor.LaxMonoidal.ε (slicePullbackFibreFunctor P) ≫
        (slicePullbackFibreFunctor P).map (η[HomotopyCategory.mk a] ≫ φ) =
        Functor.LaxMonoidal.ε (slicePullbackFibreFunctor P) ≫
        (slicePullbackFibreFunctor P).map η[HomotopyCategory.mk b] := by
      rw [Functor.map_comp, ← Category.assoc]
      exact hφ.one_hom
    exact (cancel_epi (Functor.LaxMonoidal.ε (slicePullbackFibreFunctor P))).1 h1
  · apply injective_map_slicePullbackFibreFunctor_of_isTruncatedObject_zero hX ht he P hb
    have h1 : Functor.LaxMonoidal.μ (slicePullbackFibreFunctor P)
          (HomotopyCategory.mk a) (HomotopyCategory.mk a) ≫
        (slicePullbackFibreFunctor P).map (μ[HomotopyCategory.mk a] ≫ φ) =
        Functor.LaxMonoidal.μ (slicePullbackFibreFunctor P)
          (HomotopyCategory.mk a) (HomotopyCategory.mk a) ≫
        (slicePullbackFibreFunctor P).map ((φ ⊗ₘ φ) ≫ μ[HomotopyCategory.mk b]) := by
      rw [Functor.map_comp, ← Category.assoc]
      have hmul := hφ.mul_hom
      change (Functor.LaxMonoidal.μ (slicePullbackFibreFunctor P) _ _ ≫
          (slicePullbackFibreFunctor P).map μ[HomotopyCategory.mk a]) ≫
          (slicePullbackFibreFunctor P).map φ =
        ((slicePullbackFibreFunctor P).map φ ⊗ₘ (slicePullbackFibreFunctor P).map φ) ≫
          Functor.LaxMonoidal.μ (slicePullbackFibreFunctor P) _ _ ≫
          (slicePullbackFibreFunctor P).map μ[HomotopyCategory.mk b] at hmul
      rw [hmul, Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc]
    exact (cancel_epi (Functor.LaxMonoidal.μ (slicePullbackFibreFunctor P) _ _)).1 h1

end EffectiveEpiSlicePullback

/-! ## Section 2: Naturality of slice pullback comparisons and constant-slice pullbacks -/

section SlicePullbackNaturalityAndConstantPullback

/-- Naturality of `SlicePullback.compIso α Pf Pg Ph v` in `v : X_{/z}`. -/
theorem compIso_naturality {x y z : X _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (α : Edge.CompStruct f g h)
    (Pf : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (Pg : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm g.edge))
    (Ph : SlicePullback (SSet.const x) (SSet.const z) (SSet.yonedaEquiv.symm h.edge))
    {v w : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (ψ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    (SSet.mapHomotopyCategory Pf.functor).map ((SSet.mapHomotopyCategory Pg.functor).map ψ) ≫
        (SlicePullback.compIso α Pf Pg Ph w).hom =
      (SlicePullback.compIso α Pf Pg Ph v).hom ≫ (SSet.mapHomotopyCategory Ph.functor).map ψ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have : InnerFibration (ArrowsOverTriangle.toTriangle α) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 this))
  let eh : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) (Ph.functor.app (op ⦋0⦌) w))
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) w) :=
    ((Ph.overEdge w).map (ArrowsOverTriangle.ofEdge₀₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
  have heh_cart : IsCartesianEdge (ArrowsOverTriangle.toTriangle α)
      (SSet.yonedaEquiv.symm eh.edge) := by
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    change IsCartesianEdge (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm ((Ph.overEdge w).map (ArrowsOverTriangle.ofEdge₀₂ α)).edge ≫
        ArrowsOverTriangle.toArrow α)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      ArrowsOverTriangle.ofEdge₀₂_toArrow, Ph.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, pullback.lift_fst]
    exact Ph.isCartesianEdge_square w
  have hB : Function.Bijective fun χ : HomotopyCategory.mk
      (Pf.functor.app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v)) ⟶
      HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) w) ↦
        homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) χ ≫ homMk eh :=
    (bijective_comp_homMk_of_isCartesianEdge_stdSimplex (ArrowsOverTriangle.toTriangle α) eh
      heh_cart (ArrowsOverTriangle.ofVertex₀_app_toTriangle α _ _)).comp
      (ArrowsOverTriangle.bijective_map_ofVertex₀ α _ _)
  have heh_eq : homMk eh = ArrowsOverTriangle.map₀₂ α (homMk (Ph.overEdge w)) := by
    dsimp only [eh, ArrowsOverTriangle.map₀₂]
    rw [homMk_ofEq_law, homotopyCategoryMap_homMk]
  refine hB.1 ?_
  dsimp only
  obtain ⟨eψ, rfl⟩ : ∃ eψ : Edge v w, homMk eψ = ψ := exists_edge_of_homotopyCategory_hom ψ
  have hPf_nat : homotopyCategoryMap (ArrowsOver.ofSource f)
        (homMk ((eψ.map Pg.functor).map Pf.functor)) ≫
      homMk (Pf.overEdge (Pg.functor.app (op ⦋0⦌) w)) =
      homMk (Pf.overEdge (Pg.functor.app (op ⦋0⦌) v)) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk (eψ.map Pg.functor)) := by
    rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
    exact (Pf.homMk_overEdge_naturality (eψ.map Pg.functor)).symm
  have hPg_nat : homotopyCategoryMap (ArrowsOver.ofSource g) (homMk (eψ.map Pg.functor)) ≫
      homMk (Pg.overEdge w) =
      homMk (Pg.overEdge v) ≫ homotopyCategoryMap (ArrowsOver.ofTarget g) (homMk eψ) := by
    rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
    exact (Pg.homMk_overEdge_naturality eψ).symm
  have hPh_nat : homotopyCategoryMap (ArrowsOver.ofSource h) (homMk (eψ.map Ph.functor)) ≫
      homMk (Ph.overEdge w) =
      homMk (Ph.overEdge v) ≫ homotopyCategoryMap (ArrowsOver.ofTarget h) (homMk eψ) := by
    rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
    exact (Ph.homMk_overEdge_naturality eψ).symm
  change homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α)
      (homMk ((eψ.map Pg.functor).map Pf.functor) ≫ (SlicePullback.compIso α Pf Pg Ph w).hom) ≫
      homMk eh =
    homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α)
      ((SlicePullback.compIso α Pf Pg Ph v).hom ≫ homMk (eψ.map Ph.functor)) ≫
      homMk eh
  rw [heh_eq, homotopyCategoryMap_comp, homotopyCategoryMap_comp, Category.assoc, Category.assoc,
    SlicePullback.compIso_hom_spec α Pf Pg Ph w]
  rw [← Category.assoc (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) _),
    ← ArrowsOverTriangle.map₀₁_comp_ofSource, hPf_nat, ArrowsOverTriangle.map₀₁_comp_ofTarget,
    Category.assoc, ← ArrowsOverTriangle.map₁₂_comp_ofSource, hPg_nat,
    ArrowsOverTriangle.map₁₂_comp_ofTarget, ← Category.assoc,
    ← SlicePullback.compIso_hom_spec α Pf Pg Ph v]
  rw [Category.assoc, ← ArrowsOverTriangle.map₀₂_comp_ofSource, hPh_nat,
    ArrowsOverTriangle.map₀₂_comp_ofTarget]

/-- Natural isomorphism `Pg.functor ⋙ Pf.functor ≅ Ph.functor` on homotopy categories for a
2-simplex `α : Edge.CompStruct f g h`. -/
def compNatIso {x y z : X _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (α : Edge.CompStruct f g h)
    (Pf : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (Pg : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm g.edge))
    (Ph : SlicePullback (SSet.const x) (SSet.const z) (SSet.yonedaEquiv.symm h.edge)) :
    SSet.mapHomotopyCategory Pg.functor ⋙ SSet.mapHomotopyCategory Pf.functor ≅
      SSet.mapHomotopyCategory Ph.functor :=
  NatIso.ofComponents
    (fun v ↦ SlicePullback.compIso α Pf Pg Ph (HomotopyCategory.objEquiv v))
    (fun {v w} ψ ↦ by
      obtain ⟨v₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective v
      obtain ⟨w₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective w
      exact compIso_naturality α Pf Pg Ph ψ)

/-- Naturality of `SlicePullback.idIso P v` in `v : X_{/x}`. -/
theorem idIso_naturality {x : X _⦋0⦌}
    (P : SlicePullback (SSet.const x) (SSet.const x) (SSet.yonedaEquiv.symm (Edge.id x).edge))
    {v w : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (ψ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    (SSet.mapHomotopyCategory P.functor).map ψ ≫ (P.idIso w).hom =
      (P.idIso v).hom ≫ ψ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hB : Function.Bijective fun χ : HomotopyCategory.mk (P.functor.app (op ⦋0⦌) v) ⟶
      HomotopyCategory.mk w ↦
        homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) χ ≫
          homMk (idArrowOverId x w) :=
    (ArrowsOver.bijective_comp (idArrowOverId x w) (isCartesianEdge_idArrowOverId x w)
      (ArrowsOver.ofSource_app_toInterval (Edge.id x) _ _)).comp
      (ArrowsOver.bijective_map_ofSource _ w)
  have hid_hom (u : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
      homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) (P.idIso u).hom ≫
        homMk (idArrowOverId x u) = homMk (P.overEdge u) := by
    have h1 := congrArg (homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) (P.idIso u).hom ≫ ·)
      (P.idIso_inv_comp_overEdge u)
    rw [← Category.assoc, ← homotopyCategoryMap_comp, Iso.hom_inv_id,
      homotopyCategoryMap_id_law, Category.id_comp] at h1
    exact h1.symm
  obtain ⟨eψ, rfl⟩ : ∃ eψ : Edge v w, homMk eψ = ψ := exists_edge_of_homotopyCategory_hom ψ
  have hId_nat : homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) (homMk eψ) ≫
      homMk (idArrowOverId x w) =
      homMk (idArrowOverId x v) ≫ homotopyCategoryMap (ArrowsOver.ofTarget (Edge.id x)) (homMk eψ) := by
    let sq : (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ ArrowsOver (Edge.id x) :=
      (SSet.yonedaEquiv.symm eψ.edge ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ constOverId x
    have hsq0 : SSet.ι₀ ≫ sq = SSet.yonedaEquiv.symm (eψ.map (ArrowsOver.ofSource (Edge.id x))).edge := by
      dsimp only [sq]
      rw [← Category.assoc]
      have h1 : SSet.ι₀ ≫ (SSet.yonedaEquiv.symm eψ.edge ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 1})) =
          SSet.yonedaEquiv.symm eψ.edge ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      rw [h1, Category.assoc, ι₀_constOverId, Edge.map_edge, SSet.yonedaEquiv_symm_comp]
    have hsq1 : SSet.ι₁ ≫ sq = SSet.yonedaEquiv.symm (eψ.map (ArrowsOver.ofTarget (Edge.id x))).edge := by
      dsimp only [sq]
      rw [← Category.assoc]
      have h1 : SSet.ι₁ ≫ (SSet.yonedaEquiv.symm eψ.edge ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 1})) =
          SSet.yonedaEquiv.symm eψ.edge ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
      rw [h1, Category.assoc, ι₁_constOverId, Edge.map_edge, SSet.yonedaEquiv_symm_comp]
    let p0 : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let p1 : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    have hsqV : lift (SSet.const p0) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq =
        SSet.yonedaEquiv.symm (idArrowOverId x v).edge := by
      dsimp only [sq]
      rw [← Category.assoc, yonedaEquiv_symm_idArrowOverId]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, lift_fst]
        have h1 : (SSet.const p0 : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
          rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [h1, Category.assoc, eψ.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · simp only [Category.assoc, tensorHom_snd, lift_snd, Category.comp_id]
    have hsqW : lift (SSet.const p1) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq =
        SSet.yonedaEquiv.symm (idArrowOverId x w).edge := by
      dsimp only [sq]
      rw [← Category.assoc, yonedaEquiv_symm_idArrowOverId]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, lift_fst]
        have h1 : (SSet.const p1 : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
          rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [h1, Category.assoc, eψ.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · simp only [Category.assoc, tensorHom_snd, lift_snd, Category.comp_id]
    have hComm := IsSquareWithSides.homMk_comp_eq
      (s := sq)
      (xa := eψ.map (ArrowsOver.ofSource (Edge.id x)))
      (xb := idArrowOverId x v)
      (ac := idArrowOverId x w)
      (bc := eψ.map (ArrowsOver.ofTarget (Edge.id x)))
      ⟨hsq0.symm, hsqV.symm, hsqW.symm, hsq1.symm⟩
    rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
    exact hComm
  refine hB.1 ?_
  change homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x))
      (homMk (eψ.map P.functor) ≫ (P.idIso w).hom) ≫ homMk (idArrowOverId x w) =
    homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x))
      ((P.idIso v).hom ≫ homMk eψ) ≫ homMk (idArrowOverId x w)
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp, Category.assoc, Category.assoc,
    hid_hom w, hId_nat, ← Category.assoc, hid_hom v]
  rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
  exact (P.homMk_overEdge_naturality eψ).symm

/-- Natural isomorphism `P.functor ≅ 𝟭` on homotopy categories for any slice pullback `P` along
`Edge.id x`. -/
def idNatIso {x : X _⦋0⦌}
    (P : SlicePullback (SSet.const x) (SSet.const x) (SSet.yonedaEquiv.symm (Edge.id x).edge)) :
    SSet.mapHomotopyCategory P.functor ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun v ↦ P.idIso (HomotopyCategory.objEquiv v))
    (fun {v w} ψ ↦ by
      obtain ⟨v₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective v
      obtain ⟨w₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective w
      exact idIso_naturality P ψ)

/-- If `e : Edge y z` is an equivalence in `X`, then for every object `v : X_{/z}` the pullback
projection `P.edge v` is an isomorphism in `hX`. -/
theorem isIso_edge_of_isIso {y z : X _⦋0⦌} {e : Edge y z}
    (he : IsIso (homMk e))
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    (v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    IsIso (homMk (P.edge v)) := by
  have hTrunc : IsTruncatedMorphism (-2) e := (isTruncatedMorphism_neg_two_iff_isIso e).2 he
  have hPb : IsPullbackSquare ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ P.objectSquare v) :=
    (isPullbackSquare_swap _).2 (P.isPullbackSquare_objectSquare v)
  have hEdgeTrunc : IsTruncatedMorphism (-2) (P.edge v) :=
    isTruncatedMorphism_of_pullbackSquare hPb
      (by rw [← Category.assoc, lift_braiding_hom, P.objectSquare_zero])
      (by rw [← Category.assoc, lift_braiding_hom, P.objectSquare_one])
      hTrunc
  exact (isTruncatedMorphism_neg_two_iff_isIso (P.edge v)).1 hEdgeTrunc

/-- When `e : Edge y z` is an equivalence in `X`, `P.edge` yields a natural isomorphism
`slicePullbackFibreFunctor P ≅ SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)`. -/
def edgeNatIsoOfIsIso {y z : X _⦋0⦌} {e : Edge y z}
    (he : IsIso (homMk e))
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge)) :
    slicePullbackFibreFunctor P ≅
      SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
  NatIso.ofComponents
    (fun v ↦
      haveI hIso : IsIso (homMk (P.edge (HomotopyCategory.objEquiv v))) :=
        isIso_edge_of_isIso he P (HomotopyCategory.objEquiv v)
      @asIso _ _ _ _ (homMk (P.edge (HomotopyCategory.objEquiv v))) hIso)
    (fun {v w} ψ ↦ by
      obtain ⟨v₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective v
      obtain ⟨w₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective w
      obtain ⟨eψ, rfl⟩ : ∃ eψ : Edge v₀ w₀, homMk eψ = ψ := exists_edge_of_homotopyCategory_hom ψ
      exact (P.homMk_edge_naturality eψ).symm)

omit [X.Quasicategory] in
private theorem slicePullback_overEdge_map_source {y z : X _⦋0⦌} {e : Edge y z}
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    (v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    ((P.overEdge v).map (ArrowsOver.source e)).edge = (P.edge v).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, P.yonedaEquiv_symm_overEdge,
    Category.assoc, SlicePullback.overMap, ArrowsOver.source,
    ← Category.assoc (pullback.lift _ _ _), pullback.lift_fst]
  exact (P.yonedaEquiv_symm_edge v).symm

/-- Projection of `SlicePullback.idIso P v` equals `homMk (P.edge v)`. -/
theorem idIso_projection_eq_edge {x : X _⦋0⦌}
    (P : SlicePullback (SSet.const x) (SSet.const x) (SSet.yonedaEquiv.symm (Edge.id x).edge))
    (v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const x))).map
      (P.idIso v).hom = homMk (P.edge v) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hIdSpec : homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) (P.idIso v).hom ≫
      homMk (idArrowOverId x v) = homMk (P.overEdge v) := by
    have h1 := congrArg (homotopyCategoryMap (ArrowsOver.ofSource (Edge.id x)) (P.idIso v).hom ≫ ·)
      (P.idIso_inv_comp_overEdge v)
    rw [← Category.assoc, ← homotopyCategoryMap_comp, Iso.hom_inv_id,
      homotopyCategoryMap_id_law, Category.id_comp] at h1
    exact h1.symm
  have h2 := congrArg (homotopyCategoryMap (ArrowsOver.source (Edge.id x))) hIdSpec
  rw [homotopyCategoryMap_comp] at h2
  have hId_src : ((idArrowOverId x v).map (ArrowsOver.source (Edge.id x))).edge =
      (Edge.id ((simplicialOvercategoryProjection (SSet.const x)).app (op ⦋0⦌) v)).edge := by
    change (arrowEndpoint X 0).app (op ⦋1⦌)
      (((idArrowOverId x v).map (ArrowsOver.toArrow (Edge.id x))).edge) = _
    rw [idArrowOverId_map_toArrow x v]
    have h1 : (arrowEndpoint X 0).app (op ⦋1⦌)
        (Edge.id ((overcategoryArrow (SSet.const x)).app (op ⦋0⦌) v)).edge =
        (Edge.id ((arrowEndpoint X 0).app (op ⦋0⦌)
          ((overcategoryArrow (SSet.const x)).app (op ⦋0⦌) v))).edge := by
      change ((Edge.id ((overcategoryArrow (SSet.const x)).app (op ⦋0⦌) v)).map
        (arrowEndpoint X 0)).edge = _
      rw [Edge.map_id]
    rw [h1]
    exact congrArg (fun u ↦ (Edge.id u).edge)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryArrow_source (SSet.const x)) (op ⦋0⦌)) v)
  have hP_src : ((P.overEdge v).map (ArrowsOver.source (Edge.id x))).edge = (P.edge v).edge :=
    slicePullback_overEdge_map_source P v
  obtain ⟨eId, heId⟩ : ∃ eId : Edge (P.functor.app (op ⦋0⦌) v) v, homMk eId = (P.idIso v).hom :=
    exists_edge_of_homotopyCategory_hom (P.idIso v).hom
  rw [← heId] at h2 ⊢
  rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk,
    homotopyCategoryMap_homMk] at h2
  have hS0 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ArrowsOver.ofSource_source (Edge.id x)) (op ⦋0⦌))
    (P.functor.app (op ⦋0⦌) v)
  have hS1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ArrowsOver.ofSource_source (Edge.id x)) (op ⦋0⦌)) v
  have hT1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ArrowsOver.ofTarget_source (Edge.id x)) (op ⦋0⦌)) v
  have hKey {a₁ a₂ b₁ b₂ c₁ : X _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = b₂)
      {e₁ : Edge a₁ b₁} {e₂ : Edge a₂ b₂} (h12 : e₁.edge = e₂.edge)
      {f₁ : Edge b₁ c₁} (hf : f₁.edge = (Edge.id b₂).edge)
      {g₁ : Edge a₁ c₁} {g₂ : Edge a₂ b₂} (hg : g₁.edge = g₂.edge)
      (heq : homMk e₁ ≫ homMk f₁ = homMk g₁) :
      homMk e₂ = homMk g₂ := by
    subst ha hb hc
    rw [Edge.ext hf, HomotopyCategory.homMk_id, Category.comp_id] at heq
    rw [← Edge.ext h12, ← Edge.ext hg]
    exact heq
  exact hKey hS0 hS1 hT1
    (by
      change ((ArrowsOver.ofSource (Edge.id x) ≫ ArrowsOver.source (Edge.id x)).app (op ⦋1⦌))
        eId.edge = _
      rw [ArrowsOver.ofSource_source (Edge.id x)]; rfl)
    hId_src hP_src h2

/-- Projection of `SlicePullback.compIso α Pf Pg Ph v` relates the composite of pullback edges
`Pf.edge (Pg.functor v) ≫ Pg.edge v` to `Ph.edge v`. -/
theorem compIso_projection_comp_edge {x y z : X _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (α : Edge.CompStruct f g h)
    (Pf : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (Pg : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm g.edge))
    (Ph : SlicePullback (SSet.const x) (SSet.const z) (SSet.yonedaEquiv.symm h.edge))
    (v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    homMk (Pf.edge (Pg.functor.app (op ⦋0⦌) v)) ≫ homMk (Pg.edge v) =
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const x))).map
        (SlicePullback.compIso α Pf Pg Ph v).hom ≫ homMk (Ph.edge v) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have : InnerFibration (ArrowsOverTriangle.toTriangle α) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 this))
  let ef : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌)
        (Pf.functor.app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v)))
      ((ArrowsOverTriangle.ofVertex₁ α).app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v)) :=
    ((Pf.overEdge (Pg.functor.app (op ⦋0⦌) v)).map (ArrowsOverTriangle.ofEdge₀₁ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
  let eg : Edge ((ArrowsOverTriangle.ofVertex₁ α).app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v))
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) v) :=
    ((Pg.overEdge v).map (ArrowsOverTriangle.ofEdge₁₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
  let eh : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) (Ph.functor.app (op ⦋0⦌) v))
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) v) :=
    ((Ph.overEdge v).map (ArrowsOverTriangle.ofEdge₀₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
  have hSpec := SlicePullback.compIso_hom_spec α Pf Pg Ph v
  have hef : ArrowsOverTriangle.map₀₁ α (homMk (Pf.overEdge (Pg.functor.app (op ⦋0⦌) v))) = homMk ef := by
    dsimp only [ef, ArrowsOverTriangle.map₀₁]; rw [homMk_ofEq_law]; rfl
  have heg : ArrowsOverTriangle.map₁₂ α (homMk (Pg.overEdge v)) = homMk eg := by
    dsimp only [eg, ArrowsOverTriangle.map₁₂]; rw [homMk_ofEq_law]; rfl
  have heh : ArrowsOverTriangle.map₀₂ α (homMk (Ph.overEdge v)) = homMk eh := by
    dsimp only [eh, ArrowsOverTriangle.map₀₂]; rw [homMk_ofEq_law]; rfl
  rw [hef, heg, heh] at hSpec
  let srcT : ArrowsOverTriangle α ⟶ X := ArrowsOverTriangle.toArrow α ≫ arrowEndpoint X 0
  obtain ⟨ec, hec⟩ : ∃ ec : Edge (Pf.functor.app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v))
      (Ph.functor.app (op ⦋0⦌) v),
      homMk ec = (SlicePullback.compIso α Pf Pg Ph v).hom :=
    exists_edge_of_homotopyCategory_hom (SlicePullback.compIso α Pf Pg Ph v).hom
  rw [← hec] at hSpec ⊢
  have h1 := congrArg (homotopyCategoryMap srcT) hSpec
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp, homotopyCategoryMap_homMk,
    homotopyCategoryMap_homMk, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk,
    homotopyCategoryMap_homMk] at h1
  have hE01 : ArrowsOverTriangle.ofEdge₀₁ α ≫ srcT = ArrowsOver.source f := by
    dsimp only [srcT]; rw [← Category.assoc, ArrowsOverTriangle.ofEdge₀₁_toArrow]
  have hE12 : ArrowsOverTriangle.ofEdge₁₂ α ≫ srcT = ArrowsOver.source g := by
    dsimp only [srcT]; rw [← Category.assoc, ArrowsOverTriangle.ofEdge₁₂_toArrow]
  have hE02 : ArrowsOverTriangle.ofEdge₀₂ α ≫ srcT = ArrowsOver.source h := by
    dsimp only [srcT]; rw [← Category.assoc, ArrowsOverTriangle.ofEdge₀₂_toArrow]
  have hV0 : ArrowsOverTriangle.ofVertex₀ α ≫ srcT =
      simplicialOvercategoryProjection (SSet.const x) := by
    rw [← ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ α, Category.assoc, hE01]
    exact ArrowsOver.ofSource_source f
  have hEdge01 : (((Pf.overEdge (Pg.functor.app (op ⦋0⦌) v)).map
      (ArrowsOverTriangle.ofEdge₀₁ α)).map srcT).edge =
      (Pf.edge (Pg.functor.app (op ⦋0⦌) v)).edge := by
    change ((ArrowsOverTriangle.ofEdge₀₁ α ≫ srcT).app (op ⦋1⦌)) _ = _
    rw [hE01]
    exact slicePullback_overEdge_map_source Pf _
  have hEdge12 : (((Pg.overEdge v).map (ArrowsOverTriangle.ofEdge₁₂ α)).map srcT).edge =
      (Pg.edge v).edge := by
    change ((ArrowsOverTriangle.ofEdge₁₂ α ≫ srcT).app (op ⦋1⦌)) _ = _
    rw [hE12]
    exact slicePullback_overEdge_map_source Pg v
  have hEdge02 : (((Ph.overEdge v).map (ArrowsOverTriangle.ofEdge₀₂ α)).map srcT).edge =
      (Ph.edge v).edge := by
    change ((ArrowsOverTriangle.ofEdge₀₂ α ≫ srcT).app (op ⦋1⦌)) _ = _
    rw [hE02]
    exact slicePullback_overEdge_map_source Ph v
  have hKey4 {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : X _⦋0⦌}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
      {ab₁ : Edge a₁ b₁} {ab₂ : Edge a₂ b₂} (hab : ab₁.edge = ab₂.edge)
      {bd₁ : Edge b₁ d₁} {bd₂ : Edge b₂ d₂} (hbd : bd₁.edge = bd₂.edge)
      {ac₁ : Edge a₁ c₁} {ac₂ : Edge a₂ c₂} (hac : ac₁.edge = ac₂.edge)
      {cd₁ : Edge c₁ d₁} {cd₂ : Edge c₂ d₂} (hcd : cd₁.edge = cd₂.edge)
      (heq : homMk ab₁ ≫ homMk bd₁ = homMk ac₁ ≫ homMk cd₁) :
      homMk ac₂ ≫ homMk cd₂ = homMk ab₂ ≫ homMk bd₂ := by
    subst ha hb hc hd
    rw [← Edge.ext hab, ← Edge.ext hbd, ← Edge.ext hac, ← Edge.ext hcd]
    exact heq.symm
  have hA := ConcreteCategory.congr_hom (NatTrans.congr_app hV0 (op ⦋0⦌))
    (Pf.functor.app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v))
  have hB := ConcreteCategory.congr_hom (NatTrans.congr_app hV0 (op ⦋0⦌)) (Ph.functor.app (op ⦋0⦌) v)
  have hC : srcT.app (op ⦋0⦌) ((ArrowsOverTriangle.ofVertex₁ α).app (op ⦋0⦌)
      (Pg.functor.app (op ⦋0⦌) v)) =
      (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) (Pg.functor.app (op ⦋0⦌) v) := by
    have hV1 : ArrowsOverTriangle.ofVertex₁ α ≫ srcT =
        simplicialOvercategoryProjection (SSet.const y) := by
      rw [← ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ α, Category.assoc, hE12]
      exact ArrowsOver.ofSource_source g
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hV1 (op ⦋0⦌)) _
  have hD : srcT.app (op ⦋0⦌) ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) v) =
      (simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) v := by
    have hV2 : ArrowsOverTriangle.ofVertex₂ α ≫ srcT =
        simplicialOvercategoryProjection (SSet.const z) := by
      rw [← ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ α, Category.assoc, hE02]
      exact ArrowsOver.ofTarget_source h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hV2 (op ⦋0⦌)) v
  exact hKey4 hA hB hC hD
    (by
      change ((ArrowsOverTriangle.ofVertex₀ α ≫ srcT).app (op ⦋1⦌)) ec.edge = _
      rw [hV0]; rfl)
    hEdge02 hEdge01 hEdge12 h1

/-- **Canonical isomorphism `(!_K)^*(v) ≅ K × A` in `h(X_{/K})`.**
Given a final object `t`, an effective epimorphism `u : t ⟶ K`, a map `bang : K ⟶ t`,
an object `v : X_{/t}` equipped with an isomorphism `eA : π_t(v) ≅ A` in `hX`,
`Pbang.functor v ≅ overcategoryVertex πK₁` in `h(X_{/K})`. -/
def pullbackAlongTerminalToConstantSliceIso (hX : IsInfinityTopos.{u, u + 1} X)
    {t K A : X _⦋0⦌} (ht : IsFinal X t)
    {u : Edge t K} (hu : IsEffectiveEpimorphism u)
    (bang : Edge K t)
    (Pu : SlicePullback (SSet.const t) (SSet.const K) (SSet.yonedaEquiv.symm u.edge))
    (Pbang : SlicePullback (SSet.const K) (SSet.const t) (SSet.yonedaEquiv.symm bang.edge))
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    (v : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (eA : HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) v) ≅
      HomotopyCategory.mk A) :
    letI : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk (Pbang.functor.app (op ⦋0⦌) v) ≅ HomotopyCategory.mk (overcategoryVertex πK₁) := by
  let : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let w := Pbang.functor.app (op ⦋0⦌) v
  let fwd : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (overcategoryVertex πK₁) :=
    (constantSliceRepresentableEquiv hqK hlimK hK₁ hK₂ (HomotopyCategory.mk w)).symm
      (homMk (Pbang.edge v) ≫ eA.hom)
  have hcomp_id : homMk u ≫ homMk bang = homMk (Edge.id t) := by
    obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
    exact hterm.hom_ext _ _
  let α := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp_id).some
  let Pid := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (Edge.id t)).some
  have hFib :
      (slicePullbackFibreFunctor Pu).map fwd ≫
        (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).hom =
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const t))).map
          ((SlicePullback.compIso α Pu Pbang Pid v).hom ≫ (Pid.idIso v).hom) ≫ eA.hom := by
    obtain ⟨efwd, hefwd⟩ : ∃ efwd : Edge w (overcategoryVertex πK₁), homMk efwd = fwd :=
      exists_edge_of_homotopyCategory_hom fwd
    have hRep := constantSliceRepresentableEquiv_apply hqK hlimK hK₁ hK₂ (HomotopyCategory.mk w) fwd
    rw [Equiv.apply_symm_apply] at hRep
    have hStep : (slicePullbackFibreFunctor Pu).map (homMk efwd) ≫
        homMk (Pu.edge (overcategoryVertex πK₁)) =
        homMk (Pu.edge w) ≫
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K))).map
            (homMk efwd) :=
      (Pu.homMk_edge_naturality efwd).symm
    have hLHS : (slicePullbackFibreFunctor Pu).map fwd ≫
        (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).hom =
        homMk (Pu.edge w) ≫ homMk (Pbang.edge v) ≫ eA.hom := by
      simp only [pullbackConstantSliceAtFinalIso, asIso_hom, pullbackConstantSliceAtFinalHom]
      rw [← hefwd]
      refine (Category.assoc ((slicePullbackFibreFunctor Pu).map (homMk efwd))
        (homMk (Pu.edge (overcategoryVertex πK₁))) _).symm.trans ?_
      rw [hStep]
      refine (Category.assoc (homMk (Pu.edge w))
        ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K))).map
          (homMk efwd)) _).trans ?_
      congr 1
      rw [hefwd]
      exact hRep.symm
    rw [hLHS, ← Category.assoc, compIso_projection_comp_edge α Pu Pbang Pid v]
    congr 1
    rw [Functor.map_comp, idIso_projection_eq_edge Pid v]
    rfl
  have hIsoFib : IsIso ((slicePullbackFibreFunctor Pu).map fwd) := by
    have hRHS : IsIso
        ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const t))).map
          ((SlicePullback.compIso α Pu Pbang Pid v).hom ≫ (Pid.idIso v).hom) ≫ eA.hom) := by
      have h1 : IsIso ((SlicePullback.compIso α Pu Pbang Pid v).hom ≫ (Pid.idIso v).hom) :=
        IsIso.comp_isIso
      have h2 : IsIso ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const t))).map
          ((SlicePullback.compIso α Pu Pbang Pid v).hom ≫ (Pid.idIso v).hom)) :=
        Functor.map_isIso _ _
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 (Iso.isIso_hom eA)
    have hComp : IsIso ((slicePullbackFibreFunctor Pu).map fwd ≫
        (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).hom) := hFib.symm ▸ hRHS
    exact IsIso.of_isIso_comp_right _ (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).hom
  haveI : IsIso fwd := isIso_of_slicePullbackFibreFunctor_effectiveEpimorphism hX ht hu Pu fwd hIsoFib
  exact asIso fwd

/-- For any effective epimorphism `u : t ⟶ K` from a final object `t` and any `0`-truncated
object `A`, the constant slice object `K × A` (`overcategoryVertex πK₁`) is `0`-truncated in
`X_{/K}`. -/
theorem isTruncatedObject_overcategoryVertex_constantSlice (hX : IsInfinityTopos.{u, u + 1} X)
    {t K A : X _⦋0⦌} (ht : IsFinal X t) (hA : IsTruncatedObject 0 A)
    {u : Edge t K} (hu : IsEffectiveEpimorphism u)
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK) :
    letI : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsTruncatedObject 0 (overcategoryVertex πK₁) := by
  let : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
  obtain ⟨bang, _⟩ : ∃ bang : Edge K t, homMk bang = hterm.from (HomotopyCategory.mk K) :=
    exists_edge_of_homotopyCategory_hom (hterm.from (HomotopyCategory.mk K))
  obtain ⟨eA, _⟩ : ∃ eA : Edge A t, homMk eA = hterm.from (HomotopyCategory.mk A) :=
    exists_edge_of_homotopyCategory_hom (hterm.from (HomotopyCategory.mk A))
  obtain ⟨Pu⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration u
  obtain ⟨Pbang⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration bang
  have hTruncV : IsTruncatedObject 0 (overcategoryVertex eA) := by
    have htriv : trivialKanFibrations
        (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
    have hEqv := categoricalEquivalence_of_rlp_monomorphisms htriv
    refine (isTruncatedObject_iff_of_categoricalEquivalence hEqv (overcategoryVertex eA)).1 ?_
    rw [simplicialOvercategoryProjection_overcategoryVertex]
    exact hA
  have hTruncPb : IsTruncatedObject 0 (Pbang.functor.app (op ⦋0⦌) (overcategoryVertex eA)) :=
    isTruncatedObject_functor Pbang hTruncV
  let eIso := pullbackAlongTerminalToConstantSliceIso hX ht hu bang Pu Pbang hqK hlimK hK₁ hK₂
    (overcategoryVertex eA)
    (eqToIso (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex eA)))
  exact (isTruncatedObject_iff_of_iso eIso 0).1 hTruncPb

/-- The canonical isomorphism `(!_K)^*(v) ≅ K × A` in `h(X_{/K})` is a monoid homomorphism
whenever `v` is a group object in `h(X_{/t})` and `eA : π_t(v) ≅ A` is a monoid homomorphism
in `hX` with `A` discrete (`0`-truncated). -/
theorem isMonHom_pullbackAlongTerminalToConstantSliceIso (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {t K A : X _⦋0⦌} (ht : IsFinal X t) (hA : IsTruncatedObject 0 A)
    [GrpObj (HomotopyCategory.mk A)]
    {u : Edge t K} (hu : IsEffectiveEpimorphism u)
    (bang : Edge K t)
    (Pu : SlicePullback (SSet.const t) (SSet.const K) (SSet.yonedaEquiv.symm u.edge))
    (Pbang : SlicePullback (SSet.const K) (SSet.const t) (SSet.yonedaEquiv.symm bang.edge))
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A))
    (hlimK : IsLimitDiagram qK)
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A}
    (hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK)
    (hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK)
    (v : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk v)]
    (eA : HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) v) ≅
      HomotopyCategory.mk A)
    (heA :
      letI : (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).IsEquivalence :=
        (isCategoricalEquivalence_sliceProjection_of_isFinal ht).isEquivalence_mapHomotopyCategory
      letI : PreservesFiniteProducts (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))) :=
        inferInstance
      letI : (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI : MonObj (HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) v)) :=
        (SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).monObjObj
          (HomotopyCategory.mk v)
      IsMonHom eA.hom) :
    letI : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory Pbang.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX Pbang
    letI : (SSet.mapHomotopyCategory Pbang.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI : MonObj (HomotopyCategory.mk (Pbang.functor.app (op ⦋0⦌) v)) :=
      (SSet.mapHomotopyCategory Pbang.functor).monObjObj (HomotopyCategory.mk v)
    letI := constantSliceGrpObj hqK hlimK hK₁ hK₂
    IsMonHom (pullbackAlongTerminalToConstantSliceIso hX ht hu bang Pu Pbang hqK hlimK hK₁ hK₂ v eA).hom := by
  let : (simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pu.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pu
  let : (SSet.mapHomotopyCategory Pu.functor).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pbang.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pbang
  let : (SSet.mapHomotopyCategory Pbang.functor).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let : (SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).IsEquivalence :=
    (isCategoricalEquivalence_sliceProjection_of_isFinal ht).isEquivalence_mapHomotopyCategory
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))) :=
    inferInstance
  let : (SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
  let : (slicePullbackFibreFunctor Pu).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let mPbang : MonObj (HomotopyCategory.mk (Pbang.functor.app (op ⦋0⦌) v)) :=
    (SSet.mapHomotopyCategory Pbang.functor).monObjObj (HomotopyCategory.mk v)
  let : GrpObj (HomotopyCategory.mk (overcategoryVertex πK₁)) :=
    constantSliceGrpObj hqK hlimK hK₁ hK₂
  have hTruncK : IsTruncatedObject 0 (overcategoryVertex πK₁) :=
    isTruncatedObject_overcategoryVertex_constantSlice hX ht hA hu hqK hlimK hK₁ hK₂
  refine @isMonHom_of_slicePullback_effectiveEpimorphism X _ hX _ t K ht u hu Pu _
    (Pbang.functor.app (op ⦋0⦌) v) (overcategoryVertex πK₁) hTruncK mPbang _
    (pullbackAlongTerminalToConstantSliceIso hX ht hu bang Pu Pbang hqK hlimK hK₁ hK₂ v eA).hom ?_
  let w := Pbang.functor.app (op ⦋0⦌) v
  let fwd : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (overcategoryVertex πK₁) :=
    (pullbackAlongTerminalToConstantSliceIso hX ht hu bang Pu Pbang hqK hlimK hK₁ hK₂ v eA).hom
  have hcomp_id : homMk u ≫ homMk bang = homMk (Edge.id t) := by
    obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
    exact hterm.hom_ext _ _
  let α := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp_id).some
  let Pid := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (Edge.id t)).some
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pid.functor) :=
    preservesFiniteProducts_slicePullbackFunctor hX Pid
  let : (SSet.mapHomotopyCategory Pid.functor).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  have hFib :
      (slicePullbackFibreFunctor Pu).map fwd ≫
        (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).hom =
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const t))).map
          ((SlicePullback.compIso α Pu Pbang Pid v).hom ≫ (Pid.idIso v).hom) ≫ eA.hom := by
    have hfwd_def : fwd = (constantSliceRepresentableEquiv hqK hlimK hK₁ hK₂ (HomotopyCategory.mk w)).symm
        (homMk (Pbang.edge v) ≫ eA.hom) := rfl
    obtain ⟨efwd, hefwd⟩ : ∃ efwd : Edge w (overcategoryVertex πK₁), homMk efwd = fwd :=
      exists_edge_of_homotopyCategory_hom fwd
    have hRep := constantSliceRepresentableEquiv_apply hqK hlimK hK₁ hK₂ (HomotopyCategory.mk w) fwd
    rw [hfwd_def, Equiv.apply_symm_apply] at hRep
    have hStep : (slicePullbackFibreFunctor Pu).map (homMk efwd) ≫
        homMk (Pu.edge (overcategoryVertex πK₁)) =
        homMk (Pu.edge w) ≫
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K))).map
            (homMk efwd) :=
      (Pu.homMk_edge_naturality efwd).symm
    have hLHS : (slicePullbackFibreFunctor Pu).map fwd ≫
        (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).hom =
        homMk (Pu.edge w) ≫ homMk (Pbang.edge v) ≫ eA.hom := by
      simp only [pullbackConstantSliceAtFinalIso, asIso_hom, pullbackConstantSliceAtFinalHom]
      rw [← hefwd]
      refine (Category.assoc ((slicePullbackFibreFunctor Pu).map (homMk efwd))
        (homMk (Pu.edge (overcategoryVertex πK₁))) _).symm.trans ?_
      rw [hStep]
      refine (Category.assoc (homMk (Pu.edge w))
        ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const K))).map
          (homMk efwd)) _).trans ?_
      congr 1
      rw [hefwd]
      exact hRep.symm
    rw [hLHS, ← Category.assoc, compIso_projection_comp_edge α Pu Pbang Pid v]
    congr 1
    rw [Functor.map_comp, idIso_projection_eq_edge Pid v]
    rfl
  let F_pb := SSet.mapHomotopyCategory Pbang.functor
  let F_u := SSet.mapHomotopyCategory Pu.functor
  let F_id := SSet.mapHomotopyCategory Pid.functor
  let π_t := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let mFu : MonObj (F_u.obj (F_pb.obj (HomotopyCategory.mk v))) :=
    @Functor.monObjObj _ _ _ _ _ _ F_u _ (F_pb.obj (HomotopyCategory.mk v)) mPbang
  let mComp : MonObj ((F_pb ⋙ F_u).obj (HomotopyCategory.mk v)) :=
    @Functor.monObjObj _ _ _ _ _ _ (F_pb ⋙ F_u)
      (Functor.Monoidal.ofChosenFiniteProducts (F_pb ⋙ F_u)).toLaxMonoidal (HomotopyCategory.mk v) _
  let mFid : MonObj (F_id.obj (HomotopyCategory.mk v)) := F_id.monObjObj (HomotopyCategory.mk v)
  let mId1 : MonObj ((𝟭 _).obj (HomotopyCategory.mk v)) :=
    @Functor.monObjObj _ _ _ _ _ _ (𝟭 _) (Functor.Monoidal.ofChosenFiniteProducts (𝟭 _)).toLaxMonoidal
      (HomotopyCategory.mk v) _
  -- Step 1: `compIso ≫ idIso` is `IsMonHom` in `h(X_{/t})` from `mFu` to `HomotopyCategory.mk v`.
  have h1 : @IsMonHom _ _ _ _ _ mComp mFid (SlicePullback.compIso α Pu Pbang Pid v).hom :=
    isMonHom_of_natIso_cartesian (compNatIso α Pu Pbang Pid) (HomotopyCategory.mk v)
  have h2a : @IsMonHom _ _ _ _ _ mFid mId1 (Pid.idIso v).hom :=
    isMonHom_of_natIso_cartesian (idNatIso Pid) (HomotopyCategory.mk v)
  have h2b : @IsMonHom _ _ _ ((𝟭 _).obj (HomotopyCategory.mk v)) (HomotopyCategory.mk v)
      mId1 inferInstance (𝟙 (HomotopyCategory.mk v)) :=
    isMonHom_id_of_idFunctor_cartesian (HomotopyCategory.mk v)
  have h2 : @IsMonHom _ _ _ _ _ mFid inferInstance (Pid.idIso v).hom := by
    have hcomp := @isMonHom_comp_explicit _ _ _ _ _ _ mFid mId1 inferInstance
      (Pid.idIso v).hom (𝟙 (HomotopyCategory.mk v)) h2a h2b
    exact (Category.comp_id (Pid.idIso v).hom) ▸ hcomp
  have hId_slice : @IsMonHom _ _ _ _ _ mFu mComp (𝟙 _) :=
    isMonHom_id_comp_ofChosenFiniteProducts F_pb F_u (HomotopyCategory.mk v)
  have hSliceComp : @IsMonHom _ _ _ _ _ mFu inferInstance
      ((SlicePullback.compIso α Pu Pbang Pid v).hom ≫ (Pid.idIso v).hom) := by
    have h01 := @isMonHom_comp_explicit _ _ _ _ _ _ mFu mComp mFid
      (𝟙 _) (SlicePullback.compIso α Pu Pbang Pid v).hom hId_slice h1
    have h01' : @IsMonHom _ _ _ _ _ mFu mFid (SlicePullback.compIso α Pu Pbang Pid v).hom :=
      (Category.id_comp (SlicePullback.compIso α Pu Pbang Pid v).hom) ▸ h01
    exact @isMonHom_comp_explicit _ _ _ _ _ _ mFu mFid inferInstance _ _ h01' h2
  -- Step 2: Apply `π_t` and compare `π_t.monObjObj mFu` with `(slicePullbackFibreFunctor Pu).monObjObj mPbang`.
  let mπFu : MonObj (π_t.obj (F_u.obj (F_pb.obj (HomotopyCategory.mk v)))) :=
    @Functor.monObjObj _ _ _ _ _ _ π_t _ _ mFu
  let mFibreW : MonObj ((slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk w)) :=
    @Functor.monObjObj _ _ _ _ _ _ (slicePullbackFibreFunctor Pu) _ (HomotopyCategory.mk w) mPbang
  have hMapSlice : @IsMonHom _ _ _ _ _ mπFu (π_t.monObjObj (HomotopyCategory.mk v))
      (π_t.map ((SlicePullback.compIso α Pu Pbang Pid v).hom ≫ (Pid.idIso v).hom)) :=
    @isMonHom_map_explicit _ _ _ _ _ _ π_t _ _ _ mFu inferInstance _ hSliceComp
  have hFibreId : @IsMonHom _ _ _ ((slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk w))
      (π_t.obj (F_u.obj (HomotopyCategory.mk w))) mFibreW mπFu (𝟙 _) := by
    let : MonObj (HomotopyCategory.mk w) := mPbang
    have h_eq : F_u ⋙ π_t = slicePullbackFibreFunctor Pu :=
      (congrArg Cat.Hom.toFunctor
        (hoFunctor.map_comp Pu.functor (simplicialOvercategoryProjection (SSet.const t)))).symm
    let mFuπ : MonObj ((F_u ⋙ π_t).obj (HomotopyCategory.mk w)) :=
      @Functor.monObjObj _ _ _ _ _ _ (F_u ⋙ π_t)
        (Functor.Monoidal.ofChosenFiniteProducts (F_u ⋙ π_t)).toLaxMonoidal (HomotopyCategory.mk w) mPbang
    have h_iso : @IsMonHom _ _ _ _ _ mFibreW mFuπ (𝟙 _) := by
      have h' := @isMonHom_of_natIso_cartesian _ _ _ _ _ _ (slicePullbackFibreFunctor Pu) (F_u ⋙ π_t)
        _ _ (eqToIso h_eq.symm) (HomotopyCategory.mk w) mPbang
      have happ : (eqToIso h_eq.symm).hom.app (HomotopyCategory.mk w) =
          𝟙 ((slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk w)) := by
        simp only [eqToIso.hom, eqToHom_app]
        exact eqToHom_refl _ rfl
      exact happ ▸ h'
    have h_inv : @IsMonHom _ _ _ _ _ mFuπ mπFu (𝟙 _) :=
      @isMonHom_inv_explicit _ _ _ _ _ mπFu mFuπ (Iso.refl _)
        (isMonHom_id_comp_ofChosenFiniteProducts F_u π_t (HomotopyCategory.mk w))
    have h_all := @isMonHom_comp_explicit _ _ _ _ _ _ mFibreW mFuπ mπFu (𝟙 _) (𝟙 _) h_iso h_inv
    exact (Category.id_comp (𝟙 ((slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk w)))) ▸ h_all
  let mFibreK : MonObj ((slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk (overcategoryVertex πK₁))) :=
    (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk (overcategoryVertex πK₁))
  have hθMon : @IsMonHom _ _ _ _ _ mFibreK inferInstance
      (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).hom :=
    isMonHom_pullbackConstantSliceAtFinalIso hX ht Pu hqK hlimK hK₁ hK₂
  have hθInvMon : @IsMonHom _ _ _ _ _ inferInstance mFibreK
      (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).inv :=
    @isMonHom_inv_explicit _ _ _ _ _ mFibreK inferInstance
      (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂) hθMon
  have hEqFwd : (slicePullbackFibreFunctor Pu).map fwd =
      ((𝟙 ((slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk w)) ≫
          π_t.map ((SlicePullback.compIso α Pu Pbang Pid v).hom ≫ (Pid.idIso v).hom)) ≫
        eA.hom) ≫ (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).inv := by
    have hStep1 : (slicePullbackFibreFunctor Pu).map fwd =
        ((slicePullbackFibreFunctor Pu).map fwd ≫
          (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).hom) ≫
          (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).inv := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hStep2 : ((slicePullbackFibreFunctor Pu).map fwd ≫
          (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).hom) ≫
          (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).inv =
        (π_t.map ((SlicePullback.compIso α Pu Pbang Pid v).hom ≫ (Pid.idIso v).hom) ≫ eA.hom) ≫
          (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).inv := by
      rw [hFib]; rfl
    have hStep3 : (π_t.map ((SlicePullback.compIso α Pu Pbang Pid v).hom ≫ (Pid.idIso v).hom) ≫ eA.hom) ≫
          (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).inv =
        ((𝟙 ((slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk w)) ≫
            π_t.map ((SlicePullback.compIso α Pu Pbang Pid v).hom ≫ (Pid.idIso v).hom)) ≫
          eA.hom) ≫ (pullbackConstantSliceAtFinalIso ht Pu hqK hlimK hK₁ hK₂).inv := by
      congr 2
      exact (Category.id_comp _).symm
    exact hStep1.trans (hStep2.trans hStep3)
  have hA1 := @isMonHom_comp_explicit _ _ _ _ _ _ mFibreW mπFu (π_t.monObjObj (HomotopyCategory.mk v))
    _ _ hFibreId hMapSlice
  have hA2 := @isMonHom_comp_explicit _ _ _ _ _ _ mFibreW (π_t.monObjObj (HomotopyCategory.mk v))
    inferInstance _ _ hA1 heA
  have hA3 := @isMonHom_comp_explicit _ _ _ _ _ _ mFibreW inferInstance mFibreK _ _ hA2 hθInvMon
  exact hEqFwd.symm ▸ hA3

/-- Given a commuting square of edges `u₁ ≫ e = d = e_t ≫ u₂` witnessed by `α₁`, `α₂` with
`homMk e_t` an isomorphism, constructs the canonical natural isomorphism of fibre functors
`Pe.functor ⋙ slicePullbackFibreFunctor Pu₁ ≅ slicePullbackFibreFunctor Pu₂`. -/
def slicePullbackFibreSquareNatIsoOfComp
    {t₁ t₂ y z : X _⦋0⦌}
    {u₁ : Edge t₁ y} {u₂ : Edge t₂ z} {e : Edge y z} {e_t : Edge t₁ t₂} {d : Edge t₁ z}
    (α₁ : Edge.CompStruct u₁ e d) (α₂ : Edge.CompStruct e_t u₂ d)
    (he_t : IsIso (homMk e_t))
    (Pu₁ : SlicePullback (SSet.const t₁) (SSet.const y) (SSet.yonedaEquiv.symm u₁.edge))
    (Pu₂ : SlicePullback (SSet.const t₂) (SSet.const z) (SSet.yonedaEquiv.symm u₂.edge))
    (Pe : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    (Pe_t : SlicePullback (SSet.const t₁) (SSet.const t₂) (SSet.yonedaEquiv.symm e_t.edge))
    (Pd : SlicePullback (SSet.const t₁) (SSet.const z) (SSet.yonedaEquiv.symm d.edge)) :
    SSet.mapHomotopyCategory Pe.functor ⋙ slicePullbackFibreFunctor Pu₁ ≅
      slicePullbackFibreFunctor Pu₂ := by
  let π₁ := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const t₁ : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let π₂ := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const t₂ : (Δ[0] : SSet.{u + 1}) ⟶ X))
  have h1 : SSet.mapHomotopyCategory Pe.functor ⋙ slicePullbackFibreFunctor Pu₁ =
      (SSet.mapHomotopyCategory Pe.functor ⋙ SSet.mapHomotopyCategory Pu₁.functor) ⋙ π₁ := by
    have h := congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp Pu₁.functor (simplicialOvercategoryProjection (SSet.const t₁)))
    change SSet.mapHomotopyCategory Pe.functor ⋙ slicePullbackFibreFunctor Pu₁ = _
    rw [show slicePullbackFibreFunctor Pu₁ = SSet.mapHomotopyCategory Pu₁.functor ⋙ π₁ from h]
    rfl
  have h2 : (SSet.mapHomotopyCategory Pu₂.functor ⋙ SSet.mapHomotopyCategory Pe_t.functor) ⋙ π₁ =
      SSet.mapHomotopyCategory Pu₂.functor ⋙ slicePullbackFibreFunctor Pe_t := by
    have h := (congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp Pe_t.functor (simplicialOvercategoryProjection (SSet.const t₁)))).symm
    change (SSet.mapHomotopyCategory Pu₂.functor ⋙ SSet.mapHomotopyCategory Pe_t.functor) ⋙ π₁ = _
    rw [show slicePullbackFibreFunctor Pe_t = SSet.mapHomotopyCategory Pe_t.functor ⋙ π₁ from h.symm]
    rfl
  have h3 : SSet.mapHomotopyCategory Pu₂.functor ⋙ π₂ = slicePullbackFibreFunctor Pu₂ :=
    (congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp Pu₂.functor (simplicialOvercategoryProjection (SSet.const t₂)))).symm
  exact eqToIso h1 ≪≫
    Functor.isoWhiskerRight (compNatIso α₁ Pu₁ Pe Pd ≪≫ (compNatIso α₂ Pe_t Pu₂ Pd).symm) π₁ ≪≫
    eqToIso h2 ≪≫
    Functor.isoWhiskerLeft (SSet.mapHomotopyCategory Pu₂.functor) (edgeNatIsoOfIsIso he_t Pe_t) ≪≫
    eqToIso h3

set_option backward.isDefEq.respectTransparency false in
/-- Explicit formula for the component of `slicePullbackFibreSquareNatIsoOfComp`. -/
theorem slicePullbackFibreSquareNatIsoOfComp_hom_app
    {t₁ t₂ y z : X _⦋0⦌}
    {u₁ : Edge t₁ y} {u₂ : Edge t₂ z} {e : Edge y z} {e_t : Edge t₁ t₂} {d : Edge t₁ z}
    (α₁ : Edge.CompStruct u₁ e d) (α₂ : Edge.CompStruct e_t u₂ d)
    (he_t : IsIso (homMk e_t))
    (Pu₁ : SlicePullback (SSet.const t₁) (SSet.const y) (SSet.yonedaEquiv.symm u₁.edge))
    (Pu₂ : SlicePullback (SSet.const t₂) (SSet.const z) (SSet.yonedaEquiv.symm u₂.edge))
    (Pe : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    (Pe_t : SlicePullback (SSet.const t₁) (SSet.const t₂) (SSet.yonedaEquiv.symm e_t.edge))
    (Pd : SlicePullback (SSet.const t₁) (SSet.const z) (SSet.yonedaEquiv.symm d.edge))
    (v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    (slicePullbackFibreSquareNatIsoOfComp α₁ α₂ he_t Pu₁ Pu₂ Pe Pe_t Pd).hom.app
        (HomotopyCategory.mk v) =
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const t₁ : (Δ[0] : SSet.{u + 1}) ⟶ X))).map
        ((SlicePullback.compIso α₁ Pu₁ Pe Pd v).hom ≫
          (SlicePullback.compIso α₂ Pe_t Pu₂ Pd v).inv) ≫
        homMk (Pe_t.edge (Pu₂.functor.app (op ⦋0⦌) v)) := by
  dsimp only [slicePullbackFibreSquareNatIsoOfComp]
  simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom]
  have hRefl {a : X.HomotopyCategory} (h : a = a) : eqToHom h = 𝟙 a := eqToHom_refl _ rfl
  rw [hRefl, hRefl, hRefl, Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

/-- Given a commuting square `homMk u₁ ≫ homMk e = homMk e_t ≫ homMk u₂` in `hX` with `homMk e_t`
an isomorphism, constructs a natural isomorphism of fibre functors
`Pe.functor ⋙ slicePullbackFibreFunctor Pu₁ ≅ slicePullbackFibreFunctor Pu₂`. -/
def slicePullbackFibreSquareNatIso (hX : IsInfinityTopos.{u, u + 1} X)
    {t₁ t₂ y z : X _⦋0⦌}
    {u₁ : Edge t₁ y} {u₂ : Edge t₂ z} {e : Edge y z} {e_t : Edge t₁ t₂}
    (he_t : IsIso (homMk e_t))
    (hsq : homMk u₁ ≫ homMk e = homMk e_t ≫ homMk u₂)
    (Pu₁ : SlicePullback (SSet.const t₁) (SSet.const y) (SSet.yonedaEquiv.symm u₁.edge))
    (Pu₂ : SlicePullback (SSet.const t₂) (SSet.const z) (SSet.yonedaEquiv.symm u₂.edge))
    (Pe : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge)) :
    SSet.mapHomotopyCategory Pe.functor ⋙ slicePullbackFibreFunctor Pu₁ ≅
      slicePullbackFibreFunctor Pu₂ := by
  let hd := exists_edge_of_homotopyCategory_hom (homMk u₁ ≫ homMk e)
  let d : Edge t₁ z := hd.choose
  have h1 : homMk u₁ ≫ homMk e = homMk d := hd.choose_spec.symm
  have h2 : homMk e_t ≫ homMk u₂ = homMk d := hsq.symm.trans h1
  let α₁ := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h1).some
  let α₂ := (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h2).some
  let Pe_t := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration e_t).some
  let Pd := (nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration d).some
  exact slicePullbackFibreSquareNatIsoOfComp α₁ α₂ he_t Pu₁ Pu₂ Pe Pe_t Pd

end SlicePullbackNaturalityAndConstantPullback

/-! ## Section 3: Slice-level naturality of the Eilenberg–MacLane fiber isomorphism -/

section SliceNaturalityOfFiberIso

open HigherToposTheory.BandedGerbeEMAdapter

/-- Evaluating `P.square` at a vertex `z : Z₀` lifts to a natural family `K ⊗ Δ¹ ⟶ ArrowsOver u_z`. -/
private def evalOverMap {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge) :
    simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X) ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ ArrowsOver u_z :=
  pullback.lift (P.square ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex z X)) (snd _ _) (by
    have h : (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex z X) ≫ arrowEndpoint X 1 =
        arrowEndpoint ((ihom Z).obj X) 1 ≫ evalAtVertex z X :=
      ihom_map_comp_evalAtVertex _ (evalAtVertex z X)
    rw [Category.assoc, h, ← Category.assoc P.square, P.square_target, Category.assoc,
      SSet.yonedaEquiv_symm_comp, ← hu_z]
    rfl)

omit [X.Quasicategory] in
private theorem ι₀_evalOverMap {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge) :
    SSet.ι₀ ≫ evalOverMap P z u_z hu_z =
      P.functor ≫ pointSliceMap (evalAtVertex z X) s ≫ ArrowsOver.ofSource u_z := by
  apply pullback.hom_ext
  · rw [Category.assoc, evalOverMap, pullback.lift_fst, Category.assoc, Category.assoc,
      ArrowsOver.ofSource_toArrow, ← Category.assoc SSet.ι₀, P.square_zero, Category.assoc,
      SliceClassification.pointSliceMap_overcategoryArrow]
  · rw [Category.assoc, evalOverMap, pullback.lift_snd, Category.assoc, Category.assoc,
      ArrowsOver.ofSource_toInterval, SSet.ι₀_snd, SSet.comp_const, SSet.comp_const]

omit [X.Quasicategory] in
private theorem ι₁_evalOverMap {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge) :
    SSet.ι₁ ≫ evalOverMap P z u_z hu_z =
      pointSliceMap (evalAtVertex z X) g ≫ ArrowsOver.ofTarget u_z := by
  apply pullback.hom_ext
  · rw [Category.assoc, evalOverMap, pullback.lift_fst, Category.assoc,
      ArrowsOver.ofTarget_toArrow, ← Category.assoc SSet.ι₁, P.square_one,
      SliceClassification.pointSliceMap_overcategoryArrow]
  · rw [Category.assoc, evalOverMap, pullback.lift_snd, Category.assoc,
      ArrowsOver.ofTarget_toInterval, SSet.ι₁_snd, SSet.comp_const]

/-- Evaluated pullback edge in `ArrowsOver u_z` at an object `a` of `Fun(Z, X)_{/g}`. -/
private def evalOverEdge {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge)
    (a : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌) :
    Edge ((ArrowsOver.ofSource u_z).app (op ⦋0⦌)
        ((pointSliceMap (evalAtVertex z X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)))
      ((ArrowsOver.ofTarget u_z).app (op ⦋0⦌) (sliceValueAt z a)) :=
  Edge.mk (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge a ≫ evalOverMap P z u_z hu_z))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SlicePullback.δ_one_intervalEdge,
        Category.assoc, ι₀_evalOverMap, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SlicePullback.δ_zero_intervalEdge,
        Category.assoc, ι₁_evalOverMap, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)

omit [X.Quasicategory] in
private theorem evalOverEdge_map_source {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge)
    (a : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌) :
    ((evalOverEdge P z u_z hu_z a).map (ArrowsOver.source u_z)).edge =
      ((P.edge a).map (evalAtVertex z X)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge a ≫
    evalOverMap P z u_z hu_z)) ≫ ArrowsOver.source u_z = _
  have h : (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex z X) ≫ arrowEndpoint X 0 =
      arrowEndpoint ((ihom Z).obj X) 0 ≫ evalAtVertex z X :=
    ihom_map_comp_evalAtVertex _ (evalAtVertex z X)
  rw [Equiv.symm_apply_apply, P.yonedaEquiv_symm_edge, Category.assoc, evalOverMap,
    ArrowsOver.source, ← Category.assoc (pullback.lift _ _ _), pullback.lift_fst, Category.assoc,
    h, SlicePullback.projection, Category.assoc, ← Category.assoc P.square]

private theorem isCartesianEdge_evalOverEdge {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge)
    (a : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌) :
    IsCartesianEdge (ArrowsOver.toInterval u_z)
      (SSet.yonedaEquiv.symm (evalOverEdge P z u_z hu_z a).edge) := by
  have : ((ihom Z).obj X).Quasicategory := functorSimplicialSet_quasicategory Z X
  refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
  change IsCartesianEdge (arrowEndpoint X 1)
    (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge a ≫
      evalOverMap P z u_z hu_z)) ≫ ArrowsOver.toArrow u_z)
  rw [Equiv.symm_apply_apply, Category.assoc, evalOverMap, pullback.lift_fst,
    isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  have h := SliceClassification.isPullbackSquare_evaluation
    hX.connectivityAmbient.isCartesianFibration (P.isPullbackSquare_objectSquare a) z
  rw [SlicePullback.objectSquare, ← uncurry_natural_right, Category.assoc] at h
  exact h

omit [X.Quasicategory] in
private theorem evalOverEdge_naturality {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge)
    {a b : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌}
    (σ : Edge a b) :
    homMk (evalOverEdge P z u_z hu_z a) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget u_z)
          (homMk (σ.map (pointSliceMap (evalAtVertex z X) g))) =
      homotopyCategoryMap (ArrowsOver.ofSource u_z)
          (homMk (σ.map (P.functor ≫ pointSliceMap (evalAtVertex z X) s))) ≫
        homMk (evalOverEdge P z u_z hu_z b) := by
  let σ' : (Δ[1] : SSet.{u + 1}) ⟶ _ := SSet.yonedaEquiv.symm σ.edge
  let sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ ArrowsOver u_z :=
    lift (snd _ _ ≫ σ') (fst _ _) ≫ evalOverMap P z u_z hu_z
  have hfst (i : Fin 2) :
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ sq =
        IntervalCorrespondence.intervalEdge (σ'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) ≫
          evalOverMap P z u_z hu_z := by
    rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, SSet.const_comp]
  rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
  refine homMk_comp_eq_of_square (s := sq) ?_ ?_ ?_ ?_
  · rw [hfst, SlicePullback.edge_app_zero]
    exact Equiv.symm_apply_apply _ _
  · rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
    dsimp only [sq]
    rw [Category.assoc (SSet.yonedaEquiv.symm σ.edge), Category.assoc (P.functor),
      ← ι₀_evalOverMap P z u_z hu_z, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ evalOverMap P z u_z hu_z)
      (by apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, σ', SSet.comp_const])
  · rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
    dsimp only [sq]
    rw [Category.assoc (SSet.yonedaEquiv.symm σ.edge), ← ι₁_evalOverMap P z u_z hu_z,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ evalOverMap P z u_z hu_z)
      (by apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, σ', SSet.comp_const])
  · rw [hfst, SlicePullback.edge_app_one]
    exact Equiv.symm_apply_apply _ _

/-- Slice-level natural isomorphism
`P.functor ≫ pointSliceMap (evalAtVertex z X) s ≅ pointSliceMap (evalAtVertex z X) g ≫ Pz.functor`
in `h(X_{/s_z})`, factoring `evalOverEdge` through `Pz.overEdge`. -/
private def slicePullbackEvalIso {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge)
    (Pz : SlicePullback (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s))
      (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm u_z.edge)) :
    SSet.mapHomotopyCategory (P.functor ≫ pointSliceMap (evalAtVertex z X) s) ≅
      SSet.mapHomotopyCategory (pointSliceMap (evalAtVertex z X) g ≫ Pz.functor) := by
  have : ((ihom Z).obj X).Quasicategory := functorSimplicialSet_quasicategory Z X
  let : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let compIso (a : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌) :
      HomotopyCategory.mk ((P.functor ≫ pointSliceMap (evalAtVertex z X) s).app (op ⦋0⦌) a) ≅
      HomotopyCategory.mk ((pointSliceMap (evalAtVertex z X) g ≫ Pz.functor).app (op ⦋0⦌) a) := by
    let eEval := evalOverEdge P z u_z hu_z a
    have hEvalCart := isCartesianEdge_evalOverEdge hX P z u_z hu_z a
    have hB₁ (v : (simplicialOvercategory (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s) :
        (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
        Function.Bijective fun χ : HomotopyCategory.mk v ⟶
          HomotopyCategory.mk (Pz.functor.app (op ⦋0⦌) (sliceValueAt z a)) ↦
            homotopyCategoryMap (ArrowsOver.ofSource u_z) χ ≫ homMk (Pz.overEdge (sliceValueAt z a)) :=
      (ArrowsOver.bijective_comp (Pz.overEdge (sliceValueAt z a)) (Pz.isCartesianEdge_overEdge _)
        (ArrowsOver.ofSource_app_toInterval u_z _ _)).comp (ArrowsOver.bijective_map_ofSource v _)
    have hB₂ (v : (simplicialOvercategory (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s) :
        (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
        Function.Bijective fun χ : HomotopyCategory.mk v ⟶
          HomotopyCategory.mk ((pointSliceMap (evalAtVertex z X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)) ↦
            homotopyCategoryMap (ArrowsOver.ofSource u_z) χ ≫ homMk eEval :=
      (ArrowsOver.bijective_comp eEval hEvalCart
        (ArrowsOver.ofSource_app_toInterval u_z _ _)).comp (ArrowsOver.bijective_map_ofSource v _)
    let hom := Pz.factorOverEdge (homMk eEval)
    have hhom : homotopyCategoryMap (ArrowsOver.ofSource u_z) hom ≫
        homMk (Pz.overEdge (sliceValueAt z a)) = homMk eEval :=
      Pz.factorOverEdge_spec (homMk eEval)
    let inv := (hB₂ _).2 (homMk (Pz.overEdge (sliceValueAt z a)))
    have hinv : homotopyCategoryMap (ArrowsOver.ofSource u_z) inv.choose ≫ homMk eEval =
        homMk (Pz.overEdge (sliceValueAt z a)) := inv.choose_spec
    exact
      { hom := hom
        inv := inv.choose
        hom_inv_id := (hB₂ _).1 (by
          dsimp only
          rw [homotopyCategoryMap_comp, Category.assoc, hinv, hhom, homotopyCategoryMap_id_law,
            Category.id_comp])
        inv_hom_id := (hB₁ _).1 (by
          dsimp only
          rw [homotopyCategoryMap_comp, Category.assoc, hhom, hinv, homotopyCategoryMap_id_law,
            Category.id_comp]) }
  refine NatIso.ofComponents (fun v ↦ compIso (HomotopyCategory.objEquiv v)) (fun {v w} ψ ↦ ?_)
  obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective v
  obtain ⟨b, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective w
  obtain ⟨σ, rfl⟩ : ∃ σ : Edge a b, homMk σ = ψ := exists_edge_of_homotopyCategory_hom ψ
  have hB : Function.Bijective fun χ :
      HomotopyCategory.mk ((P.functor ≫ pointSliceMap (evalAtVertex z X) s).app (op ⦋0⦌) a) ⟶
      HomotopyCategory.mk (Pz.functor.app (op ⦋0⦌) (sliceValueAt z b)) ↦
        homotopyCategoryMap (ArrowsOver.ofSource u_z) χ ≫ homMk (Pz.overEdge (sliceValueAt z b)) :=
    (ArrowsOver.bijective_comp (Pz.overEdge (sliceValueAt z b)) (Pz.isCartesianEdge_overEdge _)
      (ArrowsOver.ofSource_app_toInterval u_z _ _)).comp (ArrowsOver.bijective_map_ofSource _ _)
  refine hB.1 ?_
  change homotopyCategoryMap (ArrowsOver.ofSource u_z)
      (homMk (σ.map (P.functor ≫ pointSliceMap (evalAtVertex z X) s)) ≫
        Pz.factorOverEdge (homMk (evalOverEdge P z u_z hu_z b))) ≫
      homMk (Pz.overEdge (sliceValueAt z b)) =
    homotopyCategoryMap (ArrowsOver.ofSource u_z)
      (Pz.factorOverEdge (homMk (evalOverEdge P z u_z hu_z a)) ≫
        homMk ((σ.map (pointSliceMap (evalAtVertex z X) g)).map Pz.functor)) ≫
      homMk (Pz.overEdge (sliceValueAt z b))
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp, Category.assoc, Category.assoc,
    Pz.factorOverEdge_spec, ← evalOverEdge_naturality P z u_z hu_z σ]
  have hPzNat : homotopyCategoryMap (ArrowsOver.ofSource u_z)
      (homMk ((σ.map (pointSliceMap (evalAtVertex z X) g)).map Pz.functor)) ≫
      homMk (Pz.overEdge (sliceValueAt z b)) =
      homMk (Pz.overEdge (sliceValueAt z a)) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget u_z)
          (homMk (σ.map (pointSliceMap (evalAtVertex z X) g))) := by
    rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
    exact (Pz.homMk_overEdge_naturality (σ.map (pointSliceMap (evalAtVertex z X) g))).symm
  rw [hPzNat, ← Category.assoc, Pz.factorOverEdge_spec]

private theorem slicePullbackEvalIso_hom_app {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge)
    (Pz : SlicePullback (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s))
      (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm u_z.edge))
    (a : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌) :
    (slicePullbackEvalIso hX P z u_z hu_z Pz).hom.app (HomotopyCategory.mk a) =
      Pz.factorOverEdge (homMk (evalOverEdge P z u_z hu_z a)) :=
  rfl

/-- Projected natural isomorphism
`P.fibreFunctorAt z ≅ mapHomotopyCategory (pointSliceMap (evalAtVertex z X) g) ⋙ Pz.fibreFunctor`
induced directly from `slicePullbackEvalIso`. -/
private def slicePullbackEvalFibreIso {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge)
    (Pz : SlicePullback (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s))
      (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm u_z.edge)) :
    P.fibreFunctorAt z ≅
      SSet.mapHomotopyCategory (pointSliceMap (evalAtVertex z X) g) ⋙ Pz.fibreFunctor := by
  let πs := simplicialOvercategoryProjection (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hLHS : P.fibreFunctorAt z =
      SSet.mapHomotopyCategory (P.functor ≫ pointSliceMap (evalAtVertex z X) s) ⋙
        SSet.mapHomotopyCategory πs := by
    change SSet.mapHomotopyCategory (P.functor ≫ simplicialOvercategoryProjection (SSet.const s)) ⋙
        SSet.mapHomotopyCategory (evalAtVertex z X) = _
    rw [← mapHomotopyCategory_comp_law, ← mapHomotopyCategory_comp_law, Category.assoc,
      Category.assoc, pointSliceMap_projection (evalAtVertex z X) s]
  have hRHS :
      SSet.mapHomotopyCategory (pointSliceMap (evalAtVertex z X) g ≫ Pz.functor) ⋙
        SSet.mapHomotopyCategory πs =
      SSet.mapHomotopyCategory (pointSliceMap (evalAtVertex z X) g) ⋙ Pz.fibreFunctor := by
    rw [← mapHomotopyCategory_comp_law, Category.assoc]
    exact mapHomotopyCategory_comp_law (pointSliceMap (evalAtVertex z X) g) (Pz.functor ≫ πs)
  exact eqToIso hLHS ≪≫
    Functor.isoWhiskerRight (slicePullbackEvalIso hX P z u_z hu_z Pz)
      (SSet.mapHomotopyCategory πs) ≪≫
    eqToIso hRHS

private theorem slicePullbackEvalFibreIso_hom_app {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge)
    (Pz : SlicePullback (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s))
      (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm u_z.edge))
    (a : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌) :
    have hProj : (evalAtVertex z X).app (op ⦋0⦌)
        ((simplicialOvercategoryProjection (SSet.const s)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)) =
        (simplicialOvercategoryProjection (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s))).app
          (op ⦋0⦌) ((pointSliceMap (evalAtVertex z X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)) :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex z X) s) (op ⦋0⦌)) _).symm
    (slicePullbackEvalFibreIso hX P z u_z hu_z Pz).hom.app (HomotopyCategory.mk a) =
      eqToHom (congrArg HomotopyCategory.mk hProj) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
          (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s)))).map
          (Pz.factorOverEdge (homMk (evalOverEdge P z u_z hu_z a))) := by
  intro hProj
  dsimp only [slicePullbackEvalFibreIso]
  simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, slicePullbackEvalIso_hom_app]
  have hR : eqToHom (Functor.congr_obj
      (show SSet.mapHomotopyCategory (pointSliceMap (evalAtVertex z X) g ≫ Pz.functor) ⋙
            SSet.mapHomotopyCategory (simplicialOvercategoryProjection
              (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s))) =
          SSet.mapHomotopyCategory (pointSliceMap (evalAtVertex z X) g) ⋙ Pz.fibreFunctor by
        rw [← mapHomotopyCategory_comp_law, Category.assoc]
        exact mapHomotopyCategory_comp_law (pointSliceMap (evalAtVertex z X) g)
          (Pz.functor ≫ simplicialOvercategoryProjection _))
      (HomotopyCategory.mk a)) =
      𝟙 ((SSet.mapHomotopyCategory (pointSliceMap (evalAtVertex z X) g) ⋙ Pz.fibreFunctor).obj
        (HomotopyCategory.mk a)) := eqToHom_refl _ rfl
  rw [hR]
  congr 1
  exact Category.comp_id _

private theorem slicePullbackEvalFibreIso_edge {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (z : Z _⦋0⦌)
    (u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g))
    (hu_z : (L.map (evalAtVertex z X)).edge = u_z.edge)
    (Pz : SlicePullback (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s))
      (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm u_z.edge))
    (a : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌) :
    (slicePullbackEvalFibreIso hX P z u_z hu_z Pz).hom.app (HomotopyCategory.mk a) ≫
      homMk (Pz.edge (sliceValueAt z a)) =
      homMk ((P.edge a).map (evalAtVertex z X)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex z X) g) (op ⦋0⦌)) a).symm) := by
  let : (simplicialOvercategory (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  rw [slicePullbackEvalFibreIso_hom_app]
  refine (Category.assoc _ _ _).trans ?_
  have hSpec := Pz.factorOverEdge_spec (homMk (evalOverEdge P z u_z hu_z a))
  obtain ⟨eχ, heχ⟩ : ∃ eχ : Edge
      ((pointSliceMap (evalAtVertex z X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a))
      (Pz.functor.app (op ⦋0⦌) (sliceValueAt z a)),
      homMk eχ = Pz.factorOverEdge (homMk (evalOverEdge P z u_z hu_z a)) :=
    exists_edge_of_homotopyCategory_hom (Pz.factorOverEdge (homMk (evalOverEdge P z u_z hu_z a)))
  rw [← heχ] at hSpec ⊢
  have h1 := congrArg (homotopyCategoryMap (ArrowsOver.source u_z)) hSpec
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk,
    homotopyCategoryMap_homMk, homotopyCategoryMap_homMk] at h1
  have hS0 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ArrowsOver.ofSource_source u_z) (op ⦋0⦌))
    ((pointSliceMap (evalAtVertex z X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a))
  have hS1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ArrowsOver.ofSource_source u_z) (op ⦋0⦌))
    (Pz.functor.app (op ⦋0⦌) (sliceValueAt z a))
  have hT1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (ArrowsOver.ofTarget_source u_z) (op ⦋0⦌)) (sliceValueAt z a)
  have hKey {a₁ a₂ a₀ b₁ b₂ c₁ c₂ c₀ : X _⦋0⦌}
      (ha : a₁ = a₂) (ha₀ : a₀ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hc₀ : c₀ = c₂)
      {ab₁ : Edge a₁ b₁} {ab₂ : Edge a₂ b₂} (hab : ab₁.edge = ab₂.edge)
      {bc₁ : Edge b₁ c₁} {bc₂ : Edge b₂ c₂} (hbc : bc₁.edge = bc₂.edge)
      {ac₁ : Edge a₁ c₁} {ac₂ : Edge a₀ c₀} (hac : ac₁.edge = ac₂.edge)
      (heq : homMk ab₁ ≫ homMk bc₁ = homMk ac₁) :
      eqToHom (congrArg HomotopyCategory.mk ha₀) ≫ homMk ab₂ ≫ homMk bc₂ =
        homMk ac₂ ≫ eqToHom (congrArg HomotopyCategory.mk hc₀) := by
    subst ha ha₀ hb hc hc₀
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [← Edge.ext hab, ← Edge.ext hbc, ← Edge.ext hac]
    exact heq
  have ha₀ : (evalAtVertex z X).app (op ⦋0⦌)
      ((simplicialOvercategoryProjection (SSet.const s)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)) =
      (simplicialOvercategoryProjection (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) s))).app
        (op ⦋0⦌) ((pointSliceMap (evalAtVertex z X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)) :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex z X) s) (op ⦋0⦌)) _).symm
  have hc₀ : (evalAtVertex z X).app (op ⦋0⦌)
      ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) a) =
      (simplicialOvercategoryProjection (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g))).app
        (op ⦋0⦌) (sliceValueAt z a) :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex z X) g) (op ⦋0⦌)) a).symm
  exact hKey hS0 ha₀ hS1 hT1 hc₀
    (by
      change ((ArrowsOver.ofSource u_z ≫ ArrowsOver.source u_z).app (op ⦋1⦌)) eχ.edge = _
      rw [ArrowsOver.ofSource_source u_z]; rfl)
    (slicePullback_overEdge_map_source Pz (sliceValueAt z a))
    (evalOverEdge_map_source P z u_z hu_z a) h1

/-- Cartesian cancellation along `ArrowsOverTriangle.map₀₂ α (homMk (Pd.overEdge w))`. -/
private theorem arrowsOverTriangle_cancel_overEdge {x y z : X _⦋0⦌}
    {f₁ : Edge x y} {f₂ : Edge y z} {d : Edge x z} (α : Edge.CompStruct f₁ f₂ d)
    (Pd : SlicePullback (SSet.const x) (SSet.const z) (SSet.yonedaEquiv.symm d.edge))
    {v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {w : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {u₁ u₂ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk (Pd.functor.app (op ⦋0⦌) w)}
    (heq : homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) u₁ ≫
        ArrowsOverTriangle.map₀₂ α (homMk (Pd.overEdge w)) =
      homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) u₂ ≫
        ArrowsOverTriangle.map₀₂ α (homMk (Pd.overEdge w))) :
    u₁ = u₂ := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have : InnerFibration (ArrowsOverTriangle.toTriangle α) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 this))
  let eh : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) (Pd.functor.app (op ⦋0⦌) w))
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) w) :=
    ((Pd.overEdge w).map (ArrowsOverTriangle.ofEdge₀₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
  have heh_cart : IsCartesianEdge (ArrowsOverTriangle.toTriangle α)
      (SSet.yonedaEquiv.symm eh.edge) := by
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    change IsCartesianEdge (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm ((Pd.overEdge w).map
        (ArrowsOverTriangle.ofEdge₀₂ α)).edge ≫ ArrowsOverTriangle.toArrow α)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      ArrowsOverTriangle.ofEdge₀₂_toArrow, Pd.yonedaEquiv_symm_overEdge, Category.assoc,
      SlicePullback.overMap, pullback.lift_fst]
    exact Pd.isCartesianEdge_square w
  have hB : Function.Bijective fun χ :
      HomotopyCategory.mk v ⟶ HomotopyCategory.mk (Pd.functor.app (op ⦋0⦌) w) ↦
        homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) χ ≫ homMk eh :=
    (bijective_comp_homMk_of_isCartesianEdge_stdSimplex (ArrowsOverTriangle.toTriangle α) eh
      heh_cart (ArrowsOverTriangle.ofVertex₀_app_toTriangle α _ _)).comp
      (ArrowsOverTriangle.bijective_map_ofVertex₀ α _ _)
  have heh : ArrowsOverTriangle.map₀₂ α (homMk (Pd.overEdge w)) = homMk eh := by
    dsimp only [eh, ArrowsOverTriangle.map₀₂]; rw [homMk_ofEq_law]; rfl
  rw [heh] at heq
  exact hB.1 heq

/-- The square `Δ¹ ⊗ Δ¹ ⟶ Fun(Δ¹, X)` obtained by restricting `P.square` at `t` along an edge
`f : Edge p p'` in `Z` and permuting the arrow coordinate to the codomain. -/
private def cubeSquare {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌)
    {p p' : Z _⦋0⦌} (f : Edge p p') :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  let pre_f : (ihom Z).obj X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X
  let M : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    IntervalCorrespondence.intervalEdge t ≫ P.square ≫ (ihom (Δ[1] : SSet.{u + 1})).map pre_f
  let perm : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶
      (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) :=
    lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]) ≫ snd Δ[1] Δ[1])
      (lift (fst (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]))
        (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]) ≫ fst Δ[1] Δ[1]))
  curry (perm ≫ uncurry (uncurry M))

omit [X.Quasicategory] in
private theorem cubeSquare_c0 {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌)
    {p p' : Z _⦋0⦌} (f : Edge p p') :
    lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ cubeSquare P t f =
      SSet.yonedaEquiv.symm (evalOverEdge P p (L.map (evalAtVertex p X)) rfl t).edge ≫
        ArrowsOver.toArrow (L.map (evalAtVertex p X)) := by
  let pre_f : (ihom Z).obj X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X
  let M : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    IntervalCorrespondence.intervalEdge t ≫ P.square ≫ (ihom (Δ[1] : SSet.{u + 1})).map pre_f
  let perm : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶
      (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) :=
    lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]) ≫ snd Δ[1] Δ[1])
      (lift (fst (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]))
        (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]) ≫ fst Δ[1] Δ[1]))
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (IntervalCorrespondence.intervalEdge t ≫ evalOverMap P p (L.map (evalAtVertex p X)) rfl)) ≫ _
  rw [Equiv.symm_apply_apply, Category.assoc, evalOverMap, pullback.lift_fst]
  apply uncurry_injective
  dsimp only [cubeSquare]
  have hpre0 : pre_f ≫ arrowEndpoint X 0 = evalAtVertex p X := pre_edge_comp_arrowEndpoint f 0
  have hM_rhs : IntervalCorrespondence.intervalEdge t ≫ P.square ≫
      (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex p X) =
      M ≫ (ihom (Δ[1] : SSet.{u + 1})).map (arrowEndpoint X 0) := by
    dsimp only [M]
    rw [← hpre0, Functor.map_comp, Category.assoc, Category.assoc]
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, hM_rhs]
  change ((Δ[1] : SSet.{u + 1}) ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
      perm ≫ uncurry (uncurry M) =
    uncurry (M ≫ (ihom (Δ[1] : SSet.{u + 1})).map (arrowEndpoint X 0))
  rw [uncurry_natural_right]
  have hA0 : uncurry M ≫ arrowEndpoint X 0 =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := Δ[1] ⊗ Δ[1]) 0 ≫
        uncurry (uncurry M) := by
    rw [← curry_uncurry (uncurry M), LeanFormalizations.Quasicategories.curry_arrowEndpoint,
      uncurry_curry]
  rw [hA0, ← Category.assoc]
  exact congrArg (· ≫ uncurry (uncurry M)) (by
    apply CartesianMonoidalCategory.hom_ext
    · simp [perm, LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [perm, LeanFormalizations.Quasicategories.leftCylinderEndpoint])

omit [X.Quasicategory] in
private theorem cubeSquare_c1 {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌)
    {p p' : Z _⦋0⦌} (f : Edge p p') :
    lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ cubeSquare P t f =
      SSet.yonedaEquiv.symm (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t).edge ≫
        ArrowsOver.toArrow (L.map (evalAtVertex p' X)) := by
  let pre_f : (ihom Z).obj X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X
  let M : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    IntervalCorrespondence.intervalEdge t ≫ P.square ≫ (ihom (Δ[1] : SSet.{u + 1})).map pre_f
  let perm : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶
      (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) :=
    lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]) ≫ snd Δ[1] Δ[1])
      (lift (fst (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]))
        (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]) ≫ fst Δ[1] Δ[1]))
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (IntervalCorrespondence.intervalEdge t ≫ evalOverMap P p' (L.map (evalAtVertex p' X)) rfl)) ≫ _
  rw [Equiv.symm_apply_apply, Category.assoc, evalOverMap, pullback.lift_fst]
  apply uncurry_injective
  dsimp only [cubeSquare]
  have hpre1 : pre_f ≫ arrowEndpoint X 1 = evalAtVertex p' X := pre_edge_comp_arrowEndpoint f 1
  have hM_rhs : IntervalCorrespondence.intervalEdge t ≫ P.square ≫
      (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex p' X) =
      M ≫ (ihom (Δ[1] : SSet.{u + 1})).map (arrowEndpoint X 1) := by
    dsimp only [M]
    rw [← hpre1, Functor.map_comp, Category.assoc, Category.assoc]
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, hM_rhs]
  change ((Δ[1] : SSet.{u + 1}) ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫
      perm ≫ uncurry (uncurry M) =
    uncurry (M ≫ (ihom (Δ[1] : SSet.{u + 1})).map (arrowEndpoint X 1))
  rw [uncurry_natural_right]
  have hA1 : uncurry M ≫ arrowEndpoint X 1 =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := Δ[1] ⊗ Δ[1]) 1 ≫
        uncurry (uncurry M) := by
    rw [← curry_uncurry (uncurry M), LeanFormalizations.Quasicategories.curry_arrowEndpoint,
      uncurry_curry]
  rw [hA1, ← Category.assoc]
  exact congrArg (· ≫ uncurry (uncurry M)) (by
    apply CartesianMonoidalCategory.hom_ext
    · simp [perm, LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [perm, LeanFormalizations.Quasicategories.leftCylinderEndpoint])

set_option maxHeartbeats 400000 in
omit [X.Quasicategory] in
private theorem cubeSquare_b0 {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌)
    {p p' : Z _⦋0⦌} (f : Edge p p')
    (e_t : Edge ((evalAtVertex p X).app (op ⦋0⦌) s) ((evalAtVertex p' X).app (op ⦋0⦌) s))
    (hpre_s : ((MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X).app (op ⦋0⦌) s =
      LeanFormalizations.Quasicategories.arrowVertexOfEdge e_t) :
    let pre_f : (ihom Z).obj X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X
    let pSlice_s : simplicialOvercategory (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X) ⟶
        arrowSlice e_t :=
      pointSliceMap pre_f s ≫ (eqToIso (congrArg (fun v ↦ simplicialOvercategory
        (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)) hpre_s)).hom
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ cubeSquare P t f =
      SSet.yonedaEquiv.symm (arrowSliceEdge e_t (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))).edge ≫
        ArrowsOver.toArrow e_t := by
  intro pre_f pSlice_s
  let M : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    IntervalCorrespondence.intervalEdge t ≫ P.square ≫ (ihom (Δ[1] : SSet.{u + 1})).map pre_f
  let perm : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶
      (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) :=
    lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]) ≫ snd Δ[1] Δ[1])
      (lift (fst (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]))
        (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]) ≫ fst Δ[1] Δ[1]))
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (IntervalCorrespondence.intervalEdge (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) ≫
      arrowSliceNatural e_t)) ≫ _
  rw [Equiv.symm_apply_apply, Category.assoc, arrowSliceNatural, pullback.lift_fst]
  apply uncurry_injective
  dsimp only [cubeSquare]
  rw [uncurry_natural_left, uncurry_curry]
  conv_rhs => rw [swapArrow, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  conv_lhs => rw [← Category.assoc]
  have hCast : pSlice_s ≫ overcategoryArrow (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e_t)) =
      overcategoryArrow (SSet.const s) ≫ (ihom (Δ[1] : SSet.{u + 1})).map pre_f := by
    have key {v₁ v₂ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌} (hv : v₁ = v₂) :
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _))
          hv)).hom ≫ overcategoryArrow (SSet.const v₂) = overcategoryArrow (SSet.const v₁) := by
      subst hv; simp
    dsimp only [pSlice_s]
    rw [Category.assoc, key hpre_s, SliceClassification.pointSliceMap_overcategoryArrow]
  have hM0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ M =
      (SSet.const (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :
        (Δ[0] : SSet.{u + 1}) ⟶ arrowSlice e_t) ≫
        overcategoryArrow (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e_t)) := by
    dsimp only [M]
    rw [← stdSimplex.δ_one_eq_const, ← Category.assoc, ← Category.assoc,
      SlicePullback.δ_one_intervalEdge, Category.assoc (SSet.const t), P.square_zero,
      Category.assoc, SSet.const_comp, Category.assoc, ← hCast, ← Category.assoc,
      SSet.const_comp]
    rfl
  have h1 : uncurry (uncurry ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ M)) =
      ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]))) ≫ uncurry (uncurry M) := by
    rw [uncurry_natural_left, uncurry_natural_left]
  have h2 : uncurry (uncurry ((SSet.const (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :
        (Δ[0] : SSet.{u + 1}) ⟶ arrowSlice e_t) ≫
        overcategoryArrow (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e_t)))) =
      ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁
        (SSet.const (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :
          (Δ[0] : SSet.{u + 1}) ⟶ arrowSlice e_t))) ≫
        uncurry (uncurry (overcategoryArrow (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e_t)))) := by
    rw [uncurry_natural_left, uncurry_natural_left]
  have hEq := congrArg (fun u ↦ uncurry (uncurry u)) hM0
  rw [h1, h2] at hEq
  have hL : ((Δ[1] : SSet.{u + 1}) ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])) ≫ perm =
      lift (snd (Δ[1] : SSet.{u + 1}) Δ[1]) (lift (fst Δ[1] Δ[1]) (stdSimplex.isTerminalObj₀.from _)) ≫
        ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
          (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [perm]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [perm, SSet.comp_const]
  have hR : ((Δ[1] : SSet.{u + 1}) ◁ IntervalCorrespondence.intervalEdge
        (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))) ≫
      lift (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e_t ⊗ Δ[1]) ≫ snd (arrowSlice e_t) Δ[1])
        (lift (fst (Δ[1] : SSet.{u + 1}) (arrowSlice e_t ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e_t ⊗ Δ[1]) ≫ fst (arrowSlice e_t) Δ[1])) =
      lift (snd (Δ[1] : SSet.{u + 1}) Δ[1]) (lift (fst Δ[1] Δ[1]) (stdSimplex.isTerminalObj₀.from _)) ≫
        ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁
          (SSet.const (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :
            (Δ[0] : SSet.{u + 1}) ⟶ arrowSlice e_t))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, lift_fst,
        whiskerLeft_snd_assoc, lift_snd, whiskerLeft_fst, Category.comp_id]
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, lift_snd_assoc, lift_snd,
          lift_fst, whiskerLeft_fst, whiskerLeft_snd_assoc]
      · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, lift_snd, lift_fst,
          whiskerLeft_snd_assoc, whiskerLeft_snd, SSet.comp_const]
  rw [hL, hR, Category.assoc, Category.assoc, hEq]

set_option maxHeartbeats 400000 in
omit [X.Quasicategory] in
private theorem cubeSquare_b1 {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌)
    {p p' : Z _⦋0⦌} (f : Edge p p')
    (e_f : Edge ((evalAtVertex p X).app (op ⦋0⦌) g) ((evalAtVertex p' X).app (op ⦋0⦌) g))
    (hpre_g : ((MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X).app (op ⦋0⦌) g =
      LeanFormalizations.Quasicategories.arrowVertexOfEdge e_f) :
    let pre_f : (ihom Z).obj X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X
    let pSlice_g : simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X) ⟶
        arrowSlice e_f :=
      pointSliceMap pre_f g ≫ (eqToIso (congrArg (fun v ↦ simplicialOvercategory
        (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)) hpre_g)).hom
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ cubeSquare P t f =
      SSet.yonedaEquiv.symm (arrowSliceEdge e_f (pSlice_g.app (op ⦋0⦌) t)).edge ≫
        ArrowsOver.toArrow e_f := by
  intro pre_f pSlice_g
  let M : (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    IntervalCorrespondence.intervalEdge t ≫ P.square ≫ (ihom (Δ[1] : SSet.{u + 1})).map pre_f
  let perm : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶
      (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) :=
    lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]) ≫ snd Δ[1] Δ[1])
      (lift (fst (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]))
        (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ Δ[1]) ≫ fst Δ[1] Δ[1]))
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (IntervalCorrespondence.intervalEdge (pSlice_g.app (op ⦋0⦌) t) ≫
      arrowSliceNatural e_f)) ≫ _
  rw [Equiv.symm_apply_apply, Category.assoc, arrowSliceNatural, pullback.lift_fst]
  apply uncurry_injective
  dsimp only [cubeSquare]
  rw [uncurry_natural_left, uncurry_curry]
  conv_rhs => rw [swapArrow, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  conv_lhs => rw [← Category.assoc]
  have hCast : pSlice_g ≫ overcategoryArrow (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e_f)) =
      overcategoryArrow (SSet.const g) ≫ (ihom (Δ[1] : SSet.{u + 1})).map pre_f := by
    have key {v₁ v₂ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌} (hv : v₁ = v₂) :
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _))
          hv)).hom ≫ overcategoryArrow (SSet.const v₂) = overcategoryArrow (SSet.const v₁) := by
      subst hv; simp
    dsimp only [pSlice_g]
    rw [Category.assoc, key hpre_g, SliceClassification.pointSliceMap_overcategoryArrow]
  have hM1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ M =
      (SSet.const (pSlice_g.app (op ⦋0⦌) t) : (Δ[0] : SSet.{u + 1}) ⟶ arrowSlice e_f) ≫
        overcategoryArrow (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e_f)) := by
    dsimp only [M]
    rw [← stdSimplex.δ_zero_eq_const, ← Category.assoc, ← Category.assoc,
      SlicePullback.δ_zero_intervalEdge, Category.assoc (SSet.const t), P.square_one,
      Category.assoc, ← hCast, ← Category.assoc, SSet.const_comp]
  have h1 : uncurry (uncurry ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ M)) =
      ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 1) :
        (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]))) ≫ uncurry (uncurry M) := by
    rw [uncurry_natural_left, uncurry_natural_left]
  have h2 : uncurry (uncurry ((SSet.const (pSlice_g.app (op ⦋0⦌) t) :
        (Δ[0] : SSet.{u + 1}) ⟶ arrowSlice e_f) ≫
        overcategoryArrow (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e_f)))) =
      ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁
        (SSet.const (pSlice_g.app (op ⦋0⦌) t) : (Δ[0] : SSet.{u + 1}) ⟶ arrowSlice e_f))) ≫
        uncurry (uncurry (overcategoryArrow (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e_f)))) := by
    rw [uncurry_natural_left, uncurry_natural_left]
  have hEq := congrArg (fun u ↦ uncurry (uncurry u)) hM1
  rw [h1, h2] at hEq
  have hL : ((Δ[1] : SSet.{u + 1}) ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1])) ≫ perm =
      lift (snd (Δ[1] : SSet.{u + 1}) Δ[1]) (lift (fst Δ[1] Δ[1]) (stdSimplex.isTerminalObj₀.from _)) ≫
        ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 1) :
          (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [perm]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [perm, SSet.comp_const]
  have hR : ((Δ[1] : SSet.{u + 1}) ◁ IntervalCorrespondence.intervalEdge (pSlice_g.app (op ⦋0⦌) t)) ≫
      lift (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e_f ⊗ Δ[1]) ≫ snd (arrowSlice e_f) Δ[1])
        (lift (fst (Δ[1] : SSet.{u + 1}) (arrowSlice e_f ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e_f ⊗ Δ[1]) ≫ fst (arrowSlice e_f) Δ[1])) =
      lift (snd (Δ[1] : SSet.{u + 1}) Δ[1]) (lift (fst Δ[1] Δ[1]) (stdSimplex.isTerminalObj₀.from _)) ≫
        ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁
          (SSet.const (pSlice_g.app (op ⦋0⦌) t) : (Δ[0] : SSet.{u + 1}) ⟶ arrowSlice e_f))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, lift_fst,
        whiskerLeft_snd_assoc, lift_snd, whiskerLeft_fst, Category.comp_id]
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, lift_snd_assoc, lift_snd,
          lift_fst, whiskerLeft_fst, whiskerLeft_snd_assoc]
      · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, lift_snd, lift_fst,
          whiskerLeft_snd_assoc, whiskerLeft_snd, SSet.comp_const]
  rw [hL, hR, Category.assoc, Category.assoc, hEq]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Generic triangle factorization identity in `ArrowsOverTriangle α`: a 2-simplex `s : Δ² ⟶ Fun(Δ¹, X)`
covering `α` whose three faces match `e₀₁`, `e₁₂`, `e₀₂` witnesses the composition of
`factorOverEdge` with `SlicePullback.compIso`. -/
private theorem cube_triangle_eq
    {x₀ x₁ x₂ : X _⦋0⦌}
    {f₀₁ : Edge x₀ x₁} {f₁₂ : Edge x₁ x₂} {f₀₂ : Edge x₀ x₂}
    (α : Edge.CompStruct f₀₁ f₁₂ f₀₂)
    (P₀₁ : SlicePullback (SSet.const x₀) (SSet.const x₁) (SSet.yonedaEquiv.symm f₀₁.edge))
    (P₁₂ : SlicePullback (SSet.const x₁) (SSet.const x₂) (SSet.yonedaEquiv.symm f₁₂.edge))
    (P₀₂ : SlicePullback (SSet.const x₀) (SSet.const x₂) (SSet.yonedaEquiv.symm f₀₂.edge))
    {v₀ : (simplicialOvercategory (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {v₁ : (simplicialOvercategory (SSet.const x₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {v₂ : (simplicialOvercategory (SSet.const x₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (e₀₁ : Edge ((ArrowsOver.ofSource f₀₁).app (op ⦋0⦌) v₀) ((ArrowsOver.ofTarget f₀₁).app (op ⦋0⦌) v₁))
    (e₁₂ : Edge ((ArrowsOver.ofSource f₁₂).app (op ⦋0⦌) v₁) ((ArrowsOver.ofTarget f₁₂).app (op ⦋0⦌) v₂))
    (e₀₂ : Edge ((ArrowsOver.ofSource f₀₂).app (op ⦋0⦌) v₀) ((ArrowsOver.ofTarget f₀₂).app (op ⦋0⦌) v₂))
    (he₀₁_int : SSet.yonedaEquiv.symm e₀₁.edge ≫ ArrowsOver.toInterval f₀₁ = 𝟙 Δ[1])
    (he₁₂_int : SSet.yonedaEquiv.symm e₁₂.edge ≫ ArrowsOver.toInterval f₁₂ = 𝟙 Δ[1])
    (he₀₂_int : SSet.yonedaEquiv.symm e₀₂.edge ≫ ArrowsOver.toInterval f₀₂ = 𝟙 Δ[1])
    (s : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hs_base : s ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm α.simplex)
    (hs₂ : stdSimplex.δ (2 : Fin 3) ≫ s = SSet.yonedaEquiv.symm e₀₁.edge ≫ ArrowsOver.toArrow f₀₁)
    (hs₀ : stdSimplex.δ (0 : Fin 3) ≫ s = SSet.yonedaEquiv.symm e₁₂.edge ≫ ArrowsOver.toArrow f₁₂)
    (hs₁ : stdSimplex.δ (1 : Fin 3) ≫ s = SSet.yonedaEquiv.symm e₀₂.edge ≫ ArrowsOver.toArrow f₀₂) :
    letI : (simplicialOvercategory (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    P₀₁.factorOverEdge (homMk e₀₁) ≫
      (SSet.mapHomotopyCategory P₀₁.functor).map (P₁₂.factorOverEdge (homMk e₁₂)) ≫
      (SlicePullback.compIso α P₀₁ P₁₂ P₀₂ v₂).hom =
    P₀₂.factorOverEdge (homMk e₀₂) := by
  let : (simplicialOvercategory (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x₂ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine arrowsOverTriangle_cancel_overEdge α P₀₂ ?_
  have hNat : homotopyCategoryMap (ArrowsOver.ofSource f₀₁)
        ((SSet.mapHomotopyCategory P₀₁.functor).map (P₁₂.factorOverEdge (homMk e₁₂))) ≫
      homMk (P₀₁.overEdge (P₁₂.functor.app (op ⦋0⦌) v₂)) =
      homMk (P₀₁.overEdge v₁) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget f₀₁) (P₁₂.factorOverEdge (homMk e₁₂)) := by
    obtain ⟨eχ, heχ⟩ := exists_edge_of_homotopyCategory_hom (P₁₂.factorOverEdge (homMk e₁₂))
    rw [← heχ]
    change homotopyCategoryMap _ (homMk (eχ.map P₀₁.functor)) ≫ _ = _
    rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
    exact (P₀₁.homMk_overEdge_naturality eχ).symm
  have hRHS : homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) (P₀₂.factorOverEdge (homMk e₀₂)) ≫
      ArrowsOverTriangle.map₀₂ α (homMk (P₀₂.overEdge v₂)) =
      ArrowsOverTriangle.map₀₂ α (homMk e₀₂) := by
    rw [← ArrowsOverTriangle.map₀₂_comp_ofSource, P₀₂.factorOverEdge_spec]
  rw [hRHS, homotopyCategoryMap_comp, homotopyCategoryMap_comp, Category.assoc, Category.assoc,
    SlicePullback.compIso_hom_spec α P₀₁ P₁₂ P₀₂ v₂,
    ← Category.assoc (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α)
      ((SSet.mapHomotopyCategory P₀₁.functor).map (P₁₂.factorOverEdge (homMk e₁₂)))),
    ← ArrowsOverTriangle.map₀₁_comp_ofSource, hNat, ArrowsOverTriangle.map₀₁_comp_ofTarget]
  have hFactor :
      homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) (P₀₁.factorOverEdge (homMk e₀₁)) ≫
        (ArrowsOverTriangle.map₀₁ α (homMk (P₀₁.overEdge v₁)) ≫
          homotopyCategoryMap (ArrowsOverTriangle.ofVertex₁ α) (P₁₂.factorOverEdge (homMk e₁₂))) ≫
        ArrowsOverTriangle.map₁₂ α (homMk (P₁₂.overEdge v₂)) =
      ArrowsOverTriangle.map₀₁ α (homMk e₀₁) ≫ ArrowsOverTriangle.map₁₂ α (homMk e₁₂) := by
    calc _ = (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₀ α) (P₀₁.factorOverEdge (homMk e₀₁)) ≫
                ArrowsOverTriangle.map₀₁ α (homMk (P₀₁.overEdge v₁))) ≫
              (homotopyCategoryMap (ArrowsOverTriangle.ofVertex₁ α) (P₁₂.factorOverEdge (homMk e₁₂)) ≫
                ArrowsOverTriangle.map₁₂ α (homMk (P₁₂.overEdge v₂))) := by
              simp only [Category.assoc]
      _ = ArrowsOverTriangle.map₀₁ α (homMk e₀₁) ≫ ArrowsOverTriangle.map₁₂ α (homMk e₁₂) := by
            rw [← ArrowsOverTriangle.map₀₁_comp_ofSource, P₀₁.factorOverEdge_spec,
                ← ArrowsOverTriangle.map₁₂_comp_ofSource, P₁₂.factorOverEdge_spec]
  rw [hFactor]
  let sTri : (Δ[2] : SSet.{u + 1}) ⟶ ArrowsOverTriangle α :=
    pullback.lift s (𝟙 Δ[2]) (by rw [Category.id_comp]; exact hs_base)
  let t01 : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) v₀)
      ((ArrowsOverTriangle.ofVertex₁ α).app (op ⦋0⦌) v₁) :=
    (e₀₁.map (ArrowsOverTriangle.ofEdge₀₁ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ α) (op ⦋0⦌)) _)
  let t12 : Edge ((ArrowsOverTriangle.ofVertex₁ α).app (op ⦋0⦌) v₁)
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) v₂) :=
    (e₁₂.map (ArrowsOverTriangle.ofEdge₁₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₁₂ α) (op ⦋0⦌)) _)
  let t02 : Edge ((ArrowsOverTriangle.ofVertex₀ α).app (op ⦋0⦌) v₀)
      ((ArrowsOverTriangle.ofVertex₂ α).app (op ⦋0⦌) v₂) :=
    (e₀₂.map (ArrowsOverTriangle.ofEdge₀₂ α)).ofEq
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofSource_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₂ α) (op ⦋0⦌)) _)
  have h01 : ArrowsOverTriangle.map₀₁ α (homMk e₀₁) = homMk t01 := by
    dsimp only [t01, ArrowsOverTriangle.map₀₁]; rw [homMk_ofEq_law]; rfl
  have h12 : ArrowsOverTriangle.map₁₂ α (homMk e₁₂) = homMk t12 := by
    dsimp only [t12, ArrowsOverTriangle.map₁₂]; rw [homMk_ofEq_law]; rfl
  have h02 : ArrowsOverTriangle.map₀₂ α (homMk e₀₂) = homMk t02 := by
    dsimp only [t02, ArrowsOverTriangle.map₀₂]; rw [homMk_ofEq_law]; rfl
  rw [h01, h12, h02]
  refine HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (SSet.yonedaEquiv sTri) ?_ ?_ ?_)
  · apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hs₂]
      change _ = SSet.yonedaEquiv.symm (e₀₁.map (ArrowsOverTriangle.ofEdge₀₁ α)).edge ≫
        ArrowsOverTriangle.toArrow α
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₁_toArrow]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
      change stdSimplex.δ (2 : Fin 3) =
        SSet.yonedaEquiv.symm (e₀₁.map (ArrowsOverTriangle.ofEdge₀₁ α)).edge ≫
          ArrowsOverTriangle.toTriangle α
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₁_toTriangle, ← Category.assoc, he₀₁_int, Category.id_comp]
  · apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hs₀]
      change _ = SSet.yonedaEquiv.symm (e₁₂.map (ArrowsOverTriangle.ofEdge₁₂ α)).edge ≫
        ArrowsOverTriangle.toArrow α
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        ArrowsOverTriangle.ofEdge₁₂_toArrow]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
      change stdSimplex.δ (0 : Fin 3) =
        SSet.yonedaEquiv.symm (e₁₂.map (ArrowsOverTriangle.ofEdge₁₂ α)).edge ≫
          ArrowsOverTriangle.toTriangle α
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        ArrowsOverTriangle.ofEdge₁₂_toTriangle, ← Category.assoc, he₁₂_int, Category.id_comp]
  · apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hs₁]
      change _ = SSet.yonedaEquiv.symm (e₀₂.map (ArrowsOverTriangle.ofEdge₀₂ α)).edge ≫
        ArrowsOverTriangle.toArrow α
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₂_toArrow]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
      change stdSimplex.δ (1 : Fin 3) =
        SSet.yonedaEquiv.symm (e₀₂.map (ArrowsOverTriangle.ofEdge₀₂ α)).edge ≫
          ArrowsOverTriangle.toTriangle α
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        ArrowsOverTriangle.ofEdge₀₂_toTriangle, ← Category.assoc, he₀₂_int, Category.id_comp]

set_option maxHeartbeats 800000 in
/-- Pure simplicial square-triangulation helper: given a square `sq : Δ¹ ⊗ Δ¹ ⟶ Fun(Δ¹, X)`
whose four boundary edges match `c0, c1, b0, b1` over base edges `f_c0, f_c1, f_b0, f_b1`,
extract the diagonal edge `d` and two triangles `α₁, α₂` together with the slice-comparison
equality. -/
private theorem square_slice_comparison
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x₀₀ x₁₀ x₀₁ x₁₁ : X _⦋0⦌}
    {f_c0 : Edge x₀₀ x₁₀} {f_c1 : Edge x₀₁ x₁₁}
    {f_b0 : Edge x₀₀ x₀₁} {f_b1 : Edge x₁₀ x₁₁}
    (P_c0 : SlicePullback (SSet.const x₀₀) (SSet.const x₁₀) (SSet.yonedaEquiv.symm f_c0.edge))
    (P_c1 : SlicePullback (SSet.const x₀₁) (SSet.const x₁₁) (SSet.yonedaEquiv.symm f_c1.edge))
    (P_b0 : SlicePullback (SSet.const x₀₀) (SSet.const x₀₁) (SSet.yonedaEquiv.symm f_b0.edge))
    (P_b1 : SlicePullback (SSet.const x₁₀) (SSet.const x₁₁) (SSet.yonedaEquiv.symm f_b1.edge))
    {v₀₀ : (simplicialOvercategory (SSet.const x₀₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {v₁₀ : (simplicialOvercategory (SSet.const x₁₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {v₀₁ : (simplicialOvercategory (SSet.const x₀₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {v₁₁ : (simplicialOvercategory (SSet.const x₁₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (e_c0 : Edge ((ArrowsOver.ofSource f_c0).app (op ⦋0⦌) v₀₀) ((ArrowsOver.ofTarget f_c0).app (op ⦋0⦌) v₁₀))
    (e_c1 : Edge ((ArrowsOver.ofSource f_c1).app (op ⦋0⦌) v₀₁) ((ArrowsOver.ofTarget f_c1).app (op ⦋0⦌) v₁₁))
    (e_b0 : Edge ((ArrowsOver.ofSource f_b0).app (op ⦋0⦌) v₀₀) ((ArrowsOver.ofTarget f_b0).app (op ⦋0⦌) v₀₁))
    (e_b1 : Edge ((ArrowsOver.ofSource f_b1).app (op ⦋0⦌) v₁₀) ((ArrowsOver.ofTarget f_b1).app (op ⦋0⦌) v₁₁))
    (he_c0_int : SSet.yonedaEquiv.symm e_c0.edge ≫ ArrowsOver.toInterval f_c0 = 𝟙 Δ[1])
    (he_c1_int : SSet.yonedaEquiv.symm e_c1.edge ≫ ArrowsOver.toInterval f_c1 = 𝟙 Δ[1])
    (he_b0_int : SSet.yonedaEquiv.symm e_b0.edge ≫ ArrowsOver.toInterval f_b0 = 𝟙 Δ[1])
    (he_b1_int : SSet.yonedaEquiv.symm e_b1.edge ≫ ArrowsOver.toInterval f_b1 = 𝟙 Δ[1])
    (sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hsq_c0 : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq =
      SSet.yonedaEquiv.symm e_c0.edge ≫ ArrowsOver.toArrow f_c0)
    (hsq_c1 : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq =
      SSet.yonedaEquiv.symm e_c1.edge ≫ ArrowsOver.toArrow f_c1)
    (hsq_b0 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq =
      SSet.yonedaEquiv.symm e_b0.edge ≫ ArrowsOver.toArrow f_b0)
    (hsq_b1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq =
      SSet.yonedaEquiv.symm e_b1.edge ≫ ArrowsOver.toArrow f_b1) :
    letI : (simplicialOvercategory (SSet.const x₀₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ (d : Edge x₀₀ x₁₁) (α₁ : Edge.CompStruct f_c0 f_b1 d) (α₂ : Edge.CompStruct f_b0 f_c1 d)
      (Pd : SlicePullback (SSet.const x₀₀) (SSet.const x₁₁) (SSet.yonedaEquiv.symm d.edge)),
      P_c0.factorOverEdge (homMk e_c0) ≫
        (SSet.mapHomotopyCategory P_c0.functor).map (P_b1.factorOverEdge (homMk e_b1)) ≫
        (SlicePullback.compIso α₁ P_c0 P_b1 Pd v₁₁).hom =
      P_b0.factorOverEdge (homMk e_b0) ≫
        (SSet.mapHomotopyCategory P_b0.functor).map (P_c1.factorOverEdge (homMk e_c1)) ≫
        (SlicePullback.compIso α₂ P_b0 P_c1 Pd v₁₁).hom := by
  let : (simplicialOvercategory (SSet.const x₀₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x₁₀ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x₀₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x₁₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let sq_base : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X := sq ≫ arrowEndpoint X 1
  have hbase_c0 : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sq_base =
      SSet.yonedaEquiv.symm f_c0.edge := by
    dsimp only [sq_base]
    rw [← Category.assoc, hsq_c0, Category.assoc, pullback.condition, ← Category.assoc,
      he_c0_int, Category.id_comp]
  have hbase_c1 : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ sq_base =
      SSet.yonedaEquiv.symm f_c1.edge := by
    dsimp only [sq_base]
    rw [← Category.assoc, hsq_c1, Category.assoc, pullback.condition, ← Category.assoc,
      he_c1_int, Category.id_comp]
  have hbase_b0 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq_base =
      SSet.yonedaEquiv.symm f_b0.edge := by
    dsimp only [sq_base]
    rw [← Category.assoc, hsq_b0, Category.assoc, pullback.condition, ← Category.assoc,
      he_b0_int, Category.id_comp]
  have hbase_b1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sq_base =
      SSet.yonedaEquiv.symm f_b1.edge := by
    dsimp only [sq_base]
    rw [← Category.assoc, hsq_b1, Category.assoc, pullback.condition, ← Category.assoc,
      he_b1_int, Category.id_comp]
  let diagMap : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] := lift (𝟙 Δ[1]) (𝟙 Δ[1])
  let tri₁ : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let tri₂ : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  have htri₁_2 : stdSimplex.δ (2 : Fin 3) ≫ tri₁ =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      exact CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      have h1 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
        CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide)
      rw [h1, stdSimplex.δ_one_eq_const, SSet.comp_const]
  have htri₁_0 : stdSimplex.δ (0 : Fin 3) ≫ tri₁ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      have h1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
        CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) (by decide)
      rw [h1, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · rw [Category.assoc, lift_snd, lift_snd]
      exact CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
  have htri₁_1 : stdSimplex.δ (1 : Fin 3) ≫ tri₁ = diagMap := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      exact CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      exact CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
  have htri₂_2 : stdSimplex.δ (2 : Fin 3) ≫ tri₂ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      have h1 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
        CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide)
      rw [h1, stdSimplex.δ_one_eq_const, SSet.comp_const]
    · rw [Category.assoc, lift_snd, lift_snd]
      exact CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
  have htri₂_0 : stdSimplex.δ (0 : Fin 3) ≫ tri₂ =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      exact CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      have h1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
        CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) (by decide)
      rw [h1, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have htri₂_1 : stdSimplex.δ (1 : Fin 3) ≫ tri₂ = diagMap := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      exact CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      exact CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
  let d : Edge x₀₀ x₁₁ :=
    Edge.mk (SSet.yonedaEquiv (diagMap ≫ sq_base))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h1 : stdSimplex.δ (1 : Fin 2) ≫ diagMap =
            stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [diagMap]
          · simp [diagMap, stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [h1, Category.assoc, hbase_c0, f_c0.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h1 : stdSimplex.δ (0 : Fin 2) ≫ diagMap =
            stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [diagMap]
          · simp [diagMap, stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [h1, Category.assoc, hbase_c1, f_c1.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  let α₁ : Edge.CompStruct f_c0 f_b1 d :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (tri₁ ≫ sq_base))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, htri₁_2, hbase_c0,
        Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, htri₁_0, hbase_b1,
        Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, htri₁_1]; rfl)
  let α₂ : Edge.CompStruct f_b0 f_c1 d :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (tri₂ ≫ sq_base))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, htri₂_2, hbase_b0,
        Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, htri₂_0, hbase_c1,
        Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, htri₂_1]; rfl)
  obtain ⟨Pd⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration d
  refine ⟨d, α₁, α₂, Pd, ?_⟩
  let diagOver : (Δ[1] : SSet.{u + 1}) ⟶ ArrowsOver d :=
    pullback.lift (diagMap ≫ sq) (𝟙 Δ[1]) (by
      rw [Category.id_comp, Category.assoc]
      exact (Equiv.symm_apply_apply _ _).symm)
  have hdiag_src : stdSimplex.δ (1 : Fin 2) ≫ diagOver =
      (SSet.const v₀₀ : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ ArrowsOver.ofSource d := by
    apply pullback.hom_ext
    · dsimp only [diagOver]
      rw [Category.assoc, pullback.lift_fst, Category.assoc, ArrowsOver.ofSource_toArrow]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ diagMap =
          stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [diagMap]
        · simp [diagMap, stdSimplex.δ_one_eq_const, SSet.comp_const]
      rw [← Category.assoc, h1, Category.assoc, hsq_c0, ← Category.assoc,
        e_c0.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp,
        ← ArrowsOver.ofSource_toArrow f_c0, ← Category.assoc, SSet.const_comp]
      exact (SSet.const_comp _ _).symm
    · dsimp only [diagOver]
      rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOver.ofSource_toInterval, SSet.comp_const, stdSimplex.δ_one_eq_const]
  have hdiag_tgt : stdSimplex.δ (0 : Fin 2) ≫ diagOver =
      (SSet.const v₁₁ : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ ArrowsOver.ofTarget d := by
    apply pullback.hom_ext
    · dsimp only [diagOver]
      rw [Category.assoc, pullback.lift_fst, Category.assoc, ArrowsOver.ofTarget_toArrow]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ diagMap =
          stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [diagMap]
        · simp [diagMap, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [← Category.assoc, h1, Category.assoc, hsq_c1, ← Category.assoc,
        e_c1.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp,
        ← ArrowsOver.ofTarget_toArrow f_c1, ← Category.assoc, SSet.const_comp]
      exact (SSet.const_comp _ _).symm
    · dsimp only [diagOver]
      rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc,
        ArrowsOver.ofTarget_toInterval, SSet.comp_const, stdSimplex.δ_zero_eq_const]
  let diag : Edge ((ArrowsOver.ofSource d).app (op ⦋0⦌) v₀₀)
      ((ArrowsOver.ofTarget d).app (op ⦋0⦌) v₁₁) :=
    Edge.mk (SSet.yonedaEquiv diagOver)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hdiag_src, SSet.const_comp, SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hdiag_tgt, SSet.const_comp, SSet.yonedaEquiv_const])
  have hInt_diag : SSet.yonedaEquiv.symm diag.edge ≫ ArrowsOver.toInterval d = 𝟙 Δ[1] := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv diagOver) ≫ _ = _
    rw [Equiv.symm_apply_apply, pullback.lift_snd]
  have hdiag_arr : SSet.yonedaEquiv.symm diag.edge ≫ ArrowsOver.toArrow d = diagMap ≫ sq := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv diagOver) ≫ _ = _
    rw [Equiv.symm_apply_apply, pullback.lift_fst]
  have hLHS := cube_triangle_eq α₁ P_c0 P_b1 Pd e_c0 e_b1 diag
    he_c0_int he_b1_int hInt_diag (tri₁ ≫ sq)
    (by rw [Category.assoc]; exact (Equiv.symm_apply_apply _ _).symm)
    (by rw [← Category.assoc, htri₁_2, hsq_c0])
    (by rw [← Category.assoc, htri₁_0, hsq_b1])
    (by rw [← Category.assoc, htri₁_1, hdiag_arr])
  have hRHS := cube_triangle_eq α₂ P_b0 P_c1 Pd e_b0 e_c1 diag
    he_b0_int he_c1_int hInt_diag (tri₂ ≫ sq)
    (by rw [Category.assoc]; exact (Equiv.symm_apply_apply _ _).symm)
    (by rw [← Category.assoc, htri₂_2, hsq_b0])
    (by rw [← Category.assoc, htri₂_0, hsq_c1])
    (by rw [← Category.assoc, htri₂_1, hdiag_arr])
  exact hLHS.trans hRHS.symm

set_option maxHeartbeats 800000 in
/-- **Cube slice-comparison lemma:** restricting `P.square` at `t` along an edge `f : Edge p p'` in
`Z` yields a square `Δ¹ ⊗ Δ¹ ⟶ Fun(Δ¹, X)` whose two 2-simplices witness the slice-level
commutativity of `slicePullbackEvalIso` with `arrowSliceEdge` and `SlicePullback.compIso`. -/
private theorem cube_slice_comparison {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌)
    {p p' : Z _⦋0⦌} (f : Edge p p')
    (Pp : SlicePullback (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) s))
      (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (L.map (evalAtVertex p X)).edge))
    (Pq : SlicePullback (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) s))
      (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm (L.map (evalAtVertex p' X)).edge))
    (e_t : Edge ((evalAtVertex p X).app (op ⦋0⦌) s) ((evalAtVertex p' X).app (op ⦋0⦌) s))
    (he_t : e_t.edge = (f.map ((functionSpaceVertexEquiv Z X).symm s)).edge)
    (e_f : Edge ((evalAtVertex p X).app (op ⦋0⦌) g) ((evalAtVertex p' X).app (op ⦋0⦌) g))
    (he_f : e_f.edge = (f.map ((functionSpaceVertexEquiv Z X).symm g)).edge)
    (Pe : SlicePullback (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g))
      (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g))
      (SSet.yonedaEquiv.symm e_f.edge))
    (Pe_t : SlicePullback (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) s))
      (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) s))
      (SSet.yonedaEquiv.symm e_t.edge)) :
    letI : (simplicialOvercategory (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) s) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ (d : Edge ((evalAtVertex p X).app (op ⦋0⦌) s) ((evalAtVertex p' X).app (op ⦋0⦌) g))
      (α₁ : Edge.CompStruct (L.map (evalAtVertex p X)) e_f d)
      (α₂ : Edge.CompStruct e_t (L.map (evalAtVertex p' X)) d)
      (Pd : SlicePullback (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) s))
        (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g))
        (SSet.yonedaEquiv.symm d.edge))
      (e_D_slice : Edge
        ((ArrowsOver.ofSource e_t).app (op ⦋0⦌)
          ((pointSliceMap (evalAtVertex p X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)))
        ((ArrowsOver.ofTarget e_t).app (op ⦋0⦌)
          ((pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))))
      (e_t_slice : Edge
        ((ArrowsOver.ofSource e_f).app (op ⦋0⦌) (sliceValueAt p t))
        ((ArrowsOver.ofTarget e_f).app (op ⦋0⦌) (sliceValueAt p' t))),
      (e_D_slice.map (ArrowsOver.source e_t)).edge =
        (f.map ((functionSpaceVertexEquiv Z X).symm
          ((simplicialOvercategoryProjection (SSet.const s)).app (op ⦋0⦌)
            (P.functor.app (op ⦋0⦌) t)))).edge ∧
      Pp.factorOverEdge (homMk (evalOverEdge P p (L.map (evalAtVertex p X)) rfl t)) ≫
        (SSet.mapHomotopyCategory Pp.functor).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
        (SlicePullback.compIso α₁ Pp Pe Pd (sliceValueAt p' t)).hom =
      Pe_t.factorOverEdge (homMk e_D_slice) ≫
        (SSet.mapHomotopyCategory Pe_t.functor).map
          (Pq.factorOverEdge (homMk (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t))) ≫
        (SlicePullback.compIso α₂ Pe_t Pq Pd (sliceValueAt p' t)).hom := by
  let pre_f : (ihom Z).obj X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X
  have hpre_s : pre_f.app (op ⦋0⦌) s = LeanFormalizations.Quasicategories.arrowVertexOfEdge e_t := by
    rw [pre_edge_app_eq_arrowVertexOfEdge, arrowVertexOfEdge_eq, arrowVertexOfEdge_eq, he_t]
  have hpre_g : pre_f.app (op ⦋0⦌) g = LeanFormalizations.Quasicategories.arrowVertexOfEdge e_f := by
    rw [pre_edge_app_eq_arrowVertexOfEdge, arrowVertexOfEdge_eq, arrowVertexOfEdge_eq, he_f]
  let pSlice_s : simplicialOvercategory (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X) ⟶
      arrowSlice e_t :=
    pointSliceMap pre_f s ≫ (eqToIso (congrArg (fun v ↦ simplicialOvercategory
      (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)) hpre_s)).hom
  let pSlice_g : simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X) ⟶
      arrowSlice e_f :=
    pointSliceMap pre_f g ≫ (eqToIso (congrArg (fun v ↦ simplicialOvercategory
      (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)) hpre_g)).hom
  have h0_s : (arrowSliceZero e_t).app (op ⦋0⦌) (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) =
      (pointSliceMap (evalAtVertex p X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t) := by
    have h : pSlice_s ≫ arrowSliceZero e_t = pointSliceMap (evalAtVertex p X) s :=
      (pointSliceMap_comp_eqToIso_comp pre_f (arrowEndpoint X 0) s hpre_s
        (arrowVertexOfEdge_endpoint_zero e_t) (evalAtVertex p X)
        (pre_edge_comp_arrowEndpoint f 0) rfl).trans
        (by simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id])
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _
  have h1_s : (arrowSliceOne e_t).app (op ⦋0⦌) (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) =
      (pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t) := by
    have h : pSlice_s ≫ arrowSliceOne e_t = pointSliceMap (evalAtVertex p' X) s :=
      (pointSliceMap_comp_eqToIso_comp pre_f (arrowEndpoint X 1) s hpre_s
        (arrowVertexOfEdge_endpoint_one e_t) (evalAtVertex p' X)
        (pre_edge_comp_arrowEndpoint f 1) rfl).trans
        (by simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id])
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _
  have h0_g : (arrowSliceZero e_f).app (op ⦋0⦌) (pSlice_g.app (op ⦋0⦌) t) = sliceValueAt p t := by
    have h : pSlice_g ≫ arrowSliceZero e_f = pointSliceMap (evalAtVertex p X) g :=
      (pointSliceMap_comp_eqToIso_comp pre_f (arrowEndpoint X 0) g hpre_g
        (arrowVertexOfEdge_endpoint_zero e_f) (evalAtVertex p X)
        (pre_edge_comp_arrowEndpoint f 0) rfl).trans
        (by simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id])
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _
  have h1_g : (arrowSliceOne e_f).app (op ⦋0⦌) (pSlice_g.app (op ⦋0⦌) t) = sliceValueAt p' t := by
    have h : pSlice_g ≫ arrowSliceOne e_f = pointSliceMap (evalAtVertex p' X) g :=
      (pointSliceMap_comp_eqToIso_comp pre_f (arrowEndpoint X 1) g hpre_g
        (arrowVertexOfEdge_endpoint_one e_f) (evalAtVertex p' X)
        (pre_edge_comp_arrowEndpoint f 1) rfl).trans
        (by simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id])
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _
  let e_D_slice : Edge
      ((ArrowsOver.ofSource e_t).app (op ⦋0⦌)
        ((pointSliceMap (evalAtVertex p X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)))
      ((ArrowsOver.ofTarget e_t).app (op ⦋0⦌)
        ((pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))) :=
    (arrowSliceEdge e_t (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))).ofEq
      (congrArg ((ArrowsOver.ofSource e_t).app (op ⦋0⦌)) h0_s)
      (congrArg ((ArrowsOver.ofTarget e_t).app (op ⦋0⦌)) h1_s)
  let e_t_slice : Edge
      ((ArrowsOver.ofSource e_f).app (op ⦋0⦌) (sliceValueAt p t))
      ((ArrowsOver.ofTarget e_f).app (op ⦋0⦌) (sliceValueAt p' t)) :=
    (arrowSliceEdge e_f (pSlice_g.app (op ⦋0⦌) t)).ofEq
      (congrArg ((ArrowsOver.ofSource e_f).app (op ⦋0⦌)) h0_g)
      (congrArg ((ArrowsOver.ofTarget e_f).app (op ⦋0⦌)) h1_g)
  have he_D_src : (e_D_slice.map (ArrowsOver.source e_t)).edge =
      (f.map ((functionSpaceVertexEquiv Z X).symm
        ((simplicialOvercategoryProjection (SSet.const s)).app (op ⦋0⦌)
          (P.functor.app (op ⦋0⦌) t)))).edge := by
    have hpSlice_proj :
        (simplicialOvercategoryProjection (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e_t))).app (op ⦋0⦌)
          (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) =
        pre_f.app (op ⦋0⦌) ((simplicialOvercategoryProjection (SSet.const s)).app (op ⦋0⦌)
          (P.functor.app (op ⦋0⦌) t)) := by
      have key {v₁ v₂ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌} (hv : v₁ = v₂)
          (w : (simplicialOvercategory (SSet.const v₁ : (Δ[0] : SSet.{u + 1}) ⟶ _)) _⦋0⦌) :
          (simplicialOvercategoryProjection (SSet.const v₂)).app (op ⦋0⦌)
            ((eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _))
              hv)).hom.app (op ⦋0⦌) w) =
          (simplicialOvercategoryProjection (SSet.const v₁)).app (op ⦋0⦌) w := by
        subst hv; rfl
      dsimp only [pSlice_s]
      change (simplicialOvercategoryProjection _).app (op ⦋0⦌)
        ((eqToIso (congrArg (fun v ↦ simplicialOvercategory
          (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)) hpre_s)).hom.app
          (op ⦋0⦌) ((pointSliceMap pre_f s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))) = _
      rw [key hpre_s]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (pointSliceMap_projection pre_f s) (op ⦋0⦌)) _
    have h1 := arrowSliceEdge_map_source e_t (pSlice_s.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))
    rw [hpSlice_proj, pre_edge_app_eq_arrowVertexOfEdge] at h1
    refine h1.trans ?_
    rw [arrowVertexEdge_edge_eq, arrowVertexOfEdge_eq]
    have h2 : arrowVertexEquiv X
        (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 1})).obj X)
          (curry' (SSet.yonedaEquiv.symm (f.map ((functionSpaceVertexEquiv Z X).symm
            ((simplicialOvercategoryProjection (SSet.const s)).app (op ⦋0⦌)
              (P.functor.app (op ⦋0⦌) t)))).edge))) =
        SSet.yonedaEquiv.symm (f.map ((functionSpaceVertexEquiv Z X).symm
          ((simplicialOvercategoryProjection (SSet.const s)).app (op ⦋0⦌)
            (P.functor.app (op ⦋0⦌) t)))).edge := by
      dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
      rw [Equiv.symm_apply_apply]
      exact uncurry'_curry' _
    rw [h2, Equiv.apply_symm_apply]
  have hInt_c0 : SSet.yonedaEquiv.symm (evalOverEdge P p (L.map (evalAtVertex p X)) rfl t).edge ≫
      ArrowsOver.toInterval (L.map (evalAtVertex p X)) = 𝟙 Δ[1] := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
      (IntervalCorrespondence.intervalEdge t ≫ evalOverMap P p (L.map (evalAtVertex p X)) rfl)) ≫ _ = _
    rw [Equiv.symm_apply_apply, Category.assoc, evalOverMap, pullback.lift_snd,
      IntervalCorrespondence.intervalEdge, lift_snd]
  have hInt_c1 : SSet.yonedaEquiv.symm (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t).edge ≫
      ArrowsOver.toInterval (L.map (evalAtVertex p' X)) = 𝟙 Δ[1] := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
      (IntervalCorrespondence.intervalEdge t ≫ evalOverMap P p' (L.map (evalAtVertex p' X)) rfl)) ≫ _ = _
    rw [Equiv.symm_apply_apply, Category.assoc, evalOverMap, pullback.lift_snd,
      IntervalCorrespondence.intervalEdge, lift_snd]
  have hInt_b0 : SSet.yonedaEquiv.symm e_D_slice.edge ≫ ArrowsOver.toInterval e_t = 𝟙 Δ[1] := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
      (IntervalCorrespondence.intervalEdge _ ≫ arrowSliceNatural e_t)) ≫ _ = _
    rw [Equiv.symm_apply_apply, Category.assoc, arrowSliceNatural, pullback.lift_snd,
      IntervalCorrespondence.intervalEdge, lift_snd]
  have hInt_b1 : SSet.yonedaEquiv.symm e_t_slice.edge ≫ ArrowsOver.toInterval e_f = 𝟙 Δ[1] := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
      (IntervalCorrespondence.intervalEdge _ ≫ arrowSliceNatural e_f)) ≫ _ = _
    rw [Equiv.symm_apply_apply, Category.assoc, arrowSliceNatural, pullback.lift_snd,
      IntervalCorrespondence.intervalEdge, lift_snd]
  obtain ⟨d, α₁, α₂, Pd, hEq⟩ := square_slice_comparison hX Pp Pq Pe_t Pe
    (evalOverEdge P p (L.map (evalAtVertex p X)) rfl t)
    (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t)
    e_D_slice e_t_slice hInt_c0 hInt_c1 hInt_b0 hInt_b1 (cubeSquare P t f)
    (cubeSquare_c0 P t f) (cubeSquare_c1 P t f)
    (cubeSquare_b0 P t f e_t hpre_s) (cubeSquare_b1 P t f e_f hpre_g)
  exact ⟨d, α₁, α₂, Pd, e_D_slice, e_t_slice, he_D_src, hEq⟩

/-- **Slice-natural Eilenberg–MacLane equivalence data:** packages a `PureProp72212Input` together
with slice-level naturality of `em.fiberIso` on every edge `f : Edge p p'` of `EM_{m+1}(X)`. -/
structure EMSliceNaturalData (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U) where
  /-- The underlying `PureProp72212Input` equivalence and total-map naturality data. -/
  em : PureProp72212Input hX m 𝒢 U toGrp htogrp
  /-- For every edge `f : Edge p p'` of `EM_{m+1}(X)` covering `e_f : Edge y z`, there exist a
  slice morphism `φ_f : π_{m+1}(y) ⟶ e_f^*(π_{m+1}(z))` in `h(X_{/y})` and a natural isomorphism
  of fibre functors `θ_f : Pe.functor ⋙ Pu_p.fibre ≅ Pu_{p'}.fibre` whose composite with `fiberIso`
  equals the image of `f` under `F`. -/
  sliceNaturality : ∀ {p p' : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌}
    (f : Edge p p')
    (piY : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
    (piZ : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p'.val))
    (Pp : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge))
    (Pq : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p'.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p'.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p'.val).edge))
    (Pe : SlicePullback (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p'.val))
      (SSet.yonedaEquiv.symm
        (f.map ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1)).edge)),
    letI : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ (φ_f : HomotopyCategory.mk piY.t ⟶ HomotopyCategory.mk (Pe.functor.app (op ⦋0⦌) piZ.t))
      (θ_f : SSet.mapHomotopyCategory Pe.functor ⋙ slicePullbackFibreFunctor Pp ≅
        slicePullbackFibreFunctor Pq),
      (em.fiberIso p piY Pp).hom ≫
        (slicePullbackFibreFunctor Pp).map φ_f ≫
        θ_f.hom.app (HomotopyCategory.mk piZ.t) =
      (discreteObjectsInclusion X).map
        (U.map ((nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory em.F).map (homMk f)))) ≫
        (em.fiberIso p' piZ Pq).hom

set_option backward.isDefEq.respectTransparency false in
private theorem slicePullback_factorOverEdge_comp_edge {y z : X _⦋0⦌} {e : Edge y z}
    (P : SlicePullback (SSet.const y) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    {v₀ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {v₁ : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (e_slice : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) v₀)
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌) v₁)) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
        (P.factorOverEdge (homMk e_slice)) ≫ homMk (P.edge v₁) =
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source e) (op ⦋0⦌)) v₀).symm) ≫
      homMk (e_slice.map (ArrowsOver.source e)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source e) (op ⦋0⦌)) v₁)) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hSpec := congrArg (homotopyCategoryMap (ArrowsOver.source e)) (P.factorOverEdge_spec (homMk e_slice))
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk] at hSpec
  have hEdgeEq {a₁ a₂ b₁ b₂ : X _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      {e₁ : Edge a₁ b₁} {e₂ : Edge a₂ b₂} (he : e₁.edge = e₂.edge) :
      homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
        eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
    subst ha hb
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
  have hOver : homMk ((P.overEdge v₁).map (ArrowsOver.source e)) =
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source e) (op ⦋0⦌))
          (P.functor.app (op ⦋0⦌) v₁))) ≫
      homMk (P.edge v₁) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source e) (op ⦋0⦌)) v₁).symm) :=
    hEdgeEq
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source e) (op ⦋0⦌)) _)
      (slicePullback_overEdge_map_source P v₁)
  have hComp : homotopyCategoryMap (ArrowsOver.source e)
        (homotopyCategoryMap (ArrowsOver.ofSource e) (P.factorOverEdge (homMk e_slice))) =
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source e) (op ⦋0⦌)) v₀)) ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
        (P.factorOverEdge (homMk e_slice)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source e) (op ⦋0⦌))
          (P.functor.app (op ⦋0⦌) v₁)).symm) := by
    have hF : SSet.mapHomotopyCategory (ArrowsOver.ofSource e) ⋙
        SSet.mapHomotopyCategory (ArrowsOver.source e) =
        SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y)) := by
      rw [← mapHomotopyCategory_comp_law, ArrowsOver.ofSource_source]
    have key {F₁ F₂ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory ⥤
        X.HomotopyCategory} (h : F₁ = F₂) {a b} (u : a ⟶ b) :
        F₁.map u = eqToHom (congrArg (fun K ↦ K.obj a) h) ≫ F₂.map u ≫
          eqToHom (congrArg (fun K ↦ K.obj b) h.symm) := by
      subst h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact key hF (P.factorOverEdge (homMk e_slice))
  rw [hComp, hOver] at hSpec
  have h1 := congrArg (fun u ↦
    eqToHom (congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source e) (op ⦋0⦌)) v₀).symm) ≫
    u ≫
    eqToHom (congrArg HomotopyCategory.mk
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source e) (op ⦋0⦌)) v₁))) hSpec
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h1

/-- Cast a `SlicePullback` along endpoint and edge equalities. -/
private def castSlicePullback {s₁ s₂ g₁ g₂ : X _⦋0⦌} (hs : s₁ = s₂) (hg : g₁ = g₂)
    {u₁ : Edge s₁ g₁} {u₂ : Edge s₂ g₂} (hu : u₁.edge = u₂.edge)
    (P : SlicePullback (SSet.const s₂) (SSet.const g₂) (SSet.yonedaEquiv.symm u₂.edge)) :
    SlicePullback (SSet.const s₁) (SSet.const g₁) (SSet.yonedaEquiv.symm u₁.edge) := by
  subst hs hg
  have he : u₁ = u₂ := Edge.ext hu
  subst he
  exact P

/-- Pointwise fiber isomorphism at the exact evaluated endpoints `(evalAtVertex z X s, evalAtVertex z X g)`
built directly from `slicePullbackEvalFibreIso` in pure term mode (no dependent casts). -/
private def evalFiberIso
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)) :
      (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X)) _⦋0⦌}
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
    (hlim_pt : ∀ z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex z X))
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 1))) t)
    (F : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶ nerve 𝒢)
    (hPointwise : ∀ (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
      [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
        ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
      (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const _)
      (hlim' : IsLimitDiagram (q ≫ evalAtVertex z X)),
      letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
        preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
      letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := sphereEvaluationGrpObj hq' hlim'
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq').edge) ∧
      ∃ _ : GrpObj (HomotopyCategory.mk (sliceValueAt z t)),
        IsMonHom (homMk (cotensorEdgeAt z τ hq')) ∧
        ∃ h : (discreteObjectsInclusion X).obj (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X =
            (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
        ∀ {s' : X _⦋0⦌} {e' : Edge s'
            ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1)))}
          (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
          [P'.fibreFunctor.Monoidal]
          (θ : P.fibreFunctorAt z ≅
            mapHomotopyCategory (pointSliceMap (evalAtVertex z X) _) ⋙ P'.fibreFunctor),
          letI := (discreteObjectsInclusion X).monObjObj
            (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X
          letI := P'.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
          IsMonHom (M := (discreteObjectsInclusion X).obj
              (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
            (N := P'.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t)))
            (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)))
    (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
    (piY : SphereHomotopyGroupData hX m
      ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))))
    (Pz : SlicePullback
      (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) _))
      (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))))
      (SSet.yonedaEquiv.symm ((basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).map
        (evalAtVertex z X)).edge)) :
    (discreteObjectsInclusion X).obj
        (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))) ≅
      (slicePullbackFibreFunctor Pz).obj (HomotopyCategory.mk piY.t) :=
  letI : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  letI : (simplicialOvercategory (SSet.const
    ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  letI := piY.cartSlice
  have hq_z : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X =
      SSet.const ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  have hPt := hPointwise z hq_z (hlim_pt z)
  have hFz : (discreteObjectsInclusion X).obj
        (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))) =
      (P.fibreFunctorAt z).obj (HomotopyCategory.mk t) := by
    have hNerve : (nerveHomotopyEquiv 𝒢).functor.obj
        ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)) =
        nerveEquiv (F.app (op ⦋0⦌) z) :=
      nerveHomotopyEquiv_obj_mk (F.app (op ⦋0⦌) z)
    rw [hNerve]
    have h1 : (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X =
        U.obj (nerveEquiv (F.app (op ⦋0⦌) z)) :=
      Functor.congr_obj htogrp (nerveEquiv (F.app (op ⦋0⦌) z))
    exact (congrArg (discreteObjectsInclusion X).obj h1.symm).trans hPt.2.choose_spec.2.choose
  eqToIso hFz ≪≫
    (slicePullbackEvalFibreIso hX P z _ rfl Pz).app (HomotopyCategory.mk t) ≪≫
    (slicePullbackFibreFunctor Pz).mapIso
      (truncationComparisonIso hq_z (hlim_pt z) piY.hq piY.hlim
        (boundaryLastVertex (m + 1)) (cotensorEdgeAt z τ hq_z) piY.τ hPt.1 piY.hτ)

set_option backward.isDefEq.respectTransparency false in
/-- Generic `IsMonHom` composition for `eqToIso hFz ≪≫ θ.app (mk t) ≪≫ Pz.fibreFunctor.mapIso φ`
with opaque `θ` and `φ`, avoiding kernel unfolding of `slicePullbackEvalFibreIso` or
`truncationComparisonIso`. -/
private theorem evalFiberIso_isMonHom_of_parts
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    {Z : SSet.{u + 1}}
    {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    {U : 𝒢 ⥤ discreteObjectsCategory X}
    {toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)}
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌)
    (F : Z ⟶ nerve 𝒢) (z : Z _⦋0⦌)
    (hfin_z : IsFinal X ((evalAtVertex z X).app (op ⦋0⦌) s))
    {u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g)}
    (Pz : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm u_z.edge))
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
      ((evalAtVertex z X).app (op ⦋0⦌) g) : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    {v : (simplicialOvercategory (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    [GrpObj (HomotopyCategory.mk (sliceValueAt z t))]
    [GrpObj (HomotopyCategory.mk v)]
    (θ : P.fibreFunctorAt z ≅
      SSet.mapHomotopyCategory (pointSliceMap (evalAtVertex z X) g) ⋙ Pz.fibreFunctor)
    (hGz_eq : (discreteObjectsInclusion X).obj (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X =
      (P.fibreFunctorAt z).obj (HomotopyCategory.mk t))
    (hFz : (discreteObjectsInclusion X).obj
        (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))) =
      (P.fibreFunctorAt z).obj (HomotopyCategory.mk t))
    (φ : HomotopyCategory.mk (sliceValueAt z t) ≅ HomotopyCategory.mk v)
    (h1 :
      letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
        preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
      letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI : PreservesFiniteProducts Pz.fibreFunctor :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX hfin_z Pz
      letI : Pz.fibreFunctor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (discreteObjectsInclusion X).monObjObj
        (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X
      letI := Pz.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
      IsMonHom (M := (discreteObjectsInclusion X).obj
          (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
        (N := Pz.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t)))
        (eqToHom hGz_eq ≫ θ.hom.app (HomotopyCategory.mk t)))
    (h2 : IsMonHom φ.hom) :
    letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pz) :=
      preservesFiniteProducts_slicePullbackFibreFunctor hX hfin_z Pz
    letI : (slicePullbackFibreFunctor Pz).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI : MonObj ((slicePullbackFibreFunctor Pz).obj (HomotopyCategory.mk v)) :=
      (slicePullbackFibreFunctor Pz).monObjObj (HomotopyCategory.mk v)
    let Gp : Grp (discreteObjectsCategory X) :=
      toGrp.obj ((nerveHomotopyEquiv 𝒢).functor.obj
        ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))
    letI : MonObj ((discreteObjectsInclusion X).obj Gp.X) :=
      (discreteObjectsInclusion X).monObjObj Gp.X
    IsMonHom (eqToHom (congrArg (discreteObjectsInclusion X).obj
        (show Gp.X = U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z))) from
          Functor.congr_obj htogrp ((nerveHomotopyEquiv 𝒢).functor.obj
            ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z))))) ≫
      (eqToIso hFz ≪≫ θ.app (HomotopyCategory.mk t) ≪≫
        (slicePullbackFibreFunctor Pz).mapIso φ).hom) := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts Pz.fibreFunctor :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX hfin_z Pz
  let : Pz.fibreFunctor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  have hNerve : (nerveHomotopyEquiv 𝒢).functor.obj
      ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)) =
      nerveEquiv (F.app (op ⦋0⦌) z) :=
    nerveHomotopyEquiv_obj_mk (F.app (op ⦋0⦌) z)
  have h3 : @IsMonHom _ _ _ _ _
      (Pz.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t)))
      (Pz.fibreFunctor.monObjObj (HomotopyCategory.mk v))
      (Pz.fibreFunctor.map φ.hom) :=
    isMonHom_map_explicit Pz.fibreFunctor h2
  have hMonComp := @isMonHom_comp_explicit _ _ _ _ _ _
    ((discreteObjectsInclusion X).monObjObj (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
    (Pz.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t)))
    (Pz.fibreFunctor.monObjObj (HomotopyCategory.mk v))
    _ _ h1 h3
  have hCast {a b : 𝒢} (hab : a = b)
      (hU : (toGrp.obj a).X = U.obj a)
      (f : (discreteObjectsInclusion X).obj (U.obj a) ⟶ Pz.fibreFunctor.obj (HomotopyCategory.mk v))
      (g' : (discreteObjectsInclusion X).obj (toGrp.obj b).X ⟶ Pz.fibreFunctor.obj (HomotopyCategory.mk v))
      (heq : eqToHom (congrArg (fun x ↦ (discreteObjectsInclusion X).obj (toGrp.obj x).X) hab.symm) ≫
          eqToHom (congrArg (discreteObjectsInclusion X).obj hU) ≫ f = g')
      (hg : @IsMonHom _ _ _ _ _
        ((discreteObjectsInclusion X).monObjObj (toGrp.obj b).X)
        (Pz.fibreFunctor.monObjObj (HomotopyCategory.mk v)) g') :
      @IsMonHom _ _ _ _ _
        ((discreteObjectsInclusion X).monObjObj (toGrp.obj a).X)
        (Pz.fibreFunctor.monObjObj (HomotopyCategory.mk v))
        (eqToHom (congrArg (discreteObjectsInclusion X).obj hU) ≫ f) := by
    subst hab
    rw [eqToHom_refl, Category.id_comp] at heq
    exact heq.symm ▸ hg
  refine hCast hNerve (Functor.congr_obj htogrp _)
    (eqToIso hFz ≪≫ θ.app (HomotopyCategory.mk t) ≪≫ (slicePullbackFibreFunctor Pz).mapIso φ).hom
    ((eqToHom hGz_eq ≫ θ.hom.app (HomotopyCategory.mk t)) ≫ Pz.fibreFunctor.map φ.hom) ?_ hMonComp
  simp only [Iso.trans_hom, eqToIso.hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc,
    eqToHom_trans_assoc]
  rfl

private theorem evalFiberIso_isMonHom
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)) :
      (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X)) _⦋0⦌}
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
    (hlim_pt : ∀ z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex z X))
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 1))) t)
    (F : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶ nerve 𝒢)
    (hPointwise : ∀ (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
      [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
        ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
      (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const _)
      (hlim' : IsLimitDiagram (q ≫ evalAtVertex z X)),
      letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
        preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
      letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := sphereEvaluationGrpObj hq' hlim'
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq').edge) ∧
      ∃ _ : GrpObj (HomotopyCategory.mk (sliceValueAt z t)),
        IsMonHom (homMk (cotensorEdgeAt z τ hq')) ∧
        ∃ h : (discreteObjectsInclusion X).obj (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X =
            (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
        ∀ {s' : X _⦋0⦌} {e' : Edge s'
            ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1)))}
          (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
          [P'.fibreFunctor.Monoidal]
          (θ : P.fibreFunctorAt z ≅
            mapHomotopyCategory (pointSliceMap (evalAtVertex z X) _) ⋙ P'.fibreFunctor),
          letI := (discreteObjectsInclusion X).monObjObj
            (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X
          letI := P'.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
          IsMonHom (M := (discreteObjectsInclusion X).obj
              (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
            (N := P'.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t)))
            (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)))
    (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
    (piY : SphereHomotopyGroupData hX m
      ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))))
    (Pz : SlicePullback
      (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) _))
      (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))))
      (SSet.yonedaEquiv.symm ((basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).map
        (evalAtVertex z X)).edge))
    (hfin_z : IsFinal X ((evalAtVertex z X).app (op ⦋0⦌)
      ((functionSpaceVertexEquiv (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) X)
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)) ≫
          (pointedObjects X).ι ≫ arrowEndpoint X 0)))) :
    letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI := piY.cartSlice
    letI := piY.grpObj
    letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pz) :=
      preservesFiniteProducts_slicePullbackFibreFunctor hX hfin_z Pz
    letI : (slicePullbackFibreFunctor Pz).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI : MonObj ((slicePullbackFibreFunctor Pz).obj (HomotopyCategory.mk piY.t)) :=
      (slicePullbackFibreFunctor Pz).monObjObj (HomotopyCategory.mk piY.t)
    let Gp : Grp (discreteObjectsCategory X) :=
      toGrp.obj ((nerveHomotopyEquiv 𝒢).functor.obj
        ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))
    letI : MonObj ((discreteObjectsInclusion X).obj Gp.X) :=
      (discreteObjectsInclusion X).monObjObj Gp.X
    IsMonHom (eqToHom (congrArg (discreteObjectsInclusion X).obj
        (show Gp.X = U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z))) from
          Functor.congr_obj htogrp ((nerveHomotopyEquiv 𝒢).functor.obj
            ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z))))) ≫
      (evalFiberIso hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise z piY Pz).hom) := by
  let : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (simplicialOvercategory (SSet.const
    ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let := piY.cartSlice
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts Pz.fibreFunctor :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX hfin_z Pz
  let : Pz.fibreFunctor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  have hq_z : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X =
      SSet.const ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  have hPt := hPointwise z hq_z (hlim_pt z)
  let := sphereEvaluationGrpObj hq_z (hlim_pt z)
  let : GrpObj (HomotopyCategory.mk (sliceValueAt z t)) := hPt.2.choose
  let : GrpObj (HomotopyCategory.mk piY.t) := piY.grpObj
  exact evalFiberIso_isMonHom_of_parts hX htogrp P t F z hfin_z Pz
    (slicePullbackEvalFibreIso hX P z _ rfl Pz) hPt.2.choose_spec.2.choose _
    (truncationComparisonIso hq_z (hlim_pt z) piY.hq piY.hlim
      (boundaryLastVertex (m + 1)) (cotensorEdgeAt z τ hq_z) piY.τ hPt.1 piY.hτ)
    (hPt.2.choose_spec.2.choose_spec Pz (slicePullbackEvalFibreIso hX P z _ rfl Pz))
    (isMonHom_truncationComparisonIso hX hq_z (hlim_pt z) piY.hq piY.hlim
      (cotensorEdgeAt z τ hq_z) piY.τ hPt.1 piY.hτ hPt.2.choose_spec.1 piY.isMonHom_τ)

set_option backward.isDefEq.respectTransparency false in
/-- Generic edge identity for `eqToIso hFz ≪≫ θ.app (mk t) ≪≫ Pz.fibreFunctor.mapIso φ` with opaque
`θ` and `φ`. -/
private theorem evalFiberIso_edge_of_parts
    {Z : SSet.{u + 1}}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌)
    (z : Z _⦋0⦌)
    {u_z : Edge ((evalAtVertex z X).app (op ⦋0⦌) s) ((evalAtVertex z X).app (op ⦋0⦌) g)}
    (Pz : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm u_z.edge))
    {v : (simplicialOvercategory (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {A : X.HomotopyCategory}
    (hFz : A = (P.fibreFunctorAt z).obj (HomotopyCategory.mk t))
    (θ : P.fibreFunctorAt z ≅
      SSet.mapHomotopyCategory (pointSliceMap (evalAtVertex z X) g) ⋙ Pz.fibreFunctor)
    (hθ_edge : θ.hom.app (HomotopyCategory.mk t) ≫ homMk (Pz.edge (sliceValueAt z t)) =
      homMk ((P.edge t).map (evalAtVertex z X)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex z X) g) (op ⦋0⦌)) t).symm))
    (φ : HomotopyCategory.mk (sliceValueAt z t) ≅ HomotopyCategory.mk v) :
    letI : (simplicialOvercategory (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    (eqToIso hFz ≪≫ θ.app (HomotopyCategory.mk t) ≪≫ (slicePullbackFibreFunctor Pz).mapIso φ).hom ≫
        homMk (Pz.edge v) =
      eqToHom hFz ≫
      homMk ((P.edge t).map (evalAtVertex z X)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex z X) g) (op ⦋0⦌)) t).symm) ≫
      homotopyCategoryMap (simplicialOvercategoryProjection _) φ.hom := by
  let : (simplicialOvercategory (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  have hLHS : (eqToIso hFz ≪≫ θ.app (HomotopyCategory.mk t) ≪≫
        (slicePullbackFibreFunctor Pz).mapIso φ).hom ≫ homMk (Pz.edge v) =
      eqToHom hFz ≫ θ.hom.app (HomotopyCategory.mk t) ≫
        (slicePullbackFibreFunctor Pz).map φ.hom ≫ homMk (Pz.edge v) := by
    simp only [Iso.trans_hom, eqToIso.hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [hLHS]
  obtain ⟨eφ, heφ⟩ := exists_edge_of_homotopyCategory_hom φ.hom
  have hnat_Pz : (slicePullbackFibreFunctor Pz).map φ.hom ≫ homMk (Pz.edge v) =
      homMk (Pz.edge (sliceValueAt z t)) ≫
        homotopyCategoryMap (simplicialOvercategoryProjection _) φ.hom := by
    rw [← heφ]
    exact (Pz.homMk_edge_naturality eφ).symm
  rw [hnat_Pz, ← Category.assoc (θ.hom.app _), hθ_edge, Category.assoc]

private theorem evalFiberIso_edge
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)) :
      (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X)) _⦋0⦌}
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
    (hlim_pt : ∀ z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex z X))
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 1))) t)
    (F : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶ nerve 𝒢)
    (hPointwise : ∀ (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
      [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
        ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
      (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const _)
      (hlim' : IsLimitDiagram (q ≫ evalAtVertex z X)),
      letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
        preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
      letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := sphereEvaluationGrpObj hq' hlim'
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq').edge) ∧
      ∃ _ : GrpObj (HomotopyCategory.mk (sliceValueAt z t)),
        IsMonHom (homMk (cotensorEdgeAt z τ hq')) ∧
        ∃ h : (discreteObjectsInclusion X).obj (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X =
            (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
        ∀ {s' : X _⦋0⦌} {e' : Edge s'
            ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1)))}
          (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
          [P'.fibreFunctor.Monoidal]
          (θ : P.fibreFunctorAt z ≅
            mapHomotopyCategory (pointSliceMap (evalAtVertex z X) _) ⋙ P'.fibreFunctor),
          letI := (discreteObjectsInclusion X).monObjObj
            (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X
          letI := P'.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
          IsMonHom (M := (discreteObjectsInclusion X).obj
              (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
            (N := P'.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t)))
            (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)))
    (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
    (piY : SphereHomotopyGroupData hX m
      ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))))
    (Pz : SlicePullback
      (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) _))
      (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))))
      (SSet.yonedaEquiv.symm ((basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).map
        (evalAtVertex z X)).edge)) :
    letI : (simplicialOvercategory (SSet.const
      ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ hFz : (discreteObjectsInclusion X).obj
        (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))) =
        (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
      have hq_z : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X =
          SSet.const ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) := by
        rw [← Category.assoc, hq, SSet.const_comp]
      have hloc : IsLocalizationMorphism (truncatedObjectProperty 0 _)
          (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq_z).edge) :=
        (letI := piY.cartSlice; hPointwise z hq_z (hlim_pt z)).1
      let φ : HomotopyCategory.mk (sliceValueAt z t) ≅ HomotopyCategory.mk piY.t :=
        truncationComparisonIso hq_z (hlim_pt z) piY.hq piY.hlim
          (boundaryLastVertex (m + 1)) (cotensorEdgeAt z τ hq_z) piY.τ hloc piY.hτ
      (evalFiberIso hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise z piY Pz).hom ≫
          homMk (Pz.edge piY.t) =
        eqToHom hFz ≫
        homMk ((P.edge t).map (evalAtVertex z X)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex z X)
              (eilenbergMacLaneTargetVertex X (m + 1))) (op ⦋0⦌)) t).symm) ≫
        homotopyCategoryMap (simplicialOvercategoryProjection _) φ.hom := by
  let : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let := piY.cartSlice
  have hq_z : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X =
      SSet.const ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  have hPt := hPointwise z hq_z (hlim_pt z)
  have hFz : (discreteObjectsInclusion X).obj
        (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))) =
      (P.fibreFunctorAt z).obj (HomotopyCategory.mk t) := by
    have hNerve : (nerveHomotopyEquiv 𝒢).functor.obj
        ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)) =
        nerveEquiv (F.app (op ⦋0⦌) z) :=
      nerveHomotopyEquiv_obj_mk (F.app (op ⦋0⦌) z)
    rw [hNerve]
    exact (congrArg (discreteObjectsInclusion X).obj (Functor.congr_obj htogrp _).symm).trans
      hPt.2.choose_spec.2.choose
  exact ⟨hFz, evalFiberIso_edge_of_parts P t z Pz hFz
    (slicePullbackEvalFibreIso hX P z _ rfl Pz)
    (slicePullbackEvalFibreIso_edge hX P z _ rfl Pz t)
    (truncationComparisonIso hq_z (hlim_pt z) piY.hq piY.hlim
      (boundaryLastVertex (m + 1)) (cotensorEdgeAt z τ hq_z) piY.τ hPt.1 piY.hτ)⟩

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Slice-naturality with opaque `φp`, `φp'` (avoids unfolding `evalFiberIso` / `truncationComparisonIso`). -/
private theorem evalFiberIso_sliceNaturality_of_parts
    (hX : IsInfinityTopos.{u, u + 1} X)
    {Z : SSet.{u + 1}} [Z.Quasicategory]
    {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    {U : 𝒢 ⥤ discreteObjectsCategory X}
    {s g : ((ihom Z).obj X) _⦋0⦌} {L : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm L.edge))
    (t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌)
    (D : Z ⟶ (truncatedObjects 0 X : SSet.{u + 1}))
    (F : Z ⟶ nerve 𝒢)
    (hFD : F ≫ nerveMap U = D ≫ truncatedObjectsZeroToNerve X)
    (hD_eq : functionSpaceVertexEquiv Z X (D ≫ (truncatedObjects 0 X).ι) =
      (simplicialOvercategoryProjection (SSet.const s)).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))
    {p p' : Z _⦋0⦌} (f : Edge p p')
    (et : Edge ((evalAtVertex p X).app (op ⦋0⦌) s) ((evalAtVertex p' X).app (op ⦋0⦌) s))
    (het : et.edge = (f.map ((functionSpaceVertexEquiv Z X).symm s)).edge)
    (het_iso : IsIso (homMk et))
    (ef : Edge ((evalAtVertex p X).app (op ⦋0⦌) g) ((evalAtVertex p' X).app (op ⦋0⦌) g))
    (hef : ef.edge = (f.map ((functionSpaceVertexEquiv Z X).symm g)).edge)
    (Pp : SlicePullback (SSet.const _) (SSet.const _)
      (SSet.yonedaEquiv.symm (L.map (evalAtVertex p X)).edge))
    (Pq : SlicePullback (SSet.const _) (SSet.const _)
      (SSet.yonedaEquiv.symm (L.map (evalAtVertex p' X)).edge))
    (Pe : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm ef.edge))
    {vY : (simplicialOvercategory (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {vZ : (simplicialOvercategory (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (hFp : (discreteObjectsInclusion X).obj
        (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk p)))) =
      (P.fibreFunctorAt p).obj (HomotopyCategory.mk t))
    (hFp' : (discreteObjectsInclusion X).obj
        (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk p')))) =
      (P.fibreFunctorAt p').obj (HomotopyCategory.mk t))
    (φp : HomotopyCategory.mk (sliceValueAt p t) ≅ HomotopyCategory.mk vY)
    (φp' : HomotopyCategory.mk (sliceValueAt p' t) ≅ HomotopyCategory.mk vZ) :
    letI : (simplicialOvercategory (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ (φ_f : HomotopyCategory.mk vY ⟶ HomotopyCategory.mk (Pe.functor.app (op ⦋0⦌) vZ))
      (θ_f : SSet.mapHomotopyCategory Pe.functor ⋙ slicePullbackFibreFunctor Pp ≅
        slicePullbackFibreFunctor Pq),
      (eqToIso hFp ≪≫ (slicePullbackEvalFibreIso hX P p _ rfl Pp).app (HomotopyCategory.mk t) ≪≫
        (slicePullbackFibreFunctor Pp).mapIso φp).hom ≫
      (slicePullbackFibreFunctor Pp).map φ_f ≫
      θ_f.hom.app (HomotopyCategory.mk vZ) =
      (discreteObjectsInclusion X).map
        (U.map ((nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory F).map (homMk f)))) ≫
      (eqToIso hFp' ≪≫ (slicePullbackEvalFibreIso hX P p' _ rfl Pq).app (HomotopyCategory.mk t) ≪≫
        (slicePullbackFibreFunctor Pq).mapIso φp').hom := by
  let FD : Z ⟶ X := D ≫ (truncatedObjects 0 X).ι
  have hFunc_FD :
      mapHomotopyCategory F ⋙ (nerveHomotopyEquiv 𝒢).functor ⋙ U ⋙
          discreteObjectsInclusion X =
        mapHomotopyCategory FD := by
    have h1 := mapHomotopyCategory_comp_nerveHomotopyEquiv U F D hFD
    have h2 : mapHomotopyCategory D ⋙
        discreteObjectsInclusion X = mapHomotopyCategory FD :=
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp D (truncatedObjects 0 X).ι)).symm
    rw [← CategoryTheory.Functor.assoc, ← CategoryTheory.Functor.assoc,
      CategoryTheory.Functor.assoc (mapHomotopyCategory F), h1, h2]
  have hFD_map :
      (discreteObjectsInclusion X).map
          (U.map ((nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory F).map (homMk f)))) =
        eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
            K.obj (HomotopyCategory.mk p)) hFunc_FD) ≫
          homMk (f.map FD) ≫
        eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
            K.obj (HomotopyCategory.mk p')) hFunc_FD.symm) := by
    have key {K₁ K₂ : Z.HomotopyCategory ⥤ X.HomotopyCategory} (hK : K₁ = K₂)
        {a b : Z.HomotopyCategory} (u : a ⟶ b) :
        K₁.map u = eqToHom (congrArg (fun K ↦ K.obj a) hK) ≫ K₂.map u ≫
          eqToHom (congrArg (fun K ↦ K.obj b) hK.symm) := by
      subst hK
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact key hFunc_FD (homMk f)
  let : (simplicialOvercategory (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) s) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) s) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨Pe_t⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration et
  obtain ⟨d, α₁, α₂, Pd, e_D_slice, e_t_slice, he_D_src, hCube⟩ :=
    cube_slice_comparison hX P t f Pp Pq et het ef hef Pe Pe_t
  let φ_f : HomotopyCategory.mk vY ⟶ HomotopyCategory.mk (Pe.functor.app (op ⦋0⦌) vZ) :=
    φp.inv ≫ Pe.factorOverEdge (homMk e_t_slice) ≫
      (SSet.mapHomotopyCategory Pe.functor).map φp'.hom
  let θ_f := slicePullbackFibreSquareNatIsoOfComp α₁ α₂ het_iso Pp Pq Pe Pe_t Pd
  refine ⟨φ_f, θ_f, ?_⟩
  simp only [Iso.trans_hom, eqToIso.hom, Iso.app_hom, Functor.mapIso_hom]
  have hPush :
      (slicePullbackFibreFunctor Pp).map φp.hom ≫
        (slicePullbackFibreFunctor Pp).map φ_f ≫
        θ_f.hom.app (HomotopyCategory.mk vZ) =
      (slicePullbackFibreFunctor Pp).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
        θ_f.hom.app (HomotopyCategory.mk (sliceValueAt p' t)) ≫
        (slicePullbackFibreFunctor Pq).map φp'.hom := by
    have hComp1 : (slicePullbackFibreFunctor Pp).map φp.hom ≫
        (slicePullbackFibreFunctor Pp).map φ_f =
        (slicePullbackFibreFunctor Pp).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
        (slicePullbackFibreFunctor Pp).map ((SSet.mapHomotopyCategory Pe.functor).map φp'.hom) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      dsimp only [φ_f]
      rw [← Category.assoc φp.hom, Iso.hom_inv_id, Category.id_comp]
    calc (slicePullbackFibreFunctor Pp).map φp.hom ≫
          (slicePullbackFibreFunctor Pp).map φ_f ≫ θ_f.hom.app (HomotopyCategory.mk vZ)
        = ((slicePullbackFibreFunctor Pp).map φp.hom ≫ (slicePullbackFibreFunctor Pp).map φ_f) ≫
            θ_f.hom.app (HomotopyCategory.mk vZ) := (Category.assoc _ _ _).symm
      _ = ((slicePullbackFibreFunctor Pp).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
            (slicePullbackFibreFunctor Pp).map ((SSet.mapHomotopyCategory Pe.functor).map φp'.hom)) ≫
            θ_f.hom.app (HomotopyCategory.mk vZ) := by rw [hComp1]
      _ = (slicePullbackFibreFunctor Pp).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
            (SSet.mapHomotopyCategory Pe.functor ⋙ slicePullbackFibreFunctor Pp).map φp'.hom ≫
            θ_f.hom.app (HomotopyCategory.mk vZ) := Category.assoc _ _ _
      _ = (slicePullbackFibreFunctor Pp).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
            θ_f.hom.app (HomotopyCategory.mk (sliceValueAt p' t)) ≫
            (slicePullbackFibreFunctor Pq).map φp'.hom := by rw [← θ_f.hom.naturality φp'.hom]
  rw [Category.assoc (eqToHom hFp),
    Category.assoc ((slicePullbackEvalFibreIso hX P p _ rfl Pp).hom.app _), hPush]
  rw [slicePullbackEvalFibreIso_hom_app, slicePullbackEvalFibreIso_hom_app,
    slicePullbackFibreSquareNatIsoOfComp_hom_app]
  let π_p := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) s) : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let π_p' := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) s) : (Δ[0] : SSet.{u + 1}) ⟶ X))
  have hMid :
      π_p.map (Pp.factorOverEdge (homMk (evalOverEdge P p (L.map (evalAtVertex p X)) rfl t))) ≫
        (slicePullbackFibreFunctor Pp).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
        π_p.map ((SlicePullback.compIso α₁ Pp Pe Pd (sliceValueAt p' t)).hom ≫
          (SlicePullback.compIso α₂ Pe_t Pq Pd (sliceValueAt p' t)).inv) ≫
        homMk (Pe_t.edge (Pq.functor.app (op ⦋0⦌) (sliceValueAt p' t))) =
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source et) (op ⦋0⦌))
          ((pointSliceMap (evalAtVertex p X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))).symm) ≫
      homMk (e_D_slice.map (ArrowsOver.source et)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source et) (op ⦋0⦌))
          ((pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)))) ≫
      π_p'.map (Pq.factorOverEdge (homMk (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t))) := by
    have hPp_map : (slicePullbackFibreFunctor Pp).map (Pe.factorOverEdge (homMk e_t_slice)) =
        π_p.map ((SSet.mapHomotopyCategory Pp.functor).map (Pe.factorOverEdge (homMk e_t_slice))) := by
      have h : slicePullbackFibreFunctor Pp = SSet.mapHomotopyCategory Pp.functor ⋙ π_p :=
        congrArg Cat.Hom.toFunctor
          (hoFunctor.map_comp Pp.functor (simplicialOvercategoryProjection
            (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) s))))
      have key {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
          {F₁ F₂ : C ⥤ D} (hF : F₁ = F₂)
          {a b : C} (u : a ⟶ b) (ha : F₁.obj a = F₂.obj a) (hb : F₁.obj b = F₂.obj b) :
          F₁.map u = eqToHom ha ≫ F₂.map u ≫ eqToHom hb.symm := by subst hF; simp
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.comp_map] using
        key h (Pe.factorOverEdge (homMk e_t_slice)) rfl rfl
    have hCube' :
        Pp.factorOverEdge (homMk (evalOverEdge P p (L.map (evalAtVertex p X)) rfl t)) ≫
          (SSet.mapHomotopyCategory Pp.functor).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
          (SlicePullback.compIso α₁ Pp Pe Pd (sliceValueAt p' t)).hom ≫
          (SlicePullback.compIso α₂ Pe_t Pq Pd (sliceValueAt p' t)).inv =
        Pe_t.factorOverEdge (homMk e_D_slice) ≫
          (SSet.mapHomotopyCategory Pe_t.functor).map
            (Pq.factorOverEdge (homMk (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t))) := by
      have h := congrArg (· ≫ (SlicePullback.compIso α₂ Pe_t Pq Pd (sliceValueAt p' t)).inv) hCube
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
    have hNat_Pe_t :
        π_p.map ((SSet.mapHomotopyCategory Pe_t.functor).map
            (Pq.factorOverEdge (homMk (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t)))) ≫
          homMk (Pe_t.edge (Pq.functor.app (op ⦋0⦌) (sliceValueAt p' t))) =
        homMk (Pe_t.edge ((pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌)
            (P.functor.app (op ⦋0⦌) t))) ≫
          π_p'.map (Pq.factorOverEdge (homMk (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t))) := by
      obtain ⟨eψ, heψ⟩ := exists_edge_of_homotopyCategory_hom
        (Pq.factorOverEdge (homMk (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t)))
      rw [← heψ]
      have h1 : π_p.map ((SSet.mapHomotopyCategory Pe_t.functor).map (homMk eψ)) =
          (slicePullbackFibreFunctor Pe_t).map (homMk eψ) := by
        have h : SSet.mapHomotopyCategory Pe_t.functor ⋙ π_p = slicePullbackFibreFunctor Pe_t :=
          (congrArg Cat.Hom.toFunctor
            (hoFunctor.map_comp Pe_t.functor (simplicialOvercategoryProjection
              (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) s))))).symm
        have key {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
            {F₁ F₂ : C ⥤ D} (hF : F₁ = F₂)
            {a b : C} (u : a ⟶ b) (ha : F₁.obj a = F₂.obj a) (hb : F₁.obj b = F₂.obj b) :
            F₁.map u = eqToHom ha ≫ F₂.map u ≫ eqToHom hb.symm := by subst hF; simp
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.comp_map] using
          key h (homMk eψ) rfl rfl
      rw [h1]
      exact (Pe_t.homMk_edge_naturality eψ).symm
    have hMap1 :
        π_p.map (Pp.factorOverEdge (homMk (evalOverEdge P p (L.map (evalAtVertex p X)) rfl t))) ≫
          (slicePullbackFibreFunctor Pp).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
          π_p.map ((SlicePullback.compIso α₁ Pp Pe Pd (sliceValueAt p' t)).hom ≫
            (SlicePullback.compIso α₂ Pe_t Pq Pd (sliceValueAt p' t)).inv) =
        π_p.map (Pp.factorOverEdge (homMk (evalOverEdge P p (L.map (evalAtVertex p X)) rfl t)) ≫
          (SSet.mapHomotopyCategory Pp.functor).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
          (SlicePullback.compIso α₁ Pp Pe Pd (sliceValueAt p' t)).hom ≫
          (SlicePullback.compIso α₂ Pe_t Pq Pd (sliceValueAt p' t)).inv) := by
      rw [hPp_map]
      simp only [Functor.map_comp]
    calc π_p.map (Pp.factorOverEdge (homMk (evalOverEdge P p (L.map (evalAtVertex p X)) rfl t))) ≫
          (slicePullbackFibreFunctor Pp).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
          π_p.map ((SlicePullback.compIso α₁ Pp Pe Pd (sliceValueAt p' t)).hom ≫
            (SlicePullback.compIso α₂ Pe_t Pq Pd (sliceValueAt p' t)).inv) ≫
          homMk (Pe_t.edge (Pq.functor.app (op ⦋0⦌) (sliceValueAt p' t)))
        = (π_p.map (Pp.factorOverEdge (homMk (evalOverEdge P p (L.map (evalAtVertex p X)) rfl t))) ≫
            (slicePullbackFibreFunctor Pp).map (Pe.factorOverEdge (homMk e_t_slice)) ≫
            π_p.map ((SlicePullback.compIso α₁ Pp Pe Pd (sliceValueAt p' t)).hom ≫
              (SlicePullback.compIso α₂ Pe_t Pq Pd (sliceValueAt p' t)).inv)) ≫
          homMk (Pe_t.edge (Pq.functor.app (op ⦋0⦌) (sliceValueAt p' t))) := by
            simp only [Category.assoc]
      _ = π_p.map (Pe_t.factorOverEdge (homMk e_D_slice) ≫
            (SSet.mapHomotopyCategory Pe_t.functor).map
              (Pq.factorOverEdge (homMk (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t)))) ≫
          homMk (Pe_t.edge (Pq.functor.app (op ⦋0⦌) (sliceValueAt p' t))) := by
            rw [hMap1, hCube']
      _ = π_p.map (Pe_t.factorOverEdge (homMk e_D_slice)) ≫
          (π_p.map ((SSet.mapHomotopyCategory Pe_t.functor).map
              (Pq.factorOverEdge (homMk (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t)))) ≫
            homMk (Pe_t.edge (Pq.functor.app (op ⦋0⦌) (sliceValueAt p' t)))) := by
            rw [Functor.map_comp, Category.assoc]
      _ = (π_p.map (Pe_t.factorOverEdge (homMk e_D_slice)) ≫
            homMk (Pe_t.edge ((pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌)
              (P.functor.app (op ⦋0⦌) t)))) ≫
          π_p'.map (Pq.factorOverEdge (homMk (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t))) := by
            rw [hNat_Pe_t, Category.assoc]
      _ = _ := by
            rw [slicePullback_factorOverEdge_comp_edge Pe_t e_D_slice]
            simp only [Category.assoc]
  have hD_edge : (e_D_slice.map (ArrowsOver.source et)).edge = (f.map FD).edge := by
    rw [he_D_src, ← hD_eq, Equiv.symm_apply_apply]
  have hEdgeEq {a₁ a₂ b₁ b₂ : X _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      {e₁ : Edge a₁ b₁} {e₂ : Edge a₂ b₂} (he : e₁.edge = e₂.edge) :
      homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
        eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
    subst ha hb
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
  have hD_hom :
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex p X) s) (op ⦋0⦌))
          (P.functor.app (op ⦋0⦌) t)).symm) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source et) (op ⦋0⦌))
          ((pointSliceMap (evalAtVertex p X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))).symm) ≫
      homMk (e_D_slice.map (ArrowsOver.source et)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source et) (op ⦋0⦌))
          ((pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)))) =
      eqToHom (congrArg HomotopyCategory.mk
        ((evalAtVertex_app_functionSpaceVertexEquiv FD p).symm.trans
          (congrArg ((evalAtVertex p X).app (op ⦋0⦌)) hD_eq)).symm) ≫
      homMk (f.map FD) ≫
      eqToHom (congrArg HomotopyCategory.mk
        ((evalAtVertex_app_functionSpaceVertexEquiv FD p').symm.trans
          (congrArg ((evalAtVertex p' X).app (op ⦋0⦌)) hD_eq))) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex p' X) s) (op ⦋0⦌))
          (P.functor.app (op ⦋0⦌) t)).symm) := by
    have ha : (ArrowsOver.source et).app (op ⦋0⦌) ((ArrowsOver.ofSource et).app (op ⦋0⦌)
          ((pointSliceMap (evalAtVertex p X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))) =
        FD.app (op ⦋0⦌) p := by
      have h1 : (ArrowsOver.source et).app (op ⦋0⦌) ((ArrowsOver.ofSource et).app (op ⦋0⦌)
            ((pointSliceMap (evalAtVertex p X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))) =
          (simplicialOvercategoryProjection _).app (op ⦋0⦌)
            ((pointSliceMap (evalAtVertex p X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source et) (op ⦋0⦌)) _
      have h2 : (simplicialOvercategoryProjection _).app (op ⦋0⦌)
            ((pointSliceMap (evalAtVertex p X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) =
          (evalAtVertex p X).app (op ⦋0⦌)
            ((simplicialOvercategoryProjection (SSet.const s)).app (op ⦋0⦌)
              (P.functor.app (op ⦋0⦌) t)) :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex p X) s) (op ⦋0⦌)) _
      rw [h1, h2, ← hD_eq, evalAtVertex_app_functionSpaceVertexEquiv]
    have hb : (ArrowsOver.source et).app (op ⦋0⦌) ((ArrowsOver.ofTarget et).app (op ⦋0⦌)
          ((pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))) =
        FD.app (op ⦋0⦌) p' := by
      have h1 : (ArrowsOver.source et).app (op ⦋0⦌) ((ArrowsOver.ofTarget et).app (op ⦋0⦌)
            ((pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))) =
          (simplicialOvercategoryProjection _).app (op ⦋0⦌)
            ((pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source et) (op ⦋0⦌)) _
      have h2 : (simplicialOvercategoryProjection _).app (op ⦋0⦌)
            ((pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) =
          (evalAtVertex p' X).app (op ⦋0⦌)
            ((simplicialOvercategoryProjection (SSet.const s)).app (op ⦋0⦌)
              (P.functor.app (op ⦋0⦌) t)) :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex p' X) s) (op ⦋0⦌)) _
      rw [h1, h2, ← hD_eq, evalAtVertex_app_functionSpaceVertexEquiv]
    rw [hEdgeEq ha hb hD_edge]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rw [hFD_map]
  simp only [Category.assoc]
  have hMid' := congrArg (· ≫ (slicePullbackFibreFunctor Pq).map φp'.hom) hMid
  simp only [Category.assoc] at hMid'
  have hMid'' := congrArg (eqToHom hFp ≫ eqToHom (congrArg HomotopyCategory.mk
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex p X) s) (op ⦋0⦌))
      (P.functor.app (op ⦋0⦌) t)).symm) ≫ ·) hMid'
  refine hMid''.trans ?_
  have hTail :
      eqToHom hFp ≫
        (eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex p X) s) (op ⦋0⦌))
            (P.functor.app (op ⦋0⦌) t)).symm) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source et) (op ⦋0⦌))
            ((pointSliceMap (evalAtVertex p X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))).symm) ≫
        homMk (e_D_slice.map (ArrowsOver.source et)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source et) (op ⦋0⦌))
            ((pointSliceMap (evalAtVertex p' X) s).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))))) ≫
        π_p'.map (Pq.factorOverEdge (homMk (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t))) ≫
        (slicePullbackFibreFunctor Pq).map φp'.hom =
      eqToHom hFp ≫
        (eqToHom (congrArg HomotopyCategory.mk
          ((evalAtVertex_app_functionSpaceVertexEquiv FD p).symm.trans
            (congrArg ((evalAtVertex p X).app (op ⦋0⦌)) hD_eq)).symm) ≫
        homMk (f.map FD) ≫
        eqToHom (congrArg HomotopyCategory.mk
          ((evalAtVertex_app_functionSpaceVertexEquiv FD p').symm.trans
            (congrArg ((evalAtVertex p' X).app (op ⦋0⦌)) hD_eq))) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex p' X) s) (op ⦋0⦌))
            (P.functor.app (op ⦋0⦌) t)).symm)) ≫
        π_p'.map (Pq.factorOverEdge (homMk (evalOverEdge P p' (L.map (evalAtVertex p' X)) rfl t))) ≫
        (slicePullbackFibreFunctor Pq).map φp'.hom := by
    rw [hD_hom]
  simp only [Category.assoc] at hTail
  refine hTail.trans ?_
  simp only [eqToHom_trans_assoc]
  rfl

/-- Slice-naturality of `evalFiberIso` at the exact evaluated endpoints (zero dependent casts). -/
private theorem evalFiberIso_sliceNaturality
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)) :
      (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X)) _⦋0⦌}
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
    (hlim_pt : ∀ z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex z X))
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 1))) t)
    (D : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶
      (truncatedObjects 0 X : SSet.{u + 1}))
    (F : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶ nerve 𝒢)
    (hFD : F ≫ nerveMap U = D ≫ truncatedObjectsZeroToNerve X)
    (hD_eq : functionSpaceVertexEquiv _ X (D ≫ (truncatedObjects 0 X).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))
    (hPointwise : ∀ (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
      [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
        ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
      (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const _)
      (hlim' : IsLimitDiagram (q ≫ evalAtVertex z X)),
      letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
        preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
      letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := sphereEvaluationGrpObj hq' hlim'
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq').edge) ∧
      ∃ _ : GrpObj (HomotopyCategory.mk (sliceValueAt z t)),
        IsMonHom (homMk (cotensorEdgeAt z τ hq')) ∧
        ∃ h : (discreteObjectsInclusion X).obj (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X =
            (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
        ∀ {s' : X _⦋0⦌} {e' : Edge s'
            ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1)))}
          (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
          [P'.fibreFunctor.Monoidal]
          (θ : P.fibreFunctorAt z ≅
            mapHomotopyCategory (pointSliceMap (evalAtVertex z X) _) ⋙ P'.fibreFunctor),
          letI := (discreteObjectsInclusion X).monObjObj
            (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X
          letI := P'.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
          IsMonHom (M := (discreteObjectsInclusion X).obj
              (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
            (N := P'.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t)))
            (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)))
    {p p' : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌} (f : Edge p p')
    (et : Edge
      ((evalAtVertex p X).app (op ⦋0⦌)
        ((functionSpaceVertexEquiv (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) X)
          (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)) ≫
            (pointedObjects X).ι ≫ arrowEndpoint X 0)))
      ((evalAtVertex p' X).app (op ⦋0⦌)
        ((functionSpaceVertexEquiv (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) X)
          (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)) ≫
            (pointedObjects X).ι ≫ arrowEndpoint X 0))))
    (het : et.edge = (f.map ((functionSpaceVertexEquiv (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) X).symm
      ((functionSpaceVertexEquiv (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) X)
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)) ≫
          (pointedObjects X).ι ≫ arrowEndpoint X 0)))).edge)
    (het_iso : IsIso (homMk et))
    (ef : Edge
      ((evalAtVertex p X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1)))
      ((evalAtVertex p' X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))))
    (hef : ef.edge = (f.map ((functionSpaceVertexEquiv (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) X).symm
      (eilenbergMacLaneTargetVertex X (m + 1)))).edge)
    (piY : SphereHomotopyGroupData hX m
      ((evalAtVertex p X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))))
    (piZ : SphereHomotopyGroupData hX m
      ((evalAtVertex p' X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))))
    (Pp : SlicePullback (SSet.const _) (SSet.const _)
      (SSet.yonedaEquiv.symm ((basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).map (evalAtVertex p X)).edge))
    (Pq : SlicePullback (SSet.const _) (SSet.const _)
      (SSet.yonedaEquiv.symm ((basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).map (evalAtVertex p' X)).edge))
    (Pe : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm ef.edge)) :
    letI : (simplicialOvercategory (SSet.const
      ((evalAtVertex p X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ (φ_f : HomotopyCategory.mk piY.t ⟶ HomotopyCategory.mk (Pe.functor.app (op ⦋0⦌) piZ.t))
      (θ_f : SSet.mapHomotopyCategory Pe.functor ⋙ slicePullbackFibreFunctor Pp ≅
        slicePullbackFibreFunctor Pq),
      (evalFiberIso hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise p piY Pp).hom ≫
        (slicePullbackFibreFunctor Pp).map φ_f ≫
        θ_f.hom.app (HomotopyCategory.mk piZ.t) =
      (discreteObjectsInclusion X).map
        (U.map ((nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory F).map (homMk f)))) ≫
        (evalFiberIso hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise p' piZ Pq).hom := by
  let : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hqp : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex p X =
      SSet.const ((evalAtVertex p X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  have hqp' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex p' X =
      SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  have hloc_p := (letI := piY.cartSlice; hPointwise p hqp (hlim_pt p)).1
  have hloc_p' := (letI := piZ.cartSlice; hPointwise p' hqp' (hlim_pt p')).1
  exact evalFiberIso_sliceNaturality_of_parts hX P t D F hFD hD_eq f et het het_iso ef hef Pp Pq Pe
    _ _
    (truncationComparisonIso hqp (hlim_pt p) piY.hq piY.hlim
      (boundaryLastVertex (m + 1)) (cotensorEdgeAt p τ hqp) piY.τ hloc_p piY.hτ)
    (truncationComparisonIso hqp' (hlim_pt p') piZ.hq piZ.hlim
      (boundaryLastVertex (m + 1)) (cotensorEdgeAt p' τ hqp') piZ.τ hloc_p' piZ.hτ)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Total-map naturality of `fiberIso` from the `hEdge` property, factored out for fast checking. -/
private theorem fiberIso_naturality_of_edge
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)) :
      (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X)) _⦋0⦌}
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
    (hlim_pt : ∀ z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex z X))
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 1))) t)
    (D : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶
      (truncatedObjects 0 X : SSet.{u + 1}))
    (F : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶ nerve 𝒢)
    (hFD : F ≫ nerveMap U = D ≫ truncatedObjectsZeroToNerve X)
    (hD_eq : functionSpaceVertexEquiv _ X (D ≫ (truncatedObjects 0 X).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))
    (hPointwise : ∀ (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
      [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
        ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
      (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const _)
      (hlim' : IsLimitDiagram (q ≫ evalAtVertex z X)),
      letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
        preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
      letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := sphereEvaluationGrpObj hq' hlim'
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq').edge) ∧
      ∃ _ : GrpObj (HomotopyCategory.mk (sliceValueAt z t)),
        IsMonHom (homMk (cotensorEdgeAt z τ hq')) ∧
        ∃ h : (discreteObjectsInclusion X).obj (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X =
            (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
        ∀ {s' : X _⦋0⦌} {e' : Edge s'
            ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1)))}
          (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
          [P'.fibreFunctor.Monoidal]
          (θ : P.fibreFunctorAt z ≅
            mapHomotopyCategory (pointSliceMap (evalAtVertex z X) _) ⋙ P'.fibreFunctor),
          letI := (discreteObjectsInclusion X).monObjObj
            (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X
          letI := P'.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
          IsMonHom (M := (discreteObjectsInclusion X).obj
              (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
            (N := P'.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t)))
            (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)))
    (fiberIso : ∀ (p : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
      (piY : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
      (Pp : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
        (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
        (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge)),
      (discreteObjectsInclusion X).obj
        (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk p)))) ≅
        (slicePullbackFibreFunctor Pp).obj (HomotopyCategory.mk piY.t))
    (hEdge : ∀ (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
      (piY : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) z.val))
      (Pz : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) z.val))
        (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) z.val))
        (SSet.yonedaEquiv.symm (arrowVertexEdge z.val).edge)),
      letI : (simplicialOvercategory (SSet.const
        ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
        (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
      have hg_z : (evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1)) =
          (arrowEndpoint X 1).app (op ⦋0⦌) z.val := by
        dsimp only [eilenbergMacLaneTargetVertex]; rw [evalAtVertex_app_functionSpaceVertexEquiv]; rfl
      have hq_z : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X =
          SSet.const ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) := by
        rw [← Category.assoc, hq, SSet.const_comp]
      ∃ hFz : (discreteObjectsInclusion X).obj
          (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
            ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))) =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
        let piY' := castSphereHomotopyGroupData hg_z.symm piY
        have hloc : IsLocalizationMorphism (truncatedObjectProperty 0 _)
            (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq_z).edge) :=
          (letI := piY'.cartSlice; hPointwise z hq_z (hlim_pt z)).1
        let φ : HomotopyCategory.mk (sliceValueAt z t) ≅ HomotopyCategory.mk piY'.t :=
          truncationComparisonIso hq_z (hlim_pt z) piY'.hq piY'.hlim
            (boundaryLastVertex (m + 1)) (cotensorEdgeAt z τ hq_z) piY'.τ hloc piY'.hτ
        (fiberIso z piY Pz).hom ≫ homMk (Pz.edge piY.t) =
          eqToHom hFz ≫
          homMk ((P.edge t).map (evalAtVertex z X)) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex z X)
                (eilenbergMacLaneTargetVertex X (m + 1))) (op ⦋0⦌)) t).symm) ≫
          homotopyCategoryMap (simplicialOvercategoryProjection _) φ.hom ≫
          eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj hg_z.symm piY)))
    {p p' : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌}
    (α : HomotopyCategory.mk p ⟶ HomotopyCategory.mk p')
    (piY : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
    (piZ : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p'.val))
    (Pp : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge))
    (Pq : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p'.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p'.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p'.val).edge))
    {e : Edge ((arrowEndpoint X 1).app (op ⦋0⦌) p.val) ((arrowEndpoint X 1).app (op ⦋0⦌) p'.val)}
    (he : homMk e = (SSet.mapHomotopyCategory
      ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1)).map α)
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1)) :
    (fiberIso p piY Pp).hom ≫
      homMk (Pp.edge piY.t) ≫
      canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ =
    (discreteObjectsInclusion X).map
        (U.map ((nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory F).map α))) ≫
      (fiberIso p' piZ Pq).hom ≫
      homMk (Pq.edge piZ.t) := by
  let Z : SSet.{u + 1} := eilenbergMacLaneObjects X (m + 1)
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  let g : ((ihom Z).obj X) _⦋0⦌ := eilenbergMacLaneTargetVertex X (m + 1)
  have hg_eval (z : Z _⦋0⦌) :
      (evalAtVertex z X).app (op ⦋0⦌) g = (arrowEndpoint X 1).app (op ⦋0⦌) z.val := by
    dsimp only [g, eilenbergMacLaneTargetVertex]; rw [evalAtVertex_app_functionSpaceVertexEquiv]; rfl
  have hq_z (z : Z _⦋0⦌) :
      simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  let FD : Z ⟶ X := D ≫ (truncatedObjects 0 X).ι
  have hFunc_FD :
      mapHomotopyCategory F ⋙ (nerveHomotopyEquiv 𝒢).functor ⋙ U ⋙
          discreteObjectsInclusion X =
        mapHomotopyCategory FD := by
    have h1 := mapHomotopyCategory_comp_nerveHomotopyEquiv U F D hFD
    have h2 : mapHomotopyCategory D ⋙
        discreteObjectsInclusion X = mapHomotopyCategory FD :=
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp D (truncatedObjects 0 X).ι)).symm
    rw [← CategoryTheory.Functor.assoc, ← CategoryTheory.Functor.assoc,
      CategoryTheory.Functor.assoc (mapHomotopyCategory F), h1, h2]
  have hFD_map {a b : Z _⦋0⦌} (f : Edge a b) :
      (discreteObjectsInclusion X).map
          (U.map ((nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory F).map (homMk f)))) =
        eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
            K.obj (HomotopyCategory.mk a)) hFunc_FD) ≫
          homMk (f.map FD) ≫
        eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
            K.obj (HomotopyCategory.mk b)) hFunc_FD.symm) := by
    have key {K₁ K₂ : Z.HomotopyCategory ⥤ X.HomotopyCategory} (hK : K₁ = K₂)
        {x y : Z.HomotopyCategory} (u : x ⟶ y) :
        K₁.map u = eqToHom (congrArg (fun K ↦ K.obj x) hK) ≫ K₂.map u ≫
          eqToHom (congrArg (fun K ↦ K.obj y) hK.symm) := by
      subst hK
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact key hFunc_FD (homMk f)
  obtain ⟨hFp, hEdge_p⟩ := hEdge p piY Pp
  obtain ⟨hFp', hEdge_p'⟩ := hEdge p' piZ Pq
  obtain ⟨f, hf⟩ : ∃ f : Edge p p', homMk f = α := exists_edge_of_homotopyCategory_hom α
  let G_tgt : Z ⟶ X :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)) ≫
      pointedObjectsTarget X
  have hG_tgt : (functionSpaceVertexEquiv Z X).symm g = G_tgt :=
    Equiv.symm_apply_apply _ _
  let e_f : Edge ((arrowEndpoint X 1).app (op ⦋0⦌) p.val) ((arrowEndpoint X 1).app (op ⦋0⦌) p'.val) :=
    f.map G_tgt
  have he_f_eq : homMk e = homMk e_f := by rw [he, ← hf]; rfl
  have he_f_edge : e_f.edge = (f.map ((functionSpaceVertexEquiv Z X).symm g)).edge := by
    rw [hG_tgt]
  have hQ_f : simplicialJoinInr _ _ ≫ q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X =
      SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e_f) := by
    rw [← Category.assoc, hq, SSet.const_comp, pre_edge_app_eq_arrowVertexOfEdge,
      arrowVertexOfEdge_eq, arrowVertexOfEdge_eq, he_f_edge]
  have hQ_f' : simplicialJoinInr _ _ ≫ q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X =
      SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge
        (e_f.ofEq (hg_eval p).symm (hg_eval p').symm)) := by
    rw [hQ_f, arrowVertexOfEdge_eq, arrowVertexOfEdge_eq]; rfl
  have hlim_f0 : IsLimitDiagram ((q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X) ≫
      arrowEndpoint X 0) := by
    rw [Category.assoc, pre_edge_comp_arrowEndpoint f 0]; exact hlim_pt p
  have hlim_f1 : IsLimitDiagram ((q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X) ≫
      arrowEndpoint X 1) := by
    rw [Category.assoc, pre_edge_comp_arrowEndpoint f 1]; exact hlim_pt p'
  let piY' := castSphereHomotopyGroupData (hg_eval p).symm piY
  let piZ' := castSphereHomotopyGroupData (hg_eval p').symm piZ
  have hloc_p : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (cotensorEdgeAt p τ (hq_z p)).edge) :=
    (letI := piY'.cartSlice; hPointwise p (hq_z p) (hlim_pt p)).1
  have hloc_p' : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (cotensorEdgeAt p' τ (hq_z p')).edge) :=
    (letI := piZ'.cartSlice; hPointwise p' (hq_z p') (hlim_pt p')).1
  have hTot_cast := canonicalSphereHomotopyGroupTotalMap_castBase hX (hg_eval p).symm (hg_eval p').symm
    piY piZ hQ_f hQ_f' hlim_f0 hlim_f1
  have hTot_fam := family_eval_totalMap hX hq τ f (hlim_pt p) (hlim_pt p')
    (hq_z p) (hq_z p') hloc_p hloc_p' piY' piZ'
    (e_f.ofEq (hg_eval p).symm (hg_eval p').symm) he_f_edge hQ_f' hlim_f0 hlim_f1
  have hTot_eq :
      canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ =
        eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj (hg_eval p).symm piY)).symm ≫
        canonicalSphereHomotopyGroupTotalMap hX piY' piZ' hQ_f' hlim_f0 hlim_f1 ≫
        eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj (hg_eval p').symm piZ)) := by
    rw [canonicalSphereHomotopyGroupTotalMap_eq_of_homMk_eq hX he_f_eq piY piZ
      hQ hlim₀ hlim₁ hQ_f hlim_f0 hlim_f1, hTot_cast]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  rw [hTot_eq, hTot_fam, ← Category.assoc _ (homMk (Pp.edge piY.t)), hEdge_p, hEdge_p']
  obtain ⟨ηEval, hη⟩ := exists_natTrans_evalAtVertex (C := X) f
  let Ft : Z ⟶ X := (functionSpaceVertexEquiv Z X).symm
    ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t)
  have hη_D := hη FD ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) hD_eq
  have hη_t := hη Ft ((simplicialOvercategoryProjection _).app (op ⦋0⦌) t) (Equiv.apply_symm_apply _ _)
  have hNat_P : homMk ((P.edge t).map (evalAtVertex p X)) ≫ ηEval.app (HomotopyCategory.mk _) =
      ηEval.app (HomotopyCategory.mk _) ≫ homMk ((P.edge t).map (evalAtVertex p' X)) :=
    ηEval.naturality (homMk (P.edge t))
  rw [hη_D, hη_t] at hNat_P
  have hCancel_p :
      homotopyCategoryMap
          (simplicialOvercategoryProjection (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g)))
          (truncationComparisonIso (hq_z p) (hlim_pt p) piY'.hq piY'.hlim
            (boundaryLastVertex (m + 1)) (cotensorEdgeAt p τ (hq_z p)) piY'.τ
            hloc_p piY'.hτ).hom ≫
        homotopyCategoryMap
          (simplicialOvercategoryProjection (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g)))
          (truncationComparisonIso (hq_z p) (hlim_pt p) piY'.hq piY'.hlim
            (boundaryLastVertex (m + 1)) (cotensorEdgeAt p τ (hq_z p)) piY'.τ
            hloc_p piY'.hτ).inv = 𝟙 _ := by
    rw [← homotopyCategoryMap_comp, Iso.hom_inv_id]
    exact CategoryTheory.Functor.map_id _ _
  rw [← hf, hFD_map f]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% hCancel_p, eqToHom_trans_assoc]
  have hNat_P' :
      eqToHom hFp ≫
        homMk ((P.edge t).map (evalAtVertex p X)) ≫
        eqToHom (congrArg HomotopyCategory.mk (show Ft.app (op ⦋0⦌) p =
            (evalAtVertex p X).app (op ⦋0⦌)
              ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t) by
          dsimp only [Ft]
          rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]).symm) ≫
        homMk (f.map Ft) ≫
        eqToHom (congrArg HomotopyCategory.mk (show Ft.app (op ⦋0⦌) p' =
            (evalAtVertex p' X).app (op ⦋0⦌)
              ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t) by
          dsimp only [Ft]
          rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply])) =
      eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
          K.obj (HomotopyCategory.mk p)) hFunc_FD) ≫
        homMk (f.map FD) ≫
        eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
          K.obj (HomotopyCategory.mk p')) hFunc_FD.symm) ≫
        eqToHom hFp' ≫
        homMk ((P.edge t).map (evalAtVertex p' X)) := by
    have hClean {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : X.HomotopyCategory}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
        {ab : a₂ ⟶ b₂} {bd : b₁ ⟶ d₁} {ac : a₁ ⟶ c₁} {cd : c₂ ⟶ d₂}
        (h : ab ≫ eqToHom hb.symm ≫ bd ≫ eqToHom hd =
          (eqToHom ha.symm ≫ ac ≫ eqToHom hc) ≫ cd) :
        eqToHom ha ≫ ab ≫ eqToHom hb.symm ≫ bd ≫ eqToHom hd =
          ac ≫ eqToHom hc ≫ cd := by
      subst ha hb hc hd
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
    have hMain := hClean
      (show (mapHomotopyCategory FD).obj (HomotopyCategory.mk p) =
          (P.fibreFunctorAt p).obj (HomotopyCategory.mk t) from
        congrArg HomotopyCategory.mk ((evalAtVertex_app_functionSpaceVertexEquiv FD p).symm.trans
          (congrArg ((evalAtVertex p X).app (op ⦋0⦌)) hD_eq)))
      (show (mapHomotopyCategory Ft).obj (HomotopyCategory.mk p) =
          HomotopyCategory.mk ((evalAtVertex p X).app (op ⦋0⦌)
            ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t)) from
        congrArg HomotopyCategory.mk ((evalAtVertex_app_functionSpaceVertexEquiv Ft p).symm.trans
          (congrArg ((evalAtVertex p X).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _))))
      (show (mapHomotopyCategory FD).obj (HomotopyCategory.mk p') =
          (P.fibreFunctorAt p').obj (HomotopyCategory.mk t) from
        congrArg HomotopyCategory.mk ((evalAtVertex_app_functionSpaceVertexEquiv FD p').symm.trans
          (congrArg ((evalAtVertex p' X).app (op ⦋0⦌)) hD_eq)))
      (show (mapHomotopyCategory Ft).obj (HomotopyCategory.mk p') =
          HomotopyCategory.mk ((evalAtVertex p' X).app (op ⦋0⦌)
            ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t)) from
        congrArg HomotopyCategory.mk ((evalAtVertex_app_functionSpaceVertexEquiv Ft p').symm.trans
          (congrArg ((evalAtVertex p' X).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _))))
      (by convert hNat_P using 1)
    have hPrem := congrArg (eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
        K.obj (HomotopyCategory.mk p)) hFunc_FD) ≫ ·) hMain
    simpa only [Category.assoc, eqToHom_trans_assoc] using hPrem
  have hTail := congrArg (· ≫
    eqToHom (congrArg HomotopyCategory.mk (by
      change (evalAtVertex p' X).app (op ⦋0⦌)
          ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t) =
        (simplicialOvercategoryProjection (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g))).app
          (op ⦋0⦌) (sliceValueAt p' t)
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex p' X) g) (op ⦋0⦌)) t).symm)) ≫
    homotopyCategoryMap
        (simplicialOvercategoryProjection (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g)))
        (truncationComparisonIso (hq_z p') (hlim_pt p') piZ'.hq piZ'.hlim
          (boundaryLastVertex (m + 1)) (cotensorEdgeAt p' τ (hq_z p')) piZ'.τ
          hloc_p' piZ'.hτ).hom ≫
    eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj (hg_eval p').symm piZ)))
    hNat_P'
  simpa only [Category.assoc, eqToHom_trans_assoc] using hTail

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Unified constructor of `EMSliceNaturalData` from the natural homotopy-group equivalence data
produced by `exists_homotopyGroupFunctor_grp_natural` (`m = 0`) or
`exists_homotopyGroupFunctor_commGrp_natural` (`m ≥ 1`). -/
private def emSliceNaturalDataOfNatural
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)) :
      (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X)) _⦋0⦌}
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
    (hlim_pt : ∀ z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex z X))
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 1))) t)
    (D : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶
      (truncatedObjects 0 X : SSet.{u + 1}))
    (F : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶ nerve 𝒢)
    (hFD : F ≫ nerveMap U = D ≫ truncatedObjectsZeroToNerve X)
    (hD_eq : functionSpaceVertexEquiv _ X (D ≫ (truncatedObjects 0 X).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))
    (hEquiv : SimplicialMap.IsCategoricalEquivalence F)
    (hPointwise : ∀ (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
      [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
        ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
      (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const _)
      (hlim' : IsLimitDiagram (q ≫ evalAtVertex z X)),
      letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
        preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
      letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := sphereEvaluationGrpObj hq' hlim'
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq').edge) ∧
      ∃ _ : GrpObj (HomotopyCategory.mk (sliceValueAt z t)),
        IsMonHom (homMk (cotensorEdgeAt z τ hq')) ∧
        ∃ h : (discreteObjectsInclusion X).obj (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X =
            (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
        ∀ {s' : X _⦋0⦌} {e' : Edge s'
            ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1)))}
          (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
          [P'.fibreFunctor.Monoidal]
          (θ : P.fibreFunctorAt z ≅
            mapHomotopyCategory (pointSliceMap (evalAtVertex z X) _) ⋙ P'.fibreFunctor),
          letI := (discreteObjectsInclusion X).monObjObj
            (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X
          letI := P'.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
          IsMonHom (M := (discreteObjectsInclusion X).obj
              (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
            (N := P'.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t)))
            (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t))) :
    EMSliceNaturalData hX m 𝒢 U toGrp htogrp := by
  let Z : SSet.{u + 1} := eilenbergMacLaneObjects X (m + 1)
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  let L := basePointEdge (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))
  let s : ((ihom Z).obj X) _⦋0⦌ :=
    (functionSpaceVertexEquiv Z X)
      (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)) ≫
        (pointedObjects X).ι ≫ arrowEndpoint X 0)
  let g : ((ihom Z).obj X) _⦋0⦌ := eilenbergMacLaneTargetVertex X (m + 1)
  have hs_eval (z : Z _⦋0⦌) :
      (evalAtVertex z X).app (op ⦋0⦌) s = (arrowEndpoint X 0).app (op ⦋0⦌) z.val := by
    dsimp only [s]; rw [evalAtVertex_app_functionSpaceVertexEquiv]; rfl
  have hg_eval (z : Z _⦋0⦌) :
      (evalAtVertex z X).app (op ⦋0⦌) g = (arrowEndpoint X 1).app (op ⦋0⦌) z.val := by
    dsimp only [g, eilenbergMacLaneTargetVertex]; rw [evalAtVertex_app_functionSpaceVertexEquiv]; rfl
  have hq_z (z : Z _⦋0⦌) :
      simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  have hEdge_z (z : Z _⦋0⦌) :
      (L.map (evalAtVertex z X)).edge = (arrowVertexEdge z.val).edge :=
    map_basePointEdge_edge (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 1))) z
  have hCastObj {z : Z _⦋0⦌} {sz gz : X _⦋0⦌}
      (hs' : (evalAtVertex z X).app (op ⦋0⦌) s = sz)
      (hg' : (evalAtVertex z X).app (op ⦋0⦌) g = gz)
      (uz : Edge sz gz) (hu' : (L.map (evalAtVertex z X)).edge = uz.edge)
      (piY : SphereHomotopyGroupData hX m gz)
      (Pz : SlicePullback (SSet.const sz) (SSet.const gz) (SSet.yonedaEquiv.symm uz.edge)) :
      (slicePullbackFibreFunctor (castSlicePullback hs' hg' hu' Pz)).obj
          (HomotopyCategory.mk (castSphereHomotopyGroupData hg'.symm piY).t) =
        (slicePullbackFibreFunctor Pz).obj (HomotopyCategory.mk piY.t) := by
    subst hs' hg'
    cases Edge.ext hu'
    rfl
  let castFib (z : Z _⦋0⦌)
      (piY : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) z.val))
      (Pz : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) z.val))
        (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) z.val))
        (SSet.yonedaEquiv.symm (arrowVertexEdge z.val).edge)) :
      (discreteObjectsInclusion X).obj
          (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
            ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))) ≅
        (slicePullbackFibreFunctor Pz).obj (HomotopyCategory.mk piY.t) :=
    evalFiberIso hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise z
        (castSphereHomotopyGroupData (hg_eval z).symm piY)
        (castSlicePullback (hs_eval z) (hg_eval z) (hEdge_z z) Pz) ≪≫
      eqToIso (hCastObj (hs_eval z) (hg_eval z) (arrowVertexEdge z.val) (hEdge_z z) piY Pz)
  have hCastFib_mon (z : Z _⦋0⦌)
      (piY : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) z.val))
      (Pz : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) z.val))
        (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) z.val))
        (SSet.yonedaEquiv.symm (arrowVertexEdge z.val).edge)) :
      letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
        preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
      letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := piY.cartSlice
      letI := piY.grpObj
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pz) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX
          (pointedObjects_source_isFinal ⟨z.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ z.property⟩) Pz
      letI : (slicePullbackFibreFunctor Pz).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI : MonObj ((slicePullbackFibreFunctor Pz).obj (HomotopyCategory.mk piY.t)) :=
        (slicePullbackFibreFunctor Pz).monObjObj (HomotopyCategory.mk piY.t)
      let Gp : Grp (discreteObjectsCategory X) :=
        toGrp.obj ((nerveHomotopyEquiv 𝒢).functor.obj
          ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))
      letI : MonObj ((discreteObjectsInclusion X).obj Gp.X) :=
        (discreteObjectsInclusion X).monObjObj Gp.X
      IsMonHom (eqToHom (congrArg (discreteObjectsInclusion X).obj
          (show Gp.X = U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
            ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z))) from
            Functor.congr_obj htogrp ((nerveHomotopyEquiv 𝒢).functor.obj
              ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z))))) ≫
        (castFib z piY Pz).hom) := by
    have key : ∀ {sz gz : X _⦋0⦌}
        (hs' : (evalAtVertex z X).app (op ⦋0⦌) s = sz)
        (hg' : (evalAtVertex z X).app (op ⦋0⦌) g = gz)
        (hfin : IsFinal X sz)
        (uz : Edge sz gz) (hu' : (L.map (evalAtVertex z X)).edge = uz.edge)
        (piY : SphereHomotopyGroupData hX m gz)
        (Pz : SlicePullback (SSet.const sz) (SSet.const gz) (SSet.yonedaEquiv.symm uz.edge)),
        letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
          preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
        letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
        letI := piY.cartSlice
        letI := piY.grpObj
        letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pz) :=
          preservesFiniteProducts_slicePullbackFibreFunctor hX hfin Pz
        letI : (slicePullbackFibreFunctor Pz).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
        letI : MonObj ((slicePullbackFibreFunctor Pz).obj (HomotopyCategory.mk piY.t)) :=
          (slicePullbackFibreFunctor Pz).monObjObj (HomotopyCategory.mk piY.t)
        let Gp : Grp (discreteObjectsCategory X) :=
          toGrp.obj ((nerveHomotopyEquiv 𝒢).functor.obj
            ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))
        letI : MonObj ((discreteObjectsInclusion X).obj Gp.X) :=
          (discreteObjectsInclusion X).monObjObj Gp.X
        IsMonHom (eqToHom (congrArg (discreteObjectsInclusion X).obj
            (show Gp.X = U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
              ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z))) from
              Functor.congr_obj htogrp ((nerveHomotopyEquiv 𝒢).functor.obj
                ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z))))) ≫
          (evalFiberIso hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise z
            (castSphereHomotopyGroupData hg'.symm piY) (castSlicePullback hs' hg' hu' Pz) ≪≫
            eqToIso (hCastObj hs' hg' uz hu' piY Pz)).hom) := by
      intro sz gz hs' hg' hfin uz hu' piY Pz
      subst hs' hg'
      cases Edge.ext hu'
      simpa only [castSlicePullback, castSphereHomotopyGroupData, Iso.trans_hom, eqToIso_refl,
        Iso.refl_hom, Category.comp_id] using
        evalFiberIso_isMonHom hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise z piY Pz hfin
    exact key (hs_eval z) (hg_eval z)
      (pointedObjects_source_isFinal ⟨z.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ z.property⟩)
      (arrowVertexEdge z.val) (hEdge_z z) piY Pz
  have hCastFib_edge (z : Z _⦋0⦌)
      (piY : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) z.val))
      (Pz : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) z.val))
        (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) z.val))
        (SSet.yonedaEquiv.symm (arrowVertexEdge z.val).edge)) :
      letI : (simplicialOvercategory (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g) :
        (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
      ∃ hFz : (discreteObjectsInclusion X).obj
          (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
            ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))) =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
        let piY' := castSphereHomotopyGroupData (hg_eval z).symm piY
        have hloc : IsLocalizationMorphism (truncatedObjectProperty 0 _)
            (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ (hq_z z)).edge) :=
          (letI := piY'.cartSlice; hPointwise z (hq_z z) (hlim_pt z)).1
        let φ : HomotopyCategory.mk (sliceValueAt z t) ≅ HomotopyCategory.mk piY'.t :=
          truncationComparisonIso (hq_z z) (hlim_pt z) piY'.hq piY'.hlim
            (boundaryLastVertex (m + 1)) (cotensorEdgeAt z τ (hq_z z)) piY'.τ hloc piY'.hτ
        (castFib z piY Pz).hom ≫ homMk (Pz.edge piY.t) =
          eqToHom hFz ≫
          homMk ((P.edge t).map (evalAtVertex z X)) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex z X) g) (op ⦋0⦌)) t).symm) ≫
          homotopyCategoryMap (simplicialOvercategoryProjection _) φ.hom ≫
          eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj (hg_eval z).symm piY)) := by
    have key : ∀ {sz gz : X _⦋0⦌}
        (hs' : (evalAtVertex z X).app (op ⦋0⦌) s = sz)
        (hg' : (evalAtVertex z X).app (op ⦋0⦌) g = gz)
        (uz : Edge sz gz) (hu' : (L.map (evalAtVertex z X)).edge = uz.edge)
        (piY : SphereHomotopyGroupData hX m gz)
        (Pz : SlicePullback (SSet.const sz) (SSet.const gz) (SSet.yonedaEquiv.symm uz.edge)),
        letI : (simplicialOvercategory (SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
        ∃ hFz : (discreteObjectsInclusion X).obj
            (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
              ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))) =
            (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
          let piY' := castSphereHomotopyGroupData hg'.symm piY
          have hloc : IsLocalizationMorphism (truncatedObjectProperty 0 _)
              (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ (hq_z z)).edge) :=
            (letI := piY'.cartSlice; hPointwise z (hq_z z) (hlim_pt z)).1
          let φ : HomotopyCategory.mk (sliceValueAt z t) ≅ HomotopyCategory.mk piY'.t :=
            truncationComparisonIso (hq_z z) (hlim_pt z) piY'.hq piY'.hlim
              (boundaryLastVertex (m + 1)) (cotensorEdgeAt z τ (hq_z z)) piY'.τ hloc piY'.hτ
          (evalFiberIso hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise z
              piY' (castSlicePullback hs' hg' hu' Pz) ≪≫
              eqToIso (hCastObj hs' hg' uz hu' piY Pz)).hom ≫ homMk (Pz.edge piY.t) =
            eqToHom hFz ≫
            homMk ((P.edge t).map (evalAtVertex z X)) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (ConcreteCategory.congr_hom
                (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex z X) g) (op ⦋0⦌)) t).symm) ≫
            homotopyCategoryMap (simplicialOvercategoryProjection _) φ.hom ≫
            eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj hg'.symm piY)) := by
      intro sz gz hs' hg' uz hu' piY Pz
      subst hs' hg'
      cases Edge.ext hu'
      obtain ⟨hFz, hEdge⟩ := evalFiberIso_edge hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise z piY Pz
      refine ⟨hFz, ?_⟩
      simpa only [castSlicePullback, castSphereHomotopyGroupData, castSphereHomotopyGroupData_proj,
        Iso.trans_hom, eqToIso_refl, Iso.refl_hom, eqToHom_refl, Category.comp_id] using hEdge
    exact key (hs_eval z) (hg_eval z) (arrowVertexEdge z.val) (hEdge_z z) piY Pz
  let em : PureProp72212Input hX m 𝒢 U toGrp htogrp :=
    { F := F
      isEquiv := hEquiv
      fiberIso := castFib
      fiberIso_isMonHom := hCastFib_mon
      fiberIso_naturality := fun {p p'} α piY piZ Pp Pq {e} he {Q} hQ hlim₀ hlim₁ ↦
        fiberIso_naturality_of_edge hX m 𝒢 U toGrp P hq hlim_pt τ D F hFD hD_eq hPointwise
          castFib hCastFib_edge α piY piZ Pp Pq he hQ hlim₀ hlim₁ }
  refine ⟨em, fun {p p'} f piY piZ Pp Pq Pe ↦ ?_⟩
  have hsp := hs_eval p; have hgp := hg_eval p
  have hsp' := hs_eval p'; have hgp' := hg_eval p'
  have hup := hEdge_z p; have huq := hEdge_z p'
  have hfin_p := pointedObjects_source_isFinal ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ p.property⟩
  have hfin_p' := pointedObjects_source_isFinal ⟨p'.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ p'.property⟩
  let e_t : Edge ((arrowEndpoint X 0).app (op ⦋0⦌) p.val) ((arrowEndpoint X 0).app (op ⦋0⦌) p'.val) :=
    f.map ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 0)
  let e_f : Edge ((arrowEndpoint X 1).app (op ⦋0⦌) p.val) ((arrowEndpoint X 1).app (op ⦋0⦌) p'.val) :=
    f.map ((eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1)
  have he_t_iso : IsIso (homMk e_t) := by
    obtain ⟨htp⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hfin_p)).isTerminal_homotopyCategory
    obtain ⟨htp'⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hfin_p')).isTerminal_homotopyCategory
    exact ⟨⟨htp.from _, htp.hom_ext _ _, htp'.hom_ext _ _⟩⟩
  have he_t_edge : e_t.edge = (f.map ((functionSpaceVertexEquiv Z X).symm s)).edge := by
    have h : (functionSpaceVertexEquiv Z X).symm s =
        (eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 0 :=
      Equiv.symm_apply_apply _ _
    rw [h]
  have he_f_edge : e_f.edge = (f.map ((functionSpaceVertexEquiv Z X).symm g)).edge := by
    have h : (functionSpaceVertexEquiv Z X).symm g =
        (eilenbergMacLaneObjects X (m + 1)).ι ≫ arrowEndpoint X 1 :=
      Equiv.symm_apply_apply _ _
    rw [h]
  have key : ∀ {sp0 gp0 sp1 gp1 : X _⦋0⦌}
      (hs0 : (evalAtVertex p X).app (op ⦋0⦌) s = sp0)
      (hg0 : (evalAtVertex p X).app (op ⦋0⦌) g = gp0)
      (hs1 : (evalAtVertex p' X).app (op ⦋0⦌) s = sp1)
      (hg1 : (evalAtVertex p' X).app (op ⦋0⦌) g = gp1)
      (up0 : Edge sp0 gp0) (hup0 : (L.map (evalAtVertex p X)).edge = up0.edge)
      (uq0 : Edge sp1 gp1) (huq0 : (L.map (evalAtVertex p' X)).edge = uq0.edge)
      (et : Edge sp0 sp1) (het : et.edge = (f.map ((functionSpaceVertexEquiv Z X).symm s)).edge)
      (het_iso : IsIso (homMk et))
      (ef : Edge gp0 gp1) (hef : ef.edge = (f.map ((functionSpaceVertexEquiv Z X).symm g)).edge)
      (piY_ : SphereHomotopyGroupData hX m gp0)
      (piZ_ : SphereHomotopyGroupData hX m gp1)
      (Pp_ : SlicePullback (SSet.const sp0) (SSet.const gp0) (SSet.yonedaEquiv.symm up0.edge))
      (Pq_ : SlicePullback (SSet.const sp1) (SSet.const gp1) (SSet.yonedaEquiv.symm uq0.edge))
      (Pe_ : SlicePullback (SSet.const gp0) (SSet.const gp1) (SSet.yonedaEquiv.symm ef.edge)),
      letI : (simplicialOvercategory (SSet.const gp0 : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      ∃ (φ_f : HomotopyCategory.mk piY_.t ⟶ HomotopyCategory.mk (Pe_.functor.app (op ⦋0⦌) piZ_.t))
        (θ_f : SSet.mapHomotopyCategory Pe_.functor ⋙ slicePullbackFibreFunctor Pp_ ≅
          slicePullbackFibreFunctor Pq_),
        (evalFiberIso hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise p
          (castSphereHomotopyGroupData hg0.symm piY_) (castSlicePullback hs0 hg0 hup0 Pp_) ≪≫
          eqToIso (hCastObj hs0 hg0 up0 hup0 piY_ Pp_)).hom ≫
        (slicePullbackFibreFunctor Pp_).map φ_f ≫ θ_f.hom.app (HomotopyCategory.mk piZ_.t) =
        (discreteObjectsInclusion X).map
          (U.map ((nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory F).map (homMk f)))) ≫
        (evalFiberIso hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise p'
          (castSphereHomotopyGroupData hg1.symm piZ_) (castSlicePullback hs1 hg1 huq0 Pq_) ≪≫
          eqToIso (hCastObj hs1 hg1 uq0 huq0 piZ_ Pq_)).hom := by
    intro sp0 gp0 sp1 gp1 hs0 hg0 hs1 hg1 up0 hup0 uq0 huq0 et het het_iso ef hef piY_ piZ_ Pp_ Pq_ Pe_
    subst hs0 hg0 hs1 hg1
    cases Edge.ext hup0; cases Edge.ext huq0
    simpa only [castSlicePullback, castSphereHomotopyGroupData, Iso.trans_hom, eqToIso_refl,
      Iso.refl_hom, Category.comp_id] using
      evalFiberIso_sliceNaturality hX m 𝒢 U toGrp htogrp P hq hlim_pt τ D F hFD hD_eq hPointwise
        f et het het_iso ef hef piY_ piZ_ Pp_ Pq_ Pe_
  exact key hsp hgp hsp' hgp' (arrowVertexEdge p.val) hup (arrowVertexEdge p'.val) huq
    e_t he_t_edge he_t_iso e_f he_f_edge piY piZ Pp Pq Pe

/-- **Unconditional slice-natural EM data for `n = 1` (`𝒢 = Grp(Disc(X))`).** -/
theorem nonempty_emSliceNaturalData_grp (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] :
    Nonempty (EMSliceNaturalData hX 0 (Grp (discreteObjectsCategory X))
      (Grp.forget (discreteObjectsCategory X)) (𝟭 _) rfl) := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let Z : SSet.{u + 1} := eilenbergMacLaneObjects X 1
  let g := eilenbergMacLaneTargetVertex X 1
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroupFamily 1 (boundaryLastVertex 1) g
  obtain ⟨P⟩ := nonempty_slicePullback
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor
      hX.connectivityAmbient.isCartesianFibration Z)
    (basePointEdge (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) 1)))
  obtain ⟨q, hq, hlim, hlim_pt⟩ := exists_pointwiseLimitDiagram
    (SSet.const g : (∂Δ[2] : SSet.{u + 1}) ⟶ (ihom Z).obj X) fun z ↦
    hX.connectivityAmbient.exists_isLimitDiagram (∂Δ[2] : SSet.{u + 1})
      (SSet.const g ≫ evalAtVertex z X)
  obtain ⟨τ, L, D, F, hLb, -, hD, hFD, -, hEquiv, hPt⟩ :=
    hX.exists_homotopyGroupFunctor_grp_natural hb P hq hlim
  have hD_eq : functionSpaceVertexEquiv Z X (D ≫ (truncatedObjects 0 X).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t) := by
    rw [hD, ← (P.arrow b).tgt_eq, ← hLb, (basePointEdge L).tgt_eq]
  exact ⟨emSliceNaturalDataOfNatural hX 0 (Grp (discreteObjectsCategory X))
    (Grp.forget (discreteObjectsCategory X)) (𝟭 _) rfl P hq hlim_pt τ D F hFD hD_eq hEquiv
    fun z _ hq' hlim' ↦ by
      obtain ⟨hloc, G, hG, -, -, hFz, hMon⟩ := hPt z hq' hlim'
      exact ⟨hloc, G, hG, hFz, hMon⟩⟩

/-- **Unconditional slice-natural EM data for `n = m + 2 ≥ 2` (`𝒢 = CommGrp(Disc(X))`).** -/
theorem nonempty_emSliceNaturalData_commGrp (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)] (m : ℕ) :
    Nonempty (EMSliceNaturalData hX (m + 1) (CommGrp (discreteObjectsCategory X))
      (CommGrp.forget (discreteObjectsCategory X))
      (CommGrp.forget₂Grp (discreteObjectsCategory X)) rfl) := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let Z : SSet.{u + 1} := eilenbergMacLaneObjects X (m + 2)
  let g := eilenbergMacLaneTargetVertex X (m + 2)
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroupFamily (m + 2) (boundaryLastVertex (m + 2)) g
  obtain ⟨P⟩ := nonempty_slicePullback
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor
      hX.connectivityAmbient.isCartesianFibration Z)
    (basePointEdge (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 2))))
  obtain ⟨q, hq, hlim, hlim_pt⟩ := exists_pointwiseLimitDiagram
    (SSet.const g : (∂Δ[m + 3] : SSet.{u + 1}) ⟶ (ihom Z).obj X) fun z ↦
    hX.connectivityAmbient.exists_isLimitDiagram (∂Δ[m + 3] : SSet.{u + 1})
      (SSet.const g ≫ evalAtVertex z X)
  obtain ⟨τ, L, D, F, hLb, -, hD, hFD, -, hEquiv, hPt⟩ :=
    hX.exists_homotopyGroupFunctor_commGrp_natural hb P hq hlim
  have hD_eq : functionSpaceVertexEquiv Z X (D ≫ (truncatedObjects 0 X).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t) := by
    rw [hD, ← (P.arrow b).tgt_eq, ← hLb, (basePointEdge L).tgt_eq]
  exact ⟨emSliceNaturalDataOfNatural hX (m + 1) (CommGrp (discreteObjectsCategory X))
    (CommGrp.forget (discreteObjectsCategory X))
    (CommGrp.forget₂Grp (discreteObjectsCategory X)) rfl P hq hlim_pt τ D F hFD hD_eq hEquiv
    fun z _ hq' hlim' ↦ by
      obtain ⟨hloc, G, hG, -, -, hFz, hMon⟩ := hPt z hq' hlim'
      exact ⟨hloc, G, hG, hFz, hMon⟩⟩

end SliceNaturalityOfFiberIso

end

end HigherToposTheory.BandedGerbeSliceDescent
