module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.LeftExactFilteredColimits

import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.LocalizationMorphismColimits
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.InfinityToposConnectiveTruncatedFactorization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.SmallColimitsLeftExact
import HigherToposTheory.Chapter7.ToposFilteredColimits
import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter5.FunctorFactorizationSystem
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter7.FunctorFilteredColimits

/-!
# Truncation of the arrows of an ∞-topos

Let `X` be an ∞-topos and let `n ≥ -2` be an integer. The factorization system of the
`(n + 1)`-connective and the `n`-truncated morphisms gives a left adjoint `L` of the inclusion of
the full subcategory of `Fun(Δ¹, X)` on the `n`-truncated morphisms. For `f = p ∘ i` with `i`
`(n + 1)`-connective and `p` `n`-truncated, `L f` is `p`. We show two properties of `L`, which are
used in the proof of [HTT Lemma 6.5.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=685).

* As an endofunctor of `Fun(Δ¹, X)`, `L` commutes with small filtered colimits.
* A morphism `f` of `X` is `(n + 1)`-connective if and only if `L f` is an equivalence of `X`.

The first property holds because `n`-truncated morphisms are stable under small filtered colimits in
`Fun(Δ¹, X)`. The source gets a weaker form, for sufficiently filtered colimits in a presentable
∞-category, from HTT Lemma 6.5.2.5. In an ∞-topos filtered colimits are left exact, and a left exact
functor preserves `n`-truncated morphisms; here it is applied to the colimit functor.

## Main results

* `FunctorFilteredColimits.LeftExactColimit.colimitConeApex_mem_truncatedEdges`: if the colimit
  functor of shape `I` of an ∞-category `C` is left exact, then `n`-truncated morphisms are stable
  under colimits of shape `I` in `Fun(Δ¹, C)`.
* `IsInfinityTopos.colimitConeApex_mem_truncatedEdges`: the case of an ∞-topos.
* `IsInfinityTopos.exists_truncatedArrowReflector`: the functor `L` and its two properties.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

namespace FunctorFilteredColimits

/-- **Truncated morphisms and left exact colimits.** Suppose that `C` has finite limits and that
colimits of shape `I` in `C` exist and are left exact. Let `q` be a colimit diagram of shape `I` in
`Fun(Δ¹, C)`. If the morphisms of the diagram are `k`-truncated, then so is the colimit. -/
theorem LeftExactColimit.colimitConeApex_mem_truncatedEdges {I C : SSet.{u}} [C.Quasicategory]
    (L : LeftExactColimit I C) (hC : AdmitsFiniteColimits C.op) {k : ℤ} (hk : -2 ≤ k)
    {q : simplicialRightCone I ⟶ (ihom (Δ[1] : SSet.{u})).obj C} (hq : IsColimitDiagram q)
    (h : ∀ x : I _⦋0⦌, edgeOfArrowVertex
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) x) ∈ truncatedEdges C k) :
    edgeOfArrowVertex (colimitConeApex q) ∈ truncatedEdges C k := by
  let : ((ihom I).obj C).Quasicategory := functorSimplicialSet_quasicategory I C
  let : (functorSimplicialSet I C).Quasicategory := functorSimplicialSet_quasicategory I C
  have hv (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
      (functionSpaceVertexEquiv _ C).symm v = edgeOfArrowVertex v := by
    rw [Equiv.symm_apply_eq, ← arrowVertex_eq_vertexEquiv, arrowVertex_edgeOfArrowVertex]
  have hq' := (isColimitDiagram_functorSimplicialSet_iff q fun s ↦
    L.exists_isColimitDiagram ((simplicialRightConeDiagram.app I ≫ q) ≫ evalAtVertex s C)).1 hq
  let t := transposeFamily (simplicialRightConeDiagram.app I ≫ q)
  have hev (x : I _⦋0⦌) : t ≫ evalAtVertex x C = edgeOfArrowVertex
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) x) :=
    (transposeFamily_apply _ x).trans (hv _)
  have hm (x : I _⦋0⦌) {a b : ((ihom I).obj C) _⦋0⦌} (f : Edge a b) :
      SSet.yonedaEquiv.symm (f.map (evalAtVertex x C)).edge =
        SSet.yonedaEquiv.symm f.edge ≫ evalAtVertex x C := by
    rw [SSet.yonedaEquiv_symm_comp, Edge.map_edge]
  have ht : IsTruncatedMorphism k (Edge.mk' (SSet.yonedaEquiv t)) := by
    refine isTruncatedMorphism_of_forall_map (F := fun x : I _⦋0⦌ ↦ evalAtVertex x C)
      (fun p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        (admitsFiniteLimits_functor I C hC) _ p) (fun x ↦ ?_) (fun a b f hf ↦ ?_) hk fun x ↦ ?_
    · exact (isLeftExact_iff_preservesFiniteLimitDiagrams
        (admitsFiniteLimits_functor I C hC) _).2 fun _ _ p hp ↦
          (isFiniteLimitDiagram_functor_iff hC p).1 hp x
    · have h' := (isEquivalenceEdge_iff_evalVertex (SSet.yonedaEquiv.symm f.edge)).2 fun x ↦
        isIso_homMk_of_edge_eq _ _ ((Equiv.symm_apply_eq _).1 (hm x f)) (hf x)
      exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _) h'
    · refine (isTruncatedMorphism_iff_of_edge ?_).2 (h x)
      rw [← hev, Edge.mk'_edge, SSet.yonedaEquiv_comp, Edge.map_edge, Edge.mk'_edge]
  have ht' := L.leftExact.isTruncatedMorphism_map (fun _ _ p ↦
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 (admitsFiniteLimits_functor I C hC) _ p)
    k _ ht
  refine (isTruncatedMorphism_iff_of_areHomotopic ?_).2 ht'
  have H := areHomotopic_apex_transpose L.restrict_chooseCone q hq'
  have he : SSet.yonedaEquiv.symm ((Edge.mk' (SSet.yonedaEquiv t)).map
      (colimitFunctorFromSection L.chooseCone)).edge =
        t ≫ colimitFunctorFromSection L.chooseCone := by
    refine (Equiv.symm_apply_eq _).2 ?_
    exact (SSet.yonedaEquiv_comp t (colimitFunctorFromSection L.chooseCone)).symm
  have he' : SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv (edgeOfArrowVertex
      (colimitConeApex q)))).edge = (functionSpaceVertexEquiv _ C).symm (colimitConeApex q) :=
    (Equiv.symm_apply_apply _ _).trans (hv _).symm
  exact (congrArg₂ AreHomotopic he' he).mpr H

end FunctorFilteredColimits

section Reflection

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- In an ∞-topos the `n`-truncated morphisms are stable under small filtered colimits of arrows.
For a regular cardinal `κ` this covers the `κ`-filtered colimits, because these are filtered. -/
theorem IsInfinityTopos.colimitConeApex_mem_truncatedEdges (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℤ} (hn : -2 ≤ n) {κ : Cardinal.{u}} {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (hI : IsKappaFiltered I κ)
    {q : simplicialRightCone I ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X} (hq : IsColimitDiagram q)
    (h : ∀ x : I _⦋0⦌, edgeOfArrowVertex
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) x) ∈ truncatedEdges X n) :
    edgeOfArrowVertex (colimitConeApex q) ∈ truncatedEdges X n := by
  have hI' : IsFiltered I := by
    have := hI.of_le Cardinal.isRegular_aleph0 ((isKappaFiltered_iff_shared I κ).1 hI).2.1
    rwa [← isKappaFiltered_lift_iff.{u + 1, u, u + 1}, Cardinal.lift_aleph0] at this
  obtain ⟨L⟩ := hX.hasLeftExactFilteredColimits I hI'
  exact L.colimitConeApex_mem_truncatedEdges hX.admitsFiniteColimits_op hn hq h

/-- **Truncation of arrows.** Let `X` be an ∞-topos and let `n ≥ -2`. The inclusion of the full
subcategory of `Fun(Δ¹, X)` on the `n`-truncated morphisms has a left adjoint `L`. The localization,
seen as an endofunctor of `Fun(Δ¹, X)`, commutes with small filtered colimits. A morphism `f` of `X`
is `(n + 1)`-connective if and only if `L` maps it to an equivalence of `X`. -/
theorem IsInfinityTopos.exists_truncatedArrowReflector (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℤ} (hn : -2 ≤ n) :
    ∃ L : (ihom (Δ[1] : SSet.{u + 1})).obj X ⟶
        (fullSubcategory _ (rightClassArrowObjects (truncatedEdges X n)) : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (fullSubcategory _ _).ι ∧
        IsKappaContinuousOfSize (L ≫ (fullSubcategory _ _).ι) Cardinal.aleph0.{u} ∧
        ∀ f : (Δ[1] : SSet.{u + 1}) ⟶ X,
          f ∈ connectiveEdges X (connectivityDegreeOfInt (n + 1)) ↔ IsEquivalenceEdge
            (edgeOfArrowVertex ((L ≫ (fullSubcategory _ _).ι).app (op ⦋0⦌) (arrowVertex f))) := by
  have F := hX.isFactorizationSystem_connective_truncated hn
  let A := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : A.Quasicategory := functorSimplicialSet_quasicategory _ X
  let P := rightClassArrowObjects (truncatedEdges X n)
  obtain ⟨⟨L, hL⟩, hP⟩ := F.rightClassLocalization
  have hA (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] (d : I ⟶ A) :
      ∃ c : simplicialRightCone I ⟶ A, simplicialRightConeDiagram.app I ≫ c = d ∧
        IsColimitDiagram c := by
    obtain ⟨c, hc, h⟩ := exists_colimitDiagram_functorSimplicialSet d
      fun v ↦ hX.admitsSmallColimits (d ≫ evalAtVertex v X)
    exact ⟨c, hc, h⟩
  have hPcol : ∀ {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I],
      IsKappaFiltered I Cardinal.aleph0.{u} → ∀ q : simplicialRightCone I ⟶ A, IsColimitDiagram q →
        (∀ x, P (HomotopyCategory.mk ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) x))) →
          P (HomotopyCategory.mk (colimitConeApex q)) :=
    fun hI q hq h ↦ hX.colimitConeApex_mem_truncatedEdges hn hI hq h
  refine ⟨L, hL, ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, fun {_} _ _ d ↦ hA _ d,
    fun {I} _ hI c hc ↦ ?_⟩, fun f ↦ ?_⟩
  · have h := LocalizationMorphismColimits.isColimitDiagram_fullSubcategory_ι (hPcol hI)
      (hL.isColimitDiagram_comp c hc) (hA I _)
    exact h
  · let M := L ≫ (fullSubcategory A P).ι
    let x := arrowVertex f
    let y := M.app (op ⦋0⦌) x
    have hy : P (HomotopyCategory.mk y) :=
      (mem_fullSubcategory_obj_zero P _).1 (L.app (op ⦋0⦌) x).2
    -- The unit at `f` is a square with an `(n + 1)`-connective source component.
    obtain ⟨e, he⟩ : ∃ e : Edge x y, IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge) := by
      obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hL
      exact ⟨η.component x, (isLocalizationMorphism_iff_isIso_precompose_edge P _).2
        ⟨hy, fun z hz ↦ (unit_iff_isIso_preHom (isFullyFaithful_fullSubcategory_ι P) η).1 hη x
          ⟨z, (mem_fullSubcategory_obj_zero P _).2 hz⟩⟩⟩
    obtain ⟨-, hs, ht⟩ := (hP _).1 he
    let a := evaluatedEdge x
    let b := evaluatedEdge y
    let s := e.map (arrowEndpoint X 0)
    let t := e.map (arrowEndpoint X 1)
    have hw : homMk s ≫ homMk b = homMk a ≫ homMk t := evaluatedEdge_naturality (homMk e)
    have hside (v : A _⦋0⦌) : SSet.yonedaEquiv.symm (evaluatedEdge v).edge = edgeOfArrowVertex v :=
      (Equiv.symm_apply_eq _).2
        ((SliceClassification.evaluatedEdge_edge_eq v).trans (arrowVertexEdge_edge_eq v))
    have hmap (i : Fin 2) : SSet.yonedaEquiv.symm (e.map (arrowEndpoint X i)).edge =
        SSet.yonedaEquiv.symm e.edge ≫ arrowEndpoint X i := by
      rw [SSet.yonedaEquiv_symm_comp, Edge.map_edge]
    have hs' : IsNConnective (connectivityDegreeOfInt (n + 1)) s := by
      rw [← yonedaEquiv_symm_edge_mem_connectiveEdges_iff, hmap]
      exact hs
    have ht' : IsIso (homMk t) := by
      rw [← hmap] at ht
      exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _) ht
    obtain ⟨m, hm⟩ := exists_edge_of_homotopyCategory_hom (homMk a ≫ homMk t)
    have h₁ : IsNConnective (connectivityDegreeOfInt (n + 1)) a ↔
        f ∈ connectiveEdges X (connectivityDegreeOfInt (n + 1)) := by
      rw [← yonedaEquiv_symm_edge_mem_connectiveEdges_iff, hside, edgeOfArrowVertex_arrowVertex]
    have h₂ : IsNConnective (connectivityDegreeOfInt (n + 1)) a ↔
        IsNConnective (connectivityDegreeOfInt (n + 1)) m :=
      isNConnective_iff_of_commSq (Iso.refl _) (asIso (homMk t))
        ((hm.symm.trans (Category.id_comp _).symm)) _
    have h₃ := hX.connectivityAmbient.isNConnective_iff_comp (hw.trans hm.symm) hs'
    have h₄ : IsNConnective (connectivityDegreeOfInt (n + 1)) b ↔ IsIso (homMk b) := by
      refine ⟨fun h ↦ hX.connectivityAmbient.isIso_homMk_of_isNConnective_of_isTruncatedMorphism h
        ?_, fun h ↦ isNConnective_of_isIso _ h _⟩
      rw [← yonedaEquiv_symm_edge_mem_truncatedEdges_iff, hside]
      exact hy
    have h₅ : IsIso (homMk b) ↔ IsEquivalenceEdge (edgeOfArrowVertex y) := by
      rw [← hside]
      exact ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm,
        isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _)⟩
    exact h₁.symm.trans (h₂.trans (h₃.symm.trans (h₄.trans h₅)))

end Reflection

end
end HigherToposTheory
