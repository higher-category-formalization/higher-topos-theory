module

public import HigherToposTheory.Chapter6.NToposEssentialImage
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter1.EnrichedDiagramFree
import HigherToposTheory.Chapter6.DisjointSummandMonomorphisms
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.MonomorphismFactorization
import HigherToposTheory.Chapter6.RightKanExtensionLocality
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import all HigherToposTheory.Chapter6.CanonicalSheafProducts
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import all HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.CanonicalTopologyEffectiveEpimorphisms
import HigherToposTheory.Chapter6.CartesianTransformations
import HigherToposTheory.Chapter5.PresheafSequentialColimits

/-!
# Coproduct stability of the essential image (HTT Proposition 6.4.3.6)

[HTT Proposition 6.4.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=664) (April 9, 2017,
printed pp. 646–648). In the second half of the printed proof, `F : P(C) → X` is left adjoint to a
fully faithful `G`, and `X₀` is the essential image of `G`. Printed p. 647: "We next claim that `X₀`
is stable under small coproducts in `Shv≤n−1(C)`. It will suffice to show that the map `G` preserves
coproducts." This file proves that claim in the form needed by the induction, the input `hGcoprod`
of `SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct`
(`HigherToposTheory.Chapter6.NToposEssentialImage`), and assembles the second half of the proof.

## Main results

* `SiteSheaves.exists_comp_eq_of_isCoproductDiagram`: if coproducts in `X` are disjoint, then for
  every small coproduct diagram of `X` with summands `U_i` and apex `U` and every sheaf `A` for the
  canonical topology, maps `G(U_i) → A` extend along `G(U_i) → G(U)` in the homotopy category of
  presheaves. No truncation of `A` is needed.
* `SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_hasDisjointCoproducts`
  : every `(n - 1)`-truncated canonical sheaf lies in the essential image of `G`, under the
  setting of HTT Proposition 6.2.4.6 with `G` fully faithful and `X` with finite limits, and
  hypotheses (iii) (`hDis`) and (iv) (`hiv`) of the printed proposition. No input of the induction
  is left as a hypothesis.

Intermediate results:

* `SiteSheaves.exists_comp_eq_of_isLocalEquivalence`: maps into an `S`-local object extend along an
  `S`-local equivalence, in the homotopy category.
* `SiteSheaves.isLocalEquivalence_of_isLocallySurjective_of_isMonomorphism_valueAt`: a locally
  surjective map of presheaves which is a monomorphism of spaces at every object not covered by the
  empty sieve is a local equivalence. This is the argument of
  `SiteSheaves.isLimitDiagram_of_disjoint_covering` (HTT Lemma 6.2.4.4) for an arbitrary map.
* `SiteSheaves.isLocallySurjective_coproductComparison` and
  `SiteSheaves.isMonomorphism_valueAt_coproductComparison`: the two hypotheses of the criterion, for
  the comparison map `g : ∐ G(U_i) → G(U)` from a coproduct in presheaves.

## Route

The printed proof forms the coproduct `U'` of the `G(U_i)` in `Shv≤n−1(C)`, shows that
`U' → G(U)` is a monomorphism (Lemma 5.5.6.15, using Lemma 6.1.5.1 and `G(∅)` initial) and that it
is surjective on `π₀` of sections, using that every `h : C → U` splits as a coproduct of maps
`C_α → U_α` with `C_α ∈ C` (Lemma 6.4.4.8) and Lemma 6.2.4.4. Coproducts of sheaves need
sheafification, which is not used here. Instead the coproduct `t` of the `G(U_i)` is taken in
presheaves, and the comparison `g : t → G(U)` is shown to be inverted by every sheaf.

1. `g` is locally surjective. A map `j(c) → G(U)` corresponds to `f(c) → U` (`f = F ∘ j`); pulling
   the coproduct back along it writes `f(c)` as the coproduct of objects `c_i` over `U_i`
   (universality of colimits). Every `f(d) → c_i` belongs to the sieve of maps that lift along `g`.
   The `f(d)` generate `X` under small colimits, so a monomorphism into `f(c)` through which the
   sieve factors receives every `c_i`, hence is an equivalence
   (`isEffectiveEpimorphism_iff_forall_joinConeLeg_comp`). The objects `c_i` need not lie in `C`,
   so the closure of `C` under subobjects (Lemma 6.4.4.8, from the choice of `C` in Lemma 6.4.3.5)
   is not used.
2. `g` is a monomorphism at every `d` not covered by the empty sieve. The summand inclusions are
   monomorphisms by disjointness, and `G` and evaluation at `d` preserve them. A point over two
   summands `i ≠ j` gives maps `f(d) → U_i` and `f(d) → U_j` which agree in `U`, so `f(d)` is
   initial (Lemma 6.1.5.1) and the empty sieve covers `d`. Then
   `isMonomorphism_of_disjoint_summands` applies in spaces. This replaces "`G(∅)` is initial in
   `Shv≤n−1(C)`".
3. The criterion `isLocalEquivalence_of_isLocallySurjective_of_isMonomorphism_valueAt`: factor `g`
   as an effective epimorphism followed by a monomorphism. The monomorphism is locally surjective,
   hence a local equivalence (`IsLocallySurjective.isLocalEquivalence_of_isMonomorphism`). The
   effective epimorphism is an equivalence at the objects not covered by the empty sieve, and a
   sheaf is right Kan extended from these objects.

## Hypotheses

Disjointness of coproducts (`DisjointCoproductPullback.HasDisjointCoproducts X`) is hypothesis
(iii) of the printed proposition. It is not among the hypotheses of the theorem of
`NToposEssentialImage`, and `hGcoprod` does not follow from them alone: for `X = Δ¹ = N({0 < 1})`,
`C = X`, `F ⊣ G` the restricted Yoneda adjunction and `n = 1`, the setting and (iv) hold (every
groupoid object of a poset is effective and `1`-efficient), but coproducts are not disjoint
(`ZeroToposDisjointCoproducts.not_hasDisjointCoproducts_stdSimplexOne`). The canonical sheaf with
values `∗` at `0` and a two-point set at `1` is `0`-truncated and not in the essential image of
`G`, whose values are subterminal. This example is an argument, not a formalized statement.

## Boundary

Not stated here, as in `NToposEssentialImage`: the first half of the printed proof (minimality of
`X`, the choice of `κ` with Lemma 6.4.3.5, the construction of `C`, `F` and `G`), and the
identification of `X` with `Shv≤n−1(C)` for a small `n`-category `C`. They are in
`NToposCanonicalSetting` and `NToposSheafEquivalence`.

Private declarations of the files under `import all` are used for the enriched homotopy category
(`LocalizationUnitCriterion`, `LocalObjectsAndEquivalences`), presheaf colimits and the Kan
extension argument (`SheavesOnDisjointFamilies`), summands of coproducts
(`DisjointCoproductPullback`, `TruncatedCoproductMorphisms`, `CanonicalSheafProducts`) and pullback
squares (`InfinitySubobjects`, `UniversalColimits`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SiteSheaves

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H

/-- **Maps into a local object extend along a local equivalence.** Let `z` be local for a class `S`
and let `e : a → b` be an `S`-local equivalence. Then every morphism `a → z` of the homotopy
category factors through `e`. -/
theorem exists_comp_eq_of_isLocalEquivalence {C : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {a b z : C _⦋0⦌} (e : C.Edge a b)
    (he : LocalEquivalences.IsLocalEquivalence S (SSet.yonedaEquiv.symm e.edge))
    (hz : LocalEquivalences.IsLocal S z) (ψ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk z) :
    ∃ χ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk z, homMk e ≫ χ = ψ := by
  have h₀ := (isEquivalenceEdge_representedEdge_iff_eEdge z _).1 (he z hz)
  have h₁ : IsIso (preHom (eEdge e) (eVertex C z)) :=
    (isIso_eHomWhiskerRight_edge_iff _ e (Equiv.apply_symm_apply _ _) z).1 h₀
  let Φ := hoToForgetEnrichment C
  let ψ' : eVertex C a ⟶ eVertex C z :=
    eqToHom (hoToForgetEnrichment_obj a).symm ≫ Φ.map ψ ≫ eqToHom (hoToForgetEnrichment_obj z)
  let χ' : eVertex C b ⟶ eVertex C z :=
    (eHomEquiv H).symm (eHomEquiv H ψ' ≫ inv (preHom (eEdge e) (eVertex C z)))
  have hχ' : eEdge e ≫ χ' = ψ' := by
    apply (eHomEquiv H).injective
    rw [eHomEquiv_comp_eHomWhiskerRight, Equiv.apply_symm_apply, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  refine ⟨(hoToForgetEnrichmentFF C).preimage
    (eqToHom (hoToForgetEnrichment_obj b) ≫ χ' ≫ eqToHom (hoToForgetEnrichment_obj z).symm), ?_⟩
  apply (hoToForgetEnrichmentFF C).map_injective
  rw [Functor.map_comp, Functor.FullyFaithful.map_preimage]
  have he' : Φ.map (homMk e) = eqToHom (hoToForgetEnrichment_obj a) ≫ eEdge e ≫
      eqToHom (hoToForgetEnrichment_obj b).symm := by
    rw [eEdge_eq]; simp; rfl
  rw [he']
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% hχ']
  simp [ψ', Φ]

section Criterion

variable {C : SSet.{u}} [C.Quasicategory] {J : InfinityGrothendieckTopology C}

/-- **A criterion for local equivalences of presheaves.** Let `φ : P → Q` be a locally surjective
map of presheaves whose value `P(d) → Q(d)` is a monomorphism of spaces at every object `d` that the
empty sieve does not cover. Then every sheaf sees `φ` as an equivalence.

This is the argument of `isLimitDiagram_of_disjoint_covering` (HTT Lemma 6.2.4.4) for an arbitrary
`φ`. Factor `φ` as an effective epimorphism `v` followed by a monomorphism `w`. Then `w` is a
locally surjective monomorphism, hence a local equivalence. At the objects not covered by the empty
sieve `v` is an effective epimorphism and a monomorphism, hence an equivalence, and a sheaf is the
right Kan extension of its restriction to these objects. -/
theorem isLocalEquivalence_of_isLocallySurjective_of_isMonomorphism_valueAt
    {P Q : (presheaves C) _⦋0⦌} {φ : (presheaves C).Edge P Q} (hs : IsLocallySurjective J φ)
    (hm : ∀ d : C _⦋0⦌, (⊥ : ObjectSieve d) ∉ J.sieves d →
      IsMonomorphism (φ.map (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u}))) :
    LocalEquivalences.IsLocalEquivalence (coveringSubobjectMaps J)
      (SSet.yonedaEquiv.symm φ.edge) := by
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op :=
    small_simplexCategoryNerve_op
  obtain ⟨z, v, w, hv, hw, hvw⟩ := exists_effectiveEpimorphism_comp_monomorphism
    (presheaves_universal (C := C) _) (fun p ↦ presheaves_exists_colimit p) φ
  have hwl : LocalEquivalences.IsLocalEquivalence (coveringSubobjectMaps J)
      (SSet.yonedaEquiv.symm w.edge) :=
    (hs.of_comp_eq hvw).isLocalEquivalence_of_isMonomorphism hw
  rw [LocalEquivalences.isLocalEquivalence_iff_nativePrecomposition]
  intro z' hz'
  have hz'' : LocalEquivalences.IsLocal (coveringSubobjectMaps J) z' :=
    (LocalEquivalences.isLocal_iff_nativePrecomposition _ _).2 hz'
  refine isIso_nativePrecomposition_comp (f := φ) hvw _ ?_
    ((LocalEquivalences.isLocalEquivalence_iff_nativePrecomposition _ _).1 hwl z' hz')
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective z'
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 quasicategory_op
  refine isIso_nativePrecomposition_of_isIso_restriction _
    (isPointwiseRightKan_nonemptyObjects hz'') _ ?_
  refine (isEquivalenceEdge_iff_pointwise _).2 fun y ↦ ?_
  let d : C _⦋0⦌ := SSet.opObjEquiv y.1.down
  have hd : (⊥ : ObjectSieve d) ∉ J.sieves d :=
    (mem_fullSubcategory_obj_zero (nonemptyObjects J) y.1).1 y.2
  have h : IsIso (homMk (v.map (valueAt d))) := by
    refine (hv.map_evalAtVertex _).isIso_of_isMonomorphism
      (fun p ↦ spaces_exists_colimit p) ?_
    refine (isMonomorphism_comp_iff (isMonomorphism_map_valueAt hw d) ?_).1 (hm d hd)
    have := congrArg (mapHomotopyCategory (valueAt d)).map hvw
    rw [Functor.map_comp] at this
    exact this
  refine isIso_homMk_of_edge_eq _ _ ?_ h
  have hF : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v.edge ≫ valueAt d) =
      (valueAt d).app _ v.edge := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  refine hF.symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [comp_evalAtVertex, uncurry_pre_app, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  rfl

end Criterion

section Helpers

variable {K Y : SSet.{u}}

private theorem homMk_reindex' [Y.Quasicategory] {x y x' y' : Y _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' ≫
      eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  subst x' y'
  rw [SSet.Edge.ext h]
  simp

/-- The leg of a cone at a vertex, in the two forms used by the Book. -/
theorem colimitConeLeg_edge_eq_joinConeLeg (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Y)
    (k : K _⦋0⦌) : (colimitConeLeg q k).edge = (joinConeLeg q k).edge := by
  rw [colimitConeLeg_edge, joinConeLeg_edge]
  rfl

/-- The leg of a cone over a discrete diagram is the inclusion of the summand. -/
theorem yonedaEquiv_symm_colimitConeLeg_edge {I : Type u}
    (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ Y) (i : I) :
    SSet.yonedaEquiv.symm (colimitConeLeg q (discreteVertex i)).edge =
      DisjointCoproductPullback.summand q i := by
  have hv : discreteVertex i = SSet.yonedaEquiv (discreteNerveVertex I i) :=
    (Equiv.apply_symm_apply _ _).symm
  rw [colimitConeLeg_edge_eq_joinConeLeg, hv, joinConeLeg_vertex_edge, Equiv.symm_apply_apply]

private theorem colimitConeDiagram_app_discreteVertex {I : Type u}
    (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ Y) (i : I) :
    (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i) =
      SSet.yonedaEquiv (DisjointCoproductPullback.sourcePoint q i) := by
  rw [SSet.yonedaEquiv_comp]
  rfl

private theorem homMk_summandEdge [Y.Quasicategory] {I : Type u}
    (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ Y) (i : I) :
    homMk (DisjointCoproductPullback.summandEdge q i) = eqToHom (congrArg HomotopyCategory.mk
      (colimitConeDiagram_app_discreteVertex q i).symm) ≫
        homMk (colimitConeLeg q (discreteVertex i)) := by
  have h : (DisjointCoproductPullback.summandEdge q i).edge =
      (colimitConeLeg q (discreteVertex i)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_colimitConeLeg_edge]
    exact DisjointCoproductPullback.edgeWithEndpoints_map _ _ _
  rw [homMk_reindex' (colimitConeDiagram_app_discreteVertex q i).symm rfl h]
  simp

end Helpers

/-! ### Points of presheaves -/

section Points

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
/-- Let `w` be a nonempty space with maps to `P₁(d)` and `P₂(d)` which agree in `R(d)`. Then there
are maps `j(d) → P₁` and `j(d) → P₂` which agree in `R`. -/
private theorem exists_comp_eq_of_not_isInitial' {d : C _⦋0⦌} {P₁ P₂ R : (presheaves C) _⦋0⦌}
    (g₁ : (presheaves C).Edge P₁ R) (g₂ : (presheaves C).Edge P₂ R) {w : spaces.{u} _⦋0⦌}
    (hw : ¬ IsInitial spaces.{u} w)
    (a : HomotopyCategory.mk w ⟶ HomotopyCategory.mk ((valueAt d).app (op ⦋0⦌) P₁))
    (b : HomotopyCategory.mk w ⟶ HomotopyCategory.mk ((valueAt d).app (op ⦋0⦌) P₂))
    (hab : a ≫ homMk (g₁.map (valueAt d)) = b ≫ homMk (g₂.map (valueAt d))) :
    ∃ (α : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex d) ⟶
        HomotopyCategory.mk P₁)
      (β : HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex d) ⟶
        HomotopyCategory.mk P₂), α ≫ homMk g₁ = β ≫ homMk g₂ := by
  obtain ⟨Y⟩ := nonempty_corepresentableBy_printedYonedaVertex d
  obtain ⟨v⟩ : Nonempty ((spaces.vertexEquiv w).obj _⦋0⦌) :=
    not_isEmpty_iff.1 fun h ↦ hw (isInitial_spaces_of_isEmpty h)
  let π : spacesπ₀.obj (HomotopyCategory.mk w) := π₀.mk v
  refine ⟨Y.homEquiv.symm (spacesπ₀.map a π), Y.homEquiv.symm (spacesπ₀.map b π), ?_⟩
  apply Y.homEquiv.injective
  rw [Y.homEquiv_comp, Y.homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have := congrArg (fun k ↦ spacesπ₀.map k π) hab
  simp only [Functor.map_comp] at this
  exact this

end Points

/-! ### The comparison map of a coproduct -/

variable {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
  {F : presheaves C ⟶ X} {G : X ⟶ presheaves C}

section Comparison

omit [C.Quasicategory] in
/-- A summand inclusion of a coproduct with disjoint summands is a monomorphism. -/
theorem isMonomorphism_colimitConeLeg
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) {I : Type (u + 1)} [Small.{u} I]
    {q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ⟶ X} (hq : IsCoproductDiagram q)
    (i : I) : IsMonomorphism (colimitConeLeg q (discreteVertex i)) := by
  have := small_nerve_discrete I
  have hbot := small_of_isInitial.{u} initialIsInitial
  refine isMonomorphism_of_isCartesianEdge_minSquare _ ?_
  have h := TruncatedCoproductMorphisms.minSquare_cartesian_of_coproduct
    (fun d ↦ hColim _ d) (hasInitialObject hColim) (admitsPushouts hColim) (hUniv _) (hUniv _)
    hDis q hq i
  rwa [← yonedaEquiv_symm_colimitConeLeg_edge] at h

/-- **The comparison map of a coproduct is a monomorphism at nonempty objects.** In the setting of
HTT Proposition 6.2.4.6, with disjoint coproducts in `X`, let `q` be a small coproduct diagram of
`X` with summands `U_i` and apex `U`, and let `t` be a coproduct diagram in presheaves of the
`G(U_i)` with a map `g` from its apex to `G(U)` compatible with the legs. If the empty sieve does
not cover `d`, then `g` induces a monomorphism of spaces at `d`. A point of two summands over `G(U)`
gives maps `f(d) → U_i` and `f(d) → U_j` which agree in `U`, so `f(d)` is initial when `i ≠ j`
(HTT Lemma 6.1.5.1). -/
theorem isMonomorphism_valueAt_coproductComparison (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) {I : Type (u + 1)} [Small.{u} I]
    {q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ⟶ X} (hq : IsCoproductDiagram q)
    {t : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ⟶ presheaves C}
    (ht : IsColimitDiagram t)
    (g : (presheaves C).Edge (colimitConeApex t) (G.app (op ⦋0⦌) (colimitConeApex q)))
    (ℓ : ∀ i : I, (presheaves C).Edge
      (G.app (op ⦋0⦌) ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i))) (colimitConeApex t))
    (hℓ : ∀ i, (ℓ i).edge = (colimitConeLeg t (discreteVertex i)).edge)
    (hℓg : ∀ i, homMk (ℓ i) ≫ homMk g = homMk ((colimitConeLeg q (discreteVertex i)).map G))
    (d : C _⦋0⦌) (hd : (⊥ : ObjectSieve d) ∉
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim).sieves d) :
    IsMonomorphism (g.map (evalAtVertex (printedYonedaEvaluationVertex d) spaces.{u})) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have := small_nerve_discrete I
  have hbot := small_of_isInitial.{u} initialIsInitial
  obtain ⟨A⟩ : Nonempty (mapHomotopyCategory F ⊣ mapHomotopyCategory G) :=
    adj.nonempty_adjunction
  have hcomp (i : I) : homMk ((ℓ i).map (valueAt d)) ≫ homMk (g.map (valueAt d)) =
      homMk (((colimitConeLeg q (discreteVertex i)).map G).map (valueAt d)) := by
    have := congrArg (mapHomotopyCategory (valueAt d)).map (hℓg i)
    rw [Functor.map_comp] at this
    exact this
  refine isMonomorphism_of_disjoint_summands (I := I) (X := spaces.{u})
    (fun p ↦ spaces_exists_colimit p) (spaces_hasSmallUniversalColimits_original _)
    ((isColimitDiagram_functorSpaces_iff t).1 ht (printedYonedaEvaluationVertex d))
    (fun i ↦ (ℓ i).map (valueAt d)) (fun i ↦ ?_) ?_ (g.map (valueAt d)) (fun i k hk ↦ ?_)
    fun i j hij w a b hab ↦ ?_
  · have hF (y : (presheaves C) _⦋1⦌) : SSet.yonedaEquiv (SSet.yonedaEquiv.symm y ≫ valueAt d) =
        (valueAt d).app _ y := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have h : SSet.yonedaEquiv.symm (ℓ i).edge = DisjointCoproductPullback.summand t i := by
      rw [hℓ, yonedaEquiv_symm_colimitConeLeg_edge]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, DisjointCoproductPullback.summand_comp, ← h]
    exact (hF _).symm
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  · refine (isMonomorphism_iff_of_homMk_eq (hk.trans (hcomp i))).2
      (isMonomorphism_map_valueAt ?_ d)
    exact isMonomorphism_map_of_preserves (hUniv (nerve (Discrete I))).1 G
      (fun p hp ↦ adj.isLimitDiagram_comp p hp)
      (isMonomorphism_colimitConeLeg hUniv hColim hDis hq i)
  · by_contra hw
    rw [hcomp, hcomp] at hab
    obtain ⟨α, β, hαβ⟩ := exists_comp_eq_of_not_isInitial' _ _ hw a b hab
    refine hd (bot_mem_smallCanonicalTopology _ hC hf hUniv hColim ?_)
    let α' := (A.homEquiv (HomotopyCategory.mk (printedYonedaVertex d))
      (HomotopyCategory.mk ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i)))).symm α
    let β' := (A.homEquiv (HomotopyCategory.mk (printedYonedaVertex d))
      (HomotopyCategory.mk ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex j)))).symm β
    have hα'β' : α' ≫ homMk (colimitConeLeg q (discreteVertex i)) =
        β' ≫ homMk (colimitConeLeg q (discreteVertex j)) := by
      rw [← A.homEquiv_naturality_right_symm, ← A.homEquiv_naturality_right_symm]
      exact congrArg _ hαβ
    obtain ⟨u₁, hu₁⟩ := exists_edge_of_homotopyCategory_hom
      (α' ≫ eqToHom (congrArg HomotopyCategory.mk (colimitConeDiagram_app_discreteVertex q i)))
    obtain ⟨u₂, hu₂⟩ := exists_edge_of_homotopyCategory_hom
      (β' ≫ eqToHom (congrArg HomotopyCategory.mk (colimitConeDiagram_app_discreteVertex q j)))
    refine DisjointCoproductPullback.initial_of_off_diagonal_cone (hasInitialObject hColim)
      (admitsPushouts hColim) (hUniv _) hDis q hq hij u₁ u₂ ?_
    rw [hu₁, hu₂, homMk_summandEdge, homMk_summandEdge]
    simpa using hα'β'

/-- **The comparison map of a coproduct is locally surjective.** In the setting of HTT Proposition
6.2.4.6, let `q` be a small coproduct diagram of `X` with summands `U_i` and apex `U`, and let
`g : T → G(U)` be a map of presheaves through which every `G(U_i) → G(U)` factors. Then `g` is
locally surjective for the canonical topology. A map `j(c) → G(U)` corresponds to `f(c) → U`, and
pulling the coproduct back along it writes `f(c)` as a coproduct of objects `c_i` over the `U_i`
(universality of colimits). Every `f(d) → c_i` lies in the lifting sieve, and the `f(d)` generate
`X` under colimits, so every monomorphism into `f(c)` through which the sieve factors receives all
the `c_i`, and is an equivalence. -/
theorem isLocallySurjective_coproductComparison (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    {I : Type (u + 1)} [Small.{u} I]
    {q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ⟶ X} (hq : IsCoproductDiagram q)
    {T : (presheaves C) _⦋0⦌} (g : (presheaves C).Edge T (G.app (op ⦋0⦌) (colimitConeApex q)))
    (hℓ : ∀ i : I, ∃ ℓ : HomotopyCategory.mk (X := presheaves C)
        (G.app (op ⦋0⦌) ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i))) ⟶
          HomotopyCategory.mk T,
      ℓ ≫ homMk g = homMk ((colimitConeLeg q (discreteVertex i)).map G)) :
    IsLocallySurjective (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)
      g := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory := (quasicategory_ulift_iff _).2 ‹_›
  have := small_simplexCategoryNerve_op.{u}
  have := small_nerve_discrete I
  obtain ⟨A⟩ : Nonempty (mapHomotopyCategory F ⊣ mapHomotopyCategory G) :=
    adj.nonempty_adjunction
  choose ℓ hℓ using hℓ
  intro c η
  refine ⟨liftingSieve g η, ?_, fun d e he ↦ (liftingSieve_homMk_iff _ _ _).1 he⟩
  rw [mem_smallCanonicalTopology_iff, OrderIso.symm_apply_apply,
    isCanonicalCovering_liftedSieve_iff _ hUniv hColim]
  intro m hm
  let j := printedYonedaEmbedding C ≫ F
  let K := nerve (Discrete I)
  have hU := hUniv K
  have hp : IsCartesianFibration (arrowEndpoint X 1) := hU.1
  -- `η` corresponds to a morphism `f c ⟶ U`.
  let θ : HomotopyCategory.mk (j.app (op ⦋0⦌) (ULift.up c)) ⟶
      HomotopyCategory.mk (colimitConeApex q) :=
    (A.homEquiv (HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex c))
      (HomotopyCategory.mk (colimitConeApex q))).symm (homMk η)
  obtain ⟨η', hη'⟩ := exists_edge_of_homotopyCategory_hom θ
  -- Pull the coproduct back along it.
  let v := (arrowVertexEquiv X).symm (SSet.yonedaEquiv.symm η'.edge)
  obtain ⟨β, hβ, hβt, hβa, hβs⟩ := exists_isCartesianTransformation_isColimitDiagram hU
    (fun d ↦ hColim _ d) hq (SSet.const v) (by
      rw [arrowEndpoint_of_point, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
        edgeEndpointPoint_one, SSet.Edge.δ_zero_yonedaEquiv_symm]
      exact SSet.yonedaEquiv.symm_apply_apply (simplicialJoinInr K Δ[0] ≫ q))
  let q' := β ≫ arrowEndpoint X 0
  have hapex : SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ q') = j.app (op ⦋0⦌) (ULift.up c) := by
    rw [← Category.assoc, hβa, arrowEndpoint_of_point, edgeEndpointPoint_zero,
      SSet.yonedaEquiv_const, Equiv.apply_symm_apply, SSet.Edge.δ_one_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
    rfl
  let e : X.Edge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ q')) (j.app (op ⦋0⦌) (ULift.up c)) :=
    (Edge.id _).ofEq hapex.symm rfl
  have hee : homMk e = eqToHom (congrArg HomotopyCategory.mk hapex) := by
    rw [homMk_reindex' (e' := Edge.id (j.app (op ⦋0⦌) (ULift.up c))) hapex rfl rfl,
      HomotopyCategory.homMk_id]
    simp
  have he : IsIso (homMk e) := by rw [hee]; infer_instance
  refine (isEffectiveEpimorphism_iff_forall_joinConeLeg_comp (hUniv _) (fun d ↦ hColim _ d) hU
    (fun d ↦ hColim _ d) hβs e).1 (isEffectiveEpimorphism_of_isIso _ he) m fun k ↦ ?_
  obtain ⟨i, rfl⟩ : ∃ i, discreteVertex i = k := by
    let k' : ComposableArrows (Discrete I) 0 := k
    exact ⟨(k'.obj 0).as, ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (by subsingleton)⟩
  -- The square over the summand `U_i`.
  have hG : IsMonoPullbackSquare (joinConeLegMap (discreteVertex i) ≫ β)
      (joinConeLeg q (discreteVertex i)) η' := by
    refine ⟨(isCartesianTransformation_iff_cartesianEdges β).1 hβ _, ?_, ?_⟩
    · rw [Category.assoc, hβt]
      exact (yonedaEquiv_symm_joinConeLeg_edge q _).symm
    · rw [← Category.assoc, CechTruncation.δ_zero_comp_joinEdge, hβa, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply]
  have hedge : (joinConeLeg q' (discreteVertex i)).edge = (pullbackSourceEdge hG).edge := by
    rw [joinConeLeg_edge, pullbackSourceEdge_edge, Category.assoc]
    rfl
  have hleg := homMk_reindex' (src_eq_of_edge_eq hedge) (tgt_eq_of_edge_eq hedge) hedge
  -- The leg `c_i ⟶ f c` factors through `m`, by generation.
  let s := pullbackSourceEdge hG
  let n := InfinityMonoOver.pullback hp s m
  have hP := hgen (fun z ↦ ∀ k : z ⟶ HomotopyCategory.mk _,
      ∃ h : z ⟶ HomotopyCategory.mk n.source, h ≫ homMk n.hom = k) ?_
    (n.isStableUnderSmallColimits_factors hUniv hColim)
  · have hy : (arrowEndpoint X 0).app _ (pullbackVertex (joinConeLegMap (discreteVertex i) ≫ β)) ∈
        (fullSubcategory X fun z ↦ ∀ k : z ⟶ HomotopyCategory.mk _,
          ∃ h : z ⟶ HomotopyCategory.mk n.source, h ≫ homMk n.hom = k).obj (op ⦋0⦌) := by
      rw [hP]; trivial
    obtain ⟨l, hl⟩ := (InfinityMonoOver.exists_comp_pullback_iff hp s m (𝟙 _)).1
      ((mem_fullSubcategory_obj_zero _ _).1 hy (𝟙 _))
    refine ⟨eqToHom (congrArg HomotopyCategory.mk (src_eq_of_edge_eq hedge)) ≫ l, ?_⟩
    rw [Category.assoc, hl, Category.id_comp, hleg, hee]
    simp
    rfl
  rintro _ ⟨⟨d⟩, rfl⟩ k
  refine (InfinityMonoOver.exists_comp_pullback_iff hp s m k).2 ?_
  -- Every morphism `f d ⟶ f c` comes from `C`.
  obtain ⟨e', he'⟩ : ∃ e' : C.Edge d c, homMk ((uliftEdge e').map j) = k ≫ homMk s := by
    obtain ⟨ff⟩ := hff.ordinary
    let φ : HomotopyCategory.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C) (ULift.up d) ⟶
        HomotopyCategory.mk (ULift.up c) := ff.preimage (k ≫ homMk s)
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : ((SSet.uliftFunctor.{u + 1, u}).obj C).Edge (ULift.up d)
      (ULift.up c), homMk e₀ = φ := exists_edge_of_homotopyCategory_hom φ
    exact ⟨loweredEdge e₀, (congrArg (mapHomotopyCategory j).map he₀).trans (ff.map_preimage _)⟩
  -- It belongs to the sieve: `k` followed by `c_i ⟶ U_i` gives a lift to `T`.
  have hS : (liftingSieve g η).arrows (homMk e') := by
    let d' : (presheaves C).HomotopyCategory := HomotopyCategory.mk (printedYonedaVertex d)
    refine (liftingSieve_homMk_iff _ _ _).2
      ⟨A.homEquiv d' _ (k ≫ homMk (pullbackEdge hG)) ≫ ℓ i, ?_⟩
    have h₂ : A.homEquiv (HomotopyCategory.mk (X := presheaves C) (printedYonedaVertex c)) _ θ =
        homMk η := Equiv.apply_symm_apply _ _
    have h₃ := A.homEquiv_naturality_right (X := d') (k ≫ homMk (pullbackEdge hG))
      (homMk (colimitConeLeg q (discreteVertex i)))
    have h₄ := A.homEquiv_naturality_left (X' := d') (homMk (yonedaEdge e')) θ
    rw [h₂] at h₄
    have hsq : (k ≫ homMk (pullbackEdge hG)) ≫ homMk (colimitConeLeg q (discreteVertex i)) =
        homMk ((uliftEdge e').map j) ≫ θ := by
      have hcl : colimitConeLeg q (discreteVertex i) = joinConeLeg q (discreteVertex i) :=
        Edge.ext (colimitConeLeg_edge_eq_joinConeLeg _ _)
      rw [show homMk (colimitConeLeg q (discreteVertex i)) =
        homMk (joinConeLeg q (discreteVertex i)) from congrArg homMk hcl, he', ← hη']
      exact (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) (pullback_square hG).symm).trans
        (Category.assoc _ _ _).symm)
    rw [Category.assoc, hℓ i]
    exact h₃.symm.trans ((congrArg _ hsq).trans h₄)
  obtain ⟨h, hh⟩ := hm d e' hS
  exact ⟨h, hh.trans he'⟩

/-! ### `G` preserves coproducts into sheaves -/

/-- **`G` carries coproducts of `X` to coproducts in sheaves (existence part).** In the setting of
HTT Proposition 6.2.4.6, assume that coproducts in `X` are disjoint. Let `q` be a small coproduct
diagram of `X` with summands `U_i` and apex `U`, and let `A` be a sheaf for the canonical topology.
Then every family of maps `G(U_i) → A` in the homotopy category of presheaves extends along the maps
`G(U_i) → G(U)`. This is the claim "`G` preserves coproducts" of the proof of HTT Proposition
6.4.3.6 (printed p. 647), and the input `hGcoprod` of
`SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct`.

Let `t` be a coproduct of the `G(U_i)` in presheaves and `g : t → G(U)` the comparison map. It is
locally surjective (`isLocallySurjective_coproductComparison`) and a monomorphism at every object
which the empty sieve does not cover (`isMonomorphism_valueAt_coproductComparison`), so it is a
local equivalence (`isLocalEquivalence_of_isLocallySurjective_of_isMonomorphism_valueAt`). Maps
from `t` to the sheaf `A` therefore extend along `g`. -/
theorem exists_comp_eq_of_isCoproductDiagram (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X) {I : Type (u + 1)} [Small.{u} I]
    (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ⟶ X) (hq : IsCoproductDiagram q)
    (A : (presheaves C) _⦋0⦌)
    (hA : A ∈ (sheavesOnSite
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌))
    (φ : ∀ i : I, HomotopyCategory.mk (X := presheaves C)
      (G.app (op ⦋0⦌) ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i))) ⟶
        HomotopyCategory.mk A) :
    ∃ χ : HomotopyCategory.mk (X := presheaves C) (G.app (op ⦋0⦌) (colimitConeApex q)) ⟶
        HomotopyCategory.mk A,
      ∀ i, homMk ((colimitConeLeg q (discreteVertex i)).map G) ≫ χ = φ i := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have := small_nerve_discrete I
  -- A coproduct of the `G(U_i)` in presheaves and its comparison map to `G(U)`.
  have : (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj C.op)
    spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨t, htd, ht⟩ := exists_colimitDiagram_functorSpaces (colimitConeDiagram q ≫ G)
  have hsrc (i : I) : (colimitConeDiagram t).app (op ⦋0⦌) (discreteVertex i) =
      G.app (op ⦋0⦌) ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i)) :=
    congrArg (fun m ↦ m.app (op ⦋0⦌) (discreteVertex i)) htd
  have ht' : IsCoproductDiagram t := ht
  let ℓ (i : I) := (colimitConeLeg t (discreteVertex i)).ofEq (hsrc i) rfl
  have hℓ (i : I) : homMk (ℓ i) = eqToHom (congrArg HomotopyCategory.mk (hsrc i).symm) ≫
      homMk (colimitConeLeg t (discreteVertex i)) := by
    rw [homMk_reindex' (hsrc i).symm rfl rfl, eqToHom_refl, Category.comp_id]
  obtain ⟨χ₀, hχ₀⟩ := IsCoproductDiagram.exists_leg_comp ht'
    (T := G.app (op ⦋0⦌) (colimitConeApex q)) fun i ↦
      eqToHom (congrArg HomotopyCategory.mk (hsrc i)) ≫
        homMk ((colimitConeLeg q (discreteVertex i)).map G)
  obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom χ₀
  have hℓg (i : I) :
      homMk (ℓ i) ≫ homMk g = homMk ((colimitConeLeg q (discreteVertex i)).map G) := by
    rw [hℓ, Category.assoc, hχ₀]
    simp
  have hloc := isLocalEquivalence_of_isLocallySurjective_of_isMonomorphism_valueAt
    (isLocallySurjective_coproductComparison adj hC hf hUniv hColim hff hgen hq g
      fun i ↦ ⟨homMk (ℓ i), hℓg i⟩)
    fun d hd ↦ isMonomorphism_valueAt_coproductComparison adj hC hf hUniv hColim hDis hq ht g ℓ
      (fun _ ↦ rfl) hℓg d hd
  -- Extend the family over `t`, then along `g`.
  obtain ⟨ψ, hψ⟩ := IsCoproductDiagram.exists_leg_comp ht' (T := A)
    fun i ↦ eqToHom (congrArg HomotopyCategory.mk (hsrc i)) ≫ φ i
  obtain ⟨χ, hχ⟩ := exists_comp_eq_of_isLocalEquivalence g hloc
    ((mem_sheavesOnSite_iff _ _).1 hA) ψ
  refine ⟨χ, fun i ↦ ?_⟩
  rw [← hℓg, Category.assoc, hχ, hℓ, Category.assoc, hψ]
  simp

end Comparison

/-! ### The second half of HTT Proposition 6.4.3.6 -/

/-- **HTT Proposition 6.4.3.6: truncated canonical sheaves lie in the essential image of `G`.**
Let `F : P(C) → X` be left adjoint to a fully faithful `G`, where `C` is a small ∞-category with
pullbacks, `f = F ∘ j` is fully faithful, preserves pullbacks and generates `X` under small
colimits, and `X` has finite limits and small colimits, which are universal. Assume hypotheses
(iii) and (iv) of the printed proposition: coproducts in `X` are disjoint (`hDis`), and a groupoid
object of `X` is effective exactly when it is `n`-efficient (`hiv`). Then every `(n - 1)`-truncated
sheaf for the canonical topology on `C` lies in the essential image of `G`.

This is `essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct` with
its input `hGcoprod` discharged by `exists_comp_eq_of_isCoproductDiagram`. -/
theorem essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_hasDisjointCoproducts
    (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    (hGff : SimplicialMap.IsFullyFaithful G) (hX : AdmitsFiniteColimits X.op) {n : ℕ}
    (hDis : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hiv : ∀ Q : SimplicialObjectIn X, IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid n Q)
    {A : (presheaves C) _⦋0⦌} (hA : IsTruncatedObject ((n : ℤ) - 1) A)
    (hAsh : A ∈ (sheavesOnSite
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌)) :
    essentialImageProperty G (HomotopyCategory.mk A) :=
  essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct adj hC hf
    hUniv hColim hff hgen hGff hX hiv
    (fun q hq A' _ hA' φ ↦
      exists_comp_eq_of_isCoproductDiagram adj hC hf hUniv hColim hff hgen hDis q hq A' hA' φ)
    hA hAsh


end SiteSheaves

end

end HigherToposTheory
