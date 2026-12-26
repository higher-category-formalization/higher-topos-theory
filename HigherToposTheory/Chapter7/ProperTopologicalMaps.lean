module

public import HigherToposTheory.Chapter7.ClosedComplementSubtopos
public import HigherToposTheory.Chapter7.CompletelyRegularCompactification
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.ProperDirectImage
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.TopologicalProperMaps

import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter4.BifibrantSmallFullLimitTransport
import HigherToposTheory.Chapter4.OriginalStrictConeRecognitionTheorem
import HigherToposTheory.Chapter4.RelativeNerveOppositeValues
import HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import HigherToposTheory.Chapter5.KanHomotopyProducts
import HigherToposTheory.Chapter6.CatInfinityStrictLimits
import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
import HigherToposTheory.Chapter7.ClosedSubtoposSheaves
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.CompactHausdorffProperGlobalSections
import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback
import HigherToposTheory.Chapter7.SheafToposRTopProduct
import HigherToposTheory.Chapter7.ToposFilteredColimits
import HigherToposTheory.Chapter7.ToposSquareCoherence

/-!
# Proper Maps of Topological Spaces Induce Proper Geometric Morphisms (HTT Theorem 7.3.1.16)

Unconditional formalization of **HTT Theorem 7.3.1.16**
([PDF p. 773](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=773), printed p. 755):
every proper continuous map from a completely regular topological space to an arbitrary topological
space induces a proper direct-image geometric morphism between the corresponding sheaf ∞-topoi.

## Structure of the Proof

1. **Graph closed-embedding criterion** (`isClosedEmbedding_prodMk_of_isProperMap`,
   `isClosedEmbedding_prodMk_of_isUniversallyClosed`): if `q : X → K` embeds `X` into a Hausdorff
   space `K` and `p : X → Y` is topologically proper, then `x ↦ (q x, p x) : X → K × Y` factors
   through the closed graph `X → K × X` followed by the closed product map `K × X → K × Y`, and is
   therefore a closed topological embedding.
2. **Closed-immersion and closed-embedding properness** (`isProperGeometricMorphism_closedSubtopos_ι`,
   `isProperGeometricMorphism_of_isClosedImmersion`,
   `isProperGeometricMorphism_of_isClosedEmbedding_small`,
   `isProperGeometricMorphism_of_isClosedEmbedding`): any closed immersion of ∞-topoi—and hence the
   sheaf direct image along any closed embedding of topological spaces—is proper in `rTop.{u}`, via
   HTT Corollary 7.3.2.10, HTT Proposition 7.3.2.12, and horizontal prism coherence in `rTop.{u}`.
3. **Compact Hausdorff projection properness** (`isProperGeometricMorphism_snd_compactHausdorff_small`,
   `isProperGeometricMorphism_snd_compactHausdorff`,
   `isProperGeometricMorphism_fst_compactHausdorff_small`,
   `isProperGeometricMorphism_fst_compactHausdorff`): for compact Hausdorff `K` and arbitrary `Y`,
   the projection `K × Y → Y` induces a proper geometric morphism `Shv(K × Y) ⟶ Shv(Y)`, realized
   as a pullback in `rTop.{u}` (HTT Proposition 7.3.1.11) of global sections `Shv(K) ⟶ 𝒮` (HTT
   Corollary 7.3.4.11).
4. **HTT Theorem 7.3.1.16** (`isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed`,
   `isProperGeometricMorphism_sheafGeometricMorphism_of_isProperMap`,
   `isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space`, together with their `u`-small
   `Type (u + 1)` counterparts): embedding a `u`-small copy of `X` into its Stone–Čech
   compactification `K` factors `p : X → Y` into a closed graph embedding `X ↪ K × Y` followed by
   `Prod.snd : K × Y → Y`. Combining the closed-subtopos base-change square over `Shv(K; -)` with
   the compact Hausdorff global-sections mate square yields a strict ordinary left-adjointable
   pullback square in `rTop.{u}`, transferring left adjointability to every Cartesian rectangle over
   `p_* : Shv(X) ⟶ Shv(Y)`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed MorphismProperty Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint leftCylinderEndpoint
    simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
    simplicialJoinInr_naturality)
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ClosedSubtoposFiberProduct
open HigherToposTheory.ClosedSubtoposLocalization
open HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.CompletelyRegularCompactification
open HigherToposTheory.CompactGlobalSectionsMate
open HigherToposTheory.CompactHausdorffProperGlobalSections
open HigherToposTheory.LocallyCompactProductToposPullback
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SheafToposProducts
open HigherToposTheory.TopologicalProperMaps
open HigherToposTheory.ToposSquareCoherence
open HigherToposTheory.SliceClassification
  (IsCartesianHom isCartesianHom_homMk_iff)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.ProperTopologicalMaps

noncomputable section

/-! ### Section 1: Graph Closed-Embedding Lemma -/

section GraphClosedEmbedding

universe u v w

/-- If `q : X → K` is continuous into a Hausdorff space `K`, the graph map `x ↦ (q x, x)` into
`K × X` is a closed map. -/
private theorem isClosedMap_graph_swap {X : Type u} {K : Type v}
    [TopologicalSpace X] [TopologicalSpace K] [T2Space K]
    {q : X → K} (hq : Continuous q) :
    IsClosedMap (fun x : X ↦ (q x, x)) := by
  intro F hF
  have hEq : (fun x : X ↦ (q x, x)) '' F =
      Set.ofPred (fun z : K × X ↦ z.1 = q z.2) ∩ (Set.univ ×ˢ F) := by
    ext ⟨k, x⟩
    constructor
    · rintro ⟨x', hx', hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨rfl, trivial, hx'⟩
    · rintro ⟨h, -, hx⟩
      obtain rfl : k = q x := h
      exact ⟨x, hx, rfl⟩
  rw [hEq]
  exact (isClosed_eq continuous_fst (hq.comp continuous_snd)).inter (isClosed_univ.prod hF)

/-- **Graph closed-embedding criterion (`IsProperMap` form).** Given a topological embedding
`q : X → K` into a Hausdorff space `K` and a topologically proper map `p : X → Y`
(`IsProperMap p`), the paired map `x ↦ (q x, p x) : X → K × Y` is a closed topological embedding. -/
theorem isClosedEmbedding_prodMk_of_isProperMap
    {X : Type u} {K : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace Y] [T2Space K]
    {q : X → K} {p : X → Y}
    (hq : Topology.IsEmbedding q) (hp : IsProperMap p) :
    Topology.IsClosedEmbedding (fun x : X ↦ (q x, p x)) := by
  have hCont : Continuous (fun x : X ↦ (q x, p x)) := hq.continuous.prodMk hp.continuous
  have hInj : Function.Injective (fun x : X ↦ (q x, p x)) :=
    fun _ _ h ↦ hq.injective (congrArg Prod.fst h)
  have hClosed2 : IsClosedMap (Prod.map (id : K → K) p) :=
    (isProperMap_id.prodMap hp).isClosedMap
  have hClosed : IsClosedMap (fun x : X ↦ (q x, p x)) := by
    have hComp : (fun x : X ↦ (q x, p x)) =
        Prod.map (id : K → K) p ∘ (fun x : X ↦ (q x, x)) := rfl
    rw [hComp]
    exact hClosed2.comp (isClosedMap_graph_swap hq.continuous)
  exact .of_continuous_injective_isClosedMap hCont hInj hClosed

/-- **Graph closed-embedding criterion (`IsUniversallyClosed` form).** Let `q : X → K` be a
topological embedding into a Hausdorff space `K` and let `p : C(X, Y)` be universally closed in the
sense of HTT Definition 7.3.1.14 (`TopologicalProperMaps.IsUniversallyClosed`). Then
`x ↦ (q x, p x) : X → K × Y` is a closed topological embedding. -/
theorem isClosedEmbedding_prodMk_of_isUniversallyClosed
    {X K Y : Type u}
    [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace Y] [T2Space K]
    {q : X → K} (hq : Topology.IsEmbedding q)
    (p : C(X, Y)) (hp : IsUniversallyClosed (TopCat.ofHom p)) :
    Topology.IsClosedEmbedding (fun x : X ↦ (q x, p x)) :=
  isClosedEmbedding_prodMk_of_isProperMap hq ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp)

end GraphClosedEmbedding

/-! ### Section 2: Private `rTop` Simplicial and Prism Coherence Helpers -/

section RTopHelpers

universe u

set_option backward.isDefEq.respectTransparency false

/-- Two geometric morphisms with identical pushforward determine the exact same 1-simplex in
`rTop.{u}`. -/
private theorem geometricMorphismEdge_eq_of_pushforward_eq {A B : SSet.{u + 1}}
    {φ ψ : GeometricMorphism.{u, u + 1} A B} (h : φ.pushforward = ψ.pushforward) :
    geometricMorphismEdge φ = geometricMorphismEdge ψ := by
  apply (cancel_mono rTop.{u}.ι).1
  rw [geometricMorphismEdge_ι, geometricMorphismEdge_ι]
  have hS : toSmallQuasicategory φ.sourceTopos = toSmallQuasicategory ψ.sourceTopos :=
    Subtype.ext rfl
  have hT : toSmallQuasicategory φ.targetTopos = toSmallQuasicategory ψ.targetTopos :=
    Subtype.ext rfl
  have hGen : ∀ {C₁ C₂ D₁ D₂ : SmallQuasicategory.{u + 1}} (hc : C₁ = C₂) (hd : D₁ = D₂)
      (f : C₁.1 ⟶ D₁.1) (g : C₂.1 ⟶ D₂.1),
      f = eqToHom (congrArg Subtype.val hc) ≫ g ≫ eqToHom (congrArg Subtype.val hd).symm →
      ((catInfinity.edgeEquiv.{u + 1} C₁ D₁).symm f).val =
        ((catInfinity.edgeEquiv.{u + 1} C₂ D₂).symm g).val := by
    rintro C₁ _ D₁ _ rfl rfl f g hfg
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hfg
    rw [hfg]
  exact hGen hS hT φ.pushforward ψ.pushforward (by simpa using h)

/-- Extract a `GeometricMorphism` with prescribed target ∞-topos `B` from an edge `e : Δ[1] ⟶ rTop.{u}`
whose target vertex in `largeCatInfinity.{u}` corresponds to `toSmallQuasicategory hB`. -/
private theorem exists_geometricMorphismEdge_with_target
    (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u})
    {B : SSet.{u + 1}} (hB : IsInfinityTopos.{u, u + 1} B)
    (htgt : catInfinity.vertexEquiv.{u + 1}
      ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) =
      toSmallQuasicategory hB) :
    ∃ (A : SSet.{u + 1}) (f : GeometricMorphism.{u, u + 1} A B),
      geometricMorphismEdge f = e := by
  let s : (rTop.{u} : SSet.{u + 2}) _⦋1⦌ := SSet.yonedaEquiv e
  have hs_val : s.1 = SSet.yonedaEquiv (e ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  obtain ⟨p, hp⟩ := isGeometricMorphismEdge_of_mem_rTop s
  have hB_eq : toSmallQuasicategory p.targetTopos = toSmallQuasicategory hB := by
    have h0 : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 s.1) =
        toSmallQuasicategory p.targetTopos := Subtype.ext rfl
    rw [← h0, hs_val]
    exact htgt
  have hCar : vertexCarrier ((largeCatInfinity.{u}).δ 0 s.1) = B :=
    congrArg Subtype.val hB_eq
  let f : GeometricMorphism.{u, u + 1} (vertexCarrier ((largeCatInfinity.{u}).δ 1 s.1)) B :=
    hCar ▸ p
  refine ⟨_, f, ?_⟩
  apply (cancel_mono rTop.{u}.ι).1
  rw [geometricMorphismEdge_ι]
  have hGen : ∀ {Y₂ : SSet.{u + 1}} (hy : vertexCarrier ((largeCatInfinity.{u}).δ 0 s.1) = Y₂),
      ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory (hy ▸ p).sourceTopos)
        (toSmallQuasicategory (hy ▸ p).targetTopos)).symm (hy ▸ p).pushforward).val =
      SSet.yonedaEquiv.symm s.1 := by
    rintro _ rfl
    rw [hp]
    exact congrArg Subtype.val
      ((catInfinity.edgeEquiv.{u + 1} _ _).symm_apply_apply (coherentEdgeOfSimplex s.1))
  exact (hGen hCar).trans (by rw [hs_val, Equiv.symm_apply_apply])

/-- Extract a `GeometricMorphism` with prescribed source `A` and target `B` from an edge
`e : Δ[1] ⟶ rTop.{u}` with matching endpoints. -/
private theorem exists_geometricMorphismEdge_with_endpoints
    (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u})
    {A B : SSet.{u + 1}} (hA : IsInfinityTopos.{u, u + 1} A) (hB : IsInfinityTopos.{u, u + 1} B)
    (hsrc : catInfinity.vertexEquiv.{u + 1}
      ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) =
      toSmallQuasicategory hA)
    (htgt : catInfinity.vertexEquiv.{u + 1}
      ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) =
      toSmallQuasicategory hB) :
    ∃ f : GeometricMorphism.{u, u + 1} A B, geometricMorphismEdge f = e := by
  let s : (rTop.{u} : SSet.{u + 2}) _⦋1⦌ := SSet.yonedaEquiv e
  have hs_val : s.1 = SSet.yonedaEquiv (e ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  obtain ⟨p, hp⟩ := isGeometricMorphismEdge_of_mem_rTop s
  have hA_car : vertexCarrier ((largeCatInfinity.{u}).δ 1 s.1) = A := by
    have h1 : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 s.1) =
        toSmallQuasicategory p.sourceTopos := Subtype.ext rfl
    exact congrArg Subtype.val (h1.symm.trans (hs_val ▸ hsrc))
  have hB_car : vertexCarrier ((largeCatInfinity.{u}).δ 0 s.1) = B := by
    have h0 : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 s.1) =
        toSmallQuasicategory p.targetTopos := Subtype.ext rfl
    exact congrArg Subtype.val (h0.symm.trans (hs_val ▸ htgt))
  have hGen : ∀ {X₂ Y₂ : SSet.{u + 1}}
      (hx : vertexCarrier ((largeCatInfinity.{u}).δ 1 s.1) = X₂)
      (hy : vertexCarrier ((largeCatInfinity.{u}).δ 0 s.1) = Y₂),
      ∃ f : GeometricMorphism.{u, u + 1} X₂ Y₂,
        ((catInfinity.edgeEquiv.{u + 1} (toSmallQuasicategory f.sourceTopos)
          (toSmallQuasicategory f.targetTopos)).symm f.pushforward).val =
        SSet.yonedaEquiv.symm s.1 := by
    rintro _ _ rfl rfl
    refine ⟨p, ?_⟩
    rw [hp]
    exact congrArg Subtype.val
      ((catInfinity.edgeEquiv.{u + 1} _ _).symm_apply_apply (coherentEdgeOfSimplex s.1))
  obtain ⟨f, hf⟩ := hGen hA_car hB_car
  refine ⟨f, ?_⟩
  apply (cancel_mono rTop.{u}.ι).1
  rw [geometricMorphismEdge_ι]
  exact hf.trans (by rw [hs_val, Equiv.symm_apply_apply])

/-- If `squareTopEdge σ = geometricMorphismEdge φ` and `φ.pushforward` is a categorical equivalence,
then `squareTop σ` is a categorical equivalence. -/
private theorem categoricalEquivalences_squareTop_of_edge
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    {A B : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} A B)
    (hTop : squareTopEdge σ = geometricMorphismEdge φ)
    (hφ : SSet.categoricalEquivalences φ.pushforward) :
    SSet.categoricalEquivalences (ProperGeometricMorphisms.squareTop σ) := by
  dsimp only [ProperGeometricMorphisms.squareTop]
  refine SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ ?_ (SSet.categoricalEquivalences.of_isIso _))
  rw [hTop]
  obtain ⟨_, _, hfun⟩ := edgeFunctor_geometricMorphismEdge φ
  rw [hfun]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ hφ (SSet.categoricalEquivalences.of_isIso _))

/-- If `squareBottomEdge σ = geometricMorphismEdge φ` and `φ.pushforward` is a categorical
equivalence, then `squareBottom σ` is a categorical equivalence. -/
private theorem categoricalEquivalences_squareBottom_of_edge
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    {A B : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} A B)
    (hBot : squareBottomEdge σ = geometricMorphismEdge φ)
    (hφ : SSet.categoricalEquivalences φ.pushforward) :
    SSet.categoricalEquivalences (ProperGeometricMorphisms.squareBottom σ) := by
  dsimp only [ProperGeometricMorphisms.squareBottom]
  refine SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ ?_ (SSet.categoricalEquivalences.of_isIso _))
  rw [hBot]
  obtain ⟨_, _, hfun⟩ := edgeFunctor_geometricMorphismEdge φ
  rw [hfun]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ hφ (SSet.categoricalEquivalences.of_isIso _))

/-- Precomposing a proper geometric morphism `ψ : A' ⟶ B` up to homotopy with a categorical
equivalence `e : A ⟶ A'` yields a proper geometric morphism `φ : A ⟶ B`. -/
private theorem isProperGeometricMorphism_of_precomp_equivalence
    {A A' B : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} A B)
    (ψ : GeometricMorphism.{u, u + 1} A' B)
    {e : A ⟶ A'} (he : SSet.categoricalEquivalences e)
    (hEq : AreHomotopic (e ≫ ψ.pushforward) φ.pushforward)
    (hψ : IsProperGeometricMorphism ψ) :
    IsProperGeometricMorphism φ := by
  obtain ⟨φe, rfl, -, -⟩ := exists_geometricMorphism_of_equivalence φ.sourceTopos ψ.sourceTopos he
  obtain ⟨σ, hTop, hBot, hLeft, hRight⟩ := exists_toposSquare_of_areHomotopic
    φe φ ψ (identityGeometricMorphism ψ.targetTopos)
    (by simpa [identityGeometricMorphism] using hEq)
  exact isProperGeometricMorphism_of_isPullbackSquare σ
    (isPullbackSquare_of_isEquivalence_horizontal σ
      (categoricalEquivalences_squareTop_of_edge σ φe hTop he)
      (categoricalEquivalences_squareBottom_of_edge σ _ hBot
        (SSet.categoricalEquivalences.id_mem B)))
    hLeft hRight hψ

/-! #### Simplicial face/degeneracy identities and horn fillings -/

private theorem δ_comp_δ_eq {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3))
    (i' : Fin (n + 2)) (j' : Fin (n + 3))
    (h : ∀ k : Fin (n + 1), j.succAbove (i.succAbove k) = j'.succAbove (i'.succAbove k)) :
    (stdSimplex.δ i ≫ stdSimplex.δ j : (Δ[n] : SSet.{u + 2}) ⟶ Δ[n + 2]) =
      stdSimplex.δ i' ≫ stdSimplex.δ j' := by
  change stdSimplex.map (SimplexCategory.δ i) ≫ stdSimplex.map (SimplexCategory.δ j) =
    stdSimplex.map (SimplexCategory.δ i') ≫ stdSimplex.map (SimplexCategory.δ j')
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg stdSimplex.map
  ext k; exact congrArg Fin.val (h k)

private theorem δ_comp_σ_eq_const {X : SSet.{u + 2}} (e : (Δ[1] : SSet.{u + 2}) ⟶ X)
    (v : X _⦋0⦌) (hv : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) = v) :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ e = SSet.const v := by
  have h1 : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) :
      (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
        stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg stdSimplex.map
    ext k; fin_cases k <;> rfl
  rw [← Category.assoc, h1, Category.assoc]
  have h2 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const v := by
    apply SSet.yonedaEquiv.injective
    rw [hv, SSet.yonedaEquiv_const]
  rw [h2, SSet.comp_const]

private theorem δ_comp_σ_id_std (i : Fin 3) (j : Fin 2)
    (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 ⦋1⦌) :
    (stdSimplex.δ i ≫ stdSimplex.σ j : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) = 𝟙 Δ[1] := by
  rw [← stdSimplex.map_id]
  change stdSimplex.map (SimplexCategory.δ i) ≫ stdSimplex.map (SimplexCategory.σ j) =
    stdSimplex.map (𝟙 ⦋1⦌)
  rw [← Functor.map_comp, h]

private theorem δ_zero_σ_zero_std :
    (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) :
      (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) = 𝟙 Δ[1] :=
  δ_comp_σ_id_std 0 0 (by ext k; fin_cases k <;> rfl)

private theorem δ_one_σ_zero_std :
    (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) :
      (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) = 𝟙 Δ[1] :=
  δ_comp_σ_id_std 1 0 (by ext k; fin_cases k <;> rfl)

private theorem horizontalArrowDiagram_braiding_uncurry {A X : SSet.{u + 2}}
    (T : A ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj X) :
    horizontalArrowDiagram ((β_ A (Δ[1] : SSet.{u + 2})).hom ≫ uncurry T) = T := by
  apply uncurry_injective
  apply (cancel_epi (β_ A (Δ[1] : SSet.{u + 2})).hom).1
  exact uncurry_horizontalArrowDiagram _

private theorem horizontalArrowDiagram_squareFace {X : SSet.{u + 2}}
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ X) :
    stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram P =
      horizontalArrowDiagram (rightSquareInclusion ≫ P) ∧
    stdSimplex.δ (1 : Fin 3) ≫ horizontalArrowDiagram P =
      horizontalArrowDiagram (outerSquareInclusion ≫ P) ∧
    stdSimplex.δ (2 : Fin 3) ≫ horizontalArrowDiagram P =
      horizontalArrowDiagram (leftSquareInclusion ≫ P) :=
  ⟨(horizontalArrowDiagram_comp (stdSimplex.δ (0 : Fin 3)) P).symm,
   (horizontalArrowDiagram_comp (stdSimplex.δ (1 : Fin 3)) P).symm,
   (horizontalArrowDiagram_comp (stdSimplex.δ (2 : Fin 3)) P).symm⟩

private theorem uncurry_prism_faces {X : SSet.{u + 2}}
    (T : (Δ[2] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj X) :
    let P := (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry T
    leftSquareInclusion ≫ P =
      (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (2 : Fin 3) ≫ T) ∧
    rightSquareInclusion ≫ P =
      (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (0 : Fin 3) ≫ T) ∧
    outerSquareInclusion ≫ P =
      (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (1 : Fin 3) ≫ T) := by
  intro P
  have hP : horizontalArrowDiagram P = T := horizontalArrowDiagram_braiding_uncurry T
  have hface (k : Fin 3) :
      ((stdSimplex.δ k ▷ (Δ[1] : SSet.{u + 2})) ≫ P) =
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ k ≫ T) := by
    rw [← uncurry_horizontalArrowDiagram ((stdSimplex.δ k ▷ Δ[1]) ≫ P),
      horizontalArrowDiagram_comp, hP]
  exact ⟨hface 2, hface 0, hface 1⟩

private theorem horizontalArrowDiagram_target_eq_squareBottomEdge
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    horizontalArrowDiagram σ ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1 = squareBottomEdge σ :=
  horizontalArrowDiagram_endpoint_one σ

private theorem horizontalArrowDiagram_source_eq_squareTopEdge
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    horizontalArrowDiagram σ ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 0 = squareTopEdge σ :=
  horizontalArrowDiagram_endpoint_zero σ

private theorem horizontalArrowDiagram_vertex_two {X : SSet.{u + 2}}
    (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ X) :
    (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom ≫
        uncurry (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ horizontalArrowDiagram R) =
      snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ leftCylinderEndpoint 1 Δ[1] ≫ rightSquareInclusion ≫ R := by
  have hShape : (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) =
      snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ leftCylinderEndpoint 1 Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      apply stdSimplex.ext; intro k
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (x.down.toOrderHom k) = 1
      have hx : x.down.toOrderHom k = 0 := Fin.eq_zero _
      rw [hx]; rfl
    · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      rfl
  rw [(horizontalArrowDiagram_squareFace R).1, uncurry_natural_left,
    ← BraidedCategory.braiding_naturality_left_assoc, uncurry_horizontalArrowDiagram,
    ← Category.assoc (snd _ _), ← hShape]

/-- Fill an inner horn `Λ[3, 2] ⟶ C` in a quasicategory `C`. -/
private theorem exists_threeSimplex_of_horn32 {C : SSet.{u + 2}} [C.Quasicategory]
    (f₀ f₁ f₃ : (Δ[2] : SSet.{u + 2}) ⟶ C)
    (h01 : stdSimplex.δ (0 : Fin 3) ≫ f₁ = stdSimplex.δ (0 : Fin 3) ≫ f₀)
    (h03 : stdSimplex.δ (0 : Fin 3) ≫ f₃ = stdSimplex.δ (2 : Fin 3) ≫ f₀)
    (h13 : stdSimplex.δ (1 : Fin 3) ≫ f₃ = stdSimplex.δ (2 : Fin 3) ≫ f₁) :
    ∃ σ : (Δ[3] : SSet.{u + 2}) ⟶ C,
      stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ ∧
      stdSimplex.δ (1 : Fin 4) ≫ σ = f₁ ∧
      stdSimplex.δ (3 : Fin 4) ≫ σ = f₃ := by
  let faces : ∀ j : Fin 4, j ≠ (2 : Fin 4) → ((Δ[2] : SSet.{u + 2}) ⟶ C) :=
    fun j _ ↦ if j = 0 then f₀ else if j = 1 then f₁ else f₃
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact h01.symm
    · exact h03.symm
    · exact h13.symm
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling (n := 3) (i := 2)
    (by decide) (by decide) hcompat.desc
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [← horn.ι_ι (2 : Fin 4) 0 (by decide), Category.assoc, ← hσ]
    exact hcompat.ι_desc 0 (by decide)
  · rw [← horn.ι_ι (2 : Fin 4) 1 (by decide), Category.assoc, ← hσ]
    exact hcompat.ι_desc 1 (by decide)
  · rw [← horn.ι_ι (2 : Fin 4) 3 (by decide), Category.assoc, ← hσ]
    exact hcompat.ι_desc 3 (by decide)

/-- Fill an inner horn `Λ[2, 1] ⟶ C` in a quasicategory `C`. -/
private theorem exists_twoSimplex_of_horn21 {C : SSet.{u + 2}} [C.Quasicategory]
    (d₀ d₂ : (Δ[1] : SSet.{u + 2}) ⟶ C)
    (h02 : stdSimplex.δ (1 : Fin 2) ≫ d₀ = stdSimplex.δ (0 : Fin 2) ≫ d₂) :
    ∃ τ : (Δ[2] : SSet.{u + 2}) ⟶ C,
      stdSimplex.δ (0 : Fin 3) ≫ τ = d₀ ∧
      stdSimplex.δ (2 : Fin 3) ≫ τ = d₂ := by
  let faces : ∀ j : Fin 3, j ≠ (1 : Fin 3) → ((Δ[1] : SSet.{u + 2}) ⟶ C) :=
    fun j _ ↦ if j = 0 then d₀ else d₂
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    exact h02
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling (n := 2) (i := 1)
    (by decide) (by decide) hcompat.desc
  refine ⟨τ, ?_, ?_⟩
  · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hτ]
    exact hcompat.ι_desc 0 (by decide)
  · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hτ]
    exact hcompat.ι_desc 2 (by decide)

/-- Fill an inner horn `Λ[2, 1]` in `E` over `b : Δ[2] ⟶ S` along an inner fibration `p : E ⟶ S`. -/
private theorem exists_lift_horn21 {E S : SSet.{u + 2}} (p : E ⟶ S) [InnerFibration p]
    (d₀ d₂ : (Δ[1] : SSet.{u + 2}) ⟶ E) (b : (Δ[2] : SSet.{u + 2}) ⟶ S)
    (h02 : stdSimplex.δ (1 : Fin 2) ≫ d₀ = stdSimplex.δ (0 : Fin 2) ≫ d₂)
    (hp0 : d₀ ≫ p = stdSimplex.δ (0 : Fin 3) ≫ b)
    (hp2 : d₂ ≫ p = stdSimplex.δ (2 : Fin 3) ≫ b) :
    ∃ τ : (Δ[2] : SSet.{u + 2}) ⟶ E,
      stdSimplex.δ (0 : Fin 3) ≫ τ = d₀ ∧
      stdSimplex.δ (2 : Fin 3) ≫ τ = d₂ ∧
      τ ≫ p = b := by
  let faces : ∀ j : Fin 3, j ≠ (1 : Fin 3) → ((Δ[1] : SSet.{u + 2}) ⟶ E) :=
    fun j _ ↦ if j = 0 then d₀ else d₂
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    exact h02
  have hsq : CommSq hcompat.desc (horn 2 (1 : Fin 3)).ι p b := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hcompat.ι_desc j hj, horn.ι_ι_assoc]
    fin_cases j <;> try contradiction
    · exact hp0
    · exact hp2⟩
  have hlift : HasLiftingProperty (horn 2 (1 : Fin 3)).ι p :=
    (innerFibration_iff p).1 inferInstance (horn 2 (1 : Fin 3)).ι ⟨1, by decide, by decide⟩
  obtain ⟨l⟩ := (hlift.sq_hasLift hsq).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, l.fac_left]
    exact hcompat.ι_desc 0 (by decide)
  · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, l.fac_left]
    exact hcompat.ι_desc 2 (by decide)

/-- Fill an inner horn `Λ[3, 1]` in `E` over `b : Δ[3] ⟶ S` along an inner fibration `p : E ⟶ S`. -/
private theorem exists_lift_horn31 {E S : SSet.{u + 2}} (p : E ⟶ S) [InnerFibration p]
    (f₀ f₂ f₃ : (Δ[2] : SSet.{u + 2}) ⟶ E) (b : (Δ[3] : SSet.{u + 2}) ⟶ S)
    (h02 : stdSimplex.δ (0 : Fin 3) ≫ f₂ = stdSimplex.δ (1 : Fin 3) ≫ f₀)
    (h03 : stdSimplex.δ (0 : Fin 3) ≫ f₃ = stdSimplex.δ (2 : Fin 3) ≫ f₀)
    (h23 : stdSimplex.δ (2 : Fin 3) ≫ f₃ = stdSimplex.δ (2 : Fin 3) ≫ f₂)
    (hp0 : f₀ ≫ p = stdSimplex.δ (0 : Fin 4) ≫ b)
    (hp2 : f₂ ≫ p = stdSimplex.δ (2 : Fin 4) ≫ b)
    (hp3 : f₃ ≫ p = stdSimplex.δ (3 : Fin 4) ≫ b) :
    ∃ σ : (Δ[3] : SSet.{u + 2}) ⟶ E,
      stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ ∧
      stdSimplex.δ (2 : Fin 4) ≫ σ = f₂ ∧
      stdSimplex.δ (3 : Fin 4) ≫ σ = f₃ ∧
      σ ≫ p = b := by
  let faces : ∀ j : Fin 4, j ≠ (1 : Fin 4) → ((Δ[2] : SSet.{u + 2}) ⟶ E) :=
    fun j _ ↦ if j = 0 then f₀ else if j = 2 then f₂ else f₃
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact h02.symm
    · exact h03.symm
    · exact h23.symm
  have hsq : CommSq hcompat.desc (horn 3 (1 : Fin 4)).ι p b := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hcompat.ι_desc j hj, horn.ι_ι_assoc]
    fin_cases j <;> try contradiction
    · exact hp0
    · exact hp2
    · exact hp3⟩
  have hlift : HasLiftingProperty (horn 3 (1 : Fin 4)).ι p :=
    (innerFibration_iff p).1 inferInstance (horn 3 (1 : Fin 4)).ι ⟨1, by decide, by decide⟩
  obtain ⟨l⟩ := (hlift.sq_hasLift hsq).exists_lift
  refine ⟨l.l, ?_, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (1 : Fin 4) 0 (by decide), Category.assoc, l.fac_left]
    exact hcompat.ι_desc 0 (by decide)
  · rw [← horn.ι_ι (1 : Fin 4) 2 (by decide), Category.assoc, l.fac_left]
    exact hcompat.ι_desc 2 (by decide)
  · rw [← horn.ι_ι (1 : Fin 4) 3 (by decide), Category.assoc, l.fac_left]
    exact hcompat.ι_desc 3 (by decide)

/-- Fill a last outer horn `Λ[2, 2]` in `E` over `b : Δ[2] ⟶ S` when `d₀` is `p`-Cartesian. -/
private theorem exists_lift_horn22_of_isCartesian {E S : SSet.{u + 2}} (p : E ⟶ S)
    (d₀ d₁ : (Δ[1] : SSet.{u + 2}) ⟶ E) (b : (Δ[2] : SSet.{u + 2}) ⟶ S)
    (hc : IsCartesianEdge p d₀)
    (h01 : stdSimplex.δ (0 : Fin 2) ≫ d₀ = stdSimplex.δ (0 : Fin 2) ≫ d₁)
    (hp0 : d₀ ≫ p = stdSimplex.δ (0 : Fin 3) ≫ b)
    (hp1 : d₁ ≫ p = stdSimplex.δ (1 : Fin 3) ≫ b) :
    ∃ τ : (Δ[2] : SSet.{u + 2}) ⟶ E,
      stdSimplex.δ (0 : Fin 3) ≫ τ = d₀ ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ = d₁ ∧
      τ ≫ p = b := by
  let faces : ∀ j : Fin 3, j ≠ (2 : Fin 3) → ((Δ[1] : SSet.{u + 2}) ⟶ E) :=
    fun j _ ↦ if j = 0 then d₀ else d₁
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    exact h01
  have hsq : CommSq hcompat.desc (horn 2 (2 : Fin 3)).ι p b := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hcompat.ι_desc j hj, horn.ι_ι_assoc]
    fin_cases j <;> try contradiction
    · exact hp0
    · exact hp1⟩
  have hlast : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u + 2} 0 ≫
      hcompat.desc = d₀ := by
    rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_zero_eq]
    exact hcompat.ι_desc 0 (by decide)
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p d₀).1 hc 0 hsq hlast).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), Category.assoc]
    exact (congrArg (horn.ι (2 : Fin 3) 0 (by decide) ≫ ·) l.fac_left).trans
      (hcompat.ι_desc 0 (by decide))
  · rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), Category.assoc]
    exact (congrArg (horn.ι (2 : Fin 3) 1 (by decide) ≫ ·) l.fac_left).trans
      (hcompat.ι_desc 1 (by decide))

/-- Fill a last outer horn `Λ[3, 3]` in `E` over `b : Δ[3] ⟶ S` when `δ 0 ≫ f₀` is `p`-Cartesian. -/
private theorem exists_lift_horn33_of_isCartesian {E S : SSet.{u + 2}} (p : E ⟶ S)
    (f₀ f₁ f₂ : (Δ[2] : SSet.{u + 2}) ⟶ E) (b : (Δ[3] : SSet.{u + 2}) ⟶ S)
    (hc : IsCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ f₀))
    (h01 : stdSimplex.δ (0 : Fin 3) ≫ f₁ = stdSimplex.δ (0 : Fin 3) ≫ f₀)
    (h02 : stdSimplex.δ (0 : Fin 3) ≫ f₂ = stdSimplex.δ (1 : Fin 3) ≫ f₀)
    (h12 : stdSimplex.δ (1 : Fin 3) ≫ f₂ = stdSimplex.δ (1 : Fin 3) ≫ f₁)
    (hp0 : f₀ ≫ p = stdSimplex.δ (0 : Fin 4) ≫ b)
    (hp1 : f₁ ≫ p = stdSimplex.δ (1 : Fin 4) ≫ b)
    (hp2 : f₂ ≫ p = stdSimplex.δ (2 : Fin 4) ≫ b) :
    ∃ σ : (Δ[3] : SSet.{u + 2}) ⟶ E,
      stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ ∧
      stdSimplex.δ (1 : Fin 4) ≫ σ = f₁ ∧
      stdSimplex.δ (2 : Fin 4) ≫ σ = f₂ ∧
      σ ≫ p = b := by
  let faces : ∀ j : Fin 4, j ≠ (3 : Fin 4) → ((Δ[2] : SSet.{u + 2}) ⟶ E) :=
    fun j _ ↦ if j = 0 then f₀ else if j = 1 then f₁ else f₂
  have hcompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact h01.symm
    · exact h02.symm
    · exact h12.symm
  have hsq : CommSq hcompat.desc (horn 3 (3 : Fin 4)).ι p b := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hcompat.ι_desc j hj, horn.ι_ι_assoc]
    fin_cases j <;> try contradiction
    · exact hp0
    · exact hp1
    · exact hp2⟩
  have hlastEdge : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u + 2} 1 =
      stdSimplex.δ (0 : Fin 3) ≫ horn.ι (3 : Fin 4) 0 (by decide) := by
    apply (cancel_mono (horn 3 (3 : Fin 4)).ι).1
    refine (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion 1).trans ?_
    rw [Category.assoc, horn.ι_ι]
    change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      stdSimplex.map (SimplexCategory.δ (0 : Fin 4))
    rw [← Functor.map_comp]
    apply congrArg stdSimplex.map
    ext i : 3
    fin_cases i <;> decide
  have hlast : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u + 2} 1 ≫
      hcompat.desc = stdSimplex.δ (0 : Fin 3) ≫ f₀ := by
    rw [hlastEdge, Category.assoc]
    exact congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) (hcompat.ι_desc 0 (by decide))
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p _).1 hc 1 hsq hlast).exists_lift
  refine ⟨l.l, ?_, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (3 : Fin 4) 0 (by decide), Category.assoc]
    exact (congrArg (horn.ι (3 : Fin 4) 0 (by decide) ≫ ·) l.fac_left).trans
      (hcompat.ι_desc 0 (by decide))
  · rw [← horn.ι_ι (3 : Fin 4) 1 (by decide), Category.assoc]
    exact (congrArg (horn.ι (3 : Fin 4) 1 (by decide) ≫ ·) l.fac_left).trans
      (hcompat.ι_desc 1 (by decide))
  · rw [← horn.ι_ι (3 : Fin 4) 2 (by decide), Category.assoc]
    exact (congrArg (horn.ι (3 : Fin 4) 2 (by decide) ≫ ·) l.fac_left).trans
      (hcompat.ι_desc 2 (by decide))

private theorem horizontal_categoricalEquivalences_of_cartesian_triangle
    (T : (Δ[2] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2}))
    (hd0 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (stdSimplex.δ (0 : Fin 3) ≫ T))
    (hd1 : IsCartesianEdge (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1)
      (stdSimplex.δ (1 : Fin 3) ≫ T))
    (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (hdeg : (stdSimplex.δ (2 : Fin 3) ≫ T) ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1 =
      SSet.const v) :
    SSet.categoricalEquivalences (ProperGeometricMorphisms.squareTop
      ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (2 : Fin 3) ≫ T))) ∧
    SSet.categoricalEquivalences (ProperGeometricMorphisms.squareBottom
      ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (2 : Fin 3) ≫ T))) := by
  let E := (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})
  let t := arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1
  have : E.Quasicategory := functorSimplicialSet_quasicategory _ _
  have : InnerFibration t := arrowTarget_innerFibration
  let v₀ := T.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let v₁ := T.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let v₂ := T.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2)
  have hv_eq (i : Fin 3) (j : Fin 2) (k : Fin 3)
      (h : SimplexCategory.δ j ≫ SimplexCategory.δ i = SimplexCategory.const ⦋0⦌ ⦋2⦌ k) :
      E.δ j (SSet.yonedaEquiv (stdSimplex.δ i ≫ T)) =
        T.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    change SSet.yonedaEquiv ((stdSimplex.map (SimplexCategory.δ j) ≫
      stdSimplex.map (SimplexCategory.δ i)) ≫ T) = _
    rw [← Functor.map_comp, h, SSet.yonedaEquiv_comp]
    apply congrArg (T.app (op ⦋0⦌))
    exact stdSimplex.objEquiv.injective (by ext x; fin_cases x; rfl)
  let f₂ : Edge v₀ v₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T))
    (hv_eq 2 1 0 (by ext x; fin_cases x; rfl)) (hv_eq 2 0 1 (by ext x; fin_cases x; rfl))
  let f₀ : Edge v₁ v₂ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ T))
    (hv_eq 0 1 1 (by ext x; fin_cases x; rfl)) (hv_eq 0 0 2 (by ext x; fin_cases x; rfl))
  let f₁ : Edge v₀ v₂ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ T))
    (hv_eq 1 1 0 (by ext x; fin_cases x; rfl)) (hv_eq 1 0 2 (by ext x; fin_cases x; rfl))
  have hcomp : homMk f₂ ≫ homMk f₀ = homMk f₁ :=
    SSet.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv T)
        (stdSimplex.yonedaEquiv_δ_comp _ _).symm
        (stdSimplex.yonedaEquiv_δ_comp _ _).symm
        (stdSimplex.yonedaEquiv_δ_comp _ _).symm)
  have hc0 : IsCartesianHom t (homMk f₀) :=
    (isCartesianHom_homMk_iff f₀).2 (by simpa [f₀] using hd0)
  have hc1 : IsCartesianHom t (homMk f₁) :=
    (isCartesianHom_homMk_iff f₁).2 (by simpa [f₁] using hd1)
  have hc2 : IsCartesianHom t (homMk f₂) := by
    rw [← hc0.comp_iff, hcomp]; exact hc1
  have hBaseIso : IsIso ((mapHomotopyCategory t).map (homMk f₂)) := by
    change IsIso (homMk (f₂.map t))
    have hmap_eq : (f₂.map t).edge = (rTop.{u} : SSet.{u + 2}).σ 0 v := by
      have h1 : SSet.yonedaEquiv.symm (f₂.map t).edge = SSet.const v := by
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]; simpa [f₂] using hdeg
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [Equiv.apply_symm_apply, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const] at h2
      exact h2
    exact (isIso_homMk_iff_nonempty_invStruct (f₂.map t)).2
      ⟨(Edge.InvStruct.invStructId v).ofEq hmap_eq.symm⟩
  have hf₂Iso : IsIso (homMk f₂) := hc2.isIso hBaseIso
  let sq := (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry (stdSimplex.δ (2 : Fin 3) ≫ T)
  have hHoriz : horizontalArrowDiagram sq = stdSimplex.δ (2 : Fin 3) ≫ T :=
    horizontalArrowDiagram_braiding_uncurry _
  have hEdgeIso : ∀ (ep : E ⟶ rTop.{u}) (side : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u}),
      stdSimplex.δ (2 : Fin 3) ≫ T ≫ ep = side →
      SSet.categoricalEquivalences (edgeFunctor (SSet.yonedaEquiv (side ≫ rTop.{u}.ι))) := by
    intro ep side hside
    have hiso1 : IsIso (homMk (f₂.map ep)) :=
      show IsIso ((mapHomotopyCategory ep).map (homMk f₂)) from inferInstance
    have hedge : (f₂.map ep).edge = SSet.yonedaEquiv side := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
      have hf₂e : SSet.yonedaEquiv.symm f₂.edge = stdSimplex.δ (2 : Fin 3) ≫ T :=
        Equiv.symm_apply_apply _ _
      rw [hf₂e, Category.assoc, hside]
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (f₂.map ep)).1 hiso1
    have hiso2 : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv side))) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq hedge⟩
    have hsub : (SSet.yonedaEquiv side).1 = SSet.yonedaEquiv (side ≫ rTop.{u}.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    rw [← hsub]
    exact (isIso_homMk_rTop_iff _).1 hiso2
  have hTopRaw : SSet.categoricalEquivalences
      (edgeFunctor (SSet.yonedaEquiv (squareTopEdge sq ≫ rTop.{u}.ι))) :=
    hEdgeIso (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 0) (squareTopEdge sq) (by
      rw [← Category.assoc, ← hHoriz, horizontalArrowDiagram_endpoint_zero]; rfl)
  have hBotRaw : SSet.categoricalEquivalences
      (edgeFunctor (SSet.yonedaEquiv (squareBottomEdge sq ≫ rTop.{u}.ι))) :=
    hEdgeIso (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1) (squareBottomEdge sq) (by
      rw [← Category.assoc, ← hHoriz, horizontalArrowDiagram_endpoint_one]; rfl)
  exact
    ⟨SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hTopRaw (SSet.categoricalEquivalences.of_isIso _)),
     SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hBotRaw (SSet.categoricalEquivalences.of_isIso _))⟩

/-! #### Comparison of Cartesian rectangles over arbitrary targets via `Λ[3, 2]` -/

/-- Base simplex data connecting two 2-simplices `b_can, b_R : Δ[2] ⟶ C` that share their `(0 → 1)`
and `(1 → 2)` faces (`f_edge` and `h_edge`), requiring no finality hypothesis on the target vertex. -/
private structure SharedEdgeBaseComparison {C : SSet.{u + 2}}
    (b_can b_R : (Δ[2] : SSet.{u + 2}) ⟶ C) (f_edge : (Δ[1] : SSet.{u + 2}) ⟶ C)
    (y' y'' : C _⦋0⦌) where
  b_tri0 : (Δ[2] : SSet.{u + 2}) ⟶ C
  b_tri1 : (Δ[2] : SSet.{u + 2}) ⟶ C
  b_tet0 : (Δ[3] : SSet.{u + 2}) ⟶ C
  b_tet1 : (Δ[3] : SSet.{u + 2}) ⟶ C
  b_diag : (Δ[2] : SSet.{u + 2}) ⟶ C
  tri0_0 : stdSimplex.δ (0 : Fin 3) ≫ b_tri0 = stdSimplex.δ (0 : Fin 3) ≫ b_can
  tri0_1 : stdSimplex.δ (1 : Fin 3) ≫ b_tri0 = stdSimplex.δ (0 : Fin 3) ≫ b_R
  tri0_2 : stdSimplex.δ (2 : Fin 3) ≫ b_tri0 = SSet.const y'
  tri1_0 : stdSimplex.δ (0 : Fin 3) ≫ b_tri1 = stdSimplex.δ (1 : Fin 3) ≫ b_can
  tri1_1 : stdSimplex.δ (1 : Fin 3) ≫ b_tri1 = stdSimplex.δ (1 : Fin 3) ≫ b_R
  tri1_2 : stdSimplex.δ (2 : Fin 3) ≫ b_tri1 = SSet.const y''
  tet0_0 : stdSimplex.δ (0 : Fin 4) ≫ b_tet0 = b_can
  tet0_1 : stdSimplex.δ (1 : Fin 4) ≫ b_tet0 = b_diag
  tet0_2 : stdSimplex.δ (2 : Fin 4) ≫ b_tet0 = b_tri1
  tet0_3 : stdSimplex.δ (3 : Fin 4) ≫ b_tet0 = stdSimplex.σ (0 : Fin 2) ≫ f_edge
  tet1_0 : stdSimplex.δ (0 : Fin 4) ≫ b_tet1 = b_tri0
  tet1_1 : stdSimplex.δ (1 : Fin 4) ≫ b_tet1 = b_diag
  tet1_2 : stdSimplex.δ (2 : Fin 4) ≫ b_tet1 = b_R

/-- Construct `SharedEdgeBaseComparison` in any quasicategory `C` via a single `Λ[3, 2]` inner horn
filling when `b_can` and `b_R` share both `δ 2` (`f_edge`) and `δ 0` (`h_edge`). -/
private theorem exists_sharedEdgeBaseComparison {C : SSet.{u + 2}} [C.Quasicategory]
    (b_can b_R : (Δ[2] : SSet.{u + 2}) ⟶ C)
    (f_edge h_edge : (Δ[1] : SSet.{u + 2}) ⟶ C)
    (h_d2_bR : stdSimplex.δ (2 : Fin 3) ≫ b_R = f_edge)
    (h_d2_bcan : stdSimplex.δ (2 : Fin 3) ≫ b_can = f_edge)
    (h_d0_bR : stdSimplex.δ (0 : Fin 3) ≫ b_R = h_edge)
    (h_d0_bcan : stdSimplex.δ (0 : Fin 3) ≫ b_can = h_edge) :
    Nonempty (SharedEdgeBaseComparison b_can b_R f_edge
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f_edge))
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f_edge))) := by
  let y' : C _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f_edge)
  let y'' : C _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f_edge)
  let b_tri0 : (Δ[2] : SSet.{u + 2}) ⟶ C := stdSimplex.σ (0 : Fin 2) ≫ h_edge
  have hy'_hedge : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ h_edge) = y' := by
    dsimp only [y']
    rw [← h_d0_bcan, ← h_d2_bcan, ← Category.assoc, ← Category.assoc,
      δ_comp_δ_eq 1 0 0 2 (by decide)]
  obtain ⟨b_tet0, hb_tet0_0, hb_tet0_1, hb_tet0_3⟩ := exists_threeSimplex_of_horn32
    b_can b_R (stdSimplex.σ (0 : Fin 2) ≫ f_edge)
    (h_d0_bR.trans h_d0_bcan.symm)
    (by rw [← Category.assoc, δ_zero_σ_zero_std, Category.id_comp, h_d2_bcan])
    (by rw [← Category.assoc, δ_one_σ_zero_std, Category.id_comp, h_d2_bR])
  let b_tri1 : (Δ[2] : SSet.{u + 2}) ⟶ C := stdSimplex.δ (2 : Fin 4) ≫ b_tet0
  let b_tet1 : (Δ[3] : SSet.{u + 2}) ⟶ C := stdSimplex.σ (1 : Fin 3) ≫ b_R
  have htet1_0 : stdSimplex.δ (0 : Fin 4) ≫ b_tet1 = b_tri0 := by
    have h0 : (stdSimplex.δ (0 : Fin 4) ≫ stdSimplex.σ (1 : Fin 3) :
        (Δ[2] : SSet.{u + 2}) ⟶ Δ[2]) =
        stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 4)) ≫
          stdSimplex.map (SimplexCategory.σ (1 : Fin 3)) =
        stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫
          stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg stdSimplex.map
      ext k; fin_cases k <;> rfl
    dsimp only [b_tet1, b_tri0]
    rw [← Category.assoc, h0, Category.assoc, h_d0_bR]
  have htet1_1 : stdSimplex.δ (1 : Fin 4) ≫ b_tet1 = b_R := by
    have h1 : (stdSimplex.δ (1 : Fin 4) ≫ stdSimplex.σ (1 : Fin 3) :
        (Δ[2] : SSet.{u + 2}) ⟶ Δ[2]) = 𝟙 Δ[2] := by
      rw [← stdSimplex.map_id]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 4)) ≫
          stdSimplex.map (SimplexCategory.σ (1 : Fin 3)) = stdSimplex.map (𝟙 ⦋2⦌)
      rw [← Functor.map_comp]
      apply congrArg stdSimplex.map
      ext k; fin_cases k <;> rfl
    dsimp only [b_tet1]
    rw [← Category.assoc, h1, Category.id_comp]
  have htet1_2 : stdSimplex.δ (2 : Fin 4) ≫ b_tet1 = b_R := by
    have h2 : (stdSimplex.δ (2 : Fin 4) ≫ stdSimplex.σ (1 : Fin 3) :
        (Δ[2] : SSet.{u + 2}) ⟶ Δ[2]) = 𝟙 Δ[2] := by
      rw [← stdSimplex.map_id]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 4)) ≫
          stdSimplex.map (SimplexCategory.σ (1 : Fin 3)) = stdSimplex.map (𝟙 ⦋2⦌)
      rw [← Functor.map_comp]
      apply congrArg stdSimplex.map
      ext k; fin_cases k <;> rfl
    dsimp only [b_tet1]
    rw [← Category.assoc, h2, Category.id_comp]
  exact ⟨
    { b_tri0 := b_tri0
      b_tri1 := b_tri1
      b_tet0 := b_tet0
      b_tet1 := b_tet1
      b_diag := b_R
      tri0_0 := by
        dsimp only [b_tri0]
        rw [← Category.assoc, δ_zero_σ_zero_std, Category.id_comp, h_d0_bcan]
      tri0_1 := by
        dsimp only [b_tri0]
        rw [← Category.assoc, δ_one_σ_zero_std, Category.id_comp, h_d0_bR]
      tri0_2 := δ_comp_σ_eq_const h_edge y' hy'_hedge
      tri1_0 := by
        dsimp only [b_tri1]
        rw [← Category.assoc, δ_comp_δ_eq 0 2 1 0 (by decide), Category.assoc, hb_tet0_0]
      tri1_1 := by
        dsimp only [b_tri1]
        rw [← Category.assoc, δ_comp_δ_eq 1 2 1 1 (by decide), Category.assoc, hb_tet0_1]
      tri1_2 := by
        dsimp only [b_tri1]
        rw [← Category.assoc, δ_comp_δ_eq 2 2 2 3 (by decide), Category.assoc, hb_tet0_3]
        exact δ_comp_σ_eq_const f_edge y'' rfl
      tet0_0 := hb_tet0_0
      tet0_1 := hb_tet0_1
      tet0_2 := rfl
      tet0_3 := hb_tet0_3
      tet1_0 := htet1_0
      tet1_1 := htet1_1
      tet1_2 := htet1_2 }⟩

/-- Transfer left adjointability from `leftSquareInclusion ≫ R_can` to `leftSquareInclusion ≫ R`
for any two Cartesian rectangles `R_can, R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` sharing their rightmost
vertical edge and both bottom edges `squareBottomEdge (leftSquareInclusion ≫ _)` and
`squareBottomEdge (rightSquareInclusion ≫ _)`. -/
private theorem transfer_leftAdjointable_of_shared_bottom_and_right
    (R_can R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hR_can : IsCartesianRectangle R_can)
    (hR : IsCartesianRectangle R)
    (hRightEq : rectangleRightEdge R_can = rectangleRightEdge R)
    (hBotLEq : squareBottomEdge (leftSquareInclusion ≫ R_can) =
      squareBottomEdge (leftSquareInclusion ≫ R))
    (hBotREq : squareBottomEdge (rightSquareInclusion ≫ R_can) =
      squareBottomEdge (rightSquareInclusion ≫ R))
    (hLeftAdj : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R_can)) :
    IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let E := (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})
  let t : E ⟶ rTop.{u} := arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1
  have : InnerFibration t := arrowTarget_innerFibration
  let F_R : (Δ[2] : SSet.{u + 2}) ⟶ E := horizontalArrowDiagram R
  let F_can : (Δ[2] : SSet.{u + 2}) ⟶ E := horizontalArrowDiagram R_can
  let f_edge := squareBottomEdge (leftSquareInclusion ≫ R)
  let h_edge := squareBottomEdge (rightSquareInclusion ≫ R)
  have h_d2_bR : stdSimplex.δ (2 : Fin 3) ≫ (F_R ≫ t) = f_edge := by
    rw [← Category.assoc, (horizontalArrowDiagram_squareFace R).2.2,
      horizontalArrowDiagram_target_eq_squareBottomEdge]
  have h_d2_bcan : stdSimplex.δ (2 : Fin 3) ≫ (F_can ≫ t) = f_edge := by
    rw [← Category.assoc, (horizontalArrowDiagram_squareFace R_can).2.2,
      horizontalArrowDiagram_target_eq_squareBottomEdge, hBotLEq]
  have h_d0_bR : stdSimplex.δ (0 : Fin 3) ≫ (F_R ≫ t) = h_edge := by
    rw [← Category.assoc, (horizontalArrowDiagram_squareFace R).1,
      horizontalArrowDiagram_target_eq_squareBottomEdge]
  have h_d0_bcan : stdSimplex.δ (0 : Fin 3) ≫ (F_can ≫ t) = h_edge := by
    rw [← Category.assoc, (horizontalArrowDiagram_squareFace R_can).1,
      horizontalArrowDiagram_target_eq_squareBottomEdge, hBotREq]
  obtain ⟨B⟩ := exists_sharedEdgeBaseComparison (F_can ≫ t) (F_R ≫ t) f_edge h_edge
    h_d2_bR h_d2_bcan h_d0_bR h_d0_bcan
  have hR_out : IsPullbackSquare (outerSquareInclusion ≫ R) :=
    ((isCartesianRectangle_iff_right_and_outer R).1 hR).2
  have hR_can_out : IsPullbackSquare (outerSquareInclusion ≫ R_can) :=
    ((isCartesianRectangle_iff_right_and_outer R_can).1 hR_can).2
  have hFR_cart0 : IsCartesianEdge t (stdSimplex.δ (0 : Fin 3) ≫ F_R) := by
    rw [(horizontalArrowDiagram_squareFace R).1]
    exact (isCartesianEdge_horizontalArrowDiagram_iff _).2 hR.2
  have hFR_cart1 : IsCartesianEdge t (stdSimplex.δ (1 : Fin 3) ≫ F_R) := by
    rw [(horizontalArrowDiagram_squareFace R).2.1]
    exact (isCartesianEdge_horizontalArrowDiagram_iff _).2 hR_out
  have hFcan_cart0 : IsCartesianEdge t (stdSimplex.δ (0 : Fin 3) ≫ F_can) := by
    rw [(horizontalArrowDiagram_squareFace R_can).1]
    exact (isCartesianEdge_horizontalArrowDiagram_iff _).2 hR_can.2
  have hFcan_cart1 : IsCartesianEdge t (stdSimplex.δ (1 : Fin 3) ≫ F_can) := by
    rw [(horizontalArrowDiagram_squareFace R_can).2.1]
    exact (isCartesianEdge_horizontalArrowDiagram_iff _).2 hR_can_out
  have h_F_v2 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ F_can =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ F_R := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom).1
    rw [horizontalArrowDiagram_vertex_two R_can, horizontalArrowDiagram_vertex_two R]
    exact congrArg (snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ ·) hRightEq
  have h_F_v2_d1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ F_can =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ F_R := by
    have hδ := δ_comp_δ_eq.{u} (n := 0) 0 1 0 0 (by decide)
    rw [← Category.assoc, hδ, Category.assoc, h_F_v2, ← Category.assoc, ← hδ, Category.assoc]
  let y' : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f_edge)
  let y'' : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f_edge)
  obtain ⟨T_right, hTr_0, hTr_1, hTr_p⟩ := exists_lift_horn22_of_isCartesian t
    (stdSimplex.δ (0 : Fin 3) ≫ F_can) (stdSimplex.δ (0 : Fin 3) ≫ F_R) B.b_tri0
    hFcan_cart0 h_F_v2
    (by rw [Category.assoc, B.tri0_0]) (by rw [Category.assoc, B.tri0_1])
  have he₁_equiv := horizontal_categoricalEquivalences_of_cartesian_triangle T_right
    (hTr_0.symm ▸ hFcan_cart0) (hTr_1.symm ▸ hFR_cart0) y'
    (by rw [Category.assoc, hTr_p, B.tri0_2])
  obtain ⟨T_outer, hTo_0, hTo_1, hTo_p⟩ := exists_lift_horn22_of_isCartesian t
    (stdSimplex.δ (1 : Fin 3) ≫ F_can) (stdSimplex.δ (1 : Fin 3) ≫ F_R) B.b_tri1
    hFcan_cart1 h_F_v2_d1
    (by rw [Category.assoc, B.tri1_0]) (by rw [Category.assoc, B.tri1_1])
  have he₀_equiv := horizontal_categoricalEquivalences_of_cartesian_triangle T_outer
    (hTo_0.symm ▸ hFcan_cart1) (hTo_1.symm ▸ hFR_cart1) y''
    (by rw [Category.assoc, hTo_p, B.tri1_2])
  let e₁ : (Δ[1] : SSet.{u + 2}) ⟶ E := stdSimplex.δ (2 : Fin 3) ≫ T_right
  let e₀ : (Δ[1] : SSet.{u + 2}) ⟶ E := stdSimplex.δ (2 : Fin 3) ≫ T_outer
  have he₀_deg : e₀ ≫ t = SSet.const y'' := by
    dsimp only [e₀]; rw [Category.assoc, hTo_p, B.tri1_2]
  have h02_T0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ F_can =
      stdSimplex.δ (0 : Fin 2) ≫ e₀ := by
    dsimp only [e₀]
    rw [← Category.assoc, δ_comp_δ_eq 1 2 1 1 (by decide), Category.assoc,
      ← Category.assoc (stdSimplex.δ (0 : Fin 2)), δ_comp_δ_eq 0 2 1 0 (by decide),
      Category.assoc, hTo_0]
  obtain ⟨T₀, hT0_0, hT0_2, hT0_p⟩ := exists_lift_horn21 t
    (stdSimplex.δ (2 : Fin 3) ≫ F_can) e₀ (stdSimplex.σ (0 : Fin 2) ≫ f_edge) h02_T0
    (by rw [Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 3)), δ_zero_σ_zero_std,
      Category.id_comp, h_d2_bcan])
    (by rw [he₀_deg, δ_comp_σ_eq_const f_edge y'' rfl])
  let diag : (Δ[1] : SSet.{u + 2}) ⟶ E := stdSimplex.δ (1 : Fin 3) ≫ T₀
  obtain ⟨U₀, hU0_0, hU0_2, hU0_3, hU0_p⟩ := exists_lift_horn31 t
    F_can T_outer T₀ B.b_tet0
    hTo_0 hT0_0 hT0_2
    (by rw [B.tet0_0]) (by rw [hTo_p, B.tet0_2]) (by rw [hT0_p, B.tet0_3])
  let T_diag : (Δ[2] : SSet.{u + 2}) ⟶ E := stdSimplex.δ (1 : Fin 4) ≫ U₀
  have hTdiag_0 : stdSimplex.δ (0 : Fin 3) ≫ T_diag = stdSimplex.δ (0 : Fin 3) ≫ F_can := by
    dsimp only [T_diag]
    rw [← Category.assoc, δ_comp_δ_eq 0 1 0 0 (by decide), Category.assoc, hU0_0]
  have hTdiag_1 : stdSimplex.δ (1 : Fin 3) ≫ T_diag = stdSimplex.δ (1 : Fin 3) ≫ F_R := by
    dsimp only [T_diag]
    rw [← Category.assoc, δ_comp_δ_eq 1 1 1 2 (by decide), Category.assoc, hU0_2, hTo_1]
  have hTdiag_2 : stdSimplex.δ (2 : Fin 3) ≫ T_diag = diag := by
    dsimp only [T_diag, diag]
    rw [← Category.assoc, δ_comp_δ_eq 2 1 1 3 (by decide), Category.assoc, hU0_3]
  have hTdiag_p : T_diag ≫ t = B.b_diag := by
    dsimp only [T_diag]
    rw [Category.assoc, hU0_p, B.tet0_1]
  obtain ⟨U₁, hU1_0, hU1_1, hU1_2, _⟩ := exists_lift_horn33_of_isCartesian t
    T_right T_diag F_R B.b_tet1
    (hTr_0.symm ▸ hFcan_cart0)
    (by rw [hTdiag_0, hTr_0])
    hTr_1.symm
    (by rw [hTdiag_1])
    (by rw [hTr_p, B.tet1_0])
    (by rw [hTdiag_p, B.tet1_1])
    (by rw [B.tet1_2])
  let T₁ : (Δ[2] : SSet.{u + 2}) ⟶ E := stdSimplex.δ (3 : Fin 4) ≫ U₁
  have hT1_0 : stdSimplex.δ (0 : Fin 3) ≫ T₁ = e₁ := by
    dsimp only [T₁, e₁]
    rw [← Category.assoc, δ_comp_δ_eq 0 3 2 0 (by decide), Category.assoc, hU1_0]
  have hT1_1 : stdSimplex.δ (1 : Fin 3) ≫ T₁ = diag := by
    dsimp only [T₁]
    rw [← Category.assoc, δ_comp_δ_eq 1 3 2 1 (by decide), Category.assoc, hU1_1, hTdiag_2]
  have hT1_2 : stdSimplex.δ (2 : Fin 3) ≫ T₁ = stdSimplex.δ (2 : Fin 3) ≫ F_R := by
    dsimp only [T₁]
    rw [← Category.assoc, δ_comp_δ_eq 2 3 2 2 (by decide), Category.assoc, hU1_2]
  let P₀ : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
    (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry T₀
  let P₁ : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
    (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry T₁
  obtain ⟨hP0_L', hP0_R', hP0_O⟩ := uncurry_prism_faces T₀
  obtain ⟨hP1_L', hP1_R', hP1_O'⟩ := uncurry_prism_faces T₁
  have hP0_L : leftSquareInclusion ≫ P₀ =
      (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry e₀ := by
    rw [hP0_L', hT0_2]
  have hP0_R : rightSquareInclusion ≫ P₀ = leftSquareInclusion ≫ R_can := by
    rw [hP0_R', hT0_0, (horizontalArrowDiagram_squareFace R_can).2.2,
      uncurry_horizontalArrowDiagram]
  have hP1_L : leftSquareInclusion ≫ P₁ = leftSquareInclusion ≫ R := by
    rw [hP1_L', hT1_2, (horizontalArrowDiagram_squareFace R).2.2,
      uncurry_horizontalArrowDiagram]
  have hP1_R : rightSquareInclusion ≫ P₁ =
      (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry e₁ := by
    rw [hP1_R', hT1_0]
  have hOuterEq : outerSquareInclusion ≫ P₁ = outerSquareInclusion ≫ P₀ := by
    rw [hP1_O', hT1_1, hP0_O]
  have hO0 : IsLeftAdjointableToposSquare (outerSquareInclusion ≫ P₀) :=
    isLeftAdjointableToposSquare_outer_of_left_right P₀
      (isLeftAdjointableToposSquare_of_isEquivalence_horizontal _
        (hP0_L.symm ▸ he₀_equiv.1) (hP0_L.symm ▸ he₀_equiv.2))
      (hP0_R.symm ▸ hLeftAdj)
  rw [← hP1_L]
  exact isLeftAdjointableToposSquare_left_of_outer_right_equiv P₁
    (hOuterEq.symm ▸ hO0) (hP1_R.symm ▸ he₁_equiv.1) (hP1_R.symm ▸ he₁_equiv.2)

/-- Extract compatible bottom geometric morphisms `g : B'' ⟶ B'` and `h : B' ⟶ Z` from any
rectangle `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` whose rightmost vertical edge has target `Z`. -/
private theorem extract_rectangle_bottom_geometricMorphisms
    (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    {Y₀ Z : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} Y₀ Z)
    (hRight : rectangleRightEdge R = geometricMorphismEdge p) :
    ∃ (B'' B' : SSet.{u + 1})
      (g : GeometricMorphism.{u, u + 1} B'' B')
      (h : GeometricMorphism.{u, u + 1} B' Z),
      squareBottomEdge (leftSquareInclusion ≫ R) = geometricMorphismEdge g ∧
      squareBottomEdge (rightSquareInclusion ≫ R) = geometricMorphismEdge h := by
  have hBotR_tgt : catInfinity.vertexEquiv.{u + 1}
      ((largeCatInfinity.{u}).δ 0
        (SSet.yonedaEquiv (squareBottomEdge (rightSquareInclusion ≫ R) ≫ rTop.{u}.ι))) =
      toSmallQuasicategory p.targetTopos := by
    have hSamePt : stdSimplex.δ (0 : Fin 2) ≫ squareBottomEdge (rightSquareInclusion ≫ R) =
        stdSimplex.δ (0 : Fin 2) ≫ rectangleRightEdge R := by
      dsimp only [squareBottomEdge, rectangleRightEdge, squareRightEdge]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ rightSquareInclusion ≫ R) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hSamePt, hRight, Category.assoc,
      stdSimplex.yonedaEquiv_δ_comp]
    exact (edgeFunctor_geometricMorphismEdge p).2.choose
  obtain ⟨B', h, hh⟩ := exists_geometricMorphismEdge_with_target
    (squareBottomEdge (rightSquareInclusion ≫ R)) p.targetTopos hBotR_tgt
  have hBotL_tgt : catInfinity.vertexEquiv.{u + 1}
      ((largeCatInfinity.{u}).δ 0
        (SSet.yonedaEquiv (squareBottomEdge (leftSquareInclusion ≫ R) ≫ rTop.{u}.ι))) =
      toSmallQuasicategory h.sourceTopos := by
    have hSamePt : stdSimplex.δ (0 : Fin 2) ≫ squareBottomEdge (leftSquareInclusion ≫ R) =
        stdSimplex.δ (1 : Fin 2) ≫ squareBottomEdge (rightSquareInclusion ≫ R) := by
      dsimp only [squareBottomEdge, leftSquareInclusion, rightSquareInclusion]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ R) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hSamePt, hh.symm, Category.assoc,
      stdSimplex.yonedaEquiv_δ_comp]
    exact (edgeFunctor_geometricMorphismEdge h).1
  obtain ⟨B'', g, hg⟩ := exists_geometricMorphismEdge_with_target
    (squareBottomEdge (leftSquareInclusion ≫ R)) h.sourceTopos hBotL_tgt
  exact ⟨B'', B', g, h, hg.symm, hh.symm⟩

/-- Glue two squares `σ_L` and `σ_R` horizontally in `rTop.{u}` when
`squareRightEdge σ_L = squareLeftEdge σ_R`. -/
private theorem exists_rectangle_of_squares
    (σ_L σ_R : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hMid : squareRightEdge σ_L = squareLeftEdge σ_R) :
    ∃ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      leftSquareInclusion ≫ R = σ_L ∧ rightSquareInclusion ≫ R = σ_R := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let E := (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})
  have : E.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hMatch : stdSimplex.δ (1 : Fin 2) ≫ horizontalArrowDiagram σ_R =
      stdSimplex.δ (0 : Fin 2) ≫ horizontalArrowDiagram σ_L := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom).1
    rw [← horizontalArrowDiagram_comp, ← horizontalArrowDiagram_comp,
      uncurry_horizontalArrowDiagram, uncurry_horizontalArrowDiagram]
    have h1 : (stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) =
        snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ leftCylinderEndpoint 0 Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
        apply stdSimplex.ext; intro k
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (x.down.toOrderHom k) = 0
        rw [Fin.eq_zero (x.down.toOrderHom k)]; rfl
      · rfl
    have h0 : (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) =
        snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ leftCylinderEndpoint 1 Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
        apply stdSimplex.ext; intro k
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (x.down.toOrderHom k) = 1
        rw [Fin.eq_zero (x.down.toOrderHom k)]; rfl
      · rfl
    rw [h1, h0, Category.assoc, Category.assoc]
    exact congrArg (snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ ·) hMid.symm
  obtain ⟨T, hT0, hT2⟩ := exists_twoSimplex_of_horn21
    (horizontalArrowDiagram σ_R) (horizontalArrowDiagram σ_L) hMatch
  let R := (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry T
  obtain ⟨hL, hR, -⟩ := uncurry_prism_faces T
  refine ⟨R, ?_, ?_⟩
  · rw [hL, hT2, uncurry_horizontalArrowDiagram]
  · rw [hR, hT0, uncurry_horizontalArrowDiagram]

end RTopHelpers

/-! ### Section 3: Closed-Immersion and Closed-Embedding Properness -/

section ClosedImmersionProperness

universe u

/-- Every closed-subtopos inclusion `j : X/U ↪ X` is a proper geometric morphism of ∞-topoi. -/
theorem isProperGeometricMorphism_closedSubtopos_ι
    {X : SSet.{u + 1}} (U : X _⦋0⦌)
    (j : GeometricMorphism.{u, u + 1} (closedSubtopos X U : SSet.{u + 1}) X)
    (hj : j.pushforward = (closedSubtopos X U).ι) :
    IsProperGeometricMorphism j := by
  intro R hR hRight
  have hX : IsInfinityTopos.{u, u + 1} X := j.targetTopos
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨B'', B', g, h, hg_bot, hh_bot⟩ :=
    extract_rectangle_bottom_geometricMorphisms R j hRight
  let : B'.Quasicategory := h.sourceTopos.quasicategory
  let : B''.Quasicategory := g.sourceTopos.quasicategory
  let U' : B' _⦋0⦌ := h.inverseImage.app (op ⦋0⦌) U
  let U'' : B'' _⦋0⦌ := g.inverseImage.app (op ⦋0⦌) U'
  obtain ⟨j'L, hj'L, hj'L'⟩ := isGeometricMorphism_closedSubtopos_ι h.sourceTopos U'
  obtain ⟨j''L, hj''L, hj''L'⟩ := isGeometricMorphism_closedSubtopos_ι g.sourceTopos U''
  obtain ⟨rRL, hrRL, hrRL'⟩ := isGeometricMorphism_closedSubtoposDirectImage
    (exists_isInfinityLimit_of_isInfinityTopos hX) h.adjunction h.leftExact U
  obtain ⟨rLL, hrLL, hrLL'⟩ := isGeometricMorphism_closedSubtoposDirectImage
    (exists_isInfinityLimit_of_isInfinityTopos h.sourceTopos) g.adjunction g.leftExact U'
  let j' : GeometricMorphism.{u, u + 1} (closedSubtopos B' U' : SSet.{u + 1}) B' :=
    ⟨isInfinityTopos_closedSubtopos h.sourceTopos U', h.sourceTopos, _, j'L, hj'L, hj'L'⟩
  let j'' : GeometricMorphism.{u, u + 1} (closedSubtopos B'' U'' : SSet.{u + 1}) B'' :=
    ⟨isInfinityTopos_closedSubtopos g.sourceTopos U'', g.sourceTopos, _, j''L, hj''L, hj''L'⟩
  let rR : GeometricMorphism.{u, u + 1} (closedSubtopos B' U' : SSet.{u + 1})
      (closedSubtopos X U : SSet.{u + 1}) :=
    ⟨j'.sourceTopos, j.sourceTopos, _, rRL, hrRL, hrRL'⟩
  let rL : GeometricMorphism.{u, u + 1} (closedSubtopos B'' U'' : SSet.{u + 1})
      (closedSubtopos B' U' : SSet.{u + 1}) :=
    ⟨j''.sourceTopos, j'.sourceTopos, _, rLL, hrLL, hrLL'⟩
  have wR : rR.pushforward ≫ j.pushforward = j'.pushforward ≫ h.pushforward := by
    rw [hj]; exact closedSubtoposDirectImage_ι h.adjunction U
  have wL : rL.pushforward ≫ j'.pushforward = j''.pushforward ≫ g.pushforward :=
    closedSubtoposDirectImage_ι g.adjunction U'
  obtain ⟨σ_R, hR_top, hR_bot, hR_left, hR_right⟩ :=
    exists_toposSquare_of_areHomotopic rR j' j h (wR ▸ AreHomotopic.refl _)
  obtain ⟨σ_L, hL_top, hL_bot, hL_left, hL_right⟩ :=
    exists_toposSquare_of_areHomotopic rL j'' j' g (wL ▸ AreHomotopic.refl _)
  have hσR_pb : IsPullbackSquare σ_R :=
    isPullbackSquare_of_closedSubtopos_sides h U rfl hj hR_top hR_bot hR_left hR_right
  have hσL_pb : IsPullbackSquare σ_L :=
    isPullbackSquare_of_closedSubtopos_sides g U' rfl rfl hL_top hL_bot hL_left hL_right
  have hσL_adj : IsLeftAdjointableToposSquare σ_L :=
    isLeftAdjointableToposSquare_of_closedSubtopos_sides g U' rfl rfl rfl
      hL_top hL_bot hL_left hL_right
  obtain ⟨R_can, hCan_L, hCan_R⟩ :=
    exists_rectangle_of_squares σ_L σ_R (hL_right.trans hR_left.symm)
  exact transfer_leftAdjointable_of_shared_bottom_and_right R_can R
    ⟨hCan_L.symm ▸ hσL_pb, hCan_R.symm ▸ hσR_pb⟩ hR
    (by rw [rectangleRightEdge, hCan_R, hR_right, hRight])
    (by rw [hCan_L, hL_bot, hg_bot])
    (by rw [hCan_R, hR_bot, hh_bot])
    (hCan_L.symm ▸ hσL_adj)

/-- Every closed immersion of ∞-topoi (`IsClosedImmersion p.pushforward`) is a proper geometric
morphism. -/
theorem isProperGeometricMorphism_of_isClosedImmersion
    {Y X : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} Y X)
    (hp : IsClosedImmersion p.pushforward) :
    IsProperGeometricMorphism p := by
  let : X.Quasicategory := p.targetTopos.quasicategory
  obtain ⟨-, U, -, e, he, he_comp⟩ := hp
  obtain ⟨jL, hjL, hjL'⟩ := isGeometricMorphism_closedSubtopos_ι p.targetTopos U
  let j : GeometricMorphism.{u, u + 1} (closedSubtopos X U : SSet.{u + 1}) X :=
    ⟨isInfinityTopos_closedSubtopos p.targetTopos U, p.targetTopos, _, jL, hjL, hjL'⟩
  exact isProperGeometricMorphism_of_precomp_equivalence p j he.categoricalEquivalences
    (he_comp ▸ AreHomotopic.refl _)
    (isProperGeometricMorphism_closedSubtopos_ι U j rfl)

/-- For any closed embedding `i : C(X, Z)` between `u`-small topological spaces in `Type (u + 1)`,
the direct-image geometric morphism `sheafGeometricMorphism i : Shv(X) ⟶ Shv(Z)` is proper. -/
theorem isProperGeometricMorphism_of_isClosedEmbedding_small
    {X Z : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Z] [Small.{u} X] [Small.{u} Z]
    {i : C(X, Z)} (hi : Topology.IsClosedEmbedding i) :
    IsProperGeometricMorphism (sheafGeometricMorphism i) := by
  let U : Opens Z := ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩
  exact isProperGeometricMorphism_of_isClosedImmersion (sheafGeometricMorphism i)
    (isClosedImmersion_sheafDirectImage i U hi.isInducing (compl_compl _).symm)

/-- For any closed embedding `i : C(X, Z)` of topological spaces in `Type u`, the induced
direct-image geometric morphism `Shv(X) ⟶ Shv(Z)` (on `ULift.{u + 1}`) is proper. -/
theorem isProperGeometricMorphism_of_isClosedEmbedding
    {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    {i : C(X, Z)} (hi : Topology.IsClosedEmbedding i) :
    IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} i)) := by
  have hi' : Topology.IsClosedEmbedding (uliftContinuousMap.{u, u + 1} i) :=
    Homeomorph.ulift.symm.isClosedEmbedding.comp (hi.comp Homeomorph.ulift.isClosedEmbedding)
  exact isProperGeometricMorphism_of_isClosedEmbedding_small hi'

end ClosedImmersionProperness

/-! ### Section 4: Compact Hausdorff Projection Properness -/

section CompactHausdorffProjection

universe u

/-- Every homeomorphism between `u`-small topological spaces induces a categorical equivalence on
sheaves of spaces. -/
private theorem categoricalEquivalences_sheafDirectImage_of_homeomorph
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    SSet.categoricalEquivalences (sheafDirectImage (e : C(X, Y)) spaces.{u}) := by
  have h1 : sheafDirectImage (e : C(X, Y)) spaces.{u} ≫
      sheafDirectImage (e.symm : C(Y, X)) spaces.{u} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hcomp : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
      ext x; exact e.symm_apply_apply x
    rw [hcomp, sheafDirectImage_id]
  have h2 : sheafDirectImage (e.symm : C(Y, X)) spaces.{u} ≫
      sheafDirectImage (e : C(X, Y)) spaces.{u} = 𝟙 _ := by
    rw [← sheafDirectImage_comp]
    have hcomp : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
      ext y; exact e.apply_symm_apply y
    rw [hcomp, sheafDirectImage_id]
  have : IsIso (sheafDirectImage (e : C(X, Y)) spaces.{u}) :=
    ⟨sheafDirectImage (e.symm : C(Y, X)) spaces.{u}, h1, h2⟩
  exact SSet.categoricalEquivalences.of_isIso _

/-- For `u`-small spaces `K, Y : Type (u + 1)` with `K` compact Hausdorff and `Y` arbitrary, the
second projection `K × Y → Y` induces a proper geometric morphism `Shv(K × Y) ⟶ Shv(Y)`. -/
theorem isProperGeometricMorphism_snd_compactHausdorff_small
    (K Y : Type (u + 1)) [TopologicalSpace K] [TopologicalSpace Y]
    [Small.{u} K] [Small.{u} Y] [CompactSpace K] [T2Space K] :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (ContinuousMap.snd : C(K × Y, Y))) := by
  have hLC : IsLocallyCompactHTT K := (isLocallyCompactHTT_iff_locallyCompactSpace K).2 inferInstance
  obtain ⟨σ, -, hLeft, hRight, -, hPB⟩ :=
    exists_isPullbackSquare_locallyCompactProduct_spaces (X := K) (Y := Y) hLC
  exact isProperGeometricMorphism_of_isPullbackSquare σ hPB hLeft hRight
    (isProperGeometricMorphism_cellLikeSheafGlobalSections K)

/-- For `u`-small spaces `Y, K : Type (u + 1)` with `K` compact Hausdorff and `Y` arbitrary, the
first projection `Y × K → Y` induces a proper geometric morphism `Shv(Y × K) ⟶ Shv(Y)`. -/
theorem isProperGeometricMorphism_fst_compactHausdorff_small
    (Y K : Type (u + 1)) [TopologicalSpace Y] [TopologicalSpace K]
    [Small.{u} Y] [Small.{u} K] [CompactSpace K] [T2Space K] :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (ContinuousMap.fst : C(Y × K, Y))) := by
  let e : Y × K ≃ₜ K × Y := Homeomorph.prodComm Y K
  have hcomp : (ContinuousMap.snd : C(K × Y, Y)).comp (e : C(Y × K, K × Y)) =
      (ContinuousMap.fst : C(Y × K, Y)) := by
    ext ⟨y, k⟩; rfl
  have hpush : sheafDirectImage (e : C(Y × K, K × Y)) spaces.{u} ≫
      (sheafGeometricMorphism (ContinuousMap.snd : C(K × Y, Y))).pushforward =
      (sheafGeometricMorphism (ContinuousMap.fst : C(Y × K, Y))).pushforward := by
    change sheafDirectImage (e : C(Y × K, K × Y)) spaces.{u} ≫
      sheafDirectImage (ContinuousMap.snd : C(K × Y, Y)) spaces.{u} = _
    rw [← sheafDirectImage_comp, hcomp]; rfl
  exact isProperGeometricMorphism_of_precomp_equivalence
    (sheafGeometricMorphism (ContinuousMap.fst : C(Y × K, Y)))
    (sheafGeometricMorphism (ContinuousMap.snd : C(K × Y, Y)))
    (categoricalEquivalences_sheafDirectImage_of_homeomorph e)
    (hpush ▸ AreHomotopic.refl _)
    (isProperGeometricMorphism_snd_compactHausdorff_small K Y)

/-- Homeomorphism `ULift.{u + 1} (K × Y) ≃ₜ ULift.{u + 1} K × ULift.{u + 1} Y`. -/
private def uliftProdHomeomorph (K Y : Type u) [TopologicalSpace K] [TopologicalSpace Y] :
    ULift.{u + 1} (K × Y) ≃ₜ ULift.{u + 1} K × ULift.{u + 1} Y where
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

/-- For any compact Hausdorff space `K : Type u` and arbitrary topological space `Y : Type u`, the
second projection `K × Y → Y` induces a proper geometric morphism `Shv(K × Y) ⟶ Shv(Y)`. -/
theorem isProperGeometricMorphism_snd_compactHausdorff
    (K Y : Type u) [TopologicalSpace K] [TopologicalSpace Y] [CompactSpace K] [T2Space K] :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (ContinuousMap.snd : C(K × Y, Y)))) := by
  have : CompactSpace (ULift.{u + 1} K) := Homeomorph.ulift.symm.compactSpace
  have : T2Space (ULift.{u + 1} K) := Homeomorph.ulift.symm.t2Space
  let e := uliftProdHomeomorph K Y
  have hcomp : (ContinuousMap.snd : C(ULift.{u + 1} K × ULift.{u + 1} Y, ULift.{u + 1} Y)).comp
      (e : C(_, _)) = uliftContinuousMap.{u, u + 1} (ContinuousMap.snd : C(K × Y, Y)) := by
    ext ⟨⟨k, y⟩⟩; rfl
  have hpush : sheafDirectImage (e : C(_, _)) spaces.{u} ≫
      (sheafGeometricMorphism
        (ContinuousMap.snd : C(ULift.{u + 1} K × ULift.{u + 1} Y, ULift.{u + 1} Y))).pushforward =
      (sheafGeometricMorphism
        (uliftContinuousMap.{u, u + 1} (ContinuousMap.snd : C(K × Y, Y)))).pushforward := by
    change sheafDirectImage _ spaces.{u} ≫ sheafDirectImage _ spaces.{u} = _
    rw [← sheafDirectImage_comp, hcomp]; rfl
  exact isProperGeometricMorphism_of_precomp_equivalence
    (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (ContinuousMap.snd : C(K × Y, Y))))
    (sheafGeometricMorphism
      (ContinuousMap.snd : C(ULift.{u + 1} K × ULift.{u + 1} Y, ULift.{u + 1} Y)))
    (categoricalEquivalences_sheafDirectImage_of_homeomorph e)
    (hpush ▸ AreHomotopic.refl _)
    (isProperGeometricMorphism_snd_compactHausdorff_small (ULift.{u + 1} K) (ULift.{u + 1} Y))

/-- For any arbitrary topological space `Y : Type u` and compact Hausdorff space `K : Type u`, the
first projection `Y × K → Y` induces a proper geometric morphism `Shv(Y × K) ⟶ Shv(Y)`. -/
theorem isProperGeometricMorphism_fst_compactHausdorff
    (Y K : Type u) [TopologicalSpace Y] [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (ContinuousMap.fst : C(Y × K, Y)))) := by
  have : CompactSpace (ULift.{u + 1} K) := Homeomorph.ulift.symm.compactSpace
  have : T2Space (ULift.{u + 1} K) := Homeomorph.ulift.symm.t2Space
  let e := uliftProdHomeomorph Y K
  have hcomp : (ContinuousMap.fst : C(ULift.{u + 1} Y × ULift.{u + 1} K, ULift.{u + 1} Y)).comp
      (e : C(_, _)) = uliftContinuousMap.{u, u + 1} (ContinuousMap.fst : C(Y × K, Y)) := by
    ext ⟨⟨y, k⟩⟩; rfl
  have hpush : sheafDirectImage (e : C(_, _)) spaces.{u} ≫
      (sheafGeometricMorphism
        (ContinuousMap.fst : C(ULift.{u + 1} Y × ULift.{u + 1} K, ULift.{u + 1} Y))).pushforward =
      (sheafGeometricMorphism
        (uliftContinuousMap.{u, u + 1} (ContinuousMap.fst : C(Y × K, Y)))).pushforward := by
    change sheafDirectImage _ spaces.{u} ≫ sheafDirectImage _ spaces.{u} = _
    rw [← sheafDirectImage_comp, hcomp]; rfl
  exact isProperGeometricMorphism_of_precomp_equivalence
    (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (ContinuousMap.fst : C(Y × K, Y))))
    (sheafGeometricMorphism
      (ContinuousMap.fst : C(ULift.{u + 1} Y × ULift.{u + 1} K, ULift.{u + 1} Y)))
    (categoricalEquivalences_sheafDirectImage_of_homeomorph e)
    (hpush ▸ AreHomotopic.refl _)
    (isProperGeometricMorphism_fst_compactHausdorff_small (ULift.{u + 1} Y) (ULift.{u + 1} K))

end CompactHausdorffProjection

/-! ### Section 5: Private Strict Ordinary Composition Core for `Shv(K × Y)/U ⟶ Shv(Y)` -/

section ClosedSubtoposProjectionComposite

universe u

set_option backward.isDefEq.respectTransparency false

private def rTopInclusionEnriched :
    EnrichedFunctor SSet.{u + 2}
      (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u})
      (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) :=
  rTopSubcategory.{u}.inclusion

private theorem rTopSimplicialHom_ι {A B : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} A B) :
    eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ) ≫
        (rTopSubcategory.{u}.hom (toSmallQuasicategory φ.sourceTopos)
          (toSmallQuasicategory φ.targetTopos)).ι =
      catInfinity.homPointEquiv (toSmallQuasicategory φ.sourceTopos)
        (toSmallQuasicategory φ.targetTopos) φ.pushforward := by
  dsimp only [rTopSimplicialHom]
  rw [Equiv.apply_symm_apply]
  exact Subcomplex.lift_ι _ _

private theorem rTopSimplicialHom_eq_of_pushforward_eq {A B : SSet.{u + 1}}
    {φ ψ : GeometricMorphism.{u, u + 1} A B} (h : φ.pushforward = ψ.pushforward) :
    rTopSimplicialHom φ = rTopSimplicialHom ψ := by
  apply (eHomEquiv SSet.{u + 2}).injective
  apply (cancel_mono (rTopSubcategory.{u}.hom (toSmallQuasicategory φ.sourceTopos)
    (toSmallQuasicategory φ.targetTopos)).ι).1
  rw [rTopSimplicialHom_ι, rTopSimplicialHom_ι, h]

private theorem rTopSimplicialHom_id {A : SSet.{u + 1}} (hA : IsInfinityTopos.{u, u + 1} A) :
    rTopSimplicialHom (identityGeometricMorphism hA) = 𝟙 (rTopSimplicialObj hA) := by
  apply (eHomEquiv SSet.{u + 2}).injective
  apply (cancel_mono (rTopSubcategory.{u}.hom (toSmallQuasicategory hA)
    (toSmallQuasicategory hA)).ι).1
  have hL := rTopSimplicialHom_ι (identityGeometricMorphism hA)
  have hR : eHomEquiv SSet.{u + 2} (𝟙 (rTopSimplicialObj hA)) ≫
      (rTopSubcategory.{u}.hom (toSmallQuasicategory hA) (toSmallQuasicategory hA)).ι =
      eId SSet.{u + 2} (toSmallQuasicategory hA) :=
    rTopSubcategory.{u}.inclusion.map_id (rTopSimplicialObj hA)
  exact hL.trans ((catInfinity.homPointEquiv_id (toSmallQuasicategory hA)).trans hR.symm)

private theorem rTopSimplicialHom_comp {A B C : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} A B) (ψ : GeometricMorphism.{u, u + 1} B C) :
    rTopSimplicialHom φ ≫ rTopSimplicialHom ψ = rTopSimplicialHom (φ.comp ψ) := by
  let X := rTopSimplicialObj φ.sourceTopos
  let Y := rTopSimplicialObj φ.targetTopos
  let Z := rTopSimplicialObj ψ.targetTopos
  apply (eHomEquiv SSet.{u + 2}).injective
  apply (cancel_mono (rTopSubcategory.{u}.hom X.val Z.val).ι).1
  have hL : eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ ≫ rTopSimplicialHom ψ) ≫
      (rTopSubcategory.{u}.hom X.val Z.val).ι =
      (λ_ (𝟙_ SSet.{u + 2})).inv ≫
        ((eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ) ≫ (rTopSubcategory.{u}.hom X.val Y.val).ι) ⊗ₘ
         (eHomEquiv SSet.{u + 2} (rTopSimplicialHom ψ) ≫ (rTopSubcategory.{u}.hom Y.val Z.val).ι)) ≫
        eComp SSet.{u + 2} X.val Y.val Z.val := by
    have hc := rTopSubcategory.{u}.comp_ι X.val Y.val Z.val
    calc eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ ≫ rTopSimplicialHom ψ) ≫
            (rTopSubcategory.{u}.hom X.val Z.val).ι
        = (λ_ (𝟙_ SSet.{u + 2})).inv ≫
            (eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ) ⊗ₘ
             eHomEquiv SSet.{u + 2} (rTopSimplicialHom ψ)) ≫
            rTopSubcategory.{u}.comp X.val Y.val Z.val ≫
            (rTopSubcategory.{u}.hom X.val Z.val).ι := by
          rw [eHomEquiv_comp, Category.assoc, Category.assoc]; rfl
      _ = (λ_ (𝟙_ SSet.{u + 2})).inv ≫
            (eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ) ⊗ₘ
             eHomEquiv SSet.{u + 2} (rTopSimplicialHom ψ)) ≫
            ((rTopSubcategory.{u}.hom X.val Y.val).ι ⊗ₘ
             (rTopSubcategory.{u}.hom Y.val Z.val).ι) ≫
            eComp SSet.{u + 2} X.val Y.val Z.val := by
          rw [hc]
      _ = _ := by rw [← tensorHom_comp_tensorHom_assoc]
  have h1 : eHomEquiv SSet.{u + 2} (rTopSimplicialHom φ) ≫
      (rTopSubcategory.{u}.hom X.val Y.val).ι =
      catInfinity.homPointEquiv X.val Y.val φ.pushforward := rTopSimplicialHom_ι φ
  have h2 : eHomEquiv SSet.{u + 2} (rTopSimplicialHom ψ) ≫
      (rTopSubcategory.{u}.hom Y.val Z.val).ι =
      catInfinity.homPointEquiv Y.val Z.val ψ.pushforward := rTopSimplicialHom_ι ψ
  have h3 : eHomEquiv SSet.{u + 2} (rTopSimplicialHom (φ.comp ψ)) ≫
      (rTopSubcategory.{u}.hom X.val Z.val).ι =
      catInfinity.homPointEquiv X.val Z.val (φ.pushforward ≫ ψ.pushforward) :=
    rTopSimplicialHom_ι (φ.comp ψ)
  rw [hL, h1, h2, h3]
  exact (catInfinity.homPointEquiv_comp (C := X.val) (D := Y.val) (E := Z.val)
    φ.pushforward ψ.pushforward).symm

/-- Evaluate an edge of `nerveMap F ≫ ordinaryToSimplicialNerve _` as `catInfinity.edgeEquiv`. -/
private theorem ordinaryToSimplicialNerve_catInfinity_edge {D : Type (u + 2)} [SmallCategory D]
    (F : D ⥤ ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
    {a b : D} (f : a ⟶ b) (k : (F.obj a).1 ⟶ (F.obj b).1)
    (hk : F.map f = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv (F.obj a) (F.obj b) k)) :
    let arr : (nerve D) _⦋1⦌ := ComposableArrows.mk₁ f
    (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) arr =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv (F.obj a) (F.obj b)).symm k).val := by
  intro arr
  let eVal := (nerveMap F ≫ ordinaryToSimplicialNerve
      (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋1⦌) arr
  have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eVal) = F.obj a := by
    have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
      (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
      (SimplexCategory.δ (1 : Fin 2)).op arr
    rw [show (largeCatInfinity.{u}).δ (1 : Fin 2) eVal = _ from hN.symm]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
  have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eVal) = F.obj b := by
    have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
      (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
      (SimplexCategory.δ (0 : Fin 2)).op arr
    rw [show (largeCatInfinity.{u}).δ (0 : Fin 2) eVal = _ from hN.symm]
    exact (coherentNerveVertexEquiv_eval _).trans
      (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
  let ce : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from F.obj a) (F.obj b) :=
    ⟨SSet.yonedaEquiv.symm eVal,
      by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hSrc,
      by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hTgt⟩
  have hEq : catInfinity.edgeEquiv (F.obj a) (F.obj b) ce = k := by
    apply (catInfinity.homVertexEquiv (F.obj a) (F.obj b)).symm.injective
    rw [catInfinity.edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    apply (SSet.unitHomEquiv _).symm.injective
    rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply]
    have hRHS : (SSet.unitHomEquiv _).symm ((catInfinity.homVertexEquiv (F.obj a) (F.obj b)).symm k) =
        catInfinity.homPointEquiv (F.obj a) (F.obj b) k := by
      simp [catInfinity.homVertexEquiv]
    rw [hRHS]
    have hY : SSet.yonedaEquiv (SSet.yonedaEquiv.symm eVal) =
        ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr) := Equiv.apply_symm_apply _ _
    have hMap := ordinaryChainSimplex_map ((nerveMap F).app (op ⦋1⦌) arr)
      ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide : (0 : Fin 2) ≤ 1)
    have hGen : ∀ (G : EnrichedFunctor SSet.{u + 2} (cosimplicialThickening.{u + 2}.obj ⦋1⦌)
        catInfinitySimplicial.{u + 1})
        (hG : G = ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr))
        (h0 : G.obj ⟨⟨0⟩⟩ = F.obj a) (h1 : G.obj ⟨⟨1⟩⟩ = F.obj b),
        LeanFormalizations.Quasicategories.RightMappingComparison.homMap (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩)
          G h0 h1 =
          SemiCartesianMonoidalCategory.toUnit _ ≫
            catInfinity.homPointEquiv (F.obj a) (F.obj b) k := by
      rintro G rfl h0 h1
      change (ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ 𝟙 _ = _
      rw [Category.comp_id, hMap]
      have hFMap : (((nerveMap F).app (op ⦋1⦌) arr).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
          (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv (F.obj a) (F.obj b) k) := hk
      rw [hFMap, Equiv.apply_symm_apply]
    have hHomMap := hGen _ hY (by rw [hY]; rfl) (by rw [hY]; rfl)
    dsimp only [ce]
    erw [hHomMap]
    rw [← Category.assoc,
      show coherentIntervalPathIso.hom ≫ SemiCartesianMonoidalCategory.toUnit _ =
        𝟙 (𝟙_ SSet.{u + 2}) from SemiCartesianMonoidalCategory.toUnit_unique _ _,
      Category.id_comp]
  have hCe : ce = (catInfinity.edgeEquiv (F.obj a) (F.obj b)).symm k :=
    (Equiv.eq_symm_apply (catInfinity.edgeEquiv (F.obj a) (F.obj b))).2 hEq
  have hVal : SSet.yonedaEquiv.symm eVal =
      ((catInfinity.edgeEquiv (F.obj a) (F.obj b)).symm k).val :=
    congrArg Subtype.val hCe
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv eVal).symm.trans (congrArg SSet.yonedaEquiv hVal)

private theorem nerveMap_comp_eq {C₁ C₂ C₃ : Type (u + 2)}
    [SmallCategory C₁] [SmallCategory C₂] [SmallCategory C₃]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
  ext n c; rfl

/-- Generic evaluation of an edge of any `shape ≫ nerveMap D ≫ ordinaryToSimplicialNerve _ ≫
rTopNerveIso.hom` diagram as `geometricMorphismEdge φ`. -/
private theorem ordinaryRTopDiagram_edge_eq
    {P : Type (u + 2)} [SmallCategory P] {K : SSet.{u + 2}}
    (shape : K ⟶ nerve P)
    (D : P ⥤ ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u})
    (s : (Δ[1] : SSet.{u + 2}) ⟶ K)
    {p₁ p₂ : P} (m : p₁ ⟶ p₂)
    {A B : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} A B)
    (hs : SSet.yonedaEquiv (s ≫ shape) = ComposableArrows.mk₁ m)
    (hsrc : D.obj p₁ = rTopSimplicialObj φ.sourceTopos)
    (htgt : D.obj p₂ = rTopSimplicialObj φ.targetTopos)
    (hmap : D.map m = eqToHom hsrc ≫ rTopSimplicialHom φ ≫ eqToHom htgt.symm) :
    s ≫ shape ≫ nerveMap D ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
        rTopNerveIso.{u}.hom =
      geometricMorphismEdge φ := by
  apply (cancel_mono rTop.{u}.ι).1
  have hNat :
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
          simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion =
        nerveMap (underlyingFunctor rTopInclusionEnriched.{u}) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) :=
    ordinaryToSimplicialNerve_comp_map rTopInclusionEnriched.{u}
  have hIota : (shape ≫ nerveMap D ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
        rTopNerveIso.{u}.hom) ≫ rTop.{u}.ι =
      shape ≫ nerveMap (D ⋙ underlyingFunctor rTopInclusionEnriched.{u}) ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
    calc _ = shape ≫ nerveMap D ≫
            (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
              simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion) := by
          simp only [Category.assoc, rTopNerveIso_hom_ι]
      _ = shape ≫ (nerveMap D ≫ nerveMap (underlyingFunctor rTopInclusionEnriched.{u})) ≫
            ordinaryToSimplicialNerve
              (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
          rw [hNat, Category.assoc]
      _ = _ := by rw [nerveMap_comp_eq]
  rw [Category.assoc, hIota, ← Category.assoc s, geometricMorphismEdge_ι]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, hs]
  let F := D ⋙ underlyingFunctor rTopInclusionEnriched.{u}
  have hFobj₁ : F.obj p₁ = toSmallQuasicategory φ.sourceTopos := congrArg Subtype.val hsrc
  have hFobj₂ : F.obj p₂ = toSmallQuasicategory φ.targetTopos := congrArg Subtype.val htgt
  let k : (F.obj p₁).1 ⟶ (F.obj p₂).1 :=
    eqToHom (congrArg Subtype.val hFobj₁) ≫ φ.pushforward ≫
      eqToHom (congrArg Subtype.val hFobj₂).symm
  have hk : F.map m = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv _ _ k) := by
    have hgen : ∀ {X₁ X₂ : ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}}
        (hx₁ : X₁ = rTopSimplicialObj φ.sourceTopos)
        (hx₂ : X₂ = rTopSimplicialObj φ.targetTopos),
        (underlyingFunctor rTopInclusionEnriched.{u}).map
          (eqToHom hx₁ ≫ rTopSimplicialHom φ ≫ eqToHom hx₂.symm) =
        (eHomEquiv SSet.{u + 2}).symm
          (catInfinity.homPointEquiv X₁.val X₂.val
            (eqToHom (congrArg (fun Z ↦ Z.val.1) hx₁) ≫ φ.pushforward ≫
              eqToHom (congrArg (fun Z ↦ Z.val.1) hx₂).symm)) := by
      rintro X₁ X₂ rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      apply (eHomEquiv SSet.{u + 2}).injective
      rw [Equiv.apply_symm_apply]
      exact rTopSimplicialHom_ι φ
    change (underlyingFunctor rTopInclusionEnriched.{u}).map (D.map m) = _
    rw [hmap]
    exact hgen hsrc htgt
  have hedge := ordinaryToSimplicialNerve_catInfinity_edge F m k hk
  dsimp only at hedge
  have hgen2 : ∀ {C₁ C₂ : SmallQuasicategory.{u + 1}}
      (hc₁ : C₁ = toSmallQuasicategory φ.sourceTopos)
      (hc₂ : C₂ = toSmallQuasicategory φ.targetTopos),
      SSet.yonedaEquiv ((catInfinity.edgeEquiv C₁ C₂).symm
        (eqToHom (congrArg Subtype.val hc₁) ≫ φ.pushforward ≫
          eqToHom (congrArg Subtype.val hc₂).symm)).val =
      SSet.yonedaEquiv ((catInfinity.edgeEquiv (toSmallQuasicategory φ.sourceTopos)
        (toSmallQuasicategory φ.targetTopos)).symm φ.pushforward).val := by
    rintro C₁ C₂ rfl rfl; simp
  exact hedge.trans (hgen2 hFobj₁ hFobj₂)

private structure Poset3 : Type (u + 2) where
  a : Fin 3

private instance : Preorder Poset3.{u} where
  le x y := x.a ≤ y.a
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans

private def poset3Topos {A B C : SSet.{u + 1}} (i : Fin 3) : SSet.{u + 1} :=
  match i with
  | 0 => A
  | 1 => B
  | 2 => C

private theorem poset3Topos_isInfinityTopos {A B C : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} A B) (ψ : GeometricMorphism.{u, u + 1} B C) (i : Fin 3) :
    IsInfinityTopos.{u, u + 1} (poset3Topos (A := A) (B := B) (C := C) i) :=
  match i with
  | 0 => φ.sourceTopos
  | 1 => φ.targetTopos
  | 2 => ψ.targetTopos

private def poset3GM {A B C : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} A B) (ψ : GeometricMorphism.{u, u + 1} B C)
    (i j : Fin 3) (hij : i ≤ j) :
    GeometricMorphism.{u, u + 1} (poset3Topos (A := A) (B := B) (C := C) i)
      (poset3Topos (A := A) (B := B) (C := C) j) :=
  match i, j, hij with
  | 0, 0, _ => identityGeometricMorphism φ.sourceTopos
  | 1, 1, _ => identityGeometricMorphism φ.targetTopos
  | 2, 2, _ => identityGeometricMorphism ψ.targetTopos
  | 0, 1, _ => φ
  | 1, 2, _ => ψ
  | 0, 2, _ => φ.comp ψ

/-- Construct a strict composition 2-simplex `b : Δ[2] ⟶ rTop.{u}` with faces `(φ, ψ, φ.comp ψ)`. -/
private theorem exists_strict_comp_twoSimplex {A B C : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} A B) (ψ : GeometricMorphism.{u, u + 1} B C) :
    ∃ b : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u},
      stdSimplex.δ (2 : Fin 3) ≫ b = geometricMorphismEdge φ ∧
      stdSimplex.δ (0 : Fin 3) ≫ b = geometricMorphismEdge ψ ∧
      stdSimplex.δ (1 : Fin 3) ≫ b = geometricMorphismEdge (φ.comp ψ) := by
  let pt (i : Fin 3) : Poset3.{u} := ⟨i⟩
  let hom {i j : Fin 3} (hij : i ≤ j) : pt i ⟶ pt j :=
    homOfLE (show pt i ≤ pt j from hij)
  let shape : (Δ[2] : SSet.{u + 2}) ⟶ nerve Poset3.{u} :=
    { app := fun _ ↦ ↾fun p ↦
        { obj := fun t ↦ pt (stdSimplex.asOrderHom p t)
          map := fun h ↦ hom ((stdSimplex.asOrderHom p).monotone (leOfHom h))
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro p
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
  let D : Poset3.{u} ⥤ ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} :=
    { obj := fun x ↦ rTopSimplicialObj (poset3Topos_isInfinityTopos φ ψ x.a)
      map := fun {x y} f ↦ rTopSimplicialHom (poset3GM φ ψ x.a y.a (leOfHom (X := Poset3.{u}) f))
      map_id := by
        rintro ⟨i⟩; fin_cases i <;> exact rTopSimplicialHom_id _
      map_comp := by
        rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ f₁ f₂
        have hij : i ≤ j := leOfHom (X := Poset3.{u}) f₁
        have hjk : j ≤ k := leOfHom (X := Poset3.{u}) f₂
        refine (rTopSimplicialHom_eq_of_pushforward_eq ?_).trans (rTopSimplicialHom_comp _ _).symm
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          (try exact absurd hij (by decide)) <;>
          (try exact absurd hjk (by decide)) <;>
          dsimp only [poset3GM, identityGeometricMorphism_pushforward, GeometricMorphism.comp] <;>
          simp only [Category.id_comp, Category.comp_id] }
  refine ⟨shape ≫ nerveMap D ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
    rTopNerveIso.{u}.hom, ?_, ?_, ?_⟩
  · refine ordinaryRTopDiagram_edge_eq shape D (stdSimplex.δ (2 : Fin 3))
      (hom (i := 0) (j := 1) (by decide)) φ ?_ rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    refine CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  · refine ordinaryRTopDiagram_edge_eq shape D (stdSimplex.δ (0 : Fin 3))
      (hom (i := 1) (j := 2) (by decide)) ψ ?_ rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    refine CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  · refine ordinaryRTopDiagram_edge_eq shape D (stdSimplex.δ (1 : Fin 3))
      (hom (i := 0) (j := 2) (by decide)) (φ.comp ψ) ?_ rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
    refine CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Shape map `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` sending `(0,0) ↦ 0`, `(1,0) ↦ 1`, `(0,1) ↦ 2`, `(1,1) ↦ 2`,
converting a 2-simplex `0 → 1 → 2` with degenerate `(0 → 1)` edge into a horizontal-equivalence
square between `(0 → 2)` and `(1 → 2)`. -/
private def collapseTopMap : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Δ[2] where
  app n := ↾fun p ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ if (stdSimplex.asOrderHom p.2) k = 1 then 2
             else if (stdSimplex.asOrderHom p.1) k = 0 then 0 else 1,
     fun i j hij ↦ by
       have hmono : ∀ a b c d : Fin 2, a ≤ b → c ≤ d →
           (if c = 1 then (2 : Fin 3) else if a = 0 then 0 else 1) ≤
           (if d = 1 then 2 else if b = 0 then 0 else 1) := by decide
       exact hmono _ _ _ _ ((stdSimplex.asOrderHom p.1).monotone hij)
         ((stdSimplex.asOrderHom p.2).monotone hij)⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p; apply stdSimplex.ext; intro k; rfl

/-- Constant 1-simplices in `rTop.{u}` induce categorical equivalences under `edgeFunctor`. -/
private theorem categoricalEquivalences_edgeFunctor_of_const
    (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u}) (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
    (he : e = SSet.const v) :
    SSet.categoricalEquivalences (edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  have hEdge : SSet.yonedaEquiv e = (rTop.{u} : SSet.{u + 2}).σ 0 v := by
    rw [he, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  have hIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv e))) :=
    (isIso_homMk_iff_nonempty_invStruct _).2
      ⟨(Edge.InvStruct.invStructId v).ofEq hEdge.symm⟩
  have hSub : (SSet.yonedaEquiv e).1 = SSet.yonedaEquiv (e ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [← hSub]
  exact (isIso_homMk_rTop_iff _).1 hIso

/-- Replace `squareLeftEdge` of a pullback square `σ₀` in `rTop.{u}` by any 1-simplex `e_new`
sharing a common composition witness `(e_j', e_Γ)` with `squareLeftEdge σ₀`, while preserving
`IsPullbackSquare`, `squareRightEdge`, and `squareBottomEdge`. -/
private theorem adjust_pullbackSquare_leftEdge
    (σ₀ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hPB₀ : IsPullbackSquare σ₀)
    (e_j' e_Γ e_new : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u})
    (b_old b_new : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u})
    (hold2 : stdSimplex.δ (2 : Fin 3) ≫ b_old = e_j')
    (hold0 : stdSimplex.δ (0 : Fin 3) ≫ b_old = e_Γ)
    (hold1 : stdSimplex.δ (1 : Fin 3) ≫ b_old = squareLeftEdge σ₀)
    (hnew2 : stdSimplex.δ (2 : Fin 3) ≫ b_new = e_j')
    (hnew0 : stdSimplex.δ (0 : Fin 3) ≫ b_new = e_Γ)
    (hnew1 : stdSimplex.δ (1 : Fin 3) ≫ b_new = e_new) :
    ∃ σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      IsPullbackSquare σ ∧
      squareLeftEdge σ = e_new ∧
      squareRightEdge σ = squareRightEdge σ₀ ∧
      squareBottomEdge σ = squareBottomEdge σ₀ := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let v_src : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e_j')
  let v_tgt : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ squareLeftEdge σ₀)
  obtain ⟨W, hW0, hW1, hW3⟩ := exists_threeSimplex_of_horn32
    b_old b_new (stdSimplex.σ (0 : Fin 2) ≫ e_j')
    (hnew0.trans hold0.symm)
    (by rw [← Category.assoc, δ_zero_σ_zero_std, Category.id_comp, hold2])
    (by rw [← Category.assoc, δ_one_σ_zero_std, Category.id_comp, hnew2])
  let b_cmp : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u} := stdSimplex.δ (2 : Fin 4) ≫ W
  have hcmp2 : stdSimplex.δ (2 : Fin 3) ≫ b_cmp = SSet.const v_src := by
    dsimp only [b_cmp]
    rw [← Category.assoc, δ_comp_δ_eq 2 2 2 3 (by decide), Category.assoc, hW3]
    exact δ_comp_σ_eq_const e_j' v_src rfl
  have hcmp1 : stdSimplex.δ (1 : Fin 3) ≫ b_cmp = e_new := by
    dsimp only [b_cmp]
    rw [← Category.assoc, δ_comp_δ_eq 1 2 1 1 (by decide), Category.assoc, hW1, hnew1]
  have hcmp0 : stdSimplex.δ (0 : Fin 3) ≫ b_cmp = squareLeftEdge σ₀ := by
    dsimp only [b_cmp]
    rw [← Category.assoc, δ_comp_δ_eq 0 2 1 0 (by decide), Category.assoc, hW0, hold1]
  let σ_adj : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} := collapseTopMap ≫ b_cmp
  have hAdjTop : squareTopEdge σ_adj = SSet.const v_src := by
    have hShape : SSet.ι₀ ≫ collapseTopMap.{u} = stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    rw [squareTopEdge, ← Category.assoc, hShape, hcmp2]
  have hAdjBot : squareBottomEdge σ_adj = SSet.const v_tgt := by
    have hShape : SSet.ι₁ ≫ collapseTopMap.{u} =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    rw [squareBottomEdge, ← Category.assoc, hShape, Category.assoc, Category.assoc, hcmp0]
    have hv : stdSimplex.δ (0 : Fin 2) ≫ squareLeftEdge σ₀ = SSet.const v_tgt := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    rw [hv, SSet.comp_const]
  have hAdjLeft : squareLeftEdge σ_adj = e_new := by
    have hShape : leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ collapseTopMap.{u} =
        stdSimplex.δ (1 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    rw [squareLeftEdge, ← Category.assoc, hShape, hcmp1]
  have hAdjRight : squareRightEdge σ_adj = squareLeftEdge σ₀ := by
    have hShape : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ collapseTopMap.{u} =
        stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    rw [squareRightEdge, ← Category.assoc, hShape, hcmp0]
  have hAdjPB : IsPullbackSquare σ_adj := by
    refine isPullbackSquare_of_isEquivalence_horizontal σ_adj ?_ ?_
    · exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _
          (categoricalEquivalences_edgeFunctor_of_const _ v_src hAdjTop)
          (SSet.categoricalEquivalences.of_isIso _))
    · exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _
          (categoricalEquivalences_edgeFunctor_of_const _ v_tgt hAdjBot)
          (SSet.categoricalEquivalences.of_isIso _))
  let E := (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})
  let t : E ⟶ rTop.{u} := arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1
  have : InnerFibration t := arrowTarget_innerFibration
  have hMatch : stdSimplex.δ (1 : Fin 2) ≫ horizontalArrowDiagram σ₀ =
      stdSimplex.δ (0 : Fin 2) ≫ horizontalArrowDiagram σ_adj := by
    obtain ⟨R_tmp, hL_tmp, hR_tmp⟩ := exists_rectangle_of_squares σ_adj σ₀ hAdjRight
    rw [← hL_tmp, ← hR_tmp, ← (horizontalArrowDiagram_squareFace R_tmp).2.2,
      ← (horizontalArrowDiagram_squareFace R_tmp).1, ← Category.assoc, ← Category.assoc,
      δ_comp_δ_eq (n := 0) 1 0 0 2 (by decide)]
  have hvtgt_bot : v_tgt = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ squareBottomEdge σ₀) := by
    dsimp only [v_tgt, squareLeftEdge, squareBottomEdge]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ σ₀)) ?_
    apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
      apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
  obtain ⟨T, hT0, hT2, hTp⟩ := exists_lift_horn21 t
    (horizontalArrowDiagram σ₀) (horizontalArrowDiagram σ_adj)
    (stdSimplex.σ (0 : Fin 2) ≫ squareBottomEdge σ₀) hMatch
    (by rw [horizontalArrowDiagram_target_eq_squareBottomEdge, ← Category.assoc,
      δ_zero_σ_zero_std, Category.id_comp])
    (by rw [horizontalArrowDiagram_target_eq_squareBottomEdge, hAdjBot, hvtgt_bot,
      δ_comp_σ_eq_const (squareBottomEdge σ₀) _ rfl])
  let R_paste := (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry T
  obtain ⟨hPL, hPR, _⟩ := uncurry_prism_faces T
  have hPL' : leftSquareInclusion ≫ R_paste = σ_adj := by
    rw [hPL, hT2, uncurry_horizontalArrowDiagram]
  have hPR' : rightSquareInclusion ≫ R_paste = σ₀ := by
    rw [hPR, hT0, uncurry_horizontalArrowDiagram]
  let σ := outerSquareInclusion ≫ R_paste
  refine ⟨σ, (isPullbackSquare_left_iff_outer_of_right R_paste (hPR'.symm ▸ hPB₀)).1
    (hPL'.symm ▸ hAdjPB), ?_, ?_, ?_⟩
  · have hEq : squareLeftEdge σ = squareLeftEdge (leftSquareInclusion ≫ R_paste) := by
      change (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ outerSquareInclusion) ≫ R_paste =
        (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ leftSquareInclusion) ≫ R_paste
      refine congrArg (· ≫ R_paste) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [hEq, hPL', hAdjLeft]
  · have hEq : squareRightEdge σ = squareRightEdge (rightSquareInclusion ≫ R_paste) := by
      change (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ outerSquareInclusion) ≫ R_paste =
        (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ rightSquareInclusion) ≫ R_paste
      refine congrArg (· ≫ R_paste) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [hEq, hPR']
  · have hHoriz : horizontalArrowDiagram σ = stdSimplex.δ (1 : Fin 3) ≫ T := by
      change horizontalArrowDiagram (outerSquareInclusion ≫ R_paste) = _
      rw [← (horizontalArrowDiagram_squareFace R_paste).2.1,
        horizontalArrowDiagram_braiding_uncurry]
    rw [← horizontalArrowDiagram_target_eq_squareBottomEdge σ, hHoriz, Category.assoc, hTp,
      ← Category.assoc, δ_one_σ_zero_std, Category.id_comp]

/-! #### Postcomposition on `Shv(K; -)` and canonical sheaf rectangle -/

private def sheavesPostcompGM (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {A B : SSet.{u + 1}} (g : GeometricMorphism.{u, u + 1} A B) :
    GeometricMorphism.{u, u + 1} (sheavesOfSpace K A : SSet.{u + 1})
      (sheavesOfSpace K B : SSet.{u + 1}) :=
  have := g.sourceTopos.quasicategory_ambient
  have := g.targetTopos.quasicategory_ambient
  let hg : IsGeometricPushforward g.pushforward := ⟨g.inverseImage, g.adjunction, g.leftExact⟩
  let h := isGeometricPushforward_sheavesPostcomp K g.sourceTopos g.targetTopos hg
  ⟨isInfinityTopos_sheavesOfSpace_with_topos K g.sourceTopos,
    isInfinityTopos_sheavesOfSpace_with_topos K g.targetTopos,
    sheavesPostcomp K g.pushforward ⟨hg.choose, hg.choose_spec.1⟩,
    h.choose, h.choose_spec.1, h.choose_spec.2⟩

private theorem sheavesPostcompGM_pushforward_ι (K : Type (u + 1)) [TopologicalSpace K]
    [Small.{u} K] {A B : SSet.{u + 1}} (g : GeometricMorphism.{u, u + 1} A B) :
    (sheavesPostcompGM K g).pushforward ≫ (sheavesOfSpace K B).ι =
      (sheavesOfSpace K A).ι ≫ (ihom (nerve (Opens K)ᵒᵖ)).map g.pushforward := by
  have := g.sourceTopos.quasicategory_ambient
  have := g.targetTopos.quasicategory_ambient
  let hg : IsGeometricPushforward g.pushforward := ⟨g.inverseImage, g.adjunction, g.leftExact⟩
  exact sheavesPostcomp_ι K g.pushforward ⟨hg.choose, hg.choose_spec.1⟩

private theorem sheavesPostcompGM_pushforward_eq_sheavesPostcompose
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {A B : SSet.{u + 1}} (g : GeometricMorphism.{u, u + 1} A B) :
    (sheavesPostcompGM K g).pushforward = sheavesPostcompose K g.adjunction := by
  have := g.sourceTopos.quasicategory_ambient
  have := g.targetTopos.quasicategory_ambient
  have hLA := IsInfinityTopos.hasLeftExactFilteredColimits g.sourceTopos
  have hLB := IsInfinityTopos.hasLeftExactFilteredColimits g.targetTopos
  apply (cancel_mono (sheavesOfSpace K B).ι).1
  rw [sheavesPostcompGM_pushforward_ι]
  let jU : nerve (Opens K)ᵒᵖ ⟶ (openPart K : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (CompactOrOpen.iU K)
      (range_le_fullSubcategory_of_vertices _ _ fun x ↦ (x.obj 0).unop.isOpen)
  have hjU : jU ≫ (openPart K).ι = CompactOrOpen.iU K := SSet.Subcomplex.lift_ι _ _
  have hPre (C : SSet.{u + 1}) :
      (pre (CompactOrOpen.iU K)).app C = (pre (openPart K).ι).app C ≫ (pre jU).app C := by
    rw [← hjU, pre_map, NatTrans.comp_app]
  calc (sheavesOfSpace K A).ι ≫ (ihom (nerve (Opens K)ᵒᵖ)).map g.pushforward
      = CompactOrOpen.sheafExtension K A hLA ≫ CompactOrOpen.restrictionToSheaves K A ≫
          (sheavesOfSpace K A).ι ≫ (ihom (nerve (Opens K)ᵒᵖ)).map g.pushforward := by
        rw [CompactOrOpen.sheafExtension_restrictionToSheaves_assoc]
    _ = CompactOrOpen.sheafExtension K A hLA ≫ (CompactOrOpen.compactOrOpenSheaves K A).ι ≫
          (pre (CompactOrOpen.iU K)).app A ≫ (ihom (nerve (Opens K)ᵒᵖ)).map g.pushforward := by
        rw [CompactOrOpen.restrictionToSheaves_ι_assoc]
    _ = CompactOrOpen.sheafExtension K A hLA ≫
          ((CompactOrOpen.compactOrOpenSheaves K A).ι ≫
            (ihom (nerve (CompactOrOpen K)ᵒᵖ)).map g.pushforward ≫
            (pre (openPart K).ι).app B) ≫ (pre jU).app B := by
        rw [← (pre (CompactOrOpen.iU K)).naturality g.pushforward, hPre B]
        simp only [Category.assoc]
    _ = CompactOrOpen.sheafExtension K A hLA ≫
          (mixedRight g.adjunction hLB ≫ (CompactOrOpen.compactOrOpenSheaves K B).ι ≫
            (pre (openPart K).ι).app B) ≫ (pre jU).app B := by
        rw [← mixedRight_pre_open g.adjunction hLB]
    _ = (CompactOrOpen.sheafExtension K A hLA ≫ mixedRight g.adjunction hLB) ≫
          CompactOrOpen.restrictionToSheaves K B ≫ (sheavesOfSpace K B).ι := by
        rw [CompactOrOpen.restrictionToSheaves_ι, hPre B]
        simp only [Category.assoc]
    _ = sheavesPostcompose K g.adjunction ≫ (sheavesOfSpace K B).ι := by
        rw [← sheavesPostcompose_sheafExtension g.adjunction hLB hLA, Category.assoc,
          CompactOrOpen.sheafExtension_restrictionToSheaves_assoc]

private theorem sheavesPostcompGM_pushforward_eq_spaces
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {A : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} A spaces.{u}) :
    (sheavesPostcompGM K π).pushforward =
      (sheavesPostcompGeometricMorphism K π.sourceTopos
        ⟨π.inverseImage, π.adjunction, π.leftExact⟩).pushforward := by
  apply (cancel_mono (sheavesOfSpace K spaces.{u}).ι).1
  have := π.sourceTopos.quasicategory_ambient
  rw [sheavesPostcompGM_pushforward_ι]
  dsimp only [sheavesPostcompGeometricMorphism]
  exact (sheavesPostcomp_ι K π.pushforward _).symm

private theorem sheavesPostcompGM_comp_pushforward
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {A B C : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} A B)
    (g : GeometricMorphism.{u, u + 1} B C) :
    (sheavesPostcompGM K f).pushforward ≫ (sheavesPostcompGM K g).pushforward =
      (sheavesPostcompGM K (f.comp g)).pushforward := by
  apply (cancel_mono (sheavesOfSpace K C).ι).1
  rw [Category.assoc, sheavesPostcompGM_pushforward_ι, ← Category.assoc,
    sheavesPostcompGM_pushforward_ι, Category.assoc, ← Functor.map_comp,
    sheavesPostcompGM_pushforward_ι]
  rfl

private theorem sheavesPostcompGM_globalSections_comm
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {A B : SSet.{u + 1}} (g : GeometricMorphism.{u, u + 1} A B) :
    (sheavesPostcompGM K g).pushforward ≫
        (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.targetTopos).pushforward =
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.sourceTopos).pushforward ≫
        g.pushforward := by
  rw [sheavesPostcompGM_pushforward_eq_sheavesPostcompose]
  exact sheavesPostcompose_globalSections g.adjunction

private theorem hom_nerve_ext_of_thin {C : Type (u + 2)} [SmallCategory C]
    [Quiver.IsThin C] {K : SSet.{u + 2}} {φ ψ : K ⟶ nerve C}
    (h0 : ∀ x : K _⦋0⦌, φ.app (op ⦋0⦌) x = ψ.app (op ⦋0⦌) x) : φ = ψ := by
  apply NatTrans.ext
  funext ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro s
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro k
  have hL := congrArg (fun c : ComposableArrows C 0 ↦ c.obj 0)
    (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ n k).op s)
  have hR := congrArg (fun c : ComposableArrows C 0 ↦ c.obj 0)
    (NatTrans.naturality_apply ψ (SimplexCategory.const ⦋0⦌ n k).op s)
  exact hL.symm.trans ((congrArg (fun c : ComposableArrows C 0 ↦ c.obj 0) (h0 _)).trans hR)

private theorem stdSimplex_zero_eq {q : SimplexCategory} (x y : (Δ[0] : SSet.{u + 2}).obj (op q)) :
    x = y :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun k ↦ Fin.ext (by
      have h0 : (⦋0⦌ : SimplexCategory).len = 0 := rfl
      have hx := ((stdSimplex.objEquiv x).toOrderHom k).isLt
      have hy := ((stdSimplex.objEquiv y).toOrderHom k).isLt
      omega))))

private abbrev rTopBoolV (b : Bool) : (nerve RTopBinaryIndex.{u} : SSet.{u + 2}) _⦋0⦌ :=
  nerveEquiv.symm (Discrete.mk (ULift.up b))

private def twoDiscreteIsoNerveBoolSwapped :
    twoDiscrete.{u + 2} ≅ nerve RTopBinaryIndex.{u} where
  hom := coprod.desc (SSet.const (rTopBoolV true)) (SSet.const (rTopBoolV false))
  inv :=
    { app := fun q ↦ ↾fun c ↦
        match (c.obj 0).as.down with
        | true => (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q
            (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋0⦌ 0))
        | false => (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q
            (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋0⦌ 0))
      naturality := fun q₁ q₂ α ↦ by
        ext c
        have hobj : (((nerve RTopBinaryIndex.{u}).map α c).obj 0).as.down = (c.obj 0).as.down := by
          have h := Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le (α.unop.toOrderHom 0))))
          exact congrArg ULift.down h.symm
        change (match (((nerve RTopBinaryIndex.{u}).map α c).obj 0).as.down with
          | true => (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q₂
              (stdSimplex.objEquiv.symm (SimplexCategory.const q₂.unop ⦋0⦌ 0))
          | false => (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q₂
              (stdSimplex.objEquiv.symm (SimplexCategory.const q₂.unop ⦋0⦌ 0))) =
          twoDiscrete.{u + 2}.map α (match (c.obj 0).as.down with
          | true => (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q₁
              (stdSimplex.objEquiv.symm (SimplexCategory.const q₁.unop ⦋0⦌ 0))
          | false => (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q₁
              (stdSimplex.objEquiv.symm (SimplexCategory.const q₁.unop ⦋0⦌ 0)))
        rw [hobj]
        cases (c.obj 0).as.down with
        | true =>
          dsimp only
          rw [← NatTrans.naturality_apply (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2})]
          exact congrArg _ (stdSimplex_zero_eq _ _)
        | false =>
          dsimp only
          rw [← NatTrans.naturality_apply (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2})]
          exact congrArg _ (stdSimplex_zero_eq _ _) }
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [Category.comp_id, coprod.inl_desc_assoc]
      ext q x
      exact congrArg ((coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q)
        (stdSimplex_zero_eq _ _)
    · rw [Category.comp_id, coprod.inr_desc_assoc]
      ext q x
      exact congrArg ((coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q)
        (stdSimplex_zero_eq _ _)
  inv_hom_id := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro (c : ComposableArrows RTopBinaryIndex.{u} q.unop.len)
    refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
    intro k
    have hk : c.obj k = c.obj 0 :=
      Discrete.ext (Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le k)))).symm
    change ((coprod.desc (SSet.const (rTopBoolV true)) (SSet.const (rTopBoolV false))).app q
      (match (c.obj 0).as.down with
        | true => (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q
            (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋0⦌ 0))
        | false => (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}).app q
            (stdSimplex.objEquiv.symm (SimplexCategory.const q.unop ⦋0⦌ 0)))).obj k = c.obj k
    rw [hk]
    rcases h0 : c.obj 0 with ⟨⟨b⟩⟩
    cases b
    · exact congrArg (fun (f : ComposableArrows RTopBinaryIndex.{u} q.unop.len) ↦ f.obj k)
        (congrFun (congrArg (fun (η : (Δ[0] : SSet.{u + 2}) ⟶ nerve RTopBinaryIndex.{u}) ↦
          (η.app q : _ → _)) (coprod.inr_desc (SSet.const (rTopBoolV true)) (SSet.const (rTopBoolV false)))) _)
    · exact congrArg (fun (f : ComposableArrows RTopBinaryIndex.{u} q.unop.len) ↦ f.obj k)
        (congrFun (congrArg (fun (η : (Δ[0] : SSet.{u + 2}) ⟶ nerve RTopBinaryIndex.{u}) ↦
          (η.app q : _ → _)) (coprod.inl_desc (SSet.const (rTopBoolV true)) (SSet.const (rTopBoolV false)))) _)

private theorem horn22LeftConeIsoSquare_inl :
    simplicialJoinInl (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.{u + 2}.hom =
      SSet.const (squareShapeVertex 0 0) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  let v := SSet.yonedaEquiv
    (simplicialJoinInl (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
      horn22LeftConeIsoSquare.{u + 2}.hom)
  change v = squareShapeVertex 0 0
  have hnot : v ∉ Set.range ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
      horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌)) := by
    rintro ⟨y, hy⟩
    have hinj := (CategoryTheory.mono_iff_injective
      (horn22LeftConeIsoSquare.{u + 2}.hom.app (op ⦋0⦌))).1 inferInstance
    have hv0 : v = horn22LeftConeIsoSquare.{u + 2}.hom.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3))).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) := by
      dsimp only [v]
      rw [SSet.yonedaEquiv_comp]
      congr 1
      change (simplicialJoinInl (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3))).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
      congr 1
      exact stdSimplex.obj₀Equiv.injective rfl
    have h1 : (simplicialJoinInl (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3))).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) =
        (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3))).app (op ⦋0⦌) y :=
      hinj (hv0.symm.trans hy.symm)
    have h3 : (simplicialJoinInl (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
        DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
        DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌) y :=
      congrArg ((DiagramDecomposition.concreteJoinComparison _ _).app (op ⦋0⦌)) h1
    rw [DiagramDecomposition.simplicialJoinInl_concreteJoinComparison,
      DiagramDecomposition.simplicialJoinInr_concreteJoinComparison] at h3
    exact DiagramDecompositionRetraction.Assembly.Shape.noConfusion
      (DiagramDecomposition.CutFamily.Simplex.mk.inj h3).1
  have hhit : ∀ (a b : Fin 2), (a, b) ≠ (0, 0) →
      squareShapeVertex a b ∈ Set.range
        ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
          horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌)) := by
    intro a b hab
    have hEq : simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.{u + 2}.hom =
        productSquareCospan ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom := by
      rw [horn22LeftConeIsoSquare_hom_eq]
      change LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 2})
        (horn 2 (2 : Fin 3)) ≫ cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom = _
      rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
        cospanConeProductIso.hom, productSquareCospan_eq]
    rw [hEq]
    fin_cases a <;> fin_cases b
    · exact False.elim (hab rfl)
    · refine ⟨(stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂) ≫ productSquareCospan ≫
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₁₂,
        productSquareCospan_second]
      rfl
    · refine ⟨(stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫ productSquareCospan ≫
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₀₂,
        productSquareCospan_first]
      rfl
    · refine ⟨(stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0), ?_⟩
      change ((stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫ productSquareCospan ≫
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
      rw [Category.assoc (stdSimplex.δ (0 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₀₂,
        productSquareCospan_first]
      rfl
  rcases h1 : stdSimplex.obj₀Equiv v.1 with a
  rcases h2 : stdSimplex.obj₀Equiv v.2 with b
  have hv_eq : v = squareShapeVertex a b := by
    apply Prod.ext
    · exact stdSimplex.obj₀Equiv.injective (h1.trans (Equiv.apply_symm_apply _ _).symm)
    · exact stdSimplex.obj₀Equiv.injective (h2.trans (Equiv.apply_symm_apply _ _).symm)
  fin_cases a <;> fin_cases b
  · exact hv_eq
  · exact False.elim (hnot (hv_eq ▸ hhit 0 1 (by decide)))
  · exact False.elim (hnot (hv_eq ▸ hhit 1 0 (by decide)))
  · exact False.elim (hnot (hv_eq ▸ hhit 1 1 (by decide)))

private theorem isLimitDiagram_precomp_iso_iff {K K' E : SSet.{u + 2}} (e : K' ≅ K)
    (q : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ E) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ e.hom) ≫ q) := by
  let q' := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ e.hom) ≫ q
  let d₁ := simplicialJoinInr (Δ[0] : SSet.{u + 2}) K ≫ q
  let d₂ := simplicialJoinInr (Δ[0] : SSet.{u + 2}) K' ≫ q'
  have hd : e.hom ≫ d₁ = d₂ := by
    dsimp only [d₁, d₂, q']
    rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc]
  let φ := simplicialOvercategoryChange d₁ e.hom (𝟙 E) (by rw [Category.comp_id, hd])
  let ψ := simplicialOvercategoryChange d₂ e.inv (𝟙 E)
    (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc])
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv d₁ _).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d₂ e.inv (𝟙 E)
      (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc]) φ).trans (by rw [Category.comp_id])
    have h2 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 E)
      (by rw [Category.comp_id, hd]) (𝟙 _)).trans (by rw [Category.comp_id])
    rw [Category.id_comp] at h2
    rw [h1, h2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Iso.inv_hom_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory d₁) ×ₘ 𝟙 K) = 𝟙 _ := by
      rw [← prod_id]
      exact CategoryTheory.Functor.map_id simplicialJoinBifunctor (simplicialOvercategory d₁, K)
    rw [hid, Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv d₂ _).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 E)
      (by rw [Category.comp_id, hd]) ψ).trans (by rw [Category.comp_id])
    have h2 := (simplicialOvercategoryHomEquiv_change d₂ e.inv (𝟙 E)
      (by rw [Category.comp_id, ← hd, Iso.inv_hom_id_assoc]) (𝟙 _)).trans (by rw [Category.comp_id])
    rw [Category.id_comp] at h2
    rw [h1, h2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, Iso.hom_inv_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory d₂) ×ₘ 𝟙 K') = 𝟙 _ := by
      rw [← prod_id]
      exact CategoryTheory.Functor.map_id simplicialJoinBifunctor (simplicialOvercategory d₂, K')
    rw [hid, Category.id_comp]
  let iso : simplicialOvercategory d₁ ≅ simplicialOvercategory d₂ := ⟨φ, ψ, hφψ, hψφ⟩
  have hTriv : trivialKanFibrations iso.hom := fun _ _ _ _ ↦
    ⟨fun {_ g} sq ↦ ⟨⟨{
      l := g ≫ iso.inv
      fac_left := by rw [← sq.w_assoc, iso.hom_inv_id, Category.comp_id]
      fac_right := by rw [Category.assoc, iso.inv_hom_id, Category.comp_id] }⟩⟩⟩
  let v₁ := (simplicialOvercategoryVertexEquiv d₁).symm ⟨q, rfl⟩
  let v₂ := (simplicialOvercategoryVertexEquiv d₂).symm ⟨q', rfl⟩
  have hv : iso.hom.app (op ⦋0⦌) v₁ = v₂ := by
    apply (simplicialOvercategoryVertexEquiv d₂).injective
    apply Subtype.ext
    have h1 := (simplicialOvercategoryHomEquiv_change d₁ e.hom (𝟙 E)
      (by rw [Category.comp_id, hd]) (SSet.yonedaEquiv.symm v₁)).trans (by rw [Category.comp_id])
    have hy : SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) v₁) = SSet.yonedaEquiv.symm v₁ ≫ φ := by
      apply SSet.yonedaEquiv.injective
      simp
    have hv₁ : (simplicialOvercategoryHomEquiv d₁ Δ[0] (SSet.yonedaEquiv.symm v₁)).val = q := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val]
      exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₁) _)
    have hv₂ : (simplicialOvercategoryVertexEquiv d₂ v₂).val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₂) _)
    calc (simplicialOvercategoryVertexEquiv d₂ (iso.hom.app (op ⦋0⦌) v₁)).val
        = (simplicialOvercategoryHomEquiv d₂ Δ[0] (SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) v₁))).val :=
          simplicialOvercategoryVertexEquiv_apply_val _ _
      _ = (simplicialOvercategoryHomEquiv d₂ Δ[0] (SSet.yonedaEquiv.symm v₁ ≫ φ)).val := by rw [hy]
      _ = q' := by rw [h1, hv₁]
      _ = (simplicialOvercategoryVertexEquiv d₂ v₂).val := hv₂.symm
  have hL : IsLimitDiagram q ↔ IsInfinityLimit d₁ v₁ := by
    have h := isInfinityLimit_iff_isLimitDiagram d₁ v₁
    have hvq : (simplicialOvercategoryVertexEquiv d₁ v₁).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₁) _)
    rw [hvq] at h
    exact h.symm
  have hR : IsLimitDiagram q' ↔ IsInfinityLimit d₂ v₂ := by
    have h := isInfinityLimit_iff_isLimitDiagram d₂ v₂
    have hvq : (simplicialOvercategoryVertexEquiv d₂ v₂).val = q' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv d₂) _)
    rw [hvq] at h
    exact h.symm
  rw [hL, hR]
  change IsFinal (simplicialOvercategory d₁) v₁ ↔ IsFinal (simplicialOvercategory d₂) v₂
  rw [← hv]
  exact Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations iso.hom hTriv v₁

private lemma horn22LeftConeIsoSquare_vertices :
    ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = squareShapeVertex 0 0) ∧
    ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌)
        ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) = squareShapeVertex 1 0) ∧
    ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌)
        ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) = squareShapeVertex 0 1) := by
  have hInrComp : simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
      horn22LeftConeIsoSquare.{u + 2}.hom =
      productSquareCospan ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom := by
    rw [horn22LeftConeIsoSquare_hom_eq]
    change LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 2})
      (horn 2 (2 : Fin 3)) ≫ cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom = _
    rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
      cospanConeProductIso.hom, productSquareCospan_eq]
  have hδ1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective rfl
  refine ⟨by rw [horn22LeftConeIsoSquare_inl]; rfl, ?_, ?_⟩
  · change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫
      simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
      horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [hInrComp, Category.assoc (stdSimplex.δ _), ← Category.assoc SSet.horn₂₂.ι₀₂,
      productSquareCospan_first]
    refine Prod.ext ?_ ?_
    · change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom) ≫
        fst (Δ[1] : SSet.{u + 2}) Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 1
      rw [Category.assoc, Category.assoc, braiding_hom_fst, SSet.ι₁_snd]; rfl
    · change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom) ≫
        snd (Δ[1] : SSet.{u + 2}) Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 0
      rw [Category.assoc, Category.assoc, braiding_hom_snd, SSet.ι₁_fst, Category.comp_id]
      exact hδ1
  · change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂) ≫
      simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
      horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [hInrComp, Category.assoc (stdSimplex.δ _), ← Category.assoc SSet.horn₂₂.ι₁₂,
      productSquareCospan_second]
    refine Prod.ext ?_ ?_
    · change ((stdSimplex.δ (1 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom) ≫
        fst (Δ[1] : SSet.{u + 2}) Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 0
      rw [Category.assoc, Category.assoc, braiding_hom_fst, lift_snd, Category.comp_id]
      exact hδ1
    · change ((stdSimplex.δ (1 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫
        (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom) ≫
        snd (Δ[1] : SSet.{u + 2}) Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 1
      rw [Category.assoc, Category.assoc, braiding_hom_snd, lift_fst]; rfl

private lemma twoDiscreteIsoNerveBoolSwapped_inv_comp_toHorn22 :
    ((twoDiscreteIsoNerveBoolSwapped.{u}.inv ≫ twoDiscreteToHorn22).app (op ⦋0⦌)
        (rTopBoolV false) =
      (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) ∧
    ((twoDiscreteIsoNerveBoolSwapped.{u}.inv ≫ twoDiscreteToHorn22).app (op ⦋0⦌)
        (rTopBoolV true) =
      (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) := by
  have hinr : (coprod.inr : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}) ≫ twoDiscreteToHorn22 =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂ := coprod.inr_desc _ _
  have hinl : (coprod.inl : (Δ[0] : SSet.{u + 2}) ⟶ twoDiscrete.{u + 2}) ≫ twoDiscreteToHorn22 =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ := coprod.inl_desc _ _
  exact
    ⟨(congrFun (congrArg (fun (η : (Δ[0] : SSet.{u + 2}) ⟶ horn 2 (2 : Fin 3)) ↦
        (η.app (op ⦋0⦌) : _ → _)) hinr)
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).trans
      (congrArg _ (stdSimplex_zero_eq _ _)),
     (congrFun (congrArg (fun (η : (Δ[0] : SSet.{u + 2}) ⟶ horn 2 (2 : Fin 3)) ↦
        (η.app (op ⦋0⦌) : _ → _)) hinl)
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).trans
      (congrArg _ (stdSimplex_zero_eq _ _))⟩

private structure Poset22 : Type (u + 2) where
  a : Fin 2
  b : Fin 2

private instance : Preorder Poset22.{u} where
  le x y := x.a ≤ y.a ∧ x.b ≤ y.b
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩

private structure Poset23 : Type (u + 2) where
  a : Fin 2
  b : Fin 3

private instance : Preorder Poset23.{u} where
  le x y := x.a ≤ y.a ∧ x.b ≤ y.b
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩

private structure Poset32 : Type (u + 2) where
  a : Fin 3
  b : Fin 2

private instance : Preorder Poset32.{u} where
  le x y := x.a ≤ y.a ∧ x.b ≤ y.b
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩

/-- The canonical strict `2 × 2` square shape `Δ[1] ⊗ Δ[1] ⟶ nerve Poset22.{u}`. -/
private def squareShape22 : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ nerve Poset22.{u} where
  app _ := ↾fun p ↦
    { obj := fun t ↦ ⟨stdSimplex.asOrderHom p.1 t, stdSimplex.asOrderHom p.2 t⟩
      map := fun h ↦ homOfLE
        ⟨(stdSimplex.asOrderHom p.1).monotone (leOfHom h),
         (stdSimplex.asOrderHom p.2).monotone (leOfHom h)⟩
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private def sheafProductTopos
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    (𝒳 : SSet.{u + 1}) (a b : Fin 2) : SSet.{u + 1} :=
  match a, b with
  | 0, 0 => (sheavesOfSpace K 𝒳 : SSet.{u + 1})
  | 1, 0 => (sheavesOfSpace K spaces.{u} : SSet.{u + 1})
  | 0, 1 => 𝒳
  | 1, 1 => spaces.{u}

private theorem sheafProductTopos_isInfinityTopos
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {𝒳 : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} 𝒳 spaces.{u})
    (a b : Fin 2) : IsInfinityTopos.{u, u + 1} (sheafProductTopos K 𝒳 a b) :=
  match a, b with
  | 0, 0 => isInfinityTopos_sheavesOfSpace_with_topos K π.sourceTopos
  | 1, 0 => isInfinityTopos_sheavesOfSpace_with_topos K isInfinityTopos_spaces.{u}
  | 0, 1 => π.sourceTopos
  | 1, 1 => isInfinityTopos_spaces.{u}

private def sheafProductGM
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {𝒳 : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} 𝒳 spaces.{u})
    (a₁ a₂ b₁ b₂ : Fin 2) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    GeometricMorphism.{u, u + 1} (sheafProductTopos K 𝒳 a₁ b₁) (sheafProductTopos K 𝒳 a₂ b₂) :=
  match a₁, a₂, b₁, b₂, ha, hb with
  | 0, 0, 0, 0, _, _ => identityGeometricMorphism (sheafProductTopos_isInfinityTopos K π 0 0)
  | 1, 1, 0, 0, _, _ => identityGeometricMorphism (sheafProductTopos_isInfinityTopos K π 1 0)
  | 0, 0, 1, 1, _, _ => identityGeometricMorphism (sheafProductTopos_isInfinityTopos K π 0 1)
  | 1, 1, 1, 1, _, _ => identityGeometricMorphism (sheafProductTopos_isInfinityTopos K π 1 1)
  | 0, 1, 0, 0, _, _ => sheavesPostcompGM K π
  | 0, 1, 1, 1, _, _ => π
  | 0, 0, 0, 1, _, _ => SheafToposProducts.sheafGlobalSectionsGeometricMorphism K π.sourceTopos
  | 1, 1, 0, 1, _, _ =>
      SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u}
  | 0, 1, 0, 1, _, _ => (sheavesPostcompGM K π).comp
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u})

private def sheafProductDiagram
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {𝒳 : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} 𝒳 spaces.{u}) :
    Poset22.{u} ⥤ ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} where
  obj x := rTopSimplicialObj (sheafProductTopos_isInfinityTopos K π x.a x.b)
  map {x y} f := rTopSimplicialHom
    (sheafProductGM K π x.a y.a x.b y.b (leOfHom f).1 (leOfHom f).2)
  map_id := by
    rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> exact rTopSimplicialHom_id _
  map_comp := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ f₁ f₂
    have ha₁ : a₁ ≤ a₂ := (leOfHom f₁).1
    have ha₂ : a₂ ≤ a₃ := (leOfHom f₂).1
    have hb₁ : b₁ ≤ b₂ := (leOfHom f₁).2
    have hb₂ : b₂ ≤ b₃ := (leOfHom f₂).2
    refine (rTopSimplicialHom_eq_of_pushforward_eq ?_).trans (rTopSimplicialHom_comp _ _).symm
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;>
      fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;>
      (try exact absurd ha₁ (by decide)) <;>
      (try exact absurd ha₂ (by decide)) <;>
      (try exact absurd hb₁ (by decide)) <;>
      (try exact absurd hb₂ (by decide)) <;>
      dsimp only [sheafProductGM, identityGeometricMorphism_pushforward, GeometricMorphism.comp] <;>
      (try simp only [Category.id_comp, Category.comp_id])
    exact (sheavesPostcompGM_globalSections_comm K π).symm

/-- The canonical strict product square `Shv(K; 𝒳) ⟶ Shv(K)` over `π : 𝒳 ⟶ 𝒮` in `rTop.{u}`. -/
private def sheafProductSquare
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {𝒳 : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} 𝒳 spaces.{u}) :
    (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  squareShape22 ≫ nerveMap (sheafProductDiagram K π) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
    rTopNerveIso.{u}.hom

section SheafProductPullback

attribute [local instance] kanQuillenModelCategory

private theorem isInjectivelyFibrant_discrete_kan
    (G : RTopBinaryIndex.{u} ⥤ SSet.{u + 2})
    (hGKan : ∀ a : RTopBinaryIndex.{u}, (G.obj a).KanComplex) :
    IsInjectivelyFibrant G := by
  intro U V i hi
  constructor
  intro f t sq
  have hLift (a : RTopBinaryIndex.{u}) :
      HasLiftingProperty (i.app a) (terminal.from (G.obj a)) := by
    have : HomotopicalAlgebra.Cofibration (i.app a) :=
      (HomotopicalAlgebra.cofibration_iff _).2 (hi.1 a)
    have : HomotopicalAlgebra.WeakEquivalence (i.app a) :=
      (HomotopicalAlgebra.weakEquivalence_iff _).2 (hi.2 a)
    have : HomotopicalAlgebra.IsFibrant (G.obj a) :=
      (kanQuillen_isFibrant_iff_kanComplex (G.obj a)).2 (hGKan a)
    infer_instance
  have hObj (a : RTopBinaryIndex.{u}) :
      CommSq.HasLift (CommSq.mk (by
        have h := congrArg (fun α ↦ α.app a) sq.w
        exact h : f.app a ≫ terminal.from (G.obj a) = i.app a ≫ t.app a)) :=
    (hLift a).sq_hasLift _
  let l : V ⟶ G :=
    { app := fun a ↦ (hObj a).exists_lift.some.l
      naturality := fun a b g ↦ by
        obtain rfl : a = b := Discrete.ext (Discrete.eq_of_hom g)
        have hg : g = 𝟙 a := Subsingleton.elim g (𝟙 a)
        subst hg; simp }
  exact ⟨⟨l, NatTrans.ext (funext fun a ↦ (hObj a).exists_lift.some.fac_left),
    (Functor.isTerminalConst RTopBinaryIndex.{u} terminalIsTerminal).hom_ext _ _⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isHomotopyLimit_sheafToposRTopOrdinaryCone
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {𝒳 : SSet.{u + 1}} (h𝒳 : IsInfinityTopos.{u, u + 1} 𝒳)
    {πR : 𝒳 ⟶ spaces.{u}} (hπR : IsGeometricPushforward πR)
    (W : ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) :
    IsHomotopyLimit ((enrichedHomFunctor SSet.{u + 2}
      (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) W).mapCone
        (sheafToposRTopOrdinaryCone K h𝒳 hπR)) := by
  let : ∀ a b : ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u},
      (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ kanComplex_rTopSimplicial_hom a b
  let : (simplicialNerveFunctor.obj rTopSimplicial.{u}).Quasicategory :=
    SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u})
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  have hLim0 : IsProductDiagram (sheafToposRTopProductCone K h𝒳 hπR) :=
    isProductDiagram_sheafToposRTopProductCone K h𝒳 hπR
  unfold IsProductDiagram sheafToposRTopProductCone at hLim0
  rw [← Category.assoc,
    isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso rTopNerveIso.{u}.hom)] at hLim0
  have hLim1 : IsLimitDiagram
      ((ordinaryStrictCone (sheafToposRTopOrdinaryCone K h𝒳 hπR)).nerve) :=
    (isLimitDiagram_precomp_iso_iff (discreteSimplicialNerveIso RTopBinaryIndex.{u}) _).2 hLim0
  let : HasTerminal (StrictEnrichedCocone.Presheaves
      (EnrichedCat.of SSet.{u + 2} (DiscreteSimplicialIndex RTopBinaryIndex.{u})ᵒᵖ)) :=
    hasTerminal_nativePresheaves _
  rw [StrictEnrichedCone.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit
      (ordinaryStrictCone (sheafToposRTopOrdinaryCone K h𝒳 hπR))
      (fun x y ↦ kanComplex_discreteSimplicialIndex x y)
      (fun x y ↦ kanComplex_rTopSimplicial_hom x y),
    DiscreteIndex.exhibitsHomotopyLimit_iff] at hLim1
  exact hLim1 W

private theorem isLimitDiagram_productSpan_sheafProductSquare
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {𝒳 : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} 𝒳 spaces.{u}) :
    IsLimitDiagram (productSpanOfSquare (sheafProductSquare K π)) := by
  let pt (a b : Fin 2) : Poset22.{u} := ⟨a, b⟩
  let D := sheafProductDiagram K π
  let hπ : IsGeometricPushforward π.pushforward := ⟨π.inverseImage, π.adjunction, π.leftExact⟩
  let posetToP : ProductConePoset (ULift.{u + 2} Bool) ⥤ Poset22.{u} :=
    { obj := fun x ↦ match x with
        | none => pt 0 0
        | some ⟨false⟩ => pt 0 1
        | some ⟨true⟩ => pt 1 0
      map := fun {x y} f ↦ homOfLE (by
        rcases leOfHom (X := ProductConePoset (ULift.{u + 2} Bool)) f with h | h
        · subst h; exact ⟨Fin.zero_le _, Fin.zero_le _⟩
        · subst h; exact ⟨le_rfl, le_rfl⟩)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  have hShapeEq : productSpanOfSquare (𝟙 _) ≫ squareShape22.{u} =
      simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteIsoNerveBoolSwapped.hom) ≫
        nerveLeftCone (productConeInPoset (ULift.{u + 2} Bool)) ≫ nerveMap posetToP := by
    apply hom_nerve_ext_of_thin
    intro z
    obtain ⟨hHornApex, hHorn0, hHorn1⟩ := horn22LeftConeIsoSquare_vertices.{u}
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} z with
      ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain rfl : x = stdSimplex.obj₀Equiv.symm 0 := stdSimplex_zero_eq x _
      have hLHS : (simplicialJoinInl (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫
          productSpanOfSquare (𝟙 _) ≫ squareShape22.{u}).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) =
          squareShape22.{u}.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
        have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫
            productSpanOfSquare (𝟙 _) =
            simplicialJoinInl (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
              horn22LeftConeIsoSquare.{u + 2}.hom := by
          dsimp only [productSpanOfSquare]
          rw [Category.comp_id, ← Category.assoc]
          exact congrArg (· ≫ horn22LeftConeIsoSquare.{u + 2}.hom)
            ((LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
              (𝟙 (Δ[0] : SSet.{u + 2})) twoDiscreteToHorn22).trans (Category.id_comp _))
        rw [← Category.assoc, hInl, Category.assoc]
        exact congrArg (squareShape22.{u}.app (op ⦋0⦌)) hHornApex
      have hRHS : (simplicialJoinInl (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫
          simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteIsoNerveBoolSwapped.hom) ≫
            nerveLeftCone (productConeInPoset (ULift.{u + 2} Bool)) ≫
              nerveMap posetToP).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (nervePoint (none : ProductConePoset (ULift.{u + 2} Bool)) ≫
            nerveMap posetToP).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        have hComp : simplicialJoinInl (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫
            simplicialJoinBifunctor.map
                (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteIsoNerveBoolSwapped.hom) ≫
              nerveLeftCone (productConeInPoset (ULift.{u + 2} Bool)) ≫
                nerveMap posetToP =
            nervePoint (none : ProductConePoset (ULift.{u + 2} Bool)) ≫ nerveMap posetToP := by
          have hInl : simplicialJoinInl (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫
              simplicialJoinBifunctor.map
                (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteIsoNerveBoolSwapped.hom) =
              simplicialLeftConePoint.app (nerve RTopBinaryIndex.{u}) :=
            (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
              (𝟙 (Δ[0] : SSet.{u + 2})) twoDiscreteIsoNerveBoolSwapped.hom).trans
              (Category.id_comp _)
          rw [← Category.assoc, hInl,
            ← Category.assoc (simplicialLeftConePoint.app _) (nerveLeftCone _),
            simplicialLeftConePoint_nerveLeftCone]
          rfl
        rw [hComp]
      exact hLHS.trans ((CategoryTheory.Functor.ext (fun k ↦ by fin_cases k; rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)).trans hRHS.symm)
    · have hy : y = twoDiscreteIsoNerveBoolSwapped.inv.app (op ⦋0⦌)
          (twoDiscreteIsoNerveBoolSwapped.hom.app (op ⦋0⦌) y) :=
        (Iso.hom_inv_id_app_apply twoDiscreteIsoNerveBoolSwapped (op ⦋0⦌) y).symm
      obtain ⟨⟨⟨b⟩⟩, hb⟩ :=
        (nerveEquiv (C := RTopBinaryIndex.{u})).symm.surjective
          (twoDiscreteIsoNerveBoolSwapped.hom.app (op ⦋0⦌) y)
      rw [hy, ← hb]
      have hLHS_comp : twoDiscreteIsoNerveBoolSwapped.inv ≫
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫
            productSpanOfSquare (𝟙 _) ≫ squareShape22.{u} =
          (twoDiscreteIsoNerveBoolSwapped.inv ≫ twoDiscreteToHorn22) ≫
            (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
              horn22LeftConeIsoSquare.{u + 2}.hom) ≫ squareShape22.{u} := by
        have hInr : simplicialJoinInr (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫
            productSpanOfSquare (𝟙 _) =
            twoDiscreteToHorn22 ≫
              simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
                horn22LeftConeIsoSquare.{u + 2}.hom := by
          dsimp only [productSpanOfSquare]
          rw [Category.comp_id, ← Category.assoc]
          exact congrArg (· ≫ horn22LeftConeIsoSquare.{u + 2}.hom)
            (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 2})) twoDiscreteToHorn22)
        rw [← Category.assoc (simplicialJoinInr _ _) (productSpanOfSquare _), hInr]
        simp only [Category.assoc]
      have hRHS_comp : twoDiscreteIsoNerveBoolSwapped.inv ≫
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫
            simplicialJoinBifunctor.map
                (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteIsoNerveBoolSwapped.hom) ≫
              nerveLeftCone (productConeInPoset (ULift.{u + 2} Bool)) ≫
                nerveMap posetToP =
          nerveMap (productConeBaseFunctor (ULift.{u + 2} Bool) ⋙ posetToP) := by
        have hInr : simplicialJoinInr (Δ[0] : SSet.{u + 2}) twoDiscrete.{u + 2} ≫
            simplicialJoinBifunctor.map
              (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteIsoNerveBoolSwapped.hom) =
            twoDiscreteIsoNerveBoolSwapped.hom ≫
              simplicialLeftConeDiagram.app (nerve RTopBinaryIndex.{u}) :=
          simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 2}))
            twoDiscreteIsoNerveBoolSwapped.hom
        rw [← Category.assoc (simplicialJoinInr _ _), hInr, Category.assoc,
          ← Category.assoc (simplicialLeftConeDiagram.app _) (nerveLeftCone _),
          simplicialLeftConeDiagram_nerveLeftCone, ← nerveMap_comp_eq,
          Iso.inv_hom_id_assoc]
      have hL_eval := ConcreteCategory.congr_hom (congr_app hLHS_comp (op ⦋0⦌)) (rTopBoolV b)
      have hR_eval := ConcreteCategory.congr_hom (congr_app hRHS_comp (op ⦋0⦌)) (rTopBoolV b)
      obtain ⟨hInvFalse, hInvTrue⟩ := twoDiscreteIsoNerveBoolSwapped_inv_comp_toHorn22.{u}
      cases b
      · refine hL_eval.trans ((?_ : _ = _).trans hR_eval.symm)
        change squareShape22.{u}.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
            horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌)
            ((twoDiscreteIsoNerveBoolSwapped.inv ≫ twoDiscreteToHorn22).app (op ⦋0⦌)
              (rTopBoolV false))) = _
        rw [hInvFalse, hHorn1]
        exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k; rfl)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      · refine hL_eval.trans ((?_ : _ = _).trans hR_eval.symm)
        change squareShape22.{u}.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3)) ≫
            horn22LeftConeIsoSquare.{u + 2}.hom).app (op ⦋0⦌)
            ((twoDiscreteIsoNerveBoolSwapped.inv ≫ twoDiscreteToHorn22).app (op ⦋0⦌)
              (rTopBoolV true))) = _
        rw [hInvTrue, hHorn0]
        exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k; rfl)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
  let F := posetToP ⋙ D
  have hSpanEq : productSpanOfSquare (sheafProductSquare K π) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ twoDiscreteIsoNerveBoolSwapped.hom) ≫
        (nerveLeftCone (productConeInPoset (ULift.{u + 2} Bool)) ≫ nerveMap F ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u})) ≫
        rTopNerveIso.{u}.hom := by
    have hProdComp : productSpanOfSquare (sheafProductSquare K π) =
        productSpanOfSquare (𝟙 _) ≫ sheafProductSquare K π := by
      dsimp only [productSpanOfSquare]; simp only [Category.id_comp, Category.assoc]
    rw [hProdComp]
    dsimp only [sheafProductSquare, F]
    rw [← Category.assoc (productSpanOfSquare (𝟙 _)) squareShape22, hShapeEq]
    simp only [Category.assoc]
    rw [← Category.assoc (nerveMap posetToP) (nerveMap D), nerveMap_comp_eq]
  rw [hSpanEq, ← isLimitDiagram_precomp_iso_iff twoDiscreteIsoNerveBoolSwapped]
  let : ∀ a b : ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u},
      (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ kanComplex_rTopSimplicial_hom a b
  let : (simplicialNerveFunctor.obj rTopSimplicial.{u}).Quasicategory :=
    SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u})
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  rw [isLimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso rTopNerveIso.{u}.hom)]
  apply isLimitDiagram_strictCoherentCone_of_strictKanCone (B := rTopSimplicial.{u})
    (fun x y ↦ kanComplex_rTopSimplicial_hom x y) F
    (nerveLeftCone (productConeInPoset (ULift.{u + 2} Bool)))
  intro W
  let H := enrichedDiagramHomFunctor rTopSimplicial.{u} F W
  let A : ULift.{u + 2} Bool → SSet.{u + 2} := fun i ↦ H.obj (some i)
  have hH : ∀ x, (H.obj x).KanComplex := fun x ↦ kanComplex_rTopSimplicial_hom W (F.obj x)
  have hA : ∀ i, (A i).KanComplex := fun i ↦ hH (some i)
  have hProdKan : ∀ x : ProductConePoset (ULift.{u + 2} Bool),
      ((strictProductPosetDiagram A).obj x).KanComplex := fun x ↦ by
    cases x with
    | none => exact (kanHomotopyProduct fun i ↦ ⟨A i, hA i⟩).isKan
    | some i => exact hA i
  let η : H ⟶ strictProductPosetDiagram A :=
    { app := fun x ↦ match x with
        | none => Pi.lift (fun i : ULift.{u + 2} Bool ↦
            H.map (homOfLE (Or.inl rfl) : (none : ProductConePoset (ULift.{u + 2} Bool)) ⟶ some i))
        | some i => 𝟙 (A i)
      naturality := fun x y f ↦ by
        cases x with
        | none =>
          cases y with
          | none =>
            have hf : f = 𝟙 none := Subsingleton.elim _ _
            subst hf; simp
          | some i =>
            change H.map f ≫ 𝟙 (A i) = _ ≫ Pi.π A i
            rw [Category.comp_id, Pi.lift_comp_π]
            exact congrArg H.map (Subsingleton.elim _ _)
        | some i =>
          cases y with
          | none => exact (productConePoset_not_some_le_none
              (leOfHom (X := ProductConePoset (ULift.{u + 2} Bool)) f)).elim
          | some j =>
            have hij := productConePoset_some_eq
              (leOfHom (X := ProductConePoset (ULift.{u + 2} Bool)) f)
            subst hij
            have hf : f = 𝟙 (some i) := Subsingleton.elim _ _
            subst hf; simp }
  have hη : ∀ x, simplicialGeometricWeakEquivalences (η.app x) := by
    intro x
    cases x with
    | some i =>
      dsimp only [η]
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      exact MorphismProperty.of_isIso _ _
    | none =>
      let G := sheafToposRTopDiagram K π.sourceTopos ⋙
        enrichedHomFunctor SSet.{u + 2} (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) W
      have hGKan : ∀ a : RTopBinaryIndex.{u}, (G.obj a).KanComplex := fun a ↦
        kanComplex_rTopSimplicial_hom W ((sheafToposRTopDiagram K π.sourceTopos).obj a)
      let R : InjectiveFibrantReplacement G :=
        { diagram := G
          hom := 𝟙 G
          weakEquivalence := (diagramWeakEquivalences_iff (𝟙 G)).2 fun a ↦ by
            change HomotopicalAlgebra.WeakEquivalence (𝟙 (G.obj a)); infer_instance
          fibrant := isInjectivelyFibrant_discrete_kan G hGKan }
      have hGA : ∀ i : ULift.{u + 2} Bool, G.obj ⟨i⟩ = A i := by
        rintro ⟨false | true⟩ <;> rfl
      let tCone : Cone R.diagram :=
        { pt := ∏ᶜ A
          π :=
            { app := fun ⟨i⟩ ↦ Pi.π A i ≫ eqToHom (hGA i).symm
              naturality := fun ⟨a⟩ ⟨b⟩ g ↦ by
                obtain rfl : a = b := Discrete.eq_of_hom g
                have hg : g = 𝟙 _ := Subsingleton.elim g (𝟙 _)
                subst hg
                dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
                rw [R.diagram.map_id ⟨a⟩, Category.id_comp, Category.comp_id] } }
      let htLim : IsLimit tCone :=
        { lift := fun s ↦ Pi.lift (fun i ↦ s.π.app ⟨i⟩ ≫ eqToHom (hGA i))
          fac := fun s ⟨i⟩ ↦ by
            dsimp only [tCone]
            rw [← Category.assoc, Pi.lift_comp_π, Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.comp_id]
          uniq := fun s m hm ↦ by
            apply Pi.hom_ext; intro i
            rw [Pi.lift_comp_π, ← hm ⟨i⟩]
            dsimp only [tCone]
            rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] }
      let cW := (enrichedHomFunctor SSet.{u + 2}
        (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) W).mapCone
          (sheafToposRTopOrdinaryCone K π.sourceTopos hπ)
      have hWeak := (isHomotopyLimit_kanQuillen_iff cW R htLim).1
        (isHomotopyLimit_sheafToposRTopOrdinaryCone K π.sourceTopos hπ W)
      have hEqLift : htLim.lift ((Cone.postcompose R.hom).obj cW) = η.app none := by
        apply Pi.hom_ext
        rintro ⟨false | true⟩
        · change (Pi.lift _) ≫ Pi.π A ⟨false⟩ = (Pi.lift _) ≫ Pi.π A ⟨false⟩
          rw [Pi.lift_comp_π, Pi.lift_comp_π]
          simp only [Cone.postcompose_obj_π, eqToHom_refl, Category.comp_id]
          rfl
        · change (Pi.lift _) ≫ Pi.π A ⟨true⟩ = (Pi.lift _) ≫ Pi.π A ⟨true⟩
          rw [Pi.lift_comp_π, Pi.lift_comp_π]
          simp only [Cone.postcompose_obj_π, eqToHom_refl, Category.comp_id]
          exact congrArg (eHomWhiskerLeft SSet.{u + 2} W)
            (rTopSimplicialHom_eq_of_pushforward_eq
              (sheavesPostcompGM_pushforward_eq_spaces K π)).symm
      rwa [← hEqLift]
  rw [isLimitDiagram_strictKanCone_iff]
  have hBase := (isLimitDiagram_strictKanCone_iff
    (nerveLeftCone (productConeInPoset (ULift.{u + 2} Bool)))
    (strictProductPosetDiagram A) hProdKan).1 (isLimitDiagram_strictKanCone_product A hA)
  exact ((RelativeNerve.relativeNerve_covariantZigzag_of_weakEquivalence hH hProdKan η hη).sectionRestriction_iff
    (nerveLeftCone (productConeInPoset (ULift.{u + 2} Bool)))
    (simplicialLeftConeDiagram.app _)).2 hBase

end SheafProductPullback

/-- Edges and pullback property of `sheafProductSquare K π` (HTT Theorem 7.3.3.9). -/
private theorem sheafProductSquare_spec
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {𝒳 : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} 𝒳 spaces.{u}) :
    let σ := sheafProductSquare K π
    squareTopEdge σ = geometricMorphismEdge (sheavesPostcompGM K π) ∧
    squareLeftEdge σ =
      geometricMorphismEdge
        (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K π.sourceTopos) ∧
    squareRightEdge σ =
      geometricMorphismEdge
        (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u}) ∧
    squareBottomEdge σ = geometricMorphismEdge π ∧
    IsPullbackSquare σ := by
  intro σ
  let pt (a b : Fin 2) : Poset22.{u} := ⟨a, b⟩
  let hom {a₁ a₂ b₁ b₂ : Fin 2} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : pt a₁ b₁ ⟶ pt a₂ b₂ :=
    homOfLE (show pt a₁ b₁ ≤ pt a₂ b₂ from ⟨ha, hb⟩)
  let D := sheafProductDiagram K π
  have hTop : squareTopEdge σ = geometricMorphismEdge (sheavesPostcompGM K π) := by
    refine ordinaryRTopDiagram_edge_eq squareShape22 D SSet.ι₀
      (hom (a₁ := 0) (a₂ := 1) (b₁ := 0) (b₂ := 0) (by decide) (by decide))
      (sheavesPostcompGM K π) ?_ rfl rfl (by simp [D, sheafProductDiagram, sheafProductGM, pt])
    refine CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hLeft : squareLeftEdge σ = geometricMorphismEdge
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K π.sourceTopos) := by
    refine ordinaryRTopDiagram_edge_eq squareShape22 D (leftCylinderEndpoint 0 Δ[1])
      (hom (a₁ := 0) (a₂ := 0) (b₁ := 0) (b₂ := 1) (by decide) (by decide))
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K π.sourceTopos)
      ?_ rfl rfl (by simp [D, sheafProductDiagram, sheafProductGM, pt])
    refine CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hRight : squareRightEdge σ = geometricMorphismEdge
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u}) := by
    refine ordinaryRTopDiagram_edge_eq squareShape22 D (leftCylinderEndpoint 1 Δ[1])
      (hom (a₁ := 1) (a₂ := 1) (b₁ := 0) (b₂ := 1) (by decide) (by decide))
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u})
      ?_ rfl rfl (by simp [D, sheafProductDiagram, sheafProductGM, pt])
    refine CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hBot : squareBottomEdge σ = geometricMorphismEdge π := by
    refine ordinaryRTopDiagram_edge_eq squareShape22 D SSet.ι₁
      (hom (a₁ := 0) (a₂ := 1) (b₁ := 1) (b₂ := 1) (by decide) (by decide))
      π ?_ rfl rfl (by simp [D, sheafProductDiagram, sheafProductGM, pt])
    refine CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hCorner11 : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = spacesRTopVertex.{u} := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ squareRightEdge σ =
        SSet.const (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
      dsimp only [squareRightEdge]
      rw [← Category.assoc]
      have hV : stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) =
          SSet.const (squareShapeVertex 1 1) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)
      rw [hV, SSet.const_comp]
    have h1 := congrArg SSet.yonedaEquiv h0
    rw [SSet.yonedaEquiv_const, hRight] at h1
    apply Subtype.ext
    apply catInfinity.vertexEquiv.{u + 1}.injective
    have hsub : (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
        geometricMorphismEdge
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u}))).val =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
          geometricMorphismEdge
            (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u}) ≫
            rTop.{u}.ι) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl
    rw [← h1, hsub, stdSimplex.yonedaEquiv_δ_comp]
    obtain ⟨_, h₀, _⟩ := edgeFunctor_geometricMorphismEdge
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u})
    exact h₀.trans (Equiv.apply_symm_apply catInfinity.vertexEquiv.{u + 1} _).symm
  have hPB : IsPullbackSquare σ :=
    (isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal σ
      (hCorner11.symm ▸ isFinal_spaces_rTop.{u})).2
      (isLimitDiagram_productSpan_sheafProductSquare K π)
  exact ⟨hTop, hLeft, hRight, hBot, hPB⟩

private def poset23Topos
    (A00 A10 A01 A11 A02 A12 : SSet.{u + 1}) (a : Fin 2) (b : Fin 3) : SSet.{u + 1} :=
  match a, b with
  | 0, 0 => A00
  | 1, 0 => A10
  | 0, 1 => A01
  | 1, 1 => A11
  | 0, 2 => A02
  | 1, 2 => A12

private theorem poset23Topos_isInfinityTopos
    {A00 A10 A01 A11 A02 A12 : SSet.{u + 1}}
    (j'' : GeometricMorphism.{u, u + 1} A00 A01)
    (j' : GeometricMorphism.{u, u + 1} A10 A11)
    (gK : GeometricMorphism.{u, u + 1} A01 A11)
    (g : GeometricMorphism.{u, u + 1} A02 A12)
    (a : Fin 2) (b : Fin 3) :
    IsInfinityTopos.{u, u + 1} (poset23Topos A00 A10 A01 A11 A02 A12 a b) :=
  match a, b with
  | 0, 0 => j''.sourceTopos
  | 1, 0 => j'.sourceTopos
  | 0, 1 => gK.sourceTopos
  | 1, 1 => gK.targetTopos
  | 0, 2 => g.sourceTopos
  | 1, 2 => g.targetTopos

private def poset23GM
    {A00 A10 A01 A11 A02 A12 : SSet.{u + 1}}
    (rL : GeometricMorphism.{u, u + 1} A00 A10)
    (gK : GeometricMorphism.{u, u + 1} A01 A11)
    (g : GeometricMorphism.{u, u + 1} A02 A12)
    (j'' : GeometricMorphism.{u, u + 1} A00 A01)
    (j' : GeometricMorphism.{u, u + 1} A10 A11)
    (Γ'' : GeometricMorphism.{u, u + 1} A01 A02)
    (Γ' : GeometricMorphism.{u, u + 1} A11 A12)
    (a₁ a₂ : Fin 2) (b₁ b₂ : Fin 3) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    GeometricMorphism.{u, u + 1}
      (poset23Topos A00 A10 A01 A11 A02 A12 a₁ b₁)
      (poset23Topos A00 A10 A01 A11 A02 A12 a₂ b₂) :=
  match a₁, a₂, b₁, b₂, ha, hb with
  | 0, 0, 0, 0, _, _ => identityGeometricMorphism (poset23Topos_isInfinityTopos j'' j' gK g 0 0)
  | 1, 1, 0, 0, _, _ => identityGeometricMorphism (poset23Topos_isInfinityTopos j'' j' gK g 1 0)
  | 0, 0, 1, 1, _, _ => identityGeometricMorphism (poset23Topos_isInfinityTopos j'' j' gK g 0 1)
  | 1, 1, 1, 1, _, _ => identityGeometricMorphism (poset23Topos_isInfinityTopos j'' j' gK g 1 1)
  | 0, 0, 2, 2, _, _ => identityGeometricMorphism (poset23Topos_isInfinityTopos j'' j' gK g 0 2)
  | 1, 1, 2, 2, _, _ => identityGeometricMorphism (poset23Topos_isInfinityTopos j'' j' gK g 1 2)
  | 0, 1, 0, 0, _, _ => rL
  | 0, 1, 1, 1, _, _ => gK
  | 0, 1, 2, 2, _, _ => g
  | 0, 0, 0, 1, _, _ => j''
  | 1, 1, 0, 1, _, _ => j'
  | 0, 0, 1, 2, _, _ => Γ''
  | 1, 1, 1, 2, _, _ => Γ'
  | 0, 0, 0, 2, _, _ => j''.comp Γ''
  | 1, 1, 0, 2, _, _ => j'.comp Γ'
  | 0, 1, 0, 1, _, _ => rL.comp j'
  | 0, 1, 1, 2, _, _ => gK.comp Γ'
  | 0, 1, 0, 2, _, _ => rL.comp (j'.comp Γ')

private def poset23Diagram
    {A00 A10 A01 A11 A02 A12 : SSet.{u + 1}}
    (rL : GeometricMorphism.{u, u + 1} A00 A10)
    (gK : GeometricMorphism.{u, u + 1} A01 A11)
    (g : GeometricMorphism.{u, u + 1} A02 A12)
    (j'' : GeometricMorphism.{u, u + 1} A00 A01)
    (j' : GeometricMorphism.{u, u + 1} A10 A11)
    (Γ'' : GeometricMorphism.{u, u + 1} A01 A02)
    (Γ' : GeometricMorphism.{u, u + 1} A11 A12)
    (wTop : rL.pushforward ≫ j'.pushforward = j''.pushforward ≫ gK.pushforward)
    (wBot : gK.pushforward ≫ Γ'.pushforward = Γ''.pushforward ≫ g.pushforward) :
    Poset23.{u} ⥤ ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} where
  obj x := rTopSimplicialObj (poset23Topos_isInfinityTopos j'' j' gK g x.a x.b)
  map {x y} f := rTopSimplicialHom
    (poset23GM rL gK g j'' j' Γ'' Γ' x.a y.a x.b y.b
      (leOfHom (X := Poset23.{u}) f).1 (leOfHom (X := Poset23.{u}) f).2)
  map_id := by
    rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> exact rTopSimplicialHom_id _
  map_comp := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ f₁ f₂
    have ha₁ : a₁ ≤ a₂ := (leOfHom (X := Poset23.{u}) f₁).1
    have ha₂ : a₂ ≤ a₃ := (leOfHom (X := Poset23.{u}) f₂).1
    have hb₁ : b₁ ≤ b₂ := (leOfHom (X := Poset23.{u}) f₁).2
    have hb₂ : b₂ ≤ b₃ := (leOfHom (X := Poset23.{u}) f₂).2
    have wTop' : rL.pushforward ≫ j'.pushforward ≫ Γ'.pushforward =
        j''.pushforward ≫ gK.pushforward ≫ Γ'.pushforward := by
      rw [← Category.assoc, wTop, Category.assoc]
    have wOut' : rL.pushforward ≫ j'.pushforward ≫ Γ'.pushforward =
        j''.pushforward ≫ Γ''.pushforward ≫ g.pushforward := by
      rw [wTop', wBot]
    refine (rTopSimplicialHom_eq_of_pushforward_eq ?_).trans (rTopSimplicialHom_comp _ _).symm
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;>
      fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;>
      (try exact absurd ha₁ (by decide)) <;>
      (try exact absurd ha₂ (by decide)) <;>
      (try exact absurd hb₁ (by decide)) <;>
      (try exact absurd hb₂ (by decide)) <;>
      dsimp only [poset23GM, identityGeometricMorphism_pushforward, GeometricMorphism.comp] <;>
      (try simp only [Category.id_comp, Category.comp_id, Category.assoc]) <;>
      (try exact wTop) <;>
      (try exact wTop') <;>
      (try exact wOut');
      exact wBot

private def poset32Topos
    (B00 B10 B20 B01 B11 B21 : SSet.{u + 1}) (a : Fin 3) (b : Fin 2) : SSet.{u + 1} :=
  match a, b with
  | 0, 0 => B00
  | 1, 0 => B10
  | 2, 0 => B20
  | 0, 1 => B01
  | 1, 1 => B11
  | 2, 1 => B21

private theorem poset32Topos_isInfinityTopos
    {B00 B10 B20 B01 B11 B21 : SSet.{u + 1}}
    (gK : GeometricMorphism.{u, u + 1} B00 B10)
    (πK : GeometricMorphism.{u, u + 1} B10 B20)
    (g : GeometricMorphism.{u, u + 1} B01 B11)
    (π' : GeometricMorphism.{u, u + 1} B11 B21)
    (a : Fin 3) (b : Fin 2) :
    IsInfinityTopos.{u, u + 1} (poset32Topos B00 B10 B20 B01 B11 B21 a b) :=
  match a, b with
  | 0, 0 => gK.sourceTopos
  | 1, 0 => gK.targetTopos
  | 2, 0 => πK.targetTopos
  | 0, 1 => g.sourceTopos
  | 1, 1 => g.targetTopos
  | 2, 1 => π'.targetTopos

private def poset32GM
    {B00 B10 B20 B01 B11 B21 : SSet.{u + 1}}
    (gK : GeometricMorphism.{u, u + 1} B00 B10)
    (πK : GeometricMorphism.{u, u + 1} B10 B20)
    (gπK : GeometricMorphism.{u, u + 1} B00 B20)
    (g : GeometricMorphism.{u, u + 1} B01 B11)
    (π' : GeometricMorphism.{u, u + 1} B11 B21)
    (gπ' : GeometricMorphism.{u, u + 1} B01 B21)
    (Γ0 : GeometricMorphism.{u, u + 1} B00 B01)
    (Γ1 : GeometricMorphism.{u, u + 1} B10 B11)
    (Γ2 : GeometricMorphism.{u, u + 1} B20 B21)
    (a₁ a₂ : Fin 3) (b₁ b₂ : Fin 2) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    GeometricMorphism.{u, u + 1}
      (poset32Topos B00 B10 B20 B01 B11 B21 a₁ b₁)
      (poset32Topos B00 B10 B20 B01 B11 B21 a₂ b₂) :=
  match a₁, a₂, b₁, b₂, ha, hb with
  | 0, 0, 0, 0, _, _ => identityGeometricMorphism (poset32Topos_isInfinityTopos gK πK g π' 0 0)
  | 1, 1, 0, 0, _, _ => identityGeometricMorphism (poset32Topos_isInfinityTopos gK πK g π' 1 0)
  | 2, 2, 0, 0, _, _ => identityGeometricMorphism (poset32Topos_isInfinityTopos gK πK g π' 2 0)
  | 0, 0, 1, 1, _, _ => identityGeometricMorphism (poset32Topos_isInfinityTopos gK πK g π' 0 1)
  | 1, 1, 1, 1, _, _ => identityGeometricMorphism (poset32Topos_isInfinityTopos gK πK g π' 1 1)
  | 2, 2, 1, 1, _, _ => identityGeometricMorphism (poset32Topos_isInfinityTopos gK πK g π' 2 1)
  | 0, 1, 0, 0, _, _ => gK
  | 1, 2, 0, 0, _, _ => πK
  | 0, 2, 0, 0, _, _ => gπK
  | 0, 1, 1, 1, _, _ => g
  | 1, 2, 1, 1, _, _ => π'
  | 0, 2, 1, 1, _, _ => gπ'
  | 0, 0, 0, 1, _, _ => Γ0
  | 1, 1, 0, 1, _, _ => Γ1
  | 2, 2, 0, 1, _, _ => Γ2
  | 0, 1, 0, 1, _, _ => gK.comp Γ1
  | 1, 2, 0, 1, _, _ => πK.comp Γ2
  | 0, 2, 0, 1, _, _ => gπK.comp Γ2

private def poset32Diagram
    {B00 B10 B20 B01 B11 B21 : SSet.{u + 1}}
    (gK : GeometricMorphism.{u, u + 1} B00 B10)
    (πK : GeometricMorphism.{u, u + 1} B10 B20)
    (gπK : GeometricMorphism.{u, u + 1} B00 B20)
    (g : GeometricMorphism.{u, u + 1} B01 B11)
    (π' : GeometricMorphism.{u, u + 1} B11 B21)
    (gπ' : GeometricMorphism.{u, u + 1} B01 B21)
    (Γ0 : GeometricMorphism.{u, u + 1} B00 B01)
    (Γ1 : GeometricMorphism.{u, u + 1} B10 B11)
    (Γ2 : GeometricMorphism.{u, u + 1} B20 B21)
    (hTopComp : gK.pushforward ≫ πK.pushforward = gπK.pushforward)
    (hBotComp : g.pushforward ≫ π'.pushforward = gπ'.pushforward)
    (w0 : gK.pushforward ≫ Γ1.pushforward = Γ0.pushforward ≫ g.pushforward)
    (w1 : πK.pushforward ≫ Γ2.pushforward = Γ1.pushforward ≫ π'.pushforward) :
    Poset32.{u} ⥤ ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} where
  obj x := rTopSimplicialObj (poset32Topos_isInfinityTopos gK πK g π' x.a x.b)
  map {x y} f := rTopSimplicialHom
    (poset32GM gK πK gπK g π' gπ' Γ0 Γ1 Γ2 x.a y.a x.b y.b
      (leOfHom (X := Poset32.{u}) f).1 (leOfHom (X := Poset32.{u}) f).2)
  map_id := by
    rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> exact rTopSimplicialHom_id _
  map_comp := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ f₁ f₂
    have ha₁ : a₁ ≤ a₂ := (leOfHom (X := Poset32.{u}) f₁).1
    have ha₂ : a₂ ≤ a₃ := (leOfHom (X := Poset32.{u}) f₂).1
    have hb₁ : b₁ ≤ b₂ := (leOfHom (X := Poset32.{u}) f₁).2
    have hb₂ : b₂ ≤ b₃ := (leOfHom (X := Poset32.{u}) f₂).2
    have h1 : gπK.pushforward ≫ Γ2.pushforward = gK.pushforward ≫ πK.pushforward ≫ Γ2.pushforward := by
      rw [← Category.assoc, hTopComp]
    have h2 : gπK.pushforward ≫ Γ2.pushforward = gK.pushforward ≫ Γ1.pushforward ≫ π'.pushforward := by
      rw [h1, w1]
    have h3 : gπK.pushforward ≫ Γ2.pushforward = Γ0.pushforward ≫ gπ'.pushforward := by
      rw [h2, ← Category.assoc, w0, Category.assoc, hBotComp]
    refine (rTopSimplicialHom_eq_of_pushforward_eq ?_).trans (rTopSimplicialHom_comp _ _).symm
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;>
      fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;>
      (try exact absurd ha₁ (by decide)) <;>
      (try exact absurd ha₂ (by decide)) <;>
      (try exact absurd hb₁ (by decide)) <;>
      (try exact absurd hb₂ (by decide)) <;>
      dsimp only [poset32GM, identityGeometricMorphism_pushforward, GeometricMorphism.comp] <;>
      (try simp only [Category.id_comp, Category.comp_id, Category.assoc]) <;>
      (try exact hTopComp.symm) <;>
      (try exact hBotComp.symm) <;>
      (try exact w0) <;>
      (try exact w1) <;>
      (try exact h1) <;>
      (try exact h2);
      exact h3

private def shape23 : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ nerve Poset23.{u} where
  app _ := ↾fun p ↦
    { obj := fun t ↦ ⟨stdSimplex.asOrderHom p.1 t, stdSimplex.asOrderHom p.2 t⟩
      map := fun h ↦ homOfLE
        ⟨(stdSimplex.asOrderHom p.1).monotone (leOfHom h),
         (stdSimplex.asOrderHom p.2).monotone (leOfHom h)⟩
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private def shape32 : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ nerve Poset32.{u} where
  app _ := ↾fun p ↦
    { obj := fun t ↦ ⟨stdSimplex.asOrderHom p.1 t, stdSimplex.asOrderHom p.2 t⟩
      map := fun h ↦ homOfLE
        ⟨(stdSimplex.asOrderHom p.1).monotone (leOfHom h),
         (stdSimplex.asOrderHom p.2).monotone (leOfHom h)⟩
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)

private def poset22To32Left : Poset22.{u} ⥤ Poset32.{u} where
  obj x := ⟨x.a.castSucc, x.b⟩
  map f := homOfLE
    ⟨Fin.castSucc_le_castSucc_iff.2 (leOfHom (X := Poset22.{u}) f).1,
     (leOfHom (X := Poset22.{u}) f).2⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def poset22To23Bot : Poset22.{u} ⥤ Poset23.{u} where
  obj x := ⟨x.a, x.b.succ⟩
  map f := homOfLE
    ⟨(leOfHom (X := Poset22.{u}) f).1,
     Fin.succ_le_succ_iff.2 (leOfHom (X := Poset22.{u}) f).2⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def poset22To32Right : Poset22.{u} ⥤ Poset32.{u} where
  obj x := ⟨x.a.succ, x.b⟩
  map f := homOfLE
    ⟨Fin.succ_le_succ_iff.2 (leOfHom (X := Poset22.{u}) f).1,
     (leOfHom (X := Poset22.{u}) f).2⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def fin2Skip1 (i : Fin 2) : Fin 3 :=
  match i with
  | 0 => 0
  | 1 => 2

private theorem fin2Skip1_mono : Monotone fin2Skip1 := fun a₁ a₂ h ↦ by
  fin_cases a₁ <;> fin_cases a₂ <;> (try exact absurd h (by decide)) <;> decide

private def poset22To32Outer : Poset22.{u} ⥤ Poset32.{u} where
  obj x := ⟨fin2Skip1 x.a, x.b⟩
  map f := homOfLE
    ⟨fin2Skip1_mono (leOfHom (X := Poset22.{u}) f).1,
     (leOfHom (X := Poset22.{u}) f).2⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem leftSquareInclusion_shape32 :
    leftSquareInclusion ≫ shape32.{u} = squareShape22.{u} ≫ nerveMap poset22To32Left.{u} := by
  apply hom_nerve_ext_of_thin; intro ⟨a, b⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
  fin_cases i <;> fin_cases j <;>
    exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k; rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem whiskerLeft_δ0_shape23 :
    ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ shape23.{u} =
      squareShape22.{u} ≫ nerveMap poset22To23Bot.{u} := by
  apply hom_nerve_ext_of_thin; intro ⟨a, b⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
  fin_cases i <;> fin_cases j <;>
    exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k; rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem rightSquareInclusion_shape32 :
    rightSquareInclusion ≫ shape32.{u} = squareShape22.{u} ≫ nerveMap poset22To32Right.{u} := by
  apply hom_nerve_ext_of_thin; intro ⟨a, b⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
  fin_cases i <;> fin_cases j <;>
    exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k; rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem outerSquareInclusion_shape32 :
    outerSquareInclusion ≫ shape32.{u} = squareShape22.{u} ≫ nerveMap poset22To32Outer.{u} := by
  apply hom_nerve_ext_of_thin; intro ⟨a, b⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
  fin_cases i <;> fin_cases j <;>
    exact CategoryTheory.Functor.ext (fun k ↦ by fin_cases k; rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem poset22To32Left_comp_poset32Diagram
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {A00 A10 B'' B' : SSet.{u + 1}}
    (rL : GeometricMorphism.{u, u + 1} A00 A10)
    (g : GeometricMorphism.{u, u + 1} B'' B')
    (π' : GeometricMorphism.{u, u + 1} B' spaces.{u})
    (j'' : GeometricMorphism.{u, u + 1} A00 (sheavesOfSpace K B'' : SSet.{u + 1}))
    (j' : GeometricMorphism.{u, u + 1} A10 (sheavesOfSpace K B' : SSet.{u + 1}))
    (wTop : rL.pushforward ≫ j'.pushforward = j''.pushforward ≫ (sheavesPostcompGM K g).pushforward) :
    poset22To32Left.{u} ⋙
        poset32Diagram (sheavesPostcompGM K g) (sheavesPostcompGM K π')
          (sheavesPostcompGM K (g.comp π')) g π' (g.comp π')
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.sourceTopos)
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.targetTopos)
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u})
          (sheavesPostcompGM_comp_pushforward K g π') rfl
          (sheavesPostcompGM_globalSections_comm K g)
          (sheavesPostcompGM_globalSections_comm K π') =
      poset22To23Bot.{u} ⋙
        poset23Diagram rL (sheavesPostcompGM K g) g j'' j'
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.sourceTopos)
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.targetTopos)
          wTop (sheavesPostcompGM_globalSections_comm K g) := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ f
    have ha : a₁ ≤ a₂ := (leOfHom (X := Poset22.{u}) f).1
    have hb : b₁ ≤ b₂ := (leOfHom (X := Poset22.{u}) f).2
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      (try exact absurd ha (by decide)) <;>
      (try exact absurd hb (by decide)) <;>
      (simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem poset22To32Right_comp_poset32Diagram
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {B'' B' : SSet.{u + 1}}
    (g : GeometricMorphism.{u, u + 1} B'' B')
    (π' : GeometricMorphism.{u, u + 1} B' spaces.{u}) :
    poset22To32Right.{u} ⋙
        poset32Diagram (sheavesPostcompGM K g) (sheavesPostcompGM K π')
          (sheavesPostcompGM K (g.comp π')) g π' (g.comp π')
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.sourceTopos)
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.targetTopos)
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u})
          (sheavesPostcompGM_comp_pushforward K g π') rfl
          (sheavesPostcompGM_globalSections_comm K g)
          (sheavesPostcompGM_globalSections_comm K π') =
      sheafProductDiagram K π' := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ f
    have ha : a₁ ≤ a₂ := (leOfHom (X := Poset22.{u}) f).1
    have hb : b₁ ≤ b₂ := (leOfHom (X := Poset22.{u}) f).2
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      (try exact absurd ha (by decide)) <;>
      (try exact absurd hb (by decide)) <;>
      (simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem poset22To32Outer_comp_poset32Diagram
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {B'' B' : SSet.{u + 1}}
    (g : GeometricMorphism.{u, u + 1} B'' B')
    (π' : GeometricMorphism.{u, u + 1} B' spaces.{u}) :
    poset22To32Outer.{u} ⋙
        poset32Diagram (sheavesPostcompGM K g) (sheavesPostcompGM K π')
          (sheavesPostcompGM K (g.comp π')) g π' (g.comp π')
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.sourceTopos)
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.targetTopos)
          (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u})
          (sheavesPostcompGM_comp_pushforward K g π') rfl
          (sheavesPostcompGM_globalSections_comm K g)
          (sheavesPostcompGM_globalSections_comm K π') =
      sheafProductDiagram K (g.comp π') := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ f
    have ha : a₁ ≤ a₂ := (leOfHom (X := Poset22.{u}) f).1
    have hb : b₁ ≤ b₂ := (leOfHom (X := Poset22.{u}) f).2
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      (try exact absurd ha (by decide)) <;>
      (try exact absurd hb (by decide)) <;>
      (simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem isPullbackSquare_poset23_bot
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K]
    {A00 A10 B'' B' : SSet.{u + 1}}
    (rL : GeometricMorphism.{u, u + 1} A00 A10)
    (g : GeometricMorphism.{u, u + 1} B'' B')
    (j'' : GeometricMorphism.{u, u + 1} A00 (sheavesOfSpace K B'' : SSet.{u + 1}))
    (j' : GeometricMorphism.{u, u + 1} A10 (sheavesOfSpace K B' : SSet.{u + 1}))
    (wTop : rL.pushforward ≫ j'.pushforward = j''.pushforward ≫ (sheavesPostcompGM K g).pushforward) :
    let Γ'' := SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.sourceTopos
    let Γ' := SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.targetTopos
    let D := poset23Diagram rL (sheavesPostcompGM K g) g j'' j' Γ'' Γ' wTop
      (sheavesPostcompGM_globalSections_comm K g)
    IsPullbackSquare
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ shape23 ≫ nerveMap D ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
        rTopNerveIso.{u}.hom) := by
  intro Γ'' Γ' D
  obtain ⟨π'⟩ := g.targetTopos.nonempty_geometricMorphism_to_spaces
  let D32 : Poset32.{u} ⥤ ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} :=
    poset32Diagram (sheavesPostcompGM K g) (sheavesPostcompGM K π')
      (sheavesPostcompGM K (g.comp π')) g π' (g.comp π') Γ'' Γ'
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u})
      (sheavesPostcompGM_comp_pushforward K g π') rfl
      (sheavesPostcompGM_globalSections_comm K g) (sheavesPostcompGM_globalSections_comm K π')
  let nr := ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
    rTopNerveIso.{u}.hom
  let R32 := shape32 ≫ nerveMap D32 ≫ nr
  have hLeft32 : leftSquareInclusion ≫ R32 =
      ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ shape23 ≫ nerveMap D ≫ nr := by
    have hBase : (leftSquareInclusion ≫ shape32) ≫ nerveMap D32 =
        (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ shape23) ≫ nerveMap D := by
      rw [leftSquareInclusion_shape32, whiskerLeft_δ0_shape23, Category.assoc, Category.assoc,
        nerveMap_comp_eq, nerveMap_comp_eq,
        poset22To32Left_comp_poset32Diagram K rL g π' j'' j' wTop]
    simpa only [R32, Category.assoc] using congrArg (· ≫ nr) hBase
  have hRight32 : rightSquareInclusion ≫ R32 = sheafProductSquare K π' := by
    have hBase : (rightSquareInclusion ≫ shape32) ≫ nerveMap D32 =
        squareShape22.{u} ≫ nerveMap (sheafProductDiagram K π') := by
      rw [rightSquareInclusion_shape32, Category.assoc, nerveMap_comp_eq,
        poset22To32Right_comp_poset32Diagram K g π']
    simpa only [R32, sheafProductSquare, nr, Category.assoc] using congrArg (· ≫ nr) hBase
  have hOuter32 : outerSquareInclusion ≫ R32 = sheafProductSquare K (g.comp π') := by
    have hBase : (outerSquareInclusion ≫ shape32) ≫ nerveMap D32 =
        squareShape22.{u} ≫ nerveMap (sheafProductDiagram K (g.comp π')) := by
      rw [outerSquareInclusion_shape32, Category.assoc, nerveMap_comp_eq,
        poset22To32Outer_comp_poset32Diagram K g π']
    simpa only [R32, sheafProductSquare, nr, Category.assoc] using congrArg (· ≫ nr) hBase
  rw [← hLeft32]
  exact (isPullbackSquare_left_iff_outer_of_right R32
    (hRight32 ▸ (sheafProductSquare_spec K π').2.2.2.2)).2
    (hOuter32 ▸ (sheafProductSquare_spec K (g.comp π')).2.2.2.2)

/-- Construct the strict ordinary `2 × 3` vertical prism in `rTop.{u}` stacking a closed-subtopos
square above a `Shv(K; -)` global-sections square, and prove that its outer square is both a
pullback square in `rTop.{u}` and left adjointable (`IsLeftAdjointableToposSquare`). -/
private theorem exists_strict_closedSubtopos_sheaf_outerSquare
    (K : Type (u + 1)) [TopologicalSpace K] [Small.{u} K] [CompactSpace K] [T2Space K]
    {B'' B' : SSet.{u + 1}} (g : GeometricMorphism.{u, u + 1} B'' B')
    (U' : (sheavesOfSpace K B' : SSet.{u + 1}) _⦋0⦌)
    (j' : GeometricMorphism.{u, u + 1}
      (closedSubtopos (sheavesOfSpace K B' : SSet.{u + 1}) U' : SSet.{u + 1})
      (sheavesOfSpace K B' : SSet.{u + 1}))
    (hj' : j'.pushforward = (closedSubtopos (sheavesOfSpace K B' : SSet.{u + 1}) U').ι) :
    let gK := sheavesPostcompGM K g
    let U'' := gK.inverseImage.app (op ⦋0⦌) U'
    let Γ' := SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.targetTopos
    ∃ (j'' : GeometricMorphism.{u, u + 1}
        (closedSubtopos (sheavesOfSpace K B'' : SSet.{u + 1}) U'' : SSet.{u + 1})
        (sheavesOfSpace K B'' : SSet.{u + 1}))
      (rL : GeometricMorphism.{u, u + 1}
        (closedSubtopos (sheavesOfSpace K B'' : SSet.{u + 1}) U'' : SSet.{u + 1})
        (closedSubtopos (sheavesOfSpace K B' : SSet.{u + 1}) U' : SSet.{u + 1}))
      (σ_strict : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
      squareTopEdge σ_strict = geometricMorphismEdge rL ∧
      squareBottomEdge σ_strict = geometricMorphismEdge g ∧
      squareLeftEdge σ_strict =
        geometricMorphismEdge
          (j''.comp (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.sourceTopos)) ∧
      squareRightEdge σ_strict = geometricMorphismEdge (j'.comp Γ') ∧
      IsPullbackSquare σ_strict ∧
      IsLeftAdjointableToposSquare σ_strict := by
  intro gK U'' Γ'
  let Γ'' := SheafToposProducts.sheafGlobalSectionsGeometricMorphism K g.sourceTopos
  let : B'.Quasicategory := g.targetTopos.quasicategory
  let : B''.Quasicategory := g.sourceTopos.quasicategory
  let : (sheavesOfSpace K B' : SSet.{u + 1}).Quasicategory := gK.targetTopos.quasicategory
  let : (sheavesOfSpace K B'' : SSet.{u + 1}).Quasicategory := gK.sourceTopos.quasicategory
  obtain ⟨j''L, hj''L, hj''L'⟩ := isGeometricMorphism_closedSubtopos_ι gK.sourceTopos U''
  obtain ⟨rLL, hrLL, hrLL'⟩ := isGeometricMorphism_closedSubtoposDirectImage
    (exists_isInfinityLimit_of_isInfinityTopos gK.targetTopos) gK.adjunction gK.leftExact U'
  let j'' : GeometricMorphism.{u, u + 1}
      (closedSubtopos (sheavesOfSpace K B'' : SSet.{u + 1}) U'' : SSet.{u + 1})
      (sheavesOfSpace K B'' : SSet.{u + 1}) :=
    ⟨isInfinityTopos_closedSubtopos gK.sourceTopos U'', gK.sourceTopos, _, j''L, hj''L, hj''L'⟩
  let rL : GeometricMorphism.{u, u + 1}
      (closedSubtopos (sheavesOfSpace K B'' : SSet.{u + 1}) U'' : SSet.{u + 1})
      (closedSubtopos (sheavesOfSpace K B' : SSet.{u + 1}) U' : SSet.{u + 1}) :=
    ⟨j''.sourceTopos, j'.sourceTopos, _, rLL, hrLL, hrLL'⟩
  let : (closedSubtopos (sheavesOfSpace K B' : SSet.{u + 1}) U' : SSet.{u + 1}).Quasicategory :=
    j'.sourceTopos.quasicategory
  let : (closedSubtopos (sheavesOfSpace K B'' : SSet.{u + 1}) U'' : SSet.{u + 1}).Quasicategory :=
    j''.sourceTopos.quasicategory
  have wTop : rL.pushforward ≫ j'.pushforward = j''.pushforward ≫ gK.pushforward := by
    rw [hj']; exact closedSubtoposDirectImage_ι gK.adjunction U'
  have wBot : gK.pushforward ≫ Γ'.pushforward = Γ''.pushforward ≫ g.pushforward :=
    sheavesPostcompGM_globalSections_comm K g
  have wOut : rL.pushforward ≫ (j'.comp Γ').pushforward =
      (j''.comp Γ'').pushforward ≫ g.pushforward := by
    dsimp only [GeometricMorphism.comp]
    rw [← Category.assoc, wTop, Category.assoc, wBot, ← Category.assoc]
  let pt (a : Fin 2) (b : Fin 3) : Poset23.{u} := ⟨a, b⟩
  let hom {a₁ a₂ : Fin 2} {b₁ b₂ : Fin 3} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
      pt a₁ b₁ ⟶ pt a₂ b₂ :=
    homOfLE (show pt a₁ b₁ ≤ pt a₂ b₂ from ⟨ha, hb⟩)
  let shape := shape23.{u}
  let D : Poset23.{u} ⥤ ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u} :=
    poset23Diagram rL gK g j'' j' Γ'' Γ' wTop wBot
  let V_strict := shape ≫ nerveMap D ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
    rTopNerveIso.{u}.hom
  let σ_top := ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) ≫ V_strict
  let σ_bot := ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ V_strict
  let σ_strict := ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ V_strict
  have hEdge (s : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[2])
      {a₁ a₂ : Fin 2} {b₁ b₂ : Fin 3} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
      {X₁ X₂ : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} X₁ X₂)
      (hs : SSet.yonedaEquiv (s ≫ shape) = ComposableArrows.mk₁ (hom ha hb))
      (hsrc : D.obj (pt a₁ b₁) = rTopSimplicialObj φ.sourceTopos)
      (htgt : D.obj (pt a₂ b₂) = rTopSimplicialObj φ.targetTopos)
      (hmap : D.map (hom ha hb) = eqToHom hsrc ≫ rTopSimplicialHom φ ≫ eqToHom htgt.symm) :
      s ≫ V_strict = geometricMorphismEdge φ :=
    ordinaryRTopDiagram_edge_eq shape D s (hom ha hb) φ hs hsrc htgt hmap
  have hTop_top : squareTopEdge σ_top = geometricMorphismEdge rL := by
    change (SSet.ι₀ ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3))) ≫ V_strict = _
    exact hEdge _ (a₁ := 0) (a₂ := 1) (b₁ := 0) (b₂ := 0) (by decide) (by decide) rL
      (CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)) rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  have hTop_bot : squareBottomEdge σ_top = geometricMorphismEdge gK := by
    change (SSet.ι₁ ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3))) ≫ V_strict = _
    exact hEdge _ (a₁ := 0) (a₂ := 1) (b₁ := 1) (b₂ := 1) (by decide) (by decide) gK
      (CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)) rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  have hTop_left : squareLeftEdge σ_top = geometricMorphismEdge j'' := by
    change (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫
      ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3))) ≫ V_strict = _
    exact hEdge _ (a₁ := 0) (a₂ := 0) (b₁ := 0) (b₂ := 1) (by decide) (by decide) j''
      (CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)) rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  have hTop_right : squareRightEdge σ_top = geometricMorphismEdge j' := by
    change (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫
      ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3))) ≫ V_strict = _
    exact hEdge _ (a₁ := 1) (a₂ := 1) (b₁ := 0) (b₂ := 1) (by decide) (by decide) j'
      (CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)) rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  have hPB_top : IsPullbackSquare σ_top :=
    isPullbackSquare_of_closedSubtopos_sides gK U' rfl hj'
      hTop_top hTop_bot hTop_left hTop_right
  have hPB_bot : IsPullbackSquare σ_bot :=
    isPullbackSquare_poset23_bot K rL g j'' j' wTop
  -- Vertical pullback pasting on `V_strict` yields `IsPullbackSquare σ_strict`!
  have hPB_strict : IsPullbackSquare σ_strict := by
    let R_sw : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
      (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ V_strict
    have hFace (k : Fin 3) :
        (stdSimplex.δ k ▷ (Δ[1] : SSet.{u + 2})) ≫ R_sw =
          (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ V_strict) := by
      dsimp only [R_sw]
      rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc]
    have hL_sw : IsPullbackSquare (leftSquareInclusion ≫ R_sw) := by
      change IsPullbackSquare ((stdSimplex.δ (2 : Fin 3) ▷ Δ[1]) ≫ R_sw)
      rw [hFace 2]
      exact (isPullbackSquare_swap σ_top).2 hPB_top
    have hR_sw : IsPullbackSquare (rightSquareInclusion ≫ R_sw) := by
      change IsPullbackSquare ((stdSimplex.δ (0 : Fin 3) ▷ Δ[1]) ≫ R_sw)
      rw [hFace 0]
      exact (isPullbackSquare_swap σ_bot).2 hPB_bot
    have hO_sw : IsPullbackSquare (outerSquareInclusion ≫ R_sw) :=
      (isPullbackSquare_left_iff_outer_of_right R_sw hR_sw).1 hL_sw
    change IsPullbackSquare _
    rw [← isPullbackSquare_swap]
    have hO_eq : outerSquareInclusion ≫ R_sw = (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ_strict :=
      hFace 1
    rwa [← hO_eq]
  -- Edges of `σ_strict`
  have hStr_top : squareTopEdge σ_strict = geometricMorphismEdge rL := by
    change (SSet.ι₀ ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3))) ≫ V_strict = _
    exact hEdge _ (a₁ := 0) (a₂ := 1) (b₁ := 0) (b₂ := 0) (by decide) (by decide) rL
      (CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)) rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  have hStr_bot : squareBottomEdge σ_strict = geometricMorphismEdge g := by
    change (SSet.ι₁ ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3))) ≫ V_strict = _
    exact hEdge _ (a₁ := 0) (a₂ := 1) (b₁ := 2) (b₂ := 2) (by decide) (by decide) g
      (CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)) rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  have hStr_left : squareLeftEdge σ_strict = geometricMorphismEdge (j''.comp Γ'') := by
    change (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫
      ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3))) ≫ V_strict = _
    exact hEdge _ (a₁ := 0) (a₂ := 0) (b₁ := 0) (b₂ := 2) (by decide) (by decide) (j''.comp Γ'')
      (CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)) rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  have hStr_right : squareRightEdge σ_strict = geometricMorphismEdge (j'.comp Γ') := by
    change (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫
      ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3))) ≫ V_strict = _
    exact hEdge _ (a₁ := 1) (a₂ := 1) (b₁ := 0) (b₂ := 2) (by decide) (by decide) (j'.comp Γ')
      (CategoryTheory.Functor.ext (fun k ↦ by fin_cases k <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)) rfl rfl
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  -- Left adjointability of `σ_strict` via `toposSquareIso_of_ordinary`!
  have hAdj_strict : IsLeftAdjointableToposSquare σ_strict := by
    have hOrd : ∃ gOrd : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶
        nerve (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}),
        gOrd ≫ ordinaryToSimplicialNerve
          (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) =
        σ_strict ≫ rTop.{u}.ι := by
      refine ⟨((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ shape ≫
        nerveMap (D ⋙ underlyingFunctor rTopInclusionEnriched.{u}), ?_⟩
      have hNat :
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
              simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion =
            nerveMap (underlyingFunctor rTopInclusionEnriched.{u}) ≫
              ordinaryToSimplicialNerve
                (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) :=
        ordinaryToSimplicialNerve_comp_map rTopInclusionEnriched.{u}
      dsimp only [σ_strict, V_strict]
      calc _ = ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ shape ≫
              (nerveMap D ≫ nerveMap (underlyingFunctor rTopInclusionEnriched.{u})) ≫
              ordinaryToSimplicialNerve
                (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}) := by
            rw [← nerveMap_comp_eq]; simp only [Category.assoc]
        _ = ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ shape ≫ nerveMap D ≫
              (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} rTopSimplicial.{u}) ≫
                simplicialNerveFunctor.map rTopSubcategory.{u}.inclusion) := by
            rw [Category.assoc (nerveMap D), ← hNat]
        _ = _ := by simp only [Category.assoc, rTopNerveIso_hom_ι]
    obtain ⟨w, hw⟩ := toposSquareIso_of_ordinary σ_strict hOrd
    unfold IsLeftAdjointableToposSquare
    rw [hw]
    have hAdjTop0 : IsLeftAdjointableSquare
        (strictSquareIso (closedSubtoposDirectImage_ι gK.adjunction U')) :=
      isLeftAdjointableSquare_closedSubtopos gK.adjunction gK.leftExact U'
    have hAdjTop : IsLeftAdjointableSquare (strictSquareIso wTop) := by
      have hGen : ∀ {p : (closedSubtopos (sheavesOfSpace K B' : SSet.{u + 1}) U' : SSet.{u + 1}) ⟶
          (sheavesOfSpace K B' : SSet.{u + 1})}
          (hp : p = (closedSubtopos (sheavesOfSpace K B' : SSet.{u + 1}) U').ι)
          (w' : rL.pushforward ≫ p = j''.pushforward ≫ gK.pushforward),
          IsLeftAdjointableSquare (strictSquareIso w') := by
        rintro p rfl w'; exact hAdjTop0
      exact hGen hj' wTop
    have hAdjBot0 : IsLeftAdjointableSquare
        (strictSquareIso (sheavesPostcompose_globalSections g.adjunction)) :=
      isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_geometricMorphism (X := K) g
    have hAdjBot : IsLeftAdjointableSquare (strictSquareIso wBot) := by
      have hGen : ∀ {q' : (sheavesOfSpace K B'' : SSet.{u + 1}) ⟶
          (sheavesOfSpace K B' : SSet.{u + 1})}
          (hq' : q' = sheavesPostcompose K g.adjunction)
          (w' : q' ≫ Γ'.pushforward = Γ''.pushforward ≫ g.pushforward),
          IsLeftAdjointableSquare (strictSquareIso w') := by
        rintro q' rfl w'; exact hAdjBot0
      exact hGen (sheavesPostcompGM_pushforward_eq_sheavesPostcompose K g) wBot
    have hAdjOut : IsLeftAdjointableSquare (strictSquareIso wOut) :=
      isLeftAdjointableSquare_paste_strict wTop wBot hAdjTop hAdjBot
    have hEqChain : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : SSet.{u + 1}}
        (e₁ : A₁ = A₂) (e₂ : A₂ = A₃) (f₁ : B₃ = B₂) (f₂ : B₂ = B₁) (m : A₃ ⟶ B₃),
        eqToHom e₁ ≫ (eqToHom e₂ ≫ m ≫ eqToHom f₁) ≫ eqToHom f₂ =
          eqToHom (e₁.trans e₂) ≫ m ≫ eqToHom (f₁.trans f₂) := by
      rintro _ _ _ _ _ _ rfl rfl rfl rfl _; simp
    have hSide : ∀ {A B : SSet.{u + 1}} (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u})
        (φ : GeometricMorphism.{u, u + 1} A B) (he : e = geometricMorphismEdge φ)
        {v₀ v₁ : (largeCatInfinity.{u}) _⦋0⦌}
        (h₀ : catInfinity.vertexEquiv.{u + 1}
          ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) =
          catInfinity.vertexEquiv.{u + 1} v₀)
        (h₁ : catInfinity.vertexEquiv.{u + 1}
          ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) =
          catInfinity.vertexEquiv.{u + 1} v₁),
        ∃ (e₀ : vertexCarrier v₀ = A) (e₁ : vertexCarrier v₁ = B),
          eqToHom (congrArg Subtype.val h₀).symm ≫
            edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.{u}.ι)) ≫
            eqToHom (congrArg Subtype.val h₁) =
          eqToHom e₀ ≫ φ.pushforward ≫ eqToHom e₁.symm := by
      rintro A B e φ rfl v₀ v₁ h₀ h₁
      obtain ⟨hs, ht, hfun⟩ := edgeFunctor_geometricMorphismEdge φ
      refine ⟨congrArg Subtype.val (h₀.symm.trans hs),
        congrArg Subtype.val (h₁.symm.trans ht), ?_⟩
      rw [hfun]
      exact hEqChain (congrArg Subtype.val h₀).symm (congrArg Subtype.val hs)
        (congrArg Subtype.val ht).symm (congrArg Subtype.val h₁) φ.pushforward
    obtain ⟨h00, h10, hTopEq⟩ := hSide (squareTopEdge σ_strict) rL hStr_top
      (squareTopEdge_src σ_strict) (squareTopEdge_tgt σ_strict)
    obtain ⟨h01, h11, hBotEq⟩ := hSide (squareBottomEdge σ_strict) g hStr_bot
      (squareBottomEdge_src σ_strict) (squareBottomEdge_tgt σ_strict)
    obtain ⟨_, _, hLeftEq⟩ := hSide (squareLeftEdge σ_strict) (j''.comp Γ'') hStr_left
      (squareLeftEdge_src σ_strict) (squareLeftEdge_tgt σ_strict)
    obtain ⟨_, _, hRightEq⟩ := hSide (squareRightEdge σ_strict) (j'.comp Γ') hStr_right
      (squareRightEdge_src σ_strict) (squareRightEdge_tgt σ_strict)
    have hTransport : ∀ {A' B' A B A₀' B₀' A₀ B₀ : SSet.{u + 1}}
        [A'.Quasicategory] [B'.Quasicategory] [A.Quasicategory] [B.Quasicategory]
        [A₀'.Quasicategory] [B₀'.Quasicategory] [A₀.Quasicategory] [B₀.Quasicategory]
        (eA' : A' = A₀') (eB' : B' = B₀') (eA : A = A₀) (eB : B = B₀)
        {q' : A' ⟶ B'} {p' : A' ⟶ A} {p : B' ⟶ B} {q : A ⟶ B}
        {q'₀ : A₀' ⟶ B₀'} {p'₀ : A₀' ⟶ A₀} {p₀ : B₀' ⟶ B₀} {q₀ : A₀ ⟶ B₀}
        (hq' : q' = eqToHom eA' ≫ q'₀ ≫ eqToHom eB'.symm)
        (hp' : p' = eqToHom eA' ≫ p'₀ ≫ eqToHom eA.symm)
        (hp : p = eqToHom eB' ≫ p₀ ≫ eqToHom eB.symm)
        (hq : q = eqToHom eA ≫ q₀ ≫ eqToHom eB.symm)
        (w₁ : q' ≫ p = p' ≫ q) (w₀ : q'₀ ≫ p₀ = p'₀ ≫ q₀),
        IsLeftAdjointableSquare (strictSquareIso w₀) →
        IsLeftAdjointableSquare (strictSquareIso w₁) := by
      rintro A' B' A B _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
        q' p' p q q'₀ p'₀ p₀ q₀ hq' hp' hp hq w₁ w₀ h
      have : ‹A'.Quasicategory› = ‹_› := Subsingleton.elim _ _
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hq' hp' hp hq
      subst hq' hp' hp hq
      convert h
    exact hTransport h00 h10 h01 h11 hTopEq hLeftEq hRightEq hBotEq w wOut hAdjOut
  exact ⟨j'', rL, σ_strict, hStr_top, hStr_bot, hStr_left, hStr_right, hPB_strict, hAdj_strict⟩

/-- **Composite properness for `Shv(K × Y)/U ⟶ Shv(K × Y) ⟶ Shv(Y)`** (with `K` `u`-small compact
Hausdorff and `Y` arbitrary `u`-small). -/
private theorem isProperGeometricMorphism_closedSubtopos_comp_snd
    (K Y : Type (u + 1)) [TopologicalSpace K] [TopologicalSpace Y]
    [Small.{u} K] [Small.{u} Y] [CompactSpace K] [T2Space K]
    (U : (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (j : GeometricMorphism.{u, u + 1}
      (closedSubtopos (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}) U : SSet.{u + 1})
      (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}))
    (hj : j.pushforward =
      (closedSubtopos (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}) U).ι) :
    IsProperGeometricMorphism
      (j.comp (sheafGeometricMorphism (ContinuousMap.snd : C(K × Y, Y)))) := by
  let πY := sheafGeometricMorphism (ContinuousMap.snd : C(K × Y, Y))
  intro R hR hRight
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let E := (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})
  let t : E ⟶ rTop.{u} := arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1
  have : InnerFibration t := arrowTarget_innerFibration
  obtain ⟨B'', B', g, h, hg_bot, hh_bot⟩ :=
    extract_rectangle_bottom_geometricMorphisms R (j.comp πY) hRight
  let ΓY := CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism Y
  let π' := h.comp ΓY
  have hLC : IsLocallyCompactHTT K := (isLocallyCompactHTT_iff_locallyCompactSpace K).2 inferInstance
  obtain ⟨σ_KY, _, hKY_left, hKY_right, hKY_bot, hKY_pb⟩ :=
    exists_isPullbackSquare_locallyCompactProduct_spaces (X := K) (Y := Y) hLC
  let σ_B' := sheafProductSquare K π'
  obtain ⟨_, hB'_left, hB'_right, hB'_bot, hB'_pb⟩ := sheafProductSquare_spec K π'
  have hΓK_eq : geometricMorphismEdge
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K isInfinityTopos_spaces.{u}) =
      geometricMorphismEdge (CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism K) :=
    geometricMorphismEdge_eq_of_pushforward_eq rfl
  obtain ⟨b_bot, hbbot2, hbbot0, hbbot1⟩ := exists_strict_comp_twoSimplex h ΓY
  have h01_mid : stdSimplex.δ (0 : Fin 2) ≫ horizontalArrowDiagram σ_KY =
      stdSimplex.δ (0 : Fin 2) ≫ horizontalArrowDiagram σ_B' := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom).1
    rw [← horizontalArrowDiagram_comp, ← horizontalArrowDiagram_comp,
      uncurry_horizontalArrowDiagram, uncurry_horizontalArrowDiagram]
    have hShape : (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) =
        snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ leftCylinderEndpoint 1 Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
        apply stdSimplex.ext; intro k
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (x.down.toOrderHom k) = 1
        rw [Fin.eq_zero (x.down.toOrderHom k)]; rfl
      · rfl
    rw [hShape, Category.assoc, Category.assoc]
    exact congrArg (snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ ·)
      (hKY_right.trans (hΓK_eq.symm.trans hB'_right.symm))
  obtain ⟨T_mid, hTm0, hTm1, hTmp⟩ := exists_lift_horn22_of_isCartesian t
    (horizontalArrowDiagram σ_KY) (horizontalArrowDiagram σ_B') b_bot
    ((isCartesianEdge_horizontalArrowDiagram_iff _).2 hKY_pb) h01_mid
    (by rw [horizontalArrowDiagram_target_eq_squareBottomEdge, hKY_bot, hbbot0])
    (by rw [horizontalArrowDiagram_target_eq_squareBottomEdge, hB'_bot, hbbot1])
  let R_mid := (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry T_mid
  obtain ⟨hRm_L, hRm_R, hRm_O⟩ := uncurry_prism_faces T_mid
  have hRm_R' : rightSquareInclusion ≫ R_mid = σ_KY := by
    rw [hRm_R, hTm0, uncurry_horizontalArrowDiagram]
  have hRm_O' : outerSquareInclusion ≫ R_mid = σ_B' := by
    rw [hRm_O, hTm1, uncurry_horizontalArrowDiagram]
  let σ_mid0 := leftSquareInclusion ≫ R_mid
  have hPB_mid0 : IsPullbackSquare σ_mid0 :=
    (isPullbackSquare_left_iff_outer_of_right R_mid (hRm_R'.symm ▸ hKY_pb)).2
      (hRm_O'.symm ▸ hB'_pb)
  have hMid0_left : squareLeftEdge σ_mid0 =
      geometricMorphismEdge
        (SheafToposProducts.sheafGlobalSectionsGeometricMorphism K h.sourceTopos) := by
    have hEq : squareLeftEdge σ_mid0 = squareLeftEdge (outerSquareInclusion ≫ R_mid) := by
      change (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ leftSquareInclusion) ≫ R_mid =
        (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ outerSquareInclusion) ≫ R_mid
      refine congrArg (· ≫ R_mid) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [hEq, hRm_O', hB'_left]
  have hMid0_right : squareRightEdge σ_mid0 = geometricMorphismEdge πY := by
    have hEq : squareRightEdge σ_mid0 = squareLeftEdge (rightSquareInclusion ≫ R_mid) := by
      change (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ leftSquareInclusion) ≫ R_mid =
        (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ rightSquareInclusion) ≫ R_mid
      refine congrArg (· ≫ R_mid) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [hEq, hRm_R', hKY_left]
  have hMid0_bot : squareBottomEdge σ_mid0 = geometricMorphismEdge h := by
    have hHoriz : horizontalArrowDiagram σ_mid0 = stdSimplex.δ (2 : Fin 3) ≫ T_mid := by
      change horizontalArrowDiagram (leftSquareInclusion ≫ R_mid) = _
      rw [← (horizontalArrowDiagram_squareFace R_mid).2.2,
        horizontalArrowDiagram_braiding_uncurry]
    rw [← horizontalArrowDiagram_target_eq_squareBottomEdge σ_mid0, hHoriz,
      Category.assoc, hTmp, hbbot2]
  let Γ' := SheafToposProducts.sheafGlobalSectionsGeometricMorphism K h.sourceTopos
  have hMid0_top_src : catInfinity.vertexEquiv.{u + 1}
      ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (squareTopEdge σ_mid0 ≫ rTop.{u}.ι))) =
      toSmallQuasicategory Γ'.sourceTopos := by
    have hSame : stdSimplex.δ (1 : Fin 2) ≫ squareTopEdge σ_mid0 =
        stdSimplex.δ (1 : Fin 2) ≫ squareLeftEdge σ_mid0 := by
      change (stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₀) ≫ σ_mid0 =
        (stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2})) ≫ σ_mid0
      refine congrArg (· ≫ σ_mid0) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hSame, hMid0_left, Category.assoc,
      stdSimplex.yonedaEquiv_δ_comp]
    exact (edgeFunctor_geometricMorphismEdge Γ').1
  have hMid0_top_tgt : catInfinity.vertexEquiv.{u + 1}
      ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (squareTopEdge σ_mid0 ≫ rTop.{u}.ι))) =
      toSmallQuasicategory πY.sourceTopos := by
    have hSame : stdSimplex.δ (0 : Fin 2) ≫ squareTopEdge σ_mid0 =
        stdSimplex.δ (1 : Fin 2) ≫ squareRightEdge σ_mid0 := by
      change (stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₀) ≫ σ_mid0 =
        (stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2})) ≫ σ_mid0
      refine congrArg (· ≫ σ_mid0) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hSame, hMid0_right, Category.assoc,
      stdSimplex.yonedaEquiv_δ_comp]
    exact (edgeFunctor_geometricMorphismEdge πY).1
  obtain ⟨k', hk'_top⟩ := exists_geometricMorphismEdge_with_endpoints
    (squareTopEdge σ_mid0) Γ'.sourceTopos πY.sourceTopos hMid0_top_src hMid0_top_tgt
  -- Closed-subtopos pullback square `σ_jR` over `k'`
  let : (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}).Quasicategory :=
    πY.sourceTopos.quasicategory
  let : (sheavesOfSpace K B' : SSet.{u + 1}).Quasicategory := k'.sourceTopos.quasicategory
  let U' : (sheavesOfSpace K B' : SSet.{u + 1}) _⦋0⦌ := k'.inverseImage.app (op ⦋0⦌) U
  obtain ⟨j'L, hj'L, hj'L'⟩ := isGeometricMorphism_closedSubtopos_ι k'.sourceTopos U'
  obtain ⟨rRL, hrRL, hrRL'⟩ := isGeometricMorphism_closedSubtoposDirectImage
    (exists_isInfinityLimit_of_isInfinityTopos k'.targetTopos) k'.adjunction k'.leftExact U
  let j' : GeometricMorphism.{u, u + 1}
      (closedSubtopos (sheavesOfSpace K B' : SSet.{u + 1}) U' : SSet.{u + 1})
      (sheavesOfSpace K B' : SSet.{u + 1}) :=
    ⟨isInfinityTopos_closedSubtopos k'.sourceTopos U', k'.sourceTopos, _, j'L, hj'L, hj'L'⟩
  let rR : GeometricMorphism.{u, u + 1}
      (closedSubtopos (sheavesOfSpace K B' : SSet.{u + 1}) U' : SSet.{u + 1})
      (closedSubtopos (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}) U : SSet.{u + 1}) :=
    ⟨j'.sourceTopos, j.sourceTopos, _, rRL, hrRL, hrRL'⟩
  have wjR : rR.pushforward ≫ j.pushforward = j'.pushforward ≫ k'.pushforward := by
    rw [hj]; exact closedSubtoposDirectImage_ι k'.adjunction U
  obtain ⟨σ_jR, hjR_top, hjR_bot, hjR_left, hjR_right⟩ :=
    exists_toposSquare_of_areHomotopic rR j' j k' (wjR ▸ AreHomotopic.refl _)
  have hPB_jR : IsPullbackSquare σ_jR :=
    isPullbackSquare_of_closedSubtopos_sides k' U rfl hj hjR_top hjR_bot hjR_left hjR_right
  -- Vertically paste `σ_jR` and `σ_mid0` over `b_jπ` (`j.comp πY`)!
  let σ_jR_sw := (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ_jR
  let σ_mid_sw := (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ_mid0
  have hSwapTop (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
      squareTopEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ s) = squareLeftEdge s := by
    dsimp only [squareTopEdge, squareLeftEdge]
    rw [← Category.assoc]
    refine congrArg (· ≫ s) ?_
    apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
      apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
  have hSwapBot (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
      squareBottomEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ s) = squareRightEdge s := by
    dsimp only [squareBottomEdge, squareRightEdge]
    rw [← Category.assoc]
    refine congrArg (· ≫ s) ?_
    apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
      apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
  have hSwapLeft (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
      squareLeftEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ s) = squareTopEdge s := by
    dsimp only [squareLeftEdge, squareTopEdge]
    rw [← Category.assoc]
    refine congrArg (· ≫ s) ?_
    apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
      apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
  have hSwapRight (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
      squareRightEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ s) = squareBottomEdge s := by
    dsimp only [squareRightEdge, squareBottomEdge]
    rw [← Category.assoc]
    refine congrArg (· ≫ s) ?_
    apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
      apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
  have hSwMid : squareRightEdge σ_jR_sw = squareLeftEdge σ_mid_sw := by
    rw [hSwapRight, hSwapLeft, hjR_bot, hk'_top]
  obtain ⟨R_sw_tmp, hSwL_tmp, hSwR_tmp⟩ := exists_rectangle_of_squares σ_jR_sw σ_mid_sw hSwMid
  have hMatchSw : stdSimplex.δ (1 : Fin 2) ≫ horizontalArrowDiagram σ_mid_sw =
      stdSimplex.δ (0 : Fin 2) ≫ horizontalArrowDiagram σ_jR_sw := by
    rw [← hSwL_tmp, ← hSwR_tmp, ← (horizontalArrowDiagram_squareFace R_sw_tmp).2.2,
      ← (horizontalArrowDiagram_squareFace R_sw_tmp).1, ← Category.assoc, ← Category.assoc,
      δ_comp_δ_eq (n := 0) 1 0 0 2 (by decide)]
  obtain ⟨b_jπ, hbjπ2, hbjπ0, hbjπ1⟩ := exists_strict_comp_twoSimplex j πY
  obtain ⟨T_vert, hTv0, hTv2, hTvp⟩ := exists_lift_horn21 t
    (horizontalArrowDiagram σ_mid_sw) (horizontalArrowDiagram σ_jR_sw) b_jπ hMatchSw
    (by rw [horizontalArrowDiagram_target_eq_squareBottomEdge, hSwapBot, hMid0_right, hbjπ0])
    (by rw [horizontalArrowDiagram_target_eq_squareBottomEdge, hSwapBot, hjR_right, hbjπ2])
  let R_vert_sw := (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry T_vert
  obtain ⟨hRv_L, hRv_R, _⟩ := uncurry_prism_faces T_vert
  have hRv_L' : leftSquareInclusion ≫ R_vert_sw = σ_jR_sw := by
    rw [hRv_L, hTv2, uncurry_horizontalArrowDiagram]
  have hRv_R' : rightSquareInclusion ≫ R_vert_sw = σ_mid_sw := by
    rw [hRv_R, hTv0, uncurry_horizontalArrowDiagram]
  let σ_out_sw := outerSquareInclusion ≫ R_vert_sw
  have hPB_out_sw : IsPullbackSquare σ_out_sw :=
    (isPullbackSquare_left_iff_outer_of_right R_vert_sw
      (hRv_R'.symm ▸ (isPullbackSquare_swap σ_mid0).2 hPB_mid0)).1
      (hRv_L'.symm ▸ (isPullbackSquare_swap σ_jR).2 hPB_jR)
  let σ_right0 := (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ_out_sw
  have hPB_right0 : IsPullbackSquare σ_right0 := (isPullbackSquare_swap σ_out_sw).2 hPB_out_sw
  have hRight0_right : squareRightEdge σ_right0 = geometricMorphismEdge (j.comp πY) := by
    rw [hSwapRight]
    have hHoriz : horizontalArrowDiagram σ_out_sw = stdSimplex.δ (1 : Fin 3) ≫ T_vert := by
      change horizontalArrowDiagram (outerSquareInclusion ≫ R_vert_sw) = _
      rw [← (horizontalArrowDiagram_squareFace R_vert_sw).2.1,
        horizontalArrowDiagram_braiding_uncurry]
    rw [← horizontalArrowDiagram_target_eq_squareBottomEdge σ_out_sw, hHoriz,
      Category.assoc, hTvp, hbjπ1]
  have hRight0_bot : squareBottomEdge σ_right0 = geometricMorphismEdge h := by
    rw [hSwapBot]
    have hEq : squareRightEdge σ_out_sw = squareRightEdge (rightSquareInclusion ≫ R_vert_sw) := by
      change (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ outerSquareInclusion) ≫ R_vert_sw =
        (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ rightSquareInclusion) ≫ R_vert_sw
      refine congrArg (· ≫ R_vert_sw) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [hEq, hRv_R', hSwapRight, hMid0_bot]
  -- Adjust `squareLeftEdge σ_right0` to `geometricMorphismEdge (j'.comp Γ')`!
  let b_old : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u} :=
    T_vert ≫ arrowEndpoint (rTop.{u} : SSet.{u + 2}) 0
  have hold2 : stdSimplex.δ (2 : Fin 3) ≫ b_old = geometricMorphismEdge j' := by
    dsimp only [b_old]
    rw [← Category.assoc, hTv2, horizontalArrowDiagram_source_eq_squareTopEdge, hSwapTop, hjR_left]
  have hold0 : stdSimplex.δ (0 : Fin 3) ≫ b_old = geometricMorphismEdge Γ' := by
    dsimp only [b_old]
    rw [← Category.assoc, hTv0, horizontalArrowDiagram_source_eq_squareTopEdge, hSwapTop,
      hMid0_left]
  have hold1 : stdSimplex.δ (1 : Fin 3) ≫ b_old = squareLeftEdge σ_right0 := by
    rw [hSwapLeft]
    have hHoriz : horizontalArrowDiagram σ_out_sw = stdSimplex.δ (1 : Fin 3) ≫ T_vert := by
      change horizontalArrowDiagram (outerSquareInclusion ≫ R_vert_sw) = _
      rw [← (horizontalArrowDiagram_squareFace R_vert_sw).2.1,
        horizontalArrowDiagram_braiding_uncurry]
    rw [← horizontalArrowDiagram_source_eq_squareTopEdge σ_out_sw, hHoriz, Category.assoc]
  obtain ⟨b_new, hnew2, hnew0, hnew1⟩ := exists_strict_comp_twoSimplex j' Γ'
  obtain ⟨σ_right, hPB_right, hRight_left, hRight_right, hRight_bot⟩ :=
    adjust_pullbackSquare_leftEdge σ_right0 hPB_right0
      (geometricMorphismEdge j') (geometricMorphismEdge Γ')
      (geometricMorphismEdge (j'.comp Γ')) b_old b_new
      hold2 hold0 hold1 hnew2 hnew0 hnew1
  -- Build the left square `σ_strict` and transfer left adjointability to `leftSquareInclusion ≫ R`!
  obtain ⟨j'', rL, σ_strict, _, hStr_bot, _, hStr_right, hPB_strict, hAdj_strict⟩ :=
    exists_strict_closedSubtopos_sheaf_outerSquare K g U' j' rfl
  obtain ⟨R_can, hCan_L, hCan_R⟩ :=
    exists_rectangle_of_squares σ_strict σ_right (hStr_right.trans hRight_left.symm)
  exact transfer_leftAdjointable_of_shared_bottom_and_right R_can R
    ⟨hCan_L.symm ▸ hPB_strict, hCan_R.symm ▸ hPB_right⟩ hR
    (by rw [rectangleRightEdge, hCan_R, hRight_right, hRight0_right, hRight])
    (by rw [hCan_L, hStr_bot, hg_bot])
    (by rw [hCan_R, hRight_bot, hRight0_bot, hh_bot])
    (hCan_L.symm ▸ hAdj_strict)

end ClosedSubtoposProjectionComposite

/-! ### Section 6: Main Theorem — HTT Theorem 7.3.1.16 -/

section MainTheorem

universe u

/-- **HTT Theorem 7.3.1.16 (`u`-small `T35Space` / `IsProperMap` form).** For any `u`-small
topological spaces `X, Y : Type (u + 1)` with `X` Tychonoff (`T35Space X`) and any proper continuous
map `p : C(X, Y)` (`IsProperMap p`), the induced direct-image geometric morphism
`sheafGeometricMorphism p : Shv(X) ⟶ Shv(Y)` is proper. -/
theorem isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space_small
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]
    [Small.{u} X] [Small.{u} Y] [T35Space X]
    {p : C(X, Y)} (hp : IsProperMap p) :
    IsProperGeometricMorphism (sheafGeometricMorphism p) := by
  -- Transfer `X` to a `Type u` space `X₀ := Shrink.{u} X` to form its `u`-small Stone–Čech
  -- compactification `K := ULift.{u + 1} (StoneCech X₀)`.
  let eqv : X ≃ Shrink.{u} X := equivShrink.{u} X
  let _ : TopologicalSpace (Shrink.{u} X) :=
    TopologicalSpace.induced eqv.symm ‹TopologicalSpace X›
  let e₀ : X ≃ₜ Shrink.{u} X :=
    { toEquiv := eqv
      continuous_toFun := by
        rw [continuous_induced_rng]
        convert continuous_id
        ext x; exact eqv.symm_apply_apply x
      continuous_invFun := continuous_induced_dom }
  have _ : T35Space (Shrink.{u} X) := e₀.symm.isEmbedding.t35Space
  let K₀ : Type u := StoneCech (Shrink.{u} X)
  let K : Type (u + 1) := ULift.{u + 1} K₀
  have _ : CompactSpace K := Homeomorph.ulift.symm.compactSpace
  have _ : T2Space K := Homeomorph.ulift.symm.t2Space
  let qFun : X → K := fun x ↦ ULift.up (stoneCechUnit (e₀ x))
  have hEmbUnit : Topology.IsEmbedding (stoneCechUnit : Shrink.{u} X → K₀) :=
    isEmbedding_stoneCechUnit
  have hqEmb : Topology.IsEmbedding qFun :=
    Homeomorph.ulift.symm.isEmbedding.comp (hEmbUnit.comp e₀.isEmbedding)
  have hiClosed : Topology.IsClosedEmbedding (fun x : X ↦ (qFun x, p x)) :=
    isClosedEmbedding_prodMk_of_isProperMap hqEmb hp
  let iMap : C(X, K × Y) := ⟨fun x ↦ (qFun x, p x), hiClosed.continuous⟩
  let U_open : Opens (K × Y) := ⟨(Set.range iMap)ᶜ, hiClosed.isClosed_range.isOpen_compl⟩
  have hClosedImm : IsClosedImmersion (sheafDirectImage iMap spaces.{u}) :=
    isClosedImmersion_sheafDirectImage iMap U_open hiClosed.isInducing (compl_compl _).symm
  let : (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace (K × Y)).quasicategory
  obtain ⟨-, U_obj, -, e, he, he_comp⟩ := hClosedImm
  obtain ⟨jL, hjL, hjL'⟩ :=
    isGeometricMorphism_closedSubtopos_ι (isInfinityTopos_sheavesOfSpace (K × Y)) U_obj
  let j : GeometricMorphism.{u, u + 1}
      (closedSubtopos (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}) U_obj : SSet.{u + 1})
      (sheavesOfSpace (K × Y) spaces.{u} : SSet.{u + 1}) :=
    ⟨isInfinityTopos_closedSubtopos (isInfinityTopos_sheavesOfSpace (K × Y)) U_obj,
      isInfinityTopos_sheavesOfSpace (K × Y), _, jL, hjL, hjL'⟩
  have hjπ_proper : IsProperGeometricMorphism
      (j.comp (sheafGeometricMorphism (ContinuousMap.snd : C(K × Y, Y)))) :=
    isProperGeometricMorphism_closedSubtopos_comp_snd K Y U_obj j rfl
  have hFactor : (ContinuousMap.snd : C(K × Y, Y)).comp iMap = p := by
    ext x; rfl
  have hPushEq : e ≫ (j.comp (sheafGeometricMorphism (ContinuousMap.snd : C(K × Y, Y)))).pushforward =
      (sheafGeometricMorphism p).pushforward := by
    dsimp only [GeometricMorphism.comp]
    rw [← Category.assoc, show e ≫ j.pushforward = sheafDirectImage iMap spaces.{u} from he_comp]
    change sheafDirectImage iMap spaces.{u} ≫
      sheafDirectImage (ContinuousMap.snd : C(K × Y, Y)) spaces.{u} =
      sheafDirectImage p spaces.{u}
    rw [← sheafDirectImage_comp, hFactor]
  exact isProperGeometricMorphism_of_precomp_equivalence
    (sheafGeometricMorphism p)
    (j.comp (sheafGeometricMorphism (ContinuousMap.snd : C(K × Y, Y))))
    he.categoricalEquivalences (hPushEq ▸ AreHomotopic.refl _) hjπ_proper

/-- **HTT Theorem 7.3.1.16 (`u`-small `IsCompletelyRegular` / `IsProperMap` form).** For any
`u`-small topological spaces `X, Y : Type (u + 1)` with `X` completely regular in the sense of HTT
Definition 7.3.1.12 (`IsCompletelyRegular X`) and any proper continuous map `p : C(X, Y)`
(`IsProperMap p`), `sheafGeometricMorphism p : Shv(X) ⟶ Shv(Y)` is proper. -/
theorem isProperGeometricMorphism_sheafGeometricMorphism_of_isProperMap_small
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]
    [Small.{u} X] [Small.{u} Y]
    (hX : IsCompletelyRegular X) {p : C(X, Y)} (hp : IsProperMap p) :
    IsProperGeometricMorphism (sheafGeometricMorphism p) := by
  have : T35Space X := isCompletelyRegular_iff_t35Space.1 hX
  exact isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space_small hp

/-- **HTT Theorem 7.3.1.16 (`u`-small HTT Definition 7.3.1.12 + 7.3.1.14 form).** For any `u`-small
topological spaces `X, Y : Type (u + 1)` with `IsCompletelyRegular X` and any continuous map
`p : C(X, Y)` that is universally closed (`IsUniversallyClosed (TopCat.ofHom p)`),
`sheafGeometricMorphism p : Shv(X) ⟶ Shv(Y)` is proper. -/
theorem isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed_small
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]
    [Small.{u} X] [Small.{u} Y]
    (hX : IsCompletelyRegular X) (p : C(X, Y))
    (hp : IsUniversallyClosed (TopCat.ofHom p)) :
    IsProperGeometricMorphism (sheafGeometricMorphism p) :=
  isProperGeometricMorphism_sheafGeometricMorphism_of_isProperMap_small hX
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp)

/-- **HTT Theorem 7.3.1.16 (`T35Space` / `IsProperMap` form).** For any Tychonoff space
`X : Type u` (`[T35Space X]`), arbitrary topological space `Y : Type u`, and proper continuous map
`p : C(X, Y)` (`IsProperMap p`), the induced direct-image geometric morphism `Shv(X) ⟶ Shv(Y)` is
proper. -/
theorem isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T35Space X]
    {p : C(X, Y)} (hp : IsProperMap p) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) := by
  have : T35Space (ULift.{u + 1, u} X) := Homeomorph.ulift.isEmbedding.t35Space
  exact isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space_small
    (isProperMap_uliftContinuousMap hp)

/-- **HTT Theorem 7.3.1.16 (`IsCompletelyRegular` / `IsProperMap` form).** For any completely
regular space `X : Type u` (`IsCompletelyRegular X`), arbitrary topological space `Y : Type u`, and
proper continuous map `p : C(X, Y)` (`IsProperMap p`), the induced direct-image geometric morphism
`Shv(X) ⟶ Shv(Y)` is proper. -/
theorem isProperGeometricMorphism_sheafGeometricMorphism_of_isProperMap
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsCompletelyRegular X) {p : C(X, Y)} (hp : IsProperMap p) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) := by
  have : T35Space X := isCompletelyRegular_iff_t35Space.1 hX
  exact isProperGeometricMorphism_sheafGeometricMorphism_of_t35Space hp

/-- **HTT Theorem 7.3.1.16.** Given a completely regular topological space `X : Type u` in the
sense of HTT Definition 7.3.1.12 (`IsCompletelyRegular X`), an arbitrary topological space
`Y : Type u`, and a universally closed continuous map `p : C(X, Y)` in the sense of HTT Definition
7.3.1.14 (`IsUniversallyClosed (TopCat.ofHom p)`), the induced direct-image geometric morphism
`p_* : Shv(X) ⟶ Shv(Y)` is proper. -/
theorem isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsCompletelyRegular X) (p : C(X, Y))
    (hp : IsUniversallyClosed (TopCat.ofHom p)) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  isProperGeometricMorphism_sheafGeometricMorphism_of_isProperMap hX
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp)

end MainTheorem

end

end HigherToposTheory.ProperTopologicalMaps
