module

public import HigherToposTheory.Chapter1.EnrichedDiagramLimits
public import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
public import HigherToposTheory.Chapter6.EnrichedSiteLocalModel
public import HigherToposTheory.Chapter6.EnrichedSiteLocalModel.PrestackComparison
public import HigherToposTheory.Chapter6.HypercompleteModelPresentation
public import HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison
public import HigherToposTheory.Chapter6.LocalModelStructure.DiagonalFibration
public import HigherToposTheory.Chapter6.LocalModelStructure.LocallySurjectiveConverse
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologyCorrespondence
public import HigherToposTheory.Chapter7.HypercompletionExistence

import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter6.ConnectivityInvariance
import all HigherToposTheory.Chapter6.EnrichedSiteLocalModel.PrestackComparison
import all HigherToposTheory.Chapter6.HypercompleteModelPresentation
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
import all HigherToposTheory.Chapter6.TopologicalLocalizations.SieveMonomorphisms
import all HigherToposTheory.Chapter6.ToposFibrations
import all HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter7.HypercompletionExistence
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.InfinityConnectiveLifting
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.OriginalHemispherePresheafExactness
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# Enriched-site topology, `∞`-connectivity (`hconn`), covering sieves (`hT`), and sheaf restriction (`hS`) (Toward HTT 6.5.2.15)

Toward [HTT Remark 6.5.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=689)
(IAS April 9, 2017, printed p. 671 / PDF p. 689), this module transports a Grothendieck topology
`τ` on `ComponentCategory.{u} T` to an `∞`-Grothendieck topology `enrichedNerveTopology T τ` on
`N(T)` for any locally Kan small simplicial category `T`, and discharges the local-class
identification hypotheses (`hT`, `hconn`, and `hS` modulo `W`-inversion) comparing
`diagramLocalWeakEquivalences T τ` under `Θ = strictPrestackComparison T M` with `∞`-connective
morphisms in `Shv(N(T), enrichedNerveTopology T τ)`.

## Attribution

All mathematical proof routes in this module follow `@Yonoha`'s Step 2 route comment on Hub `#4085`:
- `@Yonoha`, [Hub `#4085#issuecomment-8164007239`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8164007239)
  (defining `enrichedNerveTopology T τ` via `nerveHomotopyCategoryToComponents`, identifying
  `diagramLocalWeakEquivalences T τ` over `Shv(N(T))` with `∞`-connective morphisms via the
  degree-0 `IsLocallySurjective` equivalence and the projective-model cotensor fibrant-diagonal
  induction with 5-step projective bifibrant replacement, building covering-sieve strict models
  via `componentUnion` subfunctors and projective cofibrant replacement, and deriving sheaf-locality
  restriction).

## Scope

For any locally Kan small simplicial category `T`, Grothendieck topology `τ` on
`ComponentCategory.{u} T`, and projective model `M` on `EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}`,
this module proves:
1. **Enriched nerve topology and mounted `6.2.2.7` / `6.2.2.17` corollaries**:
   `enrichedNerveTopology T τ` transported via `nerveHomotopyEquiv T : Ho(N(T)) ≌ ComponentCategory T`,
   exact sieve bridges to `τ` and `robustVertexTopology T τ`, and direct specializations of
   `siteSheaves_eq_sheavesOnSite`, `isLeftExactSheafification`, `isTopologicalReflectiveSubcategory_siteSheaves`,
   `isInfinityTopos_siteSheaves`, and `topologyEquivTopologicalLocalizations`.
2. **Objectwise-Kan comparison `objectwiseKanComparison T`**:
   literal restriction of objectwise-Kan strict diagrams agreeing on the nose with
   `strictPrestackComparison T M` on bifibrant diagrams, evaluating strict diagrams pointwise to
   `strictKanDiagramNerve`, and sending objectwise weak equivalences to equivalences in `P(N(T))`.
3. **Degree-0 lifting ↔ `IsLocallySurjective` ↔ `IsEffectiveEpimorphism`**:
   `hasLocalZeroLifts_iff_isLocallySurjective_enriched` and
   `hasLocalZeroLifts_iff_isEffectiveEpimorphism_enriched`.
4. **Fibrant-diagonal induction and `hconn` (`L a Θ` identification)**:
   `enrichedFibrantDiagonal`, 5-step projective bifibrant replacement
   `exists_bifibrantDiagonalReplacement`, diagonal representation in `Shv(N(T))`
   (`exists_sheafEdge_bifibrantDiagonalReplacement`),
   `mem_strictDiagramLocalEdges_iff_mem_infinityConnectiveEdges` (`hconn`), and the
   hypercomplete-sheafification inversion characterizations
   (`mem_strictDiagramLocalEdges_iff_invertedBy_hypercompletion_of_lift` and
   `mem_strictDiagramLocalEdges_iff_invertedBy_hypercompleteSheafification`).
5. **Covering sieve strict models (`hT`) and sheaf-locality restriction (`hS`)**:
   `sieveSubfunctor T S` via `componentUnion`, `exists_arrowIso_sieveStrictEdge_strictPrestackComparison`
   (`hT`), `isLocal_of_isLocal_over_sheavesOnSite_enriched` (`hS` parametrized by `W`-inversion),
   and `exists_categoricalEquivalence_hypercompletion_enriched_of_hinv`.

**Companion modules completing HTT Remark 6.5.2.15:**
- Local enriched SM7 and `W`-local bifibrant nerve identification are proved in
  `LocalFibrantLocality`, arbitrary-base Bergner transfer is proved in `ArbitraryBaseTransfer`, and
  unconditional `W`-saturation (`h_inv`) and the complete arbitrary-base hypercompletion
  equivalence are assembled in `HypercompletionEquivalence`.
-/

public section

open CategoryTheory CategoryTheory.Functor EnrichedCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open SSet.HomotopyCategory (homMk)
open HigherToposTheory HigherToposTheory.StrictSimplicialDiagrams
  HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.SiteSheaves
  HigherToposTheory.LocalEquivalences HigherToposTheory.HypercompletePresentation
  HigherToposTheory.LocalModelStructure HigherToposTheory.PresheafModels
open scoped Simplicial SimplicialSelfEnrichment SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory.EnrichedSiteLocalModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

local notation "OpCat" => NativeCoherentOpposite.O

/-- In the Kan–Quillen model structure on `SSet.{u}`, fibrancy is equivalent to being a Kan complex. -/
theorem isFibrant_iff_kanComplex_sset (X : SSet.{u}) : IsFibrant X ↔ X.KanComplex :=
  ⟨fun h ↦ (congrFun LocalModelStructure.bifibrantObjects_top_eq X).mp
      ⟨trivial, ⟨(cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)⟩, h⟩,
   fun h ↦ ((congrFun LocalModelStructure.bifibrantObjects_top_eq X).mpr h).2.2⟩

/-- View an object `x : T` as an object of `vertexCategory T`. -/
abbrev toVertex {T : SmallSimplicialCategory.{u}} (x : T) : vertexCategory T :=
  componentToVertex (of (C := T) x)

private def isInitialBoundaryZero : IsInitial (∂Δ[0] : SSet.{u}) :=
  have hEmpty_absurd : ∀ {n : SimplexCategoryᵒᵖ} (x : (∂Δ[0] : SSet.{u}).obj n), False := fun x ↦ by
    obtain ⟨i, hi⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
    exact hi ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero i).symm⟩
  IsInitial.ofUniqueHom
    (fun _ ↦ { app := fun _ ↦ TypeCat.ofHom fun x ↦ (hEmpty_absurd x).elim
               naturality := fun _ _ _ ↦ by ext x; exact (hEmpty_absurd x).elim })
    (fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (hEmpty_absurd x).elim)

/-! ### Section 1: Enriched nerve topology `enrichedNerveTopology T τ` and bridges -/

section EnrichedNerveTopology

variable (T : SmallSimplicialCategory.{u})

/-- Canonical equivalence identifying `ComponentCategory (ForgetEnrichment SSet T)` with
`ComponentCategory T`. -/
@[expose] def forgetEnrichmentComponentEquiv :
    ComponentCategory.{u} (ForgetEnrichment SSet.{u} T) ≌ ComponentCategory.{u} T where
  functor :=
    { obj := fun x ↦ of (ForgetEnrichment.to SSet.{u} x)
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  inverse :=
    { obj := fun x ↦ of (ForgetEnrichment.of SSet.{u} x)
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp)

/-- Equivalence `(N(T)).HomotopyCategory ≌ ComponentCategory.{u} T` induced by
`nerveHomotopyCategoryToComponents`. -/
@[expose] def nerveHomotopyEquiv :
    (simplicialNerveFunctor.obj T).HomotopyCategory ≌ ComponentCategory.{u} T :=
  (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} T)).asEquivalence.trans
    (forgetEnrichmentComponentEquiv T)

@[simp]
theorem nerveHomotopyEquiv_functor_obj (t : T) :
    (nerveHomotopyEquiv T).functor.obj (HomotopyCategory.mk (nerveVertex T t)) = of t := by
  change (forgetEnrichmentComponentEquiv T).functor.obj
    ((nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} T)).obj
      (HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} t)))) = of t
  rw [nerveHomotopyCategoryToComponents_obj, Equiv.apply_symm_apply]
  rfl

theorem nerveHomotopyEquiv_functor_map_edge {x y : T} (g : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    eqToHom (nerveHomotopyEquiv_functor_obj T x).symm ≫
        (nerveHomotopyEquiv T).functor.map (homMk (nerveEdgeOfVertexHom T g)) ≫
        eqToHom (nerveHomotopyEquiv_functor_obj T y) =
      SimplicialComponents.homMk (C := T) g := by
  let f : ForgetEnrichment.of SSet.{u} x ⟶ ForgetEnrichment.of SSet.{u} y :=
    ForgetEnrichment.homOf SSet.{u} ((SSet.unitHomEquiv (x ⟶[SSet.{u}] y)).symm g)
  have h1 := nerveHomotopyCategoryToComponents_map_edge (C := ForgetEnrichment SSet.{u} T) f
  have hobj (t : T) :
      (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} T)).obj
        (HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} t))) =
      of (ForgetEnrichment.of SSet.{u} t) := by
    rw [nerveHomotopyCategoryToComponents_obj, Equiv.apply_symm_apply]
  have h1' : eqToHom (hobj x).symm ≫
        (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} T)).map
          (homMk (simplicialNerveEdge f)) ≫
        eqToHom (hobj y) =
      (simplicialHomClassFunctor (ForgetEnrichment SSet.{u} T)).map f := by
    have hgen : ∀ {a b a' b' : ComponentCategory.{u} (ForgetEnrichment SSet.{u} T)}
        (ha : a = a') (hb : b = b') (φ : a ⟶ b) (ψ : a' ⟶ b'),
        (eqToHom ha.symm ≫ φ ≫ eqToHom hb = ψ) ↔
        (φ = eqToHom ha ≫ ψ ≫ eqToHom hb.symm) := by
      rintro _ _ _ _ rfl rfl φ ψ; simp
    -- `h1` already states equality up to the canonical object iso (or literally if defeq)
    have h1_mapped := congrArg (fun k ↦ (forgetEnrichmentComponentEquiv T).functor.map k) h1
    clear h1_mapped
    exact (hgen (hobj x) (hobj y) _ _).2 (by simpa [Category.assoc] using h1)
  have h3 : (simplicialHomClassFunctor (ForgetEnrichment SSet.{u} T)).map f =
      SimplicialComponents.homMk (C := ForgetEnrichment SSet.{u} T) g := by
    change π₀.mk ((ForgetEnrichment.homTo SSet.{u} f).app (op ⦋0⦌) PUnit.unit) = π₀.mk g
    rw [ForgetEnrichment.homTo_homOf]
    exact congrArg π₀.mk ((SSet.unitHomEquiv (x ⟶[SSet.{u}] y)).apply_symm_apply g)
  have hmap := congrArg (forgetEnrichmentComponentEquiv T).functor.map h1'
  simp only [Functor.map_comp, eqToHom_map] at hmap
  refine hmap.trans ?_
  rw [h3]
  rfl

/-- Every vertex of `simplicialNerveFunctor.obj T` is `nerveVertex T t` for a unique `t : T`. -/
theorem exists_nerveVertex (v : (simplicialNerveFunctor.obj T) _⦋0⦌) :
    ∃ t : T, v = nerveVertex T t :=
  ⟨ForgetEnrichment.to SSet.{u} (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} T) v),
    (Equiv.symm_apply_apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} T)) v).symm⟩

/-- Every morphism in `Ho(N(T))` between `nerveVertex T x` and `nerveVertex T y` is represented by
`nerveEdgeOfVertexHom T g` for some degree-zero morphism `g : (x ⟶[SSet.{u}] y) _⦋0⦌`. -/
theorem exists_nerveEdgeOfVertexHom {x y : T}
    (f : HomotopyCategory.mk (X := simplicialNerveFunctor.obj T) (nerveVertex T x) ⟶
      HomotopyCategory.mk (nerveVertex T y)) :
    ∃ g : (x ⟶[SSet.{u}] y) _⦋0⦌, homMk (nerveEdgeOfVertexHom T g) = f := by
  let α : of (C := T) x ⟶ of y :=
    eqToHom (nerveHomotopyEquiv_functor_obj T x).symm ≫
      (nerveHomotopyEquiv T).functor.map f ≫
      eqToHom (nerveHomotopyEquiv_functor_obj T y)
  obtain ⟨g, hg⟩ := SimplicialComponents.homMk_surjective (C := T) x y α
  refine ⟨g, (nerveHomotopyEquiv T).functor.map_injective ?_⟩
  have h1 := nerveHomotopyEquiv_functor_map_edge T g
  rw [hg] at h1
  have h2 := congrArg (fun k ↦ eqToHom (nerveHomotopyEquiv_functor_obj T x) ≫ k ≫
      eqToHom (nerveHomotopyEquiv_functor_obj T y).symm) h1
  simpa [α, Category.assoc] using h2

/-- Two degree-zero morphisms `g₁, g₂` have the same homotopy class in `Ho(N(T))` iff they lie in
the same connected component of `x ⟶[SSet.{u}] y`. -/
theorem homMk_nerveEdgeOfVertexHom_eq_iff {x y : T} (g₁ g₂ : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    homMk (nerveEdgeOfVertexHom T g₁) = homMk (nerveEdgeOfVertexHom T g₂) ↔
      SimplicialComponents.homMk (C := T) g₁ = SimplicialComponents.homMk (C := T) g₂ := by
  constructor
  · intro h
    rw [← nerveHomotopyEquiv_functor_map_edge T g₁, ← nerveHomotopyEquiv_functor_map_edge T g₂, h]
  · intro h
    rw [← nerveHomotopyEquiv_functor_map_edge T g₁, ← nerveHomotopyEquiv_functor_map_edge T g₂] at h
    apply (nerveHomotopyEquiv T).functor.map_injective
    have h2 := congrArg (fun k ↦ eqToHom (nerveHomotopyEquiv_functor_obj T x) ≫ k ≫
        eqToHom (nerveHomotopyEquiv_functor_obj T y).symm) h
    simpa [Category.assoc] using h2

/-- The `∞`-Grothendieck topology on `N(T)` transported from a Grothendieck topology `τ` on
`ComponentCategory.{u} T` via `nerveHomotopyEquiv T`. -/
@[expose] def enrichedNerveTopology [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    InfinityGrothendieckTopology (simplicialNerveFunctor.obj T) :=
  (infinityGrothendieckTopologyEquivHomotopy (simplicialNerveFunctor.obj T)).symm
    ((grothendieckTopologyEquivOfEquivalence (nerveHomotopyEquiv T)).symm τ)

/-- Pull back a sieve on `ComponentCategory.{u} T` along `(nerveHomotopyEquiv T).functor` to a
sieve on `Ho(N(T))`. -/
@[expose] def nerveSieveOfComponentSieve {t : T} (S : Sieve (of (C := T) t)) :
    Sieve (HomotopyCategory.mk (X := simplicialNerveFunctor.obj T) (nerveVertex T t)) :=
  Sieve.functorPullback (nerveHomotopyEquiv T).functor
    (S.pullback (eqToHom (nerveHomotopyEquiv_functor_obj T t)))

/-- Push forward a sieve on `Ho(N(T))` along `(nerveHomotopyEquiv T).functor` to a sieve on
`ComponentCategory.{u} T`. -/
@[expose] def componentSieveOfNerveSieve {t : T}
    (R : Sieve (HomotopyCategory.mk (X := simplicialNerveFunctor.obj T) (nerveVertex T t))) :
    Sieve (of (C := T) t) where
  arrows {y} α := R.arrows ((nerveHomotopyEquiv T).functor.preimage
    (eqToHom (nerveHomotopyEquiv_functor_obj T y) ≫ α ≫
      eqToHom (nerveHomotopyEquiv_functor_obj T t).symm))
  downward_closed {y z} {α} hα β := by
    have hcomp : (nerveHomotopyEquiv T).functor.preimage
          (eqToHom (nerveHomotopyEquiv_functor_obj T z) ≫ (β ≫ α) ≫
            eqToHom (nerveHomotopyEquiv_functor_obj T t).symm) =
        (nerveHomotopyEquiv T).functor.preimage
          (eqToHom (nerveHomotopyEquiv_functor_obj T z) ≫ β ≫
            eqToHom (nerveHomotopyEquiv_functor_obj T y).symm) ≫
        (nerveHomotopyEquiv T).functor.preimage
          (eqToHom (nerveHomotopyEquiv_functor_obj T y) ≫ α ≫
            eqToHom (nerveHomotopyEquiv_functor_obj T t).symm) := by
      apply (nerveHomotopyEquiv T).functor.map_injective
      simp [Functor.map_comp]
    rw [hcomp]
    exact R.downward_closed hα _

@[simp]
theorem componentSieveOfNerveSieve_arrows_homMk {t x : T}
    (R : Sieve (HomotopyCategory.mk (X := simplicialNerveFunctor.obj T) (nerveVertex T t)))
    (g : (x ⟶[SSet.{u}] t) _⦋0⦌) :
    (componentSieveOfNerveSieve T R).arrows (SimplicialComponents.homMk (C := T) g) ↔
      R.arrows (homMk (nerveEdgeOfVertexHom T g)) := by
  change R.arrows ((nerveHomotopyEquiv T).functor.preimage _) ↔ _
  have hpre : (nerveHomotopyEquiv T).functor.preimage
      (eqToHom (nerveHomotopyEquiv_functor_obj T x) ≫
        SimplicialComponents.homMk (C := T) g ≫
        eqToHom (nerveHomotopyEquiv_functor_obj T t).symm) = homMk (nerveEdgeOfVertexHom T g) := by
    apply (nerveHomotopyEquiv T).functor.map_injective
    rw [Functor.map_preimage, ← nerveHomotopyEquiv_functor_map_edge T g]
    simp
  rw [hpre]

@[simp]
theorem nerveSieveOfComponentSieve_arrows_homMk {t x : T} (S : Sieve (of (C := T) t))
    (g : (x ⟶[SSet.{u}] t) _⦋0⦌) :
    (nerveSieveOfComponentSieve T S).arrows (homMk (nerveEdgeOfVertexHom T g)) ↔
      S.arrows (SimplicialComponents.homMk (C := T) g) := by
  change S.arrows ((nerveHomotopyEquiv T).functor.map (homMk (nerveEdgeOfVertexHom T g)) ≫
      eqToHom (nerveHomotopyEquiv_functor_obj T t)) ↔ _
  have h : (nerveHomotopyEquiv T).functor.map (homMk (nerveEdgeOfVertexHom T g)) ≫
      eqToHom (nerveHomotopyEquiv_functor_obj T t) =
      eqToHom (nerveHomotopyEquiv_functor_obj T x) ≫ SimplicialComponents.homMk (C := T) g := by
    rw [← nerveHomotopyEquiv_functor_map_edge T g]
    simp
  rw [h]
  constructor
  · intro hg
    have hg' := S.downward_closed hg (eqToHom (nerveHomotopyEquiv_functor_obj T x).symm)
    simpa [Category.assoc] using hg'
  · intro hg
    exact S.downward_closed hg _

theorem componentSieveOfNerveSieve_nerveSieve {t : T} (S : Sieve (of (C := T) t)) :
    componentSieveOfNerveSieve T (nerveSieveOfComponentSieve T S) = S := by
  ext y α
  obtain ⟨g, rfl⟩ := SimplicialComponents.homMk_surjective (C := T) y t α
  rw [componentSieveOfNerveSieve_arrows_homMk, nerveSieveOfComponentSieve_arrows_homMk]

theorem nerveSieveOfComponentSieve_componentSieve {t : T}
    (R : Sieve (HomotopyCategory.mk (X := simplicialNerveFunctor.obj T) (nerveVertex T t))) :
    nerveSieveOfComponentSieve T (componentSieveOfNerveSieve T R) = R := by
  ext y f
  induction y using HomotopyCategory.rec with
  | mk y₀ =>
  obtain ⟨x, rfl⟩ := exists_nerveVertex T y₀
  obtain ⟨g, rfl⟩ := exists_nerveEdgeOfVertexHom T f
  rw [nerveSieveOfComponentSieve_arrows_homMk, componentSieveOfNerveSieve_arrows_homMk]

private theorem mem_functorPullback_of_equiv_cancel
    {C D : Type u} [Category C] [Category D] (e : C ≌ D)
    {x y : C} {a b : D} (hx : e.functor.obj x = a) (_hy : e.functor.obj y = b)
    (R : Sieve y) (f : x ⟶ y) (α : a ⟶ e.functor.obj y)
    (hα : e.functor.map (e.inverse.map α ≫ e.unitInv.app y) =
      e.functor.map (e.inverse.map (eqToHom hx.symm) ≫ e.unitInv.app x ≫ f)) :
    R.arrows (e.inverse.map α ≫ e.unitInv.app y) ↔ R.arrows f := by
  have h1 : e.inverse.map α ≫ e.unitInv.app y =
      e.inverse.map (eqToHom hx.symm) ≫ e.unitInv.app x ≫ f :=
    e.functor.map_injective hα
  rw [h1]
  constructor
  · intro h
    have huv : (e.unit.app x ≫ e.inverse.map (eqToHom hx)) ≫
        (e.inverse.map (eqToHom hx.symm) ≫ e.unitInv.app x) = 𝟙 x := by
      subst hx; simp
    have h' := R.downward_closed h (e.unit.app x ≫ e.inverse.map (eqToHom hx))
    have hre : (e.unit.app x ≫ e.inverse.map (eqToHom hx)) ≫
          e.inverse.map (eqToHom hx.symm) ≫ e.unitInv.app x ≫ f =
        ((e.unit.app x ≫ e.inverse.map (eqToHom hx)) ≫
          (e.inverse.map (eqToHom hx.symm) ≫ e.unitInv.app x)) ≫ f := by
      simp only [Category.assoc]
    rw [hre, huv] at h'
    exact (Category.id_comp f) ▸ h'
  · intro h
    have h' := R.downward_closed h (e.inverse.map (eqToHom hx.symm) ≫ e.unitInv.app x)
    rw [Category.assoc] at h'
    exact h'

/-- Exact sieve membership bridge between `enrichedNerveTopology T τ` and `τ`. -/
theorem componentSieveOfNerveSieve_mem_iff [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) {t : T}
    (R : Sieve (HomotopyCategory.mk (X := simplicialNerveFunctor.obj T) (nerveVertex T t))) :
    componentSieveOfNerveSieve T R ∈ τ (of t) ↔
      (sieveEquivObjectSieve (nerveVertex T t)) R ∈
        (enrichedNerveTopology T τ).sieves (nerveVertex T t) := by
  have hEq : (infinityGrothendieckTopologyEquivHomotopy (simplicialNerveFunctor.obj T))
      (enrichedNerveTopology T τ) =
      (grothendieckTopologyEquivOfEquivalence (nerveHomotopyEquiv T)).symm τ :=
    Equiv.apply_symm_apply _ _
  have hmem : (sieveEquivObjectSieve (nerveVertex T t)) R ∈
        (enrichedNerveTopology T τ).sieves (nerveVertex T t) ↔
      R ∈ (grothendieckTopologyEquivOfEquivalence (nerveHomotopyEquiv T)).symm τ
        (HomotopyCategory.mk (nerveVertex T t)) := by
    rw [← hEq]
    rfl
  rw [hmem]
  let e := nerveHomotopyEquiv T
  change componentSieveOfNerveSieve T R ∈ τ (of t) ↔
    Sieve.functorPullback e.inverse (R.pullback (e.unitInv.app (HomotopyCategory.mk (nerveVertex T t)))) ∈
      τ (e.functor.obj (HomotopyCategory.mk (nerveVertex T t)))
  have hpull_iff : ∀ {a b : ComponentCategory.{u} T} (hab : a = b) (S₁ : Sieve a) (S₂ : Sieve b),
      (∀ (y : ComponentCategory.{u} T) (f : y ⟶ a), S₁.arrows f ↔ S₂.arrows (f ≫ eqToHom hab)) →
      (S₁ ∈ τ a ↔ S₂ ∈ τ b) := by
    rintro a _ rfl S₁ S₂ h
    have hS : S₁ = S₂ := by ext y f; simpa using h y f
    rw [hS]
  refine (hpull_iff (nerveHomotopyEquiv_functor_obj T t) _ _ fun y α ↦ ?_).symm
  obtain ⟨g, hg⟩ := SimplicialComponents.homMk_surjective (C := T) y t
    (α ≫ eqToHom (nerveHomotopyEquiv_functor_obj T t))
  have hα : α = SimplicialComponents.homMk (C := T) g ≫
      eqToHom (nerveHomotopyEquiv_functor_obj T t).symm := by
    rw [hg]; simp
  rw [← hg, componentSieveOfNerveSieve_arrows_homMk]
  change R.arrows (e.inverse.map α ≫ e.unitInv.app (HomotopyCategory.mk (nerveVertex T t))) ↔ _
  refine mem_functorPullback_of_equiv_cancel e
    (nerveHomotopyEquiv_functor_obj T y) (nerveHomotopyEquiv_functor_obj T t)
    R (homMk (nerveEdgeOfVertexHom T g)) α ?_
  have hinv_app (z : (simplicialNerveFunctor.obj T).HomotopyCategory) :
      e.functor.map (e.unitInv.app z) = e.counit.app (e.functor.obj z) := by
    have htri := e.functor_unit_comp z
    apply (cancel_epi (e.functor.map (e.unit.app z))).1
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    change e.functor.map (𝟙 z) = _
    rw [CategoryTheory.Functor.map_id, htri]
  have hnat := e.counit.naturality (SimplicialComponents.homMk (C := T) g ≫
    eqToHom (nerveHomotopyEquiv_functor_obj T t).symm)
  have hnat_y := e.counit.naturality (eqToHom (nerveHomotopyEquiv_functor_obj T y).symm)
  have hg_eq : SimplicialComponents.homMk (C := T) g ≫
        eqToHom (nerveHomotopyEquiv_functor_obj T t).symm =
      eqToHom (nerveHomotopyEquiv_functor_obj T y).symm ≫
        e.functor.map (homMk (nerveEdgeOfVertexHom T g)) := by
    have hcancel_eq : ∀ {C : Type u} [Category C] {a b c d : C} (ha : a = b) (hc : c = d)
        (u : b ⟶ c) (v : a ⟶ d), eqToHom ha ≫ u ≫ eqToHom hc = v →
          v ≫ eqToHom hc.symm = eqToHom ha ≫ u := by
      rintro C _ a _ c _ rfl rfl u v h; simpa using h.symm
    exact hcancel_eq _ _ _ _ (nerveHomotopyEquiv_functor_map_edge T g)
  calc e.functor.map (e.inverse.map α ≫ e.unitInv.app (HomotopyCategory.mk (nerveVertex T t)))
      = e.functor.map (e.inverse.map (SimplicialComponents.homMk (C := T) g ≫
          eqToHom (nerveHomotopyEquiv_functor_obj T t).symm)) ≫
          e.counit.app (e.functor.obj (HomotopyCategory.mk (nerveVertex T t))) := by
        rw [hα, Functor.map_comp, hinv_app]
    _ = e.counit.app (of y) ≫ (SimplicialComponents.homMk (C := T) g ≫
          eqToHom (nerveHomotopyEquiv_functor_obj T t).symm) := hnat
    _ = e.counit.app (of y) ≫ (eqToHom (nerveHomotopyEquiv_functor_obj T y).symm ≫
          e.functor.map (homMk (nerveEdgeOfVertexHom T g))) := by rw [hg_eq]
    _ = (e.counit.app (of y) ≫ eqToHom (nerveHomotopyEquiv_functor_obj T y).symm) ≫
          e.functor.map (homMk (nerveEdgeOfVertexHom T g)) := (Category.assoc _ _ _).symm
    _ = (e.functor.map (e.inverse.map (eqToHom (nerveHomotopyEquiv_functor_obj T y).symm)) ≫
          e.counit.app (e.functor.obj (HomotopyCategory.mk (nerveVertex T y)))) ≫
          e.functor.map (homMk (nerveEdgeOfVertexHom T g)) :=
        congrArg (· ≫ _) hnat_y.symm
    _ = e.functor.map (e.inverse.map (eqToHom (nerveHomotopyEquiv_functor_obj T y).symm) ≫
          e.unitInv.app (HomotopyCategory.mk (nerveVertex T y)) ≫
          homMk (nerveEdgeOfVertexHom T g)) := by
        rw [Functor.map_comp, Functor.map_comp, hinv_app, Category.assoc]

/-- Pullback sieve membership bridge between `τ` and `enrichedNerveTopology T τ`. -/
theorem nerveSieveOfComponentSieve_mem_enrichedNerveTopology_iff
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) {t : T}
    (S : Sieve (of (C := T) t)) :
    (sieveEquivObjectSieve (nerveVertex T t)) (nerveSieveOfComponentSieve T S) ∈
        (enrichedNerveTopology T τ).sieves (nerveVertex T t) ↔
      S ∈ τ (of t) := by
  rw [← componentSieveOfNerveSieve_mem_iff, componentSieveOfNerveSieve_nerveSieve]

/-- Combined bridge connecting `enrichedNerveTopology T τ` with `robustVertexTopology T τ` via
`sievePreimage`. -/
theorem sievePreimage_componentSieve_mem_robustVertexTopology_iff
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) {t : T}
    (R : Sieve (HomotopyCategory.mk (X := simplicialNerveFunctor.obj T) (nerveVertex T t))) :
    sievePreimage T (componentSieveOfNerveSieve T R) ∈ robustVertexTopology T τ (toVertex t) ↔
      (sieveEquivObjectSieve (nerveVertex T t)) R ∈
        (enrichedNerveTopology T τ).sieves (nerveVertex T t) := by
  rw [sievePreimage_mem_robustVertexTopology_iff, ← componentSieveOfNerveSieve_mem_iff]
  rfl

/-! #### Mounted HTT 6.2.2.7 / 6.2.2.17 corollaries for `enrichedNerveTopology T τ` -/

theorem siteSheaves_enrichedNerveTopology_eq_sheavesOnSite
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    siteSheaves (enrichedNerveTopology T τ) = sheavesOnSite (enrichedNerveTopology T τ) :=
  siteSheaves_eq_sheavesOnSite (enrichedNerveTopology T τ)

theorem isLeftExactSheafification_enrichedNerveTopology
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    IsLeftExactSheafification (enrichedNerveTopology T τ) :=
  isLeftExactSheafification (enrichedNerveTopology T τ)

theorem isTopologicalReflectiveSubcategory_enrichedNerveTopology
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty (enrichedNerveTopology T τ)) :=
  isTopologicalReflectiveSubcategory_siteSheaves (enrichedNerveTopology T τ)

theorem isInfinityTopos_sheavesOnSite_enrichedNerveTopology
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    IsInfinityTopos.{u, u + 1} (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) := by
  rw [← siteSheaves_eq_sheavesOnSite (enrichedNerveTopology T τ)]
  exact isInfinityTopos_siteSheaves (enrichedNerveTopology T τ)

theorem isLeftExact_sheavesOnSite_ι_enrichedNerveTopology
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    IsLeftExact (sheavesOnSite (enrichedNerveTopology T τ)).ι :=
  isLeftExact_sheavesOnSite_ι (enrichedNerveTopology T τ)

theorem topologyEquivTopologicalLocalizations_enrichedNerveTopology
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    (topologyEquivTopologicalLocalizations (simplicialNerveFunctor.obj T)
      (enrichedNerveTopology T τ)).1 = siteSheafProperty (enrichedNerveTopology T τ) :=
  coe_topologyEquivTopologicalLocalizations_apply (enrichedNerveTopology T τ)

theorem isInfinityTopos_hypercompletion_sheavesOnSite_enrichedNerveTopology
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    IsInfinityTopos.{u, u + 1}
      (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) : SSet.{u + 1}) := by
  let : (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact (isInfinityTopos_sheavesOnSite_enrichedNerveTopology T τ).isInfinityTopos_hypercompletion

theorem hypercompletion_sheavesOnSite_enrichedNerveTopology_eq_top
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    hypercompletion (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) :
      SSet.{u + 1}) = ⊤ := by
  let : (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hSh := isInfinityTopos_sheavesOnSite_enrichedNerveTopology T τ
  obtain ⟨_, hL⟩ := hSh.exists_accessibleLeftExactLocalization_hypercompletion
  exact hL.hypercompletion_hypercompletion_eq_top hSh

end EnrichedNerveTopology

/-! ### Section 2: `objectwiseKanDiagrams`, `objectwiseKanComparison`, and strict diagrams -/

section ObjectwiseKanComparison

variable (T : SmallSimplicialCategory.{u})

/-- Shorthand for the coherent nerve of projectively bifibrant strict diagrams `O T ⟶ SSet`,
definitionally identical to `diagramBifibrantNerve T M.model`. -/
abbrev strictDiagramBifibrantNerve
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) : SSet.{u + 1} :=
  letI := M.model
  enrichedNerve (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory

/-- Underlying strict diagram morphism of a `1`-simplex of `strictDiagramBifibrantNerve T M`. -/
@[expose] def strictDiagramSimplexMap
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    (σ : (strictDiagramBifibrantNerve T M) _⦋1⦌) :
    (ForgetEnrichment.to SSet.{u} (σ.obj ⟨⟨0⟩⟩)).obj ⟶
      (ForgetEnrichment.to SSet.{u} (σ.obj ⟨⟨1⟩⟩)).obj :=
  letI := M.model
  (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})).symm
    (ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom σ))

/-- Underlying strict diagram morphism of an edge `Δ[1] ⟶ strictDiagramBifibrantNerve T M`. -/
@[expose] def strictDiagramEdgeMap
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    (s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M) :
    (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).obj ⟶
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).obj :=
  strictDiagramSimplexMap T M (SSet.yonedaEquiv s)

/-- The edges of `strictDiagramBifibrantNerve T M` whose underlying morphism lies in
`diagramLocalWeakEquivalences T τ` (definitionally identical to
`diagramLocalEquivalenceEdges T τ M.model`). -/
@[expose] def strictDiagramLocalEdges
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M) :=
  {s | diagramLocalWeakEquivalences T τ (strictDiagramEdgeMap T M s)}

/-- The edge `Δ[1] ⟶ strictDiagramBifibrantNerve T M` associated to a morphism `a : F ⟶ G` between
projectively bifibrant strict diagrams. -/
@[expose] def strictBifibrantArrow
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {F G : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcF : letI := M.model; IsCofibrant F) (hfF : letI := M.model; IsFibrant F)
    (hcG : letI := M.model; IsCofibrant G) (hfG : letI := M.model; IsFibrant G)
    (a : F ⟶ G) :
    (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M :=
  SSet.yonedaEquiv.symm (strictBifibrantEdge T M hcF hfF hcG hfG a).edge

theorem strictDiagramEdgeMap_strictBifibrantArrow
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {F G : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcF : letI := M.model; IsCofibrant F) (hfF : letI := M.model; IsFibrant F)
    (hcG : letI := M.model; IsCofibrant G) (hfG : letI := M.model; IsFibrant G)
    (a : F ⟶ G) :
    strictDiagramEdgeMap T M (strictBifibrantArrow T M hcF hfF hcG hfG a) = a := by
  let := M.model
  let X₀ : ForgetEnrichment SSet.{u}
      (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
    ForgetEnrichment.of SSet.{u} ⟨F, fun _ ↦ trivial, hcF, hfF⟩
  let Y₀ : ForgetEnrichment SSet.{u}
      (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
    ForgetEnrichment.of SSet.{u} ⟨G, fun _ ↦ trivial, hcG, hfG⟩
  have h1 : SSet.yonedaEquiv (strictBifibrantArrow T M hcF hfF hcG hfG a) =
      (strictBifibrantEdge T M hcF hfF hcG hfG a).edge := Equiv.apply_symm_apply _ _
  have h2 := simplicialNerveEdgeHom_ordinaryToSimplicialNerve
    (C := ForgetEnrichment SSet.{u}
      (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
    (ForgetEnrichment.homOf SSet.{u} (X := X₀) (Y := Y₀)
      (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a))
  have h3 : ∀ (σ : (strictDiagramBifibrantNerve T M) _⦋1⦌)
      (hσ : σ = (strictBifibrantEdge T M hcF hfF hcG hfG a).edge),
      strictDiagramSimplexMap T M σ =
        eqToHom (by rw [hσ]; rfl) ≫ a ≫ eqToHom (by rw [hσ]; rfl) := by
    rintro _ rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    unfold strictDiagramSimplexMap
    have hhom : ForgetEnrichment.homTo SSet.{u}
          (simplicialNerveEdgeHom (strictBifibrantEdge T M hcF hfF hcG hfG a).edge) =
        eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a :=
      (congrArg (ForgetEnrichment.homTo SSet.{u}) h2).trans (ForgetEnrichment.homTo_homOf _ _)
    exact (congrArg (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})).symm
      hhom).trans ((eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})).symm_apply_apply a)
  have hres := h3 _ h1
  change strictDiagramEdgeMap T M (strictBifibrantArrow T M hcF hfF hcG hfG a) =
    eqToHom rfl ≫ a ≫ eqToHom rfl at hres
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hres

theorem strictBifibrantArrow_strictDiagramEdgeMap
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    (s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M) :
    letI := M.model
    strictBifibrantArrow T M
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).property.2.1
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).property.2.2
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).property.2.1
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).property.2.2
      (strictDiagramEdgeMap T M s) = s := by
  let := M.model
  let hc0 := (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).property.2.1
  let hf0 := (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).property.2.2
  let hc1 := (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).property.2.1
  let hf1 := (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).property.2.2
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm
    (strictBifibrantEdge T M hc0 hf0 hc1 hf1 (strictDiagramEdgeMap T M s)).edge) = SSet.yonedaEquiv s
  rw [Equiv.apply_symm_apply]
  refine EnrichedFunctor.ext _ (fun i ↦ ?_) (fun i j ↦ ?_)
  · rcases i with ⟨⟨i⟩⟩
    fin_cases i <;> rfl
  · ext n p
    rcases i with ⟨⟨i⟩⟩; rcases j with ⟨⟨j⟩⟩
    fin_cases i <;> fin_cases j
    · have h0 := (SSet.yonedaEquiv s).map_id ⟨⟨0⟩⟩
      have h1 := (strictBifibrantEdge T M hc0 hf0 hc1 hf1 (strictDiagramEdgeMap T M s)).edge.map_id ⟨⟨0⟩⟩
      have hp : p = (eId SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 2))) ⟨⟨0⟩⟩).app n
          PUnit.unit :=
        nerve.ext_of_isThin
          (C := SimplicialThickening.Path (ULift.up (0 : Fin 2)) (ULift.up 0))
          (funext fun k ↦ Subsingleton.elim _ _)
      rw [hp]
      exact (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) h1).trans
        (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) h0).symm
    · have hp : p = (eHomEquiv SSet.{u} thickenedIntervalPath.{u}).app n PUnit.unit :=
        nerve.ext_of_isThin
          (C := SimplicialThickening.Path (ULift.up (0 : Fin 2)) (ULift.up 1))
          (funext fun k ↦ SimplicialThickening.Path.ext (by
            ext z; rcases z with ⟨z⟩; fin_cases z
            · exact ⟨fun _ ↦ ((eHomEquiv SSet.{u} thickenedIntervalPath.{u}).app n PUnit.unit |>.obj k).left,
                fun _ ↦ (p.obj k).left⟩
            · exact ⟨fun _ ↦ ((eHomEquiv SSet.{u} thickenedIntervalPath.{u}).app n PUnit.unit |>.obj k).right,
                fun _ ↦ (p.obj k).right⟩))
      rw [hp]
      have hA := eHomEquiv_thickeningFunctorHom
        (strictBifibrantEdge T M hc0 hf0 hc1 hf1 (strictDiagramEdgeMap T M s)).edge thickenedIntervalPath
      have hB := eHomEquiv_thickeningFunctorHom (SSet.yonedaEquiv s) thickenedIntervalPath
      have hC := congrArg (ForgetEnrichment.homTo SSet.{u})
        (simplicialNerveEdgeHom_ordinaryToSimplicialNerve
          (C := ForgetEnrichment SSet.{u}
            (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
          (ForgetEnrichment.homOf SSet.{u}
            (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
              (strictDiagramEdgeMap T M s))))
      have hD : ForgetEnrichment.homTo SSet.{u}
            (simplicialNerveEdgeHom (strictBifibrantEdge T M hc0 hf0 hc1 hf1 (strictDiagramEdgeMap T M s)).edge) =
          ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom (SSet.yonedaEquiv s)) := by
        refine hC.trans ?_
        rw [ForgetEnrichment.homTo_homOf]
        exact (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})).apply_symm_apply _
      exact congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit)
        (hA.symm.trans (hD.trans hB))
    · exact absurd (pathDownLE (p.obj 0)) (by decide)
    · have h0 := (SSet.yonedaEquiv s).map_id ⟨⟨1⟩⟩
      have h1 := (strictBifibrantEdge T M hc0 hf0 hc1 hf1 (strictDiagramEdgeMap T M s)).edge.map_id ⟨⟨1⟩⟩
      have hp : p = (eId SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 2))) ⟨⟨1⟩⟩).app n
          PUnit.unit :=
        nerve.ext_of_isThin
          (C := SimplicialThickening.Path (ULift.up (1 : Fin 2)) (ULift.up 1))
          (funext fun k ↦ Subsingleton.elim _ _)
      rw [hp]
      exact (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) h1).trans
        (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) h0).symm

theorem strictDiagramLocalEdges_strictBifibrantArrow_iff
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {F G : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcF : letI := M.model; IsCofibrant F) (hfF : letI := M.model; IsFibrant F)
    (hcG : letI := M.model; IsCofibrant G) (hfG : letI := M.model; IsFibrant G)
    (a : F ⟶ G) :
    strictBifibrantArrow T M hcF hfF hcG hfG a ∈ strictDiagramLocalEdges T τ M ↔
      diagramLocalWeakEquivalences T τ a := by
  change diagramLocalWeakEquivalences T τ
    (strictDiagramEdgeMap T M (strictBifibrantArrow T M hcF hfF hcG hfG a)) ↔ _
  rw [strictDiagramEdgeMap_strictBifibrantArrow]

/-- The objectwise-Kan strict enriched diagrams `OpCat T ⟶ SSet`. -/
abbrev objectwiseKanDiagrams :
    ObjectProperty (EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) :=
  fun F ↦ ∀ x : OpCat T, (F.toEnrichedFunctor.obj x).KanComplex

theorem bifibrantObjects_top_of_kan {X : SSet.{u}} (hX : X.KanComplex) :
    bifibrantObjects (⊤ : ObjectProperty SSet.{u}) X :=
  ⟨trivial, ⟨(cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)⟩,
    (isFibrant_iff_kanComplex_sset X).2 hX⟩

/-- Literal restriction of objectwise-Kan strict diagrams along `oppositeRealizationAugmentation T`,
valued in `presheaves (N(T))`. -/
@[expose] def objectwiseKanComparison :
    enrichedNerve (objectwiseKanDiagrams T).FullSubcategory ⟶
      presheaves (simplicialNerveFunctor.obj T) :=
  StrictSimplicialDiagrams.restriction (OpCat T) (objectwiseKanDiagrams T)
    (bifibrantObjects (⊤ : ObjectProperty SSet.{u}))
    (fun F X ↦ bifibrantObjects_top_of_kan (F.property X))
    (oppositeRealizationAugmentation T) ≫
  (ihom _).map bifibrantNerveSpacesIso.hom

theorem uncurry_objectwiseKanComparison :
    uncurry (objectwiseKanComparison T) =
      (SSet.uliftFunctor.{u + 1, u}.map (nerveOppositeIso T).hom ▷
        enrichedNerve (objectwiseKanDiagrams T).FullSubcategory) ≫
      nerveEvaluation (OpCat T) (objectwiseKanDiagrams T)
        (bifibrantObjects (⊤ : ObjectProperty SSet.{u}))
        (fun F X ↦ bifibrantObjects_top_of_kan (F.property X)) ≫
      bifibrantNerveSpacesIso.hom := by
  unfold objectwiseKanComparison
  rw [uncurry_natural_right, uncurry_restriction,
    coherentRealizationAdjunction_homEquiv_oppositeRealizationAugmentation, Category.assoc]

/-- Inclusion of projectively bifibrant diagrams into objectwise-Kan diagrams on coherent nerves. -/
@[expose] def bifibrantToObjectwiseKan
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) :
    strictDiagramBifibrantNerve T M ⟶
      enrichedNerve (objectwiseKanDiagrams T).FullSubcategory :=
  letI := M.model
  let inc : EnrichedFunctor SSet.{u}
      (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory
      (objectwiseKanDiagrams T).FullSubcategory :=
    { obj := fun F ↦ ⟨F.obj, fun X ↦ (isFibrant_iff_kanComplex_sset _).1
        (ProjectiveModel.bifibrant_evaluation (OpCat T)
          simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M F.obj
          F.property.2.1 F.property.2.2 X).2⟩
      map := fun _ _ ↦ 𝟙 _
      map_id := fun _ ↦ Category.comp_id _
      map_comp := fun _ _ _ ↦ by
        simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
          Category.id_comp, Category.comp_id]
        rfl }
  { app := fun _ ↦ ↾fun σ ↦ σ.comp SSet.{u} inc
    naturality := fun _ _ _ ↦ rfl }

/-- On projectively bifibrant diagrams, `objectwiseKanComparison T` agrees on the nose with
`strictPrestackComparison T M`. -/
theorem bifibrantToObjectwiseKan_comp_objectwiseKanComparison
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) :
    bifibrantToObjectwiseKan T M ≫ objectwiseKanComparison T =
      strictPrestackComparison T M := by
  let := M.model
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, uncurry_objectwiseKanComparison,
    uncurry_strictPrestackComparison]
  ext n ⟨τ, σ⟩
  apply congrArg (bifibrantNerveSpacesIso.hom.app n)
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ by
    ext d p
    change ((evaluate (OpCat T) (objectwiseKanDiagrams T) (bifibrantObjects ⊤)
        (fun F X ↦ bifibrantObjects_top_of_kan (F.property X))
        ((bifibrantToObjectwiseKan T M).app n σ) ((nerveOppositeIso T).hom.app n τ.down)).map i j).app d p =
      ((evaluate (OpCat T) (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u}))
        (bifibrantObjects (⊤ : ObjectProperty SSet.{u}))
        (fun F X ↦ ⟨trivial, ProjectiveModel.bifibrant_evaluation (OpCat T)
          simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M F.obj
          F.property.2.1 F.property.2.2 X⟩)
        σ ((nerveOppositeIso T).hom.app n τ.down)).map i j).app d p
    rw [evaluate_map_app, evaluate_map_app]
    change compAt (((diagramHomIso _ _).hom.app d (((σ.map i j ≫ 𝟙 _).app d p))).app _) _ = _
    rw [Category.comp_id]
    rfl)

/-- Ordinary functor into `ForgetEnrichment SSet (objectwiseKanDiagrams T).FullSubcategory`
associated to a strict diagram `D` of objectwise-Kan enriched diagrams. -/
@[expose] def strictObjectwiseKanFunctor {A : Type u} [SmallCategory A]
    (D : A ⥤ EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
    (hD : ∀ a, objectwiseKanDiagrams T (D.obj a)) :
    A ⥤ ForgetEnrichment SSet.{u} (objectwiseKanDiagrams T).FullSubcategory where
  obj a := ForgetEnrichment.of SSet.{u} ⟨D.obj a, hD a⟩
  map f := ForgetEnrichment.homOf SSet.{u}
    (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) (D.map f))
  map_id a := by
    rw [← ForgetEnrichment.homOf_homTo SSet.{u} (𝟙 _), ForgetEnrichment.homTo_id]
    congr 1
    change eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
      (D.map (𝟙 a)) = eId SSet.{u} (D.obj a)
    rw [D.map_id, eHomEquiv_id]
  map_comp f g := by
    rw [← ForgetEnrichment.homOf_homTo SSet.{u} (_ ≫ _), ForgetEnrichment.homTo_comp,
      ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf]
    congr 1
    change eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
      (D.map (f ≫ g)) = _
    rw [D.map_comp, eHomEquiv_comp]
    simp only [Category.assoc]
    rfl

/-- Coherent-nerve map induced by a strict diagram of objectwise-Kan enriched diagrams. -/
@[expose] def strictObjectwiseKanNerve {A : Type u} [SmallCategory A]
    (D : A ⥤ EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
    (hD : ∀ a, objectwiseKanDiagrams T (D.obj a)) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve A) ⟶
      enrichedNerve (objectwiseKanDiagrams T).FullSubcategory :=
  { app := fun _ ↦ ↾fun c ↦ c.down ⋙ strictObjectwiseKanFunctor T D hD
    naturality := fun _ _ _ ↦ rfl } ≫
  ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (objectwiseKanDiagrams T).FullSubcategory)

@[reassoc]
theorem strictObjectwiseKanNerve_restrict {A A' : Type u} [SmallCategory A] [SmallCategory A']
    (G : A' ⥤ A) (D : A ⥤ EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
    (hD : ∀ a, objectwiseKanDiagrams T (D.obj a)) :
    (SSet.uliftFunctor.{u + 1, u}).map (nerveMap G) ≫ strictObjectwiseKanNerve T D hD =
      strictObjectwiseKanNerve T (G ⋙ D) (fun a ↦ hD (G.obj a)) := by
  ext _ _
  rfl

theorem strictObjectwiseKanNerve_congr {A : Type u} [SmallCategory A]
    (D₁ D₂ : A ⥤ EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
    (hD₁ : ∀ a, objectwiseKanDiagrams T (D₁.obj a))
    (hD₂ : ∀ a, objectwiseKanDiagrams T (D₂.obj a)) (h : D₁ = D₂) :
    strictObjectwiseKanNerve T D₁ hD₁ = strictObjectwiseKanNerve T D₂ hD₂ := by
  subst h
  rfl

/-- Vertex of `enrichedNerve (objectwiseKanDiagrams T).FullSubcategory`. -/
@[expose] def strictObjectwiseKanVertex
    {F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hF : objectwiseKanDiagrams T F) :
    (enrichedNerve (objectwiseKanDiagrams T).FullSubcategory) _⦋0⦌ :=
  simplicialNerveVertex
    (C := ForgetEnrichment SSet.{u} (objectwiseKanDiagrams T).FullSubcategory)
    (ForgetEnrichment.of SSet.{u} ⟨F, hF⟩)

theorem strictObjectwiseKanNerve_vertex {A : Type u} [SmallCategory A]
    (D : A ⥤ EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
    (hD : ∀ a, objectwiseKanDiagrams T (D.obj a)) (a : A) :
    (strictObjectwiseKanNerve T D hD).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm a)) =
      strictObjectwiseKanVertex T (hD a) := by
  apply (simplicialNerveVertexEquiv _).injective
  rfl

/-- Edge of `enrichedNerve (objectwiseKanDiagrams T).FullSubcategory`. -/
@[expose] def strictObjectwiseKanEdge
    {F G : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hF : objectwiseKanDiagrams T F) (hG : objectwiseKanDiagrams T G) (a : F ⟶ G) :
    (enrichedNerve (objectwiseKanDiagrams T).FullSubcategory).Edge
      (strictObjectwiseKanVertex T hF) (strictObjectwiseKanVertex T hG) :=
  simplicialNerveEdge
    (C := ForgetEnrichment SSet.{u} (objectwiseKanDiagrams T).FullSubcategory)
    (X := ForgetEnrichment.of SSet.{u} ⟨F, hF⟩) (Y := ForgetEnrichment.of SSet.{u} ⟨G, hG⟩)
    (ForgetEnrichment.homOf SSet.{u}
      (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) a))

/-- Arrow `Δ[1] ⟶ enrichedNerve (objectwiseKanDiagrams T).FullSubcategory`. -/
@[expose] def strictObjectwiseKanArrow
    {F G : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hF : objectwiseKanDiagrams T F) (hG : objectwiseKanDiagrams T G) (a : F ⟶ G) :
    (Δ[1] : SSet.{u + 1}) ⟶ enrichedNerve (objectwiseKanDiagrams T).FullSubcategory :=
  SSet.yonedaEquiv.symm (strictObjectwiseKanEdge T hF hG a).edge

theorem strictBifibrantArrow_comp_bifibrantToObjectwiseKan
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {F G : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcF : letI := M.model; IsCofibrant F) (hfF : letI := M.model; IsFibrant F)
    (hcG : letI := M.model; IsCofibrant G) (hfG : letI := M.model; IsFibrant G)
    (a : F ⟶ G) :
    letI := M.model
    strictBifibrantArrow T M hcF hfF hcG hfG a ≫ bifibrantToObjectwiseKan T M =
      strictObjectwiseKanArrow T
        (fun X ↦ (isFibrant_iff_kanComplex_sset _).1
          (ProjectiveModel.bifibrant_evaluation (OpCat T)
            simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M F hcF hfF X).2)
        (fun X ↦ (isFibrant_iff_kanComplex_sset _).1
          (ProjectiveModel.bifibrant_evaluation (OpCat T)
            simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M G hcG hfG X).2)
        a := by
  let := M.model
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, strictBifibrantArrow, strictObjectwiseKanArrow,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine EnrichedFunctor.ext _ (fun i ↦ by rcases i with ⟨⟨i⟩⟩; fin_cases i <;> rfl)
    (fun i j ↦ by
      rcases i with ⟨⟨i⟩⟩; rcases j with ⟨⟨j⟩⟩
      fin_cases i <;> fin_cases j <;>
        (simp only [eqToHom_refl, Category.comp_id]; rfl))

theorem homMk_strictObjectwiseKanEdge_comp
    {X Y Z : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hX : objectwiseKanDiagrams T X) (hY : objectwiseKanDiagrams T Y)
    (hZ : objectwiseKanDiagrams T Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    homMk (strictObjectwiseKanEdge T hX hY f) ≫ homMk (strictObjectwiseKanEdge T hY hZ g) =
      homMk (strictObjectwiseKanEdge T hX hZ (f ≫ g)) := by
  let X₀ : ForgetEnrichment SSet.{u} (objectwiseKanDiagrams T).FullSubcategory :=
    ForgetEnrichment.of SSet.{u} ⟨X, hX⟩
  let Y₀ : ForgetEnrichment SSet.{u} (objectwiseKanDiagrams T).FullSubcategory :=
    ForgetEnrichment.of SSet.{u} ⟨Y, hY⟩
  let Z₀ : ForgetEnrichment SSet.{u} (objectwiseKanDiagrams T).FullSubcategory :=
    ForgetEnrichment.of SSet.{u} ⟨Z, hZ⟩
  let f' : X₀ ⟶ Y₀ := ForgetEnrichment.homOf SSet.{u}
    (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) f)
  let g' : Y₀ ⟶ Z₀ := ForgetEnrichment.homOf SSet.{u}
    (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) g)
  have hcomp := homMk_simplicialNerveEdge_comp
    (C := ForgetEnrichment SSet.{u} (objectwiseKanDiagrams T).FullSubcategory) f' g'
  refine hcomp.trans ?_
  have hfg : f' ≫ g' = ForgetEnrichment.homOf SSet.{u} (X := X₀) (Y := Z₀)
      (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) (f ≫ g)) := by
    rw [← ForgetEnrichment.homOf_homTo SSet.{u} (f' ≫ g'), ForgetEnrichment.homTo_comp,
      ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf]
    exact congrArg (ForgetEnrichment.homOf SSet.{u})
      (eHomEquiv_comp SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) f g).symm
  rw [hfg]
  rfl

theorem homMk_strictBifibrantEdge_comp_strict
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {X Y Z : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcX : letI := M.model; IsCofibrant X) (hfX : letI := M.model; IsFibrant X)
    (hcY : letI := M.model; IsCofibrant Y) (hfY : letI := M.model; IsFibrant Y)
    (hcZ : letI := M.model; IsCofibrant Z) (hfZ : letI := M.model; IsFibrant Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    letI := M.model
    homMk (strictBifibrantEdge T M hcX hfX hcY hfY f) ≫
        homMk (strictBifibrantEdge T M hcY hfY hcZ hfZ g) =
      homMk (strictBifibrantEdge T M hcX hfX hcZ hfZ (f ≫ g)) := by
  let := M.model
  let X₀ : ForgetEnrichment SSet.{u}
      (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
    ForgetEnrichment.of SSet.{u} ⟨X, fun _ ↦ trivial, hcX, hfX⟩
  let Y₀ : ForgetEnrichment SSet.{u}
      (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
    ForgetEnrichment.of SSet.{u} ⟨Y, fun _ ↦ trivial, hcY, hfY⟩
  let Z₀ : ForgetEnrichment SSet.{u}
      (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
    ForgetEnrichment.of SSet.{u} ⟨Z, fun _ ↦ trivial, hcZ, hfZ⟩
  let f' : X₀ ⟶ Y₀ := ForgetEnrichment.homOf SSet.{u}
    (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) f)
  let g' : Y₀ ⟶ Z₀ := ForgetEnrichment.homOf SSet.{u}
    (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) g)
  have hcomp := homMk_simplicialNerveEdge_comp
    (C := ForgetEnrichment SSet.{u}
      (bifibrantDiagrams (OpCat T) (⊤ : ObjectProperty SSet.{u})).FullSubcategory) f' g'
  refine hcomp.trans ?_
  have hfg : f' ≫ g' = ForgetEnrichment.homOf SSet.{u} (X := X₀) (Y := Z₀)
      (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) (f ≫ g)) := by
    rw [← ForgetEnrichment.homOf_homTo SSet.{u} (f' ≫ g'), ForgetEnrichment.homTo_comp,
      ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf]
    exact congrArg (ForgetEnrichment.homOf SSet.{u})
      (eHomEquiv_comp SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) f g).symm
  rw [hfg]
  rfl

/-- Walking-arrow functor in `EnrichedFunctorCategory SSet (OpCat T) SSet`. -/
@[expose] def arrStrictFunctor
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) :
    ULift.{u} (Fin 2) ⥤ EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u} where
  obj k := match k.down with
    | 0 => E
    | 1 => B
  map {a b} h := match a, b with
    | ⟨0⟩, ⟨0⟩ => 𝟙 E
    | ⟨1⟩, ⟨1⟩ => 𝟙 B
    | ⟨0⟩, ⟨1⟩ => p
    | ⟨1⟩, ⟨0⟩ => absurd (ULift.up_le.{u, 0}.1 (leOfHom h)) (by decide)
  map_id a := by
    obtain ⟨a⟩ := a; fin_cases a <;> rfl
  map_comp {a b c} h₁ h₂ := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    have h₁' := ULift.up_le.{u, 0}.1 (leOfHom h₁)
    have h₂' := ULift.up_le.{u, 0}.1 (leOfHom h₂)
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals
      first
      | exact absurd h₁' (by decide)
      | exact absurd h₂' (by decide)
      | exact (Category.id_comp _).symm
      | exact (Category.comp_id _).symm

theorem arrStrictFunctor_kan
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B) (p : E ⟶ B)
    (k : ULift.{u} (Fin 2)) :
    objectwiseKanDiagrams T ((arrStrictFunctor T p).obj k) := by
  obtain ⟨k⟩ := k; fin_cases k
  · exact hE
  · exact hB

theorem uliftFin2NerveLift_comp_strictObjectwiseKanNerve
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B) (p : E ⟶ B) :
    LocalModelStructure.uliftFin2NerveLift ≫
      strictObjectwiseKanNerve T (arrStrictFunctor T p) (arrStrictFunctor_kan T hE hB p) =
      strictObjectwiseKanArrow T hE hB p := by
  apply SSet.yonedaEquiv.injective
  rw [strictObjectwiseKanArrow, Equiv.apply_symm_apply]
  refine EnrichedFunctor.ext _ (fun i ↦ by rcases i with ⟨⟨i⟩⟩; fin_cases i <;> rfl)
    (fun i j ↦ by
      ext n q
      rcases i with ⟨⟨i⟩⟩; rcases j with ⟨⟨j⟩⟩
      fin_cases i <;> fin_cases j
      · have hL := (SSet.yonedaEquiv (LocalModelStructure.uliftFin2NerveLift ≫
            strictObjectwiseKanNerve T (arrStrictFunctor T p) (arrStrictFunctor_kan T hE hB p))).map_id ⟨⟨0⟩⟩
        have hR := (strictObjectwiseKanEdge T hE hB p).edge.map_id ⟨⟨0⟩⟩
        have hq : q = (eId SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 2))) ⟨⟨0⟩⟩).app n PUnit.unit :=
          nerve.ext_of_isThin (C := SimplicialThickening.Path (ULift.up (0 : Fin 2)) (ULift.up 0))
            (funext fun k ↦ Subsingleton.elim _ _)
        rw [hq]
        exact (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) hL).trans
          (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) hR).symm
      · have hord1 := ordinaryChainSimplex_map
          (((LocalModelStructure.uliftFin2NerveLift.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).down) ⋙
            strictObjectwiseKanFunctor T (arrStrictFunctor T p) (arrStrictFunctor_kan T hE hB p))
          ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide)
        let X₀ : ForgetEnrichment SSet.{u} (objectwiseKanDiagrams T).FullSubcategory :=
          ForgetEnrichment.of SSet.{u} ⟨E, hE⟩
        let Y₀ : ForgetEnrichment SSet.{u} (objectwiseKanDiagrams T).FullSubcategory :=
          ForgetEnrichment.of SSet.{u} ⟨B, hB⟩
        have hord2 := ordinaryChainSimplex_map
          (ComposableArrows.mk₁ (X₀ := X₀) (X₁ := Y₀)
            (ForgetEnrichment.homOf SSet.{u} (X := X₀) (Y := Y₀)
              (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) p)))
          ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide)
        exact (congr($(hord1).app n q)).trans (congr($(hord2).app n q)).symm
      · exact absurd (pathDownLE (q.obj 0)) (by decide)
      · have hL := (SSet.yonedaEquiv (LocalModelStructure.uliftFin2NerveLift ≫
            strictObjectwiseKanNerve T (arrStrictFunctor T p) (arrStrictFunctor_kan T hE hB p))).map_id ⟨⟨1⟩⟩
        have hR := (strictObjectwiseKanEdge T hE hB p).edge.map_id ⟨⟨1⟩⟩
        have hq : q = (eId SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 2))) ⟨⟨1⟩⟩).app n PUnit.unit :=
          nerve.ext_of_isThin (C := SimplicialThickening.Path (ULift.up (1 : Fin 2)) (ULift.up 1))
            (funext fun k ↦ Subsingleton.elim _ _)
        rw [hq]
        exact (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) hL).trans
          (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) hR).symm)

/-- **Pointwise evaluation of `strictObjectwiseKanNerve ≫ objectwiseKanComparison`**: evaluating at
the vertex corresponding to `t : T` recovers `strictKanDiagramNerve` of `D ⋙ evaluation (op t)`
on the nose. -/
theorem strictObjectwiseKanNerve_comp_objectwiseKanComparison_evalAtVertex
    {A : Type u} [SmallCategory A]
    (D : A ⥤ EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
    (hD : ∀ a, objectwiseKanDiagrams T (D.obj a)) (t : T) :
    strictObjectwiseKanNerve T D hD ≫ objectwiseKanComparison T ≫
        evalAtVertex (printedYonedaEvaluationVertex (nerveVertex T t)) spaces.{u} =
      strictKanDiagramNerve (D ⋙ EnrichedFunctorCategory.evaluation (op t)) (fun a ↦ hD a (op t)) := by
  let vx := printedYonedaEvaluationVertex (nerveVertex T t)
  rw [← Category.assoc, evalAtVertex_comp_eq, uncurry_natural_left, uncurry_objectwiseKanComparison]
  ext n ⟨τ⟩
  let β : (simplicialNerveFunctor.obj (OpCat T)).obj n :=
    (nerveOppositeIso T).hom.app n
      ((simplicialNerveFunctor.obj T).op.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (opObjEquiv.symm (nerveVertex T t)))
  have hβ : β = (simplicialNerveFunctor.obj (OpCat T)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (nerveVertex (OpCat T) (op t)) := by
    dsimp only [β]
    rw [← nerveOppositeIso_hom_vertex T t]
    exact (NatTrans.naturality_apply (nerveOppositeIso T).hom
      (SimplexCategory.const n.unop ⦋0⦌ 0).op (opObjEquiv.symm (nerveVertex T t))).symm
  change bifibrantNerveSpacesIso.hom.app n
      (evaluate (OpCat T) (objectwiseKanDiagrams T) (bifibrantObjects ⊤)
        (fun F X ↦ bifibrantObjects_top_of_kan (F.property X))
        ((strictObjectwiseKanNerve T D hD).app n (ULift.up τ)) β) =
    (strictKanDiagramNerve (D ⋙ EnrichedFunctorCategory.evaluation (op t))
      (fun a ↦ hD a (op t))).app n (ULift.up τ)
  rw [hβ]
  refine @EnrichedFunctor.ext SSet.{u} _ _ _ _ _
    (@EnrichedOrdinaryCategory.toEnrichedCategory SSet.{u} _ _ KanCat.{u} _
      (@instEnrichedOrdinaryCategoryFullSubcategory SSet.{u} _ _ SSet.{u} _
        SimplicialObject.instSimplicialCategorySSet _))
    _ _ (fun i ↦ rfl) (fun i j ↦ ?_)
  ext d : 2
  ext p
  let p : ComposableArrows (SimplicialThickening.Path i.as j.as) d.unop.len := p
  by_cases hle : i.as.down ≤ j.as.down
  · have hL := evaluate_map_app (OpCat T) (objectwiseKanDiagrams T) (bifibrantObjects ⊤)
      (fun F X ↦ bifibrantObjects_top_of_kan (F.property X))
      ((strictObjectwiseKanNerve T D hD).app n (ULift.up τ))
      ((simplicialNerveFunctor.obj (OpCat T)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (nerveVertex (OpCat T) (op t))) i j d p
    have hR : ((ordinaryChainSimplex (τ ⋙ strictKanDiagram
        (D ⋙ EnrichedFunctorCategory.evaluation (op t)) (fun a ↦ hD a (op t)))).map i j).app d p =
        (eHomEquiv SSet.{u} (C := SSet.{u})
          (EnrichedFunctorCategory.component (D.map (τ.map (homOfLE hle))) (op t))).app d
          PUnit.unit := by
      have hm := ordinaryChainSimplex_map (τ ⋙ strictKanDiagram
        (D ⋙ EnrichedFunctorCategory.evaluation (op t)) (fun a ↦ hD a (op t))) i j hle
      exact congr($(hm).app d p)
    have hβmap : (((simplicialNerveFunctor.obj (OpCat T)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (nerveVertex (OpCat T) (op t))).map i j).app d p =
        (eId SSet.{u} (op t : OpCat T)).app d PUnit.unit := by
      have hmid := (nerveVertex (OpCat T) (op t)).map_id ⟨⟨0⟩⟩
      have hpt : ((SimplicialThickening.functor
          (SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom.uliftMap).map i j).app d p =
          (eId SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 1))) ⟨⟨0⟩⟩).app d PUnit.unit := by
        apply nerve.ext_of_isThin
          (C := SimplicialThickening.Path (ULift.up (0 : Fin 1)) (ULift.up 0))
        funext k
        apply SimplicialThickening.Path.ext
        ext z
        obtain rfl : z = ULift.up (0 : Fin 1) := ULift.ext (Fin.eq_zero z.down)
        exact ⟨fun _ ↦ ((eId SSet.{u} (C := SimplicialThickening (ULift.{u} (Fin 1))) ⟨⟨0⟩⟩).app d
          PUnit.unit |>.obj k).left, fun _ ↦ (((SimplicialThickening.functor
            (SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom.uliftMap).map i j).app d p |>.obj k).left⟩
      exact (congrArg (((nerveVertex (OpCat T) (op t)).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app d) hpt).trans
        (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app d PUnit.unit) hmid)
    let G := (D.obj (τ.obj j.as.down)).toEnrichedFunctor
    have hG : (G.map (op t) (op t)).app d ((eId SSet.{u} (op t : OpCat T)).app d PUnit.unit) =
        (eId SSet.{u} (G.obj (op t))).app d PUnit.unit :=
      congr($(G.map_id (op t)).app d PUnit.unit)
    have hcomp_id : ∀ (X Y : SSet.{u}) (a : ((ihom X).obj Y).obj d),
        compAt a ((eId SSet.{u} Y).app d PUnit.unit) = a :=
      fun X Y a ↦ congr($(e_comp_id SSet.{u} X Y).app d a)
    have hf_map : (((strictObjectwiseKanNerve T D hD).app n (ULift.up τ)).map i j).app d p =
        (eHomEquiv SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
          (D.map (τ.map (homOfLE hle)))).app d PUnit.unit := by
      have hm := ordinaryChainSimplex_map (τ ⋙ strictObjectwiseKanFunctor T D hD) i j hle
      exact congr($(hm).app d p)
    have hdiag := congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app d PUnit.unit)
      (EnrichedFunctorCategory.diagram_eHomEquiv_π (V := SSet.{u})
        (D.map (τ.map (homOfLE hle))) (op t))
    refine Eq.trans ?_ hR.symm
    change ((evaluate (OpCat T) (objectwiseKanDiagrams T) (bifibrantObjects ⊤)
        (fun F X ↦ bifibrantObjects_top_of_kan (F.property X))
        ((strictObjectwiseKanNerve T D hD).app n (ULift.up τ))
        ((simplicialNerveFunctor.obj (OpCat T)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
          (nerveVertex (OpCat T) (op t)))).map i j).app d p = _
    rw [hL, hβmap]
    erw [hG, hcomp_id, hf_map]
    exact hdiag
  · exact (hle (pathDownLE (p.obj 0))).elim

/-- Any objectwise weak equivalence between objectwise-Kan strict diagrams becomes an equivalence
edge in `P(N(T))` under `objectwiseKanComparison T`. -/
theorem isEquivalenceEdge_strictObjectwiseKanArrow_comp_objectwiseKanComparison
    {F G : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hF : objectwiseKanDiagrams T F) (hG : objectwiseKanDiagrams T G)
    {a : F ⟶ G} (ha : EnrichedFunctorCategory.diagramWeakEquivalences a) :
    IsEquivalenceEdge (strictObjectwiseKanArrow T hF hG a ≫ objectwiseKanComparison T) := by
  let s := strictObjectwiseKanArrow T hF hG a
  let e : (presheaves (simplicialNerveFunctor.obj T)).Edge _ _ :=
    Edge.mk' (SSet.yonedaEquiv (s ≫ objectwiseKanComparison T))
  change IsIso (homMk e)
  rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
  intro v
  rcases v with ⟨v'⟩
  obtain ⟨v₀, rfl⟩ := SSet.opObjEquiv.symm.surjective v'
  obtain ⟨t, rfl⟩ := exists_nerveVertex T v₀
  have hstep : (s ≫ objectwiseKanComparison T) ≫
      evalAtVertex (printedYonedaEvaluationVertex (nerveVertex T t)) spaces.{u} =
      LocalModelStructure.uliftFin2NerveLift ≫
        strictKanDiagramNerve (arrStrictFunctor T a ⋙ EnrichedFunctorCategory.evaluation (op t))
          (fun k ↦ arrStrictFunctor_kan T hF hG a k (op t)) := by
    have hpre := congrArg (· ≫ objectwiseKanComparison T ≫
        evalAtVertex (printedYonedaEvaluationVertex (nerveVertex T t)) spaces.{u})
      (uliftFin2NerveLift_comp_strictObjectwiseKanNerve T hF hG a).symm
    calc (s ≫ objectwiseKanComparison T) ≫
          evalAtVertex (printedYonedaEvaluationVertex (nerveVertex T t)) spaces.{u}
        = strictObjectwiseKanArrow T hF hG a ≫ objectwiseKanComparison T ≫
            evalAtVertex (printedYonedaEvaluationVertex (nerveVertex T t)) spaces.{u} :=
          Category.assoc _ _ _
      _ = LocalModelStructure.uliftFin2NerveLift ≫
            strictObjectwiseKanNerve T (arrStrictFunctor T a) (arrStrictFunctor_kan T hF hG a) ≫
            objectwiseKanComparison T ≫
            evalAtVertex (printedYonedaEvaluationVertex (nerveVertex T t)) spaces.{u} := by
          simpa only [Category.assoc] using hpre
      _ = _ := by
          rw [strictObjectwiseKanNerve_comp_objectwiseKanComparison_evalAtVertex]
  let X_t : KanCat.{u} := ⟨F.toEnrichedFunctor.obj (op t), hF (op t)⟩
  let Y_t : KanCat.{u} := ⟨G.toEnrichedFunctor.obj (op t), hG (op t)⟩
  let a_t : X_t ⟶ Y_t := ObjectProperty.homMk (EnrichedFunctorCategory.component a (op t))
  have hedge : (e.map (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex T t)) spaces.{u})).edge =
      (spacesEdgeOfHom a_t).edge := by
    rw [Edge.map_edge]
    change (evalAtVertex _ _).app (op ⦋1⦌) (SSet.yonedaEquiv (s ≫ objectwiseKanComparison T)) = _
    rw [← SSet.yonedaEquiv_comp, hstep, SSet.yonedaEquiv_comp, strictKanDiagramNerve,
      NatTrans.comp_app, ConcreteCategory.comp_apply]
    have hca : (strictKanDiagramOrdinaryNerve
          (arrStrictFunctor T a ⋙ EnrichedFunctorCategory.evaluation (op t))
          (fun k ↦ arrStrictFunctor_kan T hF hG a k (op t))).app (op ⦋1⦌)
          (SSet.yonedaEquiv LocalModelStructure.uliftFin2NerveLift) =
        ComposableArrows.mk₁ a_t :=
      ComposableArrows.ext₁ rfl rfl (by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl)
    exact congrArg _ hca
  refine isIso_homMk_of_edge_eq _ _ hedge.symm ?_
  rw [isIso_homMk_spacesEdgeOfHom_iff]
  exact ha (op t)

/-- Any objectwise weak equivalence between projectively bifibrant strict diagrams becomes an
equivalence edge in `P(N(T))` under `strictPrestackComparison T M`. -/
theorem isEquivalenceEdge_strictBifibrantArrow_comp_strictPrestackComparison
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {F G : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcF : letI := M.model; IsCofibrant F) (hfF : letI := M.model; IsFibrant F)
    (hcG : letI := M.model; IsCofibrant G) (hfG : letI := M.model; IsFibrant G)
    {a : F ⟶ G} (ha : EnrichedFunctorCategory.diagramWeakEquivalences a) :
    IsEquivalenceEdge (strictBifibrantArrow T M hcF hfF hcG hfG a ≫ strictPrestackComparison T M) := by
  rw [← bifibrantToObjectwiseKan_comp_objectwiseKanComparison T M, ← Category.assoc,
    strictBifibrantArrow_comp_bifibrantToObjectwiseKan]
  exact isEquivalenceEdge_strictObjectwiseKanArrow_comp_objectwiseKanComparison T _ _ ha

end ObjectwiseKanComparison

/-! ### Section 3: Degree-0 lifting ↔ `IsLocallySurjective` ↔ `IsEffectiveEpimorphism` -/

section DegreeZeroComparison

variable (T : SmallSimplicialCategory.{u})

private theorem zeroLift_saturated_enriched
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p)
    (c : vertexCategory T) (y : (B.toEnrichedFunctor.obj (op (ofVertex c))) _⦋0⦌)
    ⦃d : vertexCategory T⦄ (f g : d ⟶ c)
    (hfg : (vertexToComponentFunctor T).map f = (vertexToComponentFunctor T).map g) :
    (∃ x, (((diagramDegreeZeroRestriction T).map p).app (op d)).app (op ⦋0⦌) x =
        (((diagramDegreeZeroRestriction T).obj B).map f.op).app (op ⦋0⦌) y) ↔
      (∃ x, (((diagramDegreeZeroRestriction T).map p).app (op d)).app (op ⦋0⦌) x =
        (((diagramDegreeZeroRestriction T).obj B).map g.op).app (op ⦋0⦌) y) := by
  let E' : SimplicialPresheafDiagram T := ⟨E.toEnrichedFunctor⟩
  let B' : SimplicialPresheafDiagram T := ⟨B.toEnrichedFunctor⟩
  let p' : E' ⟶ B' := (simplicialPresheafDiagramEquiv T).inverse.map p
  have hp' : SimplicialPresheafDiagram.projectiveFibrations T p' := fun x ↦ hp (op x)
  let u₀ : (∂Δ[0] : SSet.{u}) ⟶ E'.presheaf.value (ofVertex c) := isInitialBoundaryZero.to _
  let v₀ : (Δ[0] : SSet.{u}) ⟶ B'.presheaf.value (ofVertex c) := SSet.yonedaEquiv.symm y
  have hsq : (SSet.boundary 0).ι ≫ v₀ = u₀ ≫ SimplicialPresheafDiagram.component p' (ofVertex c) :=
    isInitialBoundaryZero.hom_ext _ _
  have h := hasStrictLift_iff_of_homMk_eq T p' hp' hsq f g hfg
  have hconv : ∀ (k : d ⟶ c),
      LocalModelStructure.HasStrictLift (SimplicialPresheafDiagram.component p' (ofVertex d))
        (u₀ ≫ ((degreeZeroRestriction T).obj E').map k.op)
        (v₀ ≫ ((degreeZeroRestriction T).obj B').map k.op) ↔
      (∃ x, (((diagramDegreeZeroRestriction T).map p).app (op d)).app (op ⦋0⦌) x =
        (((diagramDegreeZeroRestriction T).obj B).map k.op).app (op ⦋0⦌) y) := fun k ↦ by
    constructor
    · rintro ⟨l, -, hr⟩
      refine ⟨SSet.yonedaEquiv l, ?_⟩
      have hr' := congrArg SSet.yonedaEquiv hr
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hr'
      exact hr'
    · rintro ⟨x, hx⟩
      refine ⟨SSet.yonedaEquiv.symm x, isInitialBoundaryZero.hom_ext _ _, ?_⟩
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hx
  exact (hconv f).symm.trans (h.trans (hconv g))

private theorem zeroLift_pi0_range_iff_enriched
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcE : letI := M.model; IsCofibrant E) (hfE : letI := M.model; IsFibrant E)
    (hcB : letI := M.model; IsCofibrant B) (hfB : letI := M.model; IsFibrant B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p)
    {c d : T} (g : (d ⟶[SSet.{u}] c) _⦋0⦌) (y : (B.toEnrichedFunctor.obj (op c)) _⦋0⦌) :
    (mapπ₀ (presheaves.kanRestriction
        ((strictPrestackComparison T M).app (op ⦋0⦌) (strictBifibrantVertex T M hcB hfB))
        (nerveEdgeOfVertexHom T g)).hom
        (π₀.mk ((eqToHom (kanValue_strictPrestackComparison_vertex T M hcB hfB c).symm).app
          (op ⦋0⦌) y)) ∈
      Set.range (mapπ₀ (presheaves.kanValueMap
        ((strictBifibrantEdge T M hcE hfE hcB hfB p).map (strictPrestackComparison T M))
        (nerveVertex T d)).hom)) ↔
    (∃ x : (E.toEnrichedFunctor.obj (op d)) _⦋0⦌,
      (EnrichedFunctorCategory.component p (op d)).app (op ⦋0⦌) x =
        (degreeZeroActionMap T (⟨B.toEnrichedFunctor⟩ : SimplicialPresheafDiagram T) g).app
          (op ⦋0⦌) y) := by
  let := M.model
  rw [kanValueMap_strictPrestackComparison_hom, kanRestriction_strictPrestackComparison_hom]
  have h1 : ∀ {X Y Z : SSet.{u}} (hX : X = E.toEnrichedFunctor.obj (op d))
      (hY : Y = B.toEnrichedFunctor.obj (op d)) (hZ : Z = B.toEnrichedFunctor.obj (op c)),
      (mapπ₀ (eqToHom hZ ≫ degreeZeroActionMap T (⟨B.toEnrichedFunctor⟩ : SimplicialPresheafDiagram T) g ≫
            eqToHom hY.symm)
          (π₀.mk ((eqToHom hZ.symm).app (op ⦋0⦌) y)) ∈
        Set.range (mapπ₀ (eqToHom hX ≫ EnrichedFunctorCategory.component p (op d) ≫ eqToHom hY.symm))) ↔
      (π₀.mk ((degreeZeroActionMap T (⟨B.toEnrichedFunctor⟩ : SimplicialPresheafDiagram T) g).app
          (op ⦋0⦌) y) ∈ Set.range (mapπ₀ (EnrichedFunctorCategory.component p (op d)))) := by
    rintro _ _ _ rfl rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, mapπ₀_mk]
    rfl
  rw [h1 (kanValue_strictPrestackComparison_vertex T M hcE hfE d)
    (kanValue_strictPrestackComparison_vertex T M hcB hfB d)
    (kanValue_strictPrestackComparison_vertex T M hcB hfB c)]
  let : Fibration (EnrichedFunctorCategory.component p (op d)) :=
    (fibration_iff _).2 (hp (op d))
  exact (exists_vertex_lift_iff_mem_range_mapπ₀ (EnrichedFunctorCategory.component p (op d)) _).symm

/-- **Degree-0 strict lifts ↔ `SiteSheaves.IsLocallySurjective`** for a projective fibration
between projectively bifibrant strict diagrams on a locally Kan enriched site `(T, τ)`. -/
theorem hasLocalZeroLifts_iff_isLocallySurjective_enriched
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcE : letI := M.model; IsCofibrant E) (hfE : letI := M.model; IsFibrant E)
    (hcB : letI := M.model; IsCofibrant B) (hfB : letI := M.model; IsFibrant B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p) :
    HasLocalZeroLifts (robustVertexTopology T τ) ((diagramDegreeZeroRestriction T).map p) ↔
      SiteSheaves.IsLocallySurjective (enrichedNerveTopology T τ)
        (edgeOfMap (strictBifibrantArrow T M hcE hfE hcB hfB p ≫ strictPrestackComparison T M)) := by
  let := M.model
  let θ := strictPrestackComparison T M
  let s := strictBifibrantArrow T M hcE hfE hcB hfB p
  let e_p := strictBifibrantEdge T M hcE hfE hcB hfB p
  have hEdgeEq : (edgeOfMap (s ≫ θ)).edge = (e_p.map θ).edge := by
    change SSet.yonedaEquiv (s ≫ θ) = θ.app (op ⦋1⦌) e_p.edge
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv s = e_p.edge from Equiv.apply_symm_apply _ _]
  rw [LocalModelStructure.isLocallySurjective_iff_of_edge_eq (enrichedNerveTopology T τ) _ (e_p.map θ) hEdgeEq]
  rw [SiteSheaves.isLocallySurjective_iff_forall_π₀]
  have hSat := zeroLift_saturated_enriched T hp
  constructor
  · intro hZero c₀ σ
    obtain ⟨c, rfl⟩ := exists_nerveVertex T c₀
    obtain ⟨v₀, rfl⟩ := π₀.mk_surjective σ
    let y : (B.toEnrichedFunctor.obj (op c)) _⦋0⦌ :=
      (eqToHom (kanValue_strictPrestackComparison_vertex T M hcB hfB c)).app (op ⦋0⦌) v₀
    have hS := hZero (toVertex c) y
    have hImg := (mem_robustVertexTopology_iff_sieveImage_mem_of_saturated T τ _
      (fun d f g hfg ↦ hSat (toVertex c) y f g hfg)).1 hS
    refine ⟨nerveSieveOfComponentSieve T (sieveImage T _),
      (nerveSieveOfComponentSieve_mem_enrichedNerveTopology_iff T τ _).2 hImg,
      fun d₀ g hg ↦ ?_⟩
    obtain ⟨d, rfl⟩ := exists_nerveVertex T d₀
    obtain ⟨g', hg'⟩ := exists_nerveEdgeOfVertexHom T (homMk g)
    have hResEq : mapπ₀ (presheaves.kanRestriction
          (θ.app (op ⦋0⦌) (strictBifibrantVertex T M hcB hfB)) g).hom (π₀.mk v₀) =
        mapπ₀ (presheaves.kanRestriction
          (θ.app (op ⦋0⦌) (strictBifibrantVertex T M hcB hfB))
          (nerveEdgeOfVertexHom T g')).hom (π₀.mk v₀) := by
      let vB := θ.app (op ⦋0⦌) (strictBifibrantVertex T M hcB hfB)
      let η := (presheaves.yonedaClassEquiv (nerveVertex T c) vB).symm (π₀.mk v₀)
      have h1 := presheaves.yonedaClass_yonedaEdge_comp g η
      have h2 := presheaves.yonedaClass_yonedaEdge_comp (nerveEdgeOfVertexHom T g') η
      have hη : presheaves.yonedaClass η = π₀.mk v₀ :=
        (presheaves.yonedaClassEquiv (nerveVertex T c) vB).apply_symm_apply (π₀.mk v₀)
      rw [hη] at h1 h2
      rw [← h1, ← h2]
      have hY : homMk (SiteSheaves.yonedaEdge g) =
          homMk (SiteSheaves.yonedaEdge (nerveEdgeOfVertexHom T g')) := by
        change (printedYonedaHomotopyFunctor _).map (homMk g) =
          (printedYonedaHomotopyFunctor _).map (homMk (nerveEdgeOfVertexHom T g'))
        rw [hg']
      rw [hY]
    rw [hResEq]
    have hv₀ : v₀ = (eqToHom (kanValue_strictPrestackComparison_vertex T M hcB hfB c).symm).app
        (op ⦋0⦌) y := by
      have hinv : ∀ {X Y : SSet.{u}} (hXY : X = Y) (w : X _⦋0⦌),
          w = (eqToHom hXY.symm).app (op ⦋0⦌) ((eqToHom hXY).app (op ⦋0⦌) w) := by
        rintro _ _ rfl w; simp
      exact hinv _ v₀
    rw [hv₀, zeroLift_pi0_range_iff_enriched T M hcE hfE hcB hfB hp g' y]
    have hg1 : (nerveSieveOfComponentSieve T (sieveImage T _)).arrows
        (homMk (nerveEdgeOfVertexHom T g')) := hg'.symm ▸ hg
    rw [nerveSieveOfComponentSieve_arrows_homMk, mem_sieveImage_iff] at hg1
    obtain ⟨f, hfg, hf⟩ := hg1
    exact (hSat (toVertex c) y f g' hfg).1 hf
  · intro hLoc c y
    let σ : π₀ (presheaves.kanValue
        (θ.app (op ⦋0⦌) (strictBifibrantVertex T M hcB hfB)) (nerveVertex T (ofVertex c))).obj :=
      π₀.mk ((eqToHom (kanValue_strictPrestackComparison_vertex T M hcB hfB (ofVertex c)).symm).app
        (op ⦋0⦌) y)
    obtain ⟨R, hR, hRlift⟩ := hLoc (nerveVertex T (ofVertex c)) σ
    rw [mem_robustVertexTopology_iff_sieveImage_mem_of_saturated T τ _ (fun d f g hfg ↦ hSat c y f g hfg)]
    refine τ.superset_covering ?_ ((componentSieveOfNerveSieve_mem_iff T τ R).2 hR)
    intro d α hα
    obtain ⟨d', rfl⟩ : ∃ d' : T, of (C := T) d' = d := ⟨d, rfl⟩
    obtain ⟨g, rfl⟩ := SimplicialComponents.homMk_surjective (C := T) d' (ofVertex c) α
    rw [componentSieveOfNerveSieve_arrows_homMk] at hα
    have hmem := hRlift (nerveVertex T d') (nerveEdgeOfVertexHom T g) hα
    rw [zeroLift_pi0_range_iff_enriched T M hcE hfE hcB hfB hp g y] at hmem
    rw [mem_sieveImage_iff]
    exact ⟨g, rfl, hmem⟩

/-- **Degree-0 strict lifts ↔ `IsEffectiveEpimorphism`** in `sheavesOnSite (enrichedNerveTopology T τ)`. -/
theorem hasLocalZeroLifts_iff_isEffectiveEpimorphism_enriched
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcE : letI := M.model; IsCofibrant E) (hfE : letI := M.model; IsFibrant E)
    (hcB : letI := M.model; IsCofibrant B) (hfB : letI := M.model; IsFibrant B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p)
    (g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}))
    (hg : g ≫ (sheavesOnSite (enrichedNerveTopology T τ)).ι =
      strictBifibrantArrow T M hcE hfE hcB hfB p ≫ strictPrestackComparison T M) :
    HasLocalZeroLifts (robustVertexTopology T τ) ((diagramDegreeZeroRestriction T).map p) ↔
      IsEffectiveEpimorphism (edgeOfMap g) := by
  rw [SiteSheaves.isEffectiveEpimorphism_iff_isLocallySurjective (edgeOfMap g)]
  have heq : ((edgeOfMap g).map (sheavesOnSite (enrichedNerveTopology T τ)).ι).edge =
      (edgeOfMap (strictBifibrantArrow T M hcE hfE hcB hfB p ≫ strictPrestackComparison T M)).edge := by
    rw [Edge.map_edge]
    change (sheavesOnSite (enrichedNerveTopology T τ)).ι.app (op ⦋1⦌) (SSet.yonedaEquiv g) =
      SSet.yonedaEquiv (strictBifibrantArrow T M hcE hfE hcB hfB p ≫ strictPrestackComparison T M)
    rw [← SSet.yonedaEquiv_comp, hg]
  rw [LocalModelStructure.isLocallySurjective_iff_of_edge_eq (enrichedNerveTopology T τ) _ _ heq]
  exact hasLocalZeroLifts_iff_isLocallySurjective_enriched T τ M hcE hfE hcB hfB hp

end DegreeZeroComparison

/-! ### Section 4: Enriched cotensor fibrant diagonal, 5-step bifibrant replacement, and `hconn` -/

section FibrantDiagonalAndHConn

variable (T : SmallSimplicialCategory.{u})

local instance enrichedDiagramHasLimits :
    HasLimitsOfSize.{u, u} (EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) where
  has_limits_of_shape := fun {J} _ ↦ by
    let (B : SSet.{u}) : (eCoyoneda SSet.{u} B).IsRightAdjoint :=
      (simplicialEnrichedTensors.tensorParameterAdjunction B).isRightAdjoint
    let : Enriched.HasConicalLimitsOfShape J SSet.{u} SSet.{u} := ⟨fun _ ↦ {}⟩
    exact EnrichedFunctorCategory.hasLimitsOfShape_of_hasConicalLimits

/-- Pointwise cotensor `F^K` of a strict enriched diagram `F : OpCat T ⟶ SSet`. -/
abbrev enrichedCotensorObj (K : SSet.{u})
    (F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) :
    EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u} :=
  (diagramCotensors (C := OpCat T) simplicialEnrichedCotensors.{u}).cotensor F K

/-- Pullback data for the enriched cotensor fibrant diagonal of `p : E ⟶ B`. -/
abbrev enrichedFibrantDiagonalData
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) :=
  Functor.PullbackObjObj.ofHasPullback
    ((diagramCotensors (C := OpCat T) simplicialEnrichedCotensors.{u}).cotensorBifunctor
      (diagramTensors (C := OpCat T) simplicialEnrichedTensors.{u}))
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p

/-- Pullback target `E^{∂Δ[1]} ×_{B^{∂Δ[1]}} B^{Δ[1]}` of the enriched fibrant diagonal of `p`. -/
abbrev enrichedFibrantDiagonalTarget
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) :
    EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u} :=
  (enrichedFibrantDiagonalData T p).pt

/-- Enriched fibrant diagonal `E^{Δ[1]} ⟶ E^{∂Δ[1]} ×_{B^{∂Δ[1]}} B^{Δ[1]}` of `p : E ⟶ B`. -/
abbrev enrichedFibrantDiagonal
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) :
    enrichedCotensorObj T (Δ[1] : SSet.{u}) E ⟶ enrichedFibrantDiagonalTarget T p :=
  (enrichedFibrantDiagonalData T p).π

/-- `diagramDegreeZeroRestriction T` preserves all `u`-small limits. -/
private instance preservesLimitsOfSize_diagramDegreeZeroRestriction :
    PreservesLimitsOfSize.{u, u} (diagramDegreeZeroRestriction T) where
  preservesLimitsOfShape := fun {J} _ ↦ {
    preservesLimit := fun {K} ↦ {
      preserves := fun {c} hc ↦ by
        let (B : SSet.{u}) : (eCoyoneda SSet.{u} B).IsRightAdjoint :=
          (simplicialEnrichedTensors.tensorParameterAdjunction B).isRightAdjoint
        refine ⟨evaluationJointlyReflectsLimits _ fun x ↦ ?_⟩
        let : Enriched.HasConicalLimitsOfShape J SSet.{u} SSet.{u} := ⟨fun _ ↦ {}⟩
        have _ : PreservesLimitsOfShape J
            (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := OpCat T) (A := SSet.{u})
              (op (ofVertex x.unop))) :=
          EnrichedFunctorCategory.evaluation_preservesLimitsOfShape (op (ofVertex x.unop))
        have eEval : diagramDegreeZeroRestriction T ⋙ (CategoryTheory.evaluation _ _).obj x ≅
            EnrichedFunctorCategory.evaluation (op (ofVertex x.unop)) :=
          NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp; rfl)
        have _ : PreservesLimit K (diagramDegreeZeroRestriction T ⋙
            (CategoryTheory.evaluation _ _).obj x) :=
          preservesLimit_of_natIso K eEval.symm
        exact isLimitOfPreserves
          (diagramDegreeZeroRestriction T ⋙ (CategoryTheory.evaluation _ _).obj x) hc
    }
  }

private theorem monoidalClosed_represents_uncurry_step1 {C : Type*} [Category C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] (X Y K L : C)
    (f : L ⟶ (ihom X).obj ((ihom K).obj Y)) :
    MonoidalClosed.uncurry
      ((f ⊗ₘ MonoidalClosed.curry ((β_ ((ihom K).obj Y) K).hom ≫ (ihom.ev K).app Y)) ≫
        MonoidalClosed.comp X ((ihom K).obj Y) Y) =
      (α_ X L K).inv ≫ ((X ◁ f) ▷ K) ≫ ((ihom.ev X).app ((ihom K).obj Y) ▷ K) ≫
        (((ihom K).obj Y) ◁ MonoidalClosed.curry ((β_ ((ihom K).obj Y) K).hom ≫ (ihom.ev K).app Y)) ≫
        (ihom.ev ((ihom K).obj Y)).app Y := by
  let Z : C := (ihom K).obj Y
  let W : C := (ihom X).obj Z
  let U : C := (ihom Z).obj Y
  let g : K ⟶ U := MonoidalClosed.curry ((β_ Z K).hom ≫ (ihom.ev K).app Y)
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose, tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc]
  calc
    X ◁ (f ▷ K) ≫ X ◁ (W ◁ g) ≫ (α_ X W U).inv ≫ (ihom.ev X).app Z ▷ U ≫ (ihom.ev Z).app Y
      = X ◁ (f ▷ K) ≫ (α_ X W K).inv ≫ ((X ⊗ W) ◁ g) ≫
          (ihom.ev X).app Z ▷ U ≫ (ihom.ev Z).app Y := by
        rw [associator_inv_naturality_right_assoc]
    _ = (α_ X L K).inv ≫ ((X ◁ f) ▷ K) ≫ ((X ⊗ W) ◁ g) ≫
          (ihom.ev X).app Z ▷ U ≫ (ihom.ev Z).app Y := by
        rw [associator_inv_naturality_middle_assoc]
    _ = (α_ X L K).inv ≫ ((X ◁ f) ▷ K) ≫ ((ihom.ev X).app Z ▷ K) ≫
          (Z ◁ g) ≫ (ihom.ev Z).app Y := by
        have hwe : (X ⊗ W) ◁ g ≫ (ihom.ev X).app Z ▷ U = (ihom.ev X).app Z ▷ K ≫ Z ◁ g :=
          whisker_exchange ((ihom.ev X).app Z) g
        rw [← Category.assoc ((X ⊗ W) ◁ g), hwe, Category.assoc]

/-- Abstract monoidal-closed uncurried formula for the cotensor representing map. -/
private theorem monoidalClosed_represents_uncurry {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] (X Y K L : C)
    (f : L ⟶ (ihom X).obj ((ihom K).obj Y)) :
    MonoidalClosed.uncurry
      ((f ⊗ₘ MonoidalClosed.curry ((β_ ((ihom K).obj Y) K).hom ≫ (ihom.ev K).app Y)) ≫
        MonoidalClosed.comp X ((ihom K).obj Y) Y) =
      (α_ X L K).inv ≫ (β_ K (X ⊗ L)).inv ≫
        MonoidalClosed.uncurry (MonoidalClosed.uncurry f) := by
  let Z : C := (ihom K).obj Y
  let g : K ⟶ (ihom Z).obj Y := MonoidalClosed.curry ((β_ Z K).hom ≫ (ihom.ev K).app Y)
  have h2 : (Z ◁ g) ≫ (ihom.ev Z).app Y = (β_ Z K).hom ≫ (ihom.ev K).app Y := by
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have hbraid : (β_ (X ⊗ L) K).hom = (β_ K (X ⊗ L)).inv := by
    rw [← Category.comp_id (β_ (X ⊗ L) K).hom, ← (β_ K (X ⊗ L)).hom_inv_id,
      ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  rw [monoidalClosed_represents_uncurry_step1 X Y K L f]
  calc
    (α_ X L K).inv ≫ ((X ◁ f) ▷ K) ≫ ((ihom.ev X).app Z ▷ K) ≫
          (Z ◁ g) ≫ (ihom.ev Z).app Y
      = (α_ X L K).inv ≫ (MonoidalClosed.uncurry f ▷ K) ≫
          (β_ Z K).hom ≫ (ihom.ev K).app Y := by
        rw [h2, ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq]
    _ = (α_ X L K).inv ≫ (β_ (X ⊗ L) K).hom ≫ (K ◁ MonoidalClosed.uncurry f) ≫
          (ihom.ev K).app Y := by
        rw [BraidedCategory.braiding_naturality_left_assoc]
    _ = (α_ X L K).inv ≫ (β_ K (X ⊗ L)).inv ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry f) := by
        rw [hbraid]
        exact congrArg ((α_ X L K).inv ≫ (β_ K (X ⊗ L)).inv ≫ ·)
          (MonoidalClosed.uncurry_eq (MonoidalClosed.uncurry f)).symm

/-- Uncurried formula for the representing map of `simplicialEnrichedCotensors`. -/
private theorem simplicialEnrichedCotensors_represents_uncurry (X Y K L : SSet.{u})
    (f : L ⟶ (ihom X).obj ((ihom K).obj Y)) :
    MonoidalClosed.uncurry ((f ⊗ₘ simplicialEnrichedCotensors.{u}.counit Y K) ≫
      MonoidalClosed.comp X ((ihom K).obj Y) Y) =
      (α_ X L K).inv ≫ (β_ K (X ⊗ L)).inv ≫
        MonoidalClosed.uncurry (MonoidalClosed.uncurry f) :=
  monoidalClosed_represents_uncurry X Y K L f

private theorem eHomWhiskerLeft_sset_eq_ihom_map {A B C : SSet.{u}} (g : B ⟶ C) :
    eHomWhiskerLeft SSet.{u} A g = (ihom A).map g :=
  MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft (C := SSet.{u}) A g

private theorem eHomWhiskerRight_sset_eq_pre {A B C : SSet.{u}} (g : A ⟶ B) :
    eHomWhiskerRight SSet.{u} g C = (MonoidalClosed.pre g).app C :=
  MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight (C := SSet.{u}) g C

private theorem eHomEquiv_sset_uncurry {X Y : SSet.{u}} (f : X ⟶ Y) :
    MonoidalClosed.uncurry (eHomEquiv SSet.{u} (C := SSet.{u}) f) = (ρ_ X).hom ≫ f := by
  have h1 : eHomEquiv SSet.{u} (C := SSet.{u}) f =
      eId SSet.{u} X ≫ eHomWhiskerLeft SSet.{u} X f := by
    have hcomp := eHomEquiv_comp SSet.{u} (C := SSet.{u}) (𝟙 X) f
    rw [Category.id_comp, eHomEquiv_id] at hcomp
    rw [hcomp, eHomWhiskerLeft, MonoidalCategory.unitors_inv_equal,
      tensorHom_def, rightUnitor_inv_naturality_assoc, Category.assoc]
  rw [h1, eHomWhiskerLeft_sset_eq_ihom_map, MonoidalClosed.uncurry_natural_right]
  have hid : MonoidalClosed.uncurry (eId SSet.{u} X) = (ρ_ X).hom := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩; rfl
  rw [hid]

/-- Uncurried formula for `simplicialEnrichedCotensors.homEquiv`. -/
private theorem simplicialEnrichedCotensors_homEquiv_uncurry (X Y K : SSet.{u})
    (f : X ⟶ (ihom K).obj Y) :
    MonoidalClosed.uncurry (simplicialEnrichedCotensors.{u}.homEquiv Y K (op X) f.op) =
      (β_ X K).hom ≫ MonoidalClosed.uncurry f := by
  have heq : simplicialEnrichedCotensors.{u}.homEquiv Y K (op X) f.op =
      (λ_ K).inv ≫ (eHomEquiv SSet.{u} f ⊗ₘ simplicialEnrichedCotensors.{u}.counit Y K) ≫
        MonoidalClosed.comp X ((ihom K).obj Y) Y := rfl
  rw [heq, MonoidalClosed.uncurry_natural_left, simplicialEnrichedCotensors_represents_uncurry,
    eHomEquiv_sset_uncurry, MonoidalClosed.uncurry_natural_left]
  simp only [← Category.assoc]
  refine congrArg (· ≫ MonoidalClosed.uncurry f) ?_
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨x, k⟩
  rfl

/-- Auxiliary uncurrying of the RHS of `cotensorHomMap` representation. -/
private theorem simplicialEnrichedCotensors_cotensorHomMap_rhs (K : SSet.{u}) {H X Y : SSet.{u}}
    (f : H ⟶ (ihom X).obj Y) :
    MonoidalClosed.uncurry ((β_ K H).inv ≫
      (simplicialEnrichedCotensors.{u}.counit X K ⊗ₘ f) ≫
        MonoidalClosed.comp ((ihom K).obj X) X Y) =
      ((ihom K).obj X ◁ (β_ K H).inv) ≫ (α_ ((ihom K).obj X) K H).inv ≫
        (((β_ ((ihom K).obj X) K).hom ≫ (ihom.ev K).app X) ▷ H) ≫
        (X ◁ f) ≫ (ihom.ev X).app Y := by
  let Z : SSet.{u} := (ihom K).obj X
  let c : K ⟶ (ihom Z).obj X := simplicialEnrichedCotensors.{u}.counit X K
  have hc : (Z ◁ c) ≫ (ihom.ev Z).app X = (β_ Z K).hom ≫ (ihom.ev K).app X := by
    rw [← MonoidalClosed.uncurry_eq]
    exact MonoidalClosed.uncurry_curry _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose,
    tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1
  calc
    Z ◁ (c ▷ H) ≫ Z ◁ ((ihom Z).obj X ◁ f) ≫ (α_ Z ((ihom Z).obj X) ((ihom X).obj Y)).inv ≫
        (ihom.ev Z).app X ▷ (ihom X).obj Y ≫ (ihom.ev X).app Y
      = Z ◁ (c ▷ H) ≫ (α_ Z ((ihom Z).obj X) H).inv ≫ ((Z ⊗ (ihom Z).obj X) ◁ f) ≫
          (ihom.ev Z).app X ▷ (ihom X).obj Y ≫ (ihom.ev X).app Y := by
        rw [associator_inv_naturality_right_assoc]
    _ = (α_ Z K H).inv ≫ ((Z ◁ c) ▷ H) ≫ ((Z ⊗ (ihom Z).obj X) ◁ f) ≫
          (ihom.ev Z).app X ▷ (ihom X).obj Y ≫ (ihom.ev X).app Y := by
        rw [associator_inv_naturality_middle_assoc]
    _ = (α_ Z K H).inv ≫ ((Z ◁ c) ▷ H) ≫ ((ihom.ev Z).app X ▷ H) ≫
          (X ◁ f) ≫ (ihom.ev X).app Y := by
        rw [whisker_exchange_assoc]
        rfl
    _ = (α_ Z K H).inv ≫ (((β_ Z K).hom ≫ (ihom.ev K).app X) ▷ H) ≫
          (X ◁ f) ≫ (ihom.ev X).app Y := by
        rw [← MonoidalCategory.comp_whiskerRight_assoc, hc]

/-- Purely categorical uncurried formula for `cotensorHomMap simplicialEnrichedCotensors K f`. -/
private theorem simplicialEnrichedCotensors_cotensorHomMap_uncurry (K : SSet.{u}) {H X Y : SSet.{u}}
    (f : H ⟶ (ihom X).obj Y) :
    MonoidalClosed.uncurry (MonoidalClosed.uncurry
        (EnrichedFunctorCategory.cotensorHomMap simplicialEnrichedCotensors.{u} K f)) =
      (β_ K (((ihom K).obj X) ⊗ H)).hom ≫ (α_ ((ihom K).obj X) H K).hom ≫
        ((ihom K).obj X ◁ (β_ K H).inv) ≫ (α_ ((ihom K).obj X) K H).inv ≫
        (((β_ ((ihom K).obj X) K).hom ≫ (ihom.ev K).app X) ▷ H) ≫
        (X ◁ f) ≫ (ihom.ev X).app Y := by
  let g := EnrichedFunctorCategory.cotensorHomMap simplicialEnrichedCotensors.{u} K f
  have heq : (g ⊗ₘ simplicialEnrichedCotensors.{u}.counit Y K) ≫
      MonoidalClosed.comp ((ihom K).obj X) ((ihom K).obj Y) Y =
      (β_ K H).inv ≫ (simplicialEnrichedCotensors.{u}.counit X K ⊗ₘ f) ≫
        MonoidalClosed.comp ((ihom K).obj X) X Y :=
    (Equiv.ofBijective _ (simplicialEnrichedCotensors.{u}.represents Y ((ihom K).obj X) K H)).apply_symm_apply _
  have huncurry := congrArg MonoidalClosed.uncurry heq
  rw [simplicialEnrichedCotensors_represents_uncurry,
    simplicialEnrichedCotensors_cotensorHomMap_rhs] at huncurry
  have hcancel : ∀ {A B C D : SSet.{u}} (i₁ : A ≅ B) (i₂ : B ≅ C) (u : A ⟶ D) (v : C ⟶ D),
      i₂.inv ≫ i₁.inv ≫ u = v → u = i₁.hom ≫ i₂.hom ≫ v := by
    intro A B C D i₁ i₂ u v h
    rw [← h, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  exact hcancel (β_ K (((ihom K).obj X) ⊗ H)) (α_ ((ihom K).obj X) H K)
    (MonoidalClosed.uncurry (MonoidalClosed.uncurry g)) _ huncurry

/-- On `SSet`, the parameter action of `simplicialEnrichedCotensors.cotensorBifunctor` is literally
`MonoidalClosed.pre`. -/
private theorem simplicialEnrichedCotensors_map_eq_pre {K L : SSet.{u}} (j : K ⟶ L) (Y : SSet.{u}) :
    ((simplicialEnrichedCotensors.{u}.cotensorBifunctor simplicialEnrichedTensors.{u}).map j.op).app Y =
      (MonoidalClosed.pre j).app Y := by
  apply Quiver.Hom.op_inj
  apply (simplicialEnrichedCotensors.{u}.homEquiv Y K (op ((ihom L).obj Y))).injective
  apply MonoidalClosed.uncurry_injective
  rw [EnrichedCotensors.homEquiv_apply, simplicialEnrichedCotensors_homEquiv_uncurry]
  change MonoidalClosed.uncurry (simplicialEnrichedCotensors.{u}.counit Y K ≫
      eHomWhiskerRight SSet.{u}
        (((simplicialEnrichedCotensors.{u}.cotensorBifunctor simplicialEnrichedTensors.{u}).map j.op).app Y)
        Y) = _
  rw [EnrichedCotensors.counit_cotensorBifunctor_map]
  change MonoidalClosed.uncurry (j ≫ MonoidalClosed.curry ((β_ ((ihom L).obj Y) L).hom ≫
      (ihom.ev L).app Y)) =
    (β_ ((ihom L).obj Y) K).hom ≫ MonoidalClosed.uncurry ((MonoidalClosed.pre j).app Y)
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    ← Category.id_comp ((MonoidalClosed.pre j).app Y), MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_id_eq_ev, BraidedCategory.braiding_naturality_right_assoc]

/-- On `SSet`, the coefficient action of `simplicialEnrichedCotensors.cotensorCoefficient` is
literally `(ihom K).map`. -/
private theorem simplicialEnrichedCotensors_coeff_eq_ihom (K : SSet.{u}) {X Y : SSet.{u}}
    (f : X ⟶ Y) :
    (simplicialEnrichedCotensors.{u}.cotensorCoefficient simplicialEnrichedTensors.{u} K).map f =
      (ihom K).map f := by
  apply Quiver.Hom.op_inj
  apply (simplicialEnrichedCotensors.{u}.homEquiv Y K (op ((ihom K).obj X))).injective
  apply MonoidalClosed.uncurry_injective
  let adj := simplicialEnrichedCotensors.{u}.tensorCotensorAdjunction simplicialEnrichedTensors.{u} K
  have hmap : (simplicialEnrichedCotensors.{u}.cotensorCoefficient simplicialEnrichedTensors.{u} K).map f =
      simplicialEnrichedCotensors.{u}.tensorCotensorHomEquiv simplicialEnrichedTensors.{u} K
        ((ihom K).obj X) Y (adj.counit.app X ≫ f) := by
    rw [← EnrichedCotensors.tensorCotensorAdjunction_homEquiv]
    change (simplicialEnrichedCotensors.{u}.cotensorCoefficient simplicialEnrichedTensors.{u} K).map f =
      adj.homEquiv ((ihom K).obj X) Y (adj.counit.app X ≫ f)
    rw [Adjunction.homEquiv_apply, Functor.map_comp, ← Category.assoc]
    change _ = (adj.unit.app ((simplicialEnrichedCotensors.{u}.cotensorCoefficient
        simplicialEnrichedTensors.{u} K).obj X) ≫
      (simplicialEnrichedCotensors.{u}.cotensorCoefficient
        simplicialEnrichedTensors.{u} K).map (adj.counit.app X)) ≫ _
    rw [adj.right_triangle_components]
    exact (Category.id_comp _).symm
  have hEq : simplicialEnrichedCotensors.{u}.homEquiv Y K (op ((ihom K).obj X))
      ((simplicialEnrichedCotensors.{u}.cotensorCoefficient simplicialEnrichedTensors.{u} K).map f).op =
      simplicialEnrichedTensors.{u}.homEquiv ((ihom K).obj X) K Y (adj.counit.app X ≫ f) := by
    rw [hmap]
    change simplicialEnrichedCotensors.{u}.homEquiv Y K (op ((ihom K).obj X))
      ((simplicialEnrichedCotensors.{u}.homEquiv Y K (op ((ihom K).obj X))).symm _) = _
    exact (simplicialEnrichedCotensors.{u}.homEquiv Y K (op ((ihom K).obj X))).apply_symm_apply _
  have hcounit : simplicialEnrichedTensors.{u}.homEquiv ((ihom K).obj X) K X (adj.counit.app X) =
      simplicialEnrichedCotensors.{u}.counit X K := by
    have h1 : simplicialEnrichedCotensors.{u}.tensorCotensorHomEquiv simplicialEnrichedTensors.{u} K
        ((ihom K).obj X) X (adj.counit.app X) = 𝟙 _ := by
      rw [← EnrichedCotensors.tensorCotensorAdjunction_homEquiv]
      change adj.homEquiv ((ihom K).obj X) X (adj.counit.app X) = 𝟙 _
      rw [Adjunction.homEquiv_apply]
      exact adj.right_triangle_components X
    have h2 := congrArg (fun g ↦ simplicialEnrichedCotensors.{u}.homEquiv X K (op ((ihom K).obj X)) g.op) h1
    change simplicialEnrichedCotensors.{u}.homEquiv X K (op ((ihom K).obj X))
      ((simplicialEnrichedCotensors.{u}.homEquiv X K (op ((ihom K).obj X))).symm _) = _ at h2
    rw [(simplicialEnrichedCotensors.{u}.homEquiv X K (op ((ihom K).obj X))).apply_symm_apply] at h2
    exact h2.trans (simplicialEnrichedCotensors.{u}.homEquiv_id X K)
  rw [hEq, simplicialEnrichedCotensors_homEquiv_uncurry,
    EnrichedTensors.homEquiv_apply, eHomWhiskerLeft_comp, ← Category.assoc,
    ← EnrichedTensors.homEquiv_apply]
  change MonoidalClosed.uncurry (simplicialEnrichedTensors.{u}.homEquiv ((ihom K).obj X) K X
      (adj.counit.app X) ≫ eHomWhiskerLeft SSet.{u} ((ihom K).obj X) f) = _
  rw [hcounit]
  change MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ ((ihom K).obj X) K).hom ≫ (ihom.ev K).app X) ≫
      (ihom ((ihom K).obj X)).map f) =
    (β_ ((ihom K).obj X) K).hom ≫ MonoidalClosed.uncurry ((ihom K).map f)
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    ← Category.id_comp ((ihom K).map f), MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_id_eq_ev, Category.assoc]

/-- Natural isomorphism identifying `(diagramDegreeZeroRestriction T).obj (enrichedCotensorObj K F)`
with `LocalModelStructure.cotensorObj K ((diagramDegreeZeroRestriction T).obj F)`. -/
private def diagramDegreeZeroCotensorIso (K : SSet.{u})
    (F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) :
    (diagramDegreeZeroRestriction T).obj (enrichedCotensorObj T K F) ≅
      LocalModelStructure.cotensorObj K ((diagramDegreeZeroRestriction T).obj F) := by
  refine NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {x y} f ↦ ?_)
  simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry
      (degreeZeroActionMap T ⟨(enrichedCotensorObj T K F).toEnrichedFunctor⟩ f.unop) =
    MonoidalClosed.uncurry (𝟙 _ ≫ (ihom K).map (degreeZeroActionMap T ⟨F.toEnrichedFunctor⟩ f.unop))
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_id_eq_ev]
  have hct := simplicialEnrichedCotensors_cotensorHomMap_uncurry K
    (F.toEnrichedFunctor.map (op (ofVertex x.unop)) (op (ofVertex y.unop)))
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨k, φ⟩
  have hpt := congrArg (fun ψ : (K ⊗ (((ihom K).obj (F.toEnrichedFunctor.obj (op (ofVertex x.unop)))) ⊗
      (op (ofVertex x.unop) ⟶[SSet.{u}] op (ofVertex y.unop)))) ⟶
        F.toEnrichedFunctor.obj (op (ofVertex y.unop)) ↦
      ψ.app n (k, (φ, (ofVertex y.unop ⟶[SSet.{u}] ofVertex x.unop).map
        (SimplexCategory.isTerminalZero.op.to n) f.unop))) hct
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq] at hpt
  exact hpt

/-- Natural isomorphism identifying `(diagramDegreeZeroRestriction T).obj (enrichedFibrantDiagonalTarget p)`
with `LocalModelStructure.fibrantDiagonalTarget ((diagramDegreeZeroRestriction T).map p)`
compatibly with `enrichedFibrantDiagonal p` and `LocalModelStructure.fibrantDiagonal (U p)`. -/
private theorem exists_iso_diagramDegreeZero_fibrantDiagonal
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) :
    let Q := enrichedFibrantDiagonalData T p
    let P := PullbackObjObj.ofHasPullback (diagramCotensorBifunctor (vertexCategory T)ᵒᵖ)
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ((diagramDegreeZeroRestriction T).map p)
    ∃ eTgt : (diagramDegreeZeroRestriction T).obj (enrichedFibrantDiagonalTarget T p) ≅
        LocalModelStructure.fibrantDiagonalTarget ((diagramDegreeZeroRestriction T).map p),
      (diagramDegreeZeroCotensorIso T (Δ[1] : SSet.{u}) E).hom ≫
          LocalModelStructure.fibrantDiagonal ((diagramDegreeZeroRestriction T).map p) =
        (diagramDegreeZeroRestriction T).map (enrichedFibrantDiagonal T p) ≫ eTgt.hom ∧
      eTgt.hom ≫ P.fst =
        (diagramDegreeZeroRestriction T).map Q.fst ≫
          (diagramDegreeZeroCotensorIso T (∂Δ[1] : SSet.{u}) E).hom ∧
      eTgt.hom ≫ P.snd =
        (diagramDegreeZeroRestriction T).map Q.snd ≫
          (diagramDegreeZeroCotensorIso T (Δ[1] : SSet.{u}) B).hom := by
  let Q := enrichedFibrantDiagonalData T p
  let P := PullbackObjObj.ofHasPullback (diagramCotensorBifunctor (vertexCategory T)ᵒᵖ)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ((diagramDegreeZeroRestriction T).map p)
  have hQ_pb := Q.isPullback.map (diagramDegreeZeroRestriction T)
  have hQ_pb' : IsPullback
      ((diagramDegreeZeroRestriction T).map Q.fst ≫ (diagramDegreeZeroCotensorIso T (∂Δ[1] : SSet.{u}) E).hom)
      ((diagramDegreeZeroRestriction T).map Q.snd ≫ (diagramDegreeZeroCotensorIso T (Δ[1] : SSet.{u}) B).hom)
      (((diagramCotensorBifunctor (vertexCategory T)ᵒᵖ).obj (op (∂Δ[1] : SSet.{u}))).map
        ((diagramDegreeZeroRestriction T).map p))
      (((diagramCotensorBifunctor (vertexCategory T)ᵒᵖ).map
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι.op).app ((diagramDegreeZeroRestriction T).obj B)) := by
    refine IsPullback.of_iso hQ_pb (Iso.refl _)
      (diagramDegreeZeroCotensorIso T (∂Δ[1] : SSet.{u}) E)
      (diagramDegreeZeroCotensorIso T (Δ[1] : SSet.{u}) B)
      (diagramDegreeZeroCotensorIso T (∂Δ[1] : SSet.{u}) B)
      (by simp) (by simp) ?_ ?_
    · apply NatTrans.ext; funext x
      simp only [NatTrans.comp_app, diagramDegreeZeroCotensorIso, NatIso.ofComponents_hom_app,
        Iso.refl_hom]
      exact (EnrichedFunctorCategory.diagramCotensors_coefficientMap_component
        simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} p (∂Δ[1] : SSet.{u})
        (op (ofVertex x.unop))).trans (simplicialEnrichedCotensors_coeff_eq_ihom _ _)
    · apply NatTrans.ext; funext x
      simp only [NatTrans.comp_app, diagramDegreeZeroCotensorIso, NatIso.ofComponents_hom_app,
        Iso.refl_hom]
      exact (EnrichedFunctorCategory.diagramCotensors_parameterMap_component
        simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u}
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι B (op (ofVertex x.unop))).trans
        (simplicialEnrichedCotensors_map_eq_pre _ _)
  let eTgt := hQ_pb'.isoIsPullback _ _ P.isPullback
  have heFst : eTgt.hom ≫ P.fst =
      (diagramDegreeZeroRestriction T).map Q.fst ≫
        (diagramDegreeZeroCotensorIso T (∂Δ[1] : SSet.{u}) E).hom :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have heSnd : eTgt.hom ≫ P.snd =
      (diagramDegreeZeroRestriction T).map Q.snd ≫
        (diagramDegreeZeroCotensorIso T (Δ[1] : SSet.{u}) B).hom :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  refine ⟨eTgt, P.isPullback.hom_ext ?_ ?_, heFst, heSnd⟩
  · rw [Category.assoc, P.π_fst, Category.assoc, heFst,
      ← Category.assoc, ← Functor.map_comp, Q.π_fst]
    apply NatTrans.ext; funext x
    simp only [NatTrans.comp_app, diagramDegreeZeroCotensorIso, NatIso.ofComponents_hom_app,
      Iso.refl_hom, Category.id_comp]
    exact ((EnrichedFunctorCategory.diagramCotensors_parameterMap_component
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u}
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι E (op (ofVertex x.unop))).trans
      (simplicialEnrichedCotensors_map_eq_pre _ _)).symm
  · rw [Category.assoc, P.π_snd, Category.assoc, heSnd,
      ← Category.assoc, ← Functor.map_comp, Q.π_snd]
    apply NatTrans.ext; funext x
    simp only [NatTrans.comp_app, diagramDegreeZeroCotensorIso, NatIso.ofComponents_hom_app,
      Iso.refl_hom, Category.id_comp]
    exact ((EnrichedFunctorCategory.diagramCotensors_coefficientMap_component
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} p (Δ[1] : SSet.{u})
      (op (ofVertex x.unop))).trans (simplicialEnrichedCotensors_coeff_eq_ihom _ _)).symm

/-- Symmetric-monoidal coherence reduction for evaluating a `K`-cotensor map along `m : A ⟶ K ⟹ X`. -/
private theorem sset_cotensor_eval_coherence (K A X H : SSet.{u}) (m : A ⟶ (ihom K).obj X) :
    (K ◁ (m ▷ H)) ≫ (β_ K (((ihom K).obj X) ⊗ H)).hom ≫ (α_ ((ihom K).obj X) H K).hom ≫
      (((ihom K).obj X) ◁ (β_ K H).inv) ≫ (α_ ((ihom K).obj X) K H).inv ≫
      (((β_ ((ihom K).obj X) K).hom ≫ (ihom.ev K).app X) ▷ H) =
      (α_ K A H).inv ≫ (MonoidalClosed.uncurry m ▷ H) := by
  have hcoh : (K ◁ (m ▷ H)) ≫ (β_ K (((ihom K).obj X) ⊗ H)).hom ≫
      (α_ ((ihom K).obj X) H K).hom ≫ (((ihom K).obj X) ◁ (β_ K H).inv) ≫
      (α_ ((ihom K).obj X) K H).inv ≫ ((β_ ((ihom K).obj X) K).hom ▷ H) =
      (α_ K A H).inv ≫ ((K ◁ m) ▷ H) := by
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨k, ⟨a, h⟩⟩
    rfl
  calc (K ◁ (m ▷ H)) ≫ (β_ K (((ihom K).obj X) ⊗ H)).hom ≫ (α_ ((ihom K).obj X) H K).hom ≫
        (((ihom K).obj X) ◁ (β_ K H).inv) ≫ (α_ ((ihom K).obj X) K H).inv ≫
        (((β_ ((ihom K).obj X) K).hom ≫ (ihom.ev K).app X) ▷ H)
      = ((K ◁ (m ▷ H)) ≫ (β_ K (((ihom K).obj X) ⊗ H)).hom ≫ (α_ ((ihom K).obj X) H K).hom ≫
        (((ihom K).obj X) ◁ (β_ K H).inv) ≫ (α_ ((ihom K).obj X) K H).inv ≫
        ((β_ ((ihom K).obj X) K).hom ▷ H)) ≫ ((ihom.ev K).app X ▷ H) := by
          rw [MonoidalCategory.comp_whiskerRight]
          simp only [Category.assoc]
    _ = ((α_ K A H).inv ≫ ((K ◁ m) ▷ H)) ≫ ((ihom.ev K).app X ▷ H) :=
          congrArg (· ≫ ((ihom.ev K).app X ▷ H)) hcoh
    _ = (α_ K A H).inv ≫ (MonoidalClosed.uncurry m ▷ H) := by
          rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← MonoidalClosed.uncurry_eq]

/-- Constant-path map `F ⟶ F^{Δ[1]}` in `EnrichedFunctorCategory SSet (OpCat T) SSet`. -/
@[expose] def enrichedConstPathMap
    (F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) :
    F ⟶ enrichedCotensorObj T (Δ[1] : SSet.{u}) F :=
  EnrichedFunctorCategory.homOfOrdinaryComponents
    (fun x ↦ LocalModelStructure.constPathMapSSet (F.toEnrichedFunctor.obj x))
    (fun x y ↦ by
      rw [eHomWhiskerLeft_sset_eq_ihom_map, eHomWhiskerRight_sset_eq_pre]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
        LocalModelStructure.constPathMapSSet, MonoidalClosed.uncurry_curry]
      change (Δ[1] ◁ MonoidalClosed.uncurry (F.toEnrichedFunctor.map x y)) ≫
          snd (Δ[1] : SSet.{u}) (F.toEnrichedFunctor.obj y) =
        (Δ[1] ◁ (LocalModelStructure.constPathMapSSet (F.toEnrichedFunctor.obj x) ▷
          (x ⟶[SSet.{u}] y))) ≫
          MonoidalClosed.uncurry (MonoidalClosed.uncurry
            (EnrichedFunctorCategory.cotensorHomMap simplicialEnrichedCotensors.{u}
              (Δ[1] : SSet.{u}) (F.toEnrichedFunctor.map x y)))
      rw [simplicialEnrichedCotensors_cotensorHomMap_uncurry,
        ← MonoidalClosed.uncurry_eq (F.toEnrichedFunctor.map x y)]
      have hpre := sset_cotensor_eval_coherence (Δ[1] : SSet.{u}) (F.toEnrichedFunctor.obj x)
        (F.toEnrichedFunctor.obj x) (x ⟶[SSet.{u}] y)
        (LocalModelStructure.constPathMapSSet (F.toEnrichedFunctor.obj x))
      have hcur : MonoidalClosed.uncurry
          (LocalModelStructure.constPathMapSSet (F.toEnrichedFunctor.obj x)) =
          snd (Δ[1] : SSet.{u}) (F.toEnrichedFunctor.obj x) :=
        MonoidalClosed.uncurry_curry _
      rw [hcur] at hpre
      have hpre' := congrArg (· ≫ MonoidalClosed.uncurry (F.toEnrichedFunctor.map x y)) hpre
      simp only [Category.assoc] at hpre' ⊢
      rw [hpre']
      have hsnd : (α_ (Δ[1] : SSet.{u}) (F.toEnrichedFunctor.obj x) (x ⟶[SSet.{u}] y)).inv ≫
            (snd (Δ[1] : SSet.{u}) (F.toEnrichedFunctor.obj x) ▷ (x ⟶[SSet.{u}] y)) =
          snd (Δ[1] : SSet.{u}) (F.toEnrichedFunctor.obj x ⊗ (x ⟶[SSet.{u}] y)) := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨t, ⟨v, h⟩⟩; rfl
      rw [← Category.assoc, hsnd]
      apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨t, ⟨v, h⟩⟩; rfl)

@[simp]
theorem component_enrichedConstPathMap
    (F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}) (x : OpCat T) :
    EnrichedFunctorCategory.component (enrichedConstPathMap T F) x =
      LocalModelStructure.constPathMapSSet (F.toEnrichedFunctor.obj x) :=
  EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ x

theorem diagramWeakEquivalences_enrichedConstPathMap
    {F : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hF : objectwiseKanDiagrams T F) :
    EnrichedFunctorCategory.diagramWeakEquivalences (enrichedConstPathMap T F) := by
  intro x
  rw [component_enrichedConstPathMap]
  have h := LocalModelStructure.diagramWeakEquivalences_constPathMap (C := vertexCategory T)
    (X := (diagramDegreeZeroRestriction T).obj F) (fun y ↦ hF (op (ofVertex y.unop)))
  rw [diagramWeakEquivalences_iff] at h
  exact (weakEquivalence_iff _).1 (h (op (toVertex x.unop)))

private theorem enrichedDiagToBoundary_naturality
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) (x y : OpCat T) :
    (pullback p p).toEnrichedFunctor.map x y ≫
      eHomWhiskerLeft SSet.{u} ((pullback p p).toEnrichedFunctor.obj x)
        (CartesianMonoidalCategory.lift
          (EnrichedFunctorCategory.component (pullback.fst p p) y)
          (EnrichedFunctorCategory.component (pullback.snd p p) y) ≫
          LocalModelStructure.pairToBoundaryOneHom (E.toEnrichedFunctor.obj y)) =
    (enrichedCotensorObj T (∂Δ[1] : SSet.{u}) E).toEnrichedFunctor.map x y ≫
      eHomWhiskerRight SSet.{u}
        (CartesianMonoidalCategory.lift
          (EnrichedFunctorCategory.component (pullback.fst p p) x)
          (EnrichedFunctorCategory.component (pullback.snd p p) x) ≫
          LocalModelStructure.pairToBoundaryOneHom (E.toEnrichedFunctor.obj x))
        ((enrichedCotensorObj T (∂Δ[1] : SSet.{u}) E).toEnrichedFunctor.obj y) := by
  rw [eHomWhiskerLeft_sset_eq_ihom_map, eHomWhiskerRight_sset_eq_pre]
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry ((pullback p p).toEnrichedFunctor.map x y ≫
      (ihom ((pullback p p).toEnrichedFunctor.obj x)).map
        (CartesianMonoidalCategory.lift
          (EnrichedFunctorCategory.component (pullback.fst p p) y)
          (EnrichedFunctorCategory.component (pullback.snd p p) y) ≫
          LocalModelStructure.pairToBoundaryOneHom (E.toEnrichedFunctor.obj y))) =
    MonoidalClosed.uncurry (EnrichedFunctorCategory.cotensorHomMap
      simplicialEnrichedCotensors.{u} (∂Δ[1] : SSet.{u}) (E.toEnrichedFunctor.map x y) ≫
      (MonoidalClosed.pre
        (CartesianMonoidalCategory.lift
          (EnrichedFunctorCategory.component (pullback.fst p p) x)
          (EnrichedFunctorCategory.component (pullback.snd p p) x) ≫
          LocalModelStructure.pairToBoundaryOneHom (E.toEnrichedFunctor.obj x))).app
        ((ihom (∂Δ[1] : SSet.{u})).obj (E.toEnrichedFunctor.obj y)))
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, LocalModelStructure.pairToBoundaryOneHom,
    MonoidalClosed.uncurry_curry]
  change ((∂Δ[1] : SSet.{u}) ◁ MonoidalClosed.uncurry ((pullback p p).toEnrichedFunctor.map x y)) ≫
      ((∂Δ[1] : SSet.{u}) ◁ CartesianMonoidalCategory.lift
        (EnrichedFunctorCategory.component (pullback.fst p p) y)
        (EnrichedFunctorCategory.component (pullback.snd p p) y)) ≫ _ =
    ((∂Δ[1] : SSet.{u}) ◁ ((CartesianMonoidalCategory.lift
      (EnrichedFunctorCategory.component (pullback.fst p p) x)
      (EnrichedFunctorCategory.component (pullback.snd p p) x) ≫
      LocalModelStructure.pairToBoundaryOneHom (E.toEnrichedFunctor.obj x)) ▷
      (x ⟶[SSet.{u}] y))) ≫
      MonoidalClosed.uncurry (MonoidalClosed.uncurry
        (EnrichedFunctorCategory.cotensorHomMap simplicialEnrichedCotensors.{u}
          (∂Δ[1] : SSet.{u}) (E.toEnrichedFunctor.map x y)))
  rw [simplicialEnrichedCotensors_cotensorHomMap_uncurry,
    ← MonoidalClosed.uncurry_eq (E.toEnrichedFunctor.map x y)]
  have hpre := sset_cotensor_eval_coherence (∂Δ[1] : SSet.{u})
    ((pullback p p).toEnrichedFunctor.obj x) (E.toEnrichedFunctor.obj x) (x ⟶[SSet.{u}] y)
    (CartesianMonoidalCategory.lift
      (EnrichedFunctorCategory.component (pullback.fst p p) x)
      (EnrichedFunctorCategory.component (pullback.snd p p) x) ≫
      LocalModelStructure.pairToBoundaryOneHom (E.toEnrichedFunctor.obj x))
  have hpre' := congrArg (· ≫ MonoidalClosed.uncurry (E.toEnrichedFunctor.map x y)) hpre
  simp only [Category.assoc] at hpre' ⊢
  rw [hpre', MonoidalClosed.uncurry_natural_left, LocalModelStructure.pairToBoundaryOneHom,
    MonoidalClosed.uncurry_curry]
  have hfst := congrArg MonoidalClosed.uncurry
    (EnrichedFunctorCategory.component_naturality (pullback.fst p p) x y)
  have hsnd := congrArg MonoidalClosed.uncurry
    (EnrichedFunctorCategory.component_naturality (pullback.snd p p) x y)
  rw [eHomWhiskerLeft_sset_eq_ihom_map, eHomWhiskerRight_sset_eq_pre,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app] at hfst hsnd
  apply SSet.hom_ext; intro n; rcases n with ⟨⟨dm⟩⟩
  apply ConcreteCategory.hom_ext; rintro ⟨t, ⟨v, h⟩⟩
  change (if t.1 0 = 0 then
      (EnrichedFunctorCategory.component (pullback.fst p p) y).app (op ⦋dm⦌)
        ((MonoidalClosed.uncurry ((pullback p p).toEnrichedFunctor.map x y)).app (op ⦋dm⦌) (v, h))
    else
      (EnrichedFunctorCategory.component (pullback.snd p p) y).app (op ⦋dm⦌)
        ((MonoidalClosed.uncurry ((pullback p p).toEnrichedFunctor.map x y)).app (op ⦋dm⦌) (v, h))) =
    (MonoidalClosed.uncurry (E.toEnrichedFunctor.map x y)).app (op ⦋dm⦌)
      (if t.1 0 = 0 then (EnrichedFunctorCategory.component (pullback.fst p p) x).app (op ⦋dm⦌) v
       else (EnrichedFunctorCategory.component (pullback.snd p p) x).app (op ⦋dm⦌) v, h)
  by_cases ht : t.1 0 = 0
  · simp only [ht, ↓reduceIte]
    exact congrArg (fun ψ : ((pullback p p).toEnrichedFunctor.obj x ⊗ (x ⟶[SSet.{u}] y)) ⟶
        E.toEnrichedFunctor.obj y ↦ ψ.app (op ⦋dm⦌) (v, h)) hfst
  · simp only [ht, ↓reduceIte]
    exact congrArg (fun ψ : ((pullback p p).toEnrichedFunctor.obj x ⊗ (x ⟶[SSet.{u}] y)) ⟶
        E.toEnrichedFunctor.obj y ↦ ψ.app (op ⦋dm⦌) (v, h)) hsnd

private def enrichedDiagToBoundary
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) :
    pullback p p ⟶ enrichedCotensorObj T (∂Δ[1] : SSet.{u}) E :=
  EnrichedFunctorCategory.homOfOrdinaryComponents
    (fun x ↦ CartesianMonoidalCategory.lift
      (EnrichedFunctorCategory.component (pullback.fst p p) x)
      (EnrichedFunctorCategory.component (pullback.snd p p) x) ≫
      LocalModelStructure.pairToBoundaryOneHom (E.toEnrichedFunctor.obj x))
    (enrichedDiagToBoundary_naturality T p)

/-- Natural comparison `pullback p p ⟶ enrichedFibrantDiagonalTarget T p` in
`EnrichedFunctorCategory SSet (OpCat T) SSet`. -/
def enrichedDiagTargetComp
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) :
    pullback p p ⟶ enrichedFibrantDiagonalTarget T p :=
  let Q := enrichedFibrantDiagonalData T p
  Q.isPullback.lift (enrichedDiagToBoundary T p) (pullback.fst p p ≫ p ≫ enrichedConstPathMap T B) (by
    apply EnrichedFunctorCategory.ordinaryComponent_ext
    intro x
    rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp,
      EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp,
      component_enrichedConstPathMap]
    have hc1 := (EnrichedFunctorCategory.diagramCotensors_coefficientMap_component
      (C := OpCat T) simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} p
      (∂Δ[1] : SSet.{u}) x).trans (simplicialEnrichedCotensors_coeff_eq_ihom _ _)
    have hc2 := (EnrichedFunctorCategory.diagramCotensors_parameterMap_component
      (C := OpCat T) simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u}
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι B x).trans
      (simplicialEnrichedCotensors_map_eq_pre _ _)
    have htoBdy : EnrichedFunctorCategory.component (enrichedDiagToBoundary T p) x =
        CartesianMonoidalCategory.lift
          (EnrichedFunctorCategory.component (pullback.fst p p) x)
          (EnrichedFunctorCategory.component (pullback.snd p p) x) ≫
          LocalModelStructure.pairToBoundaryOneHom (E.toEnrichedFunctor.obj x) :=
      EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ x
    rw [htoBdy]
    change (CartesianMonoidalCategory.lift
        (EnrichedFunctorCategory.component (pullback.fst p p) x)
        (EnrichedFunctorCategory.component (pullback.snd p p) x) ≫
        LocalModelStructure.pairToBoundaryOneHom (E.toEnrichedFunctor.obj x)) ≫
        EnrichedFunctorCategory.component
          (((diagramCotensors (C := OpCat T) simplicialEnrichedCotensors.{u}).cotensorCoefficient
            (diagramTensors (C := OpCat T) simplicialEnrichedTensors.{u}) (∂Δ[1] : SSet.{u})).map p) x =
      (EnrichedFunctorCategory.component (pullback.fst p p) x ≫
        EnrichedFunctorCategory.component p x ≫
        LocalModelStructure.constPathMapSSet (B.toEnrichedFunctor.obj x)) ≫
        EnrichedFunctorCategory.component
          ((((diagramCotensors (C := OpCat T) simplicialEnrichedCotensors.{u}).cotensorBifunctor
            (diagramTensors (C := OpCat T) simplicialEnrichedTensors.{u})).map
              (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι.op).app B) x
    rw [hc1, hc2]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
      LocalModelStructure.pairToBoundaryOneHom, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_natural_left, LocalModelStructure.constPathMapSSet,
      MonoidalClosed.uncurry_curry]
    ext n ⟨t, z⟩
    rcases n with ⟨⟨dn⟩⟩
    change (EnrichedFunctorCategory.component p x).app (op ⦋dn⦌)
        (if t.1 0 = 0 then (EnrichedFunctorCategory.component (pullback.fst p p) x).app (op ⦋dn⦌) z
          else (EnrichedFunctorCategory.component (pullback.snd p p) x).app (op ⦋dn⦌) z) =
      (EnrichedFunctorCategory.component p x).app (op ⦋dn⦌)
        ((EnrichedFunctorCategory.component (pullback.fst p p) x).app (op ⦋dn⦌) z)
    split_ifs
    · rfl
    · have hcond := congrArg (fun φ : pullback p p ⟶ B ↦
          (EnrichedFunctorCategory.component φ x).app (op ⦋dn⦌) z)
        (pullback.condition (f := p) (g := p))
      rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp] at hcond
      exact hcond.symm)

theorem enrichedStrictDiagonal_comp_diagTargetComp
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) :
    pullback.lift (𝟙 E) (𝟙 E) rfl ≫ enrichedDiagTargetComp T p =
      enrichedConstPathMap T E ≫ enrichedFibrantDiagonal T p := by
  let Q := enrichedFibrantDiagonalData T p
  apply Q.isPullback.hom_ext
  · rw [Category.assoc, enrichedDiagTargetComp, Q.isPullback.lift_fst, Category.assoc, Q.π_fst]
    apply EnrichedFunctorCategory.ordinaryComponent_ext; intro x
    rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp,
      enrichedDiagToBoundary, EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      component_enrichedConstPathMap]
    have hc2 := (EnrichedFunctorCategory.diagramCotensors_parameterMap_component
      (C := OpCat T) simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u}
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι E x).trans
      (simplicialEnrichedCotensors_map_eq_pre _ _)
    change (EnrichedFunctorCategory.component (pullback.lift (𝟙 E) (𝟙 E) rfl) x ≫
        CartesianMonoidalCategory.lift
          (EnrichedFunctorCategory.component (pullback.fst p p) x)
          (EnrichedFunctorCategory.component (pullback.snd p p) x) ≫
        LocalModelStructure.pairToBoundaryOneHom (E.toEnrichedFunctor.obj x)) =
      LocalModelStructure.constPathMapSSet (E.toEnrichedFunctor.obj x) ≫
        EnrichedFunctorCategory.component
          ((((diagramCotensors (C := OpCat T) simplicialEnrichedCotensors.{u}).cotensorBifunctor
            (diagramTensors (C := OpCat T) simplicialEnrichedTensors.{u})).map
              (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι.op).app E) x
    rw [hc2]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      LocalModelStructure.pairToBoundaryOneHom, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_pre_app, LocalModelStructure.constPathMapSSet,
      MonoidalClosed.uncurry_curry]
    ext n ⟨t, z⟩
    rcases n with ⟨⟨dn⟩⟩
    change (if t.1 0 = 0 then
        (EnrichedFunctorCategory.component (pullback.fst p p) x).app (op ⦋dn⦌)
          ((EnrichedFunctorCategory.component (pullback.lift (𝟙 E) (𝟙 E) rfl) x).app (op ⦋dn⦌) z)
      else
        (EnrichedFunctorCategory.component (pullback.snd p p) x).app (op ⦋dn⦌)
          ((EnrichedFunctorCategory.component (pullback.lift (𝟙 E) (𝟙 E) rfl) x).app (op ⦋dn⦌) z)) = z
    split_ifs
    · have h := congrArg (fun φ : E ⟶ E ↦ (EnrichedFunctorCategory.component φ x).app (op ⦋dn⦌) z)
        (pullback.lift_fst (f := p) (g := p) (𝟙 E) (𝟙 E) rfl)
      rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id] at h
      exact h
    · have h := congrArg (fun φ : E ⟶ E ↦ (EnrichedFunctorCategory.component φ x).app (op ⦋dn⦌) z)
        (pullback.lift_snd (f := p) (g := p) (𝟙 E) (𝟙 E) rfl)
      rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id] at h
      exact h
  · rw [Category.assoc, enrichedDiagTargetComp, Q.isPullback.lift_snd, Category.assoc, Q.π_snd,
      ← Category.assoc, pullback.lift_fst, Category.id_comp]
    apply EnrichedFunctorCategory.ordinaryComponent_ext; intro x
    rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp,
      component_enrichedConstPathMap, component_enrichedConstPathMap]
    have hc1 := (EnrichedFunctorCategory.diagramCotensors_coefficientMap_component
      (C := OpCat T) simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} p
      (Δ[1] : SSet.{u}) x).trans (simplicialEnrichedCotensors_coeff_eq_ihom _ _)
    change EnrichedFunctorCategory.component p x ≫
        LocalModelStructure.constPathMapSSet (B.toEnrichedFunctor.obj x) =
      LocalModelStructure.constPathMapSSet (E.toEnrichedFunctor.obj x) ≫
        EnrichedFunctorCategory.component
          (((diagramCotensors (C := OpCat T) simplicialEnrichedCotensors.{u}).cotensorCoefficient
            (diagramTensors (C := OpCat T) simplicialEnrichedTensors.{u}) (Δ[1] : SSet.{u})).map p) x
    rw [hc1]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
      LocalModelStructure.constPathMapSSet, LocalModelStructure.constPathMapSSet,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨t, z⟩; rfl

theorem diagramWeakEquivalences_enrichedDiagTargetComp
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hB : objectwiseKanDiagrams T B) {p : E ⟶ B}
    (hp : EnrichedFunctorCategory.projectiveFibrations p) :
    EnrichedFunctorCategory.diagramWeakEquivalences (enrichedDiagTargetComp T p) := by
  obtain ⟨eTgt, _, heFst_nat, heSnd_nat⟩ := exists_iso_diagramDegreeZero_fibrantDiagonal T p
  let Up := (diagramDegreeZeroRestriction T).map p
  have hPb : IsPullback ((diagramDegreeZeroRestriction T).map (pullback.fst p p))
      ((diagramDegreeZeroRestriction T).map (pullback.snd p p)) Up Up :=
    (IsPullback.of_hasPullback p p).map (diagramDegreeZeroRestriction T)
  let ePb : (diagramDegreeZeroRestriction T).obj (pullback p p) ≅ pullback Up Up :=
    hPb.isoPullback
  have hcomp : (diagramDegreeZeroRestriction T).map (enrichedDiagTargetComp T p) ≫ eTgt.hom =
      ePb.hom ≫ LocalModelStructure.diagTargetComp Up := by
    let P := PullbackObjObj.ofHasPullback (diagramCotensorBifunctor (vertexCategory T)ᵒᵖ)
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι Up
    apply P.isPullback.hom_ext
    · rw [Category.assoc, Category.assoc, LocalModelStructure.diagTargetComp, P.isPullback.lift_fst]
      apply NatTrans.ext; funext x
      have heFst : eTgt.hom.app x ≫ P.fst.app x =
          ((diagramDegreeZeroRestriction T).map (enrichedFibrantDiagonalData T p).fst).app x := by
        have h1 := NatTrans.congr_app heFst_nat x
        exact h1.trans (Category.comp_id _)
      rw [NatTrans.comp_app, NatTrans.comp_app, heFst]
      change (EnrichedFunctorCategory.component (enrichedDiagTargetComp T p) (op (ofVertex x.unop)) ≫
          EnrichedFunctorCategory.component (enrichedFibrantDiagonalData T p).fst (op (ofVertex x.unop))) =
        ePb.hom.app x ≫
          (CartesianMonoidalCategory.lift ((pullback.fst Up Up).app x) ((pullback.snd Up Up).app x) ≫
            LocalModelStructure.pairToBoundaryOneHom (E.toEnrichedFunctor.obj (op (ofVertex x.unop))))
      rw [← EnrichedFunctorCategory.component_comp, enrichedDiagTargetComp,
        (enrichedFibrantDiagonalData T p).isPullback.lift_fst,
        enrichedDiagToBoundary, EnrichedFunctorCategory.component_homOfOrdinaryComponents,
        ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst]
        exact (NatTrans.congr_app (hPb.isoPullback_hom_fst) x).symm
      · simp only [Category.assoc, lift_snd]
        exact (NatTrans.congr_app (hPb.isoPullback_hom_snd) x).symm
    · rw [Category.assoc, Category.assoc, LocalModelStructure.diagTargetComp, P.isPullback.lift_snd]
      apply NatTrans.ext; funext x
      have heSnd : eTgt.hom.app x ≫ P.snd.app x =
          ((diagramDegreeZeroRestriction T).map (enrichedFibrantDiagonalData T p).snd).app x := by
        have h1 := NatTrans.congr_app heSnd_nat x
        exact h1.trans (Category.comp_id _)
      rw [NatTrans.comp_app, NatTrans.comp_app, heSnd]
      change (EnrichedFunctorCategory.component (enrichedDiagTargetComp T p) (op (ofVertex x.unop)) ≫
          EnrichedFunctorCategory.component (enrichedFibrantDiagonalData T p).snd (op (ofVertex x.unop))) =
        ePb.hom.app x ≫ (pullback.fst Up Up).app x ≫ Up.app x ≫
          LocalModelStructure.constPathMapSSet (B.toEnrichedFunctor.obj (op (ofVertex x.unop)))
      rw [← EnrichedFunctorCategory.component_comp, enrichedDiagTargetComp,
        (enrichedFibrantDiagonalData T p).isPullback.lift_snd,
        EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp,
        component_enrichedConstPathMap]
      have hfst := NatTrans.congr_app (hPb.isoPullback_hom_fst) x
      rw [← Category.assoc (ePb.hom.app x)]
      exact congrArg (· ≫ Up.app x ≫ LocalModelStructure.constPathMapSSet _) hfst.symm
  have hdiag := LocalModelStructure.diagramWeakEquivalences_diagTargetComp
    (C := vertexCategory T) (p := Up)
    (fun y ↦ hB (op (ofVertex y.unop)))
    (fun y ↦ (SSet.modelCategoryQuillen.fibration_iff _).2 (hp (op (ofVertex y.unop))))
  rw [diagramWeakEquivalences_iff] at hdiag
  intro x
  have hx := hdiag (op (toVertex x.unop))
  have h1 := NatTrans.congr_app hcomp (op (toVertex x.unop))
  have hweq : WeakEquivalence (EnrichedFunctorCategory.component (enrichedDiagTargetComp T p) x ≫
      eTgt.hom.app (op (toVertex x.unop))) := by
    change WeakEquivalence (((diagramDegreeZeroRestriction T).map (enrichedDiagTargetComp T p) ≫
      eTgt.hom).app (op (toVertex x.unop)))
    rw [h1]
    exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u}).comp_mem _ _
      ((weakEquivalences SSet.{u}).of_isIso _) ((weakEquivalence_iff _).1 hx))
  exact (weakEquivalence_iff _).1 ((weakEquivalence_iff _).2
    ((weakEquivalences SSet.{u}).of_postcomp _ _ ((weakEquivalences SSet.{u}).of_isIso _)
      ((weakEquivalence_iff _).1 hweq)))

/-- Evaluation at `x : OpCat T` preserves pullbacks. -/
private theorem eval_preservesPullbacks (x : OpCat T) :
    PreservesLimitsOfShape WalkingCospan
      (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := OpCat T) (A := SSet.{u}) x) := by
  let (Z : SSet.{u}) : (eCoyoneda SSet.{u} Z).IsRightAdjoint :=
    (simplicialEnrichedTensors.tensorParameterAdjunction Z).isRightAdjoint
  let : Enriched.HasConicalLimitsOfShape WalkingCospan SSet.{u} SSet.{u} := ⟨fun _ ↦ {}⟩
  exact EnrichedFunctorCategory.evaluation_preservesLimitsOfShape x

/-- Objectwise-Kan stability for `pullback p p`, `enrichedCotensorObj K E`, and
`enrichedFibrantDiagonalTarget T p`. -/
theorem objectwiseKanDiagrams_pullback_self
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) {p : E ⟶ B}
    (hp : EnrichedFunctorCategory.projectiveFibrations p) :
    objectwiseKanDiagrams T (pullback p p) := by
  intro x
  have _ := eval_preservesPullbacks T x
  have hpb := (IsPullback.of_hasPullback p p).map (EnrichedFunctorCategory.evaluation x)
  have hfib : fibrations SSet.{u} (EnrichedFunctorCategory.component (pullback.fst p p) x) :=
    (fibrations SSet.{u}).of_isPullback hpb.flip (hp x)
  let : Fibration (EnrichedFunctorCategory.component (pullback.fst p p) x) :=
    (fibration_iff _).2 hfib
  let : IsFibrant (E.toEnrichedFunctor.obj x) := (isFibrant_iff_kanComplex_sset _).2 (hE x)
  exact (isFibrant_iff_kanComplex_sset _).1
    (isFibrant_of_fibration (EnrichedFunctorCategory.component (pullback.fst p p) x))

theorem objectwiseKanDiagrams_cotensorObj (K : SSet.{u})
    {E : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) :
    objectwiseKanDiagrams T (enrichedCotensorObj T K E) := by
  intro x
  let : (E.toEnrichedFunctor.obj x).KanComplex := hE x
  let : IsFibrant (E.toEnrichedFunctor.obj x) := (isFibrant_iff_kanComplex_sset _).2 (hE x)
  let Q := PullbackObjObj.ofHasPullback (simplicialEnrichedCotensors.{u}.cotensorBifunctor
    simplicialEnrichedTensors.{u}) (initial.to K) (terminal.from (E.toEnrichedFunctor.obj x))
  have hfib := simplicialEnrichedTensors_isModelCompatible.cotensor_fibration
    simplicialEnrichedCotensors.{u} (initial.to K) (terminal.from (E.toEnrichedFunctor.obj x)) Q
    ((cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance))
    ((fibration_iff _).1 ((isFibrant_iff _).1 inferInstance))
  -- Terminal is preserved by cotensor, so `E(x)^K` is fibrant
  have hterm : IsTerminal Q.pt := by
    refine IsTerminal.ofUniqueHom (fun Z ↦ Q.isPullback.lift
      (MonoidalClosed.curry (CartesianMonoidalCategory.fst _ _ ≫ initial.to _))
      (MonoidalClosed.curry (terminal.from _)) ?_) (fun Z m ↦ Q.isPullback.hom_ext ?_ ?_)
    · apply MonoidalClosed.uncurry_injective; exact terminalIsTerminal.hom_ext _ _
    · apply MonoidalClosed.uncurry_injective
      apply (cancel_epi (β_ Z (⊥_ SSet.{u})).hom).1
      apply MonoidalClosed.curry_injective
      exact initialIsInitial.hom_ext _ _
    · apply MonoidalClosed.uncurry_injective; exact terminalIsTerminal.hom_ext _ _
  let : Fibration Q.π := (fibration_iff _).2 hfib.1
  have hkanTerm : IsFibrant Q.pt := by
    rw [isFibrant_iff, fibration_iff]
    exact (fibrations SSet.{u}).of_isIso (hterm.uniqueUpToIso terminalIsTerminal).hom
  exact (isFibrant_iff_kanComplex_sset _).1 (isFibrant_of_fibration Q.π)

theorem objectwiseKanDiagrams_fibrantDiagonalTarget
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B)
    {p : E ⟶ B} (_hp : EnrichedFunctorCategory.projectiveFibrations p) :
    objectwiseKanDiagrams T (enrichedFibrantDiagonalTarget T p) := by
  intro x
  have _ := eval_preservesPullbacks T x
  have hpb := (enrichedFibrantDiagonalData T p).isPullback.map (EnrichedFunctorCategory.evaluation x)
  have hfib_b : fibrations SSet.{u}
      ((((simplicialEnrichedCotensors.{u}.cotensorBifunctor simplicialEnrichedTensors.{u}).map
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι.op).app (B.toEnrichedFunctor.obj x))) := by
    let : IsFibrant (B.toEnrichedFunctor.obj x) := (isFibrant_iff_kanComplex_sset _).2 (hB x)
    let Qb := PullbackObjObj.ofHasPullback (simplicialEnrichedCotensors.{u}.cotensorBifunctor
      simplicialEnrichedTensors.{u}) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
      (terminal.from (B.toEnrichedFunctor.obj x))
    have hQb := (simplicialEnrichedTensors_isModelCompatible.cotensor_fibration
      simplicialEnrichedCotensors.{u} (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
      (terminal.from (B.toEnrichedFunctor.obj x)) Qb
      ((cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance))
      ((fibration_iff _).1 ((isFibrant_iff _).1 inferInstance))).1
    have hiso : IsIso Qb.fst := by
      have hterm1 : IsTerminal ((ihom (∂Δ[1] : SSet.{u})).obj (⊤_ SSet.{u})) :=
        IsTerminal.ofUniqueHom (fun Z ↦ MonoidalClosed.curry (terminal.from _))
          (fun Z m ↦ MonoidalClosed.uncurry_injective (terminalIsTerminal.hom_ext _ _))
      have hterm2 : IsTerminal ((ihom (Δ[1] : SSet.{u})).obj (⊤_ SSet.{u})) :=
        IsTerminal.ofUniqueHom (fun Z ↦ MonoidalClosed.curry (terminal.from _))
          (fun Z m ↦ MonoidalClosed.uncurry_injective (terminalIsTerminal.hom_ext _ _))
      have : IsIso (((simplicialEnrichedCotensors.{u}.cotensorBifunctor
          simplicialEnrichedTensors.{u}).map
          (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι.op).app (⊤_ SSet.{u})) := by
        have heq : (((simplicialEnrichedCotensors.{u}.cotensorBifunctor
            simplicialEnrichedTensors.{u}).map
            (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι.op).app (⊤_ SSet.{u})) =
            (hterm2.uniqueUpToIso hterm1).hom := hterm1.hom_ext _ _
        rw [heq]; infer_instance
      exact (MorphismProperty.isomorphisms SSet.{u}).of_isPullback Qb.isPullback.flip
        (by change IsIso _; infer_instance)
    rw [← Qb.π_fst]
    exact (fibrations SSet.{u}).comp_mem _ _ hQb ((fibrations SSet.{u}).of_isIso _)
  have hfib_rhs : fibrations SSet.{u}
      ((EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := OpCat T) (A := SSet.{u}) x).map
        ((((diagramCotensors (C := OpCat T) simplicialEnrichedCotensors.{u}).cotensorBifunctor
          (diagramTensors (C := OpCat T) simplicialEnrichedTensors.{u})).map
            (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι.op).app B)) := by
    have hcomp := EnrichedFunctorCategory.diagramCotensors_parameterMap_component
      (C := OpCat T) simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u}
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι B x
    change fibrations SSet.{u} (EnrichedFunctorCategory.component
      ((((diagramCotensors (C := OpCat T) simplicialEnrichedCotensors.{u}).cotensorBifunctor
        (diagramTensors (C := OpCat T) simplicialEnrichedTensors.{u})).map
          (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι.op).app B) x)
    rw [hcomp]
    exact hfib_b
  have hfib_fst : fibrations SSet.{u}
      (EnrichedFunctorCategory.component (enrichedFibrantDiagonalData T p).fst x) :=
    (fibrations SSet.{u}).of_isPullback hpb.flip hfib_rhs
  let : Fibration (EnrichedFunctorCategory.component (enrichedFibrantDiagonalData T p).fst x) :=
    (fibration_iff _).2 hfib_fst
  let : IsFibrant (((((diagramCotensors (C := OpCat T) simplicialEnrichedCotensors.{u}).cotensorBifunctor
      (diagramTensors (C := OpCat T) simplicialEnrichedTensors.{u})).obj
        (op (∂Δ[1] : SSet.{u}))).obj E).toEnrichedFunctor.obj x) :=
    (isFibrant_iff_kanComplex_sset _).2 (objectwiseKanDiagrams_cotensorObj T (∂Δ[1] : SSet.{u}) hE x)
  exact (isFibrant_iff_kanComplex_sset _).1
    (isFibrant_of_fibration (EnrichedFunctorCategory.component (enrichedFibrantDiagonalData T p).fst x))

theorem projectiveFibrations_enrichedFibrantDiagonal
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p) :
    EnrichedFunctorCategory.projectiveFibrations (enrichedFibrantDiagonal T p) := by
  let := M.model
  have h := EnrichedFunctorCategory.diagramCotensors_fibration_projective
    (C := OpCat T) simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u}
    simplicialEnrichedTensors_isModelCompatible M.fibrations_eq M.weakEquivalences_eq
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p (enrichedFibrantDiagonalData T p)
    ((cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance))
    (M.fibrations_eq ▸ hp)
  exact M.fibrations_eq ▸ h.1

private theorem strictLiftSieve_le_of_commSq
    {C : Type u} [SmallCategory C] {A B QE QP : Cᵒᵖ ⥤ SSet.{u}}
    {p₁ : QE ⟶ QP} {p₂ : A ⟶ B} {qE : QE ⟶ A} {qP : QP ⟶ B}
    (hcomm : qE ≫ p₂ = p₁ ≫ qP) {k : ℕ} {x : C}
    {u : (∂Δ[k] : SSet.{u}) ⟶ A.obj (op x)} {v : (Δ[k] : SSet.{u}) ⟶ B.obj (op x)}
    {u' : (∂Δ[k] : SSet.{u}) ⟶ QE.obj (op x)} {v' : (Δ[k] : SSet.{u}) ⟶ QP.obj (op x)}
    (hu : u' ≫ qE.app (op x) = u) (hv : v' ≫ qP.app (op x) = v) :
    strictLiftSieve p₁ u' v' ≤ strictLiftSieve p₂ u v := by
  intro y f ⟨l, hl₁, hl₂⟩
  refine ⟨l ≫ qE.app (op y), ?_, ?_⟩
  · have hnatE := qE.naturality f.op
    rw [← Category.assoc, hl₁, Category.assoc, hnatE, ← Category.assoc, hu]
  · have hnat := congrArg (fun η : QE ⟶ B ↦ η.app (op y)) hcomm
    have hnatP := qP.naturality f.op
    rw [Category.assoc, ← NatTrans.comp_app, hnat, NatTrans.comp_app, ← Category.assoc, hl₂,
      Category.assoc, hnatP, ← Category.assoc, hv]

private theorem functor_map_commSq {C D : Type*} [Category C] [Category D] (U : C ⥤ D)
    {a b c d : C} (f₁ : a ⟶ b) (g₁ : b ⟶ d) (f₂ : a ⟶ c) (g₂ : c ⟶ d)
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) : U.map f₁ ≫ U.map g₁ = U.map f₂ ≫ U.map g₂ := by
  rw [← U.map_comp, h, U.map_comp]

private theorem lift_pullback_boundary_square
    {A B Pb QE QP : SSet.{u}}
    {δ : A ⟶ B} {qP : QP ⟶ B} {f₁ : Pb ⟶ A} {f₂ : Pb ⟶ QP} {r : QE ⟶ Pb}
    (hpb : IsPullback f₁ f₂ δ qP)
    (hqP : trivialFibrations SSet.{u} qP)
    (hr : trivialFibrations SSet.{u} r)
    (k : ℕ) (u : (∂Δ[k] : SSet.{u}) ⟶ A) (v : (Δ[k] : SSet.{u}) ⟶ B)
    (hsq : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v = u ≫ δ) :
    ∃ (u' : (∂Δ[k] : SSet.{u}) ⟶ QE) (v' : (Δ[k] : SSet.{u}) ⟶ QP),
      u' ≫ (r ≫ f₁) = u ∧ v' ≫ qP = v ∧
      (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v' = u' ≫ (r ≫ f₂) := by
  have hlp_qP : HasLiftingProperty (initial.to (Δ[k] : SSet.{u})) qP :=
    (cofibrations_rlp SSet.{u} ▸ hqP) _
      ((cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance))
  let sqV : CommSq (initial.to _) (initial.to (Δ[k] : SSet.{u})) qP v :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let v' : (Δ[k] : SSet.{u}) ⟶ QP := sqV.lift
  have hv' : v' ≫ qP = v := sqV.fac_right
  have hw : u ≫ δ = ((∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v') ≫ qP := by
    rw [Category.assoc, hv', hsq]
  let u_mid : (∂Δ[k] : SSet.{u}) ⟶ Pb := hpb.lift u _ hw
  have hlp_r : HasLiftingProperty (initial.to (∂Δ[k] : SSet.{u})) r :=
    (cofibrations_rlp SSet.{u} ▸ hr) _
      ((cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance))
  let sqU : CommSq (initial.to _) (initial.to (∂Δ[k] : SSet.{u})) r u_mid :=
    ⟨initialIsInitial.hom_ext _ _⟩
  refine ⟨sqU.lift, v', ?_, hv', ?_⟩
  · rw [← Category.assoc, sqU.fac_right]; exact hpb.lift_fst u _ hw
  · rw [← Category.assoc, sqU.fac_right]; exact (hpb.lift_snd u _ hw).symm

private theorem exists_lifted_boundary_square_bifibrantDiagonalReplacement
    {A B QE QP : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (δ : A ⟶ B) (qP : QP ⟶ B) (r : QE ⟶ pullback δ qP)
    (hqP_x : ∀ x : OpCat T, trivialFibrations SSet.{u} (EnrichedFunctorCategory.component qP x))
    (hr_x : ∀ x : OpCat T, trivialFibrations SSet.{u} (EnrichedFunctorCategory.component r x))
    (k : ℕ) (x : vertexCategory T)
    (u : (∂Δ[k] : SSet.{u}) ⟶ A.toEnrichedFunctor.obj (op (ofVertex x) : OpCat T))
    (v : (Δ[k] : SSet.{u}) ⟶ B.toEnrichedFunctor.obj (op (ofVertex x) : OpCat T))
    (hsq : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v =
      u ≫ EnrichedFunctorCategory.component δ (op (ofVertex x) : OpCat T)) :
    ∃ (u' : (∂Δ[k] : SSet.{u}) ⟶ QE.toEnrichedFunctor.obj (op (ofVertex x) : OpCat T))
      (v' : (Δ[k] : SSet.{u}) ⟶ QP.toEnrichedFunctor.obj (op (ofVertex x) : OpCat T)),
      u' ≫ EnrichedFunctorCategory.component (r ≫ pullback.fst δ qP) (op (ofVertex x) : OpCat T) = u ∧
      v' ≫ EnrichedFunctorCategory.component qP (op (ofVertex x) : OpCat T) = v ∧
      (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v' =
        u' ≫ EnrichedFunctorCategory.component (r ≫ pullback.snd δ qP) (op (ofVertex x) : OpCat T) := by
  have _ := eval_preservesPullbacks T (op (ofVertex x) : OpCat T)
  have hpb_x := (IsPullback.of_hasPullback δ qP).map
    (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := OpCat T) (A := SSet.{u})
      (op (ofVertex x) : OpCat T))
  obtain ⟨u', v', h1, h2, h3⟩ := lift_pullback_boundary_square hpb_x
    (hqP_x (op (ofVertex x) : OpCat T)) (hr_x (op (ofVertex x) : OpCat T)) k u v hsq
  refine ⟨u', v', ?_, h2, ?_⟩
  · rw [EnrichedFunctorCategory.component_comp]; exact h1
  · rw [EnrichedFunctorCategory.component_comp]; exact h3

/-- Step 5 helper for `exists_bifibrantDiagonalReplacement`: fixed-dimension strict-lift transfer
along a pullback-replacement factorization `qE = r ≫ pullback.fst δ qP`, `p_diag = r ≫ pullback.snd δ qP`. -/
private theorem transfer_strictLiftSieve_bifibrantDiagonalReplacement
    {A B QE QP : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (δ : A ⟶ B) (qP : QP ⟶ B) (r : QE ⟶ pullback δ qP)
    (hqP_x : ∀ x : OpCat T, trivialFibrations SSet.{u} (EnrichedFunctorCategory.component qP x))
    (hr_x : ∀ x : OpCat T, trivialFibrations SSet.{u} (EnrichedFunctorCategory.component r x))
    (k : ℕ) (x : vertexCategory T)
    (u : (∂Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj A).obj (op x))
    (v : (Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj B).obj (op x))
    (hsq : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v =
      u ≫ ((diagramDegreeZeroRestriction T).map δ).app (op x)) :
    ∃ (u' : (∂Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj QE).obj (op x))
      (v' : (Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj QP).obj (op x)),
      (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v' =
        u' ≫ ((diagramDegreeZeroRestriction T).map (r ≫ pullback.snd δ qP)).app (op x) ∧
      strictLiftSieve ((diagramDegreeZeroRestriction T).map (r ≫ pullback.snd δ qP)) u' v' ≤
        strictLiftSieve ((diagramDegreeZeroRestriction T).map δ) u v := by
  obtain ⟨u', v', hu'_qE, hv', hsq'⟩ :=
    exists_lifted_boundary_square_bifibrantDiagonalReplacement T δ qP r hqP_x hr_x k x u v hsq
  have hcomm : (r ≫ pullback.fst δ qP) ≫ δ = (r ≫ pullback.snd δ qP) ≫ qP := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hcommU : (diagramDegreeZeroRestriction T).map (r ≫ pullback.fst δ qP) ≫
      (diagramDegreeZeroRestriction T).map δ =
    (diagramDegreeZeroRestriction T).map (r ≫ pullback.snd δ qP) ≫
      (diagramDegreeZeroRestriction T).map qP :=
    functor_map_commSq (diagramDegreeZeroRestriction T) _ _ _ _ hcomm
  exact ⟨u', v', hsq', strictLiftSieve_le_of_commSq hcommU hu'_qE hv'⟩

/-- **5-step projective bifibrant replacement of `enrichedFibrantDiagonal T p`**: for any projective
fibration `p : E ⟶ B` between objectwise-Kan strict diagrams, there exists a projective fibration
`p_diag : QE ⟶ QP` between projectively bifibrant diagrams fitting into a commutative square
`qE ≫ enrichedFibrantDiagonal T p = p_diag ≫ qP` whose horizontal maps are trivial projective
fibrations, with an explicit factorization `qE = r ≫ qE'` through `pullback δ qP` for dimension-by-dimension
strict lifting transfer. -/
theorem exists_bifibrantDiagonalReplacement
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p) :
    letI := M.model
    ∃ (QE QP : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})
      (_ : IsCofibrant QE) (_ : IsFibrant QE)
      (_ : IsCofibrant QP) (_ : IsFibrant QP)
      (p_diag : QE ⟶ QP)
      (qE : QE ⟶ enrichedCotensorObj T (Δ[1] : SSet.{u}) E)
      (qP : QP ⟶ enrichedFibrantDiagonalTarget T p),
      EnrichedFunctorCategory.projectiveFibrations p_diag ∧
      EnrichedFunctorCategory.diagramWeakEquivalences qE ∧
      EnrichedFunctorCategory.diagramWeakEquivalences qP ∧
      qE ≫ enrichedFibrantDiagonal T p = p_diag ≫ qP ∧
      (∀ (k : ℕ) (x : vertexCategory T)
        (u : (∂Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj (enrichedCotensorObj T (Δ[1] : SSet.{u}) E)).obj (op x))
        (v : (Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj (enrichedFibrantDiagonalTarget T p)).obj (op x)),
        (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v =
          u ≫ ((diagramDegreeZeroRestriction T).map (enrichedFibrantDiagonal T p)).app (op x) →
        ∃ (u' : (∂Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj QE).obj (op x))
          (v' : (Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj QP).obj (op x)),
          (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v' =
            u' ≫ ((diagramDegreeZeroRestriction T).map p_diag).app (op x) ∧
          strictLiftSieve ((diagramDegreeZeroRestriction T).map p_diag) u' v' ≤
            strictLiftSieve ((diagramDegreeZeroRestriction T).map (enrichedFibrantDiagonal T p)) u v) := by
  let := M.model
  let δ := enrichedFibrantDiagonal T p
  have hδ_fib : EnrichedFunctorCategory.projectiveFibrations δ :=
    projectiveFibrations_enrichedFibrantDiagonal T M hp
  have hP_kan : objectwiseKanDiagrams T (enrichedFibrantDiagonalTarget T p) :=
    objectwiseKanDiagrams_fibrantDiagonalTarget T hE hB hp
  have hP_fib : IsFibrant (enrichedFibrantDiagonalTarget T p) := by
    rw [isFibrant_iff, fibration_iff, M.fibrations_eq]
    intro x
    let : IsFibrant ((enrichedFibrantDiagonalTarget T p).toEnrichedFunctor.obj x) :=
      (isFibrant_iff_kanComplex_sset _).2 (hP_kan x)
    have hterm : IsTerminal ((⊤_ (EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u})).toEnrichedFunctor.obj x) := by
      let (Z : SSet.{u}) : (eCoyoneda SSet.{u} Z).IsRightAdjoint :=
        (simplicialEnrichedTensors.tensorParameterAdjunction Z).isRightAdjoint
      let : Enriched.HasConicalLimitsOfShape (Discrete PEmpty.{1}) SSet.{u} SSet.{u} := ⟨fun _ ↦ {}⟩
      have _ : PreservesLimitsOfShape (Discrete PEmpty.{1})
          (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := OpCat T) (A := SSet.{u}) x) :=
        EnrichedFunctorCategory.evaluation_preservesLimitsOfShape x
      exact terminalIsTerminal.isTerminalObj (EnrichedFunctorCategory.evaluation x) _
    have heq : EnrichedFunctorCategory.component (terminal.from (enrichedFibrantDiagonalTarget T p)) x =
        terminal.from _ ≫ (terminalIsTerminal.uniqueUpToIso hterm).hom := hterm.hom_ext _ _
    rw [heq]
    exact (fibrations SSet.{u}).comp_mem _ _
      ((fibration_iff _).1 ((isFibrant_iff _).1 inferInstance)) ((fibrations SSet.{u}).of_isIso _)
  -- Step 1: Cofibrant replacement `qP : QP ⟶ P` (trivial projective fibration)
  let dP := factorizationData (cofibrations _) (trivialFibrations _)
    (initial.to (enrichedFibrantDiagonalTarget T p))
  let QP := dP.Z
  let qP : QP ⟶ enrichedFibrantDiagonalTarget T p := dP.p
  have hcQP : IsCofibrant QP := by
    rw [isCofibrant_iff, cofibration_iff]
    have : initial.to QP = dP.i := initialIsInitial.hom_ext _ _
    rw [this]; exact dP.hi
  have hqP_tf : trivialFibrations _ qP := dP.hp
  have hfQP : IsFibrant QP := by
    let : Fibration qP := (fibration_iff _).2 hqP_tf.1
    exact isFibrant_of_fibration qP
  -- Step 2: Pull back `δ` along `qP` to get `δ' : E' ⟶ QP` and `qE' : E' ⟶ E^{Δ[1]}`
  let E' := pullback δ qP
  let qE' : E' ⟶ enrichedCotensorObj T (Δ[1] : SSet.{u}) E := pullback.fst δ qP
  let δ' : E' ⟶ QP := pullback.snd δ qP
  have hδ'_fib : EnrichedFunctorCategory.projectiveFibrations δ' := by
    intro x
    have _ := eval_preservesPullbacks T x
    have hpb := (IsPullback.of_hasPullback δ qP).map (EnrichedFunctorCategory.evaluation x)
    exact (fibrations SSet.{u}).of_isPullback hpb (hδ_fib x)
  have hqE'_tf : trivialFibrations _ qE' := by
    refine ⟨M.fibrations_eq ▸ fun x ↦ ?_, M.weakEquivalences_eq ▸ fun x ↦ ?_⟩
    · have _ := eval_preservesPullbacks T x
      have hpb := (IsPullback.of_hasPullback δ qP).map (EnrichedFunctorCategory.evaluation x)
      exact (fibrations SSet.{u}).of_isPullback hpb.flip ((M.fibrations_eq ▸ hqP_tf.1) x)
    · have _ := eval_preservesPullbacks T x
      have hpb := (IsPullback.of_hasPullback δ qP).map (EnrichedFunctorCategory.evaluation x)
      have htriv_x : trivialFibrations SSet.{u} (EnrichedFunctorCategory.component qP x) :=
        ⟨(M.fibrations_eq ▸ hqP_tf.1) x, (M.weakEquivalences_eq ▸ hqP_tf.2) x⟩
      have hpb_triv : trivialFibrations SSet.{u} (EnrichedFunctorCategory.component qE' x) :=
        (trivialFibrations SSet.{u}).of_isPullback hpb.flip htriv_x
      exact hpb_triv.2
  -- Step 3: Cofibrant replacement `r : QE ⟶ E'` (trivial projective fibration)
  let dE := factorizationData (cofibrations _) (trivialFibrations _) (initial.to E')
  let QE := dE.Z
  let r : QE ⟶ E' := dE.p
  have hcQE : IsCofibrant QE := by
    rw [isCofibrant_iff, cofibration_iff]
    have : initial.to QE = dE.i := initialIsInitial.hom_ext _ _
    rw [this]; exact dE.hi
  have hr_tf : trivialFibrations _ r := dE.hp
  -- Step 4: Set `p_diag := r ≫ δ'` and `qE := r ≫ qE'`
  let p_diag : QE ⟶ QP := r ≫ δ'
  let qE : QE ⟶ enrichedCotensorObj T (Δ[1] : SSet.{u}) E := r ≫ qE'
  have hp_diag_fib : EnrichedFunctorCategory.projectiveFibrations p_diag := fun x ↦ by
    rw [EnrichedFunctorCategory.component_comp]
    exact (fibrations SSet.{u}).comp_mem _ _ ((M.fibrations_eq ▸ hr_tf.1) x) (hδ'_fib x)
  have hfQE : IsFibrant QE := by
    let : Fibration p_diag := (fibration_iff _).2 (M.fibrations_eq ▸ hp_diag_fib)
    exact isFibrant_of_fibration p_diag
  have hqE_weq : EnrichedFunctorCategory.diagramWeakEquivalences qE :=
    M.weakEquivalences_eq ▸ ((weakEquivalences _).comp_mem _ _ hr_tf.2 hqE'_tf.2)
  have hqP_weq : EnrichedFunctorCategory.diagramWeakEquivalences qP :=
    M.weakEquivalences_eq ▸ hqP_tf.2
  have hsq_comm : qE ≫ δ = p_diag ≫ qP := by
    dsimp only [qE, p_diag, qE', δ']
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  refine ⟨QE, QP, hcQE, hfQE, hcQP, hfQP, p_diag, qE, qP,
    hp_diag_fib, hqE_weq, hqP_weq, hsq_comm, fun k x u v hsq ↦
      transfer_strictLiftSieve_bifibrantDiagonalReplacement T δ qP r
        (fun z ↦ ⟨(M.fibrations_eq ▸ hqP_tf.1) z, hqP_weq z⟩)
        (fun z ↦ ⟨(M.fibrations_eq ▸ hr_tf.1) z, (M.weakEquivalences_eq ▸ hr_tf.2) z⟩)
        k x u v hsq⟩

/-! #### Strict diagonal cone in `objectwiseKanDiagrams T` and diagonal representation in `Shv(N(T))` -/

private def strictEnrichedSquare
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) :
    SquarePoset.{u} ⥤ EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u} :=
  squarePosetDiagram (ComposableArrows.mk₁ (ComposableArrows.homMk₁ (pullback.fst p p) p
    (pullback.condition (f := p) (g := p)).symm :
      ComposableArrows.mk₁ (pullback.snd p p) ⟶ ComposableArrows.mk₁ p))

private theorem strictEnrichedSquare_map_10_10
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B)
    (h : (⟨(1, 0)⟩ : SquarePoset.{u}) ≤ ⟨(1, 0)⟩) :
    (strictEnrichedSquare T p).map (homOfLE h) = 𝟙 E :=
  (strictEnrichedSquare T p).map_id _

private theorem strictEnrichedSquare_map_01_01
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B)
    (h : (⟨(0, 1)⟩ : SquarePoset.{u}) ≤ ⟨(0, 1)⟩) :
    (strictEnrichedSquare T p).map (homOfLE h) = 𝟙 E :=
  (strictEnrichedSquare T p).map_id _

private theorem strictEnrichedSquare_map_11_11
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B)
    (h : (⟨(1, 1)⟩ : SquarePoset.{u}) ≤ ⟨(1, 1)⟩) :
    (strictEnrichedSquare T p).map (homOfLE h) = 𝟙 B :=
  (strictEnrichedSquare T p).map_id _

private theorem strictEnrichedSquare_map_10_11
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B)
    (h : (⟨(1, 0)⟩ : SquarePoset.{u}) ≤ ⟨(1, 1)⟩) :
    (strictEnrichedSquare T p).map (homOfLE h) = p := by
  simp [strictEnrichedSquare, squarePosetDiagram]

private theorem strictEnrichedSquare_map_01_11
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B)
    (h : (⟨(0, 1)⟩ : SquarePoset.{u}) ≤ ⟨(1, 1)⟩) :
    (strictEnrichedSquare T p).map (homOfLE h) = p := by
  simp [strictEnrichedSquare, squarePosetDiagram]

private def diagEnrichedFunctorObj
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B)
    (x : LocalModelStructure.DiagPoset.{u}) :
    EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u} :=
  match x with
  | Join.left ⟨0⟩ => E
  | Join.left ⟨1⟩ => pullback p p
  | Join.right c => (strictEnrichedSquare T p).obj ⟨c.down.val⟩

private def diagEnrichedFunctorMap
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B)
    {x y : LocalModelStructure.DiagPoset.{u}} (f : x ⟶ y) :
    diagEnrichedFunctorObj T p x ⟶ diagEnrichedFunctorObj T p y :=
  match x, y, f with
  | Join.left ⟨0⟩, Join.left ⟨0⟩, _ => 𝟙 E
  | Join.left ⟨1⟩, Join.left ⟨1⟩, _ => 𝟙 (pullback p p)
  | Join.left ⟨0⟩, Join.left ⟨1⟩, _ => pullback.lift (𝟙 E) (𝟙 E) rfl
  | Join.left ⟨1⟩, Join.left ⟨0⟩, ⟨h⟩ =>
      absurd (ULift.up_le.{u, 0}.1 (leOfHom h)) (by decide)
  | Join.left ⟨0⟩, Join.right ⟨⟨(1, 0), _⟩⟩, _ => 𝟙 E
  | Join.left ⟨0⟩, Join.right ⟨⟨(0, 1), _⟩⟩, _ => 𝟙 E
  | Join.left ⟨0⟩, Join.right ⟨⟨(1, 1), _⟩⟩, _ => p
  | Join.left ⟨0⟩, Join.right ⟨⟨(0, 0), h⟩⟩, _ => absurd rfl h
  | Join.left ⟨1⟩, Join.right ⟨⟨(1, 0), _⟩⟩, _ => pullback.fst p p
  | Join.left ⟨1⟩, Join.right ⟨⟨(0, 1), _⟩⟩, _ => pullback.snd p p
  | Join.left ⟨1⟩, Join.right ⟨⟨(1, 1), _⟩⟩, _ => pullback.fst p p ≫ p
  | Join.left ⟨1⟩, Join.right ⟨⟨(0, 0), h⟩⟩, _ => absurd rfl h
  | Join.right c₁, Join.right c₂, ⟨h⟩ =>
      (strictEnrichedSquare T p).map
        (homOfLE (ULift.up_le.{u, 0}.2 (ULift.up_le.{u, 0}.1 (leOfHom h))))
  | Join.right _, Join.left _, f => PEmpty.elim f

private theorem diagEnrichedFunctorMap_comp_lrr
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B)
    (kx : ULift.{u} (Fin 2)) (cy cz : CospanPoset.{u})
    (f : (Join.left kx : LocalModelStructure.DiagPoset.{u}) ⟶ Join.right cy)
    (g : (Join.right cy : LocalModelStructure.DiagPoset.{u}) ⟶ Join.right cz) :
    diagEnrichedFunctorMap T p (f ≫ g) =
      diagEnrichedFunctorMap T p f ≫ diagEnrichedFunctorMap T p g := by
  obtain ⟨⟨kx, hkx⟩⟩ := kx
  obtain ⟨⟨⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩, hy⟩⟩ := cy
  obtain ⟨⟨⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩, hz⟩⟩ := cz
  rcases g with ⟨hg⟩
  have hg' : (⟨y₁, hy₁⟩ : Fin 2) ≤ ⟨z₁, hz₁⟩ ∧ (⟨y₂, hy₂⟩ : Fin 2) ≤ ⟨z₂, hz₂⟩ :=
    ULift.up_le.1 (leOfHom (X := CospanPoset.{u}) hg)
  have h1 : y₁ ≤ z₁ := hg'.1
  have h2 : y₂ ≤ z₂ := hg'.2
  match kx, y₁, y₂, z₁, z₂ with
  | _, 0, 0, _, _ => exact absurd rfl hy
  | _, _, _, 0, 0 => exact absurd rfl hz
  | 0, 1, 0, 1, 0 =>
    dsimp only [diagEnrichedFunctorMap]
    rw [strictEnrichedSquare_map_10_10]
    exact (Category.comp_id _).symm
  | 0, 0, 1, 0, 1 =>
    dsimp only [diagEnrichedFunctorMap]
    rw [strictEnrichedSquare_map_01_01]
    exact (Category.comp_id _).symm
  | 0, 1, 1, 1, 1 =>
    dsimp only [diagEnrichedFunctorMap]
    rw [strictEnrichedSquare_map_11_11]
    exact (Category.comp_id _).symm
  | 0, 1, 0, 1, 1 =>
    dsimp only [diagEnrichedFunctorMap]
    rw [strictEnrichedSquare_map_10_11]
    exact (Category.id_comp _).symm
  | 0, 0, 1, 1, 1 =>
    dsimp only [diagEnrichedFunctorMap]
    rw [strictEnrichedSquare_map_01_11]
    exact (Category.id_comp _).symm
  | 1, 1, 0, 1, 0 =>
    dsimp only [diagEnrichedFunctorMap]
    rw [strictEnrichedSquare_map_10_10]
    exact (Category.comp_id _).symm
  | 1, 0, 1, 0, 1 =>
    dsimp only [diagEnrichedFunctorMap]
    rw [strictEnrichedSquare_map_01_01]
    exact (Category.comp_id _).symm
  | 1, 1, 1, 1, 1 =>
    dsimp only [diagEnrichedFunctorMap]
    rw [strictEnrichedSquare_map_11_11]
    exact (Category.comp_id _).symm
  | 1, 1, 0, 1, 1 =>
    dsimp only [diagEnrichedFunctorMap]
    rw [strictEnrichedSquare_map_10_11]
  | 1, 0, 1, 1, 1 =>
    dsimp only [diagEnrichedFunctorMap]
    rw [strictEnrichedSquare_map_01_11]
    exact pullback.condition (f := p) (g := p)
  | _, 1, 0, 0, 1 => omega
  | _, 0, 1, 1, 0 => omega
  | _, 1, 1, 1, 0 => omega
  | _, 1, 1, 0, 1 => omega
  | _ + 2, _, _, _, _ => omega
  | _, _ + 2, _, _, _ => omega
  | _, _, _ + 2, _, _ => omega
  | _, _, _, _ + 2, _ => omega
  | _, _, _, _, _ + 2 => omega

private def diagEnrichedFunctor
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) :
    LocalModelStructure.DiagPoset.{u} ⥤ EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u} where
  obj := diagEnrichedFunctorObj T p
  map := diagEnrichedFunctorMap T p
  map_id x := by
    cases x with
    | left k => obtain ⟨k⟩ := k; fin_cases k <;> rfl
    | right c => exact (strictEnrichedSquare T p).map_id ⟨c.down.val⟩
  map_comp {x y z} f g := by
    cases x with
    | left kx =>
      cases y with
      | left ky =>
        obtain ⟨kx⟩ := kx; obtain ⟨ky⟩ := ky
        cases z with
        | left kz =>
          obtain ⟨kz⟩ := kz
          have hf' := ULift.up_le.1 (leOfHom (X := ULift.{u} (Fin 2)) f.down)
          have hg' := ULift.up_le.1 (leOfHom (X := ULift.{u} (Fin 2)) g.down)
          fin_cases kx <;> fin_cases ky <;> fin_cases kz
          all_goals
            dsimp only [diagEnrichedFunctorMap]
            first
            | exact absurd hf' (by decide)
            | exact absurd hg' (by decide)
            | exact (Category.id_comp _).symm
            | exact (Category.comp_id _).symm
        | right cz =>
          obtain ⟨⟨⟨z₁, z₂⟩, hz⟩⟩ := cz
          have hf' := ULift.up_le.1 (leOfHom (X := ULift.{u} (Fin 2)) f.down)
          fin_cases kx <;> fin_cases ky <;> fin_cases z₁ <;> fin_cases z₂
          all_goals
            dsimp only [diagEnrichedFunctorMap]
            first
            | exact absurd rfl hz
            | exact absurd hf' (by decide)
            | exact (Category.id_comp _).symm
            | exact (pullback.lift_fst _ _ _).symm
            | exact (pullback.lift_snd _ _ _).symm
            | exact (by
                change p = pullback.lift (𝟙 E) (𝟙 E) rfl ≫ pullback.fst p p ≫ p
                rw [pullback.lift_fst_assoc, Category.id_comp])
      | right cy =>
        cases z with
        | left _ => exact PEmpty.elim g
        | right cz => exact diagEnrichedFunctorMap_comp_lrr T p kx cy cz f g
    | right cx =>
      cases y with
      | left _ => exact PEmpty.elim f
      | right cy =>
        cases z with
        | left _ => exact PEmpty.elim g
        | right cz => exact (strictEnrichedSquare T p).map_comp _ _

private theorem diagEnrichedFunctor_kan
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p)
    (x : LocalModelStructure.DiagPoset.{u}) :
    objectwiseKanDiagrams T ((diagEnrichedFunctor T p).obj x) := by
  cases x with
  | left k =>
    obtain ⟨k⟩ := k; fin_cases k
    · exact hE
    · exact objectwiseKanDiagrams_pullback_self T hE hp
  | right c =>
    obtain ⟨⟨⟨a₁, a₂⟩, ha⟩⟩ := c
    fin_cases a₁ <;> fin_cases a₂
    · exact absurd rfl ha
    · exact hE
    · exact hE
    · exact hB

private theorem diagIncl0_comp_diagEnrichedFunctor
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) :
    LocalModelStructure.diagIncl0.{u} ⋙ diagEnrichedFunctor T p =
      LocalModelStructure.arrProj.{u} ⋙ arrStrictFunctor T p := by
  have hobj : ∀ x, (LocalModelStructure.diagIncl0.{u} ⋙ diagEnrichedFunctor T p).obj x =
      (LocalModelStructure.arrProj.{u} ⋙ arrStrictFunctor T p).obj x := by
    intro x
    cases x with
    | left _ => rfl
    | right c =>
      obtain ⟨⟨⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩⟩, ha⟩⟩ := c
      match a₁, a₂ with
      | 0, 0 => exact absurd rfl ha
      | 1, 0 => rfl
      | 0, 1 => rfl
      | 1, 1 => rfl
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  refine CategoryTheory.Functor.ext hobj (fun x y f ↦ ?_)
  cases x with
  | left _ =>
    cases y with
    | left _ =>
      change 𝟙 E = eqToHom rfl ≫ 𝟙 E ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.comp_id]
    | right c =>
      obtain ⟨⟨⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩, hb⟩⟩ := c
      match b₁, b₂ with
      | 0, 0 => exact absurd rfl hb
      | 1, 0 =>
        change 𝟙 E = eqToHom rfl ≫ 𝟙 E ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.comp_id]
      | 0, 1 =>
        change 𝟙 E = eqToHom rfl ≫ 𝟙 E ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.comp_id]
      | 1, 1 =>
        change p = eqToHom rfl ≫ p ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  | right cx =>
    cases y with
    | left _ => exact PEmpty.elim f
    | right cy =>
      rcases f with ⟨hf⟩
      obtain ⟨⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩, ha⟩⟩ := cx
      obtain ⟨⟨⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩, hb⟩⟩ := cy
      have hf' : (⟨a₁, ha₁⟩ : Fin 2) ≤ ⟨b₁, hb₁⟩ ∧ (⟨a₂, ha₂⟩ : Fin 2) ≤ ⟨b₂, hb₂⟩ :=
        leOfHom hf
      have h1 : a₁ ≤ b₁ := hf'.1
      have h2 : a₂ ≤ b₂ := hf'.2
      match a₁, a₂, b₁, b₂ with
      | 0, 0, _, _ => exact absurd rfl ha
      | _, _, 0, 0 => exact absurd rfl hb
      | 1, 0, 1, 0 =>
        simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact (strictEnrichedSquare T p).map_id ⟨(1, 0)⟩
      | 0, 1, 0, 1 =>
        simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact (strictEnrichedSquare T p).map_id ⟨(0, 1)⟩
      | 1, 1, 1, 1 =>
        simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact (strictEnrichedSquare T p).map_id ⟨(1, 1)⟩
      | 1, 0, 1, 1 =>
        simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact strictEnrichedSquare_map_10_11 T p (ULift.up_le.2 ⟨le_refl (1 : Fin 2), by decide⟩)
      | 0, 1, 1, 1 =>
        simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact strictEnrichedSquare_map_01_11 T p (ULift.up_le.2 ⟨by decide, le_refl (1 : Fin 2)⟩)
      | 1, 0, 0, 1 => omega
      | 0, 1, 1, 0 => omega
      | 1, 1, 1, 0 => omega
      | 1, 1, 0, 1 => omega
      | _ + 2, _, _, _ => omega
      | _, _ + 2, _, _ => omega
      | _, _, _ + 2, _ => omega
      | _, _, _, _ + 2 => omega

private theorem diagIncl1_comp_eval_enriched
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}} (p : E ⟶ B) (t : T)
    (w : EnrichedFunctorCategory.component (pullback.fst p p) (op t) ≫
        EnrichedFunctorCategory.component p (op t) =
      EnrichedFunctorCategory.component (pullback.snd p p) (op t) ≫
        EnrichedFunctorCategory.component p (op t)) :
    LocalModelStructure.diagIncl1.{u} ⋙
        (diagEnrichedFunctor T p ⋙ EnrichedFunctorCategory.evaluation (op t)) =
      LocalModelStructure.joinCospanToSquare ⋙
        strictSquareDiagram
          (EnrichedFunctorCategory.component (pullback.fst p p) (op t))
          (EnrichedFunctorCategory.component (pullback.snd p p) (op t))
          (EnrichedFunctorCategory.component p (op t))
          (EnrichedFunctorCategory.component p (op t)) w := by
  have hobj : ∀ x,
      (LocalModelStructure.diagIncl1.{u} ⋙
        (diagEnrichedFunctor T p ⋙ EnrichedFunctorCategory.evaluation (op t))).obj x =
      (LocalModelStructure.joinCospanToSquare ⋙
        strictSquareDiagram
          (EnrichedFunctorCategory.component (pullback.fst p p) (op t))
          (EnrichedFunctorCategory.component (pullback.snd p p) (op t))
          (EnrichedFunctorCategory.component p (op t))
          (EnrichedFunctorCategory.component p (op t)) w).obj x := by
    intro x
    cases x with
    | left _ => rfl
    | right c =>
      obtain ⟨⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩, ha⟩⟩ := c
      match a₁, a₂ with
      | 0, 0 => exact absurd rfl ha
      | 1, 0 => rfl
      | 0, 1 => rfl
      | 1, 1 => rfl
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  refine CategoryTheory.Functor.ext hobj (fun x y f ↦ ?_)
  cases x with
  | left _ =>
    cases y with
    | left _ =>
      simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (EnrichedFunctorCategory.evaluation (op t)).map_id _
    | right c =>
      obtain ⟨⟨⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩, hb⟩⟩ := c
      match b₁, b₂ with
      | 0, 0 => exact absurd rfl hb
      | 1, 0 =>
        change EnrichedFunctorCategory.component (pullback.fst p p) (op t) =
          eqToHom rfl ≫ EnrichedFunctorCategory.component (pullback.fst p p) (op t) ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      | 0, 1 =>
        change EnrichedFunctorCategory.component (pullback.snd p p) (op t) =
          eqToHom rfl ≫ EnrichedFunctorCategory.component (pullback.snd p p) (op t) ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      | 1, 1 =>
        change EnrichedFunctorCategory.component (pullback.fst p p ≫ p) (op t) =
          eqToHom rfl ≫ (EnrichedFunctorCategory.component (pullback.fst p p) (op t) ≫
            EnrichedFunctorCategory.component p (op t)) ≫ eqToHom rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
          EnrichedFunctorCategory.component_comp]
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  | right cx =>
    cases y with
    | left _ => exact PEmpty.elim f
    | right cy =>
      rcases f with ⟨hf⟩
      obtain ⟨⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩, ha⟩⟩ := cx
      obtain ⟨⟨⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩, hb⟩⟩ := cy
      have hf' : (⟨a₁, ha₁⟩ : Fin 2) ≤ ⟨b₁, hb₁⟩ ∧ (⟨a₂, ha₂⟩ : Fin 2) ≤ ⟨b₂, hb₂⟩ :=
        leOfHom hf
      have h1 : a₁ ≤ b₁ := hf'.1
      have h2 : a₂ ≤ b₂ := hf'.2
      match a₁, a₂, b₁, b₂ with
      | 0, 0, _, _ => exact absurd rfl ha
      | _, _, 0, 0 => exact absurd rfl hb
      | 1, 0, 1, 0 =>
        simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact (strictEnrichedSquare T p ⋙ EnrichedFunctorCategory.evaluation (op t)).map_id ⟨(1, 0)⟩
      | 0, 1, 0, 1 =>
        simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact (strictEnrichedSquare T p ⋙ EnrichedFunctorCategory.evaluation (op t)).map_id ⟨(0, 1)⟩
      | 1, 1, 1, 1 =>
        simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact (strictEnrichedSquare T p ⋙ EnrichedFunctorCategory.evaluation (op t)).map_id ⟨(1, 1)⟩
      | 1, 0, 1, 1 =>
        simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg ((EnrichedFunctorCategory.evaluation (op t)).map)
          (strictEnrichedSquare_map_10_11 T p (ULift.up_le.2 ⟨le_refl (1 : Fin 2), by decide⟩))
      | 0, 1, 1, 1 =>
        simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg ((EnrichedFunctorCategory.evaluation (op t)).map)
          (strictEnrichedSquare_map_01_11 T p (ULift.up_le.2 ⟨by decide, le_refl (1 : Fin 2)⟩))
      | 1, 0, 0, 1 => omega
      | 0, 1, 1, 0 => omega
      | 1, 1, 1, 0 => omega
      | 1, 1, 0, 1 => omega
      | _ + 2, _, _, _ => omega
      | _, _ + 2, _, _ => omega
      | _, _, _ + 2, _ => omega
      | _, _, _, _ + 2 => omega

/-- Helper 1 for `exists_strictDiagonal_cone_enriched`: constant-cone morphism witness `hκ`. -/
private theorem strictDiagonalCone_isConstantConeMorphism
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p)
    (κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const (edgeTarget (strictObjectwiseKanArrow T hE hB p ≫
        objectwiseKanComparison T)) : (Δ[0] : SSet.{u + 1}) ⟶
        presheaves (simplicialNerveFunctor.obj T)))
    (hκ_diag : overcategoryJoinDiagram _ κ =
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫
        LocalModelStructure.diagChart.{u} ≫
        strictObjectwiseKanNerve T (diagEnrichedFunctor T p) (diagEnrichedFunctor_kan T hE hB hp) ≫
        objectwiseKanComparison T) :
    IsConstantConeMorphism
      (overcategoryVertex (edgeOfMap (strictObjectwiseKanArrow T hE hB p ≫
        objectwiseKanComparison T)))
      (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ) κ := by
  let θ := objectwiseKanComparison T
  let s_p := strictObjectwiseKanArrow T hE hB p
  let D := diagEnrichedFunctor T p
  let hD := diagEnrichedFunctor_kan T hE hB hp
  refine ⟨?_, rfl⟩
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  change overcategoryJoinDiagram _ _ = overcategoryJoinDiagram _ _
  have hlhs : overcategoryJoinDiagram _
      (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ) =
      (joinAssoc Δ[0] twoPoints Δ[0]).hom ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (simplicialJoin twoPoints Δ[0])) ≫
          LocalModelStructure.diagChart.{u} ≫ strictObjectwiseKanNerve T D hD ≫ θ := by
    rw [overcategoryJoinDiagram_comp, hκ_diag, ← Category.assoc, joinAssoc_naturality_left,
      Category.assoc]
  have hrhs : overcategoryJoinDiagram _
      (SSet.const (overcategoryVertex (edgeOfMap (s_p ≫ θ))) :
        simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ _) =
      simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso 0 0).hom ≫ s_p ≫ θ :=
    LocalModelStructure.overcategoryJoinDiagram_const_edgeOfMap (s_p ≫ θ)
      (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints)
  have hmL : (joinAssoc (Δ[0] : SSet.{u + 1}) twoPoints (Δ[0] : SSet.{u + 1})).hom ≫
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (simplicialJoin twoPoints Δ[0])) ≫
        LocalModelStructure.diagChart.{u} ≫ strictObjectwiseKanNerve T D hD ≫ θ =
      LocalModelStructure.diagMapL.{u} ≫
        strictObjectwiseKanNerve T (arrStrictFunctor T p) (arrStrictFunctor_kan T hE hB p) ≫ θ := by
    rw [← Category.assoc (simplicialJoinBifunctor.map _), LocalModelStructure.diagChart_step0]
    simp only [Category.assoc]
    rw [strictObjectwiseKanNerve_restrict_assoc]
    have hD0' : strictObjectwiseKanNerve T (LocalModelStructure.diagIncl0.{u} ⋙ D)
        (fun a ↦ hD (LocalModelStructure.diagIncl0.obj a)) =
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap LocalModelStructure.arrProj.{u}) ≫
          strictObjectwiseKanNerve T (arrStrictFunctor T p) (arrStrictFunctor_kan T hE hB p) :=
      (strictObjectwiseKanNerve_congr T _ _ _ _ (diagIncl0_comp_diagEnrichedFunctor T p)).trans
        (strictObjectwiseKanNerve_restrict T LocalModelStructure.arrProj.{u}
          (arrStrictFunctor T p) (arrStrictFunctor_kan T hE hB p)).symm
    rw [hD0']
    dsimp only [LocalModelStructure.diagMapL]
    have hnerve : LocalModelStructure.diagDownJoinNerve.{u} ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap LocalModelStructure.arrProj.{u}) =
        { app := fun _ ↦ TypeCat.ofHom fun σ ↦
            ULift.up (σ ⋙ (LocalModelStructure.diagDownJoin ⋙ LocalModelStructure.arrProj.{u}))
          naturality := fun _ _ _ ↦ rfl } := by
      ext ⟨⟨n⟩⟩ σ
      apply ULift.ext
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    simp only [Category.assoc]
    rw [← Category.assoc LocalModelStructure.diagDownJoinNerve.{u}, hnerve]
  rw [hlhs, hrhs, hmL, LocalModelStructure.diagMapL_eq_diagMapR]
  dsimp only [LocalModelStructure.diagMapR]
  simp only [Category.assoc]
  rw [← Category.assoc LocalModelStructure.uliftFin2NerveLift.{u},
    uliftFin2NerveLift_comp_strictObjectwiseKanNerve T hE hB p]

private theorem diagDownJoinNerve_comp_joinCospanToSquare :
    LocalModelStructure.diagDownJoinNerve.{u} ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap LocalModelStructure.joinCospanToSquare) =
      joinCospanNerveIsoSquare.hom ≫ squareNerveLift := by
  ext ⟨⟨n⟩⟩ σ
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change LocalModelStructure.joinCospanToSquare.obj (LocalModelStructure.diagDownJoin.obj (σ.obj k)) =
    ((joinCospanNerveIsoSquare.hom.app (op ⦋n⦌) σ ⋙ squarePosetDown).obj k)
  refine Eq.trans ?_
    (congrArg squarePosetDown.obj (joinCospanNerveIsoSquare_hom_app_obj σ k)).symm
  cases σ.obj k <;> rfl

/-- Helper 2a for `exists_strictDiagonal_cone_enriched`: ambient cone evaluation at vertex `t`. -/
private theorem strictDiagonalCone_ambientCone_eval
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p)
    (κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const (edgeTarget (strictObjectwiseKanArrow T hE hB p ≫
        objectwiseKanComparison T)) : (Δ[0] : SSet.{u + 1}) ⟶
        presheaves (simplicialNerveFunctor.obj T)))
    (hκ_diag : overcategoryJoinDiagram _ κ =
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫
        LocalModelStructure.diagChart.{u} ≫
        strictObjectwiseKanNerve T (diagEnrichedFunctor T p) (diagEnrichedFunctor_kan T hE hB hp) ≫
        objectwiseKanComparison T)
    (t : T)
    [(E.toEnrichedFunctor.obj (op t)).KanComplex]
    [(B.toEnrichedFunctor.obj (op t)).KanComplex]
    [((pullback p p).toEnrichedFunctor.obj (op t)).KanComplex]
    (hpb_t : IsPullback (EnrichedFunctorCategory.component (pullback.fst p p) (op t))
      (EnrichedFunctorCategory.component (pullback.snd p p) (op t))
      (EnrichedFunctorCategory.component p (op t))
      (EnrichedFunctorCategory.component p (op t))) :
    overcategoryAmbientCone _
        (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ) ≫
        evalAtVertex (printedYonedaEvaluationVertex (nerveVertex T t)) spaces.{u} =
      simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ LocalModelStructure.twoPointsJoinPointIsoHorn22.hom) ≫
        horn22LeftConeIsoSquare.hom ≫
        strictKanSquareNerve
          (EnrichedFunctorCategory.component (pullback.fst p p) (op t))
          (EnrichedFunctorCategory.component (pullback.snd p p) (op t))
          (EnrichedFunctorCategory.component p (op t))
          (EnrichedFunctorCategory.component p (op t)) hpb_t.w := by
  let θ := objectwiseKanComparison T
  let D := diagEnrichedFunctor T p
  let hD := diagEnrichedFunctor_kan T hE hB hp
  let ev_t := EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := OpCat T) (A := SSet.{u})
    (op t : OpCat T)
  let f1 := EnrichedFunctorCategory.component (pullback.fst p p) (op t)
  let f2 := EnrichedFunctorCategory.component (pullback.snd p p) (op t)
  let fp := EnrichedFunctorCategory.component p (op t)
  have h1 : overcategoryAmbientCone _
      (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ) =
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (simplicialJoin twoPoints Δ[0])) ≫
        LocalModelStructure.diagChart.{u} ≫ strictObjectwiseKanNerve T D hD ≫ θ := by
    rw [overcategoryAmbientCone, overcategoryJoinDiagram_comp, hκ_diag,
      ← Category.assoc _ (joinAssoc Δ[1] twoPoints Δ[0]).hom,
      joinAssoc_naturality_left, Category.assoc, Iso.inv_hom_id_assoc]
  rw [h1, Category.assoc]
  have hev_amb : (LocalModelStructure.diagChart.{u} ≫ strictObjectwiseKanNerve T D hD ≫ θ) ≫
        evalAtVertex (printedYonedaEvaluationVertex (nerveVertex T t)) spaces.{u} =
      LocalModelStructure.diagChart.{u} ≫
        strictKanDiagramNerve (D ⋙ ev_t) (fun a ↦ hD a (op t)) := by
    rw [Category.assoc, Category.assoc]
    congr 1
    exact strictObjectwiseKanNerve_comp_objectwiseKanComparison_evalAtVertex T D hD t
  rw [hev_amb, ← Category.assoc (simplicialJoinBifunctor.map _), LocalModelStructure.diagChart_step1,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    strictKanDiagramNerve_restrict, strictKanSquareNerve_eq]
  have hsq : horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
      simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.hom ×ₘ horn22IsoNerveCospan.hom) ≫
      (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
      joinCospanNerveIsoSquare.hom := by
    dsimp only [horn22LeftConeIsoSquare]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rfl
  rw [← Category.assoc (horn22LeftConeIsoSquare.hom), hsq, Category.assoc, Category.assoc]
  have hD1' : strictKanDiagramNerve
      (LocalModelStructure.diagIncl1.{u} ⋙ (D ⋙ ev_t))
      (fun a ↦ hD (LocalModelStructure.diagIncl1.obj a) (op t)) =
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap LocalModelStructure.joinCospanToSquare) ≫
        strictKanDiagramNerve (strictSquareDiagram f1 f2 fp fp hpb_t.w)
          (strictSquareDiagram_kanComplex f1 f2 fp fp hpb_t.w) :=
    (LocalModelStructure.strictKanDiagramNerve_congr _ _
      (diagIncl1_comp_eval_enriched T p t hpb_t.w)).trans
      (strictKanDiagramNerve_restrict LocalModelStructure.joinCospanToSquare
        (strictSquareDiagram f1 f2 fp fp hpb_t.w)
        (strictSquareDiagram_kanComplex f1 f2 fp fp hpb_t.w)).symm
  rw [hD1', ← Category.assoc LocalModelStructure.diagDownJoinNerve.{u},
    diagDownJoinNerve_comp_joinCospanToSquare.{u}, Category.assoc]

/-- Helper 2 for `exists_strictDiagonal_cone_enriched`: limit-cone witness `hlim`. -/
private theorem strictDiagonalCone_isLimit
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p)
    (κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const (edgeTarget (strictObjectwiseKanArrow T hE hB p ≫
        objectwiseKanComparison T)) : (Δ[0] : SSet.{u + 1}) ⟶
        presheaves (simplicialNerveFunctor.obj T)))
    (hκ_diag : overcategoryJoinDiagram _ κ =
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫
        LocalModelStructure.diagChart.{u} ≫
        strictObjectwiseKanNerve T (diagEnrichedFunctor T p) (diagEnrichedFunctor_kan T hE hB hp) ≫
        objectwiseKanComparison T) :
    IsLimitDiagram (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ) := by
  rw [isLimitDiagram_overcategory_iff]
  refine (@RelativeHomotopyBoundary.isLimitDiagram_functorSpaces_iff _ _
    (SSet.finite_of_iso LocalModelStructure.twoPointsJoinPointIsoHorn22.symm) _).2 fun v ↦ ?_
  rcases v with ⟨v'⟩
  obtain ⟨v₀, rfl⟩ := SSet.opObjEquiv.symm.surjective v'
  obtain ⟨t, rfl⟩ := exists_nerveVertex T v₀
  have _ := eval_preservesPullbacks T (op t : OpCat T)
  let : (E.toEnrichedFunctor.obj (op t)).KanComplex := hE (op t)
  let : (B.toEnrichedFunctor.obj (op t)).KanComplex := hB (op t)
  let : ((pullback p p).toEnrichedFunctor.obj (op t)).KanComplex :=
    objectwiseKanDiagrams_pullback_self T hE hp (op t)
  let : Fibration (EnrichedFunctorCategory.component p (op t)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (hp (op t))
  let ev_t := EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := OpCat T) (A := SSet.{u})
    (op t : OpCat T)
  have hpb_t : IsPullback (EnrichedFunctorCategory.component (pullback.fst p p) (op t))
      (EnrichedFunctorCategory.component (pullback.snd p p) (op t))
      (EnrichedFunctorCategory.component p (op t))
      (EnrichedFunctorCategory.component p (op t)) :=
    (IsPullback.of_hasPullback p p).map ev_t
  let S_pb := strictKanSquareNerve
    (EnrichedFunctorCategory.component (pullback.fst p p) (op t))
    (EnrichedFunctorCategory.component (pullback.snd p p) (op t))
    (EnrichedFunctorCategory.component p (op t))
    (EnrichedFunctorCategory.component p (op t)) hpb_t.w
  have hS_lim : IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ S_pb) :=
    isPullbackSquare_strictKanSquareNerve _ _ _ _ hpb_t
  have hcone_eq := strictDiagonalCone_ambientCone_eval T hE hB hp κ hκ_diag t hpb_t
  rw [show ULift.up (opObjEquiv.symm (nerveVertex T t)) =
    printedYonedaEvaluationVertex (nerveVertex T t) from rfl, hcone_eq]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (SSet.opFunctor.map LocalModelStructure.twoPointsJoinPointIsoHorn22.hom))
    (horn22LeftConeIsoSquare.hom ≫ S_pb)).1 hS_lim

/-- Helper 3a for `exists_strictDiagonal_cone_enriched`: nerve restriction to the left edge. -/
private theorem strictDiagonalCone_apex_nerve
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p) :
    LocalModelStructure.stdOneIsoNerveULiftFin2.hom ≫
      nerveMap (Join.inclLeft (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}) ≫
      LocalModelStructure.diagPosetNerveLift ≫
      strictObjectwiseKanNerve T (diagEnrichedFunctor T p) (diagEnrichedFunctor_kan T hE hB hp) =
    LocalModelStructure.uliftFin2NerveLift.{u} ≫
      strictObjectwiseKanNerve T
        (arrStrictFunctor T (pullback.lift (f := p) (g := p) (𝟙 E) (𝟙 E) rfl))
        (arrStrictFunctor_kan T hE (objectwiseKanDiagrams_pullback_self T hE hp)
          (pullback.lift (f := p) (g := p) (𝟙 E) (𝟙 E) rfl)) := by
  let D := diagEnrichedFunctor T p
  let hD := diagEnrichedFunctor_kan T hE hB hp
  let δ_p : E ⟶ pullback p p := pullback.lift (𝟙 E) (𝟙 E) rfl
  have hD_left : (Join.inclLeft (ULift.{u} (Fin 2)) CospanPoset.{u} :
        ULift.{u} (Fin 2) ⥤ LocalModelStructure.DiagPoset.{u}) ⋙ D =
      arrStrictFunctor T δ_p := by
    refine CategoryTheory.Functor.ext (fun k ↦ by obtain ⟨k⟩ := k; fin_cases k <;> rfl)
      (fun a b f ↦ ?_)
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
    have hf' := ULift.up_le.{u, 0}.1 (leOfHom f)
    fin_cases a <;> fin_cases b
    · change 𝟙 E = eqToHom rfl ≫ 𝟙 E ≫ eqToHom rfl; simp
    · change δ_p = eqToHom rfl ≫ δ_p ≫ eqToHom rfl; simp
    · exact absurd hf' (by decide)
    · change 𝟙 (pullback p p) = eqToHom rfl ≫ 𝟙 (pullback p p) ≫ eqToHom rfl; simp
  let uliftDown : nerve (ULift.{u + 1} (Fin 2)) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2))) :=
    { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙
        { obj k := ⟨k.down⟩
          map h := homOfLE (X := ULift.{u} (Fin 2)) (leOfHom (X := ULift.{u + 1} (Fin 2)) h) })
      naturality _ _ _ := rfl }
  have h1 : nerveMap (Join.inclLeft (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}) ≫
      LocalModelStructure.diagPosetNerveLift =
      uliftDown ≫
      (SSet.uliftFunctor.{u + 1, u}).map
        (nerveMap (Join.inclLeft (ULift.{u} (Fin 2)) CospanPoset.{u} :
          ULift.{u} (Fin 2) ⥤ LocalModelStructure.DiagPoset.{u})) := by
    ext ⟨⟨n⟩⟩ σ
    apply ULift.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have h2 := strictObjectwiseKanNerve_restrict T
    (Join.inclLeft (ULift.{u} (Fin 2)) CospanPoset.{u} :
      ULift.{u} (Fin 2) ⥤ LocalModelStructure.DiagPoset.{u}) D hD
  have h3 := strictObjectwiseKanNerve_congr T
    ((Join.inclLeft (ULift.{u} (Fin 2)) CospanPoset.{u} :
      ULift.{u} (Fin 2) ⥤ LocalModelStructure.DiagPoset.{u}) ⋙ D)
    (arrStrictFunctor T δ_p)
    (fun a ↦ hD ((Join.inclLeft (ULift.{u} (Fin 2)) CospanPoset.{u}).obj a))
    (arrStrictFunctor_kan T hE (objectwiseKanDiagrams_pullback_self T hE hp) δ_p)
    hD_left
  have hcomp : nerveMap (Join.inclLeft (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}) ≫
      LocalModelStructure.diagPosetNerveLift ≫ strictObjectwiseKanNerve T D hD =
      uliftDown ≫ strictObjectwiseKanNerve T (arrStrictFunctor T δ_p)
        (arrStrictFunctor_kan T hE (objectwiseKanDiagrams_pullback_self T hE hp) δ_p) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ strictObjectwiseKanNerve T D hD) h1).trans
        ((Category.assoc _ _ _).trans (congrArg (uliftDown ≫ ·) (h2.trans h3))))
  have hul : LocalModelStructure.stdOneIsoNerveULiftFin2.hom ≫ uliftDown =
      LocalModelStructure.uliftFin2NerveLift.{u} := by
    ext ⟨⟨n⟩⟩ σ
    rfl
  rw [hcomp, ← Category.assoc, hul]

/-- Helper 3 for `exists_strictDiagonal_cone_enriched`: apex edge identification `hapex`. -/
private theorem strictDiagonalCone_apex
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p)
    (κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const (edgeTarget (strictObjectwiseKanArrow T hE hB p ≫
        objectwiseKanComparison T)) : (Δ[0] : SSet.{u + 1}) ⟶
        presheaves (simplicialNerveFunctor.obj T)))
    (hκ_diag : overcategoryJoinDiagram _ κ =
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫
        LocalModelStructure.diagChart.{u} ≫
        strictObjectwiseKanNerve T (diagEnrichedFunctor T p) (diagEnrichedFunctor_kan T hE hB hp) ≫
        objectwiseKanComparison T)
    (hκ : IsConstantConeMorphism
      (overcategoryVertex (edgeOfMap (strictObjectwiseKanArrow T hE hB p ≫
        objectwiseKanComparison T)))
      (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ) κ) :
    (hκ.apexEdge.map (simplicialOvercategoryProjection _)).edge =
      SSet.yonedaEquiv
        (strictObjectwiseKanArrow T hE (objectwiseKanDiagrams_pullback_self T hE hp)
          (pullback.lift (𝟙 E) (𝟙 E) rfl) ≫ objectwiseKanComparison T) := by
  let θ := objectwiseKanComparison T
  let D := diagEnrichedFunctor T p
  let hD := diagEnrichedFunctor_kan T hE hB hp
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    hκ.yonedaEquiv_symm_apexEdge_edge, Category.assoc]
  have hproj : κ ≫ simplicialOvercategoryProjection _ =
      simplicialJoinInl (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints) Δ[0] ≫
        (joinAssoc Δ[1] twoPoints Δ[0]).hom ≫
          LocalModelStructure.diagChart.{u} ≫ strictObjectwiseKanNerve T D hD ≫ θ :=
    (simplicialOvercategoryProjection_homEquiv _ _).trans (congrArg _ hκ_diag)
  rw [hproj, ← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInl _ _),
    inl_joinAssoc, simplicialJoinInl_naturality, Category.id_comp]
  have hinl : simplicialJoinInl (nerve (ULift.{u + 1} (Fin 2)))
      (nerve CospanPoset.{u + 1}) ≫
      (nerveJoinIso (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}).inv =
      nerveMap (Join.inclLeft (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}) :=
    nerveJoinIso_inl (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}
  dsimp only [LocalModelStructure.diagChart]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    simplicialJoinInl_naturality, Category.assoc (LocalModelStructure.stdOneIsoNerveULiftFin2.hom),
    Category.assoc (LocalModelStructure.stdOneIsoNerveULiftFin2.hom),
    ← Category.assoc (simplicialJoinInl (nerve (ULift.{u + 1} (Fin 2))) _),
    hinl, ← Category.assoc, ← Category.assoc]
  rw [← uliftFin2NerveLift_comp_strictObjectwiseKanNerve T hE
    (objectwiseKanDiagrams_pullback_self T hE hp) (pullback.lift (f := p) (g := p) (𝟙 E) (𝟙 E) rfl)]
  refine congrArg (· ≫ θ) ?_
  simp only [Category.assoc]
  exact strictDiagonalCone_apex_nerve T hE hB hp

/-- Helper 4 for `exists_strictDiagonal_cone_enriched`: right inclusion to `b0`. -/
private theorem strictDiagonalCone_inr
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p) :
    simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints) Δ[0] ≫
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫
      LocalModelStructure.diagChart.{u} ≫
      strictObjectwiseKanNerve T (diagEnrichedFunctor T p) (diagEnrichedFunctor_kan T hE hB hp) ≫
      objectwiseKanComparison T =
    SSet.const (edgeTarget (strictObjectwiseKanArrow T hE hB p ≫ objectwiseKanComparison T)) := by
  let θ := objectwiseKanComparison T
  let s_p := strictObjectwiseKanArrow T hE hB p
  let b0 := edgeTarget (s_p ≫ θ)
  let D := diagEnrichedFunctor T p
  let hD := diagEnrichedFunctor_kan T hE hB hp
  have hb0_eq : θ.app (op ⦋0⦌) (strictObjectwiseKanVertex T hB) = b0 := by
    have ht : edgeTarget s_p = strictObjectwiseKanVertex T hB := by
      have h1 : edgeTarget s_p = (enrichedNerve (objectwiseKanDiagrams T).FullSubcategory).δ 0
          (SSet.yonedaEquiv s_p) := (edge_δ_zero s_p).symm
      rw [h1]
      dsimp only [s_p]
      rw [strictObjectwiseKanArrow, Equiv.apply_symm_apply]
      exact (strictObjectwiseKanEdge T hE hB p).tgt_eq
    change θ.app (op ⦋0⦌) (strictObjectwiseKanVertex T hB) = θ.app (op ⦋0⦌) (edgeTarget s_p)
    rw [ht]
  have h1 : simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints) Δ[0] ≫
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom =
      simplicialJoinInr twoPoints Δ[0] ≫ simplicialJoinInr Δ[1] (simplicialJoin twoPoints Δ[0]) := by
    rw [← mapInr_joinAssoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, ← Category.assoc (simplicialJoinInr twoPoints Δ[0]),
    ← Category.assoc _ LocalModelStructure.diagChart.{u} (strictObjectwiseKanNerve T D hD ≫ θ),
    SSet.yonedaEquiv_comp, Category.assoc, LocalModelStructure.diagChart_inr_eq]
  change θ.app (op ⦋0⦌) ((strictObjectwiseKanNerve T D hD).app (op ⦋0⦌)
    (ULift.up (nerveEquiv.symm (Join.right ⟨⟨(1, 1), by decide⟩⟩)))) = b0
  rw [strictObjectwiseKanNerve_vertex]
  exact hb0_eq

/-- For any projective fibration `p : E ⟶ B` between objectwise-Kan strict diagrams, the strict
diagonal `E ⟶ pullback p p` represents the diagonal of `objectwiseKanComparison T (p)` in
`P(N(T))`. -/
private theorem exists_strictDiagonal_cone_enriched
    {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p) :
    let θ := objectwiseKanComparison T
    let s_p := strictObjectwiseKanArrow T hE hB p
    let b0 := edgeTarget (s_p ≫ θ)
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
        simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶
          presheaves (simplicialNerveFunctor.obj T)))
      (κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
        simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶
          presheaves (simplicialNerveFunctor.obj T)))
      (hκ : IsConstantConeMorphism (overcategoryVertex (edgeOfMap (s_p ≫ θ))) q κ),
      IsLimitDiagram q ∧
        (hκ.apexEdge.map (simplicialOvercategoryProjection _)).edge =
          SSet.yonedaEquiv
            (strictObjectwiseKanArrow T hE (objectwiseKanDiagrams_pullback_self T hE hp)
              (pullback.lift (𝟙 E) (𝟙 E) rfl) ≫ θ) := by
  let θ := objectwiseKanComparison T
  let s_p := strictObjectwiseKanArrow T hE hB p
  let b0 := edgeTarget (s_p ≫ θ)
  let κ_amb := LocalModelStructure.diagChart.{u} ≫
    strictObjectwiseKanNerve T (diagEnrichedFunctor T p) (diagEnrichedFunctor_kan T hE hB hp) ≫ θ
  let κ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶
        presheaves (simplicialNerveFunctor.obj T)) :=
    (simplicialOvercategoryHomEquiv _ _).symm
      ⟨(joinAssoc Δ[1] twoPoints Δ[0]).hom ≫ κ_amb, strictDiagonalCone_inr T hE hB hp⟩
  have hκ_diag : overcategoryJoinDiagram _ κ =
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫ κ_amb :=
    congrArg Subtype.val ((simplicialOvercategoryHomEquiv _ _).apply_symm_apply _)
  let q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const b0 : (Δ[0] : SSet.{u + 1}) ⟶
        presheaves (simplicialNerveFunctor.obj T)) :=
    simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ κ
  have hκ := strictDiagonalCone_isConstantConeMorphism T hE hB hp κ hκ_diag
  exact ⟨q, κ, hκ, strictDiagonalCone_isLimit T hE hB hp κ hκ_diag,
    strictDiagonalCone_apex T hE hB hp κ hκ_diag hκ⟩

private theorem range_le_sheavesOnSite_of_areHomotopic_enriched
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    {f₁ f₂ : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (simplicialNerveFunctor.obj T)}
    (h : AreHomotopic f₁ f₂)
    (hf₁ : Subcomplex.range f₁ ≤ sheavesOnSite (enrichedNerveTopology T τ)) :
    Subcomplex.range f₂ ≤ sheavesOnSite (enrichedNerveTopology T τ) := by
  rw [← siteSheaves_eq_sheavesOnSite (enrichedNerveTopology T τ)] at hf₁ ⊢
  refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
  obtain ⟨eA⟩ := LocalModelStructure.arrowIso_of_areHomotopic h
  have hv₁ : ∀ w : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
      IsSiteSheaf (enrichedNerveTopology T τ) (f₁.app (op ⦋0⦌) w) := fun w ↦
    (mem_fullSubcategory_obj_zero _ _).1 (hf₁ (op ⦋0⦌) ⟨w, rfl⟩)
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k
  · exact isLocal_of_iso (Arrow.leftFunc.mapIso eA) (hv₁ _)
  · exact isLocal_of_iso (Arrow.rightFunc.mapIso eA) (hv₁ _)

private theorem areHomotopic_of_strictObjectwiseKan_commSq
    {A₁ B₁ A₂ B₂ : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hA₁ : objectwiseKanDiagrams T A₁) (hB₁ : objectwiseKanDiagrams T B₁)
    (hA₂ : objectwiseKanDiagrams T A₂) (hB₂ : objectwiseKanDiagrams T B₂)
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (u : A₁ ⟶ A₂) (v : B₁ ⟶ B₂)
    (hw : f₁ ≫ v = u ≫ f₂)
    (hu : EnrichedFunctorCategory.diagramWeakEquivalences u)
    (hv : EnrichedFunctorCategory.diagramWeakEquivalences v) :
    AreHomotopic (strictObjectwiseKanArrow T hA₁ hB₁ f₁ ≫ objectwiseKanComparison T)
      (strictObjectwiseKanArrow T hA₂ hB₂ f₂ ≫ objectwiseKanComparison T) := by
  let θK := objectwiseKanComparison T
  have hu_iso : IsIso (homMk ((strictObjectwiseKanEdge T hA₁ hA₂ u).map θK)) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (strictObjectwiseKanArrow T hA₁ hA₂ u ≫ θK))) _
      (by
        rw [Edge.map_edge, SSet.yonedaEquiv_comp]
        change θK.app (op ⦋1⦌) (SSet.yonedaEquiv (strictObjectwiseKanArrow T hA₁ hA₂ u)) = _
        rw [strictObjectwiseKanArrow, Equiv.apply_symm_apply])
      (isEquivalenceEdge_strictObjectwiseKanArrow_comp_objectwiseKanComparison T hA₁ hA₂ hu)
  have hv_iso : IsIso (homMk ((strictObjectwiseKanEdge T hB₁ hB₂ v).map θK)) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (strictObjectwiseKanArrow T hB₁ hB₂ v ≫ θK))) _
      (by
        rw [Edge.map_edge, SSet.yonedaEquiv_comp]
        change θK.app (op ⦋1⦌) (SSet.yonedaEquiv (strictObjectwiseKanArrow T hB₁ hB₂ v)) = _
        rw [strictObjectwiseKanArrow, Equiv.apply_symm_apply])
      (isEquivalenceEdge_strictObjectwiseKanArrow_comp_objectwiseKanComparison T hB₁ hB₂ hv)
  have hsq_N : homMk (strictObjectwiseKanEdge T hA₁ hB₁ f₁) ≫
        homMk (strictObjectwiseKanEdge T hB₁ hB₂ v) =
      homMk (strictObjectwiseKanEdge T hA₁ hA₂ u) ≫
        homMk (strictObjectwiseKanEdge T hA₂ hB₂ f₂) := by
    rw [homMk_strictObjectwiseKanEdge_comp, homMk_strictObjectwiseKanEdge_comp, hw]
  have hsq_P := congrArg (mapHomotopyCategory θK).map hsq_N
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at hsq_P
  have hret := areHomotopic_of_commSq
    (@asIso _ _ _ _ (homMk ((strictObjectwiseKanEdge T hA₁ hA₂ u).map θK)) hu_iso)
    (@asIso _ _ _ _ (homMk ((strictObjectwiseKanEdge T hB₁ hB₂ v).map θK)) hv_iso) hsq_P
  have he1 : SSet.yonedaEquiv.symm ((strictObjectwiseKanEdge T hA₁ hB₁ f₁).map θK).edge =
      strictObjectwiseKanArrow T hA₁ hB₁ f₁ ≫ θK := by
    rw [Edge.map_edge]
    have h : (strictObjectwiseKanEdge T hA₁ hB₁ f₁).edge =
        SSet.yonedaEquiv (strictObjectwiseKanArrow T hA₁ hB₁ f₁) :=
      (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    rw [h, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
  have he2 : SSet.yonedaEquiv.symm ((strictObjectwiseKanEdge T hA₂ hB₂ f₂).map θK).edge =
      strictObjectwiseKanArrow T hA₂ hB₂ f₂ ≫ θK := by
    rw [Edge.map_edge]
    have h : (strictObjectwiseKanEdge T hA₂ hB₂ f₂).edge =
        SSet.yonedaEquiv (strictObjectwiseKanArrow T hA₂ hB₂ f₂) :=
      (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    rw [h, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
  rwa [he1, he2] at hret

private theorem areHomotopic_diagonal_apex_of_overcategory
    {X : SSet.{u + 1}} [X.Quasicategory]
    {a₁ b₁ a₂ b₂ : X _⦋0⦌} (hb : b₁ = b₂)
    (e₁ : X.Edge a₁ b₁) (e₂ : X.Edge a₂ b₂) (he : e₁.edge = e₂.edge)
    (q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const b₁ : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (κ₁ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const b₁ : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (h₁ : IsConstantConeMorphism (overcategoryVertex e₁) q₁ κ₁) (hl₁ : IsLimitDiagram q₁)
    (q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const b₂ : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (κ₂ : simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const b₂ : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (h₂ : IsConstantConeMorphism (overcategoryVertex e₂) q₂ κ₂) (hl₂ : IsLimitDiagram q₂) :
    AreHomotopic
      (SSet.yonedaEquiv.symm (h₁.apexEdge.map (simplicialOvercategoryProjection _)).edge)
      (SSet.yonedaEquiv.symm (h₂.apexEdge.map (simplicialOvercategoryProjection _)).edge) := by
  subst hb
  have hv : overcategoryVertex e₁ = overcategoryVertex e₂ := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
      simplicialOvercategoryVertexEquiv_overcategoryVertex, he]
  have key2 : ∀ {v₁ v₂ : (simplicialOvercategory (SSet.const b₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
      (_hv : v₁ = v₂)
      (h₁ : IsConstantConeMorphism v₁ q₁ κ₁) (h₂ : IsConstantConeMorphism v₂ q₂ κ₂),
      AreHomotopic
        (SSet.yonedaEquiv.symm (h₁.apexEdge.map (simplicialOvercategoryProjection _)).edge)
        (SSet.yonedaEquiv.symm (h₂.apexEdge.map (simplicialOvercategoryProjection _)).edge) := by
    rintro v₁ _ rfl h₁ h₂
    let : (simplicialOvercategory (SSet.const b₁ : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hh := (h₁.areHomotopic_apexEdge h₂ hl₁ hl₂).comp_right (simplicialOvercategoryProjection _)
    rwa [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at hh
  exact key2 hv h₁ h₂

/-- Helper 1 for `exists_sheafEdge_bifibrantDiagonalReplacement`: homotopy identification of the
strict diagonal with the bifibrant diagonal replacement `p_diag`. -/
private theorem areHomotopic_strictDiagonal_of_replacement
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {E B QE QP : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hE : objectwiseKanDiagrams T E) (hB : objectwiseKanDiagrams T B)
    (hcQE : letI := M.model; IsCofibrant QE) (hfQE : letI := M.model; IsFibrant QE)
    (hcQP : letI := M.model; IsCofibrant QP) (hfQP : letI := M.model; IsFibrant QP)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p)
    (p_diag : QE ⟶ QP)
    (qE : QE ⟶ enrichedCotensorObj T (Δ[1] : SSet.{u}) E)
    (qP : QP ⟶ enrichedFibrantDiagonalTarget T p)
    (hqE : EnrichedFunctorCategory.diagramWeakEquivalences qE)
    (hqP : EnrichedFunctorCategory.diagramWeakEquivalences qP)
    (hsq : qE ≫ enrichedFibrantDiagonal T p = p_diag ≫ qP) :
    AreHomotopic
      (strictObjectwiseKanArrow T hE (objectwiseKanDiagrams_pullback_self T hE hp)
        (pullback.lift (𝟙 E) (𝟙 E) rfl) ≫ objectwiseKanComparison T)
      (strictBifibrantArrow T M hcQE hfQE hcQP hfQP p_diag ≫ strictPrestackComparison T M) := by
  let := M.model
  have hQE : objectwiseKanDiagrams T QE := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
    (ProjectiveModel.bifibrant_evaluation (OpCat T)
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M QE hcQE hfQE X).2
  have hQP : objectwiseKanDiagrams T QP := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
    (ProjectiveModel.bifibrant_evaluation (OpCat T)
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M QP hcQP hfQP X).2
  have hPb := objectwiseKanDiagrams_pullback_self T hE hp
  have hCot := objectwiseKanDiagrams_cotensorObj T (Δ[1] : SSet.{u}) hE
  have hTgt := objectwiseKanDiagrams_fibrantDiagonalTarget T hE hB hp
  have hs_diag_eq : strictBifibrantArrow T M hcQE hfQE hcQP hfQP p_diag ≫
      strictPrestackComparison T M =
      strictObjectwiseKanArrow T hQE hQP p_diag ≫ objectwiseKanComparison T := by
    rw [← bifibrantToObjectwiseKan_comp_objectwiseKanComparison T M, ← Category.assoc,
      strictBifibrantArrow_comp_bifibrantToObjectwiseKan]
  have hδ_fib := areHomotopic_of_strictObjectwiseKan_commSq T hE hPb hCot hTgt
    (pullback.lift (𝟙 E) (𝟙 E) rfl) (enrichedFibrantDiagonal T p)
    (enrichedConstPathMap T E) (enrichedDiagTargetComp T p)
    (enrichedStrictDiagonal_comp_diagTargetComp T p)
    (diagramWeakEquivalences_enrichedConstPathMap T hE)
    (diagramWeakEquivalences_enrichedDiagTargetComp T hB hp)
  have hdiag_fib := areHomotopic_of_strictObjectwiseKan_commSq T hQE hQP hCot hTgt
    p_diag (enrichedFibrantDiagonal T p) qE qP hsq.symm hqE hqP
  rw [hs_diag_eq]
  exact hδ_fib.trans hdiag_fib.symm

/-- **Diagonal representation in `Shv(N(T))`** for any projective bifibrant replacement
`p_diag : QE ⟶ QP` of `enrichedFibrantDiagonal T p`. -/
theorem exists_sheafEdge_bifibrantDiagonalReplacement
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {E B QE QP : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcE : letI := M.model; IsCofibrant E) (hfE : letI := M.model; IsFibrant E)
    (hcB : letI := M.model; IsCofibrant B) (hfB : letI := M.model; IsFibrant B)
    (hcQE : letI := M.model; IsCofibrant QE) (hfQE : letI := M.model; IsFibrant QE)
    (hcQP : letI := M.model; IsCofibrant QP) (hfQP : letI := M.model; IsFibrant QP)
    {p : E ⟶ B} (hp : EnrichedFunctorCategory.projectiveFibrations p)
    (p_diag : QE ⟶ QP)
    (qE : QE ⟶ enrichedCotensorObj T (Δ[1] : SSet.{u}) E)
    (qP : QP ⟶ enrichedFibrantDiagonalTarget T p)
    (hqE : EnrichedFunctorCategory.diagramWeakEquivalences qE)
    (hqP : EnrichedFunctorCategory.diagramWeakEquivalences qP)
    (hsq : qE ≫ enrichedFibrantDiagonal T p = p_diag ≫ qP)
    (g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}))
    (hg : g ≫ (sheavesOnSite (enrichedNerveTopology T τ)).ι =
      strictBifibrantArrow T M hcE hfE hcB hfB p ≫ strictPrestackComparison T M) :
    ∃ g_diag : (Δ[1] : SSet.{u + 1}) ⟶
        (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}),
      g_diag ≫ (sheavesOnSite (enrichedNerveTopology T τ)).ι =
        strictBifibrantArrow T M hcQE hfQE hcQP hfQP p_diag ≫ strictPrestackComparison T M ∧
      (∀ m : ℕ,
        IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (edgeOfMap g) ↔
          IsEffectiveEpimorphism (edgeOfMap g) ∧
            IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (edgeOfMap g_diag)) ∧
      (IsNConnective ⊤ (edgeOfMap g) → IsNConnective ⊤ (edgeOfMap g_diag)) := by
  let := M.model
  let Shv : SSet.{u + 1} := sheavesOnSite (enrichedNerveTopology T τ)
  let ι : Shv ⟶ presheaves (simplicialNerveFunctor.obj T) :=
    (sheavesOnSite (enrichedNerveTopology T τ)).ι
  let θ := strictPrestackComparison T M
  let θK := objectwiseKanComparison T
  have : Shv.Quasicategory := fullSubcategory_quasicategory _
  have hShvTopos : IsInfinityTopos.{u, u + 1} Shv :=
    isInfinityTopos_sheavesOnSite_enrichedNerveTopology T τ
  let hShv : ConnectivityAmbient Shv := hShvTopos.connectivityAmbient
  have hE : objectwiseKanDiagrams T E := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
    (ProjectiveModel.bifibrant_evaluation (OpCat T)
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M E hcE hfE X).2
  have hB : objectwiseKanDiagrams T B := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
    (ProjectiveModel.bifibrant_evaluation (OpCat T)
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M B hcB hfB X).2
  let s_pK := strictObjectwiseKanArrow T hE hB p
  have hs_p_eq : strictBifibrantArrow T M hcE hfE hcB hfB p ≫ θ = s_pK ≫ θK := by
    dsimp only [θ, θK, s_pK]
    rw [← bifibrantToObjectwiseKan_comp_objectwiseKanComparison T M, ← Category.assoc,
      strictBifibrantArrow_comp_bifibrantToObjectwiseKan]
  let s_δ := strictObjectwiseKanArrow T hE (objectwiseKanDiagrams_pullback_self T hE hp)
    (pullback.lift (𝟙 E) (𝟙 E) rfl)
  let s_diag := strictBifibrantArrow T M hcQE hfQE hcQP hfQP p_diag
  have hδ_diag : AreHomotopic (s_δ ≫ θK) (s_diag ≫ θ) :=
    areHomotopic_strictDiagonal_of_replacement T M hE hB hcQE hfQE hcQP hfQP hp p_diag qE qP
      hqE hqP hsq
  -- Step 2: Construct the diagonal `(q_sh, κ_sh)` of `g` in `Shv` and push forward along `ι`
  let π_sh := simplicialOvercategoryProjection
    (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u + 1}) ⟶ Shv)
  have : (twoPoints : SSet.{u + 1}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  have hfin_tp : (simplicialJoin (twoPoints : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).Finite :=
    SSet.finite_of_iso LocalModelStructure.twoPointsJoinPointIsoHorn22.symm
  obtain ⟨q_sh, hq_sh, hlim_sh⟩ := hShv.exists_isLimitDiagram_overcategory (edgeTarget g) twoPoints
    (SSet.const (overcategoryVertex (edgeOfMap g)))
  obtain ⟨κ_sh, hκ_sh⟩ := hlim_sh.exists_isConstantConeMorphism hq_sh
  let Ψ := pointSliceMap ι (edgeTarget g)
  have hκ_sh' := hκ_sh.comp Ψ
  rw [pointSliceMap_overcategoryVertex ι (edgeOfMap g)] at hκ_sh'
  have hlim_sh' : IsLimitDiagram (q_sh ≫ Ψ) :=
    isLimitDiagram_comp_pointSliceMap ι (edgeTarget g) hlim_sh fun r hr ↦
      (isLeftExact_sheavesOnSite_ι_enrichedNerveTopology T τ).isLimitDiagram_postcomp hfin_tp hr
  -- Step 3: Compare with `exists_strictDiagonal_cone_enriched`
  obtain ⟨q_st, κ_st, hκ_st, hlim_st, hapex_st⟩ := exists_strictDiagonal_cone_enriched T hE hB hp
  have hTarget_eq : ι.app (op ⦋0⦌) (edgeTarget g) = edgeTarget (s_pK ≫ θK) := by
    change (g ≫ ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = _
    rw [hg, hs_p_eq]
  have hEdge_g : ((edgeOfMap g).map ι).edge = (edgeOfMap (s_pK ≫ θK)).edge := by
    rw [Edge.map_edge]
    change ι.app (op ⦋1⦌) (SSet.yonedaEquiv g) = SSet.yonedaEquiv (s_pK ≫ θK)
    rw [← SSet.yonedaEquiv_comp, hg, hs_p_eq]
  have hSh_st : AreHomotopic
      (SSet.yonedaEquiv.symm ((hκ_sh.apexEdge.map π_sh).map ι).edge) (s_δ ≫ θK) := by
    have hApex_eq : SSet.yonedaEquiv.symm ((hκ_sh.apexEdge.map π_sh).map ι).edge =
        SSet.yonedaEquiv.symm (hκ_sh'.apexEdge.map (simplicialOvercategoryProjection _)).edge := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hκ_sh.yonedaEquiv_symm_apexEdge_edge,
        hκ_sh'.yonedaEquiv_symm_apexEdge_edge]
      simp only [Category.assoc]
      exact congrArg (fun f ↦ simplicialJoinInl (Δ[1] : SSet.{u + 1}) _ ≫ κ_sh ≫ f)
        (pointSliceMap_projection ι (edgeTarget g)).symm
    rw [hApex_eq]
    have hst_eq : s_δ ≫ θK =
        SSet.yonedaEquiv.symm (hκ_st.apexEdge.map (simplicialOvercategoryProjection _)).edge := by
      rw [hapex_st, Equiv.symm_apply_apply]
    rw [hst_eq]
    exact areHomotopic_diagonal_apex_of_overcategory hTarget_eq ((edgeOfMap g).map ι)
      (edgeOfMap (s_pK ≫ θK)) hEdge_g (q_sh ≫ Ψ) (κ_sh ≫ Ψ) hκ_sh' hlim_sh'
      q_st κ_st hκ_st hlim_st
  have hSh_diag : AreHomotopic
      (SSet.yonedaEquiv.symm ((hκ_sh.apexEdge.map π_sh).map ι).edge) (s_diag ≫ θ) :=
    hSh_st.trans hδ_diag
  -- Step 4: Lift `s_diag ≫ θ` to `g_diag : Δ[1] ⟶ Shv`
  have hrange : Subcomplex.range (s_diag ≫ θ) ≤ sheavesOnSite (enrichedNerveTopology T τ) := by
    refine range_le_sheavesOnSite_of_areHomotopic_enriched T τ hSh_diag ?_
    have h1 : SSet.yonedaEquiv.symm ((hκ_sh.apexEdge.map π_sh).map ι).edge =
        SSet.yonedaEquiv.symm (hκ_sh.apexEdge.map π_sh).edge ≫ ι :=
      (SSet.yonedaEquiv_symm_comp _ ι).symm
    rw [h1]
    rintro n _ ⟨x, rfl⟩
    exact ((SSet.yonedaEquiv.symm (hκ_sh.apexEdge.map π_sh).edge).app n x).2
  let g_diag : (Δ[1] : SSet.{u + 1}) ⟶ Shv := Subcomplex.lift (s_diag ≫ θ) hrange
  have hg_diag : g_diag ≫ ι = s_diag ≫ θ := Subcomplex.lift_ι (s_diag ≫ θ) hrange
  -- Step 5: Reflect `AreHomotopic` into `Shv` and apply HTT Proposition 6.5.1.18
  have hare_sh : AreHomotopic (SSet.yonedaEquiv.symm (hκ_sh.apexEdge.map π_sh).edge) g_diag := by
    apply LocalModelStructure.areHomotopic_of_comp_fullSubcategory_ι
    change AreHomotopic (SSet.yonedaEquiv.symm (hκ_sh.apexEdge.map π_sh).edge ≫ ι) (g_diag ≫ ι)
    rw [hg_diag, SSet.yonedaEquiv_symm_comp]
    exact hSh_diag
  have hare_sh' : AreHomotopic (SSet.yonedaEquiv.symm (hκ_sh.apexEdge.map π_sh).edge)
      (SSet.yonedaEquiv.symm (edgeOfMap g_diag).edge) := by
    have hgd : SSet.yonedaEquiv.symm (edgeOfMap g_diag).edge = g_diag :=
      Equiv.symm_apply_apply SSet.yonedaEquiv g_diag
    rwa [hgd]
  refine ⟨g_diag, hg_diag, fun m ↦ ?_, fun htop ↦ ?_⟩
  · rw [hShv.isNConnective_succ_iff hκ_sh hlim_sh m]
    exact and_congr_right fun _ ↦ isNConnective_iff_of_areHomotopic hare_sh' _
  · exact (isNConnective_iff_of_areHomotopic hare_sh' ⊤).1
      (hShv.isNConnective_top_diagonal htop hκ_sh hlim_sh)

/-! #### Forward and backward inductions for `hconn` -/

private theorem hasLocalSimplicialLifts_of_arrowIso
    (J : GrothendieckTopology (vertexCategory T))
    {E₁ B₁ E₂ B₂ : (vertexCategory T)ᵒᵖ ⥤ SSet.{u}}
    (eE : E₁ ≅ E₂) (eB : B₁ ≅ B₂) {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂}
    (hcomm : eE.hom ≫ p₂ = p₁ ≫ eB.hom)
    (h : HasLocalSimplicialLifts J p₁) :
    HasLocalSimplicialLifts J p₂ := by
  intro c k u v hsq
  have hsq₁ : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ (v ≫ eB.inv.app (op c)) =
      (u ≫ eE.inv.app (op c)) ≫ p₁.app (op c) := by
    rw [← Category.assoc, hsq, Category.assoc, Category.assoc]
    have hinv : p₂ ≫ eB.inv = eE.inv ≫ p₁ := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hcomm]
    rw [← NatTrans.comp_app, hinv, NatTrans.comp_app]
  refine J.superset_covering ?_ (h c k (u ≫ eE.inv.app (op c)) (v ≫ eB.inv.app (op c)) hsq₁)
  intro d f ⟨l, hl₁, hl₂⟩
  refine ⟨l ≫ eE.hom.app (op d), ?_, ?_⟩
  · rw [← Category.assoc, hl₁, Category.assoc, eE.hom.naturality f.op, ← Category.assoc,
      Category.assoc u, ← NatTrans.comp_app, eE.inv_hom_id, NatTrans.id_app, Category.comp_id]
  · rw [Category.assoc, ← NatTrans.comp_app, hcomm, NatTrans.comp_app, ← Category.assoc, hl₂,
      Category.assoc, eB.hom.naturality f.op, ← Category.assoc, Category.assoc v,
      ← NatTrans.comp_app, eB.inv_hom_id, NatTrans.id_app, Category.comp_id]

private theorem isNConnective_of_hasLocalSimplicialLifts_enriched
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (m : ℕ) :
    ∀ {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
      (hcE : letI := M.model; IsCofibrant E) (hfE : letI := M.model; IsFibrant E)
      (hcB : letI := M.model; IsCofibrant B) (hfB : letI := M.model; IsFibrant B)
      {p : E ⟶ B} (_hp : EnrichedFunctorCategory.projectiveFibrations p)
      (g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1})),
      g ≫ (sheavesOnSite (enrichedNerveTopology T τ)).ι =
        strictBifibrantArrow T M hcE hfE hcB hfB p ≫ strictPrestackComparison T M →
      HasLocalSimplicialLifts (robustVertexTopology T τ) ((diagramDegreeZeroRestriction T).map p) →
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (edgeOfMap g) := by
  induction m with
  | zero =>
    intro E B hcE hfE hcB hfB p hp g hg hlifts
    have hzero : HasLocalZeroLifts (robustVertexTopology T τ)
        ((diagramDegreeZeroRestriction T).map p) :=
      (hasLocalZeroLifts_iff_strictLiftSieve_zero _ _).2 fun c u v hsq ↦ hlifts c 0 u v hsq
    have heff : IsEffectiveEpimorphism (edgeOfMap g) :=
      (hasLocalZeroLifts_iff_isEffectiveEpimorphism_enriched T τ M hcE hfE hcB hfB hp g hg).1 hzero
    exact (isNConnective_zero_iff (edgeOfMap g)).2 heff
  | succ m ih =>
    intro E B hcE hfE hcB hfB p hp g hg hlifts
    let := M.model
    have hE : objectwiseKanDiagrams T E := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
      (ProjectiveModel.bifibrant_evaluation (OpCat T)
        simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M E hcE hfE X).2
    have hB : objectwiseKanDiagrams T B := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
      (ProjectiveModel.bifibrant_evaluation (OpCat T)
        simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M B hcB hfB X).2
    obtain ⟨QE, QP, hcQE, hfQE, hcQP, hfQP, p_diag, qE, qP,
      hp_diag, hqE, hqP, hsq, -⟩ := exists_bifibrantDiagonalReplacement T M hE hB hp
    obtain ⟨g_diag, hg_diag, hsucc, -⟩ :=
      exists_sheafEdge_bifibrantDiagonalReplacement T τ M hcE hfE hcB hfB hcQE hfQE hcQP hfQP
        hp p_diag qE qP hqE hqP hsq g hg
    have h0 : IsEffectiveEpimorphism (edgeOfMap g) :=
      (hasLocalZeroLifts_iff_isEffectiveEpimorphism_enriched T τ M hcE hfE hcB hfB hp g hg).1
        ((hasLocalZeroLifts_iff_strictLiftSieve_zero _ _).2 fun c u v hsq ↦ hlifts c 0 u v hsq)
    -- Transfer `HasLocalSimplicialLifts` from `U p` to `U (enrichedFibrantDiagonal T p)` to `U p_diag`
    obtain ⟨eTgt, hcomm, -, -⟩ := exists_iso_diagramDegreeZero_fibrantDiagonal T p
    have hlifts_ord : HasLocalSimplicialLifts (robustVertexTopology T τ)
        (LocalModelStructure.fibrantDiagonal ((diagramDegreeZeroRestriction T).map p)) :=
      hasLocalSimplicialLifts_fibrantDiagonal (robustVertexTopology T τ) hlifts
    have hlifts_δ : HasLocalSimplicialLifts (robustVertexTopology T τ)
        ((diagramDegreeZeroRestriction T).map (enrichedFibrantDiagonal T p)) :=
      hasLocalSimplicialLifts_of_arrowIso T (robustVertexTopology T τ)
        (diagramDegreeZeroCotensorIso T (Δ[1] : SSet.{u}) E).symm eTgt.symm
        (by rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, hcomm,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]) hlifts_ord
    have hloc_δ : localEquivalences (robustVertexTopology T τ)
        ((diagramDegreeZeroRestriction T).map (enrichedFibrantDiagonal T p)) :=
      (isLocalEquivalence_iff_hasLocalSimplicialLifts (robustVertexTopology T τ) _
        (fun c ↦ objectwiseKanDiagrams_cotensorObj T (Δ[1] : SSet.{u}) hE (op (ofVertex c.unop)))
        (fun c ↦ objectwiseKanDiagrams_fibrantDiagonalTarget T hE hB hp (op (ofVertex c.unop)))
        (fun c ↦ (fibration_iff _).2
          (projectiveFibrations_enrichedFibrantDiagonal T M hp (op (ofVertex c.unop))))).2 hlifts_δ
    have hloc_qE : localEquivalences (robustVertexTopology T τ)
        ((diagramDegreeZeroRestriction T).map qE) :=
      diagramWeakEquivalences_le_localEquivalences (robustVertexTopology T τ) _ (fun c ↦
        hqE (op (ofVertex c.unop)))
    have hloc_qP : localEquivalences (robustVertexTopology T τ)
        ((diagramDegreeZeroRestriction T).map qP) :=
      diagramWeakEquivalences_le_localEquivalences (robustVertexTopology T τ) _ (fun c ↦
        hqP (op (ofVertex c.unop)))
    have h23 := localEquivalences_hasTwoOutOfThreeProperty (robustVertexTopology T τ)
    have hloc_pdiag : localEquivalences (robustVertexTopology T τ)
        ((diagramDegreeZeroRestriction T).map p_diag) := by
      have hcomp := h23.comp_mem _ _ hloc_qE hloc_δ
      rw [← Functor.map_comp, hsq, Functor.map_comp] at hcomp
      exact h23.of_postcomp _ _ hloc_qP hcomp
    have hQE_kan : objectwiseKanDiagrams T QE := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
      (ProjectiveModel.bifibrant_evaluation (OpCat T)
        simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M QE hcQE hfQE X).2
    have hQP_kan : objectwiseKanDiagrams T QP := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
      (ProjectiveModel.bifibrant_evaluation (OpCat T)
        simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M QP hcQP hfQP X).2
    have hlifts_pdiag : HasLocalSimplicialLifts (robustVertexTopology T τ)
        ((diagramDegreeZeroRestriction T).map p_diag) :=
      (isLocalEquivalence_iff_hasLocalSimplicialLifts (robustVertexTopology T τ) _
        (fun c ↦ hQE_kan (op (ofVertex c.unop)))
        (fun c ↦ hQP_kan (op (ofVertex c.unop)))
        (fun c ↦ (fibration_iff _).2 (hp_diag (op (ofVertex c.unop))))).1
        hloc_pdiag
    exact (hsucc m).2 ⟨h0, ih hcQE hfQE hcQP hfQP hp_diag g_diag hg_diag hlifts_pdiag⟩

private theorem strictLiftSieve_mem_of_isNConnective_top_enriched
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u}) (k : ℕ) :
    ∀ {E B : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
      (hcE : letI := M.model; IsCofibrant E) (hfE : letI := M.model; IsFibrant E)
      (hcB : letI := M.model; IsCofibrant B) (hfB : letI := M.model; IsFibrant B)
      {p : E ⟶ B} (_hp : EnrichedFunctorCategory.projectiveFibrations p)
      (g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1})),
      g ≫ (sheavesOnSite (enrichedNerveTopology T τ)).ι =
        strictBifibrantArrow T M hcE hfE hcB hfB p ≫ strictPrestackComparison T M →
      IsNConnective ⊤ (edgeOfMap g) →
      ∀ (x : vertexCategory T)
        (u : (∂Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj E).obj (op x))
        (v : (Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj B).obj (op x)),
        (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v =
          u ≫ ((diagramDegreeZeroRestriction T).map p).app (op x) →
        strictLiftSieve ((diagramDegreeZeroRestriction T).map p) u v ∈
          robustVertexTopology T τ x := by
  induction k with
  | zero =>
    intro E B hcE hfE hcB hfB p hp g hg htop x u v hsq
    have heff : IsEffectiveEpimorphism (edgeOfMap g) :=
      (isNConnective_zero_iff (edgeOfMap g)).1 (LocalModelStructure.isNConnective_top_iff'.1 htop 0)
    have hzero : HasLocalZeroLifts (robustVertexTopology T τ)
        ((diagramDegreeZeroRestriction T).map p) :=
      (hasLocalZeroLifts_iff_isEffectiveEpimorphism_enriched T τ M hcE hfE hcB hfB hp g hg).2 heff
    exact (hasLocalZeroLifts_iff_strictLiftSieve_zero _ _).1 hzero x u v hsq
  | succ k ih =>
    intro E B hcE hfE hcB hfB p hp g hg htop
    let := M.model
    have hE : objectwiseKanDiagrams T E := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
      (ProjectiveModel.bifibrant_evaluation (OpCat T)
        simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M E hcE hfE X).2
    have hB : objectwiseKanDiagrams T B := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
      (ProjectiveModel.bifibrant_evaluation (OpCat T)
        simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M B hcB hfB X).2
    obtain ⟨QE, QP, hcQE, hfQE, hcQP, hfQP, p_diag, qE, qP,
      hp_diag, hqE, hqP, hsq, htransfer⟩ := exists_bifibrantDiagonalReplacement T M hE hB hp
    obtain ⟨g_diag, hg_diag, -, hdiag_top⟩ :=
      exists_sheafEdge_bifibrantDiagonalReplacement T τ M hcE hfE hcB hfB hcQE hfQE hcQP hfQP
        hp p_diag qE qP hqE hqP hsq g hg
    have hk_pdiag := ih hcQE hfQE hcQP hfQP hp_diag g_diag hg_diag (hdiag_top htop)
    have hk_δ : ∀ (x : vertexCategory T)
        (u : (∂Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj (enrichedCotensorObj T (Δ[1] : SSet.{u}) E)).obj (op x))
        (v : (Δ[k] : SSet.{u}) ⟶ ((diagramDegreeZeroRestriction T).obj (enrichedFibrantDiagonalTarget T p)).obj (op x)),
        (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v =
          u ≫ ((diagramDegreeZeroRestriction T).map (enrichedFibrantDiagonal T p)).app (op x) →
        strictLiftSieve ((diagramDegreeZeroRestriction T).map (enrichedFibrantDiagonal T p)) u v ∈
          robustVertexTopology T τ x := by
      intro x u v hsq_δ
      obtain ⟨u', v', hsq', hle⟩ := htransfer k x u v hsq_δ
      exact (robustVertexTopology T τ).superset_covering hle (hk_pdiag x u' v' hsq')
    obtain ⟨eTgt, hcomm, -, -⟩ := exists_iso_diagramDegreeZero_fibrantDiagonal T p
    have hk_ord : ∀ (x : vertexCategory T)
        (u : (∂Δ[k] : SSet.{u}) ⟶ (LocalModelStructure.cotensorObj (Δ[1] : SSet.{u})
          ((diagramDegreeZeroRestriction T).obj E)).obj (op x))
        (v : (Δ[k] : SSet.{u}) ⟶ (LocalModelStructure.fibrantDiagonalTarget
          ((diagramDegreeZeroRestriction T).map p)).obj (op x)),
        (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ v =
          u ≫ (LocalModelStructure.fibrantDiagonal ((diagramDegreeZeroRestriction T).map p)).app (op x) →
        strictLiftSieve (LocalModelStructure.fibrantDiagonal
          ((diagramDegreeZeroRestriction T).map p)) u v ∈ robustVertexTopology T τ x := by
      intro x u v hsq_ord
      let eE := diagramDegreeZeroCotensorIso T (Δ[1] : SSet.{u}) E
      have hsq₁ : (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ (v ≫ eTgt.inv.app (op x)) =
          (u ≫ eE.inv.app (op x)) ≫
            ((diagramDegreeZeroRestriction T).map (enrichedFibrantDiagonal T p)).app (op x) := by
        rw [← Category.assoc, hsq_ord, Category.assoc, Category.assoc]
        have hinv : LocalModelStructure.fibrantDiagonal ((diagramDegreeZeroRestriction T).map p) ≫
            eTgt.inv = eE.inv ≫ (diagramDegreeZeroRestriction T).map (enrichedFibrantDiagonal T p) := by
          rw [Iso.comp_inv_eq, Category.assoc, ← hcomm, Iso.inv_hom_id_assoc]
        rw [← NatTrans.comp_app, hinv, NatTrans.comp_app]
      refine (robustVertexTopology T τ).superset_covering ?_
        (hk_δ x (u ≫ eE.inv.app (op x)) (v ≫ eTgt.inv.app (op x)) hsq₁)
      intro d f ⟨l, hl₁, hl₂⟩
      refine ⟨l ≫ eE.hom.app (op d), ?_, ?_⟩
      · rw [← Category.assoc, hl₁, Category.assoc, eE.hom.naturality f.op, ← Category.assoc,
          Category.assoc u, ← NatTrans.comp_app, eE.inv_hom_id, NatTrans.id_app, Category.comp_id]
      · rw [Category.assoc, ← NatTrans.comp_app, hcomm, NatTrans.comp_app, ← Category.assoc, hl₂,
          Category.assoc, eTgt.hom.naturality f.op, ← Category.assoc, Category.assoc v,
          ← NatTrans.comp_app, eTgt.inv_hom_id, NatTrans.id_app, Category.comp_id]
    exact strictLiftSieve_succ_mem_of_fibrantDiagonal (robustVertexTopology T τ)
      (fun c ↦ (fibration_iff _).2 (hp (op (ofVertex c.unop)))) k hk_ord

/-- **Discharge of `hconn` (toward HTT Remark 6.5.2.15).** For any locally Kan small simplicial
category `T`, Grothendieck topology `τ` on `ComponentCategory.{u} T`, projective model `M`, and
edge `s` of `strictDiagramBifibrantNerve T M` whose `Θ`-image lifts to an edge `g` of
`sheavesOnSite (enrichedNerveTopology T τ)`, `s` is an enriched local weak equivalence if and only
if `g` is `∞`-connective in `sheavesOnSite (enrichedNerveTopology T τ)`. -/
theorem mem_strictDiagramLocalEdges_iff_mem_infinityConnectiveEdges
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    (s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M)
    (g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}))
    (hg : g ≫ (sheavesOnSite (enrichedNerveTopology T τ)).ι =
      s ≫ strictPrestackComparison T M) :
    s ∈ strictDiagramLocalEdges T τ M ↔ g ∈ infinityConnectiveEdges _ := by
  let := M.model
  let Shv : SSet.{u + 1} := sheavesOnSite (enrichedNerveTopology T τ)
  let ι : Shv ⟶ presheaves (simplicialNerveFunctor.obj T) :=
    (sheavesOnSite (enrichedNerveTopology T τ)).ι
  let θ := strictPrestackComparison T M
  have : Shv.Quasicategory := fullSubcategory_quasicategory _
  let X := (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).obj
  let Y := (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).obj
  have hcX : IsCofibrant X :=
    (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).property.2.1
  have hfX : IsFibrant X :=
    (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).property.2.2
  have hcY : IsCofibrant Y :=
    (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).property.2.1
  have hfY : IsFibrant Y :=
    (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).property.2.2
  let f : X ⟶ Y := strictDiagramEdgeMap T M s
  have hs_eq : strictBifibrantArrow T M hcX hfX hcY hfY f = s :=
    strictBifibrantArrow_strictDiagramEdgeMap T M s
  -- Factor `f = i ≫ p` in `M.model` with `i` a trivial cofibration and `p` a projective fibration
  let d := factorizationData (trivialCofibrations _) (fibrations _) f
  let E := d.Z
  let i := d.i
  let p := d.p
  have hfac : i ≫ p = f := d.fac
  have hi_trivCof : trivialCofibrations _ i := d.hi
  have hp_fib : fibrations _ p := d.hp
  have hp_proj : EnrichedFunctorCategory.projectiveFibrations p := M.fibrations_eq ▸ hp_fib
  have hcE : IsCofibrant E := by
    let : Cofibration i := (cofibration_iff _).2 hi_trivCof.1
    exact isCofibrant_of_cofibration i
  have hfE : IsFibrant E := by
    let : Fibration p := (fibration_iff _).2 hp_fib
    exact isFibrant_of_fibration p
  have hi_diagWeq : EnrichedFunctorCategory.diagramWeakEquivalences i :=
    M.weakEquivalences_eq ▸ hi_trivCof.2
  -- Show `θ(i)` is an equivalence edge, so `θ(p)` lifts to `g_p` homotopic to `g`
  let s_i := strictBifibrantArrow T M hcX hfX hcE hfE i
  let s_p := strictBifibrantArrow T M hcE hfE hcY hfY p
  have hi_iso : IsIso (homMk ((strictBifibrantEdge T M hcX hfX hcE hfE i).map θ)) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (s_i ≫ θ))) _
      (by
        rw [Edge.map_edge, SSet.yonedaEquiv_comp]
        change θ.app (op ⦋1⦌) (SSet.yonedaEquiv s_i) = _
        rw [show s_i = strictBifibrantArrow T M hcX hfX hcE hfE i from rfl,
          strictBifibrantArrow, Equiv.apply_symm_apply])
      (isEquivalenceEdge_strictBifibrantArrow_comp_strictPrestackComparison T M hcX hfX hcE hfE hi_diagWeq)
  have hcomp_N := homMk_strictBifibrantEdge_comp_strict T M hcX hfX hcE hfE hcY hfY i p
  have hcomp_P := congrArg (mapHomotopyCategory θ).map hcomp_N
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at hcomp_P
  have hsp_are : AreHomotopic (s ≫ θ) (s_p ≫ θ) := by
    have hsq : homMk ((strictBifibrantEdge T M hcX hfX hcY hfY f).map θ) ≫ 𝟙 _ =
        homMk ((strictBifibrantEdge T M hcX hfX hcE hfE i).map θ) ≫
          homMk ((strictBifibrantEdge T M hcE hfE hcY hfY p).map θ) := by
      rw [Category.comp_id, hcomp_P, hfac]
    have hret := areHomotopic_of_commSq
      (@asIso _ _ _ _ (homMk ((strictBifibrantEdge T M hcX hfX hcE hfE i).map θ)) hi_iso)
      (Iso.refl _) hsq
    have he1 : SSet.yonedaEquiv.symm ((strictBifibrantEdge T M hcX hfX hcY hfY f).map θ).edge =
        s ≫ θ := by
      rw [Edge.map_edge]
      have h : (strictBifibrantEdge T M hcX hfX hcY hfY f).edge =
          SSet.yonedaEquiv (strictBifibrantArrow T M hcX hfX hcY hfY f) :=
        (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
      rw [h, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, hs_eq]
    have he2 : SSet.yonedaEquiv.symm ((strictBifibrantEdge T M hcE hfE hcY hfY p).map θ).edge =
        s_p ≫ θ := by
      rw [Edge.map_edge]
      have h : (strictBifibrantEdge T M hcE hfE hcY hfY p).edge = SSet.yonedaEquiv s_p :=
        (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
      rw [h, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    rwa [he1, he2] at hret
  have hrange_p : Subcomplex.range (s_p ≫ θ) ≤ sheavesOnSite (enrichedNerveTopology T τ) := by
    refine range_le_sheavesOnSite_of_areHomotopic_enriched T τ hsp_are ?_
    rw [← hg]
    rintro n _ ⟨x, rfl⟩
    exact (g.app n x).2
  let g_p : (Δ[1] : SSet.{u + 1}) ⟶ Shv := Subcomplex.lift (s_p ≫ θ) hrange_p
  have hg_p : g_p ≫ ι = s_p ≫ θ := Subcomplex.lift_ι (s_p ≫ θ) hrange_p
  have hare_sh : AreHomotopic g g_p := by
    apply LocalModelStructure.areHomotopic_of_comp_fullSubcategory_ι
    change AreHomotopic (g ≫ ι) (g_p ≫ ι)
    rw [hg, hg_p]
    exact hsp_are
  -- Local equivalence invariance along `f = i ≫ p`
  have hloc_iff : diagramLocalWeakEquivalences T τ f ↔ diagramLocalWeakEquivalences T τ p := by
    have hi_loc : localEquivalences (robustVertexTopology T τ)
        ((diagramDegreeZeroRestriction T).map i) :=
      diagramWeakEquivalences_le_localEquivalences (robustVertexTopology T τ) _ (fun c ↦
        hi_diagWeq (op (ofVertex c.unop)))
    have h23 := localEquivalences_hasTwoOutOfThreeProperty (robustVertexTopology T τ)
    have hmap_f : (diagramDegreeZeroRestriction T).map f =
        (diagramDegreeZeroRestriction T).map i ≫ (diagramDegreeZeroRestriction T).map p := by
      rw [← Functor.map_comp, hfac]
    change localEquivalences (robustVertexTopology T τ) ((diagramDegreeZeroRestriction T).map f) ↔
      localEquivalences (robustVertexTopology T τ) ((diagramDegreeZeroRestriction T).map p)
    rw [hmap_f]
    exact ⟨fun h ↦ h23.of_precomp _ _ hi_loc h, fun h ↦ h23.comp_mem _ _ hi_loc h⟩
  -- `∞`-connectivity invariance along `AreHomotopic g g_p`
  have hconn_iff : g ∈ infinityConnectiveEdges Shv ↔ IsNConnective ⊤ (edgeOfMap g_p) := by
    have hare_sh' : AreHomotopic (SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv g)).edge)
        (SSet.yonedaEquiv.symm (edgeOfMap g_p).edge) := by
      have hg1 : SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv g)).edge = g :=
        Equiv.symm_apply_apply SSet.yonedaEquiv g
      have hg2 : SSet.yonedaEquiv.symm (edgeOfMap g_p).edge = g_p :=
        Equiv.symm_apply_apply SSet.yonedaEquiv g_p
      rwa [hg1, hg2]
    exact isNConnective_iff_of_areHomotopic hare_sh' ⊤
  -- Equivalence for the projective fibration `p`
  have hE_kan : objectwiseKanDiagrams T E := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
    (ProjectiveModel.bifibrant_evaluation (OpCat T)
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M E hcE hfE X).2
  have hY_kan : objectwiseKanDiagrams T Y := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
    (ProjectiveModel.bifibrant_evaluation (OpCat T)
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M Y hcY hfY X).2
  have hp_iff : diagramLocalWeakEquivalences T τ p ↔ IsNConnective ⊤ (edgeOfMap g_p) := by
    change LocalModelStructure.IsLocalEquivalence (robustVertexTopology T τ)
      ((diagramDegreeZeroRestriction T).map p) ↔ _
    rw [isLocalEquivalence_iff_hasLocalSimplicialLifts (robustVertexTopology T τ) _
      (fun c ↦ hE_kan (op (ofVertex c.unop)))
      (fun c ↦ hY_kan (op (ofVertex c.unop)))
      (fun c ↦ (fibration_iff _).2 (hp_proj (op (ofVertex c.unop))))]
    constructor
    · intro hlifts
      exact LocalModelStructure.isNConnective_top_iff'.2 fun m ↦
        isNConnective_of_hasLocalSimplicialLifts_enriched T τ M m hcE hfE hcY hfY hp_proj g_p hg_p
          hlifts
    · intro htop x k u v hsq
      exact strictLiftSieve_mem_of_isNConnective_top_enriched T τ M k hcE hfE hcY hfY hp_proj g_p
        hg_p htop x u v hsq
  change diagramLocalWeakEquivalences T τ f ↔ g ∈ infinityConnectiveEdges Shv
  rw [hloc_iff, hconn_iff, hp_iff]

/-- **Hypercompletion inversion characterization on sheaf-valued edges**: for any hypercompletion
reflector `L : Shv(N(T)) ⟶ Shv(N(T))^∧`, an edge `s` over `Shv(N(T))` lies in
`strictDiagramLocalEdges T τ M` if and only if its lift `g` in `Shv(N(T))` is inverted by `L`. -/
theorem mem_strictDiagramLocalEdges_iff_invertedBy_hypercompletion_of_lift
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {L : (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) ⟶
      (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L
      (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1})).ι)
    (s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M)
    (g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}))
    (hg : g ≫ (sheavesOnSite (enrichedNerveTopology T τ)).ι =
      s ≫ strictPrestackComparison T M) :
    s ∈ strictDiagramLocalEdges T τ M ↔ g ∈ invertedArrows L := by
  have hSh := isInfinityTopos_sheavesOnSite_enrichedNerveTopology T τ
  let : (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨-, hS⟩ := isKappaContinuousOfSize_and_mem_iff_of_reflector hSh.isPresentableQuasicategory
    hSh.isStronglySaturated_infinityConnectiveEdges
    hSh.isSmallGeneratedStronglySaturated_infinityConnectiveEdges hL
  have hff := isFullyFaithful_fullSubcategory_ι (hypercompleteObjects
    (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}))
  have hInv : g ∈ invertedArrows L ↔ g ∈ infinityConnectiveEdges _ := by
    rw [hS]
    exact (Set.ext_iff.1 (invertedArrows_comp_of_isFullyFaithful L hff) g).symm
  rw [hInv]
  exact mem_strictDiagramLocalEdges_iff_mem_infinityConnectiveEdges T τ M s g hg

end FibrantDiagonalAndHConn

/-! ### Section 5: Covering sieve strict models (`hT`) and sheaf-locality restriction (`hS`) -/

section SieveComparisonAndSheafRestriction

variable (T : SmallSimplicialCategory.{u})

/-- The component-union subcomplex of `x ⟶[SSet.{u}] c` cut out by a sieve `S` on
`of c : ComponentCategory.{u} T`. -/
abbrev sieveComponentSubcomplex {c : T} (S : Sieve (of (C := T) c)) (x : T) :
    (x ⟶[SSet.{u}] c).Subcomplex :=
  componentUnion (x ⟶[SSet.{u}] c)
    {α | S.arrows (show of (C := T) x ⟶ of c from α)}

/-- **Covering sieve subfunctor `sieveSubfunctor T S ⊆ strictRepresentable T c`** built via
`componentUnion` on mapping simplicial sets. -/
@[expose] def sieveSubfunctor {c : T} (S : Sieve (of (C := T) c)) :
    EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u} := by
  let val (x : OpCat T) : SSet.{u} := (sieveComponentSubcomplex T S x.unop).toSSet
  let inc (x : OpCat T) : val x ⟶ (x.unop ⟶[SSet.{u}] c) := (sieveComponentSubcomplex T S x.unop).ι
  have hrange (x y : OpCat T) :
      Subcomplex.range ((inc x ▷ (x ⟶[SSet.{u}] y)) ≫ eComp SSet.{u} (op c : OpCat T) x y) ≤
        sieveComponentSubcomplex T S y.unop := by
    change Subcomplex.range _ ≤ componentUnion _ _
    rw [range_le_componentUnion_iff]
    intro q
    induction q using π₀.rec with
    | mk p =>
      rcases p with ⟨f, g⟩
      rw [mapπ₀_mk]
      have hf : S.arrows (SimplicialComponents.homMk (C := T) f.1) :=
        (mem_componentUnion_vertex _ f.1).1 f.2
      have hcomp : π₀.mk ((eComp SSet.{u} y.unop x.unop c).app (op ⦋0⦌) (g, f.1)) =
          SimplicialComponents.homMk (C := T) g ≫ SimplicialComponents.homMk (C := T) f.1 :=
        (SimplicialComponents.homMk_comp (C := T) g f.1).symm
      change S.arrows (π₀.mk ((eComp SSet.{u} y.unop x.unop c).app (op ⦋0⦌) (g, f.1)))
      rw [hcomp]
      exact S.downward_closed hf _
  let act (x y : OpCat T) : val x ⊗ (x ⟶[SSet.{u}] y) ⟶ val y :=
    Subcomplex.lift ((inc x ▷ (x ⟶[SSet.{u}] y)) ≫ eComp SSet.{u} (op c : OpCat T) x y) (hrange x y)
  have hact_ι (x y : OpCat T) : act x y ≫ inc y =
      (inc x ▷ (x ⟶[SSet.{u}] y)) ≫ eComp SSet.{u} (op c : OpCat T) x y :=
    Subcomplex.lift_ι _ _
  exact
    { obj := val
      map := fun x y ↦ MonoidalClosed.curry (act x y)
      map_id := fun x ↦ by
        apply MonoidalClosed.uncurry_injective
        apply (cancel_mono (inc x)).1
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc,
          hact_ι]
        have h2 : MonoidalClosed.uncurry (eId SSet.{u} (val x)) = (ρ_ (val x)).hom := by
          apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; rintro ⟨a, _⟩; rfl
        rw [h2, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc]
        have hid : ((x.unop ⟶[SSet.{u}] c) ◁ eId SSet.{u} x) ≫
            eComp SSet.{u} (op c : OpCat T) x x = (ρ_ (x.unop ⟶[SSet.{u}] c)).hom :=
          ((Iso.inv_comp_eq (ρ_ (x.unop ⟶[SSet.{u}] c))).1
            (e_comp_id SSet.{u} (op c : OpCat T) x)).trans (Category.comp_id _)
        rw [hid, rightUnitor_naturality]
      map_comp := fun x y z ↦ by
        apply MonoidalClosed.uncurry_injective
        apply (cancel_mono (inc z)).1
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc,
          hact_ι]
        have hR : MonoidalClosed.uncurry ((MonoidalClosed.curry (act x y) ⊗ₘ
              MonoidalClosed.curry (act y z)) ≫ MonoidalClosed.comp (val x) (val y) (val z)) =
            (α_ (val x) (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).inv ≫
              (act x y ▷ (y ⟶[SSet.{u}] z)) ≫ act y z := by
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq,
            MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose, tensorHom_def,
            MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
            associator_inv_naturality_middle_assoc]
          have h1 : ((val x ◁ MonoidalClosed.curry (act x y)) ▷ (y ⟶[SSet.{u}] z)) ≫
              ((val x ⊗ (ihom (val x)).obj (val y)) ◁ MonoidalClosed.curry (act y z)) ≫
              ((ihom.ev (val x)).app (val y) ▷ (ihom (val y)).obj (val z)) ≫
              (ihom.ev (val y)).app (val z) =
            (act x y ▷ (y ⟶[SSet.{u}] z)) ≫ act y z := by
            rw [MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
            have ha1 : (val x ◁ MonoidalClosed.curry (act x y)) ≫ (ihom.ev (val x)).app (val y) =
                act x y := by rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
            have ha2 : (val y ◁ MonoidalClosed.curry (act y z)) ≫ (ihom.ev (val y)).app (val z) =
                act y z := by rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
            dsimp only [Functor.id_obj]
            rw [ha1, ha2]
          exact congrArg ((α_ _ _ _).inv ≫ ·) h1
        change (val x ◁ eComp SSet.{u} x y z) ≫ (inc x ▷ (x ⟶[SSet.{u}] z)) ≫
            eComp SSet.{u} (op c : OpCat T) x z =
          MonoidalClosed.uncurry ((MonoidalClosed.curry (act x y) ⊗ₘ
              MonoidalClosed.curry (act y z)) ≫ MonoidalClosed.comp (val x) (val y) (val z)) ≫ inc z
        rw [hR, Category.assoc, Category.assoc, hact_ι, ← Category.assoc (act x y ▷ _),
          ← MonoidalCategory.comp_whiskerRight, hact_ι, MonoidalCategory.comp_whiskerRight_assoc,
          ← Category.assoc (val x ◁ _), MonoidalCategory.whisker_exchange, Category.assoc,
          ← associator_inv_naturality_left_assoc]
        exact congrArg (inc x ▷ _ ≫ ·) (e_assoc SSet.{u} (op c : OpCat T) x y z).symm }

/-- Canonical strict monomorphism `sieveSubfunctor T S ⟶ strictRepresentable T c`. -/
@[expose] def sieveSubfunctorInclusion {c : T} (S : Sieve (of (C := T) c)) :
    sieveSubfunctor T S ⟶ strictRepresentable T c :=
  EnrichedFunctorCategory.homOfOrdinaryComponents
    (fun x ↦ (sieveComponentSubcomplex T S x.unop).ι)
    (fun x y ↦ by
      rw [eHomWhiskerLeft_sset_eq_ihom_map, eHomWhiskerRight_sset_eq_pre]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app]
      change MonoidalClosed.uncurry (MonoidalClosed.curry (Subcomplex.lift _ _)) ≫
          (sieveComponentSubcomplex T S y.unop).ι =
        ((sieveComponentSubcomplex T S x.unop).ι ▷ (x ⟶[SSet.{u}] y)) ≫
          MonoidalClosed.uncurry (MonoidalClosed.curry (eComp SSet.{u} (op c : OpCat T) x y))
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι])

@[simp]
theorem component_sieveSubfunctorInclusion {c : T} (S : Sieve (of (C := T) c)) (x : OpCat T) :
    EnrichedFunctorCategory.component (sieveSubfunctorInclusion T S) x =
      (sieveComponentSubcomplex T S x.unop).ι :=
  EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ x

/-- Every component-union inclusion `(componentUnion X P).ι` is a Kan fibration. -/
theorem fibration_componentUnion_ι {X : SSet.{u}} (P : Set (π₀ X)) :
    Fibration (componentUnion X P).ι := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  have hsurj : Function.Surjective (mapπ₀ (horn (n + 1) k).ι) := by
    intro q
    induction q using π₀.rec with
    | mk v =>
      let vk : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm k
      have hmem : vk ∈ (horn (n + 1) k).obj (op ⦋0⦌) := by
        rw [SSet.mem_horn_iff_notMem_range]
        obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ k := by
          by_cases hk : k = 0
          · exact ⟨1, by rw [hk]; intro h; have h' := congrArg Fin.val h; simp at h'⟩
          · exact ⟨0, Ne.symm hk⟩
        exact ⟨j, hj, fun ⟨i, hi⟩ ↦ hj (by fin_cases i; exact hi.symm)⟩
      refine ⟨π₀.mk ⟨vk, hmem⟩, ?_⟩
      rw [mapπ₀_mk]
      have hconn : ∀ (a b : Fin (n + 2)),
          π₀.mk (X := (Δ[n + 1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm a) =
          π₀.mk (X := (Δ[n + 1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm b) := by
        intro a b
        have h0 : ∀ c : Fin (n + 2),
            π₀.mk (X := (Δ[n + 1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) =
            π₀.mk (X := (Δ[n + 1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm c) := fun c ↦ by
          let f : ⦋1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.mkHom
            { toFun := fun j ↦ if j = 0 then 0 else c
              monotone' := fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all }
          exact π₀.sound (Edge.mk (stdSimplex.objEquiv.symm f)
            (by apply stdSimplex.obj₀Equiv.injective; rfl)
            (by apply stdSimplex.obj₀Equiv.injective; rfl))
        exact (h0 a).symm.trans (h0 b)
      have hv : v = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv v) :=
        (stdSimplex.obj₀Equiv.symm_apply_apply v).symm
      conv_rhs => rw [hv]
      exact hconn k (stdSimplex.obj₀Equiv v)
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨l, ⟨hl₁, hl₂⟩, -⟩ := existsUnique_lift_componentUnion P (horn (n + 1) k).ι hsurj sq.w
  exact ⟨⟨{ l := l, fac_left := hl₁, fac_right := hl₂ }⟩⟩

/-- `sieveSubfunctorInclusion T S` is a projective fibration. -/
theorem projectiveFibrations_sieveSubfunctorInclusion {c : T} (S : Sieve (of (C := T) c)) :
    EnrichedFunctorCategory.projectiveFibrations (sieveSubfunctorInclusion T S) := by
  intro x
  rw [component_sieveSubfunctorInclusion]
  exact (SSet.modelCategoryQuillen.fibration_iff _).1 (fibration_componentUnion_ι _)

/-- When `T` is locally Kan, `sieveSubfunctor T S` is objectwise Kan (hence projectively fibrant). -/
theorem sieveSubfunctor_objectwiseKan [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    {c : T} (S : Sieve (of (C := T) c)) :
    objectwiseKanDiagrams T (sieveSubfunctor T S) := by
  intro x
  let : Fibration (sieveComponentSubcomplex T S x.unop).ι := fibration_componentUnion_ι _
  let : IsFibrant (x.unop ⟶[SSet.{u}] c) := (isFibrant_iff_kanComplex_sset _).2 (hT x.unop c)
  exact (isFibrant_iff_kanComplex_sset _).1 (isFibrant_of_fibration (sieveComponentSubcomplex T S x.unop).ι)

private theorem surjective_mapπ₀_boundary_succ (m : ℕ) :
    Function.Surjective (mapπ₀ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι) := by
  intro q
  induction q using π₀.rec with
  | mk w =>
    have hmem : w ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      let j0 : Fin (m + 2) := stdSimplex.obj₀Equiv w
      obtain ⟨j, hj⟩ : ∃ j : Fin (m + 2), j ≠ j0 := by
        by_cases h0 : j0 = 0
        · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
        · exact ⟨0, Ne.symm h0⟩
      exact ⟨j, fun ⟨i, hi⟩ ↦ hj (by fin_cases i; exact hi.symm)⟩
    exact ⟨π₀.mk ⟨w, hmem⟩, rfl⟩

private theorem sieveImage_strictLiftSieve_sieveSubfunctor_succ
    {c : T} (S : Sieve (of (C := T) c))
    (x : vertexCategory T) (m : ℕ)
    (u : (∂Δ[m + 1] : SSet.{u}) ⟶ ((sieveSubfunctor T S).toEnrichedFunctor.obj (op (ofVertex x))))
    (v : (Δ[m + 1] : SSet.{u}) ⟶ ((strictRepresentable T c).toEnrichedFunctor.obj (op (ofVertex x))))
    (hsq : (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ v =
      u ≫ SimplicialPresheafDiagram.component
        ((simplicialPresheafDiagramEquiv T).inverse.map (sieveSubfunctorInclusion T S))
        (ofVertex x)) :
    sieveImage T (strictLiftSieve
      ((degreeZeroRestriction T).map
        ((simplicialPresheafDiagramEquiv T).inverse.map (sieveSubfunctorInclusion T S))) u v) = ⊤ := by
  let E' : SimplicialPresheafDiagram T := ⟨(sieveSubfunctor T S).toEnrichedFunctor⟩
  let B' : SimplicialPresheafDiagram T := ⟨(strictRepresentable T c).toEnrichedFunctor⟩
  let p' : E' ⟶ B' := (simplicialPresheafDiagramEquiv T).inverse.map (sieveSubfunctorInclusion T S)
  have hp_app (z : T) : ((degreeZeroRestriction T).map p').app (op (toVertex z)) =
      (sieveComponentSubcomplex T S z).ι :=
    (degreeZeroRestriction_map_app T p' (op (toVertex z))).trans
      (component_sieveSubfunctorInclusion T S (op z))
  ext y α
  simp only [Sieve.top_apply, iff_true, mem_sieveImage_iff]
  obtain ⟨y', rfl⟩ : ∃ y' : T, of (C := T) y' = y := ⟨y, rfl⟩
  obtain ⟨g, rfl⟩ := SimplicialComponents.homMk_surjective (C := T) y' (ofVertex x) α
  let g_v : toVertex y' ⟶ x := g
  refine ⟨g_v, rfl, ?_⟩
  have hsq_g : (u ≫ ((degreeZeroRestriction T).obj E').map g_v.op) ≫
        (sieveComponentSubcomplex T S y').ι =
      (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫
        (v ≫ ((degreeZeroRestriction T).obj B').map g_v.op) := by
    have hnat := ((degreeZeroRestriction T).map p').naturality g_v.op
    rw [← hp_app y', Category.assoc, hnat, ← Category.assoc, degreeZeroRestriction_map_app,
      ← hsq, Category.assoc]
  obtain ⟨l, ⟨hl₁, hl₂⟩, -⟩ :=
    existsUnique_lift_componentUnion (X := y' ⟶[SSet.{u}] c)
      (S := {α | S.arrows (show of (C := T) y' ⟶ of c from α)})
      (i := (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι)
      (hi := surjective_mapπ₀_boundary_succ m) (w := hsq_g)
  refine ⟨l, hl₁, ?_⟩
  rw [hp_app y']; exact hl₂

/-- **Covering sieve inclusions are enriched local weak equivalences**: whenever `T` is locally Kan
and `S ∈ τ (of c)`, `sieveSubfunctorInclusion T S` lies in `diagramLocalWeakEquivalences T τ`. -/
theorem diagramLocalWeakEquivalences_sieveSubfunctorInclusion
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    {c : T} {S : Sieve (of (C := T) c)} (hS : S ∈ τ (of c)) :
    diagramLocalWeakEquivalences T τ (sieveSubfunctorInclusion T S) := by
  let E' : SimplicialPresheafDiagram T := ⟨(sieveSubfunctor T S).toEnrichedFunctor⟩
  let B' : SimplicialPresheafDiagram T := ⟨(strictRepresentable T c).toEnrichedFunctor⟩
  let p' : E' ⟶ B' := (simplicialPresheafDiagramEquiv T).inverse.map (sieveSubfunctorInclusion T S)
  have hp_app (z : T) : ((degreeZeroRestriction T).map p').app (op (toVertex z)) =
      (sieveComponentSubcomplex T S z).ι :=
    (degreeZeroRestriction_map_app T p' (op (toVertex z))).trans
      (component_sieveSubfunctorInclusion T S (op z))
  change enrichedLocalWeakEquivalences T τ p'
  rw [enrichedLocalWeakEquivalences_iff_sieveImage_mem T τ p'
    (fun x ↦ sieveSubfunctor_objectwiseKan T S (op x))
    (fun x ↦ hT x c)
    (fun x ↦ projectiveFibrations_sieveSubfunctorInclusion T S (op x))]
  intro x n u v hsq
  cases n with
  | zero =>
    let f : (ofVertex x ⟶[SSet.{u}] c) _⦋0⦌ := SSet.yonedaEquiv v
    have hPull : S.pullback (SimplicialComponents.homMk (C := T) f) ∈ τ (of (ofVertex x)) :=
      τ.pullback_stable (SimplicialComponents.homMk (C := T) f) hS
    refine τ.superset_covering ?_ hPull
    intro y α hα
    obtain ⟨y', rfl⟩ : ∃ y' : T, of (C := T) y' = y := ⟨y, rfl⟩
    obtain ⟨g, rfl⟩ := SimplicialComponents.homMk_surjective (C := T) y' (ofVertex x) α
    rw [mem_sieveImage_iff]
    let g_v : toVertex y' ⟶ x := g
    refine ⟨g_v, rfl, ?_⟩
    have hcomp_mem : (eComp SSet.{u} y' (ofVertex x) c).app (op ⦋0⦌) (g, f) ∈
        (sieveComponentSubcomplex T S y').obj (op ⦋0⦌) := by
      rw [mem_componentUnion_vertex]
      have hcomp : π₀.mk ((eComp SSet.{u} y' (ofVertex x) c).app (op ⦋0⦌) (g, f)) =
          SimplicialComponents.homMk (C := T) g ≫ SimplicialComponents.homMk (C := T) f :=
        (SimplicialComponents.homMk_comp (C := T) g f).symm
      change S.arrows (π₀.mk ((eComp SSet.{u} y' (ofVertex x) c).app (op ⦋0⦌) (g, f)))
      rw [hcomp]
      exact hα
    have hv_act : SSet.yonedaEquiv (v ≫ ((degreeZeroRestriction T).obj B').map g_v.op) =
        (eComp SSet.{u} y' (ofVertex x) c).app (op ⦋0⦌) (g, f) := by
      rw [SSet.yonedaEquiv_comp]
      change (degreeZeroActionMap T B' g).app (op ⦋0⦌) f = _
      change (MonoidalClosed.uncurry ((strictRepresentable T c).toEnrichedFunctor.map
        (op (ofVertex x)) (op y'))).app (op ⦋0⦌)
          ⟨f, (y' ⟶[SSet.{u}] ofVertex x).map (SimplexCategory.isTerminalZero.op.to (op ⦋0⦌)) g⟩ = _
      have hu : MonoidalClosed.uncurry ((strictRepresentable T c).toEnrichedFunctor.map
          (op (ofVertex x)) (op y')) = eComp SSet.{u} (op c : OpCat T) (op (ofVertex x)) (op y') :=
        MonoidalClosed.uncurry_curry _
      rw [hu]
      have h0 : SimplexCategory.isTerminalZero.op.to (op ⦋0⦌) = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
      rw [h0, ConcreteCategory.congr_hom ((y' ⟶[SSet.{u}] ofVertex x).map_id (op ⦋0⦌)) g]
      rfl
    let l : (Δ[0] : SSet.{u}) ⟶ (sieveComponentSubcomplex T S y').toSSet :=
      SSet.yonedaEquiv.symm ⟨(eComp SSet.{u} y' (ofVertex x) c).app (op ⦋0⦌) (g, f), hcomp_mem⟩
    refine ⟨l, isInitialBoundaryZero.hom_ext _ _, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, hv_act, hp_app y']
    change (sieveComponentSubcomplex T S y').ι.app (op ⦋0⦌)
        (SSet.yonedaEquiv (SSet.yonedaEquiv.symm
          ⟨(eComp SSet.{u} y' (ofVertex x) c).app (op ⦋0⦌) (g, f), hcomp_mem⟩)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  | succ m =>
    rw [sieveImage_strictLiftSieve_sieveSubfunctor_succ T S x m u v hsq]
    exact τ.top_mem _

/-- Every component-union inclusion `(componentUnion X P).ι` of a Kan complex `X` is a
`(-1)`-truncated Kan map. -/
theorem isTruncatedKanMap_neg_one_componentUnion_ι {X : SSet.{u}} [X.KanComplex] (P : Set (π₀ X)) :
    letI : (componentUnion X P).toSSet.KanComplex := by
      let : Fibration (componentUnion X P).ι := fibration_componentUnion_ι P
      let : IsFibrant X := (isFibrant_iff_kanComplex_sset X).2 inferInstance
      exact (isFibrant_iff_kanComplex_sset _).1 (isFibrant_of_fibration (componentUnion X P).ι)
    IsTruncatedKanMap (-1) (componentUnion X P).ι := by
  classical
  let : Fibration (componentUnion X P).ι := fibration_componentUnion_ι P
  let : IsFibrant X := (isFibrant_iff_kanComplex_sset X).2 inferInstance
  let : (componentUnion X P).toSSet.KanComplex :=
    (isFibrant_iff_kanComplex_sset _).1 (isFibrant_of_fibration (componentUnion X P).ι)
  rw [isTruncatedKanMap_neg_one_iff_exists_discreteFiber]
  let χ : X ⟶ (discreteKan (ULift.{u} Bool)).obj :=
    componentLabel X ≫ (SimplicialObject.const (Type u)).map
      (TypeCat.ofHom fun c : π₀ X ↦ ULift.up (decide (c ∈ P)))
  have hmem_fib : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n),
      x ∈ (componentUnion X P).obj n ↔ x ∈ (discreteFiber χ ⟨true⟩).obj n := by
    intro n x
    change (∀ v : ⦋0⦌ ⟶ n.unop, π₀.mk (X.map v.op x) ∈ P) ↔
      ULift.up (decide (π₀.mk (X.map (⦋0⦌.const n.unop 0).op x) ∈ P)) = ULift.up true
    constructor
    · intro hx
      have h0 := hx (⦋0⦌.const n.unop 0)
      simp [h0]
    · intro hx v
      have h0 : π₀.mk (X.map (⦋0⦌.const n.unop 0).op x) ∈ P :=
        of_decide_eq_true (congrArg ULift.down hx)
      have heq : π₀.mk (X.map (⦋0⦌.const n.unop 0).op x) = π₀.mk (X.map v.op x) := by
        let i : Fin (n.unop.len + 1) := v.toOrderHom 0
        let f : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkHom
          { toFun := fun j ↦ if j = 0 then 0 else i
            monotone' := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all }
        refine π₀.sound (Edge.mk (X.map f.op x) ?_ ?_)
        · have hf1 : SimplexCategory.δ (1 : Fin 2) ≫ f = ⦋0⦌.const n.unop 0 := by
            ext j; fin_cases j; rfl
          change X.map (SimplexCategory.δ (1 : Fin 2)).op (X.map f.op x) = _
          rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp, hf1]
        · have hf0 : SimplexCategory.δ (0 : Fin 2) ≫ f = v := by
            ext j; fin_cases j; rfl
          change X.map (SimplexCategory.δ (0 : Fin 2)).op (X.map f.op x) = _
          rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp, hf0]
      rwa [← heq]
  have hsub : componentUnion X P = discreteFiber χ ⟨true⟩ := by
    ext n x
    exact hmem_fib n x
  have hrange : Subcomplex.range (componentUnion X P).ι ≤ discreteFiber χ ⟨true⟩ := by
    rw [← hsub]
    rintro n _ ⟨y, rfl⟩
    exact y.2
  let g : (componentUnion X P).toSSet ⟶ (discreteFiber χ ⟨true⟩).toSSet :=
    Subcomplex.lift (componentUnion X P).ι hrange
  have hbij (n : SimplexCategoryᵒᵖ) : Function.Bijective (g.app n) := by
    constructor
    · intro a b hab
      have h1 : (g ≫ (discreteFiber χ ⟨true⟩).ι).app n a =
          (g ≫ (discreteFiber χ ⟨true⟩).ι).app n b :=
        congrArg (fun z ↦ ((discreteFiber χ ⟨true⟩).ι.app n z)) hab
      rw [Subcomplex.lift_ι] at h1
      exact Subtype.ext h1
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, (hmem_fib n x).2 hx⟩, Subtype.ext rfl⟩
  have : ∀ n, IsIso (g.app n) := fun n ↦ (isIso_iff_bijective _).2 (hbij n)
  have : IsIso g := NatIso.isIso_of_isIso_app g
  exact ⟨χ, g, Subcomplex.lift_ι _ _, hasSimplicialHomotopyInverse_of_isIso g⟩

private theorem isTruncatedKanMap_neg_one_comp_of_weakEquiv {X Y Z : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex]
    {q : X ⟶ Y} {i : Y ⟶ Z} (hq : weakEquivalences SSet.{u} q) (hi : IsTruncatedKanMap (-1) i) :
    IsTruncatedKanMap (-1) (q ≫ i) := by
  let X' : KanCat.{u} := ⟨X, inferInstance⟩
  let Y' : KanCat.{u} := ⟨Y, inferInstance⟩
  let Z' : KanCat.{u} := ⟨Z, inferInstance⟩
  let q' : X' ⟶ Y' := ObjectProperty.homMk q
  let i' : Y' ⟶ Z' := ObjectProperty.homMk i
  have hq_iso : IsIso (SSet.HomotopyCategory.homMk (spacesEdge q)) := by
    rw [spacesEdge_eq_spacesEdgeOfHom, isIso_homMk_spacesEdgeOfHom_iff]; exact hq
  rw [← isTruncatedMorphism_spacesEdge_iff] at hi ⊢
  have hcomp : SSet.HomotopyCategory.homMk (spacesEdge q) ≫
        SSet.HomotopyCategory.homMk (spacesEdge i) =
      SSet.HomotopyCategory.homMk (spacesEdge (q ≫ i)) := by
    simp only [spacesEdge_eq_spacesEdgeOfHom]
    exact (homMk_spacesEdgeOfHom_comp q' i').symm
  exact (isMonomorphism_comp_iff hi hcomp).2 (isMonomorphism_of_isIso (spacesEdge q) hq_iso)

private theorem isMonomorphism_sieveStrictEdge_comp_strictPrestackComparison
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {c : T} (S : Sieve (of (C := T) c))
    {QS : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcQS : letI := M.model; IsCofibrant QS) (hfQS : letI := M.model; IsFibrant QS)
    (qS : QS ⟶ sieveSubfunctor T S)
    (hqS_weq : EnrichedFunctorCategory.diagramWeakEquivalences qS) :
    IsMonomorphism (edgeOfMap (strictBifibrantArrow T M hcQS hfQS
        (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c)
        (qS ≫ sieveSubfunctorInclusion T S) ≫ strictPrestackComparison T M)) := by
  let := M.model
  let θ := strictPrestackComparison T M
  let hcRep := strictRepresentable_isCofibrant T M c
  let hfRep := strictRepresentable_isFibrant T M c
  let aS : QS ⟶ strictRepresentable T c := qS ≫ sieveSubfunctorInclusion T S
  let s := strictBifibrantArrow T M hcQS hfQS hcRep hfRep aS
  let w := s ≫ θ
  have hQS_kan : objectwiseKanDiagrams T QS := fun X ↦ (isFibrant_iff_kanComplex_sset _).1
    (ProjectiveModel.bifibrant_evaluation (OpCat T)
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M QS hcQS hfQS X).2
  have hS_kan : objectwiseKanDiagrams T (sieveSubfunctor T S) :=
    sieveSubfunctor_objectwiseKan T S
  have hRep_kan : objectwiseKanDiagrams T (strictRepresentable T c) := fun X ↦ hT X.unop c
  change IsTruncatedMorphism (-1) (edgeOfMap w)
  rw [isTruncatedMorphism_functorSpaces_iff_forall (k := -1) (by norm_num)]
  intro v
  rcases v with ⟨v'⟩
  obtain ⟨v₀, rfl⟩ := SSet.opObjEquiv.symm.surjective v'
  obtain ⟨d, rfl⟩ := exists_nerveVertex T v₀
  have hEq : IsTruncatedMorphism (-1)
      (spacesEdgeOfHom (presheaves.kanValueMap (edgeOfMap w) (nerveVertex T d))) →
      IsTruncatedMorphism (-1)
        ((edgeOfMap w).map (evalAtVertex (printedYonedaEvaluationVertex (nerveVertex T d)) spaces.{u})) :=
    fun h ↦ LocalModelStructure.isTruncatedMorphism_of_edge_eq
      (presheaves.spacesEdgeOfHom_kanValueMap (edgeOfMap w) (nerveVertex T d)) h
  apply hEq
  rw [show presheaves.kanValueMap (edgeOfMap w) (nerveVertex T d) =
      ObjectProperty.homMk (presheaves.kanValueMap (edgeOfMap w) (nerveVertex T d)).hom from rfl,
    ← spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_spacesEdge_iff]
  have hEdge_eq : (edgeOfMap w).edge = ((strictBifibrantEdge T M hcQS hfQS hcRep hfRep aS).map θ).edge := by
    change SSet.yonedaEquiv (s ≫ θ) = θ.app (op ⦋1⦌) _
    rw [SSet.yonedaEquiv_comp]
    dsimp only [s]
    rw [strictBifibrantArrow, Equiv.apply_symm_apply]
    rfl
  have hVal_eq : ∀ {x₁ y₁ x₂ y₂ : (presheaves (simplicialNerveFunctor.obj T)) _⦋0⦌}
      (e₁ : (presheaves (simplicialNerveFunctor.obj T)).Edge x₁ y₁)
      (e₂ : (presheaves (simplicialNerveFunctor.obj T)).Edge x₂ y₂),
      e₁.edge = e₂.edge →
      IsTruncatedKanMap (-1) (presheaves.kanValueMap e₂ (nerveVertex T d)).hom →
      IsTruncatedKanMap (-1) (presheaves.kanValueMap e₁ (nerveVertex T d)).hom := by
    rintro x₁ y₁ x₂ y₂ e₁ e₂ he h2
    obtain rfl : x₁ = x₂ := e₁.src_eq.symm.trans (he ▸ e₂.src_eq)
    obtain rfl : y₁ = y₂ := e₁.tgt_eq.symm.trans (he ▸ e₂.tgt_eq)
    obtain rfl : e₁ = e₂ := Edge.ext he
    exact h2
  refine hVal_eq _ _ hEdge_eq ?_
  rw [kanValueMap_strictPrestackComparison_hom]
  have hcomp_tr : ∀ {X₁ Y₁ X₂ Y₂ : SSet.{u}} [X₁.KanComplex] [Y₁.KanComplex]
      [X₂.KanComplex] [Y₂.KanComplex] (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : X₂ ⟶ Y₂),
      IsTruncatedKanMap (-1) f →
      IsTruncatedKanMap (-1) (eqToHom hX ≫ f ≫ eqToHom hY.symm) := by
    rintro _ _ _ _ _ _ _ _ rfl rfl f hf; simpa using hf
  let : (QS.toEnrichedFunctor.obj (op d)).KanComplex := hQS_kan (op d)
  let : ((sieveSubfunctor T S).toEnrichedFunctor.obj (op d)).KanComplex := hS_kan (op d)
  let : ((strictRepresentable T c).toEnrichedFunctor.obj (op d)).KanComplex := hRep_kan (op d)
  refine hcomp_tr (kanValue_strictPrestackComparison_vertex T M hcQS hfQS d)
    (kanValue_strictPrestackComparison_vertex T M hcRep hfRep d)
    (EnrichedFunctorCategory.component aS (op d)) ?_
  rw [show EnrichedFunctorCategory.component aS (op d) =
      EnrichedFunctorCategory.component qS (op d) ≫ (sieveComponentSubcomplex T S d).ι from by
    rw [EnrichedFunctorCategory.component_comp, component_sieveSubfunctorInclusion]]
  exact isTruncatedKanMap_neg_one_comp_of_weakEquiv (hqS_weq (op d))
    (isTruncatedKanMap_neg_one_componentUnion_ι _)

private theorem edgeSource_strictBifibrantArrow_comp
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {F G : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcF : letI := M.model; IsCofibrant F) (hfF : letI := M.model; IsFibrant F)
    (hcG : letI := M.model; IsCofibrant G) (hfG : letI := M.model; IsFibrant G)
    (a : F ⟶ G) {Y : SSet.{u + 1}} (f : strictDiagramBifibrantNerve T M ⟶ Y) :
    edgeSource (strictBifibrantArrow T M hcF hfF hcG hfG a ≫ f) =
      f.app (op ⦋0⦌) (strictBifibrantVertex T M hcF hfF) := by
  have h0 : edgeSource (strictBifibrantArrow T M hcF hfF hcG hfG a) =
      strictBifibrantVertex T M hcF hfF := by
    have h1 : edgeSource (strictBifibrantArrow T M hcF hfF hcG hfG a) =
        (strictDiagramBifibrantNerve T M).δ 1
          (SSet.yonedaEquiv (strictBifibrantArrow T M hcF hfF hcG hfG a)) :=
      (edge_δ_one (strictBifibrantArrow T M hcF hfF hcG hfG a)).symm
    rw [h1, strictBifibrantArrow, Equiv.apply_symm_apply]
    exact (strictBifibrantEdge T M hcF hfF hcG hfG a).src_eq
  change f.app (op ⦋0⦌) (edgeSource (strictBifibrantArrow T M hcF hfF hcG hfG a)) = _
  rw [h0]

private theorem arrowIso_of_representableSubobject_homotopySieve_eq
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] {c : T}
    {wMap t : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (simplicialNerveFunctor.obj T)}
    (hwMap_tgt : edgeTarget wMap = printedYonedaVertex (nerveVertex T c))
    (ht_tgt : edgeTarget t = printedYonedaVertex (nerveVertex T c))
    (hwMap_mono : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv wMap)))
    (ht_mono : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv t)))
    (hsieve : homotopySieveOfArrow wMap hwMap_tgt = homotopySieveOfArrow t ht_tgt) :
    Nonempty (arrowOf wMap ≅ arrowOf t) := by
  let u₁ : RepresentableSubobject (nerveVertex T c) := ⟨wMap, hwMap_tgt, hwMap_mono⟩
  let u₂ : RepresentableSubobject (nerveVertex T c) := ⟨t, ht_tgt, ht_mono⟩
  obtain ⟨eSrc, heSrc⟩ := representableSubobject_equiv_of_homotopySieve_eq
    (u₁ := u₁) (u₂ := u₂) hsieve
  refine ⟨Arrow.isoMk eSrc (eqToIso (congrArg HomotopyCategory.mk (hwMap_tgt.trans ht_tgt.symm))) ?_⟩
  have hconv : ∀ (u : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (simplicialNerveFunctor.obj T)),
      homMk (HypercompletePresentation.vertexEdge u) = homMk (edgeOfMap u) := fun _ ↦ congrArg _ rfl
  change eSrc.hom ≫ homMk (HypercompletePresentation.vertexEdge t) =
    homMk (HypercompletePresentation.vertexEdge wMap) ≫
      eqToHom (congrArg HomotopyCategory.mk (hwMap_tgt.trans ht_tgt.symm))
  rw [hconv wMap, hconv t]
  have h4 := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk ht_tgt.symm)) heSrc
  simpa [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using h4

private theorem kanValueMap_of_edge_eq
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex] (d : T)
    {u₁ v₁ u₂ v₂ : (presheaves (simplicialNerveFunctor.obj T)) _⦋0⦌}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (a : (presheaves (simplicialNerveFunctor.obj T)).Edge u₁ v₁)
    (b : (presheaves (simplicialNerveFunctor.obj T)).Edge u₂ v₂)
    (hab : a.edge = b.edge) :
    (presheaves.kanValueMap a (nerveVertex T d)).hom =
      eqToHom (congrArg (fun W ↦ (presheaves.kanValue W (nerveVertex T d)).obj) hu) ≫
        (presheaves.kanValueMap b (nerveVertex T d)).hom ≫
        eqToHom (congrArg (fun W ↦ (presheaves.kanValue W (nerveVertex T d)).obj) hv.symm) := by
  subst hu; subst hv
  rw [Edge.ext hab]; simp

private theorem degreeZeroActionMap_strictRepresentable_eId {c d : T}
    (g : (d ⟶[SSet.{u}] c) _⦋0⦌) :
    (degreeZeroActionMap T (⟨(strictRepresentable T c).toEnrichedFunctor⟩ :
      SimplicialPresheafDiagram T) g).app (op ⦋0⦌) ((eId SSet.{u} c).app (op ⦋0⦌) PUnit.unit) = g := by
  have h0 : SimplexCategory.isTerminalZero.op.to (op ⦋0⦌) = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
  have hu : MonoidalClosed.uncurry ((strictRepresentable T c).toEnrichedFunctor.map (op c) (op d)) =
      eComp SSet.{u} (op c : OpCat T) (op c) (op d) := MonoidalClosed.uncurry_curry _
  change (MonoidalClosed.uncurry ((strictRepresentable T c).toEnrichedFunctor.map (op c) (op d))).app
    (op ⦋0⦌) ⟨(eId SSet.{u} c).app (op ⦋0⦌) PUnit.unit,
      (d ⟶[SSet.{u}] c).map (SimplexCategory.isTerminalZero.op.to (op ⦋0⦌)) g⟩ = g
  rw [hu, h0, ConcreteCategory.congr_hom ((d ⟶[SSet.{u}] c).map_id (op ⦋0⦌)) g]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} d c) (op ⦋0⦌)) g

private theorem kanValueMap_sieveStrictEdge_hom
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {c d : T} {QS : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcQS : letI := M.model; IsCofibrant QS) (hfQS : letI := M.model; IsFibrant QS)
    (aS : QS ⟶ strictRepresentable T c)
    (wEdge : (presheaves (simplicialNerveFunctor.obj T)).Edge
      (edgeSource (strictBifibrantArrow T M hcQS hfQS
        (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c) aS ≫
        strictPrestackComparison T M))
      (strictPrestackRepresentableImage T M c))
    (hwEdge_eq : wEdge.edge =
      ((strictBifibrantEdge T M hcQS hfQS
        (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c) aS).map
        (strictPrestackComparison T M)).edge) :
    (presheaves.kanValueMap wEdge (nerveVertex T d)).hom =
      eqToHom ((congrArg (fun U ↦ (presheaves.kanValue U (nerveVertex T d)).obj)
          (edgeSource_strictBifibrantArrow_comp T M hcQS hfQS
            (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c) aS
            (strictPrestackComparison T M))).trans
        (kanValue_strictPrestackComparison_vertex T M hcQS hfQS d)) ≫
        EnrichedFunctorCategory.component aS (op d) ≫
        eqToHom (kanValue_strictPrestackComparison_vertex T M
          (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c) d).symm := by
  have hsrc_w := edgeSource_strictBifibrantArrow_comp T M hcQS hfQS
    (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c) aS
    (strictPrestackComparison T M)
  have h1 := kanValueMap_of_edge_eq T d hsrc_w rfl wEdge
    ((strictBifibrantEdge T M hcQS hfQS
      (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c) aS).map
      (strictPrestackComparison T M)) hwEdge_eq
  rw [h1, kanValueMap_strictPrestackComparison_hom T M hcQS hfQS
    (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c) aS d]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

private theorem range_mapπ₀_eqToHom_iff {X₁ Y₁ X₂ Y₂ : SSet.{u}}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (φ : X₂ ⟶ Y₂) (z : π₀ Y₂) :
    (mapπ₀ (eqToHom hY.symm) z ∈ Set.range (mapπ₀ (eqToHom hX ≫ φ ≫ eqToHom hY.symm))) ↔
      (z ∈ Set.range (mapπ₀ φ)) := by
  subst hX; subst hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, mapπ₀_id_apply]

private theorem mem_range_kanValueMap_sieveStrictEdge_iff
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {c d : T}
    (RHo : Sieve (HomotopyCategory.mk (X := simplicialNerveFunctor.obj T) (nerveVertex T c)))
    {QS : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcQS : letI := M.model; IsCofibrant QS) (hfQS : letI := M.model; IsFibrant QS)
    (qS : QS ⟶ sieveSubfunctor T (componentSieveOfNerveSieve T RHo))
    (hqS_weq : EnrichedFunctorCategory.diagramWeakEquivalences qS)
    (wEdge : (presheaves (simplicialNerveFunctor.obj T)).Edge
      (edgeSource (strictBifibrantArrow T M hcQS hfQS
        (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c)
        (qS ≫ sieveSubfunctorInclusion T (componentSieveOfNerveSieve T RHo)) ≫
        strictPrestackComparison T M))
      (strictPrestackRepresentableImage T M c))
    (hwEdge_eq : wEdge.edge =
      ((strictBifibrantEdge T M hcQS hfQS
        (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c)
        (qS ≫ sieveSubfunctorInclusion T (componentSieveOfNerveSieve T RHo))).map
        (strictPrestackComparison T M)).edge)
    (g : (d ⟶[SSet.{u}] c) _⦋0⦌) :
    mapπ₀ (presheaves.kanRestriction (strictPrestackRepresentableImage T M c)
        (nerveEdgeOfVertexHom T g)).hom
      (strictRepresentableIdentityClass T M c) ∈
      Set.range (mapπ₀ (presheaves.kanValueMap wEdge (nerveVertex T d)).hom) ↔
    RHo.arrows (homMk (nerveEdgeOfVertexHom T g)) := by
  let S := componentSieveOfNerveSieve T RHo
  let hcRep := strictRepresentable_isCofibrant T M c
  let hfRep := strictRepresentable_isFibrant T M c
  let aS : QS ⟶ strictRepresentable T c := qS ≫ sieveSubfunctorInclusion T S
  have hRest : (presheaves.kanRestriction (strictPrestackRepresentableImage T M c)
        (nerveEdgeOfVertexHom T g)).hom =
      eqToHom (kanValue_strictPrestackComparison_vertex T M hcRep hfRep c) ≫
        degreeZeroActionMap T ⟨(strictRepresentable T c).toEnrichedFunctor⟩ g ≫
        eqToHom (kanValue_strictPrestackComparison_vertex T M hcRep hfRep d).symm :=
    kanRestriction_strictPrestackComparison_hom T M hcRep hfRep g
  rw [strictRepresentableIdentityClass, hRest,
    kanValueMap_sieveStrictEdge_hom T M (d := d) hcQS hfQS aS wEdge hwEdge_eq]
  have hL_id := degreeZeroActionMap_strictRepresentable_eId T g
  have h1_rhs : mapπ₀ (eqToHom (kanValue_strictPrestackComparison_vertex T M hcRep hfRep c) ≫
        degreeZeroActionMap T ⟨(strictRepresentable T c).toEnrichedFunctor⟩ g ≫
        eqToHom (kanValue_strictPrestackComparison_vertex T M hcRep hfRep d).symm)
      (mapπ₀ (eqToHom (kanValue_strictPrestackComparison_vertex T M hcRep hfRep c).symm)
        (π₀.mk ((eId SSet.{u} c).app (op ⦋0⦌) PUnit.unit))) =
      mapπ₀ (eqToHom (kanValue_strictPrestackComparison_vertex T M hcRep hfRep d).symm)
        (π₀.mk g) := by
    simp only [← mapπ₀_comp_apply, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [mapπ₀_comp_apply, mapπ₀_mk]
    exact congrArg (fun x ↦ mapπ₀
      (eqToHom (kanValue_strictPrestackComparison_vertex T M hcRep hfRep d).symm) (π₀.mk x)) hL_id
  rw [h1_rhs, range_mapπ₀_eqToHom_iff _
    (kanValue_strictPrestackComparison_vertex T M hcRep hfRep d)
    (EnrichedFunctorCategory.component aS (op d)) (π₀.mk g)]
  rw [show EnrichedFunctorCategory.component aS (op d) =
      EnrichedFunctorCategory.component qS (op d) ≫ (sieveComponentSubcomplex T S d).ι from by
    rw [EnrichedFunctorCategory.component_comp, component_sieveSubfunctorInclusion]]
  have hq_surj : Function.Surjective (mapπ₀ (EnrichedFunctorCategory.component qS (op d))) :=
    ((isIso_iff_bijective (π₀Functor.map _)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _ (hqS_weq (op d)))).2
  have hrange_comp : Set.range (mapπ₀ (EnrichedFunctorCategory.component qS (op d) ≫
      (sieveComponentSubcomplex T S d).ι)) =
      Set.range (mapπ₀ (sieveComponentSubcomplex T S d).ι) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨mapπ₀ (EnrichedFunctorCategory.component qS (op d)) x, (mapπ₀_comp_apply _ _ x).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hq_surj z
      exact ⟨x, mapπ₀_comp_apply _ _ x⟩
  rw [hrange_comp, sieveComponentSubcomplex, componentUnion_eq_componentSubcomplex,
    LeanFormalizations.Quasicategories.componentSubcomplex_mem_range_mapπ₀_iff]
  exact componentSieveOfNerveSieve_arrows_homMk T RHo g

private theorem homotopySieveOfArrow_sieveStrictEdge
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {c : T}
    (RHo : Sieve (HomotopyCategory.mk (X := simplicialNerveFunctor.obj T) (nerveVertex T c)))
    {QS : EnrichedFunctorCategory SSet.{u} (OpCat T) SSet.{u}}
    (hcQS : letI := M.model; IsCofibrant QS) (hfQS : letI := M.model; IsFibrant QS)
    (qS : QS ⟶ sieveSubfunctor T (componentSieveOfNerveSieve T RHo))
    (hqS_weq : EnrichedFunctorCategory.diagramWeakEquivalences qS)
    (wEdge : (presheaves (simplicialNerveFunctor.obj T)).Edge
      (edgeSource (strictBifibrantArrow T M hcQS hfQS
        (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c)
        (qS ≫ sieveSubfunctorInclusion T (componentSieveOfNerveSieve T RHo)) ≫
        strictPrestackComparison T M))
      (strictPrestackRepresentableImage T M c))
    (hwEdge_eq : wEdge.edge =
      ((strictBifibrantEdge T M hcQS hfQS
        (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c)
        (qS ≫ sieveSubfunctorInclusion T (componentSieveOfNerveSieve T RHo))).map
        (strictPrestackComparison T M)).edge)
    (w' : (presheaves (simplicialNerveFunctor.obj T)).Edge
      (edgeSource (strictBifibrantArrow T M hcQS hfQS
        (strictRepresentable_isCofibrant T M c) (strictRepresentable_isFibrant T M c)
        (qS ≫ sieveSubfunctorInclusion T (componentSieveOfNerveSieve T RHo)) ≫
        strictPrestackComparison T M))
      (printedYonedaVertex (nerveVertex T c)))
    (hw' : SSet.HomotopyCategory.homMk w' =
      SSet.HomotopyCategory.homMk wEdge ≫
        @inv _ _ _ _ (SSet.HomotopyCategory.homMk (yonedaToStrictPrestackEdge T M c))
          (by rw [homMk_yonedaToStrictPrestackEdge]; infer_instance))
    (hwMap_tgt : edgeTarget (SSet.yonedaEquiv.symm w'.edge) = printedYonedaVertex (nerveVertex T c)) :
    homotopySieveOfArrow (SSet.yonedaEquiv.symm w'.edge) hwMap_tgt = RHo := by
  let := M.model
  let θ := strictPrestackComparison T M
  let S := componentSieveOfNerveSieve T RHo
  let hcRep := strictRepresentable_isCofibrant T M c
  let hfRep := strictRepresentable_isFibrant T M c
  let aS : QS ⟶ strictRepresentable T c := qS ≫ sieveSubfunctorInclusion T S
  let s := strictBifibrantArrow T M hcQS hfQS hcRep hfRep aS
  let w := s ≫ θ
  let eφ := yonedaToStrictPrestackEdge T M c
  let wMap : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (simplicialNerveFunctor.obj T) :=
    SSet.yonedaEquiv.symm w'.edge
  have heφ_iso : IsIso (homMk eφ) := by rw [homMk_yonedaToStrictPrestackEdge]; infer_instance
  ext y f
  induction y using HomotopyCategory.rec with
  | mk d₀ =>
  obtain ⟨d, rfl⟩ := exists_nerveVertex T d₀
  obtain ⟨g, rfl⟩ := exists_nerveEdgeOfVertexHom T f
  change (∃ k, k ≫ homMk (edgeOfMap wMap) ≫ eqToHom (congrArg HomotopyCategory.mk hwMap_tgt) =
      (printedYonedaHomotopyFunctor (simplicialNerveFunctor.obj T)).map
        (homMk (nerveEdgeOfVertexHom T g))) ↔
    RHo.arrows (homMk (nerveEdgeOfVertexHom T g))
  have hsrc : edgeSource wMap = edgeSource w := by
    have h1 : edgeSource wMap = (presheaves (simplicialNerveFunctor.obj T)).δ 1
        (SSet.yonedaEquiv wMap) := (edge_δ_one wMap).symm
    rw [h1, Equiv.apply_symm_apply]
    exact w'.src_eq
  have hwMap_hom : homMk (edgeOfMap wMap) ≫ eqToHom (congrArg HomotopyCategory.mk hwMap_tgt) =
      eqToHom (congrArg HomotopyCategory.mk hsrc) ≫ homMk w' := by
    have gen : ∀ {x y x' y' : (presheaves (simplicialNerveFunctor.obj T)) _⦋0⦌}
        (hx : x = x') (hy : y = y')
        (a : (presheaves (simplicialNerveFunctor.obj T)).Edge x y)
        (b : (presheaves (simplicialNerveFunctor.obj T)).Edge x' y'),
        a.edge = b.edge → homMk a ≫ eqToHom (congrArg HomotopyCategory.mk hy) =
          eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk b := by
      rintro _ _ _ _ rfl rfl a b hab; rw [Edge.ext hab]; simp
    exact gen hsrc hwMap_tgt (edgeOfMap wMap) w' (Equiv.apply_symm_apply _ _)
  rw [hwMap_hom, hw']
  have hfac : (∃ k, k ≫ eqToHom (congrArg HomotopyCategory.mk hsrc) ≫
        homMk wEdge ≫ inv (homMk eφ) =
        (printedYonedaHomotopyFunctor (simplicialNerveFunctor.obj T)).map
          (homMk (nerveEdgeOfVertexHom T g))) ↔
      (∃ k, k ≫ homMk wEdge = homMk (yonedaEdge (nerveEdgeOfVertexHom T g)) ≫ homMk eφ) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k ≫ eqToHom (congrArg HomotopyCategory.mk hsrc), ?_⟩
      calc (k ≫ eqToHom (congrArg HomotopyCategory.mk hsrc)) ≫ homMk wEdge
          = (k ≫ eqToHom (congrArg HomotopyCategory.mk hsrc) ≫
              homMk wEdge ≫ inv (homMk eφ)) ≫ homMk eφ := by simp [Category.assoc]
        _ = homMk (yonedaEdge (nerveEdgeOfVertexHom T g)) ≫ homMk eφ := by rw [hk]; rfl
    · rintro ⟨k, hk⟩
      refine ⟨k ≫ eqToHom (congrArg HomotopyCategory.mk hsrc).symm, ?_⟩
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
        hk, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rfl
  rw [hfac, presheaves.exists_comp_eq_iff_yonedaClass_mem_range,
    presheaves.yonedaClass_yonedaEdge_comp]
  have hcls : presheaves.yonedaClass (homMk eφ) = strictRepresentableIdentityClass T M c := by
    rw [homMk_yonedaToStrictPrestackEdge, yonedaClass_yonedaToStrictPrestackHom]
  rw [hcls]
  exact mem_range_kanValueMap_sieveStrictEdge_iff T M RHo hcQS hfQS qS hqS_weq wEdge hwEdge_eq g

/-- **Discharge of `hT` (toward HTT Remark 6.5.2.15).** Every covering-sieve monomorphism
`t ∈ coveringSubobjectMaps (enrichedNerveTopology T τ)` is isomorphic in `Arrow (Ho(P(N(T))))` to
`s ≫ strictPrestackComparison T M` for an enriched local weak equivalence `s` in
`strictDiagramLocalEdges T τ M` (built from `sieveSubfunctor T S` via projective cofibrant
replacement). -/
theorem exists_arrowIso_sieveStrictEdge_strictPrestackComparison
    [hT : ∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    {t : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (simplicialNerveFunctor.obj T)}
    (ht : t ∈ SiteSheaves.coveringSubobjectMaps (enrichedNerveTopology T τ)) :
    ∃ s ∈ strictDiagramLocalEdges T τ M,
      Nonempty (arrowOf (s ≫ strictPrestackComparison T M) ≅ arrowOf t) := by
  let := M.model
  let θ := strictPrestackComparison T M
  rcases ht with ⟨htMono, c₀, R, hR, hCorr⟩
  obtain ⟨c, rfl⟩ := exists_nerveVertex T c₀
  let RHo : Sieve (HomotopyCategory.mk (X := simplicialNerveFunctor.obj T) (nerveVertex T c)) :=
    (sieveEquivObjectSieve (nerveVertex T c)).symm R
  let S : Sieve (of (C := T) c) := componentSieveOfNerveSieve T RHo
  have hS : S ∈ τ (of c) := by
    rw [componentSieveOfNerveSieve_mem_iff]
    have h0 : (sieveEquivObjectSieve (nerveVertex T c)) RHo = R :=
      (sieveEquivObjectSieve (nerveVertex T c)).apply_symm_apply R
    rwa [h0]
  -- Projective cofibrant replacement `qS : QS ⟶ sieveSubfunctor T S`
  let dS := factorizationData (cofibrations _) (trivialFibrations _)
    (initial.to (sieveSubfunctor T S))
  let QS := dS.Z
  let qS : QS ⟶ sieveSubfunctor T S := dS.p
  have hcQS : IsCofibrant QS := by
    rw [isCofibrant_iff, cofibration_iff]
    have : initial.to QS = dS.i := initialIsInitial.hom_ext _ _
    rw [this]; exact dS.hi
  have hqS_tf : trivialFibrations _ qS := dS.hp
  have hfS : IsFibrant (sieveSubfunctor T S) := by
    let : Fibration (sieveSubfunctorInclusion T S) :=
      (fibration_iff _).2 (M.fibrations_eq ▸ projectiveFibrations_sieveSubfunctorInclusion T S)
    let : IsFibrant (strictRepresentable T c) := strictRepresentable_isFibrant T M c
    exact isFibrant_of_fibration (sieveSubfunctorInclusion T S)
  have hfQS : IsFibrant QS := by
    let : Fibration qS := (fibration_iff _).2 hqS_tf.1
    exact isFibrant_of_fibration qS
  have hqS_weq : EnrichedFunctorCategory.diagramWeakEquivalences qS :=
    M.weakEquivalences_eq ▸ hqS_tf.2
  let aS : QS ⟶ strictRepresentable T c := qS ≫ sieveSubfunctorInclusion T S
  have haS_loc : diagramLocalWeakEquivalences T τ aS := by
    have hq_loc : localEquivalences (robustVertexTopology T τ)
        ((diagramDegreeZeroRestriction T).map qS) :=
      diagramWeakEquivalences_le_localEquivalences (robustVertexTopology T τ) _ (fun x ↦
        hqS_weq (op (ofVertex x.unop)))
    have hι_loc : localEquivalences (robustVertexTopology T τ)
        ((diagramDegreeZeroRestriction T).map (sieveSubfunctorInclusion T S)) :=
      diagramLocalWeakEquivalences_sieveSubfunctorInclusion T τ hS
    change localEquivalences (robustVertexTopology T τ)
      ((diagramDegreeZeroRestriction T).map (qS ≫ sieveSubfunctorInclusion T S))
    rw [Functor.map_comp]
    exact (localEquivalences_hasTwoOutOfThreeProperty (robustVertexTopology T τ)).comp_mem
      _ _ hq_loc hι_loc
  let hcRep := strictRepresentable_isCofibrant T M c
  let hfRep := strictRepresentable_isFibrant T M c
  let s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M :=
    strictBifibrantArrow T M hcQS hfQS hcRep hfRep aS
  have hs_mem : s ∈ strictDiagramLocalEdges T τ M :=
    (strictDiagramLocalEdges_strictBifibrantArrow_iff T τ M hcQS hfQS hcRep hfRep aS).2 haS_loc
  refine ⟨s, hs_mem, ?_⟩
  let w := s ≫ θ
  let eφ := yonedaToStrictPrestackEdge T M c
  have heφ_iso : IsIso (homMk eφ) := by rw [homMk_yonedaToStrictPrestackEdge]; infer_instance
  have hwtgt : edgeTarget w = strictPrestackRepresentableImage T M c := by
    have h1 : edgeTarget s = strictBifibrantVertex T M hcRep hfRep := by
      have h0 : edgeTarget s = (strictDiagramBifibrantNerve T M).δ 0 (SSet.yonedaEquiv s) :=
        (edge_δ_zero s).symm
      rw [h0]
      dsimp only [s]
      rw [strictBifibrantArrow, Equiv.apply_symm_apply]
      exact (strictBifibrantEdge T M hcQS hfQS hcRep hfRep aS).tgt_eq
    change θ.app (op ⦋0⦌) (edgeTarget s) = strictPrestackRepresentableImage T M c
    rw [h1]
    rfl
  let wEdge : (presheaves (simplicialNerveFunctor.obj T)).Edge (edgeSource w)
      (strictPrestackRepresentableImage T M c) := (edgeOfMap w).ofEq rfl hwtgt
  obtain ⟨w', hw'⟩ := exists_edge_of_homotopyCategory_hom (homMk wEdge ≫ inv (homMk eφ))
  let wMap : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (simplicialNerveFunctor.obj T) :=
    SSet.yonedaEquiv.symm w'.edge
  have hwMap_tgt : edgeTarget wMap = printedYonedaVertex (nerveVertex T c) := by
    have h1 : edgeTarget wMap = (presheaves (simplicialNerveFunctor.obj T)).δ 0
        (SSet.yonedaEquiv wMap) := (edge_δ_zero wMap).symm
    rw [h1, Equiv.apply_symm_apply]
    exact w'.tgt_eq
  have hwMap_iso : Nonempty (arrowOf w ≅ arrowOf wMap) := by
    have h1 : Nonempty (arrowOf w ≅ CategoryTheory.Arrow.mk (homMk wEdge)) := by
      have hcomm : homMk (HypercompletePresentation.vertexEdge w) ≫
            eqToHom (congrArg HomotopyCategory.mk hwtgt) = homMk wEdge := by
        have gen : ∀ {x y y' : (presheaves (simplicialNerveFunctor.obj T)) _⦋0⦌} (hy : y = y')
            (a : (presheaves (simplicialNerveFunctor.obj T)).Edge x y)
            (b : (presheaves (simplicialNerveFunctor.obj T)).Edge x y'),
            a.edge = b.edge → homMk a ≫ eqToHom (congrArg HomotopyCategory.mk hy) = homMk b := by
          rintro _ _ _ rfl a b hab; rw [Edge.ext hab]; simp
        exact gen hwtgt (HypercompletePresentation.vertexEdge w) wEdge rfl
      exact ⟨CategoryTheory.Arrow.isoMk (Iso.refl _) (eqToIso (congrArg HomotopyCategory.mk hwtgt))
        (by simpa [arrowOf] using hcomm.symm)⟩
    have h2 : CategoryTheory.Arrow.mk (homMk wEdge) ≅ CategoryTheory.Arrow.mk (homMk w') :=
      CategoryTheory.Arrow.isoMk (Iso.refl _) (asIso (homMk eφ)).symm (by
        simp [CategoryTheory.Arrow.mk_hom, hw'])
    obtain ⟨h3⟩ := arrowOf_yonedaEquiv_symm w'
    exact ⟨h1.some ≪≫ h2 ≪≫ h3.symm⟩
  -- Prove `w` (hence `wMap`) is a monomorphism in `P(N(T))`
  have hw_mono : IsMonomorphism (edgeOfMap w) :=
    isMonomorphism_sieveStrictEdge_comp_strictPrestackComparison T M S hcQS hfQS qS hqS_weq
  have hwMap_mono : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv wMap)) := by
    have hmw : IsMonomorphism wEdge := LocalModelStructure.isTruncatedMorphism_of_edge_eq (e := edgeOfMap w) rfl hw_mono
    obtain ⟨einv, heinv⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk eφ))
    have heinv_iso : IsIso (homMk einv) := by rw [heinv]; infer_instance
    have hmw' : IsMonomorphism w' :=
      (isMonomorphism_comp_iff (isMonomorphism_of_isIso einv heinv_iso)
        (by rw [heinv, hw'])).2 hmw
    exact LocalModelStructure.isTruncatedMorphism_of_edge_eq (e := w')
      (Equiv.apply_symm_apply _ _).symm hmw'
  -- Compute `homotopySieveOfArrow wMap hwMap_tgt = RHo`
  have hsieve_eq : homotopySieveOfArrow wMap hwMap_tgt = RHo :=
    homotopySieveOfArrow_sieveStrictEdge T M RHo hcQS hfQS qS hqS_weq wEdge (by
      change SSet.yonedaEquiv (s ≫ θ) = θ.app (op ⦋1⦌) _
      rw [SSet.yonedaEquiv_comp]
      dsimp only [s]
      rw [strictBifibrantArrow, Equiv.apply_symm_apply]
      rfl) w' hw' hwMap_tgt
  have ht_tgt : edgeTarget t = printedYonedaVertex (nerveVertex T c) := hCorr.1
  have ht_sieve : homotopySieveOfArrow t ht_tgt = RHo := by
    have h1 : sieveOfArrow t ht_tgt = R := (correspondsToSieve_iff_sieveOfArrow_eq t ht_tgt).1 hCorr
    exact (sieveEquivObjectSieve (nerveVertex T c)).injective (by simpa [RHo, sieveOfArrow] using h1)
  have ht_mono : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv t)) :=
    LocalModelStructure.isTruncatedMorphism_of_edge_eq (e := edgeOfMap t) rfl htMono
  have hwMap_t : Nonempty (arrowOf wMap ≅ arrowOf t) :=
    arrowIso_of_representableSubobject_homotopySieve_eq T hwMap_tgt ht_tgt hwMap_mono ht_mono
      (hsieve_eq.trans ht_sieve.symm)
  exact ⟨hwMap_iso.some ≪≫ hwMap_t.some⟩

/-- Helper: invariance of `IsEquivalenceEdge (representedEdge z _)` across a commuting square with
horizontal equivalences. -/
private theorem isEquivalenceEdge_representedEdge_of_commSq_left_enriched
    {X : SSet.{u}} [X.Quasicategory]
    {a b c d : X _⦋0⦌} (u : Edge a b) (v : Edge c d) (p : Edge a c) (q : Edge b d)
    (hsq : homMk u ≫ homMk q = homMk p ≫ homMk v) (z : X _⦋0⦌)
    (hp : IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm p.edge)))
    (hq : IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm q.edge))) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm u.edge)) ↔
      IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm v.edge)) := by
  rw [HypercompletePresentation.isEquivalenceEdge_representedEdge_iff,
    HypercompletePresentation.isEquivalenceEdge_representedEdge_iff,
    HypercompletePresentation.isIso_preHom_eEdge_iff,
    HypercompletePresentation.isIso_preHom_eEdge_iff]
  rw [HypercompletePresentation.isEquivalenceEdge_representedEdge_iff,
    HypercompletePresentation.isIso_preHom_eEdge_iff] at hp hq
  let F := hoToForgetEnrichment X
  have hw := congrArg (fun k ↦ eHomWhiskerRight SimplicialGeometricHomotopyCategory (F.map k)
    (eVertex X z)) hsq
  simp only [Functor.map_comp, eHomWhiskerRight_comp] at hw
  constructor
  · intro hu
    have hcomp : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (F.map (homMk v)) (eVertex X z) ≫
        eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (F.map (homMk p)) (eVertex X z)) := by
      rw [← hw]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hq hu
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hp hcomp
  · intro hv
    have hcomp : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (F.map (homMk q)) (eVertex X z) ≫
        eHomWhiskerRight SimplicialGeometricHomotopyCategory
        (F.map (homMk u)) (eVertex X z)) := by
      rw [hw]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hv hp
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hq hcomp

/-- Helper: any sheafification reflector unit edge is local for every sheaf in `sheavesOnSite J`. -/
private theorem isEquivalenceEdge_representedEdge_of_sheafification_unit
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    {a : presheaves (simplicialNerveFunctor.obj T) ⟶
      (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1})}
    (ha : IsQuasicategoryLeftAdjoint a (sheavesOnSite (enrichedNerveTopology T τ)).ι)
    (adj : mapHomotopyCategory a ⊣ mapHomotopyCategory (sheavesOnSite (enrichedNerveTopology T τ)).ι)
    {y : (presheaves (simplicialNerveFunctor.obj T)) _⦋0⦌}
    (e : (presheaves (simplicialNerveFunctor.obj T)).Edge y
      ((sheavesOnSite (enrichedNerveTopology T τ)).ι.app (op ⦋0⦌) (a.app (op ⦋0⦌) y)))
    (he : homMk e = adj.unit.app (HomotopyCategory.mk y))
    {z : (presheaves (simplicialNerveFunctor.obj T)) _⦋0⦌}
    (hz : z ∈ (sheavesOnSite (enrichedNerveTopology T τ)).obj (op ⦋0⦌)) :
    IsEquivalenceEdge (representedEdge z (SSet.yonedaEquiv.symm e.edge)) := by
  let J := enrichedNerveTopology T τ
  let ι := (sheavesOnSite J).ι
  let : (sheavesOnSite J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hιff : SimplicialMap.IsFullyFaithful ι := isFullyFaithful_fullSubcategory_ι _
  have : (mapHomotopyCategory ι).Full := hιff.ordinary.some.full
  have : (mapHomotopyCategory ι).Faithful := hιff.ordinary.some.faithful
  have : IsIso adj.counit := Adjunction.counit_isIso_of_R_fully_faithful adj
  have hLiso : IsIso ((mapHomotopyCategory a).map (homMk e)) := by
    rw [he]
    have htri := adj.left_triangle_components (HomotopyCategory.mk y)
    have hc : IsIso (adj.counit.app ((mapHomotopyCategory a).obj (HomotopyCategory.mk y))) :=
      inferInstance
    exact IsIso.of_isIso_comp_right _
      (adj.counit.app ((mapHomotopyCategory a).obj (HomotopyCategory.mk y)))
  have hmemL : SSet.yonedaEquiv.symm e.edge ∈ invertedArrows a := by
    have hcomp : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ a))).edge =
        (e.map a).edge := by
      rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    have hiso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ a)))) :=
      isIso_homMk_of_edge_eq (e.map a) _ hcomp.symm
        (by simpa [mapHomotopyCategory_map_homMk] using hLiso)
    exact (isIso_homMk_iff_nonempty_invStruct _).1 hiso
  have htransport : ∀ {P Q : (presheaves (simplicialNerveFunctor.obj T)).Subcomplex} (h : P = Q)
      (f : presheaves (simplicialNerveFunctor.obj T) ⟶ (P : SSet.{u + 1})),
      IsQuasicategoryLeftAdjoint f P.ι →
      SSet.yonedaEquiv.symm e.edge ∈ invertedArrows f →
      ∃ f' : presheaves (simplicialNerveFunctor.obj T) ⟶ (Q : SSet.{u + 1}),
        IsQuasicategoryLeftAdjoint f' Q.ι ∧ SSet.yonedaEquiv.symm e.edge ∈ invertedArrows f' := by
    rintro _ _ rfl f hf hmem
    exact ⟨f, hf, hmem⟩
  obtain ⟨a', ha', hmem'⟩ := htransport (siteSheaves_eq_sheavesOnSite J).symm a ha hmemL
  rw [invertedArrows_sheafification_eq_stronglySaturatedClosure J ha',
    ← isLocalEquivalence_coveringMonos_iff_mem_stronglySaturatedClosure J] at hmem'
  have hz' : IsSiteSheaf J z := by
    rw [← siteSheaves_eq_sheavesOnSite J] at hz
    exact (mem_fullSubcategory_obj_zero _ z).1 hz
  exact hmem' z hz'

/-- Helper: every `strictDiagramLocalEdges`-local vertex maps into `sheavesOnSite (enrichedNerveTopology T τ)`. -/
private theorem strictPrestackComparison_mem_sheavesOnSite_of_isLocal
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    [(strictDiagramBifibrantNerve T M).Quasicategory]
    {z : (strictDiagramBifibrantNerve T M) _⦋0⦌}
    (hz : IsLocal (strictDiagramLocalEdges T τ M) z) :
    (strictPrestackComparison T M).app (op ⦋0⦌) z ∈
      (sheavesOnSite (enrichedNerveTopology T τ)).obj (op ⦋0⦌) := by
  let θ := strictPrestackComparison T M
  let J := enrichedNerveTopology T τ
  have hθff : SimplicialMap.IsFullyFaithful θ :=
    ((SimplicialMap.isGeometricEquivalence_iff θ).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences θ
        (strictPrestackComparison_categoricalEquivalences T M))).1
  rw [← siteSheaves_eq_sheavesOnSite J, mem_fullSubcategory_obj_zero]
  change IsSiteSheaf J (θ.app (op ⦋0⦌) z)
  rw [isSiteSheaf_iff_isLocal_coveringSubobjectMaps]
  intro t ht
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_arrowIso_sieveStrictEdge_strictPrestackComparison T τ M ht
  exact (isEquivalenceEdge_representedEdge_iff_of_arrowIso e _).1
    ((isEquivalenceEdge_representedEdge_comp_iff hθff s z).1 (hz s hs))

private theorem range_le_sheavesOnSite_of_arrowIso
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    {f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (simplicialNerveFunctor.obj T)}
    {g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1})}
    (eA' : arrowOf f ≅ arrowOf (g ≫ (sheavesOnSite (enrichedNerveTopology T τ)).ι)) :
    Subcomplex.range f ≤ sheavesOnSite (enrichedNerveTopology T τ) := by
  let J := enrichedNerveTopology T τ
  let ι := (sheavesOnSite J).ι
  rw [← siteSheaves_eq_sheavesOnSite J]
  refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
  have hv : ∀ w : (Δ[1] : SSet.{u + 1}) _⦋0⦌, IsSiteSheaf J ((g ≫ ι).app (op ⦋0⦌) w) := fun w ↦ by
    have hmem : (g ≫ ι).app (op ⦋0⦌) w ∈ (sheavesOnSite J).obj (op ⦋0⦌) := (g.app (op ⦋0⦌) w).2
    have hmem' : (g ≫ ι).app (op ⦋0⦌) w ∈ (siteSheaves J).obj (op ⦋0⦌) :=
      (siteSheaves_eq_sheavesOnSite J).symm ▸ hmem
    exact (mem_fullSubcategory_obj_zero _ _).1 hmem'
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k
  · exact isLocal_of_iso (Arrow.leftFunc.mapIso eA').symm (hv _)
  · exact isLocal_of_iso (Arrow.rightFunc.mapIso eA').symm (hv _)

private theorem sheafification_unit_commSq_enriched
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    {a : X ⟶ Y} {ι : Y ⟶ X} (adj : mapHomotopyCategory a ⊣ mapHomotopyCategory ι)
    (u : (Δ[1] : SSet.{u + 1}) ⟶ X) :
    ∃ (pEdge : X.Edge (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (((u ≫ a) ≫ ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      (qEdge : X.Edge (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
        (((u ≫ a) ≫ ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))),
      homMk pEdge = adj.unit.app (HomotopyCategory.mk (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ∧
      homMk qEdge = adj.unit.app (HomotopyCategory.mk (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) ∧
      homMk (HypercompletePresentation.vertexEdge u) ≫ homMk qEdge =
        homMk pEdge ≫ homMk (HypercompletePresentation.vertexEdge ((u ≫ a) ≫ ι)) := by
  obtain ⟨pEdge, hpEdge⟩ := exists_edge_of_homotopyCategory_hom
    (adj.unit.app (HomotopyCategory.mk (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
  obtain ⟨qEdge, hqEdge⟩ := exists_edge_of_homotopyCategory_hom
    (adj.unit.app (HomotopyCategory.mk (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
  refine ⟨pEdge, qEdge, hpEdge, hqEdge, ?_⟩
  rw [hpEdge, hqEdge]
  have hnat := adj.unit.naturality (homMk (HypercompletePresentation.vertexEdge u))
  have hmap : (mapHomotopyCategory a ⋙ mapHomotopyCategory ι).map
        (homMk (HypercompletePresentation.vertexEdge u)) =
      homMk (HypercompletePresentation.vertexEdge ((u ≫ a) ≫ ι)) := by
    change homMk (((HypercompletePresentation.vertexEdge u).map a).map ι) =
      homMk (HypercompletePresentation.vertexEdge ((u ≫ a) ≫ ι))
    exact congrArg homMk (Edge.ext (by
      change ι.app (op ⦋1⦌) (a.app (op ⦋1⦌) (SSet.yonedaEquiv u)) =
        SSet.yonedaEquiv ((u ≫ a) ≫ ι)
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]))
  exact hnat.trans (congrArg (adj.unit.app _ ≫ ·) hmap)

/-- Helper: lifting a sheafified arrow `(s ≫ θ) ≫ a ≫ ι` back along `θ` to an edge `s'`
whose image lands in `sheavesOnSite J` and fits into a sheafification-unit commuting square. -/
private theorem exists_sheafified_strictEdge_enriched
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    [(strictDiagramBifibrantNerve T M).Quasicategory]
    {a : presheaves (simplicialNerveFunctor.obj T) ⟶
      (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1})}
    (adj : letI : (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}).Quasicategory :=
        fullSubcategory_quasicategory _
      mapHomotopyCategory a ⊣ mapHomotopyCategory (sheavesOnSite (enrichedNerveTopology T τ)).ι)
    (s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M) :
    ∃ (s' : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M)
      (_ : arrowOf (s' ≫ strictPrestackComparison T M) ≅
        arrowOf (((s ≫ strictPrestackComparison T M) ≫ a) ≫
          (sheavesOnSite (enrichedNerveTopology T τ)).ι))
      (pEdge : (presheaves (simplicialNerveFunctor.obj T)).Edge
        ((s ≫ strictPrestackComparison T M).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        ((((s ≫ strictPrestackComparison T M) ≫ a) ≫
          (sheavesOnSite (enrichedNerveTopology T τ)).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      (qEdge : (presheaves (simplicialNerveFunctor.obj T)).Edge
        ((s ≫ strictPrestackComparison T M).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
        ((((s ≫ strictPrestackComparison T M) ≫ a) ≫
          (sheavesOnSite (enrichedNerveTopology T τ)).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))),
      Subcomplex.range (s' ≫ strictPrestackComparison T M) ≤
        sheavesOnSite (enrichedNerveTopology T τ) ∧
      homMk pEdge = adj.unit.app (HomotopyCategory.mk
        ((s ≫ strictPrestackComparison T M).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ∧
      homMk qEdge = adj.unit.app (HomotopyCategory.mk
        ((s ≫ strictPrestackComparison T M).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) ∧
      homMk (HypercompletePresentation.vertexEdge (s ≫ strictPrestackComparison T M)) ≫
          homMk qEdge =
        homMk pEdge ≫ homMk (HypercompletePresentation.vertexEdge
          (((s ≫ strictPrestackComparison T M) ≫ a) ≫
            (sheavesOnSite (enrichedNerveTopology T τ)).ι)) := by
  let J := enrichedNerveTopology T τ
  let θ := strictPrestackComparison T M
  let ι := (sheavesOnSite J).ι
  let : (sheavesOnSite J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hθ : SSet.categoricalEquivalences θ := strictPrestackComparison_categoricalEquivalences T M
  have hgeo := (SimplicialMap.isGeometricEquivalence_iff θ).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences θ hθ)
  have hθff : SimplicialMap.IsFullyFaithful θ := hgeo.1
  have : (mapHomotopyCategory θ).EssSurj := hgeo.2
  have : (mapHomotopyCategory θ).Full := hθff.ordinary.some.full
  let g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite J : SSet.{u + 1}) := (s ≫ θ) ≫ a
  obtain ⟨A, ⟨eA⟩⟩ := Functor.EssSurj.mem_essImage (F := (mapHomotopyCategory θ).mapArrow)
    (arrowOf (g ≫ ι))
  obtain ⟨e0, he0⟩ := exists_edge_of_homotopyCategory_hom A.hom
  let s' : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M := SSet.yonedaEquiv.symm e0.edge
  obtain ⟨eS⟩ := arrowOf_yonedaEquiv_symm e0
  let eS' : arrowOf s' ≅ A := eS ≪≫ CategoryTheory.Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; exact he0.symm)
  let eA' : arrowOf (s' ≫ θ) ≅ arrowOf (g ≫ ι) :=
    eqToIso (arrowOf_comp s' θ) ≪≫ (mapHomotopyCategory θ).mapArrow.mapIso eS' ≪≫ eA
  obtain ⟨pEdge, qEdge, hpEdge, hqEdge, hsq⟩ := sheafification_unit_commSq_enriched adj (s ≫ θ)
  exact ⟨s', eA', pEdge, qEdge, range_le_sheavesOnSite_of_arrowIso T τ eA', hpEdge, hqEdge, hsq⟩

/-- **Discharge of `hS` (sheaf-locality restriction, parametrized by `h_inv` from `LocalFibrantLocality`).**
An object `x` of `strictDiagramBifibrantNerve T M` whose image under `Θ = strictPrestackComparison T M`
lies in `sheavesOnSite (enrichedNerveTopology T τ)` is local for all edges of
`strictDiagramLocalEdges T τ M` as soon as it is local for those edges whose `Θ`-images lie in
`sheavesOnSite (enrichedNerveTopology T τ)`. -/
theorem isLocal_of_isLocal_over_sheavesOnSite_enriched
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    [(strictDiagramBifibrantNerve T M).Quasicategory]
    (h_inv : ∀ s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M,
      s ∈ strictDiagramLocalEdges T τ M ↔
        ∀ z : (strictDiagramBifibrantNerve T M) _⦋0⦌,
          IsLocal (strictDiagramLocalEdges T τ M) z →
            IsEquivalenceEdge (representedEdge z s))
    (x : (strictDiagramBifibrantNerve T M) _⦋0⦌)
    (hx : (strictPrestackComparison T M).app (op ⦋0⦌) x ∈
      (sheavesOnSite (enrichedNerveTopology T τ)).obj (op ⦋0⦌))
    (h : ∀ s ∈ strictDiagramLocalEdges T τ M,
      Subcomplex.range (s ≫ strictPrestackComparison T M) ≤
        sheavesOnSite (enrichedNerveTopology T τ) →
        IsEquivalenceEdge (representedEdge x s)) :
    IsLocal (strictDiagramLocalEdges T τ M) x := by
  let θ := strictPrestackComparison T M
  let J := enrichedNerveTopology T τ
  have hθff : SimplicialMap.IsFullyFaithful θ :=
    ((SimplicialMap.isGeometricEquivalence_iff θ).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences θ
        (strictPrestackComparison_categoricalEquivalences T M))).1
  obtain ⟨L, hL⟩ := isReflectiveSubcategory_siteSheaves J
  have hL_sh : ∃ a : presheaves (simplicialNerveFunctor.obj T) ⟶ (sheavesOnSite J : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint a (sheavesOnSite J).ι := by
    have htr : ∀ {P Q : (presheaves (simplicialNerveFunctor.obj T)).Subcomplex} (h : P = Q)
        (f : presheaves (simplicialNerveFunctor.obj T) ⟶ (P : SSet.{u + 1})),
        IsQuasicategoryLeftAdjoint f P.ι →
        ∃ f' : presheaves (simplicialNerveFunctor.obj T) ⟶ (Q : SSet.{u + 1}),
          IsQuasicategoryLeftAdjoint f' Q.ι := by
      rintro _ _ rfl f hf; exact ⟨f, hf⟩
    exact htr (siteSheaves_eq_sheavesOnSite J) L hL
  obtain ⟨a, ha⟩ := hL_sh
  let : (sheavesOnSite J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨adj⟩ := ha.nonempty_adjunction
  let ι := (sheavesOnSite J).ι
  intro s hs
  let g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite J : SSet.{u + 1}) := (s ≫ θ) ≫ a
  obtain ⟨s', eA', pEdge, qEdge, hs'_range, hpEdge, hqEdge, hsq⟩ :=
    exists_sheafified_strictEdge_enriched T τ M adj s
  let uEdge := HypercompletePresentation.vertexEdge (s ≫ θ)
  let vEdge := HypercompletePresentation.vertexEdge (g ≫ ι)
  have hs' : s' ∈ strictDiagramLocalEdges T τ M := by
    rw [h_inv]
    intro z hz
    have hz_sh := strictPrestackComparison_mem_sheavesOnSite_of_isLocal T τ M hz
    have hpz := isEquivalenceEdge_representedEdge_of_sheafification_unit T τ ha adj pEdge hpEdge hz_sh
    have hqz := isEquivalenceEdge_representedEdge_of_sheafification_unit T τ ha adj qEdge hqEdge hz_sh
    have huz : IsEquivalenceEdge (representedEdge (θ.app (op ⦋0⦌) z)
        (SSet.yonedaEquiv.symm uEdge.edge)) := by
      rw [HypercompletePresentation.yonedaEquiv_symm_vertexEdge]
      exact (isEquivalenceEdge_representedEdge_comp_iff hθff s z).1 (hz s hs)
    have hvz : IsEquivalenceEdge (representedEdge (θ.app (op ⦋0⦌) z) (g ≫ ι)) := by
      rw [← HypercompletePresentation.yonedaEquiv_symm_vertexEdge (g ≫ ι)]
      exact (isEquivalenceEdge_representedEdge_of_commSq_left_enriched uEdge vEdge pEdge qEdge hsq
        (θ.app (op ⦋0⦌) z) hpz hqz).1 huz
    exact (isEquivalenceEdge_representedEdge_comp_iff hθff s' z).2
      ((isEquivalenceEdge_representedEdge_iff_of_arrowIso eA' _).2 hvz)
  have hxs' : IsEquivalenceEdge (representedEdge x s') := h s' hs' hs'_range
  have hxv : IsEquivalenceEdge (representedEdge (θ.app (op ⦋0⦌) x)
      (SSet.yonedaEquiv.symm vEdge.edge)) := by
    rw [HypercompletePresentation.yonedaEquiv_symm_vertexEdge]
    exact (isEquivalenceEdge_representedEdge_iff_of_arrowIso eA' _).1
      ((isEquivalenceEdge_representedEdge_comp_iff hθff s' x).1 hxs')
  have hxu : IsEquivalenceEdge (representedEdge (θ.app (op ⦋0⦌) x) (s ≫ θ)) := by
    rw [← HypercompletePresentation.yonedaEquiv_symm_vertexEdge (s ≫ θ)]
    exact (isEquivalenceEdge_representedEdge_of_commSq_left_enriched uEdge vEdge pEdge qEdge hsq
      (θ.app (op ⦋0⦌) x)
      (isEquivalenceEdge_representedEdge_of_sheafification_unit T τ ha adj pEdge hpEdge hx)
      (isEquivalenceEdge_representedEdge_of_sheafification_unit T τ ha adj qEdge hqEdge hx)).2 hxv
  exact (isEquivalenceEdge_representedEdge_comp_iff hθff s x).2 hxu

/-- **Unrestricted `L a Θ` inversion characterization (parametrized by `h_inv`)**: for any
sheafification reflector `a : P(N(T)) ⟶ Shv(N(T))` and hypercompletion reflector
`L : Shv(N(T)) ⟶ Shv(N(T))^∧`, an arbitrary edge `s` of `strictDiagramBifibrantNerve T M` belongs
to `strictDiagramLocalEdges T τ M` if and only if `s` is inverted by `Θ ≫ a ≫ L`. -/
theorem mem_strictDiagramLocalEdges_iff_invertedBy_hypercompleteSheafification
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    [(strictDiagramBifibrantNerve T M).Quasicategory]
    (h_inv : ∀ s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M,
      s ∈ strictDiagramLocalEdges T τ M ↔
        ∀ z : (strictDiagramBifibrantNerve T M) _⦋0⦌,
          IsLocal (strictDiagramLocalEdges T τ M) z →
            IsEquivalenceEdge (representedEdge z s))
    {a : presheaves (simplicialNerveFunctor.obj T) ⟶
      (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1})}
    (ha : IsQuasicategoryLeftAdjoint a (sheavesOnSite (enrichedNerveTopology T τ)).ι)
    {L : (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) ⟶
      (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L
      (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1})).ι)
    (s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M) :
    s ∈ strictDiagramLocalEdges T τ M ↔
      s ∈ invertedArrows (strictPrestackComparison T M ≫ a ≫ L) := by
  let J := enrichedNerveTopology T τ
  let θ := strictPrestackComparison T M
  let Shv : SSet.{u + 1} := sheavesOnSite J
  let ι : Shv ⟶ presheaves (simplicialNerveFunctor.obj T) := (sheavesOnSite J).ι
  let : Shv.Quasicategory := fullSubcategory_quasicategory _
  let : (hypercompletion Shv : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hθ : SSet.categoricalEquivalences θ := strictPrestackComparison_categoricalEquivalences T M
  have hgeo := (SimplicialMap.isGeometricEquivalence_iff θ).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences θ hθ)
  have hθff : SimplicialMap.IsFullyFaithful θ := hgeo.1
  have : (mapHomotopyCategory θ).EssSurj := hgeo.2
  have : (mapHomotopyCategory θ).Full := hθff.ordinary.some.full
  obtain ⟨adj⟩ := ha.nonempty_adjunction
  have hιff : SimplicialMap.IsFullyFaithful ι := isFullyFaithful_fullSubcategory_ι _
  let g : (Δ[1] : SSet.{u + 1}) ⟶ Shv := (s ≫ θ) ≫ a
  obtain ⟨s', eA', pEdge, qEdge, hs'_range, hpEdge, hqEdge, hsq⟩ :=
    exists_sheafified_strictEdge_enriched T τ M adj s
  let g' : (Δ[1] : SSet.{u + 1}) ⟶ Shv := Subcomplex.lift (s' ≫ θ) hs'_range
  have hg' : g' ≫ ι = s' ≫ θ := Subcomplex.lift_ι (s' ≫ θ) hs'_range
  obtain ⟨eg⟩ := nonempty_arrowIso_of_isFullyFaithful hιff
    (eqToIso (congrArg arrowOf hg') ≪≫ eA')
  let uEdge := HypercompletePresentation.vertexEdge (s ≫ θ)
  let vEdge := HypercompletePresentation.vertexEdge (g ≫ ι)
  have hs_iff_s' : s ∈ strictDiagramLocalEdges T τ M ↔ s' ∈ strictDiagramLocalEdges T τ M := by
    rw [h_inv s, h_inv s']
    refine forall_congr' fun z ↦ imp_congr_right fun hz ↦ ?_
    have hz_sh := strictPrestackComparison_mem_sheavesOnSite_of_isLocal T τ M hz
    have h1 := isEquivalenceEdge_representedEdge_comp_iff hθff s z
    have h2 := isEquivalenceEdge_representedEdge_comp_iff hθff s' z
    have h3 := isEquivalenceEdge_representedEdge_iff_of_arrowIso eA' (θ.app (op ⦋0⦌) z)
    have h4 := isEquivalenceEdge_representedEdge_of_commSq_left_enriched uEdge vEdge pEdge qEdge hsq
      (θ.app (op ⦋0⦌) z)
      (isEquivalenceEdge_representedEdge_of_sheafification_unit T τ ha adj pEdge hpEdge hz_sh)
      (isEquivalenceEdge_representedEdge_of_sheafification_unit T τ ha adj qEdge hqEdge hz_sh)
    rw [HypercompletePresentation.yonedaEquiv_symm_vertexEdge,
      HypercompletePresentation.yonedaEquiv_symm_vertexEdge] at h4
    exact h1.trans (h4.trans (h3.symm.trans h2.symm))
  rw [hs_iff_s', mem_strictDiagramLocalEdges_iff_invertedBy_hypercompletion_of_lift T τ M hL s' g' hg']
  have hmem_inv : ∀ {X Y : SSet.{u + 1}} [Y.Quasicategory] (F : X ⟶ Y)
      (u : (Δ[1] : SSet.{u + 1}) ⟶ X),
      u ∈ invertedArrows F ↔ IsEquivalenceEdge (u ≫ F) := fun F u ↦
    (isIso_homMk_iff_nonempty_invStruct _).symm
  rw [hmem_inv L g', hmem_inv (θ ≫ a ≫ L) s]
  rw [show s ≫ θ ≫ a ≫ L = g ≫ L by simp [g, Category.assoc]]
  have hIsoL : arrowOf (g' ≫ L) ≅ arrowOf (g ≫ L) :=
    eqToIso (arrowOf_comp g' L) ≪≫ (mapHomotopyCategory L).mapArrow.mapIso eg ≪≫
      (eqToIso (arrowOf_comp g L)).symm
  have hIso_iff : ∀ {C : SSet.{u + 1}} [C.Quasicategory] {f₁ f₂ : (Δ[1] : SSet.{u + 1}) ⟶ C},
      Nonempty (arrowOf f₁ ≅ arrowOf f₂) → (IsEquivalenceEdge f₁ ↔ IsEquivalenceEdge f₂) := by
    intro C _ f₁ f₂ ⟨e⟩
    have h1 : IsEquivalenceEdge f₁ ↔ IsIso (arrowOf f₁).hom :=
      ⟨fun h ↦ isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv f₁))
          (HypercompletePresentation.vertexEdge f₁) rfl h,
       fun h ↦ isIso_homMk_of_edge_eq (HypercompletePresentation.vertexEdge f₁)
          (Edge.mk' (SSet.yonedaEquiv f₁)) rfl h⟩
    have h2 : IsEquivalenceEdge f₂ ↔ IsIso (arrowOf f₂).hom :=
      ⟨fun h ↦ isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv f₂))
          (HypercompletePresentation.vertexEdge f₂) rfl h,
       fun h ↦ isIso_homMk_of_edge_eq (HypercompletePresentation.vertexEdge f₂)
          (Edge.mk' (SSet.yonedaEquiv f₂)) rfl h⟩
    rw [h1, h2]
    exact ⟨fun h ↦ by
        have hw : (arrowOf f₂).hom = (Arrow.leftFunc.mapIso e).inv ≫ (arrowOf f₁).hom ≫
            (Arrow.rightFunc.mapIso e).hom := by
          rw [Iso.eq_inv_comp]; exact e.hom.w
        rw [hw]; infer_instance,
      fun h ↦ by
        have hw : (arrowOf f₁).hom = (Arrow.leftFunc.mapIso e).hom ≫ (arrowOf f₂).hom ≫
            (Arrow.rightFunc.mapIso e).inv := by
          rw [← Category.assoc, Iso.eq_comp_inv]; exact e.hom.w.symm
        rw [hw]; infer_instance⟩
  exact hIso_iff ⟨hIsoL⟩

/-- **Hypercompletion equivalence for `W`-local vertices of `strictDiagramBifibrantNerve T M`
(parametrized by `h_inv` from `LocalFibrantLocality`)**: directly wires Unit A (`hθ`) and Unit B
(`hT`, `hS`, `hconn`) into `HypercompletePresentation.exists_categoricalEquivalence_hypercompletion`. -/
theorem exists_categoricalEquivalence_hypercompletion_enriched_of_hinv
    [∀ x y : T, (x ⟶[SSet.{u}] y).KanComplex]
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ProjectiveModel (OpCat T) simplicialEnrichedTensors.{u})
    [(strictDiagramBifibrantNerve T M).Quasicategory]
    (h_inv : ∀ s : (Δ[1] : SSet.{u + 1}) ⟶ strictDiagramBifibrantNerve T M,
      s ∈ strictDiagramLocalEdges T τ M ↔
        ∀ z : (strictDiagramBifibrantNerve T M) _⦋0⦌,
          IsLocal (strictDiagramLocalEdges T τ M) z →
            IsEquivalenceEdge (representedEdge z s)) :
    ∃ F : (HypercompletePresentation.localSubcategory (strictDiagramLocalEdges T τ M) : SSet.{u + 1}) ⟶
        (hypercompletion (sheavesOnSite (enrichedNerveTopology T τ) : SSet.{u + 1}) : SSet.{u + 1}),
      F ≫ (hypercompletion _).ι ≫ (sheavesOnSite (enrichedNerveTopology T τ)).ι =
          (HypercompletePresentation.localSubcategory (strictDiagramLocalEdges T τ M)).ι ≫
            strictPrestackComparison T M ∧
        SSet.categoricalEquivalences F := by
  let J := enrichedNerveTopology T τ
  let S_top := SiteSheaves.coveringSubobjectMaps J
  have hSub : HypercompletePresentation.localSubcategory S_top = sheavesOnSite J := by
    rw [← siteSheaves_eq_sheavesOnSite J]
    ext n x
    change (∀ v, IsLocal S_top _) ↔ (∀ v, IsSiteSheaf J _)
    exact forall_congr' fun _ ↦ (isSiteSheaf_iff_isLocal_coveringSubobjectMaps J _).symm
  obtain ⟨F₀, hF₀, hF₀e⟩ := exists_categoricalEquivalence_hypercompletion
    (strictPrestackComparison T M) S_top (strictDiagramLocalEdges T τ M)
    (strictPrestackComparison_categoricalEquivalences T M)
    (fun _ ht ↦ exists_arrowIso_sieveStrictEdge_strictPrestackComparison T τ M ht)
    (fun x hx h ↦ isLocal_of_isLocal_over_sheavesOnSite_enriched T τ M h_inv x
      (by rw [← hSub]; exact (HypercompletePresentation.mem_localSubcategory_iff S_top _).2 hx)
      (fun s hs hr ↦ h s hs (by rwa [hSub])))
    (fun s g hg ↦ by
      let eSh : (HypercompletePresentation.localSubcategory S_top : SSet.{u + 1}) ≅
          (sheavesOnSite J : SSet.{u + 1}) :=
        eqToIso (congrArg Subcomplex.toSSet hSub)
      have heSh_ι : eSh.hom ≫ (sheavesOnSite J).ι =
          (HypercompletePresentation.localSubcategory S_top).ι := by
        have gen : ∀ {P Q : (presheaves (simplicialNerveFunctor.obj T)).Subcomplex} (h : P = Q),
            (eqToIso (congrArg Subcomplex.toSSet h)).hom ≫ Q.ι = P.ι := by
          rintro _ _ rfl; exact Category.id_comp _
        exact gen hSub
      have hg' : (g ≫ eSh.hom) ≫ (sheavesOnSite J).ι = s ≫ strictPrestackComparison T M := by
        rw [Category.assoc, heSh_ι, hg]
      rw [mem_strictDiagramLocalEdges_iff_mem_infinityConnectiveEdges T τ M s (g ≫ eSh.hom) hg']
      have gen : ∀ {P Q : (presheaves (simplicialNerveFunctor.obj T)).Subcomplex} (h : P = Q)
          (g : (Δ[1] : SSet.{u + 1}) ⟶ (P : SSet.{u + 1})),
          g ≫ (eqToIso (congrArg Subcomplex.toSSet h)).hom ∈ infinityConnectiveEdges (Q : SSet.{u + 1}) ↔
            g ∈ infinityConnectiveEdges (P : SSet.{u + 1}) := by
        rintro _ _ rfl g
        simp
      exact gen hSub g)
  have hcast : ∀ {P Q : (presheaves (simplicialNerveFunctor.obj T)).Subcomplex} (h : P = Q),
      (∃ F : (HypercompletePresentation.localSubcategory (strictDiagramLocalEdges T τ M) : SSet.{u + 1}) ⟶
          (hypercompletion (P : SSet.{u + 1}) : SSet.{u + 1}),
        F ≫ (hypercompletion _).ι ≫ P.ι =
          (HypercompletePresentation.localSubcategory (strictDiagramLocalEdges T τ M)).ι ≫
            strictPrestackComparison T M ∧
        SSet.categoricalEquivalences F) →
      (∃ F : (HypercompletePresentation.localSubcategory (strictDiagramLocalEdges T τ M) : SSet.{u + 1}) ⟶
          (hypercompletion (Q : SSet.{u + 1}) : SSet.{u + 1}),
        F ≫ (hypercompletion _).ι ≫ Q.ι =
          (HypercompletePresentation.localSubcategory (strictDiagramLocalEdges T τ M)).ι ≫
            strictPrestackComparison T M ∧
        SSet.categoricalEquivalences F) := by
    rintro _ _ rfl h; exact h
  exact hcast hSub ⟨F₀, hF₀, hF₀e⟩

end SieveComparisonAndSheafRestriction

end

end HigherToposTheory.EnrichedSiteLocalModel
