module

public import HigherToposTheory.Chapter1.BousfieldQuillenTransfer
public import HigherToposTheory.Chapter1.CoherentRealizationComponents
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
public import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.RestrictionQuillenEquivalence
public import HigherToposTheory.Chapter5.CombinatorialModelPresentability
public import HigherToposTheory.Chapter5.PresheafStrictificationModel
public import HigherToposTheory.Chapter5.SimplicialQuillenEquivalenceChains
public import HigherToposTheory.Chapter6.EnrichedSiteLocalModel.LocalFibrantLocality

import all HigherToposTheory.Chapter1.EnrichedDiagramHomObjects
import all HigherToposTheory.Chapter1.EnrichedDiagramTensors
import HigherToposTheory.Chapter1.AllCofibrantLeftProper
import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.SimplicialOrdinaryAction
import HigherToposTheory.Chapter3.EnrichedModel.KanInvertibility
import HigherToposTheory.Chapter3.EnrichedModel.KanLocalFibrations
import HigherToposTheory.Chapter5.PresheafDiagramComparison

/-!
# Arbitrary-base transfer via Bergner fibrant replacement (Toward HTT 6.5.2.15)

Toward [HTT Remark 6.5.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=689)
(IAS April 9, 2017, printed p. 671 / PDF p. 689), this module removes any locally Kan restriction
on the small simplicial indexing category `T` by transferring the enriched local projective model
structure and its bifibrant coherent nerve along any Dwyer–Kan (Bergner) weak equivalence
`i : T ⟶ T'`, and in particular along a Bergner fibrant replacement `r : T ⟶ T_fib` into a
locally Kan small simplicial category `T_fib`.

## Attribution

The mathematical architecture for arbitrary-base transfer follows `@Yonoha`'s contributions on
Hub `#4085`:
- Bergner fibrant replacement `r : T ⟶ T_fib`, transport of the Grothendieck topology along the
  induced homotopy-category equivalence `h(r) : h(T) ≃ h(T_fib)`, and derived transfer of the
  enriched local projective model structure via simplicial Quillen equivalence along `opHom r`:
  formalizing step 4 of `@Yonoha`'s route in
  [Hub `#4085#issuecomment-8164007239`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8164007239)
  and `@Yonoha`'s DK-invariance discussion in
  [Hub `#4085#issuecomment-8037664104`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8037664104).
- Exact preservation and reflection of enriched local weak equivalences under `restriction (opHom i)`
  is proved directly from `EnrichedSiteLocalModel.enrichedLocalWeakEquivalences_iff_sieveImage_mem`
  after projective fibration replacement, without invoking `degreeZeroRestriction` as a Quillen
  functor (respecting `@Yonoha`'s counterexamples in
  [Hub `#4085#issuecomment-8044155732`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8044155732)).
- The enriched left-adjoint lifting pattern adapts the construction in
  `HigherToposTheory.Chapter5.CombinatorialModelPresentabilityComplete` to the diagram enrichment
  `EnrichedFunctorCategory.diagramEnrichedCategory`, proving the isomorphism on enriched homs
  directly from pointwise cotensor preservation under `EnrichedFunctorCategory.restriction`.

## Scope

For any small simplicial categories `T, T'`, any Dwyer–Kan weak equivalence `i : T ⟶ T'`, and any
Grothendieck topology `τ` on `ComponentCategory.{u} T`, this module proves:
1. **Component-category equivalence and topology transport** (`isEquivalence_componentFunctor_of_bergner`,
   `componentCategoryEquivOfBergner`, `transportTopology`, `mem_transportTopology_obj_iff`,
   `transportTopology_eq_of_obj_iff`).
2. **Bergner fibrant replacement** (`exists_bergnerFibrantReplacement`): every small simplicial
   category `T` admits a Dwyer–Kan weak equivalence `r : T ⟶ T_fib` whose target `T_fib` is
   locally Kan.
3. **Exact invariance of enriched local weak equivalences under restriction**
   (`restriction_diagramLocalWeakEquivalences_iff`): for `τ' = transportTopology _ τ`, a morphism
   `f` of enriched presheaves on `T'` is a `τ'`-local weak equivalence iff
   `(restriction SSet.{u} (opHom i)).map f` is a `τ`-local weak equivalence.
4. **Local projective Quillen equivalence** (`isLeftProper_simplicialDiagramProjectiveModel`,
   `isQuillenEquivalence_extensionLeft_projective`, `isQuillenAdjunction_extensionLeft_local`,
   `isQuillenEquivalence_extensionLeft_local`): left Kan extension and restriction along `opHom i`
   form a Quillen equivalence between the enriched local projective model structures on `T` and `T'`.
5. **Enriched adjunction and coherent-nerve equivalences** (`restrictionEnriched`,
   `restrictionCotensorIso`, `extensionLeftForget`, `extensionLeftForgetAdjunction`,
   `isIso_enrichedAdjunctionHom_extensionLeft`, `extensionLeftEnrichedAdjunction`,
   `bifibrantCategoryNerveIsoDiagramBifibrantNerve`,
   `exists_categoricalEquivalence_localDiagramBifibrantNerve_of_dkEquivalence`,
   `exists_categoricalEquivalence_localSubcategory_of_dkEquivalence`,
   `exists_bergnerFibrantReplacement_localDiagramBifibrantNerve_equivalence`,
   `exists_categoricalEquivalence_hypercompletion_arbitraryBase`).

**Companion modules completing HTT Remark 6.5.2.15:**
- The locally Kan prestack comparison `Θ : N(A'°) ≃ P(N(T_fib))` (`PrestackComparison`) and
  identification of `W` with arrows inverted by `L a Θ` (`LocalClassIdentification`) are combined
  with `exists_categoricalEquivalence_hypercompletion_arbitraryBase` in
  `HypercompletionEquivalence` to yield the unconditional Remark `6.5.2.15` equivalence for
  arbitrary `T`.
-/

public section

open CategoryTheory CategoryTheory.Functor EnrichedCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.HypercompletePresentation
open HigherToposTheory.JoyalBergner
open HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.CombinatorialModelPresentability
open scoped Simplicial SimplicialSelfEnrichment SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.EnrichedSiteLocalModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory EnrichedModel.isMonoidal_weakEquivalences_kan

/-! ### Section 1: Component-category equivalence and Grothendieck topology transport -/

section ComponentTopologyTransport

/-- A Dwyer–Kan (Bergner) weak equivalence `i : T ⟶ T'` induces an equivalence of component
categories `ComponentCategory.{u} T ⥤ ComponentCategory.{u} T'`. -/
theorem isEquivalence_componentFunctor_of_bergner {T T' : SmallSimplicialCategory.{u}}
    (i : T ⟶ T') (hi : bergnerWeakEquivalences i) :
    (componentFunctor i).IsEquivalence := by
  have hgeo := (SimplicialFunctor.isGeometricEquivalence_iff i).1 ((bergnerWeakEquivalences_iff i).1 hi)
  exact (SimplicialFunctor.IsFullyFaithful.isEquivalence_iff (F := i) hgeo.1).2 hgeo.2

/-- The equivalence `ComponentCategory.{u} T ≌ ComponentCategory.{u} T'` induced by a Bergner
weak equivalence `i : T ⟶ T'`, with underlying forward functor `componentFunctor i`. -/
@[expose] def componentCategoryEquivOfBergner {T T' : SmallSimplicialCategory.{u}}
    (i : T ⟶ T') (hi : bergnerWeakEquivalences i) :
    ComponentCategory.{u} T ≌ ComponentCategory.{u} T' :=
  letI := isEquivalence_componentFunctor_of_bergner i hi
  (componentFunctor i).asEquivalence

@[simp]
theorem componentCategoryEquivOfBergner_functor {T T' : SmallSimplicialCategory.{u}}
    (i : T ⟶ T') (hi : bergnerWeakEquivalences i) :
    (componentCategoryEquivOfBergner i hi).functor = componentFunctor i :=
  rfl

/-- Pullback of a sieve along an isomorphism preserves and reflects covering in any Grothendieck
topology. -/
theorem sieve_pullback_mem_iff_of_isIso {C : Type*} [Category* C]
    (τ : GrothendieckTopology C) {x y : C} (e : x ≅ y) (S : Sieve y) :
    S.pullback e.hom ∈ τ x ↔ S ∈ τ y := by
  constructor
  · intro h
    have h' := τ.pullback_stable e.inv h
    rwa [← Sieve.pullback_comp, e.inv_hom_id, Sieve.pullback_id] at h'
  · intro h
    exact τ.pullback_stable e.hom h

/-- Helper: functor pullback along `F` commutes with sieve pullback along `F.map g`. -/
private theorem sieve_functorPullback_pullback_map {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {x y : C} (g : x ⟶ y) (S : Sieve (F.obj y)) :
    Sieve.functorPullback F (S.pullback (F.map g)) = (Sieve.functorPullback F S).pullback g := by
  ext z f
  change S.arrows (F.map f ≫ F.map g) ↔ S.arrows (F.map (f ≫ g))
  rw [F.map_comp]

/-- Transport a Grothendieck topology `τ` along an equivalence of categories `e : C ≌ D`. -/
@[expose] def transportTopology {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) (τ : GrothendieckTopology C) : GrothendieckTopology D where
  sieves y := {S | Sieve.functorPullback e.functor (S.pullback (e.counitIso.hom.app y)) ∈
    τ (e.inverse.obj y)}
  top_mem' y := by
    change Sieve.functorPullback e.functor ((⊤ : Sieve y).pullback (e.counitIso.hom.app y)) ∈
      τ (e.inverse.obj y)
    have h : Sieve.functorPullback e.functor ((⊤ : Sieve y).pullback (e.counitIso.hom.app y)) =
        ⊤ := by
      ext z f
      simp [Sieve.functorPullback]
    rw [h]
    exact τ.top_mem _
  pullback_stable' y z S f hS := by
    have hnat : e.counitIso.hom.app z ≫ f =
        e.functor.map (e.inverse.map f) ≫ e.counitIso.hom.app y :=
      (e.counitIso.hom.naturality f).symm
    change Sieve.functorPullback e.functor
      ((S.pullback f).pullback (e.counitIso.hom.app z)) ∈ τ (e.inverse.obj z)
    rw [← Sieve.pullback_comp, hnat, Sieve.pullback_comp, sieve_functorPullback_pullback_map]
    exact τ.pullback_stable (e.inverse.map f) hS
  transitive' y R hR S hS := by
    change Sieve.functorPullback e.functor
      (S.pullback (e.counitIso.hom.app y)) ∈ τ (e.inverse.obj y)
    refine τ.transitive hR _ ?_
    intro w g hg
    let f : e.functor.obj w ⟶ y := e.functor.map g ≫ e.counitIso.hom.app y
    have hf : R.arrows f := hg
    have hSf : Sieve.functorPullback e.functor
        ((S.pullback f).pullback (e.counitIso.hom.app (e.functor.obj w))) ∈
        τ (e.inverse.obj (e.functor.obj w)) := hS hf
    have hunit : (Sieve.functorPullback e.functor
        ((S.pullback f).pullback (e.counitIso.hom.app (e.functor.obj w)))).pullback
          (e.unitIso.hom.app w) ∈ τ w :=
      τ.pullback_stable (e.unitIso.hom.app w) hSf
    rw [← sieve_functorPullback_pullback_map, ← Sieve.pullback_comp] at hunit
    have hid : e.functor.map (e.unitIso.hom.app w) ≫ e.counitIso.hom.app (e.functor.obj w) =
        𝟙 (e.functor.obj w) := e.functor_unitIso_comp w
    rw [hid] at hunit
    have hidS : (S.pullback f).pullback (𝟙 (e.functor.obj w)) = S.pullback f := by
      ext z k; simp
    rw [hidS] at hunit
    change Sieve.functorPullback e.functor
      (S.pullback (e.functor.map g ≫ e.counitIso.hom.app y)) ∈ τ w at hunit
    rwa [Sieve.pullback_comp, sieve_functorPullback_pullback_map] at hunit

/-- On the image of `e.functor`, a sieve `S` covers in `transportTopology e τ` iff its functor
pullback along `e.functor` covers in `τ`. -/
theorem mem_transportTopology_obj_iff {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) (τ : GrothendieckTopology C) (x : C) (S : Sieve (e.functor.obj x)) :
    S ∈ transportTopology e τ (e.functor.obj x) ↔ Sieve.functorPullback e.functor S ∈ τ x := by
  have hunit := sieve_pullback_mem_iff_of_isIso τ (e.unitIso.app x)
    (Sieve.functorPullback e.functor (S.pullback (e.counitIso.hom.app (e.functor.obj x))))
  change Sieve.functorPullback e.functor
      (S.pullback (e.counitIso.hom.app (e.functor.obj x))) ∈
      τ ((e.functor ⋙ e.inverse).obj x) ↔
    Sieve.functorPullback e.functor S ∈ τ x
  rw [← hunit, ← sieve_functorPullback_pullback_map, ← Sieve.pullback_comp]
  have hid : e.functor.map (e.unitIso.hom.app x) ≫ e.counitIso.hom.app (e.functor.obj x) =
      𝟙 (e.functor.obj x) := e.functor_unitIso_comp x
  change Sieve.functorPullback e.functor
      (Sieve.pullback (e.functor.map (e.unitIso.hom.app x) ≫
        e.counitIso.hom.app (e.functor.obj x)) S) ∈ τ ((𝟭 C).obj x) ↔
    Sieve.functorPullback e.functor S ∈ τ x
  rw [hid]
  have hidS : S.pullback (𝟙 (e.functor.obj x)) = S := by ext z k; simp
  rw [hidS]
  rfl

/-- Uniqueness of the transported topology: any topology `τ'` on `D` satisfying the pullback
characterization on `e.functor.obj x` equals `transportTopology e τ`. -/
theorem transportTopology_eq_of_obj_iff {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) (τ : GrothendieckTopology C) (τ' : GrothendieckTopology D)
    (h : ∀ (x : C) (S : Sieve (e.functor.obj x)),
      S ∈ τ' (e.functor.obj x) ↔ Sieve.functorPullback e.functor S ∈ τ x) :
    τ' = transportTopology e τ := by
  ext y S
  have h1 := sieve_pullback_mem_iff_of_isIso τ' (e.counitIso.app y) S
  have h2 := sieve_pullback_mem_iff_of_isIso (transportTopology e τ) (e.counitIso.app y) S
  change S ∈ τ' ((𝟭 D).obj y) ↔ S ∈ (transportTopology e τ) ((𝟭 D).obj y)
  rw [← h1, ← h2]
  exact (h (e.inverse.obj y) _).trans (mem_transportTopology_obj_iff e τ (e.inverse.obj y) _).symm

end ComponentTopologyTransport

/-! ### Section 2: Bergner fibrant replacement for arbitrary small simplicial categories -/

section BergnerReplacement

/-- **Bergner fibrant replacement:** every small simplicial category `T` admits a Dwyer–Kan
(Bergner) weak equivalence `r : T ⟶ T_fib` into a locally Kan small simplicial category `T_fib`. -/
theorem exists_bergnerFibrantReplacement (T : SmallSimplicialCategory.{u}) :
    ∃ (T_fib : SmallSimplicialCategory.{u}) (r : T ⟶ T_fib),
      bergnerWeakEquivalences r ∧
      ∀ x y : T_fib, (x ⟶[SSet.{u}] y).KanComplex := by
  obtain ⟨M, -, hC, hW, -, -, -⟩ := exists_bergnerModelCategory_quillenEquivalence.{u}
  let _ : ModelCategory SmallSimplicialCategory.{u} := M
  let fac := factorizationData (trivialCofibrations SmallSimplicialCategory.{u})
    (fibrations SmallSimplicialCategory.{u}) (terminal.from T)
  have hfib : IsFibrant fac.Z := by
    rw [isFibrant_iff, fibration_iff, show terminal.from fac.Z = fac.p from terminal.hom_ext _ _]
    exact fac.hp
  let _ : IsFibrant fac.Z := hfib
  have hr : bergnerWeakEquivalences fac.i := by
    rw [← hW]
    exact fac.hi.2
  exact ⟨fac.Z, fac.i, hr, locallyKan_of_isFibrant hC hW fac.Z⟩

end BergnerReplacement

/-! ### Section 3: Exact invariance of `diagramLocalWeakEquivalences` under restriction -/

section LocalWeakEquivalenceInvariance

variable {T T' : SmallSimplicialCategory.{u}}

/-- On `0`-simplices, a simplicial functor `i : T ⟶ T'` acts as a functor
`vertexCategory T ⥤ vertexCategory T'`. -/
@[expose] def vertexFunctor (i : T ⟶ T') : vertexCategory T ⥤ vertexCategory T' :=
  (simplicialEnrichmentVertices.map i).toFunctor

@[simp]
theorem vertexFunctor_obj (i : T ⟶ T') (x : vertexCategory T) :
    ofVertex ((vertexFunctor i).obj x) = i.obj (ofVertex x) :=
  rfl

@[simp]
theorem vertexFunctor_map (i : T ⟶ T') {x y : vertexCategory T} (f : x ⟶ y) :
    (vertexFunctor i).map f = (i.map (ofVertex x) (ofVertex y)).app (op ⦋0⦌) f :=
  rfl

theorem vertexToComponentFunctor_comp_componentFunctor (i : T ⟶ T') :
    vertexToComponentFunctor T ⋙ componentFunctor i =
      vertexFunctor i ⋙ vertexToComponentFunctor T' := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
  simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id,
    vertexToComponentFunctor_map, vertexFunctor_map]
  rfl

/-- Compatibility of `degreeZeroActionMap` with restriction along `opHom i`. -/
private theorem degreeZeroActionMap_restriction (i : T ⟶ T')
    (E : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))
    {x y : vertexCategory T} (g : y ⟶ x) :
    degreeZeroActionMap T ((simplicialDiagramToPresheaf T).obj
        ((restriction SSet.{u} (opHom i)).obj E)) g =
      degreeZeroActionMap T' ((simplicialDiagramToPresheaf T').obj E) ((vertexFunctor i).map g) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro v
  have hnat := (i.map (ofVertex y) (ofVertex x)).naturality_apply
    (SimplexCategory.isTerminalZero.op.to d) g
  change (i.map (ofVertex y) (ofVertex x)).app d
      ((ofVertex y ⟶[SSet.{u}] ofVertex x).map (SimplexCategory.isTerminalZero.op.to d) g) =
    (i.obj (ofVertex y) ⟶[SSet.{u}] i.obj (ofVertex x)).map
      (SimplexCategory.isTerminalZero.op.to d) ((vertexFunctor i).map g) at hnat
  have hact : ((simplicialDiagramToPresheaf T).obj
        ((restriction SSet.{u} (opHom i)).obj E)).presheaf.action (ofVertex y) (ofVertex x) =
      (i.map (ofVertex y) (ofVertex x) ▷ E.toEnrichedFunctor.obj (op (i.obj (ofVertex x)))) ≫
        ((simplicialDiagramToPresheaf T').obj E).presheaf.action
          (i.obj (ofVertex y)) (i.obj (ofVertex x)) := by
    change (β_ _ _).hom ≫ MonoidalClosed.uncurry
        (i.map (ofVertex y) (ofVertex x) ≫
          E.toEnrichedFunctor.map (op (i.obj (ofVertex x))) (op (i.obj (ofVertex y)))) =
      (i.map (ofVertex y) (ofVertex x) ▷ _) ≫ (β_ _ _).hom ≫
        MonoidalClosed.uncurry
          (E.toEnrichedFunctor.map (op (i.obj (ofVertex x))) (op (i.obj (ofVertex y))))
    rw [MonoidalClosed.uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]
  change (((simplicialDiagramToPresheaf T).obj
      ((restriction SSet.{u} (opHom i)).obj E)).presheaf.action (ofVertex y) (ofVertex x)).app d
      ⟨(ofVertex y ⟶[SSet.{u}] ofVertex x).map (SimplexCategory.isTerminalZero.op.to d) g, v⟩ =
    (((simplicialDiagramToPresheaf T').obj E).presheaf.action
      (i.obj (ofVertex y)) (i.obj (ofVertex x))).app d
      ⟨(i.obj (ofVertex y) ⟶[SSet.{u}] i.obj (ofVertex x)).map
        (SimplexCategory.isTerminalZero.op.to d) ((vertexFunctor i).map g), v⟩
  rw [hact]
  change (((simplicialDiagramToPresheaf T').obj E).presheaf.action
      (i.obj (ofVertex y)) (i.obj (ofVertex x))).app d
      ⟨(i.map (ofVertex y) (ofVertex x)).app d
        ((ofVertex y ⟶[SSet.{u}] ofVertex x).map (SimplexCategory.isTerminalZero.op.to d) g), v⟩ = _
  rw [hnat]

/-- On a restricted diagram, `diagramDegreeZeroRestriction` agrees with ordinary precomposition
along `(vertexFunctor i).op`. -/
theorem diagramDegreeZeroRestriction_restriction_map (i : T ⟶ T')
    (E : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))
    {x y : vertexCategory T} (g : y ⟶ x) :
    ((diagramDegreeZeroRestriction T).obj ((restriction SSet.{u} (opHom i)).obj E)).map g.op =
      ((diagramDegreeZeroRestriction T').obj E).map ((vertexFunctor i).map g).op :=
  degreeZeroActionMap_restriction i E g

/-- On a restricted morphism `R_i.map p`, the strict-lift sieve at `x : vertexCategory T` pulls
back along `vertexFunctor i` from the strict-lift sieve of `p` at `(vertexFunctor i).obj x`. -/
private theorem strictLiftSieve_restriction_iff (i : T ⟶ T')
    {E D : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)} (p : E ⟶ D)
    (x : vertexCategory T) (n : ℕ)
    (u : (∂Δ[n] : SSet.{u}) ⟶ E.toEnrichedFunctor.obj (op (i.obj (ofVertex x))))
    (v : (Δ[n] : SSet.{u}) ⟶ D.toEnrichedFunctor.obj (op (i.obj (ofVertex x))))
    {y : vertexCategory T} (g : y ⟶ x) :
    (LocalModelStructure.strictLiftSieve
      ((diagramDegreeZeroRestriction T).map ((restriction SSet.{u} (opHom i)).map p)) u v).arrows g ↔
    (LocalModelStructure.strictLiftSieve
      ((diagramDegreeZeroRestriction T').map p) (c := (vertexFunctor i).obj x) u v).arrows
        ((vertexFunctor i).map g) := by
  change (∃ l, (SSet.boundary n).ι ≫ l =
        u ≫ ((diagramDegreeZeroRestriction T).obj ((restriction SSet.{u} (opHom i)).obj E)).map g.op ∧
      l ≫ ((diagramDegreeZeroRestriction T).map ((restriction SSet.{u} (opHom i)).map p)).app (op y) =
        v ≫ ((diagramDegreeZeroRestriction T).obj ((restriction SSet.{u} (opHom i)).obj D)).map g.op) ↔
    (∃ l, (SSet.boundary n).ι ≫ l =
        u ≫ ((diagramDegreeZeroRestriction T').obj E).map ((vertexFunctor i).map g).op ∧
      l ≫ ((diagramDegreeZeroRestriction T').map p).app (op ((vertexFunctor i).obj y)) =
        v ≫ ((diagramDegreeZeroRestriction T').obj D).map ((vertexFunctor i).map g).op)
  rw [diagramDegreeZeroRestriction_restriction_map i E g,
    diagramDegreeZeroRestriction_restriction_map i D g]
  have hp : ((diagramDegreeZeroRestriction T).map ((restriction SSet.{u} (opHom i)).map p)).app
        (op y) =
      ((diagramDegreeZeroRestriction T').map p).app (op ((vertexFunctor i).obj y)) := by
    change SimplicialPresheafDiagram.component
        ((simplicialDiagramToPresheaf T).map ((restriction SSet.{u} (opHom i)).map p)) (ofVertex y) =
      SimplicialPresheafDiagram.component ((simplicialDiagramToPresheaf T').map p)
        (i.obj (ofVertex y))
    rw [simplicialDiagramToPresheaf_map_component, simplicialDiagramToPresheaf_map_component,
      restriction_map_component]
    rfl
  rw [hp]
  rfl

/-- For a projective fibration `p : E ⟶ D`, the component-image of the strict-lift sieve of
`R_i.map p` at `x` is the functor pullback along `componentFunctor i` of the component-image of
the strict-lift sieve of `p` at `i x`. -/
private theorem sieveImage_strictLiftSieve_restriction (i : T ⟶ T')
    {E D : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)} (p : E ⟶ D)
    (hp : EnrichedFunctorCategory.projectiveFibrations p)
    (x : vertexCategory T) (n : ℕ)
    (u : (∂Δ[n] : SSet.{u}) ⟶ E.toEnrichedFunctor.obj (op (i.obj (ofVertex x))))
    (v : (Δ[n] : SSet.{u}) ⟶ D.toEnrichedFunctor.obj (op (i.obj (ofVertex x))))
    (hsq : (SSet.boundary n).ι ≫ v = u ≫ EnrichedFunctorCategory.component p (op (i.obj (ofVertex x)))) :
    sieveImage T (LocalModelStructure.strictLiftSieve
      ((diagramDegreeZeroRestriction T).map ((restriction SSet.{u} (opHom i)).map p)) u v) =
    Sieve.functorPullback (componentFunctor i)
      (sieveImage T' (LocalModelStructure.strictLiftSieve
        ((diagramDegreeZeroRestriction T').map p) (c := (vertexFunctor i).obj x) u v)) := by
  have hp' : SimplicialPresheafDiagram.projectiveFibrations T'
      ((simplicialDiagramToPresheaf T').map p) := fun z ↦ by
    rw [simplicialDiagramToPresheaf_map_component]
    exact hp (op z)
  have hsq' : (SSet.boundary n).ι ≫ v =
      u ≫ SimplicialPresheafDiagram.component ((simplicialDiagramToPresheaf T').map p)
        (ofVertex ((vertexFunctor i).obj x)) := by
    simpa [simplicialDiagramToPresheaf_map_component] using hsq
  ext y β
  change (sieveImage T (LocalModelStructure.strictLiftSieve
      ((diagramDegreeZeroRestriction T).map ((restriction SSet.{u} (opHom i)).map p)) u v)).arrows β ↔
    (sieveImage T' (LocalModelStructure.strictLiftSieve
      ((diagramDegreeZeroRestriction T').map p) (c := (vertexFunctor i).obj x) u v)).arrows
        ((componentFunctor i).map β)
  rw [mem_sieveImage_iff, mem_sieveImage_iff]
  constructor
  · rintro ⟨g, rfl, hg⟩
    exact ⟨(vertexFunctor i).map g, rfl, (strictLiftSieve_restriction_iff i p x n u v g).1 hg⟩
  · rintro ⟨h, hh, hmem⟩
    obtain ⟨g, rfl⟩ :=
      (vertexToComponentFunctor T).map_surjective (X := componentToVertex y) (Y := x) β
    refine ⟨g, rfl, (strictLiftSieve_restriction_iff i p x n u v g).2 ?_⟩
    have hEq : (vertexToComponentFunctor T').map h =
        (vertexToComponentFunctor T').map ((vertexFunctor i).map g) := by
      rw [hh]
      exact (Functor.congr_hom (vertexToComponentFunctor_comp_componentFunctor i) g).trans
        (by simp)
    exact (hasStrictLift_iff_of_homMk_eq T' ((simplicialDiagramToPresheaf T').map p)
      hp' hsq' h ((vertexFunctor i).map g) hEq).1 hmem

/-- Pullback of the component-image strict-lift sieve along `homMk a` equals the component-image
strict-lift sieve of the pulled-back boundary square. -/
private theorem sieveImage_strictLiftSieve_pullback
    {E D : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)} (p : E ⟶ D)
    (hp : EnrichedFunctorCategory.projectiveFibrations p)
    {x' y' : vertexCategory T'} (a : y' ⟶ x') (n : ℕ)
    (u : (∂Δ[n] : SSet.{u}) ⟶ E.toEnrichedFunctor.obj (op (ofVertex x')))
    (v : (Δ[n] : SSet.{u}) ⟶ D.toEnrichedFunctor.obj (op (ofVertex x')))
    (hsq : (SSet.boundary n).ι ≫ v = u ≫ EnrichedFunctorCategory.component p (op (ofVertex x'))) :
    (sieveImage T' (LocalModelStructure.strictLiftSieve
      ((diagramDegreeZeroRestriction T').map p) u v)).pullback
        ((vertexToComponentFunctor T').map a) =
    sieveImage T' (LocalModelStructure.strictLiftSieve
      ((diagramDegreeZeroRestriction T').map p)
      (u ≫ ((diagramDegreeZeroRestriction T').obj E).map a.op)
      (v ≫ ((diagramDegreeZeroRestriction T').obj D).map a.op)) := by
  have hp' : SimplicialPresheafDiagram.projectiveFibrations T'
      ((simplicialDiagramToPresheaf T').map p) := fun z ↦ by
    rw [simplicialDiagramToPresheaf_map_component]
    exact hp (op z)
  have hsq' : (SSet.boundary n).ι ≫ v =
      u ≫ SimplicialPresheafDiagram.component ((simplicialDiagramToPresheaf T').map p)
        (ofVertex x') := by
    simpa [simplicialDiagramToPresheaf_map_component] using hsq
  have hmem_comp : ∀ {z' : vertexCategory T'} (b : z' ⟶ y'),
      (LocalModelStructure.strictLiftSieve ((diagramDegreeZeroRestriction T').map p) u v).arrows
          (b ≫ a) ↔
      (LocalModelStructure.strictLiftSieve ((diagramDegreeZeroRestriction T').map p)
        (u ≫ ((diagramDegreeZeroRestriction T').obj E).map a.op)
        (v ≫ ((diagramDegreeZeroRestriction T').obj D).map a.op)).arrows b := by
    intro z' b
    change (∃ l, (SSet.boundary n).ι ≫ l =
          u ≫ ((diagramDegreeZeroRestriction T').obj E).map (b ≫ a).op ∧
        l ≫ ((diagramDegreeZeroRestriction T').map p).app (op z') =
          v ≫ ((diagramDegreeZeroRestriction T').obj D).map (b ≫ a).op) ↔
      (∃ l, (SSet.boundary n).ι ≫ l =
          (u ≫ ((diagramDegreeZeroRestriction T').obj E).map a.op) ≫
            ((diagramDegreeZeroRestriction T').obj E).map b.op ∧
        l ≫ ((diagramDegreeZeroRestriction T').map p).app (op z') =
          (v ≫ ((diagramDegreeZeroRestriction T').obj D).map a.op) ≫
            ((diagramDegreeZeroRestriction T').obj D).map b.op)
    simp only [op_comp, Functor.map_comp, Category.assoc]
  ext z' β
  change (sieveImage T' (LocalModelStructure.strictLiftSieve
      ((diagramDegreeZeroRestriction T').map p) u v)).arrows
        (β ≫ (vertexToComponentFunctor T').map a) ↔
    (sieveImage T' (LocalModelStructure.strictLiftSieve
      ((diagramDegreeZeroRestriction T').map p)
      (u ≫ ((diagramDegreeZeroRestriction T').obj E).map a.op)
      (v ≫ ((diagramDegreeZeroRestriction T').obj D).map a.op))).arrows β
  rw [mem_sieveImage_iff, mem_sieveImage_iff]
  constructor
  · rintro ⟨f, hf, hmem⟩
    obtain ⟨b, rfl⟩ :=
      (vertexToComponentFunctor T').map_surjective (X := componentToVertex z') (Y := y') β
    refine ⟨b, rfl, (hmem_comp b).1 ?_⟩
    have hEq : (vertexToComponentFunctor T').map f = (vertexToComponentFunctor T').map (b ≫ a) := by
      rw [hf, (vertexToComponentFunctor T').map_comp]
    exact (hasStrictLift_iff_of_homMk_eq T' ((simplicialDiagramToPresheaf T').map p)
      hp' hsq' f (b ≫ a) hEq).1 hmem
  · rintro ⟨b, rfl, hmem⟩
    exact ⟨b ≫ a, (vertexToComponentFunctor T').map_comp b a, (hmem_comp b).2 hmem⟩

/-- `diagramLocalWeakEquivalences T τ` satisfies the 2-out-of-3 property. -/
instance hasTwoOutOfThree_diagramLocalWeakEquivalences
    (T : SmallSimplicialCategory.{u}) (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    (diagramLocalWeakEquivalences T τ).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    change LocalModelStructure.localEquivalences (robustVertexTopology T τ)
      ((diagramDegreeZeroRestriction T).map (f ≫ g))
    rw [Functor.map_comp]
    exact (LocalModelStructure.localEquivalences (robustVertexTopology T τ)).comp_mem _ _ hf hg
  of_precomp f g hf hfg := by
    change LocalModelStructure.localEquivalences (robustVertexTopology T τ)
      ((diagramDegreeZeroRestriction T).map (f ≫ g)) at hfg
    rw [Functor.map_comp] at hfg
    exact (LocalModelStructure.localEquivalences (robustVertexTopology T τ)).of_precomp _ _ hf hfg
  of_postcomp f g hg hfg := by
    change LocalModelStructure.localEquivalences (robustVertexTopology T τ)
      ((diagramDegreeZeroRestriction T).map (f ≫ g)) at hfg
    rw [Functor.map_comp] at hfg
    exact (LocalModelStructure.localEquivalences (robustVertexTopology T τ)).of_postcomp _ _ hg hfg

/-- **Exact invariance of enriched local weak equivalences under restriction along a DK
equivalence:** for `i : T ⟶ T'` a Bergner weak equivalence and `τ' = transportTopology _ τ`,
a morphism `f` in `SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)` is a `τ'`-local
weak equivalence if and only if `(restriction SSet.{u} (opHom i)).map f` is a `τ`-local weak
equivalence. -/
theorem restriction_diagramLocalWeakEquivalences_iff
    (i : T ⟶ T') (hi : bergnerWeakEquivalences i)
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    {E D : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)} (f : E ⟶ D) :
    diagramLocalWeakEquivalences T τ ((restriction SSet.{u} (opHom i)).map f) ↔
      diagramLocalWeakEquivalences T'
        (transportTopology (componentCategoryEquivOfBergner i hi) τ) f := by
  let e := componentCategoryEquivOfBergner i hi
  let τ' := transportTopology e τ
  let R := restriction SSet.{u} (opHom i)
  -- Step 1: replace `f` by a projective fibration `p : E' ⟶ D'` between projectively fibrant
  -- diagrams in the unlocalized projective model on `T'ᵒᵖ`.
  obtain ⟨P', _, _, hwP', hfP', _, _⟩ :=
    exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} T'ᵒᵖ)
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) := P'
  let facD := factorizationData
    (trivialCofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
    (fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
    (terminal.from D)
  let facF := factorizationData
    (trivialCofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
    (fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
    (f ≫ facD.i)
  let p : facF.Z ⟶ facD.Z := facF.p
  have hdD_diag : EnrichedFunctorCategory.diagramWeakEquivalences facD.i := hwP' ▸ facD.hi.2
  have hj_diag : EnrichedFunctorCategory.diagramWeakEquivalences facF.i := hwP' ▸ facF.hi.2
  have hdD_loc' : diagramLocalWeakEquivalences T' τ' facD.i :=
    diagramWeakEquivalences_le_diagramLocalWeakEquivalences T' τ' _ hdD_diag
  have hj_loc' : diagramLocalWeakEquivalences T' τ' facF.i :=
    diagramWeakEquivalences_le_diagramLocalWeakEquivalences T' τ' _ hj_diag
  have hdD_loc : diagramLocalWeakEquivalences T τ (R.map facD.i) :=
    diagramWeakEquivalences_le_diagramLocalWeakEquivalences T τ _ fun x ↦ by
      rw [restriction_map_component]
      exact hdD_diag _
  have hj_loc : diagramLocalWeakEquivalences T τ (R.map facF.i) :=
    diagramWeakEquivalences_le_diagramLocalWeakEquivalences T τ _ fun x ↦ by
      rw [restriction_map_component]
      exact hj_diag _
  -- Reduce both sides from `f` to `p` by 2-out-of-3.
  have hred' : diagramLocalWeakEquivalences T' τ' f ↔ diagramLocalWeakEquivalences T' τ' p := by
    have h1 : diagramLocalWeakEquivalences T' τ' f ↔
        diagramLocalWeakEquivalences T' τ' (f ≫ facD.i) :=
      ⟨fun hf ↦ (diagramLocalWeakEquivalences T' τ').comp_mem _ _ hf hdD_loc',
       fun hcomp ↦ (diagramLocalWeakEquivalences T' τ').of_postcomp _ _ hdD_loc' hcomp⟩
    have h2 : diagramLocalWeakEquivalences T' τ' (facF.i ≫ p) ↔
        diagramLocalWeakEquivalences T' τ' p :=
      ⟨fun hcomp ↦ (diagramLocalWeakEquivalences T' τ').of_precomp _ _ hj_loc' hcomp,
       fun hp ↦ (diagramLocalWeakEquivalences T' τ').comp_mem _ _ hj_loc' hp⟩
    have h3 : diagramLocalWeakEquivalences T' τ' (f ≫ facD.i) ↔
        diagramLocalWeakEquivalences T' τ' (facF.i ≫ p) := by
      have heq : facF.i ≫ p = f ≫ facD.i := facF.fac
      rw [heq]
    exact h1.trans (h3.trans h2)
  have hred : diagramLocalWeakEquivalences T τ (R.map f) ↔
      diagramLocalWeakEquivalences T τ (R.map p) := by
    have hfacR : R.map facF.i ≫ R.map p = R.map f ≫ R.map facD.i := by
      rw [← R.map_comp, ← R.map_comp, facF.fac]
    have h1 : diagramLocalWeakEquivalences T τ (R.map f) ↔
        diagramLocalWeakEquivalences T τ (R.map f ≫ R.map facD.i) :=
      ⟨fun hf ↦ (diagramLocalWeakEquivalences T τ).comp_mem _ _ hf hdD_loc,
       fun hcomp ↦ (diagramLocalWeakEquivalences T τ).of_postcomp _ _ hdD_loc hcomp⟩
    have h2 : diagramLocalWeakEquivalences T τ (R.map facF.i ≫ R.map p) ↔
        diagramLocalWeakEquivalences T τ (R.map p) :=
      ⟨fun hcomp ↦ (diagramLocalWeakEquivalences T τ).of_precomp _ _ hj_loc hcomp,
       fun hp ↦ (diagramLocalWeakEquivalences T τ).comp_mem _ _ hj_loc hp⟩
    have h3 : diagramLocalWeakEquivalences T τ (R.map f ≫ R.map facD.i) ↔
        diagramLocalWeakEquivalences T τ (R.map facF.i ≫ R.map p) := by
      rw [hfacR]
    exact h1.trans (h3.trans h2)
  rw [hred, hred']
  -- Step 2: `p` is a projective fibration between objectwise Kan diagrams.
  have hp_fib : EnrichedFunctorCategory.projectiveFibrations p := hfP' ▸ facF.hp
  have hD'_term : fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))
      (terminal.from facD.Z) := by
    rw [show terminal.from facD.Z = facD.p from terminal.hom_ext _ _]
    exact facD.hp
  have hD'_fib : IsFibrant facD.Z := (isFibrant_iff facD.Z).2 ((fibration_iff _).2 hD'_term)
  have hE'_fib : IsFibrant facF.Z := by
    rw [isFibrant_iff, fibration_iff]
    have hcomp : p ≫ terminal.from facD.Z = terminal.from facF.Z := terminal.hom_ext _ _
    rw [← hcomp]
    exact (fibrations _).comp_mem _ _ facF.hp hD'_term
  have hKan_of_fib : ∀ (Z : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)),
      IsFibrant Z → ∀ x' : T', (Z.toEnrichedFunctor.obj (op x')).KanComplex := by
    intro Z hZ x'
    have hpf : EnrichedFunctorCategory.projectiveFibrations (terminal.from Z) :=
      hfP' ▸ ((fibration_iff _).1 ((isFibrant_iff Z).1 hZ))
    let (X : SSet.{u}) : (eCoyoneda SSet.{u} X).IsRightAdjoint :=
      (simplicialEnrichedTensors.tensorParameterAdjunction X).isRightAdjoint
    let : Enriched.HasConicalLimitsOfShape (Discrete PEmpty.{1}) SSet.{u} SSet.{u} :=
      ⟨fun _ ↦ { toHasLimit := inferInstance }⟩
    let _ : PreservesLimitsOfShape (Discrete PEmpty.{1})
        (evaluation (V := SSet.{u}) (C := EnrichedCat.of SSet.{u} T'ᵒᵖ) (A := SSet.{u}) (op x')) :=
      evaluation_preservesLimitsOfShape (op x')
    have hterm : IsTerminal ((evaluation (V := SSet.{u}) (C := EnrichedCat.of SSet.{u} T'ᵒᵖ)
        (A := SSet.{u}) (op x')).obj
        (⊤_ (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))) :=
      IsTerminal.isTerminalObj (evaluation (V := SSet.{u}) (C := EnrichedCat.of SSet.{u} T'ᵒᵖ)
        (A := SSet.{u}) (op x')) _ terminalIsTerminal
    have hfibZ : fibrations SSet.{u} (component (terminal.from Z) (op x')) := hpf (op x')
    have hfibT : fibrations SSet.{u} (terminal.from (Z.toEnrichedFunctor.obj (op x'))) := by
      have heq : component (terminal.from Z) (op x') ≫ (hterm.uniqueUpToIso terminalIsTerminal).hom =
          terminal.from (Z.toEnrichedFunctor.obj (op x')) := terminal.hom_ext _ _
      rw [← heq]
      exact (fibrations SSet.{u}).comp_mem _ _ hfibZ ((fibrations SSet.{u}).of_isIso _)
    exact (kanQuillen_isFibrant_iff_kanComplex _).1
      ((isFibrant_iff _).2 ((fibration_iff _).2 hfibT))
  have hE'_kan : ∀ x' : T', (facF.Z.toEnrichedFunctor.obj (op x')).KanComplex :=
    hKan_of_fib facF.Z hE'_fib
  have hD'_kan : ∀ x' : T', (facD.Z.toEnrichedFunctor.obj (op x')).KanComplex :=
    hKan_of_fib facD.Z hD'_fib
  have hRE'_kan : ∀ x : T, ((R.obj facF.Z).toEnrichedFunctor.obj (op x)).KanComplex :=
    fun x ↦ hE'_kan (i.obj x)
  have hRD'_kan : ∀ x : T, ((R.obj facD.Z).toEnrichedFunctor.obj (op x)).KanComplex :=
    fun x ↦ hD'_kan (i.obj x)
  have hp_presheaf : SimplicialPresheafDiagram.projectiveFibrations T'
      ((simplicialDiagramToPresheaf T').map p) := fun x' ↦ by
    rw [simplicialDiagramToPresheaf_map_component]
    exact hp_fib (op x')
  have hRp_presheaf : SimplicialPresheafDiagram.projectiveFibrations T
      ((simplicialDiagramToPresheaf T).map (R.map p)) := fun x ↦ by
    rw [simplicialDiagramToPresheaf_map_component, restriction_map_component]
    exact hp_fib (op (i.obj x))
  -- Step 3: apply `enrichedLocalWeakEquivalences_iff_sieveImage_mem` to `R.map p` and `p`.
  change enrichedLocalWeakEquivalences T τ ((simplicialDiagramToPresheaf T).map (R.map p)) ↔
    enrichedLocalWeakEquivalences T' τ' ((simplicialDiagramToPresheaf T').map p)
  rw [enrichedLocalWeakEquivalences_iff_sieveImage_mem T τ _ hRE'_kan hRD'_kan hRp_presheaf,
    enrichedLocalWeakEquivalences_iff_sieveImage_mem T' τ' _ hE'_kan hD'_kan hp_presheaf]
  constructor
  · intro hT x' n u v hsq
    have hsq0 : (SSet.boundary n).ι ≫ v =
        u ≫ EnrichedFunctorCategory.component p (op (ofVertex x')) := by
      simpa [simplicialDiagramToPresheaf_map_component] using hsq
    -- Use essential surjectivity of `e.functor = componentFunctor i` to pull `x'` back to `i x`.
    obtain ⟨x₀, ⟨α⟩⟩ := hi.2.mem_essImage ((vertexToComponentFunctor T').obj x')
    let x : vertexCategory T := componentToVertex x₀
    have hα_dom : (vertexToComponentFunctor T').obj ((vertexFunctor i).obj x) =
        (componentFunctor i).obj x₀ := rfl
    let α' : (vertexToComponentFunctor T').obj ((vertexFunctor i).obj x) ≅
        (vertexToComponentFunctor T').obj x' := eqToIso hα_dom ≪≫ α
    obtain ⟨a, ha⟩ := (vertexToComponentFunctor T').map_surjective
      (X := (vertexFunctor i).obj x) (Y := x') α'.hom
    let u' := u ≫ ((diagramDegreeZeroRestriction T').obj facF.Z).map a.op
    let v' := v ≫ ((diagramDegreeZeroRestriction T').obj facD.Z).map a.op
    have hsq_pull : (SSet.boundary n).ι ≫ v' =
        u' ≫ EnrichedFunctorCategory.component p (op (i.obj (ofVertex x))) := by
      have hnat := ((diagramDegreeZeroRestriction T').map p).naturality a.op
      change ((diagramDegreeZeroRestriction T').obj facF.Z).map a.op ≫
          SimplicialPresheafDiagram.component ((simplicialDiagramToPresheaf T').map p)
            (i.obj (ofVertex x)) =
        SimplicialPresheafDiagram.component ((simplicialDiagramToPresheaf T').map p) (ofVertex x') ≫
          ((diagramDegreeZeroRestriction T').obj facD.Z).map a.op at hnat
      rw [simplicialDiagramToPresheaf_map_component, simplicialDiagramToPresheaf_map_component] at hnat
      dsimp only [u', v']
      rw [← Category.assoc, hsq0, Category.assoc, ← hnat, ← Category.assoc]
    have hsq_R : (SSet.boundary n).ι ≫ v' =
        u' ≫ SimplicialPresheafDiagram.component
          ((simplicialDiagramToPresheaf T).map (R.map p)) (ofVertex x) := by
      rw [simplicialDiagramToPresheaf_map_component]
      dsimp only [R]
      rw [restriction_map_component]
      exact hsq_pull
    have hcov_T := hT x n u' v' hsq_R
    rw [show ((degreeZeroRestriction T).map ((simplicialDiagramToPresheaf T).map (R.map p))) =
        (diagramDegreeZeroRestriction T).map (R.map p) from rfl,
      sieveImage_strictLiftSieve_restriction i p hp_fib x n u' v' hsq_pull] at hcov_T
    have hcov_ix : sieveImage T' (LocalModelStructure.strictLiftSieve
        ((diagramDegreeZeroRestriction T').map p) (c := (vertexFunctor i).obj x) u' v') ∈
        τ' ((vertexToComponentFunctor T').obj ((vertexFunctor i).obj x)) :=
      (mem_transportTopology_obj_iff e τ ((vertexToComponentFunctor T).obj x) _).2 hcov_T
    rw [← sieveImage_strictLiftSieve_pullback p hp_fib a n u v hsq0, ha] at hcov_ix
    exact (sieve_pullback_mem_iff_of_isIso τ' α' _).1 hcov_ix
  · intro hT' x n u v hsq
    have hsq_i : (SSet.boundary n).ι ≫ v =
        u ≫ EnrichedFunctorCategory.component p (op (i.obj (ofVertex x))) := by
      rw [simplicialDiagramToPresheaf_map_component] at hsq
      dsimp only [R] at hsq
      rw [restriction_map_component] at hsq
      exact hsq
    have hsq_i' : (SSet.boundary n).ι ≫ v =
        u ≫ SimplicialPresheafDiagram.component ((simplicialDiagramToPresheaf T').map p)
          (ofVertex ((vertexFunctor i).obj x)) := by
      simpa [simplicialDiagramToPresheaf_map_component] using hsq_i
    have hcov_ix := hT' ((vertexFunctor i).obj x) n u v hsq_i'
    have hcov_T : Sieve.functorPullback (componentFunctor i)
        (sieveImage T' (LocalModelStructure.strictLiftSieve
          ((diagramDegreeZeroRestriction T').map p) (c := (vertexFunctor i).obj x) u v)) ∈
        τ ((vertexToComponentFunctor T).obj x) :=
      (mem_transportTopology_obj_iff e τ ((vertexToComponentFunctor T).obj x) _).1 hcov_ix
    rwa [show ((degreeZeroRestriction T).map ((simplicialDiagramToPresheaf T).map (R.map p))) =
        (diagramDegreeZeroRestriction T).map (R.map p) from rfl,
      sieveImage_strictLiftSieve_restriction i p hp_fib x n u v hsq_i]

end LocalWeakEquivalenceInvariance

/-! ### Section 4: Left properness and local projective Quillen equivalence -/

section LocalQuillenEquivalence

private theorem isPushout_component (C : SmallSimplicialCategory.{u})
    {A B A' B' : SimplicialDiagramCategory C} {i : A ⟶ B} {f : A ⟶ A'} {g : B ⟶ B'} {j : A' ⟶ B'}
    (sq : IsPushout i f g j) (x : C) :
    IsPushout (component i x) (component f x) (component g x) (component j x) := by
  have : PreservesColimitsOfSize.{u, u} (evaluation (V := SSet.{u}) (C := C) (A := SSet.{u}) x) :=
    evaluation_preservesColimitsOfSize simplicialEnrichedCotensors x
  have : PreservesColimitsOfSize.{0, 0} (evaluation (V := SSet.{u}) (C := C) (A := SSet.{u}) x) :=
    preservesColimitsOfSize_shrink _
  exact sq.map (evaluation (V := SSet.{u}) (C := C) (A := SSet.{u}) x)

/-- Every unlocalized projective model structure on `SimplicialDiagramCategory C` is left proper. -/
theorem isLeftProper_simplicialDiagramProjectiveModel (C : SmallSimplicialCategory.{u})
    (P : ModelCategory (SimplicialDiagramCategory C))
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory C) = EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    letI := P
    IsLeftProper (SimplicialDiagramCategory C) := by
  let _ : ModelCategory (SimplicialDiagramCategory C) := P
  have hV : ∀ K : SSet.{u}, IsCofibrant K := fun K ↦ by
    rw [isCofibrant_iff, cofibration_iff, SSet.modelCategoryQuillen.cofibrations_eq]
    exact (initialIsInitial (C := SSet.{u})).mono_from (initial.to K)
  have hProjLeInj :
      EnrichedFunctorCategory.projectiveCofibrations (V := SSet.{u}) (C := C) (A := SSet.{u}) ≤
      EnrichedFunctorCategory.injectiveCofibrations := by
    have : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
    have : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.2.1
    have hIrlp : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
      rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
    exact EnrichedFunctorCategory.projectiveCofibrations_le_injectiveCofibrations
      simplicialEnrichedTensors simplicialEnrichedCotensors hV
      simplicialEnrichedTensors_isModelCompatible SSet.modelCategoryQuillen.I hIrlp
  have hLP_SSet : IsLeftProper SSet.{u} := isLeftProper_of_all_cofibrant SSet.{u} hV
  have hPcof := cofibrations_eq_projectiveCofibrations C P hPfib hPw
  rw [isLeftProper_iff]
  intro A B A' B' i f g j sq hi hf
  rw [weakEquivalence_iff, hPw] at hf ⊢
  have hi_inj : EnrichedFunctorCategory.injectiveCofibrations i :=
    hProjLeInj i (hPcof ▸ (cofibration_iff i).1 hi)
  intro x
  have hsqx := isPushout_component C sq x
  have hix : Cofibration (component i x) := (cofibration_iff _).2 (hi_inj x)
  have hfx : WeakEquivalence (component f x) := (weakEquivalence_iff _).2 (hf x)
  exact (weakEquivalence_iff _).1 (((isLeftProper_iff SSet.{u}).1 hLP_SSet) hsqx hix hfx)

/-- Unlocalized projective Quillen equivalence for enriched left Kan extension / restriction along
`opHom i` for any Bergner weak equivalence `i : T ⟶ T'`. -/
theorem isQuillenEquivalence_extensionLeft_projective
    {T T' : SmallSimplicialCategory.{u}} (i : T ⟶ T') (hi : bergnerWeakEquivalences i)
    (P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (P' : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hP'fib : letI := P'
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences)
    (hP'w : letI := P'
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    letI := P
    letI := P'
    letI : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
    let q := extensionLeft_isQuillen_projective
      simplicialEnrichedTensors simplicialEnrichedCotensors (opHom i) hPfib hP'fib hPw hP'w
    q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := P
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) := P'
  let _ : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let _ : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.2.1
  let _ : IsSmall.{u} SSet.modelCategoryQuillen.J.{u} := KanModelStructure.combinatorial.2.2.1
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  have hJ : SSet.modelCategoryQuillen.J.rlp = fibrations SSet.{u} :=
    SSet.modelCategoryQuillen.fibrations_eq.symm
  have hop : EnrichedModel.enrichedWeakEquivalences SSet.{u} (opHom i) :=
    EnrichedModel.enrichedWeakEquivalences_kan.symm ▸ PresheafModels.bergnerWeakEquivalences_opHom hi
  exact RestrictionEquivalence.isQuillenEquivalence_projective
    simplicialEnrichedTensors simplicialEnrichedCotensors
    EnrichedModel.isExcellentModelCategory_kan
    simplicialEnrichedTensors_isModelCompatible
    SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J hI hJ (opHom i) hop
    (cofibrations_eq_projectiveCofibrations _ P hPfib hPw)
    (cofibrations_eq_projectiveCofibrations _ P' hP'fib hP'w)
    hPfib hP'fib hPw hP'w

/-- **Local Quillen adjunction** for left Kan extension / restriction along `opHom i` between
the enriched local projective model structures on `(T, τ)` and `(T', τ')`, obtained by
`bousfieldQuillenTransfer` from the unlocalized projective Quillen equivalence. -/
theorem isQuillenAdjunction_extensionLeft_local
    {T T' : SmallSimplicialCategory.{u}} (i : T ⟶ T') (hi : bergnerWeakEquivalences i)
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (M' : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hM'cof : letI := M'
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hM'w : letI := M'
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) =
        diagramLocalWeakEquivalences T'
          (transportTopology (componentCategoryEquivOfBergner i hi) τ)) :
    letI := M
    letI := M'
    letI : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
    IsQuillenAdjunction (extensionLeftAdjunction
      simplicialEnrichedTensors simplicialEnrichedCotensors (opHom i)) := by
  let _ : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let τ' := transportTopology (componentCategoryEquivOfBergner i hi) τ
  let adj := extensionLeftAdjunction simplicialEnrichedTensors simplicialEnrichedCotensors (opHom i)
  let L := extensionLeft simplicialEnrichedTensors simplicialEnrichedCotensors (opHom i)
  let R := restriction SSet.{u} (opHom i)
  obtain ⟨P, _, _, hPw, hPfib, _, _⟩ :=
    exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} Tᵒᵖ)
  obtain ⟨P', _, _, hP'w, hP'fib, _, _⟩ :=
    exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} T'ᵒᵖ)
  have hPcof := cofibrations_eq_projectiveCofibrations _ P hPfib hPw
  have hP'cof := cofibrations_eq_projectiveCofibrations _ P' hP'fib hP'w
  have hLP_P := isLeftProper_simplicialDiagramProjectiveModel _ P hPfib hPw
  have hqProj : @IsQuillenAdjunction _ _ _ _ P P' L R adj :=
    @extensionLeft_isQuillen_projective SSet.{u} _ _
      (EnrichedCat.of SSet.{u} Tᵒᵖ) (EnrichedCat.of SSet.{u} T'ᵒᵖ) _ _ SSet.{u} _ _
      simplicialEnrichedTensors simplicialEnrichedCotensors (opHom i) _ _ P P'
      hPfib hP'fib hPw hP'w
  have hqProjEquiv := isQuillenEquivalence_extensionLeft_projective i hi P P' hPfib hP'fib hPw hP'w
  have hCritProj := hqProj.left_isEquivalence_iff_criterion.1 hqProjEquiv.1
  -- Direct Quillen adjunction from unlocalized `P` to localized `M'`.
  have hqPM' : @IsQuillenAdjunction _ _ _ _ P M' L R adj := by
    refine @IsQuillenAdjunction.mk _ _ _ _ P M' L R adj (fun X Y f hf ↦ ?_) (fun X Y f hf ↦ ?_)
    · have h1 : (letI := P'; cofibrations _ (L.map f)) := hqProj.map_cofibration f hf
      change (letI := M'; cofibrations _ (L.map f))
      rw [hM'cof, ← hP'cof]
      exact h1
    · have htc : (letI := P'; trivialCofibrations _ (L.map f)) := hqProj.map_trivialCofibration f hf
      change (letI := M'; trivialCofibrations _ (L.map f))
      exact ⟨hM'cof.symm ▸ hP'cof ▸ htc.1,
        hM'w.symm ▸ diagramWeakEquivalences_le_diagramLocalWeakEquivalences T' τ' _ (hP'w ▸ htc.2)⟩
  -- Express `M` as a `LeftBousfieldLocalization` of `P`.
  let loc : @LeftBousfieldLocalization (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) _ P :=
    { model := M
      cofibrations_eq := hMcof.trans hPcof.symm
      weakEquivalences_le := by
        intro X Y f hf
        change (letI := M; weakEquivalences _ f)
        rw [hMw]
        exact diagramWeakEquivalences_le_diagramLocalWeakEquivalences T τ f (hPw ▸ hf) }
  -- Apply `bousfieldQuillenTransfer`: verify `hqPM'.leftDerived` inverts all `M`-weak equivalences.
  refine (@HigherToposTheory.bousfieldQuillenTransfer
      _ _ P _ _ M' L R adj hqPM' loc hLP_P).1.2 ?_
  intro X Y f hf
  -- Use `P`-cofibrant replacements `cX : X' ⟶ X`, `cY : Y' ⟶ Y`.
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := P
  let facX := factorizationData
    (cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (trivialFibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (initial.to X)
  let facY := factorizationData
    (cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (trivialFibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (initial.to Y)
  have hcX : IsCofibrant facX.Z := by
    rw [isCofibrant_iff, cofibration_iff, show initial.to facX.Z = facX.i from initial.hom_ext _ _]
    exact facX.hi
  have hcY : IsCofibrant facY.Z := by
    rw [isCofibrant_iff, cofibration_iff, show initial.to facY.Z = facY.i from initial.hom_ext _ _]
    exact facY.hi
  let _ : IsCofibrant facX.Z := hcX
  let _ : IsCofibrant facY.Z := hcY
  have hsqLift : CommSq (initial.to facY.Z) (initial.to facX.Z) facY.p (facX.p ≫ f) :=
    ⟨initial.hom_ext _ _⟩
  have hlpLift : HasLiftingProperty (initial.to facX.Z) facY.p := by
    have hmem : (trivialFibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))).llp
        (initial.to facX.Z) := by
      rw [trivialFibrations_llp]
      exact (cofibration_iff _).1 hcX
    exact hmem _ facY.hp
  let _ : HasLiftingProperty (initial.to facX.Z) facY.p := hlpLift
  let f' : facX.Z ⟶ facY.Z := hsqLift.lift
  have hf'_comm : f' ≫ facY.p = facX.p ≫ f := hsqLift.fac_right
  have hf'_loc : diagramLocalWeakEquivalences T τ f' := by
    have hcx_loc : diagramLocalWeakEquivalences T τ facX.p :=
      diagramWeakEquivalences_le_diagramLocalWeakEquivalences T τ _ (hPw ▸ facX.hp.2)
    have hcy_loc : diagramLocalWeakEquivalences T τ facY.p :=
      diagramWeakEquivalences_le_diagramLocalWeakEquivalences T τ _ (hPw ▸ facY.hp.2)
    have hf_loc : diagramLocalWeakEquivalences T τ f := hMw ▸ hf
    exact (diagramLocalWeakEquivalences T τ).of_postcomp f' facY.p hcy_loc
      (hf'_comm.symm ▸ (diagramLocalWeakEquivalences T τ).comp_mem _ _ hcx_loc hf_loc)
  -- Show `L.map f'` is in `diagramLocalWeakEquivalences T' τ'` via `P'`-fibrant replacement.
  have hLf'_loc : diagramLocalWeakEquivalences T' τ' (L.map f') := by
    let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) := P'
    let facLX := factorizationData
      (trivialCofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
      (fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
      (terminal.from (L.obj facX.Z))
    let facLY := factorizationData
      (trivialCofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
      (fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
      (terminal.from (L.obj facY.Z))
    have hZ_X_fib : IsFibrant facLX.Z := by
      rw [isFibrant_iff, fibration_iff, show terminal.from facLX.Z = facLX.p from terminal.hom_ext _ _]
      exact facLX.hp
    have hZ_Y_fib : IsFibrant facLY.Z := by
      rw [isFibrant_iff, fibration_iff, show terminal.from facLY.Z = facLY.p from terminal.hom_ext _ _]
      exact facLY.hp
    have hsqH : CommSq (L.map f' ≫ facLY.i) facLX.i (terminal.from facLY.Z) (terminal.from facLX.Z) :=
      ⟨terminal.hom_ext _ _⟩
    have hlpH : HasLiftingProperty facLX.i (terminal.from facLY.Z) := by
      have hmem : (fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))).llp
          facLX.i := by
        rw [fibrations_llp]
        exact facLX.hi
      exact hmem _ ((fibration_iff _).1 hZ_Y_fib)
    let _ : HasLiftingProperty facLX.i (terminal.from facLY.Z) := hlpH
    let h : facLX.Z ⟶ facLY.Z := hsqH.lift
    have hh_comm : facLX.i ≫ h = L.map f' ≫ facLY.i := hsqH.fac_left
    -- By `hCritProj`, `adj.homEquiv _ _ facLX.i` and `adj.homEquiv _ _ facLY.i` are `P`-weqs!
    have huX_P : (letI := P; weakEquivalences _ (adj.homEquiv facX.Z facLX.Z facLX.i)) := by
      have h1 := @hCritProj facX.Z facLX.Z hcX hZ_X_fib (adj.homEquiv facX.Z facLX.Z facLX.i)
      rw [Equiv.symm_apply_apply] at h1
      exact (letI := P; (weakEquivalence_iff _).1 (h1.2 ((weakEquivalence_iff _).2 facLX.hi.2)))
    have huY_P : (letI := P; weakEquivalences _ (adj.homEquiv facY.Z facLY.Z facLY.i)) := by
      have h1 := @hCritProj facY.Z facLY.Z hcY hZ_Y_fib (adj.homEquiv facY.Z facLY.Z facLY.i)
      rw [Equiv.symm_apply_apply] at h1
      exact (letI := P; (weakEquivalence_iff _).1 (h1.2 ((weakEquivalence_iff _).2 facLY.hi.2)))
    have huX_loc : diagramLocalWeakEquivalences T τ (adj.homEquiv facX.Z facLX.Z facLX.i) :=
      diagramWeakEquivalences_le_diagramLocalWeakEquivalences T τ _ (hPw ▸ huX_P)
    have huY_loc : diagramLocalWeakEquivalences T τ (adj.homEquiv facY.Z facLY.Z facLY.i) :=
      diagramWeakEquivalences_le_diagramLocalWeakEquivalences T τ _ (hPw ▸ huY_P)
    have hnatR : adj.homEquiv facX.Z facLX.Z facLX.i ≫ R.map h =
        f' ≫ adj.homEquiv facY.Z facLY.Z facLY.i := by
      rw [← adj.homEquiv_naturality_right, hh_comm, adj.homEquiv_naturality_left]
    have hRh_loc : diagramLocalWeakEquivalences T τ (R.map h) :=
      (diagramLocalWeakEquivalences T τ).of_precomp _ _ huX_loc
        (hnatR.symm ▸ (diagramLocalWeakEquivalences T τ).comp_mem _ _ hf'_loc huY_loc)
    have hh_loc : diagramLocalWeakEquivalences T' τ' h :=
      (restriction_diagramLocalWeakEquivalences_iff i hi τ h).1 hRh_loc
    have hLX_loc : diagramLocalWeakEquivalences T' τ' facLX.i :=
      diagramWeakEquivalences_le_diagramLocalWeakEquivalences T' τ' _ (hP'w ▸ facLX.hi.2)
    have hLY_loc : diagramLocalWeakEquivalences T' τ' facLY.i :=
      diagramWeakEquivalences_le_diagramLocalWeakEquivalences T' τ' _ (hP'w ▸ facLY.hi.2)
    exact (diagramLocalWeakEquivalences T' τ').of_postcomp _ _ hLY_loc
      (hh_comm ▸ (diagramLocalWeakEquivalences T' τ').comp_mem _ _ hLX_loc hh_loc)
  -- Translate `L.map f' ∈ W_{M'}` to `IsIso (hqPM'.leftDerived.map (Q[P].map f))`.
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) := M'
  have hQ_Lf' : IsIso ((weakEquivalences
      (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))).Q.map (L.map f')) :=
    Localization.inverts (weakEquivalences _).Q (weakEquivalences _) (L.map f') (hM'w ▸ hLf'_loc)
  have hLder_f' : IsIso (hqPM'.leftDerived.map ((weakEquivalences _).Q.map f')) := by
    have hnat := hqPM'.leftComparison.naturality f'
    have h1 : IsIso (hqPM'.leftComparison.app facX.Z) := inferInstance
    have h2 : IsIso (hqPM'.leftComparison.app facY.Z) := inferInstance
    have hQ : IsIso ((L ⋙ (weakEquivalences
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))).Q).map f') := hQ_Lf'
    have hcomp : IsIso (hqPM'.leftComparison.app facX.Z ≫
        (L ⋙ (weakEquivalences
          (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))).Q).map f') :=
      IsIso.comp_isIso
    rw [← hnat] at hcomp
    have : IsIso (hqPM'.leftDerived.map ((weakEquivalences _).Q.map f') ≫
        hqPM'.leftComparison.app facY.Z) := hcomp
    exact IsIso.of_isIso_comp_right (hqPM'.leftDerived.map ((weakEquivalences _).Q.map f'))
      (hqPM'.leftComparison.app facY.Z)
  have hQ_cX : IsIso ((weakEquivalences _).Q.map facX.p) :=
    Localization.inverts (weakEquivalences _).Q (weakEquivalences _) facX.p facX.hp.2
  have hQ_cY : IsIso ((weakEquivalences _).Q.map facY.p) :=
    Localization.inverts (weakEquivalences _).Q (weakEquivalences _) facY.p facY.hp.2
  let _ := hQ_cX; let _ := hQ_cY; let _ := hLder_f'
  have heq : hqPM'.leftDerived.map ((weakEquivalences _).Q.map facX.p) ≫
      hqPM'.leftDerived.map ((weakEquivalences _).Q.map f) =
    hqPM'.leftDerived.map ((weakEquivalences _).Q.map f') ≫
      hqPM'.leftDerived.map ((weakEquivalences _).Q.map facY.p) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hf'_comm]
  have hcomp : IsIso (hqPM'.leftDerived.map ((weakEquivalences _).Q.map facX.p) ≫
      hqPM'.leftDerived.map ((weakEquivalences _).Q.map f)) := by
    rw [heq]; infer_instance
  exact IsIso.of_isIso_comp_left (hqPM'.leftDerived.map ((weakEquivalences _).Q.map facX.p))
    (hqPM'.leftDerived.map ((weakEquivalences _).Q.map f))

/-- **Local Quillen equivalence** for left Kan extension / restriction along `opHom i` between
the enriched local projective model structures on `(T, τ)` and `(T', τ')`. -/
theorem isQuillenEquivalence_extensionLeft_local
    {T T' : SmallSimplicialCategory.{u}} (i : T ⟶ T') (hi : bergnerWeakEquivalences i)
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (M' : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hM'cof : letI := M'
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hM'w : letI := M'
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) =
        diagramLocalWeakEquivalences T'
          (transportTopology (componentCategoryEquivOfBergner i hi) τ)) :
    letI := M
    letI := M'
    letI : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
    let q := isQuillenAdjunction_extensionLeft_local i hi τ M M' hMcof hMw hM'cof hM'w
    q.leftDerived.IsEquivalence ∧ q.rightDerived.IsEquivalence := by
  let _ : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let τ' := transportTopology (componentCategoryEquivOfBergner i hi) τ
  let adj := extensionLeftAdjunction simplicialEnrichedTensors simplicialEnrichedCotensors (opHom i)
  let L := extensionLeft simplicialEnrichedTensors simplicialEnrichedCotensors (opHom i)
  let R := restriction SSet.{u} (opHom i)
  let q := isQuillenAdjunction_extensionLeft_local i hi τ M M' hMcof hMw hM'cof hM'w
  obtain ⟨P, _, _, hPw, hPfib, _, _⟩ :=
    exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} Tᵒᵖ)
  obtain ⟨P', _, _, hP'w, hP'fib, _, _⟩ :=
    exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} T'ᵒᵖ)
  have hPcof := cofibrations_eq_projectiveCofibrations _ P hPfib hPw
  have hP'cof := cofibrations_eq_projectiveCofibrations _ P' hP'fib hP'w
  have hqProj : @IsQuillenAdjunction _ _ _ _ P P' L R adj :=
    @extensionLeft_isQuillen_projective SSet.{u} _ _
      (EnrichedCat.of SSet.{u} Tᵒᵖ) (EnrichedCat.of SSet.{u} T'ᵒᵖ) _ _ SSet.{u} _ _
      simplicialEnrichedTensors simplicialEnrichedCotensors (opHom i) _ _ P P'
      hPfib hP'fib hPw hP'w
  have hCritProj := hqProj.left_isEquivalence_iff_criterion.1
    (isQuillenEquivalence_extensionLeft_projective i hi P P' hPfib hP'fib hPw hP'w).1
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) := M'
  have hCrit : q.WeakEquivalenceCriterion := by
    intro X Y hXc hYf f_adj
    let g : L.obj X ⟶ Y := (adj.homEquiv X Y).symm f_adj
    -- `X` is `P`-cofibrant and `Y` is `P'`-fibrant.
    have hXc_P : (letI := P; IsCofibrant X) := by
      let _ := P
      rw [isCofibrant_iff, cofibration_iff, hPcof, ← hMcof]
      exact (letI := M; (cofibration_iff _).1 ((isCofibrant_iff X).1 hXc))
    have hYf_P' : (letI := P'; IsFibrant Y) := by
      have hM'fib_le : (letI := M'; fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))) ≤
          (letI := P'; fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))) := by
        intro A B p hp
        have hM'rlp : (letI := M'; (trivialCofibrations _).rlp p) := by
          let _ := M'; rwa [trivialCofibrations_rlp]
        have hP'rlp : (letI := P'; (trivialCofibrations _).rlp p) := by
          intro U W k hk
          apply hM'rlp k
          exact ⟨hM'cof.symm ▸ hP'cof ▸ hk.1,
            hM'w.symm ▸ diagramWeakEquivalences_le_diagramLocalWeakEquivalences T' τ' _ (hP'w ▸ hk.2)⟩
        let _ := P'; rwa [← trivialCofibrations_rlp]
      let _ := P'
      rw [isFibrant_iff, fibration_iff]
      exact hM'fib_le _ (letI := M'; (fibration_iff _).1 ((isFibrant_iff Y).1 hYf))
    -- Factor `L X ⟶ ⊤` in `P'` to get a `P'`-fibrant replacement `j : L X ⟶ Z` and lift `g` to `h : Z ⟶ Y`.
    have hFactor : ∃ (Z : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))
        (j : L.obj X ⟶ Z) (h : Z ⟶ Y),
        (letI := P'; IsFibrant Z ∧ weakEquivalences _ j) ∧ j ≫ h = g := by
      let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) := P'
      let fac := factorizationData
        (trivialCofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
        (fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
        (terminal.from (L.obj X))
      have hZ_P' : IsFibrant fac.Z := by
        rw [isFibrant_iff, fibration_iff, show terminal.from fac.Z = fac.p from terminal.hom_ext _ _]
        exact fac.hp
      have hsq : CommSq g fac.i (terminal.from Y) (terminal.from fac.Z) :=
        ⟨terminal.hom_ext _ _⟩
      have hlp : HasLiftingProperty fac.i (terminal.from Y) := by
        have hmem : (fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))).llp
            fac.i := by
          rw [fibrations_llp]
          exact fac.hi
        exact hmem _ ((fibration_iff _).1 hYf_P')
      let _ : HasLiftingProperty fac.i (terminal.from Y) := hlp
      exact ⟨fac.Z, fac.i, hsq.lift, ⟨hZ_P', fac.hi.2⟩, hsq.fac_left⟩
    obtain ⟨Z, j, h, ⟨hZ_P', hj_P'⟩, hh_fac⟩ := hFactor
    have hj_loc : diagramLocalWeakEquivalences T' τ' j :=
      diagramWeakEquivalences_le_diagramLocalWeakEquivalences T' τ' _ (hP'w ▸ hj_P')
    have hu_P : (letI := P; weakEquivalences _ (adj.homEquiv X Z j)) := by
      have h1 := @hCritProj X Z hXc_P hZ_P' (adj.homEquiv X Z j)
      rw [Equiv.symm_apply_apply] at h1
      exact (letI := P; (weakEquivalence_iff _).1 (h1.2 (letI := P'; (weakEquivalence_iff _).2 hj_P')))
    have hu_loc : diagramLocalWeakEquivalences T τ (adj.homEquiv X Z j) :=
      diagramWeakEquivalences_le_diagramLocalWeakEquivalences T τ _ (hPw ▸ hu_P)
    have hcomp : f_adj = adj.homEquiv X Z j ≫ R.map h := by
      have hfg : f_adj = adj.homEquiv X Y g := ((adj.homEquiv X Y).apply_symm_apply f_adj).symm
      rw [hfg, ← adj.homEquiv_naturality_right, hh_fac]
    rw [weakEquivalence_iff, weakEquivalence_iff, hMw, hM'w]
    change diagramLocalWeakEquivalences T τ f_adj ↔ diagramLocalWeakEquivalences T' τ' g
    rw [hcomp]
    have h1 : diagramLocalWeakEquivalences T' τ' g ↔ diagramLocalWeakEquivalences T' τ' h := by
      rw [← hh_fac]
      exact ⟨fun hg ↦ (diagramLocalWeakEquivalences T' τ').of_precomp _ _ hj_loc hg,
        fun hh ↦ (diagramLocalWeakEquivalences T' τ').comp_mem _ _ hj_loc hh⟩
    have h2 : diagramLocalWeakEquivalences T τ (adj.homEquiv X Z j ≫ R.map h) ↔
        diagramLocalWeakEquivalences T τ (R.map h) :=
      ⟨fun hc ↦ (diagramLocalWeakEquivalences T τ).of_precomp _ _ hu_loc hc,
       fun hr ↦ (diagramLocalWeakEquivalences T τ).comp_mem _ _ hu_loc hr⟩
    rw [h2, h1, restriction_diagramLocalWeakEquivalences_iff i hi τ h]
  have hL := q.left_isEquivalence_iff_criterion.2 hCrit
  exact ⟨hL, q.left_isEquivalence_iff_right.1 hL⟩

end LocalQuillenEquivalence

/-! ### Section 5: Enriched restriction, enriched left adjoint, and coherent-nerve equivalences -/

section EnrichedAdjunctionAndNerves

attribute [-instance] EnrichedFunctorCategory.diagramEnrichedCategory

variable {C D : SmallSimplicialCategory.{u}}

private theorem forgetEnrichment_hom_ext {V : Type*} [Category* V] [MonoidalCategory V]
    {A : Type*} [EnrichedCategory V A] {X Y : ForgetEnrichment V A} {f g : X ⟶ Y}
    (h : ForgetEnrichment.homTo V f = ForgetEnrichment.homTo V g) : f = g := by
  simpa using congrArg (ForgetEnrichment.homOf V) h

/-- The enriched restriction functor
`EnrichedFunctor SSet.{u} (SimplicialDiagramCategory D) (SimplicialDiagramCategory C)`
lifting `EnrichedFunctorCategory.restriction SSet.{u} f`. -/
def restrictionEnriched (f : C ⟶ D) :
    EnrichedFunctor SSet.{u} (SimplicialDiagramCategory D) (SimplicialDiagramCategory C) where
  obj G := (restriction SSet.{u} f).obj G
  map G H := (diagramEnrichedHomEquiv ((restriction SSet.{u} f).obj G).toEnrichedFunctor
      ((restriction SSet.{u} f).obj H).toEnrichedFunctor
      (diagramEnrichedHom G.toEnrichedFunctor H.toEnrichedFunctor)).symm
    ⟨fun x ↦ diagramEnrichedHomProjection G.toEnrichedFunctor H.toEnrichedFunctor (f.obj x),
     fun x y ↦ by
      have hnat := (diagramEnrichedHomEquiv G.toEnrichedFunctor H.toEnrichedFunctor _ (𝟙 _)).naturality
        (f.obj x) (f.obj y)
      simp only [diagramEnrichedHomEquiv_app, Category.id_comp] at hnat
      change (β_ (diagramEnrichedHom G.toEnrichedFunctor H.toEnrichedFunctor) (x ⟶[SSet.{u}] y)).hom ≫
          ((f.map x y ≫ G.toEnrichedFunctor.map (f.obj x) (f.obj y)) ⊗ₘ
            diagramEnrichedHomProjection G.toEnrichedFunctor H.toEnrichedFunctor (f.obj y)) ≫
            eComp SSet.{u} _ _ _ =
        (diagramEnrichedHomProjection G.toEnrichedFunctor H.toEnrichedFunctor (f.obj x) ⊗ₘ
            (f.map x y ≫ H.toEnrichedFunctor.map (f.obj x) (f.obj y))) ≫ eComp SSet.{u} _ _ _
      rw [← Category.id_comp (diagramEnrichedHomProjection G.toEnrichedFunctor H.toEnrichedFunctor (f.obj y)),
        ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
        ← Category.id_comp (diagramEnrichedHomProjection G.toEnrichedFunctor H.toEnrichedFunctor (f.obj x)),
        ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
        ← BraidedCategory.braiding_naturality_right_assoc]
      exact congrArg (fun k ↦ (_ ◁ f.map x y) ≫ k) hnat⟩
  map_id G := by
    apply diagramEnrichedHom_ext
      (P := ((restriction SSet.{u} f).obj G).toEnrichedFunctor)
      (Q := ((restriction SSet.{u} f).obj G).toEnrichedFunctor)
    intro x
    rw [Category.assoc]
    erw [diagramEnrichedHomEquiv_symm_projection]
    exact (diagram_eId_π G (f.obj x)).trans (diagram_eId_π ((restriction SSet.{u} f).obj G) x).symm
  map_comp G H K := by
    apply diagramEnrichedHom_ext
      (P := ((restriction SSet.{u} f).obj G).toEnrichedFunctor)
      (Q := ((restriction SSet.{u} f).obj K).toEnrichedFunctor)
    intro x
    rw [Category.assoc]
    erw [diagramEnrichedHomEquiv_symm_projection]
    rw [diagram_eComp_π, Category.assoc, diagram_eComp_π, tensorHom_comp_tensorHom_assoc]
    erw [diagramEnrichedHomEquiv_symm_projection, diagramEnrichedHomEquiv_symm_projection]
    rfl

@[simp]
theorem restrictionEnriched_obj (f : C ⟶ D) (G : SimplicialDiagramCategory D) :
    (restrictionEnriched f).obj G = (restriction SSet.{u} f).obj G := by
  rfl

@[reassoc]
private theorem restrictionEnriched_map_π (f : C ⟶ D) (G H : SimplicialDiagramCategory D) (x : C) :
    (restrictionEnriched f).map G H ≫
        diagramEnrichedHomProjection ((restriction SSet.{u} f).obj G).toEnrichedFunctor
          ((restriction SSet.{u} f).obj H).toEnrichedFunctor x =
      diagramEnrichedHomProjection G.toEnrichedFunctor H.toEnrichedFunctor (f.obj x) := by
  dsimp only [restrictionEnriched]
  exact diagramEnrichedHomEquiv_symm_projection _ x

/-- The underlying ordinary functor `(restrictionEnriched f).forget` equals `restriction SSet.{u} f`
conjugated by `ForgetEnrichmentModelTransport.forgetEnrichmentEquiv`. -/
theorem restrictionEnriched_forget_eq (f : C ⟶ D) :
    (restrictionEnriched f).forget =
      (ForgetEnrichmentModelTransport.forgetEnrichmentEquiv (SimplicialDiagramCategory D)).functor ⋙
        restriction SSet.{u} f ⋙
        (ForgetEnrichmentModelTransport.forgetEnrichmentEquiv (SimplicialDiagramCategory C)).inverse := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {X Y} α ↦ ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply forgetEnrichment_hom_ext
  apply diagramEnrichedHom_ext
    (P := ((restriction SSet.{u} f).obj (ForgetEnrichment.to SSet.{u} X)).toEnrichedFunctor)
    (Q := ((restriction SSet.{u} f).obj (ForgetEnrichment.to SSet.{u} Y)).toEnrichedFunctor)
  intro x
  let X₀ : SimplicialDiagramCategory D := ForgetEnrichment.to SSet.{u} X
  let Y₀ : SimplicialDiagramCategory D := ForgetEnrichment.to SSet.{u} Y
  let g : X₀ ⟶ Y₀ := (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} α)
  calc (ForgetEnrichment.homTo SSet.{u} α ≫ (restrictionEnriched f).map X₀ Y₀) ≫
          diagramEnrichedHomProjection ((restriction SSet.{u} f).obj X₀).toEnrichedFunctor
            ((restriction SSet.{u} f).obj Y₀).toEnrichedFunctor x
      = ForgetEnrichment.homTo SSet.{u} α ≫
          ((restrictionEnriched f).map X₀ Y₀ ≫
            diagramEnrichedHomProjection ((restriction SSet.{u} f).obj X₀).toEnrichedFunctor
              ((restriction SSet.{u} f).obj Y₀).toEnrichedFunctor x) :=
        Category.assoc _ _ _
    _ = ForgetEnrichment.homTo SSet.{u} α ≫
          diagramEnrichedHomProjection X₀.toEnrichedFunctor Y₀.toEnrichedFunctor (f.obj x) :=
        congrArg (ForgetEnrichment.homTo SSet.{u} α ≫ ·) (restrictionEnriched_map_π f X₀ Y₀ x)
    _ = eHomEquiv SSet.{u} g ≫
          diagramEnrichedHomProjection X₀.toEnrichedFunctor Y₀.toEnrichedFunctor (f.obj x) :=
        congrArg (· ≫ diagramEnrichedHomProjection X₀.toEnrichedFunctor Y₀.toEnrichedFunctor (f.obj x))
          ((eHomEquiv SSet.{u}).apply_symm_apply (ForgetEnrichment.homTo SSet.{u} α)).symm
    _ = eHomEquiv SSet.{u} (component g (f.obj x)) :=
        diagram_eHomEquiv_π g (f.obj x)
    _ = eHomEquiv SSet.{u} (component ((restriction SSet.{u} f).map g) x) :=
        congrArg (eHomEquiv SSet.{u}) (restriction_map_component f g x).symm
    _ = eHomEquiv SSet.{u} ((restriction SSet.{u} f).map g) ≫
          diagramEnrichedHomProjection ((restriction SSet.{u} f).obj X₀).toEnrichedFunctor
            ((restriction SSet.{u} f).obj Y₀).toEnrichedFunctor x :=
        (diagram_eHomEquiv_π ((restriction SSet.{u} f).map g) x).symm

/-- Restriction strictly commutes with pointwise cotensors `(diagramCotensors simplicialEnrichedCotensors)`. -/
def restrictionCotensorIso (f : C ⟶ D) (G : SimplicialDiagramCategory D) (K : SSet.{u}) :
    (restriction SSet.{u} f).obj
        ((diagramCotensors (C := D) simplicialEnrichedCotensors).cotensor G K) ≅
      (diagramCotensors (C := C) simplicialEnrichedCotensors).cotensor
        ((restriction SSet.{u} f).obj G) K := by
  let S := simplicialEnrichedCotensors.{u}
  let L₁ := (restriction SSet.{u} f).obj ((diagramCotensors (C := D) S).cotensor G K)
  let L₂ := (diagramCotensors (C := C) S).cotensor ((restriction SSet.{u} f).obj G) K
  have hmap : ∀ x y : C, L₁.toEnrichedFunctor.map x y = L₂.toEnrichedFunctor.map x y := by
    intro x y
    let e := S.represents (G.toEnrichedFunctor.obj (f.obj y))
      (S.cotensor (G.toEnrichedFunctor.obj (f.obj x)) K) K (x ⟶[SSet.{u}] y)
    apply e.1
    have h2 := pointwiseCotensor_map_transpose (V := SSet.{u}) (C := C) S
      ((restriction SSet.{u} f).obj G) K x y
    have h1 := pointwiseCotensor_map_transpose (V := SSet.{u}) (C := D) S G K (f.obj x) (f.obj y)
    apply (cancel_epi (β_ K (x ⟶[SSet.{u}] y)).hom).1
    change (β_ K (x ⟶[SSet.{u}] y)).hom ≫
        ((f.map x y ≫ (pointwiseCotensor S G K).toEnrichedFunctor.map
            (f.obj x) (f.obj y)) ⊗ₘ S.counit (G.toEnrichedFunctor.obj (f.obj y)) K) ≫
          eComp SSet.{u} _ _ _ =
      (β_ K (x ⟶[SSet.{u}] y)).hom ≫
        ((pointwiseCotensor S ((restriction SSet.{u} f).obj G) K).toEnrichedFunctor.map x y ⊗ₘ
          S.counit (((restriction SSet.{u} f).obj G).toEnrichedFunctor.obj y) K) ≫
          eComp SSet.{u} _ _ _
    rw [h2, ← Category.id_comp (S.counit (G.toEnrichedFunctor.obj (f.obj y)) K),
      ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
      ← BraidedCategory.braiding_naturality_right_assoc, h1]
    rw [← Category.assoc]
    change (K ◁ f.map x y ≫ (S.counit _ K ⊗ₘ G.toEnrichedFunctor.map (f.obj x) (f.obj y))) ≫ _ =
      (S.counit _ K ⊗ₘ (f.map x y ≫ G.toEnrichedFunctor.map (f.obj x) (f.obj y))) ≫ _
    congr 1
  let fwd : L₁ ⟶ L₂ := homOfOrdinaryComponents (fun _ ↦ 𝟙 _) (fun x y ↦ by
    simp only [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id]
    exact hmap x y)
  let bwd : L₂ ⟶ L₁ := homOfOrdinaryComponents (fun _ ↦ 𝟙 _) (fun x y ↦ by
    simp only [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id]
    exact (hmap x y).symm)
  exact
    { hom := fwd
      inv := bwd
      hom_inv_id := ordinaryComponent_ext fun x ↦ by
        simp only [component_comp, component_id, fwd, bwd, component_homOfOrdinaryComponents]
        exact Category.comp_id _
      inv_hom_id := ordinaryComponent_ext fun x ↦ by
        simp only [component_comp, component_id, fwd, bwd, component_homOfOrdinaryComponents]
        exact Category.comp_id _ }

@[simp]
theorem restrictionCotensorIso_hom_component (f : C ⟶ D) (G : SimplicialDiagramCategory D)
    (K : SSet.{u}) (x : C) :
    component (restrictionCotensorIso f G K).hom x = 𝟙 _ := by
  simp [restrictionCotensorIso]

/-- The conjugated ordinary left Kan extension functor on `ForgetEnrichment SSet.{u}`. -/
@[expose] def extensionLeftForget (f : C ⟶ D) :
    ForgetEnrichment SSet.{u} (SimplicialDiagramCategory C) ⥤
      ForgetEnrichment SSet.{u} (SimplicialDiagramCategory D) :=
  letI : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  (ForgetEnrichmentModelTransport.forgetEnrichmentEquiv (SimplicialDiagramCategory C)).functor ⋙
    extensionLeft simplicialEnrichedTensors simplicialEnrichedCotensors f ⋙
    (ForgetEnrichmentModelTransport.forgetEnrichmentEquiv (SimplicialDiagramCategory D)).inverse

/-- The ordinary adjunction `extensionLeftForget f ⊣ (restrictionEnriched f).forget`, built
directly via `Adjunction.mkOfHomEquiv` so its unit equals `extensionLeftAdjunction.unit` under
`ForgetEnrichment.homEquiv`. -/
def extensionLeftForgetAdjunction (f : C ⟶ D) :
    extensionLeftForget f ⊣ (restrictionEnriched f).forget := by
  let _ : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let adj := extensionLeftAdjunction simplicialEnrichedTensors simplicialEnrichedCotensors f
  let eC := ForgetEnrichmentModelTransport.forgetEnrichmentEquiv (SimplicialDiagramCategory C)
  let eD := ForgetEnrichmentModelTransport.forgetEnrichmentEquiv (SimplicialDiagramCategory D)
  have hRmap : ∀ {Y₁ Y₂ : ForgetEnrichment SSet.{u} (SimplicialDiagramCategory D)} (k : Y₁ ⟶ Y₂),
      eC.functor.map ((restrictionEnriched f).forget.map k) =
        (restriction SSet.{u} f).map (eD.functor.map k) := by
    intro Y₁ Y₂ k
    apply (eHomEquiv SSet.{u}).injective
    apply diagramEnrichedHom_ext
      (P := ((restriction SSet.{u} f).obj (eD.functor.obj Y₁)).toEnrichedFunctor)
      (Q := ((restriction SSet.{u} f).obj (eD.functor.obj Y₂)).toEnrichedFunctor)
    intro x
    let D₁ : SimplicialDiagramCategory D := eD.functor.obj Y₁
    let D₂ : SimplicialDiagramCategory D := eD.functor.obj Y₂
    let g : D₁ ⟶ D₂ := eD.functor.map k
    calc eHomEquiv SSet.{u} (eC.functor.map ((restrictionEnriched f).forget.map k)) ≫
            diagramEnrichedHomProjection ((restriction SSet.{u} f).obj D₁).toEnrichedFunctor
              ((restriction SSet.{u} f).obj D₂).toEnrichedFunctor x
        = (ForgetEnrichment.homTo SSet.{u} k ≫ (restrictionEnriched f).map D₁ D₂) ≫
            diagramEnrichedHomProjection ((restriction SSet.{u} f).obj D₁).toEnrichedFunctor
              ((restriction SSet.{u} f).obj D₂).toEnrichedFunctor x :=
          congrArg (· ≫ diagramEnrichedHomProjection _ _ x)
            ((eHomEquiv SSet.{u}).apply_symm_apply _)
      _ = ForgetEnrichment.homTo SSet.{u} k ≫
            ((restrictionEnriched f).map D₁ D₂ ≫
              diagramEnrichedHomProjection ((restriction SSet.{u} f).obj D₁).toEnrichedFunctor
                ((restriction SSet.{u} f).obj D₂).toEnrichedFunctor x) :=
          Category.assoc _ _ _
      _ = ForgetEnrichment.homTo SSet.{u} k ≫
            diagramEnrichedHomProjection D₁.toEnrichedFunctor D₂.toEnrichedFunctor (f.obj x) :=
          congrArg (ForgetEnrichment.homTo SSet.{u} k ≫ ·) (restrictionEnriched_map_π f D₁ D₂ x)
      _ = eHomEquiv SSet.{u} g ≫
            diagramEnrichedHomProjection D₁.toEnrichedFunctor D₂.toEnrichedFunctor (f.obj x) :=
          congrArg (· ≫ diagramEnrichedHomProjection D₁.toEnrichedFunctor D₂.toEnrichedFunctor (f.obj x))
            ((eHomEquiv SSet.{u}).apply_symm_apply (ForgetEnrichment.homTo SSet.{u} k)).symm
      _ = eHomEquiv SSet.{u} (component g (f.obj x)) :=
          diagram_eHomEquiv_π g (f.obj x)
      _ = eHomEquiv SSet.{u} (component ((restriction SSet.{u} f).map g) x) :=
          congrArg (eHomEquiv SSet.{u}) (restriction_map_component f g x).symm
      _ = eHomEquiv SSet.{u} ((restriction SSet.{u} f).map g) ≫
            diagramEnrichedHomProjection ((restriction SSet.{u} f).obj D₁).toEnrichedFunctor
              ((restriction SSet.{u} f).obj D₂).toEnrichedFunctor x :=
          (diagram_eHomEquiv_π ((restriction SSet.{u} f).map g) x).symm
  refine Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        (eD.fullyFaithfulFunctor.homEquiv).trans
          ((adj.homEquiv (eC.functor.obj X) (eD.functor.obj Y)).trans
            eC.fullyFaithfulFunctor.homEquiv.symm)
      homEquiv_naturality_left_symm := fun {X' X Y} g h ↦ by
        apply eD.functor.map_injective
        rw [eD.functor.map_comp]
        change eD.functor.map (eD.fullyFaithfulFunctor.homEquiv.symm
            ((adj.homEquiv (eC.functor.obj X') (eD.functor.obj Y)).symm
              (eC.functor.map (g ≫ h)))) =
          eD.functor.map ((extensionLeftForget f).map g) ≫
            eD.functor.map (eD.fullyFaithfulFunctor.homEquiv.symm
              ((adj.homEquiv (eC.functor.obj X) (eD.functor.obj Y)).symm
                (eC.functor.map h)))
        rw [eD.fullyFaithfulFunctor.homEquiv_symm_apply, eD.fullyFaithfulFunctor.homEquiv_symm_apply,
          eD.fullyFaithfulFunctor.map_preimage, eD.fullyFaithfulFunctor.map_preimage,
          eC.functor.map_comp, adj.homEquiv_naturality_left_symm]
        congr 1
        exact ((eHomEquiv SSet.{u}).symm_apply_apply _).symm
      homEquiv_naturality_right := fun {X Y Y'} g h ↦ by
        apply eC.functor.map_injective
        rw [eC.functor.map_comp]
        change eC.functor.map (eC.fullyFaithfulFunctor.homEquiv.symm
            ((adj.homEquiv (eC.functor.obj X) (eD.functor.obj Y')) (eD.functor.map (g ≫ h)))) =
          eC.functor.map (eC.fullyFaithfulFunctor.homEquiv.symm
              ((adj.homEquiv (eC.functor.obj X) (eD.functor.obj Y)) (eD.functor.map g))) ≫
            eC.functor.map ((restrictionEnriched f).forget.map h)
        rw [eC.fullyFaithfulFunctor.homEquiv_symm_apply, eC.fullyFaithfulFunctor.homEquiv_symm_apply,
          eC.fullyFaithfulFunctor.map_preimage, eC.fullyFaithfulFunctor.map_preimage,
          eD.functor.map_comp, adj.homEquiv_naturality_right, hRmap h] }

private theorem extensionLeftForgetAdjunction_unit_homTo (f : C ⟶ D)
    (X : ForgetEnrichment SSet.{u} (SimplicialDiagramCategory C)) :
    letI : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
    ForgetEnrichment.homTo SSet.{u} ((extensionLeftForgetAdjunction f).unit.app X) =
      eHomEquiv SSet.{u}
        ((extensionLeftAdjunction simplicialEnrichedTensors simplicialEnrichedCotensors f).unit.app
          (ForgetEnrichment.to SSet.{u} X)) := by
  let _ : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let eC := ForgetEnrichmentModelTransport.forgetEnrichmentEquiv (SimplicialDiagramCategory C)
  let adj := extensionLeftAdjunction simplicialEnrichedTensors simplicialEnrichedCotensors f
  have h : eC.functor.map ((extensionLeftForgetAdjunction f).unit.app X) =
      adj.unit.app (ForgetEnrichment.to SSet.{u} X) := by
    rw [← Adjunction.homEquiv_id]
    dsimp only [extensionLeftForgetAdjunction, eC]
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    simp only [Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply]
    change (ForgetEnrichmentModelTransport.forgetEnrichmentEquiv
        (SimplicialDiagramCategory C)).functor.map
      ((ForgetEnrichmentModelTransport.forgetEnrichmentEquiv
          (SimplicialDiagramCategory C)).fullyFaithfulFunctor.preimage
        (adj.homEquiv (ForgetEnrichment.to SSet.{u} X)
          ((extensionLeft simplicialEnrichedTensors simplicialEnrichedCotensors f).obj
            (ForgetEnrichment.to SSet.{u} X))
          ((ForgetEnrichmentModelTransport.forgetEnrichmentEquiv
              (SimplicialDiagramCategory D)).functor.map (𝟙 ((extensionLeftForget f).obj X))))) =
      adj.unit.app (ForgetEnrichment.to SSet.{u} X)
    rw [Functor.FullyFaithful.map_preimage]
    have hid : (ForgetEnrichmentModelTransport.forgetEnrichmentEquiv
        (SimplicialDiagramCategory D)).functor.map (𝟙 ((extensionLeftForget f).obj X)) =
      𝟙 ((extensionLeft simplicialEnrichedTensors simplicialEnrichedCotensors f).obj
        (ForgetEnrichment.to SSet.{u} X)) :=
      CategoryTheory.Functor.map_id _ _
    exact (congrArg (adj.homEquiv (ForgetEnrichment.to SSet.{u} X) _) hid).trans
      ((Adjunction.homEquiv_unit adj _ _ _).trans
        ((congrArg (adj.unit.app (ForgetEnrichment.to SSet.{u} X) ≫ ·)
          ((EnrichedFunctorCategory.restriction SSet.{u} f).map_id _)).trans
            (Category.comp_id _)))
  have h' := congrArg (eHomEquiv SSet.{u}) h
  exact ((eHomEquiv SSet.{u}).apply_symm_apply _).symm.trans h'

/-- The canonical enriched hom comparison `Map(L X, Y) ⟶ Map(X, R Y)` induced by
`extensionLeftForgetAdjunction f` is an isomorphism in `SSet.{u}` for all diagrams `X, Y`. -/
theorem isIso_enrichedAdjunctionHom_extensionLeft (f : C ⟶ D)
    (X : ForgetEnrichment SSet.{u} (SimplicialDiagramCategory C))
    (Y : ForgetEnrichment SSet.{u} (SimplicialDiagramCategory D)) :
    IsIso ((restrictionEnriched f).map
        (ForgetEnrichment.to SSet.{u} ((extensionLeftForget f).obj X))
        (ForgetEnrichment.to SSet.{u} Y) ≫
      eHomWhiskerRight SSet.{u} ((extensionLeftForgetAdjunction f).unit.app X)
        (ForgetEnrichment.of SSet.{u} ((restrictionEnriched f).obj (ForgetEnrichment.to SSet.{u} Y)))) := by
  let _ : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let adj := extensionLeftAdjunction simplicialEnrichedTensors simplicialEnrichedCotensors f
  let X₀ : SimplicialDiagramCategory C := ForgetEnrichment.to SSet.{u} X
  let Y₀ : SimplicialDiagramCategory D := ForgetEnrichment.to SSet.{u} Y
  let LX₀ : SimplicialDiagramCategory D :=
    (extensionLeft simplicialEnrichedTensors simplicialEnrichedCotensors f).obj X₀
  let RY₀ : SimplicialDiagramCategory C := (restriction SSet.{u} f).obj Y₀
  let S := simplicialEnrichedCotensors.{u}
  let SC := diagramCotensors (C := C) S
  let SD := diagramCotensors (C := D) S
  let φ : (LX₀ ⟶[SSet.{u}] Y₀) ⟶ (X₀ ⟶[SSet.{u}] RY₀) :=
    (restrictionEnriched f).map LX₀ Y₀ ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app X₀) RY₀
  have hφ_eq : ((restrictionEnriched f).map
        (ForgetEnrichment.to SSet.{u} ((extensionLeftForget f).obj X))
        (ForgetEnrichment.to SSet.{u} Y) ≫
      eHomWhiskerRight SSet.{u} ((extensionLeftForgetAdjunction f).unit.app X)
        (ForgetEnrichment.of SSet.{u}
          ((restrictionEnriched f).obj (ForgetEnrichment.to SSet.{u} Y)))) = φ := by
    congr 1
    change (λ_ _).inv ≫
        (ForgetEnrichment.homTo SSet.{u} ((extensionLeftForgetAdjunction f).unit.app X) ⊗ₘ 𝟙 _) ≫
          eComp SSet.{u} X₀ ((restriction SSet.{u} f).obj LX₀) RY₀ =
      (λ_ _).inv ≫ (eHomEquiv SSet.{u} (adj.unit.app X₀) ⊗ₘ 𝟙 _) ≫
        eComp SSet.{u} X₀ ((restriction SSet.{u} f).obj LX₀) RY₀
    rw [extensionLeftForgetAdjunction_unit_homTo]
  rw [hφ_eq]
  -- For every `K : SSet.{u}`, precomposition `(_ ≫ φ)` factors as a composite of 4 equivalences.
  have hbijK : ∀ K : SSet.{u}, Function.Bijective (fun k : K ⟶ (LX₀ ⟶[SSet.{u}] Y₀) ↦ k ≫ φ) := by
    intro K
    let e₁ : (K ⟶ (LX₀ ⟶[SSet.{u}] Y₀)) ≃ (LX₀ ⟶ SD.cotensor Y₀ K) :=
      (SD.homEquiv Y₀ K (op LX₀)).symm.trans Quiver.Hom.opEquiv.symm
    let e₂ : (LX₀ ⟶ SD.cotensor Y₀ K) ≃ (X₀ ⟶ (restriction SSet.{u} f).obj (SD.cotensor Y₀ K)) :=
      adj.homEquiv X₀ (SD.cotensor Y₀ K)
    let e₃ : (X₀ ⟶ (restriction SSet.{u} f).obj (SD.cotensor Y₀ K)) ≃ (X₀ ⟶ SC.cotensor RY₀ K) :=
      Iso.homCongr (Iso.refl X₀) (restrictionCotensorIso f Y₀ K)
    let e₄ : (X₀ ⟶ SC.cotensor RY₀ K) ≃ (K ⟶ (X₀ ⟶[SSet.{u}] RY₀)) :=
      Quiver.Hom.opEquiv.trans (SC.homEquiv RY₀ K (op X₀))
    let eAll := ((e₁.trans e₂).trans e₃).trans e₄
    have hEq : (fun k : K ⟶ (LX₀ ⟶[SSet.{u}] Y₀) ↦ k ≫ φ) = eAll := by
      funext k
      let k₁ : LX₀ ⟶ SD.cotensor Y₀ K := e₁ k
      have hk₁ : SD.homEquiv Y₀ K (op LX₀) k₁.op = k :=
        (SD.homEquiv Y₀ K (op LX₀)).apply_symm_apply k
      apply diagramEnrichedHom_ext (P := X₀.toEnrichedFunctor) (Q := RY₀.toEnrichedFunctor)
      intro x
      change (k ≫ (restrictionEnriched f).map LX₀ Y₀ ≫
          eHomWhiskerRight SSet.{u} (adj.unit.app X₀) RY₀) ≫
          diagramEnrichedHomProjection X₀.toEnrichedFunctor RY₀.toEnrichedFunctor x =
        SC.homEquiv RY₀ K (op X₀) (e₃ (e₂ k₁)).op ≫
          diagramEnrichedHomProjection X₀.toEnrichedFunctor RY₀.toEnrichedFunctor x
      have hcomp : component (e₃ (e₂ k₁)) x =
          component (adj.unit.app X₀) x ≫ component k₁ (f.obj x) := by
        simp only [e₃, e₂, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
          component_comp, restrictionCotensorIso_hom_component]
        rw [Category.comp_id, Adjunction.homEquiv_unit, component_comp, restriction_map_component]
      have hLHS : k ≫ diagramEnrichedHomProjection LX₀.toEnrichedFunctor Y₀.toEnrichedFunctor (f.obj x) =
          S.counit (Y₀.toEnrichedFunctor.obj (f.obj x)) K ≫
            eHomWhiskerRight SSet.{u} (component k₁ (f.obj x))
              (Y₀.toEnrichedFunctor.obj (f.obj x)) := by
        calc k ≫ diagramEnrichedHomProjection LX₀.toEnrichedFunctor Y₀.toEnrichedFunctor (f.obj x)
            = (SD.counit Y₀ K ≫ eHomWhiskerRight SSet.{u} k₁ Y₀) ≫
                diagramEnrichedHomProjection LX₀.toEnrichedFunctor Y₀.toEnrichedFunctor (f.obj x) :=
              congrArg (· ≫ diagramEnrichedHomProjection _ _ (f.obj x)) hk₁.symm
          _ = SD.counit Y₀ K ≫ (eHomWhiskerRight SSet.{u} k₁ Y₀ ≫
                diagramEnrichedHomProjection LX₀.toEnrichedFunctor Y₀.toEnrichedFunctor (f.obj x)) :=
              Category.assoc _ _ _
          _ = SD.counit Y₀ K ≫
                (diagramEnrichedHomProjection (SD.cotensor Y₀ K).toEnrichedFunctor
                    Y₀.toEnrichedFunctor (f.obj x) ≫
                  eHomWhiskerRight SSet.{u} (component k₁ (f.obj x))
                    (Y₀.toEnrichedFunctor.obj (f.obj x))) :=
              congrArg (SD.counit Y₀ K ≫ ·) (diagram_whiskerRight_π k₁ Y₀ (f.obj x))
          _ = (SD.counit Y₀ K ≫
                diagramEnrichedHomProjection (SD.cotensor Y₀ K).toEnrichedFunctor
                  Y₀.toEnrichedFunctor (f.obj x)) ≫
                eHomWhiskerRight SSet.{u} (component k₁ (f.obj x))
                  (Y₀.toEnrichedFunctor.obj (f.obj x)) :=
              (Category.assoc _ _ _).symm
          _ = S.counit (Y₀.toEnrichedFunctor.obj (f.obj x)) K ≫
                eHomWhiskerRight SSet.{u} (component k₁ (f.obj x))
                  (Y₀.toEnrichedFunctor.obj (f.obj x)) :=
              congrArg (· ≫ eHomWhiskerRight SSet.{u} (component k₁ (f.obj x))
                  (Y₀.toEnrichedFunctor.obj (f.obj x)))
                (diagramCotensors_counit_π S Y₀ K (f.obj x))
      have hRHS : SC.homEquiv RY₀ K (op X₀) (e₃ (e₂ k₁)).op ≫
            diagramEnrichedHomProjection X₀.toEnrichedFunctor RY₀.toEnrichedFunctor x =
          S.counit (Y₀.toEnrichedFunctor.obj (f.obj x)) K ≫
            eHomWhiskerRight SSet.{u} (component (adj.unit.app X₀) x ≫ component k₁ (f.obj x))
              (Y₀.toEnrichedFunctor.obj (f.obj x)) := by
        calc SC.homEquiv RY₀ K (op X₀) (e₃ (e₂ k₁)).op ≫
                diagramEnrichedHomProjection X₀.toEnrichedFunctor RY₀.toEnrichedFunctor x
            = SC.counit RY₀ K ≫ (eHomWhiskerRight SSet.{u} (e₃ (e₂ k₁)) RY₀ ≫
                diagramEnrichedHomProjection X₀.toEnrichedFunctor RY₀.toEnrichedFunctor x) :=
              Category.assoc _ _ _
          _ = SC.counit RY₀ K ≫
                (diagramEnrichedHomProjection (SC.cotensor RY₀ K).toEnrichedFunctor
                    RY₀.toEnrichedFunctor x ≫
                  eHomWhiskerRight SSet.{u} (component (e₃ (e₂ k₁)) x)
                    (RY₀.toEnrichedFunctor.obj x)) :=
              congrArg (SC.counit RY₀ K ≫ ·) (diagram_whiskerRight_π (e₃ (e₂ k₁)) RY₀ x)
          _ = (SC.counit RY₀ K ≫
                diagramEnrichedHomProjection (SC.cotensor RY₀ K).toEnrichedFunctor
                  RY₀.toEnrichedFunctor x) ≫
                eHomWhiskerRight SSet.{u} (component (e₃ (e₂ k₁)) x)
                  (RY₀.toEnrichedFunctor.obj x) :=
              (Category.assoc _ _ _).symm
          _ = S.counit (Y₀.toEnrichedFunctor.obj (f.obj x)) K ≫
                eHomWhiskerRight SSet.{u} (component (e₃ (e₂ k₁)) x)
                  (Y₀.toEnrichedFunctor.obj (f.obj x)) :=
              congrArg (· ≫ eHomWhiskerRight SSet.{u} (component (e₃ (e₂ k₁)) x)
                  (RY₀.toEnrichedFunctor.obj x))
                (diagramCotensors_counit_π S RY₀ K x)
          _ = S.counit (Y₀.toEnrichedFunctor.obj (f.obj x)) K ≫
                eHomWhiskerRight SSet.{u} (component (adj.unit.app X₀) x ≫ component k₁ (f.obj x))
                  (Y₀.toEnrichedFunctor.obj (f.obj x)) := by
              rw [hcomp]
      calc (k ≫ (restrictionEnriched f).map LX₀ Y₀ ≫
              eHomWhiskerRight SSet.{u} (adj.unit.app X₀) RY₀) ≫
              diagramEnrichedHomProjection X₀.toEnrichedFunctor RY₀.toEnrichedFunctor x
          = k ≫ (restrictionEnriched f).map LX₀ Y₀ ≫
              (eHomWhiskerRight SSet.{u} (adj.unit.app X₀) RY₀ ≫
                diagramEnrichedHomProjection X₀.toEnrichedFunctor RY₀.toEnrichedFunctor x) := by
            simp only [Category.assoc]
        _ = k ≫ (restrictionEnriched f).map LX₀ Y₀ ≫
              (diagramEnrichedHomProjection ((restriction SSet.{u} f).obj LX₀).toEnrichedFunctor
                  RY₀.toEnrichedFunctor x ≫
                eHomWhiskerRight SSet.{u} (component (adj.unit.app X₀) x)
                  (RY₀.toEnrichedFunctor.obj x)) :=
            congrArg (fun m ↦ k ≫ (restrictionEnriched f).map LX₀ Y₀ ≫ m)
              (diagram_whiskerRight_π (adj.unit.app X₀) RY₀ x)
        _ = k ≫ ((restrictionEnriched f).map LX₀ Y₀ ≫
              diagramEnrichedHomProjection ((restriction SSet.{u} f).obj LX₀).toEnrichedFunctor
                RY₀.toEnrichedFunctor x) ≫
              eHomWhiskerRight SSet.{u} (component (adj.unit.app X₀) x)
                (RY₀.toEnrichedFunctor.obj x) := by
            simp only [Category.assoc]
        _ = k ≫ diagramEnrichedHomProjection LX₀.toEnrichedFunctor Y₀.toEnrichedFunctor (f.obj x) ≫
              eHomWhiskerRight SSet.{u} (component (adj.unit.app X₀) x)
                (Y₀.toEnrichedFunctor.obj (f.obj x)) :=
            congrArg (fun m ↦ k ≫ m ≫ eHomWhiskerRight SSet.{u} (component (adj.unit.app X₀) x)
                (RY₀.toEnrichedFunctor.obj x))
              (restrictionEnriched_map_π f LX₀ Y₀ x)
        _ = (k ≫ diagramEnrichedHomProjection LX₀.toEnrichedFunctor Y₀.toEnrichedFunctor (f.obj x)) ≫
              eHomWhiskerRight SSet.{u} (component (adj.unit.app X₀) x)
                (Y₀.toEnrichedFunctor.obj (f.obj x)) :=
            (Category.assoc _ _ _).symm
        _ = (S.counit (Y₀.toEnrichedFunctor.obj (f.obj x)) K ≫
              eHomWhiskerRight SSet.{u} (component k₁ (f.obj x))
                (Y₀.toEnrichedFunctor.obj (f.obj x))) ≫
              eHomWhiskerRight SSet.{u} (component (adj.unit.app X₀) x)
                (Y₀.toEnrichedFunctor.obj (f.obj x)) :=
            congrArg (· ≫ eHomWhiskerRight SSet.{u} (component (adj.unit.app X₀) x)
                (Y₀.toEnrichedFunctor.obj (f.obj x))) hLHS
        _ = S.counit (Y₀.toEnrichedFunctor.obj (f.obj x)) K ≫
              eHomWhiskerRight SSet.{u} (component (adj.unit.app X₀) x ≫ component k₁ (f.obj x))
                (Y₀.toEnrichedFunctor.obj (f.obj x)) := by
            rw [Category.assoc, eHomWhiskerRight_comp]
        _ = SC.homEquiv RY₀ K (op X₀) (e₃ (e₂ k₁)).op ≫
              diagramEnrichedHomProjection X₀.toEnrichedFunctor RY₀.toEnrichedFunctor x :=
            hRHS.symm
    rw [hEq]
    exact eAll.bijective
  -- Deduce `IsIso φ` in `SSet.{u}` from bijectivity on `n`-simplices via `SSet.yonedaEquiv`.
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [ConcreteCategory.isIso_iff_bijective]
  have hcomp : (fun s : (LX₀ ⟶[SSet.{u}] Y₀).obj n ↦ φ.app n s) =
      (fun k : stdSimplex.obj n.unop ⟶ (LX₀ ⟶[SSet.{u}] Y₀) ↦ SSet.yonedaEquiv (k ≫ φ)) ∘
        SSet.yonedaEquiv.symm := by
    funext s
    change φ.app n s = SSet.yonedaEquiv (SSet.yonedaEquiv.symm s ≫ φ)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change Function.Bijective (fun s : (LX₀ ⟶[SSet.{u}] Y₀).obj n ↦ φ.app n s)
  rw [hcomp]
  exact (SSet.yonedaEquiv.bijective.comp (hbijK (stdSimplex.obj n.unop))).comp
    SSet.yonedaEquiv.symm.bijective

set_option maxHeartbeats 600000 in
/-- **Enriched left Kan extension and enriched adjunction:** lifts `extensionLeftForget f` to an
enriched functor `L_enr : EnrichedFunctor SSet.{u} (SimplicialDiagramCategory C) (SimplicialDiagramCategory D)`
with `L_enr.forget = extensionLeftForget f` and a `SplitUniverseQuillen.ObjectPresentation.Adjunction`
against `restrictionEnriched f`. (Adapts the enriched-left-adjoint lifting construction of
`HigherToposTheory.Chapter5.CombinatorialModelPresentabilityComplete`.) -/
def extensionLeftEnrichedAdjunction (f : C ⟶ D) :
    Σ (L_enr : EnrichedFunctor SSet.{u}
        (SimplicialDiagramCategory C) (SimplicialDiagramCategory D)),
      PProd (L_enr.forget = extensionLeftForget f)
        (SplitUniverseQuillen.ObjectPresentation.Adjunction L_enr (restrictionEnriched f)) := by
  let R := restrictionEnriched f
  let L := extensionLeftForget f
  let adj := extensionLeftForgetAdjunction f
  let L_obj (c : SimplicialDiagramCategory C) : SimplicialDiagramCategory D :=
    ForgetEnrichment.to SSet.{u} (L.obj (ForgetEnrichment.of SSet.{u} c))
  let φ (c : SimplicialDiagramCategory C) (d : SimplicialDiagramCategory D) :
      (L_obj c ⟶[SSet.{u}] d) ⟶ (c ⟶[SSet.{u}] R.obj d) :=
    R.map (L_obj c) d ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app (ForgetEnrichment.of SSet.{u} c))
        (ForgetEnrichment.of SSet.{u} (R.obj d))
  haveI hφIso (c : SimplicialDiagramCategory C) (d : SimplicialDiagramCategory D) :
      IsIso (φ c d) :=
    isIso_enrichedAdjunctionHom_extensionLeft f (ForgetEnrichment.of SSet.{u} c)
      (ForgetEnrichment.of SSet.{u} d)
  let L_map (c₁ c₂ : SimplicialDiagramCategory C) :
      (c₁ ⟶[SSet.{u}] c₂) ⟶ (L_obj c₁ ⟶[SSet.{u}] L_obj c₂) :=
    eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} c₁)
        (adj.unit.app (ForgetEnrichment.of SSet.{u} c₂)) ≫
      inv (φ c₁ (L_obj c₂))
  have hL_map_spec (c₁ c₂ : SimplicialDiagramCategory C) :
      L_map c₁ c₂ ≫ φ c₁ (L_obj c₂) =
        eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} c₁)
          (adj.unit.app (ForgetEnrichment.of SSet.{u} c₂)) := by
    simp only [L_map, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hId_left (c₁ c₂ : SimplicialDiagramCategory C) (n : SimplexCategoryᵒᵖ)
      (z : (c₁ ⟶[SSet.{u}] c₂).obj n) :
      (eComp SSet.{u} c₁ c₁ c₂).app n ((eId SSet.{u} c₁).app n PUnit.unit, z) = z :=
    congrArg (fun k : (c₁ ⟶[SSet.{u}] c₂) ⟶ (c₁ ⟶[SSet.{u}] c₂) ↦ k.app n z)
      (e_id_comp SSet.{u} c₁ c₂)
  have hId_right (c₁ c₂ : SimplicialDiagramCategory C) (n : SimplexCategoryᵒᵖ)
      (z : (c₁ ⟶[SSet.{u}] c₂).obj n) :
      (eComp SSet.{u} c₁ c₂ c₂).app n (z, (eId SSet.{u} c₂).app n PUnit.unit) = z :=
    congrArg (fun k : (c₁ ⟶[SSet.{u}] c₂) ⟶ (c₁ ⟶[SSet.{u}] c₂) ↦ k.app n z)
      (e_comp_id SSet.{u} c₁ c₂)
  have hAssoc_app (w x y z : SimplicialDiagramCategory C) (n : SimplexCategoryᵒᵖ)
      (a : (w ⟶[SSet.{u}] x).obj n) (b : (x ⟶[SSet.{u}] y).obj n) (c : (y ⟶[SSet.{u}] z).obj n) :
      (eComp SSet.{u} w y z).app n ((eComp SSet.{u} w x y).app n (a, b), c) =
        (eComp SSet.{u} w x z).app n (a, (eComp SSet.{u} x y z).app n (b, c)) := by
    have h := congrArg (fun k : (((w ⟶[SSet.{u}] x) ⊗ (x ⟶[SSet.{u}] y)) ⊗ (y ⟶[SSet.{u}] z)) ⟶
        (w ⟶[SSet.{u}] z) ↦ k.app n ((a, b), c)) (e_assoc' SSet.{u} w x y z)
    exact h.symm
  have hφ_comp (c : SimplicialDiagramCategory C) (a b : SimplicialDiagramCategory D) :
      eComp SSet.{u} (L_obj c) a b ≫ φ c b =
        (φ c a ⊗ₘ R.map a b) ≫ eComp SSet.{u} c (R.obj a) (R.obj b) := by
    dsimp only [φ]
    rw [← Category.assoc, R.map_comp, Category.assoc]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
    exact (hAssoc_app c (R.obj (L_obj c)) (R.obj a) (R.obj b) n
      ((ForgetEnrichment.homTo SSet.{u}
        (adj.unit.app (ForgetEnrichment.of SSet.{u} c))).app n PUnit.unit)
      ((R.map (L_obj c) a).app n x) ((R.map a b).app n y)).symm
  let L_enr : EnrichedFunctor SSet.{u}
      (SimplicialDiagramCategory C) (SimplicialDiagramCategory D) :=
    { obj := L_obj
      map := L_map
      map_id c := by
        apply (cancel_mono (φ c (L_obj c))).1
        rw [Category.assoc, hL_map_spec]
        dsimp only [φ]
        rw [R.map_id_assoc]
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro _
        change (eComp SSet.{u} c c (R.obj (L_obj c))).app n
            ((eId SSet.{u} c).app n PUnit.unit,
              (ForgetEnrichment.homTo SSet.{u}
                (adj.unit.app (ForgetEnrichment.of SSet.{u} c))).app n PUnit.unit) =
          (eComp SSet.{u} c (R.obj (L_obj c)) (R.obj (L_obj c))).app n
            ((ForgetEnrichment.homTo SSet.{u}
              (adj.unit.app (ForgetEnrichment.of SSet.{u} c))).app n PUnit.unit,
              (eId SSet.{u} (R.obj (L_obj c))).app n PUnit.unit)
        rw [hId_left, hId_right]
      map_comp c₁ c₂ c₃ := by
        apply (cancel_mono (φ c₁ (L_obj c₃))).1
        rw [Category.assoc, hL_map_spec, Category.assoc, hφ_comp c₁ (L_obj c₂) (L_obj c₃)]
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
        have h1 := congrArg (fun k : (c₁ ⟶[SSet.{u}] c₂) ⟶ (c₁ ⟶[SSet.{u}] R.obj (L_obj c₂)) ↦
            k.app n x) (hL_map_spec c₁ c₂)
        have h2 := congrArg (fun k : (c₂ ⟶[SSet.{u}] c₃) ⟶ (c₂ ⟶[SSet.{u}] R.obj (L_obj c₃)) ↦
            k.app n y) (hL_map_spec c₂ c₃)
        change (eComp SSet.{u} c₁ c₃ (R.obj (L_obj c₃))).app n
            ((eComp SSet.{u} c₁ c₂ c₃).app n (x, y),
              (ForgetEnrichment.homTo SSet.{u}
                (adj.unit.app (ForgetEnrichment.of SSet.{u} c₃))).app n PUnit.unit) =
          (eComp SSet.{u} c₁ (R.obj (L_obj c₂)) (R.obj (L_obj c₃))).app n
            ((φ c₁ (L_obj c₂)).app n ((L_map c₁ c₂).app n x),
              (R.map (L_obj c₂) (L_obj c₃)).app n ((L_map c₂ c₃).app n y))
        change (φ c₁ (L_obj c₂)).app n ((L_map c₁ c₂).app n x) =
          (eComp SSet.{u} c₁ c₂ (R.obj (L_obj c₂))).app n
            (x, (ForgetEnrichment.homTo SSet.{u}
              (adj.unit.app (ForgetEnrichment.of SSet.{u} c₂))).app n PUnit.unit) at h1
        rw [h1, hAssoc_app, hAssoc_app]
        exact congrArg (fun z ↦ (eComp SSet.{u} c₁ c₂ (R.obj (L_obj c₃))).app n (x, z)) h2.symm }
  have hForget : L_enr.forget = L := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {X Y} g ↦ ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    let c₁ := ForgetEnrichment.to SSet.{u} X
    let c₂ := ForgetEnrichment.to SSet.{u} Y
    apply forgetEnrichment_hom_ext
    apply (cancel_mono (φ c₁ (L_obj c₂))).1
    change (ForgetEnrichment.homTo SSet.{u} g ≫ L_map c₁ c₂) ≫ φ c₁ (L_obj c₂) =
      ForgetEnrichment.homTo SSet.{u} (L.map g) ≫ φ c₁ (L_obj c₂)
    rw [Category.assoc, hL_map_spec c₁ c₂]
    dsimp only [φ]
    rw [← Category.assoc]
    have hRmap : ForgetEnrichment.homTo SSet.{u} (L.map g) ≫ R.map (L_obj c₁) (L_obj c₂) =
        ForgetEnrichment.homTo SSet.{u} (R.forget.map (L.map g)) := rfl
    rw [hRmap]
    have hL1 : ForgetEnrichment.homTo SSet.{u} g ≫
        eHomWhiskerLeft SSet.{u} X (adj.unit.app Y) =
        ForgetEnrichment.homTo SSet.{u} (g ≫ adj.unit.app Y) := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro _
      rfl
    have hR1 : ForgetEnrichment.homTo SSet.{u} (R.forget.map (L.map g)) ≫
        eHomWhiskerRight SSet.{u} (adj.unit.app X) (R.forget.obj (L.obj Y)) =
        ForgetEnrichment.homTo SSet.{u} (adj.unit.app X ≫ R.forget.map (L.map g)) := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro _
      rfl
    exact (hL1.trans (congrArg (ForgetEnrichment.homTo SSet.{u}) (adj.unit.naturality g))).trans
      hR1.symm
  -- Build the counit `GradedNatTrans` and verify `IsIso (mate ...)`.
  let H (c : SimplicialDiagramCategory C) (d : SimplicialDiagramCategory D) :
      (c ⟶[SSet.{u}] R.obj d) ≅ (L_obj c ⟶[SSet.{u}] d) := (asIso (φ c d)).symm
  have hHcancel (c : SimplicialDiagramCategory C) (d : SimplicialDiagramCategory D) :
      (H c d).hom ≫ φ c d = 𝟙 (c ⟶[SSet.{u}] R.obj d) := IsIso.inv_hom_id _
  have hNaturalSource (a b : SimplicialDiagramCategory C) (d : SimplicialDiagramCategory D) :
      (L_map a b ⊗ₘ (H b d).hom) ≫ eComp SSet.{u} (L_obj a) (L_obj b) d =
        eComp SSet.{u} a b (R.obj d) ≫ (H a d).hom := by
    apply (cancel_mono (φ a d)).1
    rw [Category.assoc, Category.assoc, hHcancel a d, Category.comp_id, hφ_comp a (L_obj b) d]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
    have h1 := congrArg (fun k : (a ⟶[SSet.{u}] b) ⟶ (a ⟶[SSet.{u}] R.obj (L_obj b)) ↦ k.app n x)
      (hL_map_spec a b)
    have hStep := congrArg (fun k : (b ⟶[SSet.{u}] R.obj d) ⟶ (b ⟶[SSet.{u}] R.obj d) ↦ k.app n y)
      (hHcancel b d)
    change (eComp SSet.{u} a (R.obj (L_obj b)) (R.obj d)).app n
        ((φ a (L_obj b)).app n ((L_map a b).app n x),
          (R.map (L_obj b) d).app n ((H b d).hom.app n y)) =
      (eComp SSet.{u} a b (R.obj d)).app n (x, y)
    change (φ a (L_obj b)).app n ((L_map a b).app n x) =
      (eComp SSet.{u} a b (R.obj (L_obj b))).app n
        (x, (ForgetEnrichment.homTo SSet.{u}
          (adj.unit.app (ForgetEnrichment.of SSet.{u} b))).app n PUnit.unit) at h1
    rw [h1, hAssoc_app]
    exact congrArg (fun z ↦ (eComp SSet.{u} a b (R.obj d)).app n (x, z)) hStep
  have hNaturalTarget (c : SimplicialDiagramCategory C) (a b : SimplicialDiagramCategory D) :
      ((H c a).hom ▷ (a ⟶[SSet.{u}] b)) ≫ eComp SSet.{u} (L_obj c) a b =
        ((c ⟶[SSet.{u}] R.obj a) ◁ R.map a b) ≫ eComp SSet.{u} c (R.obj a) (R.obj b) ≫
          (H c b).hom := by
    apply (cancel_mono (φ c b)).1
    rw [Category.assoc, Category.assoc, Category.assoc, hHcancel c b, Category.comp_id,
      hφ_comp c a b, ← Category.assoc, tensorHom_def, ← Category.assoc, ← comp_whiskerRight,
      hHcancel c a, MonoidalCategory.id_whiskerRight, Category.id_comp]
  let ε (d : SimplicialDiagramCategory D) : 𝟙_ SSet.{u} ⟶ (L_obj (R.obj d) ⟶[SSet.{u}] d) :=
    eId SSet.{u} (R.obj d) ≫ (H (R.obj d) d).hom
  have hMateEq (c : SimplicialDiagramCategory C) (d : SimplicialDiagramCategory D) :
      SplitUniverseQuillen.ObjectPresentation.mate L_enr R c d (ε d) = (H c d).hom := by
    dsimp only [SplitUniverseQuillen.ObjectPresentation.mate, eHomWhiskerLeft]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro z
    have h := congrArg (fun k : ((c ⟶[SSet.{u}] R.obj d) ⊗ (R.obj d ⟶[SSet.{u}] R.obj d)) ⟶
        (L_obj c ⟶[SSet.{u}] d) ↦ k.app n (z, (eId SSet.{u} (R.obj d)).app n PUnit.unit))
      (hNaturalSource c (R.obj d) d)
    change _ = (H c d).hom.app n ((eComp SSet.{u} c (R.obj d) (R.obj d)).app n
      (z, (eId SSet.{u} (R.obj d)).app n PUnit.unit)) at h
    rw [hId_right] at h
    exact h
  let counitG : GradedNatTrans (𝟙_ (Center SSet.{u})) (R.comp SSet.{u} L_enr)
      (EnrichedFunctor.id SSet.{u} (SimplicialDiagramCategory D)) :=
    { app := ε
      naturality a b := by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟨⟩, z⟩
        have h := congrArg (fun k : ((R.obj a ⟶[SSet.{u}] R.obj a) ⊗ (a ⟶[SSet.{u}] b)) ⟶
            (L_obj (R.obj a) ⟶[SSet.{u}] b) ↦
            k.app n ((eId SSet.{u} (R.obj a)).app n PUnit.unit, z))
          (hNaturalTarget (R.obj a) a b)
        change _ = (H (R.obj a) b).hom.app n ((eComp SSet.{u} (R.obj a) (R.obj a) (R.obj b)).app n
          ((eId SSet.{u} (R.obj a)).app n PUnit.unit, (R.map a b).app n z)) at h
        rw [hId_left] at h
        have hm := congrArg (fun k : (R.obj a ⟶[SSet.{u}] R.obj b) ⟶ _ ↦
            k.app n ((R.map a b).app n z)) (hMateEq (R.obj a) b)
        dsimp only [SplitUniverseQuillen.ObjectPresentation.mate, eHomWhiskerLeft] at hm
        exact hm.trans h.symm }
  have hMateIso (c : SimplicialDiagramCategory C) (d : SimplicialDiagramCategory D) :
      IsIso (SplitUniverseQuillen.ObjectPresentation.mate L_enr R c d (counitG.app d)) := by
    rw [hMateEq c d]
    infer_instance
  exact ⟨L_enr, ⟨hForget, ⟨counitG, hMateIso⟩⟩⟩

/-- Isomorphism between the `SplitUniverseQuillen` bifibrant nerve (using `transportModelToForgetEnrichment`)
and `diagramBifibrantNerve T M`. -/
def bifibrantCategoryNerveIsoDiagramBifibrantNerve (T : SmallSimplicialCategory.{u})
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) :
    letI := M
    letI : ModelCategory (ForgetEnrichment SSet.{u}
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) :=
      CombinatorialModelPresentability.transportModelToForgetEnrichment.{u, u + 1}
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))
    SplitUniverseQuillen.ObjectPresentation.nerve
        (SplitUniverseQuillen.BifibrantCategory
          (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) ≅
      diagramBifibrantNerve T M := by
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
  let _ : ModelCategory (ForgetEnrichment SSet.{u}
      (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) :=
    CombinatorialModelPresentability.transportModelToForgetEnrichment.{u, u + 1}
      (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))
  let e := CombinatorialModelPresentability.forgetEnrichmentEquiv.{u, u + 1}
    (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))
  have hcof_iff (X : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) :
      IsCofibrant (ForgetEnrichment.of SSet.{u} X) ↔ IsCofibrant X :=
    PresheafModels.isCofibrant_iff_of_equivalence e (fun _ _ _ ↦ Iff.rfl)
      (ForgetEnrichment.of SSet.{u} X)
  have hfib_iff (X : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) :
      IsFibrant (ForgetEnrichment.of SSet.{u} X) ↔ IsFibrant X :=
    PresheafModels.isFibrant_iff_of_equivalence e (fun _ _ _ ↦ Iff.rfl)
      (ForgetEnrichment.of SSet.{u} X)
  let toF : EnrichedFunctor SSet.{u}
      (SplitUniverseQuillen.BifibrantCategory
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
      (diagramBifibrantObjects T M).FullSubcategory :=
    { obj := fun x ↦ ⟨x.val, fun _ ↦ trivial, (hcof_iff x.val).1 x.property.1,
        (hfib_iff x.val).1 x.property.2⟩
      map := fun _ _ ↦ 𝟙 _
      map_id := fun _ ↦ Category.comp_id _
      map_comp := fun x y z ↦ by
        change eComp SSet.{u} x.val y.val z.val ≫ 𝟙 _ =
          (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x.val y.val z.val
        simp }
  let fromF : EnrichedFunctor SSet.{u}
      (diagramBifibrantObjects T M).FullSubcategory
      (SplitUniverseQuillen.BifibrantCategory
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) :=
    { obj := fun x ↦ ⟨x.obj, (hcof_iff x.obj).2 x.property.2.1, (hfib_iff x.obj).2 x.property.2.2⟩
      map := fun _ _ ↦ 𝟙 _
      map_id := fun _ ↦ Category.comp_id _
      map_comp := fun x y z ↦ by
        change eComp SSet.{u} x.obj y.obj z.obj ≫ 𝟙 _ =
          (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x.obj y.obj z.obj
        simp }
  exact
    { hom :=
        { app := fun _ ↦ ↾fun σ ↦ σ.comp SSet.{u} toF
          naturality := fun _ _ θ ↦ by
            apply ConcreteCategory.hom_ext; intro σ
            exact HigherToposTheory.EnrichedFunctor.comp_assoc _ σ toF }
      inv :=
        { app := fun _ ↦ ↾fun σ ↦ σ.comp SSet.{u} fromF
          naturality := fun _ _ θ ↦ by
            apply ConcreteCategory.hom_ext; intro σ
            exact HigherToposTheory.EnrichedFunctor.comp_assoc _ σ fromF }
      hom_inv_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
        exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
          (Category.comp_id _).trans (Category.comp_id _)
      inv_hom_id := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro σ
        exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
          (Category.comp_id _).trans (Category.comp_id _) }

set_option maxHeartbeats 600000 in
/-- **Dwyer–Kan invariance of local bifibrant coherent nerves:** for any Bergner weak equivalence
`i : T ⟶ T'`, Grothendieck topology `τ` on `ComponentCategory.{u} T`, transported topology
`τ' = transportTopology (componentCategoryEquivOfBergner i hi) τ`, and local projective model
structures `M`, `M'`, there exist mutually inverse categorical equivalences between
`diagramBifibrantNerve T M` and `diagramBifibrantNerve T' M'`. -/
theorem exists_categoricalEquivalence_localDiagramBifibrantNerve_of_dkEquivalence
    {T T' : SmallSimplicialCategory.{u}} (i : T ⟶ T') (hi : bergnerWeakEquivalences i)
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (M' : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hM'cof : letI := M'
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hM'w : letI := M'
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) =
        diagramLocalWeakEquivalences T'
          (transportTopology (componentCategoryEquivOfBergner i hi) τ)) :
    ∃ (f : diagramBifibrantNerve T M ⟶ diagramBifibrantNerve T' M')
      (g : diagramBifibrantNerve T' M' ⟶ diagramBifibrantNerve T M),
      SSet.categoricalEquivalences f ∧ SSet.categoricalEquivalences g := by
  let _ : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let τ' := transportTopology (componentCategoryEquivOfBergner i hi) τ
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) := M'
  let _ : ModelCategory (ForgetEnrichment SSet.{u}
      (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) :=
    CombinatorialModelPresentability.transportModelToForgetEnrichment.{u, u + 1}
      (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))
  let _ : ModelCategory (ForgetEnrichment SSet.{u}
      (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))) :=
    CombinatorialModelPresentability.transportModelToForgetEnrichment.{u, u + 1}
      (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))
  -- Simplicial model structures on `ForgetEnrichment`.
  have hSM : IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u}
      (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) :=
    ⟨CombinatorialModelPresentability.transportTensorCotensorToForgetEnrichment.{u, u + 1}
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))
        (simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ)),
      CombinatorialModelPresentability.transportTensorCotensorToForgetEnrichment_isModelCompatible.{u, u + 1}
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))
        (simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ))
        (isModelCompatible_local T τ M hMcof hMw)⟩
  have hSM' : IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u}
      (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))) :=
    ⟨CombinatorialModelPresentability.transportTensorCotensorToForgetEnrichment.{u, u + 1}
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))
        (simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} T'ᵒᵖ)),
      CombinatorialModelPresentability.transportTensorCotensorToForgetEnrichment_isModelCompatible.{u, u + 1}
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))
        (simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} T'ᵒᵖ))
        (isModelCompatible_local T' τ' M' hM'cof hM'w)⟩
  -- Unpack the enriched adjunction `L_enr ⊣ restrictionEnriched (opHom i)`.
  obtain ⟨L_enr, hForget, A_enr⟩ := extensionLeftEnrichedAdjunction (opHom i)
  let adjU : L_enr.forget ⊣ (restrictionEnriched (opHom i)).forget :=
    (extensionLeftForgetAdjunction (opHom i)).ofNatIsoLeft (eqToIso hForget.symm)
  -- Transport `isQuillenAdjunction_extensionLeft_local` and its derived equivalence to `ForgetEnrichment`.
  let eC := ForgetEnrichmentModelTransport.forgetEnrichmentEquiv
    (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))
  let eD := ForgetEnrichmentModelTransport.forgetEnrichmentEquiv
    (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ))
  have hqLoc := isQuillenAdjunction_extensionLeft_local i hi τ M M' hMcof hMw hM'cof hM'w
  have hqLocEq := isQuillenEquivalence_extensionLeft_local i hi τ M M' hMcof hMw hM'cof hM'w
  have hqAndEq : ∃ (hqU : IsQuillenAdjunction adjU), hqU.leftDerived.IsEquivalence := by
    have hGen : ∀ (F : ForgetEnrichment SSet.{u}
          (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) ⥤
          ForgetEnrichment SSet.{u}
          (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
        (hEq : F = extensionLeftForget (opHom i)),
        let adjF : F ⊣ (restrictionEnriched (opHom i)).forget :=
          (extensionLeftForgetAdjunction (opHom i)).ofNatIsoLeft (eqToIso hEq.symm)
        ∃ (hqF : IsQuillenAdjunction adjF), hqF.leftDerived.IsEquivalence := by
      intro F hEq
      subst hEq
      let adjF := (extensionLeftForgetAdjunction (opHom i)).ofNatIsoLeft (eqToIso rfl)
      have hmapL : ∀ ⦃X Y : ForgetEnrichment SSet.{u}
          (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))⦄ (k : X ⟶ Y),
          eD.functor.map ((extensionLeftForget (opHom i)).map k) =
            (extensionLeft simplicialEnrichedTensors simplicialEnrichedCotensors (opHom i)).map
              (eC.functor.map k) :=
        fun _ _ _ ↦ (eHomEquiv SSet.{u}).symm_apply_apply _
      have hqF : IsQuillenAdjunction adjF := by
        refine ⟨fun X Y k hk ↦ ?_, fun X Y k hk ↦ ?_⟩
        · change cofibrations _ (eD.functor.map ((extensionLeftForget (opHom i)).map k))
          rw [hmapL k]
          exact hqLoc.map_cofibration (eC.functor.map k) hk
        · refine ⟨?_, ?_⟩
          · change cofibrations _ (eD.functor.map ((extensionLeftForget (opHom i)).map k))
            rw [hmapL k]
            exact (hqLoc.map_trivialCofibration (eC.functor.map k) hk).1
          · change weakEquivalences _ (eD.functor.map ((extensionLeftForget (opHom i)).map k))
            rw [hmapL k]
            exact (hqLoc.map_trivialCofibration (eC.functor.map k) hk).2
      refine ⟨hqF, hqF.left_isEquivalence_iff_criterion.2 ?_⟩
      have hCrit := hqLoc.left_isEquivalence_iff_criterion.1 hqLocEq.1
      intro X Y hXc hYf f_adj
      have hXc' : IsCofibrant (eC.functor.obj X) :=
        (PresheafModels.isCofibrant_iff_of_equivalence eC (fun _ _ _ ↦ Iff.rfl) X).1 hXc
      have hYf' : IsFibrant (eD.functor.obj Y) :=
        (PresheafModels.isFibrant_iff_of_equivalence eD (fun _ _ _ ↦ Iff.rfl) Y).1 hYf
      have hAdjSymm : eD.functor.map ((adjF.homEquiv X Y).symm f_adj) =
          ((extensionLeftAdjunction simplicialEnrichedTensors simplicialEnrichedCotensors
              (opHom i)).homEquiv (eC.functor.obj X) (eD.functor.obj Y)).symm
            (eC.functor.map f_adj) := by
        have hF_symm : (adjF.homEquiv X Y).symm f_adj =
            ((extensionLeftForgetAdjunction (opHom i)).homEquiv X Y).symm f_adj := by
          simp [adjF, Adjunction.ofNatIsoLeft]
        rw [hF_symm]
        dsimp only [extensionLeftForgetAdjunction, eC, eD]
        rw [Adjunction.mkOfHomEquiv_homEquiv]
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm,
          Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage]
        rfl
      change WeakEquivalence f_adj ↔ WeakEquivalence ((adjF.homEquiv X Y).symm f_adj)
      rw [weakEquivalence_iff, weakEquivalence_iff]
      change weakEquivalences _ (eC.functor.map f_adj) ↔
        weakEquivalences _ (eD.functor.map ((adjF.homEquiv X Y).symm f_adj))
      rw [hAdjSymm]
      have hC := @hCrit (eC.functor.obj X) (eD.functor.obj Y) hXc' hYf' (eC.functor.map f_adj)
      rwa [weakEquivalence_iff, weakEquivalence_iff] at hC
    exact hGen L_enr.forget hForget
  obtain ⟨hqU, hqUEq⟩ := hqAndEq
  let _ : hqU.leftDerived.IsEquivalence := hqUEq
  -- Apply `exists_adjoint_equivalences_onNerves` and transport across `bifibrantCategoryNerveIsoDiagramBifibrantNerve`.
  obtain ⟨f₀, g₀, _, _, hf₀, hg₀⟩ :=
    SplitUniverseQuillen.ObjectPresentation.exists_adjoint_equivalences_onNerves hqU A_enr hSM hSM'
  let isoT := bifibrantCategoryNerveIsoDiagramBifibrantNerve T M
  let isoT' := bifibrantCategoryNerveIsoDiagramBifibrantNerve T' M'
  refine ⟨isoT.inv ≫ f₀ ≫ isoT'.hom, isoT'.inv ≫ g₀ ≫ isoT.hom, ?_, ?_⟩
  · exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hf₀ (SSet.categoricalEquivalences.of_isIso _))
  · exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hg₀ (SSet.categoricalEquivalences.of_isIso _))

/-- **Dwyer–Kan invariance of `W`-local subcategories of projective bifibrant nerves:** combines
`exists_categoricalEquivalence_localDiagramBifibrantNerve_of_dkEquivalence` with
`diagramBifibrantNerveLocalIso` to obtain mutually inverse categorical equivalences between
`localSubcategory (diagramLocalEquivalenceEdges T τ P)` and
`localSubcategory (diagramLocalEquivalenceEdges T' τ' P')`. -/
theorem exists_categoricalEquivalence_localSubcategory_of_dkEquivalence
    {T T' : SmallSimplicialCategory.{u}} (i : T ⟶ T') (hi : bergnerWeakEquivalences i)
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (P' : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)))
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences)
    (hP'fib : letI := P'
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hP'w : letI := P'
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T'ᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    let τ' := transportTopology (componentCategoryEquivOfBergner i hi) τ
    ∃ (f : (localSubcategory (diagramLocalEquivalenceEdges T τ P) : SSet.{u + 1}) ⟶
          (localSubcategory (diagramLocalEquivalenceEdges T' τ' P') : SSet.{u + 1}))
      (g : (localSubcategory (diagramLocalEquivalenceEdges T' τ' P') : SSet.{u + 1}) ⟶
          (localSubcategory (diagramLocalEquivalenceEdges T τ P) : SSet.{u + 1})),
      SSet.categoricalEquivalences f ∧ SSet.categoricalEquivalences g := by
  let τ' := transportTopology (componentCategoryEquivOfBergner i hi) τ
  obtain ⟨M, _, _, hMcof, hMw, _⟩ := exists_simplicialDiagramLocalProjectiveModel T τ
  obtain ⟨M', _, _, hM'cof, hM'w, _⟩ := exists_simplicialDiagramLocalProjectiveModel T' τ'
  obtain ⟨f, g, hf, hg⟩ := exists_categoricalEquivalence_localDiagramBifibrantNerve_of_dkEquivalence
    i hi τ M M' hMcof hMw hM'cof hM'w
  let isoT := diagramBifibrantNerveLocalIso T τ M P hMcof hMw hPfib hPw
  let isoT' := diagramBifibrantNerveLocalIso T' τ' M' P' hM'cof hM'w hP'fib hP'w
  refine ⟨isoT.inv ≫ f ≫ isoT'.hom, isoT'.inv ≫ g ≫ isoT.hom, ?_, ?_⟩
  · exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hf (SSet.categoricalEquivalences.of_isIso _))
  · exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hg (SSet.categoricalEquivalences.of_isIso _))

/-- **Arbitrary-base Bergner fibrant replacement and local bifibrant nerve equivalence:**
for any small simplicial category `T` (not assumed locally Kan), any Grothendieck topology `τ`
on `ComponentCategory.{u} T`, and any enriched local projective model structure `M` on `T`, there
exists a locally Kan Bergner fibrant replacement `r : T ⟶ T_fib`, a simplicial combinatorial
left-proper local projective model structure `M_fib` on `(T_fib, τ_fib)`, and mutually inverse
categorical equivalences `diagramBifibrantNerve T M ≃ diagramBifibrantNerve T_fib M_fib`. -/
theorem exists_bergnerFibrantReplacement_localDiagramBifibrantNerve_equivalence
    (T : SmallSimplicialCategory.{u})
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ) :
    ∃ (T_fib : SmallSimplicialCategory.{u}) (r : T ⟶ T_fib) (hr : bergnerWeakEquivalences r)
      (M_fib : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T_fibᵒᵖ))),
      (∀ x y : T_fib, (x ⟶[SSet.{u}] y).KanComplex) ∧
      (letI := M_fib;
        IsLeftProper (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T_fibᵒᵖ)) ∧
        IsCombinatorialModelCategory.{u}
          (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T_fibᵒᵖ)) ∧
        IsSimplicialModelCategory.{u}
          (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T_fibᵒᵖ)) ∧
        cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T_fibᵒᵖ)) =
          EnrichedFunctorCategory.projectiveCofibrations ∧
        weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T_fibᵒᵖ)) =
          diagramLocalWeakEquivalences T_fib
            (transportTopology (componentCategoryEquivOfBergner r hr) τ)) ∧
      ∃ (f : diagramBifibrantNerve T M ⟶ diagramBifibrantNerve T_fib M_fib)
        (g : diagramBifibrantNerve T_fib M_fib ⟶ diagramBifibrantNerve T M),
        SSet.categoricalEquivalences f ∧ SSet.categoricalEquivalences g := by
  obtain ⟨T_fib, r, hr, hKan⟩ := exists_bergnerFibrantReplacement T
  let τ_fib := transportTopology (componentCategoryEquivOfBergner r hr) τ
  obtain ⟨M_fib, hLP, hComb, hSM, _, hM_fib_cof, hM_fib_w, _⟩ :=
    exists_simplicialDiagramLocalProjectiveSimplicialModel T_fib τ_fib
  obtain ⟨f, g, hf, hg⟩ := exists_categoricalEquivalence_localDiagramBifibrantNerve_of_dkEquivalence
    r hr τ M M_fib hMcof hMw hM_fib_cof hM_fib_w
  exact ⟨T_fib, r, hr, M_fib, hKan, ⟨hLP, hComb, hSM, hM_fib_cof, hM_fib_w⟩, ⟨f, g, hf, hg⟩⟩

/-- **Arbitrary-base hypercompletion transfer (bridge toward HTT Remark 6.5.2.15):**
given a small simplicial category `T` (not assumed locally Kan), a Grothendieck topology `τ` on
`ComponentCategory.{u} T`, a local projective model structure `M` on `T`, and a locally Kan
hypercompletion comparison for `(T_fib, τ_fib)` producing a categorical equivalence
`diagramBifibrantNerve T_fib M_fib ⟶ hypercompletion Shv`, there is a categorical equivalence
`diagramBifibrantNerve T M ⟶ hypercompletion Shv`. -/
theorem exists_categoricalEquivalence_hypercompletion_arbitraryBase
    (T : SmallSimplicialCategory.{u})
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hLocallyKan : ∀ (T_fib : SmallSimplicialCategory.{u})
      (_ : ∀ x y : T_fib, (x ⟶[SSet.{u}] y).KanComplex)
      (τ_fib : GrothendieckTopology (ComponentCategory.{u} T_fib))
      (M_fib : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T_fibᵒᵖ))),
      (letI := M_fib;
        cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T_fibᵒᵖ)) =
          EnrichedFunctorCategory.projectiveCofibrations) →
      (letI := M_fib;
        weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} T_fibᵒᵖ)) =
          diagramLocalWeakEquivalences T_fib τ_fib) →
      ∃ (P_inf : SSet.{u + 1}) (_ : P_inf.Quasicategory)
        (S_top : Set ((Δ[1] : SSet.{u + 1}) ⟶ P_inf))
        (F : diagramBifibrantNerve T_fib M_fib ⟶
          (hypercompletion (localSubcategory S_top : SSet.{u + 1}) : SSet.{u + 1})),
        SSet.categoricalEquivalences F) :
    ∃ (T_fib : SmallSimplicialCategory.{u}) (r : T ⟶ T_fib) (_ : bergnerWeakEquivalences r),
      (∀ x y : T_fib, (x ⟶[SSet.{u}] y).KanComplex) ∧
      ∃ (P_inf : SSet.{u + 1}) (_ : P_inf.Quasicategory)
        (S_top : Set ((Δ[1] : SSet.{u + 1}) ⟶ P_inf))
        (F : diagramBifibrantNerve T M ⟶
          (hypercompletion (localSubcategory S_top : SSet.{u + 1}) : SSet.{u + 1})),
        SSet.categoricalEquivalences F := by
  obtain ⟨T_fib, r, hr, M_fib, hKan, ⟨_, _, _, hM_fib_cof, hM_fib_w⟩, ⟨f, _, hf, _⟩⟩ :=
    exists_bergnerFibrantReplacement_localDiagramBifibrantNerve_equivalence T τ M hMcof hMw
  obtain ⟨P_inf, hP_inf, S_top, F, hF⟩ :=
    hLocallyKan T_fib hKan (transportTopology (componentCategoryEquivOfBergner r hr) τ)
      M_fib hM_fib_cof hM_fib_w
  exact ⟨T_fib, r, hr, hKan, P_inf, hP_inf, S_top, f ≫ F,
    SSet.categoricalEquivalences.comp_mem _ _ hf hF⟩

end EnrichedAdjunctionAndNerves

end

end HigherToposTheory.EnrichedSiteLocalModel
