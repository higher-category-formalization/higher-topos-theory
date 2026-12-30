module

public import HigherToposTheory.Chapter6.LocalModelStructure.NerveMappingComparison
public import HigherToposTheory.Chapter6.LocalModelStructure.BooleanEquivalence
public import HigherToposTheory.Chapter7.ConstantSimplicialPresheaves
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Covering sieve inclusions as local equivalences in `N(A'°)`

[HTT Proposition 6.5.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=688), printed
p. 670. For an object `c` of `C` and a sieve `S` on `c`, the proof of the source regards the
inclusion `i : χ_S ⟶ χ_c` of the sieve into the representable presheaf as a morphism of
simplicial presheaves with constant simplicial sets as values. It observes that such presheaves
are fibrant for the injective model structure, that every object is cofibrant, so that `i` is a
morphism of `N(A'°)`, and that `i` is a local equivalence when `S` is a covering sieve. This file
proves these three facts.

* `isFibrant_constantSimplicialPresheaf`, `isCofibrant_injective`,
  `bifibrantFor_constantSimplicialPresheaf`: constant simplicial presheaves are
  injective-bifibrant.
* `isLocalEquivalence_sieveSimplicialInclusion`: the inclusion of a covering sieve is a local
  equivalence (its degreewise sheafification is an isomorphism).
* `sieveSimplex`, `sieveEdge`, `simplexPresheafMap_sieveSimplex`,
  `sieveEdge_mem_localEquivalenceEdges`: the edge of `N(A'°)` given by `i`, and its
  membership in the class `S` of local equivalences.
* `exists_categoricalEquivalence_hypercompletion_localModel_sieve`: HTT Proposition 6.5.2.14 for
  `N(A°)` with the input `hsieve` reduced to its `θ`-specific part, the claim that `θ(i)`
  represents the monomorphism classified by the covering sieve.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Opposite SSet Limits
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences HigherToposTheory.HypercompletePresentation
open HigherToposTheory.SiteSheaves
open scoped Simplicial

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

/-- The simplicial presheaf `χ_S` of a sieve `S` on `c`, with constant simplicial sets as values. -/
abbrev sieveSimplicialPresheaf {c : C} (S : Sieve c) : Cᵒᵖ ⥤ SSet.{u} :=
  constantSimplicialPresheaf S.functor

/-- The representable simplicial presheaf `χ_c`, with constant simplicial sets as values. -/
abbrev representableSimplicialPresheaf (c : C) : Cᵒᵖ ⥤ SSet.{u} :=
  constantSimplicialPresheaf (yoneda.obj c)

/-- The inclusion `i : χ_S ⟶ χ_c` of a sieve into the representable presheaf. -/
def sieveSimplicialInclusion {c : C} (S : Sieve c) :
    sieveSimplicialPresheaf S ⟶ representableSimplicialPresheaf c :=
  Functor.whiskerRight S.functorInclusion (SimplicialObject.const (Type u))

/-- The inclusion of a covering sieve into the representable presheaf is locally surjective. -/
theorem isLocallySurjective_functorInclusion (J : GrothendieckTopology C) {c : C} {S : Sieve c}
    (hS : S ∈ J c) : Presheaf.IsLocallySurjective J S.functorInclusion where
  imageSieve_mem {U} s := by
    refine J.superset_covering ?_ (J.pullback_stable (s : U ⟶ c) hS)
    intro V g hg
    exact ⟨⟨g ≫ s, hg⟩, rfl⟩

/-- **The inclusion of a covering sieve is a local equivalence.** -/
theorem isLocalEquivalence_sieveSimplicialInclusion (J : GrothendieckTopology C) {c : C}
    {S : Sieve c} (hS : S ∈ J c) :
    IsLocalEquivalence J (sieveSimplicialInclusion S) := by
  apply isLocalEquivalence_of_isLocallyBijective
  intro m
  have hinj : Presheaf.IsLocallyInjective J S.functorInclusion :=
    Presheaf.isLocallyInjective_of_injective J _ fun _ _ _ h ↦ Subtype.ext h
  have hsurj := isLocallySurjective_functorInclusion J hS
  have hW : J.W S.functorInclusion := (J.W_iff_isLocallyBijective _).2 ⟨hinj, hsurj⟩
  exact (J.W_iff _).1 hW

/-- Every simplicial presheaf is cofibrant for a model structure whose cofibrations are the
injective cofibrations. -/
theorem isCofibrant_injective (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (F : Cᵒᵖ ⥤ SSet.{u}) : letI := I; IsCofibrant F := by
  let := I
  refine (cofibration_iff _).2 ?_
  rw [hIcof]
  intro c
  change Mono ((initial.to F).app c)
  have : IsInitial ((⊥_ (Cᵒᵖ ⥤ SSet.{u})).obj c) :=
    IsInitial.isInitialObj ((evaluation Cᵒᵖ SSet.{u}).obj c) _ initialIsInitial
  exact this.mono_from _

/-- Constant simplicial presheaves are fibrant for a model structure whose trivial cofibrations
are objectwise weak equivalences. -/
theorem isFibrant_constantSimplicialPresheaf (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (P : Cᵒᵖ ⥤ Type u) : letI := I; IsFibrant (constantSimplicialPresheaf P) := by
  let := I
  refine (fibration_iff _).2 ?_
  rw [← trivialCofibrations_rlp]
  intro A B j hj
  have hw : weakEquivalences _ j := hj.2
  rw [hIw] at hw
  refine ⟨fun {a} {_} _ ↦ ?_⟩
  obtain ⟨l, hl⟩ := (bijective_precomp_constantSimplicialPresheaf_of_weakEquivalence j
    (fun c ↦ hw c) P).2 a
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩

/-- Constant simplicial presheaves are bifibrant for the injective model structure. -/
theorem bifibrantFor_constantSimplicialPresheaf (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (P : Cᵒᵖ ⥤ Type u) : BifibrantFor I (constantSimplicialPresheaf P) :=
  ⟨isCofibrant_injective I hIcof _, isFibrant_constantSimplicialPresheaf I hIw P⟩

/-- The `1`-simplex of `N(A'°)` given by the inclusion `i : χ_S ⟶ χ_c` of a sieve. -/
def sieveSimplex (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {c : C} (S : Sieve c) : (bifibrantNerve I) _⦋1⦌ :=
  (simplicialNerveEdge
    (C := ForgetEnrichment SSet.{u} (BifibrantSubcategory I))
    (X := ForgetEnrichment.of SSet.{u}
      ⟨sieveSimplicialPresheaf S, bifibrantFor_constantSimplicialPresheaf I hIcof hIw _⟩)
    (Y := ForgetEnrichment.of SSet.{u}
      ⟨representableSimplicialPresheaf c, bifibrantFor_constantSimplicialPresheaf I hIcof hIw _⟩)
    (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (sieveSimplicialInclusion S)))).edge

/-- The edge of `N(A'°)` given by the inclusion `i : χ_S ⟶ χ_c` of a sieve. -/
def sieveEdge (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {c : C} (S : Sieve c) : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I :=
  SSet.yonedaEquiv.symm (sieveSimplex I hIcof hIw S)

/-- The simplex `sieveSimplex` has underlying morphism the sieve inclusion. -/
theorem simplexPresheafMap_sieveSimplex (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {c : C} (S : Sieve c) :
    simplexPresheafMap I (sieveSimplex I hIcof hIw S) = sieveSimplicialInclusion S :=
  simplexPresheafMap_simplicialNerveEdge I _ _ _

/-- **The edge of a covering sieve inclusion belongs to the class `S` of local equivalences.** -/
theorem sieveEdge_mem_localEquivalenceEdges (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {c : C} {S : Sieve c} (hS : S ∈ J c) :
    sieveEdge I hIcof hIw S ∈ localEquivalenceEdges J I := by
  change IsLocalEquivalence J
    (edgePresheafMap I (SSet.yonedaEquiv.symm (sieveSimplex I hIcof hIw S)))
  rw [edgePresheafMap_eq, Equiv.apply_symm_apply, simplexPresheafMap_sieveSimplex]
  exact isLocalEquivalence_sieveSimplicialInclusion J hS

/-- **HTT Proposition 6.5.2.14 for `N(A°)`, with `hfib` discharged and `hsieve` reduced to its
`θ`-specific part.** The input `hsieveθ` says that every monomorphism of `P(N(C))` given by a
covering sieve is, up to isomorphism, the image under `θ` of the inclusion `i : χ_S ⟶ χ_c` of a
covering sieve of `C` (the source: "`θ(i)` represents the monomorphism `U ⟶ j(C)` classified by
the sieve"). That `i` is a morphism of `N(A'°)` and a local equivalence is proved here. -/
theorem exists_categoricalEquivalence_hypercompletion_localModel_sieve
    (J : GrothendieckTopology C) (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    [(bifibrantNerve I).Quasicategory]
    (θ : bifibrantNerve I ⟶ presheaves (nerve C)) (hθ : SSet.categoricalEquivalences θ)
    (hsieveθ : ∀ t ∈ coveringSubobjectMaps (nerveTopology J),
      ∃ (c : C) (S : Sieve c), S ∈ J c ∧
        Nonempty (arrowOf (sieveEdge I hIcof hIw S ≫ θ) ≅ arrowOf t))
    (hrestrict : ∀ x : (bifibrantNerve I) _⦋0⦌,
      θ.app (op ⦋0⦌) x ∈ (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) →
      (∀ s ∈ localEquivalenceEdges J I,
        Subcomplex.range (s ≫ θ) ≤ sheavesOnSite (nerveTopology J) →
          IsEquivalenceEdge (representedEdge x s)) → IsLocal (localEquivalenceEdges J I) x)
    (hconn : ∀ (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I)
      (g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite (nerveTopology J) : SSet.{u + 1})),
      g ≫ (sheavesOnSite (nerveTopology J)).ι = s ≫ θ →
        (s ∈ localEquivalenceEdges J I ↔ g ∈ infinityConnectiveEdges _)) :
    ∃ F : bifibrantNerve M ⟶
        (hypercompletion (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1}),
      F ≫ (hypercompletion _).ι ≫ (sheavesOnSite (nerveTopology J)).ι =
          bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ θ ∧
        SSet.categoricalEquivalences F :=
  exists_categoricalEquivalence_hypercompletion_localModel_nerve J M I hMcof hMw hIcof hIw θ hθ
    (fun t ht ↦ by
      obtain ⟨c, S, hS, e⟩ := hsieveθ t ht
      exact ⟨_, sieveEdge_mem_localEquivalenceEdges J I hIcof hIw hS, e⟩)
    hrestrict hconn

end

end HigherToposTheory.LocalModelStructure
