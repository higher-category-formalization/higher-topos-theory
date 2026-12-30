module

public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter5.BifibrantCollageUniverse
public import HigherToposTheory.Chapter5.SimplicialObjectPresentation
public import HigherToposTheory.Chapter6.HypercompleteModelPresentation
public import HigherToposTheory.Chapter6.LocalModelStructure.Main

/-!
# The local model structure presents the hypercompletion of sheaves

[HTT Proposition 6.5.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=688), printed
pp. 670–671. Let `A` be the simplicial presheaves on a small site `(C, J)` with the local model
structure of HTT Proposition 6.5.2.1 and `A'` the same category with the injective model structure.
The source identifies `N(A°)` with the full subcategory of `N(A'°)` spanned by the locally fibrant
objects (HTT Proposition A.3.7.3) and compares `N(A'°)` with `P(N(C))` through the equivalence
`θ` of HTT Proposition 4.2.4.4.

`exists_categoricalEquivalence_hypercompletion_sheavesOnSite` carries out the argument of the
source for any categorical equivalence `θ` and conditional on its inputs, stated as named
hypotheses:

* `hθ` (HTT Proposition 4.2.4.4): `θ : N(A'°) ⟶ P(N(C))` is a categorical equivalence;
* `hfib` (HTT Proposition A.3.7.3): a bifibrant object of `A'` is locally fibrant exactly when it
  is local, in `N(A'°)`, for the edges of `N(A'°)` given by local equivalences;
* `hsieve` (the claim that `θ(i)` represents the monomorphism `U ⟶ j(c)` of a covering sieve,
  together with the fact that `i` is a local equivalence): every arrow of the class of HTT
  Definition 6.2.2.6 is isomorphic to the image of a local equivalence;
* `hrestrict` (the identification of `N(A°)` with the `S'`-local objects of `θ⁻¹ Shv(C)`): locality
  of an object over `Shv(C)` may be tested on the local equivalences over `Shv(C)`;
* `hconn` (local equivalences are detected on homotopy sheaves): an edge over `Shv(C)` is a local
  equivalence exactly when its image is `∞`-connective in `Shv(C)`.
`bifibrantNerveIso` identifies `N(A°)` with the full subcategory of `N(A'°)` on the locally fibrant
objects, as in the source; it rests on `fullNerveIso`, which identifies the simplicial nerve of a
full simplicial subcategory with the corresponding full subcategory of the nerve.
`exists_categoricalEquivalence_hypercompletion_localModel` states the conclusion with source
`N(A°)`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences HigherToposTheory.HypercompletePresentation
open HigherToposTheory.SiteSheaves
open scoped Simplicial

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

section FullSubcategoryNerve

open SplitUniverseQuillen

variable {T : Type (u + 1)} [EnrichedCategory SSet.{u} T]

/-- The inclusion of full simplicial subcategories. -/
def fullSubcategoryInclusion {P Q : T → Prop} (h : ∀ x, P x → Q x) :
    EnrichedFunctor SSet.{u} (FullSubcategory P) (FullSubcategory Q) where
  obj x := ⟨x.val, h _ x.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    rw [Category.comp_id, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
    rfl

/-- Corestriction of a simplicial functor whose objects lie in a full subcategory. -/
def fullSubcategoryLift {A : Type*} [EnrichedCategory SSet.{u} A] {P Q : T → Prop}
    (F : EnrichedFunctor SSet.{u} A (ForgetEnrichment SSet.{u} (FullSubcategory Q)))
    (hF : ∀ a, P (ForgetEnrichment.to SSet.{u} (F.obj a)).val) :
    EnrichedFunctor SSet.{u} A (ForgetEnrichment SSet.{u} (FullSubcategory P)) where
  obj a := ForgetEnrichment.of SSet.{u} ⟨(ForgetEnrichment.to SSet.{u} (F.obj a)).val, hF a⟩
  map a b := F.map a b
  map_id a := F.map_id a
  map_comp a b c := F.map_comp a b c

variable (P Q : T → Prop)

/-- The predicate on the homotopy category of `N(Q)` selecting the objects in `P`. -/
def fullNervePredicate :
    ObjectProperty
      (SimplicialNerve (ForgetEnrichment SSet.{u} (FullSubcategory Q))).HomotopyCategory :=
  fun x ↦ P (ForgetEnrichment.to SSet.{u}
    (simplicialNerveVertexEquiv _ (SSet.HomotopyCategory.objEquiv x))).val

/-- The nerve of the inclusion `P ⊆ Q` of full simplicial subcategories. -/
abbrev fullNerveInclusion (h : ∀ x, P x → Q x) :
    SimplicialNerve (ForgetEnrichment SSet.{u} (FullSubcategory P)) ⟶
      SimplicialNerve (ForgetEnrichment SSet.{u} (FullSubcategory Q)) :=
  simplicialNerveMapOfEnrichedFunctor.{u, u + 1} (FullSubcategory P) (fullSubcategoryInclusion h)

theorem range_fullNerveInclusion_le (h : ∀ x, P x → Q x) :
    Subcomplex.range (fullNerveInclusion P Q h) ≤
      fullSubcategory _ (fullNervePredicate P Q) :=
  range_le_fullSubcategory_of_vertices _ _ fun x ↦
    (ForgetEnrichment.to (C := FullSubcategory P) SSet.{u} (simplicialNerveVertexEquiv _ x)).2

/-- The objects of a simplex of the full subcategory of `N(Q)` lie in `P`. -/
theorem fullNervePredicate_obj {n : SimplexCategoryᵒᵖ}
    (s : (fullSubcategory (SimplicialNerve (ForgetEnrichment SSet.{u} (FullSubcategory Q)))
      (fullNervePredicate P Q) : SSet.{u + 1}).obj n)
    (a : SimplicialThickening (ULift (Fin (n.unop.len + 1)))) :
    P (ForgetEnrichment.to SSet.{u} (s.val.obj a)).val := by
  have := s.property (SimplexCategory.const ⦋0⦌ n.unop a.as.down)
  exact this

/-- The inverse of the nerve inclusion on the full subcategory. -/
def fullNerveRestrict :
    (fullSubcategory (SimplicialNerve (ForgetEnrichment SSet.{u} (FullSubcategory Q)))
      (fullNervePredicate P Q) : SSet.{u + 1}) ⟶
      SimplicialNerve (ForgetEnrichment SSet.{u} (FullSubcategory P)) where
  app _ := ↾fun s ↦ fullSubcategoryLift s.val (fullNervePredicate_obj P Q s)
  naturality _ _ _ := rfl

/-- **The nerve of a full simplicial subcategory is the full subcategory of the nerve.** -/
def fullNerveIso (h : ∀ x, P x → Q x) :
    SimplicialNerve (ForgetEnrichment SSet.{u} (FullSubcategory P)) ≅
      (fullSubcategory (SimplicialNerve (ForgetEnrichment SSet.{u} (FullSubcategory Q)))
        (fullNervePredicate P Q) : SSet.{u + 1}) where
  hom := Subcomplex.lift (fullNerveInclusion P Q h) (range_fullNerveInclusion_le P Q h)
  inv := fullNerveRestrict P Q
  hom_inv_id := by
    ext _ s
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
      (Category.comp_id _).trans (Category.comp_id _)
  inv_hom_id := by
    ext _ s
    apply Subtype.ext
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
      (Category.comp_id _).trans (Category.comp_id _)

theorem fullNerveIso_hom_ι (h : ∀ x, P x → Q x) :
    (fullNerveIso P Q h).hom ≫ (fullSubcategory _ (fullNervePredicate P Q)).ι =
      fullNerveInclusion P Q h := rfl

end FullSubcategoryNerve

section ModelComparison

variable {D : Type (u + 1)} [Category.{u} D]

/-- Two model structures with the same cofibrations have the same cofibrant objects. -/
theorem isCofibrant_iff_of_cofibrations_eq (M I : ModelCategory D)
    (h : (letI := M; cofibrations D) = (letI := I; cofibrations D)) (X : D) :
    (letI := M; IsCofibrant X) ↔ (letI := I; IsCofibrant X) := by
  have hM : (letI := M; IsCofibrant X) ↔ (letI := M; cofibrations D (Limits.initial.to X)) := by
    let := M; exact cofibration_iff _
  have hI : (letI := I; IsCofibrant X) ↔ (letI := I; cofibrations D (Limits.initial.to X)) := by
    let := I; exact cofibration_iff _
  rw [hM, hI, h]

/-- If the trivial cofibrations of `I` are trivial cofibrations of `M`, then every `M`-fibrant
object is `I`-fibrant. -/
theorem isFibrant_of_trivialCofibrations_le (M I : ModelCategory D)
    (h : (letI := I; trivialCofibrations D) ≤ (letI := M; trivialCofibrations D)) (X : D)
    (hX : letI := M; IsFibrant X) : letI := I; IsFibrant X := by
  let := M
  have hX' : fibrations D (Limits.terminal.from X) := (fibration_iff _).1 hX
  rw [← trivialCofibrations_rlp] at hX'
  let := I
  refine (fibration_iff _).2 ?_
  rw [← trivialCofibrations_rlp]
  exact MorphismProperty.antitone_rlp h _ hX'
end ModelComparison


variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

/-- The objects of `Cᵒᵖ ⥤ SSet.{u}` that are bifibrant for a model structure `M`. -/
def BifibrantFor (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})) (F : Cᵒᵖ ⥤ SSet.{u}) : Prop :=
  let := M
  IsCofibrant F ∧ IsFibrant F

/-- The full simplicial subcategory `A°` of bifibrant objects of `M`, with the mapping spaces
`Map(F, G)_n = Hom(F ⊗ Δ[n], G)`. -/
abbrev BifibrantSubcategory (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})) :=
  SplitUniverseQuillen.FullSubcategory (BifibrantFor M)

/-- The ∞-category `N(A°)`: the simplicial nerve of the bifibrant objects of `M`. -/
abbrev bifibrantNerve (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})) : SSet.{u + 1} :=
  SplitUniverseQuillen.ObjectPresentation.nerve.{u, u + 1} (BifibrantSubcategory M)

/-- The simplicial presheaf at a vertex of `N(A°)`. -/
def vertexPresheaf (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})) (x : (bifibrantNerve M) _⦋0⦌) :
    Cᵒᵖ ⥤ SSet.{u} :=
  (ForgetEnrichment.to SSet.{u} (simplicialNerveVertexEquiv _ x)).val

/-- The morphism of simplicial presheaves underlying an edge of `N(A°)`. -/
def edgePresheafMap (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})) (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve M) :
    (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).val ⟶
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).val :=
  (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom (SSet.yonedaEquiv s)))

/-- The edges of `N(A°)` whose underlying morphism is a local equivalence: the class `S` of the
proof of HTT Proposition 6.5.2.14. -/
def localEquivalenceEdges (J : GrothendieckTopology C) (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve M) :=
  {s | IsLocalEquivalence J (edgePresheafMap M s)}

/-- The ∞-Grothendieck topology on `N(C)` corresponding to `J`. -/
abbrev nerveTopology (J : GrothendieckTopology C) : InfinityGrothendieckTopology (nerve C) :=
  (infinityGrothendieckTopologyNerveEquiv C).symm J

/-- The trivial cofibrations of the injective structure are trivial cofibrations of the local
structure. -/
theorem trivialCofibrations_injective_le_local (J : GrothendieckTopology C)
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    (letI := I; trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) ≤
      (letI := M; trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) := by
  intro X Y f hf
  let := I
  have h1 : cofibrations _ f := hf.1
  have h2 : weakEquivalences _ f := hf.2
  rw [hIcof] at h1
  rw [hIw] at h2
  let := M
  refine ⟨?_, ?_⟩
  · change cofibrations _ f
    rw [hMcof]; exact h1
  · change weakEquivalences _ f
    rw [hMw]; exact diagramWeakEquivalences_le_localEquivalences J _ h2

/-- An object bifibrant for the local structure is bifibrant for the injective structure. -/
theorem bifibrantFor_injective_of_local (J : GrothendieckTopology C)
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) {F : Cᵒᵖ ⥤ SSet.{u}}
    (hF : BifibrantFor M F) : BifibrantFor I F :=
  ⟨(isCofibrant_iff_of_cofibrations_eq M I (hMcof.trans hIcof.symm) F).1 hF.1,
    isFibrant_of_trivialCofibrations_le M I
      (trivialCofibrations_injective_le_local J M I hMcof hMw hIcof hIw) F hF.2⟩

/-- A bifibrant object of the injective structure is bifibrant for the local structure exactly
when it is locally fibrant. -/
theorem bifibrantFor_local_iff (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hcof : (letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u})) =
      (letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u})))
    {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) :
    BifibrantFor M F ↔ (letI := M; IsFibrant F) :=
  ⟨And.right, fun h ↦ ⟨(isCofibrant_iff_of_cofibrations_eq M I hcof F).2 hF.1, h⟩⟩

/-- The map `N(A°) ⟶ N(A'°)` induced by the inclusion of the bifibrant objects of the local
structure into the bifibrant objects of the injective structure. -/
abbrev bifibrantNerveInclusion (J : GrothendieckTopology C)
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    bifibrantNerve M ⟶ bifibrantNerve I :=
  fullNerveInclusion (BifibrantFor M) (BifibrantFor I)
    (fun _ ↦ bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw)

/-- **`N(A°)` is the full subcategory of `N(A'°)` on the locally fibrant objects.** The
inclusion `N(A°) ⟶ N(A'°)` is an isomorphism onto that full subcategory. -/
def bifibrantNerveIso (J : GrothendieckTopology C)
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    bifibrantNerve M ≅ (fullSubcategory (bifibrantNerve I)
      (fullNervePredicate (BifibrantFor M) (BifibrantFor I)) : SSet.{u + 1}) :=
  fullNerveIso (BifibrantFor M) (BifibrantFor I)
    (fun _ ↦ bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw)

theorem bifibrantNerveIso_hom_ι (J : GrothendieckTopology C)
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    (bifibrantNerveIso J M I hMcof hMw hIcof hIw).hom ≫ (fullSubcategory _ _).ι =
      bifibrantNerveInclusion J M I hMcof hMw hIcof hIw :=
  rfl

/-- The vertices of `N(A'°)` in the image of `N(A°)` are the locally fibrant ones. -/
theorem fullNervePredicate_bifibrantFor (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hcof : (letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u})) =
      (letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u})))
    (x : (bifibrantNerve I).HomotopyCategory) :
    fullNervePredicate (BifibrantFor M) (BifibrantFor I) x ↔
      (letI := M; IsFibrant (vertexPresheaf I (HomotopyCategory.objEquiv x))) :=
  bifibrantFor_local_iff M I hcof (ForgetEnrichment.to SSet.{u}
    (simplicialNerveVertexEquiv _ (HomotopyCategory.objEquiv x))).2

/-- **HTT Proposition 6.5.2.14, conditional on the printed inputs.** Let `M` be the local model
structure on simplicial presheaves (HTT Proposition 6.5.2.1) and `I` the injective model
structure. Given a categorical equivalence `θ : N(A'°) ⟶ P(N(C))` and the named inputs of the
printed proof (see the module documentation), the full subcategory of `N(A'°)` spanned by the
locally fibrant objects, which the source identifies with `N(A°)`, is equivalent to the
hypercompletion `Shv(N(C))^∧` through the restriction of `θ`. -/
theorem exists_categoricalEquivalence_hypercompletion_sheavesOnSite
    (J : GrothendieckTopology C) (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (_hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (_hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (_hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (_hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    [(bifibrantNerve I).Quasicategory]
    (θ : bifibrantNerve I ⟶ presheaves (nerve C)) (hθ : SSet.categoricalEquivalences θ)
    (hfib : ∀ x : (bifibrantNerve I) _⦋0⦌,
      (letI := M; IsFibrant (vertexPresheaf I x)) ↔ IsLocal (localEquivalenceEdges J I) x)
    (hsieve : ∀ t ∈ coveringSubobjectMaps (nerveTopology J),
      ∃ s ∈ localEquivalenceEdges J I, Nonempty (arrowOf (s ≫ θ) ≅ arrowOf t))
    (hrestrict : ∀ x : (bifibrantNerve I) _⦋0⦌,
      θ.app (op ⦋0⦌) x ∈ (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) →
      (∀ s ∈ localEquivalenceEdges J I,
        Subcomplex.range (s ≫ θ) ≤ sheavesOnSite (nerveTopology J) →
          IsEquivalenceEdge (representedEdge x s)) → IsLocal (localEquivalenceEdges J I) x)
    (hconn : ∀ (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I)
      (g : (Δ[1] : SSet.{u + 1}) ⟶ (sheavesOnSite (nerveTopology J) : SSet.{u + 1})),
      g ≫ (sheavesOnSite (nerveTopology J)).ι = s ≫ θ →
        (s ∈ localEquivalenceEdges J I ↔ g ∈ infinityConnectiveEdges _)) :
    ∃ F : (fullSubcategory (bifibrantNerve I)
        (fun x ↦ letI := M; IsFibrant (vertexPresheaf I (HomotopyCategory.objEquiv x))) :
          SSet.{u + 1}) ⟶
        (hypercompletion (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1}),
      F ≫ (hypercompletion _).ι ≫ (sheavesOnSite (nerveTopology J)).ι =
          (fullSubcategory _ _).ι ≫ θ ∧
        SSet.categoricalEquivalences F := by
  have hP : (fun x : (bifibrantNerve I).HomotopyCategory ↦
      letI := M; IsFibrant (vertexPresheaf I (HomotopyCategory.objEquiv x))) =
      localObjects (localEquivalenceEdges J I) := by
    funext x
    exact propext (hfib _)
  rw [hP]
  exact exists_categoricalEquivalence_hypercompletion θ (coveringSubobjectMaps (nerveTopology J))
    (localEquivalenceEdges J I) hθ hsieve
    (fun x hx h ↦ hrestrict x ((mem_sheavesOnSite_iff _ _).2 hx) h) hconn

/-- **HTT Proposition 6.5.2.14 for `N(A°)`, conditional on the printed inputs.** With the
hypotheses of `exists_categoricalEquivalence_hypercompletion_sheavesOnSite`, the composite of the
inclusion `N(A°) ⟶ N(A'°)` with `θ` factors through a categorical equivalence
`N(A°) ⟶ Shv(N(C))^∧`. -/
theorem exists_categoricalEquivalence_hypercompletion_localModel
    (J : GrothendieckTopology C) (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    [(bifibrantNerve I).Quasicategory]
    (θ : bifibrantNerve I ⟶ presheaves (nerve C)) (hθ : SSet.categoricalEquivalences θ)
    (hfib : ∀ x : (bifibrantNerve I) _⦋0⦌,
      (letI := M; IsFibrant (vertexPresheaf I x)) ↔ IsLocal (localEquivalenceEdges J I) x)
    (hsieve : ∀ t ∈ coveringSubobjectMaps (nerveTopology J),
      ∃ s ∈ localEquivalenceEdges J I, Nonempty (arrowOf (s ≫ θ) ≅ arrowOf t))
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
        SSet.categoricalEquivalences F := by
  have hP : fullNervePredicate (BifibrantFor M) (BifibrantFor I) =
      localObjects (localEquivalenceEdges J I) := by
    funext x
    exact propext ((fullNervePredicate_bifibrantFor M I (hMcof.trans hIcof.symm) x).trans
      (hfib _))
  have key : ∃ F : (fullSubcategory (bifibrantNerve I)
        (fullNervePredicate (BifibrantFor M) (BifibrantFor I)) : SSet.{u + 1}) ⟶
        (hypercompletion (sheavesOnSite (nerveTopology J) : SSet.{u + 1}) : SSet.{u + 1}),
      F ≫ (hypercompletion _).ι ≫ (sheavesOnSite (nerveTopology J)).ι =
          (fullSubcategory _ _).ι ≫ θ ∧ SSet.categoricalEquivalences F := by
    rw [hP]
    exact exists_categoricalEquivalence_hypercompletion θ
      (coveringSubobjectMaps (nerveTopology J)) (localEquivalenceEdges J I) hθ hsieve
      (fun x hx h ↦ hrestrict x ((mem_sheavesOnSite_iff _ _).2 hx) h) hconn
  obtain ⟨F, hF, hFe⟩ := key
  refine ⟨(bifibrantNerveIso J M I hMcof hMw hIcof hIw).hom ≫ F, ?_, ?_⟩
  · rw [Category.assoc, hF, ← Category.assoc, bifibrantNerveIso_hom_ι]
  · exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _) hFe

end

end HigherToposTheory.LocalModelStructure
