module

public import HigherToposTheory.Chapter6.LocalModelStructure.Hypercompletion
public import HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
public import HigherToposTheory.Chapter1.BousfieldLocalEquivalences
public import HigherToposTheory.Chapter1.CartesianKanMonoidalModel

import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment

/-!
# Fibrant objects of the local model structure and locality in `N(A'°)`

[HTT Proposition 6.5.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=688), printed
pp. 670–671, identifies `N(A°)` with the full subcategory of `N(A'°)` on the `S`-local objects,
where `S` is the class of local equivalences. The source cites HTT Proposition A.3.7.3: the
fibrant objects of a left Bousfield localization are the fibrant `S`-local objects. This file
supplies the model-categorical half of the input `hfib` of
`exists_categoricalEquivalence_hypercompletion_sheavesOnSite`.

* `isModelCompatible_injective`, `isModelCompatible_local`: the standard tensors and cotensors are
  compatible with the injective and with the local model structure (the latter as in the proof of
  HTT Proposition 6.5.2.1).
* `isFibrant_local_iff_mapping`: an injective-bifibrant `F` is fibrant for the local structure
  exactly when restriction `Map(b, F) ⟶ Map(a, F)` along every local equivalence `a ⟶ b` between
  injective-bifibrant objects is a weak homotopy equivalence. One direction is the invariance of
  derived mapping spaces in the local structure (HTT A.3.7.1 machinery,
  `isIso_derivedMappingInto_map_iff`). For the other, a fibrant replacement `j : F ⟶ F'` in the
  local structure makes `Map(F', F) ⟶ Map(F, F)` a trivial Kan fibration, so `F` is a retract
  of `F'`.
* `isFibrant_local_iff_isLocal`: `hfib` follows from `NerveMappingComparison`, the comparison of
  locality in the simplicial nerve `N(A'°)` with the restriction maps of simplicial mapping
  spaces (HTT Theorem 2.2.0.1 / Proposition 2.2.4.1 applied to the edges of `N(A'°)`).
* `exists_categoricalEquivalence_hypercompletion_localModel_of_mapping`: the statement of
  `exists_categoricalEquivalence_hypercompletion_localModel` with `hfib` replaced by
  `NerveMappingComparison`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Opposite SSet Limits MorphismProperty
open CategoryTheory.Functor MonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences HigherToposTheory.HypercompletePresentation
open HigherToposTheory.SiteSheaves
open scoped Simplicial

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

local notation "preₘ" => eHomWhiskerRight SSet

/-- The standard simplicial structure is compatible with any model structure whose cofibrations
are the injective cofibrations and whose weak equivalences are the objectwise ones. -/
theorem isModelCompatible_injective (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}) :
    letI := diagramSimplicialEnrichment Cᵒᵖ
    letI := I
    (diagramSimplicialTensorCotensor Cᵒᵖ).IsModelCompatible := by
  let : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) := diagramSimplicialEnrichment Cᵒᵖ
  let := I
  have hpp := pushoutProductCofibration_of_injectiveCofibrations Cᵒᵖ hIcof
  refine ⟨hpp, fun A B K L i j hi hj ht ↦ ⟨(cofibration_iff _).1 (hpp i j hi hj), ?_⟩⟩
  rw [hIw, diagramWeakEquivalences_iff]
  intro x
  have hix : Cofibration (i.app x) := by
    have hi' : injectiveCofibrations Cᵒᵖ SSet.{u} i := hIcof ▸ (cofibration_iff i).1 hi
    exact (injectiveCofibrations_iff i).1 hi' x
  let P := PushoutObjObj.ofHasPushout (diagramTensorBifunctor Cᵒᵖ) i j
  let ev := (evaluation Cᵒᵖ SSet.{u}).obj x
  let Px : (curriedTensor SSet.{u}).PushoutObjObj (i.app x) j :=
    { pt := ev.obj P.pt
      inl := ev.map P.inl
      inr := ev.map P.inr
      isPushout := P.isPushout.map ev
      ι := ev.map P.ι
      inl_ι := (ev.map_comp P.inl P.ι).symm.trans (congrArg ev.map P.inl_ι)
      inr_ι := (ev.map_comp P.inr P.ι).symm.trans (congrArg ev.map P.inr_ι) }
  have hmon : Cofibration j := (cofibration_iff j).2 hj
  have hw : WeakEquivalence (i.app x) ∨ WeakEquivalence j := by
    rcases ht with h | h
    · left
      have h' : weakEquivalences _ i := (weakEquivalence_iff i).1 h
      rw [hIw, diagramWeakEquivalences_iff] at h'
      exact h' x
    · right
      exact (weakEquivalence_iff j).2
        ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 h).2
  exact (weakEquivalence_iff _).2 ((kanQuillen_cartesian_pushoutProduct Px hix hmon).2 hw).2


/-- The standard simplicial structure is compatible with any model structure whose cofibrations
are the injective cofibrations and whose weak equivalences are the local equivalences. -/
theorem isModelCompatible_local (J : GrothendieckTopology C) (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J) :
    letI := diagramSimplicialEnrichment Cᵒᵖ
    letI := M
    (diagramSimplicialTensorCotensor Cᵒᵖ).IsModelCompatible := by
  let : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) := diagramSimplicialEnrichment Cᵒᵖ
  let := M
  have : (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).IsStableUnderFilteredColimits.{0, 0} := by
    rw [hMw]; infer_instance
  refine ((diagramSimplicialTensorCotensor Cᵒᵖ).isModelCompatible_iff
    (isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof)).2
    ⟨pushoutProductCofibration_of_injectiveCofibrations Cᵒᵖ hMcof, fun X n ↦ ?_⟩
  rw [weakEquivalence_iff, hMw]
  exact diagramWeakEquivalences_le_localEquivalences J _
    (diagramWeakEquivalences_simplexProjection Cᵒᵖ X n)

/-- **Fibrant objects of the local model structure, by mapping spaces.** A bifibrant object `F`
of the injective model structure is fibrant for the local model structure exactly when, for every
local equivalence `f : a ⟶ b` between injective-bifibrant objects, restriction along `f` is a weak
homotopy equivalence `Map(b, F) ⟶ Map(a, F)` of simplicial mapping spaces. -/
theorem isFibrant_local_iff_mapping (J : GrothendieckTopology C)
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) :
    (letI := M; IsFibrant F) ↔
      ∀ ⦃a b : Cᵒᵖ ⥤ SSet.{u}⦄ (f : a ⟶ b), BifibrantFor I a → BifibrantFor I b →
        IsLocalEquivalence J f →
        letI := diagramSimplicialEnrichment Cᵒᵖ
        simplicialGeometricWeakEquivalences (preₘ f F) := by
  let : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) := diagramSimplicialEnrichment Cᵒᵖ
  let T := diagramSimplicialTensorCotensor Cᵒᵖ
  constructor
  · intro hFM a b f _ _ hf
    let := M
    have hT : T.IsModelCompatible := isModelCompatible_local J M hMcof hMw
    have : IsCofibrant a := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof a
    have : IsCofibrant b := isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof b
    have hw : weakEquivalences _ f := by rw [hMw]; exact hf
    have : IsIso ((weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q.map f) :=
      Localization.inverts _ _ f hw
    exact (isIso_derivedMappingInto_map_iff T hT F f).1 inferInstance
  · intro h
    have hTI : (letI := I; T.IsModelCompatible) := isModelCompatible_injective I hIcof hIw
    let := M
    have key : ∀ X : Cᵒᵖ ⥤ SSet.{u}, IsFibrant X →
        (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})).rlp (terminal.from X) := fun X hX ↦ by
      rw [trivialCofibrations_rlp]; exact (fibration_iff _).1 ((isFibrant_iff _).1 hX)
    let d := factorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)
      (terminal.from F)
    have hZM : IsFibrant d.Z := by
      rw [isFibrant_iff, fibration_iff]
      have : terminal.from d.Z = d.p := terminal.hom_ext _ _
      rw [this]; exact d.hp
    have hj : trivialCofibrations _ d.i := d.hi
    have hjloc : IsLocalEquivalence J d.i := by
      have := hj.2; rw [hMw] at this; exact this
    have hZI : BifibrantFor I d.Z :=
      bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw
        ⟨isCofibrant_of_injectiveCofibrations Cᵒᵖ hMcof _, hZM⟩
    have hweq := h d.i hF hZI hjloc
    have hjcofI : (letI := I; Cofibration d.i) := by
      let := I
      rw [cofibration_iff, hIcof, ← hMcof]
      exact hj.1
    have hfib : Fibration (preₘ d.i F) := by
      apply (SSet.modelCategoryQuillen.fibration_iff _).2
      intro K L k hk
      apply (hasLiftingProperty_pushoutProduct_terminal_iff T d.i k).1
      let := I
      have : IsFibrant F := hF.2
      exact hasLiftingProperty_of_wfs _ _
        (hTI.2 d.i k hjcofI (SSet.modelCategoryQuillen.J_le_monomorphisms _ hk)
          (Or.inr (le_llp_rlp _ _ hk)))
        (mem_fibrations (terminal.from F))
    have htriv : trivialFibrations SSet.{u} (preₘ d.i F) :=
      ⟨mem_fibrations _, hweq⟩
    rw [← cofibrations_rlp] at htriv
    let a := initial.to (Δ[0] : SSet.{u})
    have : HasLiftingProperty a (preₘ d.i F) :=
      htriv a ((cofibration_iff a).1 ((SSet.modelCategoryQuillen.cofibration_iff a).2 inferInstance))
    let sq : CommSq (initial.to _) a (preₘ d.i F) (mappingVertexEquiv F F (𝟙 F)) :=
      ⟨initialIsInitial.hom_ext _ _⟩
    let r := (mappingVertexEquiv d.Z F).symm sq.lift
    have hr : d.i ≫ r = 𝟙 F := by
      apply (mappingVertexEquiv F F).injective
      rw [mappingVertexEquiv_pre, Equiv.apply_symm_apply]
      exact sq.fac_right
    rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp]
    intro A B i hi
    have hZ : HasLiftingProperty i (terminal.from d.Z) := key d.Z hZM i hi
    constructor
    intro f g sq
    have sq' : CommSq (f ≫ d.i) i (terminal.from d.Z) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
    exact ⟨⟨{ l := sq'.lift ≫ r
              fac_left := by rw [sq'.fac_left_assoc, Category.assoc, hr, Category.comp_id]
              fac_right := terminal.hom_ext _ _ }⟩⟩


/-- The morphism of simplicial presheaves underlying a `1`-simplex of `N(A'°)`. -/
def simplexPresheafMap (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u})) (σ : (bifibrantNerve I) _⦋1⦌) :
    (ForgetEnrichment.to SSet.{u} (σ.obj ⟨⟨0⟩⟩)).val ⟶
      (ForgetEnrichment.to SSet.{u} (σ.obj ⟨⟨1⟩⟩)).val :=
  (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom σ))

theorem edgePresheafMap_eq (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I) :
    edgePresheafMap I s = simplexPresheafMap I (SSet.yonedaEquiv s) := rfl

/-- Every morphism between injective-bifibrant presheaves is the underlying morphism of an edge
of `N(A'°)`. -/
theorem simplexPresheafMap_simplicialNerveEdge (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {a b : Cᵒᵖ ⥤ SSet.{u}} (ha : BifibrantFor I a) (hb : BifibrantFor I b) (f : a ⟶ b) :
    simplexPresheafMap I (simplicialNerveEdge
      (C := ForgetEnrichment SSet.{u} (BifibrantSubcategory I))
      (X := ForgetEnrichment.of SSet.{u} ⟨a, ha⟩) (Y := ForgetEnrichment.of SSet.{u} ⟨b, hb⟩)
      (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f))).edge = f := by
  unfold simplexPresheafMap
  rw [show simplicialNerveEdgeHom (simplicialNerveEdge
      (C := ForgetEnrichment SSet.{u} (BifibrantSubcategory I))
      (X := ForgetEnrichment.of SSet.{u} ⟨a, ha⟩) (Y := ForgetEnrichment.of SSet.{u} ⟨b, hb⟩)
      (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f))).edge =
      ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f) from
    simplicialNerveEdgeHom_ordinaryToSimplicialNerve _]
  exact (eHomEquiv SSet.{u}).symm_apply_apply f


/-- The mapping-space comparison for `N(A'°)`: an object `x` is local for an edge `s` of the
simplicial nerve exactly when restriction along the underlying morphism of `s` is a weak homotopy
equivalence of simplicial mapping spaces into `x`. -/
def NerveMappingComparison (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u})) : Prop :=
  ∀ (x : (bifibrantNerve I) _⦋0⦌) (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I),
    IsEquivalenceEdge (representedEdge x s) ↔
      simplicialGeometricWeakEquivalences (preₘ (edgePresheafMap I s) (vertexPresheaf I x))

/-- **`hfib` from the mapping-space comparison.** Given the comparison of locality in `N(A'°)`
with restriction maps of simplicial mapping spaces, a vertex of `N(A'°)` is fibrant for the local
model structure exactly when it is local for the edges given by local equivalences. -/
theorem isFibrant_local_iff_isLocal (J : GrothendieckTopology C)
    (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (hmap : NerveMappingComparison I) (x : (bifibrantNerve I) _⦋0⦌) :
    (letI := M; IsFibrant (vertexPresheaf I x)) ↔ IsLocal (localEquivalenceEdges J I) x := by
  refine (isFibrant_local_iff_mapping J M I hMcof hMw hIcof hIw
    (F := vertexPresheaf I x) (ForgetEnrichment.to SSet.{u} (simplicialNerveVertexEquiv _ x)).2).trans ?_
  rw [isLocal_iff]
  constructor
  · intro h s hs
    rw [hmap]
    exact h _ (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).2
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).2 hs
  · intro h a b f ha hb hf
    let σ := (simplicialNerveEdge
      (C := ForgetEnrichment SSet.{u} (BifibrantSubcategory I))
      (X := ForgetEnrichment.of SSet.{u} ⟨a, ha⟩) (Y := ForgetEnrichment.of SSet.{u} ⟨b, hb⟩)
      (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f))).edge
    have hσ := simplexPresheafMap_simplicialNerveEdge I ha hb f
    have hs : SSet.yonedaEquiv.symm σ ∈ localEquivalenceEdges J I := by
      change IsLocalEquivalence J (edgePresheafMap I _)
      rw [edgePresheafMap_eq, Equiv.apply_symm_apply, hσ]
      exact hf
    have := (hmap x _).1 (h _ hs)
    rwa [edgePresheafMap_eq, Equiv.apply_symm_apply, hσ] at this

/-- **HTT Proposition 6.5.2.14 for `N(A°)`, with `hfib` reduced to the mapping-space
comparison.** The statement of `exists_categoricalEquivalence_hypercompletion_localModel`, where
the input `hfib` is supplied by `isFibrant_local_iff_isLocal` from `NerveMappingComparison`. -/
theorem exists_categoricalEquivalence_hypercompletion_localModel_of_mapping
    (J : GrothendieckTopology C) (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I;
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    [(bifibrantNerve I).Quasicategory]
    (θ : bifibrantNerve I ⟶ presheaves (nerve C)) (hθ : SSet.categoricalEquivalences θ)
    (hmap : NerveMappingComparison I)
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
        SSet.categoricalEquivalences F :=
  exists_categoricalEquivalence_hypercompletion_localModel J M I hMcof hMw hIcof hIw θ hθ
    (isFibrant_local_iff_isLocal J M I hMcof hMw hIcof hIw hmap) hsieve hrestrict hconn

end

end HigherToposTheory.LocalModelStructure
