module

public import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
public import HigherToposTheory.Chapter6.LocalModelStructure.ProjectiveDiagramSimplicial
public import HigherToposTheory.Chapter6.LocalModelStructure.SieveInclusionEdges
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
public import HigherToposTheory.Chapter7.HypercompletionExistence
public import HigherToposTheory.Chapter4.DiagramModelStructureComparison
public import HigherToposTheory.Chapter6.LocalModelStructure.StrictPresheafComparison
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all HigherToposTheory.Chapter1.SpacesComponents
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# The comparison `θ` for an injective model of simplicial presheaves

Let `C` be a small category and `I` a model structure on `Cᵒᵖ ⥤ SSet` with the injective
cofibrations and the objectwise weak equivalences. This file constructs the comparison
`θ : N(A°) → P(N(C))` of [HTT Proposition 4.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276)
for `I` and proves it is a categorical equivalence, using the principle of
[HTT Remark 4.2.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276)
(`HigherToposTheory.ModelStructureChange`).

The enriched category is `Cᵒᵖ ⥤ SSet` with `Map(F, G)_n = Hom(F ⊗ Δ[n], G)`. Its two model
structures are the projective one and `I`, both transported to the underlying category. The map
`Φ` on the objects bifibrant for either structure is the literal restriction along
`C[N(Cᵒᵖ)] → Cᵒᵖ` of the objectwise Kan diagrams, after the identification of `Cᵒᵖ ⥤ SSet` with
strict diagrams (`StrictPresheafComparison`). It inverts weak equivalences because its value at a
vertex of `N(Cᵒᵖ)` is the component of the diagram (`ObjectwiseRestriction`). On the projective side
it is the comparison of `ProjectivePresheafComparison`, a categorical equivalence.

* `presheafStrictEquiv`: simplicial presheaves are equivalent to strict diagrams.
* `presheafFirstModel`, `presheafSecondModel`: the two model structures on the underlying category.
* `presheafEitherComparison`: the map `Φ`; `presheafEitherComparison_inverts`.
* `injectivePresheafComparison`, `injectivePresheafComparison_categoricalEquivalence`: `θ` for `I`.
* `bifibrantNerve_quasicategory`: `N(A'°)` is a quasicategory.
* `exists_categoricalEquivalence_hypercompletion_localModel_injective`: HTT Proposition 6.5.2.14
  for `N(A°)` with `θ = injectivePresheafComparison`, discharging `hθ`, `hfib`, and the
  quasicategory hypothesis.
* `isInfinityTopos_hypercompletion_sheavesOnSite`,
  `hypercompletion_hypercompletion_sheavesOnSite_eq_top`: `Shv(N(C))^∧` is a hypercomplete
  ∞-topos.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet MonoidalClosed Opposite MonoidalCategory
open HigherToposTheory HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.EnrichedFunctorCategory
open scoped Simplicial SimplicialSelfEnrichment

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherToposTheory.LocalModelStructure

attribute [local instance] kanQuillenModelCategory

section Transport

variable {A B : Type*} [Category A] [Category B] [ModelCategory B]

/-- The model structure transported along an equivalence. -/
@[instance_reducible]
def transportedModel (e : A ≌ B) : ModelCategory A :=
  letI : CategoryWithCofibrations A := ⟨(cofibrations B).inverseImage e.functor⟩
  letI : CategoryWithFibrations A := ⟨(fibrations B).inverseImage e.functor⟩
  letI : CategoryWithWeakEquivalences A := ⟨(weakEquivalences B).inverseImage e.functor⟩
  ModelCategory.transport e rfl rfl rfl

theorem isCofibrant_transportedModel_iff (e : A ≌ B) (X : A) :
    (letI := transportedModel e; IsCofibrant X) ↔ IsCofibrant (e.functor.obj X) := by
  let := transportedModel e
  have h₁ : IsCofibrant X ↔ cofibrations _ (initial.to X) :=
    (isCofibrant_iff _).trans (cofibration_iff _)
  rw [h₁]
  change cofibrations B (e.functor.map (initial.to X)) ↔ _
  rw [← cofibration_iff]
  exact (isCofibrant_iff_of_isInitial (e.functor.map (initial.to X))
    (IsInitial.isInitialObj e.functor _ initialIsInitial)).symm

theorem isFibrant_transportedModel_iff (e : A ≌ B) (X : A) :
    (letI := transportedModel e; IsFibrant X) ↔ IsFibrant (e.functor.obj X) := by
  let := transportedModel e
  have h₁ : IsFibrant X ↔ fibrations _ (terminal.from X) :=
    (isFibrant_iff _).trans (fibration_iff _)
  rw [h₁]
  change fibrations B (e.functor.map (terminal.from X)) ↔ _
  rw [← fibration_iff]
  exact (isFibrant_iff_of_isTerminal (e.functor.map (terminal.from X))
    (IsTerminal.isTerminalObj e.functor _ terminalIsTerminal)).symm

end Transport

section FullNerve

variable {T : Type (u + 1)} [EnrichedCategory SSet.{u} T]

/-- The full subcategory inclusion for an implication of predicates. -/
def fullSubcategoryMap {P Q : T → Prop} (h : ∀ x, P x → Q x) :
    EnrichedFunctor SSet.{u} (SplitUniverseQuillen.FullSubcategory P)
      (SplitUniverseQuillen.FullSubcategory Q) where
  obj x := ⟨x.val, h _ x.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x.val y.val z.val ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x.val y.val z.val
    simp

/-- Full subcategories on equivalent predicates have isomorphic coherent nerves. -/
def fullSubcategoryNerveIso {P Q : T → Prop} (h : ∀ x, P x ↔ Q x) :
    SimplicialNerve (ForgetEnrichment SSet.{u} (SplitUniverseQuillen.FullSubcategory P)) ≅
      SimplicialNerve (ForgetEnrichment SSet.{u} (SplitUniverseQuillen.FullSubcategory Q)) where
  hom := ModelStructureChange.enrichedNerveMap (fullSubcategoryMap fun x ↦ (h x).1)
  inv := ModelStructureChange.enrichedNerveMap (fullSubcategoryMap fun x ↦ (h x).2)
  hom_inv_id := by
    ext _ s
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
      (Category.comp_id _).trans ((Category.comp_id _).trans (Category.comp_id _))
  inv_hom_id := by
    ext _ s
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
      (Category.comp_id _).trans ((Category.comp_id _).trans (Category.comp_id _))

end FullNerve

theorem fullInclusionNerve_refl {B : Type (u + 1)} [Category.{u} B] [EnrichedOrdinaryCategory SSet.{u} B]
    (P : ObjectProperty B) : fullInclusionNerve (le_refl P) = 𝟙 _ := by
  ext _ s
  exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
    (Category.comp_id _).trans (Category.comp_id _)


section ModelComparison

variable {D : Type*} [Category D]

theorem isFibrant_iff_of_fibrations_eq (M I : ModelCategory D)
    (h : (letI := M; fibrations D) = (letI := I; fibrations D)) (X : D) :
    (letI := M; IsFibrant X) ↔ (letI := I; IsFibrant X) := by
  have hM : (letI := M; IsFibrant X) ↔ (letI := M; fibrations D (Limits.terminal.from X)) := by
    let := M; exact fibration_iff _
  have hI : (letI := I; IsFibrant X) ↔ (letI := I; fibrations D (Limits.terminal.from X)) := by
    let := I; exact fibration_iff _
  rw [hM, hI, h]

theorem cofibrations_eq_of_fibrations_eq (M I : ModelCategory D)
    (hf : (letI := M; fibrations D) = (letI := I; fibrations D))
    (hw : (letI := M; weakEquivalences D) = (letI := I; weakEquivalences D)) :
    (letI := M; cofibrations D) = (letI := I; cofibrations D) := by
  have hM : (letI := M; cofibrations D) = (letI := M; trivialFibrations D).llp := by
    let := M; exact (trivialFibrations_llp D).symm
  have hI : (letI := I; cofibrations D) = (letI := I; trivialFibrations D).llp := by
    let := I; exact (trivialFibrations_llp D).symm
  rw [hM, hI]
  change ((letI := M; fibrations D) ⊓ (letI := M; weakEquivalences D)).llp =
    ((letI := I; fibrations D) ⊓ (letI := I; weakEquivalences D)).llp
  rw [hf, hw]

end ModelComparison

section Generic

variable {J : Type u} [SmallCategory J] {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]

theorem projectiveCofibrations_le_injectiveCofibrations' [HasProducts.{u} A] :
    projectiveCofibrations J A ≤ injectiveCofibrations J A := by
  intro F G f hf
  apply (injectiveCofibrations_iff f).2
  intro j
  apply (cofibration_iff _).2
  rw [← trivialFibrations_llp]
  intro X Y p hp
  apply ((evaluationAdjunctionLeft A j).hasLiftingProperty_iff f p).2
  apply hf
  rw [show projectiveFibrations J A ⊓ diagramWeakEquivalences J A =
      (trivialFibrations A).functorCategory J by
    ext X Y q
    exact forall_and.symm]
  intro k
  rw [← cofibrations_rlp]
  intro U V i hi
  change HasLiftingProperty i (Limits.Pi.lift (fun g : k ⟶ j ↦ Limits.Pi.π _ g ≫ p))
  have hProduct : Limits.Pi.lift (fun g : k ⟶ j ↦ Limits.Pi.π _ g ≫ p) =
      Limits.Pi.map (fun _ : k ⟶ j ↦ p) := by
    apply Limits.Pi.hom_ext
    intro g
    simp
  rw [hProduct]
  let : ∀ _ : k ⟶ j, HasLiftingProperty i p :=
    fun _ ↦ hasLiftingProperty_of_wfs _ _ hi hp
  infer_instance

end Generic


variable (C : Type u) [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment

/-- The underlying categories of the two enrichments are equivalent. -/
def presheafStrictForgetEquiv : ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) ≌
    ForgetEnrichment SSet.{u} (EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}) :=
  CategoryTheory.Equivalence.mk (presheafToStrict C).forget (strictToPresheaf C).forget
    ((EnrichedFunctor.forgetId _ _).symm ≪≫
      eqToIso (congrArg EnrichedFunctor.forget (presheafToStrict_comp_strictToPresheaf C)).symm ≪≫
      EnrichedFunctor.forgetComp _ _)
    ((EnrichedFunctor.forgetComp _ _).symm ≪≫
      eqToIso (congrArg EnrichedFunctor.forget (strictToPresheaf_comp_presheafToStrict C)) ≪≫
      EnrichedFunctor.forgetId _ _)

/-- Simplicial presheaves are equivalent to strict diagrams on `presheafIndex C`. -/
def presheafStrictEquiv : (Cᵒᵖ ⥤ SSet.{u}) ≌ EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u} :=
  CategoryTheory.Equivalence.trans (CategoryTheory.Equivalence.trans
    (ForgetEnrichment.equiv SSet.{u} (D := Cᵒᵖ ⥤ SSet.{u})).symm (presheafStrictForgetEquiv C))
    (ForgetEnrichment.equiv SSet.{u} (D := EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}))

theorem presheafStrictEquiv_obj (F : Cᵒᵖ ⥤ SSet.{u}) :
    (presheafStrictEquiv C).functor.obj F = (presheafToStrict C).obj F := rfl

theorem component_presheafStrictEquiv_map {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) (c : presheafIndex C) :
    component ((presheafStrictEquiv C).functor.map f) c = f.app c := by
  refine (component_presheafToStrict_forget_map _ c).trans ?_
  change (((ForgetEnrichment.equiv SSet.{u}).counitIso.hom.app F ≫ f ≫
    (ForgetEnrichment.equiv SSet.{u}).counitIso.inv.app G)).app c = _
  simp only [ForgetEnrichment.equiv_counitIso, NatIso.ofComponents_hom_app,
    NatIso.ofComponents_inv_app, Iso.refl_hom, Iso.refl_inv, NatTrans.comp_app]
  exact (Category.id_comp _).trans (Category.comp_id _)


/-- The projective model on strict diagrams, transported to simplicial presheaves. -/
@[instance_reducible]
def strictProjectiveModel : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) :=
  letI := (presheafProjectiveModel C).model
  transportedModel (presheafStrictEquiv C)

theorem strictProjectiveModel_fibrations :
    (letI := strictProjectiveModel C; fibrations (Cᵒᵖ ⥤ SSet.{u})) =
      (letI := projectiveKanQuillenModelCategory Cᵒᵖ; fibrations (Cᵒᵖ ⥤ SSet.{u})) := by
  ext F G f
  let := (presheafProjectiveModel C).model
  rw [projectiveKanQuillenModelCategory_fibrations]
  change fibrations _ ((presheafStrictEquiv C).functor.map f) ↔ projectiveFibrations Cᵒᵖ SSet.{u} f
  rw [(presheafProjectiveModel C).fibrations_eq]
  change (∀ c, fibrations SSet.{u} (component ((presheafStrictEquiv C).functor.map f) c)) ↔
    ∀ c, fibrations SSet.{u} (f.app c)
  simp only [component_presheafStrictEquiv_map]
  exact Iff.rfl

theorem strictProjectiveModel_weakEquivalences :
    (letI := strictProjectiveModel C; weakEquivalences (Cᵒᵖ ⥤ SSet.{u})) =
      (letI := projectiveKanQuillenModelCategory Cᵒᵖ; weakEquivalences (Cᵒᵖ ⥤ SSet.{u})) := by
  ext F G f
  let := (presheafProjectiveModel C).model
  rw [projectiveKanQuillenModelCategory_weakEquivalences]
  change weakEquivalences _ ((presheafStrictEquiv C).functor.map f) ↔
    diagramWeakEquivalences Cᵒᵖ SSet.{u} f
  rw [(presheafProjectiveModel C).weakEquivalences_eq]
  change (∀ c, weakEquivalences SSet.{u} (component ((presheafStrictEquiv C).functor.map f) c)) ↔
    ∀ c, weakEquivalences SSet.{u} (f.app c)
  simp only [component_presheafStrictEquiv_map]
  exact Iff.rfl

theorem isCofibrant_projective_iff (F : Cᵒᵖ ⥤ SSet.{u}) :
    (letI := projectiveKanQuillenModelCategory Cᵒᵖ; IsCofibrant F) ↔
      (letI := (presheafProjectiveModel C).model; IsCofibrant ((presheafToStrict C).obj F)) := by
  let := (presheafProjectiveModel C).model
  refine (isCofibrant_iff_of_cofibrations_eq _ (strictProjectiveModel C)
    (cofibrations_eq_of_fibrations_eq _ _ (strictProjectiveModel_fibrations C).symm
      (strictProjectiveModel_weakEquivalences C).symm) F).trans ?_
  exact isCofibrant_transportedModel_iff (presheafStrictEquiv C) F

theorem isFibrant_projective_iff (F : Cᵒᵖ ⥤ SSet.{u}) :
    (letI := projectiveKanQuillenModelCategory Cᵒᵖ; IsFibrant F) ↔
      (letI := (presheafProjectiveModel C).model; IsFibrant ((presheafToStrict C).obj F)) := by
  let := (presheafProjectiveModel C).model
  refine (isFibrant_iff_of_fibrations_eq _ (strictProjectiveModel C)
    (strictProjectiveModel_fibrations C).symm F).trans ?_
  exact isFibrant_transportedModel_iff (presheafStrictEquiv C) F

/-- The projective model on the underlying category of `Dg`. -/
@[instance_reducible]
def presheafFirstModel : ModelCategory (ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u})) :=
  letI := projectiveKanQuillenModelCategory Cᵒᵖ
  underlyingModel (Cᵒᵖ ⥤ SSet.{u})

/-- The model `I` on the underlying category of `Dg`. -/
@[instance_reducible]
def presheafSecondModel (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u})) :
    ModelCategory (ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u})) :=
  letI := I
  underlyingModel (Cᵒᵖ ⥤ SSet.{u})

theorem bifibrant_first_iff (F : Cᵒᵖ ⥤ SSet.{u}) :
    (letI := presheafFirstModel C; SplitUniverseQuillen.Bifibrant (Cᵒᵖ ⥤ SSet.{u}) F) ↔
      (letI := (presheafProjectiveModel C).model;
        bifibrantDiagrams (presheafIndex C) (⊤ : ObjectProperty SSet.{u}) ((presheafToStrict C).obj F)) := by
  let := projectiveKanQuillenModelCategory Cᵒᵖ
  exact (and_congr
    ((underlyingModel_isCofibrant_iff (B := Cᵒᵖ ⥤ SSet.{u}) F).trans (isCofibrant_projective_iff C F))
    ((underlyingModel_isFibrant_iff (B := Cᵒᵖ ⥤ SSet.{u}) F).trans (isFibrant_projective_iff C F))).trans
      ⟨fun h ↦ ⟨fun _ ↦ trivial, h⟩, fun h ↦ h.2⟩

theorem bifibrant_second_iff (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u})) (F : Cᵒᵖ ⥤ SSet.{u}) :
    BifibrantFor I F ↔ (letI := presheafSecondModel C I;
      SplitUniverseQuillen.Bifibrant (ModelStructureChange.WithModel (Cᵒᵖ ⥤ SSet.{u})
        (presheafSecondModel C I)) F) := by
  let := I
  exact (and_congr (underlyingModel_isCofibrant_iff (B := Cᵒᵖ ⥤ SSet.{u}) F)
    (underlyingModel_isFibrant_iff (B := Cᵒᵖ ⥤ SSet.{u}) F)).symm


section Change

variable (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})

include hIcof in
theorem projective_cofibrations_le :
    (letI := projectiveKanQuillenModelCategory Cᵒᵖ; cofibrations (Cᵒᵖ ⥤ SSet.{u})) ≤
      (letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u})) := by
  rw [hIcof, projectiveKanQuillenModelCategory_cofibrations]
  exact projectiveCofibrations_le_injectiveCofibrations' (J := Cᵒᵖ) (A := SSet.{u})

include hIw in
theorem projective_weakEquivalences_eq :
    (letI := projectiveKanQuillenModelCategory Cᵒᵖ; weakEquivalences (Cᵒᵖ ⥤ SSet.{u})) =
      (letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u})) := by
  rw [hIw, projectiveKanQuillenModelCategory_weakEquivalences]

include hIcof hIw in
theorem isFibrant_projective_of_injective (F : Cᵒᵖ ⥤ SSet.{u}) (hF : letI := I; IsFibrant F) :
    letI := projectiveKanQuillenModelCategory Cᵒᵖ; IsFibrant F := by
  refine isFibrant_of_trivialCofibrations_le I (projectiveKanQuillenModelCategory Cᵒᵖ) ?_ F hF
  intro X Y f hf
  exact ⟨projective_cofibrations_le C I hIcof _ hf.1,
    (congrFun (congrFun (congrFun (projective_weakEquivalences_eq C I hIw) X) Y) f).mp hf.2⟩

theorem kan_of_isFibrant_projective (F : Cᵒᵖ ⥤ SSet.{u})
    (h : letI := projectiveKanQuillenModelCategory Cᵒᵖ; IsFibrant F) :
    objectwiseKan C ((presheafToStrict C).obj F) := by
  let := projectiveKanQuillenModelCategory Cᵒᵖ
  intro X
  refine (congrFun bifibrantObjects_top_eq _).mpr ?_
  have h' := (fibration_iff _).1 ((isFibrant_iff _).1 h)
  rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp] at h'
  let e := (evaluation Cᵒᵖ SSet.{u}).obj X
  have hT : IsTerminal ((⊤_ (Cᵒᵖ ⥤ SSet.{u})).obj X) := terminalIsTerminal.isTerminalObj e
  exact ((modelCategoryQuillen.fibration_iff ((terminal.from F).app X)).symm.trans
    (isFibrant_iff_of_isTerminal _ hT).symm).1 (h' X)

theorem presheafFirst_isSimplicial :
    letI := presheafFirstModel C; IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u})) := by
  let := projectiveKanQuillenModelCategory Cᵒᵖ
  exact underlying_isSimplicialModelCategory (projective_isSimplicialModelCategory Cᵒᵖ)

include hIcof hIw in
theorem presheafSecond_isSimplicial :
    letI := presheafSecondModel C I; IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u})) := by
  let := I
  exact underlying_isSimplicialModelCategory
    ⟨diagramSimplicialTensorCotensor Cᵒᵖ, isModelCompatible_injective I hIcof hIw⟩

include hIcof in
theorem presheafFirst_cofibrations_le :
    (letI := presheafFirstModel C; cofibrations (ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u}))) ≤
      (letI := presheafSecondModel C I; cofibrations (ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u}))) :=
  fun _ _ _ hf ↦ projective_cofibrations_le C I hIcof _ hf

include hIw in
theorem presheafFirst_weakEquivalences_eq :
    (letI := presheafFirstModel C; weakEquivalences (ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u}))) =
      (letI := presheafSecondModel C I; weakEquivalences (ForgetEnrichment SSet.{u} (Cᵒᵖ ⥤ SSet.{u}))) := by
  ext X Y f
  exact iff_of_eq (congrFun (congrFun (congrFun (projective_weakEquivalences_eq C I hIw) _) _) _)


theorem simplicialNerveEdgeHom_comp' {E E' : Type (u + 1)} [EnrichedCategory SSet.{u} E]
    [EnrichedCategory SSet.{u} E'] (P : EnrichedFunctor SSet.{u} E' E)
    (s : (SimplicialNerve (ForgetEnrichment SSet.{u} E')) _⦋1⦌) :
    simplicialNerveEdgeHom (C := ForgetEnrichment SSet.{u} E) (EnrichedFunctor.comp SSet.{u} s P) =
      P.forget.map (simplicialNerveEdgeHom (C := ForgetEnrichment SSet.{u} E') s) := by
  apply (eHomEquiv SSet.{u} (C := ForgetEnrichment SSet.{u} E)).injective
  refine (eHomEquiv_thickeningFunctorHom (C := ForgetEnrichment SSet.{u} E) _ _).trans ?_
  exact (Category.assoc (obj := SSet.{u}) _ _ _).symm.trans (congrArg (· ≫ P.map _ _)
    (eHomEquiv_thickeningFunctorHom (C := ForgetEnrichment SSet.{u} E') s thickenedIntervalPath).symm)

theorem strictEdgeComponent_eq (α : (enrichedNerve (objectwiseKan C).FullSubcategory) _⦋1⦌)
    (X : presheafIndex C) :
    strictEdgeComponent C α X = component ((eHomEquiv SSet.{u}
      (C := EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u})).symm
        (ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom α))) X := by
  apply (eHomEquiv SSet.{u} (C := SSet.{u})).injective
  rw [← diagram_eHomEquiv_π]
  refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).symm)
  exact congrArg (_ ≫ ·) (diagramHomIso_hom_app _ _ X)

include hIcof hIw in
/-- The objects bifibrant for either model are objectwise Kan. -/
theorem kan_of_either (F : Cᵒᵖ ⥤ SSet.{u})
    (hF : (letI := presheafFirstModel C; SplitUniverseQuillen.Bifibrant (Cᵒᵖ ⥤ SSet.{u}) F) ∨
      (letI := presheafSecondModel C I; SplitUniverseQuillen.Bifibrant
        (ModelStructureChange.WithModel (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)) F)) :
    objectwiseKan C ((presheafToStrict C).obj F) := by
  rcases hF with h | h
  · apply kan_of_isFibrant_projective
    let := projectiveKanQuillenModelCategory Cᵒᵖ
    exact (underlyingModel_isFibrant_iff (B := Cᵒᵖ ⥤ SSet.{u}) F).1 h.2
  · exact kan_of_isFibrant_projective C F
      (isFibrant_projective_of_injective C I hIcof hIw F ((bifibrant_second_iff C I F).2 h).2)

/-- Simplicial presheaves whose values are Kan complexes. -/
abbrev kanPresheaf (F : Cᵒᵖ ⥤ SSet.{u}) : Prop := objectwiseKan C ((presheafToStrict C).obj F)

include hIcof hIw in
/-- The objects bifibrant for either model, as objectwise Kan strict diagrams. -/
def eitherToKan :
    letI := presheafFirstModel C
    EnrichedFunctor SSet.{u}
      (ModelStructureChange.EitherBifibrant (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I))
      (objectwiseKan C).FullSubcategory :=
  letI := presheafFirstModel C
  (fullSubcategoryMap (T := Cᵒᵖ ⥤ SSet.{u}) (fun F hF ↦ kan_of_either C I hIcof hIw F hF)).comp
    SSet.{u} (presheafToStrictFull C (kanPresheaf C) (objectwiseKan C) (fun _ ↦ Iff.rfl))

include hIcof hIw in
/-- The map `Φ` of HTT Remark 4.2.4.5 for the projective and injective structures. -/
def presheafEitherComparison :
    letI := presheafFirstModel C
    SplitUniverseQuillen.ObjectPresentation.nerve
      (ModelStructureChange.EitherBifibrant (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)) ⟶
      presheaves (nerve C) :=
  letI := presheafFirstModel C
  (ModelStructureChange.enrichedNerveMap (eitherToKan C I hIcof hIw) ≫ objectwiseRestriction C) ≫
    (projectivePresheafTargetIso C).hom

private theorem weakEquivalence_map_of_eqToHom_comp_eqToHom
    {E D : Type*} [Category E] [Category D] [CategoryWithWeakEquivalences D] (F : E ⥤ D)
    {A A' B B' : E} (hA : A = A') (hB : B' = B) (f : A' ⟶ B')
    (hf : WeakEquivalence (F.map (eqToHom hA ≫ f ≫ eqToHom hB))) :
    WeakEquivalence (F.map f) := by
  subst hA hB
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hf

include hIcof hIw in
/-- The comparison map `Φ` on objects bifibrant for either structure inverts weak equivalences. -/
theorem presheafEitherComparison_inverts :
    letI := presheafFirstModel C
    ModelStructureChange.InvertsWeakEquivalences (presheafEitherComparison C I hIcof hIw) := by
  let := presheafFirstModel C
  intro x y e hw
  have hw' : WeakEquivalence ((ModelStructureChange.eitherInclusion (Cᵒᵖ ⥤ SSet.{u})
      (presheafSecondModel C I)).forget.map (simplicialNerveEdgeHom e.edge)) :=
    weakEquivalence_map_of_eqToHom_comp_eqToHom _ _ _ _ hw
  have hobj : ∀ X : presheafIndex C,
      simplicialGeometricWeakEquivalences
        (((ForgetEnrichment.equiv SSet.{u} (D := Cᵒᵖ ⥤ SSet.{u})).functor.map
          ((ModelStructureChange.eitherInclusion (Cᵒᵖ ⥤ SSet.{u})
            (presheafSecondModel C I)).forget.map (simplicialNerveEdgeHom e.edge))).app X) := by
    intro X
    have h1 : (letI := projectiveKanQuillenModelCategory Cᵒᵖ;
        weakEquivalences (Cᵒᵖ ⥤ SSet.{u})
          ((ForgetEnrichment.equiv SSet.{u} (D := Cᵒᵖ ⥤ SSet.{u})).functor.map
            ((ModelStructureChange.eitherInclusion (Cᵒᵖ ⥤ SSet.{u})
              (presheafSecondModel C I)).forget.map (simplicialNerveEdgeHom e.edge)))) :=
      (weakEquivalence_iff ((ModelStructureChange.eitherInclusion (Cᵒᵖ ⥤ SSet.{u})
        (presheafSecondModel C I)).forget.map (simplicialNerveEdgeHom e.edge))).1 hw'
    rw [projectiveKanQuillenModelCategory_weakEquivalences, diagramWeakEquivalences_iff] at h1
    exact (weakEquivalence_iff _).1 (h1 X)
  let a : (Δ[1] : SSet.{u + 1}) ⟶ enrichedNerve (objectwiseKan C).FullSubcategory :=
    SSet.yonedaEquiv.symm e.edge ≫
      ModelStructureChange.enrichedNerveMap (eitherToKan C I hIcof hIw)
  have ha : IsEquivalenceEdge (a ≫ objectwiseRestriction C) := by
    apply isEquivalenceEdge_objectwiseRestriction
    intro X
    have hya : SSet.yonedaEquiv a = e.edge.comp SSet.{u} (eitherToKan C I hIcof hIw) := by
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ _) = _
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have htr : ∀ s₁ s₂ : (enrichedNerve (objectwiseKan C).FullSubcategory) _⦋1⦌, s₁ = s₂ →
        simplicialGeometricWeakEquivalences (strictEdgeComponent C s₂ X) →
        simplicialGeometricWeakEquivalences (strictEdgeComponent C s₁ X) := by
      rintro _ _ rfl h; exact h
    refine htr _ _ hya ?_
    have hcomp : strictEdgeComponent C (e.edge.comp SSet.{u} (eitherToKan C I hIcof hIw)) X =
        ((ForgetEnrichment.equiv SSet.{u} (D := Cᵒᵖ ⥤ SSet.{u})).functor.map
          ((ModelStructureChange.eitherInclusion (Cᵒᵖ ⥤ SSet.{u})
            (presheafSecondModel C I)).forget.map (simplicialNerveEdgeHom e.edge))).app X := by
      rw [strictEdgeComponent_eq, simplicialNerveEdgeHom_comp']
      have hf : ForgetEnrichment.homTo SSet.{u}
            ((eitherToKan C I hIcof hIw).forget.map (simplicialNerveEdgeHom e.edge)) =
          ForgetEnrichment.homTo SSet.{u}
            ((presheafToStrict C).forget.map
              ((ModelStructureChange.eitherInclusion (Cᵒᵖ ⥤ SSet.{u})
                (presheafSecondModel C I)).forget.map (simplicialNerveEdgeHom e.edge))) := by
        change (ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom e.edge) ≫
            (𝟙 _ ≫ (presheafToStrict C).map _ _) ≫ 𝟙 _) =
          (ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom e.edge) ≫ 𝟙 _) ≫
            (presheafToStrict C).map _ _
        simp only [Category.id_comp, Category.comp_id]
      exact (congrArg (fun k ↦ component ((eHomEquiv SSet.{u}).symm k) X) hf).trans
        (component_presheafToStrict_forget_map _ X)
    rw [hcomp]
    exact hobj X
  have hpres : IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge ≫
      presheafEitherComparison C I hIcof hIw) := by
    have heq : SSet.yonedaEquiv.symm e.edge ≫ presheafEitherComparison C I hIcof hIw =
        (a ≫ objectwiseRestriction C) ≫ (projectivePresheafTargetIso C).hom := by
      simp only [a, presheafEitherComparison, Category.assoc]
    rw [heq]
    exact isEquivalenceEdge_comp _ _ ha
  exact isIso_homMk_of_edge_eq _ (e.map (presheafEitherComparison C I hIcof hIw))
    (by rw [Edge.map_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl) hpres

include hIcof hIw in
/-- Restricting `presheafEitherComparison` to the projectively bifibrant objects recovers
`projectivePresheafComparison` through `presheafStrictNerveIso`. -/
theorem presheafEitherComparison_first_eq :
    letI := presheafFirstModel C
    ModelStructureChange.enrichedNerveMap
        (ModelStructureChange.firstInclusion (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)) ≫
        presheafEitherComparison C I hIcof hIw =
      (presheafStrictNerveIso C _ _ (bifibrant_first_iff C)).hom ≫
        projectivePresheafComparison C (presheafProjectiveModel C) := by
  let := presheafFirstModel C
  let M := presheafProjectiveModel C
  have hle : (letI := M.model;
      bifibrantDiagrams (presheafIndex C) (⊤ : ObjectProperty SSet.{u})) ≤ objectwiseKan C := by
    let := M.model
    intro F hF X
    exact ⟨trivial, ProjectiveModel.bifibrant_evaluation (presheafIndex C)
      simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M F hF.2.1 hF.2.2 X⟩
  have hnerve : ModelStructureChange.enrichedNerveMap
        (ModelStructureChange.firstInclusion (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)) ≫
      ModelStructureChange.enrichedNerveMap (eitherToKan C I hIcof hIw) =
      (presheafStrictNerveIso C _ _ (bifibrant_first_iff C)).hom ≫
        fullInclusionNerve hle := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
    change ((s.map x y ≫ 𝟙 _) ≫ (𝟙 _ ≫ (presheafToStrict C).map _ _) ≫ 𝟙 _) ≫ 𝟙 _ =
      (s.map x y ≫ (presheafToStrict C).map _ _) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  have hres : fullInclusionNerve hle ≫
        objectwiseRestriction C =
      projectiveBifibrantRestriction (presheafIndex C) simplicialEnrichedTensors.{u}
        simplicialEnrichedCotensors.{u} M (⊤ : ObjectProperty SSet.{u})
        (coherentRealizationOrdinaryAugmentation Cᵒᵖ) := by
    let := M.model
    have h := restriction_fullInclusion (presheafIndex C)
      (P := bifibrantDiagrams (presheafIndex C) (⊤ : ObjectProperty SSet.{u}))
      (Q := bifibrantObjects (⊤ : ObjectProperty SSet.{u}))
      (fun F X ↦ ⟨trivial, ProjectiveModel.bifibrant_evaluation (presheafIndex C)
        simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} M F.obj F.property.2.1
        F.property.2.2 X⟩)
      hle (le_refl _) (fun F X ↦ F.property X)
      (coherentRealizationOrdinaryAugmentation Cᵒᵖ)
    rw [fullInclusionNerve_refl, CategoryTheory.Functor.map_id] at h
    exact h.trans (Category.comp_id _)
  dsimp only [presheafEitherComparison, projectivePresheafComparison]
  calc
    _ = ((ModelStructureChange.enrichedNerveMap
          (ModelStructureChange.firstInclusion (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)) ≫
        ModelStructureChange.enrichedNerveMap (eitherToKan C I hIcof hIw)) ≫
        objectwiseRestriction C) ≫ (projectivePresheafTargetIso C).hom := by
      simp only [Category.assoc]
    _ = ((presheafStrictNerveIso C _ _ (bifibrant_first_iff C)).hom ≫
        fullInclusionNerve hle ≫ objectwiseRestriction C) ≫
        (projectivePresheafTargetIso C).hom := by
      rw [hnerve]
      simp only [Category.assoc]
    _ = _ := by
      rw [hres, Category.assoc]

include hIcof hIw in
/-- The comparison `θ : N(A'°) ⟶ P(N(C))` for an injective model structure `I` on
simplicial presheaves. -/
def injectivePresheafComparison : bifibrantNerve I ⟶ presheaves (nerve C) :=
  letI := presheafFirstModel C
  (fullSubcategoryNerveIso (bifibrant_second_iff C I)).hom ≫
    ModelStructureChange.enrichedNerveMap
      (ModelStructureChange.secondInclusion (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)) ≫
    presheafEitherComparison C I hIcof hIw

include hIcof hIw in
/-- **HTT Proposition 4.2.4.4 / Remark 4.2.4.5 for injective simplicial presheaves.**
The comparison `θ : N(A'°) ⟶ P(N(C))` for an injective model structure `I` on `Cᵒᵖ ⥤ SSet` is a
categorical equivalence. -/
theorem injectivePresheafComparison_categoricalEquivalence :
    SSet.categoricalEquivalences (injectivePresheafComparison C I hIcof hIw) := by
  let := presheafFirstModel C
  have h1 : SSet.categoricalEquivalences
      (ModelStructureChange.enrichedNerveMap
        (ModelStructureChange.firstInclusion (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)) ≫
        presheafEitherComparison C I hIcof hIw) := by
    rw [presheafEitherComparison_first_eq C I hIcof hIw]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (projectivePresheafComparison_categoricalEquivalence C (presheafProjectiveModel C))
  have h2 : SSet.categoricalEquivalences
      (ModelStructureChange.enrichedNerveMap
        (ModelStructureChange.secondInclusion (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)) ≫
        presheafEitherComparison C I hIcof hIw) :=
    (ModelStructureChange.categoricalEquivalences_restriction_iff
      (C := Cᵒᵖ ⥤ SSet.{u}) (I := presheafSecondModel C I)
      (presheafFirst_isSimplicial C) (presheafSecond_isSimplicial C I hIcof hIw)
      (presheafFirst_cofibrations_le C I hIcof) (presheafFirst_weakEquivalences_eq C I hIw)
      (presheafEitherComparison C I hIcof hIw)
      (presheafEitherComparison_inverts C I hIcof hIw)).1 h1
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) h2

include hIcof hIw in
/-- The coherent nerve `N(A'°)` of the injective-bifibrant simplicial presheaves is a
quasicategory. -/
theorem bifibrantNerve_quasicategory : (bifibrantNerve I).Quasicategory := by
  have hC : ∀ a b : ForgetEnrichment SSet.{u} (BifibrantSubcategory I),
      (a ⟶[SSet.{u}] b).KanComplex := fun a b ↦ by
    let := I
    have : IsCofibrant (ForgetEnrichment.to SSet.{u} a).val := (ForgetEnrichment.to SSet.{u} a).2.1
    have : IsFibrant (ForgetEnrichment.to SSet.{u} b).val := (ForgetEnrichment.to SSet.{u} b).2.2
    exact IsSimplicialModelCategory.kanComplex_eHom
      ⟨_, isModelCompatible_injective I hIcof hIw⟩ (ForgetEnrichment.to SSet.{u} a).val
      (ForgetEnrichment.to SSet.{u} b).val
  exact @CategoryTheory.SimplicialNerve.quasicategory _ _ _ hC

/-- **HTT Proposition 6.5.2.14 for `N(A°)` with the explicit injective comparison `θ`.**
Discharges `hθ` (via `injectivePresheafComparison_categoricalEquivalence`), `hfib` (via
`isFibrant_local_iff_isLocal_nerve`), the quasicategory hypothesis on `N(A'°)`, and the
`θ`-independent part of `hsieve`. The remaining inputs are `hsieveθ`, `hrestrict`, and `hconn`. -/
theorem exists_categoricalEquivalence_hypercompletion_localModel_injective
    (J : GrothendieckTopology C) (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (hsieveθ : ∀ t ∈ SiteSheaves.coveringSubobjectMaps (nerveTopology J),
      ∃ (c : C) (S : Sieve c), S ∈ J c ∧
        Nonempty (HypercompletePresentation.arrowOf
          (sieveEdge I hIcof hIw S ≫ injectivePresheafComparison C I hIcof hIw) ≅
          HypercompletePresentation.arrowOf t))
    (hrestrict : ∀ x : (bifibrantNerve I) _⦋0⦌,
      (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) x ∈
        (SiteSheaves.sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) →
      (∀ s ∈ localEquivalenceEdges J I,
        Subcomplex.range (s ≫ injectivePresheafComparison C I hIcof hIw) ≤
          SiteSheaves.sheavesOnSite (nerveTopology J) →
          IsEquivalenceEdge (LocalEquivalences.representedEdge x s)) →
      LocalEquivalences.IsLocal (localEquivalenceEdges J I) x)
    (hconn : ∀ (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I)
      (g : (Δ[1] : SSet.{u + 1}) ⟶ (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1})),
      g ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
        s ≫ injectivePresheafComparison C I hIcof hIw →
        (s ∈ localEquivalenceEdges J I ↔ g ∈ infinityConnectiveEdges _)) :
    ∃ F : bifibrantNerve M ⟶
        (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) :
          SSet.{u + 1}),
      F ≫ (hypercompletion _).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
          bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫
            injectivePresheafComparison C I hIcof hIw ∧
        SSet.categoricalEquivalences F := by
  have : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  exact exists_categoricalEquivalence_hypercompletion_localModel_sieve J M I hMcof hMw hIcof hIw
    (injectivePresheafComparison C I hIcof hIw)
    (injectivePresheafComparison_categoricalEquivalence C I hIcof hIw)
    hsieveθ hrestrict hconn

end Change

/-- `Shv(N(C))^∧` is an ∞-topos (HTT Proposition 6.2.2.7 + Lemma 6.5.2.12). -/
theorem isInfinityTopos_hypercompletion_sheavesOnSite (J : GrothendieckTopology C) :
    IsInfinityTopos.{u, u + 1}
      (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) :
        SSet.{u + 1}) := by
  have : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hsh : IsInfinityTopos.{u, u + 1} (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) := by
    rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J)]
    exact isInfinityTopos_siteSheaves (nerveTopology J)
  exact hsh.isInfinityTopos_hypercompletion

/-- `Shv(N(C))^∧` is hypercomplete (HTT Proposition 6.2.2.7 + Lemma 6.5.2.12). -/
theorem hypercompletion_hypercompletion_sheavesOnSite_eq_top (J : GrothendieckTopology C) :
    hypercompletion
        (hypercompletion (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) :
          SSet.{u + 1}) = ⊤ := by
  have : (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hsh : IsInfinityTopos.{u, u + 1} (SiteSheaves.sheavesOnSite (nerveTopology J) : SSet.{u + 1}) := by
    rw [← siteSheaves_eq_sheavesOnSite (nerveTopology J)]
    exact isInfinityTopos_siteSheaves (nerveTopology J)
  exact hsh.hypercompletion_hypercompletion_eq_top

end HigherToposTheory.LocalModelStructure
