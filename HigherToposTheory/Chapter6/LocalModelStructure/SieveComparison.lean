module

public import HigherToposTheory.Chapter6.LocalModelStructure.InjectivePresheafComparison
public import HigherToposTheory.Chapter6.YonedaPointClasses
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter2.TruncatedKanComplexes
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.MonomorphismFactorization
import HigherToposTheory.Chapter6.NToposCechInduction
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveMonomorphisms
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEndpoint
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.YonedaPointClasses
import HigherToposTheory.Chapter6.LocalModelStructure.StrictPresheafComparison
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction

/-!
# Evaluation of the injective comparison `θ` and covering sieve monomorphisms

Discharges the input `hsieveθ` of
`HigherToposTheory.LocalModelStructure.exists_categoricalEquivalence_hypercompletion_localModel_injective`
for [HTT Proposition 6.5.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=688), printed
p. 670: for a covering sieve `S` on `c ∈ C`, the comparison `θ = injectivePresheafComparison`
sends the sieve inclusion `sieveEdge S : χ_S ⟶ χ_c` to a monomorphism in `P(N(C))` representing
the covering-sieve monomorphism of HTT Definition 6.2.2.6.

## Main results

* `kanValue_injectivePresheafComparison_obj`: `θ(x)(c) = (vertexPresheaf I x)(c)`.
* `kanValueMap_injectivePresheafComparison_hom`: `θ(s)(c)` has underlying map
  `(edgePresheafMap I s).app (op c)`.
* `kanRestriction_injectivePresheafComparison_hom`: the restriction of `θ(x)` along `g : d ⟶ c`
  has underlying map `(vertexPresheaf I x).map g.op`.
* `exists_arrowIso_sieveEdge_injectivePresheafComparison`: discharges `hsieveθ`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet MonoidalClosed Opposite
  MonoidalCategory
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.SiteSheaves
open scoped Simplicial SimplicialSelfEnrichment

universe u

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.LocalModelStructure

noncomputable section

variable {C : Type u} [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

/-- The vertex of `nerve C` corresponding to an object `c : C`. -/
abbrev nerveObj (c : C) : (nerve C) _⦋0⦌ :=
  ComposableArrows.mk₀ c

private theorem nerveObj_eq_mk₀ (x : (nerve C) _⦋0⦌) : x = nerveObj (x.obj 0) :=
  ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ hi ↦ by simp at hi)

/-- The edge of `nerve C` corresponding to a morphism `g : d ⟶ c` of `C`. -/
def nerveArrowEdge {d c : C} (g : d ⟶ c) :
    (nerve C).Edge (nerveObj d) (nerveObj c) :=
  Edge.mk (ComposableArrows.mk₁ g)
    (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ hi ↦ by simp at hi))
    (ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ hi ↦ by simp at hi))

/-- The vertex of `bifibrantNerve I` given by an injective-bifibrant presheaf. -/
def bifibrantVertex (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) : (bifibrantNerve I) _⦋0⦌ :=
  (simplicialNerveVertexEquiv _).symm (ForgetEnrichment.of SSet.{u} ⟨F, hF⟩)

theorem vertexPresheaf_bifibrantVertex (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    {F : Cᵒᵖ ⥤ SSet.{u}} (hF : BifibrantFor I F) :
    vertexPresheaf I (bifibrantVertex I hF) = F := by
  unfold vertexPresheaf bifibrantVertex
  rw [Equiv.apply_symm_apply]
  rfl

theorem vertexPresheaf_edgeSource (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I) :
    vertexPresheaf I (edgeSource s) =
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).val := by
  have h1 : edgeSource s = (bifibrantNerve I).δ 1 (SSet.yonedaEquiv s) := (edge_δ_one s).symm
  rw [h1]
  rfl

theorem vertexPresheaf_edgeTarget (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I) :
    vertexPresheaf I (edgeTarget s) =
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).val := by
  have h1 : edgeTarget s = (bifibrantNerve I).δ 0 (SSet.yonedaEquiv s) := (edge_δ_zero s).symm
  rw [h1]
  rfl

section Evaluation

variable (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})

/-- The objectwise-Kan diagram underlying a vertex of `bifibrantNerve I`. -/
private def toObjectwiseKan :
    bifibrantNerve I ⟶ enrichedNerve (objectwiseKan C).FullSubcategory :=
  letI := presheafFirstModel C
  (fullSubcategoryNerveIso (bifibrant_second_iff C I)).hom ≫
    ModelStructureChange.enrichedNerveMap
      (ModelStructureChange.secondInclusion (Cᵒᵖ ⥤ SSet.{u}) (presheafSecondModel C I)) ≫
    ModelStructureChange.enrichedNerveMap (eitherToKan C I hIcof hIw)

private theorem injectivePresheafComparison_eq :
    injectivePresheafComparison C I hIcof hIw =
      (toObjectwiseKan I hIcof hIw ≫ objectwiseRestriction C) ≫
        (projectivePresheafTargetIso C).hom := by
  simp only [injectivePresheafComparison, presheafEitherComparison, toObjectwiseKan, Category.assoc]

private theorem kanBifibrantNerveIso_hom_obj
    (v : (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋0⦌) :
    (spaces.vertexEquiv (kanBifibrantNerveIso.hom.app (op ⦋0⦌) v)).obj =
      (ForgetEnrichment.to SSet.{u} (v.obj ⟨⟨0⟩⟩)).obj := by
  suffices H : ∀ (Q : ObjectProperty SSet.{u}) (hQ : Q = fun X ↦ X.KanComplex)
      (v : (enrichedNerve Q.FullSubcategory) _⦋0⦌),
      (spaces.vertexEquiv ((eqToIso ((congrArg (fun P : ObjectProperty SSet.{u} ↦
        enrichedNerve P.FullSubcategory) hQ).trans (by with_unfolding_all rfl))).hom.app
          (op ⦋0⦌) v)).obj = (ForgetEnrichment.to SSet.{u} (v.obj ⟨⟨0⟩⟩)).obj from
    H _ bifibrantObjects_top_eq v
  intro Q hQ v
  subst hQ
  with_unfolding_all rfl

private theorem kanBifibrantNerveIso_hom_edge_src
    (s : (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋1⦌) :
    (spaces.vertexEquiv (spaces.{u}.δ 1 (kanBifibrantNerveIso.hom.app (op ⦋1⦌) s))).obj =
      (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨0⟩⟩)).obj := by
  rw [← SSet.δ_naturality_apply]
  exact kanBifibrantNerveIso_hom_obj _

private theorem kanBifibrantNerveIso_hom_edge_tgt
    (s : (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋1⦌) :
    (spaces.vertexEquiv (spaces.{u}.δ 0 (kanBifibrantNerveIso.hom.app (op ⦋1⦌) s))).obj =
      (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨1⟩⟩)).obj := by
  rw [← SSet.δ_naturality_apply]
  exact kanBifibrantNerveIso_hom_obj _

private theorem kanBifibrantNerveIso_hom_edge
    (s : (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋1⦌) :
    (spacesHom (Edge.mk' (kanBifibrantNerveIso.hom.app (op ⦋1⦌) s))).hom =
      eqToHom (kanBifibrantNerveIso_hom_edge_src s) ≫ kanEdgeMap s ≫
        eqToHom (kanBifibrantNerveIso_hom_edge_tgt s).symm := by
  suffices H : ∀ (Q : ObjectProperty SSet.{u}) (hQ : Q = fun X ↦ X.KanComplex)
      (s : (enrichedNerve Q.FullSubcategory) _⦋1⦌)
      (h0 : (spaces.vertexEquiv (spaces.{u}.δ 1 ((eqToIso ((congrArg
        (fun P : ObjectProperty SSet.{u} ↦ enrichedNerve P.FullSubcategory) hQ).trans
          (by with_unfolding_all rfl))).hom.app (op ⦋1⦌) s))).obj =
        (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨0⟩⟩)).obj)
      (h1 : (spaces.vertexEquiv (spaces.{u}.δ 0 ((eqToIso ((congrArg
        (fun P : ObjectProperty SSet.{u} ↦ enrichedNerve P.FullSubcategory) hQ).trans
          (by with_unfolding_all rfl))).hom.app (op ⦋1⦌) s))).obj =
        (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨1⟩⟩)).obj),
      (spacesHom (Edge.mk' ((eqToIso ((congrArg (fun P : ObjectProperty SSet.{u} ↦
        enrichedNerve P.FullSubcategory) hQ).trans (by with_unfolding_all rfl))).hom.app
          (op ⦋1⦌) s))).hom =
        eqToHom h0 ≫ kanEdgeMap s ≫ eqToHom h1.symm from
    H _ bifibrantObjects_top_eq s (kanBifibrantNerveIso_hom_edge_src s)
      (kanBifibrantNerveIso_hom_edge_tgt s)
  intro Q hQ s h0 h1
  subst hQ
  with_unfolding_all exact (Category.id_comp _).symm.trans (Category.comp_id _).symm

private theorem spacesHom_eq_of_edge_eq {x y x' y' : spaces.{u} _⦋0⦌}
    (e : spaces.{u}.Edge x y) (e' : spaces.{u}.Edge x' y') (he : e.edge = e'.edge) :
    (spacesHom e).hom =
      eqToHom (congrArg (fun w ↦ (spaces.vertexEquiv w).obj)
        (e.src_eq.symm.trans (he ▸ e'.src_eq))) ≫
      (spacesHom e').hom ≫
      eqToHom (congrArg (fun w ↦ (spaces.vertexEquiv w).obj)
        (e'.tgt_eq.symm.trans (he.symm ▸ e.tgt_eq))) := by
  obtain rfl : x = x' := e.src_eq.symm.trans (he ▸ e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans (he ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext he
  simp

private theorem uncurry_yonedaEquiv_symm_eq {K X : SSet.{u + 1}} (u : ((ihom K).obj X) _⦋0⦌) :
    uncurry (SSet.yonedaEquiv.symm u : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X) =
      CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 1}) ≫
        (functionSpaceVertexEquiv K X).symm u := by
  have h := LocalEquivalences.functionSpaceVertexEquiv_symm_app (𝟙 ((ihom K).obj X)) u
  rw [NatTrans.id_app, types_id_apply, uncurry_id_eq_ev] at h
  rw [h, ← Category.assoc]
  have hfst : CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u + 1}) ≫
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const u) =
      K ◁ (SSet.yonedaEquiv.symm u : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_snd]
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
          (K ⊗ (Δ[0] : SSet.{u + 1})) ⟶ Δ[0]) = CartesianMonoidalCategory.snd K Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [SSet.comp_const, ← hconst, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
      rfl
  rw [hfst, ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id]

private theorem vertexEquiv_functorSimplicialSetIso {K K' X X' : SSet.{u + 1}}
    (i : K ≅ K') (e : X ≅ X') (u : ((ihom K).obj X) _⦋0⦌) :
    (functionSpaceVertexEquiv K' X').symm
        ((functorSimplicialSetIso i e).hom.app (op ⦋0⦌) u) =
      i.inv ≫ (functionSpaceVertexEquiv K X).symm u ≫ e.hom := by
  let u' : ((ihom K').obj X') _⦋0⦌ := (functorSimplicialSetIso i e).hom.app (op ⦋0⦌) u
  have h1 : (SSet.yonedaEquiv.symm u : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X) ≫
      (functorSimplicialSetIso i e).hom = SSet.yonedaEquiv.symm u' := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv u').symm
  have h2 : uncurry ((SSet.yonedaEquiv.symm u : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X) ≫
      (functorSimplicialSetIso i e).hom) =
      CartesianMonoidalCategory.fst K' (Δ[0] : SSet.{u + 1}) ≫
        i.inv ≫ (functionSpaceVertexEquiv K X).symm u ≫ e.hom := by
    change uncurry ((SSet.yonedaEquiv.symm u ≫ ((internalHom.mapIso i.symm.op).app X).hom) ≫
        (ihom K').map e.hom) = _
    rw [uncurry_natural_right, uncurry_natural_left]
    have hpre : uncurry (((internalHom.mapIso i.symm.op).app X).hom) =
        (i.inv ⊗ₘ 𝟙 _) ≫ (ihom.ev K).app X := uncurry_pre i.inv X
    rw [hpre]
    have hsw : (K' ◁ SSet.yonedaEquiv.symm u) ≫ (i.inv ⊗ₘ 𝟙 _) =
        (i.inv ⊗ₘ 𝟙 _) ≫ (K ◁ SSet.yonedaEquiv.symm u) := by
      rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
        Category.comp_id, Category.id_comp]
    rw [← Category.assoc, hsw, Category.assoc, Category.assoc, ← uncurry_id_eq_ev,
      ← uncurry_natural_left_assoc, Category.comp_id, uncurry_yonedaEquiv_symm_eq]
    simp only [← Category.assoc, CartesianMonoidalCategory.tensorHom_fst]
  rw [h1, uncurry_yonedaEquiv_symm_eq] at h2
  have hsec : CartesianMonoidalCategory.lift (𝟙 K') (stdSimplex.isTerminalObj₀.from K') ≫
      CartesianMonoidalCategory.fst K' (Δ[0] : SSet.{u + 1}) = 𝟙 K' :=
    CartesianMonoidalCategory.lift_fst _ _
  have h3 := congrArg
    (CartesianMonoidalCategory.lift (𝟙 K') (stdSimplex.isTerminalObj₀.from K') ≫ ·) h2
  simpa only [← Category.assoc, hsec, Category.id_comp] using h3

private theorem vertexEquiv_objectwiseRestriction_app
    (v : (enrichedNerve (objectwiseKan C).FullSubcategory) _⦋0⦌) {m : SimplexCategoryᵒᵖ}
    (τ : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)).obj m) :
    ((functionSpaceVertexEquiv _ _).symm ((objectwiseRestriction C).app (op ⦋0⦌) v)).app m τ =
      evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤) (fun F X ↦ F.property X)
        ((enrichedNerve (objectwiseKan C).FullSubcategory).map
          (SimplexCategory.const m.unop ⦋0⦌ 0).op v)
        ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app m τ.down) := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)
  let Y := enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory
  let u : ((ihom K).obj Y) _⦋0⦌ := (objectwiseRestriction C).app (op ⦋0⦌) v
  have h1 : SSet.yonedaEquiv.symm v ≫ objectwiseRestriction C =
      (SSet.yonedaEquiv.symm u : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj Y) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv u).symm
  have h2 : CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
      uncurry (SSet.yonedaEquiv.symm v ≫ objectwiseRestriction C) =
      (functionSpaceVertexEquiv K Y).symm u := by
    rw [h1, uncurry_yonedaEquiv_symm_eq, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.id_comp]
  change ((functionSpaceVertexEquiv K Y).symm u).app m τ = _
  rw [← h2]
  change (uncurry (SSet.yonedaEquiv.symm v ≫ objectwiseRestriction C)).app m
    (τ, (stdSimplex.isTerminalObj₀.from K).app m τ) = _
  rw [uncurry_natural_left, objectwiseRestriction, uncurry_restriction]
  have hu : coherentRealizationAdjunction.homEquiv _ _ (coherentRealizationOrdinaryAugmentation Cᵒᵖ) =
      nerveToDiscreteSimplicialNerve Cᵒᵖ := Equiv.apply_symm_apply _ _
  rw [hu]
  rfl

private theorem nerveOpIso_inv_app_nerveObj (c : C) :
    (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv.app (op ⦋0⦌)
      (ULift.up (SSet.opObjEquiv.symm (nerveObj c))) =
      ULift.up (ComposableArrows.mk₀ (op c)) := by
  apply ULift.ext
  change (nerveOpIso C).inv.app (op ⦋0⦌) (opObjEquiv.symm (ComposableArrows.mk₀ c)) =
    ComposableArrows.mk₀ (op c)
  rw [nerveOpIso_inv_app]
  exact ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ hi ↦ by simp at hi)

/-- The underlying simplicial presheaf value of `θ(x)` at `c : C` is literally `(vertexPresheaf I x).obj (op c)`. -/
theorem kanValue_injectivePresheafComparison_obj (x : (bifibrantNerve I) _⦋0⦌) (c : C) :
    (presheaves.kanValue ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) x)
      (nerveObj c)).obj = (vertexPresheaf I x).obj (op c) := by
  unfold presheaves.kanValue presheaves.vertexEquiv
  rw [injectivePresheafComparison_eq]
  change (spaces.vertexEquiv (((functionSpaceVertexEquiv _ _).symm
    ((functorSimplicialSetIso (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C))
      kanBifibrantNerveIso).hom.app (op ⦋0⦌)
      ((objectwiseRestriction C).app (op ⦋0⦌)
        ((toObjectwiseKan I hIcof hIw).app (op ⦋0⦌) x)))).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm (nerveObj c))))).obj = _
  rw [vertexEquiv_functorSimplicialSetIso]
  simp only [NatTrans.comp_app, types_comp_apply, nerveOpIso_inv_app_nerveObj]
  rw [kanBifibrantNerveIso_hom_obj, vertexEquiv_objectwiseRestriction_app]
  rfl

private theorem evalAtVertex_comp_eq {K X Y : SSet.{u + 1}} (f : Y ⟶ (ihom K).obj X)
    (v : K _⦋0⦌) :
    f ≫ evalAtVertex v X = CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Y) ≫ uncurry f := by
  unfold evalAtVertex LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Evaluating an edge `s ≫ θ` at `c : C` gives the component `(edgePresheafMap I s).app (op c)`. -/
theorem kanValueMap_injectivePresheafComparison_hom
    (s : (Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve I) (c : C) :
    (presheaves.kanValueMap (edgeOfMap (s ≫ injectivePresheafComparison C I hIcof hIw))
      (nerveObj c)).hom =
      eqToHom ((kanValue_injectivePresheafComparison_obj I hIcof hIw (edgeSource s) c).trans
        (congrArg (fun P : Cᵒᵖ ⥤ SSet.{u} ↦ P.obj (op c)) (vertexPresheaf_edgeSource I s))) ≫
        (edgePresheafMap I s).app (op c) ≫
        eqToHom ((kanValue_injectivePresheafComparison_obj I hIcof hIw (edgeTarget s) c).trans
          (congrArg (fun P : Cᵒᵖ ⥤ SSet.{u} ↦ P.obj (op c)) (vertexPresheaf_edgeTarget I s))).symm := by
  let θ := injectivePresheafComparison C I hIcof hIw
  let a := s ≫ toObjectwiseKan I hIcof hIw
  let vc : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)) _⦋0⦌ :=
    ULift.up (ComposableArrows.mk₀ (op c))
  have hvc : (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv.app (op ⦋0⦌)
      (printedYonedaEvaluationVertex (nerveObj c)) = vc :=
    nerveOpIso_inv_app_nerveObj c
  have hev : SSet.yonedaEquiv.symm
      ((presheaves.valueEdge (edgeOfMap (s ≫ θ)) (nerveObj c)).edge) =
      (CartesianMonoidalCategory.lift (SSet.const vc) (𝟙 _) ≫
        uncurry (a ≫ objectwiseRestriction C)) ≫ kanBifibrantNerveIso.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change (evalAtVertex (printedYonedaEvaluationVertex (nerveObj c)) spaces.{u}).app
      (op ⦋1⦌) (SSet.yonedaEquiv (s ≫ θ)) = _
    have he1 : SSet.yonedaEquiv ((s ≫ θ) ≫
        evalAtVertex (printedYonedaEvaluationVertex (nerveObj c)) spaces.{u}) =
        (evalAtVertex (printedYonedaEvaluationVertex (nerveObj c)) spaces.{u}).app
          (op ⦋1⦌) (SSet.yonedaEquiv (s ≫ θ)) := SSet.yonedaEquiv_comp _ _
    rw [← he1]
    congr 1
    have hθeq : s ≫ θ = (a ≫ objectwiseRestriction C) ≫ (projectivePresheafTargetIso C).hom := by
      change s ≫ injectivePresheafComparison C I hIcof hIw = _
      rw [injectivePresheafComparison_eq]
      simp only [a, Category.assoc]
    rw [hθeq, evalAtVertex_comp_eq]
    have hproj : uncurry ((a ≫ objectwiseRestriction C) ≫ (projectivePresheafTargetIso C).hom) =
        ((SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv ⊗ₘ 𝟙 _) ≫
          uncurry (a ≫ objectwiseRestriction C) ≫ kanBifibrantNerveIso.hom := by
      let Y := enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory
      change uncurry (((a ≫ objectwiseRestriction C) ≫
          ((internalHom.mapIso (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).symm.op).app Y).hom) ≫
          (ihom _).map kanBifibrantNerveIso.hom) = _
      rw [uncurry_natural_right, uncurry_natural_left]
      have hpre : uncurry (((internalHom.mapIso
          (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).symm.op).app Y).hom) =
          ((SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv ⊗ₘ 𝟙 _) ≫
            (ihom.ev _).app Y := uncurry_pre _ Y
      rw [hpre]
      have hsw : (Opposite.unop (Opposite.op (SSet.uliftFunctor.{u + 1, u}.obj (nerve C).op)) ◁
            (a ≫ objectwiseRestriction C)) ≫
          ((SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv ⊗ₘ
            𝟙 ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve Cᵒᵖ))).obj Y)) =
          ((SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv ⊗ₘ 𝟙 _) ≫
            (SSet.uliftFunctor.{u + 1, u}.obj (nerve Cᵒᵖ) ◁ (a ≫ objectwiseRestriction C)) := by
        rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
        congr 1
      rw [← Category.assoc, hsw, Category.assoc, Category.assoc, ← uncurry_id_eq_ev,
        ← uncurry_natural_left_assoc]
      congr 2
    rw [hproj, ← Category.assoc, ← Category.assoc]
    congr 2
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
      rw [SSet.const_comp, hvc]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]
  rw [objectwiseRestriction_pointwise] at hev
  let evalSimplex := evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
    (fun F X ↦ F.property X) (SSet.yonedaEquiv a)
    ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app (op ⦋1⦌)
      (SSet.yonedaEquiv (SSet.const vc : (Δ[1] : SSet.{u + 1}) ⟶ _)).down)
  have hedge : (presheaves.valueEdge (edgeOfMap (s ≫ θ)) (nerveObj c)).edge =
      kanBifibrantNerveIso.hom.app (op ⦋1⦌) evalSimplex := by
    have := congrArg SSet.yonedaEquiv hev
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
    exact this
  have hsh := spacesHom_eq_of_edge_eq (presheaves.valueEdge (edgeOfMap (s ≫ θ)) (nerveObj c))
    (Edge.mk' (kanBifibrantNerveIso.hom.app (op ⦋1⦌) evalSimplex)) hedge
  rw [presheaves.kanValueMap, hsh, kanBifibrantNerveIso_hom_edge, kanEdgeMap_evaluate]
  have hcomp : strictEdgeComponent C (SSet.yonedaEquiv a) (vc.down.obj 0) =
      (edgePresheafMap I s).app (op c) := by
    let := presheafFirstModel C
    let F : EnrichedFunctor SSet.{u} (BifibrantSubcategory I) (objectwiseKan C).FullSubcategory :=
      (fullSubcategoryMap (fun F ↦ (bifibrant_second_iff C I F).1)).comp SSet.{u}
        ((ModelStructureChange.secondInclusion (Cᵒᵖ ⥤ SSet.{u})
          (presheafSecondModel C I)).comp SSet.{u} (eitherToKan C I hIcof hIw))
    change strictEdgeComponent C ((SSet.yonedaEquiv s).comp SSet.{u} F) (op c) = _
    rw [strictEdgeComponent_eq, simplicialNerveEdgeHom_comp']
    have hmap : ForgetEnrichment.homTo SSet.{u}
        (F.forget.map (simplicialNerveEdgeHom (SSet.yonedaEquiv s))) =
        ForgetEnrichment.homTo SSet.{u} ((presheafToStrict C).forget.map
          (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (edgePresheafMap I s)))) := by
      have hLHS : ForgetEnrichment.homTo SSet.{u}
          (F.forget.map (simplicialNerveEdgeHom (SSet.yonedaEquiv s))) =
          ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom (SSet.yonedaEquiv s)) ≫
            (presheafToStrict C).map (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).val
              (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).val := by
        let x₀ := ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)
        let x₁ := ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)
        have hFmap : F.map x₀ x₁ = (presheafToStrict C).map x₀.val x₁.val := by
          change (𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ (presheafToStrict C).map x₀.val x₁.val) ≫ 𝟙 _) = _
          simp only [Category.id_comp, Category.comp_id]
        exact congrArg (ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom (SSet.yonedaEquiv s)) ≫ ·) hFmap
      have hRHS : ForgetEnrichment.homTo SSet.{u} ((presheafToStrict C).forget.map
          (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} (edgePresheafMap I s)))) =
          ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom (SSet.yonedaEquiv s)) ≫
            (presheafToStrict C).map _ _ := by
        dsimp only [EnrichedFunctor.forget_map, edgePresheafMap]
        rw [Equiv.apply_symm_apply]
        rfl
      exact hLHS.trans hRHS.symm
    refine (congrArg (fun k ↦ component ((eHomEquiv SSet.{u}
      (C := EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u})).symm k) (op c)) hmap).trans ?_
    refine (component_presheafToStrict_forget_map _ (op c)).trans ?_
    exact congrArg (fun f : (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).val ⟶
        (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).val ↦ f.app (op c))
      (Equiv.symm_apply_apply (eHomEquiv SSet.{u} (C := Cᵒᵖ ⥤ SSet.{u})) (edgePresheafMap I s))
  rw [hcomp]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Evaluating a degenerate `1`-simplex at a strict diagram `v` along `g.op` yields the
functorial action of `v` on `g.op`. -/
private theorem kanEdgeMap_evaluate_const
    (v : (enrichedNerve (objectwiseKan C).FullSubcategory) _⦋0⦌) {d c : C} (g : d ⟶ c) :
    kanEdgeMap (evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
      (fun F X ↦ F.property X)
      ((enrichedNerve (objectwiseKan C).FullSubcategory).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v)
      ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app (op ⦋1⦌) (ComposableArrows.mk₁ g.op))) =
      (strictObj C (ForgetEnrichment.to SSet.{u} (v.obj ⟨⟨0⟩⟩)).obj.toEnrichedFunctor).map g.op := by
  let α : (enrichedNerve (objectwiseKan C).FullSubcategory) _⦋1⦌ :=
    (enrichedNerve (objectwiseKan C).FullSubcategory).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v
  let β : (SimplicialNerve (ForgetEnrichment SSet.{u} (presheafIndex C))) _⦋1⦌ :=
    (nerveToDiscreteSimplicialNerve Cᵒᵖ).app (op ⦋1⦌) (ComposableArrows.mk₁ g.op)
  let evalSimplex : (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋1⦌ :=
    evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
      (fun F X ↦ F.property X) α β
  apply (eHomEquiv SSet.{u} (C := SSet.{u})).injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  have h1 : ∀ (B : Type (u + 1)) [EnrichedCategory SSet.{u} B]
      (s : (SimplicialNerve (ForgetEnrichment SSet.{u} B)) _⦋1⦌),
      ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom s) =
        eHomEquiv SSet.{u} thickenedIntervalPath ≫ s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
    fun _ _ s ↦ eHomEquiv_thickeningFunctorHom s _
  refine (h1 _ evalSimplex).trans ?_
  ext n y
  let px := (eHomEquiv SSet.{u} (thickenedIntervalPath.{u})).app n y
  refine (evaluate_map_app (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
    (fun F X ↦ F.property X) α β ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ n px).trans ?_
  let GObj := (ForgetEnrichment.to SSet.{u} (v.obj ⟨⟨0⟩⟩)).obj
  have hv0_aux : ∀ q, (v.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app n q =
      (eId SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}) GObj).app n
        PUnit.unit := fun q ↦ by
    have hmid := v.map_id ⟨⟨0⟩⟩
    have hpt : q = (eId SSet.{u} (C := SimplicialThickening (ULift (Fin 1))) ⟨⟨0⟩⟩).app n
        PUnit.unit := by
      have : Quiver.IsThin (SimplicialThickening.Path (ULift.up (0 : Fin 1)) (ULift.up 0)) :=
        inferInstance
      refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
      apply SimplicialThickening.Path.ext
      ext z
      obtain rfl : z = ULift.up (0 : Fin 1) := ULift.ext (Fin.eq_zero z.down)
      exact ⟨fun _ ↦ ((eId SSet.{u} (C := SimplicialThickening (ULift (Fin 1))) ⟨⟨0⟩⟩).app n
        PUnit.unit |>.obj i).left, fun _ ↦ (q.obj i).left⟩
    rw [hpt]
    exact congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) hmid
  have hv0 : (α.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px =
      (eId SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}) GObj).app n
        PUnit.unit := hv0_aux _
  have hdiag : (diagramEnrichedHomProjection GObj.toEnrichedFunctor GObj.toEnrichedFunctor
      (op c)).app n
      ((eId SSet.{u} (C := EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}) GObj).app n
        PUnit.unit) =
      (eId SSet.{u} (C := SSet.{u}) (GObj.toEnrichedFunctor.obj (op c))).app n PUnit.unit :=
    congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app n PUnit.unit) (diagram_eId_π GObj (op c))
  have hb : (β.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px = g.op := by
    change (ComposableArrows.mk₁ g.op).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = g.op
    rfl
  have hcomp_id : ∀ (A B : SSet.{u}) (b : (EnrichedCategory.Hom (V := SSet.{u}) A B).obj n),
      compAt ((eId SSet.{u} (C := SSet.{u}) A).app n PUnit.unit) b = b :=
    fun A B b ↦ congr($(e_id_comp SSet.{u} A B).app n b)
  rw [hv0, hb]
  change compAt ((diagramEnrichedHomProjection GObj.toEnrichedFunctor GObj.toEnrichedFunctor
      (op c)).app n ((eId SSet.{u} GObj).app n PUnit.unit))
    ((GObj.toEnrichedFunctor.map (op c) (op d)).app n g.op) = _
  rw [hdiag, hcomp_id]
  have hRHS : (eHomEquiv SSet.{u} (C := SSet.{u})
      ((strictObj C GObj.toEnrichedFunctor).map g.op)).app n y =
      Functor.HomObj.ofNatTrans ((strictObj C GObj.toEnrichedFunctor).map g.op) := by
    apply Functor.HomObj.ext; funext k h; rfl
  refine Eq.trans ?_ hRHS.symm
  apply Functor.HomObj.ext; funext k h
  exact strictMap_app C GObj.toEnrichedFunctor g.op k h

/-- Restricting `θ(x)` along `g : d ⟶ c` gives `(vertexPresheaf I x).map g.op`. -/
theorem kanRestriction_injectivePresheafComparison_hom
    (x : (bifibrantNerve I) _⦋0⦌) {d c : C} (g : d ⟶ c) :
    (presheaves.kanRestriction ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) x)
      (nerveArrowEdge g)).hom =
      eqToHom (kanValue_injectivePresheafComparison_obj I hIcof hIw x c) ≫
        (vertexPresheaf I x).map g.op ≫
        eqToHom (kanValue_injectivePresheafComparison_obj I hIcof hIw x d).symm := by
  let θ := injectivePresheafComparison C I hIcof hIw
  let v := (toObjectwiseKan I hIcof hIw).app (op ⦋0⦌) x
  let τ : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)) _⦋1⦌ :=
    ULift.up (ComposableArrows.mk₁ g.op)
  have hτ : (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C)).inv.app (op ⦋1⦌)
      (ULift.up (opEdge (nerveArrowEdge g)).edge) = τ := by
    apply ULift.ext
    change (nerveOpIso C).inv.app (op ⦋1⦌) (opObjEquiv.symm (ComposableArrows.mk₁ g)) =
      ComposableArrows.mk₁ g.op
    rw [nerveOpIso_inv_app]
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
    · fin_cases i <;> rfl
    · have : i = 0 := by omega
      subst this
      simp [reverseNerveChain]
      rfl
  let evalSimplex : (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋1⦌ :=
    evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
      (fun F X ↦ F.property X)
      ((enrichedNerve (objectwiseKan C).FullSubcategory).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v)
      ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app (op ⦋1⦌) τ.down)
  have hedge : (presheaves.restrictionEdge (θ.app (op ⦋0⦌) x) (nerveArrowEdge g)).edge =
      kanBifibrantNerveIso.hom.app (op ⦋1⦌) evalSimplex := by
    change ((functionSpaceVertexEquiv _ _).symm (θ.app (op ⦋0⦌) x)).app (op ⦋1⦌)
      (ULift.up (opEdge (nerveArrowEdge g)).edge) = _
    rw [show θ = (toObjectwiseKan I hIcof hIw ≫ objectwiseRestriction C) ≫
        (projectivePresheafTargetIso C).hom from injectivePresheafComparison_eq I hIcof hIw]
    change ((functionSpaceVertexEquiv _ _).symm
      ((functorSimplicialSetIso (SSet.uliftFunctor.{u + 1, u}.mapIso (nerveOpIso C))
        kanBifibrantNerveIso).hom.app (op ⦋0⦌)
        ((objectwiseRestriction C).app (op ⦋0⦌) v))).app (op ⦋1⦌) _ = _
    rw [vertexEquiv_functorSimplicialSetIso]
    simp only [NatTrans.comp_app, types_comp_apply, hτ]
    rw [vertexEquiv_objectwiseRestriction_app]
  have hkan : kanEdgeMap evalSimplex = (vertexPresheaf I x).map g.op :=
    kanEdgeMap_evaluate_const v g
  have hsh := spacesHom_eq_of_edge_eq
    (presheaves.restrictionEdge (θ.app (op ⦋0⦌) x) (nerveArrowEdge g))
    (Edge.mk' (kanBifibrantNerveIso.hom.app (op ⦋1⦌) evalSimplex)) hedge
  rw [presheaves.kanRestriction, hsh, kanBifibrantNerveIso_hom_edge, hkan]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end Evaluation

/-! ### Representable presheaves under `θ` -/

private def uliftNerveAsSmallIso (C : Type u) [SmallCategory C] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ≅ nerve (AsSmall.{u + 1} C) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun c ↦ c.down ⋙ AsSmall.up.{u, u, u + 1}
      invFun := fun c ↦ ULift.up (c ⋙ AsSmall.down.{u, u, u + 1})
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- For an ordinary category `C`, the mapping space `j(c)(d)` in `P(N(C))` is `0`-truncated. -/
theorem isHomotopyTruncated_zero_kanValue_printedYonedaVertex_nerve (c d : C) :
    IsHomotopyTruncated 0
      (presheaves.kanValue (printedYonedaVertex (nerveObj c)) (nerveObj d)).obj := by
  have hEq : (presheaves.kanValue (printedYonedaVertex (nerveObj c)) (nerveObj d)).obj =
      (printedYonedaObject (nerveObj d) ⟶[SSet.{u}] printedYonedaObject (nerveObj c)) :=
    printedYonedaPresheaf_vertex (nerveObj c) (nerveObj d)
  rw [hEq]
  let : (printedYonedaObject (nerveObj d) ⟶[SSet.{u}] printedYonedaObject (nerveObj c)).KanComplex :=
    rsKan (nerve C) _ _
  rw [← isHomotopyTruncated_ulift_iff _ 0]
  have hOrig := originalCylinderChart_geometric (A := nerve C) (nerveObj d) (nerveObj c)
  have hEnr := enrichedCylinderChart_geometric (A := nerve C) (nerveObj d) (nerveObj c)
  have hA : IsHomotopyTruncated 0
      (rightMappingSpace (C := (SSet.uliftFunctor.{u + 1, u}).obj (nerve C))
        (ULift.up (nerveObj d)) (ULift.up (nerveObj c))) := by
    let : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)).Quasicategory :=
      (quasicategory_ulift_iff (nerve C)).2 inferInstance
    have hmodel : ∃ (D : SSet.{u + 1}) (f : D ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve C)),
        IsNCategory 1 D ∧ SimplicialMap.IsCategoricalEquivalence f :=
      ⟨nerve (AsSmall.{u + 1} C), (uliftNerveAsSmallIso C).inv, isNCategory_one_nerve _,
        SimplicialMap.IsCategoricalEquivalence.of_isIso _⟩
    have h0 : ∀ x y : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) _⦋0⦌,
        IsHomotopyTruncated ((1 : ℤ) - 1) (rightMappingSpace x y) :=
      ((tfae_categoricalEquivalence_isNCategory
        (C := (SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (n := 1) (by norm_num)).out 2 3).1
          hmodel
    simpa only [sub_self] using h0 (ULift.up (nerveObj d)) (ULift.up (nerveObj c))
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence hEnr 0).2
    ((isHomotopyTruncated_iff_of_geometricWeakEquivalence hOrig 0).1 hA)

private theorem counit_obj_nerveObj (a : C) :
    (nerveAdjunction.counit.app (Cat.of C)).toFunctor.obj
      (HomotopyCategory.mk (nerveObj a)) = a := by
  have h := congrArg nerveEquiv (ConcreteCategory.congr_hom
    (congr_app (nerveAdjunction.right_triangle_components (Cat.of C)) (op ⦋0⦌))
    (nerveObj a))
  exact (congrArg (nerveAdjunction.counit.app (Cat.of C)).toFunctor.obj
    (nerveAdjunction_unit_vertex (C := nerve C) (nerveObj a))).symm.trans h

private theorem composableArrows_hom_eq_of_eq {x y : ComposableArrows C 1} (h : x = y) :
    eqToHom (congrArg (fun z : ComposableArrows C 1 ↦ z.left) h).symm ≫ x.hom ≫
      eqToHom (congrArg (fun z : ComposableArrows C 1 ↦ z.right) h) = y.hom := by
  subst h; simp

private theorem nerveAdjunction_unit_obj {S : SSet.{u}} {d : ℕ} (x : S _⦋d⦌) (i : Fin (d + 1)) :
    ((nerveAdjunction.unit.app S).app (op ⦋d⦌) x).obj i =
      SSet.HomotopyCategory.mk (S.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x) := by
  have h := congrArg nerveEquiv
    ((nerveAdjunction.unit.app S).naturality_apply (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x)
  exact h.symm.trans (nerveAdjunction_unit_vertex _)

private theorem subsingleton_hom_homotopyCategory_stdSimplex_one
    (a b : (Δ[1] : SSet.{u}).HomotopyCategory) : Subsingleton (a ⟶ b) := by
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
  congr 1
  apply Edge.ext
  refine SSet.stdSimplex.ext _ _ fun j ↦ ?_
  match j with
  | 0 => exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) (e.src_eq.trans e'.src_eq.symm)
  | 1 => exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) (e.tgt_eq.trans e'.tgt_eq.symm)

private theorem nerveAdjunction_unit_edge {S : SSet.{u}} (s : S _⦋1⦌) :
    (nerveAdjunction.unit.app S).app (op ⦋1⦌) s =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk (Edge.mk' s)) := by
  let ι : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let p : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm s
  have hp : p.app _ ι = s := SSet.yonedaEquiv_symm_app_id s
  have hΔ : (nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) ι =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk (Edge.mk' ι)) := by
    have := subsingleton_hom_homotopyCategory_stdSimplex_one.{u}
    refine ComposableArrows.ext₁ ?_ ?_ (Subsingleton.elim _ _)
    · refine (nerveAdjunction_unit_obj ι 0).trans ?_
      rw [← SimplexCategory.δ_one_eq_const]
      rfl
    · refine (nerveAdjunction_unit_obj ι 1).trans ?_
      rw [← SimplexCategory.δ_zero_eq_const]
      rfl
  have nat : (nerveAdjunction.unit.app S).app (op ⦋1⦌) (p.app _ ι) =
      (nerveMap (SSet.mapHomotopyCategory p)).app (op ⦋1⦌)
        ((nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) ι) :=
    ConcreteCategory.congr_hom (congr_app (nerveAdjunction.unit.naturality p) (op ⦋1⦌)) ι
  rw [hp, hΔ, nerveMap_app_mk₁, SSet.mapHomotopyCategory_map_homMk] at nat
  rw [nat]
  apply ComposableArrows.arrowEquiv.injective
  exact Truncated.HomotopyCategory.congr_arrowMk_homMk ((Edge.mk' ι).map p).toTruncated
    (Edge.mk' s).toTruncated hp

private theorem counit_map_nerveArrowEdge {d c : C} (g : d ⟶ c) :
    eqToHom (counit_obj_nerveObj d).symm ≫
      (nerveAdjunction.counit.app (Cat.of C)).toFunctor.map (homMk (nerveArrowEdge g)) ≫
      eqToHom (counit_obj_nerveObj c) = g := by
  let E := (nerveAdjunction.counit.app (Cat.of C)).toFunctor
  have h2 := ConcreteCategory.congr_hom
    (congr_app (nerveAdjunction.right_triangle_components (Cat.of C)) (op ⦋1⦌))
    (ComposableArrows.mk₁ g : (nerve C) _⦋1⦌)
  change (nerveMap E).app (op ⦋1⦌)
      (((nerveAdjunction.unit.app (nerve C)).app (op ⦋1⦌)) (ComposableArrows.mk₁ g)) =
      ComposableArrows.mk₁ g at h2
  have hunit : ((nerveAdjunction.unit.app (nerve C)).app (op ⦋1⦌)) (ComposableArrows.mk₁ g) =
      ComposableArrows.mk₁ (homMk (nerveArrowEdge g)) := by
    refine (nerveAdjunction_unit_edge (S := nerve C) (ComposableArrows.mk₁ g)).trans ?_
    have hedge : ∀ {x y x' y' : (nerve C) _⦋0⦌} (e : (nerve C).Edge x y)
        (e' : (nerve C).Edge x' y'), e.edge = e'.edge →
        (ComposableArrows.mk₁ (homMk e) : ComposableArrows (nerve C).HomotopyCategory 1) =
          ComposableArrows.mk₁ (homMk e') := by
      intro x y x' y' e e' he
      obtain rfl : x = x' := e.src_eq.symm.trans (he ▸ e'.src_eq)
      obtain rfl : y = y' := e.tgt_eq.symm.trans (he ▸ e'.tgt_eq)
      rw [Edge.ext he]
    exact hedge (Edge.mk' (ComposableArrows.mk₁ g)) (nerveArrowEdge g) rfl
  rw [hunit, nerveMap_app_mk₁] at h2
  have he := CategoryTheory.Functor.congr_hom h2 (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  change E.map (homMk (nerveArrowEdge g)) =
    eqToHom (counit_obj_nerveObj d) ≫ g ≫ eqToHom (counit_obj_nerveObj c).symm at he
  simp [E, he]

/-- The equivalence `Hom_C(d, c) ≃ Hom_{Ho(N(C))}(mk₀ d, mk₀ c)`. -/
private def nerveHomotopyHomEquiv (d c : C) :
    (d ⟶ c) ≃ (HomotopyCategory.mk (nerveObj d) ⟶ HomotopyCategory.mk (nerveObj c)) where
  toFun g := homMk (nerveArrowEdge g)
  invFun f :=
    eqToHom (counit_obj_nerveObj d).symm ≫
      (nerveAdjunction.counit.app (Cat.of C)).toFunctor.map f ≫
      eqToHom (counit_obj_nerveObj c)
  left_inv g := counit_map_nerveArrowEdge g
  right_inv f := by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    have h0 : e.edge.obj 0 = d := congrArg (fun x : ComposableArrows C 0 ↦ x.obj 0) e.src_eq
    have h1 : e.edge.obj 1 = c := congrArg (fun x : ComposableArrows C 0 ↦ x.obj 0) e.tgt_eq
    let g : d ⟶ c := eqToHom h0.symm ≫ e.edge.hom ≫ eqToHom h1
    have he : e = nerveArrowEdge g := by
      apply Edge.ext
      refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ ?_)
      · fin_cases i
        · exact h0
        · exact h1
      · simp at hi
        subst hi
        simp [nerveArrowEdge, g]
    dsimp only
    rw [he, counit_map_nerveArrowEdge]

/-- `π₀.mk` is a bijection on a constant simplicial set. -/
private theorem bijective_π₀_mk_const (A : Type u) :
    Function.Bijective (π₀.mk (X := (SimplicialObject.const (Type u)).obj A)) :=
  (π₀DiscreteKanEquiv A).symm.bijective

/-- A map of `0`-truncated Kan complexes which is bijective on `π₀` is a weak homotopy
equivalence. -/
private theorem simplicialGeometricWeakEquivalences_of_bijective_mapπ₀ {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (hX : IsHomotopyTruncated 0 X) (hY : IsHomotopyTruncated 0 Y)
    {f : X ⟶ Y} (hf : Function.Bijective (mapπ₀ f)) :
    simplicialGeometricWeakEquivalences f := by
  let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory
  have hcX : IsIso (K.map (componentLabel X)) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (isHomotopyTruncated_zero_iff_componentLabel.1 hX)
  have hcY : IsIso (K.map (componentLabel Y)) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (isHomotopyTruncated_zero_iff_componentLabel.1 hY)
  have : IsIso (↾(mapπ₀ f) : π₀ X ⟶ π₀ Y) := (isIso_iff_bijective _).2 hf
  have hg : IsIso (K.map ((Functor.const SimplexCategoryᵒᵖ).map (↾(mapπ₀ f)))) := inferInstance
  have hnat : f ≫ componentLabel Y =
      componentLabel X ≫ (Functor.const SimplexCategoryᵒᵖ).map (↾(mapπ₀ f)) := by
    ext n σ
    change π₀.mk (Y.map (⦋0⦌.const n.unop 0).op (f.app n σ)) =
      mapπ₀ f (π₀.mk (X.map (⦋0⦌.const n.unop 0).op σ))
    rw [mapπ₀_mk]
    exact congrArg π₀.mk (ConcreteCategory.congr_hom (f.naturality (⦋0⦌.const n.unop 0).op) σ).symm
  have hcomp : IsIso (K.map f ≫ K.map (componentLabel Y)) := by
    rw [← Functor.map_comp, hnat, Functor.map_comp]
    infer_instance
  have : IsIso (K.map f) := IsIso.of_isIso_comp_right (K.map f) (K.map (componentLabel Y))
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 this

/-- A map of constant simplicial sets induced by an injection is `(-1)`-truncated. -/
theorem isTruncatedKanMap_neg_one_const_of_injective {A B : Type u} {f : A → B}
    (hf : Function.Injective f) :
    IsTruncatedKanMap (-1) ((SimplicialObject.const (Type u)).map (TypeCat.ofHom f)) := by
  classical
  have : SSet.KanComplex ((SimplicialObject.const (Type u)).obj A) :=
    (discreteKan A).property
  have : SSet.KanComplex ((SimplicialObject.const (Type u)).obj B) :=
    (discreteKan B).property
  rw [isTruncatedKanMap_neg_one_iff_exists_discreteFiber]
  let χFun : B → ULift.{u} Bool := fun b ↦ ULift.up (decide (b ∈ Set.range f))
  let χ : (SimplicialObject.const (Type u)).obj B ⟶ (discreteKan (ULift.{u} Bool)).obj :=
    (SimplicialObject.const (Type u)).map (TypeCat.ofHom χFun)
  have hrange : Subcomplex.range ((SimplicialObject.const (Type u)).map (TypeCat.ofHom f)) ≤
      discreteFiber χ ⟨true⟩ := by
    rintro n _ ⟨a, rfl⟩
    change ULift.up (decide (f a ∈ Set.range f)) = ULift.up true
    simp
  let g : (SimplicialObject.const (Type u)).obj A ⟶ discreteFiber χ ⟨true⟩ :=
    Subcomplex.lift ((SimplicialObject.const (Type u)).map (TypeCat.ofHom f)) hrange
  have hbij (n : SimplexCategoryᵒᵖ) : Function.Bijective (g.app n) := by
    constructor
    · intro a₁ a₂ h
      exact hf (congrArg Subtype.val h)
    · rintro ⟨b, hb⟩
      change ULift.up (decide (b ∈ Set.range f)) = ULift.up true at hb
      have hmem : b ∈ Set.range f := of_decide_eq_true (congrArg ULift.down hb)
      obtain ⟨a, rfl⟩ := hmem
      exact ⟨a, Subtype.ext rfl⟩
  have : ∀ n, IsIso (g.app n) := fun n ↦ (isIso_iff_bijective _).2 (hbij n)
  have : IsIso g := NatIso.isIso_of_isIso_app g
  exact ⟨χ, g, Subcomplex.lift_ι _ _, hasSimplicialHomotopyInverse_of_isIso g⟩

private theorem isTruncatedMorphism_of_edge_eq {X : SSet.{u}} [X.Quasicategory] {k : ℤ}
    {a b a' b' : X _⦋0⦌} {e : X.Edge a b} {e' : X.Edge a' b'} (he : e.edge = e'.edge)
    (h : IsTruncatedMorphism k e) : IsTruncatedMorphism k e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans (he ▸ e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans (he ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext he
  exact h

section SieveComparison

variable (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})

/-- The vertex of `bifibrantNerve I` given by `χ_c`. -/
abbrev representableVertex (c : C) : (bifibrantNerve I) _⦋0⦌ :=
  bifibrantVertex I (bifibrantFor_constantSimplicialPresheaf I hIcof hIw (yoneda.obj c))

theorem kanValue_representable_obj (c d : C) :
    (presheaves.kanValue ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
      (representableVertex I hIcof hIw c)) (nerveObj d)).obj =
      (SimplicialObject.const (Type u)).obj (d ⟶ c) :=
  (kanValue_injectivePresheafComparison_obj I hIcof hIw
    (representableVertex I hIcof hIw c) d).trans
    (congrArg (fun P : Cᵒᵖ ⥤ SSet.{u} ↦ P.obj (op d)) (vertexPresheaf_bifibrantVertex I _))

/-- The equivalence `j(c) ⟶ θ(χ_c)` induced by the identity `𝟙 c ∈ χ_c(c)`. -/
theorem exists_iso_printedYonedaVertex_representable (c : C) :
    ∃ e : (presheaves (nerve C)).Edge (printedYonedaVertex (nerveObj c))
        ((injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
          (representableVertex I hIcof hIw c)),
      IsIso (homMk e) ∧
      presheaves.yonedaClass (homMk e) =
        π₀.mk ((eqToHom (kanValue_representable_obj I hIcof hIw c c).symm).app (op ⦋0⦌) (𝟙 c)) := by
  let yc := (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
    (representableVertex I hIcof hIw c)
  let hObj (d : C) := kanValue_representable_obj I hIcof hIw c d
  let uc : π₀ (presheaves.kanValue yc (nerveObj c)).obj :=
    π₀.mk ((eqToHom (hObj c).symm).app (op ⦋0⦌) (𝟙 c))
  obtain ⟨φ, hφ⟩ := (presheaves.bijective_yonedaClass (nerveObj c) yc).2 uc
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  refine ⟨e, ?_, hφ⟩
  rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
  intro v
  rcases v with ⟨v'⟩
  obtain ⟨d₀, rfl⟩ := SSet.opObjEquiv.symm.surjective v'
  rw [nerveObj_eq_mk₀ d₀]
  let d : C := d₀.obj 0
  have hval : IsIso (homMk (spacesEdgeOfHom (presheaves.kanValueMap e (nerveObj d)))) →
      IsIso (homMk (e.map (evalAtVertex (printedYonedaEvaluationVertex (nerveObj d)) spaces.{u}))) :=
    fun h ↦ isIso_homMk_of_edge_eq _ _ (presheaves.spacesEdgeOfHom_kanValueMap e (nerveObj d)) h
  apply hval
  rw [isIso_homMk_spacesEdgeOfHom_iff]
  have htr1 : IsHomotopyTruncated 0
      (presheaves.kanValue (printedYonedaVertex (nerveObj c)) (nerveObj d)).obj :=
    isHomotopyTruncated_zero_kanValue_printedYonedaVertex_nerve c d
  have htr2 : IsHomotopyTruncated 0 (presheaves.kanValue yc (nerveObj d)).obj := by
    rw [hObj d]
    exact isHomotopyTruncated_zero_const (d ⟶ c)
  apply simplicialGeometricWeakEquivalences_of_bijective_mapπ₀ htr1 htr2
  let α : (d ⟶ c) → π₀ (presheaves.kanValue (printedYonedaVertex (nerveObj c)) (nerveObj d)).obj :=
    fun g ↦ presheaves.yonedaClass (homMk (yonedaEdge (nerveArrowEdge g)))
  have hα : Function.Bijective α := by
    have h1 : Function.Bijective (fun g : d ⟶ c ↦ homMk (nerveArrowEdge g)) :=
      (nerveHomotopyHomEquiv d c).bijective
    have h2 : Function.Bijective (fun f : HomotopyCategory.mk (nerveObj d) ⟶
        HomotopyCategory.mk (nerveObj c) ↦ (printedYonedaHomotopyFunctor (nerve C)).map f) :=
      ((printedYonedaHomotopyFunctor_fullyFaithful (nerve C)).some.homEquiv).bijective
    have h3 : Function.Bijective (presheaves.yonedaClass (C := nerve C) (c := nerveObj d)
        (F := printedYonedaVertex (nerveObj c))) :=
      presheaves.bijective_yonedaClass (nerveObj d) (printedYonedaVertex (nerveObj c))
    exact h3.comp (h2.comp h1)
  let β : (d ⟶ c) → π₀ (presheaves.kanValue yc (nerveObj d)).obj :=
    fun g ↦ π₀.mk ((eqToHom (hObj d).symm).app (op ⦋0⦌) g)
  have hβ : Function.Bijective β := by
    have hcast : ∀ (X : SSet.{u}) (hX : X = (SimplicialObject.const (Type u)).obj (d ⟶ c)),
        Function.Bijective (fun g : d ⟶ c ↦ π₀.mk ((eqToHom hX.symm).app (op ⦋0⦌) g)) := by
      rintro _ rfl
      simpa using bijective_π₀_mk_const (d ⟶ c)
    exact hcast _ (hObj d)
  suffices hcomp : mapπ₀ (presheaves.kanValueMap e (nerveObj d)).hom ∘ α = β by
    have : Function.Bijective (mapπ₀ (presheaves.kanValueMap e (nerveObj d)).hom ∘ α) := by
      rw [hcomp]; exact hβ
    exact (Function.Bijective.of_comp_iff (mapπ₀ (presheaves.kanValueMap e (nerveObj d)).hom)
      hα).1 this
  funext g
  change mapπ₀ (presheaves.kanValueMap e (nerveObj d)).hom
    (presheaves.yonedaClass (homMk (yonedaEdge (nerveArrowEdge g)))) = _
  rw [← presheaves.yonedaClass_comp, presheaves.yonedaClass_yonedaEdge_comp, hφ, mapπ₀_mk]
  change π₀.mk (((presheaves.kanRestriction yc (nerveArrowEdge g)).hom).app (op ⦋0⦌)
    ((eqToHom (hObj c).symm).app (op ⦋0⦌) (𝟙 c))) = _
  rw [kanRestriction_injectivePresheafComparison_hom I hIcof hIw
    (representableVertex I hIcof hIw c) g]
  have hred : ∀ {X Y : SSet.{u}} (hX : X = (SimplicialObject.const (Type u)).obj (c ⟶ c))
      (hY : Y = (SimplicialObject.const (Type u)).obj (d ⟶ c))
      (P : Cᵒᵖ ⥤ SSet.{u}) (hP : P = representableSimplicialPresheaf c),
      ((eqToHom (hX.trans (by rw [hP]; rfl)) ≫ P.map g.op ≫
        eqToHom (hY.trans (by rw [hP]; rfl)).symm).app (op ⦋0⦌)
          ((eqToHom hX.symm).app (op ⦋0⦌) (𝟙 c))) =
        (eqToHom hY.symm).app (op ⦋0⦌) g := by
    rintro _ _ rfl rfl _ rfl
    change g ≫ 𝟙 c = g
    exact Category.comp_id g
  rw [hred (hObj c) (hObj d) (vertexPresheaf I (representableVertex I hIcof hIw c))
    (vertexPresheaf_bifibrantVertex I _)]

/-- `θ(sieveEdge S)` is a monomorphism in `presheaves (nerve C)`. -/
theorem isMonomorphism_sieveEdge_comp_injectivePresheafComparison {c : C} (S : Sieve c) :
    IsMonomorphism (edgeOfMap (sieveEdge I hIcof hIw S ≫
      injectivePresheafComparison C I hIcof hIw)) := by
  let θ := injectivePresheafComparison C I hIcof hIw
  let e := edgeOfMap (sieveEdge I hIcof hIw S ≫ θ)
  change IsTruncatedMorphism (-1) e
  rw [isTruncatedMorphism_functorSpaces_iff_forall (k := -1) (by norm_num)]
  intro v
  rcases v with ⟨v'⟩
  obtain ⟨d₀, rfl⟩ := SSet.opObjEquiv.symm.surjective v'
  rw [nerveObj_eq_mk₀ d₀]
  let d : C := d₀.obj 0
  have hEq : IsTruncatedMorphism (-1)
      (spacesEdgeOfHom (presheaves.kanValueMap e (nerveObj d))) →
      IsTruncatedMorphism (-1)
        (e.map (evalAtVertex (printedYonedaEvaluationVertex (nerveObj d)) spaces.{u})) := fun h ↦
    isTruncatedMorphism_of_edge_eq (presheaves.spacesEdgeOfHom_kanValueMap e (nerveObj d)) h
  apply hEq
  rw [show presheaves.kanValueMap e (nerveObj d) =
      ObjectProperty.homMk (presheaves.kanValueMap e (nerveObj d)).hom from rfl,
    ← spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_spacesEdge_iff]
  rw [kanValueMap_injectivePresheafComparison_hom I hIcof hIw (sieveEdge I hIcof hIw S) d]
  have h1 : IsTruncatedKanMap (-1) ((edgePresheafMap I (sieveEdge I hIcof hIw S)).app (op d)) := by
    have key : ∀ (σ : (bifibrantNerve I) _⦋1⦌), σ = sieveSimplex I hIcof hIw S →
        IsTruncatedKanMap (-1) ((simplexPresheafMap I σ).app (op d)) := by
      rintro _ rfl
      rw [simplexPresheafMap_sieveSimplex]
      have hinj : Function.Injective (S.functorInclusion.app (op d)) := fun _ _ h ↦ Subtype.ext h
      exact isTruncatedKanMap_neg_one_const_of_injective hinj
    exact key _ (Equiv.apply_symm_apply SSet.yonedaEquiv (sieveSimplex I hIcof hIw S))
  have hcomp : ∀ {X Y X' Y' : SSet.{u}} [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
      (hX : X = X') (hY : Y = Y') (f : X' ⟶ Y'),
      IsTruncatedKanMap (-1) f →
      IsTruncatedKanMap (-1) (eqToHom hX ≫ f ≫ eqToHom hY.symm) := by
    rintro _ _ _ _ _ _ _ _ rfl rfl f hf
    simpa using hf
  have hK1 : ((ForgetEnrichment.to SSet.{u}
      ((SSet.yonedaEquiv (sieveEdge I hIcof hIw S)).obj ⟨⟨0⟩⟩)).val.obj (op d)).KanComplex := by
    rw [← vertexPresheaf_edgeSource I (sieveEdge I hIcof hIw S),
      ← kanValue_injectivePresheafComparison_obj I hIcof hIw (edgeSource (sieveEdge I hIcof hIw S)) d]
    exact (presheaves.kanValue _ _).property
  have hK2 : ((ForgetEnrichment.to SSet.{u}
      ((SSet.yonedaEquiv (sieveEdge I hIcof hIw S)).obj ⟨⟨1⟩⟩)).val.obj (op d)).KanComplex := by
    rw [← vertexPresheaf_edgeTarget I (sieveEdge I hIcof hIw S),
      ← kanValue_injectivePresheafComparison_obj I hIcof hIw (edgeTarget (sieveEdge I hIcof hIw S)) d]
    exact (presheaves.kanValue _ _).property
  exact hcomp
    ((kanValue_injectivePresheafComparison_obj I hIcof hIw
      (edgeSource (sieveEdge I hIcof hIw S)) d).trans
      (congrArg (fun P : Cᵒᵖ ⥤ SSet.{u} ↦ P.obj (op d))
        (vertexPresheaf_edgeSource I (sieveEdge I hIcof hIw S))))
    ((kanValue_injectivePresheafComparison_obj I hIcof hIw
      (edgeTarget (sieveEdge I hIcof hIw S)) d).trans
      (congrArg (fun P : Cᵒᵖ ⥤ SSet.{u} ↦ P.obj (op d))
        (vertexPresheaf_edgeTarget I (sieveEdge I hIcof hIw S))))
    _ h1

/-- **Discharges `hsieveθ` for `injectivePresheafComparison`.** Every covering-sieve monomorphism
in `P(N(C))` (HTT Definition 6.2.2.6) is isomorphic in `Arrow (Ho(P(N(C))))` to the image under
`θ = injectivePresheafComparison` of a covering-sieve inclusion `sieveEdge S : χ_S ⟶ χ_c`. -/
theorem exists_arrowIso_sieveEdge_injectivePresheafComparison
    (J : GrothendieckTopology C)
    {t : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C)}
    (ht : t ∈ SiteSheaves.coveringSubobjectMaps (nerveTopology J)) :
    ∃ (c : C) (S : Sieve c), S ∈ J c ∧
      Nonempty (HypercompletePresentation.arrowOf
        (sieveEdge I hIcof hIw S ≫ injectivePresheafComparison C I hIcof hIw) ≅
        HypercompletePresentation.arrowOf t) := by
  let θ := injectivePresheafComparison C I hIcof hIw
  rcases ht with ⟨htMono, c₀, R, hR, hCorr⟩
  obtain ⟨c, rfl⟩ : ∃ c : C, c₀ = nerveObj c := ⟨c₀.obj 0, nerveObj_eq_mk₀ c₀⟩
  let RHo : Sieve (HomotopyCategory.mk (nerveObj c)) :=
    (sieveEquivObjectSieve (nerveObj c)).symm R
  let S : Sieve c :=
    { arrows := fun d g ↦ RHo.arrows (homMk (nerveArrowEdge g))
      downward_closed := fun {d e} {g} hg h ↦ by
        have hcomp : homMk (nerveArrowEdge (h ≫ g)) =
            homMk (nerveArrowEdge h) ≫ homMk (nerveArrowEdge g) := by
          have cs : (nerveArrowEdge h).CompStruct (nerveArrowEdge g) (nerveArrowEdge (h ≫ g)) :=
            Edge.CompStruct.mk (ComposableArrows.mk₂ h g)
              (nerve.δ₂_mk₂_eq h g) (nerve.δ₀_mk₂_eq h g) (nerve.δ₁_mk₂_eq h g)
          exact (HomotopyCategory.homMk_comp_homMk cs).symm
        rw [hcomp]
        exact RHo.downward_closed hg _ }
  have hS : S ∈ J c := by
    have hRHo : RHo ∈ (infinityGrothendieckTopologyEquivHomotopy (nerve C)) (nerveTopology J)
        (HomotopyCategory.mk (nerveObj c)) := by
      have h0 : (sieveEquivObjectSieve (nerveObj c)) RHo = R := by
        dsimp only [RHo]
        exact (sieveEquivObjectSieve (nerveObj c)).apply_symm_apply R
      change (sieveEquivObjectSieve (nerveObj c)) RHo ∈ (nerveTopology J).sieves (nerveObj c)
      rw [h0]
      exact hR
    have hEquiv : (infinityGrothendieckTopologyEquivHomotopy (nerve C)) (nerveTopology J) =
        (grothendieckTopologyEquivOfEquivalence
          (Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of C))))).symm J := by
      unfold nerveTopology infinityGrothendieckTopologyNerveEquiv
      exact Equiv.apply_symm_apply _ _
    rw [hEquiv] at hRHo
    let e := Cat.equivOfIso (asIso (nerveAdjunction.counit.app (Cat.of C)))
    have hmem : Sieve.functorPullback e.inverse
        (RHo.pullback (e.unitInv.app (HomotopyCategory.mk (nerveObj c)))) ∈
        J (e.functor.obj (HomotopyCategory.mk (nerveObj c))) := hRHo
    have hc_eq : e.functor.obj (HomotopyCategory.mk (nerveObj c)) = c := counit_obj_nerveObj c
    have hpull := J.pullback_stable (eqToHom hc_eq.symm) hmem
    refine J.superset_covering ?_ hpull
    intro d g hg
    change RHo.arrows (e.inverse.map (g ≫ eqToHom hc_eq.symm) ≫
      e.unitInv.app (HomotopyCategory.mk (nerveObj c))) at hg
    have hnat : e.functor.map (homMk (nerveArrowEdge g)) =
        eqToHom (counit_obj_nerveObj d) ≫ g ≫ eqToHom hc_eq.symm := by
      have h1 := counit_map_nerveArrowEdge g
      calc e.functor.map (homMk (nerveArrowEdge g))
          = eqToHom (counit_obj_nerveObj d) ≫
              (eqToHom (counit_obj_nerveObj d).symm ≫
                e.functor.map (homMk (nerveArrowEdge g)) ≫ eqToHom hc_eq) ≫
              eqToHom hc_eq.symm := by simp
        _ = eqToHom (counit_obj_nerveObj d) ≫ g ≫ eqToHom hc_eq.symm := by
              rw [show e.functor.map (homMk (nerveArrowEdge g)) =
                (nerveAdjunction.counit.app (Cat.of C)).toFunctor.map
                  (homMk (nerveArrowEdge g)) from rfl, h1]
    have h2 := RHo.downward_closed hg
      (e.unit.app (HomotopyCategory.mk (nerveObj d)) ≫
        e.inverse.map (eqToHom (counit_obj_nerveObj d)))
    have h3 : (e.unit.app (HomotopyCategory.mk (nerveObj d)) ≫
        e.inverse.map (eqToHom (counit_obj_nerveObj d))) ≫
        (e.inverse.map (g ≫ eqToHom hc_eq.symm) ≫
          e.unitInv.app (HomotopyCategory.mk (nerveObj c))) =
        homMk (nerveArrowEdge g) := by
      apply e.functor.map_injective
      simp [hnat, Functor.map_comp, Category.assoc]
    rwa [h3] at h2
  refine ⟨c, S, hS, ?_⟩
  let w := sieveEdge I hIcof hIw S ≫ θ
  obtain ⟨eφ, heφ_iso, heφ_class⟩ := exists_iso_printedYonedaVertex_representable I hIcof hIw c
  have hwtgt : edgeTarget w = θ.app (op ⦋0⦌) (representableVertex I hIcof hIw c) := by
    change θ.app (op ⦋0⦌) (edgeTarget (sieveEdge I hIcof hIw S)) = _
    rfl
  let wEdge : (presheaves (nerve C)).Edge (edgeSource w)
      (θ.app (op ⦋0⦌) (representableVertex I hIcof hIw c)) :=
    (edgeOfMap w).ofEq rfl hwtgt
  obtain ⟨w', hw'⟩ := exists_edge_of_homotopyCategory_hom (homMk wEdge ≫ inv (homMk eφ))
  let wMap : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C) := SSet.yonedaEquiv.symm w'.edge
  have hwMap_tgt : edgeTarget wMap = printedYonedaVertex (nerveObj c) := by
    have h1 : edgeTarget wMap = (presheaves (nerve C)).δ 0 (SSet.yonedaEquiv wMap) :=
      (edge_δ_zero wMap).symm
    rw [h1, Equiv.apply_symm_apply]
    exact w'.tgt_eq
  have hwMap_iso : Nonempty (HypercompletePresentation.arrowOf w ≅
      HypercompletePresentation.arrowOf wMap) := by
    have h1 : Nonempty (HypercompletePresentation.arrowOf w ≅ Arrow.mk (homMk wEdge)) := by
      have : homMk (HypercompletePresentation.vertexEdge w) ≫
          eqToHom (congrArg HomotopyCategory.mk hwtgt) = homMk wEdge := by
        have gen : ∀ {x y y' : (presheaves (nerve C)) _⦋0⦌} (hy : y = y')
            (a : (presheaves (nerve C)).Edge x y) (b : (presheaves (nerve C)).Edge x y'),
            a.edge = b.edge → homMk a ≫ eqToHom (congrArg HomotopyCategory.mk hy) = homMk b := by
          rintro _ _ _ rfl a b hab; rw [Edge.ext hab]; simp
        exact gen hwtgt (HypercompletePresentation.vertexEdge w) wEdge rfl
      exact ⟨Arrow.isoMk (Iso.refl _) (eqToIso (congrArg HomotopyCategory.mk hwtgt))
        (by simpa [HypercompletePresentation.arrowOf] using this.symm)⟩
    have h2 : Arrow.mk (homMk wEdge) ≅ Arrow.mk (homMk w') :=
      Arrow.isoMk (Iso.refl _) (asIso (homMk eφ)).symm (by simp [hw'])
    obtain ⟨h3⟩ := HypercompletePresentation.arrowOf_yonedaEquiv_symm w'
    exact ⟨h1.some ≪≫ h2 ≪≫ h3.symm⟩
  have hwMap_mono : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv wMap)) := by
    have hm := isMonomorphism_sieveEdge_comp_injectivePresheafComparison I hIcof hIw S
    have hmw : IsMonomorphism wEdge := isTruncatedMorphism_of_edge_eq (e := edgeOfMap w) rfl hm
    obtain ⟨einv, heinv⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk eφ))
    have heinv_iso : IsIso (homMk einv) := by rw [heinv]; infer_instance
    have hmw' : IsMonomorphism w' :=
      (isMonomorphism_comp_iff (isMonomorphism_of_isIso einv heinv_iso)
        (by rw [heinv, hw'])).2 hmw
    exact isTruncatedMorphism_of_edge_eq (e := w') (Equiv.apply_symm_apply _ _).symm hmw'
  have hsieve_eq : homotopySieveOfArrow wMap hwMap_tgt = RHo := by
    ext y f
    induction y using HomotopyCategory.rec with
    | mk d₀ =>
    obtain ⟨d, rfl⟩ : ∃ d : C, d₀ = nerveObj d := ⟨d₀.obj 0, nerveObj_eq_mk₀ d₀⟩
    obtain ⟨g, rfl⟩ := (nerveHomotopyHomEquiv d c).surjective f
    change (∃ k, k ≫ homMk (edgeOfMap wMap) ≫ eqToHom (congrArg HomotopyCategory.mk hwMap_tgt) =
        (printedYonedaHomotopyFunctor (nerve C)).map (homMk (nerveArrowEdge g))) ↔
      RHo.arrows (homMk (nerveArrowEdge g))
    have hsrc : edgeSource wMap = edgeSource w := by
      have h1 : edgeSource wMap = (presheaves (nerve C)).δ 1 (SSet.yonedaEquiv wMap) :=
        (edge_δ_one wMap).symm
      rw [h1, Equiv.apply_symm_apply]
      exact w'.src_eq
    have hwMap_hom : homMk (edgeOfMap wMap) ≫ eqToHom (congrArg HomotopyCategory.mk hwMap_tgt) =
        eqToHom (congrArg HomotopyCategory.mk hsrc) ≫ homMk w' := by
      have gen : ∀ {x y x' y' : (presheaves (nerve C)) _⦋0⦌} (hx : x = x') (hy : y = y')
          (a : (presheaves (nerve C)).Edge x y) (b : (presheaves (nerve C)).Edge x' y'),
          a.edge = b.edge → homMk a ≫ eqToHom (congrArg HomotopyCategory.mk hy) =
            eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk b := by
        rintro _ _ _ _ rfl rfl a b hab; rw [Edge.ext hab]; simp
      exact gen hsrc hwMap_tgt (edgeOfMap wMap) w' (Equiv.apply_symm_apply _ _)
    rw [hwMap_hom, hw']
    have hfac : (∃ k, k ≫ eqToHom (congrArg HomotopyCategory.mk hsrc) ≫
          homMk wEdge ≫ inv (homMk eφ) =
          (printedYonedaHomotopyFunctor (nerve C)).map (homMk (nerveArrowEdge g))) ↔
        (∃ k, k ≫ homMk wEdge = homMk (yonedaEdge (nerveArrowEdge g)) ≫ homMk eφ) := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k ≫ eqToHom (congrArg HomotopyCategory.mk hsrc), ?_⟩
        calc (k ≫ eqToHom (congrArg HomotopyCategory.mk hsrc)) ≫ homMk wEdge
            = (k ≫ eqToHom (congrArg HomotopyCategory.mk hsrc) ≫
                homMk wEdge ≫ inv (homMk eφ)) ≫ homMk eφ := by simp [Category.assoc]
          _ = homMk (yonedaEdge (nerveArrowEdge g)) ≫ homMk eφ := by
                rw [hk]; rfl
      · rintro ⟨k, hk⟩
        refine ⟨k ≫ eqToHom (congrArg HomotopyCategory.mk hsrc).symm, ?_⟩
        rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
          hk, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        rfl
    rw [hfac, presheaves.exists_comp_eq_iff_yonedaClass_mem_range,
      presheaves.yonedaClass_yonedaEdge_comp, heφ_class, mapπ₀_mk]
    have hVal := kanValueMap_injectivePresheafComparison_hom I hIcof hIw
      (sieveEdge I hIcof hIw S) d
    have hRestr := kanRestriction_injectivePresheafComparison_hom I hIcof hIw
      (representableVertex I hIcof hIw c) g
    have hObjC : vertexPresheaf I (representableVertex I hIcof hIw c) =
        representableSimplicialPresheaf c :=
      vertexPresheaf_bifibrantVertex I
        (bifibrantFor_constantSimplicialPresheaf I hIcof hIw (yoneda.obj c))
    have hVal' : (presheaves.kanValueMap wEdge (nerveObj d)).hom =
        (presheaves.kanValueMap (edgeOfMap w) (nerveObj d)).hom ≫
          eqToHom (congrArg (fun u ↦ (presheaves.kanValue u (nerveObj d)).obj) hwtgt) := by
      have gen : ∀ {u v v' : (presheaves (nerve C)) _⦋0⦌} (hv : v = v')
          (a : (presheaves (nerve C)).Edge u v),
          (presheaves.kanValueMap (a.ofEq rfl hv) (nerveObj d)).hom =
            (presheaves.kanValueMap a (nerveObj d)).hom ≫
              eqToHom (congrArg (fun w ↦ (presheaves.kanValue w (nerveObj d)).obj) hv) := by
        rintro _ _ _ rfl a; simp only [eqToHom_refl, Category.comp_id]; rfl
      exact gen hwtgt (edgeOfMap w)
    rw [hVal', hVal, hRestr]
    change _ ↔ S.arrows g
    have hkey : ∀ (σ : (bifibrantNerve I) _⦋1⦌), σ = sieveSimplex I hIcof hIw S →
        ∀ (P : Cᵒᵖ ⥤ SSet.{u}), P = representableSimplicialPresheaf c →
        ∀ {X Y Z : SSet.{u}}
          (hX : X = (ForgetEnrichment.to SSet.{u} (σ.obj ⟨⟨0⟩⟩)).val.obj (op d))
          (hY : Y = (ForgetEnrichment.to SSet.{u} (σ.obj ⟨⟨1⟩⟩)).val.obj (op d))
          (hZ : Z = P.obj (op c))
          (hZ' : Z = (SimplicialObject.const (Type u)).obj (c ⟶ c))
          (hY' : Y = P.obj (op d)),
          π₀.mk ((eqToHom hZ ≫ P.map g.op ≫
              eqToHom hY'.symm).app (op ⦋0⦌) ((eqToHom hZ'.symm).app (op ⦋0⦌) (𝟙 c))) ∈
            Set.range (mapπ₀ (eqToHom hX ≫ (simplexPresheafMap I σ).app (op d) ≫
              eqToHom hY.symm)) ↔ S.arrows g := by
      rintro _ rfl _ rfl X Y Z hX hY hZ hZ' hY'
      rw [simplexPresheafMap_sieveSimplex]
      have hX' : X = (SimplicialObject.const (Type u)).obj (S.functor.obj (op d)) := hX
      subst hX' hY' hZ'
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨x, rfl⟩ := π₀.mk_surjective z
        rw [mapπ₀_mk] at hz
        have heq := (bijective_π₀_mk_const (d ⟶ c)).1 hz
        change x.val = g ≫ 𝟙 c at heq
        rw [Category.comp_id] at heq
        exact heq ▸ x.property
      · intro hg
        refine ⟨π₀.mk ⟨g, hg⟩, ?_⟩
        rw [mapπ₀_mk]
        exact congrArg π₀.mk (Category.comp_id g).symm
    have h1 := hkey (SSet.yonedaEquiv (sieveEdge I hIcof hIw S))
      (Equiv.apply_symm_apply SSet.yonedaEquiv (sieveSimplex I hIcof hIw S))
      (vertexPresheaf I (representableVertex I hIcof hIw c)) hObjC
      ((kanValue_injectivePresheafComparison_obj I hIcof hIw
        (edgeSource (sieveEdge I hIcof hIw S)) d).trans
        (congrArg (fun P : Cᵒᵖ ⥤ SSet.{u} ↦ P.obj (op d))
          (vertexPresheaf_edgeSource I (sieveEdge I hIcof hIw S))))
      ((kanValue_representable_obj I hIcof hIw c d).trans
        ((congrArg (fun P : Cᵒᵖ ⥤ SSet.{u} ↦ P.obj (op d))
          (vertexPresheaf_edgeTarget I (sieveEdge I hIcof hIw S))).symm.trans rfl |>.symm))
      (kanValue_injectivePresheafComparison_obj I hIcof hIw
        (representableVertex I hIcof hIw c) c)
      (kanValue_representable_obj I hIcof hIw c c)
      (kanValue_injectivePresheafComparison_obj I hIcof hIw
        (representableVertex I hIcof hIw c) d)
    rw [edgePresheafMap_eq]
    simp only [Category.assoc, eqToHom_trans]
    exact h1
  have ht_tgt : edgeTarget t = printedYonedaVertex (nerveObj c) := hCorr.1
  have ht_sieve : homotopySieveOfArrow t ht_tgt = RHo := by
    have h1 : sieveOfArrow t ht_tgt = R := (correspondsToSieve_iff_sieveOfArrow_eq t ht_tgt).1 hCorr
    exact (sieveEquivObjectSieve (nerveObj c)).injective (by simpa [RHo, sieveOfArrow] using h1)
  have ht_mono : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv t)) :=
    isTruncatedMorphism_of_edge_eq (e := edgeOfMap t) rfl htMono
  obtain ⟨eSrc, heSrc⟩ := representableSubobject_equiv_of_homotopySieve_eq
    (u₁ := ⟨wMap, hwMap_tgt, hwMap_mono⟩) (u₂ := ⟨t, ht_tgt, ht_mono⟩)
    (hsieve_eq.trans ht_sieve.symm)
  have hwMap_t : Nonempty (HypercompletePresentation.arrowOf wMap ≅
      HypercompletePresentation.arrowOf t) := by
    refine ⟨Arrow.isoMk eSrc (eqToIso (congrArg HomotopyCategory.mk (hwMap_tgt.trans ht_tgt.symm))) ?_⟩
    have hconv : ∀ (u : (Δ[1] : SSet.{u + 1}) ⟶ presheaves (nerve C)),
        homMk (HypercompletePresentation.vertexEdge u) = homMk (edgeOfMap u) := fun u ↦ by
      congr 1
    change eSrc.hom ≫ homMk (HypercompletePresentation.vertexEdge t) =
      homMk (HypercompletePresentation.vertexEdge wMap) ≫
        eqToHom (congrArg HomotopyCategory.mk (hwMap_tgt.trans ht_tgt.symm))
    rw [hconv wMap, hconv t]
    have h4 := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk ht_tgt.symm)) heSrc
    simpa [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using h4
  exact ⟨hwMap_iso.some ≪≫ hwMap_t.some⟩

/-- **HTT Proposition 6.5.2.14 for `N(A°)` with `hsieveθ` discharged.** The remaining inputs are
`hrestrict` and `hconn`. -/
theorem exists_categoricalEquivalence_hypercompletion_localModel_injective_of_hrestrict_hconn
    (J : GrothendieckTopology C) (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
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
        SSet.categoricalEquivalences F :=
  exists_categoricalEquivalence_hypercompletion_localModel_injective C I hIcof hIw J M hMcof hMw
    (fun _ ht ↦ exists_arrowIso_sieveEdge_injectivePresheafComparison I hIcof hIw J ht)
    hrestrict hconn

end SieveComparison

end

end HigherToposTheory.LocalModelStructure
