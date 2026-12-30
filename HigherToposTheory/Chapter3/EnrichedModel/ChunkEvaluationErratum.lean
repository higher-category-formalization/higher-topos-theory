module

public import HigherToposTheory.Chapter3.EnrichedModel.CofibrantChunkEvaluation
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCocompleteness
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Erratum analysis, exact criterion, and repairs for HTT Corollary A.3.4.14 (Hub #3400)

[HTT Corollary A.3.4.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=908) (April 9, 2017,
printed p. 890) is refuted as printed for arbitrary (non-cofibrant) small `S`-enriched indexing
categories `C` and arbitrary (non-saturated) `C`-chunks `U`
([Hub #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400)).

## Main results

1. **Exact criterion for HTT Corollary A.3.4.14**
   (`EvaluationMap.bijective_compChunkEvaluation_tfae`,
   `EvaluationMap.bijective_compChunkEvaluation_iff_hasChunkDiagramRepresentatives`):
   For an arbitrary excellent model category `S`, a combinatorial `S`-enriched model category `A`,
   an arbitrary small `S`-enriched category `C` (projective model structure on `A^C`), and a small
   `C`-chunk `U`, the following are equivalent:
   - `(1)` `EvaluationMap.compChunkEvaluation hS hA hAe C hP U D` is bijective for every small `D`;
   - `(2)` `EvaluationMap.compChunkEvaluation hS hA hAe C hP U (point S)` is surjective at the
     unit enriched category `point S`;
   - `(3)` Statement `(†)` (`EvaluationMap.HasChunkDiagramRepresentatives`): every bifibrant
     diagram `F : A^C` whose vertex values lie in the essential image of `U` in `hA` is weakly
     equivalent in `A^C` to a bifibrant diagram with values in `U`.

2. **Saturated-chunk repair** (arbitrary small `C`, no cofibrancy needed):
   - Small homotopy-saturated `C`-chunk (`EvaluationMap.IsHomotopySaturated`):
     `EvaluationMap.bijective_compChunkEvaluation_of_isHomotopySaturated`.
   - Large homotopy-saturated full subcategory `U ⊆ A` (covering `U = ⊤` and the saturation of
     the `#3400` counterexample chunk): `EvaluationMap.isDiagramChunk_of_isHomotopySaturated`
     and `EvaluationMap.bijective_compEvaluation_of_isHomotopySaturated` (`Set.BijOn` on
     `EvaluationMap.BifibrantHomSupportedIn`).

3. **Cofibrant-index repair via explicit `V`-enlargement**
   (`EvaluationMap.hasChunkDiagramRepresentatives_of_isCofibrant_via_enlargement`,
   `EvaluationMap.bijective_compChunkEvaluation_of_isCofibrant`):
   For small cofibrant `C` and any small `C`-chunk `U`, form `V := U ∪ im(F)`, enlarge `V` to a
   small `C`-chunk `U'` with the same essential image as `V` (hence as `U`) by Lemma A.3.4.15,
   invert the weak equivalence `U° → U'°` (Remark A.3.4.3, `smallMap_bifibrantInclusion_weakEquivalence`),
   lift to an actual enriched functor `f : C → U°` via cofibrancy of `C`, apply Lemma A.3.4.10
   `(1) ⇒ (2)` inside `U'`, and take a bifibrant replacement in `U^C`.

4. **Strict `G`-action orbit-cardinality criterion and sharp enlargement bound**
   (`ChunkStrictActions.strictLift_iff_orbitCardInvariant`,
   `ChunkStrictActions.enlargement_orbit_card_le`):
   For a thin groupoid `∐_{i : I} Codisc(P i)` and a group action `G ↷ I`, a strict `G`-action on
   objects commuting with the component projection exists if and only if `Cardinal.mk (P (g • i)) =
   Cardinal.mk (P i)` for all `g, i`; any full object-injective enlargement receiving a strict
   `G`-action lifting the component action has fiber cardinalities bounded below by the orbit
   supremum of `#(P i)`.

5. **Local presentability of `Cat`** (`isLocallyPresentable_cat`,
   `isLocallyPresentable_of_equivalence`):
   Transporting `EnrichedCocompleteness.locallyPresentable` for `V = Type w` across
   `catEquivEnrichedCatType : Cat.{w, w} ≌ EnrichedCat.{w, w + 1, w} (Type w)` yields
   `IsLocallyPresentable.{w} Cat.{w, w}`, used to discharge the combinatoriality of `FolkCat` in
   `Examples/ChunkEvaluationErratum.lean`.

## Attribution

- **@ochachacha** ([Hub #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400),
  [#3400#issuecomment-7929653742](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400#issuecomment-7929653742),
  [#3400#issuecomment-8076481242](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400#issuecomment-8076481242)):
  erratum diagnosis for HTT 4.2.4.4 and A.3.4.14, folk-model thin-groupoid counterexample,
  saturated-chunk repair, and cofibrant-index proof sketch `(†)`/`(★)`.
- **@Yonoha** ([#3400#issuecomment-7948787955](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400#issuecomment-7948787955),
  [#3400#issuecomment-8045009596](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400#issuecomment-8045009596),
  [#3400#issuecomment-8076526872](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400#issuecomment-8076526872)):
  orbit-cardinality criterion (`strictLift_iff_orbitCardInvariant`), minimal enlargement bound
  (`enlargement_orbit_card_le`), and the explicit `V`-enlargement + Remark A.3.4.3 proof of `(†)`
  for cofibrant `C` and small `C`-chunks (`hasChunkDiagramRepresentatives_of_isCofibrant_via_enlargement`).
- **Charles Rezk** ([*A model category for categories*, §3 & §6](https://ncatlab.org/nlab/files/Rezk_ModelCategoryForCategories.pdf)):
  folk simplicial model structure on `Cat` used in the `#3400` counterexample.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)

universe w u a b v₁ v₂

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

/-! ### 1. Exact criterion and repairs for HTT Corollary A.3.4.14 -/

namespace EvaluationMap

open EnrichedChunk DiagramCurrying
open scoped EnrichedChunk

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

section ExactCriterion

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [MonoidalClosed S] in
/-- The unit `S`-enriched category `point S` (`[0]_S`) is cofibrant in `Cat_S` for every
excellent model category `S`. -/
theorem isCofibrant_point_of_isExcellent (hS : IsExcellentModelCategory S) :
    letI := hS.enrichedModel
    IsCofibrant (point.{w} S) := by
  let := hS.enrichedModel
  have := hS.isLocallyPresentable
  have := hS.preservesColimits_tensorLeft
  have := hS.preservesColimits_tensorRight
  have : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} S) :=
    EnrichedCocompleteness.locallyPresentable
  obtain ⟨I, A, B, i, _, _, hI, -, -, -⟩ := hS.exists_generators
  have hE : cofibrations (EnrichedCat.{w, u, w} S) =
      weakSaturation.{w} (ObjectFirst.mixedGenerators i) :=
    hS.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations i hI).symm
  exact isCofibrant_point hE

variable (hS : IsExcellentModelCategory S)
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
  (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A)

local notation "AC" => EnrichedFunctorCategory S C A

/-- **Statement `(†)`** (the exact missing image hypothesis in printed HTT Corollary A.3.4.14,
Hub `#3400`): every fibrant-cofibrant diagram `F : A^C` whose vertex values lie in the essential
image of `U` in `hA` is weakly equivalent in `A^C` to a fibrant-cofibrant diagram with values in
`U`. -/
def HasChunkDiagramRepresentatives (U : ObjectProperty A) : Prop :=
  ∀ (F : AC), IsCofibrant F → IsFibrant F →
    (∀ x, ∃ Y, U Y ∧ Nonempty ((Q[A]).obj (F.toEnrichedFunctor.obj x) ≅ (Q[A]).obj Y)) →
    ∃ G : AC, bifibrantPart (diagramsIn S C U) G ∧ Nonempty ((Q[AC]).obj F ≅ (Q[AC]).obj G)

/-- Statement `(†)` implies surjectivity of `compChunkEvaluation` on any cofibrant test `D`,
without assuming `C` is cofibrant. -/
theorem compChunkEvaluation_surjective_of_hasChunkDiagramRepresentatives_of_isCofibrant
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U)
    (hRep : HasChunkDiagramRepresentatives C U)
    (D : EnrichedCat.{w, u, w} S) (hD : letI := hS.enrichedModel; IsCofibrant D) :
    Function.Surjective (compChunkEvaluation hS hA hAe C hP U D) := by
  let := hS.enrichedModel
  have hW := hS.enrichedModel_weakEquivalences
  have : IsCofibrant (𝟙_ S) := hS.allCofibrant _
  obtain ⟨hA', hAe'⟩ := diagram_isCombinatorial hS C hA hAe hP
  let P := diagramsIn S C U
  intro γ
  obtain ⟨z, hz⟩ := (bijective_compEvaluation hS hA hAe C hP D).2
    (Quot.mk _ (ChunkHom.mk U hU.1 γ))
  induction z using Quot.ind with | mk x => ?_
  obtain ⟨V, hV, hom⟩ := x
  obtain ⟨g, rfl⟩ := exists_shrinkTarget_eq hS hAe' V D hD hom
  change compEvaluation hS hA hAe C hP D (Quot.mk _ (ChunkHom.ofFunctor hS V hV g)) = _ at hz
  have hz' := hz
  change Quot.mk _ (compEvaluationRep hS hA hAe C hP (ChunkHom.ofFunctor hS V hV g)) = _ at hz'
  rw [compEvaluationRep_ofFunctor] at hz'
  obtain ⟨Z, hZs, hEZ, hUZ, hZ, he⟩ := chunkHom_rel_of_eq hS hA hAe hz'
  change (hoFunctor hS).map (shrinkTarget _) ≫ _ = _ at he
  rw [← Functor.map_comp, shrinkTarget_comp_smallMap] at he
  have hval (d : D) (c : C) : ∃ Y, U Y ∧ Nonempty ((Q[A]).obj
      ((g.obj d).obj.toEnrichedFunctor.obj c) ≅ (Q[A]).obj Y) := by
    let G : EnrichedFunctor S (tensorObj S C D) (bifibrantPart Z).FullSubcategory :=
      (corestrict (uncurry (g.comp S (fullSubcategoryInclusion S _))) (bifibrantPart _)
      (fun X ↦ evaluationChunk_values hS hA hAe C hP V (g.obj X.2) X.1)).comp S
        (bifibrantInclusion S hEZ)
    have hess := ((fullyFaithful_classes hS (smallMap (bifibrantInclusion S hUZ))
      (fun x y ↦ smallMap_bifibrantInclusion_map_weakEquivalence hUZ x y)
      (tensorObj S C D)).2 _).1 ⟨γ, he.symm⟩
    let xo : enrichedHo (tensorObj S C D) :=
      ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase S) (tensorObj S C D))
        (⟨c, d⟩ : EnrichedTensor C D)
    obtain ⟨e₁⟩ := inducedHoFunctor_map hW (shrinkTarget G)
    obtain ⟨y, ⟨e₂⟩⟩ := hess _ ⟨xo, ⟨Iso.refl _⟩⟩
    obtain ⟨e₃⟩ := nonempty_iso_of_enrichedHo_iso (hAe.modelTensors hAe.tensored.some)
      (e₂ ≪≫ e₁.app xo)
    have h₁ : (originalObject S _ ((shrinkTarget G).obj ⟨c, d⟩)).obj =
        (g.obj d).obj.toEnrichedFunctor.obj c :=
      congrArg ObjectProperty.FullSubcategory.obj ((equivShrink _).symm_apply_apply _)
    have h₂ : (originalObject S _ ((smallMap (bifibrantInclusion S hUZ)).obj
        (ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase S) _) y))).obj =
        (originalObject S _ (ForgetEnrichment.to _
          (C := TransportEnrichment (homotopyBase S) _) y)).obj :=
      congrArg ObjectProperty.FullSubcategory.obj ((equivShrink _).symm_apply_apply _)
    refine ⟨_, (originalObject S _ (ForgetEnrichment.to _
      (C := TransportEnrichment (homotopyBase S) _) y)).property.1, ⟨?_⟩⟩
    exact eqToIso (congrArg (Q[A]).obj h₁.symm) ≪≫ e₃.symm ≪≫ eqToIso (congrArg (Q[A]).obj h₂)
  obtain ⟨W, hWs, hWX, hWc⟩ := exists_chunk hS hA' hAe'
    (Shrink.{w} V.FullSubcategory ⊕ Shrink.{w} P.FullSubcategory)
    (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun i ↦ ((equivShrink _).symm i).obj))
  have hVW : V ≤ W := fun X hX ↦ by simpa using hWX (Sum.inl (equivShrink _ ⟨X, hX⟩))
  have hPW : P ≤ W := fun X hX ↦ by simpa using hWX (Sum.inr (equivShrink _ ⟨X, hX⟩))
  obtain ⟨φ, hφ⟩ := exists_comp_bifibrantInclusion_eq hS hAe' D hU.2 hPW
    (g.comp S (bifibrantInclusion S hVW)) (fun d ↦ by
      obtain ⟨G, hG, eG⟩ := hRep (g.obj d).obj (g.obj d).property.2.1 (g.obj d).property.2.2 (hval d)
      exact ⟨G, hG.1, eG⟩)
  refine ⟨φ, chunkHom_hom_injective hS hA hAe U hU.1 ?_⟩
  rw [mk_compChunkEvaluation hS hA hAe C hP U hU D, ← hz]
  refine congrArg _ (Quot.sound ⟨W, hWs, hPW, hVW, hWc, ?_⟩)
  change φ ≫ _ = (hoFunctor hS).map (shrinkTarget g) ≫ _
  rw [hφ, ← Functor.map_comp, shrinkTarget_comp_smallMap]

/-- **Sufficiency of `(†)` for HTT Corollary A.3.4.14**: if `HasChunkDiagramRepresentatives C U`
holds for a small `C`-chunk `U`, then `compChunkEvaluation` is bijective for every small `D`. -/
theorem bijective_compChunkEvaluation_of_hasChunkDiagramRepresentatives
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U)
    (hRep : HasChunkDiagramRepresentatives C U) (D : EnrichedCat.{w, u, w} S) :
    Function.Bijective (compChunkEvaluation hS hA hAe C hP U D) := by
  let := hS.enrichedModel
  refine ⟨compChunkEvaluation_injective hS hA hAe C hP U hU D, fun γ ↦ ?_⟩
  let D' := CofibrantObject.HoCat.resolutionObj D
  let p := CofibrantObject.HoCat.pResolutionObj D
  have hp : weakEquivalences _ p := (weakEquivalence_iff _).1 inferInstance
  have hp' : weakEquivalences _ ((tensorLeftCat C).map p) := by
    rw [hS.enrichedModel_weakEquivalences] at hp ⊢
    exact tensorLeftCat_map_mem C p hp
  have : IsIso ((hoFunctor hS).map p) := Localization.inverts (toHoEnrichedCat S) _ _ hp
  have : IsIso ((hoFunctor hS).map ((tensorLeftCat C).map p)) :=
    Localization.inverts (toHoEnrichedCat S) _ _ hp'
  obtain ⟨φ', hφ'⟩ := compChunkEvaluation_surjective_of_hasChunkDiagramRepresentatives_of_isCofibrant
    hS hA hAe C hP U hU hRep D' (inferInstance : IsCofibrant D')
    ((hoFunctor hS).map ((tensorLeftCat C).map p) ≫ γ)
  refine ⟨inv ((hoFunctor hS).map p) ≫ φ', (cancel_epi
    ((hoFunctor hS).map ((tensorLeftCat C).map p))).1 ?_⟩
  rw [← compChunkEvaluation_precomp, IsIso.hom_inv_id_assoc, hφ']

/-- **Necessity of `(†)` for HTT Corollary A.3.4.14**: surjectivity of `compChunkEvaluation` at
the single test category `D = point S` (`[0]_S`) already forces Statement `(†)`. -/
theorem hasChunkDiagramRepresentatives_of_surjective_point
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U)
    (hSurj : Function.Surjective (compChunkEvaluation hS hA hAe C hP U (point.{w} S))) :
    HasChunkDiagramRepresentatives C U := by
  let := hS.enrichedModel
  have hW := hS.enrichedModel_weakEquivalences
  have : IsCofibrant (𝟙_ S) := hS.allCofibrant _
  have hPt : IsCofibrant (point.{w} S) := isCofibrant_point_of_isExcellent hS
  obtain ⟨hA', hAe'⟩ := diagram_isCombinatorial hS C hA hAe hP
  intro F hFc hFf hF
  obtain ⟨V, hVs, hVF, hV⟩ := exists_chunk hS hA' hAe' PUnit.{w + 1} (fun _ ↦ F)
  let g : EnrichedFunctor S (point.{w} S) (bifibrantPart V).FullSubcategory :=
    { obj _ := ⟨F, hVF PUnit.unit, hFc, hFf⟩
      map _ _ := eId S _
      map_id _ := Category.id_comp _
      map_comp _ _ _ := by
        change (λ_ (𝟙_ S)).hom ≫ eId S _ = (eId S _ ⊗ₘ eId S _) ≫ eComp S _ _ _
        rw [tensorHom_def', ← leftUnitor_naturality, ← cancel_epi (λ_ _).inv]
        simp }
  let z : BifibrantHom S hS (point.{w} S) AC := Quot.mk _ (ChunkHom.ofFunctor hS V hV g)
  let E := evaluationChunk hS hA hAe C V
  let fEval : EnrichedFunctor S (tensorObj S C (point.{w} S)) (bifibrantPart E).FullSubcategory :=
    corestrict (uncurry (g.comp S (fullSubcategoryInclusion S _))) (bifibrantPart E)
      (fun X ↦ evaluationChunk_values hS hA hAe C hP V (g.obj X.2) X.1)
  obtain ⟨Z, hZs, hZX, hZ⟩ := exists_chunk hS hA hAe
    (Shrink.{w} U.FullSubcategory ⊕ Shrink.{w} E.FullSubcategory)
    (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun i ↦ ((equivShrink _).symm i).obj))
  have hUZ : U ≤ Z := fun X hX ↦ by simpa using hZX (Sum.inl (equivShrink _ ⟨X, hX⟩))
  have hEZ : E ≤ Z := fun X hX ↦ by simpa using hZX (Sum.inr (equivShrink _ ⟨X, hX⟩))
  let fZ : EnrichedFunctor S (tensorObj S C (point.{w} S)) (bifibrantPart Z).FullSubcategory :=
    fEval.comp S (bifibrantInclusion S hEZ)
  obtain ⟨γ, hγ⟩ := exists_comp_bifibrantInclusion_eq hS hAe (tensorObj S C (point.{w} S))
    hU.1 hUZ fZ (fun X ↦ hF X.1)
  have hγEq : (Quot.mk _ (ChunkHom.mk U hU.1 γ) :
      BifibrantHom S hS (tensorObj S C (point.{w} S)) A) =
      compEvaluation hS hA hAe C hP (point.{w} S) z := by
    change Quot.mk _ (ChunkHom.mk U hU.1 γ) =
      Quot.mk _ (compEvaluationRep hS hA hAe C hP (ChunkHom.ofFunctor hS V hV g))
    rw [compEvaluationRep_ofFunctor]
    refine Quot.sound ⟨Z, hZs, hUZ, hEZ, hZ, ?_⟩
    change γ ≫ (hoFunctor hS).map (smallMap (bifibrantInclusion S hUZ)) =
      (hoFunctor hS).map (shrinkTarget fEval) ≫
        (hoFunctor hS).map (smallMap (bifibrantInclusion S hEZ))
    rw [← Functor.map_comp, shrinkTarget_comp_smallMap]
    exact hγ
  obtain ⟨φ, hφ⟩ := hSurj γ
  have hzEq : (Quot.mk _ (ChunkHom.mk (diagramsIn S C U) hU.2 φ) :
      BifibrantHom S hS (point.{w} S) AC) = z := by
    apply (bijective_compEvaluation hS hA hAe C hP (point.{w} S)).1
    rw [← mk_compChunkEvaluation hS hA hAe C hP U hU (point.{w} S) φ, hφ, hγEq]
  obtain ⟨h, rfl⟩ := exists_shrinkTarget_eq hS hAe' (diagramsIn S C U) (point.{w} S) hPt φ
  obtain ⟨W, hWs, hPW, hVW, hW', hRel⟩ := chunkHom_rel_of_eq hS hA' hAe' hzEq
  change (hoFunctor hS).map (shrinkTarget h) ≫
      (hoFunctor hS).map (smallMap (bifibrantInclusion S hPW)) =
    (hoFunctor hS).map (shrinkTarget g) ≫
      (hoFunctor hS).map (smallMap (bifibrantInclusion S hVW)) at hRel
  rw [← Functor.map_comp, ← Functor.map_comp, shrinkTarget_comp_smallMap,
    shrinkTarget_comp_smallMap] at hRel
  let hWfun := h.comp S (bifibrantInclusion S hPW)
  let gWfun := g.comp S (bifibrantInclusion S hVW)
  obtain ⟨e₁⟩ := inducedHoFunctor_map hW (shrinkTarget hWfun)
  obtain ⟨e₂⟩ := inducedHoFunctor_map hW (shrinkTarget gWfun)
  let ptHo : enrichedHo (point.{w} S) :=
    ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase S) (point.{w} S)) PUnit.unit
  have hMapEq : inducedHoFunctor hW ((hoFunctor hS).map (shrinkTarget hWfun)) =
      inducedHoFunctor hW ((hoFunctor hS).map (shrinkTarget gWfun)) :=
    congrArg (inducedHoFunctor hW) hRel
  let eHo := e₁.symm.app ptHo ≪≫ eqToIso (congrArg (fun K ↦ K.obj ptHo) hMapEq) ≪≫ e₂.app ptHo
  obtain ⟨eAC⟩ := nonempty_iso_of_enrichedHo_iso (hAe'.modelTensors hAe'.tensored.some) eHo
  have hG : (originalObject S _ ((shrinkTarget hWfun).obj PUnit.unit)).obj = (h.obj PUnit.unit).obj :=
    congrArg ObjectProperty.FullSubcategory.obj ((equivShrink _).symm_apply_apply _)
  have hF' : (originalObject S _ ((shrinkTarget gWfun).obj PUnit.unit)).obj = F :=
    congrArg ObjectProperty.FullSubcategory.obj ((equivShrink _).symm_apply_apply _)
  refine ⟨(h.obj PUnit.unit).obj, (h.obj PUnit.unit).property, ⟨?_⟩⟩
  exact eqToIso (congrArg (Q[AC]).obj hF'.symm) ≪≫ eAC.symm ≪≫ eqToIso (congrArg (Q[AC]).obj hG)

/-- **HTT Corollary A.3.4.14, exact characterization (Hub `#3400`).** For an arbitrary excellent
model category `S`, a combinatorial `S`-enriched model category `A`, an arbitrary small `C`, and a
small `C`-chunk `U`, bijectivity of `compChunkEvaluation` for all small `D` is equivalent to
surjectivity at `point S` and equivalent to Statement `(†)` (`HasChunkDiagramRepresentatives`). -/
theorem bijective_compChunkEvaluation_tfae
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U) :
    List.TFAE
      [ ∀ D : EnrichedCat.{w, u, w} S, Function.Bijective (compChunkEvaluation hS hA hAe C hP U D),
        Function.Surjective (compChunkEvaluation hS hA hAe C hP U (point.{w} S)),
        HasChunkDiagramRepresentatives C U ] := by
  tfae_have 1 → 2 := fun h ↦ (h (point.{w} S)).2
  tfae_have 2 → 3 := hasChunkDiagramRepresentatives_of_surjective_point hS hA hAe C hP U hU
  tfae_have 3 → 1 := bijective_compChunkEvaluation_of_hasChunkDiagramRepresentatives hS hA hAe C hP U hU
  tfae_finish

/-- Two-way equivalence form of the exact characterization of HTT Corollary A.3.4.14. -/
theorem bijective_compChunkEvaluation_iff_hasChunkDiagramRepresentatives
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U) :
    (∀ D : EnrichedCat.{w, u, w} S, Function.Bijective (compChunkEvaluation hS hA hAe C hP U D)) ↔
      HasChunkDiagramRepresentatives C U :=
  (bijective_compChunkEvaluation_tfae hS hA hAe C hP U hU).out 1 3

end ExactCriterion

/-! ### 2. Saturated-chunk repairs (small and large, arbitrary non-cofibrant `C`) -/

section SaturatedRepair

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]

/-- A full subcategory `U ⊆ B` is *homotopy-saturated* (replete under isomorphism in `hB`) if
every object weakly equivalent to an object of `U` already lies in `U`. -/
def IsHomotopySaturated {B : Type b} [Category.{w} B] [ModelCategory B]
    (U : ObjectProperty B) : Prop :=
  ∀ ⦃X Y : B⦄, U X → Nonempty ((Q[B]).obj X ≅ (Q[B]).obj Y) → U Y

variable (hS : IsExcellentModelCategory S)
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
  (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A)

local notation "AC" => EnrichedFunctorCategory S C A

omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S] in
/-- For a homotopy-saturated full subcategory `U ⊆ A`, Statement `(†)` holds directly (`G = F`),
for an arbitrary (possibly non-cofibrant) small `C`. -/
theorem hasChunkDiagramRepresentatives_of_isHomotopySaturated
    {U : ObjectProperty A} (hSat : IsHomotopySaturated U) :
    HasChunkDiagramRepresentatives C U := by
  intro F hFc hFf hF
  refine ⟨F, ⟨fun c ↦ ?_, hFc, hFf⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨Y, hY, ⟨e⟩⟩ := hF c
  exact hSat hY ⟨e.symm⟩

/-- **HTT Corollary A.3.4.14 (small homotopy-saturated `C`-chunk repair, Hub `#3400`).**
If `U` is a small `C`-chunk saturated under isomorphism in `hA`, then `compChunkEvaluation` is
bijective for every small `D` and every small `C` (without requiring `C` to be cofibrant). -/
theorem bijective_compChunkEvaluation_of_isHomotopySaturated
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U)
    (hSat : IsHomotopySaturated U) (D : EnrichedCat.{w, u, w} S) :
    Function.Bijective (compChunkEvaluation hS hA hAe C hP U D) :=
  bijective_compChunkEvaluation_of_hasChunkDiagramRepresentatives hS hA hAe C hP U hU
    (hasChunkDiagramRepresentatives_of_isHomotopySaturated C hSat) D

include hP in
omit [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S] in
/-- If `U ⊆ A` is homotopy-saturated in `A`, then `diagramsIn S C U` is homotopy-saturated in
`A^C` under the projective model structure. -/
theorem isHomotopySaturated_diagramsIn {U : ObjectProperty A} (hSat : IsHomotopySaturated U) :
    IsHomotopySaturated (diagramsIn S C U) := by
  intro F G hF ⟨e⟩ c
  exact hSat (hF c) (nonempty_values_iso hP e c)

include hS hA hAe in
omit [HasLimitsOfSize.{w, w} S] [MonoidalClosed S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
/-- Every homotopy-saturated full subcategory `U ⊆ A` (possibly large, e.g. `U = ⊤` or the
saturation of a small chunk) is automatically a chunk of `A` by HTT Example A.3.4.5
(`EnrichedChunk.IsChunk.repletePart`). -/
theorem isChunk_of_isHomotopySaturated {U : ObjectProperty A} (hSat : IsHomotopySaturated U) :
    IsChunk S U := by
  have hEq : repletePart (⊤ : ObjectProperty A) (fun x : U.FullSubcategory ↦ x.obj) = U := by
    ext X
    constructor
    · rintro ⟨-, x, ⟨e⟩⟩
      exact hSat x.property ⟨e.symm⟩
    · intro hX
      exact ⟨trivial, ⟨X, hX⟩, ⟨Iso.refl _⟩⟩
  rw [← hEq]
  exact (isChunk_top hS hA hAe).repletePart S (fun x : U.FullSubcategory ↦ x.obj)

include hS hA hAe hP in
omit [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] in
/-- Every homotopy-saturated full subcategory `U ⊆ A` (possibly large) is automatically a
`C`-chunk of `A` for any small `C`. -/
theorem isDiagramChunk_of_isHomotopySaturated {U : ObjectProperty A}
    (hSat : IsHomotopySaturated U) :
    IsDiagramChunk S C U := by
  refine ⟨isChunk_of_isHomotopySaturated hS hA hAe hSat, ?_⟩
  have hSatD := isHomotopySaturated_diagramsIn C hP hSat
  have hEq : repletePart (⊤ : ObjectProperty AC)
      (fun x : (diagramsIn S C U).FullSubcategory ↦ x.obj) = diagramsIn S C U := by
    ext F
    constructor
    · rintro ⟨-, x, ⟨e⟩⟩
      exact hSatD x.property ⟨e.symm⟩
    · intro hF
      exact ⟨trivial, ⟨F, hF⟩, ⟨Iso.refl _⟩⟩
  rw [← hEq]
  exact (isChunk_top_of_isProjectiveModel hS hA hAe C hP).repletePart S
    (fun x : (diagramsIn S C U).FullSubcategory ↦ x.obj)

/-- Classes in `BifibrantHom S hS D B` (`Hom_{hCat_S}(D, B°)`) that factor through a small chunk
contained in a (possibly large) full subcategory `U ⊆ B`. -/
def BifibrantHomSupportedIn {B : Type b} [Category.{w} B] [EnrichedOrdinaryCategory S B]
    [ModelCategory B] (D : EnrichedCat.{w, u, w} S) (U : ObjectProperty B) :
    Set (BifibrantHom S hS D B) :=
  { z | ∃ (V : ObjectProperty B) (_ : Small.{w} V.FullSubcategory) (hV : IsChunk S V),
      V ≤ U ∧ ∃ hom, z = Quot.mk _ (ChunkHom.mk V hV hom) }

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
theorem precomp_mem_bifibrantHomSupportedIn {B : Type b} [Category.{w} B]
    [EnrichedOrdinaryCategory S B] [ModelCategory B] {D D' : EnrichedCat.{w, u, w} S}
    (f : (hoFunctor hS).obj D' ⟶ (hoFunctor hS).obj D) {U : ObjectProperty B}
    {z : BifibrantHom S hS D B} (hz : z ∈ BifibrantHomSupportedIn hS D U) :
    BifibrantHom.precomp hS f z ∈ BifibrantHomSupportedIn hS D' U := by
  rcases hz with ⟨V, hVs, hV, hVU, hom, rfl⟩
  exact ⟨V, hVs, hV, hVU, f ≫ hom, rfl⟩

/-- **HTT Corollary A.3.4.14 (large homotopy-saturated chunk repair, Hub `#3400`).**
For an arbitrary excellent `S`, combinatorial `S`-enriched `A`, arbitrary small `C` (not
necessarily cofibrant), arbitrary small `D`, and any (possibly large!) homotopy-saturated
`U ⊆ A`, `compEvaluation` restricts to a bijection between classes in `Hom_{hCat_S}(D, (A^C)°)`
supported in `diagramsIn S C U` and classes in `Hom_{hCat_S}(C ⊗ D, A°)` supported in `U`. -/
theorem bijective_compEvaluation_of_isHomotopySaturated
    {U : ObjectProperty A} (hSat : IsHomotopySaturated U) (D : EnrichedCat.{w, u, w} S) :
    Set.BijOn (compEvaluation hS hA hAe C hP D)
      (BifibrantHomSupportedIn hS D (diagramsIn S C U))
      (BifibrantHomSupportedIn hS (tensorObj S C D) U) := by
  let := hS.enrichedModel
  have hW := hS.enrichedModel_weakEquivalences
  have : IsCofibrant (𝟙_ S) := hS.allCofibrant _
  obtain ⟨hA', hAe'⟩ := diagram_isCombinatorial hS C hA hAe hP
  refine ⟨?_, (bijective_compEvaluation hS hA hAe C hP D).1.injOn, ?_⟩
  · -- MapsTo: a small chunk `V ≤ diagramsIn S C U` has all vertex values in `U`, hence in a
    -- small chunk `W ≤ U` (preserving the essential image in `hA`).
    intro z hz
    rcases hz with ⟨V, hVs, hV, hVU, hom, rfl⟩
    let valProp : ObjectProperty A :=
      ObjectProperty.ofObj (fun p : Shrink.{w} (bifibrantPart V).FullSubcategory × C ↦
        (((equivShrink _).symm p.1).obj.toEnrichedFunctor.obj p.2))
    obtain ⟨W, hvalW, hWs, hW, hWUess⟩ := exists_smallChunk (isChunk_top hS hA hAe) valProp
    have hWU : W ≤ U := by
      intro X hX
      obtain ⟨Y, hY, ⟨e⟩⟩ := hWUess X hX
      rcases hY with ⟨⟨F', c⟩⟩
      exact hSat (hVU _ ((equivShrink _).symm F').property.1 c) ⟨e.symm⟩
    have hValMem (F : (bifibrantPart V).FullSubcategory) (c : C) :
        bifibrantPart W (F.obj.toEnrichedFunctor.obj c) :=
      ⟨hvalW _ (by
        have h := ObjectProperty.ofObj_apply
          (fun p : Shrink.{w} (bifibrantPart V).FullSubcategory × C ↦
            (((equivShrink _).symm p.1).obj.toEnrichedFunctor.obj p.2))
          (equivShrink _ F, c)
        simpa using h),
        bifibrant_values hS C hAe hA hP F.obj F.property.2.1 F.property.2.2 c⟩
    let E := evaluationChunk hS hA hAe C V
    obtain ⟨Z, hZs, hZX, hZ⟩ := exists_chunk hS hA hAe
      (Shrink.{w} W.FullSubcategory ⊕ Shrink.{w} E.FullSubcategory)
      (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun i ↦ ((equivShrink _).symm i).obj))
    have hWZ : W ≤ Z := fun X hX ↦ by simpa using hZX (Sum.inl (equivShrink _ ⟨X, hX⟩))
    have hEZ : E ≤ Z := fun X hX ↦ by simpa using hZX (Sum.inr (equivShrink _ ⟨X, hX⟩))
    have hVZ (F : (bifibrantPart V).FullSubcategory) (c : C) :
        bifibrantPart Z (F.obj.toEnrichedFunctor.obj c) :=
      ⟨hWZ _ (hValMem F c).1, (hValMem F c).2⟩
    refine ⟨W, inferInstance, hW, hWU,
      tensorLeftHom hom ≫ (hoFunctor hS).map (evaluationHom V W hValMem), ?_⟩
    refine Quot.sound ⟨Z, hZs, hEZ, hWZ, hZ, ?_⟩
    change (tensorLeftHom hom ≫ (hoFunctor hS).map (evaluationHom V E _)) ≫ _ =
      (tensorLeftHom hom ≫ (hoFunctor hS).map (evaluationHom V W hValMem)) ≫ _
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      evaluationHom_naturality (le_refl V) hEZ _ hVZ,
      evaluationHom_naturality (le_refl V) hWZ _ hVZ]
  · -- SurjOn: reduce to cofibrant replacement `p : D' → D`, pull back along `bijective_compEvaluation`,
    -- and note the pulled-back representative `g : D' → V°` has all values in `diagramsIn S C U`.
    intro y hy
    let D' := CofibrantObject.HoCat.resolutionObj D
    let p := CofibrantObject.HoCat.pResolutionObj D
    have hp : weakEquivalences _ p := (weakEquivalence_iff _).1 inferInstance
    have hp' : weakEquivalences _ ((tensorLeftCat C).map p) := by
      rw [hS.enrichedModel_weakEquivalences] at hp ⊢
      exact tensorLeftCat_map_mem C p hp
    have : IsIso ((hoFunctor hS).map p) := Localization.inverts (toHoEnrichedCat S) _ _ hp
    have : IsIso ((hoFunctor hS).map ((tensorLeftCat C).map p)) :=
      Localization.inverts (toHoEnrichedCat S) _ _ hp'
    have hy' : BifibrantHom.precomp hS ((hoFunctor hS).map ((tensorLeftCat C).map p)) y ∈
        BifibrantHomSupportedIn hS (tensorObj S C D') U :=
      precomp_mem_bifibrantHomSupportedIn hS _ hy
    rcases hy' with ⟨U₀, hU₀s, hU₀, hU₀U, γ, hγEq⟩
    obtain ⟨z', hz'⟩ := (bijective_compEvaluation hS hA hAe C hP D').2
      (Quot.mk _ (ChunkHom.mk U₀ hU₀ γ))
    induction z' using Quot.ind with | mk x => ?_
    obtain ⟨V, hV, hom⟩ := x
    obtain ⟨g, rfl⟩ := exists_shrinkTarget_eq hS hAe' V D' (inferInstance : IsCofibrant D') hom
    have hz'' := hz'
    change Quot.mk _ (compEvaluationRep hS hA hAe C hP (ChunkHom.ofFunctor hS V hV g)) = _ at hz''
    rw [compEvaluationRep_ofFunctor] at hz''
    obtain ⟨Z, hZs, hEZ, hUZ, hZ, he⟩ := chunkHom_rel_of_eq hS hA hAe hz''
    change (hoFunctor hS).map (shrinkTarget _) ≫ _ = _ at he
    rw [← Functor.map_comp, shrinkTarget_comp_smallMap] at he
    have hgU (d : D') : diagramsIn S C U (g.obj d).obj := by
      intro c
      let G : EnrichedFunctor S (tensorObj S C D') (bifibrantPart Z).FullSubcategory :=
        (corestrict (uncurry (g.comp S (fullSubcategoryInclusion S _))) (bifibrantPart _)
          (fun X ↦ evaluationChunk_values hS hA hAe C hP V (g.obj X.2) X.1)).comp S
          (bifibrantInclusion S hEZ)
      have hess := ((fullyFaithful_classes hS (smallMap (bifibrantInclusion S hUZ))
        (fun x y ↦ smallMap_bifibrantInclusion_map_weakEquivalence hUZ x y)
        (tensorObj S C D')).2 _).1 ⟨γ, he.symm⟩
      let xo : enrichedHo (tensorObj S C D') :=
        ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase S) (tensorObj S C D'))
          (⟨c, d⟩ : EnrichedTensor C D')
      obtain ⟨e₁⟩ := inducedHoFunctor_map hW (shrinkTarget G)
      obtain ⟨u, ⟨e₂⟩⟩ := hess _ ⟨xo, ⟨Iso.refl _⟩⟩
      obtain ⟨e₃⟩ := nonempty_iso_of_enrichedHo_iso (hAe.modelTensors hAe.tensored.some)
        (e₂ ≪≫ e₁.app xo)
      have h₁ : (originalObject S _ ((shrinkTarget G).obj ⟨c, d⟩)).obj =
          (g.obj d).obj.toEnrichedFunctor.obj c :=
        congrArg ObjectProperty.FullSubcategory.obj ((equivShrink _).symm_apply_apply _)
      have h₂ : (originalObject S _ ((smallMap (bifibrantInclusion S hUZ)).obj
          (ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase S) _) u))).obj =
          (originalObject S _ (ForgetEnrichment.to _
            (C := TransportEnrichment (homotopyBase S) _) u)).obj :=
        congrArg ObjectProperty.FullSubcategory.obj ((equivShrink _).symm_apply_apply _)
      have huU : U (originalObject S _ (ForgetEnrichment.to _
          (C := TransportEnrichment (homotopyBase S) _) u)).obj :=
        hU₀U _ (originalObject S _ (ForgetEnrichment.to _
          (C := TransportEnrichment (homotopyBase S) _) u)).property.1
      exact hSat huU ⟨eqToIso (congrArg (Q[A]).obj h₂.symm) ≪≫ e₃ ≪≫
        eqToIso (congrArg (Q[A]).obj h₁)⟩
    -- Enlarge `{g.obj d | d : D'}` to a small chunk `W ≤ diagramsIn S C U` in `AC`.
    let seed : ObjectProperty AC := ObjectProperty.ofObj (fun d : D' ↦ (g.obj d).obj)
    obtain ⟨W, hseedW, hWs, hW, hWess⟩ := exists_smallChunk (isChunk_top hS hA' hAe') seed
    have hWU : W ≤ diagramsIn S C U := by
      intro F hF
      obtain ⟨F₀, hF₀, ⟨e⟩⟩ := hWess F hF
      rcases hF₀ with ⟨d⟩
      exact isHomotopySaturated_diagramsIn C hP hSat (hgU d) ⟨e.symm⟩
    let gW : EnrichedFunctor S D' (bifibrantPart W).FullSubcategory :=
      { obj d := ⟨(g.obj d).obj, hseedW _ (ObjectProperty.ofObj_apply _ d), (g.obj d).property.2⟩
        map := g.map
        map_id := g.map_id
        map_comp := g.map_comp }
    have hz'Eq : (Quot.mk _ (ChunkHom.ofFunctor hS V hV g) : BifibrantHom S hS D' AC) =
        Quot.mk _ (ChunkHom.ofFunctor hS W hW gW) := by
      obtain ⟨M, hMs, hMX, hM⟩ := exists_chunk hS hA' hAe'
        (Shrink.{w} V.FullSubcategory ⊕ Shrink.{w} W.FullSubcategory)
        (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun i ↦ ((equivShrink _).symm i).obj))
      have hVM : V ≤ M := fun X hX ↦ by simpa using hMX (Sum.inl (equivShrink _ ⟨X, hX⟩))
      have hWM : W ≤ M := fun X hX ↦ by simpa using hMX (Sum.inr (equivShrink _ ⟨X, hX⟩))
      refine Quot.sound ⟨M, hMs, hVM, hWM, hM, ?_⟩
      change (hoFunctor hS).map (shrinkTarget g) ≫
          (hoFunctor hS).map (smallMap (bifibrantInclusion S hVM)) =
        (hoFunctor hS).map (shrinkTarget gW) ≫
          (hoFunctor hS).map (smallMap (bifibrantInclusion S hWM))
      rw [← Functor.map_comp, ← Functor.map_comp, shrinkTarget_comp_smallMap,
        shrinkTarget_comp_smallMap]
      congr 2
    let z := BifibrantHom.precomp hS (inv ((hoFunctor hS).map p))
      (Quot.mk _ (ChunkHom.ofFunctor hS W hW gW))
    refine ⟨z, precomp_mem_bifibrantHomSupportedIn hS _ ⟨W, inferInstance, hW, hWU, _, rfl⟩, ?_⟩
    apply (BifibrantHom.precomp_bijective (B := A) hS
      ((hoFunctor hS).map ((tensorLeftCat C).map p))).1
    rw [← compEvaluation_precomp hS hA hAe C hP p z]
    dsimp only [z]
    rw [BifibrantHom.precomp_precomp, IsIso.hom_inv_id, BifibrantHom.precomp_id, ← hz'Eq]
    change compEvaluation hS hA hAe C hP D' (Quot.mk _ (ChunkHom.ofFunctor hS V hV g)) = _ at hz'
    exact hz'.trans hγEq.symm

end SaturatedRepair

/-! ### 3. Cofibrant-index repair via `@Yonoha`'s explicit `V`-enlargement (`#3400#issuecomment-8076526872`) -/

section CofibrantEnlargementRepair

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]

variable (hS : IsExcellentModelCategory S)
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
  (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C A)]
  (hP : IsProjectiveModel S C A)

local notation "AC" => EnrichedFunctorCategory S C A

include hS hA hAe hP in
/-- **Statement `(†)` for small cofibrant `C` and any small `C`-chunk `U`**, proved via
`@Yonoha`'s explicit `V`-enlargement argument (`#3400#issuecomment-8076526872`):
let `V` be the small full subcategory spanned by `U` and the values of `F`, enlarge `V` to a small
`C`-chunk `U'` with the same essential image as `V` (hence as `U`) via Lemma A.3.4.15, invert the
weak equivalence `U° → U'°` directly via Remark A.3.4.3 (`smallMap_bifibrantInclusion_weakEquivalence`),
lift to an enriched functor `f : C → U°` by cofibrancy of `C` and fibrancy of `U°`, apply
Lemma A.3.4.10 `(1) ⇒ (2)` inside `U'`, and take a bifibrant replacement in `U^C`. -/
theorem hasChunkDiagramRepresentatives_of_isCofibrant_via_enlargement
    (hC : letI := hS.enrichedModel; IsCofibrant C)
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U) :
    HasChunkDiagramRepresentatives C U := by
  let := hS.enrichedModel
  have : IsCofibrant (𝟙_ S) := hS.allCofibrant _
  intro F hFc hFf hF
  -- Step 1: Form `V = U ∪ im(F)` and enlarge to a small `C`-chunk `U'` with the same essential image.
  obtain ⟨U', hU's, hU'X, hU', hU'ess⟩ := diagramChunkEnlargement hS A hA hAe C hC hP
    (Shrink.{w} U.FullSubcategory ⊕ C)
    (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun c ↦ F.toEnrichedFunctor.obj c))
  have hUU' : U ≤ U' := fun X hX ↦ by simpa using hU'X (Sum.inl (equivShrink _ ⟨X, hX⟩))
  -- Step 2: `U° → U'°` is a weak equivalence by Remark A.3.4.3 (`smallMap_bifibrantInclusion_weakEquivalence`).
  have hSameImg : ∀ X, U' X → ∃ Y, U Y ∧ Nonempty ((Q[A]).obj Y ≅ (Q[A]).obj X) := by
    intro X hX
    obtain ⟨j, ⟨e⟩⟩ := hU'ess X hX
    rcases j with i | c
    · exact ⟨((equivShrink _).symm i).obj, ((equivShrink _).symm i).property, ⟨e.symm⟩⟩
    · obtain ⟨Y, hY, ⟨eY⟩⟩ := hF c
      exact ⟨Y, hY, ⟨eY.symm ≪≫ e.symm⟩⟩
  have hw : weakEquivalences (EnrichedCat.{w, u, w} S)
      (smallMap (bifibrantInclusion S hUU')) := by
    rw [hS.enrichedModel_weakEquivalences]
    exact smallMap_bifibrantInclusion_weakEquivalence (hAe.modelTensors hAe.tensored.some) hUU'
      hSameImg
      (fun X hX ↦ hU.1.exists_cofibrantReplacement X hX)
      (fun X hX ↦ hU.1.exists_fibrantReplacement X hX)
  have : IsIso ((hoFunctor hS).map (smallMap (bifibrantInclusion S hUU'))) :=
    Localization.inverts (toHoEnrichedCat S) _ _ hw
  -- Step 3: Invert `U° → U'°` in `hCat_S` and lift to an actual enriched functor `f : C → U°`.
  let F' : EnrichedFunctor S C (bifibrantPart U').FullSubcategory :=
    { obj x := ⟨F.toEnrichedFunctor.obj x, hU'X (Sum.inr x),
        bifibrant_values hS C hAe hA hP F hFc hFf x⟩
      map := F.toEnrichedFunctor.map
      map_id := F.toEnrichedFunctor.map_id
      map_comp := F.toEnrichedFunctor.map_comp }
  let φ := (hoFunctor hS).map (shrinkTarget F') ≫
    inv ((hoFunctor hS).map (smallMap (bifibrantInclusion S hUU')))
  obtain ⟨f, hf⟩ := exists_shrinkTarget_eq hS hAe U C hC φ
  have hφ : (hoFunctor hS).map (shrinkTarget (f.comp S (bifibrantInclusion S hUU'))) =
      (hoFunctor hS).map (shrinkTarget F') := by
    rw [← shrinkTarget_comp_smallMap, Functor.map_comp, hf]
    simp only [φ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  -- Step 4: Apply Lemma A.3.4.10 `(1) ⇒ (2)` inside `U'` and take bifibrant replacement in `U^C`.
  obtain ⟨e⟩ := diagram_iso_of_localized_eq hS hAe C hP hC U' hU'.1 _ _ hφ
  rw [underlyingDiagram_comp_bifibrantInclusion] at e
  have hfMem : diagramsIn S C U (underlyingDiagram S f) := fun x ↦ (f.obj x).property.1
  obtain ⟨Y, p, hY, hYc, hp⟩ := hU.2.exists_cofibrantReplacement _ hfMem
  obtain ⟨Z, j, hZ, hZf, hj⟩ := hU.2.exists_fibrantReplacement Y hY
  have : Cofibration j := (cofibration_iff _).2 hj.1
  have : IsCofibrant Z := isCofibrant_of_cofibration j
  refine ⟨Z, ⟨hZ, inferInstance, hZf⟩, ⟨?_⟩⟩
  have eF : underlyingDiagram S F' = F := rfl
  exact (eqToIso (congrArg (Q[AC]).obj eF)).symm ≪≫ e.symm ≪≫
    (Localization.isoOfHom (Q[AC]) (weakEquivalences _) p hp.2).symm ≪≫
      Localization.isoOfHom (Q[AC]) (weakEquivalences _) j hj.2

/-- **HTT Corollary A.3.4.14 (cofibrant-index small-chunk repair, Hub `#3400`).**
Recovered from the exact criterion and `@Yonoha`'s explicit `V`-enlargement proof of `(†)`. -/
theorem bijective_compChunkEvaluation_of_isCofibrant
    (hC : letI := hS.enrichedModel; IsCofibrant C)
    (U : ObjectProperty A) [Small.{w} U.FullSubcategory] (hU : IsDiagramChunk S C U)
    (D : EnrichedCat.{w, u, w} S) :
    Function.Bijective (compChunkEvaluation hS hA hAe C hP U D) :=
  bijective_compChunkEvaluation_of_hasChunkDiagramRepresentatives hS hA hAe C hP U hU
    (hasChunkDiagramRepresentatives_of_isCofibrant_via_enlargement hS hA hAe C hP hC U hU) D

end CofibrantEnlargementRepair

end EvaluationMap

/-! ### 4. `@Yonoha`'s orbit-cardinality criterion & sharp enlargement bound (`#3400#issuecomment-8045009596`) -/

namespace ChunkStrictActions

variable {G : Type u} [Group G] {I : Type v₁} [MulAction G I] (P : I → Type v₂)

/-- The orbit-cardinality invariance condition on fibers `P i` under `G ↷ I`. -/
def OrbitCardInvariant : Prop :=
  ∀ (g : G) (i : I), Cardinal.mk (P (g • i)) = Cardinal.mk (P i)

/-- Normalized label presentation `{ (i, (c, q)) | c = #(P i) }` used to lift a component action
strictly whenever fiber cardinalities are orbit-invariant (`@Yonoha`, `#3400#issuecomment-8045009596`). -/
abbrev NormalizedLabels :=
  { z : I × (Σ c : Cardinal.{v₂}, c.out) // z.2.1 = Cardinal.mk (P z.1) }

/-- Equivalence between `Σ i, P i` and `NormalizedLabels P`. -/
def normalizedLabelEquiv : (Σ i, P i) ≃ NormalizedLabels P where
  toFun x := ⟨(x.1, ⟨Cardinal.mk (P x.1), Cardinal.outMkEquiv.symm x.2⟩), rfl⟩
  invFun z := ⟨z.1.1, Cardinal.outMkEquiv (cast (congrArg (fun c : Cardinal.{v₂} ↦ c.out) z.2)
    z.1.2.2)⟩
  left_inv := by rintro ⟨i, x⟩; simp
  right_inv := by
    rintro ⟨⟨i, ⟨c, a⟩⟩, h⟩
    change c = Cardinal.mk (P i) at h
    subst c
    simp

/-- Strict `G`-action on `NormalizedLabels P` moving only the component index. -/
def normalizedLabelAct (h : OrbitCardInvariant (G := G) P) (g : G) (z : NormalizedLabels P) :
    NormalizedLabels P :=
  ⟨(g • z.1.1, z.1.2), z.2.trans (h g z.1.1).symm⟩

theorem normalizedLabelAct_one (h : OrbitCardInvariant (G := G) P) (z : NormalizedLabels P) :
    normalizedLabelAct P h 1 z = z :=
  Subtype.ext (Prod.ext (one_smul G _) rfl)

theorem normalizedLabelAct_mul (h : OrbitCardInvariant (G := G) P) (g k : G)
    (z : NormalizedLabels P) :
    normalizedLabelAct P h (g * k) z =
      normalizedLabelAct P h g (normalizedLabelAct P h k z) :=
  Subtype.ext (Prod.ext (mul_smul _ _ _) rfl)

/-- The strict `G`-action on `Σ i, P i` obtained by conjugating `normalizedLabelAct`. -/
@[instance_reducible] def liftedAction (h : OrbitCardInvariant (G := G) P) :
    MulAction G (Σ i, P i) where
  smul g x := (normalizedLabelEquiv P).symm (normalizedLabelAct P h g (normalizedLabelEquiv P x))
  one_smul x := (normalizedLabelEquiv P).injective (by
    change (normalizedLabelEquiv P) ((normalizedLabelEquiv P).symm
      (normalizedLabelAct P h 1 (normalizedLabelEquiv P x))) = normalizedLabelEquiv P x
    rw [Equiv.apply_symm_apply]
    exact normalizedLabelAct_one P h _)
  mul_smul g k x := (normalizedLabelEquiv P).injective (by
    change (normalizedLabelEquiv P) ((normalizedLabelEquiv P).symm
      (normalizedLabelAct P h (g * k) (normalizedLabelEquiv P x))) =
      (normalizedLabelEquiv P) ((normalizedLabelEquiv P).symm
        (normalizedLabelAct P h g
          (normalizedLabelEquiv P ((normalizedLabelEquiv P).symm
            (normalizedLabelAct P h k (normalizedLabelEquiv P x))))))
    simp only [Equiv.apply_symm_apply]
    exact normalizedLabelAct_mul P h g k _)

theorem liftedAction_fst (h : OrbitCardInvariant (G := G) P) (g : G) (x : Σ i, P i) :
    ((liftedAction P h).smul g x).1 = g • x.1 := rfl

/-- **Orbit-cardinality criterion (`@Yonoha`, `#3400#issuecomment-8045009596`).**
A strict `G`-action on `Σ i, P i` lifting the given component action `G ↷ I` exists if and only
if fiber cardinalities are constant on every `G`-orbit. -/
theorem strictLift_iff_orbitCardInvariant :
    (∃ A : MulAction G (Σ i, P i), ∀ (g : G) (x : Σ i, P i), (A.smul g x).1 = g • x.1) ↔
      OrbitCardInvariant (G := G) P := by
  constructor
  · rintro ⟨A, hA⟩ g i
    let _ := A
    let eF (j : I) : P j ≃ { x : Σ k, P k // x.1 = j } :=
      { toFun p := ⟨⟨j, p⟩, rfl⟩
        invFun x := cast (congrArg P x.2) x.1.2
        left_inv _ := rfl
        right_inv := by rintro ⟨⟨k, p⟩, h⟩; change k = j at h; subst k; rfl }
    let eT : { x : Σ k, P k // x.1 = i } ≃ { x : Σ k, P k // x.1 = g • i } :=
      { toFun x := ⟨g • x.1, (hA g x.1).trans (congrArg (g • ·) x.2)⟩
        invFun y := ⟨g⁻¹ • y.1, (hA g⁻¹ y.1).trans
          ((congrArg (g⁻¹ • ·) y.2).trans (inv_smul_smul g i))⟩
        left_inv x := Subtype.ext (inv_smul_smul g x.1)
        right_inv y := Subtype.ext (smul_inv_smul g y.1) }
    exact (Cardinal.mk_congr ((eF i).trans (eT.trans (eF (g • i)).symm))).symm
  · intro h
    exact ⟨liftedAction P h, liftedAction_fst P h⟩

/-- The thin groupoid `∐_{i : I} Codisc(P i)` with objects `Σ i, P i` and unique morphism between
objects in the same component. -/
structure ThinGroupoidFiber where
  i : I
  p : P i

instance : Groupoid.{0} (ThinGroupoidFiber P) where
  Hom x y := PLift (x.i = y.i)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  inv f := ⟨f.down.symm⟩

instance (x y : ThinGroupoidFiber P) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (PLift _))

/-- Strict endofunctor of `ThinGroupoidFiber P` realizing `g : G` under `OrbitCardInvariant P`. -/
def strictActionFunctor (h : OrbitCardInvariant (G := G) P) (g : G) :
    ThinGroupoidFiber P ⥤ ThinGroupoidFiber P where
  obj x :=
    let t := (liftedAction P h).smul g ⟨x.i, x.p⟩
    ⟨t.1, t.2⟩
  map f := ⟨congrArg (g • ·) f.down⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem strictActionFunctor_obj_i (h : OrbitCardInvariant (G := G) P) (g : G)
    (x : ThinGroupoidFiber P) :
    (strictActionFunctor P h g |>.obj x).i = g • x.i := rfl

theorem strictActionFunctor_one (h : OrbitCardInvariant (G := G) P) :
    strictActionFunctor P h 1 = 𝟭 (ThinGroupoidFiber P) := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  let _ : MulAction G (Σ i, P i) := liftedAction P h
  change (let t := (1 : G) • (⟨x.i, x.p⟩ : Σ i, P i); ThinGroupoidFiber.mk t.1 t.2) = x
  rw [one_smul]

theorem strictActionFunctor_mul (h : OrbitCardInvariant (G := G) P) (g k : G) :
    strictActionFunctor P h (g * k) =
      strictActionFunctor P h k ⋙ strictActionFunctor P h g := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  let _ : MulAction G (Σ i, P i) := liftedAction P h
  change (let t := (g * k) • (⟨x.i, x.p⟩ : Σ i, P i); ThinGroupoidFiber.mk t.1 t.2) =
    (let t := g • (k • (⟨x.i, x.p⟩ : Σ i, P i)); ThinGroupoidFiber.mk t.1 t.2)
  rw [mul_smul]

/-- Canonical natural isomorphism between any endofunctor of `ThinGroupoidFiber P` inducing `g • ·`
on components and `strictActionFunctor P h g`. -/
def canonicalComparison (h : OrbitCardInvariant (G := G) P) (g : G)
    (F : ThinGroupoidFiber P ⥤ ThinGroupoidFiber P) (hF : ∀ x, (F.obj x).i = g • x.i) :
    F ≅ strictActionFunctor P h g :=
  NatIso.ofComponents (fun x ↦
    { hom := ⟨hF x⟩
      inv := ⟨(hF x).symm⟩
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ })
    (fun _ ↦ Subsingleton.elim _ _)

/-- **Sharp enlargement cardinal lower bound (`@Yonoha`, `#3400#issuecomment-7948787955` &
`#3400#issuecomment-8045009596`).** If an object-injective enlargement `j : Σ i, P i → Σ i, Q i`
preserving component labels receives a strict `G`-action on `Σ i, Q i` lifting `G ↷ I`, then each
receiving fiber `Q i` has cardinality at least `#(P (g • i))` for every `g : G`. -/
theorem enlargement_orbit_card_le {Q : I → Type v₂}
    (j : ∀ i, P i → Q i) (hj : ∀ i, Function.Injective (j i))
    (A : MulAction G (Σ i, Q i)) (hA : ∀ (g : G) (x : Σ i, Q i), (A.smul g x).1 = g • x.1)
    (g : G) (i : I) :
    Cardinal.mk (P (g • i)) ≤ Cardinal.mk (Q i) := by
  have hInv : OrbitCardInvariant (G := G) Q :=
    (strictLift_iff_orbitCardInvariant Q).mp ⟨A, hA⟩
  exact (Cardinal.mk_le_of_injective (hj (g • i))).trans (hInv g i).le

end ChunkStrictActions

/-! ### 5. Local presentability of `Cat.{w, w}` -/

section CatPresentability

/-- Local presentability transfers across any equivalence of categories. -/
theorem isLocallyPresentable_of_equivalence {C : Type u} [Category.{v₁} C]
    {D : Type a} [Category.{v₂} D] (e : C ≌ D) [IsLocallyPresentable.{w} C] :
    IsLocallyPresentable.{w} D := by
  obtain ⟨κ, hκ, hC⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  have : HasColimitsOfSize.{w, w} D :=
    ⟨fun J _ ↦ Adjunction.hasColimitsOfShape_of_equivalence e.inverse⟩
  have : LocallySmall.{w} D := locallySmall_of_faithful e.inverse
  obtain ⟨P, hPs, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator.{w} C κ
  let Q : ObjectProperty D := ObjectProperty.ofObj (fun x : P.FullSubcategory ↦ e.functor.obj x.obj)
  have hQsmall : ObjectProperty.Small.{w} Q := inferInstance
  have hQpres : Q ≤ isCardinalPresentable D κ := by
    rintro _ ⟨x⟩
    have : IsCardinalPresentable x.obj κ := hP.le_isCardinalPresentable x.obj x.property
    exact isCardinalPresentable_of_equivalence x.obj κ e
  have hQgen : Q.IsCardinalFilteredGenerator κ :=
    { le_isCardinalPresentable := hQpres
      exists_colimitsOfShape Y := by
        obtain ⟨J, hJ, hF, ⟨p⟩⟩ := hP.exists_colimitsOfShape (e.inverse.obj Y)
        let := hJ
        let c : Cocone (p.diag ⋙ e.functor) :=
          { pt := Y
            ι :=
              { app j := e.functor.map (p.ι.app j) ≫ e.counitIso.hom.app Y
                naturality i j f := by
                  dsimp
                  rw [← Category.assoc, ← e.functor.map_comp, p.ι.naturality]
                  simp } }
        have hc : IsColimit c :=
          IsColimit.ofIsoColimit (isColimitOfPreserves e.functor p.isColimit)
            (Cocone.ext (e.counitIso.app Y) (fun _ ↦ rfl))
        exact ⟨J, hJ, hF, ⟨{
          diag := p.diag ⋙ e.functor
          ι := c.ι
          isColimit := hc
          prop_diag_obj := fun j ↦
            ObjectProperty.ofObj_apply (fun x : P.FullSubcategory ↦ e.functor.obj x.obj)
              ⟨p.diag.obj j, p.prop_diag_obj j⟩ }⟩⟩ }
  exact ⟨κ, hκ, { toHasCardinalFilteredGenerator := hQgen.hasCardinalFilteredGenerator
                  toHasColimitsOfSize := inferInstance }⟩

/-- Wrapper type carrying the `Type w`-enrichment of a small category `C : Cat.{w, w}` without
typeclass diamonds. -/
structure CatAsEnriched (C : Cat.{w, w}) : Type w where
  val : C

instance (C : Cat.{w, w}) : EnrichedCategory (Type w) (CatAsEnriched C) where
  Hom X Y := X.val ⟶ Y.val
  id X := ↾fun _ ↦ 𝟙 X.val
  comp X Y Z := ↾fun p ↦ p.1 ≫ p.2
  id_comp X Y := by ext f; exact Category.id_comp f
  comp_id X Y := by ext f; exact Category.comp_id f
  assoc W X Y Z := by ext ⟨f, g, h⟩; exact Category.assoc f g h

/-- Wrapper type carrying the `SmallCategory` structure of a `Type w`-enriched category without
typeclass diamonds. -/
structure EnrichedAsCat (C : EnrichedCat.{w, w + 1, w} (Type w)) : Type w where
  val : C

instance (C : EnrichedCat.{w, w + 1, w} (Type w)) : SmallCategory (EnrichedAsCat C) where
  Hom X Y := (X.val ⟶[Type w] Y.val)
  id X := (eId (Type w) X.val) (PUnit.unit : 𝟙_ (Type w))
  comp {X Y Z} f g := (eComp (Type w) X.val Y.val Z.val)
    ((f, g) : (X.val ⟶[Type w] Y.val) ⊗ (Y.val ⟶[Type w] Z.val))
  id_comp {X Y} f := ConcreteCategory.congr_hom (e_id_comp (Type w) X.val Y.val) f
  comp_id {X Y} f := ConcreteCategory.congr_hom (e_comp_id (Type w) X.val Y.val) f
  assoc {W X Y Z} f g h :=
    ConcreteCategory.congr_hom (e_assoc (Type w) W.val X.val Y.val Z.val)
      ((f, (g, h)) : (W.val ⟶[Type w] X.val) ⊗ ((X.val ⟶[Type w] Y.val) ⊗ (Y.val ⟶[Type w] Z.val)))

/-- Helper functor `Cat.{w, w} ⥤ EnrichedCat.{w, w + 1, w} (Type w)`. -/
def catToEnrichedCatType : Cat.{w, w} ⥤ EnrichedCat.{w, w + 1, w} (Type w) where
  obj C := EnrichedCat.of (Type w) (CatAsEnriched C)
  map {C D} F :=
    { obj X := ⟨F.toFunctor.obj X.val⟩
      map X Y := ↾fun (f : X.val ⟶ Y.val) ↦ F.toFunctor.map f
      map_id X := by ext _; exact F.toFunctor.map_id X.val
      map_comp X Y Z := by ext ⟨f, g⟩; exact F.toFunctor.map_comp f g }
  map_id _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by ext f; rfl)
  map_comp _ _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by ext f; rfl)

/-- Helper functor `EnrichedCat.{w, w + 1, w} (Type w) ⥤ Cat.{w, w}`. -/
def enrichedCatTypeToCat : EnrichedCat.{w, w + 1, w} (Type w) ⥤ Cat.{w, w} where
  obj C := Cat.of (EnrichedAsCat C)
  map {C D} F :=
    Cat.Hom.ofFunctor
      { obj X := ⟨F.obj X.val⟩
        map {X Y} f := F.map X.val Y.val f
        map_id X := ConcreteCategory.congr_hom (F.map_id X.val) (PUnit.unit : 𝟙_ (Type w))
        map_comp {X Y Z} f g :=
          ConcreteCategory.congr_hom (F.map_comp X.val Y.val Z.val)
            ((f, g) : (X.val ⟶[Type w] Y.val) ⊗ (Y.val ⟶[Type w] Z.val)) }
  map_id _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl))
  map_comp _ _ := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl))

/-- Equivalence between `Cat.{w, w}` and `EnrichedCat.{w, w + 1, w} (Type w)`. -/
def catEquivEnrichedCatType : Cat.{w, w} ≌ EnrichedCat.{w, w + 1, w} (Type w) where
  functor := catToEnrichedCatType
  inverse := enrichedCatTypeToCat
  unitIso := NatIso.ofComponents (fun C ↦
    { hom := Cat.Hom.ofFunctor (C := C) (D := Cat.of (EnrichedAsCat (EnrichedCat.of (Type w) (CatAsEnriched C))))
        { obj x := ⟨⟨x⟩⟩, map f := f, map_id _ := rfl, map_comp _ _ := rfl }
      inv := Cat.Hom.ofFunctor (C := Cat.of (EnrichedAsCat (EnrichedCat.of (Type w) (CatAsEnriched C)))) (D := C)
        { obj x := x.val.val, map f := f, map_id _ := rfl, map_comp _ _ := rfl }
      hom_inv_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl))
      inv_hom_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)) })
    (fun _ ↦ Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)))
  counitIso := NatIso.ofComponents (fun C ↦
    { hom :=
        { obj x := x.val.val
          map _ _ := 𝟙 _
          map_id _ := rfl
          map_comp _ _ _ := rfl }
      inv :=
        { obj x := ⟨⟨x⟩⟩
          map _ _ := 𝟙 _
          map_id _ := rfl
          map_comp _ _ _ := rfl }
      hom_inv_id := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by ext f; rfl)
      inv_hom_id := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by ext f; rfl) })
    (fun _ ↦ EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by ext f; rfl))
  functor_unitIso_comp _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by ext f; rfl)

/-- `Cat.{w, w}` is locally presentable (via `Cat.{w, w} ≌ EnrichedCat.{w, w + 1, w} (Type w)`
and `EnrichedCocompleteness.locallyPresentable`). -/
theorem isLocallyPresentable_cat : IsLocallyPresentable.{w} Cat.{w, w} := by
  have : IsLocallyPresentable.{w} (EnrichedCat.{w, w + 1, w} (Type w)) :=
    EnrichedCocompleteness.locallyPresentable
  exact isLocallyPresentable_of_equivalence catEquivEnrichedCatType.{w}.symm

end CatPresentability

end

end HigherToposTheory.EnrichedModel
