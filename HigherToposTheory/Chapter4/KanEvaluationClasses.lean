module

public import HigherToposTheory.Chapter3.EnrichedModel.DiagramClasses
public import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramComparison
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramUncurrying
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration

/-!
# Proposition A.3.4.13 over Kan complexes

[HTT Proposition A.3.4.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=908),
April 9, 2017, printed p. 890, for the excellent model category of Kan complexes.

Let `A` be a combinatorial simplicial model category and `C` a small simplicial category, with
`A^C` carrying the projective model structure. The evaluation map `e : (A^C)° ⊗ C → A°`
(written here as `C ⊗ (A^C)° → A°`, with `C` as the first factor) has the following property:
for every small simplicial category `D`, composition with `e` induces a
bijection `Hom_{hCat_Δ}(D, (A^C)°) → Hom_{hCat_Δ}(C ⊗ D, A°)`
(`bijective_compEvaluation_kan`). The tensor product `C ⊗ D` of simplicial categories is the
product `SimplicialCategoryProduct.obj C D`, with `C` as the first factor.

## Formulation

As in Proposition A.3.4.12 (`Chapter3/EnrichedModel/DiagramClasses`), the large categories
`(A^C)°` and `A°` enter through chunks: `Hom_{hCat_Δ}(D, (A^C)°)` is
`BifibrantHom SSet _ D (A^C)` and `Hom_{hCat_Δ}(C ⊗ D, A°)` is `BifibrantHom SSet _ (C ⊗ D) A`.
For a chunk `U ⊆ A^C` with a small set of objects we choose a chunk `W ⊆ A` with a small set of
objects containing all values of the diagrams in `U` (Lemma A.3.4.15, `exists_chunk_kan`, from
`EnrichedChunk.exists_smallChunk` and Example A.3.4.4, `isChunk_top`). The
evaluation `C ⊗ U° → W°` is `evaluationHom`. Composition with `e` sends the class of a map
`g : D → U°` of `hCat_Δ` to the class of `C ⊗ D → C ⊗ U° → W°`, where `C ⊗ -` is the functor
`hoProductLeft` induced on `hCat_Δ` by the product with `C`, which preserves weak equivalences
(`map_bergnerWeakEquivalences`). This is `compEvaluation`; it does not depend on the choices
(`compEvaluationRep_rel`).

## Proof

As in the printed proof, Proposition A.3.4.12 identifies both sides with `π₀ A^{C ⊗ D}`: the
source with `π₀ (A^C)^D`, the target with `π₀ A^{C ⊗ D}`, and currying identifies these two
sets (`uncurryClasses`). On a representative `g : D → U°` by an actual simplicial functor,
composition with `e` is the uncurried diagram (`compEvaluationRep_ofFunctor`,
`underlyingDiagram_evaluate`). Such representatives exist when `D` is cofibrant; a general `D`
is reduced to its cofibrant replacement `D' → D`, using that `C ⊗ D' → C ⊗ D` is again a weak
equivalence.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory

universe s a b

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option quotPrecheck false

open EnrichedChunk StrictSimplicialDiagrams SimplicialCategoryProduct
open scoped EnrichedChunk

/-! ### The model structure of A.3.2.4 for Kan complexes -/

/-- The weak saturation of the Bergner generators is the class of maps with the left
lifting property against the maps with the right lifting property against them. -/
theorem weakSaturation_bergnerGenerators :
    weakSaturation.{s} JoyalBergner.bergnerGenerators.{s} =
      JoyalBergner.bergnerGenerators.{s}.rlp.llp := by
  obtain ⟨M, -, hC, -, -, -, -⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{s}
  let := M
  have hr : (weakSaturation.{s} JoyalBergner.bergnerGenerators.{s}).rlp =
      JoyalBergner.bergnerGenerators.{s}.rlp :=
    le_antisymm (antitone_rlp (le_weakSaturation _))
      ((le_llp_iff_le_rlp _ _).1 (weakSaturation_le (le_llp_rlp _)))
  rw [← hr, ← hC, cofibrations_rlp, trivialFibrations_llp]

attribute [local instance] kanQuillenModelCategory isMonoidal_weakEquivalences_kan

/-- The cofibrations of the model structure of A.3.2.4 for Kan complexes are the
Bergner cofibrations. -/
theorem kan_enrichedModel_cofibrations :
    letI := isExcellentModelCategory_kan.{s}.enrichedModel
    cofibrations SmallSimplicialCategory.{s} =
      weakSaturation.{s} JoyalBergner.bergnerGenerators := by
  rw [weakSaturation_bergnerGenerators, ← enrichedCofibrations_kan]
  exact isExcellentModelCategory_kan.enrichedModel_cofibrations

/-- The weak equivalences of the model structure of A.3.2.4 for Kan complexes are the
Bergner weak equivalences. -/
theorem kan_enrichedModel_weakEquivalences :
    letI := isExcellentModelCategory_kan.{s}.enrichedModel
    weakEquivalences SmallSimplicialCategory.{s} = JoyalBergner.bergnerWeakEquivalences := by
  rw [← enrichedWeakEquivalences_kan]
  exact isExcellentModelCategory_kan.enrichedModel_weakEquivalences

/-- A model structure is determined by its fibrations and weak equivalences. -/
private theorem modelCategory_eq_of_classes {B : Type*} [Category* B] {M₁ M₂ : ModelCategory B}
    (hf : (letI := M₁; fibrations B) = (letI := M₂; fibrations B))
    (hw : (letI := M₁; weakEquivalences B) = (letI := M₂; weakEquivalences B)) : M₁ = M₂ := by
  have hc : (letI := M₁; cofibrations B) = (letI := M₂; cofibrations B) := by
    have h₁ := (letI := M₁; trivialFibrations_llp (C := B))
    have h₂ := (letI := M₂; trivialFibrations_llp (C := B))
    refine h₁.symm.trans (Eq.trans ?_ h₂)
    change MorphismProperty.llp ((letI := M₁; fibrations B) ⊓ (letI := M₁; weakEquivalences B)) =
      MorphismProperty.llp ((letI := M₂; fibrations B) ⊓ (letI := M₂; weakEquivalences B))
    rw [hf, hw]
  rcases M₁ with ⟨⟨f₁⟩, ⟨c₁⟩, ⟨w₁⟩⟩
  rcases M₂ with ⟨⟨f₂⟩, ⟨c₂⟩, ⟨w₂⟩⟩
  change f₁ = f₂ at hf
  change c₁ = c₂ at hc
  change w₁ = w₂ at hw
  subst hf hc hw
  rfl

local instance : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}

local instance : HasLimitsOfSize.{0, 0} SSet.{s} :=
  isExcellentModelCategory_kan.{s}.hasLimitsOfSize₀

local instance (X : SSet.{s}) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorLeft X
  preservesColimitsOfSize_shrink _

local instance (X : SSet.{s}) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorRight X
  preservesColimitsOfSize_shrink _

local instance : ModelCategory SmallSimplicialCategory.{s} :=
  isExcellentModelCategory_kan.{s}.enrichedModel

local notation "L" => toHoEnrichedCat SSet

/-! ### The product with `C` on `hCat_Δ` -/

section Product

variable (C : SmallSimplicialCategory.{s})

theorem productLeft_inverts_kan :
    (weakEquivalences SmallSimplicialCategory.{s}).IsInvertedBy (productLeft C ⋙ L) := by
  intro X Y f hf
  apply Localization.inverts L (weakEquivalences _)
  rw [kan_enrichedModel_weakEquivalences] at hf ⊢
  exact map_bergnerWeakEquivalences (𝟙 C) f (JoyalBergner.bergnerWeakEquivalences.id_mem C) hf

/-- The functor `C ⊗ -` on `hCat_Δ`. -/
def hoProductLeft : HoEnrichedCat SSet.{s} ⥤ HoEnrichedCat SSet.{s} :=
  Localization.lift (productLeft C ⋙ L) (productLeft_inverts_kan C) L

/-- `C ⊗ -` on `hCat_Δ` is induced by the product with `C`. -/
def hoProductLeftIso : L ⋙ hoProductLeft C ≅ productLeft C ⋙ L :=
  Localization.fac (productLeft C ⋙ L) (productLeft_inverts_kan C) L

variable {C}

/-- `C ⊗ -` on maps `D → E` of `hCat_Δ`, with the actual products as source and target. -/
def productLeftHom {D E : SmallSimplicialCategory.{s}} (f : (L).obj D ⟶ (L).obj E) :
    (L).obj (obj C D) ⟶ (L).obj (obj C E) :=
  (hoProductLeftIso C).inv.app D ≫ (hoProductLeft C).map f ≫ (hoProductLeftIso C).hom.app E

theorem productLeftHom_comp {D E F : SmallSimplicialCategory.{s}} (f : (L).obj D ⟶ (L).obj E)
    (g : (L).obj E ⟶ (L).obj F) :
    productLeftHom (C := C) (f ≫ g) = productLeftHom f ≫ productLeftHom g := by
  simp [productLeftHom]

theorem productLeftHom_map {D E : SmallSimplicialCategory.{s}} (f : D ⟶ E) :
    productLeftHom (C := C) ((L).map f) = (L).map (SimplicialCategoryProduct.map (𝟙 C) f) := by
  let e := hoProductLeftIso C
  change e.inv.app D ≫ (L ⋙ hoProductLeft C).map f ≫ e.hom.app E = _
  rw [← e.inv.naturality_assoc f, e.inv_hom_id_app, Category.comp_id]
  rfl

end Product

/-! ### Chunks, values and the diagram model structures -/

section Chunks

variable {A : Type a} [Category.{s} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A]

/-- **HTT Lemma A.3.4.15** for the unit category, in the form used here: every small family of
objects of a combinatorial simplicial model category lies in a chunk with a small set of
objects. -/
theorem exists_chunk_kan (hA : IsCombinatorialModelCategory.{s} A)
    (hAe : IsEnrichedModelCategory SSet.{s} A) (ι : Type s) (X : ι → A) :
    ∃ U : ObjectProperty A, Small.{s} U.FullSubcategory ∧ (∀ i, U (X i)) ∧
      IsChunk SSet.{s} U := by
  obtain ⟨V, hUV, hVs, hV, -⟩ := exists_smallChunk
    (isChunk_top isExcellentModelCategory_kan hA hAe) (ObjectProperty.ofObj X)
  exact ⟨V, inferInstance, fun i ↦ hUV _ (ObjectProperty.ofObj_apply X i), hV⟩

variable (C : SmallSimplicialCategory.{s})
  [P : ModelCategory (EnrichedFunctorCategory SSet.{s} C A)]

/-- The values of a fibrant-cofibrant object of `A^C` (projective model structure) are
fibrant-cofibrant. -/
theorem bifibrant_values_kan (hAe : IsEnrichedModelCategory SSet.{s} A)
    (hA : IsCombinatorialModelCategory.{s} A) (hP : IsProjectiveModel SSet.{s} C A)
    (F : EnrichedFunctorCategory SSet.{s} C A) (hc : IsCofibrant F) (hf : IsFibrant F) (x : C) :
    IsCofibrant (F.toEnrichedFunctor.obj x) ∧ IsFibrant (F.toEnrichedFunctor.obj x) := by
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  have := hA.isLocallyPresentable
  obtain ⟨I, hIs, hI⟩ := hA.exists_generatingCofibrations
  have hIr : I.rlp = trivialFibrations A := by
    rw [← rlp_weakSaturation.{s}, ← hI, cofibrations_rlp]
  have hcof : cofibrations (EnrichedFunctorCategory SSet.{s} C A) ≤
      EnrichedFunctorCategory.injectiveCofibrations := by
    rw [hP.cofibrations_eq]
    exact (enrichedDiagramCofibrationGeneration T R isExcellentModelCategory_kan.allCofibrant hT
      _ hP.cofibrations_eq I hIr).2.1
  exact ⟨isCofibrant_values R hcof F x, isFibrant_values T hP.fibrations_eq.le F x⟩

/-- `A^C` with the projective model structure is a combinatorial simplicial model category. -/
theorem diagram_isCombinatorial_kan (hA : IsCombinatorialModelCategory.{s} A)
    (hAe : IsEnrichedModelCategory SSet.{s} A) (hP : IsProjectiveModel SSet.{s} C A) :
    IsCombinatorialModelCategory.{s} (EnrichedFunctorCategory SSet.{s} C A) ∧
      IsEnrichedModelCategory SSet.{s} (EnrichedFunctorCategory SSet.{s} C A) := by
  have hPf := hP.fibrations_eq
  have hPw := hP.weakEquivalences_eq
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1 hAe
  have := hA.isLocallyPresentable
  obtain ⟨I, K, _, _, -, -, hI, hK⟩ := hA.exists_generators
  obtain ⟨P', -, K', L', -, -, hD, ⟨-, hw, hf, hcg, htg, he⟩, -⟩ :=
    exists_compatibleEnrichedDiagramModelStructures (C := C) T R
      isExcellentModelCategory_kan.allCofibrant hT I K hI hK
  have hM : P' = P := modelCategory_eq_of_classes (hf.trans hPf.symm) (hw.trans hPw.symm)
  subst hM
  exact ⟨⟨hD, ⟨_, inferInstance, hcg⟩, ⟨_, inferInstance, htg⟩⟩, he⟩

end Chunks

/-- A combinatorial simplicial model category `B` admits the projective model structure on
`B^D` for every small simplicial category `D`. -/
theorem exists_projectiveModel_kan {B : Type b} [Category.{s} B]
    [EnrichedOrdinaryCategory SSet.{s} B] [ModelCategory B]
    (hB : IsCombinatorialModelCategory.{s} B) (hBe : IsEnrichedModelCategory SSet.{s} B)
    (D : SmallSimplicialCategory.{s}) :
    ∃ M : ModelCategory (EnrichedFunctorCategory SSet.{s} D B),
      letI := M; IsProjectiveModel SSet.{s} D B := by
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1 hBe
  have := hB.isLocallyPresentable
  obtain ⟨I, K, _, _, -, -, hI, hK⟩ := hB.exists_generators
  let M := projectiveModel D T R hT I K hI hK
  let := M.model
  refine ⟨M.model, ?_, M.weakEquivalences_eq, M.fibrations_eq⟩
  rw [← trivialFibrations_llp]
  change (fibrations _ ⊓ weakEquivalences _).llp = _
  rw [M.fibrations_eq, M.weakEquivalences_eq]
  rfl

/-! ### The evaluation `C ⊗ U° → W°` -/

section Evaluation

variable {A : Type a} [Category.{s} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A]
  {C : SmallSimplicialCategory.{s}} [ModelCategory (EnrichedFunctorCategory SSet.{s} C A)]

local notation "AC" => EnrichedFunctorCategory SSet C A

/-- The evaluation `e : C ⊗ U° → W°`, `(x, F) ↦ F(x)`, for a chunk `U ⊆ A^C` and a full
subcategory `W ⊆ A` containing the values of the fibrant-cofibrant diagrams in `U`. -/
def evaluationHom (U : ObjectProperty AC) [Small.{s} U.FullSubcategory]
    (W : ObjectProperty A) [Small.{s} W.FullSubcategory]
    (hUW : ∀ (F : (bifibrantPart U).FullSubcategory) (x : C),
      bifibrantPart W (F.obj.toEnrichedFunctor.obj x)) :
    obj C (smallModel SSet.{s} (bifibrantPart U).FullSubcategory) ⟶
      smallModel SSet.{s} (bifibrantPart W).FullSubcategory :=
  shrinkTarget (evaluate C (bifibrantPart U) (bifibrantPart W) hUW
    ((π₂ C _).comp SSet.{s} (toOriginal SSet.{s} _)) (π₁ C _))

/-- On an actual simplicial functor `g : D → U°`, the composite `C ⊗ D → C ⊗ U° → W°` is the
evaluation of the family `g`. -/
theorem map_shrinkTarget_comp_evaluationHom {D : SmallSimplicialCategory.{s}}
    (U : ObjectProperty AC) [Small.{s} U.FullSubcategory]
    (W : ObjectProperty A) [Small.{s} W.FullSubcategory]
    (hUW : ∀ (F : (bifibrantPart U).FullSubcategory) (x : C),
      bifibrantPart W (F.obj.toEnrichedFunctor.obj x))
    (g : EnrichedFunctor SSet.{s} D (bifibrantPart U).FullSubcategory) :
    SimplicialCategoryProduct.map (𝟙 C) (shrinkTarget g) ≫ evaluationHom U W hUW =
      shrinkTarget (evaluate C (bifibrantPart U) (bifibrantPart W) hUW
        ((π₂ C D).comp SSet.{s} g) (π₁ C D)) := by
  refine (comp_shrinkTarget _ _).trans ?_
  rw [← evaluate_precomp]
  congr 2
  · rw [← enrichedFunctor_comp_assoc]
    change ((SimplicialCategoryProduct.map (𝟙 C) (shrinkTarget g) ≫ π₂ C _).comp SSet.{s} _) = _
    rw [map_π₂]
    change ((π₂ C D).comp SSet.{s} (shrinkTarget g)).comp SSet.{s} _ = _
    rw [enrichedFunctor_comp_assoc, shrinkTarget_toOriginal]

theorem bifibrantInclusion_eq_fullInclusion {V W : ObjectProperty A} (h : V ≤ W) :
    bifibrantInclusion SSet.{s} h =
      fullInclusion (P₁ := bifibrantPart V) (P₂ := bifibrantPart W)
        (fun _ hX ↦ ⟨h _ hX.1, hX.2⟩) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _)

/-- The evaluations are compatible with enlarging the chunks. -/
theorem evaluationHom_naturality {U U' : ObjectProperty AC} [Small.{s} U.FullSubcategory]
    [Small.{s} U'.FullSubcategory] {W W' : ObjectProperty A} [Small.{s} W.FullSubcategory]
    [Small.{s} W'.FullSubcategory] (hU : U ≤ U') (hW : W ≤ W')
    (hUW : ∀ (F : (bifibrantPart U).FullSubcategory) (x : C),
      bifibrantPart W (F.obj.toEnrichedFunctor.obj x))
    (hUW' : ∀ (F : (bifibrantPart U').FullSubcategory) (x : C),
      bifibrantPart W' (F.obj.toEnrichedFunctor.obj x)) :
    evaluationHom U W hUW ≫ smallMap (bifibrantInclusion SSet.{s} hW) =
      SimplicialCategoryProduct.map (𝟙 C) (smallMap (bifibrantInclusion SSet.{s} hU)) ≫
        evaluationHom U' W' hUW' := by
  refine (shrinkTarget_comp_smallMap _ _).trans (Eq.trans ?_ (comp_shrinkTarget _ _).symm)
  congr 1
  rw [← evaluate_precomp]
  have h₁ : (SimplicialCategoryProduct.map (𝟙 C)
      (smallMap (bifibrantInclusion SSet.{s} hU))).comp SSet.{s} (π₁ C _) = π₁ C _ := by
    change SimplicialCategoryProduct.map (𝟙 C) _ ≫ π₁ C _ = _
    rw [map_π₁, Category.comp_id]
  have h₂ : (SimplicialCategoryProduct.map (𝟙 C)
      (smallMap (bifibrantInclusion SSet.{s} hU))).comp SSet.{s}
        ((π₂ C _).comp SSet.{s} (toOriginal SSet.{s} _)) =
      ((π₂ C _).comp SSet.{s} (toOriginal SSet.{s} _)).comp SSet.{s}
        (bifibrantInclusion SSet.{s} hU) := by
    rw [← enrichedFunctor_comp_assoc]
    change ((SimplicialCategoryProduct.map (𝟙 C) _ ≫ π₂ C _).comp SSet.{s} _) = _
    rw [map_π₂]
    change ((π₂ C _).comp SSet.{s} _).comp SSet.{s} _ = _
    rw [enrichedFunctor_comp_assoc, smallMap_toOriginal, enrichedFunctor_comp_assoc]
  rw [h₁, h₂, bifibrantInclusion_eq_fullInclusion, bifibrantInclusion_eq_fullInclusion]
  exact (evaluate_fullInclusion C (bifibrantPart U) (bifibrantPart W) hUW _ _ hUW' _ _).symm

/-- The diagram on `C ⊗ D` given by evaluating a family `g : D → U°` is the uncurried
diagram of `g`. -/
theorem underlyingDiagram_evaluate {D : SmallSimplicialCategory.{s}}
    (U : ObjectProperty AC) (W : ObjectProperty A)
    (hUW : ∀ (F : (bifibrantPart U).FullSubcategory) (x : C),
      bifibrantPart W (F.obj.toEnrichedFunctor.obj x))
    (g : EnrichedFunctor SSet.{s} D (bifibrantPart U).FullSubcategory) :
    underlyingDiagram SSet.{s} (evaluate C (bifibrantPart U) (bifibrantPart W) hUW
        ((π₂ C D).comp SSet.{s} g) (π₁ C D)) =
      uncurryEnrichedDiagrams.obj (underlyingDiagram SSet.{s} g) := by
  apply congrArg of
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  exact Category.comp_id _

end Evaluation

/-! ### Composition with the evaluation -/

section Composition

variable {A : Type a} [Category.{s} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{s} A) (hAe : IsEnrichedModelCategory SSet.{s} A)
  (C : SmallSimplicialCategory.{s}) [P : ModelCategory (EnrichedFunctorCategory SSet.{s} C A)]
  (hP : IsProjectiveModel SSet.{s} C A)

local notation "AC" => EnrichedFunctorCategory SSet C A
local notation "hK" => isExcellentModelCategory_kan

omit P in
include hA hAe in
/-- A chunk of `A` with a small set of objects containing every value of every diagram of a
small full subcategory `U ⊆ A^C` (Lemma A.3.4.15). -/
theorem exists_evaluationChunk (U : ObjectProperty AC) [Small.{s} U.FullSubcategory] :
    ∃ W : ObjectProperty A, Small.{s} W.FullSubcategory ∧ IsChunk SSet.{s} W ∧
      ∀ F : AC, U F → ∀ x : C, W (F.toEnrichedFunctor.obj x) := by
  obtain ⟨W, hWs, hWX, hW⟩ := exists_chunk_kan hA hAe (Shrink.{s} U.FullSubcategory × C)
    (fun i ↦ ((equivShrink _).symm i.1).obj.toEnrichedFunctor.obj i.2)
  refine ⟨W, hWs, hW, fun F hF x ↦ ?_⟩
  simpa using hWX (equivShrink _ ⟨F, hF⟩, x)

/-- The chosen chunk of `A` receiving the evaluation of `U`. -/
def evaluationChunk (U : ObjectProperty AC) [Small.{s} U.FullSubcategory] : ObjectProperty A :=
  (exists_evaluationChunk hA hAe C U).choose

instance (U : ObjectProperty AC) [Small.{s} U.FullSubcategory] :
    Small.{s} (evaluationChunk hA hAe C U).FullSubcategory :=
  (exists_evaluationChunk hA hAe C U).choose_spec.1

omit P in
theorem isChunk_evaluationChunk (U : ObjectProperty AC) [Small.{s} U.FullSubcategory] :
    IsChunk SSet.{s} (evaluationChunk hA hAe C U) :=
  (exists_evaluationChunk hA hAe C U).choose_spec.2.1

include hP in
theorem evaluationChunk_values (U : ObjectProperty AC) [Small.{s} U.FullSubcategory]
    (F : (bifibrantPart U).FullSubcategory) (x : C) :
    bifibrantPart (evaluationChunk hA hAe C U) (F.obj.toEnrichedFunctor.obj x) :=
  ⟨(exists_evaluationChunk hA hAe C U).choose_spec.2.2 F.obj F.property.1 x,
    bifibrant_values_kan C hAe hA hP F.obj F.property.2.1 F.property.2.2 x⟩

/-- Composition with the evaluation `e`, on representatives: a map `g : D → U°` of `hCat_Δ`
goes to `C ⊗ D → C ⊗ U° → W°`, where `W` is the chosen chunk `evaluationChunk`. -/
def compEvaluationRep {D : SmallSimplicialCategory.{s}} (x : ChunkHom SSet.{s} hK D AC) :
    ChunkHom SSet.{s} hK (obj C D) A :=
  ⟨evaluationChunk hA hAe C x.U, isChunk_evaluationChunk hA hAe C x.U,
    productLeftHom x.hom ≫ (L).map (evaluationHom x.U _ (evaluationChunk_values hA hAe C hP x.U))⟩

/-- Composition with `e` respects the identifications defining `Hom_{hCat_Δ}(D, (A^C)°)`. -/
theorem compEvaluationRep_rel {D : SmallSimplicialCategory.{s}} {x y : ChunkHom SSet.{s} hK D AC}
    (h : x.Rel y) : (compEvaluationRep hA hAe C hP x).Rel (compEvaluationRep hA hAe C hP y) := by
  obtain ⟨W', hW's, hx, hy, -, he⟩ := h
  let Wx := evaluationChunk hA hAe C x.U
  let Wy := evaluationChunk hA hAe C y.U
  let Wz := evaluationChunk hA hAe C W'
  obtain ⟨V, hVs, hVX, hV⟩ := exists_chunk_kan hA hAe
    (Shrink.{s} Wx.FullSubcategory ⊕ Shrink.{s} Wy.FullSubcategory ⊕ Shrink.{s} Wz.FullSubcategory)
    (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj)
      (Sum.elim (fun i ↦ ((equivShrink _).symm i).obj) (fun i ↦ ((equivShrink _).symm i).obj)))
  have hxV : Wx ≤ V := fun X hX ↦ by simpa using hVX (Sum.inl (equivShrink _ ⟨X, hX⟩))
  have hyV : Wy ≤ V := fun X hX ↦ by simpa using hVX (Sum.inr (Sum.inl (equivShrink _ ⟨X, hX⟩)))
  have hzV : Wz ≤ V := fun X hX ↦ by simpa using hVX (Sum.inr (Sum.inr (equivShrink _ ⟨X, hX⟩)))
  have hzv (F : (bifibrantPart W').FullSubcategory) (c : C) :
      bifibrantPart V (F.obj.toEnrichedFunctor.obj c) :=
    have h := evaluationChunk_values hA hAe C hP W' F c
    ⟨hzV _ h.1, h.2⟩
  refine ⟨V, hVs, hxV, hyV, hV, ?_⟩
  have key (z : ChunkHom SSet.{s} hK D AC) (hz : z.U ≤ W')
      (hzW : evaluationChunk hA hAe C z.U ≤ V) :
      (compEvaluationRep hA hAe C hP z).hom ≫ (L).map (smallMap (bifibrantInclusion SSet.{s} hzW)) =
        productLeftHom (z.hom ≫ (L).map (smallMap (bifibrantInclusion SSet.{s} hz))) ≫
          (L).map (evaluationHom W' V hzv) := by
    change (productLeftHom z.hom ≫ (L).map _) ≫ _ = _
    rw [Category.assoc, ← (L).map_comp, evaluationHom_naturality hz hzW _ hzv, (L).map_comp,
      productLeftHom_comp, productLeftHom_map, Category.assoc]
  rw [key x hx hxV, key y hy hyV, he]

/-- **Composition with the evaluation map** `e : C ⊗ (A^C)° → A°`:
`Hom_{hCat_Δ}(D, (A^C)°) → Hom_{hCat_Δ}(C ⊗ D, A°)`. -/
def compEvaluation (D : SmallSimplicialCategory.{s}) :
    BifibrantHom SSet.{s} hK D AC → BifibrantHom SSet.{s} hK (obj C D) A :=
  Quot.lift (fun x ↦ Quot.mk _ (compEvaluationRep hA hAe C hP x))
    (fun _ _ h ↦ Quot.sound (compEvaluationRep_rel hA hAe C hP h))

/-- On the class of an actual simplicial functor `g : D → U°`, composition with `e` is the class
of the evaluation `C ⊗ D → W°` of the family `g`. -/
theorem compEvaluationRep_ofFunctor {D : SmallSimplicialCategory.{s}} (U : ObjectProperty AC)
    [Small.{s} U.FullSubcategory] (hU : IsChunk SSet.{s} U)
    (g : EnrichedFunctor SSet.{s} D (bifibrantPart U).FullSubcategory) :
    compEvaluationRep hA hAe C hP (ChunkHom.ofFunctor hK U hU g) =
      ChunkHom.ofFunctor hK (evaluationChunk hA hAe C U) (isChunk_evaluationChunk hA hAe C U)
        (evaluate C (bifibrantPart U) (bifibrantPart _) (evaluationChunk_values hA hAe C hP U)
          ((π₂ C D).comp SSet.{s} g) (π₁ C D)) := by
  change ChunkHom.mk (evaluationChunk hA hAe C U) (isChunk_evaluationChunk hA hAe C U)
      (productLeftHom ((L).map (shrinkTarget g)) ≫
        (L).map (evaluationHom U _ (evaluationChunk_values hA hAe C hP U))) =
    ChunkHom.mk _ _ ((L).map (shrinkTarget _))
  rw [productLeftHom_map, ← (L).map_comp, map_shrinkTarget_comp_evaluationHom]

/-- Precomposition with a map `D' → D` of `hCat_Δ` on `Hom_{hCat_Δ}(-, B°)`. -/
def BifibrantHom.precomp {B : Type b} [Category.{s} B] [EnrichedOrdinaryCategory SSet.{s} B]
    [ModelCategory B] {D D' : SmallSimplicialCategory.{s}} (f : (L).obj D' ⟶ (L).obj D) :
    BifibrantHom SSet.{s} hK D B → BifibrantHom SSet.{s} hK D' B :=
  Quot.lift (fun x ↦ Quot.mk _ ⟨x.U, x.isChunk, f ≫ x.hom⟩)
    (fun x y ⟨W, hW, hx, hy, hWc, he⟩ ↦ Quot.sound ⟨W, hW, hx, hy, hWc, by
      change (f ≫ x.hom) ≫ _ = (f ≫ y.hom) ≫ _
      rw [Category.assoc, Category.assoc, he]⟩)

theorem BifibrantHom.precomp_precomp {B : Type b} [Category.{s} B]
    [EnrichedOrdinaryCategory SSet.{s} B] [ModelCategory B]
    {D D' D'' : SmallSimplicialCategory.{s}} (f : (L).obj D'' ⟶ (L).obj D')
    (g : (L).obj D' ⟶ (L).obj D) (z : BifibrantHom SSet.{s} hK D B) :
    precomp f (precomp g z) = precomp (f ≫ g) z := by
  induction z using Quot.ind with | mk x => ?_
  obtain ⟨U, hU, hom⟩ := x
  exact congrArg (Quot.mk _) (congrArg (ChunkHom.mk U hU) (Category.assoc _ _ _).symm)

theorem BifibrantHom.precomp_id {B : Type b} [Category.{s} B]
    [EnrichedOrdinaryCategory SSet.{s} B] [ModelCategory B]
    {D : SmallSimplicialCategory.{s}} (z : BifibrantHom SSet.{s} hK D B) :
    precomp (𝟙 _) z = z := by
  induction z using Quot.ind with | mk x => ?_
  obtain ⟨U, hU, hom⟩ := x
  exact congrArg (Quot.mk _) (congrArg (ChunkHom.mk U hU) (Category.id_comp _))

/-- Precomposition with an isomorphism of `hCat_Δ` is bijective. -/
theorem BifibrantHom.precomp_bijective {B : Type b} [Category.{s} B]
    [EnrichedOrdinaryCategory SSet.{s} B] [ModelCategory B]
    {D D' : SmallSimplicialCategory.{s}} (f : (L).obj D' ⟶ (L).obj D) [IsIso f] :
    Function.Bijective (precomp (B := B) f) :=
  Function.bijective_iff_has_inverse.2 ⟨precomp (inv f),
    fun z ↦ by rw [precomp_precomp, IsIso.inv_hom_id, precomp_id],
    fun z ↦ by rw [precomp_precomp, IsIso.hom_inv_id, precomp_id]⟩

/-- Composition with `e` commutes with precomposition along `p : D' → D` and `C ⊗ p`. -/
theorem compEvaluation_precomp {D D' : SmallSimplicialCategory.{s}} (p : D' ⟶ D)
    (z : BifibrantHom SSet.{s} hK D AC) :
    compEvaluation hA hAe C hP D' (BifibrantHom.precomp ((L).map p) z) =
      BifibrantHom.precomp ((L).map (SimplicialCategoryProduct.map (𝟙 C) p))
        (compEvaluation hA hAe C hP D z) := by
  induction z using Quot.ind with | mk x => ?_
  obtain ⟨U, hU, hom⟩ := x
  refine congrArg (Quot.mk _) (congrArg (ChunkHom.mk _ _) ?_)
  change productLeftHom ((L).map p ≫ hom) ≫ _ = _ ≫ productLeftHom hom ≫ _
  rw [productLeftHom_comp, productLeftHom_map, Category.assoc]

end Composition

/-! ### Currying on weak equivalence classes -/

section Currying

/-- A functor preserving weak equivalences preserves isomorphism in the homotopy categories. -/
theorem nonempty_iso_map_of_weakEquivalences {X Y : Type*} [Category* X] [Category* Y]
    [ModelCategory X] [ModelCategory Y] (F : X ⥤ Y)
    (hF : ∀ ⦃a b : X⦄ (f : a ⟶ b), weakEquivalences X f → weakEquivalences Y (F.map f))
    {a b : X} (e : Nonempty ((weakEquivalences X).Q.obj a ≅ (weakEquivalences X).Q.obj b)) :
    Nonempty ((weakEquivalences Y).Q.obj (F.obj a) ≅ (weakEquivalences Y).Q.obj (F.obj b)) := by
  obtain ⟨e⟩ := e
  have hinv : (weakEquivalences X).IsInvertedBy (F ⋙ (weakEquivalences Y).Q) :=
    fun _ _ f hf ↦ Localization.inverts (weakEquivalences Y).Q (weakEquivalences Y) _ (hF f hf)
  let G := Localization.lift (F ⋙ (weakEquivalences Y).Q) hinv (weakEquivalences X).Q
  let i := Localization.fac (F ⋙ (weakEquivalences Y).Q) hinv (weakEquivalences X).Q
  exact ⟨(i.app a).symm ≪≫ G.mapIso e ≪≫ i.app b⟩

variable {A : Type a} [Category.{s} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A]
  {C : SmallSimplicialCategory.{s}} [ModelCategory (EnrichedFunctorCategory SSet.{s} C A)]
  (hP : IsProjectiveModel SSet.{s} C A) {D : SmallSimplicialCategory.{s}}
  [ModelCategory (EnrichedFunctorCategory SSet.{s} D (EnrichedFunctorCategory SSet.{s} C A))]
  (hPD : IsProjectiveModel SSet.{s} D (EnrichedFunctorCategory SSet.{s} C A))
  [ModelCategory (EnrichedFunctorCategory SSet.{s} (obj C D) A)]
  (hPCD : IsProjectiveModel SSet.{s} (obj C D) A)

include hP hPD hPCD

theorem uncurry_weakEquivalences
    {F G : EnrichedFunctorCategory SSet.{s} D (EnrichedFunctorCategory SSet.{s} C A)}
    (f : F ⟶ G) (hf : weakEquivalences _ f) :
    weakEquivalences _ (uncurryEnrichedDiagrams.map f) := by
  rw [hPD.weakEquivalences_eq] at hf
  rw [hPCD.weakEquivalences_eq]
  intro q
  change weakEquivalences A (component (uncurryTransformation f) q)
  rw [uncurryEnrichedDiagrams_map_component]
  have h := hf q.2
  rw [hP.weakEquivalences_eq] at h
  exact h q.1

theorem curry_weakEquivalences {F G : EnrichedFunctorCategory SSet.{s} (obj C D) A}
    (f : F ⟶ G) (hf : weakEquivalences _ f) :
    weakEquivalences _ (curryEnrichedDiagrams.map f) := by
  rw [hPCD.weakEquivalences_eq] at hf
  rw [hPD.weakEquivalences_eq]
  intro d
  rw [hP.weakEquivalences_eq]
  intro x
  rw [curryEnrichedDiagrams_map_component]
  exact hf (x, d)

/-- Currying identifies `π₀ (A^C)^D` with `π₀ A^{C ⊗ D}`. -/
def uncurryClasses : DiagramClasses SSet.{s} D (EnrichedFunctorCategory SSet.{s} C A) ≃
    DiagramClasses SSet.{s} (obj C D) A where
  toFun := Quotient.map uncurryEnrichedDiagrams.obj (fun _ _ h ↦
    nonempty_iso_map_of_weakEquivalences _ (fun _ _ f hf ↦
      uncurry_weakEquivalences hP hPD hPCD f hf) h)
  invFun := Quotient.map curryEnrichedDiagrams.obj (fun _ _ h ↦
    nonempty_iso_map_of_weakEquivalences _ (fun _ _ f hf ↦
      curry_weakEquivalences hP hPD hPCD f hf) h)
  left_inv z := by
    induction z using Quotient.ind with | _ F => ?_
    exact congrArg (Quotient.mk _) (curryEnriched_uncurryEnriched F.toEnrichedFunctor)
  right_inv z := by
    induction z using Quotient.ind with | _ F => ?_
    exact congrArg (Quotient.mk _) (uncurryEnriched_curryEnriched F.toEnrichedFunctor)

theorem uncurryClasses_mk
    (F : EnrichedFunctorCategory SSet.{s} D (EnrichedFunctorCategory SSet.{s} C A)) :
    uncurryClasses hP hPD hPCD (Quotient.mk _ F) = Quotient.mk _ (uncurryEnrichedDiagrams.obj F) :=
  rfl

end Currying

/-! ### Proposition A.3.4.13 -/

section Proposition

variable {A : Type a} [Category.{s} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A]
  (hA : IsCombinatorialModelCategory.{s} A) (hAe : IsEnrichedModelCategory SSet.{s} A)
  (C : SmallSimplicialCategory.{s}) [P : ModelCategory (EnrichedFunctorCategory SSet.{s} C A)]
  (hP : IsProjectiveModel SSet.{s} C A)

/-- **HTT Proposition A.3.4.13, over Kan complexes.** For a cofibrant `D`, composition with `e`
is the bijection `Hom_{hCat_Δ}(D, (A^C)°) ≃ π₀ (A^C)^D ≃ π₀ A^{C ⊗ D} ≃ Hom_{hCat_Δ}(C ⊗ D, A°)`
given by Proposition A.3.4.12 and currying. -/
theorem compEvaluation_eq_of_isCofibrant (D : SmallSimplicialCategory.{s})
    [ModelCategory (EnrichedFunctorCategory SSet.{s} D (EnrichedFunctorCategory SSet.{s} C A))]
    (hPD : IsProjectiveModel SSet.{s} D (EnrichedFunctorCategory SSet.{s} C A))
    [ModelCategory (EnrichedFunctorCategory SSet.{s} (obj C D) A)]
    (hPCD : IsProjectiveModel SSet.{s} (obj C D) A) (hD : IsCofibrant D) :
    ∃ (φD : DiagramClasses SSet.{s} D (EnrichedFunctorCategory SSet.{s} C A) ≃
        BifibrantHom SSet.{s} isExcellentModelCategory_kan D (EnrichedFunctorCategory SSet.{s} C A))
      (φCD : DiagramClasses SSet.{s} (obj C D) A ≃
        BifibrantHom SSet.{s} isExcellentModelCategory_kan (obj C D) A),
      compEvaluation hA hAe C hP D = φCD ∘ uncurryClasses hP hPD hPCD ∘ φD.symm := by
  obtain ⟨hA', hAe'⟩ := diagram_isCombinatorial_kan C hA hAe hP
  obtain ⟨φD, hφD⟩ := exists_diagramClasses_equiv isExcellentModelCategory_kan hA' hAe' D hPD
  obtain ⟨φCD, hφCD⟩ := exists_diagramClasses_equiv isExcellentModelCategory_kan hA hAe
    (obj C D) hPCD
  refine ⟨φD, φCD, funext fun z ↦ ?_⟩
  induction z using Quot.ind with | mk x => ?_
  obtain ⟨U, hU, hom⟩ := x
  obtain ⟨g, rfl⟩ := exists_shrinkTarget_eq isExcellentModelCategory_kan
    hAe' U D hD hom
  have e₁ : φD.symm (Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan U hU g)) =
      Quotient.mk _ (underlyingDiagram SSet.{s} g) :=
    φD.symm_apply_eq.2 (hφD U hU g).symm
  change Quot.mk _ (compEvaluationRep hA hAe C hP (ChunkHom.ofFunctor _ U hU g)) =
    φCD (uncurryClasses hP hPD hPCD
      (φD.symm (Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan U hU g))))
  rw [e₁, uncurryClasses_mk, ← underlyingDiagram_evaluate U (evaluationChunk hA hAe C U)
    (evaluationChunk_values hA hAe C hP U) g, hφCD, compEvaluationRep_ofFunctor]

/-- **HTT Proposition A.3.4.13, over Kan complexes.** Let `A` be a combinatorial simplicial model
category and `C` a small simplicial category, with `A^C` carrying the projective model
structure. For every small simplicial category `D`, composition with the evaluation map
`e : C ⊗ (A^C)° → A°` induces a bijection
`Hom_{hCat_Δ}(D, (A^C)°) → Hom_{hCat_Δ}(C ⊗ D, A°)`. -/
theorem bijective_compEvaluation_kan (D : SmallSimplicialCategory.{s}) :
    Function.Bijective (compEvaluation hA hAe C hP D) := by
  obtain ⟨hA', hAe'⟩ := diagram_isCombinatorial_kan C hA hAe hP
  let D' := CofibrantObject.HoCat.resolutionObj D
  let p := CofibrantObject.HoCat.pResolutionObj D
  have hp : weakEquivalences _ p := (weakEquivalence_iff _).1 inferInstance
  have hp' : weakEquivalences _ (SimplicialCategoryProduct.map (𝟙 C) p) := by
    rw [kan_enrichedModel_weakEquivalences] at hp ⊢
    exact map_bergnerWeakEquivalences _ _ (JoyalBergner.bergnerWeakEquivalences.id_mem C) hp
  obtain ⟨PD, hPD⟩ := exists_projectiveModel_kan hA' hAe' D'
  obtain ⟨PCD, hPCD⟩ := exists_projectiveModel_kan hA hAe (obj C D')
  obtain ⟨φD, φCD, h⟩ := compEvaluation_eq_of_isCofibrant hA hAe C hP D' hPD hPCD
    (inferInstance : IsCofibrant D')
  have h' : Function.Bijective (compEvaluation hA hAe C hP D') := by
    rw [h]
    exact (φCD.bijective.comp (uncurryClasses hP hPD hPCD).bijective).comp φD.symm.bijective
  have : IsIso ((L).map p) := Localization.inverts L _ _ hp
  have : IsIso ((L).map (SimplicialCategoryProduct.map (𝟙 C) p)) := Localization.inverts L _ _ hp'
  have hcomm : BifibrantHom.precomp ((L).map (SimplicialCategoryProduct.map (𝟙 C) p)) ∘
      compEvaluation hA hAe C hP D = compEvaluation hA hAe C hP D' ∘
        BifibrantHom.precomp ((L).map p) :=
    funext fun z ↦ (compEvaluation_precomp hA hAe C hP p z).symm
  have hb := h'.comp (BifibrantHom.precomp_bijective (B := EnrichedFunctorCategory SSet.{s} C A)
    ((L).map p))
  rw [← hcomm] at hb
  exact (Function.Bijective.of_comp_iff' (BifibrantHom.precomp_bijective _) _).1 hb

end Proposition

end

end HigherToposTheory.EnrichedModel
