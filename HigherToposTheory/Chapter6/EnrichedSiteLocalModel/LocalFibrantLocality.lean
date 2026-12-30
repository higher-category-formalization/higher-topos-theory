module

public import HigherToposTheory.Chapter1.BousfieldLocalEquivalences
public import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
public import HigherToposTheory.Chapter1.EnrichedModelCategories
public import HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
public import HigherToposTheory.Chapter6.EnrichedSiteLocalModel
public import HigherToposTheory.Chapter6.HypercompleteModelPresentation
public import HigherToposTheory.Chapter6.LocalModelStructure.FibrantLocality
public import HigherToposTheory.Chapter6.LocalModelStructure.Main

import all HigherToposTheory.Chapter6.CoherentNerveLocality
import all HigherToposTheory.Chapter6.HypercompleteModelPresentation
import all HigherToposTheory.Chapter6.LocalModelStructure.NerveMappingComparison
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter4.MixedCoherentNerveCounit

/-!
# Local enriched SM7 and `W`-local identification of local bifibrants (Toward HTT 6.5.2.15)

Toward [HTT Remark 6.5.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=689)
(IAS April 9, 2017, printed p. 671 / PDF p. 689), this module establishes simplicial model
compatibility (SM7) for the enriched local projective model structure on
`SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)` and identifies its bifibrant objects
with the `W`-local objects of the unlocalized projective bifibrant coherent nerve.

## Attribution

All mathematical proof routes and structural precautions in this module follow `@Yonoha`'s
contributions on Hub `#4085`:
- Local enriched SM7 via `degreeZeroRestriction` `U`, ordinary local SM7, and the unlocalized
  enriched projective model structure, together with the enriched generalization of
  `LocalModelStructure/FibrantLocality.lean` identifying local bifibrant diagrams with `W`-local
  vertices of the projective bifibrant coherent nerve:
  formalizing step 3 of `@Yonoha`'s route in
  [Hub `#4085#issuecomment-8164007239`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8164007239).
- Critical Quillen caution respected throughout: per `@Yonoha`'s counterexamples in
  [Hub `#4085#issuecomment-8044155732`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8044155732),
  the degree-zero restriction `U` is neither right Quillen nor projective-to-projective left
  Quillen. This module uses `U` strictly to detect `diagramLocalWeakEquivalences T τ`, to carry
  enriched projective cofibrations to ordinary **injective** cofibrations (using that all
  simplicial sets are cofibrant), and to compare pointwise tensors and pushouts with the ordinary
  local injective model structure.

## Scope

For any small simplicial category `T` and Grothendieck topology `τ` on `ComponentCategory.{u} T`,
this module proves:
1. **Unlocalized & local enriched SM7** (`simplicialDiagramTensorCotensor`,
   `isModelCompatible_projective`, `pushoutProductCofibration_of_projectiveCofibrations`,
   `diagramDegreeZeroRestrictionTensorIso`, `isModelCompatible_local`,
   `isSimplicialModelCategory_local`, `isEnrichedModelCategory_local`,
   `exists_simplicialDiagramLocalProjectiveSimplicialModel`).
2. **Mapping-space characterization of local fibrancy** (`isFibrant_local_iff_mapping`): a
   projectively bifibrant enriched diagram `F` is locally fibrant iff restriction
   `Map(b, F) ⟶ Map(a, F)` along every enriched local weak equivalence `f : a ⟶ b` between
   projectively bifibrant diagrams is a weak homotopy equivalence.
3. **Coherent-nerve locality and full-subcategory identification** (`diagramNerveMappingComparison`,
   `isFibrant_local_iff_isLocal`, `diagramBifibrantNerveInclusion`, `diagramBifibrantNerveIso`,
   `diagramBifibrantNerveLocalIso`, `exists_categoricalEquivalence_hypercompletion_localDiagram`):
   the coherent nerve `N(A°)` of locally bifibrant diagrams identifies canonically (via the
   literal full-subcategory inclusion) with the full subcategory of the projective bifibrant nerve
   `N(A'°)` spanned by the `W`-local vertices.

**Companion modules completing HTT Remark 6.5.2.15:**
- The unrestricted enriched prestack comparison `Θ : N(A'°) ≃ P(N(T))` is proved in
  `PrestackComparison`, identification of `W` with arrows inverted by `L a Θ` is proved in
  `LocalClassIdentification`, Bergner transfer for arbitrary `T` is proved in
  `ArbitraryBaseTransfer`, and the unconditional Remark `6.5.2.15` equivalence is assembled in
  `HypercompletionEquivalence`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor EnrichedCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.HypercompletePresentation
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial SimplicialSelfEnrichment SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.EnrichedSiteLocalModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

/-! ### Section 1: Simplicial tensor–cotensor structure on `SimplicialDiagramCategory` -/

section DiagramTensorCotensor

variable (C : SmallSimplicialCategory.{u})

/-- The canonical `SimplicialTensorCotensor` structure on `SimplicialDiagramCategory C`,
built from the pointwise enriched tensors `diagramTensors simplicialEnrichedTensors` and
cotensors `diagramCotensors simplicialEnrichedCotensors`. -/
def simplicialDiagramTensorCotensor :
    SimplicialTensorCotensor (C := SimplicialDiagramCategory C) :=
  SimplicialTensorCotensor.ofEnriched
    (diagramTensors simplicialEnrichedTensors)
    (diagramCotensors simplicialEnrichedCotensors)

/-- Any model structure on `SimplicialDiagramCategory C` whose fibrations are
`projectiveFibrations` and whose weak equivalences are `diagramWeakEquivalences` automatically has
`cofibrations = projectiveCofibrations`. -/
theorem cofibrations_eq_projectiveCofibrations
    (P : ModelCategory (SimplicialDiagramCategory C))
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory C) = EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    letI := P
    cofibrations (SimplicialDiagramCategory C) = EnrichedFunctorCategory.projectiveCofibrations := by
  let _ : ModelCategory (SimplicialDiagramCategory C) := P
  rw [← trivialFibrations_llp, trivialFibrations, hPfib, hPw]
  rfl

/-- Any projective model structure on `SimplicialDiagramCategory C` satisfies the simplicial
model axiom (SM7) for `simplicialDiagramTensorCotensor C`. -/
theorem isModelCompatible_projective (P : ModelCategory (SimplicialDiagramCategory C))
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory C) = EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    letI := P
    (simplicialDiagramTensorCotensor C).IsModelCompatible := by
  let _ : ModelCategory (SimplicialDiagramCategory C) := P
  exact (simplicialDiagramTensorCotensor C).isModelCompatible_iff_pushoutProductModelAxiom.2
    ((diagramTensors (C := C) simplicialEnrichedTensors).isModelCompatible_iff.1
      (diagramTensors_isModelCompatible_projective (C := C) simplicialEnrichedTensors
        simplicialEnrichedCotensors simplicialEnrichedTensors_isModelCompatible hPfib hPw))

/-- Any projective model structure on `SimplicialDiagramCategory C` is a simplicial model
category. -/
theorem isSimplicialModelCategory_projective (P : ModelCategory (SimplicialDiagramCategory C))
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory C) = EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory C) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    letI := P
    IsSimplicialModelCategory.{u} (SimplicialDiagramCategory C) :=
  ⟨simplicialDiagramTensorCotensor C, isModelCompatible_projective C P hPfib hPw⟩

/-- For any model structure on `SimplicialDiagramCategory C` whose cofibrations are the
projective cofibrations, the pushout-product of a cofibration with a simplicial monomorphism is a
cofibration. -/
theorem pushoutProductCofibration_of_projectiveCofibrations
    (M : ModelCategory (SimplicialDiagramCategory C))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory C) = EnrichedFunctorCategory.projectiveCofibrations) :
    letI := M
    (simplicialDiagramTensorCotensor C).PushoutProductCofibration := by
  obtain ⟨P, _, hcP, hwP, hfP, _, _⟩ := exists_simplicialDiagramProjectiveModel C
  have hP := (isModelCompatible_projective C P hfP hwP).1
  intro A B K L i j hi hj
  have hiP : (letI := P; Cofibration i) := by
    let _ : ModelCategory (SimplicialDiagramCategory C) := P
    rw [cofibration_iff, hcP, ← hMcof]
    exact (letI := M; (cofibration_iff i).1 hi)
  have hres := hP i j hiP hj
  let _ : ModelCategory (SimplicialDiagramCategory C) := M
  rw [cofibration_iff, hMcof, ← hcP]
  exact (letI := P; (cofibration_iff _).1 hres)

end DiagramTensorCotensor

/-! ### Section 2: Tensor comparison for `diagramDegreeZeroRestriction` and local enriched SM7 -/

section LocalSM7

private theorem simplicialEnrichedTensors_tensorParameter_map' (X : SSet.{u}) {K L : SSet.{u}}
    (k : K ⟶ L) :
    (simplicialEnrichedTensors.tensorParameter X).map k = X ◁ k := by
  have heq : simplicialEnrichedTensors.homEquiv X K (X ⊗ L)
      ((simplicialEnrichedTensors.tensorParameter X).map k) =
      simplicialEnrichedTensors.homEquiv X K (X ⊗ L) (X ◁ k) := by
    rw [EnrichedTensors.homEquiv_apply, EnrichedTensors.unit_tensorParameter_map,
      EnrichedTensors.homEquiv_apply]
    apply ((ihom.adjunction X).homEquiv K (X ⊗ L)).symm.injective
    change MonoidalClosed.uncurry (k ≫ MonoidalClosed.curry (𝟙 (X ⊗ L))) =
      MonoidalClosed.uncurry (MonoidalClosed.curry (𝟙 (X ⊗ K)) ≫ (ihom X).map (X ◁ k))
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.comp_id,
      MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.id_comp]
  exact (simplicialEnrichedTensors.homEquiv X K (X ⊗ L)).injective heq

private theorem simplicialEnrichedTensors_coefficientMap' {X Y : SSet.{u}} (f : X ⟶ Y)
    (K : SSet.{u}) :
    simplicialEnrichedTensors.coefficientMap f K = f ▷ K := by
  have heq : simplicialEnrichedTensors.homEquiv X K (Y ⊗ K)
      (simplicialEnrichedTensors.coefficientMap f K) =
      simplicialEnrichedTensors.homEquiv X K (Y ⊗ K) (f ▷ K) := by
    rw [EnrichedTensors.homEquiv_apply, EnrichedTensors.unit_coefficientMap,
      EnrichedTensors.homEquiv_apply]
    apply ((ihom.adjunction X).homEquiv K (Y ⊗ K)).symm.injective
    change MonoidalClosed.uncurry (MonoidalClosed.curry (𝟙 (Y ⊗ K)) ≫ (pre f).app (Y ⊗ K)) =
      MonoidalClosed.uncurry (MonoidalClosed.curry (𝟙 (X ⊗ K)) ≫ (ihom X).map (f ▷ K))
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, Category.comp_id,
      MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.id_comp]
  exact (simplicialEnrichedTensors.homEquiv X K (Y ⊗ K)).injective heq

private theorem uncurry_pointwiseTensor_map_simplicial {C : SmallSimplicialCategory.{u}}
    (X : SimplicialDiagramCategory C) (K : SSet.{u}) (x y : C) (d : SimplexCategoryᵒᵖ)
    (a : (X.toEnrichedFunctor.obj x).obj d) (k : K.obj d) (h : (x ⟶[SSet.{u}] y).obj d) :
    (MonoidalClosed.uncurry
        (((diagramTensors (C := C) simplicialEnrichedTensors).tensor X K).toEnrichedFunctor.map x y)).app d
        ((a, k), h) =
      ((MonoidalClosed.uncurry (X.toEnrichedFunctor.map x y)).app d (a, h), k) := by
  let A := X.toEnrichedFunctor.obj x
  let B := X.toEnrichedFunctor.obj y
  let H := (x ⟶[SSet.{u}] y)
  let m : H ⟶ (ihom A).obj B := X.toEnrichedFunctor.map x y
  let f : H ⟶ (ihom (A ⊗ K)).obj (B ⊗ K) :=
    ((diagramTensors (C := C) simplicialEnrichedTensors).tensor X K).toEnrichedFunctor.map x y
  let u : K ⟶ (ihom A).obj (A ⊗ K) := MonoidalClosed.curry (𝟙 (A ⊗ K))
  let v : K ⟶ (ihom B).obj (B ⊗ K) := MonoidalClosed.curry (𝟙 (B ⊗ K))
  have hrel : (u ⊗ₘ f) ≫ MonoidalClosed.comp A (A ⊗ K) (B ⊗ K) =
      (β_ K H).hom ≫ (m ⊗ₘ v) ≫ MonoidalClosed.comp A B (B ⊗ K) :=
    pointwiseTensor_map_transpose simplicialEnrichedTensors X K x y
  have h1 : MonoidalClosed.uncurry ((u ⊗ₘ f) ≫ MonoidalClosed.comp A (A ⊗ K) (B ⊗ K)) =
      (α_ A K H).inv ≫ MonoidalClosed.uncurry f := by
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
      MonoidalClosed.compTranspose, MonoidalClosed.uncurry_eq, tensorHom_def,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      associator_inv_naturality_middle_assoc, ← whisker_exchange_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc]
    have hu : (A ◁ u) ≫ (ihom.ev A).app (A ⊗ K) = 𝟙 (A ⊗ K) := by
      rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    rw [hu, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have h2 : MonoidalClosed.uncurry ((β_ K H).hom ≫ (m ⊗ₘ v) ≫ MonoidalClosed.comp A B (B ⊗ K)) =
      A ◁ (β_ K H).hom ≫ (α_ A H K).inv ≫ (MonoidalClosed.uncurry m ▷ K) := by
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose,
      MonoidalClosed.uncurry_eq, tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
      ← whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
    have hv : (B ◁ v) ≫ (ihom.ev B).app (B ⊗ K) = 𝟙 (B ⊗ K) := by
      rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    have hm : (A ◁ m) ≫ (ihom.ev A).app B = MonoidalClosed.uncurry m :=
      (MonoidalClosed.uncurry_eq m).symm
    rw [hm, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [hv, Category.comp_id]
  have hu : ((α_ A K H).inv ≫ MonoidalClosed.uncurry f) =
      (A ◁ (β_ K H).hom ≫ (α_ A H K).inv ≫ (MonoidalClosed.uncurry m ▷ K)) := by
    rw [← h1, ← h2, hrel]
  exact congrArg (fun φ : A ⊗ (K ⊗ H) ⟶ B ⊗ K ↦ φ.app d (a, (k, h))) hu

variable (T : SmallSimplicialCategory.{u})

/-- `diagramDegreeZeroRestriction T` strictly commutes with tensoring by `K : SSet.{u}` via the
identity on each component simplicial set `X(op x) ⊗ K`. -/
def diagramDegreeZeroRestrictionTensorIso
    (X : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) (K : SSet.{u}) :
    (diagramDegreeZeroRestriction T).obj
        (((simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ)).tensor.obj X).obj K) ≅
      ((LocalModelStructure.diagramTensorBifunctor (vertexCategory T)ᵒᵖ).obj
        ((diagramDegreeZeroRestriction T).obj X)).obj K :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {x y} f ↦ by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, k⟩
    change ((((diagramDegreeZeroRestriction T).obj
        ((diagramTensors (C := EnrichedCat.of SSet.{u} Tᵒᵖ) simplicialEnrichedTensors).tensor X K)).map f).app d (a, k)) =
      ((((diagramDegreeZeroRestriction T).obj X).map f).app d a, k)
    change (MonoidalClosed.uncurry
        (((diagramTensors (C := EnrichedCat.of SSet.{u} Tᵒᵖ) simplicialEnrichedTensors).tensor X K).toEnrichedFunctor.map
          (op (ofVertex x.unop)) (op (ofVertex y.unop)))).app d
          ((a, k), (ofVertex y.unop ⟶[SSet.{u}] ofVertex x.unop).map
            (SimplexCategory.isTerminalZero.op.to d) f.unop) = _
    rw [uncurry_pointwiseTensor_map_simplicial]
    rfl)

lemma diagramDegreeZeroRestrictionTensorIso_hom_app
    (X : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) (K : SSet.{u})
    (x : (vertexCategory T)ᵒᵖ) :
    (diagramDegreeZeroRestrictionTensorIso T X K).hom.app x =
      𝟙 (X.toEnrichedFunctor.obj (op (ofVertex x.unop)) ⊗ K) :=
  rfl

lemma diagramDegreeZeroRestrictionTensorIso_natural_left
    {X Y : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)} (i : X ⟶ Y) (K : SSet.{u}) :
    (diagramDegreeZeroRestriction T).map
        (((simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ)).tensor.map i).app K) ≫
      (diagramDegreeZeroRestrictionTensorIso T Y K).hom =
      (diagramDegreeZeroRestrictionTensorIso T X K).hom ≫
        ((LocalModelStructure.diagramTensorBifunctor (vertexCategory T)ᵒᵖ).map
          ((diagramDegreeZeroRestriction T).map i)).app K := by
  apply NatTrans.ext
  funext x
  change SimplicialPresheafDiagram.component
      ((simplicialDiagramToPresheaf T).map
        ((diagramTensors (C := EnrichedCat.of SSet.{u} Tᵒᵖ) simplicialEnrichedTensors).coefficientMap i K))
        (ofVertex x.unop) ≫ 𝟙 _ =
    𝟙 _ ≫ (SimplicialPresheafDiagram.component ((simplicialDiagramToPresheaf T).map i)
      (ofVertex x.unop) ▷ K)
  rw [Category.comp_id, Category.id_comp, simplicialDiagramToPresheaf_map_component,
    simplicialDiagramToPresheaf_map_component, diagramTensors_coefficientMap_component,
    simplicialEnrichedTensors_coefficientMap']

lemma diagramDegreeZeroRestrictionTensorIso_natural_right
    (X : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) {K L : SSet.{u}} (j : K ⟶ L) :
    (diagramDegreeZeroRestriction T).map
        (((simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ)).tensor.obj X).map j) ≫
      (diagramDegreeZeroRestrictionTensorIso T X L).hom =
      (diagramDegreeZeroRestrictionTensorIso T X K).hom ≫
        ((LocalModelStructure.diagramTensorBifunctor (vertexCategory T)ᵒᵖ).obj
          ((diagramDegreeZeroRestriction T).obj X)).map j := by
  apply NatTrans.ext
  funext x
  change SimplicialPresheafDiagram.component
      ((simplicialDiagramToPresheaf T).map
        (((diagramTensors (C := EnrichedCat.of SSet.{u} Tᵒᵖ) simplicialEnrichedTensors).tensorParameter X).map j))
        (ofVertex x.unop) ≫ 𝟙 _ =
    𝟙 _ ≫ (X.toEnrichedFunctor.obj (op (ofVertex x.unop)) ◁ j)
  rw [Category.comp_id, Category.id_comp, simplicialDiagramToPresheaf_map_component,
    diagramTensors_parameterMap_component, simplicialEnrichedTensors_tensorParameter_map']

/-- `diagramDegreeZeroRestriction T` sends every enriched projective cofibration to an ordinary
injective cofibration (objectwise monomorphism) in `(vertexCategory T)ᵒᵖ ⥤ SSet.{u}`. Note: per
`@Yonoha`'s counterexample (`#4085#issuecomment-8044155732`), this is into **injective**
cofibrations, NOT ordinary projective cofibrations. -/
theorem injectiveCofibrations_diagramDegreeZeroRestriction_map_of_projective
    {A B : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)} (i : A ⟶ B)
    (hi : EnrichedFunctorCategory.projectiveCofibrations i) :
    injectiveCofibrations (vertexCategory T)ᵒᵖ SSet.{u}
      ((diagramDegreeZeroRestriction T).map i) := by
  have hIrlp : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  let _ : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let _ : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.2.1
  have hV : ∀ K : SSet.{u}, IsCofibrant K := fun K ↦ by
    rw [isCofibrant_iff, cofibration_iff, SSet.modelCategoryQuillen.cofibrations_eq]
    exact (initialIsInitial (C := SSet.{u})).mono_from (initial.to K)
  have hinj := EnrichedFunctorCategory.projectiveCofibrations_le_injectiveCofibrations
    (C := EnrichedCat.of SSet.{u} Tᵒᵖ) simplicialEnrichedTensors simplicialEnrichedCotensors
    hV simplicialEnrichedTensors_isModelCompatible SSet.modelCategoryQuillen.I hIrlp i hi
  rw [injectiveCofibrations_iff]
  intro x
  change Cofibration (SimplicialPresheafDiagram.component
    ((simplicialDiagramToPresheaf T).map i) (ofVertex x.unop))
  rw [simplicialDiagramToPresheaf_map_component]
  exact (cofibration_iff _).2 (hinj (op (ofVertex x.unop)))

/-- **Local enriched SM7** (simplicial model compatibility for the enriched local projective model
structure): any model structure on `SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)` whose
cofibrations are `projectiveCofibrations` and whose weak equivalences are
`diagramLocalWeakEquivalences T τ` satisfies `IsModelCompatible` for
`simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ)`. -/
theorem isModelCompatible_local (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ) :
    letI := M
    (simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ)).IsModelCompatible := by
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
  have hpp := pushoutProductCofibration_of_projectiveCofibrations
    (EnrichedCat.of SSet.{u} Tᵒᵖ) M hMcof
  refine ⟨hpp, fun A B K L i j hi hj hw ↦ ⟨(cofibration_iff _).1 (hpp i j hi hj), ?_⟩⟩
  rw [hMw]
  -- Transfer the pushout-product along `U = diagramDegreeZeroRestriction T` to the ordinary local
  -- injective model structure on `(vertexCategory T)ᵒᵖ ⥤ SSet.{u}` for `robustVertexTopology T τ`.
  let U := diagramDegreeZeroRestriction T
  let T_D := simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ)
  let _ : EnrichedOrdinaryCategory SSet.{u} ((vertexCategory T)ᵒᵖ ⥤ SSet.{u}) :=
    LocalModelStructure.diagramSimplicialEnrichment (vertexCategory T)ᵒᵖ
  obtain ⟨Mord, hMordCof, hMordW, _, _, _⟩ :=
    LocalModelStructure.exists_localModelStructure (robustVertexTopology T τ)
  have hSM7ord := LocalModelStructure.isModelCompatible_local (robustVertexTopology T τ)
    Mord hMordCof hMordW
  let P := PushoutObjObj.ofHasPushout T_D.tensor i j
  let Q := PushoutObjObj.ofHasPushout
    (LocalModelStructure.diagramTensorBifunctor (vertexCategory T)ᵒᵖ) (U.map i) j
  let eAK := diagramDegreeZeroRestrictionTensorIso T A K
  let eBK := diagramDegreeZeroRestrictionTensorIso T B K
  let eAL := diagramDegreeZeroRestrictionTensorIso T A L
  let eBL := diagramDegreeZeroRestrictionTensorIso T B L
  have hUP : IsPushout (U.map ((T_D.tensor.map i).app K)) (U.map ((T_D.tensor.obj A).map j))
      (U.map P.inl) (U.map P.inr) :=
    P.isPushout.map U
  have hUP' : IsPushout
      ((LocalModelStructure.diagramTensorBifunctor (vertexCategory T)ᵒᵖ).map (U.map i) |>.app K)
      (((LocalModelStructure.diagramTensorBifunctor (vertexCategory T)ᵒᵖ).obj (U.obj A)).map j)
      (eBK.inv ≫ U.map P.inl) (eAL.inv ≫ U.map P.inr) :=
    hUP.of_iso eAK eBK eAL (Iso.refl _)
      (diagramDegreeZeroRestrictionTensorIso_natural_left T i K)
      (diagramDegreeZeroRestrictionTensorIso_natural_right T A j)
      (by simp) (by simp)
  let ePt : U.obj P.pt ≅ Q.pt := hUP'.isoIsPushout _ _ Q.isPushout
  have hArrow : Arrow.mk (U.map P.ι) ≅ Arrow.mk Q.ι :=
    Arrow.isoMk ePt eBL (by
      apply hUP'.hom_ext
      · calc
          (eBK.inv ≫ U.map P.inl) ≫ ePt.hom ≫ Q.ι
            = Q.inl ≫ Q.ι := by
                rw [← Category.assoc, IsPushout.inl_isoIsPushout_hom]
          _ = ((LocalModelStructure.diagramTensorBifunctor (vertexCategory T)ᵒᵖ).obj
                (U.obj B)).map j := Q.inl_ι
          _ = eBK.inv ≫ U.map ((T_D.tensor.obj B).map j) ≫ eBL.hom := by
                rw [diagramDegreeZeroRestrictionTensorIso_natural_right T B j,
                  Iso.inv_hom_id_assoc]
          _ = (eBK.inv ≫ U.map P.inl) ≫ U.map P.ι ≫ eBL.hom := by
                rw [← P.inl_ι, U.map_comp, Category.assoc, Category.assoc]
      · calc
          (eAL.inv ≫ U.map P.inr) ≫ ePt.hom ≫ Q.ι
            = Q.inr ≫ Q.ι := by
                rw [← Category.assoc, IsPushout.inr_isoIsPushout_hom]
          _ = ((LocalModelStructure.diagramTensorBifunctor (vertexCategory T)ᵒᵖ).map
                (U.map i)).app L := Q.inr_ι
          _ = eAL.inv ≫ U.map ((T_D.tensor.map i).app L) ≫ eBL.hom := by
                rw [diagramDegreeZeroRestrictionTensorIso_natural_left T i L,
                  Iso.inv_hom_id_assoc]
          _ = (eAL.inv ≫ U.map P.inr) ≫ U.map P.ι ≫ eBL.hom := by
                rw [← P.inr_ι, U.map_comp, Category.assoc, Category.assoc])
  have hUiCof : (letI := Mord; Cofibration (U.map i)) := by
    let _ : ModelCategory ((vertexCategory T)ᵒᵖ ⥤ SSet.{u}) := Mord
    rw [cofibration_iff, hMordCof]
    exact injectiveCofibrations_diagramDegreeZeroRestriction_map_of_projective T i
      (hMcof ▸ (letI := M; (cofibration_iff i).1 hi))
  have hhw : (letI := Mord; WeakEquivalence (U.map i)) ∨ anodyneExtensions j := by
    rcases hw with hwi | hwj
    · left
      let _ : ModelCategory ((vertexCategory T)ᵒᵖ ⥤ SSet.{u}) := Mord
      rw [weakEquivalence_iff, hMordW]
      have hwi' : diagramLocalWeakEquivalences T τ i := by
        rw [← hMw]
        exact (letI := M; (weakEquivalence_iff i).1 hwi)
      exact hwi'
    · exact Or.inr hwj
  have hQtriv := hSM7ord.2 (U.map i) j hUiCof hj hhw
  have hQW : LocalModelStructure.localEquivalences (robustVertexTopology T τ) Q.ι :=
    hMordW ▸ hQtriv.2
  have hWiso : (letI := Mord; weakEquivalences ((vertexCategory T)ᵒᵖ ⥤ SSet.{u}) (U.map P.ι)) := by
    let _ : ModelCategory ((vertexCategory T)ᵒᵖ ⥤ SSet.{u}) := Mord
    exact ((weakEquivalences _).arrow_mk_iso_iff hArrow).2 (hMordW.symm ▸ hQW)
  change LocalModelStructure.localEquivalences (robustVertexTopology T τ) (U.map P.ι)
  rw [← hMordW]
  exact hWiso

/-- Any local projective model structure on `SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)`
is a simplicial model category. -/
theorem isSimplicialModelCategory_local (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ) :
    letI := M
    IsSimplicialModelCategory.{u} (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) :=
  ⟨simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ),
    isModelCompatible_local T τ M hMcof hMw⟩

/-- Any local projective model structure on `SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)`
is a `SSet`-enriched model category in the sense of HTT Definition A.3.1.5. -/
theorem isEnrichedModelCategory_local (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ) :
    letI := M
    haveI := kanQuillen_isMonoidalModelCategory.{u}
    IsEnrichedModelCategory SSet.{u} (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := by
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
  exact isEnrichedModelCategory_iff_isSimplicialModelCategory.2
    (isSimplicialModelCategory_local T τ M hMcof hMw)

/-- Upgrade of `exists_simplicialDiagramLocalProjectiveModel` bundled with simplicial model
compatibility (SM7). -/
theorem exists_simplicialDiagramLocalProjectiveSimplicialModel
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    ∃ M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)), letI := M
      IsLeftProper (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) ∧
      IsCombinatorialModelCategory.{u} (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) ∧
      IsSimplicialModelCategory.{u} (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) ∧
      (simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ)).IsModelCompatible ∧
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations ∧
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ ∧
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        (EnrichedFunctorCategory.projectiveCofibrations ⊓
          diagramLocalWeakEquivalences T τ).rlp := by
  obtain ⟨M, hLP, hComb, hc, hw, hf⟩ := exists_simplicialDiagramLocalProjectiveModel T τ
  exact ⟨M, hLP, hComb, isSimplicialModelCategory_local T τ M hc hw,
    isModelCompatible_local T τ M hc hw, hc, hw, hf⟩

end LocalSM7

/-! ### Section 3: Local fibrancy by mapping spaces and `W`-locality in the projective bifibrant nerve -/

section FibrantLocality

variable (T : SmallSimplicialCategory.{u})

/-- Bifibrant diagrams in `SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)` for a model
structure `M`, definitionally matching `StrictSimplicialDiagrams.bifibrantDiagrams ... ⊤`. -/
abbrev diagramBifibrantObjects
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) :
    ObjectProperty (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) :=
  letI := M
  bifibrantDiagrams (EnrichedCat.of SSet.{u} Tᵒᵖ) (⊤ : ObjectProperty SSet.{u})

/-- The coherent nerve `N(A°)` of the bifibrant objects of `M` on
`SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)`, definitionally matching the source
of `projectiveBifibrantRestriction`. -/
abbrev diagramBifibrantNerve
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) :
    SSet.{u + 1} :=
  enrichedNerve (diagramBifibrantObjects T M).FullSubcategory

/-- The enriched diagram at a vertex of `diagramBifibrantNerve T M`. -/
def diagramVertex
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (x : (diagramBifibrantNerve T M) _⦋0⦌) :
    SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ) :=
  (ForgetEnrichment.to SSet.{u} (simplicialNerveVertexEquiv _ x)).obj

/-- The morphism of enriched diagrams underlying a `1`-simplex of `diagramBifibrantNerve T M`. -/
def diagramSimplexMap
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (σ : (diagramBifibrantNerve T M) _⦋1⦌) :
    (ForgetEnrichment.to SSet.{u} (σ.obj ⟨⟨0⟩⟩)).obj ⟶
      (ForgetEnrichment.to SSet.{u} (σ.obj ⟨⟨1⟩⟩)).obj :=
  (eHomEquiv SSet.{u} (C := SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))).symm
    (ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom σ))

/-- The morphism of enriched diagrams underlying an edge `Δ[1] ⟶ diagramBifibrantNerve T M`. -/
def diagramEdgeMap
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (s : (Δ[1] : SSet.{u + 1}) ⟶ diagramBifibrantNerve T M) :
    (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).obj ⟶
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).obj :=
  diagramSimplexMap T M (SSet.yonedaEquiv s)

theorem diagramEdgeMap_eq
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (s : (Δ[1] : SSet.{u + 1}) ⟶ diagramBifibrantNerve T M) :
    diagramEdgeMap T M s = diagramSimplexMap T M (SSet.yonedaEquiv s) :=
  rfl

/-- The vertex of `diagramBifibrantNerve T M` corresponding to an `M`-bifibrant enriched diagram. -/
def diagramBifibrantNerveVertex
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    {F : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)}
    (hF : diagramBifibrantObjects T M F) :
    (diagramBifibrantNerve T M) _⦋0⦌ :=
  (simplicialNerveVertexEquiv
    (ForgetEnrichment SSet.{u} (diagramBifibrantObjects T M).FullSubcategory)).symm
      (ForgetEnrichment.of SSet.{u} ⟨F, hF⟩)

@[simp]
theorem diagramVertex_diagramBifibrantNerveVertex
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    {F : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)}
    (hF : diagramBifibrantObjects T M F) :
    diagramVertex T M (diagramBifibrantNerveVertex T M hF) = F := by
  unfold diagramVertex diagramBifibrantNerveVertex
  rw [Equiv.apply_symm_apply]
  rfl

/-- The edge `Δ[1] ⟶ diagramBifibrantNerve T M` corresponding to a morphism `f : a ⟶ b` between
`M`-bifibrant enriched diagrams. -/
def diagramBifibrantNerveEdge
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    {a b : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)}
    (ha : diagramBifibrantObjects T M a) (hb : diagramBifibrantObjects T M b) (f : a ⟶ b) :
    (Δ[1] : SSet.{u + 1}) ⟶ diagramBifibrantNerve T M :=
  SSet.yonedaEquiv.symm (simplicialNerveEdge
    (C := ForgetEnrichment SSet.{u} (diagramBifibrantObjects T M).FullSubcategory)
    (X := ForgetEnrichment.of SSet.{u} ⟨a, ha⟩) (Y := ForgetEnrichment.of SSet.{u} ⟨b, hb⟩)
    (ForgetEnrichment.homOf SSet.{u}
      (eHomEquiv SSet.{u} (C := SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) f))).edge

/-- Every morphism between `M`-bifibrant enriched diagrams is the underlying morphism of an edge
of `diagramBifibrantNerve T M`. -/
theorem diagramSimplexMap_simplicialNerveEdge
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    {a b : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)}
    (ha : diagramBifibrantObjects T M a) (hb : diagramBifibrantObjects T M b) (f : a ⟶ b) :
    diagramSimplexMap T M (simplicialNerveEdge
      (C := ForgetEnrichment SSet.{u} (diagramBifibrantObjects T M).FullSubcategory)
      (X := ForgetEnrichment.of SSet.{u} ⟨a, ha⟩) (Y := ForgetEnrichment.of SSet.{u} ⟨b, hb⟩)
      (ForgetEnrichment.homOf SSet.{u}
        (eHomEquiv SSet.{u} (C := SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) f))).edge = f := by
  unfold diagramSimplexMap
  rw [show simplicialNerveEdgeHom (simplicialNerveEdge
      (C := ForgetEnrichment SSet.{u} (diagramBifibrantObjects T M).FullSubcategory)
      (X := ForgetEnrichment.of SSet.{u} ⟨a, ha⟩) (Y := ForgetEnrichment.of SSet.{u} ⟨b, hb⟩)
      (ForgetEnrichment.homOf SSet.{u}
        (eHomEquiv SSet.{u} (C := SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) f))).edge =
      ForgetEnrichment.homOf SSet.{u}
        (eHomEquiv SSet.{u} (C := SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) f) from
    simplicialNerveEdgeHom_ordinaryToSimplicialNerve _]
  exact (eHomEquiv SSet.{u} (C := SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))).symm_apply_apply f

/-- The edges of `diagramBifibrantNerve T P` whose underlying morphism is an enriched local weak
equivalence in `diagramLocalWeakEquivalences T τ`. -/
def diagramLocalEquivalenceEdges (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ diagramBifibrantNerve T P) :=
  {s | diagramLocalWeakEquivalences T τ (diagramEdgeMap T P s)}

theorem mem_diagramLocalEquivalenceEdges_diagramBifibrantNerveEdge_iff
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    {a b : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)}
    (ha : diagramBifibrantObjects T P a) (hb : diagramBifibrantObjects T P b) (f : a ⟶ b) :
    diagramBifibrantNerveEdge T P ha hb f ∈ diagramLocalEquivalenceEdges T τ P ↔
      diagramLocalWeakEquivalences T τ f := by
  change diagramLocalWeakEquivalences T τ (diagramEdgeMap T P _) ↔ _
  rw [diagramEdgeMap_eq, diagramBifibrantNerveEdge, Equiv.apply_symm_apply,
    diagramSimplexMap_simplicialNerveEdge]

/-- Every projective (objectwise geometric) weak equivalence on
`SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)` is a `diagramLocalWeakEquivalences T τ`. -/
theorem diagramWeakEquivalences_le_diagramLocalWeakEquivalences
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    EnrichedFunctorCategory.diagramWeakEquivalences
      (V := SSet.{u}) (C := EnrichedCat.of SSet.{u} Tᵒᵖ) (A := SSet.{u}) ≤
      diagramLocalWeakEquivalences T τ := by
  intro F G a ha
  apply LocalModelStructure.diagramWeakEquivalences_le_localEquivalences
    (robustVertexTopology T τ)
  intro x
  change simplicialGeometricWeakEquivalences
    (SimplicialPresheafDiagram.component ((simplicialDiagramToPresheaf T).map a) (ofVertex x.unop))
  rw [simplicialDiagramToPresheaf_map_component]
  exact ha (op (ofVertex x.unop))

/-- The projective trivial cofibrations are contained in the local projective trivial
cofibrations. -/
theorem trivialCofibrations_projective_le_local
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hPcof : letI := P
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    (letI := P; trivialCofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) ≤
      (letI := M; trivialCofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) := by
  intro X Y f hf
  have h1 : EnrichedFunctorCategory.projectiveCofibrations f := hPcof ▸ hf.1
  have h2 : EnrichedFunctorCategory.diagramWeakEquivalences f := hPw ▸ hf.2
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
  exact ⟨hMcof.symm ▸ h1,
    hMw.symm ▸ diagramWeakEquivalences_le_diagramLocalWeakEquivalences T τ _ h2⟩

/-- Every locally bifibrant enriched diagram is projectively bifibrant. -/
theorem bifibrantDiagrams_local_le_projective
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hPcof : letI := P
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    diagramBifibrantObjects T M ≤ diagramBifibrantObjects T P := by
  intro F hF
  exact ⟨hF.1,
    (LocalModelStructure.isCofibrant_iff_of_cofibrations_eq M P (hMcof.trans hPcof.symm) F).1
      hF.2.1,
    LocalModelStructure.isFibrant_of_trivialCofibrations_le M P
      (trivialCofibrations_projective_le_local T τ M P hMcof hMw hPcof hPw) F hF.2.2⟩

/-- A projectively bifibrant enriched diagram is locally bifibrant iff it is locally fibrant. -/
theorem bifibrantDiagrams_local_iff
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hcof : (letI := M; cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) =
      (letI := P; cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))))
    {F : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)}
    (hF : diagramBifibrantObjects T P F) :
    diagramBifibrantObjects T M F ↔ (letI := M; IsFibrant F) :=
  ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨hF.1,
      (LocalModelStructure.isCofibrant_iff_of_cofibrations_eq M P hcof F).2 hF.2.1, h⟩⟩

/-- **Mapping-space characterization of local fibrancy for enriched presheaves.**
A projectively bifibrant enriched diagram `F` is fibrant in the local projective model structure
`M` if and only if restriction `Map(b, F) ⟶ Map(a, F)` along every enriched local weak equivalence
`f : a ⟶ b` between projectively bifibrant diagrams is a weak homotopy equivalence. -/
theorem isFibrant_local_iff_mapping (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences)
    {F : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)}
    (hF : diagramBifibrantObjects T P F) :
    (letI := M; IsFibrant F) ↔
      ∀ ⦃a b : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)⦄ (f : a ⟶ b),
        diagramBifibrantObjects T P a → diagramBifibrantObjects T P b →
        diagramLocalWeakEquivalences T τ f →
        simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} f F) := by
  have hPcof := cofibrations_eq_projectiveCofibrations (EnrichedCat.of SSet.{u} Tᵒᵖ) P hPfib hPw
  let T_D := simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ)
  constructor
  · intro hFM a b f ha hb hf
    let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
    have hTM : T_D.IsModelCompatible := isModelCompatible_local T τ M hMcof hMw
    have _ : IsCofibrant a :=
      (LocalModelStructure.isCofibrant_iff_of_cofibrations_eq M P
        (hMcof.trans hPcof.symm) a).2 ha.2.1
    have _ : IsCofibrant b :=
      (LocalModelStructure.isCofibrant_iff_of_cofibrations_eq M P
        (hMcof.trans hPcof.symm) b).2 hb.2.1
    have hw : weakEquivalences _ f := hMw.symm ▸ hf
    have _ : IsIso ((weakEquivalences
        (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))).Q.map f) :=
      Localization.inverts _ _ f hw
    exact (isIso_derivedMappingInto_map_iff T_D hTM F f).1 inferInstance
  · intro h
    have hTP : (letI := P; T_D.IsModelCompatible) :=
      isModelCompatible_projective (EnrichedCat.of SSet.{u} Tᵒᵖ) P hPfib hPw
    let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
    have hFcofM : IsCofibrant F :=
      (LocalModelStructure.isCofibrant_iff_of_cofibrations_eq M P
        (hMcof.trans hPcof.symm) F).2 hF.2.1
    have key : ∀ X : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ), IsFibrant X →
        (trivialCofibrations _).rlp (terminal.from X) := fun X hX ↦ by
      rw [trivialCofibrations_rlp]
      exact (fibration_iff _).1 ((isFibrant_iff _).1 hX)
    let d := factorizationData
      (trivialCofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
      (fibrations _) (terminal.from F)
    have hZM : IsFibrant d.Z := by
      rw [isFibrant_iff, fibration_iff]
      have : terminal.from d.Z = d.p := terminal.hom_ext _ _
      rw [this]
      exact d.hp
    have hj : trivialCofibrations _ d.i := d.hi
    have hZcofM : IsCofibrant d.Z := by
      rw [isCofibrant_iff, cofibration_iff]
      have : initial.to d.Z = initial.to F ≫ d.i := initialIsInitial.hom_ext _ _
      rw [this]
      exact (cofibrations _).comp_mem _ _ ((cofibration_iff _).1 hFcofM) hj.1
    have hjloc : diagramLocalWeakEquivalences T τ d.i := hMw ▸ hj.2
    have hZP : diagramBifibrantObjects T P d.Z :=
      bifibrantDiagrams_local_le_projective T τ M P hMcof hMw hPcof hPw d.Z
        ⟨fun _ ↦ trivial, hZcofM, hZM⟩
    have hweq := h d.i hF hZP hjloc
    have hjcofP : (letI := P; Cofibration d.i) := by
      let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := P
      rw [cofibration_iff, hPcof, ← hMcof]
      exact hj.1
    have hfib : Fibration (eHomWhiskerRight SSet.{u} d.i F) := by
      apply (SSet.modelCategoryQuillen.fibration_iff _).2
      intro K L k hk
      apply (hasLiftingProperty_pushoutProduct_terminal_iff T_D d.i k).1
      let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := P
      have _ : IsFibrant F := hF.2.2
      exact hasLiftingProperty_of_wfs _ _
        (hTP.2 d.i k hjcofP (SSet.modelCategoryQuillen.J_le_monomorphisms _ hk)
          (Or.inr (le_llp_rlp _ _ hk)))
        (mem_fibrations (terminal.from F))
    have htriv : trivialFibrations SSet.{u} (eHomWhiskerRight SSet.{u} d.i F) :=
      ⟨mem_fibrations _, hweq⟩
    rw [← cofibrations_rlp] at htriv
    let a := initial.to (Δ[0] : SSet.{u})
    have _ : HasLiftingProperty a (eHomWhiskerRight SSet.{u} d.i F) :=
      htriv a ((cofibration_iff a).1 ((SSet.modelCategoryQuillen.cofibration_iff a).2 inferInstance))
    let sq : CommSq (initial.to _) a (eHomWhiskerRight SSet.{u} d.i F)
        (mappingVertexEquiv F F (𝟙 F)) :=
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

/-- The projective bifibrant coherent nerve `N(A'°)` is a quasicategory. -/
theorem diagramBifibrantNerve_quasicategory_projective
    (P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    (diagramBifibrantNerve T P).Quasicategory := by
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := P
  exact bifibrantDiagramNerve_quasicategory (EnrichedCat.of SSet.{u} Tᵒᵖ)
    (⊤ : ObjectProperty SSet.{u})
    (simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ))
    (isModelCompatible_projective (EnrichedCat.of SSet.{u} Tᵒᵖ) P hPfib hPw)

/-- The local projective bifibrant coherent nerve `N(A°)` is a quasicategory. -/
theorem diagramBifibrantNerve_quasicategory_local
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ) :
    (diagramBifibrantNerve T M).Quasicategory := by
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
  exact bifibrantDiagramNerve_quasicategory (EnrichedCat.of SSet.{u} Tᵒᵖ)
    (⊤ : ObjectProperty SSet.{u})
    (simplicialDiagramTensorCotensor (EnrichedCat.of SSet.{u} Tᵒᵖ))
    (isModelCompatible_local T τ M hMcof hMw)

/-- The mapping-space comparison predicate for `diagramBifibrantNerve T P`: a vertex `x` is local
for an edge `s` iff precomposition with the underlying diagram morphism of `s` is a weak homotopy
equivalence of enriched mapping spaces into `x`. -/
def DiagramNerveMappingComparison
    (P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) : Prop :=
  ∀ (x : (diagramBifibrantNerve T P) _⦋0⦌)
    (s : (Δ[1] : SSet.{u + 1}) ⟶ diagramBifibrantNerve T P),
    IsEquivalenceEdge (representedEdge x s) ↔
      simplicialGeometricWeakEquivalences
        (eHomWhiskerRight SSet.{u} (diagramEdgeMap T P s) (diagramVertex T P x))

/-- **HTT 2.2.4.1 for `diagramBifibrantNerve T P`.** An edge of the projective bifibrant coherent
nerve represents an equivalence in the mapping spaces into `x` iff precomposition with its
underlying enriched diagram map is a weak homotopy equivalence of enriched mapping spaces. -/
theorem diagramNerveMappingComparison
    (P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    DiagramNerveMappingComparison T P := by
  intro x s
  let D := ForgetEnrichment SSet.{u} (diagramBifibrantObjects T P).FullSubcategory
  have hC : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex := fun a b ↦ by
    let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := P
    have _ : IsCofibrant (ForgetEnrichment.to SSet.{u} a).obj :=
      (ForgetEnrichment.to SSet.{u} a).property.2.1
    have _ : IsFibrant (ForgetEnrichment.to SSet.{u} b).obj :=
      (ForgetEnrichment.to SSet.{u} b).property.2.2
    exact IsSimplicialModelCategory.kanComplex_eHom
      (isSimplicialModelCategory_projective (EnrichedCat.of SSet.{u} Tᵒᵖ) P hPfib hPw)
      (ForgetEnrichment.to SSet.{u} a).obj (ForgetEnrichment.to SSet.{u} b).obj
  have _ : (diagramBifibrantNerve T P).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory D _ _ hC
  let B := mixedCoherentNerveAmbient.{u, u + 1} D
  have hB : ∀ a b : B, (a ⟶[SSet.{u + 1}] b).KanComplex := fun a b ↦
    (kanComplex_ulift_iff _).2 (hC a.down b.down)
  have _ : (simplicialNerveFunctor.obj B).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} B) _ _ hB
  let ι := (mixedCoherentNerveIso.{u, u + 1} D).inv
  have hι : SimplicialMap.IsFullyFaithful ι :=
    ((SimplicialMap.isGeometricEquivalence_iff ι).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso ι)).1
  rw [HypercompletePresentation.isEquivalenceEdge_representedEdge_comp_iff hι s x]
  let f := s ≫ ι
  let ce : CoherentNerveEdge (C := B)
      (coherentNerveVertexEquiv B ((simplicialNerveFunctor.obj B).δ 1 (SSet.yonedaEquiv f)))
      (coherentNerveVertexEquiv B ((simplicialNerveFunctor.obj B).δ 0 (SSet.yonedaEquiv f))) :=
    ⟨f, congrArg _ (SSet.yonedaEquiv_naturality _ _).symm,
      congrArg _ (SSet.yonedaEquiv_naturality _ _).symm⟩
  let e := HypercompletePresentation.edgeOf f
  have h := isEquivalenceEdge_representedEdge_iff_precomposeVertex (B := B) e (ι.app (op ⦋0⦌) x)
    ce (HypercompletePresentation.yonedaEquiv_symm_edgeOf f).symm
    ((SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv _ _ ce)) (Equiv.apply_symm_apply _ _).symm
  rw [HypercompletePresentation.yonedaEquiv_symm_edgeOf] at h
  refine h.trans ?_
  let σ := SSet.yonedaEquiv s
  let G := ι.app (op ⦋1⦌) σ
  have hv : (SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv _ _ ce) =
      coherentIntervalPathIso.hom ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (by
        rw [← (coherentNerveEdge_source f).symm.trans ce.property.1,
          ← (coherentNerveEdge_target f).symm.trans ce.property.2]; rfl) := by
    rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply]
    rfl
  rw [hv]
  have hedge := mixedCoherentNerveIso_inv_edgePoint D σ
  refine (precomposeVertex_cast
    ((coherentNerveEdge_source f).symm.trans ce.property.1)
    ((coherentNerveEdge_target f).symm.trans ce.property.2) rfl
    (coherentIntervalPathIso.hom ≫ G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) _ (Category.assoc _ _ _)).symm.trans ?_
  refine (iff_of_eq (congrArg (fun w ↦ simplicialGeometricWeakEquivalences
    (precomposeVertex (B := B) w (coherentNerveVertexEquiv B (ι.app (op ⦋0⦌) x)))) hedge)).trans ?_
  refine (iff_of_eq (congrArg (fun g ↦ simplicialGeometricWeakEquivalences g)
    (precomposeVertex_lift D (a := G.obj ⟨⟨0⟩⟩) (b := G.obj ⟨⟨1⟩⟩)
      (c := coherentNerveVertexEquiv B (ι.app (op ⦋0⦌) x)) _))).trans ?_
  refine (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).trans ?_
  unfold eHomWhiskerRight diagramEdgeMap diagramSimplexMap
  rw [Equiv.apply_symm_apply]
  have hz := mixedCoherentNerveIso_inv_vertex D x
  have key : ∀ {a b z z' : D} (_ : z = z') (w : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)),
      simplicialGeometricWeakEquivalences ((λ_ _).inv ≫ w ▷ _ ≫ eComp SSet.{u} a b z) ↔
        simplicialGeometricWeakEquivalences ((λ_ _).inv ≫ w ▷ _ ≫ eComp SSet.{u} a b z') := by
    intro _ _ _ _ h _; subst h; rfl
  exact key hz _

/-- **Local fibrancy = `W`-locality in `diagramBifibrantNerve T P`.** A vertex of the projective
bifibrant coherent nerve is fibrant in the local projective model structure `M` if and only if it
is local for `diagramLocalEquivalenceEdges T τ P`. -/
theorem isFibrant_local_iff_isLocal (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences)
    (x : (diagramBifibrantNerve T P) _⦋0⦌) :
    (letI := M; IsFibrant (diagramVertex T P x)) ↔
      IsLocal (diagramLocalEquivalenceEdges T τ P) x := by
  have hmap := diagramNerveMappingComparison T P hPfib hPw
  refine (isFibrant_local_iff_mapping T τ M P hMcof hMw hPfib hPw
    (F := diagramVertex T P x)
    (ForgetEnrichment.to SSet.{u} (simplicialNerveVertexEquiv _ x)).property).trans ?_
  rw [isLocal_iff]
  constructor
  · intro h s hs
    rw [hmap]
    exact h _ (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩)).property
      (ForgetEnrichment.to SSet.{u} ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).property hs
  · intro h a b f ha hb hf
    let σ := (simplicialNerveEdge
      (C := ForgetEnrichment SSet.{u} (diagramBifibrantObjects T P).FullSubcategory)
      (X := ForgetEnrichment.of SSet.{u} ⟨a, ha⟩) (Y := ForgetEnrichment.of SSet.{u} ⟨b, hb⟩)
      (ForgetEnrichment.homOf SSet.{u}
        (eHomEquiv SSet.{u} (C := SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) f))).edge
    have hσ := diagramSimplexMap_simplicialNerveEdge T P ha hb f
    have hs : SSet.yonedaEquiv.symm σ ∈ diagramLocalEquivalenceEdges T τ P := by
      change diagramLocalWeakEquivalences T τ (diagramEdgeMap T P _)
      rw [diagramEdgeMap_eq, Equiv.apply_symm_apply, hσ]
      exact hf
    have := (hmap x _).1 (h _ hs)
    rwa [diagramEdgeMap_eq, Equiv.apply_symm_apply, hσ] at this

/-! ### Section 4: Full-subcategory isomorphism `N(A°) ≅ N(A'°)_{W-loc}` -/

/-- The literal inclusion `N(A°) ⟶ N(A'°)` of coherent nerves of locally bifibrant enriched
diagrams into projectively bifibrant enriched diagrams. -/
abbrev diagramBifibrantNerveInclusion (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hPcof : letI := P
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    diagramBifibrantNerve T M ⟶ diagramBifibrantNerve T P :=
  fullInclusionNerve (bifibrantDiagrams_local_le_projective T τ M P hMcof hMw hPcof hPw)

/-- Predicate on the homotopy category of `diagramBifibrantNerve T P` selecting locally fibrant
vertices. -/
def locallyFibrantDiagramPredicate
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) :
    ObjectProperty (diagramBifibrantNerve T P).HomotopyCategory :=
  fun x ↦ letI := M; IsFibrant (diagramVertex T P (HomotopyCategory.objEquiv x))

/-- The inclusion `N(A°) ⟶ N(A'°)` lands in the full subcategory of locally fibrant vertices. -/
theorem range_diagramBifibrantNerveInclusion_le
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hPcof : letI := P
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    Subcomplex.range (diagramBifibrantNerveInclusion T τ M P hMcof hMw hPcof hPw) ≤
      fullSubcategory (diagramBifibrantNerve T P) (locallyFibrantDiagramPredicate T M P) :=
  range_le_fullSubcategory_of_vertices _ _ fun x ↦
    (ForgetEnrichment.to (C := (diagramBifibrantObjects T M).FullSubcategory)
      SSet.{u} (simplicialNerveVertexEquiv _ x)).property.2.2

/-- Corestriction of a simplex in the full subcategory of locally fibrant vertices back to
`diagramBifibrantNerve T M`. -/
def diagramBifibrantNerveRestrict
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hcof : (letI := M; cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))) =
      (letI := P; cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))) :
    (fullSubcategory (diagramBifibrantNerve T P) (locallyFibrantDiagramPredicate T M P) :
        SSet.{u + 1}) ⟶ diagramBifibrantNerve T M where
  app _ := ↾fun s ↦
    fullLift s.val fun a ↦
      (bifibrantDiagrams_local_iff T M P hcof (s.val.obj a).property).2
        (s.property (SimplexCategory.const ⦋0⦌ _ a.as.down))
  naturality _ _ _ := rfl

/-- **`N(A°)` is isomorphic to the full subcategory of `N(A'°)` on the locally fibrant
diagrams.** -/
def diagramBifibrantNerveIso (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hPcof : letI := P
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    diagramBifibrantNerve T M ≅
      (fullSubcategory (diagramBifibrantNerve T P) (locallyFibrantDiagramPredicate T M P) :
        SSet.{u + 1}) where
  hom := Subcomplex.lift (diagramBifibrantNerveInclusion T τ M P hMcof hMw hPcof hPw)
    (range_diagramBifibrantNerveInclusion_le T τ M P hMcof hMw hPcof hPw)
  inv := diagramBifibrantNerveRestrict T M P (hMcof.trans hPcof.symm)
  hom_inv_id := by
    ext _ s
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
      (Category.comp_id _).trans (Category.comp_id _)
  inv_hom_id := by
    ext _ s
    apply Subtype.ext
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦
      (Category.comp_id _).trans (Category.comp_id _)

theorem diagramBifibrantNerveIso_hom_ι (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hPcof : letI := P
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    (diagramBifibrantNerveIso T τ M P hMcof hMw hPcof hPw).hom ≫
        (fullSubcategory (diagramBifibrantNerve T P) (locallyFibrantDiagramPredicate T M P)).ι =
      diagramBifibrantNerveInclusion T τ M P hMcof hMw hPcof hPw :=
  rfl

/-- **`N(A°)` is isomorphic to the full subcategory of `W`-local vertices of `N(A'°)`**,
identifying `diagramBifibrantNerveInclusion` with the inclusion of `localSubcategory`. -/
def diagramBifibrantNerveLocalIso (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    diagramBifibrantNerve T M ≅
      (localSubcategory (diagramLocalEquivalenceEdges T τ P) : SSet.{u + 1}) :=
  diagramBifibrantNerveIso T τ M P hMcof hMw
      (cofibrations_eq_projectiveCofibrations (EnrichedCat.of SSet.{u} Tᵒᵖ) P hPfib hPw) hPw ≪≫
    eqToIso (congrArg (fun Q ↦ (fullSubcategory (diagramBifibrantNerve T P) Q : SSet.{u + 1}))
      (funext fun _ ↦ propext
        (isFibrant_local_iff_isLocal T τ M P hMcof hMw hPfib hPw _)))

theorem diagramBifibrantNerveLocalIso_hom_ι (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences) :
    (diagramBifibrantNerveLocalIso T τ M P hMcof hMw hPfib hPw).hom ≫
        (localSubcategory (diagramLocalEquivalenceEdges T τ P)).ι =
      diagramBifibrantNerveInclusion T τ M P hMcof hMw
        (cofibrations_eq_projectiveCofibrations (EnrichedCat.of SSet.{u} Tᵒᵖ) P hPfib hPw) hPw := by
  have hP : locallyFibrantDiagramPredicate T M P =
      localObjects (diagramLocalEquivalenceEdges T τ P) :=
    funext fun _ ↦ propext (isFibrant_local_iff_isLocal T τ M P hMcof hMw hPfib hPw _)
  have hcast : ∀ {Q₁ Q₂ : ObjectProperty (diagramBifibrantNerve T P).HomotopyCategory}
      (h : Q₁ = Q₂),
      (eqToIso (congrArg (fun Q ↦ (fullSubcategory (diagramBifibrantNerve T P) Q : SSet.{u + 1}))
        h)).hom ≫ (fullSubcategory _ Q₂).ι = (fullSubcategory _ Q₁).ι := by
    intro Q₁ Q₂ h
    subst h
    exact Category.id_comp _
  rw [diagramBifibrantNerveLocalIso, Iso.trans_hom, Category.assoc, hcast hP,
    diagramBifibrantNerveIso_hom_ι]

/-- **Hypercompletion bridge for `diagramBifibrantNerve T M`.** Given a categorical equivalence
`θ : diagramBifibrantNerve T P ⟶ P_inf` into a quasicategory `P_inf`, a class `S_top` of edges of
`P_inf` defining `Shv := localSubcategory S_top`, and the three comparison hypotheses of
`HypercompletePresentation.exists_categoricalEquivalence_hypercompletion`, the composite
`diagramBifibrantNerveInclusion ≫ θ` factors through a categorical equivalence
`diagramBifibrantNerve T M ⟶ (hypercompletion Shv)`. -/
theorem exists_categoricalEquivalence_hypercompletion_localDiagram
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    (M P : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)))
    (hMcof : letI := M
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveCofibrations)
    (hMw : letI := M
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ)
    (hPfib : letI := P
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.projectiveFibrations)
    (hPw : letI := P
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        EnrichedFunctorCategory.diagramWeakEquivalences)
    {P_inf : SSet.{u + 1}} [P_inf.Quasicategory]
    (θ : diagramBifibrantNerve T P ⟶ P_inf) (hθ : SSet.categoricalEquivalences θ)
    (S_top : Set ((Δ[1] : SSet.{u + 1}) ⟶ P_inf))
    (hT : ∀ t ∈ S_top, ∃ s ∈ diagramLocalEquivalenceEdges T τ P,
      Nonempty (arrowOf (s ≫ θ) ≅ arrowOf t))
    (hS : ∀ x : (diagramBifibrantNerve T P) _⦋0⦌,
      IsLocal S_top (θ.app (op ⦋0⦌) x) →
      (∀ s ∈ diagramLocalEquivalenceEdges T τ P,
        Subcomplex.range (s ≫ θ) ≤ localSubcategory S_top →
          IsEquivalenceEdge (representedEdge x s)) →
        IsLocal (diagramLocalEquivalenceEdges T τ P) x)
    (hconn : ∀ (s : (Δ[1] : SSet.{u + 1}) ⟶ diagramBifibrantNerve T P)
      (g : (Δ[1] : SSet.{u + 1}) ⟶ (localSubcategory S_top : SSet.{u + 1})),
      g ≫ (localSubcategory S_top).ι = s ≫ θ →
        (s ∈ diagramLocalEquivalenceEdges T τ P ↔ g ∈ infinityConnectiveEdges _)) :
    ∃ F : diagramBifibrantNerve T M ⟶
        (hypercompletion (localSubcategory S_top : SSet.{u + 1}) : SSet.{u + 1}),
      F ≫ (hypercompletion _).ι ≫ (localSubcategory S_top).ι =
          diagramBifibrantNerveInclusion T τ M P hMcof hMw
            (cofibrations_eq_projectiveCofibrations (EnrichedCat.of SSet.{u} Tᵒᵖ) P hPfib hPw) hPw ≫
            θ ∧
        SSet.categoricalEquivalences F := by
  let _ : (diagramBifibrantNerve T P).Quasicategory :=
    diagramBifibrantNerve_quasicategory_projective T P hPfib hPw
  obtain ⟨F, hF, hFe⟩ :=
    exists_categoricalEquivalence_hypercompletion θ S_top (diagramLocalEquivalenceEdges T τ P)
      hθ hT hS hconn
  refine ⟨(diagramBifibrantNerveLocalIso T τ M P hMcof hMw hPfib hPw).hom ≫ F, ?_, ?_⟩
  · rw [Category.assoc, hF, ← Category.assoc,
      diagramBifibrantNerveLocalIso_hom_ι]
  · exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _) hFe

end FibrantLocality

end

end HigherToposTheory.EnrichedSiteLocalModel
