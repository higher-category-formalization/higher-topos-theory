module

public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLiftCofibrations
public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLiftWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.LargeLocalizedDiagram
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLocalizationUniversal
import HigherToposTheory.Chapter3.EnrichedModel.LocalizedEnrichedEquivalence

/-!
# Transported localization intervals and A.3.5.1 recognition for enlarged localizations

[HTT Notation A.3.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=909),
[HTT Lemma A.3.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=910),
[HTT Proposition A.3.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=911), and
[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923), April 9, 2017;
Hub `#3707`.

`ChangeBaseLift.lean` defines `walkingArrowUnitIso` and the transported pushout attachment
`liftLocalizationInterval J i : [1]_{S'} ⟶ (changeBaseLift J).obj E`, which commutes with
enriched localization pushouts (`changeBaseLift_enrichedLocalizationIso`). Recognizing the
transported pushout as an actual HTT Notation A.3.5.1 localization in `Cat_{S'}` requires:

1. **Walking-isomorphism transport** (`walkingIsomorphismIso`,
   `walkingArrowUnitIso_hom_comp_walkingArrowToIsomorphism`): for any strong monoidal
   `J : S ⥤ S'` preserving the initial object (in particular, any strong Cartesian monoidal
   universe-enlargement functor), `changeBaseLift J` transports the enriched walking isomorphism
   `[1]~_S` together with its attached walking arrow `[1]_S ⟶ [1]~_S`, yielding the factorization
   `liftLocalizationInterval J i ≫ liftLocalizationEquivalence J e = walkingArrowToIsomorphism S'`.
2. **Explicit model-class preservation comparisons** (`cofibration_liftLocalizationInterval`,
   `weakEquivalence_liftLocalizationEquivalence`, `transportLocalizationInterval`): an arbitrary
   strong monoidal cocontinuous functor `J` need not preserve cofibrations or weak equivalences
   of enriched categories, and neither cone preservation (`hlift`) nor stability rank (`hstab`)
   implies interval recognition. Under the explicitly stated comparisons
   `Cofibration ((changeBaseLift J).map i)` and `WeakEquivalence ((changeBaseLift J).map e)`,
   the transported interval is a valid A.3.5.1 localization interval in `Cat_{S'}`.
3. **A.3.5.1 interval comparison and recognition of `largeLocalizedDiagram`**:
   - Any morphism `u : E₁ ⟶ E₂` under `[1]_V` between A.3.5.1 localization intervals induces a
     weak equivalence `enrichedLocalization i₁ ψ ⟶ enrichedLocalization i₂ ψ`
     (`weakEquivalence_enrichedLocalizationIntervalMap`), natural in diagrams
     (`localizationDiagramIntervalComparison`, `largeLocalizedDiagramIntervalComparison`).
   - Under the explicit interval-preservation comparisons on `(i, e)`, the values of
     `largeLocalizedDiagram J hAe C hP (liftLocalizationInterval J i)` satisfy the A.3.5.4
     fibrant-extension criterion (`IsExcellentModelCategory.exists_extension_largeLocalizedDiagram_iff`)
     and the A.3.5.5 homotopy-category universal property
     (`IsExcellentModelCategory.largeLocalizedDiagram_precomp_injective`,
     `IsExcellentModelCategory.largeLocalizedDiagram_precomp_range`).
   - For any two A.3.5.1 localization intervals in `Cat_{S'}`, the resulting
     `largeLocalizedDiagram` cones at `⊤` are homotopy limits together
     (`IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit_iff_of_interval`), giving
     the interval-independent form
     `IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit_of_interval`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty Opposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.WeakExponentialLimit

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w v u u' a

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false

/-! ### Walking isomorphism transport along `changeBaseLift` -/

section WalkingIsomorphism

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S']
  (J : S ⥤ S') [J.Monoidal]

/-- For a strong monoidal functor `J : S ⥤ S'` (in particular, a strong Cartesian change of base),
the enriched walking isomorphism `[1]~_{S'}` is canonically isomorphic to
`(changeBaseLift J).obj [1]~_S`. -/
def walkingIsomorphismIso :
    walkingIsomorphism.{max w v} S' ≅
      (changeBaseLift.{w, v} J).obj (walkingIsomorphism.{w} S) where
  hom :=
    { obj := fun x ↦ match x with
        | .source => ULift.up WalkingIsomorphismObject.source
        | .target => ULift.up WalkingIsomorphismObject.target
      map := fun _ _ ↦ ε J
      map_id := fun _ ↦ by
        change 𝟙 (𝟙_ S') ≫ ε J = ε J ≫ J.map (𝟙 (𝟙_ S))
        rw [J.map_id, Category.id_comp, Category.comp_id]
      map_comp := fun _ _ _ ↦ by
        change (λ_ (𝟙_ S')).hom ≫ ε J =
          (ε J ⊗ₘ ε J) ≫ μ J (𝟙_ S) (𝟙_ S) ≫ J.map (λ_ (𝟙_ S)).hom
        rw [tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality,
          leftUnitor_naturality] }
  inv :=
    { obj := fun x ↦ match x with
        | ⟨.source⟩ => WalkingIsomorphismObject.source
        | ⟨.target⟩ => WalkingIsomorphismObject.target
      map := fun _ _ ↦ η J
      map_id := fun _ ↦ by
        change (ε J ≫ J.map (𝟙 (𝟙_ S))) ≫ η J = 𝟙 (𝟙_ S')
        rw [J.map_id, Category.comp_id, Functor.Monoidal.ε_η]
      map_comp := fun _ _ _ ↦ by
        change (μ J (𝟙_ S) (𝟙_ S) ≫ J.map (λ_ (𝟙_ S)).hom) ≫ η J =
          (η J ⊗ₘ η J) ≫ (λ_ (𝟙_ S')).hom
        apply (cancel_epi (ε J ⊗ₘ ε J)).1
        rw [tensorHom_comp_tensorHom_assoc, Functor.Monoidal.ε_η, id_tensorHom_id,
          Category.id_comp, tensorHom_def', Category.assoc, Category.assoc,
          ← Functor.LaxMonoidal.left_unitality_assoc, leftUnitor_naturality_assoc,
          Functor.Monoidal.ε_η, Category.comp_id] }
  hom_inv_id := by
    refine EnrichedFunctor.ext S' (fun x ↦ by cases x <;> rfl) (fun x y ↦ ?_)
    change (ε J ≫ η J) ≫ eqToHom _ = 𝟙 (𝟙_ S')
    have h : eqToHom (by cases x <;> cases y <;> rfl) = 𝟙 (𝟙_ S') := by
      cases x <;> cases y <;> rfl
    rw [h, Category.comp_id, Functor.Monoidal.ε_η]
  inv_hom_id := by
    refine EnrichedFunctor.ext S' (fun ⟨x⟩ ↦ by cases x <;> rfl) (fun ⟨x⟩ ⟨y⟩ ↦ ?_)
    change (η J ≫ ε J) ≫ eqToHom _ = 𝟙 (J.obj (𝟙_ S))
    have h : eqToHom (by cases x <;> cases y <;> rfl) = 𝟙 (J.obj (𝟙_ S)) := by
      cases x <;> cases y <;> rfl
    rw [h, Category.comp_id, Functor.Monoidal.η_ε]

variable [HasInitial S] [HasInitial S']
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [PreservesColimit (Functor.empty.{0} S) J]

/-- `walkingArrowUnitIso` and `walkingIsomorphismIso` intertwine the canonical inclusion
`[1] ⟶ [1]~` of the enriched walking arrow into the walking isomorphism. -/
@[reassoc (attr := simp)]
theorem walkingArrowUnitIso_hom_comp_walkingArrowToIsomorphism :
    (walkingArrowUnitIso.{w, v} J).hom ≫
        (changeBaseLift.{w, v} J).map (walkingArrowToIsomorphism.{w} S) =
      walkingArrowToIsomorphism.{max w v} S' ≫ (walkingIsomorphismIso.{w, v} J).hom := by
  refine WalkingArrow.ext (𝟙_ S') rfl rfl ?_
  change (ε J ≫ J.map (𝟙 (𝟙_ S))) ≫ 𝟙 _ = 𝟙 (𝟙_ S') ≫ ε J
  rw [J.map_id, Category.comp_id, Category.comp_id, Category.id_comp]

/-- Inverse-side form of `walkingArrowUnitIso_hom_comp_walkingArrowToIsomorphism`. -/
@[reassoc (attr := simp)]
theorem walkingArrowUnitIso_hom_comp_walkingArrowToIsomorphism_comp_inv :
    (walkingArrowUnitIso.{w, v} J).hom ≫
        (changeBaseLift.{w, v} J).map (walkingArrowToIsomorphism.{w} S) ≫
        (walkingIsomorphismIso.{w, v} J).inv =
      walkingArrowToIsomorphism.{max w v} S' := by
  rw [walkingArrowUnitIso_hom_comp_walkingArrowToIsomorphism_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Transport the equivalence `e : E ⟶ [1]~_S` of an A.3.5.1 localization interval along
`changeBaseLift J` to `(changeBaseLift J).obj E ⟶ [1]~_{S'}`. -/
def liftLocalizationEquivalence {E : EnrichedCat.{w, u, w} S}
    (e : E ⟶ walkingIsomorphism.{w} S) :
    (changeBaseLift.{w, v} J).obj E ⟶ walkingIsomorphism.{max w v} S' :=
  (changeBaseLift.{w, v} J).map e ≫ (walkingIsomorphismIso.{w, v} J).inv

/-- Transporting a factorization `i ≫ e = walkingArrowToIsomorphism S` along `changeBaseLift J`
yields a factorization `liftLocalizationInterval J i ≫ liftLocalizationEquivalence J e =
walkingArrowToIsomorphism S'`. -/
@[reassoc (attr := simp)]
theorem liftLocalizationInterval_comp_liftLocalizationEquivalence
    {E : EnrichedCat.{w, u, w} S}
    (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism.{w} S)
    (he : i ≫ e = walkingArrowToIsomorphism.{w} S) :
    liftLocalizationInterval.{w, v} J i ≫ liftLocalizationEquivalence.{w, v} J e =
      walkingArrowToIsomorphism.{max w v} S' := by
  dsimp only [liftLocalizationInterval, liftLocalizationEquivalence]
  rw [Category.assoc, ← Functor.map_comp_assoc, he,
    walkingArrowUnitIso_hom_comp_walkingArrowToIsomorphism_comp_inv]

end WalkingIsomorphism

/-! ### Enlarged A.3.5.1 localization intervals under explicit preservation comparisons -/

section EnlargedInterval

/-- An HTT Notation A.3.5.1 localization interval in `EnrichedCat V`: a factorization
`[1]_V ⟶ E ⟶ [1]~_V` of `walkingArrowToIsomorphism V` into a cofibration followed by a
weak equivalence. -/
structure EnrichedLocalizationInterval (V : Type u) [Category.{w} V] [MonoidalCategory V]
    [HasInitial V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    [ModelCategory (EnrichedCat.{w, u, w} V)] where
  /-- The intermediate enriched category `E`. -/
  obj : EnrichedCat.{w, u, w} V
  /-- The cofibration `[1]_V ⟶ E`. -/
  i : walkingArrow (𝟙_ V) ⟶ obj
  /-- The weak equivalence `E ⟶ [1]~_V`. -/
  e : obj ⟶ walkingIsomorphism.{w} V
  /-- The factorization `i ≫ e = walkingArrowToIsomorphism V`. -/
  fac : i ≫ e = walkingArrowToIsomorphism.{w} V
  /-- `i` is a cofibration in `EnrichedCat V`. -/
  cof : Cofibration i
  /-- `e` is a weak equivalence in `EnrichedCat V`. -/
  we : WeakEquivalence e

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S']
  [HasInitial S] [HasInitial S']
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  (J : S ⥤ S') [J.Monoidal] [PreservesColimit (Functor.empty.{0} S) J]
  [ModelCategory (EnrichedCat.{max w v, u', max w v} S')]

/-- `liftLocalizationInterval J i` is a cofibration in `EnrichedCat S'` whenever
`(changeBaseLift J).map i` is. -/
theorem cofibration_liftLocalizationInterval {E : EnrichedCat.{w, u, w} S}
    (i : walkingArrow (𝟙_ S) ⟶ E)
    (hi : Cofibration ((changeBaseLift.{w, v} J).map i)) :
    Cofibration (liftLocalizationInterval.{w, v} J i) := by
  dsimp only [liftLocalizationInterval]
  infer_instance

omit [HasInitial S] [HasInitial S']
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [PreservesColimit (Functor.empty.{0} S) J] in
/-- `liftLocalizationEquivalence J e` is a weak equivalence in `EnrichedCat S'` whenever
`(changeBaseLift J).map e` is. -/
theorem weakEquivalence_liftLocalizationEquivalence {E : EnrichedCat.{w, u, w} S}
    (e : E ⟶ walkingIsomorphism.{w} S)
    (hwe : WeakEquivalence ((changeBaseLift.{w, v} J).map e)) :
    WeakEquivalence (liftLocalizationEquivalence.{w, v} J e) := by
  dsimp only [liftLocalizationEquivalence]
  infer_instance

/-- Construct the enlarged HTT Notation A.3.5.1 localization interval in `EnrichedCat S'` from
an interval in `EnrichedCat S` and the explicit preservation comparisons on its cofibration and
weak equivalence. -/
def transportLocalizationInterval [ModelCategory (EnrichedCat.{w, u, w} S)]
    (I : EnrichedLocalizationInterval S)
    (hcof : Cofibration ((changeBaseLift.{w, v} J).map I.i))
    (hwe : WeakEquivalence ((changeBaseLift.{w, v} J).map I.e)) :
    EnrichedLocalizationInterval S' where
  obj := (changeBaseLift.{w, v} J).obj I.obj
  i := liftLocalizationInterval.{w, v} J I.i
  e := liftLocalizationEquivalence.{w, v} J I.e
  fac := liftLocalizationInterval_comp_liftLocalizationEquivalence J I.i I.e I.fac
  cof := cofibration_liftLocalizationInterval J I.i hcof
  we := weakEquivalence_liftLocalizationEquivalence J I.e hwe

end EnlargedInterval

section CompatibleEnlargedInterval

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S'] [SymmetricCategory S] [SymmetricCategory S']
  [ModelCategory S] [ModelCategory S'] [(weakEquivalences S).IsMonoidal] [(weakEquivalences S').IsMonoidal]
  [HasInitial S] [HasInitial S']
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  (J : S ⥤ S') [J.Monoidal] [PreservesColimitsOfSize.{w, w} J]

/-- An original localization interval remains a localization interval under
a strong monoidal enlargement preserving original-small colimits and the
two indicated classes of maps in the base models. -/
def IsExcellentModelCategory.transportLocalizationInterval_of_base
    (hS : IsExcellentModelCategory S) (hS' : IsExcellentModelCategory S')
    (hCof : ∀ {X Y : S} (f : X ⟶ Y), Cofibration f → Cofibration (J.map f))
    (hWeak : ∀ {X Y : S} (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (J.map f)) :
    letI := hS.enrichedModel
    letI := hS'.enrichedModel
    EnrichedLocalizationInterval S → EnrichedLocalizationInterval S' := by
  let := hS.enrichedModel
  let := hS'.enrichedModel
  let : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  intro I
  exact transportLocalizationInterval J I
    (IsExcellentModelCategory.cofibration_changeBaseLift J hS hS' hCof I.i I.cof)
    (IsExcellentModelCategory.weakEquivalence_changeBaseLift J hWeak hS hS' I.e I.we)

end CompatibleEnlargedInterval

/-! ### Generic interval comparison for HTT Notation A.3.5.1 localizations -/

section IntervalComparison

attribute [local instance] EnrichedCoproducts.hasCoproducts

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- A morphism `u : E₁ ⟶ E₂` under `[1]_V` (`i₁ ≫ u = i₂`) induces a comparison functor
`C[W⁻¹]_{i₁} ⟶ C[W⁻¹]_{i₂}` between the enriched localizations built with `i₁` and `i₂`. -/
def enrichedLocalizationIntervalMap [HasPushouts (EnrichedCat.{w, u, w} V)]
    {E₁ E₂ C : EnrichedCat.{w, u, w} V}
    {i₁ : walkingArrow (𝟙_ V) ⟶ E₁} {i₂ : walkingArrow (𝟙_ V) ⟶ E₂}
    (u : E₁ ⟶ E₂) (hu : i₁ ≫ u = i₂)
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)) :
    enrichedLocalization i₁ ψ ⟶ enrichedLocalization i₂ ψ :=
  enrichedLocalizationDesc (toEnrichedLocalization i₂ ψ)
    (fun w ↦ u ≫ enrichedLocalizationCell i₂ ψ w)
    (fun w ↦ by rw [← Category.assoc, hu, enrichedLocalizationCell_condition])

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_intervalMap [HasPushouts (EnrichedCat.{w, u, w} V)]
    {E₁ E₂ C : EnrichedCat.{w, u, w} V}
    {i₁ : walkingArrow (𝟙_ V) ⟶ E₁} {i₂ : walkingArrow (𝟙_ V) ⟶ E₂}
    (u : E₁ ⟶ E₂) (hu : i₁ ≫ u = i₂)
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)) :
    toEnrichedLocalization i₁ ψ ≫ enrichedLocalizationIntervalMap u hu ψ =
      toEnrichedLocalization i₂ ψ :=
  toEnrichedLocalization_desc _ _ _

@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_intervalMap [HasPushouts (EnrichedCat.{w, u, w} V)]
    {E₁ E₂ C : EnrichedCat.{w, u, w} V}
    {i₁ : walkingArrow (𝟙_ V) ⟶ E₁} {i₂ : walkingArrow (𝟙_ V) ⟶ E₂}
    (u : E₁ ⟶ E₂) (hu : i₁ ≫ u = i₂)
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)) (w : W) :
    enrichedLocalizationCell i₁ ψ w ≫ enrichedLocalizationIntervalMap u hu ψ =
      u ≫ enrichedLocalizationCell i₂ ψ w :=
  enrichedLocalizationCell_desc _ _ _ w

/-- Naturality of `enrichedLocalizationIntervalMap` on a `localizationDiagram`. -/
def localizationDiagramIntervalComparison [HasPushouts (EnrichedCat.{w, u, w} V)]
    {J : Type*} [Category J]
    {E₁ E₂ : EnrichedCat.{w, u, w} V}
    {i₁ : walkingArrow (𝟙_ V) ⟶ E₁} {i₂ : walkingArrow (𝟙_ V) ⟶ E₂}
    (u : E₁ ⟶ E₂) (hu : i₁ ≫ u = i₂)
    (R : J ⥤ EnrichedCat.{w, u, w} V) (ι : J → Type w)
    (ψ : ∀ j, ι j → (walkingArrow (𝟙_ V) ⟶ R.obj j))
    (m : ∀ {j k}, (j ⟶ k) → ι j → ι k)
    (hm : ∀ {j k} (f : j ⟶ k) (x : ι j), ψ k (m f x) = ψ j x ≫ R.map f)
    (m_id : ∀ j (x : ι j), m (𝟙 j) x = x)
    (m_comp : ∀ {j k l} (f : j ⟶ k) (g : k ⟶ l) (x : ι j), m (f ≫ g) x = m g (m f x)) :
    localizationDiagram i₁ R ι ψ m hm m_id m_comp ⟶
      localizationDiagram i₂ R ι ψ m hm m_id m_comp where
  app j := enrichedLocalizationIntervalMap u hu (ψ j)
  naturality {j k} f := by
    refine enrichedLocalization_hom_ext ?_ (fun x ↦ ?_)
    · rw [toEnrichedLocalization_localizationDiagram_map_assoc,
        toEnrichedLocalization_intervalMap, toEnrichedLocalization_intervalMap_assoc,
        toEnrichedLocalization_localizationDiagram_map]
    · rw [enrichedLocalizationCell_localizationDiagram_map_assoc,
        enrichedLocalizationCell_intervalMap, enrichedLocalizationCell_intervalMap_assoc,
        enrichedLocalizationCell_localizationDiagram_map]

/-- Any comparison morphism `u : E₁ ⟶ E₂` under `[1]_V` between two HTT Notation A.3.5.1
localization intervals induces a weak equivalence `C[W⁻¹]_{i₁} ⟶ C[W⁻¹]_{i₂}` (using the
homotopy-category universal property of HTT Proposition A.3.5.5). -/
theorem weakEquivalence_enrichedLocalizationIntervalMap
    [ModelCategory V] [(weakEquivalences V).IsMonoidal]
    [ModelCategory (EnrichedCat.{w, u, w} V)]
    [HasPushouts (EnrichedCat.{w, u, w} V)]
    (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w, u, w} V))
    (hInvert : EnrichedInvertibility (V := V))
    [IsCofibrant (walkingArrow.{w} (𝟙_ V))]
    {E₁ E₂ C : EnrichedCat.{w, u, w} V}
    {i₁ : walkingArrow (𝟙_ V) ⟶ E₁} (e₁ : E₁ ⟶ walkingIsomorphism.{w} V)
    (he₁ : i₁ ≫ e₁ = walkingArrowToIsomorphism.{w} V) [Cofibration i₁] [WeakEquivalence e₁]
    {i₂ : walkingArrow (𝟙_ V) ⟶ E₂} (e₂ : E₂ ⟶ walkingIsomorphism.{w} V)
    (he₂ : i₂ ≫ e₂ = walkingArrowToIsomorphism.{w} V) [Cofibration i₂] [WeakEquivalence e₂]
    (u : E₁ ⟶ E₂) (hu : i₁ ≫ u = i₂)
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)) :
    WeakEquivalence (enrichedLocalizationIntervalMap u hu ψ) := by
  let L := toHoEnrichedCat V
  let f := enrichedLocalizationIntervalMap u hu ψ
  have hf : L.map (toEnrichedLocalization i₁ ψ) ≫ L.map f =
      L.map (toEnrichedLocalization i₂ ψ) := by
    rw [← L.map_comp, toEnrichedLocalization_intervalMap]
  have hmem : L.map (toEnrichedLocalization i₁ ψ) ∈
      Set.range (fun φ : L.obj (enrichedLocalization i₂ ψ) ⟶ L.obj (enrichedLocalization i₁ ψ) ↦
        L.map (toEnrichedLocalization i₂ ψ) ≫ φ) := by
    rw [enrichedLocalization_precomp_range hW hProper hInvert i₂ e₂ he₂ ψ]
    intro w
    obtain ⟨a⟩ := inducedHoFunctor_map hW (toEnrichedLocalization i₁ ψ)
    have hiso : IsIso ((forgetHo (toEnrichedLocalization i₁ ψ)).map (localizedClassifiedEdge (ψ w))) :=
      (isIso_localizedClassifiedEdge_comp_iff (ψ w) (toEnrichedLocalization i₁ ψ)).1
        (isIso_localizedClassifiedEdge_toEnrichedLocalization i₁ ψ hW e₁ he₁ w)
    exact (NatIso.isIso_map_iff a _).2 hiso
  obtain ⟨χ, hχ⟩ := hmem
  dsimp only at hχ
  have h₁ : L.map f ≫ χ = 𝟙 (L.obj (enrichedLocalization i₁ ψ)) := by
    apply enrichedLocalization_precomp_injective hW hProper hInvert i₁ e₁ he₁ ψ
    dsimp only
    rw [← Category.assoc, hf, hχ, Category.comp_id]
  have h₂ : χ ≫ L.map f = 𝟙 (L.obj (enrichedLocalization i₂ ψ)) := by
    apply enrichedLocalization_precomp_injective hW hProper hInvert i₂ e₂ he₂ ψ
    dsimp only
    rw [← Category.assoc, hχ, hf, Category.comp_id]
  have : IsIso (L.map f) := ⟨⟨χ, h₁, h₂⟩⟩
  exact (weakEquivalence_iff_localization_map_isIso L f).2 inferInstance

end IntervalComparison

/-! ### Cross-universe invariance of `IsHomotopyLimit (topCone _)` -/

section CrossUniverseInvariance

private theorem isHomotopyLimit_whisker_of_equivalence_gen
    {M : Type*} [Category M] [ModelCategory M]
    {K₁ K₂ : Type*} [Category K₁] [Category K₂]
    [HasLimitsOfShape K₁ M] [HasLimitsOfShape K₂ M]
    (eqv : K₂ ≌ K₁) (F : K₁ ⥤ M) (s : Cone F)
    (h : IsHomotopyLimit s) : IsHomotopyLimit (s.whisker eqv.functor) := by
  obtain ⟨R, hR⟩ := h
  have hRf : IsInjectivelyFibrant (eqv.functor ⋙ R.diagram) := fun A B i hi ↦ by
    let hT₁ := Functor.isTerminalConst K₁ (terminalIsTerminal (C := M))
    let hT₂ := Functor.isTerminalConst K₂ (terminalIsTerminal (C := M))
    let tA := eqv.inverse ⋙ A
    let tB := eqv.inverse ⋙ B
    let ti : tA ⟶ tB := Functor.whiskerLeft eqv.inverse i
    have hti : (injectiveCofibrations K₁ M ⊓ diagramWeakEquivalences K₁ M) ti :=
      ⟨fun k ↦ hi.1 (eqv.inverse.obj k), fun k ↦ hi.2 (eqv.inverse.obj k)⟩
    constructor
    intro f g sq
    let eR : eqv.inverse ⋙ eqv.functor ⋙ R.diagram ≅ R.diagram :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eqv.counitIso R.diagram ≪≫
        Functor.leftUnitor R.diagram
    let sq' : CommSq (Functor.whiskerLeft eqv.inverse f ≫ eR.hom) ti
        (hT₁.from R.diagram) (hT₁.from tB) := ⟨hT₁.hom_ext _ _⟩
    obtain ⟨m⟩ := ((R.fibrant ti hti).sq_hasLift sq').exists_lift
    let l : B ⟶ eqv.functor ⋙ R.diagram :=
      (Functor.leftUnitor B).inv ≫ Functor.whiskerRight eqv.unitIso.hom B ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft eqv.functor (m.l ≫ eR.inv) ≫
        (Functor.associator _ _ _).symm.hom ≫ Functor.whiskerRight eqv.unitIso.inv _ ≫
        (Functor.leftUnitor _).hom
    refine CommSq.HasLift.mk' ⟨l, ?_, hT₂.hom_ext _ _⟩
    ext k
    have hmk := NatTrans.congr_app m.fac_left (eqv.functor.obj k)
    change (i.app (eqv.inverse.obj (eqv.functor.obj k))) ≫ m.l.app (eqv.functor.obj k) =
      f.app (eqv.inverse.obj (eqv.functor.obj k)) ≫ eR.hom.app (eqv.functor.obj k) at hmk
    dsimp only [l, eR, NatTrans.comp_app, Functor.comp_obj, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Functor.leftUnitor_hom_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv] at hmk ⊢
    simp only [Category.id_comp, Category.comp_id] at hmk ⊢
    have hi_nat := i.naturality (eqv.unitIso.hom.app k)
    have hf_nat := f.naturality (eqv.unitIso.hom.app k)
    change A.map (eqv.unitIso.hom.app k) ≫ i.app (eqv.inverse.obj (eqv.functor.obj k)) =
      i.app k ≫ B.map (eqv.unitIso.hom.app k) at hi_nat
    change A.map (eqv.unitIso.hom.app k) ≫ f.app (eqv.inverse.obj (eqv.functor.obj k)) =
      f.app k ≫ (eqv.functor ⋙ R.diagram).map (eqv.unitIso.hom.app k) at hf_nat
    simp only [Category.assoc]
    rw [← reassoc_of% hi_nat, reassoc_of% hmk, ← R.diagram.map_comp_assoc,
      eqv.counitIso.hom_inv_id_app]
    have h1 : R.diagram.map (𝟙 ((eqv.inverse ⋙ eqv.functor).obj (eqv.functor.obj k))) = 𝟙 _ :=
      R.diagram.map_id _
    rw [h1]
    change A.map (eqv.unitIso.hom.app k) ≫ f.app (eqv.inverse.obj (eqv.functor.obj k)) ≫
      𝟙 _ ≫ (eqv.functor ⋙ R.diagram).map (eqv.unitIso.inv.app k) ≫ 𝟙 _ = f.app k
    rw [Category.id_comp, Category.comp_id, ← Category.assoc, hf_nat, Category.assoc]
    change f.app k ≫ (eqv.functor ⋙ R.diagram).map (eqv.unitIso.hom.app k) ≫
      (eqv.functor ⋙ R.diagram).map (eqv.unitIso.inv.app k) = f.app k
    rw [← (eqv.functor ⋙ R.diagram).map_comp, eqv.unitIso.hom_inv_id_app]
    change f.app k ≫ (eqv.functor ⋙ R.diagram).map (𝟙 k) = f.app k
    rw [(eqv.functor ⋙ R.diagram).map_id, Category.comp_id]
  let R' : InjectiveFibrantReplacement (eqv.functor ⋙ F) :=
    { diagram := eqv.functor ⋙ R.diagram
      hom := Functor.whiskerLeft eqv.functor R.hom
      weakEquivalence := fun k ↦ R.weakEquivalence (eqv.functor.obj k)
      fibrant := hRf }
  refine ⟨R', ?_⟩
  let isLim1 : IsLimit ((limit.cone R.diagram).whisker eqv.functor) :=
    (Functor.Initial.isLimitWhiskerEquiv eqv.functor _).2 (limit.isLimit R.diagram)
  let isoLim : limit R.diagram ≅ limit (eqv.functor ⋙ R.diagram) :=
    isLim1.conePointUniqueUpToIso (limit.isLimit (eqv.functor ⋙ R.diagram))
  have hcmp : R.comparison s ≫ isoLim.hom = R'.comparison (s.whisker eqv.functor) := by
    apply limit.hom_ext
    intro k
    rw [Category.assoc]
    have h1 : isoLim.hom ≫ limit.π (eqv.functor ⋙ R.diagram) k =
        limit.π R.diagram (eqv.functor.obj k) :=
      isLim1.conePointUniqueUpToIso_hom_comp (limit.isLimit _) k
    rw [h1]
    simp [InjectiveFibrantReplacement.comparison, R']
  rw [← hcmp]
  infer_instance

private theorem isHomotopyLimit_whiskerEquiv_iff_gen
    {M : Type*} [Category M] [ModelCategory M]
    {K₁ K₂ : Type*} [Category K₁] [Category K₂]
    [HasLimitsOfShape K₁ M] [HasLimitsOfShape K₂ M]
    (e : K₂ ≌ K₁) (D : K₁ ⥤ M) (c : Cone D) :
    IsHomotopyLimit c ↔ IsHomotopyLimit (c.whisker e.functor) := by
  constructor
  · exact isHomotopyLimit_whisker_of_equivalence_gen e D c
  · intro h
    have h2 := isHomotopyLimit_whisker_of_equivalence_gen e.symm (e.functor ⋙ D)
      (c.whisker e.functor) h
    obtain ⟨R, hR⟩ := h2
    let eD : e.inverse ⋙ e.functor ⋙ D ≅ D :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso D ≪≫
        Functor.leftUnitor D
    let R' : InjectiveFibrantReplacement D :=
      { diagram := R.diagram
        hom := eD.inv ≫ R.hom
        weakEquivalence := fun k ↦ (weakEquivalences M).comp_mem _ _
          (mem_weakEquivalences (eD.inv.app k)) (R.weakEquivalence k)
        fibrant := R.fibrant }
    refine ⟨R', ?_⟩
    have hcmp : R'.comparison c = R.comparison ((c.whisker e.functor).whisker e.inverse) := by
      apply limit.hom_ext
      intro k
      simp only [InjectiveFibrantReplacement.comparison, R', limit.lift_π, Cone.postcompose_obj_π,
        NatTrans.comp_app, Cone.whisker_π, Functor.whiskerLeft_app, eD, Iso.trans_inv,
        Iso.symm_inv, Functor.isoWhiskerRight_inv, Functor.leftUnitor_inv_app,
        Functor.associator_hom_app, Category.id_comp, Category.comp_id]
      rw [← Category.assoc]
      congr 1
      exact c.w (e.counitIso.inv.app k)
    rwa [hcmp]

private theorem isHomotopyLimit_topCone_iff_lift
    {A : Type w} [PartialOrder A] [OrderTop A]
    {M : Type u'} [Category.{max w v} M] [ModelCategory M]
    [IsLocallyPresentable.{max w v} M]
    [HasLimitsOfSize.{max w v, max w v} M]
    [HasLimitsOfSize.{w, w} M]
    {I G : MorphismProperty M} [IsSmall.{max w v} I] [IsSmall.{max w v} G]
    (hI : I.rlp = trivialFibrations M) (hG : G.rlp = fibrations M)
    {F F' : Aᵒᵖ ⥤ M} (φ : F ⟶ F') (hφ : ∀ a, WeakEquivalence (φ.app a)) :
    IsHomotopyLimit (topCone F) ↔ IsHomotopyLimit (topCone F') := by
  let : PartialOrder (ULift.{v, w} A) := PartialOrder.lift ULift.down ULift.down_injective
  let : Top (ULift.{v, w} A) := ⟨ULift.up ⊤⟩
  let : OrderTop (ULift.{v, w} A) := ⟨fun ⟨a⟩ ↦ le_top (a := a)⟩
  let eA : (ULift.{v, w} A)ᵒᵖ ≌ Aᵒᵖ :=
    { functor :=
        { obj := fun x ↦ op x.unop.down
          map := fun {x y} f ↦
            (homOfLE (X := A) (show y.unop.down ≤ x.unop.down from leOfHom (X := ULift.{v, w} A) f.unop)).op }
      inverse :=
        { obj := fun x ↦ op (ULift.up x.unop)
          map := fun {x y} f ↦
            (homOfLE (X := ULift.{v, w} A) (show ULift.up y.unop ≤ ULift.up x.unop from
              leOfHom (X := A) f.unop)).op }
      unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
      counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _) }
  let eB : (BelowTop (ULift.{v, w} A))ᵒᵖ ≌ (BelowTop A)ᵒᵖ :=
    { functor :=
        { obj := fun x ↦ op ⟨x.unop.1.down, fun h ↦ x.unop.2 (ULift.ext h)⟩
          map := fun {x y} f ↦
            (homOfLE (X := BelowTop A)
              (x := ⟨y.unop.1.down, fun h ↦ y.unop.2 (ULift.ext h)⟩)
              (y := ⟨x.unop.1.down, fun h ↦ x.unop.2 (ULift.ext h)⟩)
              (leOfHom (X := BelowTop (ULift.{v, w} A)) f.unop)).op }
      inverse :=
        { obj := fun x ↦ op ⟨ULift.up x.unop.1, fun h ↦ x.unop.2 (congrArg ULift.down h)⟩
          map := fun {x y} f ↦
            (homOfLE (X := BelowTop (ULift.{v, w} A))
              (x := ⟨ULift.up y.unop.1, fun h ↦ y.unop.2 (congrArg ULift.down h)⟩)
              (y := ⟨ULift.up x.unop.1, fun h ↦ x.unop.2 (congrArg ULift.down h)⟩)
              (leOfHom (X := BelowTop A) f.unop)).op }
      unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
      counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _) }
  have hcone (D : Aᵒᵖ ⥤ M) :
      (topCone D).whisker eB.functor = topCone (eA.functor ⋙ D) := rfl
  rw [isHomotopyLimit_whiskerEquiv_iff_gen eB _ (topCone F),
    isHomotopyLimit_whiskerEquiv_iff_gen eB _ (topCone F'),
    hcone F, hcone F']
  exact isHomotopyLimit_topCone_iff hI hG (Functor.whiskerLeft eA.functor φ)
    (fun a ↦ hφ (eA.functor.obj a))

end CrossUniverseInvariance

/-! ### Recognizing `largeLocalizedDiagram` as an A.3.5.1 localization and interval independence -/

section LargeLocalizationRecognition

attribute [local instance] EnrichedCoproducts.hasCoproducts

private theorem isCofibrant_walkingArrow_excellent
    {V : Type u'} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
    [ModelCategory V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    [(weakEquivalences V).IsMonoidal]
    (hV : IsExcellentModelCategory V) :
    letI := hV.enrichedModel
    IsCofibrant (walkingArrow.{w} (𝟙_ V)) := by
  let := hV.enrichedModel
  have := hV.isLocallyPresentable
  have := hV.preservesColimits_tensorLeft
  have := hV.preservesColimits_tensorRight
  have := hV.allCofibrant (𝟙_ V)
  obtain ⟨I, A, B, i, -, -, hI, -⟩ := hV.exists_generators
  exact isCofibrant_walkingArrow_unit i hI
    (hV.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations i hI).symm)

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [MonoidalClosed S]
  [CartesianMonoidalCategory S'] [SymmetricCategory S']
  [ModelCategory S']
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [(weakEquivalences S').IsMonoidal]

/-- Comparison natural transformation on `largeLocalizedDiagram` induced by a morphism
`u : E₁ ⟶ E₂` under `[1]_{S'}`. -/
def largeLocalizedDiagramIntervalComparison
    (J : S ⥤ S') [J.LaxMonoidal]
    {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜] (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    [HasInitial S'] [HasPushouts (EnrichedCat.{max w v, u', max w v} S')]
    {E₁ E₂ : EnrichedCat.{max w v, u', max w v} S'}
    {i₁ : walkingArrow (𝟙_ S') ⟶ E₁} {i₂ : walkingArrow (𝟙_ S') ⟶ E₂}
    (u : E₁ ⟶ E₂) (hu : i₁ ≫ u = i₂) :
    largeLocalizedDiagram.{w, v} J hAe C hP i₁ ⟶
      largeLocalizedDiagram.{w, v} J hAe C hP i₂ where
  app a := enrichedLocalizationIntervalMap u hu (largeFamily (𝒜 := 𝒜) J (C.obj a.unop))
  naturality {a b} f := by
    refine enrichedLocalization_hom_ext ?_ (fun w ↦ ?_)
    · rw [toEnrichedLocalization_largeLocalizedDiagram_map_assoc,
        toEnrichedLocalization_intervalMap, toEnrichedLocalization_intervalMap_assoc,
        toEnrichedLocalization_largeLocalizedDiagram_map]
    · rw [enrichedLocalizationCell_largeLocalizedDiagram_map_assoc,
        enrichedLocalizationCell_intervalMap, enrichedLocalizationCell_intervalMap_assoc,
        enrichedLocalizationCell_largeLocalizedDiagram_map]

/-- **HTT Lemma A.3.5.4 recognition for `largeLocalizedDiagram` with the transported interval.**
Under the explicitly stated cofibration and weak-equivalence preservation comparisons on the
original interval `(i, e)`, each value `(largeLocalizedDiagram J hAe C hP
(liftLocalizationInterval J i)).obj a` satisfies the fibrant-extension criterion of
`exists_extension_enrichedLocalization_iff` in `Cat_{S'}`: a functor from `J_!(𝒜_f^{C_a})` to a
fibrant `D : Cat_{S'}` extends to the localization if and only if it carries every projective
weak equivalence in `largeFamily J (C.obj a.unop)` to an equivalence in `D`. -/
theorem IsExcellentModelCategory.exists_extension_largeLocalizedDiagram_iff
    [HasInitial S]
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
    (hS' : IsExcellentModelCategory S')
    (J : S ⥤ S') [J.Monoidal] [PreservesColimit (Functor.empty.{0} S) J]
    {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜] (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E : EnrichedCat.{w, u, w} S}
    (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism.{w} S)
    (he : i ≫ e = walkingArrowToIsomorphism.{w} S)
    (hi_lift : letI := hS'.enrichedModel; Cofibration ((changeBaseLift.{w, v} J).map i))
    (hwe_lift : letI := hS'.enrichedModel; WeakEquivalence ((changeBaseLift.{w, v} J).map e))
    (a : Aᵒᵖ) {D : EnrichedCat.{max w v, u', max w v} S'}
    (hD : letI := hS'.enrichedModel; IsFibrant D)
    (f₀ : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J (C.obj a.unop) ⟶ D) :
    letI := hS'.enrichedModel
    letI := hS'.hasColimitsOfSize_enrichedCat
    (∃ f : (largeLocalizedDiagram.{w, v} J hAe C hP
        (liftLocalizationInterval.{w, v} J i)).obj a ⟶ D,
      toEnrichedLocalization (liftLocalizationInterval.{w, v} J i)
        (largeFamily (𝒜 := 𝒜) J (C.obj a.unop)) ≫ f = f₀) ↔
      ∀ w, IsIso (localizedClassifiedEdge (largeFamily (𝒜 := 𝒜) J (C.obj a.unop) w ≫ f₀)) := by
  let := hS'.enrichedModel
  let := hS'.hasColimitsOfSize_enrichedCat
  have : Cofibration (liftLocalizationInterval.{w, v} J i) :=
    cofibration_liftLocalizationInterval J i hi_lift
  have : WeakEquivalence (liftLocalizationEquivalence.{w, v} J e) :=
    weakEquivalence_liftLocalizationEquivalence J e hwe_lift
  exact exists_extension_enrichedLocalization_iff
    (liftLocalizationInterval.{w, v} J i) (largeFamily (𝒜 := 𝒜) J (C.obj a.unop))
    hS'.enrichedModel_weakEquivalences hS'.enrichedModel_isLeftProper
    hS'.enrichedModel_enrichedInvertibility
    (liftLocalizationEquivalence.{w, v} J e)
    (liftLocalizationInterval_comp_liftLocalizationEquivalence J i e he) f₀

/-- **HTT Proposition A.3.5.5 (injectivity) for `largeLocalizedDiagram` with the transported
interval**, under the explicit cofibration and weak-equivalence preservation comparisons on
`(i, e)`. -/
theorem IsExcellentModelCategory.largeLocalizedDiagram_precomp_injective
    [HasInitial S]
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
    (hS' : IsExcellentModelCategory S')
    (J : S ⥤ S') [J.Monoidal] [PreservesColimit (Functor.empty.{0} S) J]
    {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜] (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E : EnrichedCat.{w, u, w} S}
    (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism.{w} S)
    (he : i ≫ e = walkingArrowToIsomorphism.{w} S)
    (hi_lift : letI := hS'.enrichedModel; Cofibration ((changeBaseLift.{w, v} J).map i))
    (hwe_lift : letI := hS'.enrichedModel; WeakEquivalence ((changeBaseLift.{w, v} J).map e))
    (a : Aᵒᵖ) (D : EnrichedCat.{max w v, u', max w v} S') :
    letI := hS'.enrichedModel
    letI := hS'.hasColimitsOfSize_enrichedCat
    Function.Injective fun φ :
      (toHoEnrichedCat S').obj ((largeLocalizedDiagram.{w, v} J hAe C hP
        (liftLocalizationInterval.{w, v} J i)).obj a) ⟶ (toHoEnrichedCat S').obj D ↦
      (toHoEnrichedCat S').map (toEnrichedLocalization (liftLocalizationInterval.{w, v} J i)
        (largeFamily (𝒜 := 𝒜) J (C.obj a.unop))) ≫ φ := by
  let := hS'.enrichedModel
  let := hS'.hasColimitsOfSize_enrichedCat
  have : Cofibration (liftLocalizationInterval.{w, v} J i) :=
    cofibration_liftLocalizationInterval J i hi_lift
  have : WeakEquivalence (liftLocalizationEquivalence.{w, v} J e) :=
    weakEquivalence_liftLocalizationEquivalence J e hwe_lift
  have : IsCofibrant (walkingArrow.{max w v} (𝟙_ S')) := isCofibrant_walkingArrow_excellent hS'
  exact enrichedLocalization_precomp_injective
    hS'.enrichedModel_weakEquivalences hS'.enrichedModel_isLeftProper
    hS'.enrichedModel_enrichedInvertibility
    (liftLocalizationInterval.{w, v} J i)
    (liftLocalizationEquivalence.{w, v} J e)
    (liftLocalizationInterval_comp_liftLocalizationEquivalence J i e he)
    (largeFamily (𝒜 := 𝒜) J (C.obj a.unop)) D

/-- **HTT Proposition A.3.5.5 (image characterization) for `largeLocalizedDiagram` with the
transported interval**, under the explicit cofibration and weak-equivalence preservation
comparisons on `(i, e)`. -/
theorem IsExcellentModelCategory.largeLocalizedDiagram_precomp_range
    [HasInitial S]
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
    (hS' : IsExcellentModelCategory S')
    (J : S ⥤ S') [J.Monoidal] [PreservesColimit (Functor.empty.{0} S) J]
    {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜] (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E : EnrichedCat.{w, u, w} S}
    (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism.{w} S)
    (he : i ≫ e = walkingArrowToIsomorphism.{w} S)
    (hi_lift : letI := hS'.enrichedModel; Cofibration ((changeBaseLift.{w, v} J).map i))
    (hwe_lift : letI := hS'.enrichedModel; WeakEquivalence ((changeBaseLift.{w, v} J).map e))
    (a : Aᵒᵖ) (D : EnrichedCat.{max w v, u', max w v} S') :
    letI := hS'.enrichedModel
    letI := hS'.hasColimitsOfSize_enrichedCat
    Set.range (fun φ :
      (toHoEnrichedCat S').obj ((largeLocalizedDiagram.{w, v} J hAe C hP
        (liftLocalizationInterval.{w, v} J i)).obj a) ⟶ (toHoEnrichedCat S').obj D ↦
      (toHoEnrichedCat S').map (toEnrichedLocalization (liftLocalizationInterval.{w, v} J i)
        (largeFamily (𝒜 := 𝒜) J (C.obj a.unop))) ≫ φ) =
    {φ | ∀ w, IsIso ((inducedHoFunctor hS'.enrichedModel_weakEquivalences φ).map
      (localizedClassifiedEdge (largeFamily (𝒜 := 𝒜) J (C.obj a.unop) w)))} := by
  let := hS'.enrichedModel
  let := hS'.hasColimitsOfSize_enrichedCat
  have : Cofibration (liftLocalizationInterval.{w, v} J i) :=
    cofibration_liftLocalizationInterval J i hi_lift
  have : WeakEquivalence (liftLocalizationEquivalence.{w, v} J e) :=
    weakEquivalence_liftLocalizationEquivalence J e hwe_lift
  have : IsCofibrant (walkingArrow.{max w v} (𝟙_ S')) := isCofibrant_walkingArrow_excellent hS'
  exact enrichedLocalization_precomp_range
    hS'.enrichedModel_weakEquivalences hS'.enrichedModel_isLeftProper
    hS'.enrichedModel_enrichedInvertibility
    (liftLocalizationInterval.{w, v} J i)
    (liftLocalizationEquivalence.{w, v} J e)
    (liftLocalizationInterval_comp_liftLocalizationEquivalence J i e he)
    (largeFamily (𝒜 := 𝒜) J (C.obj a.unop)) D

/-- **Independence of `largeLocalizedDiagram` from the choice of A.3.5.1 localization interval in
`Cat_{S'}`**: for any two A.3.5.1 localization intervals `(E₁, i₁, e₁)` and `(E₂, i₂, e₂)` in
`Cat_{S'}`, the two large localized diagrams are connected by a two-step zigzag of natural
objectwise weak equivalences, so their top cones are homotopy limits together. -/
theorem IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit_iff_of_interval
    (hS' : IsExcellentModelCategory S')
    (J : S ⥤ S') [J.LaxMonoidal]
    {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜] (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E₁ E₂ : EnrichedCat.{max w v, u', max w v} S'}
    (i₁ : walkingArrow (𝟙_ S') ⟶ E₁) (e₁ : E₁ ⟶ walkingIsomorphism.{max w v} S')
    (he₁ : i₁ ≫ e₁ = walkingArrowToIsomorphism.{max w v} S')
    (hi₁ : letI := hS'.enrichedModel; Cofibration i₁)
    (hwe₁ : letI := hS'.enrichedModel; WeakEquivalence e₁)
    (i₂ : walkingArrow (𝟙_ S') ⟶ E₂) (e₂ : E₂ ⟶ walkingIsomorphism.{max w v} S')
    (he₂ : i₂ ≫ e₂ = walkingArrowToIsomorphism.{max w v} S')
    (hi₂ : letI := hS'.enrichedModel; Cofibration i₂)
    (hwe₂ : letI := hS'.enrichedModel; WeakEquivalence e₂) :
    letI := hS'.enrichedModel
    letI := hS'.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
    letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
      hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
    letI := hS'.hasColimitsOfSize_enrichedCat
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP i₁)) ↔
      IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP i₂)) := by
  let := hS'.enrichedModel
  let := hS'.isLocallyPresentable_enrichedCat
  have : HasLimitsOfSize.{max w v, max w v} (EnrichedCat.{max w v, u', max w v} S') :=
    hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
  have : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
    hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
  let := hS'.hasColimitsOfSize_enrichedCat
  have : IsCofibrant (walkingArrow.{max w v} (𝟙_ S')) := isCofibrant_walkingArrow_excellent hS'
  obtain ⟨I, G, hIs, hGs, hI, hG⟩ := hS'.enrichedModel_exists_rlpGenerators
  let := hIs
  let := hGs
  -- Factor `walkingArrowToIsomorphism S'` into a cofibration `i₀` and a trivial fibration `p₀`.
  let d := MorphismProperty.factorizationData
    (cofibrations (EnrichedCat.{max w v, u', max w v} S'))
    (trivialFibrations (EnrichedCat.{max w v, u', max w v} S'))
    (walkingArrowToIsomorphism.{max w v} S')
  have : Cofibration d.i := (cofibration_iff _).2 d.hi
  have : Fibration d.p := (fibration_iff _).2 d.hp.1
  have : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  -- Lift `i₁` and `i₂` against the trivial fibration `d.p`.
  let sq₁ : CommSq d.i i₁ d.p e₁ := ⟨d.fac.trans he₁.symm⟩
  let sq₂ : CommSq d.i i₂ d.p e₂ := ⟨d.fac.trans he₂.symm⟩
  have h1 := isHomotopyLimit_topCone_iff_lift.{w, v} hI hG
    (largeLocalizedDiagramIntervalComparison.{w, v} J hAe C hP sq₁.lift sq₁.fac_left)
    (fun a ↦ weakEquivalence_enrichedLocalizationIntervalMap
      hS'.enrichedModel_weakEquivalences hS'.enrichedModel_isLeftProper
      hS'.enrichedModel_enrichedInvertibility e₁ he₁ d.p d.fac sq₁.lift sq₁.fac_left _)
  have h2 := isHomotopyLimit_topCone_iff_lift.{w, v} hI hG
    (largeLocalizedDiagramIntervalComparison.{w, v} J hAe C hP sq₂.lift sq₂.fac_left)
    (fun a ↦ weakEquivalence_enrichedLocalizationIntervalMap
      hS'.enrichedModel_weakEquivalences hS'.enrichedModel_isLeftProper
      hS'.enrichedModel_enrichedInvertibility e₂ he₂ d.p d.fac sq₂.lift sq₂.fac_left _)
  exact h1.trans h2.symm

end LargeLocalizationRecognition

section LargeLocalizationOfInterval

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  [CartesianMonoidalCategory S'] [SymmetricCategory S']
  [ModelCategory S']
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [(weakEquivalences S').IsMonoidal]

/-- **General universe-enlarged HTT Corollary A.3.6.18 for an arbitrary A.3.5.1 localization
interval in `Cat_{S'}`**, separating the three model-enlargement assumptions cleanly:
1. the explicit interval-preservation comparisons `hi_lift` and `hwe_lift` recognizing the
   transported interval `(liftLocalizationInterval J i, liftLocalizationEquivalence J e)` as an
   A.3.5.1 localization interval in `Cat_{S'}`;
2. homotopy-limit cone preservation `hlift`;
3. small stability rank `hstab`. -/
theorem IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit_of_interval
    (hS : IsExcellentModelCategory S) (hS' : IsExcellentModelCategory S')
    (J : S ⥤ S') [J.Monoidal] [PreservesColimitsOfSize.{w, w} J]
    (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜]
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism.{w} S)
    (he : i ≫ e = walkingArrowToIsomorphism.{w} S)
    (hi : letI := hS.enrichedModel; Cofibration i)
    (hwe : letI := hS.enrichedModel; WeakEquivalence e)
    (hi_lift : letI := hS'.enrichedModel; Cofibration ((changeBaseLift.{w, v} J).map i))
    (hwe_lift : letI := hS'.enrichedModel; WeakEquivalence ((changeBaseLift.{w, v} J).map e))
    {E' : EnrichedCat.{max w v, u', max w v} S'}
    (i' : walkingArrow (𝟙_ S') ⟶ E') (e' : E' ⟶ walkingIsomorphism.{max w v} S')
    (he' : i' ≫ e' = walkingArrowToIsomorphism.{max w v} S')
    (hi' : letI := hS'.enrichedModel; Cofibration i')
    (hwe' : letI := hS'.enrichedModel; WeakEquivalence e')
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C))
    (hlift :
      letI := hS.enrichedModel
      letI := hS.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
      letI := hS'.enrichedModel
      letI := hS'.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
      letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
        hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
      ∀ (D : Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S),
        IsHomotopyLimit (topCone D) → IsHomotopyLimit (topCone (D ⋙ changeBaseLift.{w, v} J)))
    (hstab :
      letI := hS'.enrichedModel
      letI := hS'.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
      letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
        hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
      ∃ κ_stab : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ_stab ≤ κ →
        letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
        ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)]
          (Z : I ⥤ Aᵒᵖ ⥤ EnrichedCat.{max w v, u', max w v} S') (c : Cocone Z),
          IsColimit c → (∀ j, IsHomotopyLimit (topCone (Z.obj j))) →
            IsHomotopyLimit (topCone c.pt)) :
    letI := hS'.enrichedModel
    letI := hS'.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
    letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
      hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
    letI := hS'.hasColimitsOfSize_enrichedCat
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP i')) := by
  let := hS'.enrichedModel
  let := hS'.isLocallyPresentable_enrichedCat
  have : HasLimitsOfSize.{max w v, max w v} (EnrichedCat.{max w v, u', max w v} S') :=
    hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
  have : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
    hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
  let := hS'.hasColimitsOfSize_enrichedCat
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  have htrans := hS.largeLocalizedDiagram_isHomotopyLimit hS' J 𝒜 hA hAe C hP i e he hi hwe hb
    hlift hstab
  exact (hS'.largeLocalizedDiagram_isHomotopyLimit_iff_of_interval J hAe C hP
    (liftLocalizationInterval.{w, v} J i) (liftLocalizationEquivalence.{w, v} J e)
    (liftLocalizationInterval_comp_liftLocalizationEquivalence J i e he)
    (cofibration_liftLocalizationInterval J i hi_lift)
    (weakEquivalence_liftLocalizationEquivalence J e hwe_lift)
    i' e' he' hi' hwe').1 htrans

end LargeLocalizationOfInterval

end

end HigherToposTheory.EnrichedModel
