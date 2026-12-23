module

public import HigherToposTheory.Chapter4.KanDiagramChunks
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramSimplicialChunk

import all HigherToposTheory.Chapter1.EnrichedNaturalTransformations
import all HigherToposTheory.Chapter1.EnrichedDiagramLimits
import all HigherToposTheory.Chapter4.SimplicialChunk

/-!
# Lemma A.3.4.15 over Kan complexes

[HTT Lemma A.3.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=908), April 9, 2017,
printed pp. 890–891, for the excellent model category of Kan complexes.

The small simultaneous chunks of `exists_small_simultaneous_simplicial_chunks` carry enriched
factorizations of arrows. Applied to the enriched diagrams given by evaluating finite families,
these factorizations become the enriched functorial factorizations of Definition A.3.4.1:

* `fanFactorizationOfSimplicialChunk`, `cofanFactorizationOfSimplicialChunk` and
  `isChunk_of_simplicialChunk` turn a `SimplicialChunk` into an `IsChunk`.
* `modelCategory_eq_of_classes`: a model structure is determined by its fibrations and weak
  equivalences, so every model structure on `A^D` satisfying `IsProjectiveModel` is the
  projective model structure used for the simultaneous chunks.
* `chunkEnlargement_kan` and `diagramChunkEnlargement_kan` discharge `ChunkEnlargement` and
  `DiagramChunkEnlargement` for simplicial sets.
* `exists_enrichedWeakEquivalence_bifibrantChunk_kan` (Lemma A.3.4.6) and
  `fullyFaithful_classes_sSet` (Corollary A.3.4.11) then hold with no further hypotheses.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.SimplicialArrowFactorization

universe s a h

namespace HigherToposTheory.EnrichedModel

noncomputable section

section Bridge

open EnrichedChunk StrictSimplicialDiagrams
open scoped EnrichedChunk

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  {U : ObjectProperty A}

/-- The component of a leg is the component of the enriched natural transformation. -/
theorem leg_component_eq {J : Type} [SmallCategory J] {P : ObjectProperty A}
    {F G : EnrichedFunctor SSet.{s} (Families P J) A} (α : Leg SSet.{s} F G) (D : Families P J) :
    α.component SSet.{s} D = component (F := EnrichedFunctorCategory.of F)
      (G := EnrichedFunctorCategory.of G) α D := by
  unfold Leg.component component app EnrichedFunctorCategory.homEquiv
  rfl

variable (U) in
/-- Evaluation at the source of a fan, as an enriched diagram on finite families. -/
abbrev fanSource (n : ℕ) : EnrichedFunctorCategory SSet.{s} (Families U (FanShape n)) A :=
  EnrichedFunctorCategory.of (evaluation SSet.{s} U WithInitial.star)

variable (U) in
/-- Evaluation at a branch of a fan. -/
abbrev fanBranch (n : ℕ) (l : Fin n) :
    EnrichedFunctorCategory SSet.{s} (Families U (FanShape n)) A :=
  EnrichedFunctorCategory.of (evaluation SSet.{s} U (WithInitial.of (Discrete.mk l)))

variable (U) in
/-- The fan arrows, as enriched natural transformations of evaluations. -/
abbrev fanArrow (n : ℕ) (l : Fin n) : fanSource U n ⟶ fanBranch U n l :=
  evaluationLeg SSet.{s} U (WithInitial.homTo (Discrete.mk l))

variable [ModelCategory A] (T : EnrichedTensors SSet.{s} A)

/-- The component of the projection of the chosen family product is the product projection. -/
private theorem component_familyProduct_π (n : ℕ)
    (Y : Fin n → EnrichedFunctorCategory SSet.{s} (Families U (FanShape n)) A)
    (l : Fin n) (D : Families U (FanShape n)) :
    component ((familyProduct T n Y).cone.π.app ⟨l⟩) D =
      Pi.π (fun k ↦ (Y k).toEnrichedFunctor.obj D) l := by
  unfold familyProduct
  simp only [pointwiseLimitCone]
  erw [component_homOfOrdinaryComponents]
  rfl

/-- The product factorization of a `SimplicialChunk`, as an enriched functorial
factorization of `FanShape n`-families in the sense of Definition A.3.4.1(a). -/
def fanFactorizationOfSimplicialChunk (K : SimplicialChunk U) (n : ℕ) :
    FanFactorization SSet.{s} U n :=
  let d := K.factorProductFamily n (fanBranch U n) (fanSource U n) T (fanArrow U n)
    (fun D ↦ D.property _) (fun _ D ↦ D.property _)
  { middle := d.1.middle.toEnrichedFunctor
    middle_mem := d.2
    left := d.1.left
    right l := d.1.right ≫ (familyProduct T n (fanBranch U n)).cone.π.app ⟨l⟩
    factors D l := by
      change component (V := SSet.{s}) d.1.left D ≫ component (V := SSet.{s})
        (d.1.right ≫ (familyProduct T n (fanBranch U n)).cone.π.app ⟨l⟩) D = _
      rw [← component_comp, ← Category.assoc, d.1.factors]
      unfold familyProductMap
      rw [IsLimit.fac]
      exact evaluationLeg_component _ _ _ _
    trivialCofibration D := d.1.left_mem D
    fibration D := by
      have h : Pi.lift (fun l : Fin n ↦ Leg.component SSet.{s} (d.1.right ≫
          (familyProduct T n (fanBranch U n)).cone.π.app ⟨l⟩) D) = component d.1.right D := by
        apply Pi.hom_ext
        intro l
        erw [Pi.lift_comp_π]
        change component (V := SSet.{s})
          (d.1.right ≫ (familyProduct T n (fanBranch U n)).cone.π.app ⟨l⟩) D = _
        erw [component_comp, component_familyProduct_π]
        rfl
      exact h ▸ d.1.right_mem D }

variable (U) in
/-- Evaluation at the target of a cofan. -/
abbrev cofanTarget (n : ℕ) : EnrichedFunctorCategory SSet.{s} (Families U (CofanShape n)) A :=
  EnrichedFunctorCategory.of (evaluation SSet.{s} U WithTerminal.star)

variable (U) in
/-- Evaluation at a branch of a cofan. -/
abbrev cofanBranch (n : ℕ) (l : Fin n) :
    EnrichedFunctorCategory SSet.{s} (Families U (CofanShape n)) A :=
  EnrichedFunctorCategory.of (evaluation SSet.{s} U (WithTerminal.of (Discrete.mk l)))

variable (U) in
/-- The cofan arrows, as enriched natural transformations of evaluations. -/
abbrev cofanArrow (n : ℕ) (l : Fin n) : cofanBranch U n l ⟶ cofanTarget U n :=
  evaluationLeg SSet.{s} U (WithTerminal.homFrom (Discrete.mk l))

variable (R : EnrichedCotensors SSet.{s} A)

/-- The component of the inclusion of the chosen family coproduct is the coproduct inclusion. -/
private theorem component_familyCoproduct_ι (n : ℕ)
    (Y : Fin n → EnrichedFunctorCategory SSet.{s} (Families U (CofanShape n)) A)
    (l : Fin n) (D : Families U (CofanShape n)) :
    component ((familyCoproduct R n Y).cocone.ι.app ⟨l⟩) D =
      Sigma.ι (fun k ↦ (Y k).toEnrichedFunctor.obj D) l := by
  unfold familyCoproduct
  simp only [pointwiseColimitCocone]
  erw [component_homOfOrdinaryComponents]
  rfl

/-- The coproduct factorization of a `SimplicialChunk`, as an enriched functorial
factorization of `CofanShape n`-families in the sense of Definition A.3.4.1(b). -/
def cofanFactorizationOfSimplicialChunk (K : SimplicialChunk U) (n : ℕ) :
    CofanFactorization SSet.{s} U n :=
  let d := K.factorCoproductFamily n (cofanBranch U n) (cofanTarget U n) R (cofanArrow U n)
    (fun D ↦ D.property _) (fun _ D ↦ D.property _)
  { middle := d.1.middle.toEnrichedFunctor
    middle_mem := d.2
    left l := (familyCoproduct R n (cofanBranch U n)).cocone.ι.app ⟨l⟩ ≫ d.1.left
    right := d.1.right
    factors D l := by
      change component (V := SSet.{s})
        ((familyCoproduct R n (cofanBranch U n)).cocone.ι.app ⟨l⟩ ≫ d.1.left) D ≫
          component (V := SSet.{s}) d.1.right D = _
      rw [← component_comp, Category.assoc, d.1.factors]
      unfold familyCoproductMap
      rw [IsColimit.fac]
      exact evaluationLeg_component _ _ _ _
    cofibration D := by
      have h : Sigma.desc (fun l : Fin n ↦ Leg.component SSet.{s}
          ((familyCoproduct R n (cofanBranch U n)).cocone.ι.app ⟨l⟩ ≫ d.1.left) D) =
            component d.1.left D := by
        apply Sigma.hom_ext
        intro l
        erw [Sigma.ι_comp_desc]
        change component (V := SSet.{s})
          ((familyCoproduct R n (cofanBranch U n)).cocone.ι.app ⟨l⟩ ≫ d.1.left) D = _
        erw [component_comp, component_familyCoproduct_ι]
        rfl
      exact h ▸ d.1.left_mem D
    trivialFibration D := d.1.right_mem D }

include T R in
/-- A `SimplicialChunk` is a chunk in the sense of Definition A.3.4.1. -/
theorem isChunk_of_simplicialChunk (K : SimplicialChunk U) : IsChunk SSet.{s} U :=
  ⟨fun n ↦ ⟨fanFactorizationOfSimplicialChunk T K n⟩,
    fun n ↦ ⟨cofanFactorizationOfSimplicialChunk R K n⟩⟩

end Bridge

section Enlargement

open EnrichedChunk StrictSimplicialDiagrams
open scoped EnrichedChunk

attribute [local instance] kanQuillenModelCategory isMonoidal_weakEquivalences_kan

local instance : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}

local instance : HasLimitsOfSize.{0, 0} SSet.{s} :=
  isExcellentModelCategory_kan.{s}.hasLimitsOfSize₀

/-- An object of a full subcategory with the essential image of `ofObj X` is isomorphic in the
localization to one of the `X i`. -/
theorem exists_iso_of_essImage_eq {A : Type a} [Category.{h} A] {H : Type*} [Category* H]
    (L : A ⥤ H) {ι : Type*} (X : ι → A) {V : ObjectProperty A}
    (hess : (V.ι ⋙ L).essImage = ((ObjectProperty.ofObj X).ι ⋙ L).essImage)
    (Y : A) (hY : V Y) : ∃ i, Nonempty (L.obj Y ≅ L.obj (X i)) := by
  have h : (V.ι ⋙ L).essImage (L.obj Y) := ⟨⟨Y, hY⟩, ⟨Iso.refl _⟩⟩
  rw [hess] at h
  obtain ⟨⟨Z, hZ⟩, ⟨e⟩⟩ := h
  obtain ⟨i⟩ := hZ
  exact ⟨i, ⟨e.symm⟩⟩

/-- **HTT Lemma A.3.4.15** for the unit category `[0]_S`, over the excellent model category of
Kan complexes: `ChunkEnlargement` holds for simplicial sets. -/
theorem chunkEnlargement_kan : ChunkEnlargement SSet.{s} := by
  intro A _ _ _ hA hAe ι X
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1 hAe
  have := hA.isLocallyPresentable
  obtain ⟨I, K, _, _, -, -, hI, hK⟩ := hA.exists_generators
  obtain ⟨V, hUV, -, ⟨C⟩, -, hess⟩ :=
    exists_small_simultaneous_simplicial_chunks.{s, s + 1, s, 0, s} (ι := PEmpty.{1})
      PEmpty.elim T R hT I K hI hK (ObjectProperty.ofObj X)
  exact ⟨V, fun i ↦ hUV _ (ObjectProperty.ofObj_apply X i), isChunk_of_simplicialChunk T R C,
    exists_iso_of_essImage_eq _ X hess⟩

/-- A model structure is determined by its fibrations and weak equivalences. -/
theorem modelCategory_eq_of_classes {B : Type*} [Category* B] {M₁ M₂ : ModelCategory B}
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

local instance (X : SSet.{s}) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorLeft X
  preservesColimitsOfSize_shrink _

local instance (X : SSet.{s}) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorRight X
  preservesColimitsOfSize_shrink _

/-- **HTT Lemma A.3.4.15** for one simplicial category `D` (and the unit category), over the
excellent model category of Kan complexes: `DiagramChunkEnlargement` holds for simplicial sets.
The cofibrancy of `D` is not used. -/
theorem diagramChunkEnlargement_kan :
    DiagramChunkEnlargement.{s, s + 1, a} SSet.{s} isExcellentModelCategory_kan := by
  intro A _ _ P hA hAe D _ P' hP ι X
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1 hAe
  have := hA.isLocallyPresentable
  obtain ⟨I, K, _, _, -, -, hI, hK⟩ := hA.exists_generators
  obtain ⟨V, hUV, hVs, ⟨C⟩, hF, hess⟩ :=
    exists_small_simultaneous_simplicial_chunks.{s, a, s, 0, s} (ι := PUnit.{1})
      (fun _ ↦ D) T R hT I K hI hK (ObjectProperty.ofObj X)
  let M := projectiveModel D T R hT I K hI hK
  have hM : M.model = P' := modelCategory_eq_of_classes
    (M.fibrations_eq.trans hP.fibrations_eq.symm)
    (M.weakEquivalences_eq.trans hP.weakEquivalences_eq.symm)
  obtain ⟨CD⟩ := hF PUnit.unit
  have hD : letI := M.model; IsChunk SSet.{s} (diagramsIn SSet.{s} D V) :=
    letI := M.model
    isChunk_of_simplicialChunk (diagramTensors T) (diagramCotensors R) CD
  refine ⟨V, ?_, fun i ↦ hUV _ (ObjectProperty.ofObj_apply X i),
    ⟨isChunk_of_simplicialChunk T R C, hM ▸ hD⟩, exists_iso_of_essImage_eq _ X hess⟩
  exact small_map (α := V.FullSubcategory) (β := Subtype V)
    ⟨fun Y ↦ ⟨Y.obj, Y.property⟩, fun Y ↦ ⟨Y.1, Y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **HTT Lemma A.3.4.6** for simplicial categories, with no hypotheses: every small simplicial
category is weakly equivalent to the fibrant-cofibrant part of a chunk of a combinatorial
simplicial model category. -/
theorem exists_enrichedWeakEquivalence_bifibrantChunk_kan
    (C : Type s) [EnrichedCategory SSet.{s} C] :
    ∃ (A : Type (s + 1)) (_ : Category.{s} A) (_ : EnrichedOrdinaryCategory SSet.{s} A)
      (_ : ModelCategory A),
      IsCombinatorialModelCategory.{s} A ∧ IsEnrichedModelCategory SSet.{s} A ∧
      ∃ U : ObjectProperty A, IsChunk SSet.{s} U ∧
        ∃ F : EnrichedFunctor SSet.{s} C (bifibrantPart U).FullSubcategory,
          IsEnrichedWeakEquivalence (homotopyBase SSet.{s}) (weakEquivalences SSet.{s}) F :=
  exists_enrichedWeakEquivalence_bifibrantChunk isExcellentModelCategory_kan
    chunkEnlargement_kan C

/-- **HTT Corollary A.3.4.11** for simplicial categories and Kan complexes, with no hypotheses
beyond the printed ones: a simplicial functor `f : C → C'` inducing weak equivalences of
mapping spaces induces, for every small simplicial category `D`, an injection
`Hom_{hCat_Δ}(D, C) → Hom_{hCat_Δ}(D, C')` whose image consists of the maps with essential
image in that of `hf`. -/
theorem fullyFaithful_classes_sSet
    {C C' : EnrichedCat.{s, s + 1, s} SSet.{s}} (f : C ⟶ C')
    (hf : ∀ x y, WeakEquivalence (f.map x y)) (D : EnrichedCat.{s, s + 1, s} SSet.{s}) :
    letI := isExcellentModelCategory_kan.{s}.enrichedModel
    Function.Injective (fun φ : (toHoEnrichedCat SSet.{s}).obj D ⟶
        (toHoEnrichedCat SSet.{s}).obj C ↦ φ ≫ (toHoEnrichedCat SSet.{s}).map f) ∧
      ∀ g : (toHoEnrichedCat SSet.{s}).obj D ⟶ (toHoEnrichedCat SSet.{s}).obj C',
        (∃ φ, φ ≫ (toHoEnrichedCat SSet.{s}).map f = g) ↔
          (inducedHoFunctor isExcellentModelCategory_kan.enrichedModel_weakEquivalences
            g).essImage ≤ (forgetHo f).essImage :=
  fullyFaithful_classes_kan chunkEnlargement_kan diagramChunkEnlargement_kan f hf D

end Enlargement

end

end HigherToposTheory.EnrichedModel
