module

import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunks
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter4.KanDiagramChunks
import HigherToposTheory.Chapter4.KanChunkEnlargement
import HigherToposTheory.Chapter4.KanDiagramClasses
import HigherToposTheory.Chapter4.KanEvaluationClasses
import HigherToposTheory.Chapter3.EnrichedModel.FullyFaithfulClasses
import HigherToposTheory.Chapter1.KanModelStructure
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Spans in the path category, and Lemma A.3.4.10 for Kan complexes

The category of spans of Notation A.3.4.7 for `V = A = Type`, with the self-enrichment
of `Type`. A map of spans from `ℕ ← ℕ → ℕ` (legs `id` and `succ`) to itself is a triple
of maps commuting with both legs. Shifting every object by two is such a map, and the
three projections recover it. Shifting only the apex is not.

Lemma A.3.4.10 is then stated for the Kan–Quillen model structure on simplicial sets,
first with Theorems A.3.4.8 and A.3.2.24 (1) as hypotheses and then with both discharged.
The span `Δ[1] ← Δ[1] → Δ[0]` becomes a `FanShape 2`-family whose two arrows are its legs.

Corollary A.3.4.11 is stated for Kan complexes, with Lemma A.3.4.15 as its only hypothesis,
and applied to the inclusion `V° → U°` of nested full subcategories, which is the identity on
mapping spaces but in general not surjective on objects. Lemma A.3.4.15 for simplicial sets then
removes the hypothesis: two seeds in one combinatorial simplicial model category give
simultaneous `D`-chunks, and Corollary A.3.4.11 holds outright.

Proposition A.3.4.13 for Kan complexes: composition with the evaluation is a bijection
`Hom_{hCat_Δ}(D, (A^C)°) → Hom_{hCat_Δ}(C ⊗ D, A°)`, and it sends the class of a family
`g : D → U°` of fibrant-cofibrant diagrams to the class of its evaluation `C ⊗ D → W°`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed TypeCat HomotopicalAlgebra
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.DiagramChunks

noncomputable section

section Spans

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The span `ℕ ← ℕ → ℕ` with legs `id` and `succ`. -/
def succSpan : ChunkSpan (Type) where
  apex := ℕ
  left := ℕ
  right := ℕ
  l := 𝟙 ℕ
  r := ↾Nat.succ

/-- The shift by `k`, as a global element of the enriched hom `ℕ ⟶[Type] ℕ`. -/
def shift (k : ℕ) : PUnit.{1} ⟶ EnrichedCategory.Hom (V := Type) (ℕ : Type) (ℕ : Type) :=
  ↾fun _ ↦ (MonoidalClosed.curry' (↾fun n : ℕ ↦ n + k) : PUnit ⟶ (ihom ℕ).obj ℕ) PUnit.unit

/-- The shift by two on all three objects is a map of spans. -/
def shiftHom : PUnit.{1} ⟶ ChunkSpan.Hom (Type) succSpan succSpan :=
  ChunkSpan.homLift (shift 2) (shift 2) (shift 2) (by
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
      enrichedOrdinaryCategorySelf_eHomWhiskerRight]
    ext ⟨⟩
    rfl) (by
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
      enrichedOrdinaryCategorySelf_eHomWhiskerRight]
    ext ⟨⟩
    rfl)

/-- The projections recover the three components. -/
example : shiftHom ≫ ChunkSpan.apexMap (Type) succSpan succSpan = shift 2 :=
  ChunkSpan.homLift_apex ..

example : shiftHom ≫ ChunkSpan.leftMap (Type) succSpan succSpan = shift 2 :=
  ChunkSpan.homLift_left ..

example : shiftHom ≫ ChunkSpan.rightMap (Type) succSpan succSpan = shift 2 :=
  ChunkSpan.homLift_right ..

/-- Shifting the apex by two and the right end by zero is not compatible with the
leg `succ`, so it does not define a map of spans. -/
example : shift 2 ≫ eHomWhiskerLeft (Type) (ℕ : Type) (↾Nat.succ : ℕ ⟶ ℕ) ≠
    shift 0 ≫ eHomWhiskerRight (Type) (↾Nat.succ : ℕ ⟶ ℕ) (ℕ : Type) := by
  rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    enrichedOrdinaryCategorySelf_eHomWhiskerRight]
  intro h
  have h' := congrArg (fun f : PUnit.{1} ⟶ (ihom ℕ).obj ℕ ↦ f PUnit.unit) h
  dsimp [shift] at h'
  have h'' := congrArg (fun g ↦ (MonoidalClosed.uncurry' (↾fun _ ↦ g) : ℕ ⟶ ℕ) 0) h'
  exact absurd (h'' : (3 : ℕ) = 1) (by decide)

end Spans

section Kan

attribute [local instance] kanQuillenModelCategory

local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory.{0}

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorLeft X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorLeft X)
  inferInstance

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorRight X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorRight X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorRight X)
  inferInstance

local instance : (weakEquivalences SSet.{0}).IsMonoidal :=
  isExcellentModelCategory_kan.{0}.weakEquivalences_isMonoidal

local instance : HasLimitsOfSize.{0, 0} SSet.{0} :=
  isExcellentModelCategory_kan.{0}.hasLimitsOfSize₀

/-- Lemma A.3.4.10 for simplicially enriched categories over Kan complexes. -/
example (h8 : PathObjectTheorem.{0, 1, 1} SSet.{0} isExcellentModelCategory_kan)
    (h24 : LocallyFibrantIsFibrant SSet.{0} isExcellentModelCategory_kan)
    {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{0} A) (hAe : IsEnrichedModelCategory SSet.{0} A)
    (C : EnrichedCat.{0, 1, 0} SSet.{0}) [ModelCategory (EnrichedFunctorCategory SSet.{0} C A)]
    (hP : IsProjectiveModel SSet.{0} C A)
    (hC : letI := isExcellentModelCategory_kan.{0}.enrichedModel; IsCofibrant C)
    (U : ObjectProperty A) [Small.{0} U.FullSubcategory] (hU : IsDiagramChunk SSet.{0} C U)
    (f f' : EnrichedFunctor SSet.{0} C (bifibrantPart U).FullSubcategory) :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    (weakEquivalences (EnrichedCat.{0, 1, 0} SSet.{0})).Q.map (shrinkTarget f) =
        (weakEquivalences (EnrichedCat.{0, 1, 0} SSet.{0})).Q.map (shrinkTarget f') ↔
      Nonempty ((weakEquivalences (EnrichedFunctorCategory SSet.{0} C A)).Q.obj
          (underlyingDiagram SSet.{0} f) ≅
        (weakEquivalences (EnrichedFunctorCategory SSet.{0} C A)).Q.obj
          (underlyingDiagram SSet.{0} f')) :=
  localized_eq_iff_diagram_iso isExcellentModelCategory_kan h8 h24 hA hAe C hP hC U hU f f'

/-- Lemma A.3.4.10 for simplicially enriched categories over Kan complexes, with no
hypotheses beyond the printed ones. -/
example {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{0} A) (hAe : IsEnrichedModelCategory SSet.{0} A)
    (C : EnrichedCat.{0, 1, 0} SSet.{0}) [ModelCategory (EnrichedFunctorCategory SSet.{0} C A)]
    (hP : IsProjectiveModel SSet.{0} C A)
    (hC : letI := isExcellentModelCategory_kan.{0}.enrichedModel; IsCofibrant C)
    (U : ObjectProperty A) [Small.{0} U.FullSubcategory] (hU : IsDiagramChunk SSet.{0} C U)
    (f f' : EnrichedFunctor SSet.{0} C (bifibrantPart U).FullSubcategory) :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    (weakEquivalences (EnrichedCat.{0, 1, 0} SSet.{0})).Q.map (shrinkTarget f) =
        (weakEquivalences (EnrichedCat.{0, 1, 0} SSet.{0})).Q.map (shrinkTarget f') ↔
      Nonempty ((weakEquivalences (EnrichedFunctorCategory SSet.{0} C A)).Q.obj
          (underlyingDiagram SSet.{0} f) ≅
        (weakEquivalences (EnrichedFunctorCategory SSet.{0} C A)).Q.obj
          (underlyingDiagram SSet.{0} f')) :=
  localized_eq_iff_diagram_iso_kan hA hAe C hP hC U hU f f'

/-- Corollary A.3.4.11 for simplicially enriched categories over Kan complexes. -/
example (hChunk : ChunkEnlargement SSet.{0})
    (h15 : DiagramChunkEnlargement.{0, 1, 1} SSet.{0} isExcellentModelCategory_kan)
    {C C' : EnrichedCat.{0, 1, 0} SSet.{0}} (f : C ⟶ C')
    (hf : ∀ x y, WeakEquivalence (f.map x y)) (D : EnrichedCat.{0, 1, 0} SSet.{0})
    (g : letI := isExcellentModelCategory_kan.{0}.enrichedModel
      (toHoEnrichedCat SSet.{0}).obj D ⟶ (toHoEnrichedCat SSet.{0}).obj C') :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    (∃ φ, φ ≫ (toHoEnrichedCat SSet.{0}).map f = g) ↔
      (inducedHoFunctor isExcellentModelCategory_kan.enrichedModel_weakEquivalences
        g).essImage ≤ (forgetHo f).essImage :=
  (fullyFaithful_classes_kan hChunk h15 f hf D).2 g

/-- The inclusion `V° → U°` of nested full subcategories is the identity on mapping spaces, so
by Corollary A.3.4.11 composition with it is injective on maps out of any `D` in `hCat_Δ`. -/
example (hChunk : ChunkEnlargement SSet.{0})
    (h15 : DiagramChunkEnlargement.{0, 1, 1} SSet.{0} isExcellentModelCategory_kan)
    {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    {U V : ObjectProperty A} [Small.{0} U.FullSubcategory] [Small.{0} V.FullSubcategory]
    (h : V ≤ U) (D : EnrichedCat.{0, 1, 0} SSet.{0}) :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    Function.Injective (fun φ : (toHoEnrichedCat SSet.{0}).obj D ⟶
        (toHoEnrichedCat SSet.{0}).obj (smallModel SSet.{0} (bifibrantPart V).FullSubcategory) ↦
      φ ≫ (toHoEnrichedCat SSet.{0}).map (smallMap (bifibrantInclusion SSet.{0} h))) :=
  (fullyFaithful_classes_kan hChunk h15 _
    (smallMap_bifibrantInclusion_map_weakEquivalence h) D).1

/-- Lemma A.3.4.15 for simplicial sets: every small family of objects of a combinatorial
simplicial model category lies in a small `D`-chunk with the same essential image in `hA`. -/
example {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{0} A) (hAe : IsEnrichedModelCategory SSet.{0} A)
    (D : EnrichedCat.{0, 1, 0} SSet.{0})
    (hD : letI := isExcellentModelCategory_kan.{0}.enrichedModel; IsCofibrant D)
    [ModelCategory (EnrichedFunctorCategory SSet.{0} D A)] (hP : IsProjectiveModel SSet.{0} D A)
    (X : ℕ → A) :
    ∃ U : ObjectProperty A, Small.{0} U.FullSubcategory ∧ (∀ i, U (X i)) ∧
      IsDiagramChunk SSet.{0} D U ∧ ∀ Y, U Y → ∃ i,
        Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj (X i)) :=
  diagramChunkEnlargement_kan A hA hAe D hD hP ℕ X

/-- Corollary A.3.4.11 for simplicially enriched categories over Kan complexes, with no
hypotheses beyond the printed ones. -/
example {C C' : EnrichedCat.{0, 1, 0} SSet.{0}} (f : C ⟶ C')
    (hf : ∀ x y, WeakEquivalence (f.map x y)) (D : EnrichedCat.{0, 1, 0} SSet.{0})
    (g : letI := isExcellentModelCategory_kan.{0}.enrichedModel
      (toHoEnrichedCat SSet.{0}).obj D ⟶ (toHoEnrichedCat SSet.{0}).obj C') :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    (∃ φ, φ ≫ (toHoEnrichedCat SSet.{0}).map f = g) ↔
      (inducedHoFunctor isExcellentModelCategory_kan.enrichedModel_weakEquivalences
        g).essImage ≤ (forgetHo f).essImage :=
  (fullyFaithful_classes_sSet f hf D).2 g

/-- The nested inclusion `V° → U°`, now with Lemma A.3.4.15 discharged. -/
example {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    {U V : ObjectProperty A} [Small.{0} U.FullSubcategory] [Small.{0} V.FullSubcategory]
    (h : V ≤ U) (D : EnrichedCat.{0, 1, 0} SSet.{0}) :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    Function.Injective (fun φ : (toHoEnrichedCat SSet.{0}).obj D ⟶
        (toHoEnrichedCat SSet.{0}).obj (smallModel SSet.{0} (bifibrantPart V).FullSubcategory) ↦
      φ ≫ (toHoEnrichedCat SSet.{0}).map (smallMap (bifibrantInclusion SSet.{0} h))) :=
  (fullyFaithful_classes_sSet _ (smallMap_bifibrantInclusion_map_weakEquivalence h) D).1

/-- Proposition A.3.4.12 for simplicial sets: `π₀ A^C ≃ Hom_{hCat_Δ}(C, A°)` for every small
simplicial category `C`, cofibrant or not. -/
example {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{0} A) (hAe : IsEnrichedModelCategory SSet.{0} A)
    (C : EnrichedCat.{0, 1, 0} SSet.{0})
    [ModelCategory (EnrichedFunctorCategory SSet.{0} C A)] (hP : IsProjectiveModel SSet.{0} C A) :
    Nonempty (DiagramClasses SSet.{0} C A ≃
      BifibrantHom SSet.{0} isExcellentModelCategory_kan C A) :=
  ⟨(exists_diagramClasses_equiv_kan hA hAe C hP).choose⟩

/-- A map `f : C → V°` and its composite with the inclusion `V° → U°` into a larger chunk define
the same map `C → A°`: the two representatives live in different chunks. -/
example {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{0} A) (hAe : IsEnrichedModelCategory SSet.{0} A)
    (C : EnrichedCat.{0, 1, 0} SSet.{0})
    [ModelCategory (EnrichedFunctorCategory SSet.{0} C A)] (hP : IsProjectiveModel SSet.{0} C A)
    {V U : ObjectProperty A} [Small.{0} V.FullSubcategory] [Small.{0} U.FullSubcategory]
    (hV : EnrichedChunk.IsChunk SSet.{0} V) (hU : EnrichedChunk.IsChunk SSet.{0} U) (h : V ≤ U)
    (f : EnrichedFunctor SSet.{0} C (bifibrantPart V).FullSubcategory) :
    (Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan V hV f) :
        BifibrantHom SSet.{0} isExcellentModelCategory_kan C A) =
      Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan U hU
        (f.comp SSet.{0} (bifibrantInclusion SSet.{0} h))) := by
  rw [chunkHom_eq_iff_diagram_iso_kan hA hAe C hP, underlyingDiagram_comp_bifibrantInclusion]
  exact ⟨Iso.refl _⟩

/-- Proposition A.3.4.13 for simplicial sets: composition with the evaluation
`e : C ⊗ (A^C)° → A°` is a bijection `Hom_{hCat_Δ}(D, (A^C)°) → Hom_{hCat_Δ}(C ⊗ D, A°)` for
every small simplicial category `D`, cofibrant or not. -/
example {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{0} A) (hAe : IsEnrichedModelCategory SSet.{0} A)
    (C : EnrichedCat.{0, 1, 0} SSet.{0})
    [ModelCategory (EnrichedFunctorCategory SSet.{0} C A)] (hP : IsProjectiveModel SSet.{0} C A)
    (D : EnrichedCat.{0, 1, 0} SSet.{0}) :
    Function.Bijective (compEvaluation hA hAe C hP D) :=
  bijective_compEvaluation_kan hA hAe C hP D

/-- On the class of a family `g : D → U°` of fibrant-cofibrant diagrams `C → A`, composition with
`e` is the class of the evaluation `(x, d) ↦ g(d)(x)`, a simplicial functor `C ⊗ D → W°` into
the chosen chunk `W` of `A` receiving the values of `U`. -/
example {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{0} A) (hAe : IsEnrichedModelCategory SSet.{0} A)
    (C : EnrichedCat.{0, 1, 0} SSet.{0})
    [ModelCategory (EnrichedFunctorCategory SSet.{0} C A)] (hP : IsProjectiveModel SSet.{0} C A)
    (D : EnrichedCat.{0, 1, 0} SSet.{0}) (U : ObjectProperty (EnrichedFunctorCategory SSet.{0} C A))
    [Small.{0} U.FullSubcategory] (hU : EnrichedChunk.IsChunk SSet.{0} U)
    (g : EnrichedFunctor SSet.{0} D (bifibrantPart U).FullSubcategory) (x : C) (d : D) :
    compEvaluation hA hAe C hP D
        (Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan U hU g)) =
        Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan (evaluationChunk hA hAe C U)
          (isChunk_evaluationChunk hA hAe C U)
          (StrictSimplicialDiagrams.evaluate C (bifibrantPart U) (bifibrantPart _)
            (evaluationChunk_values hA hAe C hP U)
            ((SimplicialCategoryProduct.π₂ C D).comp SSet.{0} g)
            (SimplicialCategoryProduct.π₁ C D))) ∧
      ((StrictSimplicialDiagrams.evaluate C (bifibrantPart U) (bifibrantPart _)
          (evaluationChunk_values hA hAe C hP U)
          ((SimplicialCategoryProduct.π₂ C D).comp SSet.{0} g)
          (SimplicialCategoryProduct.π₁ C D)).obj (x, d)).obj =
        (g.obj d).obj.toEnrichedFunctor.obj x :=
  ⟨congrArg (Quot.mk _) (compEvaluationRep_ofFunctor hA hAe C hP U hU g), rfl⟩

end Kan

section KanSpans

open EnrichedChunkPathObject
open scoped Simplicial

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The span `Δ[1] ← Δ[1] → Δ[0]` of simplicial sets, with the identity and the map to
the point as legs. -/
def collapseSpan : Span (⊤ : ObjectProperty SSet.{0}) where
  apex := ⟨Δ[1], trivial⟩
  left := ⟨Δ[1], trivial⟩
  right := ⟨Δ[0], trivial⟩
  l := 𝟙 _
  r := SSet.stdSimplex.isTerminalObj₀.from _

/-- The first arrow of the fan is the identity leg. -/
example : (fanDiagram collapseSpan).map (WithInitial.homTo (⟨0⟩ : Discrete (Fin 2))) =
    𝟙 (Δ[1] : SSet.{0}) :=
  fanDiagram_map_left _

/-- The second arrow of the fan is the collapse to the point. -/
example : (fanDiagram collapseSpan).map (WithInitial.homTo (⟨1⟩ : Discrete (Fin 2))) =
    SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}) :=
  fanDiagram_map_right _

end KanSpans

end

end HigherToposTheory.Examples.DiagramChunks
