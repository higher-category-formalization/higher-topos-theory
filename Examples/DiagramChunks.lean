module

import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunks
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.FullyFaithfulClasses
import HigherToposTheory.Chapter3.EnrichedModel.DiagramClasses
import HigherToposTheory.Chapter4.KanEvaluationClasses
import HigherToposTheory.Chapter1.KanModelStructure
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Spans in the path category, and the diagram chunk statements over Kan complexes

The category of spans of Notation A.3.4.7 for `V = A = Type`, with the self-enrichment
of `Type`. A map of spans from `ℕ ← ℕ → ℕ` (legs `id` and `succ`) to itself is a triple
of maps commuting with both legs. Shifting every object by two is such a map, and the
three projections recover it. Shifting only the apex is not.

Theorem A.3.4.8, Lemma A.3.4.10, Corollary A.3.4.11 and Proposition A.3.4.12 are then
instantiated for the Kan–Quillen model structure on simplicial sets, with no further
hypotheses: Example A.3.4.4, the input of Lemma A.3.4.15, is `isChunk_top`. Theorem A.3.4.8 is
applied to the full subcategory `{*}` of `sSet` on the terminal simplicial set, with the
self-enrichment, whose enriched factorizations of pairs are isomorphisms followed by the
diagonal, and whose path category `P(U)` is nonempty.
Corollary A.3.4.11 is applied to the inclusion `V° → U°` of nested full subcategories, which is
the identity on mapping spaces but in general not surjective on objects.

Proposition A.3.4.13 for Kan complexes: composition with the evaluation is a bijection
`Hom_{hCat_Δ}(D, (A^C)°) → Hom_{hCat_Δ}(C ⊗ D, A°)`, and it sends the class of a family
`g : D → U°` of fibrant-cofibrant diagrams to the class of its evaluation `C ⊗ D → W°`.
Finally, `A = sSet` with its self-enrichment meets the hypotheses: Proposition A.3.4.12 holds for
the walking arrow with mapping space `Δ[1]`, and Proposition A.3.4.13 for that arrow and the one
with mapping space `∂Δ[1]`.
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
  localized_eq_iff_diagram_iso isExcellentModelCategory_kan hA hAe C hP hC U hU f f'

/-- Corollary A.3.4.11 for simplicially enriched categories over Kan complexes. -/
example {C C' : EnrichedCat.{0, 1, 0} SSet.{0}} (f : C ⟶ C')
    (hf : ∀ x y, WeakEquivalence (f.map x y)) (D : EnrichedCat.{0, 1, 0} SSet.{0})
    (g : letI := isExcellentModelCategory_kan.{0}.enrichedModel
      (toHoEnrichedCat SSet.{0}).obj D ⟶ (toHoEnrichedCat SSet.{0}).obj C') :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    (∃ φ, φ ≫ (toHoEnrichedCat SSet.{0}).map f = g) ↔
      (inducedHoFunctor isExcellentModelCategory_kan.enrichedModel_weakEquivalences
        g).essImage ≤ (forgetHo f).essImage :=
  (fullyFaithful_classes isExcellentModelCategory_kan f hf D).2 g

/-- The inclusion `V° → U°` of nested full subcategories is the identity on mapping spaces, so
by Corollary A.3.4.11 composition with it is injective on maps out of any `D` in `hCat_Δ`. -/
example {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    {U V : ObjectProperty A} [Small.{0} U.FullSubcategory] [Small.{0} V.FullSubcategory]
    (h : V ≤ U) (D : EnrichedCat.{0, 1, 0} SSet.{0}) :
    letI := isExcellentModelCategory_kan.{0}.enrichedModel
    Function.Injective (fun φ : (toHoEnrichedCat SSet.{0}).obj D ⟶
        (toHoEnrichedCat SSet.{0}).obj (smallModel SSet.{0} (bifibrantPart V).FullSubcategory) ↦
      φ ≫ (toHoEnrichedCat SSet.{0}).map (smallMap (bifibrantInclusion SSet.{0} h))) :=
  (fullyFaithful_classes isExcellentModelCategory_kan _
    (smallMap_bifibrantInclusion_map_weakEquivalence h) D).1

/-- Proposition A.3.4.12 for simplicial categories over Kan complexes:
`π₀ A^C ≃ Hom_{hCat_Δ}(C, A°)`. -/
example {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{0} A) (hAe : IsEnrichedModelCategory SSet.{0} A)
    (C : EnrichedCat.{0, 1, 0} SSet.{0})
    [ModelCategory (EnrichedFunctorCategory SSet.{0} C A)] (hP : IsProjectiveModel SSet.{0} C A) :
    Nonempty (DiagramClasses SSet.{0} C A ≃
      BifibrantHom SSet.{0} isExcellentModelCategory_kan C A) :=
  ⟨(exists_diagramClasses_equiv isExcellentModelCategory_kan hA hAe C hP).choose⟩

/-- Theorem A.3.4.8 for simplicially enriched categories over Kan complexes. -/
example : PathObjectTheorem.{0, 1, 1} SSet.{0} isExcellentModelCategory_kan :=
  pathObjectTheorem isExcellentModelCategory_kan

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


section Point

open EnrichedChunk
open scoped EnrichedChunk

-- `sSet` is enriched over itself by its internal hom here, not by Mathlib's simplicial
-- structure `[n] ↦ Hom(X ⊗ Δ[n], Y)`; the `attribute [-instance]` ends with the section.
attribute [-instance] SimplicialObject.instSimplicialCategorySSet
  SimplicialObject.instSimplicialCategory SimplicialObject.instEnrichedCategorySSet
  Enriched.Functor.instEnrichedCategoryFunctorType
attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The full subcategory `{*}` of `sSet` on the chosen terminal simplicial set `* = Δ[0]`. -/
def pointU : ObjectProperty SSet.{0} := fun X ↦ X = ⊤_ SSet.{0}

instance : Small.{0} pointU.FullSubcategory :=
  small_of_injective (f := fun _ : pointU.FullSubcategory ↦ PUnit.unit.{1})
    (fun X Y _ ↦ ObjectProperty.FullSubcategory.ext (X.property.trans Y.property.symm))

/-- The object of `{*}` is terminal. -/
def isTerminal_of_pointU {X : SSet.{0}} (h : pointU X) : IsTerminal X :=
  h ▸ terminalIsTerminal

/-- Mapping spaces into a terminal simplicial set are terminal. -/
def isTerminal_eHom (X : SSet.{0}) {Y : SSet.{0}} (hY : IsTerminal Y) :
    IsTerminal ((ihom X).obj Y) :=
  have := (ihom.adjunction X).rightAdjoint_preservesLimits
  hY.isTerminalObj (ihom X) Y

theorem trivialCofibrations_of_isTerminal {X Y : SSet.{0}} (hX : IsTerminal X)
    (hY : IsTerminal Y) (f : X ⟶ Y) : trivialCofibrations SSet.{0} f := by
  have := isIso_of_isTerminal hX hY f
  exact ⟨(cofibration_iff _).1 inferInstance, (weakEquivalence_iff _).1 inferInstance⟩

theorem fibrations_of_isTerminal {X Y : SSet.{0}} (hX : IsTerminal X) (hY : IsTerminal Y)
    (f : X ⟶ Y) : fibrations SSet.{0} f := by
  have := isIso_of_isTerminal hX hY f
  exact (fibration_iff _).1 inferInstance

/-- A product of terminal simplicial sets is terminal. -/
def isTerminalPi {ι : Type} (f : ι → SSet.{0}) (h : ∀ i, IsTerminal (f i)) :
    IsTerminal (∏ᶜ f) :=
  IsTerminal.ofUniqueHom (fun Y ↦ Pi.lift fun i ↦ (h i).from Y)
    (fun _ _ ↦ Pi.hom_ext _ _ fun i ↦ (h i).hom_ext _ _)

/-- The enriched functorial factorization of A.3.4.1(a) for pairs in `{*}`: every family is
`* → *, * → *`, factored as `* → * → * × *` (an isomorphism followed by the diagonal). -/
def pointFanFactorization : FanFactorization SSet.{0} pointU 2 where
  middle :=
    { obj _ := ⊤_ SSet.{0}
      map _ _ := (isTerminal_eHom _ terminalIsTerminal).from _
      map_id _ := (isTerminal_eHom _ terminalIsTerminal).hom_ext _ _
      map_comp _ _ _ := (isTerminal_eHom _ terminalIsTerminal).hom_ext _ _ }
  middle_mem _ := rfl
  left :=
    { app _ := (isTerminal_eHom _ terminalIsTerminal).from _
      naturality _ _ := (isTerminal_eHom _ terminalIsTerminal).hom_ext _ _ }
  right _ :=
    { app D := (isTerminal_eHom _ (isTerminal_of_pointU (D.property _))).from _
      naturality _ E := (isTerminal_eHom _ (isTerminal_of_pointU (E.property _))).hom_ext _ _ }
  factors D _ := (isTerminal_of_pointU (D.property _)).hom_ext _ _
  trivialCofibration D :=
    trivialCofibrations_of_isTerminal (isTerminal_of_pointU (D.property _)) terminalIsTerminal _
  fibration D := fibrations_of_isTerminal terminalIsTerminal
    (isTerminalPi _ fun _ ↦ isTerminal_of_pointU (D.property _)) _

/-- **Theorem A.3.4.8** for the full subcategory `{*}` of `sSet`: `τ` is a weak equivalence
and `π × π'` is a fibration of `Cat_Δ`. -/
example : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    WeakEquivalence (smallMap (pathSection SSet.{0} pointU pointFanFactorization)) ∧
      Fibration (prod.lift (smallMap (pathLeft SSet.{0} pointU))
        (smallMap (pathRight SSet.{0} pointU))) :=
  pathObject_of_fanFactorization isExcellentModelCategory_kan isEnrichedModelCategory_self
    pointU pointFanFactorization

/-- The path category `P({*})` is nonempty: it contains the diagonal `* → * × *`. -/
example : Nonempty (ChunkPaths SSet.{0} pointU) := by
  have : IsCofibrant (⊤_ SSet.{0}) := isExcellentModelCategory_kan.{0}.allCofibrant _
  have : IsFibrant (⊤_ SSet.{0}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 inferInstance
  let hT : IsTerminal ((⊤_ SSet.{0}) ⨯ (⊤_ SSet.{0})) :=
    IsTerminal.ofUniqueHom (fun Y ↦ prod.lift (terminal.from Y) (terminal.from Y))
      (fun _ _ ↦ prod.hom_ext (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _))
  have : Fibration (prod.lift (𝟙 (⊤_ SSet.{0})) (𝟙 (⊤_ SSet.{0}))) :=
    (fibration_iff _).2 (fibrations_of_isTerminal terminalIsTerminal hT _)
  exact ⟨⟨⟨⊤_ SSet.{0}, ⊤_ SSet.{0}, ⊤_ SSet.{0}, 𝟙 _, 𝟙 _⟩,
    ⟨⟨rfl, inferInstance, inferInstance⟩, ⟨rfl, inferInstance, inferInstance⟩,
      ⟨rfl, inferInstance, inferInstance⟩, inferInstance, inferInstance, inferInstance⟩⟩⟩

end Point

section KanWitness

/-! ### The hypotheses are met: `A = sSet`

Simplicial sets with the Kan–Quillen model structure and the self-enrichment by internal homs
form a combinatorial simplicial model category, so `A = sSet` is an input to all the results
above. Mathlib's `SimplicialCategory SSet` enriches `SSet` by `[n] ↦ Hom(X ⊗ Δ[n], Y)`, which is
not definitionally the internal hom, so this section switches it off and uses the
self-enrichment instead. The `attribute [-instance]` is undone at the end of the section. -/

open scoped Simplicial



attribute [-instance] SimplicialObject.instSimplicialCategorySSet
  SimplicialObject.instSimplicialCategory SimplicialObject.instEnrichedCategorySSet
  Enriched.Functor.instEnrichedCategoryFunctorType

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The Kan–Quillen model structure on simplicial sets is combinatorial. -/
theorem sSet_isCombinatorial : IsCombinatorialModelCategory.{0} SSet.{0} :=
  ⟨KanModelStructure.combinatorial.1,
    ⟨_, KanModelStructure.combinatorial.2.1, KanModelStructure.combinatorial.2.2.2.1⟩,
    ⟨_, KanModelStructure.combinatorial.2.2.1, KanModelStructure.combinatorial.2.2.2.2⟩⟩

/-- Simplicial sets, self-enriched, form a simplicial model category. -/
theorem sSet_isEnriched : IsEnrichedModelCategory SSet.{0} SSet.{0} := isEnrichedModelCategory_self

/-- The projective model structure on `sSet^C`, from HTT Proposition A.3.3.2. -/
@[instance_reducible] def sSetProjective (C : SmallSimplicialCategory.{0}) :
    ModelCategory (EnrichedFunctorCategory SSet.{0} C SSet.{0}) :=
  (exists_projectiveModel_kan sSet_isCombinatorial sSet_isEnriched C).choose

local instance (C : SmallSimplicialCategory.{0}) :
    ModelCategory (EnrichedFunctorCategory SSet.{0} C SSet.{0}) := sSetProjective C

theorem sSetProjective_isProjective (C : SmallSimplicialCategory.{0}) :
    IsProjectiveModel SSet.{0} C SSet.{0} :=
  (exists_projectiveModel_kan sSet_isCombinatorial sSet_isEnriched C).choose_spec

/-- Proposition A.3.4.12 for `A = sSet` and the walking arrow with mapping space `Δ[1]`:
`π₀ sSet^C ≃ Hom_{hCat_Δ}(C, Kan)`. -/
example : Nonempty (DiagramClasses SSet.{0} (walkingArrow (Δ[1] : SSet.{0})) SSet.{0} ≃
    BifibrantHom SSet.{0} isExcellentModelCategory_kan (walkingArrow (Δ[1] : SSet.{0}))
      SSet.{0}) :=
  ⟨(exists_diagramClasses_equiv isExcellentModelCategory_kan sSet_isCombinatorial
    sSet_isEnriched _ (sSetProjective_isProjective _)).choose⟩

/-- Proposition A.3.4.13 for `A = sSet`, `C` the walking arrow with mapping space `Δ[1]` and `D`
the walking arrow with mapping space `∂Δ[1]`. -/
example : Function.Bijective (compEvaluation sSet_isCombinatorial sSet_isEnriched
    (walkingArrow (Δ[1] : SSet.{0})) (sSetProjective_isProjective _)
    (walkingArrow (∂Δ[1] : SSet.{0}))) :=
  bijective_compEvaluation_kan sSet_isCombinatorial sSet_isEnriched _
    (sSetProjective_isProjective _) _

end KanWitness

end Kan

/-- Mathlib's simplicial structure on `SSet` is available again outside `KanWitness`. -/
example : SimplicialCategory SSet.{0} := inferInstance

end

end HigherToposTheory.Examples.DiagramChunks
