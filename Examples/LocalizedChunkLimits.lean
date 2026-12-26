module

import HigherToposTheory.Chapter3.EnrichedModel.LocalizedChunkLimits
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter1.KanModelStructure
import all Examples.ChunkDiagramHomotopyLimit

/-!
# HTT Corollary A.3.6.18 over Kan complexes

Corollary A.3.6.18 below the universe enlargement
(`HigherToposTheory.EnrichedModel.IsExcellentModelCategory.localizedChunkLimits`) for the
Kan–Quillen model structure, `𝒜 = sSet` and the one-point diagram at the initial simplicial
category, whose hypotheses are checked in `Examples/ChunkDiagramHomotopyLimit.lean`: some
simultaneous chunk contains `Δ[0]`, and every small `κ`-filtered colimit of the localized chunk
diagrams is a homotopy limit diagram.

## Cofibrant replacement of an index diagram

Step (1) of the proof of HTT Corollary A.3.6.18 (printed p. 905) for the Kan–Quillen model
structure on simplicial sets. The diagram `Δ[0] ⟶ Δ[1]` indexed by the poset `Fin 2`, with
largest element `1`, has a projectively cofibrant replacement: a diagram of cofibrant simplicial
sets with a componentwise weak equivalence to it, which exhibits its value at `1` as a homotopy
colimit exactly when `Δ[0] ⟶ Δ[1]` does.
-/

open CategoryTheory Limits HomotopicalAlgebra SSet
open scoped Simplicial
open HigherToposTheory.WeakExponentialLimit HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.LocalizedChunkLimits

noncomputable section

attribute [local instance] kanQuillenModelCategory

/-- The diagram `Δ[0] ⟶ Δ[1]` including the vertex `1`. -/
abbrev vertexInclusion : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (stdSimplex.map (SimplexCategory.δ (n := 0) 0))

/-- A projectively cofibrant replacement of `Δ[0] ⟶ Δ[1]`. -/
example : ∃ (C' : Fin 2 ⥤ SSet.{0}) (f : C' ⟶ vertexInclusion),
    (∀ a, IsCofibrant (C'.obj a)) ∧ (∀ a, WeakEquivalence (f.app a)) ∧
    (IsHomotopyColimit (topCocone C') ↔ IsHomotopyColimit (topCocone vertexInclusion)) := by
  obtain ⟨I, A, B, i, J, _, -, hI, -, hJ⟩ := isExcellentModelCategory_kan.{0}.exists_generators
  have := isExcellentModelCategory_kan.{0}.isLocallyPresentable
  exact exists_cofibrantReplacement_indexDiagram hI hJ vertexInclusion

section Corollary

open HigherToposTheory.Examples.ChunkDiagramHomotopyLimit MonoidalCategory
open scoped Simplicial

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

attribute [-instance] SimplicialObject.instSimplicialCategorySSet
  SimplicialObject.instSimplicialCategory SimplicialObject.instEnrichedCategorySSet
  Enriched.Functor.instEnrichedCategoryFunctorType

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

local instance (C : EnrichedCat.{0, 1, 0} SSet.{0}) :
    ModelCategory (EnrichedFunctorCategory SSet.{0} C SSet.{0}) := sSetProjective C

/-- **HTT Corollary A.3.6.18** below the universe enlargement, for `sSet` and the one-point
diagram at the initial simplicial category: past some regular cardinal `κ₀`, some simultaneous
chunk contains `Δ[0]`, and every small `κ`-filtered colimit of the localized chunk diagrams
`a ↦ U_f^{C_a}[W_a⁻¹]` exhibits its value at `⊤` as a homotopy limit. -/
example : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    ∀ {E : EnrichedCat.{0, 1, 0} SSet.{0}} (i : walkingArrow (𝟙_ SSet.{0}) ⟶ E)
      (e : E ⟶ walkingIsomorphism SSet.{0}), i ≫ e = walkingArrowToIsomorphism SSet.{0} →
      Cofibration i → WeakEquivalence e →
      letI := isExcellentModelCategory_kan.{0}.isLocallyPresentable_enrichedCat
      letI : HasLimitsOfSize.{0, 0} (EnrichedCat.{0, 1, 0} SSet.{0}) :=
        hasLimitsOfSize_of_isLocallyPresentable
      ∃ κ₀ : Cardinal.{0}, ∀ (κ : Cardinal.{0}) [Fact κ.IsRegular], κ₀ ≤ κ →
        (∃ U : IndexChunk SSet.{0} pointDiagram, U.1 Δ[0]) ∧
        ∀ (J : Type) [SmallCategory J] [IsCardinalFiltered J κ]
          (D : J ⥤ IndexChunk SSet.{0} pointDiagram)
          (c : Cocone (D ⋙ chunkLocalizationFunctor isEnrichedModelCategory_self i pointDiagram
            (fun _ ↦ sSetProjective_isProjective _) Subtype.val (fun _ _ h ↦ h))),
          IsColimit c → IsHomotopyLimit (topCone c.pt) := by
  intro E i e he hi hwe
  obtain ⟨κ₀, h⟩ := isExcellentModelCategory_kan.localizedChunkLimits SSet.{0} pointDiagram
    sSet_isCombinatorial isEnrichedModelCategory_self (fun _ ↦ sSetProjective_isProjective _)
    i e he hi hwe (fun _ ↦ emptyCat_isCofibrant) pointDiagram_isHomotopyColimit
  exact ⟨κ₀, fun κ _ hκ ↦ ⟨(h κ hκ).2.1 Δ[0], (h κ hκ).2.2.2⟩⟩

end Corollary

end

end HigherToposTheory.Examples.LocalizedChunkLimits
