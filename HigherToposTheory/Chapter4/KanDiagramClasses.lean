module

public import HigherToposTheory.Chapter4.KanChunkEnlargement
public import HigherToposTheory.Chapter4.BergnerProjectiveRestriction
public import HigherToposTheory.Chapter3.EnrichedModel.DiagramClasses

/-!
# Proposition A.3.4.12 over Kan complexes

[HTT Proposition A.3.4.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=907),
April 9, 2017, printed pp. 889–890, for the excellent model category of Kan complexes.

Let `A` be a combinatorial simplicial model category and `C` a small simplicial category. The
map `φ : π₀ A^C → Hom_{hCat_Δ}(C, A°)` is bijective (`exists_diagramClasses_equiv_kan`). Here
`π₀ A^C` is `DiagramClasses` and `Hom_{hCat_Δ}(C, A°)` is `BifibrantHom`, the colimit of the sets
`Hom_{hCat_Δ}(C, U°)` over the chunks `U ⊆ A` with a small set of objects (see
`Chapter3/EnrichedModel/DiagramClasses`).

Theorem A.3.4.8, Theorem A.3.2.24 (1) and Lemma A.3.4.15 are discharged by
`pathObjectTheorem_kan`, `locallyFibrantIsFibrant_kan` and `diagramChunkEnlargement_kan`. For a
general `C`, the printed proof reduces to a cofibrant `C` with Proposition A.3.3.8; here this is
restriction along the cofibrant replacement `C' → C`
(`bergnerCofibrantReplacement_diagramIso_iff`,
`exists_projectiveDiagram_of_bergnerCofibrantReplacement`).
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory

universe s a

namespace HigherToposTheory.EnrichedModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnrichedChunk StrictSimplicialDiagrams
open scoped EnrichedChunk

attribute [local instance] kanQuillenModelCategory isMonoidal_weakEquivalences_kan

local instance : IsMonoidalModelCategory SSet.{s} := kanQuillen_isMonoidalModelCategory.{s}

local instance : HasLimitsOfSize.{0, 0} SSet.{s} :=
  isExcellentModelCategory_kan.{s}.hasLimitsOfSize₀

local instance (X : SSet.{s}) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorLeft X
  preservesColimitsOfSize_shrink _

local instance (X : SSet.{s}) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  have := isExcellentModelCategory_kan.{s}.preservesColimits_tensorRight X
  preservesColimitsOfSize_shrink _

variable {A : Type a} [Category.{s} A] [EnrichedOrdinaryCategory SSet.{s} A] [ModelCategory A]

/-- **HTT Proposition A.3.4.12** for a cofibrant simplicial category `C`, over Kan complexes,
with no hypotheses beyond the printed ones. -/
theorem exists_diagramClasses_equiv_kan_of_isCofibrant
    (hA : IsCombinatorialModelCategory.{s} A) (hAe : IsEnrichedModelCategory SSet.{s} A)
    (C : EnrichedCat.{s, s + 1, s} SSet.{s})
    [ModelCategory (EnrichedFunctorCategory SSet.{s} C A)] (hP : IsProjectiveModel SSet.{s} C A)
    (hC : letI := isExcellentModelCategory_kan.{s}.enrichedModel; IsCofibrant C) :
    ∃ φ : DiagramClasses SSet.{s} C A ≃ BifibrantHom SSet.{s} isExcellentModelCategory_kan C A,
      ∀ (U : ObjectProperty A) [Small.{s} U.FullSubcategory] (hU : IsChunk SSet.{s} U)
        (f : EnrichedFunctor SSet.{s} C (bifibrantPart U).FullSubcategory),
        φ (Quotient.mk _ (underlyingDiagram SSet.{s} f)) =
          Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan U hU f) :=
  exists_diagramClasses_equiv isExcellentModelCategory_kan hA hAe C hP pathObjectTheorem_kan
    locallyFibrantIsFibrant_kan diagramChunkEnlargement_kan hC

/-- **HTT Proposition A.3.4.12** over Kan complexes. Let `A` be a combinatorial simplicial model
category and `C` a small simplicial category, with `A^C` carrying the projective model
structure. There is a bijection `φ : π₀ A^C ≃ Hom_{hCat_Δ}(C, A°)` which sends the class of
every simplicial functor `f : C → U°` (for a chunk `U ⊆ A` with a small set of objects), viewed
as an object of `A^C`, to the class of `f`. -/
theorem exists_diagramClasses_equiv_kan
    (hA : IsCombinatorialModelCategory.{s} A) (hAe : IsEnrichedModelCategory SSet.{s} A)
    (C : EnrichedCat.{s, s + 1, s} SSet.{s})
    [P : ModelCategory (EnrichedFunctorCategory SSet.{s} C A)]
    (hP : IsProjectiveModel SSet.{s} C A) :
    ∃ φ : DiagramClasses SSet.{s} C A ≃ BifibrantHom SSet.{s} isExcellentModelCategory_kan C A,
      ∀ (U : ObjectProperty A) [Small.{s} U.FullSubcategory] (hU : IsChunk SSet.{s} U)
        (f : EnrichedFunctor SSet.{s} C (bifibrantPart U).FullSubcategory),
        φ (Quotient.mk _ (underlyingDiagram SSet.{s} f)) =
          Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan U hU f) := by
  let := isExcellentModelCategory_kan.{s}.enrichedModel
  obtain ⟨⟨R⟩, T, hT⟩ := isEnrichedModelCategory_iff_exists.1 hAe
  have := hA.isLocallyPresentable
  obtain ⟨I, K, _, _, -, -, hI, hK⟩ := hA.exists_generators
  let C' := CofibrantObject.HoCat.resolutionObj C
  let p := CofibrantObject.HoCat.pResolutionObj C
  let Mc := projectiveModel C' T R hT I K hI hK
  let Md := projectiveModel C T R hT I K hI hK
  have hM : Md.model = P := modelCategory_eq_of_classes
    (Md.fibrations_eq.trans hP.fibrations_eq.symm)
    (Md.weakEquivalences_eq.trans hP.weakEquivalences_eq.symm)
  have hres := bergnerCofibrantReplacement_diagramIso_iff T R C kan_enrichedModel_cofibrations hT
    I K hI hK Mc Md
  have hres' := exists_projectiveDiagram_of_bergnerCofibrantReplacement T R C
    kan_enrichedModel_cofibrations hT I K hI hK Mc Md
  subst hM
  let := Md.model
  let := Mc.model
  have hP' : IsProjectiveModel SSet.{s} C' A := by
    refine ⟨?_, Mc.weakEquivalences_eq, Mc.fibrations_eq⟩
    rw [← trivialFibrations_llp]
    change (fibrations _ ⊓ weakEquivalences _).llp = _
    rw [Mc.fibrations_eq, Mc.weakEquivalences_eq]
    rfl
  exact exists_diagramClasses_equiv_of_restriction isExcellentModelCategory_kan
    pathObjectTheorem_kan locallyFibrantIsFibrant_kan diagramChunkEnlargement_kan hA hAe C hP'
    (inferInstance : IsCofibrant C') p ((weakEquivalence_iff _).1 inferInstance) hres hres'

/-- Two simplicial functors `f : C → U°` and `f' : C → U'°`, for chunks `U` and `U'` with small
sets of objects, define the same map `C → A°` in `hCat_Δ` exactly when they are weakly
equivalent as objects of `A^C` (injectivity and well-definedness in Proposition A.3.4.12). -/
theorem chunkHom_eq_iff_diagram_iso_kan
    (hA : IsCombinatorialModelCategory.{s} A) (hAe : IsEnrichedModelCategory SSet.{s} A)
    (C : EnrichedCat.{s, s + 1, s} SSet.{s})
    [ModelCategory (EnrichedFunctorCategory SSet.{s} C A)] (hP : IsProjectiveModel SSet.{s} C A)
    {U U' : ObjectProperty A} [Small.{s} U.FullSubcategory] [Small.{s} U'.FullSubcategory]
    (hU : IsChunk SSet.{s} U) (hU' : IsChunk SSet.{s} U')
    (f : EnrichedFunctor SSet.{s} C (bifibrantPart U).FullSubcategory)
    (f' : EnrichedFunctor SSet.{s} C (bifibrantPart U').FullSubcategory) :
    (Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan U hU f) :
        BifibrantHom SSet.{s} isExcellentModelCategory_kan C A) =
      Quot.mk _ (ChunkHom.ofFunctor isExcellentModelCategory_kan U' hU' f') ↔
    Nonempty ((weakEquivalences (EnrichedFunctorCategory SSet.{s} C A)).Q.obj
        (underlyingDiagram SSet.{s} f) ≅
      (weakEquivalences (EnrichedFunctorCategory SSet.{s} C A)).Q.obj
        (underlyingDiagram SSet.{s} f')) := by
  obtain ⟨φ, hφ⟩ := exists_diagramClasses_equiv_kan hA hAe C hP
  rw [← hφ U hU f, ← hφ U' hU' f', φ.apply_eq_iff_eq]
  exact Quotient.eq

end

end HigherToposTheory.EnrichedModel
