module

import HigherToposTheory.Chapter3.EnrichedModel.ChunkExhaustion
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow
import HigherToposTheory.Chapter1.KanModelStructure

/-!
# Simplicial sets as a filtered union of small chunks

Step (3) of the proof of HTT Corollary A.3.6.18 (printed p. 905) for the Kan–Quillen model
structure on simplicial sets, enriched over itself by its internal hom, and the simplicial walking
arrow `[1]` whose forward mapping space is `Δ[1]`. With the projective model structure on
`sSet^{[1]}`, the small full subcategories of `sSet` which are chunks and `[1]`-chunks form an
`ℵ₁`-filtered poset, and one of them contains `Δ[1]`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open scoped Simplicial
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.ChunkExhaustion

noncomputable section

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

local instance : HasLimitsOfSize.{0, 0} SSet.{0} :=
  isExcellentModelCategory_kan.{0}.hasLimitsOfSize₀

-- `sSet` is enriched over itself by its internal hom here, not by Mathlib's simplicial
-- structure `[n] ↦ Hom(X ⊗ Δ[n], Y)`.
attribute [-instance] SimplicialObject.instSimplicialCategorySSet
  SimplicialObject.instSimplicialCategory SimplicialObject.instEnrichedCategorySSet
  Enriched.Functor.instEnrichedCategoryFunctorType
attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

local instance : Fact (Cardinal.aleph.{0} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

/-- The simplicial walking arrow on `Δ[1]`. -/
abbrev Arrow₁ : Type := WalkingArrow.Obj.{0} (Δ[1] : SSet.{0})

/-- For the projective model structure on `sSet^{[1]}`, the small simultaneous chunks of `sSet`
form an `ℵ₁`-filtered poset, and one of them contains `Δ[1]`. -/
example :
    ∃ P : ModelCategory (EnrichedFunctorCategory SSet.{0} Arrow₁ SSet.{0}),
      (letI := P; IsProjectiveModel SSet.{0} Arrow₁ SSet.{0}) ∧
      (letI := P; IsCardinalFiltered
        (SimultaneousChunk SSet.{0} SSet.{0} fun _ : PUnit.{1} ↦ Arrow₁)
        (Cardinal.aleph.{0} 1)) ∧
      (letI := P; ∃ V : SimultaneousChunk SSet.{0} SSet.{0} (fun _ : PUnit.{1} ↦ Arrow₁),
        V.1 Δ[1]) := by
  have hS := isExcellentModelCategory_kan.{0}
  have hAe : IsEnrichedModelCategory SSet.{0} SSet.{0} := isEnrichedModelCategory_self
  have hA : IsCombinatorialModelCategory.{0} SSet.{0} :=
    ⟨hS.isLocallyPresentable, hS.exists_cofibrationGenerators,
      hS.exists_trivialCofibrationGenerators⟩
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  have := hA.isLocallyPresentable
  obtain ⟨I, J, hIs, hJs, -, -, hI, hJ⟩ := hA.exists_generators
  obtain ⟨P, -, -, -, -, -, -, ⟨hc, hw, hf, -, -, -⟩, -⟩ :=
    EnrichedFunctorCategory.exists_compatibleEnrichedDiagramModelStructures (C := Arrow₁) T R
      hS.allCofibrant hT I J hI hJ
  let := P
  have hP : IsProjectiveModel SSet.{0} Arrow₁ SSet.{0} := ⟨hc, hw, hf⟩
  exact ⟨P, hP, isCardinalFiltered_simultaneousChunk hS hA hAe (fun _ ↦ hP) _,
    SimultaneousChunk.exists_mem hS hA hAe (fun _ ↦ hP) Δ[1]⟩

end

end HigherToposTheory.Examples.ChunkExhaustion
