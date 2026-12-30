module

import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunkEnlargement
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow
import HigherToposTheory.Chapter1.KanModelStructure

/-!
# Small simultaneous chunks of simplicial sets

HTT Lemma A.3.4.15 for the Kan–Quillen model structure on simplicial sets, enriched over
itself by its internal hom. The collection consists of the simplicial walking arrow whose
forward mapping space is `Δ[1]` (two distinct objects, empty reverse mapping space), and `U` is
the full subcategory on `Δ[1]`. The general theorem gives a small full subcategory `V ∋ Δ[1]`
which is a chunk of `sSet` and a chunk for the walking arrow, for the projective model structure
on `sSet^{[1]}` of Proposition A.3.3.2, and all of whose objects are weakly contractible. Its
input, Example A.3.4.4 (`isChunk_top`), is proved by the enriched small object argument; it is
shown here for `sSet` and for the projective model structure on `sSet^{[1]}`.

The transfinite closure of the printed proof is unconditional; it is shown on the successor
operation on `ℕ`, whose closure of `{0}` contains every natural number.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open scoped Simplicial
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.ChunkEnlargement

noncomputable section

/-- The closure of `{0}` under the successor operation of arity one (`κ = ℵ₀`) is all of `ℕ`. -/
example : ∃ V : Set ℕ, {0} ⊆ V ∧ Small.{0} V ∧ Nat.succ '' V ⊆ V ∧ 5 ∈ V := by
  obtain ⟨V, h0, hs, hV, -⟩ := EnrichedChunk.exists_small_closure (fun W ↦ Nat.succ '' W)
    (fun _ _ h ↦ Set.image_mono h) Cardinal.isRegular_aleph0 (fun _ _ ↦ inferInstance)
    (fun W Y hY ↦ by
      obtain ⟨n, hn, rfl⟩ := hY
      exact ⟨PUnit, fun _ ↦ n, by simp, by rintro _ ⟨_, rfl⟩; exact hn, ⟨n, ⟨⟨⟩, rfl⟩, rfl⟩⟩)
    {0} Set.univ (Set.subset_univ _) (fun _ _ ↦ Set.subset_univ _)
  have h (n : ℕ) : n ∈ V := by
    induction n with
    | zero => exact h0 rfl
    | succ n ih => exact hV ⟨n, ih, rfl⟩
  exact ⟨V, h0, hs, hV, h 5⟩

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

local instance : HasLimitsOfSize.{0, 0} SSet.{0} :=
  isExcellentModelCategory_kan.{0}.hasLimitsOfSize₀

/-- Lemma A.3.4.15 for `[0]_S` over Kan complexes. -/
example : ChunkEnlargement SSet.{0} :=
  chunkEnlargement SSet.{0} isExcellentModelCategory_kan

/-- Lemma A.3.4.6 over Kan complexes. -/
example (C : Type) [EnrichedCategory SSet.{0} C] :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : EnrichedOrdinaryCategory SSet.{0} A)
      (_ : ModelCategory A),
      IsCombinatorialModelCategory.{0} A ∧ IsEnrichedModelCategory SSet.{0} A ∧
      ∃ U : ObjectProperty A, EnrichedChunk.IsChunk SSet.{0} U ∧
        ∃ F : EnrichedFunctor SSet.{0} C (bifibrantPart U).FullSubcategory,
          letI := isExcellentModelCategory_kan.{0}.weakEquivalences_isMonoidal
          IsEnrichedWeakEquivalence (homotopyBase SSet.{0}) (weakEquivalences SSet.{0}) F :=
  exists_enrichedWeakEquivalence_bifibrantChunk isExcellentModelCategory_kan C

-- `sSet` is enriched over itself by its internal hom here, not by Mathlib's simplicial
-- structure `[n] ↦ Hom(X ⊗ Δ[n], Y)`; the `attribute [-instance]` ends with the section.
attribute [-instance] SimplicialObject.instSimplicialCategorySSet
  SimplicialObject.instSimplicialCategory SimplicialObject.instEnrichedCategorySSet
  Enriched.Functor.instEnrichedCategoryFunctorType
attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-- **Example A.3.4.4** for `sSet` (Kan–Quillen, self-enriched): `sSet` is a chunk of itself. -/
example : EnrichedChunk.IsChunk SSet.{0} (⊤ : ObjectProperty SSet.{0}) :=
  isChunk_top isExcellentModelCategory_kan
    ⟨isExcellentModelCategory_kan.isLocallyPresentable,
      isExcellentModelCategory_kan.exists_cofibrationGenerators,
      isExcellentModelCategory_kan.exists_trivialCofibrationGenerators⟩
    isEnrichedModelCategory_self

/-- The simplicial walking arrow on `Δ[1]`. -/
abbrev Arrow₁ : Type := WalkingArrow.Obj.{0} (Δ[1] : SSet.{0})

/-- The walking arrow is nontrivial: two distinct objects, and forward mapping space `Δ[1]`. -/
example : (WalkingArrow.Obj.source : Arrow₁) ≠ WalkingArrow.Obj.target := by
  intro h; cases h

example : ((WalkingArrow.Obj.source : Arrow₁) ⟶[SSet.{0}] (WalkingArrow.Obj.target : Arrow₁)) =
    Δ[1] :=
  rfl

/-- **Lemma A.3.4.15** for `sSet` (Kan–Quillen, self-enriched), the walking arrow on `Δ[1]` and
`U = {Δ[1]}`: from Example A.3.4.4 for simplicial sets, there are the projective model structure
on `sSet^{[1]}`, for which `sSet^{[1]}` is a chunk of itself (Example A.3.4.4), and a small full
subcategory `V ∋ Δ[1]` which is a chunk and a `[1]`-chunk, all of whose objects are isomorphic to
`Δ[1]` in the homotopy category. -/
example :
    ∃ P : ModelCategory (EnrichedFunctorCategory SSet.{0} Arrow₁ SSet.{0}),
      (letI := P; IsProjectiveModel SSet.{0} Arrow₁ SSet.{0}) ∧
      (letI := P; EnrichedChunk.IsChunk SSet.{0}
        (⊤ : ObjectProperty (EnrichedFunctorCategory SSet.{0} Arrow₁ SSet.{0}))) ∧
      ∃ V : ObjectProperty SSet.{0}, V Δ[1] ∧ ObjectProperty.Small.{0} V ∧
        (letI := P; IsDiagramChunk SSet.{0} Arrow₁ V) ∧
        ∀ Y, V Y → Nonempty ((weakEquivalences SSet.{0}).Q.obj Y ≅
          (weakEquivalences SSet.{0}).Q.obj Δ[1]) := by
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
  obtain ⟨V, hUV, hVs, -, hV, hess⟩ := exists_diagramChunks hS hA hAe (ι := PUnit.{1})
    (fun _ ↦ Arrow₁) (fun _ ↦ hP) (ObjectProperty.ofObj fun _ : PUnit.{1} ↦ (Δ[1] : SSet.{0}))
  refine ⟨P, hP, isChunk_top_of_isProjectiveModel hS hA hAe Arrow₁ hP, V,
    hUV _ (ObjectProperty.ofObj_apply _ PUnit.unit), hVs, hV PUnit.unit, fun Y hY ↦ ?_⟩
  have h : ((ObjectProperty.ofObj fun _ : PUnit.{1} ↦ (Δ[1] : SSet.{0})).ι ⋙
      (weakEquivalences SSet.{0}).Q).essImage ((weakEquivalences SSet.{0}).Q.obj Y) :=
    hess ▸ ⟨⟨Y, hY⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨⟨_, ⟨_⟩⟩, ⟨e⟩⟩ := h
  exact ⟨e.symm⟩

end Kan

end

end HigherToposTheory.Examples.ChunkEnlargement
