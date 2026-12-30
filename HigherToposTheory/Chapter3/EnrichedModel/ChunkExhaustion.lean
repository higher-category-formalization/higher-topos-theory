module

public import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunkEnlargement

/-!
# A combinatorial enriched model category is a `κ`-filtered union of small chunks

[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923), April 2017,
printed p. 905, step (3) of its proof, uses Lemma A.3.4.15 to write `A` as a `κ`-filtered union of
full subcategories `U` that are `C_a`-chunks for every `a ∈ A`.

Let `S` be an excellent model category, `A` a combinatorial `S`-enriched model category and
`{C α}` a small family of small `S`-enriched categories, each `A^{C α}` with its projective model
structure. The small full subcategories of `A` which are chunks and `C α`-chunks for every `α`
(`SimultaneousChunk`), ordered by inclusion, form a `κ`-filtered poset for every regular cardinal
`κ` (`isCardinalFiltered_simultaneousChunk`), and every small full subcategory of `A`, in
particular every object, lies in one of them (`SimultaneousChunk.exists_le`,
`SimultaneousChunk.exists_mem`). Both facts come from Lemma A.3.4.15 (`exists_diagramChunks`):
fewer than `κ` small full subcategories have a small union, and Lemma A.3.4.15 enlarges it to a
simultaneous chunk. So `A` is the `κ`-filtered union of its simultaneous chunks, for any regular
`κ`, as the printed proof requires for the cardinal of its step (2).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory.EnrichedFunctorCategory

universe w u a i

namespace HigherToposTheory.EnrichedModel

noncomputable section

open EnrichedChunk
open scoped EnrichedChunk

variable (S : Type u) [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [MonoidalClosed S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  (A : Type a) [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
  {ι : Type i} (C : ι → Type w) [∀ α, EnrichedCategory S (C α)]
  [∀ α, ModelCategory (EnrichedFunctorCategory S (C α) A)]

/-- The small full subcategories of `A` which are chunks and `C α`-chunks for every `α`
(Definition A.3.4.9), ordered by inclusion. -/
def SimultaneousChunk : Type a :=
  {V : ObjectProperty A // ObjectProperty.Small.{w} V ∧ IsChunk S V ∧
    ∀ α, IsDiagramChunk S (C α) V}

instance : PartialOrder (SimultaneousChunk S A C) :=
  Subtype.partialOrder _

variable {S A C}

instance (V : SimultaneousChunk S A C) : ObjectProperty.Small.{w} V.1 := V.2.1

omit [IsMonoidalModelCategory S] in
theorem SimultaneousChunk.isChunk (V : SimultaneousChunk S A C) : IsChunk S V.1 := V.2.2.1

omit [IsMonoidalModelCategory S] in
theorem SimultaneousChunk.isDiagramChunk (V : SimultaneousChunk S A C) (α : ι) :
    IsDiagramChunk S (C α) V.1 :=
  V.2.2.2 α

omit [IsMonoidalModelCategory S] in
theorem SimultaneousChunk.le_iff {V V' : SimultaneousChunk S A C} : V ≤ V' ↔ V.1 ≤ V'.1 :=
  Iff.rfl

variable [Small.{w} ι] (hS : IsExcellentModelCategory S) (hA : IsCombinatorialModelCategory.{w} A)
  (hAe : IsEnrichedModelCategory S A) (hP : ∀ α, IsProjectiveModel S (C α) A)

include hS hA hAe hP

/-- Lemma A.3.4.15: every small full subcategory of `A` lies in a simultaneous chunk. -/
theorem SimultaneousChunk.exists_le (U : ObjectProperty A) [ObjectProperty.Small.{w} U] :
    ∃ V : SimultaneousChunk S A C, U ≤ V.1 := by
  obtain ⟨V, hUV, hVs, hV, hVC, -⟩ := exists_diagramChunks hS hA hAe C hP U
  exact ⟨⟨V, hVs, hV, hVC⟩, hUV⟩

/-- Every object of `A` lies in a simultaneous chunk. -/
theorem SimultaneousChunk.exists_mem (X : A) : ∃ V : SimultaneousChunk S A C, V.1 X := by
  obtain ⟨V, hV⟩ := SimultaneousChunk.exists_le hS hA hAe hP (.ofObj fun _ : PUnit.{w + 1} ↦ X)
  exact ⟨V, hV _ ⟨PUnit.unit⟩⟩

/-- **Step (3) of the proof of HTT Corollary A.3.6.18.** The simultaneous chunks of `A` form a
`κ`-filtered poset for every regular cardinal `κ`: fewer than `κ` of them have an upper bound,
by Lemma A.3.4.15 applied to their union. -/
theorem isCardinalFiltered_simultaneousChunk (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsCardinalFiltered (SimultaneousChunk S A C) κ where
  nonempty_cocone {D} _ F hD := by
    have : Small.{w} D :=
      (hD.of_injective (fun d : D ↦ Arrow.mk (𝟙 d)) fun d d' h ↦
        congrArg Comma.left h).small
    obtain ⟨V, hV⟩ := SimultaneousChunk.exists_le hS hA hAe hP (⨆ d, (F.obj d).1)
    exact ⟨{ pt := V
             ι := { app d := homOfLE ((le_iSup (fun d ↦ (F.obj d).1) d).trans hV) } }⟩

end

end HigherToposTheory.EnrichedModel
