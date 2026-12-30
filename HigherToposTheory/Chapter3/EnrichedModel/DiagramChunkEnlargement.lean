module

public import HigherToposTheory.Chapter3.EnrichedModel.DiagramChunks
public import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
public import HigherToposTheory.Chapter3.EnrichedModel.AmbientChunk

/-!
# Simultaneous `C`-chunks

[HTT Lemma A.3.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=908),
April 9, 2017, printed pp. 890–891, for the `C`-chunks of Definition A.3.4.9. Let `S` be an
excellent model category, `A` a combinatorial `S`-enriched model category, `{C α}` a small
collection of small `S`-enriched categories and `U ⊆ A` a small full subcategory. Then there is
a small full subcategory `V ⊇ U` which is a `C α`-chunk for every `α` and has the same essential
image as `U` in `hA` (`exists_diagramChunks`).

The printed proof (`EnrichedChunk.exists_simultaneousChunk`) uses enriched functorial
factorizations on `A` and on each `A^{C α}` with its projective model structure. They come from
Example A.3.4.4 (`isChunk_top`), applied to `A` and to the `A^{C α}`. The latter are
combinatorial `S`-enriched model categories by Proposition A.3.3.2 and Remark A.3.3.4
(`isChunk_top_of_isProjectiveModel`). The printed hypothesis that the `C α` are cofibrant is not
used.

`DiagramChunkEnlargement`, the case of one category `D` used in Corollary A.3.4.11 and
Proposition A.3.4.12, follows (`diagramChunkEnlargement`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory.EnrichedFunctorCategory

universe w u a i

namespace HigherToposTheory.EnrichedModel

noncomputable section

open EnrichedChunk
open scoped EnrichedChunk

/-- A model structure is determined by its fibrations and weak equivalences. -/
theorem modelCategory_eq_of_fibrations_weakEquivalences {B : Type*} [Category* B]
    {M₁ M₂ : ModelCategory B}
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

section Projective

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [MonoidalClosed S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]

/-- Example A.3.4.4 for `A^C` with its projective model structure, which is a combinatorial
`S`-enriched model category by Proposition A.3.3.2 and Remark A.3.3.4: `A^C` is a chunk of
itself. -/
theorem isChunk_top_of_isProjectiveModel (hS : IsExcellentModelCategory S) {A : Type a}
    [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A) (C : Type w)
    [EnrichedCategory S C]
    [MC : ModelCategory (EnrichedFunctorCategory S C A)] (hP : IsProjectiveModel S C A) :
    IsChunk S (⊤ : ObjectProperty (EnrichedFunctorCategory S C A)) := by
  have hPf := hP.fibrations_eq
  have hPw := hP.weakEquivalences_eq
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  have := hA.isLocallyPresentable
  obtain ⟨I, J, hIs, hJs, -, -, hI, hJ⟩ := hA.exists_generators
  obtain ⟨P, -, -, -, -, -, hD, ⟨-, hw, hfib, hcg, htg, hPe⟩, -⟩ :=
    exists_compatibleEnrichedDiagramModelStructures (C := C) T R hS.allCofibrant hT I J hI hJ
  have hM : P = MC := modelCategory_eq_of_fibrations_weakEquivalences (hfib.trans hPf.symm)
    (hw.trans hPw.symm)
  subst hM
  exact isChunk_top hS ⟨hD, ⟨_, inferInstance, hcg⟩, ⟨_, inferInstance, htg⟩⟩ hPe

/-- **HTT Lemma A.3.4.15.** Let `S` be an excellent model category, `A` a combinatorial
`S`-enriched model category, `{C α}` a small collection of small `S`-enriched categories, each
`A^{C α}` with its projective model structure, and `U` a small full subcategory of `A`. Then
there is a small full subcategory `V ⊇ U` of `A` which is a chunk and a `C α`-chunk for each
`α` (Definition A.3.4.9), and `U` and `V` have the same essential image in `hA`. Example
A.3.4.4 (`isChunk_top`) is used for `A` and for the `A^{C α}`. The printed hypothesis that the
`C α` are cofibrant is not needed. -/
theorem exists_diagramChunks (hS : IsExcellentModelCategory S)
    {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A)
    {ι : Type i} [Small.{w} ι] (C : ι → Type w) [∀ α, EnrichedCategory S (C α)]
    [∀ α, ModelCategory (EnrichedFunctorCategory S (C α) A)]
    (hP : ∀ α, IsProjectiveModel S (C α) A) (U : ObjectProperty A) [ObjectProperty.Small.{w} U] :
    ∃ V : ObjectProperty A, U ≤ V ∧ ObjectProperty.Small.{w} V ∧ IsChunk S V ∧
      (∀ α, IsDiagramChunk S (C α) V) ∧
      (V.ι ⋙ (weakEquivalences A).Q).essImage = (U.ι ⋙ (weakEquivalences A).Q).essImage := by
  obtain ⟨V, hUV, hVs, hV, hVC, hVU⟩ := exists_simultaneousChunk (isChunk_top hS hA hAe) C
    (fun α ↦ isChunk_top_of_isProjectiveModel hS hA hAe (C α) (hP α))
    (fun α ↦ (hP α).weakEquivalences_eq.le) U
  refine ⟨V, hUV, hVs, hV, fun α ↦ ⟨hV, hVC α⟩, le_antisymm ?_ ?_⟩
  · rintro Y ⟨⟨Z, hZ⟩, ⟨e⟩⟩
    obtain ⟨X, hX, ⟨e'⟩⟩ := hVU Z hZ
    exact ⟨⟨X, hX⟩, ⟨e'.symm ≪≫ e⟩⟩
  · rintro Y ⟨⟨Z, hZ⟩, ⟨e⟩⟩
    exact ⟨⟨Z, hUV _ hZ⟩, ⟨e⟩⟩

end Projective

section One

attribute [local instance] enrichedCategory

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S]
  [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]

variable (S) in
/-- **HTT Lemma A.3.4.15**, for the collection consisting of one cofibrant small `S`-enriched
category `D` (the statement; it is proved as `diagramChunkEnlargement`). Every small family of
objects of a combinatorial `S`-enriched model category `A` is contained in a `D`-chunk with a
small set of objects and the same essential image in `hA`. Here `A^D` carries its projective
model structure (supplied as an instance, see `IsProjectiveModel`). Since a `D`-chunk is a
chunk, this covers the collection `{D, [0]_S}`. -/
def DiagramChunkEnlargement (hS : IsExcellentModelCategory S) [MonoidalClosed S] : Prop :=
  letI := hS.enrichedModel
  ∀ (A : Type a) [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A],
    IsCombinatorialModelCategory.{w} A → IsEnrichedModelCategory S A →
    ∀ D : EnrichedCat.{w, u, w} S, IsCofibrant D →
    ∀ [ModelCategory (EnrichedFunctorCategory S D A)], IsProjectiveModel S D A →
    ∀ (ι : Type w) (X : ι → A), ∃ U : ObjectProperty A, Small.{w} U.FullSubcategory ∧
      (∀ i, U (X i)) ∧ IsDiagramChunk S D U ∧
      ∀ Y, U Y → ∃ i, Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj (X i))

/-- **HTT Lemma A.3.4.15** for one `S`-enriched category `D` holds for every excellent `S`. -/
theorem diagramChunkEnlargement (hS : IsExcellentModelCategory S) [MonoidalClosed S] :
    DiagramChunkEnlargement.{w, u, a} S hS := by
  intro A _ _ _ hA hAe D _ _ hP ι X
  obtain ⟨V, hUV, hVs, -, hV, hess⟩ := exists_diagramChunks hS hA hAe
    (ι := PUnit.{1}) (fun _ ↦ D) (fun _ ↦ hP) (ObjectProperty.ofObj X)
  refine ⟨V, inferInstance, fun i ↦ hUV _ (ObjectProperty.ofObj_apply X i), hV PUnit.unit,
    fun Y hY ↦ ?_⟩
  have h : ((ObjectProperty.ofObj X).ι ⋙ (weakEquivalences A).Q).essImage
      ((weakEquivalences A).Q.obj Y) := hess ▸ ⟨⟨Y, hY⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨⟨_, ⟨i⟩⟩, ⟨e⟩⟩ := h
  exact ⟨i, ⟨e.symm⟩⟩

end One

end

end HigherToposTheory.EnrichedModel
