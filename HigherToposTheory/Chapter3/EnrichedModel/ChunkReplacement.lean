module

public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.BifibrantFullSubcategories
public import HigherToposTheory.Chapter3.EnrichedModel.LargeEnrichedWeakEquivalences
public import HigherToposTheory.Chapter1.RepleteEnrichedChunks
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions

/-!
# Small enriched categories as bifibrant parts of chunks

[HTT Lemma A.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=904),
April 9, 2017, printed p. 886. Every small category enriched in an excellent
model category `S` admits a weak equivalence of `S`-enriched categories to the
fibrant-cofibrant part `U°` of a chunk `U` of a combinatorial `S`-enriched model
category.

The printed proof replaces `C` fibrantly in `Cat_S`, embeds the replacement by
the enriched Yoneda embedding into the projective model category `S^{C^op}`,
and enlarges the image to a chunk with the same essential image in the
homotopy category by Lemma A.3.4.15. The fibrant replacement, the chunk
condition, the bifibrant full subcategory and the comparison of homotopy
classes are the Book's actual constructions. Two inputs enter as named
propositions:

* `ChunkEnlargement`: Lemma A.3.4.15 for the single unit category `[0]_S`,
  for which a `[0]_S`-chunk is a chunk in the sense of Definition A.3.4.1.
* `RepresentableEmbedding`: the first step of the printed proof. A small
  locally fibrant enriched category has a fully faithful enriched embedding
  into the bifibrant objects of a combinatorial enriched model category
  (the projective model structure of A.3.3.2 and A.3.3.4 with the enriched
  Yoneda embedding).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)

universe w u

namespace HigherToposTheory.EnrichedModel

attribute [local instance] enrichedCategory

noncomputable section

variable (S : Type u) [Category.{w} S] [MonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]

/-- **HTT Lemma A.3.4.15**, for the single unit category `[0]_S`: every small
full subcategory, given by a small family of objects, of a combinatorial
`S`-enriched model category is contained in a chunk with the same essential
image in the homotopy category. -/
def ChunkEnlargement : Prop :=
  ∀ (A : Type (max u w)) [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A],
    IsCombinatorialModelCategory.{w} A → IsEnrichedModelCategory S A →
    ∀ (ι : Type w) (X : ι → A), ∃ U : ObjectProperty A, (∀ i, U (X i)) ∧
      EnrichedChunk.IsChunk S U ∧
      ∀ Y, U Y → ∃ i, Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj (X i))

/-- The first step of the printed proof of A.3.4.6: a small enriched category
whose Hom objects are fibrant embeds fully faithfully, by an enriched functor
that is an isomorphism on every Hom object, into the fibrant-cofibrant objects
of a combinatorial `S`-enriched model category. -/
def RepresentableEmbedding : Prop :=
  ∀ (C : Type w) [EnrichedCategory S C], (∀ x y : C, IsFibrant (x ⟶[S] y)) →
    ∃ (A : Type (max u w)) (_ : Category.{w} A) (_ : EnrichedOrdinaryCategory S A)
      (_ : ModelCategory A),
      IsCombinatorialModelCategory.{w} A ∧ IsEnrichedModelCategory S A ∧
      ∃ Y : EnrichedFunctor S C A, (∀ x, IsCofibrant (Y.obj x) ∧ IsFibrant (Y.obj x)) ∧
        ∀ x y, IsIso (Y.map x y)

variable {S}

/-- The enriched functor into the actual bifibrant full subcategory of a chunk
containing its values. It acts by the original maps on Hom objects. -/
def toBifibrantPart {C : Type w} [EnrichedCategory S C] {A : Type (max u w)}
    [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (Y : EnrichedFunctor S C A) (U : ObjectProperty A) (hU : ∀ x, U (Y.obj x))
    (hY : ∀ x, IsCofibrant (Y.obj x) ∧ IsFibrant (Y.obj x)) :
    EnrichedFunctor S C (bifibrantPart U).FullSubcategory where
  obj x := ⟨Y.obj x, hU x, hY x⟩
  map x y := Y.map x y
  map_id x := Y.map_id x
  map_comp x y z := Y.map_comp x y z

/-- **HTT Lemma A.3.4.6.** Let `S` be an excellent model category and `C` a
small `S`-enriched category. There is a weak equivalence of `S`-enriched
categories `C → U°`, where `U` is a chunk of a combinatorial `S`-enriched model
category `A` and `U°` is its full subcategory of fibrant-cofibrant objects. -/
theorem exists_enrichedWeakEquivalence_bifibrantChunk (hS : IsExcellentModelCategory S)
    (hEmb : RepresentableEmbedding S) (hChunk : ChunkEnlargement S)
    (C : Type w) [EnrichedCategory S C] :
    ∃ (A : Type (max u w)) (_ : Category.{w} A) (_ : EnrichedOrdinaryCategory S A)
      (_ : ModelCategory A),
      IsCombinatorialModelCategory.{w} A ∧ IsEnrichedModelCategory S A ∧
      ∃ U : ObjectProperty A, EnrichedChunk.IsChunk S U ∧
        ∃ F : EnrichedFunctor S C (bifibrantPart U).FullSubcategory,
          letI := hS.weakEquivalences_isMonoidal
          IsEnrichedWeakEquivalence (homotopyBase S) (weakEquivalences S) F := by
  let := hS.weakEquivalences_isMonoidal
  have : ∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X) := fun X ↦
    have := hS.preservesColimits_tensorLeft X
    have := preservesColimitsOfSize_shrink.{0, w, 0, w} (tensorLeft X)
    inferInstance
  have : ∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X) := fun X ↦
    have := hS.preservesColimits_tensorRight X
    have := preservesColimitsOfSize_shrink.{0, w, 0, w} (tensorRight X)
    inferInstance
  let := hS.enrichedModel
  -- Fibrant replacement of `C` in the model structure of A.3.2.4.
  let Cb : EnrichedCat.{w, u, w} S := EnrichedCat.of S C
  let h := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
    (terminal.from Cb)
  have hZ : IsFibrant h.Z := by
    rw [isFibrant_iff, Subsingleton.elim (terminal.from h.Z) h.p, fibration_iff]
    exact h.hp
  have hi : enrichedWeakEquivalences S h.i := by
    rw [← hS.enrichedModel_weakEquivalences]
    exact h.hi.2
  have hloc := hS.isLocallyFibrant_of_isFibrant h.Z hZ
  -- The embedding of the replacement and the enlargement of its image to a chunk.
  obtain ⟨A, _, _, _, hA, hAe, Y, hYb, hYiso⟩ := hEmb h.Z hloc
  obtain ⟨U, hUX, hU, hUY⟩ := hChunk A hA hAe h.Z Y.obj
  let G := toBifibrantPart Y U hUX hYb
  let i : EnrichedFunctor S C h.Z := h.i
  refine ⟨A, inferInstance, inferInstance, inferInstance, hA, hAe, U, hU, i.comp S G, ?_, ⟨?_⟩⟩
  · intro x y
    have h₁ : weakEquivalences S (i.map x y) := (weakEquivalence_iff _).1 (hi.1 x y)
    have h₂ : weakEquivalences S (Y.map (i.obj x) (i.obj y)) :=
      have := hYiso (i.obj x) (i.obj y)
      MorphismProperty.of_isIso _ _
    exact MorphismProperty.comp_mem _ _ _ h₁ h₂
  · intro z
    let Z : (bifibrantPart U).FullSubcategory := ForgetEnrichment.to _
      (C := TransportEnrichment (homotopyBase S) (bifibrantPart U).FullSubcategory) z
    obtain ⟨x, ⟨e⟩⟩ := hUY Z.obj Z.property.1
    have : IsCofibrant (𝟙_ S) := hS.allCofibrant _
    let M := hAe.modelTensors hAe.tensored.some
    let e₁ := bifibrantFullSubcategoryIsoOfLocalizedIso S M (G.obj x) Z e.symm
    obtain ⟨x₀, ⟨e₀⟩⟩ := hi.2.mem_essImage
      (ForgetEnrichment.of _ (C := TransportEnrichment (homotopyBase S) h.Z) x)
    exact ⟨x₀, ⟨(EnrichedFunctor.forget
      (enrichedFunctorTransport (homotopyBase S) G)).mapIso e₀ ≪≫ e₁⟩⟩

end

end HigherToposTheory.EnrichedModel
