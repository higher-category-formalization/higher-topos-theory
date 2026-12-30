module

public import HigherToposTheory.Chapter4.SimplicialSmallObject

/-!
# The two simplicial model-category factorizations for chunks

The ambient and literal projective diagram models use their own generating
classes. The projective classes are detected by evaluation via the free
enriched diagram adjunctions.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams

universe s a h t w

namespace HigherToposTheory.SimplicialArrowFactorization

noncomputable section

attribute [local instance] kanQuillenModelCategory

variable {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory SSet.{s} D]
  [ModelCategory D] [IsLocallyPresentable.{s} D]
  (T : EnrichedTensors SSet.{s} D) (R : EnrichedCotensors SSet.{s} D)
  (hT : T.IsModelCompatible)

private abbrev smallGeneratorFamily (K : MorphismProperty D) [IsSmall.{s} K] :=
  fun j : Shrink.{s} K.toSet ↦ K.homFamily ((equivShrink K.toSet).symm j)

omit [EnrichedOrdinaryCategory SSet.{s} D] [ModelCategory D] [IsLocallyPresentable.{s} D] in
private theorem ofHoms_smallGeneratorFamily (K : MorphismProperty D) [IsSmall.{s} K] :
    ofHoms (smallGeneratorFamily K) = K := by
  calc
    _ = ofHoms K.homFamily := by
      apply le_antisymm
      · rintro _ _ _ ⟨j⟩
        exact ofHoms.mk _
      · rintro _ _ _ ⟨j⟩
        have hj := ofHoms.mk (f := smallGeneratorFamily K) (equivShrink K.toSet j)
        change ofHoms (smallGeneratorFamily K)
          (K.homFamily ((equivShrink K.toSet).symm (equivShrink K.toSet j))) at hj
        erw [Equiv.symm_apply_apply] at hj
        exact hj
    _ = K := K.ofHoms_homFamily

private def ofGenerators (K P Q : MorphismProperty D) [IsSmall.{s} K]
    [IsWeakFactorizationSystem P Q] (hK : K.rlp = Q)
    (hcell : ∀ {A B : D} (i : A ⟶ B), K i → ∀ f : Arrows D,
      P (T.coefficientMap i (squareWeight i f))) : EnrichedArrowFactorization P Q := by
  let i := smallGeneratorFamily K
  have hi : (ofHoms i).rlp = Q := (congrArg rlp (ofHoms_smallGeneratorFamily K)).trans hK
  have hl : (ofHoms i).rlp.llp = P := by rw [hi, llp_eq_of_wfs P Q]
  let F := ofFamily T R i fun j f ↦ by
    rw [hl]
    exact hcell _ ((equivShrink K.toSet).symm j).property f
  exact {
    middle := F.middle
    left := F.left
    right := F.right
    factors := F.factors
    left_mem f := hl ▸ F.left_mem f
    right_mem f := hi ▸ F.right_mem f
    left_natural := F.left_natural
    right_natural := F.right_natural }

/-- Enriched choices for both weak factorization systems of a combinatorial
simplicial model category with chosen tensors and cotensors. -/
def chunkFactorizations (I K : MorphismProperty D) [IsSmall.{s} I] [IsSmall.{s} K]
    (hI : I.rlp = trivialFibrations D) (hK : K.rlp = fibrations D) :
    EnrichedChunkFactorizations D where
  product := ofGenerators T R K _ _ hK fun i hi f ↦ by
    have hc : trivialCofibrations D i := by
      rw [← fibrations_llp, ← hK]
      exact le_llp_rlp K _ hi
    have hw := weightedCell_cofibration T hT i f hc.1
    exact ⟨hw.1, hw.2 hc.2⟩
  coproduct := ofGenerators T R I _ _ hI fun i hi f ↦ by
    have hc : cofibrations D i := by
      rw [← trivialFibrations_llp, ← hI]
      exact le_llp_rlp I _ hi
    exact (weightedCell_cofibration T hT i f hc).1

include T R hT in
/-- HTT Example A.3.4.4. The ambient category is closed under the two
simplicially enriched factorization choices on finite fans. -/
theorem ambient_isChunk (I K : MorphismProperty D) [IsSmall.{s} I] [IsSmall.{s} K]
    (hI : I.rlp = trivialFibrations D) (hK : K.rlp = fibrations D) :
    ∃ F : EnrichedChunkFactorizations D, (F.toChunkFactorizations).IsClosed ⊤ :=
  ⟨chunkFactorizations T R hT I K hI hK, fun _ _ _ _ ↦ trivial⟩

include R in
/-- The actual projective diagram model has both enriched factorizations,
formed with the pointwise tensor and the free projective generators. -/
def projectiveChunkFactorizations (C : SmallSimplicialCategory.{s}) (M : ProjectiveModel C T)
    (I K : MorphismProperty D) [IsSmall.{s} I] [IsSmall.{s} K]
    (hI : I.rlp = trivialFibrations D) (hK : K.rlp = fibrations D) :
    let := M.model
    EnrichedChunkFactorizations (EnrichedFunctorCategory SSet.{s} C D) := by
  let := M.model
  let E := EnrichedFunctorCategory SSet.{s} C D
  let : IsLocallyPresentable.{s} E := EnrichedFunctorCategory.isLocallyPresentable C T R
  let FI := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) I
  let FK := evaluationGenerators (fun x : C ↦ T.freeEvaluation x) K
  have hFI : FI.rlp = trivialFibrations E := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hI]
    change componentwise (fibrations D ⊓ weakEquivalences D) = fibrations E ⊓ weakEquivalences E
    rw [M.fibrations_eq, M.weakEquivalences_eq, componentwise_inf]
  have hFK : FK.rlp = fibrations E := by
    rw [evaluationGenerators_rlp _ (fun x ↦ T.freeEvaluationAdjunction x), hK, M.fibrations_eq]
  exact chunkFactorizations (diagramTensors T) (diagramCotensors R) M.compatible FI FK hFI hFK

include R hT in
/-- The simplicial choices discharge the enriched input of the simultaneous
small closure theorem on the ambient and all literal projective models. -/
theorem enrichedFactorizationResidual
    {ι : Type t} (C : ι → SmallSimplicialCategory.{s})
    (M : ∀ j, ProjectiveModel (C j) T)
    (I K : MorphismProperty D) [IsSmall.{s} I] [IsSmall.{s} K]
    (hI : I.rlp = trivialFibrations D) (hK : K.rlp = fibrations D) :
    EnrichedFactorizationResidual D C M :=
  ⟨⟨chunkFactorizations T R hT I K hI hK⟩,
    fun j ↦ ⟨projectiveChunkFactorizations T R (C j) (M j) I K hI hK⟩⟩

end

end HigherToposTheory.SimplicialArrowFactorization
