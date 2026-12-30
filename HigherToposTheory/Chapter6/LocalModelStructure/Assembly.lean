module

public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.DiagramModelStructures
public import HigherToposTheory.Chapter1.PerfectModelRecognition
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter6.LocalModelStructure.LocalEquivalences
public import HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment

import HigherToposTheory.Chapter1.KanModelStructure

/-!
# Assembly of the local model structure

Assembles the model structure of
[HTT Proposition 6.5.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=683)
on `Cᵒᵖ ⥤ SSet.{u}` from HTT Proposition A.2.6.15, the perfection of the class `(W)` of local
equivalences, the small generating family of injective cofibrations of HTT Proposition A.2.8.2,
and the simplicial model criterion of HTT Proposition A.3.1.7.

The only input of A.2.6.15 not established here is the cobase-change condition: local
equivalences are stable under pushout along monomorphisms
(`LocalEquivalencesPushoutStable`).
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace HigherToposTheory.LocalModelStructure

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- Local equivalences are stable under filtered colimits indexed by categories in `Type 0`,
transported from the stability in `Type u` along `AsSmall`. -/
instance localEquivalences_isStableUnderFilteredColimits_zero :
    (localEquivalences J).IsStableUnderFilteredColimits.{0, 0} where
  isStableUnderColimitsOfShape K _ _ := by
    let : IsFiltered (AsSmall.{u} K) := IsFiltered.of_equivalence AsSmall.equiv
    rw [isStableUnderColimitsOfShape_iff_colimitsOfShape_le,
      (localEquivalences J).colimitsOfShape_eq_of_equivalence (AsSmall.equiv : K ≌ AsSmall.{u} K)]
    exact colimitsOfShape_le

/-- The cobase-change condition of HTT Proposition A.2.6.15 for the local equivalences: the
cobase change of a local equivalence along a monomorphism is a local equivalence. -/
@[expose] def LocalEquivalencesPushoutStable : Prop :=
  ∀ ⦃X Y X' Y' : Cᵒᵖ ⥤ SSet.{u}⦄ ⦃i : X ⟶ Y⦄ ⦃g : X ⟶ X'⦄ ⦃g' : Y ⟶ Y'⦄ ⦃i' : X' ⟶ Y'⦄,
    IsPushout i g g' i' → Mono i → IsLocalEquivalence J g → IsLocalEquivalence J g'

/-- **HTT Proposition 6.5.2.1, assembled from the cobase-change condition.** If local
equivalences are stable under pushout along monomorphisms, then `Cᵒᵖ ⥤ SSet.{u}` carries a left
proper, combinatorial, simplicial model structure whose cofibrations are the injective
cofibrations and whose weak equivalences are the local equivalences. -/
theorem exists_localModelStructure_of_pushoutStable (hpush : LocalEquivalencesPushoutStable J) :
    letI : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    letI := diagramSimplicialEnrichment Cᵒᵖ
    ∃ M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}), letI := M
      cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u} ∧
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J ∧
      IsLeftProper (Cᵒᵖ ⥤ SSet.{u}) ∧
      IsCombinatorialModelCategory.{u} (Cᵒᵖ ⥤ SSet.{u}) ∧
      IsSimplicialModelCategory.{u} (Cᵒᵖ ⥤ SSet.{u}) := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  let : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) := diagramSimplicialEnrichment Cᵒᵖ
  let : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.2.1
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨N, K, L, _, _, hcN, hwN, -, hloc, hcofK, -⟩ :=
    exists_injectiveDiagramModelCategory Cᵒᵖ SSet.{u} SSet.modelCategoryQuillen.I
      SSet.modelCategoryQuillen.J hI SSet.modelCategoryQuillen.fibrations_eq.symm
  let : IsLocallyPresentable.{u} (Cᵒᵖ ⥤ SSet.{u}) := hloc
  have hKinj : weakSaturation.{u} K = injectiveCofibrations Cᵒᵖ SSet.{u} := by
    rw [← hcofK, ← hcN]
  have hmono : ∀ ⦃X Y : Cᵒᵖ ⥤ SSet.{u}⦄ (f : X ⟶ Y), weakSaturation.{u} K f → Mono f := by
    intro X Y f hf
    rw [hKinj, injectiveCofibrations_iff] at hf
    have (c : Cᵒᵖ) : Mono (f.app c) := (cofibration_iff (f.app c)).1 (hf c)
    exact NatTrans.mono_of_mono_app f
  have hIpush : K ≤ preservesWeakEquivalencesAfterPushout (localEquivalences J) := by
    intro X Y k hk X' Y' X'' Y'' a b i g g' i' sq₁ sq₂ hg
    have hi : weakSaturation.{u} K i :=
      (weakSaturation.{u} K).of_isPushout sq₁.flip (le_weakSaturation K k hk)
    exact hpush sq₂ (hmono i hi) hg
  have hIR : K.rlp ≤ localEquivalences J := by
    let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := N
    intro X Y p hp
    have hp' : trivialFibrations (Cᵒᵖ ⥤ SSet.{u}) p := by
      rw [← cofibrations_rlp, hcofK, rlp_weakSaturation]
      exact hp
    have hw : weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) p := hp'.2
    rw [hwN] at hw
    exact diagramWeakEquivalences_le_localEquivalences J p hw
  obtain ⟨M, hLP, hc, hw, -, L', _, hL'⟩ :=
    exists_leftProper_combinatorialModelCategory_of_perfect (localEquivalences J) K
      (isPerfectMorphismClass_localEquivalences J) hIpush hIR
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := M
  have hcof : cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u} := by
    rw [hc, hKinj]
  refine ⟨M, hcof, hw, hLP, ⟨hloc, ⟨K, inferInstance, hc⟩, ⟨L', inferInstance, hL'⟩⟩, ?_⟩
  have : (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).IsStableUnderFilteredColimits.{0, 0} := by
    rw [hw]; infer_instance
  refine (isSimplicialModelCategory_iff (isCofibrant_of_injectiveCofibrations Cᵒᵖ hcof)).2
    ⟨diagramSimplicialTensorCotensor Cᵒᵖ,
      pushoutProductCofibration_of_injectiveCofibrations Cᵒᵖ hcof, fun X n ↦ ?_⟩
  rw [weakEquivalence_iff, hw]
  exact diagramWeakEquivalences_le_localEquivalences J _
    (diagramWeakEquivalences_simplexProjection Cᵒᵖ X n)

end HigherToposTheory.LocalModelStructure
