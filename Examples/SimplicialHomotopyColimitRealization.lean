module

import HigherToposTheory

/-! # Examples for HTT Corollary A.2.9.30

Positive and negative witnesses for `SimplicialReedyModelStructure` and
`SimplicialHomotopyColimitRealization`, exercising only the public API exported by
`HigherToposTheory`:
- Constant simplicial object at `Δ[1]` in `SSet.{0}`: Reedy cofibrant, invertible comparison `γ`,
  factorization `L(α) ≫ γ = L(β)`, and replacement independence.
- Non-constant bisimplicial set `(Δ[1] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ`:
  Reedy cofibrant, invertible `γ`, and compatibility with HTT Example A.2.9.31
  (`BisimplicialDiagonal.weightedGamma`).
- General `corollary_A_2_9_30` and the unconditional Reedy model structure on
  `SimplexCategoryᵒᵖ ⥤ A`.
- Sharp negative witness on `SSet.{0}ᵒᵖ`: a simplicial object with contractible levels whose
  canonical comparison `γ : hocolim X ⟶ L(|X|)` is **not** an isomorphism because `X` fails to
  be Reedy cofibrant.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite SSet
open HigherToposTheory HigherToposTheory.SimplicialHomotopyColimitRealization
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

/-- Constant simplicial object at `Δ[1]` in `SSet.{0}`: Reedy cofibrant by `isReedyCofibrant_const`,
so `γ : hocolim (const Δ[1]) ⟶ |const Δ[1]|` is an isomorphism in the Kan homotopy category and
satisfies `L(α) ≫ γ = L(β)`. -/
example :
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    letI := kanQuillenModelCategory.{0}
    haveI : toKanHomotopyCategory.{0}.IsLocalization (weakEquivalences SSet.{0}) := by
      change toKanHomotopyCategory.{0}.IsLocalization simplicialGeometricWeakEquivalences
      infer_instance
    let X : SimplexCategoryᵒᵖ ⥤ SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Δ[1]
    IsReedyCofibrant X ∧
      IsIso (gamma toKanHomotopyCategory.{0} kanQuillen_isCombinatorialModelCategory.{0}
        ssetTensorCotensor.{0} ssetTensorCotensor_isModelCompatible.{0} X) ∧
      toKanHomotopyCategory.{0}.map
          (realizationToColimit ssetTensorCotensor.{0}
            (projectiveReplacement kanQuillen_isCombinatorialModelCategory.{0} X).diagram) ≫
        gamma toKanHomotopyCategory.{0} kanQuillen_isCombinatorialModelCategory.{0}
          ssetTensorCotensor.{0} ssetTensorCotensor_isModelCompatible.{0} X =
      toKanHomotopyCategory.{0}.map
        (realizationMap ssetTensorCotensor.{0}
          (projectiveReplacement kanQuillen_isCombinatorialModelCategory.{0} X).hom) := by
  let := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
  let := kanQuillenModelCategory.{0}
  have : toKanHomotopyCategory.{0}.IsLocalization (weakEquivalences SSet.{0}) := by
    change toKanHomotopyCategory.{0}.IsLocalization simplicialGeometricWeakEquivalences
    infer_instance
  let X : SimplexCategoryᵒᵖ ⥤ SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Δ[1]
  have : IsCofibrant (Δ[1] : SSet.{0}) := by
    rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
    exact inferInstance
  have hReedy : IsReedyCofibrant X := isReedyCofibrant_const Δ[1]
  exact ⟨hReedy,
    isIso_gamma toKanHomotopyCategory.{0} kanQuillen_isCombinatorialModelCategory.{0}
      ssetTensorCotensor.{0} ssetTensorCotensor_isModelCompatible.{0} X hReedy,
    gamma_fac toKanHomotopyCategory.{0} kanQuillen_isCombinatorialModelCategory.{0}
      ssetTensorCotensor.{0} ssetTensorCotensor_isModelCompatible.{0} X⟩

/-- Non-constant bisimplicial set `(Δ[1] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ`:
Reedy cofibrant, invertible `γ`, and compatible with HTT Example A.2.9.31
(`BisimplicialDiagonal.weightedGamma`) under `sset_realizationIso`. -/
example :
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    letI := kanQuillenModelCategory.{0}
    haveI : toKanHomotopyCategory.{0}.IsLocalization (weakEquivalences SSet.{0}) := by
      change toKanHomotopyCategory.{0}.IsLocalization simplicialGeometricWeakEquivalences
      infer_instance
    let F : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
      (Δ[1] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ
    IsReedyCofibrant F ∧
      IsIso (gamma toKanHomotopyCategory.{0} kanQuillen_isCombinatorialModelCategory.{0}
        ssetTensorCotensor.{0} ssetTensorCotensor_isModelCompatible.{0} F) ∧
      (∃ e : homotopyColimit toKanHomotopyCategory.{0}
          kanQuillen_isCombinatorialModelCategory.{0} F ≅
          BisimplicialDiagonal.homotopyColimit F,
        e.hom ≫ BisimplicialDiagonal.weightedGamma F =
          gamma toKanHomotopyCategory.{0} kanQuillen_isCombinatorialModelCategory.{0}
            ssetTensorCotensor.{0} ssetTensorCotensor_isModelCompatible.{0} F ≫
            toKanHomotopyCategory.{0}.map (sset_realizationIso F).hom) := by
  let := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
  let := kanQuillenModelCategory.{0}
  have : toKanHomotopyCategory.{0}.IsLocalization (weakEquivalences SSet.{0}) := by
    change toKanHomotopyCategory.{0}.IsLocalization simplicialGeometricWeakEquivalences
    infer_instance
  let F : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
    (Δ[1] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ
  exact ⟨sset_isReedyCofibrant F, sset_isIso_gamma F, sset_exists_iso_weightedGamma F⟩

/-- The unconditional Reedy model structure on `SimplexCategoryᵒᵖ ⥤ SSet.{0}` identifies
`IsReedyCofibrant` with `IsCofibrant`, and `corollary_A_2_9_30` applies to `SSet.{0}` directly. -/
example (F : SimplexCategoryᵒᵖ ⥤ SSet.{0}) :
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    letI := kanQuillenModelCategory.{0}
    (letI := simplicialReedyModelCategory (A := SSet.{0}); IsCofibrant F) ∧
    (haveI : toKanHomotopyCategory.{0}.IsLocalization (weakEquivalences SSet.{0}) := by
      change toKanHomotopyCategory.{0}.IsLocalization simplicialGeometricWeakEquivalences
      infer_instance
     ∃ (T : SimplicialTensorCotensor (C := SSet.{0})) (hT : T.IsModelCompatible),
      IsIso (gamma toKanHomotopyCategory.{0} kanQuillen_isCombinatorialModelCategory.{0} T hT F)) := by
  let := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
  let := kanQuillenModelCategory.{0}
  refine ⟨(isReedyCofibrant_iff_isCofibrant F).1 (sset_isReedyCofibrant F), ?_⟩
  have : toKanHomotopyCategory.{0}.IsLocalization (weakEquivalences SSet.{0}) := by
    change toKanHomotopyCategory.{0}.IsLocalization simplicialGeometricWeakEquivalences
    infer_instance
  have := kanQuillen_isMonoidalModelCategory.{0}
  have hSimp : IsSimplicialModelCategory.{0} SSet.{0} :=
    (isEnrichedModelCategory_iff_isSimplicialModelCategory (C := SSet.{0})).1
      isEnrichedModelCategory_self
  obtain ⟨T, hT, hAll⟩ :=
    corollary_A_2_9_30 toKanHomotopyCategory.{0} kanQuillen_isCombinatorialModelCategory.{0} hSimp
  exact ⟨T, hT, (hAll F).2 (sset_isReedyCofibrant F)⟩

/-- Sharp negative witness: in the simplicial model category `SSet.{0}ᵒᵖ`, the simplicial object
`counterexampleCosimplicial.op` has contractible levels and projective cofibrant replacement
`counterexampleReplacement` with weak equivalence `α`, yet its realization is empty in `SSet.{0}`,
so `β` is not a weak equivalence, `γ` is not an isomorphism, and `counterexampleCosimplicial.op`
is not Reedy cofibrant. -/
example :
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    letI := kanQuillenModelCategory.{0}
    letI : HasColimitsOfSize.{0, 0} SSet.{0}ᵒᵖ :=
      hasColimitsOfSize_opposite_iff.2 (inferInstance : HasLimitsOfSize.{0, 0} SSet.{0})
    ssetOpTensorCotensor.IsModelCompatible ∧
      WeakEquivalence
        (realizationToColimit ssetOpTensorCotensor counterexampleReplacement.diagram) ∧
      IsEmpty ((realization ssetOpTensorCotensor counterexampleCosimplicial.op).unop.obj (op ⦋0⦌)) ∧
      ¬ WeakEquivalence (realizationMap ssetOpTensorCotensor counterexampleReplacement.hom) ∧
      ¬ IsIso (gammaOfReplacement (weakEquivalences SSet.{0}ᵒᵖ).Q ssetOpTensorCotensor
        counterexampleReplacement counterexample_weakEquivalence_alpha) ∧
      ¬ IsReedyCofibrant counterexampleCosimplicial.op :=
  ⟨ssetOpTensorCotensor_isModelCompatible,
   counterexample_weakEquivalence_alpha,
   isEmpty_realization_counterexample ssetOpTensorCotensor,
   counterexample_not_weakEquivalence_beta,
   counterexample_not_isIso_gamma,
   counterexample_not_isReedyCofibrant⟩

end
