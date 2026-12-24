module

import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
import HigherToposTheory.Chapter3.FlatMarkingCartesianEquivalence
import HigherToposTheory.Chapter3.SharpGeometricEquivalences
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

/-!
# Marked simplicial sets as an excellent model category

Positive and negative witnesses for
[HTT Example A.3.2.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=882),
April 9, 2017, printed p. 864:

* `sharp` preserves binary Cartesian products on `Δ[1] ⊗ Δ[1]` via `sharpMonoidal`.
* `sharp` sends the boundary inclusion `∂Δ[1] ↪ Δ[1]` to a marked cofibration in
  `absoluteCartesianModelCategory`.
* The interval collapse `Δ[1] ⟶ Δ[0]` is a Kan weak equivalence whose sharp image
  `(Δ[1])♯ ⟶ (Δ[0])♯` is a Cartesian weak equivalence, whereas its flat image
  `(Δ[1])♭ ⟶ (Δ[0])♭` is not a Cartesian weak equivalence.
* `(Δ[1])♯` is not fibrant in `absoluteCartesianModelCategory`, so the enriched walking arrow
  `walkingArrow (Δ[1])♯` is not fibrant in the resulting enriched model structure
  `isExcellentModelCategory_markedCartesian.enrichedModel`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty SSet
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.MarkedSSet
  HigherToposTheory.MarkedCartesianExcellentModel
open scoped Simplicial

namespace MarkedCartesianExcellentModelExamples

attribute [local instance] enrichedCategory

/-- Positive witness: `sharp` preserves the Cartesian product `Δ[1] ⊗ Δ[1]` via `sharpMonoidal`,
with the underlying simplicial comparison map equal to the identity. -/
noncomputable example :
    letI := sharpMonoidal.{0}
    ∃ e : sharp.obj ((Δ[1] : SSet.{0}) ⊗ Δ[1]) ≅ sharp.obj Δ[1] ⊗ sharp.obj Δ[1],
      e.hom.hom = 𝟙 ((Δ[1] : SSet.{0}) ⊗ Δ[1]) := by
  let := sharpMonoidal.{0}
  refine ⟨(Functor.Monoidal.μIso sharp (Δ[1] : SSet.{0}) Δ[1]).symm, ?_⟩
  change (Functor.OplaxMonoidal.δ sharp (Δ[1] : SSet.{0}) Δ[1]).hom = 𝟙 _
  apply CartesianMonoidalCategory.hom_ext
  · have h := congrArg MarkedSSet.Hom.hom (Functor.OplaxMonoidal.δ_fst sharp (Δ[1] : SSet.{0}) Δ[1])
    exact h.trans (Category.id_comp _).symm
  · have h := congrArg MarkedSSet.Hom.hom (Functor.OplaxMonoidal.δ_snd sharp (Δ[1] : SSet.{0}) Δ[1])
    exact h.trans (Category.id_comp _).symm

/-- Positive witness: `sharp` sends the boundary inclusion `∂Δ[1] ↪ Δ[1]` to a cofibration
in the absolute Cartesian model structure on `MarkedSSet.{0}`. -/
example :
    letI := absoluteCartesianModelCategory.{0}
    Cofibration (sharp.map (SSet.boundary 1).ι) := by
  let := absoluteCartesianModelCategory.{0}
  let := kanQuillenModelCategory.{0}
  have hQ := sharpCoreAdjunction_isQuillenAdjunction.{0}
    absoluteCartesianModelCategory_cofibrations
    absoluteCartesianModelCategory_weakEquivalences
  have hMono : HomotopicalAlgebra.cofibrations SSet.{0} (SSet.boundary 1).ι := by
    rw [SSet.modelCategoryQuillen.cofibrations_eq]
    exact monomorphisms.infer_property _
  exact (cofibration_iff _).2 (hQ.map_cofibration _ hMono)

/-- Positive witness: the interval collapse `Δ[1] ⟶ Δ[0]` is a Kan weak equivalence and its
sharp marking `(Δ[1])♯ ⟶ (Δ[0])♯` is a Cartesian weak equivalence in
`absoluteCartesianModelCategory.{0}`. -/
example :
    let f : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]
    (letI := kanQuillenModelCategory.{0}; WeakEquivalence f) ∧
      (letI := absoluteCartesianModelCategory.{0}; WeakEquivalence (sharp.map f)) := by
  let f : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]
  have hKan : simplicialGeometricWeakEquivalences f :=
    simplicialGeometricWeakEquivalences_stdSimplex f
  refine ⟨(letI := kanQuillenModelCategory.{0}; (weakEquivalence_iff f).2 hKan), ?_⟩
  let := absoluteCartesianModelCategory.{0}
  rw [weakEquivalence_iff, absoluteCartesianModelCategory_weakEquivalences]
  exact absoluteCartesianEquivalences_sharpMap_of_geometricWeakEquivalence hKan

/-- Negative witness: for the same Kan weak equivalence `Δ[1] ⟶ Δ[0]`, the minimal marking
`(Δ[1])♭ ⟶ (Δ[0])♭` is not a Cartesian weak equivalence in `absoluteCartesianModelCategory.{0}`,
distinguishing `Δ[1]♭` from `Δ[1]♯`. -/
example :
    let f : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]
    (letI := kanQuillenModelCategory.{0}; WeakEquivalence f) ∧
      (letI := absoluteCartesianModelCategory.{0}; ¬ WeakEquivalence (flat.map f)) := by
  let f : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]
  refine ⟨(letI := kanQuillenModelCategory.{0};
      (weakEquivalence_iff f).2 (simplicialGeometricWeakEquivalences_stdSimplex f)), ?_⟩
  let := absoluteCartesianModelCategory.{0}
  intro hw
  have hAbs : absoluteCartesianEquivalences (flat.map f) :=
    absoluteCartesianModelCategory_weakEquivalences ▸ (weakEquivalence_iff _).1 hw
  have hFlat : IsCartesianEquivalence (flatOverPointMap f) := by
    have hEq : overPointFunctor.map (flat.map f) = flatOverPointMap f := Over.OverMorphism.ext rfl
    exact hEq ▸ hAbs
  exact SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint
    ((isCartesianEquivalence_flatOverPointMap_iff f).1 hFlat)

private theorem sharpInterval_not_fibrant :
    letI := absoluteCartesianModelCategory.{0}
    ¬ IsFibrant (sharp.obj (Δ[1] : SSet.{0})) := by
  let := absoluteCartesianModelCategory.{0}
  intro hFib
  let := kanQuillenModelCategory.{0}
  have hQ := sharpCoreAdjunction_isQuillenAdjunction.{0}
    absoluteCartesianModelCategory_cofibrations
    absoluteCartesianModelCategory_weakEquivalences
  -- The right Quillen functor `markedCoreFunctor` preserves fibrant objects.
  have hCoreFib : IsFibrant (markedCoreFunctor.obj (sharp.obj (Δ[1] : SSet.{0}))) := by
    rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp]
    intro A B i hi
    have hSharp : trivialCofibrations MarkedSSet.{0} (sharp.map i) :=
      hQ.map_trivialCofibration i hi
    have hTerm : (trivialCofibrations MarkedSSet.{0}).rlp
        (terminal.from (sharp.obj (Δ[1] : SSet.{0}))) := by
      rw [trivialCofibrations_rlp]
      exact mem_fibrations _
    let : HasLiftingProperty (sharp.map i) (terminal.from (sharp.obj (Δ[1] : SSet.{0}))) :=
      hTerm _ hSharp
    have hL : HasLiftingProperty i
        (markedCoreFunctor.map (terminal.from (sharp.obj (Δ[1] : SSet.{0})))) :=
      (sharpCoreAdjunction.hasLiftingProperty_iff i _).1 inferInstance
    let : PreservesLimits markedCoreFunctor.{0} :=
      sharpCoreAdjunction.rightAdjoint_preservesLimits
    let tIso : markedCoreFunctor.obj (⊤_ MarkedSSet.{0}) ≅ (⊤_ SSet.{0}) :=
      (terminalIsTerminal.isTerminalObj markedCoreFunctor _).uniqueUpToIso terminalIsTerminal
    let arrIso : Arrow.mk (markedCoreFunctor.map (terminal.from (sharp.obj (Δ[1] : SSet.{0})))) ≅
        Arrow.mk (terminal.from (markedCoreFunctor.obj (sharp.obj (Δ[1] : SSet.{0})))) :=
      Arrow.isoMk (Iso.refl _) tIso (terminalIsTerminal.hom_ext _ _)
    exact (HasLiftingProperty.iff_of_arrow_iso_right i arrIso).1 hL
  -- Every edge of `(Δ[1])♯` is marked, so `markedCore (Δ[1])♯ ≅ Δ[1]`.
  have hTop : markedCore (sharp.obj (Δ[1] : SSet.{0})) = ⊤ := by
    ext n s
    simp only [Subfunctor.top_obj, Set.mem_univ, iff_true]
    intro e
    trivial
  have e : (markedCoreFunctor.obj (sharp.obj (Δ[1] : SSet.{0}))) ≅ (Δ[1] : SSet.{0}) :=
    Subcomplex.eqToIso hTop ≪≫ Subcomplex.topIso _
  have hDeltaFib : IsFibrant (Δ[1] : SSet.{0}) := by
    rw [isFibrant_iff, fibration_iff]
    let arrIso : Arrow.mk (terminal.from (markedCoreFunctor.obj (sharp.obj (Δ[1] : SSet.{0})))) ≅
        Arrow.mk (terminal.from (Δ[1] : SSet.{0})) :=
      Arrow.isoMk e (Iso.refl _) (terminalIsTerminal.hom_ext _ _)
    exact ((fibrations SSet.{0}).arrow_mk_iso_iff arrIso).1
      ((fibration_iff _).1 ((isFibrant_iff _).1 hCoreFib))
  exact not_kanComplex_stdSimplex_one hDeltaFib

/-- Negative witness in the enriched model structure of HTT A.3.2.4 + A.3.2.22:
`walkingArrow (Δ[1])♯` is not fibrant in `isExcellentModelCategory_markedCartesian.enrichedModel`
because its mapping object `(Δ[1])♯` is not Cartesian fibrant. -/
example :
    letI := absoluteCartesianModelCategory.{0}
    letI := isMonoidal_weakEquivalences_markedCartesian.{0}
      absoluteCartesianModelCategory_cofibrations
      absoluteCartesianModelCategory_weakEquivalences
    letI := isExcellentModelCategory_markedCartesian.{0}.enrichedModel
    ¬ IsFibrant (walkingArrow (sharp.obj (Δ[1] : SSet.{0}))) := by
  let := absoluteCartesianModelCategory.{0}
  let := isMonoidal_weakEquivalences_markedCartesian.{0}
    absoluteCartesianModelCategory_cofibrations
    absoluteCartesianModelCategory_weakEquivalences
  intro h
  exact sharpInterval_not_fibrant
    (isExcellentModelCategory_markedCartesian.{0}.isLocallyFibrant_of_isFibrant _ h
      WalkingArrow.Obj.source WalkingArrow.Obj.target)

end MarkedCartesianExcellentModelExamples
