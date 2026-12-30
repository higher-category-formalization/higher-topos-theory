module

import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChangeComplete
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# Examples and Negative Controls for HTT Remark 7.3.1.5 (`FilteredDiagonalBaseChangeComplete`)

This file exercises the exported theorems of
`HigherToposTheory.Chapter7.FilteredDiagonalBaseChangeComplete` on genuine ∞-topos objects in
`rTop.{0}`:

1. **Positive non-identity witness for the `rTop.{0}` base-change rectangle**:
   - On the non-identity geometric morphism `p := sierpinskiOpenInclusion.{0}`
     (`δ : spaces.{0} ⟶ Fun(Δ¹, spaces.{0})`) and the non-discrete filtered shape `J := Δ[1]`
     (`isFiltered_stdSimplex_one`), verifies:
     - `isCategoricalEquivalence_diagonal_comp_limit`,
     - `exists_strictLeftSquare`,
     - `areHomotopic_rightSquare`, and
     - `exists_filteredBaseChangeRectangle` (an actual rectangle `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{0}`
       whose outer square is unconditionally a pullback square in `rTop.{0}`, whose Cartesianness
       reduces to right-square pullback, and whose left square is left adjointable iff
       `p.pushforward` preserves `Δ[1]`-indexed colimits).
2. **Positive unconditional Cartesian rectangle at `J = Δ[0]`**:
   - Instantiates `isFiltered_stdSimplex_zero` and
     `exists_cartesianFilteredBaseChangeRectangle_point` on `sierpinskiOpenInclusion.{0}`.
3. **Positive moving witness for `Finset P` cofinal replacement and `evalAtEmpty`**:
   - On the non-trivial directed poset `P = ℕ` and the non-discrete filtered quasicategory `Δ[1]`,
     instantiates `exists_cofinal_finset_of_directed`, `exists_cofinal_nerve_finset`,
     `isFiltered_ulift_nerve_finset`, `isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtEmpty`,
     and `areHomotopic_limitGeometricMorphism_evalAtEmpty`.
4. **Satisfiability witness for properness ⇒ colimit preservation**:
   - For the proper geometric morphism `identityGeometricMorphism isInfinityTopos_spaces.{0}`
     (`isProperGeometricMorphism_id`), proves unconditionally via
     `exists_cartesianFilteredBaseChangeRectangle_point` that its pushforward preserves
     `Δ[0]`-indexed colimits, and checks the signature of
     `preservesColimitsOfShape_of_isProper_of_isPullbackSquare_rightSquare` at `J = Δ[0]`
     given an explicit right-square pullback witness `hRightPB`.
5. **Unconditional native negative control in `rTop.{0}` (Martini–Wolf Warning 3.1.3)**:
   - On `sierpinskiOpenInclusion.{0}`, instantiates
     `isQuasicategoryLeftAdjoint_evalAtOne_diagonalFunctor`,
     `preservesSmallColimits_sierpinskiOpenInclusion`,
     `isKappaContinuousOfSize_sierpinskiOpenInclusion`,
     `not_isProperGeometricMorphism_sierpinskiOpenInclusion`, and
     `exists_preservesSmallColimits_not_isProperGeometricMorphism`, proving unconditionally that
     preserving all small colimits (in particular all small filtered colimits) does **not** imply
     `IsProperGeometricMorphism`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.FilteredDiagonalBaseChange
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.FilteredDiagonalBaseChangeComplete
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open scoped Simplicial

namespace FilteredDiagonalBaseChangeCompleteExamples

noncomputable section

/-! ### Part 1: Positive non-identity witness for the `rTop.{0}` base-change rectangle -/

/-- Positive witness: `Δ[1]` is filtered (`isFiltered_stdSimplex_one`), and on `spaces.{0}` the
composite `δ ≫ δ_*` for `J = Δ[1]` is a categorical equivalence. -/
example :
    haveI : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun _ ↦ inferInstance
    SSet.categoricalEquivalences
      ((diagonalGeometricMorphism isInfinityTopos_spaces.{0} (Δ[1] : SSet.{1})
          isFiltered_stdSimplex_one.{0}).pushforward ≫
        (limitGeometricMorphism isInfinityTopos_spaces.{0} (Δ[1] : SSet.{1})).pushforward) :=
  let : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun _ ↦ inferInstance
  isCategoricalEquivalence_diagonal_comp_limit isInfinityTopos_spaces.{0} (Δ[1] : SSet.{1})
    isFiltered_stdSimplex_one.{0}

/-- Positive witness: on the non-identity geometric morphism `p := sierpinskiOpenInclusion.{0}`
and non-discrete filtered shape `J := Δ[1]`, `exists_filteredBaseChangeRectangle` constructs an
actual commuting rectangle `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{0}` whose outer square is unconditionally a
pullback in `rTop.{0}`, whose Cartesianness is equivalent to right-square pullback, and whose left
square is left adjointable iff `p.pushforward` preserves `Δ[1]`-indexed colimits. -/
example :
    haveI : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun _ ↦ inferInstance
    let p := sierpinskiOpenInclusion.{0}
    ∃ R : (Δ[2] : SSet.{2}) ⊗ Δ[1] ⟶ rTop.{0},
      IsPullbackSquare (outerSquareInclusion ≫ R) ∧
      (IsCartesianRectangle R ↔ IsPullbackSquare (rightSquareInclusion ≫ R)) ∧
      (IsLeftAdjointableToposSquare (leftSquareInclusion ≫ R) ↔
        let : spaces.{0}.Quasicategory := p.sourceTopos.quasicategory
        let : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}).Quasicategory := p.targetTopos.quasicategory
        PreservesColimitsOfShape (Δ[1] : SSet.{1}) p.pushforward) := by
  let : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun _ ↦ inferInstance
  obtain ⟨R, -, -, -, -, -, -, -, hOuterPB, hCartIff, hAdjIff⟩ :=
    exists_filteredBaseChangeRectangle sierpinskiOpenInclusion.{0} (Δ[1] : SSet.{1})
      isFiltered_stdSimplex_one.{0}
  exact ⟨R, hOuterPB, hCartIff, hAdjIff⟩

/-- Positive witness: `exists_strictLeftSquare` and `areHomotopic_rightSquare` on
`sierpinskiOpenInclusion.{0}` and `J = Δ[1]`. -/
example :
    haveI : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun _ ↦ inferInstance
    let p := sierpinskiOpenInclusion.{0}
    (∃ σL : (Δ[1] : SSet.{2}) ⊗ Δ[1] ⟶ rTop.{0},
      squareLeftEdge σL = geometricMorphismEdge p ∧
      (IsLeftAdjointableToposSquare σL ↔
        let : spaces.{0}.Quasicategory := p.sourceTopos.quasicategory
        let : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}).Quasicategory := p.targetTopos.quasicategory
        PreservesColimitsOfShape (Δ[1] : SSet.{1}) p.pushforward)) ∧
    (let : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}).Quasicategory := p.targetTopos.quasicategory
     AreHomotopic
       ((limitGeometricMorphism p.sourceTopos (Δ[1] : SSet.{1})).pushforward ≫ p.pushforward)
       ((functorGeometricMorphism p (Δ[1] : SSet.{1})).pushforward ≫
         (limitGeometricMorphism p.targetTopos (Δ[1] : SSet.{1})).pushforward)) := by
  let : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun _ ↦ inferInstance
  obtain ⟨σL, -, -, hLL, -, hAdj⟩ :=
    exists_strictLeftSquare sierpinskiOpenInclusion.{0} (Δ[1] : SSet.{1})
      isFiltered_stdSimplex_one.{0}
  exact ⟨⟨σL, hLL, hAdj⟩, areHomotopic_rightSquare sierpinskiOpenInclusion.{0} (Δ[1] : SSet.{1})⟩

/-! ### Part 2: Positive unconditional Cartesian rectangle at `J = Δ[0]` -/

/-- Positive witness: `Δ[0]` is filtered (`isFiltered_stdSimplex_zero`), and on the non-identity
geometric morphism `sierpinskiOpenInclusion.{0}`, `exists_cartesianFilteredBaseChangeRectangle_point`
produces an unconditional Cartesian rectangle in `rTop.{0}`. -/
example :
    IsFiltered (Δ[0] : SSet.{1}) ∧
    ∃ R : (Δ[2] : SSet.{2}) ⊗ Δ[1] ⟶ rTop.{0},
      IsCartesianRectangle R ∧
      rectangleRightEdge R = geometricMorphismEdge sierpinskiOpenInclusion.{0} := by
  obtain ⟨R, hCart, hRR, -⟩ :=
    exists_cartesianFilteredBaseChangeRectangle_point sierpinskiOpenInclusion.{0}
  exact ⟨isFiltered_stdSimplex_zero.{1}, R, hCart, hRR⟩

/-! ### Part 3: Positive moving witness for `Finset P` cofinal replacement and `evalAtEmpty` -/

/-- Positive moving witness on the directed poset `ℕ`: there is a cofinal order homomorphism
`Finset ℕ →o ℕ`, `ulift (nerve (Finset ℕ))` is filtered, `diagonalFunctor` is left adjoint to
evaluation at `∅`, and `limitGeometricMorphism` on `spaces.{0}` is homotopic to evaluation at
`∅`. -/
example :
    (∃ b : Finset ℕ →o ℕ, IsCofinal (nerveMap b.monotone.functor)) ∧
    IsFiltered ((SSet.uliftFunctor.{1, 0}).obj (nerve (Finset ℕ))) ∧
    (let : spaces.{0}.Quasicategory := isInfinityTopos_spaces.{0}.quasicategory
     IsQuasicategoryLeftAdjoint
       (diagonalFunctor ((SSet.uliftFunctor.{1, 0}).obj (nerve (Finset ℕ))) spaces.{0})
       (evalAtVertex (ULift.up (nerveVertex (∅ : Finset ℕ))) spaces.{0})) ∧
    (let : spaces.{0}.Quasicategory := isInfinityTopos_spaces.{0}.quasicategory
     let J := (SSet.uliftFunctor.{1, 0}).obj (nerve (Finset ℕ))
     let : FunctorToTypes.Small.{0} J := fun _ ↦ small_of_injective ULift.down_injective
     let : J.Quasicategory :=
       (LeanFormalizations.Quasicategories.quasicategory_ulift_iff (nerve (Finset ℕ))).2
         inferInstance
     AreHomotopic (limitGeometricMorphism isInfinityTopos_spaces.{0} J).pushforward
       (evalAtVertex (ULift.up (nerveVertex (∅ : Finset ℕ))) spaces.{0})) := by
  let : spaces.{0}.Quasicategory := isInfinityTopos_spaces.{0}.quasicategory
  exact ⟨exists_cofinal_finset_of_directed ℕ,
    isFiltered_ulift_nerve_finset ℕ,
    isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtEmpty ℕ spaces.{0},
    areHomotopic_limitGeometricMorphism_evalAtEmpty isInfinityTopos_spaces.{0} ℕ⟩

/-- Positive witness: the filtered quasicategory `Δ[1]` admits a cofinal functor from
`ulift (nerve (Finset P))` for a `0`-small nonempty directed poset `P`. -/
example :
    ∃ (P : Type 0) (_ : PartialOrder P) (_ : IsDirectedOrder P) (_ : Nonempty P)
      (f : (SSet.uliftFunctor.{1, 0}).obj (nerve (Finset P)) ⟶ (Δ[1] : SSet.{1})),
      IsCofinal f :=
  let : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun _ ↦ inferInstance
  exists_cofinal_nerve_finset isFiltered_stdSimplex_one.{0}

/-! ### Part 4: Satisfiability witness for properness ⇒ colimit preservation -/

/-- Satisfiability witness: `identityGeometricMorphism isInfinityTopos_spaces.{0}` is proper
(`isProperGeometricMorphism_id`), and combining `isProperGeometricMorphism_id` with
`exists_cartesianFilteredBaseChangeRectangle_point` proves unconditionally that its pushforward
preserves `Δ[0]`-indexed colimits. -/
example :
    let p := identityGeometricMorphism isInfinityTopos_spaces.{0}
    let : spaces.{0}.Quasicategory := p.sourceTopos.quasicategory
    IsProperGeometricMorphism p ∧
      PreservesColimitsOfShape (Δ[0] : SSet.{1}) p.pushforward := by
  let p := identityGeometricMorphism isInfinityTopos_spaces.{0}
  let : spaces.{0}.Quasicategory := p.sourceTopos.quasicategory
  have hp : IsProperGeometricMorphism p := isProperGeometricMorphism_id isInfinityTopos_spaces.{0}
  obtain ⟨R, hCart, hRR, hAdjIff⟩ := exists_cartesianFilteredBaseChangeRectangle_point p
  exact ⟨hp, hAdjIff.1 (hp R hCart hRR)⟩

/-- Signature and satisfiability check for
`preservesColimitsOfShape_of_isProper_of_isPullbackSquare_rightSquare`: on the proper geometric
morphism `p = identityGeometricMorphism isInfinityTopos_spaces.{0}` and `J = Δ[0]`, supplying a
right-square pullback witness `hRightPB` yields `PreservesColimitsOfShape Δ[0] p.pushforward`. -/
example
    (hRightPB :
      haveI : FunctorToTypes.Small.{0} (Δ[0] : SSet.{1}) := fun _ ↦ inferInstance
      let p := identityGeometricMorphism isInfinityTopos_spaces.{0}
      ∀ R : (Δ[2] : SSet.{2}) ⊗ Δ[1] ⟶ rTop.{0},
        squareTopEdge (rightSquareInclusion ≫ R) =
          geometricMorphismEdge (limitGeometricMorphism p.sourceTopos (Δ[0] : SSet.{1})) →
        squareBottomEdge (rightSquareInclusion ≫ R) =
          geometricMorphismEdge (limitGeometricMorphism p.targetTopos (Δ[0] : SSet.{1})) →
        squareLeftEdge (rightSquareInclusion ≫ R) =
          geometricMorphismEdge (functorGeometricMorphism p (Δ[0] : SSet.{1})) →
        rectangleRightEdge R = geometricMorphismEdge p →
        IsPullbackSquare (rightSquareInclusion ≫ R)) :
    let p := identityGeometricMorphism isInfinityTopos_spaces.{0}
    let : spaces.{0}.Quasicategory := p.sourceTopos.quasicategory
    PreservesColimitsOfShape (Δ[0] : SSet.{1}) p.pushforward :=
  let : FunctorToTypes.Small.{0} (Δ[0] : SSet.{1}) := fun _ ↦ inferInstance
  preservesColimitsOfShape_of_isProper_of_isPullbackSquare_rightSquare
    (identityGeometricMorphism isInfinityTopos_spaces.{0})
    (isProperGeometricMorphism_id isInfinityTopos_spaces.{0})
    (Δ[0] : SSet.{1}) isFiltered_stdSimplex_zero.{1} hRightPB

/-! ### Part 5: Unconditional native negative control in `rTop.{0}` -/

/-- Negative control (Martini–Wolf, arXiv:2311.08051v3, Warning 3.1.3): the Sierpiński open
inclusion `j_* := sierpinskiOpenInclusion.{0} : spaces.{0} ⟶ Fun(Δ¹, spaces.{0})` has `eval_1` as
its left adjoint (`isQuasicategoryLeftAdjoint_evalAtOne_diagonalFunctor`), preserves all `0`-small
colimits (`preservesSmallColimits_sierpinskiOpenInclusion`), is `ω`-continuous
(`isKappaContinuousOfSize_sierpinskiOpenInclusion`), yet is **not** proper in the sense of HTT
Definition 7.3.1.4 (`not_isProperGeometricMorphism_sierpinskiOpenInclusion`). -/
example :
    (let : spaces.{0}.Quasicategory := isInfinityTopos_spaces.{0}.quasicategory
     IsQuasicategoryLeftAdjoint
       (evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) spaces.{0})
       (diagonalFunctor (Δ[1] : SSet.{1}) spaces.{0})) ∧
    PreservesSmallColimits.{0} sierpinskiOpenInclusion.{0}.pushforward ∧
    IsKappaContinuousOfSize sierpinskiOpenInclusion.{0}.pushforward Cardinal.aleph0.{0} ∧
    ¬ IsProperGeometricMorphism sierpinskiOpenInclusion.{0} :=
  let : spaces.{0}.Quasicategory := isInfinityTopos_spaces.{0}.quasicategory
  ⟨isQuasicategoryLeftAdjoint_evalAtOne_diagonalFunctor spaces.{0},
    preservesSmallColimits_sierpinskiOpenInclusion.{0},
    isKappaContinuousOfSize_sierpinskiOpenInclusion.{0},
    not_isProperGeometricMorphism_sierpinskiOpenInclusion.{0}⟩

/-- Existential negative control summary (`exists_preservesSmallColimits_not_isProperGeometricMorphism`):
ordinary preservation of all small colimits (hence all small filtered colimits) does not imply
properness in `rTop.{0}`. -/
example :
    ∃ (X Y : SSet.{1}) (p : GeometricMorphism.{0, 1} X Y),
      PreservesSmallColimits.{0} p.pushforward ∧
      IsKappaContinuousOfSize p.pushforward Cardinal.aleph0.{0} ∧
      ¬ IsProperGeometricMorphism p :=
  exists_preservesSmallColimits_not_isProperGeometricMorphism.{0}

end

end FilteredDiagonalBaseChangeCompleteExamples
