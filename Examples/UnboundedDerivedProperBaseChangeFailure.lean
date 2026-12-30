import HigherToposTheory.Chapter6.UnboundedDerivedProperBaseChangeFailure

/-!
# Examples: Failure of proper base change in the unbounded derived category of abelian sheaves

Narrow-import witnesses exercising
`HigherToposTheory.Chapter6.UnboundedDerivedProperBaseChangeFailure` (toward HTT Remark 6.5.4.3)
at a symbolic universe `u`, using Mathlib's `HasDerivedCategory.standard` instances:

1. **Proper base change square witness**: the Cartesian square
   `SeqSpace ↪ TotalSpace ⟶ IntervalSpace ↩ PointSpace` (`isPullback_square`,
   `isProperMap_projMap`, `isProperMap_fiberProj`, `isClosedEmbedding_zeroIncl`,
   `isClosedEmbedding_fiberIncl`).
2. **Unconditional K-injective failure witness** (no global right adjoint assumed): on
   `counterexampleComplex`, `isZero_derivedPullback_fiberIncl_counterexampleComplex`,
   `not_isZero_derivedPullback_zeroIncl_pushforward_counterexampleComplex`, and
   `isEmpty_iso_derivedPullback_zeroIncl_pushforward_zero`.
3. **Universal global-adjoint failure witness**: for any global right adjoints `π^* ⊣ Rπ` and
   `π'^* ⊣ Rπ'`, `not_isIso_derivedBaseChangeMate`,
   `not_isIso_derivedBaseChangeMate_app_counterexampleComplex`, and
   `isEmpty_iso_derivedBaseChange_sides`.
4. **Moving bounded-below positive contrasts on the same proper square**:
   - Individual stages `shiftedStageComplex m` for varying `m : ℕ`
     (`isIso_derivedBaseChangeMate_shiftedStage m`).
   - Nonzero degree-`0` skyscraper complexes `fiberSkyscraper s baseInjGrp` at two distinct points
     `allLeft ≠ allRight` of `ThreePointSpace.Sequences`
     (`iso_derivedBaseChange_sides_fiberSkyscraper` and
     `not_isZero_single_pointSkyscraper baseInjGrp not_isZero_baseInjGrp`).
-/

open CategoryTheory CategoryTheory.Limits Topology
open scoped ZeroObject
open HigherToposTheory HigherToposTheory.UnboundedDerivedProperBaseChange

namespace UnboundedDerivedProperBaseChangeExamples

attribute [local instance] Classical.propDecidable

universe u

section SquareAndUnconditionalWitness

/-- The proper base change Cartesian square `S^ℕ × {0} ↪ S^ℕ × [0, 1] ⟶ [0, 1] ↩ {0}`
satisfies all topological hypotheses (proper projections, closed inclusions, pullback). -/
example :
    IsPullback fiberIncl.{u} fiberProj.{u} projMap.{u} zeroIncl.{u} ∧
      IsProperMap projMap.{u} ∧
      IsProperMap fiberProj.{u} ∧
      IsClosedEmbedding zeroIncl.{u} ∧
      IsClosedEmbedding fiberIncl.{u} :=
  ⟨isPullback_square, isProperMap_projMap, isProperMap_fiberProj,
    isClosedEmbedding_zeroIncl, isClosedEmbedding_fiberIncl⟩

/-- Unconditional K-injective failure of proper base change at symbolic universe `u` using
`HasDerivedCategory.standard`: the fiber pullback `ψ'^* Q(I)` is zero, while the stalk
pullback `ψ^* Q(π_* I)` is nonzero and not isomorphic to `0` in `D(Shv_Ab(*))`. -/
example :
    letI := HasDerivedCategory.standard (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})
    letI := HasDerivedCategory.standard (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})
    letI := HasDerivedCategory.standard (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})
    letI := HasDerivedCategory.standard (PointSpace.{u}.Sheaf AddCommGrpCat.{u})
    counterexampleComplex.{u}.IsKInjective ∧
      IsZero ((derivedPullback fiberIncl.{u}).obj
        (DerivedCategory.Q.obj counterexampleComplex.{u})) ∧
      ¬ IsZero ((derivedPullback zeroIncl.{u}).obj
        (DerivedCategory.Q.obj
          (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
            (.up ℤ)).obj counterexampleComplex.{u}))) ∧
      IsEmpty ((derivedPullback zeroIncl.{u}).obj
        (DerivedCategory.Q.obj
          (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} projMap.{u}).mapHomologicalComplex
            (.up ℤ)).obj counterexampleComplex.{u})) ≅ 0) := by
  let _ := HasDerivedCategory.standard (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard (PointSpace.{u}.Sheaf AddCommGrpCat.{u})
  exact ⟨instIsKInjective_counterexampleComplex,
    isZero_derivedPullback_fiberIncl_counterexampleComplex,
    not_isZero_derivedPullback_zeroIncl_pushforward_counterexampleComplex,
    isEmpty_iso_derivedPullback_zeroIncl_pushforward_zero⟩

/-- Non-vanishing of the augmentation on `stageCocycle m` for moving `m : ℕ` (e.g. `m = 0, 1, 2`). -/
example (m : ℕ) : stageAug.{u} m (stageCocycle.{u} m) ≠ 0 := by
  rw [stageAug_stageCocycle]
  exact baseNonzeroElem_ne_zero

end SquareAndUnconditionalWitness

section GlobalAdjointsAndPositiveContrasts

/-- For any global derived pushforward adjunctions `π^* ⊣ Rπ` and `π'^* ⊣ Rπ'`, proper base
change fails on the unbounded K-injective complex `counterexampleComplex`, yet holds on every
individual bounded-below stage `shiftedStageComplex m`. -/
example
    [HasDerivedCategory (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory (PointSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (SeqSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (PointSpace.{u}.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback projMap.{u} ⊣ Rπ)
    (adjπ' : derivedPullback fiberProj.{u} ⊣ Rπ')
    (m : ℕ) :
    ¬ IsIso (derivedBaseChangeMate square_comm adjπ adjπ') ∧
      ¬ IsIso ((derivedBaseChangeMate square_comm adjπ adjπ').app
        (DerivedCategory.Q.obj counterexampleComplex.{u})) ∧
      IsEmpty ((derivedPullback zeroIncl.{u}).obj
          (Rπ.obj (DerivedCategory.Q.obj counterexampleComplex.{u})) ≅
        Rπ'.obj ((derivedPullback fiberIncl.{u}).obj
          (DerivedCategory.Q.obj counterexampleComplex.{u}))) ∧
      IsIso ((derivedBaseChangeMate square_comm adjπ adjπ').app
        (DerivedCategory.Q.obj (shiftedStageComplex.{u} m))) :=
  ⟨not_isIso_derivedBaseChangeMate adjπ adjπ',
    not_isIso_derivedBaseChangeMate_app_counterexampleComplex adjπ adjπ',
    isEmpty_iso_derivedBaseChange_sides adjπ adjπ',
    isIso_derivedBaseChangeMate_shiftedStage m adjπ adjπ'⟩

/-- Two distinct points of `ThreePointSpace.Sequences`. -/
def allLeft : ThreePointSpace.Sequences.{u} := fun _ ↦ ThreePointSpace.left
def allRight : ThreePointSpace.Sequences.{u} := fun _ ↦ ThreePointSpace.right

example : allLeft.{u} ≠ allRight.{u} := by
  intro h
  have h0 := congrFun h 0
  cases h0

/-- Moving nonzero bounded-below positive contrast on the same proper square: at both distinct
points `allLeft` and `allRight` (and any `s : ThreePointSpace.Sequences`), the two sides of
proper base change on `fiberSkyscraper s baseInjGrp` are isomorphic and nonzero in `D(Shv_Ab(*))`. -/
noncomputable example
    [HasDerivedCategory (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory (PointSpace.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (TotalSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (SeqSpace.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (PointSpace.{u}.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback projMap.{u} ⊣ Rπ)
    (adjπ' : derivedPullback fiberProj.{u} ⊣ Rπ') :
    ((derivedPullback zeroIncl.{u}).obj
        (Rπ.obj (DerivedCategory.Q.obj (fiberSkyscraper.{u} allLeft baseInjGrp.{u}))) ≅
      Rπ'.obj ((derivedPullback fiberIncl.{u}).obj
        (DerivedCategory.Q.obj (fiberSkyscraper.{u} allLeft baseInjGrp.{u})))) ×
    ((derivedPullback zeroIncl.{u}).obj
        (Rπ.obj (DerivedCategory.Q.obj (fiberSkyscraper.{u} allRight baseInjGrp.{u}))) ≅
      Rπ'.obj ((derivedPullback fiberIncl.{u}).obj
        (DerivedCategory.Q.obj (fiberSkyscraper.{u} allRight baseInjGrp.{u})))) :=
  (iso_derivedBaseChange_sides_fiberSkyscraper allLeft baseInjGrp.{u} adjπ adjπ',
   iso_derivedBaseChange_sides_fiberSkyscraper allRight baseInjGrp.{u} adjπ adjπ')

/-- Non-vanishing of the common degree-`0` skyscraper object on `*` for `baseInjGrp`. -/
example :
    letI := HasDerivedCategory.standard (PointSpace.{u}.Sheaf AddCommGrpCat.{u})
    ¬ IsZero ((DerivedCategory.singleFunctor (PointSpace.{u}.Sheaf AddCommGrpCat.{u}) 0).obj
      (_root_.skyscraperSheaf (X := PointSpace.{u}) PUnit.unit baseInjGrp.{u})) := by
  let _ := HasDerivedCategory.standard (PointSpace.{u}.Sheaf AddCommGrpCat.{u})
  exact not_isZero_single_pointSkyscraper baseInjGrp.{u} not_isZero_baseInjGrp

end GlobalAdjointsAndPositiveContrasts

end UnboundedDerivedProperBaseChangeExamples
