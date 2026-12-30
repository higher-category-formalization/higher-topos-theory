import HigherToposTheory.Chapter6.HilbertCubeDerivedProperBaseChange

/-!
# Examples: Derived proper base change failure and bounded-below contrasts on `Q × [0, 1]`

Narrow-import witnesses exercising
`HigherToposTheory.Chapter6.HilbertCubeDerivedProperBaseChange` (toward HTT Remark 6.5.4.3,
partial):

1. **Compact Hausdorff Hilbert-cube proper base change square** at symbolic universe `u`:
   `HilbertCubeTop ↪ HilbertCubeTotal ⟶ IntervalTop ↩ HilbertCubePoint`, verifying
   `CompactSpace`, `T2Space`, `LocallyCompactSpace` on all four spaces together with
   `isPullback_hilbertCubeSquare`, `isProperMap_hilbertCubeProj`,
   `isProperMap_hilbertCubeFiberProj`, `isClosedEmbedding_hilbertCubeZeroIncl`, and
   `isClosedEmbedding_hilbertCubeFiberIncl`.
2. **Unconditional K-injective failure on compact Hausdorff `Q × [0, 1]`** (no global right
   adjoint assumed): `hilbertCubeCounterexampleComplex` is K-injective, agrees with
   `DerivedProperBaseChange.CubicalExchangeCounterexample.cubicalProductModel` under
   `HasDerivedCategory.standard`, has `IsZero` fiber pullback
   (`isZero_derivedPullback_hilbertCubeFiberIncl_counterexampleComplex`), nonzero stalk pullback
   at `0` (`not_isZero_derivedPullback_hilbertCubeZeroIncl_pushforward_counterexampleComplex`),
   and no isomorphism to `0`
   (`isEmpty_iso_hilbertCube_derivedPullback_zeroIncl_pushforward_zero`).
3. **Universal global-adjoint failure vs bounded-below individual stages on `Q × [0, 1]`**:
   - For arbitrary `[HasDerivedCategory]` instances and any global right adjoints `π^* ⊣ Rπ`,
     `π'^* ⊣ Rπ'`, proper base change fails on the unbounded product
     `hilbertCubeCounterexampleComplex` (`not_isIso_hilbertCube_derivedBaseChangeMate`,
     `not_isIso_hilbertCube_derivedBaseChangeMate_app`,
     `isEmpty_iso_hilbertCube_derivedBaseChange_sides`), yet holds on every individual
     bounded-below stage `hilbertCubeStageComplex n`
     (`isIso_hilbertCube_derivedBaseChangeMate_stage n`).
   - Under `HasDerivedCategory.standard`, `actualCubicalGlobalMate_failure` on the product
     `cubicalProductModel` contrasts directly with `isIso_cubicalGlobalMate_stage n` on every
     individual bounded-below stage `hilbertCubeStageComplex n`.
4. **Moving nonzero bounded-below positive contrast on compact Hausdorff `Q × [0, 1]`** at
   symbolic universe `u` and arbitrary `[HasDerivedCategory]`: at two distinct points
   `originCube ≠ cornerCube` of `HilbertCubeU.{u}`, the bounded-below K-injective skyscraper
   complex `hilbertCubeFiberSkyscraper q baseInjGrp` satisfies both
   `iso_hilbertCube_derivedBaseChange_sides_fiberSkyscraper` and the actual mate isomorphism
   `isIso_hilbertCube_derivedBaseChangeMate_fiberSkyscraper`, with nonzero common sides witnessed
   by `not_isZero_single_pointSkyscraper baseInjGrp not_isZero_baseInjGrp`.
-/

open CategoryTheory CategoryTheory.Limits Topology
open scoped ZeroObject unitInterval
open HigherToposTheory HigherToposTheory.UnboundedDerivedProperBaseChange
open HigherToposTheory.HilbertCubeDerivedProperBaseChange
open HigherToposTheory.DerivedProperBaseChange.CubicalExchangeCounterexample

namespace HilbertCubeDerivedProperBaseChangeExamples

attribute [local instance] Classical.propDecidable

universe u

section SquareAndUnconditionalWitness

/-- The compact Hausdorff Hilbert-cube proper base change square
`Q × {0} ↪ Q × [0, 1] ⟶ [0, 1] ↩ {0}` satisfies all topological and categorical hypotheses at
symbolic universe `u`. -/
example :
    CompactSpace HilbertCubeTop.{u} ∧ T2Space HilbertCubeTop.{u} ∧
      CompactSpace HilbertCubeTotal.{u} ∧ T2Space HilbertCubeTotal.{u} ∧
      CompactSpace IntervalTop.{u} ∧ T2Space IntervalTop.{u} ∧
      CompactSpace HilbertCubePoint.{u} ∧ T2Space HilbertCubePoint.{u} ∧
      IsPullback hilbertCubeFiberIncl.{u} hilbertCubeFiberProj.{u}
        hilbertCubeProj.{u} hilbertCubeZeroIncl.{u} ∧
      IsProperMap hilbertCubeProj.{u} ∧
      IsProperMap hilbertCubeFiberProj.{u} ∧
      IsClosedEmbedding hilbertCubeZeroIncl.{u} ∧
      IsClosedEmbedding hilbertCubeFiberIncl.{u} :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    isPullback_hilbertCubeSquare, isProperMap_hilbertCubeProj, isProperMap_hilbertCubeFiberProj,
    isClosedEmbedding_hilbertCubeZeroIncl, isClosedEmbedding_hilbertCubeFiberIncl⟩

/-- Unconditional K-injective failure on compact Hausdorff `Q × [0, 1]` (using
`HasDerivedCategory.standard`, assuming no global right adjoint), together with the definitional
identification with `cubicalProductModel`. -/
example :
    letI := HasDerivedCategory.standard (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})
    letI := HasDerivedCategory.standard (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})
    letI := HasDerivedCategory.standard (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})
    letI := HasDerivedCategory.standard (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})
    hilbertCubeCounterexampleComplex.IsKInjective ∧
      DerivedCategory.Q.obj hilbertCubeCounterexampleComplex = cubicalProductModel ∧
      IsZero ((derivedPullback hilbertCubeFiberIncl.{0}).obj
        (DerivedCategory.Q.obj hilbertCubeCounterexampleComplex)) ∧
      ¬ IsZero ((derivedPullback hilbertCubeZeroIncl.{0}).obj
        (DerivedCategory.Q.obj
          (((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
            hilbertCubeProj.{0}).mapHomologicalComplex (.up ℤ)).obj
            hilbertCubeCounterexampleComplex))) ∧
      IsEmpty ((derivedPullback hilbertCubeZeroIncl.{0}).obj
        (DerivedCategory.Q.obj
          (((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
            hilbertCubeProj.{0}).mapHomologicalComplex (.up ℤ)).obj
            hilbertCubeCounterexampleComplex)) ≅ 0) := by
  let := HasDerivedCategory.standard (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})
  let := HasDerivedCategory.standard (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})
  let := HasDerivedCategory.standard (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})
  let := HasDerivedCategory.standard (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})
  exact ⟨instIsKInjective_hilbertCubeCounterexampleComplex,
    derivedCategory_Q_hilbertCubeCounterexampleComplex_eq_cubicalProductModel,
    isZero_derivedPullback_hilbertCubeFiberIncl_counterexampleComplex,
    not_isZero_derivedPullback_hilbertCubeZeroIncl_pushforward_counterexampleComplex,
    isEmpty_iso_hilbertCube_derivedPullback_zeroIncl_pushforward_zero⟩

end SquareAndUnconditionalWitness

section GlobalAdjointsAndStageContrasts

/-- For arbitrary `[HasDerivedCategory]` instances and any global right adjoints `π^* ⊣ Rπ`,
`π'^* ⊣ Rπ'` on compact Hausdorff `Q × [0, 1] ⟶ [0, 1]`, proper base change fails on the
unbounded product `hilbertCubeCounterexampleComplex` yet holds on every moving bounded-below
stage `hilbertCubeStageComplex n`. -/
example
    [HasDerivedCategory (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})]
    {Rπ : DerivedCategory (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0}) ⥤
      DerivedCategory (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})}
    {Rπ' : DerivedCategory (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0}) ⥤
      DerivedCategory (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})}
    (adjπ : derivedPullback hilbertCubeProj.{0} ⊣ Rπ)
    (adjπ' : derivedPullback hilbertCubeFiberProj.{0} ⊣ Rπ')
    (n : ℕ) :
    ¬ IsIso (derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ') ∧
      ¬ IsIso ((derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ').app
        (DerivedCategory.Q.obj hilbertCubeCounterexampleComplex)) ∧
      IsEmpty ((derivedPullback hilbertCubeZeroIncl.{0}).obj
          (Rπ.obj (DerivedCategory.Q.obj hilbertCubeCounterexampleComplex)) ≅
        Rπ'.obj ((derivedPullback hilbertCubeFiberIncl.{0}).obj
          (DerivedCategory.Q.obj hilbertCubeCounterexampleComplex))) ∧
      (hilbertCubeStageComplex n).IsStrictlyGE (-((n : ℤ) + 1)) ∧
      IsIso ((derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ').app
        (DerivedCategory.Q.obj (hilbertCubeStageComplex n))) :=
  ⟨not_isIso_hilbertCube_derivedBaseChangeMate adjπ adjπ',
    not_isIso_hilbertCube_derivedBaseChangeMate_app adjπ adjπ',
    isEmpty_iso_hilbertCube_derivedBaseChange_sides adjπ adjπ',
    instIsStrictlyGE_hilbertCubeStageComplex n,
    isIso_hilbertCube_derivedBaseChangeMate_stage n adjπ adjπ'⟩

/-- Direct contrast with `actualCubicalGlobalMate_failure`: under `HasDerivedCategory.standard`,
the global `mateEquiv` fails on the product `cubicalProductModel` yet is an isomorphism on every
individual bounded-below stage `hilbertCubeStageComplex n`. -/
example
    {Rp : letI := HasDerivedCategory.standard (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})
          letI := HasDerivedCategory.standard (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})
          DerivedCategory (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0}) ⥤
            DerivedCategory (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})}
    {Rp' : letI := HasDerivedCategory.standard (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})
           letI := HasDerivedCategory.standard (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})
           DerivedCategory (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0}) ⥤
             DerivedCategory (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})}
    (adjP : cubicalDerivedInverseImage hilbertCubeProj.{0} ⊣ Rp)
    (adjP' : cubicalDerivedInverseImage hilbertCubeFiberProj.{0} ⊣ Rp')
    (n : ℕ) :
    letI := HasDerivedCategory.standard (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})
    letI := HasDerivedCategory.standard (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})
    letI := HasDerivedCategory.standard (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})
    letI := HasDerivedCategory.standard (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})
    ¬ IsIso ((mateEquiv adjP adjP' cubicalDerivedInverseImageSquare).app cubicalProductModel) ∧
      IsIso ((mateEquiv adjP adjP' cubicalDerivedInverseImageSquare).app
        (DerivedCategory.Q.obj (hilbertCubeStageComplex n))) :=
  ⟨actualCubicalGlobalMate_failure adjP adjP',
    isIso_cubicalGlobalMate_stage n adjP adjP'⟩

end GlobalAdjointsAndStageContrasts

section MovingNonzeroPositiveContrast

/-- Two distinct points of the Hilbert cube `Q = [0, 1]^ℕ`. -/
def originCube : HilbertCubeU.{u} := ULift.up (fun _ ↦ (0 : unitInterval))
def cornerCube : HilbertCubeU.{u} := ULift.up (fun _ ↦ (1 : unitInterval))

example : originCube.{u} ≠ cornerCube.{u} := by
  intro h
  have h0 := congrArg (fun q : HilbertCubeU.{u} ↦ (q.down 0 : ℝ)) h
  norm_num [originCube, cornerCube] at h0

/-- Moving nonzero bounded-below positive contrast on compact Hausdorff `Q × [0, 1] ⟶ [0, 1]`
at symbolic universe `u` and arbitrary `[HasDerivedCategory]`: at both distinct points
`originCube` and `cornerCube`, the two sides of proper base change on
`hilbertCubeFiberSkyscraper q baseInjGrp` are canonically isomorphic AND the actual derived base
change mate is an isomorphism. -/
noncomputable example
    [HasDerivedCategory (IntervalTop.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory (HilbertCubeTotal.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory (HilbertCubePoint.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory (HilbertCubeTop.{u}.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (HilbertCubeTotal.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (IntervalTop.{u}.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (HilbertCubeTop.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (HilbertCubePoint.{u}.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback hilbertCubeProj.{u} ⊣ Rπ)
    (adjπ' : derivedPullback hilbertCubeFiberProj.{u} ⊣ Rπ') :
    ((derivedPullback hilbertCubeZeroIncl.{u}).obj
        (Rπ.obj (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} originCube baseInjGrp.{u}))) ≅
      Rπ'.obj ((derivedPullback hilbertCubeFiberIncl.{u}).obj
        (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} originCube baseInjGrp.{u})))) ×
    ((derivedPullback hilbertCubeZeroIncl.{u}).obj
        (Rπ.obj (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} cornerCube baseInjGrp.{u}))) ≅
      Rπ'.obj ((derivedPullback hilbertCubeFiberIncl.{u}).obj
        (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} cornerCube baseInjGrp.{u})))) ×
    PLift (IsIso ((derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ').app
        (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} originCube baseInjGrp.{u}))) ∧
      IsIso ((derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ').app
        (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} cornerCube baseInjGrp.{u})))) :=
  (iso_hilbertCube_derivedBaseChange_sides_fiberSkyscraper originCube baseInjGrp.{u} adjπ adjπ',
   iso_hilbertCube_derivedBaseChange_sides_fiberSkyscraper cornerCube baseInjGrp.{u} adjπ adjπ',
   ⟨⟨isIso_hilbertCube_derivedBaseChangeMate_fiberSkyscraper originCube baseInjGrp.{u} adjπ adjπ',
     isIso_hilbertCube_derivedBaseChangeMate_fiberSkyscraper cornerCube baseInjGrp.{u} adjπ adjπ'⟩⟩)

/-- Non-vanishing of the common degree-`0` skyscraper object on `*` for `baseInjGrp` at symbolic
universe `u`. -/
example :
    letI := HasDerivedCategory.standard (HilbertCubePoint.{u}.Sheaf AddCommGrpCat.{u})
    ¬ IsZero ((DerivedCategory.singleFunctor (HilbertCubePoint.{u}.Sheaf AddCommGrpCat.{u}) 0).obj
      (_root_.skyscraperSheaf (X := HilbertCubePoint.{u}) PUnit.unit baseInjGrp.{u})) := by
  let := HasDerivedCategory.standard (HilbertCubePoint.{u}.Sheaf AddCommGrpCat.{u})
  exact not_isZero_single_pointSkyscraper baseInjGrp.{u} not_isZero_baseInjGrp

end MovingNonzeroPositiveContrast

end HilbertCubeDerivedProperBaseChangeExamples
