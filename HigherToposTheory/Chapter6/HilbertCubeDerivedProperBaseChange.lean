module

public import HigherToposTheory.Chapter6.DerivedProperBaseChangeCounterexample
public import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
public import HigherToposTheory.Chapter6.UnboundedDerivedProperBaseChangeFailure

import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCounterexample
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalExchange
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCounterexample
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalExchangeReceiver
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.KInjectiveDirectImage
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.TailColimit
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCohomology
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalGeometry
import all HigherToposTheory.Chapter6.UnboundedDerivedProperBaseChangeFailure

/-!
# Failure and bounded-below contrasts for derived proper base change on `Q × [0, 1]`

Toward [HTT Remark 6.5.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=700)
(April 9, 2017, PDF p. 700, printed pp. 682–683) (partial).

In Remark 6.5.4.3, Lurie observes that in Spaltenstein's unbounded derived category
`D(Shv_Ab(X))` of complexes of abelian sheaves on a topological space `X`, the proper base change
theorem fails, noting parenthetically that Counterexample 6.5.4.2 on the compact Hausdorff Hilbert
cube projection `π : Q × [0, 1] ⟶ [0, 1]` (with `Q = [0, 1]^ℕ` and closed fiber `Q × {0}`) can
be adapted to complexes of abelian sheaves.

This module complements and unifies the two mounted HTT Remark 6.5.4.3 developments on `main`:
- `HigherToposTheory/Chapter6/UnboundedDerivedProperBaseChangeFailure.lean` (Hub `#4691`), which
  provides the arbitrary-`HasDerivedCategory` API (`derivedPullback`, `derivedBaseChangeMate`,
  `rightAdjointObjIsoOfIsKInjective`) and an explicit unbounded-below counterexample together with
  bounded-below contrasts on the non-Hausdorff coherent space `S^ℕ × [0, 1] ⟶ [0, 1]`;
- `HigherToposTheory/Chapter6/DerivedProperBaseChangeCounterexample.lean` (Book `#2517`), which
  constructs the unbounded-below K-injective cubical product complex on the compact Hausdorff
  Hilbert cube `Q × [0, 1] ⟶ [0, 1]` at `HasDerivedCategory.standard` and proves failure of the
  represented exchange and global `mateEquiv`.

## Main results

1. **Compact Hausdorff Hilbert-cube proper base change square** (universe-polymorphic `u`):
   - `HilbertCubeTop`, `IntervalTop`, `HilbertCubeTotal`, `HilbertCubePoint` with `CompactSpace`,
     `T2Space`, and `LocallyCompactSpace` instances on all four spaces.
   - `hilbertCubeProj`, `hilbertCubeZeroIncl`, `hilbertCubeFiberProj`, `hilbertCubeFiberIncl`,
     `hilbertCubeSquare_comm`, `isPullback_hilbertCubeSquare`, `isProperMap_hilbertCubeProj`,
     `isProperMap_hilbertCubeFiberProj`, `isClosedEmbedding_hilbertCubeZeroIncl`, and
     `isClosedEmbedding_hilbertCubeFiberIncl`.

2. **Compact Hausdorff `Q × [0, 1]` unbounded-below failure for arbitrary `HasDerivedCategory`**:
   Reusing the K-injective cubical product complex `hilbertCubeCounterexampleComplex` from
   `DerivedProperBaseChangeCounterexample` (identified with `cubicalProductModel` at
   `HasDerivedCategory.standard` by
   `derivedCategory_Q_hilbertCubeCounterexampleComplex_eq_cubicalProductModel`), we prove for
   **arbitrary** `[HasDerivedCategory]` instances:
   - `acyclic_pullback_hilbertCubeFiberIncl_counterexampleComplex` and
     `isZero_derivedPullback_hilbertCubeFiberIncl_counterexampleComplex`;
   - `not_exactAt_zero_stalk_pushforward_hilbertCubeProj_counterexampleComplex` and
     `not_isZero_derivedPullback_hilbertCubeZeroIncl_pushforward_counterexampleComplex`;
   - `isEmpty_iso_hilbertCube_derivedPullback_zeroIncl_pushforward_zero` (unconditional
     K-injective failure, assuming no global right adjoint);
   - `isEmpty_iso_hilbertCube_derivedBaseChange_sides` (for every pair of global right adjoints
     `π^* ⊣ Rπ`, `π'^* ⊣ Rπ'`, the two sides `ψ^* Rπ_* Q(I)` and `Rπ'_* ψ'^* Q(I)` are not
     isomorphic at all);
   - `not_isIso_hilbertCube_derivedBaseChangeMate_app` and
     `not_isIso_hilbertCube_derivedBaseChangeMate`.

3. **Bounded-below positive proper base change contrasts on compact Hausdorff `Q × [0, 1]`**:
   - **Individual cubical stages (`hilbertCubeStageComplex n`)**: every stage `n : ℕ` of the
     product `hilbertCubeCounterexampleComplex` is bounded below (`IsStrictlyGE (-(n + 1))`),
     K-injective, and satisfies proper base change on `Q × [0, 1] ⟶ [0, 1]` for both
     `derivedBaseChangeMate` (`isIso_hilbertCube_derivedBaseChangeMate_stage`, arbitrary
     `HasDerivedCategory`) and `cubicalDerivedInverseImageSquare`'s global `mateEquiv`
     (`isIso_cubicalGlobalMate_stage`, directly contrasting `actualCubicalGlobalMate_failure`).
   - **Inducing-pushforward mate isomorphism and moving nonzero fiber skyscrapers** (universe
     polymorphic `u`, arbitrary `HasDerivedCategory`):
     - `isIso_derivedBaseChangeMate_pushforward_of_isInducing`: for any commutative square
       `ψ' ≫ π = π' ≫ ψ` with inducing vertical maps `ψ, ψ'` and any K-injective complex `J` on
       `X'`, the derived base change mate is an isomorphism at `Q(ψ'_* J)`.
     - `hilbertCubeFiberSkyscraper q A` (`IsStrictlyGE 0`, K-injective for injective `A`):
       for every `q : HilbertCubeU.{u}` and injective `A : AddCommGrpCat.{u}`, both sides of
       proper base change are canonically isomorphic to the degree-`0` skyscraper at `*`
       (`iso_hilbertCube_derivedBaseChange_sides_fiberSkyscraper`, nonzero whenever `¬ IsZero A`),
       and the actual derived base change mate is an isomorphism
       (`isIso_hilbertCube_derivedBaseChangeMate_fiberSkyscraper`).

## Attribution

- The compact Hausdorff Hilbert-cube cubical-product construction (`hilbertCubeCounterexampleComplex`,
  `hilbertCubeStageComplex`, fiber acyclicity, and stalk tail homology) directly reuses the mounted
  formalization by Ocha (`ochachacha`) in
  `HigherToposTheory/Chapter6/DerivedProperBaseChangeCounterexample.lean` (Book `#2517`, commit
  `147ec2ad3ea118b1f33c9099c94624ee7fc6d6b1`), which implements
  [Yonoha's paper-level Hilbert-cube counterexample on Hub #4003](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4003#issuecomment-8019183500).
- The arbitrary-`HasDerivedCategory` derived pullback, mate, and K-injective framework is reused
  from `HigherToposTheory/Chapter6/UnboundedDerivedProperBaseChangeFailure.lean` (Hub `#4691`,
  Book `#2368`, commit `02c8b4543781680a0cc0cc69a8a4159c769781bb`).

## Scope note

This module keeps `docs/ledger.csv` row `6.5.4.3` at `planned`:
- Spaltenstein's general K-injective resolution existence theorem (constructing global right
  adjoints `Rf_*` on all unbounded complexes of abelian sheaves) awaits the Book's
  `lean-formalizations` pin bump past `b95a0b17b70592a83df15df574b71c3ebfcf5473` (Shared `#1320`);
  all global-adjoint failure and positive-contrast results here hold universally for every choice
  of global right adjoints `π^* ⊣ Rπ`, `π'^* ⊣ Rπ'`.
- The remark's closing reference to rectifying the failure via weaker descent conditions in `[51]`
  is an external forward reference outside HTT.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TopologicalSpace Topology TopCat
open HigherToposTheory.UnboundedDerivedProperBaseChange
open scoped ZeroObject

universe u v w w₁ w₂

namespace HigherToposTheory
namespace HilbertCubeDerivedProperBaseChange

noncomputable section

/-! ### Section 1: The compact Hausdorff Hilbert-cube proper base change square -/

section HilbertCubeSquare

/-- The compact Hausdorff Hilbert cube `Q = [0, 1]^ℕ` in `TopCat.{u}`. -/
abbrev HilbertCubeTop : TopCat.{u} :=
  TopCat.of HilbertCubeU.{u}

/-- The compact Hausdorff unit interval `[0, 1]` in `TopCat.{u}`. -/
abbrev IntervalTop : TopCat.{u} :=
  TopCat.of IntervalU.{u}

/-- The compact Hausdorff product `Q × [0, 1]` in `TopCat.{u}`. -/
abbrev HilbertCubeTotal : TopCat.{u} :=
  TopCat.of TotalSpaceU.{u}

/-- The one-point space `*` in `TopCat.{u}`. -/
abbrev HilbertCubePoint : TopCat.{u} :=
  TopCat.of PointU.{u}

instance instCompactSpace_hilbertCubeTop : CompactSpace HilbertCubeTop.{u} :=
  Homeomorph.ulift.symm.compactSpace

instance instT2Space_hilbertCubeTop : T2Space HilbertCubeTop.{u} :=
  Homeomorph.ulift.symm.t2Space

instance instLocallyCompactSpace_hilbertCubeTop : LocallyCompactSpace HilbertCubeTop.{u} :=
  WeaklyLocallyCompactSpace.locallyCompactSpace

instance instCompactSpace_hilbertCubeTotal : CompactSpace HilbertCubeTotal.{u} :=
  instCompactSpaceProd

instance instT2Space_hilbertCubeTotal : T2Space HilbertCubeTotal.{u} :=
  inferInstance

instance instLocallyCompactSpace_hilbertCubeTotal : LocallyCompactSpace HilbertCubeTotal.{u} :=
  WeaklyLocallyCompactSpace.locallyCompactSpace

instance instCompactSpace_hilbertCubePoint : CompactSpace HilbertCubePoint.{u} :=
  Finite.compactSpace

instance instT2Space_hilbertCubePoint : T2Space HilbertCubePoint.{u} :=
  inferInstance

instance instLocallyCompactSpace_hilbertCubePoint : LocallyCompactSpace HilbertCubePoint.{u} :=
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- Proper projection `π : Q × [0, 1] ⟶ [0, 1]`. -/
@[expose] def hilbertCubeProj : HilbertCubeTotal.{u} ⟶ IntervalTop.{u} :=
  TopCat.ofHom properBaseChangeProj.{u}

/-- Closed inclusion `ψ : * ↪ [0, 1]` of the point `0`. -/
@[expose] def hilbertCubeZeroIncl : HilbertCubePoint.{u} ⟶ IntervalTop.{u} :=
  TopCat.ofHom properBaseChangeZeroIncl.{u}

/-- Proper projection `π' : Q ⟶ *`. -/
@[expose] def hilbertCubeFiberProj : HilbertCubeTop.{u} ⟶ HilbertCubePoint.{u} :=
  TopCat.ofHom properBaseChangeFiberProj.{u}

/-- Closed inclusion `ψ' : Q ↪ Q × [0, 1]` of the fiber `Q × {0}`. -/
@[expose] def hilbertCubeFiberIncl : HilbertCubeTop.{u} ⟶ HilbertCubeTotal.{u} :=
  TopCat.ofHom properBaseChangeFiberIncl.{u}

theorem hilbertCubeSquare_comm :
    hilbertCubeFiberIncl.{u} ≫ hilbertCubeProj.{u} =
      hilbertCubeFiberProj.{u} ≫ hilbertCubeZeroIncl.{u} :=
  rfl

theorem isProperMap_hilbertCubeProj : IsProperMap hilbertCubeProj.{u} :=
  isProperMap_properBaseChangeProj

theorem isProperMap_hilbertCubeFiberProj : IsProperMap hilbertCubeFiberProj.{u} :=
  isProperMap_properBaseChangeFiberProj

theorem isClosedEmbedding_hilbertCubeZeroIncl : IsClosedEmbedding hilbertCubeZeroIncl.{u} :=
  isClosedEmbedding_properBaseChangeZeroIncl

theorem isClosedEmbedding_hilbertCubeFiberIncl : IsClosedEmbedding hilbertCubeFiberIncl.{u} :=
  isClosedEmbedding_properBaseChangeFiberIncl

/-- The compact Hausdorff square `Q × {0} ↪ Q × [0, 1] ⟶ [0, 1] ↩ {0}` is Cartesian in
`TopCat.{u}`. -/
theorem isPullback_hilbertCubeSquare :
    IsPullback hilbertCubeFiberIncl.{u} hilbertCubeFiberProj.{u}
      hilbertCubeProj.{u} hilbertCubeZeroIncl.{u} := by
  refine IsPullback.of_isLimit (f := hilbertCubeProj.{u}) (g := hilbertCubeZeroIncl.{u})
    (c := PullbackCone.mk hilbertCubeFiberIncl.{u} hilbertCubeFiberProj.{u}
      hilbertCubeSquare_comm) ?_
  refine PullbackCone.IsLimit.mk hilbertCubeSquare_comm
    (fun s ↦ TopCat.ofHom ⟨fun z ↦ (s.fst z).1, continuous_fst.comp s.fst.hom.continuous⟩)
    (fun s ↦ TopCat.hom_ext (ContinuousMap.ext fun z ↦ by
      have h := congrArg (fun f : s.pt ⟶ IntervalTop.{u} ↦ f z) s.condition
      exact Prod.ext rfl h.symm))
    (fun s ↦ TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))
    (fun s m hm1 _ ↦ TopCat.hom_ext (ContinuousMap.ext fun z ↦ by
      have h := congrArg (fun f : s.pt ⟶ HilbertCubeTotal.{u} ↦ (f z).1) hm1
      simpa [hilbertCubeFiberIncl, properBaseChangeFiberIncl] using h))

end HilbertCubeSquare

/-! ### Section 2: Unbounded-below K-injective failure on compact Hausdorff `Q × [0, 1]` -/

section UnboundedFailure

open DerivedProperBaseChange.CubicalExchange
open DerivedProperBaseChange.CubicalExchangeReceiver
open DerivedProperBaseChange.CubicalExchangeCounterexample

/-- The unbounded-below K-injective cubical-product counterexample complex on the compact
Hausdorff space `Q × [0, 1]`, reusing `CubicalExchange.totalModel chosenStageResolutions`. -/
def hilbertCubeCounterexampleComplex :
    CochainComplex (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0}) ℤ :=
  totalModel chosenStageResolutions

instance instIsKInjective_hilbertCubeCounterexampleComplex :
    hilbertCubeCounterexampleComplex.IsKInjective :=
  totalModel_isKInjective chosenStageResolutions

/-- Under `HasDerivedCategory.standard`, `DerivedCategory.Q.obj hilbertCubeCounterexampleComplex`
is definitionally `DerivedProperBaseChange.CubicalExchangeCounterexample.cubicalProductModel`. -/
theorem derivedCategory_Q_hilbertCubeCounterexampleComplex_eq_cubicalProductModel :
    letI := HasDerivedCategory.standard (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})
    DerivedCategory.Q.obj hilbertCubeCounterexampleComplex = cubicalProductModel := by
  rfl

/-- Pulling `hilbertCubeCounterexampleComplex` back to the closed fiber `Q × {0}` produces an
acyclic cochain complex of abelian sheaves on `Q`. -/
theorem acyclic_pullback_hilbertCubeFiberIncl_counterexampleComplex :
    (((TopCat.Sheaf.pullback AddCommGrpCat.{0} hilbertCubeFiberIncl.{0}).mapHomologicalComplex
      (.up ℤ)).obj hilbertCubeCounterexampleComplex).Acyclic :=
  fibreComplex_acyclic chosenStageResolutions
    (survivingBoxVanishing_of_provider chosenStageResolutions
      (cubicalSectionProvider_of_absoluteComparison actualCubicalAbsoluteComparison))

/-- In Spaltenstein's unbounded derived category `D(Shv_Ab(Q))` (for any `HasDerivedCategory`
instance), the fiber pullback `ψ'^* (Q(hilbertCubeCounterexampleComplex))` is zero. -/
theorem isZero_derivedPullback_hilbertCubeFiberIncl_counterexampleComplex
    [HasDerivedCategory.{w₁} (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w₂} (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})] :
    IsZero ((derivedPullback hilbertCubeFiberIncl.{0}).obj
      (DerivedCategory.Q.obj hilbertCubeCounterexampleComplex)) := by
  have hQ : IsZero (DerivedCategory.Q.obj
      (((TopCat.Sheaf.pullback AddCommGrpCat.{0} hilbertCubeFiberIncl.{0}).mapHomologicalComplex
        (.up ℤ)).obj hilbertCubeCounterexampleComplex)) :=
    isZero_Q_of_acyclic _ acyclic_pullback_hilbertCubeFiberIncl_counterexampleComplex
  exact hQ.of_iso
    ((TopCat.Sheaf.pullback AddCommGrpCat.{0} hilbertCubeFiberIncl.{0}).mapDerivedCategoryFactors.app
      hilbertCubeCounterexampleComplex)

/-- The stalk at `0 ∈ [0, 1]` of `π_* hilbertCubeCounterexampleComplex` is NOT exact at degree
`0` (its `H⁰` is isomorphic to `(∏_n ℤ) / (⊕_n ℤ)`, witnessed by the all-ones class). -/
theorem not_exactAt_zero_stalk_pushforward_hilbertCubeProj_counterexampleComplex :
    ¬ (((TopCat.Sheaf.forget AddCommGrpCat.{0} IntervalTop.{0} ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
          (ULift.up (0 : unitInterval))).mapHomologicalComplex
          (.up ℤ)).obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} hilbertCubeProj.{0}).mapHomologicalComplex
          (.up ℤ)).obj hilbertCubeCounterexampleComplex)).ExactAt 0 := by
  intro hEx
  let K : CochainComplex (IntervalTop.{0}.Sheaf AddCommGrpCat.{0}) ℤ :=
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} hilbertCubeProj.{0}).mapHomologicalComplex
      (.up ℤ)).obj hilbertCubeCounterexampleComplex
  let stalk := TopCat.Sheaf.forget AddCommGrpCat.{0} IntervalTop.{0} ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (ULift.up (0 : unitInterval))
  have hExStalk : Limits.PreservesFiniteLimits stalk ∧ Limits.PreservesFiniteColimits stalk :=
    (stalk.exact_tfae.out 2 4).mp fun S hS ↦
      (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS (ULift.up (0 : unitInterval))
  have : Limits.PreservesFiniteLimits stalk := hExStalk.1
  have : Limits.PreservesFiniteColimits stalk := hExStalk.2
  have hZ1 : IsZero (((stalk.mapHomologicalComplex (.up ℤ)).obj K).homology 0) :=
    (hEx : (((stalk.mapHomologicalComplex (.up ℤ)).obj K).sc 0).Exact).isZero_homology
  have hSc : ((stalk.mapHomologicalComplex (.up ℤ)).obj K).sc 0 ≅ (K.sc 0).map stalk :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  have hZ2 : IsZero (stalk.obj (K.homology 0)) :=
    hZ1.of_iso ((ShortComplex.homologyFunctor AddCommGrpCat.{0}).mapIso hSc ≪≫
      (K.sc 0).mapHomologyIso stalk).symm
  let p := cubicalSectionProvider_of_absoluteComparison actualCubicalAbsoluteComparison
  let e := projectionStalkTailIso chosenStageResolutions
    (fullCubeDegreeZero_of_provider chosenStageResolutions p)
  have hZTail : IsZero (colimit DerivedProperBaseChange.Tails) := hZ2.of_iso e.symm
  let := (AddCommGrpCat.isZero_iff_subsingleton (G := colimit DerivedProperBaseChange.Tails)).mp
    hZTail
  exact DerivedProperBaseChange.allOnes_survives (Subsingleton.elim _ _)

/-- In Spaltenstein's unbounded derived category `D(Shv_Ab(*))` (for any `HasDerivedCategory`
instance), the stalk pullback `ψ^* (Q(π_* hilbertCubeCounterexampleComplex))` is NOT zero. -/
theorem not_isZero_derivedPullback_hilbertCubeZeroIncl_pushforward_counterexampleComplex
    [HasDerivedCategory.{w₁} (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w₂} (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})] :
    ¬ IsZero ((derivedPullback hilbertCubeZeroIncl.{0}).obj
      (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} hilbertCubeProj.{0}).mapHomologicalComplex
          (.up ℤ)).obj hilbertCubeCounterexampleComplex))) := by
  intro hZ
  have hZ' : IsZero (DerivedCategory.Q.obj
      (((TopCat.Sheaf.pullback AddCommGrpCat.{0} hilbertCubeZeroIncl.{0}).mapHomologicalComplex
        (.up ℤ)).obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} hilbertCubeProj.{0}).mapHomologicalComplex
          (.up ℤ)).obj hilbertCubeCounterexampleComplex))) :=
    hZ.of_iso
      ((TopCat.Sheaf.pullback AddCommGrpCat.{0}
        hilbertCubeZeroIncl.{0}).mapDerivedCategoryFactors.app _).symm
  have hEx : (((TopCat.Sheaf.pullback AddCommGrpCat.{0}
      hilbertCubeZeroIncl.{0}).mapHomologicalComplex (.up ℤ)).obj
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} hilbertCubeProj.{0}).mapHomologicalComplex
        (.up ℤ)).obj hilbertCubeCounterexampleComplex)).ExactAt 0 := by
    by_contra h
    exact not_isZero_Q_of_not_exactAt _ 0 h hZ'
  rw [exactAt_pullback_iff] at hEx
  exact not_exactAt_zero_stalk_pushforward_hilbertCubeProj_counterexampleComplex (hEx PUnit.unit)

/-- **Unconditional K-injective failure of proper base change on compact Hausdorff `Q × [0, 1]`**:
without assuming global existence of `Rπ_*` (and for arbitrary `HasDerivedCategory` instances),
the pointwise derived pushforward sides `ψ^* (Q(π_* I))` and `0` are not isomorphic in
`D(Shv_Ab(*))`. -/
theorem isEmpty_iso_hilbertCube_derivedPullback_zeroIncl_pushforward_zero
    [HasDerivedCategory.{w₁} (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w₂} (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})] :
    IsEmpty ((derivedPullback hilbertCubeZeroIncl.{0}).obj
      (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} hilbertCubeProj.{0}).mapHomologicalComplex
          (.up ℤ)).obj hilbertCubeCounterexampleComplex)) ≅ 0) :=
  ⟨fun e ↦ not_isZero_derivedPullback_hilbertCubeZeroIncl_pushforward_counterexampleComplex
    ((isZero_zero _).of_iso e)⟩

/-- **Failure of proper base change on compact Hausdorff `Q × [0, 1]` (no isomorphism)**:
for every pair of global right adjoints `π^* ⊣ Rπ` and `π'^* ⊣ Rπ'` (on arbitrary
`HasDerivedCategory` instances), the two sides `ψ^* (Rπ_* Q(I))` and `Rπ'_* (ψ'^* Q(I))` are not
isomorphic in `D(Shv_Ab(*))`. -/
theorem isEmpty_iso_hilbertCube_derivedBaseChange_sides
    [HasDerivedCategory.{w₁} (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w₂} (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w} (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{v} (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})]
    {Rπ : DerivedCategory (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0}) ⥤
      DerivedCategory (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})}
    {Rπ' : DerivedCategory (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0}) ⥤
      DerivedCategory (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})}
    (adjπ : derivedPullback hilbertCubeProj.{0} ⊣ Rπ)
    (adjπ' : derivedPullback hilbertCubeFiberProj.{0} ⊣ Rπ') :
    IsEmpty ((derivedPullback hilbertCubeZeroIncl.{0}).obj
        (Rπ.obj (DerivedCategory.Q.obj hilbertCubeCounterexampleComplex)) ≅
      Rπ'.obj ((derivedPullback hilbertCubeFiberIncl.{0}).obj
        (DerivedCategory.Q.obj hilbertCubeCounterexampleComplex))) := by
  refine ⟨fun e ↦ ?_⟩
  have hRHS : IsZero (Rπ'.obj ((derivedPullback hilbertCubeFiberIncl.{0}).obj
      (DerivedCategory.Q.obj hilbertCubeCounterexampleComplex))) :=
    isZero_rightAdjoint_obj adjπ'
      isZero_derivedPullback_hilbertCubeFiberIncl_counterexampleComplex
  have hLHS : IsZero ((derivedPullback hilbertCubeZeroIncl.{0}).obj
      (Rπ.obj (DerivedCategory.Q.obj hilbertCubeCounterexampleComplex))) :=
    hRHS.of_iso e
  have hPush := (derivedPullback hilbertCubeZeroIncl.{0}).mapIso
    (rightAdjointObjIsoOfIsKInjective hilbertCubeProj.{0} adjπ hilbertCubeCounterexampleComplex)
  exact not_isZero_derivedPullback_hilbertCubeZeroIncl_pushforward_counterexampleComplex
    (hLHS.of_iso hPush.symm)

/-- **Failure of the derived proper base change mate at `Q(hilbertCubeCounterexampleComplex)`**:
for every pair of global right adjoints `π^* ⊣ Rπ` and `π'^* ⊣ Rπ'` (on arbitrary
`HasDerivedCategory` instances), the canonical proper base change mate
`ψ^* Rπ_* ⟶ Rπ'_* ψ'^*` fails to be an isomorphism at `Q(hilbertCubeCounterexampleComplex)`. -/
theorem not_isIso_hilbertCube_derivedBaseChangeMate_app
    [HasDerivedCategory.{w₁} (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w₂} (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w} (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{v} (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})]
    {Rπ : DerivedCategory (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0}) ⥤
      DerivedCategory (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})}
    {Rπ' : DerivedCategory (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0}) ⥤
      DerivedCategory (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})}
    (adjπ : derivedPullback hilbertCubeProj.{0} ⊣ Rπ)
    (adjπ' : derivedPullback hilbertCubeFiberProj.{0} ⊣ Rπ') :
    ¬ IsIso ((derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ').app
      (DerivedCategory.Q.obj hilbertCubeCounterexampleComplex)) :=
  fun h ↦ (isEmpty_iso_hilbertCube_derivedBaseChange_sides adjπ adjπ').false (@asIso _ _ _ _ _ h)

/-- The proper base change mate transformation `Rπ ⋙ ψ^* ⟶ ψ'^* ⋙ Rπ'` on compact Hausdorff
`Q × [0, 1] ⟶ [0, 1]` is not an isomorphism. -/
theorem not_isIso_hilbertCube_derivedBaseChangeMate
    [HasDerivedCategory.{w₁} (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w₂} (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w} (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{v} (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})]
    {Rπ : DerivedCategory (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0}) ⥤
      DerivedCategory (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})}
    {Rπ' : DerivedCategory (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0}) ⥤
      DerivedCategory (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})}
    (adjπ : derivedPullback hilbertCubeProj.{0} ⊣ Rπ)
    (adjπ' : derivedPullback hilbertCubeFiberProj.{0} ⊣ Rπ') :
    ¬ IsIso (derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ') :=
  fun _ ↦ not_isIso_hilbertCube_derivedBaseChangeMate_app adjπ adjπ' inferInstance

end UnboundedFailure

/-! ### Section 3: Positive bounded-below contrasts on compact Hausdorff `Q × [0, 1]` -/

section BoundedBelowStageContrasts

open DerivedProperBaseChange.CubicalExchange
open DerivedProperBaseChange.CubicalExchangeCounterexample

/-- The `n`-th individual shifted cubical stage of `hilbertCubeCounterexampleComplex` on
`Q × [0, 1]`, supported at height `1 / (n + 1) > 0` and bounded below in degree `-(n + 1)`. -/
def hilbertCubeStageComplex (n : ℕ) :
    CochainComplex (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0}) ℤ :=
  DerivedProperBaseChange.CubicalExchange.stageComplex chosenStageResolutions n

instance instIsKInjective_hilbertCubeStageComplex (n : ℕ) :
    (hilbertCubeStageComplex n).IsKInjective :=
  stageComplex_isKInjective chosenStageResolutions n

/-- Each individual cubical stage `hilbertCubeStageComplex n` is bounded below
(`IsStrictlyGE (-(n + 1))`). -/
instance instIsStrictlyGE_hilbertCubeStageComplex (n : ℕ) :
    (hilbertCubeStageComplex n).IsStrictlyGE (-((n : ℤ) + 1)) where
  isZero i hi := by
    have hlt : i + ((n : ℤ) + 1) < 0 := by
      by_contra hge
      have h0 : 0 ≤ i + ((n : ℤ) + 1) := not_lt.mp hge
      exact hi (i + ((n : ℤ) + 1)).toNat (by
        change (-((n : ℤ) + 1)) + ((i + ((n : ℤ) + 1)).toNat : ℤ) = i
        omega)
    have hzero : IsZero (((chosenStageResolutions n).cocomplex.extend
        ComplexShape.embeddingUpNat).X (i + ((n : ℤ) + 1))) :=
      HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat _ fun m hm ↦ by
        change (m : ℤ) = i + ((n : ℤ) + 1) at hm
        omega
    exact (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (stageMap n)).map_isZero hzero

set_option backward.isDefEq.respectTransparency false in
/-- On each individual bounded-below cubical stage `hilbertCubeStageComplex n`, the fiber
pullback to `Q × {0}` is zero in `D(Shv_Ab(Q))`. -/
theorem isZero_derivedPullback_hilbertCubeFiberIncl_stage (n : ℕ)
    [HasDerivedCategory.{w₁} (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w₂} (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})] :
    IsZero ((derivedPullback hilbertCubeFiberIncl.{0}).obj
      (DerivedCategory.Q.obj (hilbertCubeStageComplex n))) := by
  have hAc : (((TopCat.Sheaf.pullback AddCommGrpCat.{0}
      hilbertCubeFiberIncl.{0}).mapHomologicalComplex (.up ℤ)).obj
      (hilbertCubeStageComplex n)).Acyclic := by
    intro k
    rw [exactAt_pullback_iff]
    intro q
    apply ShortComplex.exact_of_isZero_X₂
    let U : Opens HilbertCubeTotal.{0} :=
      (Opens.map hilbertCubeProj.{0}).obj (reciprocalBaseStrip (n + 1))
    have hqU : hilbertCubeFiberIncl.{0} q ∈ U := by
      change (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1)
      positivity
    change IsZero (((hilbertCubeStageComplex n).X k).presheaf.stalk (hilbertCubeFiberIncl.{0} q))
    rw [IsZero.iff_id_eq_zero]
    apply ((hilbertCubeStageComplex n).X k).presheaf.stalk_hom_ext
    intro V hV
    rw [Category.comp_id, comp_zero]
    let W : Opens HilbertCubeTotal.{0} := V ⊓ U
    have hqW : hilbertCubeFiberIncl.{0} q ∈ W := ⟨hV, hqU⟩
    have hpreU : (Opens.map (stageMap n)).obj U = ⊥ := by
      simpa [U, hilbertCubeProj] using stagePreimage_strip n (n + 1)
    have hpreW : (Opens.map (stageMap n)).obj W = ⊥ :=
      le_bot_iff.mp ((Opens.map (stageMap n)).monotone inf_le_right |>.trans hpreU.le)
    let F := (DerivedProperBaseChange.shiftedCubicalResolution n
      (chosenStageResolutions n)).X k
    have hZbot : IsZero (F.obj.obj (op ((Opens.map (stageMap n)).obj W))) := by
      rw [hpreW]
      exact F.isTerminalOfEmpty.isZero
    have hres : ((hilbertCubeStageComplex n).X k).presheaf.map
        (homOfLE (inf_le_left : W ≤ V)).op = 0 :=
      hZbot.eq_of_tgt _ _
    rw [← TopCat.Presheaf.germ_res _ (homOfLE (inf_le_left : W ≤ V))
      (hilbertCubeFiberIncl.{0} q) hqW, hres, zero_comp]
  have hQ : IsZero (DerivedCategory.Q.obj
      (((TopCat.Sheaf.pullback AddCommGrpCat.{0} hilbertCubeFiberIncl.{0}).mapHomologicalComplex
        (.up ℤ)).obj (hilbertCubeStageComplex n))) :=
    isZero_Q_of_acyclic _ hAc
  exact hQ.of_iso
    ((TopCat.Sheaf.pullback AddCommGrpCat.{0}
      hilbertCubeFiberIncl.{0}).mapDerivedCategoryFactors.app _)

set_option backward.isDefEq.respectTransparency false in
/-- On each individual bounded-below cubical stage `hilbertCubeStageComplex n`, the stalk of
`π_*` at `0 ∈ [0, 1]` is zero in `D(Shv_Ab(*))`. -/
theorem isZero_derivedPullback_hilbertCubeZeroIncl_pushforward_stage (n : ℕ)
    [HasDerivedCategory.{w₁} (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w₂} (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})] :
    IsZero ((derivedPullback hilbertCubeZeroIncl.{0}).obj
      (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} hilbertCubeProj.{0}).mapHomologicalComplex
          (.up ℤ)).obj (hilbertCubeStageComplex n)))) := by
  have hAc : (((TopCat.Sheaf.pullback AddCommGrpCat.{0}
      hilbertCubeZeroIncl.{0}).mapHomologicalComplex (.up ℤ)).obj
      (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} hilbertCubeProj.{0}).mapHomologicalComplex
        (.up ℤ)).obj (hilbertCubeStageComplex n))).Acyclic := by
    intro k
    rw [exactAt_pullback_iff]
    intro x
    apply ShortComplex.exact_of_isZero_X₂
    let U : Opens IntervalTop.{0} := reciprocalBaseStrip (n + 1)
    have h0U : hilbertCubeZeroIncl.{0} x ∈ U := by
      change (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1)
      positivity
    let P := ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
      hilbertCubeProj.{0}).mapHomologicalComplex (.up ℤ)).obj (hilbertCubeStageComplex n)
    change IsZero ((P.X k).presheaf.stalk (hilbertCubeZeroIncl.{0} x))
    rw [IsZero.iff_id_eq_zero]
    apply (P.X k).presheaf.stalk_hom_ext
    intro V hV
    rw [Category.comp_id, comp_zero]
    let W : Opens IntervalTop.{0} := V ⊓ U
    have h0W : hilbertCubeZeroIncl.{0} x ∈ W := ⟨hV, h0U⟩
    have hpreU : (Opens.map (stageMap n)).obj ((Opens.map hilbertCubeProj.{0}).obj U) = ⊥ := by
      simpa [U, hilbertCubeProj] using stagePreimage_strip n (n + 1)
    have hpreW : (Opens.map (stageMap n)).obj ((Opens.map hilbertCubeProj.{0}).obj W) = ⊥ :=
      le_bot_iff.mp (((Opens.map (stageMap n)).monotone
        ((Opens.map hilbertCubeProj.{0}).monotone inf_le_right)).trans hpreU.le)
    let F := (DerivedProperBaseChange.shiftedCubicalResolution n
      (chosenStageResolutions n)).X k
    have hZbot : IsZero (F.obj.obj (op ((Opens.map (stageMap n)).obj
        ((Opens.map hilbertCubeProj.{0}).obj W)))) := by
      rw [hpreW]
      exact F.isTerminalOfEmpty.isZero
    have hres : (P.X k).presheaf.map (homOfLE (inf_le_left : W ≤ V)).op = 0 :=
      hZbot.eq_of_tgt _ _
    rw [← TopCat.Presheaf.germ_res _ (homOfLE (inf_le_left : W ≤ V))
      (hilbertCubeZeroIncl.{0} x) h0W, hres, zero_comp]
  have hQ : IsZero (DerivedCategory.Q.obj
      (((TopCat.Sheaf.pullback AddCommGrpCat.{0} hilbertCubeZeroIncl.{0}).mapHomologicalComplex
        (.up ℤ)).obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} hilbertCubeProj.{0}).mapHomologicalComplex
          (.up ℤ)).obj (hilbertCubeStageComplex n)))) :=
    isZero_Q_of_acyclic _ hAc
  exact hQ.of_iso
    ((TopCat.Sheaf.pullback AddCommGrpCat.{0}
      hilbertCubeZeroIncl.{0}).mapDerivedCategoryFactors.app _)

/-- **Positive bounded-below contrast (individual cubical stages)**: for every `n : ℕ` and every
pair of global right adjoints `π^* ⊣ Rπ`, `π'^* ⊣ Rπ'` (on arbitrary `HasDerivedCategory`
instances), the proper base change mate IS an isomorphism on the bounded-below stage
`hilbertCubeStageComplex n`. -/
theorem isIso_hilbertCube_derivedBaseChangeMate_stage (n : ℕ)
    [HasDerivedCategory.{w₁} (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w₂} (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{w} (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})]
    [HasDerivedCategory.{v} (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})]
    {Rπ : DerivedCategory (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0}) ⥤
      DerivedCategory (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})}
    {Rπ' : DerivedCategory (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0}) ⥤
      DerivedCategory (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})}
    (adjπ : derivedPullback hilbertCubeProj.{0} ⊣ Rπ)
    (adjπ' : derivedPullback hilbertCubeFiberProj.{0} ⊣ Rπ') :
    IsIso ((derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ').app
      (DerivedCategory.Q.obj (hilbertCubeStageComplex n))) := by
  have hLHS : IsZero ((derivedPullback hilbertCubeZeroIncl.{0}).obj
      (Rπ.obj (DerivedCategory.Q.obj (hilbertCubeStageComplex n)))) :=
    (isZero_derivedPullback_hilbertCubeZeroIncl_pushforward_stage n).of_iso
      ((derivedPullback hilbertCubeZeroIncl.{0}).mapIso
        (rightAdjointObjIsoOfIsKInjective hilbertCubeProj.{0} adjπ (hilbertCubeStageComplex n)))
  have hRHS : IsZero (Rπ'.obj ((derivedPullback hilbertCubeFiberIncl.{0}).obj
      (DerivedCategory.Q.obj (hilbertCubeStageComplex n)))) :=
    isZero_rightAdjoint_obj adjπ' (isZero_derivedPullback_hilbertCubeFiberIncl_stage n)
  exact isIso_of_source_target_iso_zero _ hLHS.isoZero hRHS.isoZero

/-- **Direct contrast with `actualCubicalGlobalMate_failure`**: under `HasDerivedCategory.standard`,
the exact `mateEquiv adjP adjP' cubicalDerivedInverseImageSquare` that fails on the unbounded
product `cubicalProductModel` IS an isomorphism on every individual bounded-below stage
`hilbertCubeStageComplex n`. -/
theorem isIso_cubicalGlobalMate_stage (n : ℕ)
    {Rp : letI := HasDerivedCategory.standard (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})
          letI := HasDerivedCategory.standard (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})
          DerivedCategory (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0}) ⥤
            DerivedCategory (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})}
    {Rp' : letI := HasDerivedCategory.standard (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})
           letI := HasDerivedCategory.standard (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})
           DerivedCategory (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0}) ⥤
             DerivedCategory (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})}
    (adjP : cubicalDerivedInverseImage hilbertCubeProj.{0} ⊣ Rp)
    (adjP' : cubicalDerivedInverseImage hilbertCubeFiberProj.{0} ⊣ Rp') :
    letI := HasDerivedCategory.standard (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})
    letI := HasDerivedCategory.standard (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})
    letI := HasDerivedCategory.standard (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})
    letI := HasDerivedCategory.standard (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})
    IsIso ((mateEquiv adjP adjP' cubicalDerivedInverseImageSquare).app
      (DerivedCategory.Q.obj (hilbertCubeStageComplex n))) := by
  let := HasDerivedCategory.standard (HilbertCubeTotal.{0}.Sheaf AddCommGrpCat.{0})
  let := HasDerivedCategory.standard (IntervalTop.{0}.Sheaf AddCommGrpCat.{0})
  let := HasDerivedCategory.standard (HilbertCubeTop.{0}.Sheaf AddCommGrpCat.{0})
  let := HasDerivedCategory.standard (HilbertCubePoint.{0}.Sheaf AddCommGrpCat.{0})
  have hLHS : IsZero ((derivedPullback hilbertCubeZeroIncl.{0}).obj
      (Rp.obj (DerivedCategory.Q.obj (hilbertCubeStageComplex n)))) :=
    (isZero_derivedPullback_hilbertCubeZeroIncl_pushforward_stage n).of_iso
      ((derivedPullback hilbertCubeZeroIncl.{0}).mapIso
        (rightAdjointObjIsoOfIsKInjective hilbertCubeProj.{0} adjP (hilbertCubeStageComplex n)))
  have hRHS : IsZero (Rp'.obj ((derivedPullback hilbertCubeFiberIncl.{0}).obj
      (DerivedCategory.Q.obj (hilbertCubeStageComplex n)))) :=
    isZero_rightAdjoint_obj adjP' (isZero_derivedPullback_hilbertCubeFiberIncl_stage n)
  exact isIso_of_source_target_iso_zero _ hLHS.isoZero hRHS.isoZero

end BoundedBelowStageContrasts

section InducingMateAndFiberSkyscrapers

attribute [local instance] Classical.propDecidable

open DerivedProperBaseChange.KInjectiveDirectImage

set_option backward.isDefEq.respectTransparency false in
private theorem sheafPullbackSquareIso_counit {X Y X' S' : TopCat.{u}}
    {ψ' : X' ⟶ X} {π' : X' ⟶ S'} {π : X ⟶ Y} {ψ : S' ⟶ Y}
    (hcomm : ψ' ≫ π = π' ≫ ψ) (F : X'.Sheaf AddCommGrpCat.{u}) :
    let eSq : TopCat.Sheaf.pullback AddCommGrpCat.{u} ψ ⋙
          TopCat.Sheaf.pullback AddCommGrpCat.{u} π' ≅
        TopCat.Sheaf.pullback AddCommGrpCat.{u} π ⋙
          TopCat.Sheaf.pullback AddCommGrpCat.{u} ψ' :=
      (sheafPullbackCompIso π' ψ).symm ≪≫
        eqToIso (congrArg (TopCat.Sheaf.pullback AddCommGrpCat.{u}) hcomm.symm) ≪≫
        sheafPullbackCompIso ψ' π
    let pushEq : (TopCat.Sheaf.pushforward AddCommGrpCat.{u} ψ).obj
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} π').obj F) ≅
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} π).obj
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} ψ').obj F) :=
      eqToIso (congrArg (fun g : X' ⟶ Y ↦
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).obj F) hcomm.symm)
    (eSq.hom.app ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} ψ).obj
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} π').obj F)) ≫
        (TopCat.Sheaf.pullback AddCommGrpCat.{u} ψ').map
          ((TopCat.Sheaf.pullback AddCommGrpCat.{u} π).map pushEq.hom) ≫
        (TopCat.Sheaf.pullback AddCommGrpCat.{u} ψ').map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} π).counit.app
            ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} ψ').obj F)) ≫
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} ψ').counit.app F) =
      (TopCat.Sheaf.pullback AddCommGrpCat.{u} π').map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} ψ).counit.app
            ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} π').obj F)) ≫
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} π').counit.app F := by
  intro eSq pushEq
  let adjπ := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} π
  let adjψ := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} ψ
  let adjπ' := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} π'
  let adjψ' := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} ψ'
  let adj1 := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (ψ' ≫ π)
  let adj2 := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (π' ≫ ψ)
  have hc1 := Adjunction.leftAdjointUniq_hom_app_counit adj1 (adjπ.comp adjψ') F
  have hc2 : (Adjunction.leftAdjointUniq adj2 (adjψ.comp adjπ')).inv.app
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (π' ≫ ψ)).obj F) ≫ adj2.counit.app F =
      (adjψ.comp adjπ').counit.app F := by
    erw [Adjunction.leftAdjointUniq_inv_app]
    exact Adjunction.leftAdjointUniq_hom_app_counit (adjψ.comp adjπ') adj2 F
  have hcast : ∀ {g₁ g₂ : X' ⟶ Y} (hg : g₁ = g₂),
      (eqToIso (congrArg (TopCat.Sheaf.pullback AddCommGrpCat.{u}) hg)).hom.app
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} g₁).obj F) ≫
        (TopCat.Sheaf.pullback AddCommGrpCat.{u} g₂).map
          (eqToIso (congrArg (fun g : X' ⟶ Y ↦
            (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).obj F) hg)).hom ≫
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g₂).counit.app F =
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g₁).counit.app F := by
    rintro g _ rfl
    simp
  have hnat : (sheafPullbackCompIso ψ' π).hom.app
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (π' ≫ ψ)).obj F) ≫
      (TopCat.Sheaf.pullback AddCommGrpCat.{u} ψ').map
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} π).map pushEq.hom) =
      (TopCat.Sheaf.pullback AddCommGrpCat.{u} (ψ' ≫ π)).map pushEq.hom ≫
        (sheafPullbackCompIso ψ' π).hom.app
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (ψ' ≫ π)).obj F) :=
    ((sheafPullbackCompIso ψ' π).hom.naturality pushEq.hom).symm
  dsimp only [eSq, Iso.trans_hom, NatTrans.comp_app]
  rw [Category.assoc, Category.assoc, ← Category.assoc ((sheafPullbackCompIso ψ' π).hom.app _)]
  erw [hnat]
  simp only [Category.assoc]
  change (sheafPullbackCompIso π' ψ).inv.app _ ≫
      (eqToIso (congrArg (TopCat.Sheaf.pullback AddCommGrpCat.{u}) hcomm.symm)).hom.app _ ≫
      (TopCat.Sheaf.pullback AddCommGrpCat.{u} (ψ' ≫ π)).map pushEq.hom ≫
      (sheafPullbackCompIso ψ' π).hom.app _ ≫ (adjπ.comp adjψ').counit.app F =
    (adjψ.comp adjπ').counit.app F
  dsimp only [sheafPullbackCompIso]
  erw [hc1]
  change (Adjunction.leftAdjointUniq adj2 (adjψ.comp adjπ')).inv.app
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (π' ≫ ψ)).obj F) ≫
    ((eqToIso (congrArg (TopCat.Sheaf.pullback AddCommGrpCat.{u}) hcomm.symm)).hom.app
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (π' ≫ ψ)).obj F) ≫
      (TopCat.Sheaf.pullback AddCommGrpCat.{u} (ψ' ≫ π)).map
        (eqToIso (congrArg (fun g : X' ⟶ Y ↦
          (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).obj F) hcomm.symm)).hom ≫
      adj1.counit.app F) = (adjψ.comp adjπ').counit.app F
  rw [hcast hcomm.symm]
  exact hc2

private theorem mapDerivedCategoryNatIso_app_Q {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    {F G : C₁ ⥤ C₂} [F.Additive] [G.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    (e : F ≅ G) (K : CochainComplex C₁ ℤ) :
    (mapDerivedCategoryNatIso e).hom.app (DerivedCategory.Q.obj K) =
      F.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app K) ≫
        G.mapDerivedCategoryFactors.inv.app K :=
  (Localization.liftNatTrans_app ..).trans (by simp [Localization.Lifting.iso])

private theorem mapDerivedCategoryNatIso_inv_app_Q {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    {F G : C₁ ⥤ C₂} [F.Additive] [G.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    (e : F ≅ G) (K : CochainComplex C₁ ℤ) :
    (mapDerivedCategoryNatIso e).inv.app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).inv.app K) ≫
        F.mapDerivedCategoryFactors.inv.app K :=
  (Localization.liftNatTrans_app ..).trans (by simp [Localization.Lifting.iso])

private theorem mapDerivedCategoryCompIso_inv_app_Q {C₁ C₂ C₃ : Type*}
    [Category* C₁] [Category* C₂] [Category* C₃]
    [Abelian C₁] [Abelian C₂] [Abelian C₃]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [G.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    (K : CochainComplex C₁ ℤ) :
    (F.mapDerivedCategoryCompIso G).inv.app (DerivedCategory.Q.obj K) =
      (F ⋙ G).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app K) ≫
        G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app K) := by
  apply (cancel_epi ((F.mapDerivedCategoryCompIso G).hom.app (DerivedCategory.Q.obj K))).mp
  rw [Iso.hom_inv_id_app, Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    Iso.hom_inv_id_app]
  erw [(DerivedCategory.Q (C := C₃)).map_id]
  rw [Category.id_comp, Iso.hom_inv_id_app_assoc, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id_app, G.mapDerivedCategory.map_id]
  rfl

private theorem derivedSquareIso_app_Q {C₁ C₂ C₃ C₄ : Type*}
    [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
    [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃] [HasDerivedCategory C₄]
    (F₁ : C₁ ⥤ C₂) (F₂ : C₂ ⥤ C₄) (G₁ : C₁ ⥤ C₃) (G₂ : C₃ ⥤ C₄) (H₁ H₂ : C₁ ⥤ C₄)
    [F₁.Additive] [F₂.Additive] [G₁.Additive] [G₂.Additive] [H₁.Additive] [H₂.Additive]
    [Limits.PreservesFiniteLimits F₁] [Limits.PreservesFiniteColimits F₁]
    [Limits.PreservesFiniteLimits F₂] [Limits.PreservesFiniteColimits F₂]
    [Limits.PreservesFiniteLimits G₁] [Limits.PreservesFiniteColimits G₁]
    [Limits.PreservesFiniteLimits G₂] [Limits.PreservesFiniteColimits G₂]
    [Limits.PreservesFiniteLimits H₁] [Limits.PreservesFiniteColimits H₁]
    [Limits.PreservesFiniteLimits H₂] [Limits.PreservesFiniteColimits H₂]
    (e₁ : H₁ ≅ F₁ ⋙ F₂) (e₂ : H₁ ≅ H₂) (e₃ : H₂ ≅ G₁ ⋙ G₂)
    (K : CochainComplex C₁ ℤ) :
    F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.inv.app K) ≫
      ((mapDerivedCategoryNatIso e₁ ≪≫ (F₁.mapDerivedCategoryCompIso F₂).symm).symm ≪≫
        mapDerivedCategoryNatIso e₂ ≪≫
        (mapDerivedCategoryNatIso e₃ ≪≫ (G₁.mapDerivedCategoryCompIso G₂).symm)).hom.app
        (DerivedCategory.Q.obj K) ≫
      G₂.mapDerivedCategory.map (G₁.mapDerivedCategoryFactors.hom.app K) ≫
      G₂.mapDerivedCategoryFactors.hom.app ((G₁.mapHomologicalComplex (.up ℤ)).obj K) =
      F₂.mapDerivedCategoryFactors.hom.app ((F₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (e₁.symm ≪≫ e₂ ≪≫ e₃) (.up ℤ)).hom.app K) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Category.assoc]
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj F₁ F₂ K,
    mapDerivedCategoryNatIso_inv_app_Q e₁ K,
    mapDerivedCategoryNatIso_app_Q e₂ K,
    mapDerivedCategoryNatIso_app_Q e₃ K,
    mapDerivedCategoryCompIso_inv_app_Q G₁ G₂ K]
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc (F := F₂.mapDerivedCategory),
    Iso.inv_hom_id_app, F₂.mapDerivedCategory.map_id, Category.id_comp]
  rw [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc (F := G₂.mapDerivedCategory),
    Iso.inv_hom_id_app]
  erw [G₂.mapDerivedCategory.map_id]
  rw [Category.id_comp, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  simp only [← DerivedCategory.Q.map_comp]
  refine congrArg (fun f ↦
    F₂.mapDerivedCategoryFactors.hom.app ((F₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
      DerivedCategory.Q.map f) ?_
  apply HomologicalComplex.hom_ext
  intro n
  simp

private theorem isIso_derivedBaseChangeMate_abstract {C₁ C₂ C₃ C₄ : Type*}
    [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
    [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄]
    [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃] [HasDerivedCategory C₄]
    {fLψ : C₁ ⥤ C₂} {fRψ : C₂ ⥤ C₁}
    {fLπ : C₁ ⥤ C₃} {fRπ : C₃ ⥤ C₁}
    {fLπ' : C₂ ⥤ C₄} {fRπ' : C₄ ⥤ C₂}
    {fLψ' : C₃ ⥤ C₄} {fRψ' : C₄ ⥤ C₃}
    {H₁ H₂ : C₁ ⥤ C₄}
    [fLψ.Additive] [fRψ.Additive] [fLπ.Additive] [fRπ.Additive]
    [fLπ'.Additive] [fRπ'.Additive] [fLψ'.Additive] [fRψ'.Additive]
    [H₁.Additive] [H₂.Additive]
    [Limits.PreservesFiniteLimits fLψ] [Limits.PreservesFiniteColimits fLψ]
    [Limits.PreservesFiniteLimits fLπ] [Limits.PreservesFiniteColimits fLπ]
    [Limits.PreservesFiniteLimits fLπ'] [Limits.PreservesFiniteColimits fLπ']
    [Limits.PreservesFiniteLimits fLψ'] [Limits.PreservesFiniteColimits fLψ']
    [Limits.PreservesFiniteLimits H₁] [Limits.PreservesFiniteColimits H₁]
    [Limits.PreservesFiniteLimits H₂] [Limits.PreservesFiniteColimits H₂]
    (adjSψ : fLψ ⊣ fRψ) (adjSπ : fLπ ⊣ fRπ) (adjSπ' : fLπ' ⊣ fRπ') (adjSψ' : fLψ' ⊣ fRψ')
    (e₁ : H₁ ≅ fLψ ⋙ fLπ') (e₂ : H₁ ≅ H₂) (e₃ : H₂ ≅ fLπ ⋙ fLψ')
    {Rπ : DerivedCategory C₃ ⥤ DerivedCategory C₁}
    {Rπ' : DerivedCategory C₄ ⥤ DerivedCategory C₂}
    (adjπ : fLπ.mapDerivedCategory ⊣ Rπ) (adjπ' : fLπ'.mapDerivedCategory ⊣ Rπ')
    (J : CochainComplex C₄ ℤ) [J.IsKInjective]
    (pushEq : ((fRψ.mapHomologicalComplex (.up ℤ)).obj
        ((fRπ'.mapHomologicalComplex (.up ℤ)).obj J)) ≅
      ((fRπ.mapHomologicalComplex (.up ℤ)).obj
        ((fRψ'.mapHomologicalComplex (.up ℤ)).obj J)))
    (hεψ : ∀ n : ℤ, IsIso (adjSψ.counit.app ((fRπ'.mapHomologicalComplex (.up ℤ)).obj J |>.X n)))
    (hεψ' : ∀ n : ℤ, IsIso (adjSψ'.counit.app (J.X n)))
    (hSqCounit : ∀ n : ℤ,
      (e₁.symm ≪≫ e₂ ≪≫ e₃).hom.app (fRψ.obj (fRπ'.obj (J.X n))) ≫
        fLψ'.map (fLπ.map (pushEq.hom.f n)) ≫
        fLψ'.map (adjSπ.counit.app (fRψ'.obj (J.X n))) ≫
        adjSψ'.counit.app (J.X n) =
      fLπ'.map (adjSψ.counit.app (fRπ'.obj (J.X n))) ≫
        adjSπ'.counit.app (J.X n)) :
    let dSq : fLψ.mapDerivedCategory ⋙ fLπ'.mapDerivedCategory ≅
        fLπ.mapDerivedCategory ⋙ fLψ'.mapDerivedCategory :=
      (mapDerivedCategoryNatIso e₁ ≪≫ (fLψ.mapDerivedCategoryCompIso fLπ').symm).symm ≪≫
        mapDerivedCategoryNatIso e₂ ≪≫
        (mapDerivedCategoryNatIso e₃ ≪≫ (fLπ.mapDerivedCategoryCompIso fLψ').symm)
    let mate : Rπ ⋙ fLψ.mapDerivedCategory ⟶ fLψ'.mapDerivedCategory ⋙ Rπ' :=
      (Functor.rightUnitor _).inv ≫
        Functor.whiskerLeft (Rπ ⋙ fLψ.mapDerivedCategory) adjπ'.unit ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight
          ((Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft Rπ dSq.hom ≫
            (Functor.associator _ _ _).inv ≫
            Functor.whiskerRight adjπ.counit fLψ'.mapDerivedCategory ≫
            (Functor.leftUnitor _).hom) Rπ'
    IsIso (mate.app (DerivedCategory.Q.obj
      ((fRψ'.mapHomologicalComplex (.up ℤ)).obj J))) := by
  intro dSq mate
  let I : CochainComplex C₃ ℤ := (fRψ'.mapHomologicalComplex (.up ℤ)).obj J
  have : I.IsKInjective := isKInjective_of_rightAdjoint adjSψ' J
  let Kπ' : CochainComplex C₂ ℤ := (fRπ'.mapHomologicalComplex (.up ℤ)).obj J
  let Kψ : CochainComplex C₁ ℤ := (fRψ.mapHomologicalComplex (.up ℤ)).obj Kπ'
  let Kπ : CochainComplex C₁ ℤ := (fRπ.mapHomologicalComplex (.up ℤ)).obj I
  let eπ : DerivedCategory.Q.obj Kπ ≅ Rπ.obj (DerivedCategory.Q.obj I) :=
    modelIsoRightAdjoint adjSπ I adjπ
  let eπ' : DerivedCategory.Q.obj Kπ' ≅ Rπ'.obj (DerivedCategory.Q.obj J) :=
    modelIsoRightAdjoint adjSπ' J adjπ'
  let εψ : (fLψ.mapHomologicalComplex (.up ℤ)).obj Kψ ⟶ Kπ' :=
    (complexAdjunction adjSψ (.up ℤ)).counit.app Kπ'
  let εψ' : (fLψ'.mapHomologicalComplex (.up ℤ)).obj I ⟶ J :=
    (complexAdjunction adjSψ' (.up ℤ)).counit.app J
  have : IsIso εψ := by
    have (n : ℤ) : IsIso (εψ.f n) := hεψ n
    exact HomologicalComplex.Hom.isIso_of_components εψ
  have : IsIso εψ' := by
    have (n : ℤ) : IsIso (εψ'.f n) := hεψ' n
    exact HomologicalComplex.Hom.isIso_of_components εψ'
  let eSrc : DerivedCategory.Q.obj ((fLψ.mapHomologicalComplex (.up ℤ)).obj Kψ) ≅
      fLψ.mapDerivedCategory.obj (Rπ.obj (DerivedCategory.Q.obj I)) :=
    (fLψ.mapDerivedCategoryFactors.app Kψ).symm ≪≫
      fLψ.mapDerivedCategory.mapIso (DerivedCategory.Q.mapIso pushEq ≪≫ eπ)
  let eTgt : Rπ'.obj (fLψ'.mapDerivedCategory.obj (DerivedCategory.Q.obj I)) ≅
      Rπ'.obj (DerivedCategory.Q.obj J) :=
    Rπ'.mapIso (fLψ'.mapDerivedCategoryFactors.app I ≪≫ DerivedCategory.Q.mapIso (asIso εψ'))
  let isoDirect : DerivedCategory.Q.obj ((fLψ.mapHomologicalComplex (.up ℤ)).obj Kψ) ≅
      Rπ'.obj (DerivedCategory.Q.obj J) :=
    DerivedCategory.Q.mapIso (asIso εψ) ≪≫ eπ'
  suffices hEq : eSrc.hom ≫ mate.app (DerivedCategory.Q.obj I) ≫ eTgt.hom = isoDirect.hom by
    have hComp : IsIso (eSrc.hom ≫ mate.app (DerivedCategory.Q.obj I) ≫ eTgt.hom) := by
      rw [hEq]; infer_instance
    have hMid : IsIso (mate.app (DerivedCategory.Q.obj I) ≫ eTgt.hom) :=
      IsIso.of_isIso_comp_left eSrc.hom _
    exact IsIso.of_isIso_comp_right _ eTgt.hom
  have hMateCounit (A : DerivedCategory C₃) :
      fLπ'.mapDerivedCategory.map (mate.app A) ≫ adjπ'.counit.app (fLψ'.mapDerivedCategory.obj A) =
        dSq.hom.app (Rπ.obj A) ≫ fLψ'.mapDerivedCategory.map (adjπ.counit.app A) := by
    dsimp only [mate]
    simp only [NatTrans.comp_app, Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.comp_obj, Functor.id_obj, Category.id_comp,
      CategoryTheory.Functor.map_comp, Category.assoc]
    erw [Rπ'.map_id, fLπ'.mapDerivedCategory.map_id]
    rw [Category.id_comp]
    erw [adjπ'.counit.naturality, adjπ'.counit.naturality_assoc]
    rw [← Category.assoc, adjπ'.left_triangle_components, Category.id_comp]
    rfl
  apply (adjπ'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc]
  have hRHS : fLπ'.mapDerivedCategory.map isoDirect.hom ≫
        adjπ'.counit.app (DerivedCategory.Q.obj J) =
      fLπ'.mapDerivedCategoryFactors.hom.app ((fLψ.mapHomologicalComplex (.up ℤ)).obj Kψ) ≫
        DerivedCategory.Q.map ((fLπ'.mapHomologicalComplex (.up ℤ)).map εψ ≫
          (complexAdjunction adjSπ' (.up ℤ)).counit.app J) := by
    change fLπ'.mapDerivedCategory.map (DerivedCategory.Q.map εψ ≫ eπ'.hom) ≫
      adjπ'.counit.app (DerivedCategory.Q.obj J) = _
    rw [CategoryTheory.Functor.map_comp, Category.assoc, modelIsoRightAdjoint_counit adjSπ' J adjπ']
    dsimp only [modelCounit]
    rw [fLπ'.mapDerivedCategoryFactors_hom_naturality_assoc, ← DerivedCategory.Q.map_comp]
  rw [hRHS]
  have hTgt : fLπ'.mapDerivedCategory.map eTgt.hom ≫ adjπ'.counit.app (DerivedCategory.Q.obj J) =
      adjπ'.counit.app (fLψ'.mapDerivedCategory.obj (DerivedCategory.Q.obj I)) ≫
        fLψ'.mapDerivedCategoryFactors.hom.app I ≫ DerivedCategory.Q.map εψ' := by
    change fLπ'.mapDerivedCategory.map (Rπ'.map (fLψ'.mapDerivedCategoryFactors.hom.app I ≫
      DerivedCategory.Q.map εψ')) ≫ adjπ'.counit.app (DerivedCategory.Q.obj J) = _
    exact adjπ'.counit.naturality _
  rw [hTgt, ← Category.assoc (fLπ'.mapDerivedCategory.map (mate.app _)),
    hMateCounit (DerivedCategory.Q.obj I)]
  change fLπ'.mapDerivedCategory.map (fLψ.mapDerivedCategoryFactors.inv.app Kψ ≫
      fLψ.mapDerivedCategory.map (DerivedCategory.Q.map pushEq.hom ≫ eπ.hom)) ≫
      (dSq.hom.app (Rπ.obj (DerivedCategory.Q.obj I)) ≫
      fLψ'.mapDerivedCategory.map (adjπ.counit.app (DerivedCategory.Q.obj I))) ≫
      fLψ'.mapDerivedCategoryFactors.hom.app I ≫ DerivedCategory.Q.map εψ' = _
  rw [CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  have hNatSq : fLπ'.mapDerivedCategory.map
        (fLψ.mapDerivedCategory.map (DerivedCategory.Q.map pushEq.hom ≫ eπ.hom)) ≫
      dSq.hom.app (Rπ.obj (DerivedCategory.Q.obj I)) =
      dSq.hom.app (DerivedCategory.Q.obj Kψ) ≫
        fLψ'.mapDerivedCategory.map
          (fLπ.mapDerivedCategory.map (DerivedCategory.Q.map pushEq.hom ≫ eπ.hom)) :=
    dSq.hom.naturality (DerivedCategory.Q.map pushEq.hom ≫ eπ.hom)
  rw [← Category.assoc (fLπ'.mapDerivedCategory.map (fLψ.mapDerivedCategory.map _)), hNatSq]
  simp only [Category.assoc]
  have hMid : fLψ'.mapDerivedCategory.map
        (fLπ.mapDerivedCategory.map (DerivedCategory.Q.map pushEq.hom ≫ eπ.hom)) ≫
        fLψ'.mapDerivedCategory.map (adjπ.counit.app (DerivedCategory.Q.obj I)) =
      fLψ'.mapDerivedCategory.map (fLπ.mapDerivedCategoryFactors.hom.app Kψ) ≫
        fLψ'.mapDerivedCategory.map (DerivedCategory.Q.map
          ((fLπ.mapHomologicalComplex (.up ℤ)).map pushEq.hom ≫
            (complexAdjunction adjSπ (.up ℤ)).counit.app I)) := by
    rw [← fLψ'.mapDerivedCategory.map_comp, fLπ.mapDerivedCategory.map_comp, Category.assoc,
      modelIsoRightAdjoint_counit adjSπ I adjπ]
    dsimp only [modelCounit]
    rw [fLπ.mapDerivedCategoryFactors_hom_naturality_assoc, ← DerivedCategory.Q.map_comp,
      fLψ'.mapDerivedCategory.map_comp]
  have hSq := reassoc_of% (derivedSquareIso_app_Q fLψ fLπ' fLπ fLψ' H₁ H₂ e₁ e₂ e₃ Kψ)
  rw [reassoc_of% hMid, fLψ'.mapDerivedCategoryFactors_hom_naturality_assoc,
    ← DerivedCategory.Q.map_comp, hSq]
  simp only [← DerivedCategory.Q.map_comp]
  refine congrArg (fun f ↦
    fLπ'.mapDerivedCategoryFactors.hom.app ((fLψ.mapHomologicalComplex (.up ℤ)).obj Kψ) ≫
      DerivedCategory.Q.map f) ?_
  apply HomologicalComplex.hom_ext
  intro n
  simpa [Category.assoc, CategoryTheory.Functor.map_comp, complexAdjunction, εψ, εψ',
    Kψ, Kπ', I] using hSqCounit n

/-- **General inducing-pushforward base change mate isomorphism**: for any commutative square
`ψ' ≫ π = π' ≫ ψ` in `TopCat.{u}` whose vertical maps `ψ` and `ψ'` are inducing (in particular,
closed embeddings), and for any K-injective cochain complex `J` on `X'`, the derived proper base
change mate `ψ^* Rπ_* ⟶ Rπ'_* ψ'^*` is an isomorphism at `Q(ψ'_* J)`. -/
theorem isIso_derivedBaseChangeMate_pushforward_of_isInducing {X Y X' S' : TopCat.{u}}
    {ψ' : X' ⟶ X} {π' : X' ⟶ S'} {π : X ⟶ Y} {ψ : S' ⟶ Y}
    (hcomm : ψ' ≫ π = π' ≫ ψ) (hψ : IsInducing ψ) (hψ' : IsInducing ψ')
    [HasDerivedCategory.{w₁} (Y.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (X.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (S'.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{v} (X'.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (X.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (Y.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (X'.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (S'.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback π ⊣ Rπ)
    (adjπ' : derivedPullback π' ⊣ Rπ')
    (J : CochainComplex (X'.Sheaf AddCommGrpCat.{u}) ℤ) [J.IsKInjective] :
    IsIso ((derivedBaseChangeMate hcomm adjπ adjπ').app
      (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} ψ').mapHomologicalComplex (.up ℤ)).obj J))) := by
  let pushEq :
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} ψ).mapHomologicalComplex (.up ℤ)).obj
          (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} π').mapHomologicalComplex (.up ℤ)).obj J) ≅
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} π).mapHomologicalComplex (.up ℤ)).obj
          (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} ψ').mapHomologicalComplex (.up ℤ)).obj J) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ eqToIso (congrArg (fun g : X' ⟶ Y ↦
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).obj (J.X n)) hcomm.symm))
      (fun i j _ ↦ by
        have hcomp : ∀ {g₁ g₂ : X' ⟶ Y} (hg : g₁ = g₂),
            (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g₁).map (J.d i j) ≫
              (eqToIso (congrArg (fun g : X' ⟶ Y ↦
                (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).obj (J.X j)) hg)).hom =
            (eqToIso (congrArg (fun g : X' ⟶ Y ↦
              (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).obj (J.X i)) hg)).hom ≫
              (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g₂).map (J.d i j) := by
          rintro g _ rfl
          simp
        exact (hcomp hcomm.symm).symm)
  exact isIso_derivedBaseChangeMate_abstract
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} ψ)
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} π)
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} π')
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} ψ')
    (sheafPullbackCompIso π' ψ)
    (eqToIso (congrArg (TopCat.Sheaf.pullback AddCommGrpCat.{u}) hcomm.symm))
    (sheafPullbackCompIso ψ' π)
    adjπ adjπ' J pushEq
    (fun n ↦ isIso_pullbackPushforward_counit_of_isInducing hψ _)
    (fun n ↦ isIso_pullbackPushforward_counit_of_isInducing hψ' _)
    (fun n ↦ sheafPullbackSquareIso_counit hcomm (J.X n))

/-- Moving bounded-below K-injective degree-`0` skyscraper complex at `(q, 0) ∈ Q × [0, 1]`. -/
@[expose] def hilbertCubeFiberSkyscraper (q : HilbertCubeU.{u}) (A : AddCommGrpCat.{u}) :
    CochainComplex (HilbertCubeTotal.{u}.Sheaf AddCommGrpCat.{u}) ℤ :=
  (HomologicalComplex.single _ (.up ℤ) 0).obj
    (_root_.skyscraperSheaf (X := HilbertCubeTotal.{u}) (q, ULift.up (0 : unitInterval)) A)

instance instIsStrictlyGE_hilbertCubeFiberSkyscraper (q : HilbertCubeU.{u})
    (A : AddCommGrpCat.{u}) : (hilbertCubeFiberSkyscraper.{u} q A).IsStrictlyGE 0 := by
  refine ⟨fun i hi ↦ ?_⟩
  have hne : i ≠ 0 := by
    intro h0; subst h0
    exact hi 0 rfl
  dsimp [hilbertCubeFiberSkyscraper]
  exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hne

instance instIsKInjective_hilbertCubeFiberSkyscraper (q : HilbertCubeU.{u})
    (A : AddCommGrpCat.{u}) [Injective A] : (hilbertCubeFiberSkyscraper.{u} q A).IsKInjective := by
  have : ∀ n : ℤ, Injective ((hilbertCubeFiberSkyscraper.{u} q A).X n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      dsimp [hilbertCubeFiberSkyscraper]
      exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).symm inferInstance
    · exact Injective.of_iso
        ((HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).isoZero.symm) inferInstance
  exact CochainComplex.isKInjective_of_injective (hilbertCubeFiberSkyscraper.{u} q A) 0

/-- **Moving nonzero bounded-below positive contrast on compact Hausdorff `Q × [0, 1]` (sides
isomorphism)**: for every point `q : HilbertCubeU.{u}` and injective abelian group
`A : AddCommGrpCat.{u}`, both sides of proper base change on `hilbertCubeFiberSkyscraper q A` are
canonically isomorphic to `(DerivedCategory.singleFunctor _ 0).obj (_root_.skyscraperSheaf
PUnit.unit A)` (which is nonzero whenever `¬ IsZero A` by `not_isZero_single_pointSkyscraper`). -/
def iso_hilbertCube_derivedBaseChange_sides_fiberSkyscraper
    (q : HilbertCubeU.{u}) (A : AddCommGrpCat.{u}) [Injective A]
    [HasDerivedCategory.{w₁} (IntervalTop.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (HilbertCubeTotal.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (HilbertCubePoint.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{v} (HilbertCubeTop.{u}.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (HilbertCubeTotal.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (IntervalTop.{u}.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (HilbertCubeTop.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (HilbertCubePoint.{u}.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback hilbertCubeProj.{u} ⊣ Rπ)
    (adjπ' : derivedPullback hilbertCubeFiberProj.{u} ⊣ Rπ') :
    (derivedPullback hilbertCubeZeroIncl.{u}).obj
        (Rπ.obj (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} q A))) ≅
      Rπ'.obj ((derivedPullback hilbertCubeFiberIncl.{u}).obj
        (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} q A))) := by
  let ptSky := (DerivedCategory.singleFunctor (HilbertCubePoint.{u}.Sheaf AddCommGrpCat.{u}) 0).obj
    (_root_.skyscraperSheaf (X := HilbertCubePoint.{u}) PUnit.unit A)
  have hLHS : (derivedPullback hilbertCubeZeroIncl.{u}).obj
      (Rπ.obj (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} q A))) ≅ ptSky :=
    (derivedPullback hilbertCubeZeroIncl.{u}).mapIso
      (rightAdjointObjIsoOfIsKInjective hilbertCubeProj.{u} adjπ
        (hilbertCubeFiberSkyscraper.{u} q A)) ≪≫
    (derivedPullback hilbertCubeZeroIncl.{u}).mapIso (DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} hilbertCubeProj.{u}) (.up ℤ) 0).app _ ≪≫
        (HomologicalComplex.single _ (.up ℤ) 0).mapIso
          (pushforwardSkyscraperIso hilbertCubeProj.{u} (q, ULift.up (0 : unitInterval)) A))) ≪≫
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u}
      hilbertCubeZeroIncl.{u}).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (pullbackSkyscraperIsoOfIsInducing isClosedEmbedding_hilbertCubeZeroIncl.isInducing
        PUnit.unit A)
  let qSky : CochainComplex (HilbertCubeTop.{u}.Sheaf AddCommGrpCat.{u}) ℤ :=
    (HomologicalComplex.single _ (.up ℤ) 0).obj
      (_root_.skyscraperSheaf (X := HilbertCubeTop.{u}) q A)
  have hQKInj : qSky.IsKInjective := by
    have : ∀ n : ℤ, Injective (qSky.X n) := by
      intro n
      by_cases hn : n = 0
      · subst hn
        exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).symm inferInstance
      · exact Injective.of_iso
          ((HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).isoZero.symm) inferInstance
    exact CochainComplex.isKInjective_of_injective qSky 0
  have hRHS : Rπ'.obj ((derivedPullback hilbertCubeFiberIncl.{u}).obj
      (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} q A))) ≅ ptSky :=
    Rπ'.mapIso
      (((TopCat.Sheaf.pullback AddCommGrpCat.{u}
          hilbertCubeFiberIncl.{u}).mapDerivedCategorySingleFunctor 0).app _ ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso
          (pullbackSkyscraperIsoOfIsInducing isClosedEmbedding_hilbertCubeFiberIncl.isInducing
            q A)) ≪≫
    @rightAdjointObjIsoOfIsKInjective _ _ hilbertCubeFiberProj.{u} _ _ _ adjπ' qSky hQKInj ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} hilbertCubeFiberProj.{u}) (.up ℤ) 0).app _ ≪≫
        (HomologicalComplex.single _ (.up ℤ) 0).mapIso
          (pushforwardSkyscraperIso hilbertCubeFiberProj.{u} q A))
  exact hLHS ≪≫ hRHS.symm

/-- **Moving nonzero bounded-below positive contrast on compact Hausdorff `Q × [0, 1]` (actual mate
isomorphism)**: for every `q : HilbertCubeU.{u}`, injective `A : AddCommGrpCat.{u}`, and pair of
global right adjoints `π^* ⊣ Rπ`, `π'^* ⊣ Rπ'`, the canonical proper base change mate
`(derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ').app (Q(hilbertCubeFiberSkyscraper q A))`
IS an isomorphism (with nonzero sides whenever `¬ IsZero A`). -/
theorem isIso_hilbertCube_derivedBaseChangeMate_fiberSkyscraper
    (q : HilbertCubeU.{u}) (A : AddCommGrpCat.{u}) [Injective A]
    [HasDerivedCategory.{w₁} (IntervalTop.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w₂} (HilbertCubeTotal.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{w} (HilbertCubePoint.{u}.Sheaf AddCommGrpCat.{u})]
    [HasDerivedCategory.{v} (HilbertCubeTop.{u}.Sheaf AddCommGrpCat.{u})]
    {Rπ : DerivedCategory (HilbertCubeTotal.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (IntervalTop.{u}.Sheaf AddCommGrpCat.{u})}
    {Rπ' : DerivedCategory (HilbertCubeTop.{u}.Sheaf AddCommGrpCat.{u}) ⥤
      DerivedCategory (HilbertCubePoint.{u}.Sheaf AddCommGrpCat.{u})}
    (adjπ : derivedPullback hilbertCubeProj.{u} ⊣ Rπ)
    (adjπ' : derivedPullback hilbertCubeFiberProj.{u} ⊣ Rπ') :
    IsIso ((derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ').app
      (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} q A))) := by
  let qSky : CochainComplex (HilbertCubeTop.{u}.Sheaf AddCommGrpCat.{u}) ℤ :=
    (HomologicalComplex.single _ (.up ℤ) 0).obj
      (_root_.skyscraperSheaf (X := HilbertCubeTop.{u}) q A)
  have : qSky.IsKInjective := by
    have : ∀ n : ℤ, Injective (qSky.X n) := by
      intro n
      by_cases hn : n = 0
      · subst hn
        exact Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).symm inferInstance
      · exact Injective.of_iso
          ((HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).isoZero.symm) inferInstance
    exact CochainComplex.isKInjective_of_injective qSky 0
  let eComplex :
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} hilbertCubeFiberIncl.{u}).mapHomologicalComplex
        (.up ℤ)).obj qSky ≅ hilbertCubeFiberSkyscraper.{u} q A :=
    (HomologicalComplex.singleMapHomologicalComplex
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} hilbertCubeFiberIncl.{u}) (.up ℤ) 0).app _ ≪≫
      (HomologicalComplex.single _ (.up ℤ) 0).mapIso
        (pushforwardSkyscraperIso hilbertCubeFiberIncl.{u} q A)
  have : IsIso ((derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ').app
      (DerivedCategory.Q.obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{u}
          hilbertCubeFiberIncl.{u}).mapHomologicalComplex (.up ℤ)).obj qSky))) :=
    isIso_derivedBaseChangeMate_pushforward_of_isInducing hilbertCubeSquare_comm
      isClosedEmbedding_hilbertCubeZeroIncl.isInducing
      isClosedEmbedding_hilbertCubeFiberIncl.isInducing adjπ adjπ' qSky
  have hnat := (derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ').naturality
    (DerivedCategory.Q.map eComplex.hom)
  have hComp : IsIso ((Rπ ⋙ derivedPullback hilbertCubeZeroIncl.{u}).map
      (DerivedCategory.Q.map eComplex.hom) ≫
      (derivedBaseChangeMate hilbertCubeSquare_comm adjπ adjπ').app
        (DerivedCategory.Q.obj (hilbertCubeFiberSkyscraper.{u} q A))) := by
    rw [hnat]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((Rπ ⋙ derivedPullback hilbertCubeZeroIncl.{u}).map (DerivedCategory.Q.map eComplex.hom)) _

end InducingMateAndFiberSkyscrapers

end
end HilbertCubeDerivedProperBaseChange
end HigherToposTheory
