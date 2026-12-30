module

public import HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
public import HigherToposTheory.Chapter6.RelativeHomotopyKanBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyKanBoundary
public import HigherToposTheory.Chapter6.RelativeHomotopyDegreeOne
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeOne
public import HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
public import HigherToposTheory.Chapter6.OriginalHemisphere.CommonBoundaryStrictRepresented
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonBoundaryStrictRepresented
public import HigherToposTheory.Chapter6.OriginalHemisphere.OriginalHemisphereStrictSlice
import all HigherToposTheory.Chapter6.OriginalHemisphere.OriginalHemisphereStrictSlice
public import HigherToposTheory.Chapter6.OriginalHemisphere.CommonDegreeOneFiberAction
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonDegreeOneFiberAction
public import HigherToposTheory.Chapter6.KanSliceNerveAdjoints

/-!
# Fiberwise long exactness and pointed-set tail in the strict Kan slice model

For a composable pair of Kan fibrations `p : X ⟶ Y` and `q : Y ⟶ Z` between Kan
complexes, [HTT Remark 6.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678)
(April 2017, printed p. 660) identifies the terms of the relative homotopy
sequence before `0`-truncation in `KanSlice X` with:
- `strictEvaluatedEquator p n` (presenting `π_n(f)`),
- `strictEvaluatedEquator (p ≫ q) n` (presenting `π_n(g ∘ f)`), and
- `(kanPullback p).obj (strictEvaluatedEquator q n)` (presenting `f^* π_n(g)`,
  definitionally `strictSourceProduct p q i` when `n = i + 1`).

This module constructs the strict pointed morphisms in `KanSlice X` connecting
these terms in every degree `n ≥ 0`, proves fiberwise exactness on `π₀` over
every base vertex `a : Δ[0] ⟶ X` at all three positions (for all `n ≥ 1` as
well as the pointed-set tail at `n = 0`), and proves that at degree zero the
fibers of `π₀(F_p) → π₀(F_{p ≫ q})` are the orbits of
`degreeOneFiberComponentAction`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd whiskerLeft_fst whiskerLeft_snd
  whiskerRight_fst whiskerRight_snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open KanSliceBaseChange

local instance kanQuillenModelCategory_kanExactness : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

section StrictMaps

variable {X Y Z : SSet.{u}}

/-- The terminal object `𝟙 X` in `Over X`. -/
abbrev strictUnitOver (X : SSet.{u}) : Over X :=
  Over.mk (𝟙 X)

/-- The terminal object `𝟙 X` in `KanSlice X`. -/
def strictUnitSlice (X : SSet.{u}) : KanSlice X :=
  ⟨strictUnitOver X, by change Fibration (𝟙 X); infer_instance⟩

/-- Underlying `Over X` object of `strictEvaluatedEquator p n`, exposed at reducible
transparency so it composes seamlessly with `strictTargetComparison`. -/
abbrev strictEquatorOver (p : X ⟶ Y) (n : ℕ) : Over X :=
  Over.mk (relativeEvaluation p (SSet.const (boundaryLastVertex n)) ≫
    pointCotensorNatIso.hom.app X)

/-- Underlying `Over X` object of `(kanPullback p).obj (strictEvaluatedEquator q n)`
(at `n = i + 1`, this is `(strictSourceProduct p q i).val`). -/
abbrev strictPulledBackEquatorOver (p : X ⟶ Y) (q : Y ⟶ Z) (n : ℕ) : Over X :=
  (Over.pullback p).obj (strictEquatorOver q n)

/-- Underlying `Over X` object of `strictHemisphereSource p q i`. -/
abbrev strictHemisphereSourceOver (p : X ⟶ Y) (q : Y ⟶ Z) (i : ℕ) : Over X :=
  Over.mk (liftedSphereLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X)

/-- Underlying `Over X` object of `strictHemisphereTarget p q i`. -/
abbrev strictHemisphereTargetOver (p : X ⟶ Y) (q : Y ⟶ Z) (i : ℕ) : Over X :=
  Over.mk (liftedEquatorOverLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X)

/-- Postcompose the constant base value of a relative cotensor along `q : Y ⟶ Z`,
retaining the literal diagram in `X`. -/
def relativeCotensorMapBase (p : X ⟶ Y) (q : Y ⟶ Z) (K : SSet.{u}) :
    relativeCotensor p K ⟶ relativeCotensor (p ≫ q) K :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (ihom (Δ[0] : SSet.{u})).map q) (by
    rw [Functor.map_comp, ← Category.assoc, pullback.condition, Category.assoc,
      ← (pre (stdSimplex.isTerminalObj₀.from K)).naturality q, Category.assoc])

@[reassoc (attr := simp)]
theorem relativeCotensorMapBase_fst (p : X ⟶ Y) (q : Y ⟶ Z) (K : SSet.{u}) :
    relativeCotensorMapBase p q K ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relativeCotensorMapBase_snd (p : X ⟶ Y) (q : Y ⟶ Z) (K : SSet.{u}) :
    relativeCotensorMapBase p q K ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (ihom (Δ[0] : SSet.{u})).map q :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem relativeCotensorMapBase_evaluation (p : X ⟶ Y) (q : Y ⟶ Z)
    {K : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ K) :
    relativeCotensorMapBase p q K ≫ relativeEvaluation (p ≫ q) b = relativeEvaluation p b := by
  dsimp only [relativeEvaluation]
  rw [relativeCotensorMapBase_fst_assoc]

@[reassoc]
theorem relativeCotensorPoint_mapBase (p : X ⟶ Y) (q : Y ⟶ Z) (K : SSet.{u}) :
    relativeCotensorPoint p K ≫ relativeCotensorMapBase p q K = relativeCotensorPoint (p ≫ q) K := by
  apply pullback.hom_ext
  · simp [relativeCotensorPoint, relativeCotensorMapBase]
  · simp [relativeCotensorPoint, relativeCotensorMapBase, Functor.map_comp]

@[reassoc]
theorem relativeCotensorPoint_postcompose (p : X ⟶ Y) (q : Y ⟶ Z) (K : SSet.{u}) :
    relativeCotensorPoint (p ≫ q) K ≫ relativeCotensorPostcompose p q K =
      (ihom (Δ[0] : SSet.{u})).map p ≫ relativeCotensorPoint q K := by
  apply pullback.hom_ext
  · rw [Category.assoc, relativeCotensorPostcompose_fst, relativeCotensorPoint_fst_assoc,
      Category.assoc, relativeCotensorPoint_fst]
    exact ((pre (stdSimplex.isTerminalObj₀.from K)).naturality p).symm
  · simp [relativeCotensorPoint, relativeCotensorPostcompose, Functor.map_comp]

@[reassoc]
theorem relativeCotensorMapBase_postcompose (p : X ⟶ Y) (q : Y ⟶ Z) (K : SSet.{u}) :
    relativeCotensorMapBase p q K ≫ relativeCotensorPostcompose p q K =
      pullback.snd _ _ ≫ relativeCotensorPoint q K := by
  apply pullback.hom_ext
  · rw [Category.assoc, relativeCotensorPostcompose_fst, relativeCotensorMapBase_fst_assoc,
      Category.assoc, relativeCotensorPoint_fst]
    exact pullback.condition
  · simp [relativeCotensorPostcompose, relativeCotensorMapBase, relativeCotensorPoint]

@[reassoc]
theorem relativeCotensorPostcompose_evaluation (p : X ⟶ Y) (q : Y ⟶ Z)
    {K : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ K) :
    relativeCotensorPostcompose p q K ≫ relativeEvaluation q b =
      relativeEvaluation (p ≫ q) b ≫ (ihom (Δ[0] : SSet.{u})).map p := by
  dsimp only [relativeEvaluation, pointEvaluation]
  rw [relativeCotensorPostcompose_fst_assoc, (pre b).naturality p, Category.assoc]

variable (p : X ⟶ Y) (q : Y ⟶ Z)

/-- The canonical basepoint section `𝟙 X ⟶ strictEquatorOver p n` in `Over X`. -/
def strictEquatorPoint (n : ℕ) :
    strictUnitOver X ⟶ strictEquatorOver p n :=
  Over.homMk (pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint p (Equator n)) (by
    change (pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint p (Equator n)) ≫
      (relativeEvaluation p (SSet.const (boundaryLastVertex n)) ≫ pointCotensorNatIso.hom.app X) = 𝟙 X
    rw [Category.assoc, ← Category.assoc (relativeCotensorPoint p (Equator n)),
      relativeCotensorPoint_evaluation, Category.id_comp]
    exact Iso.inv_hom_id_app pointCotensorNatIso X)

/-- The canonical basepoint section `𝟙 X ⟶ strictPulledBackEquatorOver p q n` in `Over X`. -/
def strictPulledBackEquatorPoint (n : ℕ) :
    strictUnitOver X ⟶ strictPulledBackEquatorOver p q n :=
  Over.homMk (pullback.lift
    (p ≫ pointCotensorNatIso.inv.app Y ≫ relativeCotensorPoint q (Equator n)) (𝟙 X) (by
      change (p ≫ pointCotensorNatIso.inv.app Y ≫ relativeCotensorPoint q (Equator n)) ≫
        (relativeEvaluation q (SSet.const (boundaryLastVertex n)) ≫ pointCotensorNatIso.hom.app Y) =
        𝟙 X ≫ p
      rw [Category.id_comp, Category.assoc, Category.assoc,
        ← Category.assoc (relativeCotensorPoint q (Equator n)),
        relativeCotensorPoint_evaluation, Category.id_comp, Iso.inv_hom_id_app]
      exact Category.comp_id p))
    (pullback.lift_snd _ _ _)

/-- The canonical basepoint section of `strictHemisphereSourceOver p q i` in `Over X`. -/
def strictHemisphereSourcePoint (i : ℕ) :
    strictUnitOver X ⟶ strictHemisphereSourceOver p q i :=
  Over.homMk (pointCotensorNatIso.inv.app X ≫ liftedSpherePoint p q i) (by
    change (pointCotensorNatIso.inv.app X ≫ liftedSpherePoint p q i) ≫
      (liftedSphereLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X) = 𝟙 X
    have hEval : liftedSpherePoint p q i ≫ liftedSphereLastEvaluation p q i = 𝟙 _ := by
      dsimp only [liftedSpherePoint, liftedSphereLastEvaluation]
      rw [pullback.lift_fst_assoc, constantFamily_pointEvaluation]
    rw [Category.assoc, ← Category.assoc (liftedSpherePoint p q i), hEval, Category.id_comp]
    exact Iso.inv_hom_id_app pointCotensorNatIso X)

/-- The canonical basepoint section of `strictHemisphereTargetOver p q i` in `Over X`. -/
def strictHemisphereTargetPoint (i : ℕ) :
    strictUnitOver X ⟶ strictHemisphereTargetOver p q i :=
  Over.homMk (pointCotensorNatIso.inv.app X ≫ liftedEquatorOverPoint p q i) (by
    change (pointCotensorNatIso.inv.app X ≫ liftedEquatorOverPoint p q i) ≫
      (liftedEquatorOverLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X) = 𝟙 X
    rw [Category.assoc, ← Category.assoc (liftedEquatorOverPoint p q i),
      liftedEquatorOverPoint_lastEvaluation, Category.id_comp]
    exact Iso.inv_hom_id_app pointCotensorNatIso X)

/-- The strict map `π̃_n(p) ⟶ π̃_n(p ≫ q)` in `Over X` for all `n ≥ 0`. -/
def strictInclusionMap (n : ℕ) :
    strictEquatorOver p n ⟶ strictEquatorOver (p ≫ q) n :=
  Over.homMk (relativeCotensorMapBase p q (Equator n)) (by
    change relativeCotensorMapBase p q (Equator n) ≫
      (relativeEvaluation (p ≫ q) (SSet.const (boundaryLastVertex n)) ≫
        pointCotensorNatIso.hom.app X) = _
    rw [← Category.assoc, relativeCotensorMapBase_evaluation]
    rfl)

/-- The strict map `π̃_n(p ≫ q) ⟶ p^* π̃_n(q)` in `Over X` for all `n ≥ 0`. -/
def strictPostcomposeMap (n : ℕ) :
    strictEquatorOver (p ≫ q) n ⟶ strictPulledBackEquatorOver p q n :=
  Over.homMk (pullback.lift
    (relativeCotensorPostcompose p q (Equator n))
    (relativeEvaluation (p ≫ q) (SSet.const (boundaryLastVertex n)) ≫
      pointCotensorNatIso.hom.app X) (by
      change relativeCotensorPostcompose p q (Equator n) ≫
        (relativeEvaluation q (SSet.const (boundaryLastVertex n)) ≫ pointCotensorNatIso.hom.app Y) =
        (relativeEvaluation (p ≫ q) (SSet.const (boundaryLastVertex n)) ≫
          pointCotensorNatIso.hom.app X) ≫ p
      rw [← Category.assoc, relativeCotensorPostcompose_evaluation, Category.assoc,
        pointCotensorNatIso.hom.naturality p]
      rfl))
    (pullback.lift_snd _ _ _)

/-- The strict map `π̃_{i+1}(p ≫ q) ⟶ strictHemisphereSourceOver p q i` in `Over X`. -/
def strictCompositeToHemisphereSource (i : ℕ) :
    strictEquatorOver (p ≫ q) (i + 1) ⟶ strictHemisphereSourceOver p q i :=
  Over.homMk (compositeSphereMap p q i) (by
    change compositeSphereMap p q i ≫
      (liftedSphereLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X) = _
    rw [← Category.assoc, compositeSphereMap_lastEvaluation]
    rfl)

/-- Composing `strictCompositeToHemisphereSource` with `strictSourcePullbackComparison`
recovers `strictPostcomposeMap` at degree `i + 1` on the nose in `Over X`. -/
theorem strictCompositeToHemisphereSource_pullbackComparison (i : ℕ) :
    strictCompositeToHemisphereSource p q i ≫ strictSourcePullbackComparison p q i =
      strictPostcomposeMap p q (i + 1) := by
  apply Over.OverMorphism.ext
  change (compositeSphereMap p q i ≫ sourceComparison p q i ≫
    (normalizedSphere_isPullback p q i).isoPullback.hom ≫ (pullbackSymmetry _ _).hom) = _
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, IsPullback.isoPullback_hom_snd,
      strictPostcomposeMap, Over.homMk_left]
    rw [← Category.assoc, compositeSphereMap_sourceComparison, pullback.lift_snd]
    exact (pullback.lift_fst _ _ _).symm
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, IsPullback.isoPullback_hom_fst,
      strictPostcomposeMap, Over.homMk_left]
    rw [← Category.assoc (compositeSphereMap p q i), compositeSphereMap_sourceComparison,
      pullback.lift_fst_assoc]
    exact (pullback.lift_snd _ _ _).symm

theorem strictEquatorPoint_inclusionMap (n : ℕ) :
    strictEquatorPoint p n ≫ strictInclusionMap p q n = strictEquatorPoint (p ≫ q) n := by
  apply Over.OverMorphism.ext
  change (pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint p (Equator n)) ≫
    relativeCotensorMapBase p q (Equator n) = _
  rw [Category.assoc, relativeCotensorPoint_mapBase]
  rfl

theorem strictEquatorPoint_postcomposeMap (n : ℕ) :
    strictEquatorPoint (p ≫ q) n ≫ strictPostcomposeMap p q n =
      strictPulledBackEquatorPoint p q n := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [strictEquatorPoint, strictPostcomposeMap, strictPulledBackEquatorPoint,
      Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_fst]
    rw [relativeCotensorPoint_postcompose,
      ← Category.assoc (pointCotensorNatIso.inv.app X), ← pointCotensorNatIso.inv.naturality p]
    rfl
  · simp only [strictPostcomposeMap, strictPulledBackEquatorPoint, Over.comp_left, Over.homMk_left,
      Category.assoc, pullback.lift_snd]
    exact Over.w (strictEquatorPoint (p ≫ q) n)

/-- The composite `strictInclusionMap p q n ≫ strictPostcomposeMap p q n` factors
strictly in `Over X` through `strictUnitOver X` and `strictPulledBackEquatorPoint p q n`. -/
theorem strictInclusionMap_postcomposeMap (n : ℕ) :
    strictInclusionMap p q n ≫ strictPostcomposeMap p q n =
      Over.homMk (strictEquatorOver p n).hom (Category.comp_id _) ≫
        strictPulledBackEquatorPoint p q n := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [strictInclusionMap, strictPostcomposeMap, strictPulledBackEquatorPoint,
      Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_fst]
    rw [relativeCotensorMapBase_postcompose]
    have hSnd : pullback.snd ((ihom (Equator n)).map p) (constantFamily (Equator n) Y) =
        relativeEvaluation p (SSet.const (boundaryLastVertex n)) ≫
          (ihom (Δ[0] : SSet.{u})).map p := by
      dsimp only [relativeEvaluation, pointEvaluation]
      rw [Category.assoc, ← (pre (SSet.const (boundaryLastVertex n))).naturality p,
        pullback.condition_assoc, constantFamily_pointEvaluation, Category.comp_id]
    rw [hSnd]
    have hNat : (ihom (Δ[0] : SSet.{u})).map p =
        pointCotensorNatIso.hom.app X ≫ p ≫ pointCotensorNatIso.inv.app Y := by
      have h1 := pointCotensorNatIso.hom.naturality p
      change (ihom (Δ[0] : SSet.{u})).map p ≫ pointCotensorNatIso.hom.app Y =
        pointCotensorNatIso.hom.app X ≫ p at h1
      rw [← Category.assoc (pointCotensorNatIso.hom.app X), ← h1, Category.assoc,
        Iso.hom_inv_id_app, Category.comp_id]
    rw [hNat]
    simp only [Category.assoc]
    rfl
  · simp only [strictInclusionMap, strictPostcomposeMap, strictPulledBackEquatorPoint,
      Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_snd]
    exact Over.w (strictInclusionMap p q n)

theorem strictHemisphereSourcePoint_pullbackComparison (i : ℕ) :
    strictHemisphereSourcePoint p q i ≫ strictSourcePullbackComparison p q i =
      strictPulledBackEquatorPoint p q (i + 1) := by
  have hComp : strictEquatorPoint (p ≫ q) (i + 1) ≫ strictCompositeToHemisphereSource p q i =
      strictHemisphereSourcePoint p q i := by
    apply Over.OverMorphism.ext
    change (pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint (p ≫ q) (Equator (i + 1))) ≫
      compositeSphereMap p q i = pointCotensorNatIso.inv.app X ≫ liftedSpherePoint p q i
    rw [Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp [relativeCotensorPoint, compositeSphereMap, liftedSpherePoint, constantFamily_pre]
    · apply pullback.hom_ext
      · simp only [Category.assoc, compositeSphereMap, liftedSpherePoint, pullback.lift_snd,
          relativeCotensorPostcompose_fst, relativeCotensorPoint_fst,
          relativeCotensorPoint_fst_assoc,
          (pre (stdSimplex.isTerminalObj₀.from (Sphere i))).naturality p]
      · simp [relativeCotensorPoint, compositeSphereMap, liftedSpherePoint,
          relativeCotensorPostcompose, Functor.map_comp]
  rw [← hComp, Category.assoc, strictCompositeToHemisphereSource_pullbackComparison,
    strictEquatorPoint_postcomposeMap]

theorem strictHemisphereSourcePoint_restriction (i : ℕ) :
    strictHemisphereSourcePoint p q i ≫ strictBoundaryRestriction p q i =
      strictHemisphereTargetPoint p q i := by
  apply Over.OverMorphism.ext
  change (pointCotensorNatIso.inv.app X ≫ liftedSpherePoint p q i) ≫ restrictionOver p q i =
    pointCotensorNatIso.inv.app X ≫ liftedEquatorOverPoint p q i
  rw [Category.assoc, liftedSpherePoint_restrictionOver]

theorem strictEquatorPoint_targetComparison (i : ℕ) :
    strictEquatorPoint p i ≫ strictTargetComparison p q i =
      strictHemisphereTargetPoint p q i := by
  apply Over.OverMorphism.ext
  change (pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint p (Equator i)) ≫
    targetComparisonOver p q i =
    pointCotensorNatIso.inv.app X ≫ liftedEquatorOverPoint p q i
  rw [Category.assoc, relativeCotensorPoint_targetComparisonOver]

end StrictMaps

section FiberExactness

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)

/-- The strict fiber of an object `A : Over X` over a vertex `a : Δ[0] ⟶ X`. -/
abbrev kanFiber (A : Over X) (a : (Δ[0] : SSet.{u}) ⟶ X) : SSet.{u} :=
  ((Over.pullback a).obj A).left

/-- The induced map on strict fibers over `a : Δ[0] ⟶ X`. -/
abbrev kanFiberMap {A B : Over X} (m : A ⟶ B) (a : (Δ[0] : SSet.{u}) ⟶ X) :
    kanFiber A a ⟶ kanFiber B a :=
  ((Over.pullback a).map m).left

/-- A section `pt : strictUnitOver X ⟶ A` over `X` determines a distinguished
basepoint vertex in `kanFiber A a` for every `a : Δ[0] ⟶ X`. -/
def kanFiberBasepoint {A : Over X} (pt : strictUnitOver X ⟶ A)
    (a : (Δ[0] : SSet.{u}) ⟶ X) : (kanFiber A a) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (a ≫ pt.left) (𝟙 (Δ[0] : SSet.{u})) (by
    rw [Category.assoc, Over.w pt]
    simp))

theorem kanFiberMap_basepoint {A B : Over X} (ptA : strictUnitOver X ⟶ A)
    (ptB : strictUnitOver X ⟶ B) (m : A ⟶ B) (hm : ptA ≫ m = ptB)
    (a : (Δ[0] : SSet.{u}) ⟶ X) :
    (kanFiberMap m a).app (op ⦋0⦌) (kanFiberBasepoint ptA a) = kanFiberBasepoint ptB a := by
  subst ptB
  dsimp only [kanFiberBasepoint]
  rw [← SSet.yonedaEquiv_comp]
  congr 1
  apply pullback.hom_ext
  · simp [kanFiberMap]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem mapπ₀_kanFiberMap_basepoint {A B : Over X} (ptA : strictUnitOver X ⟶ A)
    (ptB : strictUnitOver X ⟶ B) (m : A ⟶ B) (hm : ptA ≫ m = ptB)
    (a : (Δ[0] : SSet.{u}) ⟶ X) :
    mapπ₀ (kanFiberMap m a) (π₀.mk (kanFiberBasepoint ptA a)) = π₀.mk (kanFiberBasepoint ptB a) := by
  rw [mapπ₀_mk, kanFiberMap_basepoint ptA ptB m hm a]

theorem kanFiber_kanComplex_of_fibration (A : Over X) [Fibration A.hom]
    (a : (Δ[0] : SSet.{u}) ⟶ X) : (kanFiber A a).KanComplex := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : Fibration (pullback.snd A.hom a) :=
    (fibration_iff _).2 ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback A.hom a) (mem_fibrations _))
  exact isFibrant_of_fibration (pullback.snd A.hom a)

theorem fibration_strictEquatorOver [Fibration p] (n : ℕ) :
    Fibration (strictEquatorOver p n).hom :=
  (strictEvaluatedEquator p n).property

theorem fibration_strictPulledBackEquatorOver [Fibration q] (n : ℕ) :
    Fibration (strictPulledBackEquatorOver p q n).hom :=
  ((kanPullback p).obj (strictEvaluatedEquator q n)).property

theorem fibration_strictHemisphereSourceOver [Fibration p] [Fibration q] (i : ℕ) :
    Fibration (strictHemisphereSourceOver p q i).hom :=
  (strictHemisphereSource p q i).property

theorem fibration_strictHemisphereTargetOver [Fibration p] [Fibration q] (i : ℕ) :
    Fibration (strictHemisphereTargetOver p q i).hom :=
  (strictHemisphereTarget p q i).property

theorem weakEquivalence_kanFiberMap_sourcePullback
    [Fibration p] [Fibration q] (i : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) :
    WeakEquivalence (kanFiberMap (strictSourcePullbackComparison p q i) a) := by
  let : Fibration (liftedSphereLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X) :=
    fibration_strictHemisphereSourceOver p q i
  let : Fibration (pullback.snd (Over.mk (normalizedSphereEvaluation q i)).hom p) :=
    fibration_strictPulledBackEquatorOver p q (i + 1)
  let : WeakEquivalence (strictSourcePullbackComparison p q i).left :=
    strictSourcePullbackComparison_weakEquivalence p q i
  exact weakEquivalence_pullback_comparison a _ _ (strictSourcePullbackComparison p q i)

theorem weakEquivalence_kanFiberMap_targetComparison
    [Fibration p] [Fibration q] [Y.KanComplex] [Z.KanComplex]
    (i : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) :
    WeakEquivalence (kanFiberMap (strictTargetComparison p q i) a) := by
  let : Fibration (relativeEvaluation p (SSet.const (boundaryLastVertex i)) ≫
      pointCotensorNatIso.hom.app X) := fibration_strictEquatorOver p i
  let : Fibration (liftedEquatorOverLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X) :=
    fibration_strictHemisphereTargetOver p q i
  let : WeakEquivalence (strictTargetComparison p q i).left :=
    strictTargetComparison_weakEquivalence p q i
  exact weakEquivalence_pullback_comparison a _ _ (strictTargetComparison p q i)

/-- The fiberwise connecting map `π₀((p^* π̃_{i+1}(q))_a) → π₀((π̃_i(p))_a)` over `a : Δ[0] ⟶ X`. -/
def strictFiberBoundaryComponents [Fibration p] [Fibration q] [Y.KanComplex] [Z.KanComplex]
    (i : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) :
    π₀ (kanFiber (strictPulledBackEquatorOver p q (i + 1)) a) →
      π₀ (kanFiber (strictEquatorOver p i) a) :=
  let : WeakEquivalence (kanFiberMap (strictSourcePullbackComparison p q i) a) :=
    weakEquivalence_kanFiberMap_sourcePullback p q i a
  let : WeakEquivalence (kanFiberMap (strictTargetComparison p q i) a) :=
    weakEquivalence_kanFiberMap_targetComparison p q i a
  (Equiv.ofBijective _ (bijective_mapComponents_of_weakEquivalence
    (kanFiberMap (strictTargetComparison p q i) a))).symm ∘
  mapπ₀ (kanFiberMap (strictBoundaryRestriction p q i) a) ∘
  (Equiv.ofBijective _ (bijective_mapComponents_of_weakEquivalence
    (kanFiberMap (strictSourcePullbackComparison p q i) a))).symm

theorem strictFiberBoundaryComponents_apply [Fibration p] [Fibration q]
    [Y.KanComplex] [Z.KanComplex] (i : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X)
    (c : π₀ (kanFiber (strictHemisphereSourceOver p q i) a)) :
    mapπ₀ (kanFiberMap (strictTargetComparison p q i) a)
      (strictFiberBoundaryComponents p q i a
        (mapπ₀ (kanFiberMap (strictSourcePullbackComparison p q i) a) c)) =
      mapπ₀ (kanFiberMap (strictBoundaryRestriction p q i) a) c := by
  simp [strictFiberBoundaryComponents, Function.comp_apply, Equiv.ofBijective_apply_symm_apply]

theorem strictFiberBoundaryComponents_basepoint [Fibration p] [Fibration q]
    [Y.KanComplex] [Z.KanComplex] (i : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) :
    strictFiberBoundaryComponents p q i a
      (π₀.mk (kanFiberBasepoint (strictPulledBackEquatorPoint p q (i + 1)) a)) =
      π₀.mk (kanFiberBasepoint (strictEquatorPoint p i) a) := by
  let : WeakEquivalence (kanFiberMap (strictTargetComparison p q i) a) :=
    weakEquivalence_kanFiberMap_targetComparison p q i a
  apply (bijective_mapComponents_of_weakEquivalence
    (kanFiberMap (strictTargetComparison p q i) a)).1
  rw [← mapπ₀_kanFiberMap_basepoint (strictHemisphereSourcePoint p q i)
      (strictPulledBackEquatorPoint p q (i + 1)) (strictSourcePullbackComparison p q i)
      (strictHemisphereSourcePoint_pullbackComparison p q i) a,
    strictFiberBoundaryComponents_apply,
    mapπ₀_kanFiberMap_basepoint (strictHemisphereSourcePoint p q i)
      (strictHemisphereTargetPoint p q i) (strictBoundaryRestriction p q i)
      (strictHemisphereSourcePoint_restriction p q i) a,
    mapπ₀_kanFiberMap_basepoint (strictEquatorPoint p i)
      (strictHemisphereTargetPoint p q i) (strictTargetComparison p q i)
      (strictEquatorPoint_targetComparison p q i) a]

private theorem subsingleton_π₀_kanFiber_of_trivial (A : Over X)
    (hFib : Fibration A.hom) (hWeak : WeakEquivalence A.hom)
    (a : (Δ[0] : SSet.{u}) ⟶ X) :
    Subsingleton (π₀ (kanFiber A a)) := by
  let : Fibration A.hom := hFib
  let : WeakEquivalence A.hom := hWeak
  have hTriv : trivialFibrations SSet.{u} A.hom :=
    (mem_trivialFibrations_iff A.hom).2 ⟨inferInstance, inferInstance⟩
  have hPb : trivialFibrations SSet.{u} (pullback.snd A.hom a) :=
    (trivialFibrations _).of_isPullback (IsPullback.of_hasPullback A.hom a) hTriv
  let : WeakEquivalence (pullback.snd A.hom a) := ((mem_trivialFibrations_iff _).1 hPb).2
  have hBij := bijective_mapComponents_of_weakEquivalence (pullback.snd A.hom a)
  have : Subsingleton (π₀ (Δ[0] : SSet.{u})) := by
    refine ⟨fun u v => ?_⟩
    obtain ⟨x, rfl⟩ := π₀.mk_surjective u
    obtain ⟨y, rfl⟩ := π₀.mk_surjective v
    have hxy : x = y := by
      apply SSet.yonedaEquiv.symm.injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hxy]
  exact hBij.1.subsingleton

private theorem anodyne_δ_zero :
    anodyneExtensions (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have hEq : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) := stdSimplex.δ_zero_eq_const
  rw [hEq]
  exact rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_stdSimplex_lastVertex 1)

private theorem anodyne_δ_one :
    anodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have hEq : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro i; fin_cases i; rfl
  rw [hEq]
  exact leftAnodyneExtensions_le_anodyneExtensions _
    (HigherToposTheory.Chapter5.ArrowLimits.leftAnodyneExtensions_firstVertex 1)

/-- **Fiberwise exactness at `f^* π_{i+1}(g)` (`n = i + 1 ≥ 1`)** over every vertex `a : Δ[0] ⟶ X`:
the image of `π₀((π̃_{i+1}(p ≫ q))_a) → π₀((p^* π̃_{i+1}(q))_a)` equals the kernel of
`strictFiberBoundaryComponents p q i a`. -/
theorem strictFiber_exact_at_pulledBackSphere [Fibration p] [Fibration q]
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex]
    (i : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X)
    (c : π₀ (kanFiber (strictPulledBackEquatorOver p q (i + 1)) a)) :
    (∃ d : π₀ (kanFiber (strictEquatorOver (p ≫ q) (i + 1)) a),
      mapπ₀ (kanFiberMap (strictPostcomposeMap p q (i + 1)) a) d = c) ↔
    strictFiberBoundaryComponents p q i a c =
      π₀.mk (kanFiberBasepoint (strictEquatorPoint p i) a) := by
  let : WeakEquivalence (kanFiberMap (strictSourcePullbackComparison p q i) a) :=
    weakEquivalence_kanFiberMap_sourcePullback p q i a
  let : WeakEquivalence (kanFiberMap (strictTargetComparison p q i) a) :=
    weakEquivalence_kanFiberMap_targetComparison p q i a
  obtain ⟨c₀, rfl⟩ := (bijective_mapComponents_of_weakEquivalence
    (kanFiberMap (strictSourcePullbackComparison p q i) a)).2 c
  rw [← strictCompositeToHemisphereSource_pullbackComparison p q i]
  constructor
  · rintro ⟨d, hd⟩
    have hd' : mapπ₀ (kanFiberMap (strictCompositeToHemisphereSource p q i) a) d = c₀ := by
      apply (bijective_mapComponents_of_weakEquivalence
        (kanFiberMap (strictSourcePullbackComparison p q i) a)).1
      have hSplit : kanFiberMap (strictCompositeToHemisphereSource p q i ≫
          strictSourcePullbackComparison p q i) a =
          kanFiberMap (strictCompositeToHemisphereSource p q i) a ≫
            kanFiberMap (strictSourcePullbackComparison p q i) a := by
        change ((Over.pullback a).map (_ ≫ _)).left = _
        rw [Functor.map_comp]
        rfl
      rw [← mapπ₀_comp_apply, ← hSplit]
      exact hd
    subst c₀
    apply (bijective_mapComponents_of_weakEquivalence
      (kanFiberMap (strictTargetComparison p q i) a)).1
    rw [strictFiberBoundaryComponents_apply,
      mapπ₀_kanFiberMap_basepoint (strictEquatorPoint p i)
        (strictHemisphereTargetPoint p q i) (strictTargetComparison p q i)
        (strictEquatorPoint_targetComparison p q i) a]
    let bU : (Δ[0] : SSet.{u}) ⟶ Upper i :=
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (i + 1)))
    let evalU := relativeEvaluation (p ≫ q) bU ≫ pointCotensorNatIso.hom.app X
    let UObj : Over X := Over.mk evalU
    have hEvalU_eq : relativeCotensorRestrict (p ≫ q) (upperSphere i) ≫ evalU =
        (strictEquatorOver (p ≫ q) (i + 1)).hom := by
      dsimp only [evalU, strictEquatorOver, Over.mk_hom, relativeEvaluation, pointEvaluation]
      rw [← Category.assoc, relativeCotensorRestrict_fst_assoc, Category.assoc, ← pre_comp_app]
      have hbU : bU ≫ upperSphere i = SSet.const (boundaryLastVertex (i + 1)) := by
        dsimp only [bU]
        rw [← equatorLastVertex_upper i, Category.assoc, equatorLastVertex_sphere i]
      rw [hbU]
      rfl
    let toU : strictEquatorOver (p ≫ q) (i + 1) ⟶ UObj :=
      Over.homMk (relativeCotensorRestrict (p ≫ q) (upperSphere i)) hEvalU_eq
    let fromU : UObj ⟶ strictHemisphereTargetOver p q i :=
      Over.homMk (compositeUpperMap p q i) (by
        change compositeUpperMap p q i ≫
          (liftedEquatorOverLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X) = evalU
        dsimp only [evalU, liftedEquatorOverLastEvaluation, relativeEvaluation, pointEvaluation]
        rw [← Category.assoc, compositeUpperMap, pullback.lift_fst_assoc]
        simp only [Category.assoc]
        rw [← Category.assoc ((pre (equatorUpper i)).app X), ← pre_comp_app,
          equatorLastVertex_upper])
    have hFac : strictCompositeToHemisphereSource p q i ≫ strictBoundaryRestriction p q i =
        toU ≫ fromU := by
      apply Over.OverMorphism.ext
      exact compositeSphereMap_restrictionOver p q i
    let ptU : strictUnitOver X ⟶ UObj :=
      Over.homMk (pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint (p ≫ q) (Upper i)) (by
        change (pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint (p ≫ q) (Upper i)) ≫ evalU = 𝟙 X
        dsimp only [evalU]
        rw [Category.assoc, ← Category.assoc (relativeCotensorPoint (p ≫ q) (Upper i)),
          relativeCotensorPoint_evaluation, Category.id_comp]
        exact Iso.inv_hom_id_app pointCotensorNatIso X)
    have hPtU : ptU ≫ fromU = strictHemisphereTargetPoint p q i := by
      apply Over.OverMorphism.ext
      change (pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint (p ≫ q) (Upper i)) ≫
        compositeUpperMap p q i = pointCotensorNatIso.inv.app X ≫ liftedEquatorOverPoint p q i
      rw [Category.assoc, relativeCotensorPoint_compositeUpperMap]
    have hFibU : Fibration UObj.hom := by
      let : Fibration (relativeEvaluation (p ≫ q) bU) := fibration_relativeEvaluation (p ≫ q) bU
      change Fibration (relativeEvaluation (p ≫ q) bU ≫ pointCotensorNatIso.hom.app X)
      infer_instance
    have hWeakU : WeakEquivalence UObj.hom := by
      let : WeakEquivalence (relativeCotensorPoint (p ≫ q) (Upper i)) :=
        weakEquivalence_relativeCotensorPoint_upper (p ≫ q) i
      have hSec : relativeCotensorPoint (p ≫ q) (Upper i) ≫ relativeEvaluation (p ≫ q) bU = 𝟙 _ :=
        relativeCotensorPoint_evaluation (p ≫ q) bU
      let : WeakEquivalence (relativeEvaluation (p ≫ q) bU) :=
        weakEquivalence_of_precomp_of_fac hSec
      change WeakEquivalence (relativeEvaluation (p ≫ q) bU ≫ pointCotensorNatIso.hom.app X)
      infer_instance
    have := subsingleton_π₀_kanFiber_of_trivial UObj hFibU hWeakU a
    have hCompFib : kanFiberMap (strictCompositeToHemisphereSource p q i) a ≫
        kanFiberMap (strictBoundaryRestriction p q i) a =
        kanFiberMap toU a ≫ kanFiberMap fromU a := by
      have h1 : ((Over.pullback a).map (strictCompositeToHemisphereSource p q i ≫
          strictBoundaryRestriction p q i)).left =
          ((Over.pullback a).map (toU ≫ fromU)).left := by
        rw [hFac]
      simpa only [Functor.map_comp, Over.comp_left] using h1
    rw [← mapπ₀_comp_apply, hCompFib, mapπ₀_comp_apply,
      Subsingleton.elim (mapπ₀ (kanFiberMap toU a) d) (π₀.mk (kanFiberBasepoint ptU a)),
      mapπ₀_kanFiberMap_basepoint ptU (strictHemisphereTargetPoint p q i) fromU hPtU a]
  · intro hKer
    have hKer' : mapπ₀ (kanFiberMap (strictBoundaryRestriction p q i) a) c₀ =
        π₀.mk (kanFiberBasepoint (strictHemisphereTargetPoint p q i) a) := by
      rw [← strictFiberBoundaryComponents_apply, hKer,
        mapπ₀_kanFiberMap_basepoint (strictEquatorPoint p i)
          (strictHemisphereTargetPoint p q i) (strictTargetComparison p q i)
          (strictEquatorPoint_targetComparison p q i) a]
    obtain ⟨v, rfl⟩ := π₀.mk_surjective c₀
    let : Fibration (strictHemisphereTargetOver p q i).hom :=
      fibration_strictHemisphereTargetOver p q i
    let : (kanFiber (strictHemisphereTargetOver p q i) a).KanComplex :=
      kanFiber_kanComplex_of_fibration (strictHemisphereTargetOver p q i) a
    obtain ⟨e⟩ := exists_edge_of_sameComponent (by simpa only [mapπ₀_mk] using hKer')
    let rMap := kanFiberMap (strictBoundaryRestriction p q i) a
    have hrFib : Fibration rMap := by
      let : Fibration (restrictionOver p q i) := fibration_restrictionOver p q i
      have hSq : IsPullback
          (pullback.fst (strictHemisphereSourceOver p q i).hom a) rMap
          (restrictionOver p q i) (pullback.fst (strictHemisphereTargetOver p q i).hom a) := by
        apply IsPullback.of_bot _
          (show pullback.fst _ a ≫ restrictionOver p q i = rMap ≫ pullback.fst _ a from
            (pullback.lift_fst _ _ _).symm)
          (IsPullback.of_hasPullback (strictHemisphereTargetOver p q i).hom a)
        have h1 : rMap ≫ pullback.snd (strictHemisphereTargetOver p q i).hom a =
            pullback.snd (strictHemisphereSourceOver p q i).hom a :=
          pullback.lift_snd _ _ _
        have h2 : restrictionOver p q i ≫ (strictHemisphereTargetOver p q i).hom =
            (strictHemisphereSourceOver p q i).hom :=
          Over.w (strictBoundaryRestriction p q i)
        rw [h1, h2]
        exact IsPullback.of_hasPullback (strictHemisphereSourceOver p q i).hom a
      exact (fibration_iff _).2 ((fibrations _).of_isPullback hSq (mem_fibrations _))
    let sq : CommSq (SSet.yonedaEquiv.symm v) (stdSimplex.δ (1 : Fin 2))
        rMap (SSet.yonedaEquiv.symm e.edge) := ⟨by
      rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]⟩
    have : HasLiftingProperty (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) rMap :=
      anodyne_δ_one _ ((fibration_iff _).1 hrFib)
    let liftEdge := sq.lift
    let v'Map := stdSimplex.δ (0 : Fin 2) ≫ liftEdge
    let v' := SSet.yonedaEquiv v'Map
    have hvEq : π₀.mk v' = π₀.mk v := by
      symm
      refine π₀.sound (Edge.mk (SSet.yonedaEquiv liftEdge) ?_ ?_)
      · rw [← stdSimplex.yonedaEquiv_δ_comp, sq.fac_left, Equiv.apply_symm_apply]
      · rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hv'Restr : (v'Map ≫ pullback.fst (strictHemisphereSourceOver p q i).hom a) ≫
        restrictionOver p q i =
        (a ≫ pointCotensorNatIso.inv.app X) ≫ liftedEquatorOverPoint p q i := by
      have h1 : v'Map ≫ rMap = SSet.yonedaEquiv.symm (kanFiberBasepoint
          (strictHemisphereTargetPoint p q i) a) :=
        ((Category.assoc _ _ _).trans
          (congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) sq.fac_right)).trans
          e.δ_zero_yonedaEquiv_symm
      have h2 := congrArg (· ≫ pullback.fst (strictHemisphereTargetOver p q i).hom a) h1
      have hFst : rMap ≫ pullback.fst (strictHemisphereTargetOver p q i).hom a =
          pullback.fst (strictHemisphereSourceOver p q i).hom a ≫ restrictionOver p q i :=
        pullback.lift_fst _ _ _
      rw [Category.assoc, hFst] at h2
      simpa only [kanFiberBasepoint, strictHemisphereTargetPoint, Equiv.symm_apply_apply,
        pullback.lift_fst, Over.homMk_left, Category.assoc] using h2
    obtain ⟨l, hl⟩ := exists_compositeSphereLift_of_constant_restriction p q i
      (a ≫ pointCotensorNatIso.inv.app X)
      (v'Map ≫ pullback.fst (strictHemisphereSourceOver p q i).hom a) hv'Restr
    have hlBase : l ≫ (strictEquatorOver (p ≫ q) (i + 1)).hom = a := by
      have h1 : (l ≫ compositeSphereMap p q i) ≫ (strictHemisphereSourceOver p q i).hom =
          l ≫ (strictEquatorOver (p ≫ q) (i + 1)).hom := by
        rw [Category.assoc]
        exact congrArg (l ≫ ·) (Over.w (strictCompositeToHemisphereSource p q i))
      rw [← h1, hl, Category.assoc, pullback.condition, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext
          (v'Map ≫ pullback.snd (strictHemisphereSourceOver p q i).hom a) (𝟙 _),
        Category.id_comp]
    let lFib : (Δ[0] : SSet.{u}) ⟶ kanFiber (strictEquatorOver (p ≫ q) (i + 1)) a :=
      pullback.lift l (𝟙 _) (hlBase.trans (Category.id_comp a).symm)
    refine ⟨π₀.mk (SSet.yonedaEquiv lFib), ?_⟩
    have hMap : lFib ≫ kanFiberMap (strictCompositeToHemisphereSource p q i) a = v'Map := by
      apply pullback.hom_ext
      · have hFst : kanFiberMap (strictCompositeToHemisphereSource p q i) a ≫
            pullback.fst (strictHemisphereSourceOver p q i).hom a =
            pullback.fst (strictEquatorOver (p ≫ q) (i + 1)).hom a ≫ compositeSphereMap p q i :=
          pullback.lift_fst _ _ _
        rw [Category.assoc, hFst, ← Category.assoc, pullback.lift_fst, hl]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hSplit : kanFiberMap (strictCompositeToHemisphereSource p q i ≫
        strictSourcePullbackComparison p q i) a =
        kanFiberMap (strictCompositeToHemisphereSource p q i) a ≫
          kanFiberMap (strictSourcePullbackComparison p q i) a := by
      change ((Over.pullback a).map (_ ≫ _)).left = _
      rw [Functor.map_comp]
      rfl
    rw [hSplit, mapπ₀_comp_apply]
    congr 1
    rw [mapπ₀_mk, ← SSet.yonedaEquiv_comp, hMap]
    exact hvEq

section EquatorFiberUnpack

private theorem uncurry_pointCotensor_inv {T W : SSet.{u}} (f : T ⟶ W) :
    uncurry (f ≫ pointCotensorNatIso.inv.app W) = snd (Δ[0] : SSet.{u}) T ≫ f := by
  rw [pointCotensor_inv_eq, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]

private theorem curry_snd_eq_pointCotensor_inv {T W : SSet.{u}} (f : T ⟶ W) :
    curry (snd (Δ[0] : SSet.{u}) T ≫ f) = f ≫ pointCotensorNatIso.inv.app W := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_pointCotensor_inv]

private theorem uncurry_pre_comp {A B T W : SSet.{u}} (j : A ⟶ B) (g : T ⟶ (ihom B).obj W) :
    uncurry (g ≫ (pre j).app W) = (j ▷ T) ≫ uncurry g := by
  apply curry_injective
  rw [curry_uncurry, ← curry_uncurry g, curry_pre_app, curry_uncurry]

/-- Extract the underlying family `Equator n ⊗ T ⟶ X` from a `T`-simplex of
`kanFiber (strictEquatorOver p n) a`. -/
def equatorFiberDiagram (n : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) {T : SSet.{u}}
    (m : T ⟶ kanFiber (strictEquatorOver p n) a) : Equator n ⊗ T ⟶ X :=
  uncurry (m ≫ pullback.fst (strictEquatorOver p n).hom a ≫
    pullback.fst ((ihom (Equator n)).map p) (constantFamily (Equator n) Y))

theorem equatorFiberDiagram_natural (n : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) {T' T : SSet.{u}}
    (k : T' ⟶ T) (m : T ⟶ kanFiber (strictEquatorOver p n) a) :
    equatorFiberDiagram p n a (k ≫ m) =
      (Equator n ◁ k) ≫ equatorFiberDiagram p n a m := by
  dsimp only [equatorFiberDiagram]
  rw [Category.assoc]
  exact uncurry_natural_left k _

theorem equatorFiberDiagram_last (n : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) {T : SSet.{u}}
    (m : T ⟶ kanFiber (strictEquatorOver p n) a) :
    (SSet.const (boundaryLastVertex n) ▷ T) ≫ equatorFiberDiagram p n a m =
      stdSimplex.isTerminalObj₀.from ((Δ[0] : SSet.{u}) ⊗ T) ≫ a := by
  dsimp only [equatorFiberDiagram]
  rw [← uncurry_pre_comp]
  have h1 : (m ≫ pullback.fst (strictEquatorOver p n).hom a) ≫
      (pullback.fst ((ihom (Equator n)).map p) (constantFamily (Equator n) Y) ≫
        (pre (SSet.const (boundaryLastVertex n))).app X) ≫
      pointCotensorNatIso.hom.app X =
      stdSimplex.isTerminalObj₀.from T ≫ a := by
    change m ≫ pullback.fst (strictEquatorOver p n).hom a ≫ (strictEquatorOver p n).hom = _
    rw [pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (m ≫ pullback.snd _ a) (stdSimplex.isTerminalObj₀.from T)]
  have h2 : m ≫ pullback.fst (strictEquatorOver p n).hom a ≫
      pullback.fst ((ihom (Equator n)).map p) (constantFamily (Equator n) Y) ≫
        (pre (SSet.const (boundaryLastVertex n))).app X =
      (stdSimplex.isTerminalObj₀.from T ≫ a) ≫ pointCotensorNatIso.inv.app X := by
    rw [← h1]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  simp only [Category.assoc]
  rw [h2, uncurry_pointCotensor_inv, ← Category.assoc]
  exact congrArg (· ≫ a) (stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem equatorFiberDiagram_base (n : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) {T : SSet.{u}}
    (m : T ⟶ kanFiber (strictEquatorOver p n) a) :
    equatorFiberDiagram p n a m ≫ p =
      stdSimplex.isTerminalObj₀.from (Equator n ⊗ T) ≫ (a ≫ p) := by
  dsimp only [equatorFiberDiagram]
  rw [← uncurry_natural_right]
  have hSnd : pullback.snd ((ihom (Equator n)).map p) (constantFamily (Equator n) Y) =
      relativeEvaluation p (SSet.const (boundaryLastVertex n)) ≫
        (ihom (Δ[0] : SSet.{u})).map p := by
    dsimp only [relativeEvaluation, pointEvaluation]
    rw [Category.assoc, ← (pre (SSet.const (boundaryLastVertex n))).naturality p,
      pullback.condition_assoc, constantFamily_pointEvaluation, Category.comp_id]
  have h1 : (m ≫ pullback.fst (strictEquatorOver p n).hom a) ≫
      relativeEvaluation p (SSet.const (boundaryLastVertex n)) ≫
        pointCotensorNatIso.hom.app X =
      stdSimplex.isTerminalObj₀.from T ≫ a := by
    change m ≫ pullback.fst (strictEquatorOver p n).hom a ≫ (strictEquatorOver p n).hom = _
    rw [pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (m ≫ pullback.snd _ a) (stdSimplex.isTerminalObj₀.from T)]
  have h2 : (m ≫ pullback.fst (strictEquatorOver p n).hom a) ≫
      relativeEvaluation p (SSet.const (boundaryLastVertex n)) =
      (stdSimplex.isTerminalObj₀.from T ≫ a) ≫ pointCotensorNatIso.inv.app X := by
    rw [← h1]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  have h3 : m ≫ pullback.fst (strictEquatorOver p n).hom a ≫
      pullback.fst ((ihom (Equator n)).map p) (constantFamily (Equator n) Y) ≫
        (ihom (Equator n)).map p =
      (stdSimplex.isTerminalObj₀.from T ≫ (a ≫ p) ≫ pointCotensorNatIso.inv.app Y) ≫
        constantFamily (Equator n) Y := by
    rw [pullback.condition, ← Category.assoc m, ← Category.assoc (m ≫ _), hSnd, ← Category.assoc,
      h2, Category.assoc, Category.assoc, ← Category.assoc (pointCotensorNatIso.inv.app X),
      ← pointCotensorNatIso.inv.naturality p]
    simp only [Category.assoc]
    rfl
  simp only [Category.assoc]
  rw [h3, uncurry_pre_comp, ← Category.assoc (stdSimplex.isTerminalObj₀.from T),
    uncurry_pointCotensor_inv]
  simp only [← Category.assoc]
  exact congrArg (· ≫ (a ≫ p)) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Construct a `T`-simplex of `kanFiber (strictEquatorOver p n) a` from a family
`γ : Equator n ⊗ T ⟶ X` with constant last-vertex evaluation `a` and constant
projection `a ≫ p`. -/
def equatorFiberLift (n : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) {T : SSet.{u}}
    (γ : Equator n ⊗ T ⟶ X)
    (hLast : (SSet.const (boundaryLastVertex n) ▷ T) ≫ γ =
      stdSimplex.isTerminalObj₀.from ((Δ[0] : SSet.{u}) ⊗ T) ≫ a)
    (hBase : γ ≫ p = stdSimplex.isTerminalObj₀.from (Equator n ⊗ T) ≫ (a ≫ p)) :
    T ⟶ kanFiber (strictEquatorOver p n) a :=
  pullback.lift
    (pullback.lift (curry γ)
      (stdSimplex.isTerminalObj₀.from T ≫ (a ≫ p) ≫ pointCotensorNatIso.inv.app Y) (by
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, uncurry_pre_comp,
          ← Category.assoc (stdSimplex.isTerminalObj₀.from T), uncurry_pointCotensor_inv, hBase]
        simp only [← Category.assoc]
        exact congrArg (· ≫ (a ≫ p)) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
    (stdSimplex.isTerminalObj₀.from T) (by
      change pullback.lift _ _ _ ≫
        (relativeEvaluation p (SSet.const (boundaryLastVertex n)) ≫
          pointCotensorNatIso.hom.app X) = stdSimplex.isTerminalObj₀.from T ≫ a
      rw [← Category.assoc, relativeEvaluation, ← Category.assoc, pullback.lift_fst]
      have hC : curry γ ≫ pointEvaluation (SSet.const (boundaryLastVertex n)) X =
          (stdSimplex.isTerminalObj₀.from T ≫ a) ≫ pointCotensorNatIso.inv.app X := by
        apply uncurry_injective
        rw [pointEvaluation, uncurry_pre_comp, uncurry_curry, hLast, uncurry_pointCotensor_inv,
          ← Category.assoc]
        exact congrArg (· ≫ a) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [hC, Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id _)

theorem equatorFiberDiagram_lift (n : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) {T : SSet.{u}}
    (γ : Equator n ⊗ T ⟶ X) (hLast hBase) :
    equatorFiberDiagram p n a (equatorFiberLift p n a γ hLast hBase) = γ := by
  dsimp only [equatorFiberDiagram, equatorFiberLift]
  rw [pullback.lift_fst_assoc, pullback.lift_fst, uncurry_curry]

theorem equatorFiberLift_diagram (n : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) {T : SSet.{u}}
    (m : T ⟶ kanFiber (strictEquatorOver p n) a) :
    equatorFiberLift p n a (equatorFiberDiagram p n a m)
      (equatorFiberDiagram_last p n a m) (equatorFiberDiagram_base p n a m) = m := by
  apply pullback.hom_ext
  · rw [equatorFiberLift, pullback.lift_fst]
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      dsimp only [equatorFiberDiagram]
      rw [curry_uncurry]
      simp only [Category.assoc]
    · rw [pullback.lift_snd]
      have hSnd : pullback.snd ((ihom (Equator n)).map p) (constantFamily (Equator n) Y) =
          relativeEvaluation p (SSet.const (boundaryLastVertex n)) ≫
            (ihom (Δ[0] : SSet.{u})).map p := by
        dsimp only [relativeEvaluation, pointEvaluation]
        rw [Category.assoc, ← (pre (SSet.const (boundaryLastVertex n))).naturality p,
          pullback.condition_assoc, constantFamily_pointEvaluation, Category.comp_id]
      have h1 : (m ≫ pullback.fst (strictEquatorOver p n).hom a) ≫
          relativeEvaluation p (SSet.const (boundaryLastVertex n)) ≫
            pointCotensorNatIso.hom.app X =
          stdSimplex.isTerminalObj₀.from T ≫ a := by
        change m ≫ pullback.fst (strictEquatorOver p n).hom a ≫ (strictEquatorOver p n).hom = _
        rw [pullback.condition, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (m ≫ pullback.snd _ a) (stdSimplex.isTerminalObj₀.from T)]
      have h2 : (m ≫ pullback.fst (strictEquatorOver p n).hom a) ≫
          relativeEvaluation p (SSet.const (boundaryLastVertex n)) =
          (stdSimplex.isTerminalObj₀.from T ≫ a) ≫ pointCotensorNatIso.inv.app X := by
        rw [← h1]
        simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      symm
      rw [hSnd, ← Category.assoc, h2, Category.assoc, Category.assoc,
        ← pointCotensorNatIso.inv.naturality p]
      rfl
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem equatorFiber_hom_ext (n : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) {T : SSet.{u}}
    {m₁ m₂ : T ⟶ kanFiber (strictEquatorOver p n) a}
    (h : equatorFiberDiagram p n a m₁ = equatorFiberDiagram p n a m₂) :
    m₁ = m₂ := by
  rw [← equatorFiberLift_diagram p n a m₁, ← equatorFiberLift_diagram p n a m₂]
  congr 1

theorem equatorFiberDiagram_basepoint (n : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) :
    equatorFiberDiagram p n a
      (SSet.yonedaEquiv.symm (kanFiberBasepoint (strictEquatorPoint p n) a)) =
      stdSimplex.isTerminalObj₀.from (Equator n ⊗ (Δ[0] : SSet.{u})) ≫ a := by
  simp only [equatorFiberDiagram, kanFiberBasepoint, strictEquatorPoint,
    Equiv.symm_apply_apply, pullback.lift_fst_assoc, Over.homMk_left,
    Category.assoc, relativeCotensorPoint_fst, constantFamily]
  rw [← Category.assoc a, uncurry_pre_comp, uncurry_pointCotensor_inv]
  simp only [← Category.assoc]
  exact congrArg (· ≫ a) (stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem equatorFiberDiagram_inclusionMap (n : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X) {T : SSet.{u}}
    (m : T ⟶ kanFiber (strictEquatorOver p n) a) :
    equatorFiberDiagram (p ≫ q) n a (m ≫ kanFiberMap (strictInclusionMap p q n) a) =
      equatorFiberDiagram p n a m := by
  have h1 : kanFiberMap (strictInclusionMap p q n) a ≫
      pullback.fst (strictEquatorOver (p ≫ q) n).hom a =
      pullback.fst (strictEquatorOver p n).hom a ≫ relativeCotensorMapBase p q (Equator n) :=
    pullback.lift_fst _ _ _
  dsimp only [equatorFiberDiagram]
  rw [Category.assoc, ← Category.assoc (kanFiberMap _ a), h1, Category.assoc,
    relativeCotensorMapBase_fst]

end EquatorFiberUnpack

set_option maxHeartbeats 600000 in
/-- **Fiberwise exactness at `π_n(g ∘ f)` for all `n ≥ 0`** (covering both `n ≥ 1` and
the pointed-set tail `n = 0`) over every vertex `a : Δ[0] ⟶ X`:
the image of `π₀((π̃_n(p))_a) → π₀((π̃_n(p ≫ q))_a)` equals the kernel of
`π₀((π̃_n(p ≫ q))_a) → π₀((p^* π̃_n(q))_a)`. -/
theorem strictFiber_exact_at_composite [Fibration p] [Fibration q]
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex]
    (n : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X)
    (c : π₀ (kanFiber (strictEquatorOver (p ≫ q) n) a)) :
    (∃ d : π₀ (kanFiber (strictEquatorOver p n) a),
      mapπ₀ (kanFiberMap (strictInclusionMap p q n) a) d = c) ↔
    mapπ₀ (kanFiberMap (strictPostcomposeMap p q n) a) c =
      π₀.mk (kanFiberBasepoint (strictPulledBackEquatorPoint p q n) a) := by
  constructor
  · rintro ⟨d, rfl⟩
    have hSplit : kanFiberMap (strictInclusionMap p q n) a ≫
        kanFiberMap (strictPostcomposeMap p q n) a =
        kanFiberMap (strictInclusionMap p q n ≫ strictPostcomposeMap p q n) a := by
      change _ = ((Over.pullback a).map (_ ≫ _)).left
      rw [Functor.map_comp]
      rfl
    rw [← mapπ₀_comp_apply, hSplit, strictInclusionMap_postcomposeMap]
    let toUnit : strictEquatorOver p n ⟶ strictUnitOver X :=
      Over.homMk (strictEquatorOver p n).hom (Category.comp_id _)
    have hSplit2 : kanFiberMap (toUnit ≫ strictPulledBackEquatorPoint p q n) a =
        kanFiberMap toUnit a ≫ kanFiberMap (strictPulledBackEquatorPoint p q n) a := by
      change ((Over.pullback a).map (_ ≫ _)).left = _
      rw [Functor.map_comp]
      rfl
    rw [hSplit2, mapπ₀_comp_apply]
    have hFibUnit : Fibration (strictUnitOver X).hom := by
      change Fibration (𝟙 X); infer_instance
    have hWeakUnit : WeakEquivalence (strictUnitOver X).hom := by
      change WeakEquivalence (𝟙 X); infer_instance
    have := subsingleton_π₀_kanFiber_of_trivial (strictUnitOver X) hFibUnit hWeakUnit a
    rw [Subsingleton.elim (mapπ₀ (kanFiberMap toUnit a) d)
      (π₀.mk (kanFiberBasepoint (𝟙 (strictUnitOver X)) a)),
      mapπ₀_kanFiberMap_basepoint (𝟙 (strictUnitOver X))
        (strictPulledBackEquatorPoint p q n) (strictPulledBackEquatorPoint p q n)
        (Category.id_comp _) a]
  · intro hKer
    obtain ⟨w, rfl⟩ := π₀.mk_surjective c
    let : Fibration (strictPulledBackEquatorOver p q n).hom :=
      fibration_strictPulledBackEquatorOver p q n
    let : (kanFiber (strictPulledBackEquatorOver p q n) a).KanComplex :=
      kanFiber_kanComplex_of_fibration (strictPulledBackEquatorOver p q n) a
    obtain ⟨e⟩ := exists_edge_of_sameComponent (by simpa only [mapπ₀_mk] using hKer)
    -- Map `kanFiber (strictPulledBackEquatorOver p q n) a` to `kanFiber (strictEquatorOver q n) (a ≫ p)`
    let toQFiber : kanFiber (strictPulledBackEquatorOver p q n) a ⟶
        kanFiber (strictEquatorOver q n) (a ≫ p) :=
      pullback.lift
        (pullback.fst (strictPulledBackEquatorOver p q n).hom a ≫
          pullback.fst (strictEquatorOver q n).hom p)
        (pullback.snd (strictPulledBackEquatorOver p q n).hom a) (by
          rw [Category.assoc, pullback.condition, ← Category.assoc,
            show pullback.fst (strictPulledBackEquatorOver p q n).hom a ≫
                pullback.snd (strictEquatorOver q n).hom p =
              pullback.snd (strictPulledBackEquatorOver p q n).hom a ≫ a from pullback.condition,
            Category.assoc])
    let eQ := SSet.yonedaEquiv.symm e.edge ≫ toQFiber
    let HY := equatorFiberDiagram q n (a ≫ p) eQ
    let wMap := SSet.yonedaEquiv.symm w
    let γ := equatorFiberDiagram (p ≫ q) n a wMap
    -- Check the two endpoints and last-vertex evaluation of `HY : Equator n ⊗ Δ[1] ⟶ Y`
    have hHY₀ : (Equator n ◁ stdSimplex.δ (1 : Fin 2)) ≫ HY = γ ≫ p := by
      dsimp only [HY]
      rw [← equatorFiberDiagram_natural, ← Category.assoc, e.δ_one_yonedaEquiv_symm]
      dsimp only [equatorFiberDiagram, γ, wMap]
      rw [← uncurry_natural_right, ← SSet.yonedaEquiv_symm_comp]
      congr 1
      have h1 : kanFiberMap (strictPostcomposeMap p q n) a ≫ toQFiber ≫
          pullback.fst (strictEquatorOver q n).hom (a ≫ p) ≫
            pullback.fst ((ihom (Equator n)).map q) (constantFamily (Equator n) Z) =
          pullback.fst (strictEquatorOver (p ≫ q) n).hom a ≫
            pullback.fst ((ihom (Equator n)).map (p ≫ q)) (constantFamily (Equator n) Z) ≫
              (ihom (Equator n)).map p := by
        have h1a : kanFiberMap (strictPostcomposeMap p q n) a ≫ toQFiber ≫
            pullback.fst (strictEquatorOver q n).hom (a ≫ p) =
            pullback.fst (strictEquatorOver (p ≫ q) n).hom a ≫
              relativeCotensorPostcompose p q (Equator n) := by
          dsimp only [toQFiber]
          rw [pullback.lift_fst, ← Category.assoc,
            show kanFiberMap (strictPostcomposeMap p q n) a ≫
                pullback.fst (strictPulledBackEquatorOver p q n).hom a =
              pullback.fst (strictEquatorOver (p ≫ q) n).hom a ≫
                (strictPostcomposeMap p q n).left from pullback.lift_fst _ _ _,
            Category.assoc]
          congr 1
          exact pullback.lift_fst _ _ _
        rw [← Category.assoc toQFiber, ← Category.assoc (kanFiberMap _ a), h1a,
          Category.assoc, relativeCotensorPostcompose_fst]
      simp only [Category.assoc]
      exact congrArg (SSet.yonedaEquiv.symm w ≫ ·) h1
    have hHY₁ : (Equator n ◁ stdSimplex.δ (0 : Fin 2)) ≫ HY =
        stdSimplex.isTerminalObj₀.from (Equator n ⊗ (Δ[0] : SSet.{u})) ≫ (a ≫ p) := by
      dsimp only [HY]
      rw [← equatorFiberDiagram_natural, ← Category.assoc, e.δ_zero_yonedaEquiv_symm]
      have hPtEq : SSet.yonedaEquiv.symm (kanFiberBasepoint (strictPulledBackEquatorPoint p q n) a) ≫
          toQFiber = SSet.yonedaEquiv.symm (kanFiberBasepoint (strictEquatorPoint q n) (a ≫ p)) := by
        apply pullback.hom_ext
        · dsimp only [toQFiber, kanFiberBasepoint, strictPulledBackEquatorPoint, strictEquatorPoint]
          simp only [Equiv.symm_apply_apply, Category.assoc, pullback.lift_fst,
            pullback.lift_fst_assoc, Over.homMk_left]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hPtEq]
      exact equatorFiberDiagram_basepoint q n (a ≫ p)
    have hHYLast : (SSet.const (boundaryLastVertex n) ▷ (Δ[1] : SSet.{u})) ≫ HY =
        stdSimplex.isTerminalObj₀.from ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ≫ (a ≫ p) :=
      equatorFiberDiagram_last q n (a ≫ p) eQ
    have hHYBase : HY ≫ q =
        stdSimplex.isTerminalObj₀.from (Equator n ⊗ (Δ[1] : SSet.{u})) ≫ ((a ≫ p) ≫ q) :=
      equatorFiberDiagram_base q n (a ≫ p) eQ
    -- Lift `HY` along `p : X ⟶ Y` using the pushout-product of `δ 1 : Δ[0] ↪ Δ[1]` and
    -- `const (boundaryLastVertex n) : Δ[0] ↪ Equator n`.
    let bN : (Δ[0] : SSet.{u}) ⟶ Equator n := SSet.const (boundaryLastVertex n)
    let : Mono bN := stdSimplex.isTerminalObj₀.mono_from bN
    let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) bN
    let ppFlip := pp.flipTensor
    let topLeft : Equator n ⊗ (Δ[0] : SSet.{u}) ⟶ X := γ
    let topRight : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X := stdSimplex.isTerminalObj₀.from _ ≫ a
    have hCompat : (bN ▷ (Δ[0] : SSet.{u})) ≫ topLeft =
        ((Δ[0] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ topRight := by
      dsimp only [topLeft, topRight, γ]
      rw [equatorFiberDiagram_last, ← Category.assoc]
      exact congrArg (· ≫ a) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    let descX := ppFlip.isPushout.desc topLeft topRight hCompat
    have hAnodFlip : anodyneExtensions ppFlip.ι := by
      let eArrow : Arrow.mk pp.ι ≅ Arrow.mk ppFlip.ι := Arrow.isoMk (Iso.refl _) (β_ _ _)
      have hAnodPP : anodyneExtensions pp.ι :=
        anodyneExtensions_pushoutObjObjι' pp anodyne_δ_one
      intro U V f hf
      exact (HasLiftingProperty.iff_of_arrow_iso_left eArrow f).1 (hAnodPP f hf)
    let sqX : CommSq descX ppFlip.ι p HY := ⟨by
      apply ppFlip.isPushout.hom_ext
      · rw [ppFlip.isPushout.inl_desc_assoc, ppFlip.inl_ι_assoc]
        exact hHY₀.symm
      · rw [ppFlip.isPushout.inr_desc_assoc, ppFlip.inr_ι_assoc]
        dsimp only [topRight]
        rw [Category.assoc, ← hHYLast]
        rfl⟩
    have : HasLiftingProperty ppFlip.ι p := hAnodFlip p ((fibration_iff p).1 inferInstance)
    let HX := sqX.lift
    have hHX_zero : (Equator n ◁ stdSimplex.δ (1 : Fin 2)) ≫ HX = γ := by
      change ((curriedTensor SSet.{u}).obj (Equator n)).map (stdSimplex.δ (1 : Fin 2)) ≫ HX = γ
      rw [← ppFlip.inl_ι, Category.assoc, sqX.fac_left, ppFlip.isPushout.inl_desc]
    have hHX_last : (bN ▷ (Δ[1] : SSet.{u})) ≫ HX = topRight := by
      change ((curriedTensor SSet.{u}).map bN).app (Δ[1] : SSet.{u}) ≫ HX = topRight
      rw [← ppFlip.inr_ι, Category.assoc, sqX.fac_left, ppFlip.isPushout.inr_desc]
    let γ' : Equator n ⊗ (Δ[0] : SSet.{u}) ⟶ X := (Equator n ◁ stdSimplex.δ (0 : Fin 2)) ≫ HX
    have hγ'_last : (bN ▷ (Δ[0] : SSet.{u})) ≫ γ' =
        stdSimplex.isTerminalObj₀.from ((Δ[0] : SSet.{u}) ⊗ Δ[0]) ≫ a := by
      dsimp only [γ']
      rw [← whisker_exchange_assoc, hHX_last]
      dsimp only [topRight]
      rw [← Category.assoc]
      exact congrArg (· ≫ a) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hγ'_base : γ' ≫ p =
        stdSimplex.isTerminalObj₀.from (Equator n ⊗ (Δ[0] : SSet.{u})) ≫ (a ≫ p) := by
      dsimp only [γ']
      rw [Category.assoc, sqX.fac_right, hHY₁]
    let vMap := equatorFiberLift p n a γ' hγ'_last hγ'_base
    have hHX_base : HX ≫ (p ≫ q) =
        stdSimplex.isTerminalObj₀.from (Equator n ⊗ (Δ[1] : SSet.{u})) ≫ (a ≫ (p ≫ q)) := by
      rw [← Category.assoc, sqX.fac_right, hHYBase, Category.assoc]
    let edgeFib := equatorFiberLift (p ≫ q) n a HX hHX_last hHX_base
    refine ⟨π₀.mk (SSet.yonedaEquiv vMap), ?_⟩
    rw [mapπ₀_mk]
    symm
    refine π₀.sound (Edge.mk (SSet.yonedaEquiv edgeFib) ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.apply_symm_apply SSet.yonedaEquiv w]
      congr 1
      apply equatorFiber_hom_ext (p ≫ q) n a
      rw [equatorFiberDiagram_natural, equatorFiberDiagram_lift, hHX_zero]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      apply equatorFiber_hom_ext (p ≫ q) n a
      rw [equatorFiberDiagram_natural, equatorFiberDiagram_lift,
        equatorFiberDiagram_inclusionMap, equatorFiberDiagram_lift]

section ExactAtFiber

private theorem anodyne_constantLower [Y.KanComplex] (i : ℕ) :
    anodyneExtensions (constantFamily (Lower i) Y) := by
  let b := lowerPoint.{u} i
  let t := terminal.from Y
  let : Fibration t := inferInstance
  let sq := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom b t terminalIsTerminal
  have hb : anodyneExtensions b := anodyne_lowerPoint i
  let : WeakEquivalence (pointEvaluation b Y) :=
    ((mem_trivialFibrations_iff _).1 (trivialFibrations_pullbackHom_of_anodyne b t hb sq)).2
  have h := constantFamily_pointEvaluation b Y
  exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
    ⟨mono_of_mono_fac h, (weakEquivalence_iff _).1 (weakEquivalence_of_postcomp_of_fac h)⟩

private theorem weakEquivalence_relativeCotensorPoint_lower (r : X ⟶ Z)
    [Fibration r] [X.KanComplex] [Z.KanComplex] (i : ℕ) :
    WeakEquivalence (relativeCotensorPoint r (Lower i)) := by
  let b := (ihom (Lower i)).map r
  let a := constantFamily (Lower i) Z
  let sq := (IsPullback.of_hasPullback b a).flip
  have h : anodyneExtensions (pullback.fst b a) := by
    rw [← sq.isoPullback_hom_snd]
    exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
      (anodyne_pullback_of_fibration _ _ (anodyne_constantLower i))
  let : WeakEquivalence (pullback.fst b a) := (weakEquivalence_iff _).2
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 h).2
  let : WeakEquivalence (constantFamily (Lower i) X) := (weakEquivalence_iff _).2
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
      (anodyne_constantLower i)).2
  exact weakEquivalence_of_postcomp_of_fac (show
    relativeCotensorPoint r (Lower i) ≫ pullback.fst b a = constantFamily (Lower i) X from
    pullback.lift_fst _ _ _)

/-- Forget the upper hemisphere lift on `strictHemisphereTargetOver p q i`, retaining
only the equator in `X` whose image in `Z` is constant. -/
def strictTargetToComposite (i : ℕ) :
    strictHemisphereTargetOver p q i ⟶ strictEquatorOver (p ≫ q) i :=
  Over.homMk
    (pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ pullback.snd ((ihom (Upper i)).map q) (constantFamily (Upper i) Z))
      (by
        rw [Functor.map_comp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
          ← (pre (equatorUpper i)).naturality q, ← Category.assoc (pullback.fst _ _),
          pullback.condition, Category.assoc, constantFamily_pre, Category.assoc]))
    (by
      change pullback.lift _ _ _ ≫
        (relativeEvaluation (p ≫ q) (SSet.const (boundaryLastVertex i)) ≫
          pointCotensorNatIso.hom.app X) =
        liftedEquatorOverLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X
      rw [← Category.assoc, relativeEvaluation, ← Category.assoc, pullback.lift_fst])

theorem strictTargetComparison_toComposite (i : ℕ) :
    strictTargetComparison p q i ≫ strictTargetToComposite p q i = strictInclusionMap p q i := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp [strictTargetComparison, targetComparisonOver, strictTargetToComposite,
      strictInclusionMap, relativeCotensorMapBase]
  · simp [strictTargetComparison, targetComparisonOver, strictTargetToComposite,
      strictInclusionMap, relativeCotensorMapBase, relativeCotensorPoint]

set_option maxHeartbeats 1200000 in
/-- **Fiberwise exactness at `π_i(f)` for all `i ≥ 0`** (covering both `i ≥ 1` and
the pointed-set basepoint kernel at `i = 0`) over every vertex `a : Δ[0] ⟶ X`:
the image of `strictFiberBoundaryComponents p q i a` equals the kernel of
`π₀((π̃_i(p))_a) → π₀((π̃_i(p ≫ q))_a)`. -/
theorem strictFiber_exact_at_fiber [Fibration p] [Fibration q]
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex]
    (i : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ X)
    (c : π₀ (kanFiber (strictEquatorOver p i) a)) :
    (∃ d : π₀ (kanFiber (strictPulledBackEquatorOver p q (i + 1)) a),
      strictFiberBoundaryComponents p q i a d = c) ↔
    mapπ₀ (kanFiberMap (strictInclusionMap p q i) a) c =
      π₀.mk (kanFiberBasepoint (strictEquatorPoint (p ≫ q) i) a) := by
  let : WeakEquivalence (kanFiberMap (strictSourcePullbackComparison p q i) a) :=
    weakEquivalence_kanFiberMap_sourcePullback p q i a
  let : WeakEquivalence (kanFiberMap (strictTargetComparison p q i) a) :=
    weakEquivalence_kanFiberMap_targetComparison p q i a
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨d₀, rfl⟩ := (bijective_mapComponents_of_weakEquivalence
      (kanFiberMap (strictSourcePullbackComparison p q i) a)).2 d
    have hComp1 : kanFiberMap (strictInclusionMap p q i) a =
        kanFiberMap (strictTargetComparison p q i) a ≫
          kanFiberMap (strictTargetToComposite p q i) a := by
      rw [← strictTargetComparison_toComposite p q i]
      change ((Over.pullback a).map (_ ≫ _)).left = _
      rw [Functor.map_comp]
      rfl
    rw [hComp1, mapπ₀_comp_apply, strictFiberBoundaryComponents_apply]
    let evalL := relativeEvaluation (p ≫ q) (lowerPoint i) ≫ pointCotensorNatIso.hom.app X
    let LObj : Over X := Over.mk evalL
    let toL : strictHemisphereSourceOver p q i ⟶ LObj :=
      Over.homMk
        (pullback.lift (pullback.fst _ _)
          (pullback.snd _ _ ≫ pullback.snd ((ihom (Sphere i)).map q) (constantFamily (Sphere i) Z))
          (by
            rw [Functor.map_comp, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
              ← (pre (lowerSphere i)).naturality q, ← Category.assoc (pullback.fst _ _),
              pullback.condition, Category.assoc, constantFamily_pre, Category.assoc]))
        (by
          change pullback.lift _ _ _ ≫ evalL = _
          dsimp only [evalL, relativeEvaluation]
          rw [← Category.assoc, ← Category.assoc, pullback.lift_fst]
          rfl)
    let fromL : LObj ⟶ strictEquatorOver (p ≫ q) i :=
      Over.homMk (relativeCotensorRestrict (p ≫ q) (equatorLower i)) (by
        change relativeCotensorRestrict (p ≫ q) (equatorLower i) ≫
          (relativeEvaluation (p ≫ q) (SSet.const (boundaryLastVertex i)) ≫
            pointCotensorNatIso.hom.app X) = evalL
        dsimp only [evalL, relativeEvaluation, pointEvaluation]
        rw [← Category.assoc, relativeCotensorRestrict_fst_assoc, Category.assoc, ← pre_comp_app]
        rfl)
    have hFac : strictBoundaryRestriction p q i ≫ strictTargetToComposite p q i = toL ≫ fromL := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · simp [strictBoundaryRestriction, restrictionOver, strictTargetToComposite, toL, fromL,
          relativeCotensorRestrict]
      · simp [strictBoundaryRestriction, restrictionOver, strictTargetToComposite, toL, fromL,
          relativeCotensorRestrict]
    let ptL : strictUnitOver X ⟶ LObj :=
      Over.homMk (pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint (p ≫ q) (Lower i)) (by
        change (pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint (p ≫ q) (Lower i)) ≫
          evalL = 𝟙 X
        dsimp only [evalL]
        rw [Category.assoc, ← Category.assoc (relativeCotensorPoint (p ≫ q) (Lower i)),
          relativeCotensorPoint_evaluation, Category.id_comp]
        exact Iso.inv_hom_id_app pointCotensorNatIso X)
    have hPtL : ptL ≫ fromL = strictEquatorPoint (p ≫ q) i := by
      apply Over.OverMorphism.ext
      change (pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint (p ≫ q) (Lower i)) ≫
        relativeCotensorRestrict (p ≫ q) (equatorLower i) =
        pointCotensorNatIso.inv.app X ≫ relativeCotensorPoint (p ≫ q) (Equator i)
      rw [Category.assoc]
      congr 1
      apply pullback.hom_ext
      · simp [relativeCotensorPoint, relativeCotensorRestrict, constantFamily_pre]
      · simp [relativeCotensorPoint, relativeCotensorRestrict]
    have hFibL : Fibration LObj.hom := by
      let : Fibration (relativeEvaluation (p ≫ q) (lowerPoint i)) :=
        fibration_relativeEvaluation (p ≫ q) (lowerPoint i)
      change Fibration (relativeEvaluation (p ≫ q) (lowerPoint i) ≫ pointCotensorNatIso.hom.app X)
      infer_instance
    have hWeakL : WeakEquivalence LObj.hom := by
      let : WeakEquivalence (relativeCotensorPoint (p ≫ q) (Lower i)) :=
        weakEquivalence_relativeCotensorPoint_lower (p ≫ q) i
      have hSec : relativeCotensorPoint (p ≫ q) (Lower i) ≫
          relativeEvaluation (p ≫ q) (lowerPoint i) = 𝟙 _ :=
        relativeCotensorPoint_evaluation (p ≫ q) (lowerPoint i)
      let : WeakEquivalence (relativeEvaluation (p ≫ q) (lowerPoint i)) :=
        weakEquivalence_of_precomp_of_fac hSec
      change WeakEquivalence (relativeEvaluation (p ≫ q) (lowerPoint i) ≫
        pointCotensorNatIso.hom.app X)
      infer_instance
    have := subsingleton_π₀_kanFiber_of_trivial LObj hFibL hWeakL a
    have hCompFib : kanFiberMap (strictBoundaryRestriction p q i) a ≫
        kanFiberMap (strictTargetToComposite p q i) a =
        kanFiberMap toL a ≫ kanFiberMap fromL a := by
      have h1 : ((Over.pullback a).map (strictBoundaryRestriction p q i ≫
          strictTargetToComposite p q i)).left = ((Over.pullback a).map (toL ≫ fromL)).left := by
        rw [hFac]
      simpa only [Functor.map_comp, Over.comp_left] using h1
    rw [← mapπ₀_comp_apply, hCompFib, mapπ₀_comp_apply,
      Subsingleton.elim (mapπ₀ (kanFiberMap toL a) d₀) (π₀.mk (kanFiberBasepoint ptL a)),
      mapπ₀_kanFiberMap_basepoint ptL (strictEquatorPoint (p ≫ q) i) fromL hPtL a]
  · intro hKer
    obtain ⟨w, rfl⟩ := π₀.mk_surjective c
    let : Fibration (strictEquatorOver (p ≫ q) i).hom :=
      fibration_strictEquatorOver (p ≫ q) i
    let : (kanFiber (strictEquatorOver (p ≫ q) i) a).KanComplex :=
      kanFiber_kanComplex_of_fibration (strictEquatorOver (p ≫ q) i) a
    obtain ⟨e⟩ := exists_edge_of_sameComponent (by simpa only [mapπ₀_mk] using hKer.symm)
    let H := equatorFiberDiagram (p ≫ q) i a (SSet.yonedaEquiv.symm e.edge)
    let wMap := SSet.yonedaEquiv.symm w
    let γ := equatorFiberDiagram p i a wMap
    have hH₀ : (Equator i ◁ stdSimplex.δ (1 : Fin 2)) ≫ H =
        stdSimplex.isTerminalObj₀.from (Equator i ⊗ (Δ[0] : SSet.{u})) ≫ a := by
      dsimp only [H]
      rw [← equatorFiberDiagram_natural, e.δ_one_yonedaEquiv_symm]
      exact equatorFiberDiagram_basepoint (p ≫ q) i a
    have hH₁ : (Equator i ◁ stdSimplex.δ (0 : Fin 2)) ≫ H = γ := by
      dsimp only [H]
      rw [← equatorFiberDiagram_natural, e.δ_zero_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_comp]
      exact equatorFiberDiagram_inclusionMap p q i a wMap
    have hHBase : H ≫ (p ≫ q) =
        stdSimplex.isTerminalObj₀.from (Equator i ⊗ (Δ[1] : SSet.{u})) ≫ (a ≫ (p ≫ q)) :=
      equatorFiberDiagram_base (p ≫ q) i a (SSet.yonedaEquiv.symm e.edge)
    let : Mono (equatorLower.{u} i) := mono_equatorLower i
    let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (equatorLower.{u} i)
    let ppFlip := pp.flipTensor
    let topLeft : Lower i ⊗ (Δ[0] : SSet.{u}) ⟶ X := stdSimplex.isTerminalObj₀.from _ ≫ a
    let topRight : Equator i ⊗ (Δ[1] : SSet.{u}) ⟶ X := H
    have hCompat : (equatorLower i ▷ (Δ[0] : SSet.{u})) ≫ topLeft =
        (Equator i ◁ stdSimplex.δ (1 : Fin 2)) ≫ topRight := by
      dsimp only [topLeft, topRight]
      rw [hH₀, ← Category.assoc]
      exact congrArg (· ≫ a) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    let descX := ppFlip.isPushout.desc topLeft topRight hCompat
    have hAnodFlip : anodyneExtensions ppFlip.ι := by
      let eArrow : Arrow.mk pp.ι ≅ Arrow.mk ppFlip.ι := Arrow.isoMk (Iso.refl _) (β_ _ _)
      have hAnodPP : anodyneExtensions pp.ι :=
        anodyneExtensions_pushoutObjObjι' pp anodyne_δ_one
      intro U V f hf
      exact (HasLiftingProperty.iff_of_arrow_iso_left eArrow f).1 (hAnodPP f hf)
    let constZ : Lower i ⊗ (Δ[1] : SSet.{u}) ⟶ Z :=
      stdSimplex.isTerminalObj₀.from _ ≫ (a ≫ (p ≫ q))
    let sqX : CommSq descX ppFlip.ι (p ≫ q) constZ := ⟨by
      apply ppFlip.isPushout.hom_ext
      · rw [ppFlip.isPushout.inl_desc_assoc, ppFlip.inl_ι_assoc]
        dsimp only [topLeft, constZ]
        simp only [Category.assoc]
        rw [← Category.assoc ((curriedTensor SSet.{u}).obj _ |>.map _)]
        exact congrArg (· ≫ (a ≫ (p ≫ q))) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · rw [ppFlip.isPushout.inr_desc_assoc, ppFlip.inr_ι_assoc]
        dsimp only [topRight, constZ]
        rw [hHBase, ← Category.assoc ((curriedTensor SSet.{u}).map (equatorLower i) |>.app _)]
        exact congrArg (· ≫ (a ≫ (p ≫ q))) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    have : HasLiftingProperty ppFlip.ι (p ≫ q) :=
      hAnodFlip (p ≫ q) ((fibration_iff (p ≫ q)).1 inferInstance)
    let G := sqX.lift
    have hG_eq : (equatorLower i ▷ (Δ[1] : SSet.{u})) ≫ G = H := by
      change ((curriedTensor SSet.{u}).map (equatorLower i)).app (Δ[1] : SSet.{u}) ≫ G = H
      rw [← ppFlip.inr_ι, Category.assoc, sqX.fac_left, ppFlip.isPushout.inr_desc]
    let α : Lower i ⊗ (Δ[0] : SSet.{u}) ⟶ X := (Lower i ◁ stdSimplex.δ (0 : Fin 2)) ≫ G
    have hα_eq : (equatorLower i ▷ (Δ[0] : SSet.{u})) ≫ α = γ := by
      dsimp only [α]
      rw [← whisker_exchange_assoc, hG_eq, hH₁]
    have hα_base : α ≫ (p ≫ q) =
        stdSimplex.isTerminalObj₀.from (Lower i ⊗ (Δ[0] : SSet.{u})) ≫ (a ≫ (p ≫ q)) := by
      dsimp only [α]
      rw [Category.assoc, sqX.fac_right]
      dsimp only [constZ]
      rw [← Category.assoc]
      exact congrArg (· ≫ (a ≫ (p ≫ q))) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    -- Build the sphere `β : Sphere i ⊗ Δ[0] ⟶ Y` by gluing `α ≫ p` on `Lower i` and `const (a ≫ p)` on `Upper i`
    let α₀ : Lower i ⟶ X := lift (𝟙 (Lower i)) (stdSimplex.isTerminalObj₀.from _) ≫ α
    let γ₀ : Equator i ⟶ X := lift (𝟙 (Equator i)) (stdSimplex.isTerminalObj₀.from _) ≫ γ
    have hα₀_eq : equatorLower i ≫ α₀ = γ₀ := by
      dsimp only [α₀, γ₀]
      have hLift : equatorLower i ≫ lift (𝟙 (Lower i)) (stdSimplex.isTerminalObj₀.from _) =
          lift (𝟙 (Equator i)) (stdSimplex.isTerminalObj₀.from _) ≫
            (equatorLower i ▷ (Δ[0] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc, hLift, Category.assoc, hα_eq]
    have hγ₀_base : γ₀ ≫ p = stdSimplex.isTerminalObj₀.from (Equator i) ≫ (a ≫ p) := by
      dsimp only [γ₀, γ]
      rw [Category.assoc, equatorFiberDiagram_base, ← Category.assoc]
      exact congrArg (· ≫ (a ≫ p)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hα₀_base : α₀ ≫ (p ≫ q) =
        stdSimplex.isTerminalObj₀.from (Lower i) ≫ (a ≫ (p ≫ q)) := by
      dsimp only [α₀]
      rw [Category.assoc, hα_base, ← Category.assoc]
      exact congrArg (· ≫ (a ≫ (p ≫ q))) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hGlue : equatorLower i ≫ (α₀ ≫ p) =
        equatorUpper i ≫ (stdSimplex.isTerminalObj₀.from (Upper i) ≫ (a ≫ p)) := by
      rw [← Category.assoc, hα₀_eq, hγ₀_base, ← Category.assoc (equatorUpper i)]
      exact congrArg (· ≫ (a ≫ p)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    let β₀ : Sphere i ⟶ Y := (isPushout_hemispheres i).desc (α₀ ≫ p)
      (stdSimplex.isTerminalObj₀.from (Upper i) ≫ (a ≫ p)) hGlue
    have hβ₀_lower : lowerSphere i ≫ β₀ = α₀ ≫ p := (isPushout_hemispheres i).inl_desc _ _ _
    have hβ₀_upper : upperSphere i ≫ β₀ = stdSimplex.isTerminalObj₀.from (Upper i) ≫ (a ≫ p) :=
      (isPushout_hemispheres i).inr_desc _ _ _
    have hβ₀_base : β₀ ≫ q = stdSimplex.isTerminalObj₀.from (Sphere i) ≫ (a ≫ (p ≫ q)) := by
      apply (isPushout_hemispheres i).hom_ext
      · rw [← Category.assoc, hβ₀_lower, Category.assoc, hα₀_base, ← Category.assoc (lowerSphere i)]
        exact congrArg (· ≫ (a ≫ (p ≫ q))) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · rw [← Category.assoc, hβ₀_upper, Category.assoc, Category.assoc,
          ← Category.assoc (upperSphere i)]
        exact congrArg (· ≫ (a ≫ (p ≫ q))) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    -- Lift `(α₀, β₀)` to a point `s₀ : Δ[0] ⟶ kanFiber (strictHemisphereSourceOver p q i) a`
    let sSphere : (Δ[0] : SSet.{u}) ⟶ relativeCotensor q (Sphere i) :=
      pullback.lift (curry (fst (Sphere i) (Δ[0] : SSet.{u}) ≫ β₀))
        ((a ≫ p ≫ q) ≫ pointCotensorNatIso.inv.app Z) (by
          apply uncurry_injective
          rw [uncurry_natural_right, uncurry_curry, Category.assoc, hβ₀_base,
            constantFamily, uncurry_pre_comp, uncurry_pointCotensor_inv]
          simp only [← Category.assoc]
          exact congrArg (· ≫ (a ≫ p ≫ q)) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    let sTotal : (Δ[0] : SSet.{u}) ⟶ liftedSphere p q i :=
      pullback.lift (curry (fst (Lower i) (Δ[0] : SSet.{u}) ≫ α₀)) sSphere (by
        dsimp only [sSphere]
        rw [← Category.assoc (pullback.lift _ _ _), pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, uncurry_pre_comp, uncurry_curry,
          Category.assoc, ← hβ₀_lower, ← Category.assoc (lowerSphere i ▷ _), whiskerRight_fst,
          Category.assoc])
    have hsBase : sTotal ≫ (strictHemisphereSourceOver p q i).hom = a := by
      change sTotal ≫ (liftedSphereLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X) = a
      rw [← Category.assoc, liftedSphereLastEvaluation, ← Category.assoc, pullback.lift_fst]
      have hEv : curry (fst (Lower i) (Δ[0] : SSet.{u}) ≫ α₀) ≫ pointEvaluation (lowerPoint i) X =
          a ≫ pointCotensorNatIso.inv.app X := by
        apply uncurry_injective
        rw [pointEvaluation, uncurry_pre_comp, uncurry_curry, ← Category.assoc, whiskerRight_fst,
          Category.assoc, uncurry_pointCotensor_inv, lowerPoint, Category.assoc, hα₀_eq]
        dsimp only [γ₀, γ]
        have hEqLast : SSet.const (boundaryLastVertex i) ≫
            lift (𝟙 (Equator i)) (stdSimplex.isTerminalObj₀.from _) =
            lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) ≫
              (SSet.const (boundaryLastVertex i) ▷ (Δ[0] : SSet.{u})) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc (SSet.const _), hEqLast, Category.assoc, equatorFiberDiagram_last]
        simp only [← Category.assoc]
        exact congrArg (· ≫ a) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [hEv, Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id a
    let sFib : (Δ[0] : SSet.{u}) ⟶ kanFiber (strictHemisphereSourceOver p q i) a :=
      pullback.lift sTotal (𝟙 _) (hsBase.trans (Category.id_comp a).symm)
    have hRestrEq : sFib ≫ kanFiberMap (strictBoundaryRestriction p q i) a =
        wMap ≫ kanFiberMap (strictTargetComparison p q i) a := by
      apply pullback.hom_ext
      · rw [Category.assoc sFib, Category.assoc wMap,
          show kanFiberMap (strictBoundaryRestriction p q i) a ≫
              pullback.fst (strictHemisphereTargetOver p q i).hom a =
            pullback.fst (strictHemisphereSourceOver p q i).hom a ≫ restrictionOver p q i from
            pullback.lift_fst _ _ _,
          show kanFiberMap (strictTargetComparison p q i) a ≫
              pullback.fst (strictHemisphereTargetOver p q i).hom a =
            pullback.fst (strictEquatorOver p i).hom a ≫ targetComparisonOver p q i from
            pullback.lift_fst _ _ _,
          ← Category.assoc sFib, ← Category.assoc wMap, pullback.lift_fst]
        apply pullback.hom_ext
        · simp only [Category.assoc, restrictionOver, targetComparisonOver, pullback.lift_fst]
          dsimp only [sTotal]
          rw [pullback.lift_fst_assoc]
          apply uncurry_injective
          rw [uncurry_pre_comp, uncurry_curry, ← Category.assoc, whiskerRight_fst, Category.assoc,
            hα₀_eq]
          dsimp only [γ₀, γ, equatorFiberDiagram]
          have hFstLift : fst (Equator i) (Δ[0] : SSet.{u}) ≫
              lift (𝟙 (Equator i)) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [← Category.assoc (fst _ _), hFstLift, Category.id_comp]
        · simp only [Category.assoc, restrictionOver, targetComparisonOver, pullback.lift_snd]
          dsimp only [sTotal, sSphere]
          rw [pullback.lift_snd_assoc]
          have hSndW : wMap ≫ pullback.fst (strictEquatorOver p i).hom a ≫
              pullback.snd ((ihom (Equator i)).map p) (constantFamily (Equator i) Y) =
              (a ≫ p) ≫ pointCotensorNatIso.inv.app Y := by
            have hSnd : pullback.snd ((ihom (Equator i)).map p) (constantFamily (Equator i) Y) =
                relativeEvaluation p (SSet.const (boundaryLastVertex i)) ≫
                  (ihom (Δ[0] : SSet.{u})).map p := by
              dsimp only [relativeEvaluation, pointEvaluation]
              rw [Category.assoc, ← (pre (SSet.const (boundaryLastVertex i))).naturality p,
                pullback.condition_assoc, constantFamily_pointEvaluation, Category.comp_id]
            have h1 : (wMap ≫ pullback.fst (strictEquatorOver p i).hom a) ≫
                relativeEvaluation p (SSet.const (boundaryLastVertex i)) ≫
                  pointCotensorNatIso.hom.app X = a := by
              change wMap ≫ pullback.fst (strictEquatorOver p i).hom a ≫
                (strictEquatorOver p i).hom = a
              rw [pullback.condition, ← Category.assoc wMap,
                stdSimplex.isTerminalObj₀.hom_ext (wMap ≫ pullback.snd _ a) (𝟙 _), Category.id_comp]
            have h2 : (wMap ≫ pullback.fst (strictEquatorOver p i).hom a) ≫
                relativeEvaluation p (SSet.const (boundaryLastVertex i)) =
                a ≫ pointCotensorNatIso.inv.app X := by
              calc (wMap ≫ pullback.fst (strictEquatorOver p i).hom a) ≫
                    relativeEvaluation p (SSet.const (boundaryLastVertex i))
                  = ((wMap ≫ pullback.fst (strictEquatorOver p i).hom a) ≫
                      relativeEvaluation p (SSet.const (boundaryLastVertex i)) ≫
                        pointCotensorNatIso.hom.app X) ≫
                      pointCotensorNatIso.inv.app X := by
                    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
                _ = a ≫ pointCotensorNatIso.inv.app X :=
                    congrArg (· ≫ pointCotensorNatIso.inv.app X) h1
            rw [← Category.assoc wMap, hSnd, ← Category.assoc, h2, Category.assoc,
              ← pointCotensorNatIso.inv.naturality p]
            rfl
          apply pullback.hom_ext
          · simp only [Category.assoc, relativeCotensorRestrict_fst, relativeCotensorPoint_fst,
              pullback.lift_fst_assoc]
            rw [← Category.assoc wMap, ← Category.assoc (wMap ≫ _), Category.assoc wMap,
              hSndW]
            apply uncurry_injective
            rw [uncurry_pre_comp, uncurry_curry, ← Category.assoc, whiskerRight_fst, Category.assoc,
              hβ₀_upper, constantFamily, uncurry_pre_comp, uncurry_pointCotensor_inv]
            simp only [← Category.assoc]
            exact congrArg (· ≫ (a ≫ p)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
          · simp only [Category.assoc, relativeCotensorRestrict, relativeCotensorPoint,
              pullback.lift_snd]
            rw [← Category.assoc wMap, ← Category.assoc (wMap ≫ _), Category.assoc wMap, hSndW,
              Category.assoc, ← pointCotensorNatIso.inv.naturality q]
            rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    refine ⟨mapπ₀ (kanFiberMap (strictSourcePullbackComparison p q i) a)
      (π₀.mk (SSet.yonedaEquiv sFib)), ?_⟩
    apply (bijective_mapComponents_of_weakEquivalence
      (kanFiberMap (strictTargetComparison p q i) a)).1
    rw [strictFiberBoundaryComponents_apply, mapπ₀_mk, mapπ₀_mk,
      ← SSet.yonedaEquiv_comp, ← Equiv.apply_symm_apply SSet.yonedaEquiv w,
      ← SSet.yonedaEquiv_comp, hRestrEq]

end ExactAtFiber

section DegreeZeroOrbitExactness

open LeanFormalizations.Quasicategories.KanHomotopyCategory

/-- The canonical basepoint vertex of the strict fiber `pullback p (a ≫ p)` over `a ≫ p`. -/
def strictFiberBasepoint (a : (Δ[0] : SSet.{u}) ⟶ X) : (pullback p (a ≫ p)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift a (𝟙 (Δ[0] : SSet.{u})) (by simp))

/-- The canonical fiber inclusion `F_p ⟶ F_{p ≫ q}` over `a : Δ[0] ⟶ X`. -/
def strictFiberInclusion (a : (Δ[0] : SSet.{u}) ⟶ X) :
    pullback p (a ≫ p) ⟶ pullback (p ≫ q) (a ≫ p ≫ q) :=
  pullback.lift (pullback.fst p (a ≫ p)) (pullback.snd p (a ≫ p)) (by
    rw [← Category.assoc, pullback.condition, Category.assoc, Category.assoc])

/-- At degree `0`, evaluation at the first vertex identifies the strict fiber of
`strictEquatorOver p 0` over `a` isomorphically with the strict fiber `pullback p (a ≫ p)`. -/
def strictEquatorZeroFiberIso (a : (Δ[0] : SSet.{u}) ⟶ X) :
    kanFiber (strictEquatorOver p 0) a ≅ pullback p (a ≫ p) where
  hom := pullback.lift
    (lift (stdSimplex.isTerminalObj₀.from _ ≫ degreeZeroEquatorFirst) (𝟙 _) ≫
      equatorFiberDiagram p 0 a (𝟙 _))
    (stdSimplex.isTerminalObj₀.from _)
    (by
      rw [Category.assoc, equatorFiberDiagram_base, ← Category.assoc]
      exact congrArg (· ≫ (a ≫ p)) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  inv := equatorFiberLift p 0 a
    (equatorFamily (pullback.fst p (a ≫ p)) (stdSimplex.isTerminalObj₀.from _ ≫ a))
    (by
      rw [← boundaryOneInr_eq, equatorFamily_last, ← Category.assoc]
      exact congrArg (· ≫ a) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (by
      apply hom_ext_equatorFamily
      · rw [← Category.assoc, equatorFamily_first, Category.assoc, pullback.condition,
          ← Category.assoc, ← Category.assoc]
        simp only [Category.assoc]
        rw [← Category.assoc (snd _ _), ← Category.assoc (boundaryOneInl ▷ _)]
        exact congrArg (· ≫ (a ≫ p)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · rw [← Category.assoc, equatorFamily_last]
        simp only [Category.assoc]
        rw [← Category.assoc (snd _ _), ← Category.assoc (boundaryOneInr ▷ _)]
        exact congrArg (· ≫ (a ≫ p)) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  hom_inv_id := by
    apply equatorFiber_hom_ext p 0 a
    rw [equatorFiberDiagram_natural, equatorFiberDiagram_lift]
    apply hom_ext_equatorFamily
    · rw [← whisker_exchange_assoc, equatorFamily_first, ← Category.assoc, whiskerLeft_snd,
        Category.assoc, pullback.lift_fst, ← Category.assoc]
      have hLift : snd (Δ[0] : SSet.{u}) (kanFiber (strictEquatorOver p 0) a) ≫
          lift (stdSimplex.isTerminalObj₀.from _ ≫ degreeZeroEquatorFirst) (𝟙 _) =
          boundaryOneInl ▷ (kanFiber (strictEquatorOver p 0) a) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, whiskerRight_fst, degreeZeroEquatorFirst]
          rw [← Category.assoc]
          exact congrArg (· ≫ boundaryOneInl) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp
      rw [hLift]
    · rw [← whisker_exchange_assoc, equatorFamily_last, ← Category.assoc, whiskerLeft_snd,
        Category.assoc, boundaryOneInr_eq, equatorFiberDiagram_last]
      simp only [← Category.assoc]
      exact congrArg (· ≫ a) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.id_comp, Category.assoc, pullback.lift_fst, ← Category.assoc]
      let invM := equatorFiberLift p 0 a
        (equatorFamily (pullback.fst p (a ≫ p)) (stdSimplex.isTerminalObj₀.from _ ≫ a))
        (by
          rw [← boundaryOneInr_eq, equatorFamily_last, ← Category.assoc]
          exact congrArg (· ≫ a) (stdSimplex.isTerminalObj₀.hom_ext _ _))
        (by
          apply hom_ext_equatorFamily
          · rw [← Category.assoc, equatorFamily_first, Category.assoc, pullback.condition,
              ← Category.assoc, ← Category.assoc]
            simp only [Category.assoc]
            rw [← Category.assoc (snd _ _), ← Category.assoc (boundaryOneInl ▷ _)]
            exact congrArg (· ≫ (a ≫ p)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
          · rw [← Category.assoc, equatorFamily_last]
            simp only [Category.assoc]
            rw [← Category.assoc (snd _ _), ← Category.assoc (boundaryOneInr ▷ _)]
            exact congrArg (· ≫ (a ≫ p)) (stdSimplex.isTerminalObj₀.hom_ext _ _))
      have hLift : invM ≫ lift (stdSimplex.isTerminalObj₀.from _ ≫ degreeZeroEquatorFirst) (𝟙 _) =
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (boundaryOneInl ▷ _) ≫
            (Equator 0 ◁ invM) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerLeft_fst, whiskerRight_fst, lift_fst,
            degreeZeroEquatorFirst]
          rw [← Category.assoc, ← Category.assoc (lift _ _)]
          exact congrArg (· ≫ boundaryOneInl) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · simp
      change (invM ≫ lift (stdSimplex.isTerminalObj₀.from _ ≫ degreeZeroEquatorFirst) (𝟙 _)) ≫
        equatorFiberDiagram p 0 a (𝟙 _) = pullback.fst p (a ≫ p)
      rw [hLift, Category.assoc, Category.assoc, ← equatorFiberDiagram_natural, Category.comp_id]
      dsimp only [invM]
      rw [equatorFiberDiagram_lift, equatorFamily_first, ← Category.assoc, lift_snd, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem strictEquatorZeroFiberIso_basepoint (a : (Δ[0] : SSet.{u}) ⟶ X) :
    (strictEquatorZeroFiberIso p a).hom.app (op ⦋0⦌)
      (kanFiberBasepoint (strictEquatorPoint p 0) a) = strictFiberBasepoint p a := by
  let bpMap : (Δ[0] : SSet.{u}) ⟶ kanFiber (strictEquatorOver p 0) a :=
    SSet.yonedaEquiv.symm (kanFiberBasepoint (strictEquatorPoint p 0) a)
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (kanFiberBasepoint (strictEquatorPoint p 0) a)]
  dsimp only [strictFiberBasepoint]
  rw [← SSet.yonedaEquiv_comp]
  congr 1
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, strictEquatorZeroFiberIso, pullback.lift_fst,
      ← Category.assoc]
    have hLift : bpMap ≫
        lift (stdSimplex.isTerminalObj₀.from _ ≫ degreeZeroEquatorFirst) (𝟙 _) =
        lift degreeZeroEquatorFirst (𝟙 _) ≫ (Equator 0 ◁ bpMap) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
        rw [← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
          Category.id_comp]
      · simp
    change (bpMap ≫ lift (stdSimplex.isTerminalObj₀.from _ ≫ degreeZeroEquatorFirst) (𝟙 _)) ≫
      equatorFiberDiagram p 0 a (𝟙 _) = a
    rw [hLift, Category.assoc, ← equatorFiberDiagram_natural, Category.comp_id]
    dsimp only [bpMap]
    rw [equatorFiberDiagram_basepoint, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      Category.id_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

theorem strictEquatorZeroFiberIso_inclusion (a : (Δ[0] : SSet.{u}) ⟶ X) :
    kanFiberMap (strictInclusionMap p q 0) a ≫ (strictEquatorZeroFiberIso (p ≫ q) a).hom =
      (strictEquatorZeroFiberIso p a).hom ≫ strictFiberInclusion p q a := by
  apply pullback.hom_ext
  · simp only [Category.assoc, strictEquatorZeroFiberIso, strictFiberInclusion, pullback.lift_fst]
    have hLift : kanFiberMap (strictInclusionMap p q 0) a ≫
        lift (stdSimplex.isTerminalObj₀.from _ ≫ degreeZeroEquatorFirst) (𝟙 _) =
        lift (stdSimplex.isTerminalObj₀.from _ ≫ degreeZeroEquatorFirst) (𝟙 _) ≫
          (Equator 0 ◁ kanFiberMap (strictInclusionMap p q 0) a) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
        rw [← Category.assoc]
        exact congrArg (· ≫ degreeZeroEquatorFirst) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · simp
    rw [← Category.assoc, hLift, Category.assoc, ← equatorFiberDiagram_natural, Category.comp_id,
      ← Category.id_comp (kanFiberMap (strictInclusionMap p q 0) a),
      equatorFiberDiagram_inclusionMap]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The basepoint vertex `v` of `qFiber q z` over `z = SSet.yonedaEquiv (a ≫ p ≫ q)`
determined by `a ≫ p`. -/
def strictSecondFiberPoint (a : (Δ[0] : SSet.{u}) ⟶ X) :
    (qFiber q (SSet.yonedaEquiv (a ≫ p ≫ q))) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (a ≫ p) (𝟙 (Δ[0] : SSet.{u})) (by
    rw [Category.id_comp, Category.assoc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]))

theorem strictSecondFiberPoint_proj (a : (Δ[0] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv.symm ((qFiberProjection q (SSet.yonedaEquiv (a ≫ p ≫ q))).app (op ⦋0⦌)
      (strictSecondFiberPoint p q a)) = a ≫ p := by
  rw [strictSecondFiberPoint, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst]

/-- The strict fiber inclusion written with domain matching `degreeOneFiberComponentAction`. -/
def strictFiberInclusionAt (a : (Δ[0] : SSet.{u}) ⟶ X) :
    pullback p (SSet.yonedaEquiv.symm
      ((qFiberProjection q (SSet.yonedaEquiv (a ≫ p ≫ q))).app (op ⦋0⦌)
        (strictSecondFiberPoint p q a))) ⟶
    pullback (p ≫ q) (a ≫ p ≫ q) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    calc pullback.fst _ _ ≫ p ≫ q
        = (pullback.fst _ _ ≫ p) ≫ q := (Category.assoc _ _ _).symm
      _ = (pullback.snd _ _ ≫ SSet.yonedaEquiv.symm
            ((qFiberProjection q (SSet.yonedaEquiv (a ≫ p ≫ q))).app (op ⦋0⦌)
              (strictSecondFiberPoint p q a))) ≫ q :=
          congrArg (· ≫ q) pullback.condition
      _ = pullback.snd _ _ ≫ (SSet.yonedaEquiv.symm
            ((qFiberProjection q (SSet.yonedaEquiv (a ≫ p ≫ q))).app (op ⦋0⦌)
              (strictSecondFiberPoint p q a)) ≫ q) := Category.assoc _ _ _
      _ = pullback.snd _ _ ≫ (a ≫ p) ≫ q := by rw [strictSecondFiberPoint_proj]
      _ = pullback.snd _ _ ≫ a ≫ p ≫ q := by rw [Category.assoc])

set_option maxHeartbeats 800000 in
/-- **Pointed-set tail orbit exactness at `π₀(f)`**: over every vertex `a : Δ[0] ⟶ X`,
two components of the strict fiber `F_p` have the same image in `π₀(F_{p ≫ q})` if and
only if they lie in the same orbit of `degreeOneFiberComponentAction` (the action of the
loop group `Aut(v) = π₁(F_q, p(a))` on `π₀(F_p)`). -/
theorem strictFiber_degreeZero_sameImage_iff_orbit [Fibration p] [Fibration q]
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex]
    (a : (Δ[0] : SSet.{u}) ⟶ X) (hp : leftFibrations p)
    (c₁ c₂ : π₀ (pullback p (SSet.yonedaEquiv.symm
      ((qFiberProjection q (SSet.yonedaEquiv (a ≫ p ≫ q))).app (op ⦋0⦌)
        (strictSecondFiberPoint p q a))))) :
    mapπ₀ (strictFiberInclusionAt p q a) c₁ = mapπ₀ (strictFiberInclusionAt p q a) c₂ ↔
      ∃ ℓ : Aut (HomotopyCategory.mk (strictSecondFiberPoint p q a)),
        (degreeOneFiberComponentAction p hp q (SSet.yonedaEquiv (a ≫ p ≫ q))
          (strictSecondFiberPoint p q a)).smul ℓ c₁ = c₂ := by
  let z := SSet.yonedaEquiv (a ≫ p ≫ q)
  let v := strictSecondFiberPoint p q a
  let π := qFiberProjection q z
  let y := π.app (op ⦋0⦌) v
  let b := SSet.yonedaEquiv.symm y
  let : (qFiber q z).KanComplex := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have hq := (kanFibrations_eq_left_inf_right ▸ (fibration_iff q).1 ‹Fibration q›).1
    exact kanComplex_pullback_of_leftFibrations q hq (SSet.const z)
  let : (pullback (p ≫ q) (a ≫ p ≫ q)).KanComplex := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have hpq : Fibration (p ≫ q) := inferInstance
    have hPb : Fibration (pullback.snd (p ≫ q) (a ≫ p ≫ q)) :=
      (fibration_iff _).2 ((fibrations _).of_isPullback
        (IsPullback.of_hasPullback (p ≫ q) (a ≫ p ≫ q)) (mem_fibrations _))
    exact isFibrant_of_fibration (pullback.snd (p ≫ q) (a ≫ p ≫ q))
  constructor
  · intro hEq
    obtain ⟨w₁, rfl⟩ := π₀.mk_surjective c₁
    obtain ⟨w₂, rfl⟩ := π₀.mk_surjective c₂
    obtain ⟨e⟩ := exists_edge_of_sameComponent (by simpa only [mapπ₀_mk] using hEq)
    let eX : (Δ[1] : SSet.{u}) ⟶ X :=
      SSet.yonedaEquiv.symm e.edge ≫ pullback.fst (p ≫ q) (a ≫ p ≫ q)
    have heX_base : (eX ≫ p) ≫ q = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.const z := by
      dsimp only [eX]
      rw [Category.assoc, Category.assoc,
        pullback.condition (f := p ≫ q) (g := a ≫ p ≫ q), ← Category.assoc,
        ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      exact congrArg (· ≫ (a ≫ p ≫ q)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    let loopMap : (Δ[1] : SSet.{u}) ⟶ qFiber q z :=
      pullback.lift (eX ≫ p) (stdSimplex.isTerminalObj₀.from _) heX_base
    have hEnd (j : Fin 2) (w : (pullback p b) _⦋0⦌)
        (hj : stdSimplex.δ j ≫ SSet.yonedaEquiv.symm e.edge =
          SSet.yonedaEquiv.symm w ≫ strictFiberInclusionAt p q a) :
        stdSimplex.δ j ≫ loopMap = SSet.yonedaEquiv.symm v := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← Category.assoc, hj,
          Category.assoc (SSet.yonedaEquiv.symm w), strictFiberInclusionAt,
          pullback.lift_fst, Category.assoc, pullback.condition, ← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm w ≫ pullback.snd p b) (𝟙 _),
          Category.id_comp, strictSecondFiberPoint_proj]
        dsimp only [v]
        rw [strictSecondFiberPoint, Equiv.symm_apply_apply, pullback.lift_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hLoopSrc : (qFiber q z).δ 1 (SSet.yonedaEquiv loopMap) = v := by
      rw [← stdSimplex.yonedaEquiv_δ_comp,
        hEnd 1 w₁ (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_comp _ _).symm),
        Equiv.apply_symm_apply]
    have hLoopTgt : (qFiber q z).δ 0 (SSet.yonedaEquiv loopMap) = v := by
      rw [← stdSimplex.yonedaEquiv_δ_comp,
        hEnd 0 w₂ (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_comp _ _).symm),
        Equiv.apply_symm_apply]
    let loop : Edge v v := Edge.mk (SSet.yonedaEquiv loopMap) hLoopSrc hLoopTgt
    let loopY : Edge y y := loop.map π
    have hg : eX ≫ p = SSet.yonedaEquiv.symm loopY.edge := by
      change eX ≫ p = SSet.yonedaEquiv.symm (π.app (op ⦋1⦌) (SSet.yonedaEquiv loopMap))
      rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
      exact (pullback.lift_fst _ _ _).symm
    let eFamily := fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ eX
    have hFamily : eFamily ≫ p = fst _ (Δ[0] : SSet.{u}) ≫ SSet.yonedaEquiv.symm loopY.edge :=
      (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) hg)
    let sec := (sectionSpaceHomEquiv p (SSet.yonedaEquiv.symm loopY.edge) Δ[0]).symm
      ⟨eFamily, hFamily⟩
    have hEnds (j : Fin 2) :
        sec ≫ edgeSectionEvaluationToTotal p (SSet.yonedaEquiv.symm loopY.edge) j =
          stdSimplex.δ j ≫ eX := by
      rw [edgeSectionEvaluationToTotal_comp, Equiv.apply_symm_apply, ← Category.assoc,
        pointRestriction, Category.assoc]
      dsimp only [eFamily]
      rw [← Category.assoc (lift _ _), lift_fst, Category.id_comp]
    have hw₁ : sec ≫ edgeSourceEvaluation p loopY = SSet.yonedaEquiv.symm w₁ := by
      apply pullback.hom_ext
      · rw [Category.assoc, edgeSourceEvaluation_fst, hEnds, ← Category.assoc,
          e.δ_one_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_comp,
          Category.assoc, strictFiberInclusionAt, pullback.lift_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hw₂ : sec ≫ edgeTargetEvaluation p loopY = SSet.yonedaEquiv.symm w₂ := by
      apply pullback.hom_ext
      · rw [Category.assoc, edgeTargetEvaluation_fst, hEnds, ← Category.assoc,
          e.δ_zero_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_comp,
          Category.assoc, strictFiberInclusionAt, pullback.lift_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let : IsGroupoid (qFiber q z).HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
    refine ⟨Aut.of (asIso (HomotopyCategory.homMk loop)), ?_⟩
    have hSrc : mapπ₀ (edgeSourceEvaluation p loopY) (π₀.mk (SSet.yonedaEquiv sec)) = π₀.mk w₁ := by
      rw [mapπ₀_mk, ← SSet.yonedaEquiv_comp, hw₁, Equiv.apply_symm_apply]
    have hTgt : mapπ₀ (edgeTargetEvaluation p loopY) (π₀.mk (SSet.yonedaEquiv sec)) = π₀.mk w₂ := by
      rw [mapπ₀_mk, ← SSet.yonedaEquiv_comp, hw₂, Equiv.apply_symm_apply]
    change (leftFibrationTransportFunctor p hp ⋙ kanComponents).map
      ((mapHomotopyCategory π).map (HomotopyCategory.homMk loop)) (π₀.mk w₁) = π₀.mk w₂
    rw [mapHomotopyCategory_map_homMk]
    exact (congrArg _ hSrc.symm).trans ((transport_component_of_lift p hp loopY _).trans hTgt)
  · rintro ⟨ℓ, rfl⟩
    obtain ⟨loop, hLoop⟩ := homMk_surjective ℓ.asIso.hom
    let loopY : Edge y y := loop.map π
    obtain ⟨s, hs⟩ := (sourceComponent_bijective p hp loopY).2 c₁
    obtain ⟨s₀, rfl⟩ := π₀.mk_surjective s
    have hAct : (degreeOneFiberComponentAction p hp q z v).smul ℓ c₁ =
        mapπ₀ (edgeTargetEvaluation p loopY) (π₀.mk s₀) := by
      rw [← hs]
      change (leftFibrationTransportFunctor p hp ⋙ kanComponents).map
        ((mapHomotopyCategory π).map ℓ.asIso.hom) _ = _
      rw [← hLoop, mapHomotopyCategory_map_homMk]
      exact transport_component_of_lift p hp loopY (π₀.mk s₀)
    rw [hAct, ← hs, mapπ₀_mk, mapπ₀_mk, mapπ₀_mk, mapπ₀_mk]
    let fam := (sectionSpaceHomEquiv p (SSet.yonedaEquiv.symm loopY.edge) Δ[0])
      (SSet.yonedaEquiv.symm s₀)
    let eX : (Δ[1] : SSet.{u}) ⟶ X :=
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) ≫ fam.1
    have heX_p : eX ≫ p = SSet.yonedaEquiv.symm loopY.edge := by
      dsimp only [eX]
      rw [Category.assoc, fam.2, ← Category.assoc, lift_fst, Category.id_comp]
    have heX_pq : eX ≫ (p ≫ q) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ (a ≫ p ≫ q) := by
      have hz : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) = a ≫ p ≫ q := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      rw [← Category.assoc, heX_p]
      change SSet.yonedaEquiv.symm (π.app (op ⦋1⦌) loop.edge) ≫ q = _
      rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.condition, ← Category.assoc]
      calc (SSet.yonedaEquiv.symm loop.edge ≫ pullback.snd q (SSet.const z)) ≫ SSet.const z
          = (SSet.yonedaEquiv.symm loop.edge ≫ pullback.snd q (SSet.const z)) ≫ (a ≫ p ≫ q) :=
            congrArg (_ ≫ ·) hz
        _ = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ (a ≫ p ≫ q) :=
            congrArg (· ≫ (a ≫ p ≫ q)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    let eF : (Δ[1] : SSet.{u}) ⟶ pullback (p ≫ q) (a ≫ p ≫ q) :=
      pullback.lift eX (stdSimplex.isTerminalObj₀.from _) heX_pq
    have hEndF (j : Fin 2) :
        stdSimplex.δ j ≫ eX =
          SSet.yonedaEquiv.symm s₀ ≫ edgeSectionEvaluationToTotal p
            (SSet.yonedaEquiv.symm loopY.edge) j := by
      rw [edgeSectionEvaluationToTotal_comp]
      dsimp only [eX, fam]
      rw [← Category.assoc]
      have hLift : stdSimplex.δ j ≫ lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[0] : SSet.{u})) ≫
            (stdSimplex.δ j ▷ (Δ[0] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, whiskerRight_fst, lift_fst, Category.comp_id,
            ← Category.assoc, lift_fst,
            stdSimplex.isTerminalObj₀.hom_ext (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _),
            Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hLift, Category.assoc]
    refine π₀.sound (Edge.mk (SSet.yonedaEquiv eF) ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.apply_symm_apply SSet.yonedaEquiv s₀,
        ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hEndF 1, Category.assoc, Category.assoc,
          strictFiberInclusionAt, pullback.lift_fst, edgeSourceEvaluation_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.apply_symm_apply SSet.yonedaEquiv s₀,
        ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hEndF 0, Category.assoc, Category.assoc,
          strictFiberInclusionAt, pullback.lift_fst, edgeTargetEvaluation_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end DegreeZeroOrbitExactness

end FiberExactness

end

end HigherToposTheory.RelativeHomotopyBoundary
