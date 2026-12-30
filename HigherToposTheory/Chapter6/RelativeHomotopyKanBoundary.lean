module

public import HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import all HigherToposTheory.Chapter6.KanArrowPushout
import Mathlib.AlgebraicTopology.ModelCategory.Over
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.Quasicategories.SectionSpacePostcomposition

/-!
# The strict hemisphere boundary over the last vertex

The unreflected terms in the Kan model live in the same strict slice.
The restriction, its constant point and the map from the composite
sphere use the last-vertex evaluations of the printed diagrams.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)

abbrev liftedSphereLastEvaluation (i : ℕ) :
    liftedSphere p q i ⟶ (ihom (Δ[0] : SSet.{u})).obj X :=
  pullback.fst _ _ ≫ pointEvaluation (lowerPoint i) X

abbrev liftedEquatorOverLastEvaluation (i : ℕ) :
    liftedEquatorOver p q i ⟶ (ihom (Δ[0] : SSet.{u})).obj X :=
  pullback.fst _ _ ≫ pointEvaluation (SSet.const (boundaryLastVertex i)) X

/-- The enhanced restriction covers the last equator vertex. -/
theorem restrictionOver_lastEvaluation (i : ℕ) :
    restrictionOver p q i ≫ liftedEquatorOverLastEvaluation p q i =
      liftedSphereLastEvaluation p q i := by
  rw [liftedEquatorOverLastEvaluation, ← Category.assoc, restrictionOver, pullback.lift_fst,
    Category.assoc, liftedSphereLastEvaluation, pointEvaluation, pointEvaluation, ← pre_comp_app]

/-- The constant point is a section of the last-vertex evaluation. -/
theorem liftedEquatorOverPoint_lastEvaluation (i : ℕ) :
    liftedEquatorOverPoint p q i ≫ liftedEquatorOverLastEvaluation p q i = 𝟙 _ := by
  rw [liftedEquatorOverLastEvaluation, ← Category.assoc, liftedEquatorOverPoint, pullback.lift_fst]
  exact constantFamily_pointEvaluation _ X

/-- The map into the boundary source covers the composite sphere's evaluation. -/
theorem compositeSphereMap_lastEvaluation (i : ℕ) :
    compositeSphereMap p q i ≫ liftedSphereLastEvaluation p q i =
      relativeEvaluation (p ≫ q) (SSet.const (boundaryLastVertex (i + 1))) := by
  rw [relativeEvaluation, liftedSphereLastEvaluation, ← Category.assoc, compositeSphereMap,
    pullback.lift_fst,
    Category.assoc, pointEvaluation, pointEvaluation, ← pre_comp_app,
    Category.assoc (SSet.const (boundaryLastVertex i)), equatorLastVertex_lowerSphere]

/-- The map in the strict slice retains the whole upper-hemisphere lift. -/
def restrictionOverLastVertex (i : ℕ) :
    Over.mk (liftedSphereLastEvaluation p q i) ⟶
      Over.mk (liftedEquatorOverLastEvaluation p q i) :=
  Over.homMk (restrictionOver p q i) (restrictionOver_lastEvaluation p q i)

/-- The actual point in the strict slice. -/
def liftedEquatorPointOverLastVertex (i : ℕ) :
    Over.mk (𝟙 ((ihom (Δ[0] : SSet.{u})).obj X)) ⟶ Over.mk (liftedEquatorOverLastEvaluation p q i) :=
  Over.homMk (liftedEquatorOverPoint p q i) (liftedEquatorOverPoint_lastEvaluation p q i)

/-- The preceding map from the composite sphere in the strict slice. -/
def compositeSphereMapOverLastVertex (i : ℕ) :
    Over.mk (relativeEvaluation (p ≫ q) (SSet.const (boundaryLastVertex (i + 1)))) ⟶
      Over.mk (liftedSphereLastEvaluation p q i) :=
  Over.homMk (compositeSphereMap p q i) (compositeSphereMap_lastEvaluation p q i)

/-- Restrict the strict slice map to the fiber at the specified vertex. -/
def restrictionOverLastFiber (i : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X) :
    pullback (liftedSphereLastEvaluation p q i) a ⟶
      pullback (liftedEquatorOverLastEvaluation p q i) a :=
  vertexFiberMap _ _ (restrictionOver p q i) (restrictionOver_lastEvaluation p q i) a

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation after pulling back a cotensor is a fibration when the
parameter family evaluated at that same point is a fibration. -/
theorem fibration_evaluate_pullback_cotensor [Fibration p]
    {B K : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ K)
    (d : B ⟶ (ihom K).obj Y) [Fibration (d ≫ pointEvaluation a Y)] :
    Fibration (pullback.fst ((ihom K).map p) d ≫ pointEvaluation a X) := by
  let : Mono a := mono_of_mono_fac
    (stdSimplex.isTerminalObj₀.hom_ext (a ≫ stdSimplex.isTerminalObj₀.from K) (𝟙 _))
  let E := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom a p
  let R := pullback ((ihom (Δ[0] : SSet.{u})).map p) (d ≫ pointEvaluation a Y)
  let l : R ⟶ E.pt := E.isPullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ d)
    (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hl₁ : l ≫ E.fst = pullback.fst _ _ := E.isPullback.lift_fst _ _ _
  have hl₂ : l ≫ E.snd = pullback.snd _ _ ≫ d := E.isPullback.lift_snd _ _ _
  have hR : IsPullback l (pullback.snd _ _) E.snd d := by
    apply IsPullback.of_right _ hl₂ E.isPullback
    rw [hl₁]
    exact IsPullback.of_hasPullback _ _
  let e : pullback ((ihom K).map p) d ⟶ R :=
    pullback.lift (pullback.fst _ _ ≫ pointEvaluation a X) (pullback.snd _ _) (by
      rw [pointEvaluation, pointEvaluation, Category.assoc, ← (pre a).naturality p,
        pullback.condition_assoc])
  have he₁ : e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pointEvaluation a X :=
    pullback.lift_fst _ _ _
  have he₂ : e ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have he : pullback.fst ((ihom K).map p) d ≫ E.π = e ≫ l := by
    apply E.hom_ext
    · simp only [Category.assoc, E.π_fst, hl₁, he₁]
      rfl
    · simp only [Category.assoc, E.π_snd, hl₂, ← Category.assoc e, he₂]
      exact pullback.condition
  have hE : IsPullback (pullback.fst _ _) e E.π l := by
    apply IsPullback.of_bot _ he hR
    rw [he₂, show E.π ≫ E.snd = (ihom K).map p from E.π_snd]
    exact IsPullback.of_hasPullback _ _
  let : Fibration E.π := fibration_pullbackObjObjπ E
  let : Fibration e := (fibration_iff _).2 ((fibrations _).of_isPullback hE (mem_fibrations _))
  rw [← he₁]
  infer_instance

/-- Evaluation at the specified point of a constant-base cotensor is a Kan fibration. -/
theorem fibration_relativeEvaluation [Fibration p]
    {K : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ K) :
    Fibration (relativeEvaluation p a) := by
  let : Fibration (constantFamily K Y ≫ pointEvaluation a Y) := by
    rw [constantFamily_pointEvaluation]
    infer_instance
  exact fibration_evaluate_pullback_cotensor p a (constantFamily K Y)

/-- The source sphere before the lower-hemisphere lift is chosen. -/
abbrev sphereLastEvaluation (i : ℕ) :
    relativeCotensor q (Sphere i) ⟶ (ihom (Δ[0] : SSet.{u})).obj Y :=
  relativeEvaluation q (SSet.const (boundaryLastVertex (i + 1)))

/-- The source comparison uses ordinary pullback in the strict slice. Its
legs are the lower lift's last value and the original sphere. -/
def sourceComparisonOverLastVertex (i : ℕ) :
    Over.mk (liftedSphereLastEvaluation p q i) ⟶
      (Over.pullback ((ihom (Δ[0] : SSet.{u})).map p)).obj (Over.mk (sphereLastEvaluation q i)) :=
  Over.homMk (sourceComparison p q i ≫ (pullbackSymmetry _ _).hom) (by
    change (sourceComparison p q i ≫ (pullbackSymmetry _ _).hom) ≫ pullback.snd _ _ = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullback.lift_fst _ _ _)

/-- The source comparison sends the actual composite map to its
postcomposed sphere and its last value. -/
theorem compositeSphereMap_sourceComparison (i : ℕ) :
    compositeSphereMap p q i ≫ sourceComparison p q i =
      pullback.lift (relativeEvaluation (p ≫ q) (SSet.const (boundaryLastVertex (i + 1))))
        (relativeCotensorPostcompose p q (Sphere i)) (by
          rw [relativeEvaluation, relativeEvaluation, Category.assoc, ← (pre _).naturality p,
            relativeCotensorPostcompose_fst_assoc]) := by
  apply pullback.hom_ext
  · simpa only [Category.assoc, sourceComparison, pullback.lift_fst, pullback.lift_fst_assoc]
      using compositeSphereMap_lastEvaluation p q i
  · simp [sourceComparison, compositeSphereMap]

/-- Ordering the two legs as in the ordinary pullback preserves the
source comparison's weak equivalence. -/
theorem weakEquivalence_sourceComparisonOverLastVertex [Fibration p] (i : ℕ) :
    WeakEquivalence (sourceComparisonOverLastVertex p q i).left := by
  let : WeakEquivalence (sourceComparison p q i) :=
    ((mem_trivialFibrations_iff _).1 (trivialFibrations_sourceComparison p q i)).2
  change WeakEquivalence (sourceComparison p q i ≫ (pullbackSymmetry _ _).hom)
  infer_instance

/-- The comparison from the equator cotensor uses the constant upper
hemisphere and keeps its constant image in the third space. -/
def targetComparisonOver (i : ℕ) : relativeCotensor p (Equator i) ⟶ liftedEquatorOver p q i :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ relativeCotensorPoint q (Upper i)) (by
    rw [Category.assoc, relativeCotensorPoint_fst_assoc, constantFamily_pre, pullback.condition])

/-- Forgetting the constant image gives the original target comparison. -/
theorem targetComparisonOver_forgetUpperImage (i : ℕ) :
    targetComparisonOver p q i ≫ forgetUpperImage p q i = targetComparison p i := by
  apply pullback.hom_ext
  · simp [forgetUpperImage, targetComparisonOver, targetComparison]
  · simp [forgetUpperImage, targetComparisonOver, targetComparison, relativeCotensorPoint]

/-- The target comparison uses the same evaluation on the equator as the boundary. -/
theorem targetComparisonOver_lastEvaluation (i : ℕ) :
    targetComparisonOver p q i ≫ liftedEquatorOverLastEvaluation p q i =
      relativeEvaluation p (SSet.const (boundaryLastVertex i)) := by
  rw [liftedEquatorOverLastEvaluation, ← Category.assoc, targetComparisonOver, pullback.lift_fst]

def targetComparisonOverLastVertex (i : ℕ) :
    Over.mk (relativeEvaluation p (SSet.const (boundaryLastVertex i))) ⟶
      Over.mk (liftedEquatorOverLastEvaluation p q i) :=
  Over.homMk (targetComparisonOver p q i) (targetComparisonOver_lastEvaluation p q i)

/-- The Kan target comparison carries the constant equator to the
specified point of the enhanced target. -/
theorem relativeCotensorPoint_targetComparisonOver (i : ℕ) :
    relativeCotensorPoint p (Equator i) ≫ targetComparisonOver p q i =
      liftedEquatorOverPoint p q i := by
  apply pullback.hom_ext
  · simp [targetComparisonOver, relativeCotensorPoint, liftedEquatorOverPoint]
  · simp [targetComparisonOver, relativeCotensorPoint, liftedEquatorOverPoint]

/-- The strict boundary preserves the constant sphere and equator,
including the retained upper image. -/
theorem liftedSpherePoint_restrictionOver (i : ℕ) :
    liftedSpherePoint p q i ≫ restrictionOver p q i = liftedEquatorOverPoint p q i := by
  apply pullback.hom_ext
  · simp only [Category.assoc, restrictionOver, liftedSpherePoint, liftedEquatorOverPoint,
      pullback.lift_fst, pullback.lift_fst_assoc, constantFamily_pre]
  · apply pullback.hom_ext
    · simp only [Category.assoc, restrictionOver, liftedSpherePoint, liftedEquatorOverPoint,
        pullback.lift_snd, pullback.lift_snd_assoc, relativeCotensorRestrict_fst, relativeCotensorPoint_fst,
        relativeCotensorPoint_fst_assoc, constantFamily_pre]
    · simp [restrictionOver, liftedSpherePoint, liftedEquatorOverPoint,
        relativeCotensorRestrict, relativeCotensorPoint]

theorem fibration_liftedEquatorOverLastEvaluation [Fibration p] [Fibration q] (i : ℕ) :
    Fibration (liftedEquatorOverLastEvaluation p q i) := by
  let a : (Δ[0] : SSet.{u}) ⟶ Equator i := SSet.const (boundaryLastVertex i)
  let d : relativeCotensor q (Upper i) ⟶ (ihom (Equator i)).obj Y :=
    pullback.fst _ _ ≫ (pre (equatorUpper i)).app Y
  have h : d ≫ pointEvaluation a Y = relativeEvaluation q (a ≫ equatorUpper i) := by
    dsimp only [d, relativeEvaluation, pointEvaluation]
    rw [Category.assoc, pre_comp_app]
  let : Fibration (d ≫ pointEvaluation a Y) := by
    rw [h]
    exact fibration_relativeEvaluation q (a ≫ equatorUpper i)
  exact fibration_evaluate_pullback_cotensor p a d

theorem fibration_liftedSphereLastEvaluation [Fibration p] [Fibration q] (i : ℕ) :
    Fibration (liftedSphereLastEvaluation p q i) := by
  let : Fibration (p ≫ q) := inferInstance
  let : Fibration (restrictionOver p q i) := fibration_restrictionOver p q i
  let : Fibration (liftedEquatorOverLastEvaluation p q i) :=
    fibration_liftedEquatorOverLastEvaluation p q i
  rw [← restrictionOver_lastEvaluation]
  infer_instance

/-- The enhancement records a contractible upper image and hence retains
the same target up to weak equivalence. -/
theorem weakEquivalence_targetComparisonOver [Fibration p] [Fibration q]
    [Y.KanComplex] [Z.KanComplex] (i : ℕ) :
    WeakEquivalence (targetComparisonOver p q i) := by
  let : WeakEquivalence (forgetUpperImage p q i) := (weakEquivalence_iff _).2
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
      (anodyne_forgetUpperImage p q i)).2
  let : WeakEquivalence (targetComparison p i) := (boundary_comparisons p q i).2
  exact weakEquivalence_of_postcomp_of_fac (targetComparisonOver_forgetUpperImage p q i)

private theorem weakEquivalence_pullback_comparison {S T D E : SSet.{u}}
    (a : T ⟶ S) (d : D ⟶ S) (e : E ⟶ S) [Fibration d] [Fibration e]
    (m : Over.mk d ⟶ Over.mk e) [WeakEquivalence m.left] :
    WeakEquivalence (((Over.pullback a).map m).left) := by
  let : IsFibrant (Over.mk d) := HigherToposTheory.over_fibrant d
  let : IsFibrant (Over.mk e) := HigherToposTheory.over_fibrant e
  let : WeakEquivalence m := (weakEquivalences_over_iff _ _).2 inferInstance
  exact (weakEquivalences_over_iff _ _).1 (HigherToposTheory.pullback_weakEquivalence_of_fibrant a m)

/-- Both strict comparisons are weak equivalences after passage to
each fiber over the same last vertex. -/
theorem boundaryComparisons_lastFiber [Fibration p] [Fibration q] [Y.KanComplex] [Z.KanComplex]
    (i : ℕ) (a : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj X) :
    WeakEquivalence (((Over.pullback a).map (sourceComparisonOverLastVertex p q i)).left) ∧
      WeakEquivalence (((Over.pullback a).map (targetComparisonOverLastVertex p q i)).left) := by
  let : Fibration (liftedSphereLastEvaluation p q i) := fibration_liftedSphereLastEvaluation p q i
  let : Fibration (liftedEquatorOverLastEvaluation p q i) :=
    fibration_liftedEquatorOverLastEvaluation p q i
  let : Fibration (relativeEvaluation p (SSet.const (boundaryLastVertex i))) :=
    fibration_relativeEvaluation p _
  let : Fibration (sphereLastEvaluation q i) := fibration_relativeEvaluation q _
  let p₀ := (ihom (Δ[0] : SSet.{u})).map p
  let : Fibration (pullback.snd (Over.mk (sphereLastEvaluation q i)).hom ((ihom (Δ[0] : SSet.{u})).map p)) := by
    change Fibration (pullback.snd (sphereLastEvaluation q i) p₀)
    exact (fibration_iff _).2 ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback (sphereLastEvaluation q i) p₀) (mem_fibrations _))
  let : WeakEquivalence (sourceComparisonOverLastVertex p q i).left :=
    weakEquivalence_sourceComparisonOverLastVertex p q i
  let : WeakEquivalence (targetComparisonOverLastVertex p q i).left :=
    weakEquivalence_targetComparisonOver p q i
  exact ⟨weakEquivalence_pullback_comparison a _ _ (sourceComparisonOverLastVertex p q i),
    weakEquivalence_pullback_comparison a _ _ (targetComparisonOverLastVertex p q i)⟩

end

end HigherToposTheory.RelativeHomotopyBoundary
