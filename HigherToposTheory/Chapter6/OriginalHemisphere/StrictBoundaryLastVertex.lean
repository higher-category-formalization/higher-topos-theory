module

public import HigherToposTheory.Chapter6.RelativeHomotopyKanBoundary
public import HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
public import HigherToposTheory.Chapter3.LeftFibrationCotensor
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter4.LimitSectionCriterion
public import HigherToposTheory.Chapter6.KanSliceNerveAdjoints
import all HigherToposTheory.Chapter6.KanSliceNerveAdjoints

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

private theorem pointCotensor_inv_eq (Y : SSet.{u}) :
    pointCotensorNatIso.inv.app Y = curry (snd (Δ[0] : SSet.{u}) Y) := by
  apply (cancel_mono (pointCotensorNatIso.hom.app Y)).1
  rw [show pointCotensorNatIso.inv.app Y ≫ pointCotensorNatIso.hom.app Y = 𝟙 Y from
    (pointCotensorNatIso.app Y).inv_hom_id, pointCotensorNatIso_hom_app, ← Category.assoc]
  rw [show curry (snd (Δ[0] : SSet.{u}) Y) ≫
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) ≫
        ((Δ[0] : SSet.{u}) ◁ curry (snd (Δ[0] : SSet.{u}) Y)) by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [SSet.comp_const]]
  rw [Category.assoc, ← uncurry_eq, uncurry_curry]
  exact (CartesianMonoidalCategory.lift_snd
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Y ⟶ Δ[0]) (𝟙 Y)).symm

private theorem constantFamily_pointCotensor_inv (K Y : SSet.{u}) :
    pointCotensorNatIso.inv.app Y ≫ constantFamily K Y = curry (snd K Y) := by
  rw [pointCotensor_inv_eq, curry_pre_app]
  exact congrArg curry (CartesianMonoidalCategory.whiskerRight_snd (stdSimplex.isTerminalObj₀.from K) Y)

variable {X Y Z : SSet.{u}}

private theorem relativeCotensor_isPullback (p : X ⟶ Y) (K : SSet.{u}) :
    IsPullback (pullback.fst ((ihom K).map p) (constantFamily K Y))
      (pullback.snd _ _ ≫ pointCotensorNatIso.hom.app Y)
      ((ihom K).map p) (curry (snd K Y)) := by
  refine (IsPullback.of_hasPullback ((ihom K).map p) (constantFamily K Y)).of_iso
    (Iso.refl _) (Iso.refl _) (pointCotensorNatIso.app Y) (Iso.refl _)
    (by simp) (by simp) (by simp) ?_
  rw [Iso.refl_hom, Category.comp_id, ← constantFamily_pointCotensor_inv K Y,
    ← Category.assoc]
  change constantFamily K Y =
    ((pointCotensorNatIso.app Y).hom ≫ (pointCotensorNatIso.app Y).inv) ≫ constantFamily K Y
  rw [Iso.hom_inv_id, Category.id_comp]

/-- The strict relative cotensor uses the same constant base family as the
section-space cotensor, after evaluating its recorded point parameter. -/
def relativeCotensorSectionIso (p : X ⟶ Y) (K : SSet.{u}) :
    relativeCotensor p K ≅ leftFibrationCotensor p K :=
  (relativeCotensor_isPullback p K).isoPullback

@[reassoc]
theorem relativeCotensorSectionIso_fst (p : X ⟶ Y) (K : SSet.{u}) :
    (relativeCotensorSectionIso p K).hom ≫ cotensorFst p K =
      pullback.fst ((ihom K).map p) (constantFamily K Y) :=
  IsPullback.isoPullback_hom_fst _

@[reassoc]
theorem relativeCotensorSectionIso_projection (p : X ⟶ Y) (K : SSet.{u}) :
    (relativeCotensorSectionIso p K).hom ≫ leftFibrationCotensorProjection p K =
      pullback.snd ((ihom K).map p) (constantFamily K Y) ≫ pointCotensorNatIso.hom.app Y :=
  IsPullback.isoPullback_hom_snd _

/-- The identification of the cotensors preserves restriction along the
given shape map and therefore along the actual hemispheres and last vertex. -/
theorem relativeCotensorSectionIso_restrict (p : X ⟶ Y) {A K : SSet.{u}} (a : A ⟶ K) :
    relativeCotensorRestrict p a ≫ (relativeCotensorSectionIso p A).hom =
      (relativeCotensorSectionIso p K).hom ≫ leftFibrationCotensorMap p a := by
  apply pullback.hom_ext
  · simp only [Category.assoc, relativeCotensorSectionIso_fst,
      leftFibrationCotensorMap_fst, relativeCotensorRestrict_fst]
    rw [← Category.assoc, relativeCotensorSectionIso_fst]
  · simp only [Category.assoc, relativeCotensorSectionIso_projection,
      leftFibrationCotensorMap_projection, relativeCotensorRestrict, pullback.lift_snd_assoc]

/-- Restricting to the specified point and then removing the point
cotensor is literally the normalized evaluation of the relative cotensor. -/
theorem relativeCotensorSectionIso_evaluation (p : X ⟶ Y)
    {K : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ K) :
    (relativeCotensorSectionIso p K).hom ≫ leftFibrationCotensorMap p a ≫
      cotensorFst p Δ[0] ≫ pointCotensorNatIso.hom.app X =
    relativeEvaluation p a ≫ pointCotensorNatIso.hom.app X := by
  rw [leftFibrationCotensorMap_fst_assoc, ← Category.assoc, ← Category.assoc,
    relativeCotensorSectionIso_fst]

/-- The normalized strict cotensor presents the cotensor of every section
space, with probes over the ordinary base of the common Kan chart. -/
def relativeCotensorSectionsIso (p : X ⟶ Y) (K : SSet.{u}) {T : SSet.{u}} (b : T ⟶ Y) :
    sectionSpace (pullback.snd ((ihom K).map p) (constantFamily K Y) ≫
      pointCotensorNatIso.hom.app Y) b ≅ (ihom K).obj (sectionSpace p b) :=
  sectionSpacePostcomposeIso (relativeCotensorSectionIso p K)
    (relativeCotensorSectionIso_projection p K) b ≪≫ leftFibrationCotensorSectionsIso p b K

private abbrev relativeCotensorBase (p : X ⟶ Y) (K : SSet.{u}) :
    relativeCotensor p K ⟶ Y :=
  pullback.snd ((ihom K).map p) (constantFamily K Y) ≫ pointCotensorNatIso.hom.app Y

private theorem relativeCotensorRestrict_base (p : X ⟶ Y) {A K : SSet.{u}} (a : A ⟶ K) :
    relativeCotensorRestrict p a ≫ relativeCotensorBase p A = relativeCotensorBase p K := by
  rw [relativeCotensorBase, ← Category.assoc, relativeCotensorRestrict, pullback.lift_snd]

/-- For every probe over the ordinary base, the section comparison
intertwines restriction by the supplied shape map. -/
theorem relativeCotensorSectionsIso_restrict (p : X ⟶ Y) {A K T : SSet.{u}}
    (a : A ⟶ K) (b : T ⟶ Y) :
    sectionSpacePostcompose (relativeCotensorBase p K) (relativeCotensorBase p A)
        (relativeCotensorRestrict p a) (relativeCotensorRestrict_base p a) b ≫
      (relativeCotensorSectionsIso p A b).hom =
    (relativeCotensorSectionsIso p K b).hom ≫ (pre a).app (sectionSpace p b) := by
  simp only [relativeCotensorSectionsIso, Iso.trans_hom, Category.assoc]
  rw [← leftFibrationCotensorSectionsIso_cotensorMap, ← Category.assoc, ← Category.assoc]
  congr 1
  change sectionSpacePostcompose _ _ (relativeCotensorRestrict p a) (relativeCotensorRestrict_base p a) b ≫
      sectionSpacePostcompose _ _ (relativeCotensorSectionIso p A).hom
        (relativeCotensorSectionIso_projection p A) b =
    sectionSpacePostcompose _ _ (relativeCotensorSectionIso p K).hom
      (relativeCotensorSectionIso_projection p K) b ≫
      sectionSpacePostcompose _ _ (leftFibrationCotensorMap p a)
        (leftFibrationCotensorMap_projection p a) b
  apply pullback.hom_ext
  · simp only [sectionSpacePostcompose, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, ← Functor.map_comp, relativeCotensorSectionIso_restrict]
  · simp only [sectionSpacePostcompose, Category.assoc, pullback.lift_snd]

/-- In the slice enrichment the normalized relative cotensor has the
expected mapping simplicial set against every strict probe. -/
def relativeCotensorMappingIso (p : X ⟶ Y) (K : SSet.{u}) (A : Over Y) :
    sliceEnrichedMapping A (Over.mk (relativeCotensorBase p K)) ≅
      (ihom K).obj (sliceEnrichedMapping A (Over.mk p)) :=
  (sliceSimplicialSectionIso A (Over.mk (relativeCotensorBase p K))).symm ≪≫
    relativeCotensorSectionsIso p K A.hom ≪≫
      (ihom K).mapIso (sliceSimplicialSectionIso A (Over.mk p))

variable (p : X ⟶ Y) (q : Y ⟶ Z)

/-- Evaluation on the ordinary Kan base used in the source chart. -/
public abbrev normalizedSphereEvaluation (i : ℕ) :=
  sphereLastEvaluation q i ≫ pointCotensorNatIso.hom.app Y

private theorem normalizedSphere_isPullback (i : ℕ) :
    IsPullback (pullback.fst ((ihom (Δ[0] : SSet.{u})).map p) (sphereLastEvaluation q i) ≫
      pointCotensorNatIso.hom.app X)
      (pullback.snd _ _) p (normalizedSphereEvaluation q i) := by
  refine (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) (pointCotensorNatIso.app X)
    (Iso.refl _) (pointCotensorNatIso.app Y) (by simp) (by simp) ?_ (by simp)
  exact pointCotensorNatIso.hom.naturality p

/-- The two legs of the lifted sphere give the comparison to the ordinary
strict pullback along the very same map used by the source chart. -/
public def strictSourcePullbackComparison (i : ℕ) :
    Over.mk (liftedSphereLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X) ⟶
      (Over.pullback p).obj (Over.mk (normalizedSphereEvaluation q i)) :=
  Over.homMk (sourceComparison p q i ≫ (normalizedSphere_isPullback p q i).isoPullback.hom ≫
    (pullbackSymmetry _ _).hom) (by
    change (sourceComparison p q i ≫ _ ≫ (pullbackSymmetry p (normalizedSphereEvaluation q i)).hom) ≫
      pullback.snd (normalizedSphereEvaluation q i) p = _
    rw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd,
      IsPullback.isoPullback_hom_fst, ← Category.assoc, sourceComparison, pullback.lift_fst]
    rfl)

/-- Its sphere leg is the sphere occurring in the original restriction. -/
theorem strictSourcePullbackComparison_sphere (i : ℕ) :
    (strictSourcePullbackComparison p q i).left ≫ pullback.fst (normalizedSphereEvaluation q i) p =
      pullback.snd ((ihom (Lower i)).map p)
        (pullback.fst ((ihom (Sphere i)).map q) (constantFamily (Sphere i) Z) ≫
          (pre (lowerSphere i)).app Y) := by
  change (sourceComparison p q i ≫ _ ≫ (pullbackSymmetry p (normalizedSphereEvaluation q i)).hom) ≫
    pullback.fst (normalizedSphereEvaluation q i) p = _
  rw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst,
    IsPullback.isoPullback_hom_snd, sourceComparison, pullback.lift_snd]

theorem strictSourcePullbackComparison_weakEquivalence [Fibration p] (i : ℕ) :
    WeakEquivalence (strictSourcePullbackComparison p q i).left := by
  let : WeakEquivalence (sourceComparison p q i) :=
    ((mem_trivialFibrations_iff _).1 (trivialFibrations_sourceComparison p q i)).2
  change WeakEquivalence (sourceComparison p q i ≫ (normalizedSphere_isPullback p q i).isoPullback.hom ≫
    (pullbackSymmetry _ _).hom)
  infer_instance

/-- The restriction is an arrow over the ordinary Kan base and preserves
evaluation at the literal last vertex. -/
public def strictBoundaryRestriction (i : ℕ) :
    Over.mk (liftedSphereLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X) ⟶
      Over.mk (liftedEquatorOverLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X) :=
  Over.homMk (restrictionOver p q i) (by
    change restrictionOver p q i ≫ (liftedEquatorOverLastEvaluation p q i ≫ _) = _
    rw [← Category.assoc, restrictionOver_lastEvaluation]
    rfl)


open KanSliceBaseChange

/-- The prescribed middle-chart object for the domain of the upper
truncation unit, with the sphere's literal last-vertex map. -/
public def strictEvaluatedSphere [Fibration q] (i : ℕ) : KanSlice Y :=
  ⟨Over.mk (normalizedSphereEvaluation q i), by
    let : Fibration (sphereLastEvaluation q i) :=
      fibration_relativeEvaluation q (SSet.const (boundaryLastVertex (i + 1)))
    change Fibration (sphereLastEvaluation q i ≫ pointCotensorNatIso.hom.app Y)
    infer_instance⟩

/-- The prescribed source-chart object for the domain of the lower
truncation unit, with the equator's literal last-vertex map. -/
public def strictEvaluatedEquator [Fibration p] (i : ℕ) : KanSlice X :=
  ⟨Over.mk (relativeEvaluation p (SSet.const (boundaryLastVertex i)) ≫
      pointCotensorNatIso.hom.app X), by
    let : Fibration (relativeEvaluation p (SSet.const (boundaryLastVertex i))) :=
      fibration_relativeEvaluation p (SSet.const (boundaryLastVertex i))
    change Fibration (relativeEvaluation p (SSet.const (boundaryLastVertex i)) ≫
      pointCotensorNatIso.hom.app X)
    infer_instance⟩

/-- Adding the constant upper hemisphere identifies the strict target
up to weak equivalence over the ordinary source base. -/
public def strictTargetComparison (i : ℕ) :
    Over.mk (relativeEvaluation p (SSet.const (boundaryLastVertex i)) ≫
      pointCotensorNatIso.hom.app X) ⟶
      Over.mk (liftedEquatorOverLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X) :=
  Over.homMk (targetComparisonOver p q i) (by
    change targetComparisonOver p q i ≫ (liftedEquatorOverLastEvaluation p q i ≫ _) = _
    rw [← Category.assoc, targetComparisonOver_lastEvaluation]
    rfl)

theorem strictTargetComparison_weakEquivalence [Fibration p] [Fibration q]
    [Y.KanComplex] [Z.KanComplex] (i : ℕ) :
    WeakEquivalence (strictTargetComparison p q i).left :=
  weakEquivalence_targetComparisonOver p q i

end
end HigherToposTheory.RelativeHomotopyBoundary
