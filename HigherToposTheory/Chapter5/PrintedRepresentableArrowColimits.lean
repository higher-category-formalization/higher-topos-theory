module

public import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.ContravariantModelStructure
import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter2.BifibrationTerminalFactors
import all HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence
import HigherToposTheory.Chapter4.BifibrationProjectionSmooth
import HigherToposTheory.Chapter4.SmoothCovariantFiberEquivalence
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter3.MappingRightFibration
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import HigherToposTheory.Chapter1.RealizedKanComparison
import LeanFormalizations.Quasicategories.KanFiberEquivalence
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence

/-!
# Fixed-source arrow families over a presheaf colimit

For [HTT Lemma 5.1.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=345),
the fibre at a representable of the arrow family over a colimit cone has
the same geometric homotopy type after restriction to the base of the cone.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open CategoryTheory.BraidedCategory
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem fixedSource_classifiedBy_printedYonedaEvaluation {A : SSet.{u}} (x : A _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (fixedSourceArrowsTarget (printedYonedaVertex x)))
      ((Over.pullback (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})).obj
        (Over.mk pointedSpacesProjection)) := by
  let y := printedYonedaVertex x
  let s : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A := SSet.const y
  let P := Over.mk (simplicialUndercategoryProjection s)
  let Q := Over.mk (fixedSourceArrowsTarget y)
  let h : s = SSet.const y := rfl
  let f : P ⟶ Q := Over.homMk (undercategoryToFixedSource h) (undercategoryToFixedSource_projection h)
  have hp : leftFibrations P.hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection s)
  have hq : leftFibrations Q.hom := leftFibrations_fixedSourceArrowsTarget y
  have hf : categoricalEquivalences f.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso (simplicialUndercategoryIsoShared s).hom)
    (categoricalEquivalences_pointUndercategoryToFixedSourceArrows y)
  have hZ := LeftFibrationCovariantZigzag.of_vertexFibres f hp hq (fun v ↦
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (core_fiber_comparison_homotopyEquivalence hp hq f.left f.w v hf))
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hZ)
    (printedYonedaEvaluation_corepresentable x)

/-- The inclusion of the base restriction into the whole fixed-source arrow
family is a geometric weak equivalence when the original cone is a small
colimit and the fixed source is the original Yoneda image of a vertex. -/
theorem geometric_printedYonedaFixedSource_baseInclusion {A : SSet.{u}} {K : SSet.{u+1}}
    [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ printedPresheaves A)
    (hq : IsColimitDiagram q) (x : A _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (fixedSourceArrowsTarget (printedYonedaVertex x)) q)
        (simplicialRightConeDiagram.app K)) := by
  let j := simplicialRightConeDiagram.app K
  let y := printedYonedaVertex x
  let p := fixedSourceArrowsTarget y
  let ev := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  let P := Over.mk p
  let T := Over.mk pointedSpacesProjection
  let f := q ≫ ev
  have hEval : IsColimitDiagram f :=
    (isColimitDiagram_functorSimplicialSet_iff q (fun s ↦ exists_colimitDiagram_spaces _)).1 hq
      (printedYonedaEvaluationVertex x)
  have hGE := geometric_pointedBaseInclusion_of_isColimitDiagram f hEval
  have hT : leftFibrations ((Over.pullback f).obj T).hom :=
    leftFibration_pullback leftFibrations_pointedSpacesProjection f
  have hz : LeftFibrationCovariantZigzag ((Over.pullback q).obj P) ((Over.pullback f).obj T) :=
    Relation.EqvGen.trans _ _ _ (zigzag_pullback q (fixedSource_classifiedBy_printedYonedaEvaluation x))
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp q ev).app T).symm hT)
  have hEq := hz.geometric_restriction_iff j
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hEq
  exact hEq.2 hGE


namespace PresheafArrowColimit

variable {B R J T : SSet.{u}} (i : R ⟶ B) (q : T ⟶ B)

/-- The actual arrow family with source in the specified full subcategory and
target in the given diagram, viewed over the source. -/
abbrev arrowFamily : Over R :=
  (Over.pullback i).obj (Over.mk (arrowTargetPullbackSource q))

/-- Target evaluation in the original indexing diagram. -/
abbrev arrowFamilyTarget : (arrowFamily i q).left ⟶ T :=
  pullback.fst _ _ ≫ pullback.snd (LeanFormalizations.Quasicategories.arrowEndpoint B 1) q

/-- The original family records the target index and the source object. -/
def arrowFamilyEndpoints : (arrowFamily i q).left ⟶ T ⊗ R :=
  lift (arrowFamilyTarget i q) (arrowFamily i q).hom

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_arrowFamilyEndpoints :
    IsPullback (pullback.fst (arrowTargetPullbackSource q) i) (arrowFamilyEndpoints i q)
      (arrowTargetPullbackProj q) (𝟙 T ⊗ₘ i) := by
  let z := arrowTargetPullbackProj q
  let w := arrowFamilyEndpoints i q
  have hz : z ≫ snd T B = arrowTargetPullbackSource q := CartesianMonoidalCategory.lift_snd _ _
  have hw : w ≫ snd T R = (arrowFamily i q).hom := CartesianMonoidalCategory.lift_snd _ _
  have hb : IsPullback (snd T R) (𝟙 T ⊗ₘ i) i (snd T B) := by
    apply IsPullback.mk' (by simp)
    · intro X f g hfst hsnd
      apply CartesianMonoidalCategory.hom_ext
      · simpa using congrArg (· ≫ fst T B) hsnd
      · exact hfst
    · intro X f g h
      refine ⟨lift (g ≫ fst T B) f, by simp, ?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa using h
  have outer : IsPullback (pullback.fst (arrowTargetPullbackSource q) i) (w ≫ snd T R)
      (z ≫ snd T B) i := by
    rw [hz, hw]
    exact IsPullback.of_hasPullback _ _
  refine outer.of_bot ?_ hb.flip
  apply CartesianMonoidalCategory.hom_ext
  · simp only [w, z, arrowFamilyEndpoints, arrowTargetPullbackProj, Category.assoc,
      CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst,
      Category.comp_id]
    rfl
  · simp only [Category.assoc, hz, CartesianMonoidalCategory.tensorHom_snd]
    rw [← Category.assoc w, hw]
    exact pullback.condition

/-- The original arrow family is a bifibration over target indices and source
objects, by the base-change diagram of the two endpoint maps. -/
theorem isBifibration_arrowFamilyEndpoints [B.Quasicategory] :
    IsBifibration (arrowFamilyEndpoints i q) :=
  (isBifibration_arrowTargetPullbackProj q).of_isPullback (isPullback_arrowFamilyEndpoints i q)

set_option backward.isDefEq.respectTransparency false in
private def targetArrowsRestriction (j : J ⟶ T) : Over.mk (arrowTargetPullbackSource (j ≫ q)) ⟶
    Over.mk (arrowTargetPullbackSource q) := Over.homMk
  (pullback.map (LeanFormalizations.Quasicategories.arrowEndpoint B 1) (j ≫ q)
    (LeanFormalizations.Quasicategories.arrowEndpoint B 1) q (𝟙 _) j (𝟙 _) (by simp) (by simp))
  (by
    change pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.fst _ _ ≫ _ = _
    rw [← Category.assoc, pullback.lift_fst, Category.comp_id]
    rfl)

/-- Restricting the target diagram uses the original arrow and its source
projection, and changes only the supplied target index. -/
def arrowFamilyRestriction (j : J ⟶ T) : arrowFamily i (j ≫ q) ⟶ arrowFamily i q :=
  (Over.pullback i).map (targetArrowsRestriction q j)

private abbrev arrowFamilyArrow : (arrowFamily i q).left ⟶ (ihom (Δ[1] : SSet.{u})).obj B :=
  pullback.fst _ i ≫ pullback.fst (LeanFormalizations.Quasicategories.arrowEndpoint B 1) q

set_option backward.isDefEq.respectTransparency false in
private theorem arrowFamilyRestriction_target (j : J ⟶ T) :
    (arrowFamilyRestriction i q j).left ≫ arrowFamilyTarget i q =
      arrowFamilyTarget i (j ≫ q) ≫ j := by
  let f := targetArrowsRestriction q j
  have h : ((Over.pullback i).map f).left ≫ pullback.fst _ i =
      pullback.fst _ i ≫ f.left := pullback.lift_fst _ _ _
  have hs : f.left ≫ pullback.snd _ q = pullback.snd _ (j ≫ q) ≫ j := pullback.lift_snd _ _ _
  change ((Over.pullback i).map f).left ≫ pullback.fst _ i ≫ pullback.snd _ q = _
  rw [← Category.assoc, h, Category.assoc, hs]
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- The restriction to the target diagram is the strict base change of
the original target projection. -/
theorem isPullback_arrowFamilyRestriction (j : J ⟶ T) :
    IsPullback (arrowFamilyRestriction i q j).left (arrowFamilyTarget i (j ≫ q))
      (arrowFamilyTarget i q) j := by
  let f := targetArrowsRestriction q j
  let γ := LeanFormalizations.Quasicategories.arrowEndpoint B 1
  have hf₁ : f.left ≫ pullback.fst γ q = pullback.fst γ (j ≫ q) :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hf₂ : f.left ≫ pullback.snd γ q = pullback.snd γ (j ≫ q) ≫ j := pullback.lift_snd _ _ _
  have hsq : IsPullback f.left (pullback.snd γ (j ≫ q)) (pullback.snd γ q) j := by
    have houter : IsPullback (f.left ≫ pullback.fst γ q) (pullback.snd γ (j ≫ q)) γ (j ≫ q) :=
      hf₁.symm ▸ IsPullback.of_hasPullback γ (j ≫ q)
    exact houter.of_right hf₂ (IsPullback.of_hasPullback γ q)
  exact (isPullback_overPullbackMap i f).paste_vert hsq

/-- Smoothness holds for the original projection to the target indices. -/
theorem isSmooth_arrowFamilyTarget [B.Quasicategory] :
    IsSmooth (arrowFamilyTarget i q) := by
  have h := (isBifibration_arrowFamilyEndpoints i q).isSmooth_fst
  rwa [arrowFamilyEndpoints, CartesianMonoidalCategory.lift_fst] at h

set_option backward.isDefEq.respectTransparency false in
private theorem arrowFamilyRestriction_arrow (j : J ⟶ T) :
    (arrowFamilyRestriction i q j).left ≫ arrowFamilyArrow i q =
      arrowFamilyArrow i (j ≫ q) := by
  let f := targetArrowsRestriction q j
  have h : ((Over.pullback i).map f).left ≫ pullback.fst _ i =
      pullback.fst _ i ≫ f.left := pullback.lift_fst _ _ _
  have hf : f.left ≫ pullback.fst _ q = pullback.fst _ (j ≫ q) :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  change ((Over.pullback i).map f).left ≫ _ ≫ _ = _
  rw [← Category.assoc, h, Category.assoc, hf]

set_option backward.isDefEq.respectTransparency false in
theorem mono_arrowFamilyRestriction (j : J ⟶ T) [Mono j] :
    Mono (arrowFamilyRestriction i q j).left := by
  have h : Mono (targetArrowsRestriction q j).left := by
    constructor
    intro X a b he
    apply pullback.hom_ext
    · have e : (targetArrowsRestriction q j).left ≫ pullback.fst _ q = pullback.fst _ (j ≫ q) :=
        (pullback.lift_fst _ _ _).trans (Category.comp_id _)
      simpa only [Category.assoc, e] using congrArg (· ≫ pullback.fst _ q) he
    · have e : (targetArrowsRestriction q j).left ≫ pullback.snd _ q = pullback.snd _ (j ≫ q) ≫ j :=
        pullback.lift_snd _ _ _
      apply (cancel_mono j).1
      simpa only [Category.assoc, e] using congrArg (· ≫ pullback.snd _ q) he
  let : Mono (targetArrowsRestriction q j) := Over.mono_of_mono_left _
  let : Mono (arrowFamilyRestriction i q j) :=
    inferInstanceAs (Mono ((Over.pullback i).map (targetArrowsRestriction q j)))
  exact Over.mono_left_of_mono (arrowFamilyRestriction i q j)

variable {i q} (v : (Δ[0] : SSet.{u}) ⟶ R) {y : B _⦋0⦌}

private abbrev fiberTarget : ((Over.pullback v).obj (arrowFamily i q)).left ⟶ T :=
  pullback.fst _ v ≫ arrowFamilyTarget i q

private abbrev fiberArrow :
    ((Over.pullback v).obj (arrowFamily i q)).left ⟶ (ihom (Δ[1] : SSet.{u})).obj B :=
  pullback.fst _ v ≫ pullback.fst _ i ≫
    pullback.fst (LeanFormalizations.Quasicategories.arrowEndpoint B 1) q

private abbrev fiberPoint : ((Over.pullback v).obj (arrowFamily i q)).left ⟶ Δ[0] :=
  pullback.snd _ v

set_option backward.isDefEq.respectTransparency false in
private def fiberFixedSource (hv : v ≫ i = SSet.const y) :
    ((Over.pullback v).obj (arrowFamily i q)).left ⟶ fixedSourceArrows y :=
  pullback.lift (fiberArrow (i := i) (q := q) v) (fiberPoint (i := i) (q := q) v) (by
    change (pullback.fst _ v ≫ pullback.fst _ i ≫ pullback.fst _ q) ≫
      LeanFormalizations.Quasicategories.arrowEndpoint B 0 = pullback.snd _ v ≫ SSet.const y
    rw [Category.assoc, Category.assoc]
    change pullback.fst _ v ≫ pullback.fst (arrowTargetPullbackSource q) i ≫
      arrowTargetPullbackSource q = pullback.snd _ v ≫ SSet.const y
    rw [pullback.condition, ← Category.assoc]
    have h := pullback.condition (f := (arrowFamily i q).hom) (g := v)
    change (pullback.fst _ v ≫ (arrowFamily i q).hom) ≫ i = _
    rw [h, Category.assoc, hv])

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_fiberFixedSource (hv : v ≫ i = SSet.const y) :
    IsPullback (fiberTarget (i := i) (q := q) v) (fiberFixedSource (q := q) v hv)
      q (fixedSourceArrowsTarget y) := by
  let P := ((Over.pullback v).obj (arrowFamily i q)).left
  let t := fiberTarget (i := i) (q := q) v
  let s := fiberFixedSource (q := q) v hv
  let p := fixedSourceArrowsTarget y
  let c := fixedSourceArrowsInclusion y
  let n : fixedSourceArrows y ⟶ Δ[0] := pullback.snd _ _
  have ht : t ≫ q = s ≫ p := by
    change (pullback.fst _ v ≫ pullback.fst _ i ≫ pullback.snd _ q) ≫ q =
      s ≫ c ≫ LeanFormalizations.Quasicategories.arrowEndpoint B 1
    rw [← Category.assoc s, show s ≫ c = fiberArrow (i := i) (q := q) v from pullback.lift_fst _ _ _]
    simp only [fiberArrow, Category.assoc, pullback.condition]
  refine IsPullback.mk' ht (fun X f g hf hg ↦ ?_) (fun X f g h ↦ ?_)
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · apply pullback.hom_ext
        · have he := congrArg (· ≫ c) hg
          have hs : s ≫ c = fiberArrow (i := i) (q := q) v := pullback.lift_fst _ _ _
          change (f ≫ s) ≫ c = (g ≫ s) ≫ c at he
          rw [Category.assoc, hs, Category.assoc, hs] at he
          exact he
        · simpa only [t, fiberTarget, arrowFamilyTarget, Category.assoc] using hf
      · have hpb : pullback.fst (arrowFamily i q).hom v ≫ (arrowFamily i q).hom =
            pullback.snd _ v ≫ v := pullback.condition
        change (f ≫ pullback.fst _ v) ≫ (arrowFamily i q).hom =
          (g ≫ pullback.fst _ v) ≫ (arrowFamily i q).hom
        rw [Category.assoc, hpb, Category.assoc, hpb, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ v) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · let e : X ⟶ arrowTargetPullback q :=
      pullback.lift (g ≫ c) f (by rw [Category.assoc]; exact h.symm)
    let d : X ⟶ (arrowFamily i q).left := pullback.lift e (g ≫ n ≫ v) (by
      change e ≫ pullback.fst _ q ≫ LeanFormalizations.Quasicategories.arrowEndpoint B 0 = _
      have hn : c ≫ LeanFormalizations.Quasicategories.arrowEndpoint B 0 = n ≫ SSet.const y :=
        pullback.condition
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, hn, Category.assoc,
        Category.assoc, hv])
    let k : X ⟶ P := pullback.lift d (g ≫ n) (by
      change d ≫ pullback.snd _ i = (g ≫ n) ≫ v
      rw [pullback.lift_snd, Category.assoc])
    refine ⟨k, ?_, ?_⟩
    · change k ≫ pullback.fst _ v ≫ pullback.fst _ i ≫ pullback.snd _ q = f
      rw [← Category.assoc k, pullback.lift_fst, ← Category.assoc d, pullback.lift_fst, pullback.lift_snd]
    · apply pullback.hom_ext
      · change k ≫ s ≫ c = g ≫ c
        rw [show s ≫ c = fiberArrow (i := i) (q := q) v from pullback.lift_fst _ _ _]
        change k ≫ pullback.fst _ v ≫ pullback.fst _ i ≫ pullback.fst _ q = _
        rw [← Category.assoc k, pullback.lift_fst, ← Category.assoc d, pullback.lift_fst, pullback.lift_fst]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _


set_option backward.isDefEq.respectTransparency false in
private theorem fiberFixedSource_restriction (hv : v ≫ i = SSet.const y) (j : J ⟶ T) :
    ((Over.pullback v).map (arrowFamilyRestriction i q j)).left ≫ fiberFixedSource v hv =
      fiberFixedSource (q := j ≫ q) v hv := by
  let m := ((Over.pullback v).map (arrowFamilyRestriction i q j)).left
  have hm : m ≫ pullback.fst _ v =
      pullback.fst _ v ≫ (arrowFamilyRestriction i q j).left := pullback.lift_fst _ _ _
  apply pullback.hom_ext
  · have hz : fiberFixedSource (i := i) (q := q) v hv ≫ fixedSourceArrowsInclusion y =
        fiberArrow (i := i) (q := q) v := pullback.lift_fst _ _ _
    have hz' : fiberFixedSource (i := i) (q := j ≫ q) v hv ≫ fixedSourceArrowsInclusion y =
        fiberArrow (i := i) (q := j ≫ q) v := pullback.lift_fst _ _ _
    change m ≫ (fiberFixedSource (q := q) v hv ≫ fixedSourceArrowsInclusion y) =
      fiberFixedSource (q := j ≫ q) v hv ≫ fixedSourceArrowsInclusion y
    rw [hz, hz']
    change m ≫ pullback.fst _ v ≫ arrowFamilyArrow i q = pullback.fst _ v ≫ _
    rw [← Category.assoc, hm, Category.assoc, arrowFamilyRestriction_arrow]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem fiberFixedSource_iso_naturality (hv : v ≫ i = SSet.const y) (j : J ⟶ T) :
    ((Over.pullback v).map (arrowFamilyRestriction i q j)).left ≫
        (isPullback_fiberFixedSource (q := q) v hv).isoPullback.hom =
      (isPullback_fiberFixedSource (q := j ≫ q) v hv).isoPullback.hom ≫
        ((Over.pullback (fixedSourceArrowsTarget y)).map
          (Over.homMk j rfl : Over.mk (j ≫ q) ⟶ Over.mk q)).left := by
  let m := ((Over.pullback v).map (arrowFamilyRestriction i q j)).left
  let n := ((Over.pullback (fixedSourceArrowsTarget y)).map
    (Over.homMk j rfl : Over.mk (j ≫ q) ⟶ Over.mk q)).left
  let e := isPullback_fiberFixedSource (q := q) v hv
  let e' := isPullback_fiberFixedSource (q := j ≫ q) v hv
  have hm : m ≫ pullback.fst _ v =
      pullback.fst _ v ≫ (arrowFamilyRestriction i q j).left := pullback.lift_fst _ _ _
  have hn₁ : n ≫ pullback.fst q (fixedSourceArrowsTarget y) =
      pullback.fst (j ≫ q) (fixedSourceArrowsTarget y) ≫ j := pullback.lift_fst _ _ _
  have hn₂ : n ≫ pullback.snd q (fixedSourceArrowsTarget y) =
      pullback.snd (j ≫ q) (fixedSourceArrowsTarget y) := pullback.lift_snd _ _ _
  change m ≫ e.isoPullback.hom = e'.isoPullback.hom ≫ n
  apply pullback.hom_ext
  · rw [Category.assoc, e.isoPullback_hom_fst, Category.assoc, hn₁, e'.isoPullback_hom_fst_assoc]
    change m ≫ pullback.fst _ v ≫ arrowFamilyTarget i q = _
    rw [← Category.assoc, hm, Category.assoc, arrowFamilyRestriction_target]
    exact (Category.assoc _ _ _).symm
  · rw [Category.assoc, e.isoPullback_hom_snd, Category.assoc, hn₂, e'.isoPullback_hom_snd]
    exact fiberFixedSource_restriction v hv j


set_option backward.isDefEq.respectTransparency false in
private theorem geometric_opposite_fiber_map {R : SSet.{u}} {X Y : Over R} (f : X ⟶ Y)
    (r : R _⦋0⦌)
    (h : simplicialGeometricWeakEquivalences
      ((Over.pullback (SSet.const r : Δ[0] ⟶ R)).map f).left) :
    simplicialGeometricWeakEquivalences
      ((Over.pullback (SSet.const (SSet.opObjEquiv.symm r) : Δ[0] ⟶ R.op)).map
        ((overOpFunctor R).map f)).left := by
  let O := SSet.opFunctor.{u}
  let v : (Δ[0] : SSet.{u}) ⟶ R := SSet.const r
  let w : (Δ[0] : SSet.{u}) ⟶ R.op := SSet.const (SSet.opObjEquiv.symm r)
  let eX := oppositeVertexFiberIso X.hom r
  let eY := oppositeVertexFiberIso Y.hom r
  let a := ((Over.pullback v).map f).left
  let b := ((Over.pullback w).map ((overOpFunctor R).map f)).left
  have ha₁ : a ≫ pullback.fst Y.hom v = pullback.fst X.hom v ≫ f.left := pullback.lift_fst _ _ _
  have hb₁ : b ≫ pullback.fst (O.map Y.hom) w = pullback.fst (O.map X.hom) w ≫ O.map f.left :=
    pullback.lift_fst _ _ _
  have he : O.map a ≫ eY.hom = eX.hom ≫ b := by
    apply pullback.hom_ext
    · rw [Category.assoc, oppositeVertexFiberIso_hom_fst, Category.assoc, hb₁,
        ← Category.assoc eX.hom, oppositeVertexFiberIso_hom_fst, ← O.map_comp, ← O.map_comp, ha₁]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  change simplicialGeometricWeakEquivalences b
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso eX.hom, ← he,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff a).2 h

set_option backward.isDefEq.respectTransparency false in
private theorem contravariant_arrowFamilyRestriction_of_fibers [B.Quasicategory] [R.Quasicategory]
    (j : J ⟶ T)
    (h : ∀ r : R _⦋0⦌, simplicialGeometricWeakEquivalences
      ((Over.pullback (SSet.const r : Δ[0] ⟶ R)).map (arrowFamilyRestriction i q j)).left) :
    contravariantHEquivalences R (arrowFamilyRestriction i q j) := by
  let f := arrowFamilyRestriction i q j
  have smooth {V : SSet.{u}} (d : V ⟶ B) : IsSmooth (SSet.opFunctor.map (arrowFamily i d).hom) := by
    have hs := ((isBifibration_iff_bifibrationOp (arrowFamilyEndpoints i d)).1
      (isBifibration_arrowFamilyEndpoints i d)).isSmooth_fst
    rw [bifibrationOp_fst, arrowFamilyEndpoints, CartesianMonoidalCategory.lift_snd] at hs
    exact hs
  let : R.op.Quasicategory := quasicategory_op
  apply (contravariantHEquivalences_iff f).2
  apply (covariantHEquivalences_iff_geometric_vertexFibers_of_smooth
    ((overOpFunctor R).map f) (smooth (j ≫ q)) (smooth q)).2
  intro x
  obtain ⟨r, rfl⟩ := SSet.opObjEquiv.symm.surjective x
  exact geometric_opposite_fiber_map f r (h r)

set_option backward.isDefEq.respectTransparency false in
/-- For a small colimit cone of presheaves, the inclusion of the base
restriction of the actual arrow family is a contravariant equivalence
over the original full subcategory of representables. -/
theorem contravariant_printedYonedaArrowFamilyRestriction (A : SSet.{u}) {K : SSet.{u+1}}
    [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ printedPresheaves A)
    (hq : IsColimitDiagram q) :
    contravariantHEquivalences _
      (arrowFamilyRestriction (printedYonedaRepresentables A).ι q (simplicialRightConeDiagram.app K)) := by
  let i := (printedYonedaRepresentables A).ι
  let j := simplicialRightConeDiagram.app K
  apply contravariant_arrowFamilyRestriction_of_fibers
  intro r
  have hr : (printedYonedaRepresentativeVertices A) (SSet.HomotopyCategory.mk r.val) :=
    (mem_fullSubcategory_obj_zero _ r.val).1 r.property
  obtain ⟨x, hx⟩ := hr
  obtain ⟨x, rfl⟩ := ULift.up_surjective x
  let v : (Δ[0] : SSet.{u+1}) ⟶ (printedYonedaRepresentables A : SSet.{u+1}) := SSet.const r
  have hv : v ≫ i = SSet.const (printedYonedaVertex x) :=
    (SSet.const_comp r i).trans (congrArg (SSet.const (X := Δ[0])) hx.symm)
  let p := fixedSourceArrowsTarget (printedYonedaVertex x)
  let e := (isPullback_fiberFixedSource (q := q) v hv).isoPullback
  let e' := (isPullback_fiberFixedSource (q := j ≫ q) v hv).isoPullback
  let m := ((Over.pullback v).map (arrowFamilyRestriction i q j)).left
  let n := ((Over.pullback p).map (Over.homMk j rfl : Over.mk (j ≫ q) ⟶ Over.mk q)).left
  have he : m ≫ e.hom = e'.hom ≫ n := fiberFixedSource_iso_naturality v hv j
  change simplicialGeometricWeakEquivalences m
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso m e.hom, he,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact (geometric_rightConePullbackBaseInclusion_iff p q).1
    (geometric_printedYonedaFixedSource_baseInclusion q hq x)


variable (i q)

/-- The natural arrow in the original arrow family, as an actual cylinder
between the two endpoint diagrams in the presheaf category. -/
def arrowFamilyCylinder : (arrowFamily i q).left ⊗ (Δ[1] : SSet.{u}) ⟶ B :=
  (β_ _ _).hom ≫ uncurry (arrowFamilyArrow i q)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem arrowFamilyCylinder_source :
    SSet.ι₀ ≫ arrowFamilyCylinder i q = (arrowFamily i q).hom ≫ i := by
  rw [arrowFamilyCylinder, ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint,
    ← curry_arrowEndpoint, curry_uncurry, arrowFamilyArrow, Category.assoc]
  exact pullback.condition

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem arrowFamilyCylinder_target :
    SSet.ι₁ ≫ arrowFamilyCylinder i q = arrowFamilyTarget i q ≫ q := by
  rw [arrowFamilyCylinder, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint,
    ← curry_arrowEndpoint, curry_uncurry, arrowFamilyArrow, Category.assoc, pullback.condition]
  exact (Category.assoc _ _ _).symm

open PointwiseKanExtension in
/-- The literal join comma cone maps to the strict arrow fibre over the
same vertex of the target diagram. -/
def commaToArrowFamilyAtVertex (v : (Δ[0] : SSet.{u}) ⟶ T) :
    relativeLink i (v ≫ q) ⟶ (arrowFamily i (v ≫ q)).left :=
  ((Over.pullback i).map (Over.homMk (overcategoryToFixedTargetArrowFiber (v ≫ q))
      (overcategoryToFixedTargetArrowFiber_source (v ≫ q)) :
      Over.mk (simplicialOvercategoryProjection (v ≫ q)) ⟶
        Over.mk (arrowTargetPullbackSource (v ≫ q)))).left

open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling the actual arrow cylinder back to the join comma index gives
the fat cylinder of the actual join comma cone. -/
private theorem commaToArrowFamilyAtVertex_cylinder (v : (Δ[0] : SSet.{u}) ⟶ T) :
    ((commaToArrowFamilyAtVertex i q v ≫ (arrowFamilyRestriction i q v).left) ▷ Δ[1]) ≫
      arrowFamilyCylinder i q =
    (β_ _ _).hom ≫ (targetCylinderIso _).inv ≫ fatJoinCylinder _ Δ[0] ≫
      fatJoinComparison _ Δ[0] ≫ linkEvaluation i (v ≫ q) := by
  let w := v ≫ q
  let K := relativeLink i w
  let l := pullback.fst (simplicialOvercategoryProjection w) i
  let c := commaToArrowFamilyAtVertex i q v
  let m := arrowFamilyRestriction i q v
  have hMap : m.left ≫ arrowFamilyArrow i q = arrowFamilyArrow i w :=
    arrowFamilyRestriction_arrow i q v
  rw [arrowFamilyCylinder, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left]
  change (β_ K Δ[1]).hom ≫ uncurry ((c ≫ m.left) ≫ arrowFamilyArrow i q) = _
  rw [Category.assoc c, hMap]
  have hK : c ≫ arrowFamilyArrow i w =
      l ≫ overcategoryToFixedTargetArrowFiber w ≫ pullback.fst _ w := by
    have eq : c ≫ pullback.fst (arrowTargetPullbackSource w) i =
        l ≫ overcategoryToFixedTargetArrowFiber w := pullback.lift_fst _ _ _
    change c ≫ pullback.fst (arrowTargetPullbackSource w) i ≫ pullback.fst _ w = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ w) eq).trans (Category.assoc _ _ _))
  rw [hK, overcategoryToFixedTargetArrowFiber]
  congr 1
  have h := fixedTargetFatHomEquiv_natural w (l ≫ fatOvercategoryComparison w) (𝟙 _)
  rw [Category.comp_id] at h
  have hh : (fatOvercategoryFixedTargetIso w).hom =
      fixedTargetFatHomEquiv w _ (𝟙 _) := rfl
  have hh' : l ≫ fatOvercategoryComparison w ≫ (fatOvercategoryFixedTargetIso w).hom =
      fixedTargetFatHomEquiv w K (l ≫ fatOvercategoryComparison w) :=
    (Category.assoc _ _ _).symm.trans (congrArg ((l ≫ fatOvercategoryComparison w) ≫ ·) hh) |>.trans h.symm
  have hLift : l ≫ ((fatOvercategoryComparison w ≫ (fatOvercategoryFixedTargetIso w).hom) ≫
      pullback.fst _ w) =
      fixedTargetFatHomEquiv w K (l ≫ fatOvercategoryComparison w) ≫ pullback.fst _ w :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ w) hh')
  rw [hLift]
  simp only [fixedTargetFatHomEquiv, Equiv.trans_apply, targetFiberHomEquiv, pullback.lift_fst,
    uncurry_curry, targetCylinderEquiv, Equiv.coe_fn_mk]
  have he : (fatOvercategoryHomEquiv w K (l ≫ fatOvercategoryComparison w)).val =
      fatJoinComparison K Δ[0] ≫ linkEvaluation i w := by
    rw [fatOvercategoryHomEquiv_comparison]
    exact rfl
  rw [he]


set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_pullback_rightFibres {B R : SSet.{u}} [B.Quasicategory]
    (i : R ⟶ B) {P Q : Over B} (f : P ⟶ Q)
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom) (hf : categoricalEquivalences f.left) :
    categoricalEquivalences ((Over.pullback i).map f).left := by
  let O := SSet.opFunctor.{u}
  let F := overOpFunctor B
  let I := Over.pullback (O.map i)
  let h := F.map f
  have hp' : leftFibrations (F.obj P).hom := (rightFibrations_iff_op_leftFibrations _).1 hp
  have hq' : leftFibrations (F.obj Q).hom := (rightFibrations_iff_op_leftFibrations _).1 hq
  have hh : categoricalEquivalences h.left := (categoricalEquivalences_op_iff _).2 hf
  have hpbP : leftFibrations (I.obj (F.obj P)).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp'
  have hpbQ : leftFibrations (I.obj (F.obj Q)).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hq'
  let : B.op.Quasicategory := quasicategory_op
  have hI : categoricalEquivalences (I.map h).left := by
    apply categoricalEquivalences_of_leftFibrations_of_vertexFibers (I.map h) hpbP hpbQ
    intro v
    let e := Functor.isoWhiskerRight (Over.pullbackComp v (O.map i))
      (Over.forget _ ⋙ toKanHomotopyCategory)
    apply (NatIso.isIso_map_iff e h).1
    apply isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (core_fiber_comparison_homotopyEquivalence hp' hq' h.left h.w (v ≫ O.map i) hh)
  apply (categoricalEquivalences_op_iff _).1
  exact (MorphismProperty.arrow_mk_iso_iff _
    (Arrow.isoOfNatIso (Functor.isoWhiskerRight (overOpPullbackIso i) (Over.forget _)) (Arrow.mk f))).2 hI

set_option backward.isDefEq.respectTransparency false in
private theorem rightFibrations_fixedTargetSource [B.Quasicategory] (v : (Δ[0] : SSet.{u}) ⟶ B) :
    rightFibrations (arrowTargetPullbackSource v) := by
  have h := (isBifibration_iff_isRightFibration_of_isTerminal
    (p := arrowTargetPullbackProj v) SSet.stdSimplex.isTerminalObj₀).1
      (isBifibration_arrowTargetPullbackProj v)
  let : IsIso (snd (Δ[0] : SSet.{u}) B) :=
    (BinaryFan.isLimit_iff_isIso_snd SSet.stdSimplex.isTerminalObj₀
       (BinaryFan.mk (fst Δ[0] B) (snd Δ[0] B))).1 ⟨CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _⟩
  have hs := rightFibrations.comp_mem (arrowTargetPullbackProj v) (snd (Δ[0] : SSet.{u}) B)
    ((isRightFibration_iff_rightFibrations _).1 h) (rightFibrations.of_isIso _)
  rwa [arrowTargetPullbackProj, CartesianMonoidalCategory.lift_snd] at hs

set_option backward.isDefEq.respectTransparency false in
/-- The actual join comma comparison is cofinal in the strict target fibre
of the original arrow family. -/
theorem isCofinal_commaToArrowFamilyAtVertex [B.Quasicategory] (v : (Δ[0] : SSet.{u}) ⟶ T) :
    IsCofinal (commaToArrowFamilyAtVertex i q v) := by
  let w := v ≫ q
  let m : Over.mk (simplicialOvercategoryProjection w) ⟶ Over.mk (arrowTargetPullbackSource w) :=
    Over.homMk (overcategoryToFixedTargetArrowFiber w) (overcategoryToFixedTargetArrowFiber_source w)
  apply isCofinal_of_isCategoricalEquivalence
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  exact categoricalEquivalences_pullback_rightFibres i m
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
    (rightFibrations_fixedTargetSource w) (categoricalEquivalences_overcategoryToFixedTargetArrowFiber w)

end PresheafArrowColimit
end
end HigherToposTheory
