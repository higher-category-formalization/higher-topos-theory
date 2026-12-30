module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.FunctorFactorizationSystem
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import HigherToposTheory.Chapter4.SpacesLimitExistence
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all LeanFormalizations.Quasicategories.KanFiberEquivalence
import all LeanFormalizations.Quasicategories.RightFibrationTransportClass
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

/-!
# Comparison helpers for strongly saturated local equivalences

Auxiliary comparisons extracted from the proof of
[HTT Lemma 5.5.4.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=496):
the point-overcategory/opposite-undercategory pullback square, the source
coface of the reversed interval, the undercategory presentation comparison,
and the pullback isomorphism used by the evaluation-section test. They are
reused by the represented-components step of pullback-stable saturation.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace LocalEquivalences

section NativeComparison

open MorphismProperty LeanFormalizations.Quasicategories.KanHomotopyCategory

private theorem overSections_opUnder_pullback {C : SSet.{u}} (z : C _⦋0⦌) :
    let q := simplicialUndercategoryProjection (SSet.const (opObjEquiv.symm z) : Δ[0] ⟶ C.op)
    let p := leftJoinExtensionsProjection (SSet.const z : Δ[0] ⟶ C)
    let e := pointSliceOppositeIso z ≪≫ simplicialOvercategoryIsoShared (SSet.const z)
    IsPullback e.hom (opFunctor.map q) p (opFunctorCompOpFunctorIso.app C).hom := by
  dsimp only
  apply IsPullback.of_horiz_isIso
  constructor
  rw [Iso.trans_hom, Category.assoc, simplicialOvercategoryIsoShared_projection,
    pointSliceOppositeIso_projection]

private theorem opSourceCoface :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (0 : Fin 2) := by decide
  have hn := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (1 : Fin 2))
  rw [hrev] at hn
  exact hn

private theorem underSections_presentation_comparison {C D B : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [B.Quasicategory]
    (k : C ⟶ D) (hk : SimplicialMap.IsCategoricalEquivalence k)
    (x : C _⦋0⦌) (f : B ⟶ C) :
    let p := simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C)
    let q := simplicialUndercategoryProjection (SSet.const (k.app (op ⦋0⦌) x) : Δ[0] ⟶ D)
    ∃ m : Over.mk (pullback.snd p f) ⟶ Over.mk (pullback.snd q (f ≫ k)),
      RightFibrationSectionEquivalence m := by
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let a' : (Δ[0] : SSet.{u}) ⟶ D := SSet.const (k.app (op ⦋0⦌) x)
  have ha : a ≫ k = a' := SSet.const_comp _ _
  let p := simplicialUndercategoryProjection a
  let q := simplicialUndercategoryProjection a'
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hq : leftFibrations q := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  let l := simplicialUndercategoryChange (r := a') a (𝟙 _) k ((Category.id_comp _).trans ha)
  have hl : l ≫ q = p ≫ k := simplicialUndercategoryChange_projection _ _ _ _
  have hcat : categoricalEquivalences l := categorical_underChange_id a a' k ha hk.categoricalEquivalences
  let P := pullback.snd p f
  let Q := pullback.snd q (f ≫ k)
  have hP : leftFibrations P := leftFibrations.of_isPullback (IsPullback.of_hasPullback p f) hp
  have hQ : leftFibrations Q := leftFibrations.of_isPullback (IsPullback.of_hasPullback q (f ≫ k)) hq
  let m : Over.mk P ⟶ Over.mk Q := Over.homMk
    (pullback.lift (pullback.fst p f ≫ l) P (by
      rw [Category.assoc, hl, ← Category.assoc, pullback.condition, Category.assoc]))
    (pullback.lift_snd _ _ _)
  have hm : categoricalEquivalences m.left := by
    refine HigherToposTheory.categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback p f).flip (IsPullback.of_hasPullback q (f ≫ k)).flip
      (isofibration_of_leftFibration hp)
      (isofibration_of_leftFibration hq)
      (Category.id_comp _).symm hl.symm (categoricalEquivalences.of_isIso (𝟙 B))
      hk.categoricalEquivalences hcat ?_ ?_
    · exact m.w.trans (Category.comp_id _).symm
    · exact pullback.lift_fst _ _ _
  exact ⟨m, sectionEquivalence_of_covariantHEquivalences m hP hQ
    (covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence m hm)⟩

private def evaluationSectionsPullbackIso {A : SSet.{u}}
    (x : A _⦋0⦌) (g : interval.{u + 1} ⟶ Lift.obj A) :
    let j := evaluationPresentation A
    let p := simplicialUndercategoryProjection
      (SSet.const (j.app (op ⦋0⦌) (ULift.up x)) : Δ[0] ⟶ _)
    Over.mk (pullback.snd p (g ≫ j)) ≅
      Over.mk (pullback.snd pointedSpacesProjection
        (g ≫ printedYonedaEmbedding A ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})) := by
  let B := NativeCoherentOpposite.O (realizationSingularCategory A)
  let a : B := op (printedYonedaObject x)
  let h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex := fun b ↦ rsKan A _ b.unop
  let j := evaluationPresentation A
  let D := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op
  let b := coherentCovariantYonedaDiagram (g ≫ j) a h
  have hb : g ≫ printedYonedaEmbedding A ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} = b :=
    (congrArg (g ≫ ·) (embedding_evaluation x)).trans (covariantYoneda_precomp g j a h)
  change Over.mk (pullback.snd (simplicialUndercategoryProjection
    (SSet.const ((evaluationPresentation A).app (op ⦋0⦌) (ULift.up x)) : Δ[0] ⟶ D)) (g ≫ j)) ≅
      Over.mk (pullback.snd pointedSpacesProjection
        (g ≫ printedYonedaEmbedding A ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}))
  rw [evaluationPresentation_vertex]
  exact coherentCovariantYonedaDiagramIso (g ≫ j) a h ≪≫
    eqToIso (congrArg (fun d : interval.{u + 1} ⟶ spaces.{u} ↦
      Over.mk (pullback.snd pointedSpacesProjection d)) hb.symm)

private theorem evaluationPresentation_target_quasicategory (A : SSet.{u}) :
    (simplicialNerveFunctor.obj (coherentYonedaLift
      (NativeCoherentOpposite.O (realizationSingularCategory A)))).op.Quasicategory := by
  let B := NativeCoherentOpposite.O (realizationSingularCategory A)
  have hD : ∀ b c : coherentYonedaLift B, (b ⟶[SSet.{u + 1}] c).KanComplex := fun b c ↦
    (kanComplex_ulift_iff _).2 (rsKan A c.down.unop b.down.unop)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hD
  exact quasicategory_op

end NativeComparison

end LocalEquivalences

end

end HigherToposTheory
