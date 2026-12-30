module

import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter2.CartesianFibrationEquivalence
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.SimplicialBaseChangeComposition
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Descent of the joint hemisphere extension test

For the cone comparison in HTT Remark 6.5.1.5 (p. 660), it suffices to
check the strict vertex fibers at objects in a chart. The chart need not
be surjective on vertices: first pull the entire comparison back to the
chart, then use HTT Corollaries 2.4.4.5 and 2.4.4.6 on the total spaces.
-/

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

variable {X Y D C : SSet.{u}} {p : X ⟶ D} {q : Y ⟶ D} {r : X ⟶ Y}

/-- The extension test at chart vertices makes the literal pullback of
`r` along the chart a trivial Kan fibration. -/
theorem chartRestriction_trivial (w : r ≫ q = p)
    (hp : rightFibrations p) (hq : rightFibrations q) (hr : rightFibrations r)
    (J : C ⟶ D) (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ C,
      IsIso (toKanHomotopyCategory.map (kanPullbackMapOver r w (v ≫ J)))) :
    trivialKanFibrations (baseChangeMap w J) := by
  have hr' := rightFibrations.of_isPullback (isPullback_baseChangeMap w J) hr
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  refine rlp_monomorphisms_of_rightFibrations_of_rlp_vertexFiberMap _ _ _
    (baseChangeMap_snd w J) hr' fun v => ?_
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have := kanComplex_pullback_of_rightFibrations (pullback.snd p J)
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback p J) hp) v
  have := kanComplex_pullback_of_rightFibrations (pullback.snd q J)
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback q J) hq) v
  refine rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _
    (rightFibrations.of_isPullback (isPullback_vertexFiberMap _ _ _ (baseChangeMap_snd w J) v) hr') ?_
  change HasSimplicialHomotopyInverse (baseChangeMap (baseChangeMap_snd w J) v)
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← isIso_comp_right_iff _ (toKanHomotopyCategory.map (pullbackLeftPullbackSndIso q J v).hom),
    ← Functor.map_comp, baseChangeMap_comp_pullbackLeftPullbackSndIso,
    Functor.map_comp, isIso_comp_left_iff]
  exact h v

private theorem chartCartesian (hp : rightFibrations p) : IsCartesianFibration p :=
  ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1
    ((isRightFibration_iff_rightFibrations p).2 hp)).1

/-- Descent along a categorical equivalence, with no choices of preimages
of vertices or of new representatives for the restriction map. -/
theorem chartRestriction_descent [D.Quasicategory] [C.Quasicategory] (w : r ≫ q = p)
    (hp : rightFibrations p) (hq : rightFibrations q) (hr : rightFibrations r)
    (J : C ⟶ D) (hJ : categoricalEquivalences J)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ C,
      IsIso (toKanHomotopyCategory.map (kanPullbackMapOver r w (v ≫ J)))) :
    trivialKanFibrations r := by
  let : InnerFibration q := (chartCartesian hq).1
  let : Y.Quasicategory := quasicategory_of_innerFibration q
  have hq' := rightFibrations.of_isPullback (IsPullback.of_hasPullback q J) hq
  let : InnerFibration (pullback.snd q J) := (chartCartesian hq').1
  let : (pullback q J).Quasicategory := quasicategory_of_innerFibration (pullback.snd q J)
  have hr' := rightFibrations.of_isPullback (isPullback_baseChangeMap w J) hr
  have he := (isCategoricalEquivalence_iff_trivialKanFibrations_of_isCartesianFibration _
    (chartCartesian hr')).2 (chartRestriction_trivial w hp hq hr J h)
  have hj := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences J hJ
  apply (isCategoricalEquivalence_iff_trivialKanFibrations_of_isCartesianFibration _
    (chartCartesian hr)).1
  apply (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration (chartCartesian hp) hj).of_precomp
  rw [← baseChangeMap_fst w J]
  exact he.comp (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration (chartCartesian hq) hj)

end HigherToposTheory.RelativeHomotopyBoundary
