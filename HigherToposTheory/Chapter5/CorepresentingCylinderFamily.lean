module

public import HigherToposTheory.Chapter5.DiagramCorepresentingCones
public import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter5.DiagramCorepresentingCones
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C T : SSet.{u}}

/-- Cylinders with the given fixed source and the original varying target. -/
abbrev corepresentingCylinderFamily (x : C _⦋0⦌) (c : T ⟶ C) : Over T :=
  Over.mk (pullback.snd (fixedSourceArrowsTarget x) c)

/-- The original point undercategory compares over the given parameter
with cylinders starting at that same point. -/
def corepresentingLeftFibrationToCylinder {p : (Δ[0] : SSet.{u}) ⟶ C}
    {x : C _⦋0⦌} (hx : p = SSet.const x) (c : T ⟶ C) :
    corepresentingLeftFibration p c ⟶ corepresentingCylinderFamily x c :=
  Over.homMk
    (pullback.map _ _ _ _ (undercategoryToFixedSource hx) (𝟙 T) (𝟙 C)
      ((Category.comp_id _).trans (undercategoryToFixedSource_projection hx).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    (by change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
        rw [pullback.lift_snd, Category.comp_id]
        rfl)

theorem leftFibrations_corepresentingCylinderFamily [C.Quasicategory]
    (x : C _⦋0⦌) (c : T ⟶ C) : leftFibrations (corepresentingCylinderFamily x c).hom :=
  leftFibrations.pullback_snd _ _ (leftFibrations_fixedSourceArrowsTarget x)

private theorem categoricalEquivalences_undercategoryToFixedSource [C.Quasicategory]
    {p : (Δ[0] : SSet.{u}) ⟶ C} {x : C _⦋0⦌} (hx : p = SSet.const x) :
    categoricalEquivalences (undercategoryToFixedSource hx) := by
  subst p
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_pointUndercategoryToFixedSourceArrows x)

theorem categoricalEquivalences_corepresentingLeftFibrationToCylinder
    [C.Quasicategory] [T.Quasicategory] {p : (Δ[0] : SSet.{u}) ⟶ C}
    {x : C _⦋0⦌} (hx : p = SSet.const x) (c : T ⟶ C) :
    categoricalEquivalences (corepresentingLeftFibrationToCylinder hx c).left := by
  let m := corepresentingLeftFibrationToCylinder hx c
  have isofibration {U V : SSet.{u}} {r : U ⟶ V} (hr : leftFibrations r) :
      quasicategoryIsofibrations r :=
    (quasicategoryIsofibrations_iff r).2
      ⟨⟨leftFibrations_le_innerFibrations _ hr⟩, leftAnodyneExtensions_coherentSource r hr⟩
  exact categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection p) c).flip
    (IsPullback.of_hasPullback (fixedSourceArrowsTarget x) c).flip
    (isofibration ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection p)))
    (isofibration (leftFibrations_fixedSourceArrowsTarget x))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (undercategoryToFixedSource_projection hx).symm)
    (categoricalEquivalences.id_mem T) (categoricalEquivalences.id_mem C)
    (categoricalEquivalences_undercategoryToFixedSource hx)
    ((Over.w m).trans (Category.comp_id _).symm)
    (pullback.lift_fst _ _ _)

end

end HigherToposTheory
