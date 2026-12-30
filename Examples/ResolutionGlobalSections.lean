module

import HigherToposTheory.Chapter7.ResolutionGlobalSectionCohomology
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Data.ZMod.Basic

/-!
# Positive-characteristic global sections in an actual injective resolution

On the one-point space, a sheaf with the two-element scalar module as
its skyscraper value has a genuine nonzero global section at the scalar unit.
The comparison evaluates the corresponding actual coefficient morphism at this
unit, and sends its nonzero Ext class to the homology of the global-section
complex of a chosen Mathlib injective resolution.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopCat TopologicalSpace Opposite
open HigherToposTheory.ResolutionGlobalSections

namespace HigherToposTheory.Examples.ResolutionGlobalSections

noncomputable section

private abbrev point := TopCat.of PUnit
private abbrev k := ZMod 2
private abbrev B := ModuleCat.of k k
private instance : ∀ U : Opens point, Decidable (PUnit.unit ∈ U) := fun _U ↦ Classical.propDecidable _
private abbrev F := skyscraperSheaf (X := point) PUnit.unit B
private abbrev M := (scalarGlobalSections point k).obj F
private def atTopIso : F.obj.obj (op (⊤ : Opens point)) ≅ B := eqToIso (by simp)
private def unitSection : M := atTopIso.inv (1 : k)

private theorem unitSection_nonzero : unitSection ≠ 0 := by
  intro h
  have e := congrArg atTopIso.hom.hom h
  simp [unitSection] at e

private def unitMap : scalarCoefficient point k ⟶ F :=
  (scalarEvaluation point k F).symm unitSection

/-- Evaluation at the scalar unit yields the original nonzero global section. -/
theorem unitMap_eval : scalarEvaluation point k F unitMap = unitSection :=
  (scalarEvaluation point k F).apply_symm_apply _

private theorem unitMap_ne_zero : unitMap ≠ 0 := by
  intro h
  apply unitSection_nonzero
  rw [← unitMap_eval, h, map_zero]

/-- The original degree-zero Ext class of the coefficient morphism is nonzero. -/
theorem unitClass_ne_zero : (Ext.mk₀ unitMap : scalarCohomology point k F 0) ≠ 0 := by
  intro h
  apply unitMap_ne_zero
  apply (Ext.mk₀_bijective _ _).injective
  simpa using h

private def resolution : InjectiveResolution F := injectiveResolution F

/-- The nonzero class gives a nonzero class of the actual global-section
complex of the chosen injective resolution over the positive-characteristic field. -/
theorem unitResolutionClass_ne_zero :
    scalarResolutionEquiv point k resolution 0 (Ext.mk₀ unitMap) ≠ 0 := by
  intro h
  apply unitClass_ne_zero
  apply (scalarResolutionEquiv point k resolution 0).injective
  simpa using h

private def augmentedUnit : scalarCoefficient point k ⟶ resolution.cocomplex.X 0 :=
  unitMap ≫ resolution.ι.f 0

private theorem augmentedUnit_closed : augmentedUnit ≫ resolution.cocomplex.d 0 1 = 0 := by
  have hι : resolution.ι.f 0 ≫ resolution.cocomplex.d 0 1 = 0 := by
    rw [resolution.ι.comm 0 1, HomologicalComplex.single_obj_d, zero_comp]
  exact (Category.assoc _ _ _).trans ((congrArg (unitMap ≫ ·) hι).trans (comp_zero))

/-- Evaluation of the augmented cocycle retains the original unit section
under the actual degree-zero augmentation map. -/
theorem augmentedUnit_cycle_value :
    (cycleRepMap (scalarResolutionComplexIso point k resolution).hom 0
      (homResolution_cycle resolution 0 augmentedUnit augmentedUnit_closed)).1 =
        (scalarGlobalSections point k).map (resolution.ι.f 0) unitSection := by
  rw [cycleRepMap_val, homResolution_cycle_val]
  exact (scalarResolutionComplexIso_hom_f_apply point k resolution 0 augmentedUnit).trans
    ((scalarEvaluation_natural point k unitMap (resolution.ι.f 0)).trans
      (congrArg ((scalarGlobalSections point k).map (resolution.ι.f 0)) unitMap_eval))

/-- The augmentation of the literal unit morphism is a cocycle whose actual
class in the global-section complex is nonzero. -/
theorem augmentedUnit_cycle_ne_zero :
    cycleClass (scalarSectionComplex point k resolution) 0
      (cycleRepMap (scalarResolutionComplexIso point k resolution).hom 0
        (homResolution_cycle resolution 0 augmentedUnit augmentedUnit_closed)) ≠ 0 := by
  rw [← scalarResolutionEquiv_extMk point k resolution 0 augmentedUnit augmentedUnit_closed]
  intro h
  have he : resolution.extMk augmentedUnit 1 rfl augmentedUnit_closed = 0 :=
    (scalarResolutionEquiv point k resolution 0).injective (by simpa using h)
  have hz : augmentedUnit = 0 :=
    (extMk_zero_degree_eq_zero_iff (scalarCoefficient point k) resolution augmentedUnit
      augmentedUnit_closed).1 he
  apply unitMap_ne_zero
  change unitMap ≫ resolution.ι.f 0 = 0 at hz
  exact (cancel_mono (resolution.ι.f 0)).1 (hz.trans zero_comp.symm)

private def zeroResolutionMap : InjectiveResolution.Hom resolution resolution (0 : F ⟶ F) :=
  ⟨0, by
    change resolution.ι.f 0 ≫ 0 = 0 ≫ resolution.ι.f 0
    exact comp_zero.trans zero_comp.symm⟩

/-- The comparison commutes on the nonzero degree-zero unit class with the
actual resolution morphism over the zero sheaf map. -/
theorem unitResolutionClass_zeroMap :
    HomologicalComplex.homologyMap
      ((scalarGlobalSections point k).mapHomologicalComplex (ComplexShape.up ℕ) |>.map
        zeroResolutionMap.hom) 0
      (scalarResolutionEquiv point k resolution 0 (Ext.mk₀ unitMap)) = 0 := by
  rw [scalarResolutionEquiv_natural point k zeroResolutionMap]
  simp

end

end HigherToposTheory.Examples.ResolutionGlobalSections
