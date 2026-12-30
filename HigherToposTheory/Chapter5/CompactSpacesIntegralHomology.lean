module

public import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.RingTheory.Finiteness.Basic

import HigherToposTheory.Chapter5.SimplicialCoveringHomology
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Integral homology of compact spaces

The finite subcomplex retract in [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440)
implies that the original Kan complex has finitely generated integral homology in every degree
and that this homology vanishes above a single bound. This supplies the homological bounds
used in the finite-cell argument for the simply connected clause of the remark.
-/

public section

open CategoryTheory Limits HomologicalComplex SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory

universe u

namespace HigherToposTheory

private noncomputable def normalizedIntegralChainsIso (Y : SSet.{u}) (n : ℕ) :
    AddCommGrpCat.of (Y.nonDegenerate n →₀ ULift.{u} ℤ) ≅
      (Y.normalizedChainComplex (AddCommGrpCat.of (ULift.{u} ℤ))).X n := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let F := forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  let h := isColimitCofanMkObjOfIsColimit F
    (fun _ : Y.nonDegenerate n ↦ ModuleCat.of ℤ (ULift.{u} ℤ)) _
    (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) (Y.nonDegenerate n))
  let e := h.coconePointUniqueUpToIso (Y.isColimitCofanNormalizedChainComplex R n)
  exact e

/-- Integral homology is finitely generated in every degree for a finite simplicial set. -/
theorem finite_integralSimplicialHomology_of_finite (Y : SSet.{u}) [Y.Finite] (n : ℕ) :
    Module.Finite ℤ (Y.homology (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) n) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let C := Y.normalizedChainComplex R
  let e := normalizedIntegralChainsIso Y n
  have : Module.Finite ℤ (C.X n) :=
    Module.Finite.of_surjective e.hom.hom.toIntLinearMap
      ((AddCommGrpCat.epi_iff_surjective e.hom).1 inferInstance)
  have : Module.Finite ℤ (C.cycles n) :=
    Module.Finite.of_injective (C.iCycles n).hom.toIntLinearMap
      ((AddCommGrpCat.mono_iff_injective (C.iCycles n)).1 inferInstance)
  have : Module.Finite ℤ (C.homology n) :=
    Module.Finite.of_surjective (C.homologyπ n).hom.toIntLinearMap
      ((AddCommGrpCat.epi_iff_surjective (C.homologyπ n)).1 inferInstance)
  let f := homologyMap (Y.fromNormalizedChainComplex R) n
  have : IsIso f := (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  exact Module.Finite.of_surjective f.hom.toIntLinearMap
    ((AddCommGrpCat.epi_iff_surjective f).1 inferInstance)

/-- In the top degree of a simplicial set, integral homology embeds in the group of
normalized chains and is torsion-free. -/
theorem integralSimplicialHomology_isTorsionFree_top (Y : SSet.{u}) (n : ℕ)
    [Y.HasDimensionLT (n + 1)] :
    Module.IsTorsionFree ℤ
      (Y.homology (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) n) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let C := Y.normalizedChainComplex R
  let q := homologyMap (Y.toNormalizedChainComplex R) n
  have : IsIso q := (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  have hz : IsZero (C.X (n + 1)) := Y.isZero_normalizedChainComplex_X_of_hasDimensionLT R
    (n + 1) (n + 1) le_rfl
  let e := C.isoHomologyπ (n + 1) n (ChainComplex.prev ℕ n) (hz.eq_of_src _ _)
  let i := q ≫ e.inv ≫ C.iCycles n ≫ (normalizedIntegralChainsIso Y n).inv
  let j := i.hom.toIntLinearMap
  exact Function.Injective.moduleIsTorsionFree j
    ((AddCommGrpCat.mono_iff_injective i).1 inferInstance) (map_smul j)

/-- The integral homology of a compact Kan complex is degreewise finitely generated and
vanishes in all degrees greater than or equal to a uniform bound. -/
theorem exists_finite_bound_integralSimplicialHomology_of_isCompactObject_spaces (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X)) :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    ∃ d : ℕ, (∀ n : ℕ, Module.Finite ℤ (X.obj.homology (C := AddCommGrpCat.{u}) R n)) ∧
      ∀ n : ℕ, d ≤ n → IsZero (X.obj.homology R n) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  obtain ⟨Y, hY, hsplit⟩ := exists_finite_subcomplex_isSplitEpi_of_isCompactObject X hX
  have homology_epi (n : ℕ) : Epi (SSet.homologyMap Y.ι R n) := by
    have := toKanHomotopyCategory_isLocalization.{u}
    let H := SSet.homologyFunctor R n
    have hH : anodyneExtensions.IsInvertedBy H := fun _ _ f hf ↦ by
      have := quasiIso_chainComplexMap_of_anodyneExtensions R hf
      exact (quasiIsoAt_iff_isIso_homologyMap (SSet.chainComplexMap f R) n).1 inferInstance
    let L := Localization.lift H hH toKanHomotopyCategory
    let e : toKanHomotopyCategory ⋙ L ≅ H := Localization.fac _ hH _
    change Epi (H.map Y.ι)
    rw [← NatIso.naturality_1 e Y.ι]
    change Epi (e.inv.app _ ≫ L.map (toKanHomotopyCategory.map Y.ι) ≫ e.hom.app _)
    infer_instance
  obtain ⟨d, hd⟩ := (Y : SSet.{u}).hasDimensionLT_of_finite
  refine ⟨d, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · have := finite_integralSimplicialHomology_of_finite (Y : SSet.{u}) n
    exact Module.Finite.of_surjective (SSet.homologyMap Y.ι R n).hom.toIntLinearMap
      ((AddCommGrpCat.epi_iff_surjective _).1 (homology_epi n))
  · have := homology_epi n
    have hz := (Y : SSet.{u}).isZero_homology_of_hasDimensionLT R n d hn
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (SSet.homologyMap Y.ι R n)]
    exact hz.eq_of_src _ _

end HigherToposTheory
