module

public import HigherToposTheory.Chapter5.CompactSpacesIntegralHomology
public import HigherToposTheory.Chapter5.SimplicialMappingTelescope
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.LinearAlgebra.Basis.Defs

import HigherToposTheory.Chapter5.SimplicialCoveringHomology
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Relative homology of mapping cylinders

The pair of a mapping cylinder and its source has zero relative homology exactly when the
original map induces isomorphisms on homology with the given coefficients.
The mapping cylinder of a map from a finite simplicial set to a compact Kan complex has
degreewise finitely generated relative homology and a uniform upper vanishing bound.
This is the relative homological input for the finite-cell argument in
[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
-/

public section

open CategoryTheory Limits HomologicalComplex
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

/-- The mapping cylinder of a simplicial map, paired with its source at time zero. -/
noncomputable abbrev mappingCylinderPair {A B : SSet.{u}} (f : A ⟶ B) : SSetPair.{u} :=
  SSetPair.of (cylLeft f)

private theorem isIso_homologyMap_cylProj {A B : SSet.{u}} (f : A ⟶ B) (R : AddCommGrpCat.{u})
    (n : ℕ) : IsIso (SSet.homologyMap (cylProj f) R n) := by
  have := quasiIso_chainComplexMap_of_anodyneExtensions R (anodyneExtensions_cylInr f)
  have : IsIso (SSet.homologyMap (cylInr f) R n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  exact isIso_of_hom_comp_eq_id (SSet.homologyMap (cylInr f) R n) (by
    rw [← SSet.homologyMap_comp, cylInr_comp_proj, SSet.homologyMap_id])

/-- A simplicial map inducing homology isomorphisms has an acyclic mapping-cylinder pair
with the same coefficients, including in degree zero. -/
theorem isZero_mappingCylinderPair_homology {A B : SSet.{u}} (f : A ⟶ B) (R : AddCommGrpCat.{u})
    (hf : ∀ n, IsIso (SSet.homologyMap f R n)) (n : ℕ) :
    IsZero ((mappingCylinderPair f).homology R n) := by
  have hleft : QuasiIso (SSet.chainComplexMap (cylLeft f) R) := by
    rw [quasiIso_iff]
    intro d
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have := isIso_homologyMap_cylProj f R d
    have : IsIso (SSet.homologyMap (cylLeft f) R d ≫ SSet.homologyMap (cylProj f) R d) := by
      rw [← SSet.homologyMap_comp, cylLeft_comp_proj]
      exact hf d
    exact IsIso.of_isIso_comp_right _ (SSet.homologyMap (cylProj f) R d)
  exact (exactAt_iff_isZero_homology _ n).1
    (((mappingCylinderPair f).shortExact_chainComplexShortComplex R).acyclic_X₃ hleft n)

/-- The actual mapping-cylinder pair is acyclic exactly when the original map induces
homology isomorphisms with the given coefficients. -/
theorem isZero_mappingCylinderPair_homology_iff {A B : SSet.{u}} (f : A ⟶ B)
    (R : AddCommGrpCat.{u}) :
    (∀ n, IsZero ((mappingCylinderPair f).homology R n)) ↔
      ∀ n, IsIso (SSet.homologyMap f R n) := by
  refine ⟨?_, isZero_mappingCylinderPair_homology f R⟩
  intro h n
  have : IsIso (SSet.homologyMap (cylLeft f) R n) :=
    isIso_homologyMap_of_isZero_pairHomology (mappingCylinderPair f) R n (h n) (h (n + 1))
  have := isIso_homologyMap_cylProj f R n
  rw [← cylLeft_comp_proj f, SSet.homologyMap_comp]
  infer_instance

private theorem finite_middle_of_exact (S : ShortComplex AddCommGrpCat.{u}) (h : S.Exact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₃] : Module.Finite ℤ S.X₂ := by
  let f := S.f.hom.toIntLinearMap
  let g := S.g.hom.toIntLinearMap
  have hexact : Function.Exact f g := S.ab_exact_iff_function_exact.1 h
  have : Module.Finite ℤ (LinearMap.range f) := Module.Finite.range f
  have : Module.Finite ℤ (LinearMap.range g) := Module.Finite.of_injective
    (LinearMap.range g).subtype Subtype.val_injective
  exact Module.Finite.of_exact hexact.linearMap_rangeRestrict
    (fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩)

/-- Relative integral homology of the actual mapping-cylinder pair of a map from a finite
simplicial set to a compact Kan complex is degreewise finitely generated and eventually zero. -/
theorem exists_finite_bound_integralMappingCylinderHomology {A : SSet.{u}} [A.Finite]
    (X : KanCat.{u}) (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X)) (f : A ⟶ X.obj) :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    ∃ d : ℕ, (∀ n : ℕ, Module.Finite ℤ ((mappingCylinderPair f).homology
      (C := AddCommGrpCat.{u}) R n)) ∧
        ∀ n : ℕ, d ≤ n → IsZero ((mappingCylinderPair f).homology R n) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let P := mappingCylinderPair f
  obtain ⟨a, ha⟩ := A.hasDimensionLT_of_finite
  obtain ⟨b, hfin, hzero⟩ :=
    exists_finite_bound_integralSimplicialHomology_of_isCompactObject_spaces X hX
  have hIso (n : ℕ) : IsIso (SSet.homologyMap (cylInr f) R n) := by
    have := quasiIso_chainComplexMap_of_anodyneExtensions R (anodyneExtensions_cylInr f)
    exact (quasiIsoAt_iff_isIso_homologyMap (SSet.chainComplexMap (cylInr f) R) n).1 inferInstance
  have hfinCyl (n : ℕ) : Module.Finite ℤ (P.right.homology (C := AddCommGrpCat.{u}) R n) := by
    have := hfin n
    have := hIso n
    exact Module.Finite.of_surjective (SSet.homologyMap (cylInr f) R n).hom.toIntLinearMap
      ((AddCommGrpCat.epi_iff_surjective _).1 inferInstance)
  refine ⟨max (a + 1) b, ?_, ?_⟩
  · intro n
    have := hfinCyl n
    cases n with
    | zero =>
      exact Module.Finite.of_surjective (P.homologyπ R 0).hom.toIntLinearMap
        ((AddCommGrpCat.epi_iff_surjective _).1 inferInstance)
    | succ n =>
      exact @finite_middle_of_exact _ (P.homology_exact₃ R (n + 1) n rfl)
        (hfinCyl (n + 1)) (finite_integralSimplicialHomology_of_finite A n)
  · intro n hn
    have ha' : a + 1 ≤ n := le_trans (le_max_left _ _) hn
    have hb' : b ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have := hIso (n + 1)
    exact (P.homology_exact₃ R (n + 1) n rfl).isZero_of_both_isZero
      ((hzero _ hb').of_iso (asIso (SSet.homologyMap (cylInr f) R (n + 1))).symm)
      (A.isZero_homology_of_hasDimensionLT R n a (by omega))

/-- A finitely generated relative integral homology group is free when the
ambient group vanishes and the connecting map lands in a torsion-free group. -/
theorem exists_basis_integralPairHomology_of_isZero (P : SSetPair.{u}) (n : ℕ)
    (hzero : IsZero (P.right.homology (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1)))
    (hfin : Module.Finite ℤ
      (P.homology (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1)))
    (hfree : Module.IsTorsionFree ℤ
      (P.left.homology (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) n)) :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    ∃ r : ℕ, Nonempty (Module.Basis (Fin r) ℤ
      (P.homology (C := AddCommGrpCat.{u}) R (n + 1))) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let δ := P.homologyδ R (n + 1) n
  have hMono : Mono δ :=
    (P.homology_exact₃ R (n + 1) n rfl).mono_g (hzero.eq_of_src _ _)
  have : Module.IsTorsionFree ℤ (P.homology (C := AddCommGrpCat.{u}) R (n + 1)) :=
    Function.Injective.moduleIsTorsionFree δ.hom.toIntLinearMap
      ((AddCommGrpCat.mono_iff_injective δ).1 hMono) (map_smul δ.hom.toIntLinearMap)
  obtain ⟨r, basis⟩ := Module.basisOfFiniteTypeTorsionFree'
    (R := ℤ) (M := P.homology (C := AddCommGrpCat.{u}) R (n + 1))
  exact ⟨r, ⟨basis⟩⟩

/-- The relative group in the last possible degree of a finite-source approximation is
finite free when the target homology in that degree vanishes. Its connecting map embeds it
in the top integral homology group of the source. -/
theorem exists_basis_integralMappingCylinderHomology_of_isZero {A : SSet.{u}} [A.Finite]
    (n : ℕ) [A.HasDimensionLT (n + 1)] (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X)) (f : A ⟶ X.obj)
    (hzero : IsZero (X.obj.homology (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1))) :
    let R : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    ∃ r : ℕ, Nonempty (Module.Basis (Fin r) ℤ
      ((mappingCylinderPair f).homology (C := AddCommGrpCat.{u}) R (n + 1))) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let P := mappingCylinderPair f
  obtain ⟨_, hfin, _⟩ := exists_finite_bound_integralMappingCylinderHomology X hX f
  have : QuasiIso (SSet.chainComplexMap (cylInr f) R) :=
    quasiIso_chainComplexMap_of_anodyneExtensions R (anodyneExtensions_cylInr f)
  let i := SSet.homologyMap (cylInr f) R (n + 1)
  have : IsIso i := (quasiIsoAt_iff_isIso_homologyMap _ (n + 1)).1 inferInstance
  have hCyl : IsZero (P.right.homology R (n + 1)) := hzero.of_iso (asIso i).symm
  exact exists_basis_integralPairHomology_of_isZero P n hCyl (hfin (n + 1))
    (integralSimplicialHomology_isTorsionFree_top A n)

end HigherToposTheory
