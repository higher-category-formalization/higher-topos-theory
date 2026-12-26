module

public import HigherToposTheory.Chapter5.CompactSpacesIntegralHomology
public import HigherToposTheory.Chapter5.SimplicialMappingTelescope
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

import HigherToposTheory.Chapter5.SimplicialCoveringHomology
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Relative integral homology of finite-source mapping cylinders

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

end HigherToposTheory
