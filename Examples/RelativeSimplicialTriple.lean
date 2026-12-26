module

import HigherToposTheory.Chapter5.RelativeSimplicialTriple
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Algebra.Category.Grp.Abelian

/-!
# The empty subcomplex, boundary, and disk of an interval

The outer quotient is the ordinary relative chain complex of the interval
and its two endpoints. The top simplex maps to its class in that quotient.
-/

open CategoryTheory Limits HomologicalComplex SSet Opposite
open scoped Simplicial

universe u

noncomputable section

private abbrev innerIn : ((⊥ : (SSet.boundary.{u} 1).toSSet.Subcomplex) : SSet.{u}) ⟶
    (∂Δ[1] : SSet.{u}) :=
  (⊥ : (SSet.boundary.{u} 1).toSSet.Subcomplex).ι

private abbrev outerIn := (SSet.boundary.{u} 1).ι

example (R : AddCommGrpCat.{u}) (a : R) :
    Mono (SSetPair.tripleChainSequence innerIn outerIn R).f ∧
    let t := SSet.ιChainComplex (Δ[1] : SSet.{u}) (R := R)
      ((SSet.stdSimplex.objEquiv.{u} (m := op ⦋1⦌) (n := ⦋1⦌)).symm (𝟙 ⦋1⦌)) a
    (SSetPair.chainComplexMap (SSetPair.tripleOut innerIn outerIn) R).f 1
        (((SSetPair.of (innerIn ≫ outerIn)).chainComplexπ R).f 1 t) =
      ((SSetPair.of outerIn).chainComplexπ R).f 1 t := by
  have he := SSetPair.tripleChainSequence_shortExact innerIn outerIn R
  refine ⟨he.mono_f, ?_⟩
  have h := congr_hom (SSetPair.tripleOut_chainComplexπ innerIn outerIn R) 1
  rw [HomologicalComplex.comp_f] at h
  exact ConcreteCategory.congr_hom h _
