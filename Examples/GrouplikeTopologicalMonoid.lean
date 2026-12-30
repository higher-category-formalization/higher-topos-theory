module

import HigherToposTheory.Chapter1.GrouplikeTopologicalMonoid
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Int.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Moving and boundary examples for HTT Remark 1.2.5.2

We witness both sides of HTT Remark 1.2.5.2:
1. For the non-discrete, non-contractible compact Lie group `Circle` (`S¹`),
   `deloopingTopologicalCategory` has a Kan topological nerve, a path-connected
   classifying space `BS¹`, and a canonical weak homotopy equivalence `S¹ ≃ Ω BS¹`.
2. For the discrete group `Equiv.Perm (Fin 2)` (which has two distinct path components
   forming the group `ℤ/2`), `deloopingTopologicalCategory` has a Kan topological nerve
   and `ℤ/2 ≃ Ω B(ℤ/2)`.
3. For the discrete monoid `Multiplicative ℕ`, `π₀(ℕ) ≅ ℕ` is not a group (the component
   of `1` has no inverse), so `topologicalNerve (deloopingTopologicalCategory ℕ)` is a
   quasicategory that is NOT a Kan complex.
-/

open CategoryTheory SSet
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.GrouplikeTopologicalMonoid

private noncomputable abbrev cgCircle : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of Circle, isWeakHausdorff_of_t2 Circle⟩

private local instance : TopologicalSpace (Equiv.Perm (Fin 2)) := ⊥
private local instance : DiscreteTopology (Equiv.Perm (Fin 2)) := ⟨rfl⟩
private local instance : ContinuousMul (Equiv.Perm (Fin 2)) := ⟨continuous_of_discreteTopology⟩

private noncomputable abbrev cgPerm2 : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (Equiv.Perm (Fin 2)), isWeakHausdorff_of_t2 (Equiv.Perm (Fin 2))⟩

private local instance : TopologicalSpace (Multiplicative ℕ) := ⊥
private local instance : DiscreteTopology (Multiplicative ℕ) := ⟨rfl⟩
private local instance : ContinuousMul (Multiplicative ℕ) := ⟨continuous_of_discreteTopology⟩

private noncomputable abbrev cgNatMonoid : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (Multiplicative ℕ), isWeakHausdorff_of_t2 (Multiplicative ℕ)⟩

/-- Positive non-discrete moving example: the circle group `S¹` is a compact, non-discrete
CGWH topological group; its delooping topological nerve is a Kan complex, its classifying
space `BS¹` is path-connected, and `S¹ ≃ Ω BS¹`. -/
theorem circle_delooping_kan_and_weakEquivalence :
    let C := deloopingTopologicalCategory cgCircle
    (topologicalNerve C).KanComplex ∧
    PathConnectedSpace (classifyingSpace C).obj ∧
    simplicialGeometricWeakEquivalences (deloopingSingularUnit C) ∧
    IsWeakHomotopyEquivalence (sSetTopAdj.counit.app (cgForgetToTop.obj cgCircle)).hom ∧
    IsWeakHomotopyEquivalence ((sSetTopAdj.homEquiv _ _).symm (deloopingSingularUnit C)).hom := by
  have hGrp : ∀ a : Circle, IsUnit (TopologicalMonoidComponents.cls a) := by
    intro a
    exact (TopologicalMonoidComponents.isUnit_cls_iff_paths a).2
      ⟨a⁻¹, by simp [Joined.refl], by simp [Joined.refl]⟩
  have hKan := (deloopingTopologicalNerve_kanComplex_iff_grouplike cgCircle).2 hGrp
  have hW := deloopingTopologicalMonoid_weakEquivalence cgCircle hGrp
  exact ⟨hKan, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2⟩

/-- Positive non-connected example: `Equiv.Perm (Fin 2)` has two distinct path components
forming the group `ℤ/2`; its delooping topological nerve is Kan and `ℤ/2 ≃ Ω B(ℤ/2)`. -/
theorem perm2_delooping_kan_and_weakEquivalence :
    let C := deloopingTopologicalCategory cgPerm2
    (topologicalNerve C).KanComplex ∧
    PathConnectedSpace (classifyingSpace C).obj ∧
    simplicialGeometricWeakEquivalences (deloopingSingularUnit C) := by
  have hGrp : ∀ a : Equiv.Perm (Fin 2), IsUnit (TopologicalMonoidComponents.cls a) := by
    intro a
    exact (TopologicalMonoidComponents.isUnit_cls_iff_paths a).2
      ⟨a⁻¹, by simp [Joined.refl], by simp [Joined.refl]⟩
  have hKan := (deloopingTopologicalNerve_kanComplex_iff_grouplike cgPerm2).2 hGrp
  have hW := deloopingTopologicalMonoid_weakEquivalence cgPerm2 hGrp
  exact ⟨hKan, hW.1, hW.2.1⟩

/-- Negative boundary example: for the discrete additive monoid `Multiplicative ℕ`, `π₀(ℕ)` is
not a group (`1` has no inverse), so `topologicalNerve (deloopingTopologicalCategory ℕ)` is a
quasicategory that fails to be a Kan complex. -/
theorem nat_delooping_quasicategory_not_kan :
    let C := deloopingTopologicalCategory cgNatMonoid
    (topologicalNerve C).Quasicategory ∧ ¬ (topologicalNerve C).KanComplex := by
  refine ⟨topologicalNerve_quasicategory _, ?_⟩
  rw [deloopingTopologicalNerve_kanComplex_iff_grouplike]
  intro h
  have h1 := (TopologicalMonoidComponents.isUnit_cls_iff_paths
    (Multiplicative.ofAdd (1 : ℕ))).1 (h (Multiplicative.ofAdd (1 : ℕ)))
  obtain ⟨b, hmul, _⟩ := h1
  have heq : Multiplicative.ofAdd (1 : ℕ) * b = 1 := by
    obtain ⟨p⟩ := hmul
    have hclopen : IsClopen (p ⁻¹' {p 0}) := (isClopen_discrete {p 0}).preimage p.continuous
    have huniv : p ⁻¹' {p 0} = Set.univ :=
      hclopen.eq_univ ⟨0, Set.mem_singleton (p 0)⟩
    have h1 : p 1 = p 0 := Set.mem_singleton_iff.1 (show (1 : unitInterval) ∈ p ⁻¹' {p 0} by
      rw [huniv]; trivial)
    exact p.source.symm.trans (h1.symm.trans p.target)
  have hadd : (1 : ℕ) + Multiplicative.toAdd b = 0 := by
    simpa using congrArg Multiplicative.toAdd heq
  omega

end HigherToposTheory.Examples.GrouplikeTopologicalMonoid
