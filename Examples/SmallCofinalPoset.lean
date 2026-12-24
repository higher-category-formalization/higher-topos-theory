module

import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter4.SmallCofinalPoset
import HigherToposTheory.Chapter5.FilteredPosetTestConverse
import HigherToposTheory.Chapter5.WellOrderedDiagrams

/-! Small cofinal poset approximations and the poset cone test of HTT Remark 5.3.1.12. -/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial Cardinal

namespace SmallCofinalPosetExamples

-- The nerve of `ℕ` has infinitely many nondegenerate simplices but countably many.
-- At `ℵ₁`, in a separate cardinal universe, it receives a cofinal map from the nerve
-- of a poset with countably many elements.
example : ¬ HasCardinalLT (nerve ℕ).N (ℵ₀ : Cardinal.{1}) ∧
    ∃ (A : Type) (_ : PartialOrder A), HasCardinalLT A (ℵ₁ : Cardinal.{1}) ∧
      ∃ i : nerve A ⟶ nerve ℕ, IsCofinal i := by
  have hN (κ : Cardinal.{1}) (hκ : ℵ₀ ≤ κ) :=
    hasCardinalLT_nonDegenerate_posetNerve_iff (A := ℕ) hκ
  refine ⟨fun h ↦ ?_, exists_isCofinal_nerve_hasCardinalLT Cardinal.aleph0_lt_aleph_one.le ?_⟩
  · have : Finite ℕ := (hasCardinalLT_aleph0_iff ℕ).1 ((hN ℵ₀ le_rfl).1 h)
    exact not_finite ℕ
  · refine (hN ℵ₁ Cardinal.aleph0_lt_aleph_one.le).2 ?_
    unfold HasCardinalLT
    simp

-- At `ℵ₀` the poset is finite, for a shape with a nondegenerate edge.
example : ∃ (A : Type) (_ : PartialOrder A), Finite A ∧
    ∃ i : nerve A ⟶ (Δ[1] : SSet.{0}), IsCofinal i := by
  obtain ⟨A, hA, hAκ, i, hi⟩ := exists_isCofinal_nerve_hasCardinalLT (K := Δ[1])
    (κ := (ℵ₀ : Cardinal.{1})) le_rfl ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  exact ⟨A, hA, (hasCardinalLT_aleph0_iff _).1 hAκ, i, hi⟩

/-- In a poset with a greatest element, every diagram indexed by a poset nerve
extends over the right cone by sending the cone point to the top. -/
private theorem posetConeExtension {P : Type} [PartialOrder P] [OrderTop P]
    (A : Type) [PartialOrder A] (q : nerve A ⟶ nerve P) :
    ∃ g : simplicialRightCone (nerve A) ⟶ nerve P,
      simplicialRightConeDiagram.app (nerve A) ≫ g = q := by
  let F : A ⥤ P := (nerveFunctor.preimage (X := Cat.of A) (Y := Cat.of P) q).toFunctor
  have hF : nerveMap F = q := nerveFunctor.map_preimage (X := Cat.of A) (Y := Cat.of P) q
  let G : WithTop A →o P :=
    ⟨fun x ↦ WithTop.recTopCoe ⊤ F.obj x, by
      intro x y h
      induction y using WithTop.recTopCoe with
      | top => exact le_top
      | coe b =>
        induction x using WithTop.recTopCoe with
        | top => exact absurd h (WithTop.not_top_le_coe b)
        | coe a => exact leOfHom (F.map (homOfLE (WithTop.coe_le_coe.1 h)))⟩
  refine ⟨(EndpointChain.topFlagRightConeChart A).hom ≫ nerveMap G.monotone.functor, ?_⟩
  rw [EndpointChain.topFlagRightConeChart_base_assoc, ← hF]
  exact nerve_hom_ext_of_vertices fun _ ↦ rfl

-- The converse of HTT Remark 5.3.1.12 recovers filteredness of the nerve of `ℕ` with
-- a top element at both `ℵ₀` and `ℵ₁`, from the poset cone test alone.
example : IsKappaFiltered (nerve (WithTop ℕ)) (ℵ₀ : Cardinal.{1}) ∧
    IsKappaFiltered (nerve (WithTop ℕ)) (ℵ₁ : Cardinal.{1}) :=
  ⟨isKappaFiltered_of_poset_cone_extension Cardinal.isRegular_aleph0
      fun A _ _ q ↦ posetConeExtension A q,
    isKappaFiltered_of_poset_cone_extension Cardinal.isRegular_aleph_one
      fun A _ _ q ↦ posetConeExtension A q⟩

-- Without a top element the cone test fails at `ℵ₁`: some diagram indexed by the
-- nerve of a countable poset has no extension to the right cone.
example : ¬ ∀ (A : Type) [PartialOrder A], HasCardinalLT A (ℵ₁ : Cardinal.{1}) →
    ∀ q : nerve A ⟶ nerve ℕ, ∃ g : simplicialRightCone (nerve A) ⟶ nerve ℕ,
      simplicialRightConeDiagram.app (nerve A) ≫ g = q := by
  rw [← isKappaFiltered_iff_poset_cone_extension Cardinal.isRegular_aleph_one,
    isKappaFiltered_nerve_iff Cardinal.isRegular_aleph_one]
  intro h
  obtain ⟨b, hb⟩ := h Set.univ (by
    unfold HasCardinalLT
    simp)
  exact (Nat.lt_irrefl b) (hb (b + 1) (Set.mem_univ _))

end SmallCofinalPosetExamples
