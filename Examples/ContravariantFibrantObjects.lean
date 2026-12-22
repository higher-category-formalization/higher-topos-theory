module

import HigherToposTheory.Chapter2.ContravariantFibrantObjects
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import LeanFormalizations.Quasicategories.CoherentCylinder

/-!
# Moving examples for HTT Corollary 2.2.3.12

1. Over the walking arrow `Δ[1]`, the initial-vertex inclusion `δ¹ : Δ[0] ⟶ Δ[1]`
   has genuinely varying fibers (nonempty over `0`, empty over `1`), is a right
   fibration, and is therefore fibrant in the contravariant model structure.
   In the same contravariant model structure, the terminal-vertex inclusion
   `δ⁰ : Δ[0] ⟶ Δ[1]` fails the right-horn lifting test on `Λ[1, 1] ⊆ Δ[1]` and
   is therefore not fibrant.
2. Over the inner horn `Λ[2, 1]` (which is not a quasicategory), the non-monic
   projection `Λ[2, 1] ⊗ coherentIso ⟶ Λ[2, 1]` is a right fibration and hence
   fibrant in the contravariant model structure on `Over Λ[2, 1]`.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.ContravariantFibrantObjects

noncomputable section

private abbrev initialVertex : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.δ (1 : Fin 2)

private abbrev terminalVertex : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.δ (0 : Fin 2)

private theorem not_isRightFibration_terminalVertex : ¬ IsRightFibration terminalVertex := by
  intro hp
  let top : (Λ[1, 1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have htop : top ≫ terminalVertex = (horn 1 (1 : Fin 2)).ι ≫ 𝟙 (Δ[1] : SSet.{0}) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rw [Category.comp_id]
    change (top ≫ stdSimplex.δ (0 : Fin 2)).app d x = x.1
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    apply stdSimplex.objEquiv.injective
    ext i
    have hnot : (0 : Fin 2) ∉ Set.range (stdSimplex.asOrderHom x.1) := by
      intro hmem
      apply x.2
      ext j
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      fin_cases j
      · exact Or.inl hmem
      · exact Or.inr rfl
    have h1 : stdSimplex.asOrderHom x.1 i = 1 := by
      rcases Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom x.1 i) with h0 | ⟨k, hk⟩
      · exact (hnot ⟨i, h0⟩).elim
      · exact hk.trans (congrArg Fin.succ (Subsingleton.elim k 0))
    exact congrArg Fin.val h1.symm
  let sq : CommSq top (horn 1 (1 : Fin 2)).ι terminalVertex (𝟙 (Δ[1] : SSet.{0})) := ⟨htop⟩
  obtain ⟨L⟩ := (hp 0 1 (by decide) |>.sq_hasLift sq).exists_lift
  have h : L.l ≫ stdSimplex.δ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{0}) := L.fac_right
  rw [stdSimplex.δ_zero_eq_const, SSet.comp_const] at h
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  have h10 : (1 : Fin 2) = 0 := congrArg (fun a : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ a 0) hv
  exact (by decide : (1 : Fin 2) ≠ 0) h10

/-- Over the walking arrow `Δ[1]`, `initialVertex` has varying fibers (nonempty over `0`,
empty over `1`) and is contravariantly fibrant, whereas `terminalVertex` is not
contravariantly fibrant in the same model structure. -/
example :
    (∃ x : (Δ[0] : SSet.{0}) _⦋0⦌,
      initialVertex.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ∧
    (∀ x : (Δ[0] : SSet.{0}) _⦋0⦌,
      initialVertex.app (op ⦋0⦌) x ≠ stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ∧
    ∃ M : ModelCategory (Over (Δ[1] : SSet.{0})), letI := M
      cofibrations (Over (Δ[1] : SSet.{0})) = contravariantCofibrations (Δ[1] : SSet.{0}) ∧
      weakEquivalences (Over (Δ[1] : SSet.{0})) = contravariantHEquivalences (Δ[1] : SSet.{0}) ∧
      fibrations (Over (Δ[1] : SSet.{0})) = contravariantHFibrations (Δ[1] : SSet.{0}) ∧
      IsFibrant (Over.mk initialVertex) ∧
      ¬ IsFibrant (Over.mk terminalVertex) := by
  refine ⟨⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩, ?_, ?_⟩
  · rw [initialVertex, stdSimplex.δ_one_eq_const]
    rfl
  · intro x hx
    rw [initialVertex, stdSimplex.δ_one_eq_const] at hx
    have h01 : (0 : Fin 2) = 1 := congrArg (fun a : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ a 0) hx
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  · obtain ⟨M, hC, hW, hF⟩ := exists_contravariantModelCategory (Δ[1] : SSet.{0})
    let := M
    refine ⟨M, hC, hW, hF, ?_, ?_⟩
    · exact (rightFibrations_iff_isFibrant_overMk hF initialVertex).1
        rightFibrations_initialEndpoint
    · intro hfib
      exact not_isRightFibration_terminalVertex
        ((isRightFibration_iff_isFibrant_overMk hF terminalVertex).2 hfib)

private abbrev B : SSet.{0} := Λ[2, 1]
private abbrev K : SSet.{0} := coherentIso.{0}
private abbrev projection : B ⊗ K ⟶ B := fst B K

/-- Over the non-quasicategory inner horn `Λ[2, 1]`, the non-monic projection
`Λ[2, 1] ⊗ coherentIso ⟶ Λ[2, 1]` is fibrant in the contravariant model structure. -/
example :
    ¬ B.Quasicategory ∧ ¬ Mono projection ∧
    ∃ M : ModelCategory (Over B), letI := M
      fibrations (Over B) = contravariantHFibrations B ∧
      IsFibrant (Over.mk projection) := by
  have hp : (monomorphisms SSet.{0}).rlp projection := coherentIso.rlp_cylinder_fst B
  have hrf : rightFibrations projection := fun _ _ _ ⟨_, _⟩ ↦ hp _ inferInstance
  refine ⟨not_quasicategory_horn_two_one, ?_, ?_⟩
  · intro hmono
    let : Mono projection := hmono
    let liftEndpoint (x : K _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ B ⊗ K :=
      lift (SSet.const (innerHornTwoOneVertex 0)) (SSet.const x)
    have hc : liftEndpoint coherentIso.x₀ = liftEndpoint coherentIso.x₁ := by
      apply (cancel_mono projection).1
      simp [liftEndpoint, projection]
    apply coherentIso_x₀_ne_x₁
    have hs := congrArg (· ≫ snd B K) hc
    simpa only [liftEndpoint, CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_const] using
      congrArg SSet.yonedaEquiv hs
  · obtain ⟨M, _, _, hF⟩ := exists_contravariantModelCategory B
    let := M
    exact ⟨M, hF, (rightFibrations_iff_isFibrant_overMk hF projection).1 hrf⟩

end

end HigherToposTheory.Examples.ContravariantFibrantObjects
