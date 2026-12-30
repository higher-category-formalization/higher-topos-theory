module

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerEdgeTests
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import all HigherToposTheory.Chapter1.RealizedLiftingTests

/-!
# A moving vertical edge

For the product frames `Δ[c] × Δ[n]`, test the fiber at `c = [0]` on the
nerve of the codiscrete category on two objects. The two different lifts
of the point are joined by an edge with distinct restrictions.
-/

open CategoryTheory Limits SSet SimplexCategory HigherToposTheory
open HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial

namespace DuggerEdgesExample

noncomputable section

private abbrev frame : SimplexCategory × SimplexCategory ⥤ SSet.{0} where
  obj j := stdSimplex.obj j.1 ⨯ stdSimplex.obj j.2
  map f := prod.map (stdSimplex.map f.1) (stdSimplex.map f.2)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

private def aug : frame ⟶ CategoryTheory.Prod.fst _ _ ⋙ stdSimplex where
  app _ := prod.fst
  naturality _ _ _ := prod.map_fst _ _

local notation "K" => nerve (Codiscrete Bool)

private def p : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private theorem boundaryLift : HasLiftingProperty (boundary 1).ι p := by
  constructor
  intro a b sq
  let x := SSet.yonedaEquiv (boundary.ι (1 : Fin 2) ≫ a)
  let y := SSet.yonedaEquiv (boundary.ι (0 : Fin 2) ≫ a)
  let t : K _⦋1⦌ := Codiscrete.equivFun.symm
    ![Codiscrete.equivFun x 0, Codiscrete.equivFun y 0]
  have hx : (K).δ 1 t = x := by
    apply Codiscrete.equivFun.injective
    funext i
    fin_cases i
    rfl
  have hy : (K).δ 0 t = y := by
    apply Codiscrete.equivFun.injective
    funext i
    fin_cases i
    rfl
  refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm t, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  apply boundary_isPushout.hom_ext
  · rw [← Category.assoc, boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, hx]
    exact Equiv.symm_apply_apply _ _
  · rw [← Category.assoc, boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, hy]
    exact Equiv.symm_apply_apply _ _

open CategoryTheory.Prod in
private theorem vertical : VerticalEdges aug ⦋0⦌ p := by
  intro x y _
  have sub (a b : (Δ[0] : SSet.{0}) _⦋0⦌) : a = b :=
    SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨t, hx, hy, _⟩ := fill_edge p boundaryLift (SSet.yonedaEquiv x)
    (SSet.yonedaEquiv y) (SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from Δ[1]))
    (sub _ _) (sub _ _)
  have e : (prod.snd : (Δ[0] : SSet.{0}) ⨯ Δ[0] ⟶ Δ[0]) = prod.fst :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨prod.snd ≫ SSet.yonedaEquiv.symm t, ?_, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  · change prod.map _ (stdSimplex.δ 1) ≫ _ = prod.fst ≫ x
    rw [← Category.assoc, prod.map_snd, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      hx, Equiv.symm_apply_apply, e]
  · change prod.map _ (stdSimplex.δ 0) ≫ _ = prod.fst ≫ y
    rw [← Category.assoc, prod.map_snd, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      hy, Equiv.symm_apply_apply, e]

open CategoryTheory.Prod in
private theorem moving :
    ∃ t : frame.obj (⦋0⦌, ⦋1⦌) ⟶ K,
      frame.map (𝟙 ⦋0⦌ ×ₘ δ (1 : Fin 2)) ≫ t ≠ frame.map (𝟙 ⦋0⦌ ×ₘ δ (0 : Fin 2)) ≫ t ∧
      t ≫ p = aug.app (⦋0⦌, ⦋1⦌) := by
  let x (b : Bool) : Δ[0] ⟶ K := SSet.yonedaEquiv.symm (Codiscrete.equivFun.symm (fun _ ↦ b))
  obtain ⟨t, hx, hy, _⟩ := vertical (x false) (x true) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨t, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [hx, hy]
  intro h
  have h' := congrArg (fun f ↦ prod.lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ f) h
  change prod.lift _ _ ≫ prod.fst ≫ x false = prod.lift _ _ ≫ prod.fst ≫ x true at h'
  simp only [prod.lift_fst_assoc, Category.id_comp] at h'
  exact Bool.false_ne_true (congrFun (Codiscrete.equivFun.symm.injective
    (SSet.yonedaEquiv.symm.injective h')) 0)

end

end DuggerEdgesExample
