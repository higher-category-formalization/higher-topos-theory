module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutFromSmallSpan
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutReduction
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSquare
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.FixedRankReassembly
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SpanConeToPushout
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

local notation "P" => (Δ[0] : SSet)
local notation "S" => SpanShape
local notation "Cone(" K ")" => HigherToposTheory.simplicialJoin K P
local notation "baseι(" K ")" => HigherToposTheory.simplicialJoinInl K P
local notation "apexι(" K ")" => HigherToposTheory.simplicialJoinInr K P

set_option backward.isDefEq.respectTransparency false

private theorem small_spanShape : FunctorToTypes.Small.{w} (SpanShape.{u}) := by
  intro n
  let : Finite ((Δ[2] : SSet.{u}).obj n) := inferInstance
  let : Finite ((SpanShape.{u}).obj n) := Finite.of_injective _ Subtype.val_injective
  exact small_of_injective (Finite.equivFin _).injective

private theorem isKappaSmall_spanShape {τ : Cardinal.{v}} (hτ : τ.IsRegular) :
    LeanFormalizations.Quasicategories.IsKappaSmall (SpanShape.{u}) τ :=
  HasCardinalLT.of_le ((isKappaSmall_aleph0_iff (SpanShape.{u})).2 inferInstance) hτ.aleph0_le

private theorem squareVertex_surjective (q : Square.{u} _⦋0⦌) :
    ∃ i j : Fin 2, squareVertex i j = q := by
  refine ⟨stdSimplex.obj₀Equiv q.1, stdSimplex.obj₀Equiv q.2, ?_⟩
  show ((iv (stdSimplex.obj₀Equiv q.1), iv (stdSimplex.obj₀Equiv q.2)) : Square.{u} _⦋0⦌) = q
  exact Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)

private theorem spanInclusion_ne_tip (s : (SpanShape.{u}) _⦋0⦌) :
    (baseι(S) ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) s ≠ squareVertex 1 1 := by
  intro h
  have h₀ : (SSet.const s : P ⟶ S) ≫ baseι(S) ≫ horn20RightConeIsoSquare.hom =
      squarePoint 1 1 := by
    apply SSet.yonedaEquiv.injective
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have h₁ := congrArg (fun f ↦ f ≫ horn20RightConeIsoSquare.inv) h₀
  change ((SSet.const s : P ⟶ S) ≫ baseι(S) ≫ horn20RightConeIsoSquare.hom) ≫
    horn20RightConeIsoSquare.inv = _ at h₁
  rw [← squarePoint_apex, Category.assoc, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Category.comp_id] at h₁
  let c := simplicialJoinColor S P
  have h₂ := congrArg (fun f ↦ f ≫ c) h₁
  change ((SSet.const s : P ⟶ S) ≫ baseι(S)) ≫ c = apexι(S) ≫ c at h₂
  rw [Category.assoc, show baseι(S) ≫ c = stdSimplex.isTerminalObj₀.from S ≫
      stdSimplex.δ (1 : Fin 2) from simplicialJoinInl_color S P,
    show apexι(S) ≫ c = stdSimplex.isTerminalObj₀.from P ≫
      stdSimplex.δ (0 : Fin 2) from simplicialJoinInr_color S P,
    ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      ((SSet.const s : P ⟶ S) ≫ stdSimplex.isTerminalObj₀.from S) (𝟙 P),
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from P) (𝟙 P),
    Category.id_comp, Category.id_comp] at h₂
  have h₃ := congrArg (fun f : P ⟶ (Δ[1] : SSet.{u}) ↦
    stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) h₂
  change (0 : Fin 2) = 1 at h₃
  exact (by decide : (0 : Fin 2) ≠ 1) h₃

private theorem compactPushoutClosed_of_compactSmallColimitsClosed
    {X : SSet.{u}} {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (hClose : CompactSmallColimitsClosed.{u,v,w} X τ) : CompactPushoutClosed.{u,v,w} X τ := by
  intro σ hσ h00 h10 h01
  let : FunctorToTypes.Small.{w} (SpanShape.{u}) := small_spanShape
  have h : IsKappaCompactObject.{u,v,w} τ
      (SSet.yonedaEquiv (apexι(S) ≫ horn20RightConeIsoSquare.hom ≫ σ)) := by
    apply @hClose (SpanShape.{u}) small_spanShape (isKappaSmall_spanShape hτ) (horn20RightConeIsoSquare.hom ≫ σ) hσ
    intro s
    let q := (baseι(S) ≫ horn20RightConeIsoSquare.hom).app (op ⦋0⦌) s
    obtain ⟨i,j,hq⟩ := squareVertex_surjective q
    have hn : squareVertex i j ≠ squareVertex 1 1 := hq.symm ▸ spanInclusion_ne_tip s
    change IsKappaCompactObject.{u,v,w} τ (σ.app (op ⦋0⦌) q)
    rw [← hq, ← corner_eq_eval]
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact False.elim (hn rfl)
  rw [← Category.assoc, squarePoint_apex] at h
  exact h

end
end HigherToposTheory.RelativeCompactCartesianPushout
