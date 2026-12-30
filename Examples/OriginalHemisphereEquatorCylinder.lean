module

import HigherToposTheory.Chapter6.OriginalHemisphereEquatorCylinder
import LeanFormalizations.Quasicategories.PointFatJoinAdjunction
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

/-! A degree-one restriction whose entire last-edge cylinder is the identity. -/

open CategoryTheory MonoidalCategory SSet CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial

namespace HigherToposTheory.Examples.OriginalHemisphereEquatorCylinder

noncomputable section

private abbrev cone : SSet.{0} ⥤ SSet.{0} := pointFatJoinUnderLeft ⋙ Under.forget _

private def base : 𝟭 SSet.{0} ⟶ cone where
  app X := leftCylinderEndpoint 1 X ≫ pointFatJoinCylinder X
  naturality X Y f := by
    change f ≫ leftCylinderEndpoint 1 Y ≫ pointFatJoinCylinder Y =
      (leftCylinderEndpoint 1 X ≫ pointFatJoinCylinder X) ≫ pointFatJoinMap f
    rw [Category.assoc, pointFatJoinMap_onCylinder, ← Category.assoc, ← Category.assoc]
    congr 1

local notation "I" => Δ[1]
local notation "E" => (∂Δ[1] : SSet)
local notation "L" => simplicialJoin Δ[0] E
local notation "S" => (∂Δ[2] : SSet)
local notation "T" => coherentIso
local notation "b" => (boundary.ι 0 : Δ[0] ⟶ E)
local notation "k" => simplicialJoinInr Δ[0] E

/-- The marked edge is a retract of the restricted cylinder, and the two endpoint
restrictions of *each* coordinate are distinct. -/
theorem degreeOne_restrictedCylinder :
    let H := cone.map (snd L I) ▷ T
    let G := cone.map (stdSimplex.isTerminalObj₀.from S ≫ stdSimplex.δ (0 : Fin 2)) ▷ T
    let A := (cone.map (k ▷ I) ▷ T) ≫ H
    let B := (cone.map (boundary.ι 0 : I ⟶ S) ▷ T) ≫ G
    (cone.map (boundary 1).ι ▷ T) ≫ B = (cone.map (SSet.ι₁ : E ⟶ E ⊗ I) ▷ T) ≫ A ∧
    (cone.map (lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I) ≫ (b ▷ I)) ▷ T) ≫ A = 𝟙 _ ∧
    lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ A ≠ lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ A ∧
    lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ B ≠ lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ B := by
  intro H G A B
  have hbase {X : SSet.{0}} (f : X ⟶ I) :
      (base.app X ▷ T) ≫ (cone.map f ▷ T) = (f ▷ T) ≫ (base.app I ▷ T) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← base.naturality f]
    rfl
  have h := restrictHemisphereCylinder cone 0 base b H G (𝟙 _) (base.app I ▷ T)
    (by
      dsimp only [H, G]
      rw [← comp_whiskerRight, ← comp_whiskerRight, ← cone.map_comp, ← cone.map_comp,
        SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const])
    (by
      dsimp only [H]
      rw [← comp_whiskerRight, ← cone.map_comp, Category.assoc, whiskerRight_snd,
        lift_snd, cone.map_id, id_whiskerRight]) (hbase _) (hbase _)
  have moving {X : SSet.{0}} (p : cone.obj X ⊗ T ⟶ cone.obj I ⊗ T)
      (hp : p ≫ snd _ _ = snd _ _) :
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ p ≠ lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ p := by
    intro he
    have hv := congrArg (fun f ↦ pointFatJoinPoint X ≫ f ≫ snd (cone.obj I) T) he
    rw [Category.assoc, Category.assoc, hp, lift_snd, lift_snd, SSet.comp_const,
      SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_zero] at hv
    have hn := congrArg ComposableArrows.left (SSet.yonedaEquiv.symm.injective hv)
    change WalkingIso.zero.{0} = WalkingIso.one at hn
    cases hn
  refine ⟨h.1, h.2.1, moving A ?_, moving B ?_⟩
  · simp only [A, H, Category.assoc, whiskerRight_snd]
  · simp only [B, G, Category.assoc, whiskerRight_snd]

end

end HigherToposTheory.Examples.OriginalHemisphereEquatorCylinder
