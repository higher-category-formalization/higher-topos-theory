module

import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianConeLift
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter3.CartesianExponentials

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem diagramPoint_comp_ihom {K C X : SSet.{u}} (f : K ⟶ C) (g : C ⟶ X) :
    functionSpaceDiagramPoint f ≫ (ihom K).map g = functionSpaceDiagramPoint (f ≫ g) := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurryPoint, uncurryPoint, Category.assoc]

private theorem exists_pointCylinder_of_diagramEquivalence
    {K X : SSet.{u}} [X.Quasicategory] (H : K ⊗ Δ[1] ⟶ X) (hH : IsEquivalenceCylinder H) :
    ∃ E : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj X, IsEquivalenceCylinder E ∧
      SSet.ι₀ ≫ E = functionSpaceDiagramPoint (SSet.ι₀ ≫ H) ∧
      SSet.ι₁ ≫ E = functionSpaceDiagramPoint (SSet.ι₁ ≫ H) := by
  let F := (ihom K).obj X
  let E := snd (Δ[0] : SSet.{u}) Δ[1] ≫ curry H
  let : F.Quasicategory := functorSimplicialSet_quasicategory K X
  refine ⟨E, (isEquivalenceCylinder_iff E).2 (fun t ↦ ?_), ?_, ?_⟩
  · have h : cylinderEdge E t = SSet.yonedaEquiv (curry H) := by
      rw [cylinderEdge]
      change SSet.yonedaEquiv ((lift (SSet.const t) (𝟙 Δ[1]) ≫ snd _ _) ≫ curry H) = _
      rw [lift_snd, Category.id_comp]
    rw [h]
    exact hH
  · dsimp only [E]
    rw [← Category.assoc, SSet.ι₀_snd]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have he := uncurry_functionSpaceDiagramPoint (SSet.ι₀ ≫ H) (Δ[0] : SSet.{u})
    rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _
      from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at he
    rw [he, ← Category.assoc]
    congr 1
  · dsimp only [E]
    rw [← Category.assoc, SSet.ι₁_snd]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have he := uncurry_functionSpaceDiagramPoint (SSet.ι₁ ≫ H) (Δ[0] : SSet.{u})
    rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _
      from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at he
    rw [he, ← Category.assoc]
    congr 1

/-- The specified reflector supplies the actual counit equivalence from the
reflected diagram to the originally supplied diagram. -/
private theorem exists_pointCylinder_of_localizationCounit
    {K C X : SSet.{u}} [C.Quasicategory] [X.Quasicategory] {L : C ⟶ X} {G : X ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (f : K ⟶ X) :
    ∃ E : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj X, IsEquivalenceCylinder E ∧
      SSet.ι₀ ≫ E = functionSpaceDiagramPoint (f ≫ G ≫ L) ∧ SSet.ι₁ ≫ E = functionSpaceDiagramPoint f := by
  let : X.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  let D := (f ▷ (Δ[1] : SSet.{u})) ≫ η.opCounit.h
  have hEquiv : IsEquivalenceCylinder D := η.isEquivalenceCylinder_whisker_opCounit hη hG f
  obtain ⟨E, hE, h₀, h₁⟩ := exists_pointCylinder_of_diagramEquivalence D hEquiv
  have hD₀ : SSet.ι₀ ≫ D = f ≫ G ≫ L := by
    dsimp only [D]
    rw [SSet.ι₀_comp_assoc, η.opCounit.h₀]
  have hD₁ : SSet.ι₁ ≫ D = f := by
    dsimp only [D]
    rw [SSet.ι₁_comp_assoc, η.opCounit.h₁, Category.comp_id]
  exact ⟨E, hE, hD₀ ▸ h₀, hD₁ ▸ h₁⟩

end
end HigherToposTheory.RelativeCompactCartesianPushout
