module

import HigherToposTheory.Chapter2.EquivalenceCylinderExtension
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.InitialObjects
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# A prescribed cylinder across the boundary of the interval

The source inclusion into the walking isomorphism misses its other vertex.
The boundary cylinder uses the inverse edge to connect the missing vertex
to the image. Its extension preserves the original diagram and cylinder.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open SSet.HomotopyCategory HigherToposTheory
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open LeanFormalizations.Quasicategories (boundaryFirstVertex)
open scoped Simplicial

noncomputable section

local instance : Quasicategory (Δ[0] : SSet.{0}) :=
  (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.of_isIso _⟩

local instance : Quasicategory coherentIso.{0} :=
  inferInstanceAs (Quasicategory (nerve WalkingIso))

private abbrev p : (Δ[0] : SSet.{0}) ⟶ coherentIso := coherentIso.sourceInclusion

private abbrev f₀ : (∂Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

private abbrev g : (Δ[1] : SSet.{0}) ⟶ coherentIso := SSet.const coherentIso.x₁

private abbrev inverseEdge : (Δ[1] : SSet.{0}) ⟶ coherentIso :=
  SSet.yonedaEquiv.symm coherentIso.inv.edge

private abbrev H₀ : (∂Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ coherentIso := snd _ _ ≫ inverseEdge

private theorem boundaryCylinderEdge (v : (∂Δ[1] : SSet.{0}) _⦋0⦌) :
    cylinderEdge H₀ v = coherentIso.inv.edge := by
  rw [cylinderEdge, H₀, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

example :
    ∃ (f : (Δ[1] : SSet.{0}) ⟶ Δ[0]) (H : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ coherentIso),
      IsEquivalenceCylinder H ∧ ι₀ ≫ H = g ∧ ι₁ ≫ H = f ≫ p ∧
      (boundary 1).ι ≫ f = f₀ ∧ ((boundary 1).ι ▷ Δ[1]) ≫ H = H₀ ∧
      cylinderEdge (((boundary 1).ι ▷ Δ[1]) ≫ H) (boundaryFirstVertex 0) =
        coherentIso.inv.edge ∧ ι₀ ≫ H ≠ ι₁ ≫ H := by
  have hp := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences p
    coherentIso.categoricalEquivalence_sourceInclusion
  have hEq : IsEquivalenceCylinder H₀ := by
    apply (isEquivalenceCylinder_iff H₀).2
    intro v
    rw [boundaryCylinderEdge]
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom.invStructInv.ofEq rfl⟩
  have hLower : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (∂Δ[1] : SSet.{0}) ⟶ Δ[1]) =
      f₀ ≫ stdSimplex.δ (1 : Fin 2) := by
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hUpper : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (∂Δ[1] : SSet.{0}) ⟶ Δ[1]) =
      f₀ ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have hSrc : ι₀ ≫ H₀ = (boundary 1).ι ≫ g := by
    rw [H₀, ι₀_snd_assoc, hLower, Category.assoc, coherentIso.inv.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
    simp only [g, SSet.comp_const]
  have hTgt : ι₁ ≫ H₀ = f₀ ≫ p := by
    rw [H₀, ι₁_snd_assoc, hUpper, Category.assoc, coherentIso.inv.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, p, coherentIso.sourceInclusion_eq_const]
  obtain ⟨f, H, hH, hs, ht, hf, hb⟩ :=
    hasEquivalenceCylinderExtension p hp (boundary 1).ι f₀ g H₀ hEq hSrc hTgt
  refine ⟨f, H, hH, hs, ht, hf, hb, by rw [hb, boundaryCylinderEdge], ?_⟩
  rw [hs, ht, p, coherentIso.sourceInclusion_eq_const, SSet.comp_const]
  intro he
  let v : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have h := congrArg (fun k : (Δ[1] : SSet.{0}) ⟶ coherentIso ↦ SSet.yonedaEquiv (v ≫ k)) he
  simp only [g, SSet.comp_const, SSet.yonedaEquiv_const] at h
  exact Bool.false_ne_true
    (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) h.symm)
