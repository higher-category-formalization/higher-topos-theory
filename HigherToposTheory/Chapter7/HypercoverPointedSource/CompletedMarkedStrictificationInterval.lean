module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompletedMarkedFiberLifting
import HigherToposTheory.Chapter1.EnrichedDiagramFree

/-! Lift the specified long-Hom interval fixing its composite endpoint,
then read the other vertex as a literal strict map over the original mark. -/

open CategoryTheory Limits SSet CartesianMonoidalCategory
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex CoherentHypercoverIndex StrictLocalLifting
attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 230000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {a b c : Index (ObjectClass.split J X)}

private def fiberPoint (a b : Index (ObjectClass.split J X)) : (a ⟶ b) ≃ ((Δ[0] : SSet.{u}) ⟶ fiber a b) :=
  (eHomEquiv SSet.{u} (C := KanIndex (ObjectClass.split J X)) (X := complete a) (Y := complete b)).trans
    (Iso.homCongr (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).symm (Iso.refl _))

private theorem fiberPoint_postcomp (g : a ⟶ b) (m : b ⟶ c) :
    fiberPoint a b g ≫ markFiber a m = fiberPoint a c (g ≫ m) := by
  unfold fiberPoint
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  rw [Category.assoc, eHomEquiv_comp_eHomWhiskerLeft]

private theorem fiberPoint_precomp (r : a ⟶ b) (g : b ⟶ c) :
    fiberPoint b c g ≫ restrictFiber r c = fiberPoint a c (r ≫ g) := by
  unfold fiberPoint
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  rw [Category.assoc, eHomEquiv_comp_eHomWhiskerRight]

/-- After one original acyclic refinement the prescribed interval lifts
with a literal strict composite at its direct end. -/
theorem exists_completedMarkedFiber_interval (p : a ⟶ c) (m : b ⟶ c)
    (hm : StrictLocalAcyclic J m.hom.left) (g : a ⟶ b)
    (γ : (Δ[1] : SSet.{u}) ⟶ fiber a c)
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ γ = fiberPoint a c p)
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ γ = fiberPoint a c (g ≫ m)) :
    ∃ (w : Index (ObjectClass.split J X)) (r : w ⟶ a) (k : w ⟶ b) (ell : (Δ[1] : SSet.{u}) ⟶ fiber w b),
      StrictLocalAcyclic J r.hom.left ∧ k ≫ m = r ≫ p ∧
      stdSimplex.δ (1 : Fin 2) ≫ ell = fiberPoint w b k ∧
      stdSimplex.δ (0 : Fin 2) ≫ ell = fiberPoint w b (r ≫ g) ∧
      ell ≫ markFiber w m = γ ≫ restrictFiber r c := by
  obtain ⟨w, r, ell, hr, hEnd, hProjection⟩ :=
    exists_completedMarkedFiber_lift m hm (stdSimplex.δ (0 : Fin 2)) (fiberPoint a b g) γ
      ((fiberPoint_postcomp g m).trans h₁.symm)
  let k := (fiberPoint w b).symm (stdSimplex.δ (1 : Fin 2) ≫ ell)
  have hStart : stdSimplex.δ (1 : Fin 2) ≫ ell = fiberPoint w b k :=
    ((fiberPoint w b).apply_symm_apply _).symm
  refine ⟨w, r, k, ell, hr, (fiberPoint w c).injective ?_, hStart,
    hEnd.trans (fiberPoint_precomp r g), hProjection⟩
  calc
    _ = (stdSimplex.δ (1 : Fin 2) ≫ ell) ≫ markFiber w m :=
      (fiberPoint_postcomp k m).symm.trans (congrArg (· ≫ markFiber w m) hStart.symm)
    _ = (stdSimplex.δ (1 : Fin 2) ≫ γ) ≫ restrictFiber r c := by
      rw [Category.assoc, hProjection, Category.assoc]
    _ = _ := (congrArg (· ≫ restrictFiber r c) h₀).trans (fiberPoint_precomp r p)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
