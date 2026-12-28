module

import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter5.TruncatedObjects

/-! Put the lifted interval on the prescribed native triangle boundary. -/

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

/-- A specified interval over the two endpoints of the fixed boundary
is realized by a triangle whose exact long-Hom path is the interval. -/
theorem exists_markedTriangle_with_interval {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D)
    {M : SSet.{u}} (h : endpointHom b = M) (ell : (Δ[1] : SSet.{u}) ⟶ M)
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ ell =
      SSet.yonedaEquiv.symm (coherentNerveTriangleEndpoint b 1) ≫ eqToHom h)
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ ell =
      SSet.yonedaEquiv.symm (coherentNerveTriangleEndpoint b 0) ≫ eqToHom h) :
    ∃ T : NerveFillers b,
      ∃ k : ((SSet.yonedaEquiv T.val).obj ⟨ULift.up 0⟩ ⟶[SSet.{u}]
        (SSet.yonedaEquiv T.val).obj ⟨ULift.up 2⟩) = M,
        coherentNerveTrianglePath T.val ≫ eqToHom k = ell := by
  subst M
  simp only [eqToHom_refl, Category.comp_id] at h₀ h₁
  let e : Edge (coherentNerveTriangleEndpoint b 1) (coherentNerveTriangleEndpoint b 0) :=
    Edge.mk (SSet.yonedaEquiv ell)
      ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv h₀).trans (Equiv.apply_symm_apply _ _)))
      ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv h₁).trans (Equiv.apply_symm_apply _ _)))
  obtain ⟨T, hT⟩ := exists_triangle_of_edge b e
  obtain ⟨k, hk⟩ := coherentNerveTriangleEdge_path b T
  rw [hT] at hk
  exact ⟨T, k, hk.symm.trans (Equiv.symm_apply_apply SSet.yonedaEquiv ell)⟩

/-- Use the three literal edges as the boundary on which the lifted
interval is realized. -/
theorem exists_marked_triangle_boundary {A : SSet.{u}} {x y z : A _⦋0⦌}
    (f : Edge x y) (g : Edge y z) (h : Edge x z) :
    ∃ b : (∂Δ[2] : SSet.{u}) ⟶ A,
      boundary.ι (2 : Fin 3) ≫ b = SSet.yonedaEquiv.symm f.edge ∧
      boundary.ι (0 : Fin 3) ≫ b = SSet.yonedaEquiv.symm g.edge ∧
      boundary.ι (1 : Fin 3) ≫ b = SSet.yonedaEquiv.symm h.edge := by
  let F : Fin 3 → ((Δ[1] : SSet.{u}) ⟶ A) :=
    ![SSet.yonedaEquiv.symm g.edge, SSet.yonedaEquiv.symm h.edge, SSet.yonedaEquiv.symm f.edge]
  have compat (i j : Fin 3) (_ _ : True) (hij : i < j) :
      stdSimplex.δ (j.pred (Fin.ne_zero_of_lt hij)) ≫ F i =
        stdSimplex.δ (i.castPred (Fin.ne_last_of_lt hij)) ≫ F j := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def] at hij <;> try omega
    · change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm h.edge
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, g.tgt_eq, h.tgt_eq]
    · change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, g.src_eq, f.tgt_eq]
    · change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm h.edge =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f.edge
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, h.src_eq, f.src_eq]
  have cover : ∀ {n : ℕ} (x : (∂Δ[2] : SSet.{u}) _⦋n⦌),
      ∃ i : Fin 3, True ∧ ¬ ∃ j, (stdSimplex.asOrderHom x.val) j = i := fun x => by
    obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range x.val).1 x.prop
    exact ⟨i, trivial, hi⟩
  let b := subcomplexDescFaces (boundary 2) (fun _ => True) cover F compat
  have face (i : Fin 3) : boundary.ι i ≫ b = F i :=
    subcomplexDescFaces_comp _ _ cover F compat i trivial (boundary.ι i) (boundary.ι_ι i)
  exact ⟨b, face 2, face 0, face 1⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
