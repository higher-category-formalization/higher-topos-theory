module

import HigherToposTheory.Chapter7.CompactCommaPresheafDiagonalTotal
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The pointed diagonal on the original compact comma over the moving site probe has the
actual presheaf factors at both strict index fibers. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (Y U V F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let e : S.op ≅ S := stdSimplex.opIso ⦋1⦌
    let b := e.hom ≫ baseChange
    let s (i : Fin 2) := e.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)
    let t (i : Fin 2) : (Δ[0] : SSet.{1}) ⟶ S.op := SSet.const (s i)
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op),
      ClassifiesLargeCocartesianFibration q χ ∧
      IsPullback (pointedPresheafDiagonalTotalMap q b)
        (pullback.snd pointedSpacesProjection (q ≫ b)) (pullback.snd pointedSpacesProjection b) q ∧
      (∀ i : Fin 2,
        ∃ j : pullback (pullback.snd pointedSpacesProjection (q ≫ b) ≫ q) (t i) ≅
            pullback pointedSpacesProjection (SSet.const (X := (Δ[0] : SSet.{1}))
              (b.app (op ⦋0⦌) (s i))) ⊗ pullback q (t i),
          j.hom ≫ snd _ _ ≫ pullback.fst q (t i) =
            pullback.fst _ (t i) ≫ pullback.snd pointedSpacesProjection (q ≫ b)) ∧
      b.app (op ⦋0⦌) (s 0) ≠ b.app (op ⦋0⦌) (s 1) := by
  intro S e b s t
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  refine ⟨χ, J, q, hq, isPullback_pointedPresheafDiagonalTotalMap q b, ?_, ?_⟩
  · intro i
    exact ⟨pointedPresheafDiagonalFiberIso q b (s i), pointedPresheafDiagonalFiberIso_hom_snd q b (s i)⟩
  · have hv (i : Fin 2) : b.app (op ⦋0⦌) (s i) =
        baseChange.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
      change (e.inv ≫ e.hom ≫ baseChange).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = _
      rw [Iso.inv_hom_id_assoc]
    rw [hv 0, hv 1]
    intro h
    have h' : edgeEndpointPoint baseChange 0 = edgeEndpointPoint baseChange 1 := by
      simp only [edgeEndpointPoint, h]
    rw [HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_zero,
      HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_one] at h'
    have hVU : V = U := by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h'
    have hT := congrArg (fun x : Y _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hVU
    change PEmpty = Fin 1 at hT
    exact (cast hT.symm (0 : Fin 1)).elim
