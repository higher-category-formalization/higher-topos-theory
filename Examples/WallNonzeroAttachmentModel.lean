module

import HigherToposTheory.Chapter5.WallNonzeroAttachmentModel
import Mathlib.RingTheory.Finiteness.Basic

/-!
The cone of doubling on `ℤ[1]` has a nonzero differential in degree two and
vanishes from degree three. Transporting the attachment from the cylinder of
`ℤ[1]` preserves this differential and kills the extra old-stage cylinder summand.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.Examples.WallNonzeroAttachmentModel

noncomputable section

private abbrev Z := ModuleCat.of ℤ ℤ

private def K : ChainComplex (ModuleCat ℤ) ℕ :=
  (single (ModuleCat ℤ) (ComplexShape.down ℕ) 1).obj Z

private def doubling : K ⟶ K := (2 : ℤ) • 𝟙 K

private def termIso : K.X 1 ≅ Z := singleObjXSelf (ComplexShape.down ℕ) 1 Z

private theorem termZero (n : ℕ) (hn : n ≠ 1) : Subsingleton (K.X n) :=
  ModuleCat.subsingleton_of_isZero (isZero_single_obj_X _ 1 Z n hn)

private theorem terms (n : ℕ) : Module.Finite ℤ (K.X n) ∧ Module.Free ℤ (K.X n) := by
  by_cases hn : n = 1
  · subst n
    exact ⟨Module.Finite.equiv termIso.toLinearEquiv.symm,
      Module.Free.of_equiv termIso.toLinearEquiv.symm⟩
  · let := termZero n hn
    exact ⟨inferInstance, inferInstance⟩

/-- The last possible differential of the finite free cone can be nonzero. -/
theorem doublingConeThroughTwo :
    (∀ n, Module.Finite ℤ ((homotopyCofiber doubling).X n)) ∧
    (∀ n, Module.Free ℤ ((homotopyCofiber doubling).X n)) ∧
    (∀ n ≥ 3, Subsingleton ((homotopyCofiber doubling).X n)) ∧
    (homotopyCofiber doubling).d 2 1 ≠ 0 := by
  obtain ⟨hFin, hFree, hBound⟩ := homotopyCofiber_single_finiteFreeTerms doubling
    (fun n => (terms n).1) (fun n => (terms n).2) (fun n hn => termZero n (by omega))
  refine ⟨hFin, hFree, hBound, ?_⟩
  have hcomp : homotopyCofiber.inlX doubling 1 2 rfl ≫ (homotopyCofiber doubling).d 2 1 ≫
      homotopyCofiber.sndX doubling 1 = doubling.f 1 := by
    rw [homotopyCofiber_d, homotopyCofiber.d_sndX doubling 2 1 rfl]
    rw [Preadditive.comp_add, homotopyCofiber.inlX_fstX_assoc doubling 1 2 rfl,
      homotopyCofiber.inlX_sndX_assoc doubling 1 2 rfl, zero_comp, add_zero]
  intro hzero
  rw [hzero, zero_comp, comp_zero, doubling, zsmul_f_apply, id_f] at hcomp
  have h := congrArg (fun a => termIso.inv ≫ a ≫ termIso.hom) hcomp
  rw [zero_comp, comp_zero, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
    Iso.inv_hom_id] at h
  have h' := congrArg (fun a : Z ⟶ Z => a 1) h
  change (0 : ℤ) = 2 at h'
  exact (by decide : (0 : ℤ) ≠ 2) h'

private def attaching : K ⟶ K.cylinder := doubling ≫ cylinder.ι₀ K

private def oldModel : HomotopyEquiv K.cylinder K :=
  cylinder.homotopyEquiv K (fun n => ⟨n + 1, rfl⟩)

private theorem attaching_comp_oldModel : attaching ≫ oldModel.hom = doubling := by
  change (doubling ≫ cylinder.ι₀ K) ≫ cylinder.π K = _
  rw [Category.assoc, cylinder.ι₀_π, Category.comp_id]

private theorem step : (ComplexShape.down ℕ).Rel 2 1 := rfl

private def cylinderCell : K.X 1 ⟶ (homotopyCofiber attaching).X 2 :=
  cylinder.inlX K 1 2 step ≫ homotopyCofiber.inrX attaching 2

private theorem cylinderCell_ne_zero : cylinderCell ≠ 0 := by
  intro h
  let φ : K ⟶ K ⊞ K := biprod.lift (𝟙 K) (-𝟙 K)
  have hId : 𝟙 (K.X 1) = 0 := by
    have h' := congrArg (fun a =>
      a ≫ homotopyCofiber.sndX attaching 2 ≫ homotopyCofiber.fstX φ 2 1 step) h
    change (homotopyCofiber.inlX φ 1 2 step ≫ homotopyCofiber.inrX attaching 2) ≫
      homotopyCofiber.sndX attaching 2 ≫ homotopyCofiber.fstX φ 2 1 step = _ at h'
    simpa only [Category.assoc, homotopyCofiber.inrX_sndX_assoc,
      homotopyCofiber.inlX_fstX φ 1 2 step, zero_comp] using h'
  have hZ := congrArg (fun a => termIso.inv ≫ a ≫ termIso.hom) hId
  simp only [Category.id_comp, Iso.inv_hom_id, zero_comp, comp_zero] at hZ
  have hz := congrArg (fun a : Z ⟶ Z => a 1) hZ
  change (1 : ℤ) = 0 at hz
  exact one_ne_zero hz

/-- The comparison preserves the old-stage map, kills a nonzero cylinder summand in
degree two, and leaves a nonzero differential in that degree. -/
theorem doublingAttachmentModel :
    let Q := homotopyCofiber (attaching ≫ oldModel.hom)
    ∃ E : HomotopyEquiv (homotopyCofiber attaching) Q,
      homotopyCofiber.inr attaching ≫ E.hom =
        oldModel.hom ≫ homotopyCofiber.inr (attaching ≫ oldModel.hom) ∧
      (∀ n ≥ 3, Subsingleton (Q.X n)) ∧
      Q.d 2 1 ≠ 0 ∧ cylinderCell ≠ 0 ∧ cylinderCell ≫ E.hom.f 2 = 0 := by
  obtain ⟨E, _, hcomm, _, _, hBound⟩ := exists_wallAttachment_finiteFreeModel
    (F := Z) (m := 1) attaching (homotopyCofiber.inr attaching) (Iso.refl _)
    (Category.comp_id _) oldModel (fun n => (terms n).1) (fun n => (terms n).2)
    (fun n hn => termZero n (by omega))
  refine ⟨E, hcomm, hBound, ?_, cylinderCell_ne_zero, ?_⟩
  · rw [attaching_comp_oldModel]
    exact doublingConeThroughTwo.2.2.2
  · have h := congrArg (fun a => a.f 2) hcomm
    simp only [comp_f, homotopyCofiber.inr_f] at h
    change (cylinder.inlX K 1 2 step ≫ homotopyCofiber.inrX attaching 2) ≫ E.hom.f 2 = 0
    rw [Category.assoc, h, ← Category.assoc]
    change (cylinder.inlX K 1 2 step ≫ (cylinder.π K).f 2) ≫ _ = 0
    rw [cylinder.inlX_π, zero_comp]

end

end HigherToposTheory.Examples.WallNonzeroAttachmentModel
