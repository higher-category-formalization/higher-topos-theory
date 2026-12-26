module

import all HigherToposTheory.Chapter5.WallNonzeroAttachmentChainCone
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
The short exact sequence with middle complex `ℤ ⟶ ℤ` and differential multiplication by
two is given independently of a cone. The projectively chosen lift recovers this nonzero
boundary and the cone isomorphism sends its new generator to the middle complex's generator.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject
open HigherToposTheory.WallStalkAttachment

namespace HigherToposTheory.Examples.WallNonzeroAttachmentChainCone

noncomputable section

private abbrev Z := ModuleCat.of ℤ ℤ

private def double : Z ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private abbrev terms : ℕ → ModuleCat ℤ
  | 0 => Z
  | 1 => Z
  | _ + 2 => 0

private def differential : ∀ n, terms (n + 1) ⟶ terms n
  | 0 => double
  | _ + 1 => 0

private abbrev middle : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of terms differential (fun n => by cases n <;> simp [differential])

private def inclusion : stalk Z 0 ⟶ middle :=
  mkHomFromSingle (𝟙 Z : Z ⟶ middle.X 0) (fun n hn => by
    have : n + 1 = 0 := hn
    omega)

private def projection : middle ⟶ stalk Z 1 :=
  mkHomToSingle (𝟙 Z : middle.X 1 ⟶ Z) (fun i hi => by
    have : i = 2 := hi.symm
    subst i
    rw [show middle.d (1 + 1) 1 = 0 from ChainComplex.of_d terms differential 1]
    exact zero_comp)

private def seq : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk inclusion projection (by
    apply Hom.ext
    funext n
    by_cases hn : n = 0
    · subst n
      apply (isZero_single_obj_X (ComplexShape.down ℕ) 1 Z 0 (by decide)).eq_of_tgt
    · apply (isZero_single_obj_X (ComplexShape.down ℕ) 0 Z n hn).eq_of_src)

private abbrev stalkComponent (n : ℕ) : (stalk Z n).X n ≅ Z :=
  singleObjXSelf (ComplexShape.down ℕ) n Z

private theorem inclusion_f_zero : inclusion.f 0 = (stalkComponent 0).hom := by
  simp [inclusion, stalkComponent]

private theorem projection_f_one : projection.f 1 = (stalkComponent 1).inv := by
  simp [projection, stalkComponent]

private theorem seq_shortExact : seq.ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  let Q := seq.map (eval (ModuleCat ℤ) (ComplexShape.down ℕ) n)
  change Q.ShortExact
  apply ShortComplex.Splitting.shortExact
  rcases n with _ | _ | n
  · have hg : projection.f 0 = 0 :=
      (isZero_single_obj_X (ComplexShape.down ℕ) 1 Z 0 (by decide)).eq_of_tgt _ _
    refine { r := (stalkComponent 0).inv, s := 0, f_r := ?_, s_g := ?_, id := ?_ }
    · change inclusion.f 0 ≫ _ = _
      rw [inclusion_f_zero]
      exact (stalkComponent 0).hom_inv_id
    · apply (isZero_single_obj_X (ComplexShape.down ℕ) 1 Z 0 (by decide)).eq_of_src
    · change (stalkComponent 0).inv ≫ inclusion.f 0 +
        projection.f 0 ≫ (0 : (stalk Z 1).X 0 ⟶ middle.X 0) = 𝟙 (middle.X 0)
      rw [inclusion_f_zero, hg, zero_comp, add_zero]
      exact (stalkComponent 0).inv_hom_id
  · refine { r := 0, s := (stalkComponent 1).hom, f_r := ?_, s_g := ?_, id := ?_ }
    · apply (isZero_single_obj_X (ComplexShape.down ℕ) 0 Z 1 (by decide)).eq_of_src
    · change _ ≫ projection.f 1 = _
      rw [projection_f_one]
      exact (stalkComponent 1).hom_inv_id
    · change (0 : middle.X 1 ⟶ (stalk Z 0).X 1) ≫ inclusion.f 1 +
        projection.f 1 ≫ (stalkComponent 1).hom = 𝟙 (middle.X 1)
      rw [zero_comp, zero_add, projection_f_one]
      exact (stalkComponent 1).inv_hom_id
  · refine { r := 0, s := 0, f_r := ?_, s_g := ?_, id := ?_ }
    · apply (isZero_single_obj_X (ComplexShape.down ℕ) 0 Z (n + 2) (by omega)).eq_of_src
    · apply (isZero_single_obj_X (ComplexShape.down ℕ) 1 Z (n + 2) (by omega)).eq_of_src
    · have hQ : IsZero Q.X₂ := isZero_zero (ModuleCat ℤ)
      exact hQ.eq_of_src _ _

private abbrev quotientIdentification : seq.X₃ ≅ stalk Z 1 := Iso.refl _

private def lift : Z ⟶ middle.X 1 := sectionHom seq_shortExact quotientIdentification

private theorem lift_eq_id : lift = 𝟙 Z := by
  have hg : IsIso (seq.g.f 1) := by
    change IsIso (projection.f 1)
    rw [projection_f_one]
    exact (stalkComponent 1).isIso_inv
  apply (cancel_mono (seq.g.f 1)).mp
  rw [lift, sectionHom_comp_g]
  change (quotientObjIso quotientIdentification).hom = 𝟙 Z ≫ projection.f 1
  simp [quotientObjIso, projection_f_one, stalkComponent]
  exact Category.comp_id _

private abbrev attaching : stalk Z 0 ⟶ seq.X₁ := boundary seq_shortExact quotientIdentification lift

private theorem doubling_ne_zero : double ≠ 0 := by
  intro h
  have h' := congrArg (fun f : Z ⟶ Z => f 1) h
  change (2 : ℤ) • (1 : ℤ) = 0 at h'
  exact (by decide : (2 : ℤ) • (1 : ℤ) ≠ 0) h'

/-- The chosen section recovers multiplication by two, including on the actual cone summand. -/
theorem doublingAttachment :
    ∃ E : homotopyCofiber attaching ≅ middle,
      homotopyCofiber.inr attaching ≫ E.hom = seq.f ∧
      attaching.f 0 ≠ 0 ∧
      homotopyCofiber.inlX attaching 0 1 (by rfl) ≫ E.hom.f 1 ≫ middle.d 1 0 =
        (stalkComponent 0).hom ≫ double := by
  let hs := sectionHom_comp_g seq_shortExact quotientIdentification
  have hd : middle.d 1 0 = double := ChainComplex.of_d terms differential 0
  refine ⟨coneIso seq_shortExact quotientIdentification lift hs,
    inr_coneIso_hom seq_shortExact quotientIdentification lift hs, ?_, ?_⟩
  · intro h
    have h' := boundary_f_comp_inclusion seq_shortExact quotientIdentification lift
    change attaching.f 0 ≫ seq.f.f 0 = (stalkComponent 0).hom ≫ lift ≫ middle.d 1 0 at h'
    rw [h, zero_comp, hd, lift_eq_id, Category.id_comp] at h'
    change (0 : (stalk Z 0).X 0 ⟶ Z) = (stalkComponent 0).hom ≫ double at h'
    apply doubling_ne_zero
    apply (cancel_epi (stalkComponent 0).hom).mp
    rw [comp_zero]
    exact h'.symm
  · have hl := inlX_coneIso_hom_f seq_shortExact quotientIdentification lift hs
    rw [← Category.assoc]
    calc
      _ = ((stalkComponent 0).hom ≫ lift) ≫ middle.d 1 0 :=
        congrArg (fun f : (stalk Z 0).X 0 ⟶ middle.X 1 => f ≫ middle.d 1 0) hl
      _ = _ := by rw [Category.assoc, hd, lift_eq_id, Category.id_comp]

end

end HigherToposTheory.Examples.WallNonzeroAttachmentChainCone
