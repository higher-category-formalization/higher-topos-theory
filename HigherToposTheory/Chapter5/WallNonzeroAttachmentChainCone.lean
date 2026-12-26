module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# The chain cone of an attaching boundary

For the cell attachment in Wall's finiteness argument (HTT Remark 5.4.1.6), consider a
short exact sequence of natural-index chain complexes whose quotient is a stalk in
degree `m + 1`. Projectivity supplies a lift of the stalk object in that degree.
Its differential lies in the old complex and defines the attaching map from the
stalk in degree `m`.

The construction works in an abelian category, in particular for modules over
any ring. The boundary also works with a specified lift.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.WallStalkAttachment

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The stalk with value `F` in degree `n`. -/
abbrev stalk (F : C) (n : ℕ) : ChainComplex C ℕ :=
  (single C (ComplexShape.down ℕ) n).obj F

variable {S : ShortComplex (ChainComplex C ℕ)} {F : C} {m : ℕ}
  (hS : S.ShortExact) (e : S.X₃ ≅ stalk F (m + 1))

include hS in
private theorem degreewise (n : ℕ) :
    (S.map (eval C (ComplexShape.down ℕ) n)).ShortExact :=
  (shortExact_iff_degreewise_shortExact S).mp hS n

/-- The identification of the cell object with the quotient in its occupied degree. -/
def quotientObjIso : F ≅ S.X₃.X (m + 1) :=
  (singleObjXSelf (ComplexShape.down ℕ) (m + 1) F).symm ≪≫ (Hom.isoApp e (m + 1)).symm

/-- A lift of the cell object to the middle complex, chosen by projectivity. -/
def sectionHom [Projective F] : F ⟶ S.X₂.X (m + 1) :=
  have : Epi (S.g.f (m + 1)) := (degreewise hS (m + 1)).epi_g
  Projective.factorThru (quotientObjIso e).hom (S.g.f (m + 1))

@[reassoc (attr := simp)]
theorem sectionHom_comp_g [Projective F] :
    sectionHom hS e ≫ S.g.f (m + 1) = (quotientObjIso e).hom := by
  have : Epi (S.g.f (m + 1)) := (degreewise hS (m + 1)).epi_g
  exact Projective.factorThru_comp _ _

include e in
private theorem isZero_quotient (n : ℕ) (hn : n ≠ m + 1) : IsZero (S.X₃.X n) :=
  (isZero_single_obj_X (ComplexShape.down ℕ) (m + 1) F n hn).of_iso (Hom.isoApp e n)

variable (s : F ⟶ S.X₂.X (m + 1))

private def boundaryHom : F ⟶ S.X₁.X m :=
  have : Mono (S.map (eval C (ComplexShape.down ℕ) m)).f := (degreewise hS m).mono_f
  (degreewise hS m).exact.lift (s ≫ S.X₂.d (m + 1) m)
    ((isZero_quotient e m (by omega)).eq_of_tgt _ _)

@[reassoc]
private theorem boundaryHom_comp_f :
    boundaryHom hS e s ≫ S.f.f m = s ≫ S.X₂.d (m + 1) m := by
  have : Mono (S.map (eval C (ComplexShape.down ℕ) m)).f := (degreewise hS m).mono_f
  exact (degreewise hS m).exact.lift_f _ _

/-- The chain map whose component in degree `m` is the actual differential of the lift,
factored through the old stage. -/
def boundary : stalk F m ⟶ S.X₁ :=
  mkHomFromSingle (boundaryHom hS e s) (fun n _ ↦ by
    have : Mono (S.f.f n) := (degreewise hS n).mono_f
    apply (cancel_mono (S.f.f n)).mp
    rw [Category.assoc, ← S.f.comm, boundaryHom_comp_f_assoc,
      HomologicalComplex.d_comp_d, comp_zero, zero_comp])

/-- Applying the old-stage inclusion to the attaching boundary gives the differential
of the supplied lift, using the canonical identification of the stalk component. -/
@[reassoc]
theorem boundary_f_comp_inclusion :
    (boundary hS e s).f m ≫ S.f.f m =
      (singleObjXSelf (ComplexShape.down ℕ) m F).hom ≫ s ≫ S.X₂.d (m + 1) m := by
  rw [boundary, mkHomFromSingle_f, Category.assoc, boundaryHom_comp_f]

private def liftComponents (i j : ℕ) : (stalk F m).X i ⟶ S.X₂.X j :=
  if h : i = m ∧ j = m + 1 then
    eqToHom (congrArg (stalk F m).X h.1) ≫
      (singleObjXSelf (ComplexShape.down ℕ) m F).hom ≫ s ≫ eqToHom (congrArg S.X₂.X h.2.symm)
  else 0

private def liftHomotopy : Homotopy (boundary hS e s ≫ S.f) 0 where
  hom := liftComponents s
  zero i j hij := by
    unfold liftComponents
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact (hij rfl).elim
    · rfl
  comm i := by
    by_cases hi : i = m
    · subst i
      rw [comp_f, boundary_f_comp_inclusion, prevD_eq _ (show (ComplexShape.down ℕ).Rel
        (m + 1) m from rfl)]
      simp [dNext, single_obj_d, liftComponents]
    · apply (isZero_single_obj_X (ComplexShape.down ℕ) m F i hi).eq_of_src

open homotopyCofiber in
private def coneComparison : homotopyCofiber (boundary hS e s) ⟶ S.X₂ :=
  desc (boundary hS e s) S.f (liftHomotopy hS e s)

private theorem down_step (n : ℕ) : (ComplexShape.down ℕ).Rel (n + 1) n := rfl

open homotopyCofiber in
private theorem isIso_coneComparison_f (hs : s ≫ S.g.f (m + 1) = (quotientObjIso e).hom)
    (n : ℕ) : IsIso ((coneComparison hS e s).f n) := by
  let b := boundary hS e s
  by_cases hn : n = m + 1
  · subst n
    let Q := S.map (eval C (ComplexShape.down ℕ) (m + 1))
    let split : Q.Splitting :=
      ShortComplex.Splitting.ofExactOfSection Q (degreewise hS (m + 1)).exact
        ((quotientObjIso e).inv ≫ s) (by
          change ((quotientObjIso e).inv ≫ s) ≫ S.g.f (m + 1) = 𝟙 _
          rw [Category.assoc, hs, Iso.inv_hom_id]) (degreewise hS (m + 1)).mono_f
    let cellIso := singleObjXSelf (ComplexShape.down ℕ) m F ≪≫ quotientObjIso e
    let E := XIsoBiprod b (m + 1) m (down_step m) ≪≫ biprod.braiding' _ _ ≪≫
      biprod.mapIso (Iso.refl _) cellIso ≪≫ split.isoBinaryBiproduct.symm
    have hE : (coneComparison hS e s).f (m + 1) = E.hom := by
      apply ext_from_X b m (m + 1) (down_step m)
      · rw [coneComparison, inlX_desc_f]
        simp [liftHomotopy, liftComponents, E, biprod.braiding', cellIso, split,
          ShortComplex.Splitting.ofExactOfSection]
      · change inrX b (m + 1) ≫ (desc b S.f (liftHomotopy hS e s)).f (m + 1) = _
        rw [inrX_desc_f]
        simp [E, biprod.braiding', Q]
    rw [hE]
    infer_instance
  · have : IsIso (S.f.f n) := (degreewise hS n).isIso_f_iff.mpr (isZero_quotient e n hn)
    have : IsIso (inrX b n) := by
      refine ⟨sndX b n, inrX_sndX b n, ?_⟩
      by_cases hr : (ComplexShape.down ℕ).Rel n ((ComplexShape.down ℕ).next n)
      · apply ext_from_X b _ n hr
        · apply (isZero_single_obj_X (ComplexShape.down ℕ) m F _ (fun h ↦ hn (by
            rw [h] at hr
            exact hr.symm))).eq_of_src
        · simp
      · exact sndX_inrX b n hr
    exact IsIso.of_isIso_fac_left (inrX_desc_f b S.f (liftHomotopy hS e s) n)

open homotopyCofiber in
/-- The actual mapping cone is isomorphic to the middle complex. Its forward map extends the
old-stage inclusion and sends the shifted stalk summand to the supplied lift. -/
def coneIso (hs : s ≫ S.g.f (m + 1) = (quotientObjIso e).hom) :
    homotopyCofiber (boundary hS e s) ≅ S.X₂ :=
  haveI : ∀ n, IsIso ((coneComparison hS e s).f n) := isIso_coneComparison_f hS e s hs
  haveI : IsIso (coneComparison hS e s) := Hom.isIso_of_components _
  asIso (coneComparison hS e s)

variable (hs : s ≫ S.g.f (m + 1) = (quotientObjIso e).hom)

/-- The forward cone isomorphism agrees with the given old-stage inclusion. -/
@[reassoc (attr := simp)]
theorem inr_coneIso_hom : homotopyCofiber.inr (boundary hS e s) ≫ (coneIso hS e s hs).hom = S.f :=
  homotopyCofiber.inr_desc _ _ _

/-- In the new degree the forward cone isomorphism sends the cell summand to the actual lift. -/
@[reassoc]
theorem inlX_coneIso_hom_f :
    homotopyCofiber.inlX (boundary hS e s) m (m + 1) (show (ComplexShape.down ℕ).Rel
      (m + 1) m from rfl) ≫ (coneIso hS e s hs).hom.f (m + 1) =
      (singleObjXSelf (ComplexShape.down ℕ) m F).hom ≫ s := by
  change _ ≫ (coneComparison hS e s).f (m + 1) = _
  rw [coneComparison, homotopyCofiber.inlX_desc_f]
  simp [liftHomotopy, liftComponents]

end

end HigherToposTheory.WallStalkAttachment
