module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentLeftMaps
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.AssembleBoundary
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.HigherMateGate

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

open TwistedAttachment

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev J (n : ℕ) := (Δ[n] : SSet.{u})
private abbrev B (n : ℕ) := (boundary.{u} n).toSSet
private abbrev inc (n : ℕ) := (boundary.{u} n).ι
private abbrev H (n : ℕ) := rightTwistedShell.{u} n
private abbrev shellIn (n : ℕ) := rightTwistedBoundaryToShell.{u} n
private abbrev rowIn (n : ℕ) := rightTwistedRowBoundary.{u} n
private abbrev β (n : ℕ) := boundaryParameterIso.{u} n
private abbrev ε (n : ℕ) := stdSimplex.opIso.{u} ⦋n⦌

private theorem reflectedRightAtFinal {C D : SSet.{u}} (n : ℕ)
    (r : B (n+1) ⟶ (FunRight D C : SSet).op) :
    D ◁ rightBoundaryInitialVertex n ≫ D ◁ (β (n+1)).hom ≫ rightFamily r =
      fst D Δ[0] ≫ rightAt r (leftBoundaryFinalVertex n) := by
  rw [← whiskerLeft_comp_assoc, reflectedBoundary_first, rightAt, ← Category.assoc]
  congr 1

private theorem reflectedRightReparameterize {C D : SSet.{u}} {m : ℕ}
    (r : B m ⟶ (FunRight D C : SSet).op) (R' : D ⊗ J m ⟶ C)
    (hR : D ◁ inc m ≫ R' = D ◁ (β m).hom ≫ rightFamily r) :
    D ◁ opFunctor.map (inc m) ≫ D ◁ (ε m).hom ≫ R' = rightFamily r := by
  have hε : opFunctor.map (inc m) ≫ (ε m).hom = (β m).inv ≫ inc m := by
    rw [Iso.eq_inv_comp, ← Category.assoc, boundaryParameterIso_ι, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [← whiskerLeft_comp_assoc, hε, whiskerLeft_comp_assoc, hR, ← whiskerLeft_comp_assoc,
    Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

private theorem reflectedShellBoundaryEvaluation {C D : SSet.{u}} (m : ℕ)
    (l : J m ⟶ (FunLeft C D : SSet)) (r : B m ⟶ (FunRight D C : SSet).op) :
    shellIn m ≫ curry (evaluationAlong l r (leftHigherShellSource m) (leftHigherShellTarget m)) =
      twistedMirrorBoundary m ≫ curry (composite (inc m ≫ l) r) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
    evaluationAlong_precomp, ← evaluationAlong_twisted, evaluationAlong_precomp,
    leftHigherBoundarySource, leftHigherBoundaryTarget]
  have h := evaluationAlong_restrict l r
    (twistedMirrorBoundary m ≫ src (B m)) (twistedMirrorBoundary m ≫ tgt (B m))
    (inc m) (𝟙 (B m))
  simpa only [Category.id_comp, opFunctor.map_id, Category.comp_id, Category.assoc] using h.symm

private theorem reflectedShellFullEvaluation {C D : SSet.{u}} (m : ℕ)
    (l : J m ⟶ (FunLeft C D : SSet)) {r : B m ⟶ (FunRight D C : SSet).op}
    {r' : J m ⟶ (FunRight D C : SSet).op} (hr : inc m ≫ r' = r) :
    curry (evaluationAlong l r (leftHigherShellSource m) (leftHigherShellTarget m)) =
      (H m).ι ≫ twistedMirror m ≫ curry (composite l r') := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_natural_left, uncurry_curry,
    ← evaluationAlong_twisted, evaluationAlong_precomp, evaluationAlong_precomp]
  have he := evaluationAlong_restrict l r' (leftHigherShellSource m) (leftHigherShellTarget m)
    (𝟙 (J m)) (inc m)
  rw [Category.id_comp, hr, Category.comp_id, leftHigherShellSource_ι] at he
  simpa only [leftHigherShellTarget, Category.assoc] using he

/-- Lift an original paired boundary against the original prescribed left
simplex in every positive degree. The right family is reconstructed from
the filled reflected row of the same actual unit data. -/
theorem leftFamilyBoundary_all {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (n : ℕ) : LeftFamilyBoundary (C := C) (D := D) n := by
  intro a l h
  let m := n+1
  let q := familyOfPairedMap a
  let r := q.right
  let p := fixedSourceArrowsTarget (identityFunctorVertex C)
  let t := curry (evaluationAlong l r (leftHigherShellSource m) (leftHigherShellTarget m))
  let a' := twistedMirrorBoundary m ≫ unitArrowOfFamily q
  have sq : CommSq a' (shellIn m) p t := ⟨by
    change (twistedMirrorBoundary m ≫ unitArrowOfFamily q) ≫ _ = shellIn m ≫ _
    rw [Category.assoc, unitArrowOfFamily_target, reflectedShellBoundaryEvaluation]
    exact congrArg (fun l' ↦ twistedMirrorBoundary m ≫ curry (composite l' r)) h⟩
  have liftProp : HasLiftingProperty (shellIn m) p :=
    leftAnodyneExtensions_rightTwistedBoundaryToShell m p (leftFibrations_fixedSourceArrowsTarget _)
  obtain ⟨v⟩ := (liftProp.sq_hasLift sq).exists_lift
  let z := rightBoundaryInitialVertex.{u} n
  let z' := leftBoundaryFinalVertex.{u} n
  let f := leftAt l (z' ≫ inc m)
  let g := rightAt r z'
  let b := rowIn m ≫ v.l
  let R := D ◁ (β m).hom ≫ rightFamily r
  have hTarget : uncurry (b ≫ p) = f ▷ B m ≫ R := by
    change uncurry ((rowIn m ≫ v.l) ≫ p) = _
    rw [Category.assoc, v.fac_right, uncurry_natural_left, uncurry_curry, evaluationAlong_precomp,
      leftHigherRowBoundarySource, leftHigherRowBoundaryTarget, evaluationAlong_fixedLeft]
  have hLeft : leftAt q.left z' = f := by
    change leftAt (a ≫ leftEndpoint C D) z' = f
    rw [h, leftAt_comp]
  obtain ⟨η, hη, hUnit⟩ := familyOfPairedMap_isPointwiseUnit a z'
  have hData : ∃ e : AdjunctionUnitTransformation f g, e.h = (q.unit z').h ∧ e.IsUnit := by
    rw [← hLeft]
    exact ⟨η, hη, hUnit⟩
  obtain ⟨e, he, heUnit⟩ := hData
  have hRowUnit : rowVertex C z ≫ rowPrismSwap C (B m) ≫ rowArrowUnit b = e.h := by
    have hRestr : z ≫ b = (twistedPoint ≫ Tmap z') ≫ unitArrowOfFamily q := by
      change rightBoundaryInitialVertex n ≫ rowIn m ≫ v.l = _
      rw [← Category.assoc, rightTwistedRowBoundary_zero, Category.assoc, v.fac_left]
      change (twistedPoint ≫ Tmap z) ≫ twistedMirrorBoundary m ≫ unitArrowOfFamily q = _
      rw [← Category.assoc, Category.assoc twistedPoint (Tmap z), reflectedHigherRow_zero]
    calc
      _ = rowVertex C (𝟙 (Δ[0] : SSet.{u})) ≫ rowPrismSwap C Δ[0] ≫
          rowArrowUnit (z ≫ b) := by
        conv_rhs =>
          rw [rowArrowUnit_natural, rowPrismSwap_natural_assoc, rowVertex_natural_assoc,
            Category.id_comp]
      _ = e.h := by
        rw [hRestr, rowArrowUnit_of_family, he, Category.id_comp]
        rfl
  have hR0 : D ◁ z ≫ R = fst D Δ[0] ≫ g := reflectedRightAtFinal n r
  obtain ⟨R', w, hR, hw, ht⟩ := fillFixedLeftRow e heUnit n z
    (rightBoundaryInitialVertex_yoneda n) b R hTarget hRowUnit hR0
  obtain ⟨r', hr', hEval⟩ := extendRightFamilyOfEvaluation (inc m)
    (boundary_surjective_on_vertices n) r (D ◁ (ε m).hom ≫ R')
    (reflectedRightReparameterize r R' hR)
  let po := rightTwistedRow_isPushout.{u} m
  let u := po.desc w v.l hw
  let u' := twistedMirror m ≫ u
  have hu : Tmap (inc m) ≫ u = a' := by
    rw [← rightTwistedBoundaryToShell_ι, Category.assoc, po.inr_desc, v.fac_left]
  have hu' : Tmap (inc m) ≫ u' = unitArrowOfFamily q := by
    dsimp only [u']
    rw [← Category.assoc, ← twistedMirrorBoundary_ι, Category.assoc, hu]
    change twistedMirrorBoundary m ≫ twistedMirrorBoundary m ≫ unitArrowOfFamily q = _
    rw [twistedMirrorBoundary_twice_assoc]
  have hTargetFull : u ≫ p = twistedMirror m ≫ curry (composite l r') := by
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc]
      apply uncurry_injective
      rw [ht, uncurry_natural_left, uncurry_natural_left, uncurry_curry,
        ← evaluationAlong_twisted, evaluationAlong_precomp, evaluationAlong_precomp]
      rw [reflectedHigherRow_src]
      change _ = evaluationAlong l r' (ε m).inv
        (rightTwistedRow (n+1) ≫ twistedMirror (n+1) ≫ tgt (J (n+1)))
      rw [reflectedHigherRow_tgt, evaluationAlong_fixedLeft,
        hEval, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    · rw [← Category.assoc, po.inr_desc, v.fac_right]
      exact reflectedShellFullEvaluation m l hr'
  have hTarget' : u' ≫ p = curry (composite l r') := by
    dsimp only [u']
    rw [Category.assoc, hTargetFull, twistedMirror_twice_assoc]
  obtain ⟨q', hq', hql, _, hqa⟩ := assemblePairedFamily (inc m)
    (boundary_surjective_on_vertices n) a l r' h.symm hr' u' hTarget' hu'
  refine ⟨q', hq', hql, fun k ↦ ?_⟩
  calc
    q'.restrict (stdSimplex.δ k) =
      q'.restrict (boundary.ι k ≫ inc m) := by rw [boundary.ι_ι]
    _ = q.restrict (boundary.ι k) := by rw [← Families.restrict_comp, hqa]
    _ = _ := familyOfPairedMap_face a _


end
end HigherToposTheory.AdjointFunctorCategories
