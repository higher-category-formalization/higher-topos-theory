module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.ExtendLeftFamily
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RightFixedRow
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.AssembleBoundary
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.BoundaryEvaluation
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RightHigherMaps

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev J (n : ℕ) := (Δ[n] : SSet.{u})
private abbrev B (n : ℕ) := (boundary.{u} n).toSSet

theorem boundary_surjective_on_vertices (n : ℕ) :
    Function.Surjective ((boundary.{u} (n + 1)).ι.app (op ⦋0⦌)) := by
  intro x
  have hx : x ∈ (boundary.{u} (n + 1)).obj (op ⦋0⦌) := by
    rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
    trivial
  exact ⟨⟨x, hx⟩, rfl⟩

def rightBoundaryInitialVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ B (n + 1) :=
  (boundary (n + 1)).lift (rightSimplexZero (n + 1)) (by
    rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
    apply (mem_boundary_iff_notMem_range _).2
    exact ⟨1, fun ⟨i, hi⟩ ↦ Fin.zero_ne_one hi⟩)

@[reassoc (attr := simp)] theorem rightBoundaryInitialVertex_ι (n : ℕ) :
    rightBoundaryInitialVertex.{u} n ≫ (boundary (n + 1)).ι = rightSimplexZero (n + 1) :=
  Subcomplex.lift_ι _ _

theorem rightBoundaryInitialVertex_vertical (n : ℕ) :
    vertical (rightBoundaryInitialVertex.{u} n) ≫ ((boundary (n + 1)).ι ▷ (Δ[1] : SSet.{u})) =
      prismVerticalEdge (n + 1) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [vertical, prismVerticalEdge, Category.assoc, whiskerRight_fst, lift_fst_assoc,
      lift_fst, SSet.const_comp, ← SSet.yonedaEquiv_comp, rightBoundaryInitialVertex_ι,
      rightSimplexZero, SSet.yonedaEquiv_const]
  · simp [vertical, prismVerticalEdge]

theorem rightTwistedRow_zero (m : ℕ) :
    rightSimplexZero.{u} m ≫ rightTwistedRow m = twistedPoint ≫ Tmap (rightSimplexZero m) := by
  apply SSet.yonedaEquiv.injective
  apply twistedIntervalAt_ext
  intro i
  apply Prod.ext
  · rw [twistedIntervalAt_src, twistedIntervalAt_src]
    have hs : (rightSimplexZero m ≫ rightTwistedRow m) ≫ src (J m) =
        (twistedPoint ≫ Tmap (rightSimplexZero m)) ≫ src (J m) := by
      have h : (rightSimplexZero m ≫ stdSimplex.isTerminalObj₀.from (J m)) ≫
            (stdSimplex.opIso ⦋0⦌).inv = twistedPoint ≫ src (Δ[0] : SSet.{u}) :=
        (stdSimplex.isTerminalObj₀.isTerminalObj opFunctor).hom_ext _ _
      calc
        _ = ((rightSimplexZero m ≫ stdSimplex.isTerminalObj₀.from (J m)) ≫
            (stdSimplex.opIso ⦋0⦌).inv) ≫ opFunctor.map (rightSimplexZero m) := by
          simp only [Category.assoc, rightTwistedRow_src]
        _ = (twistedPoint ≫ src Δ[0]) ≫ opFunctor.map (rightSimplexZero m) :=
          congrArg (· ≫ opFunctor.map (rightSimplexZero m)) h
        _ = _ := by simp only [Category.assoc, src_naturality]
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hs]
  · rw [twistedIntervalAt_tgt, twistedIntervalAt_tgt]
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
      rightTwistedRow_tgt, Category.comp_id, tgt_naturality]
    have h : twistedPoint.{u} ≫ tgt (Δ[0] : SSet.{u}) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, h, Category.id_comp]

theorem rightTwistedRowBoundary_zero (n : ℕ) :
    rightBoundaryInitialVertex.{u} n ≫ rightTwistedRowBoundary (n + 1) =
      (twistedPoint ≫ Tmap (rightBoundaryInitialVertex n)) ≫ rightTwistedBoundaryToShell (n + 1) := by
  apply (cancel_mono (rightTwistedShell (n + 1)).ι).1
  simp only [Category.assoc, rightTwistedRowBoundary_ι, rightTwistedBoundaryToShell_ι,
    rightBoundaryInitialVertex_ι_assoc, ← Tmap_comp, rightBoundaryInitialVertex_ι, rightTwistedRow_zero]

private theorem shellBoundaryEvaluation {C D : SSet.{u}} (n : ℕ)
    (l : B n ⟶ (FunLeft C D : SSet)) (r : J n ⟶ (FunRight D C : SSet).op) :
    rightTwistedBoundaryToShell n ≫ curry (evaluationAlong l r
      ((rightTwistedShell n).ι ≫ src (J n)) (rightTwistedShellTarget n)) =
        curry (composite l ((boundary n).ι ≫ r)) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, evaluationAlong_precomp,
    ← evaluationAlong_twisted, ← Category.assoc, rightTwistedBoundaryToShell_ι,
    src_naturality, rightTwistedBoundaryToShell_target]
  have h := evaluationAlong_restrict l r (src (B n)) (tgt (B n)) (𝟙 (B n)) (boundary n).ι
  simpa only [Category.id_comp, Category.comp_id] using h.symm

/-- Once the shell inclusion is left anodyne, the original paired
boundary lifts against the original right simplex in any positive dimension. -/
theorem rightFamilyBoundary_of_shell {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (n : ℕ) (hShell : leftAnodyneExtensions (rightTwistedBoundaryToShell.{u} (n + 1))) :
    RightFamilyBoundary (C := C) (D := D) n := by
  intro a r h
  let m := n + 1
  let q := familyOfPairedMap a
  let l := leftFamily q.left
  let g := rightAt r (rightSimplexZero m)
  let z := rightBoundaryInitialVertex.{u} n
  let i := rightTwistedBoundaryToShell.{u} m
  let σ := rightTwistedRow.{u} m
  let H := rightTwistedShell.{u} m
  let t := rightTwistedShellTarget.{u} m
  let j := rightTwistedRowBoundary.{u} m
  let p := fixedSourceArrowsTarget (identityFunctorVertex C)
  let t₀ := curry (evaluationAlong q.left r (H.ι ≫ src (J m)) t)
  have sq : CommSq (unitArrowOfFamily q) i p t₀ := ⟨by
    change unitArrowOfFamily q ≫ fixedSourceArrowsTarget _ = _
    rw [unitArrowOfFamily_target]
    exact (congrArg (fun x ↦ curry (composite q.left x)) h).trans (shellBoundaryEvaluation m q.left r).symm⟩
  have liftProp : HasLiftingProperty i p :=
    hShell p (leftFibrations_fixedSourceArrowsTarget _)
  obtain ⟨v⟩ := (liftProp.sq_hasLift sq).exists_lift
  let b := j ≫ v.l
  have hTarget :
      uncurry (b ≫ p) = l ≫ g := by
    change uncurry ((j ≫ v.l) ≫ p) = _
    rw [Category.assoc, v.fac_right, uncurry_natural_left, uncurry_curry,
      evaluationAlong_precomp]
    change evaluationAlong q.left r (j ≫ H.ι ≫ src (J m)) (j ≫ t) = _
    rw [rightTwistedRowBoundary_target, ← Category.assoc, rightTwistedRowBoundary_ι,
      Category.assoc, rightTwistedRow_src, ← Category.assoc (boundary m).ι,
      show (boundary m).ι ≫ stdSimplex.isTerminalObj₀.from (J m) =
        stdSimplex.isTerminalObj₀.from (B m) from stdSimplex.isTerminalObj₀.hom_ext _ _,
      evaluationAlong_fixedRight, whiskerLeft_id, Category.id_comp]
  have hRight : rightAt q.right z = g := by
    change rightAt (a ≫ rightEndpoint C D) (rightBoundaryInitialVertex n) = g
    rw [h, rightAt_comp, rightBoundaryInitialVertex_ι]
  obtain ⟨η, hη, hUnit⟩ := familyOfPairedMap_isPointwiseUnit a z
  have hData : ∃ (e : AdjunctionUnitTransformation (atPoint C z ≫ l) g),
      e.h = (q.unit z).h ∧ e.IsUnit := by
    change ∃ e : AdjunctionUnitTransformation (leftAt q.left z) g, _
    rw [← hRight]
    exact ⟨η, hη, hUnit⟩
  obtain ⟨e, he, heUnit⟩ := hData
  have hRowUnit : rowVertex C z ≫ rowPrismSwap C (B m) ≫ rowArrowUnit b = e.h := by
    have hRestr : z ≫ b = (twistedPoint ≫ Tmap z) ≫ unitArrowOfFamily q := by
      change rightBoundaryInitialVertex n ≫ rightTwistedRowBoundary m ≫ v.l = _
      rw [← Category.assoc, rightTwistedRowBoundary_zero, Category.assoc, v.fac_left]
    calc
      _ = rowVertex C (𝟙 (Δ[0] : SSet.{u})) ≫ rowPrismSwap C Δ[0] ≫
          rowArrowUnit (z ≫ b) := by
        conv_rhs => rw [rowArrowUnit_natural, rowPrismSwap_natural_assoc,
          rowVertex_natural_assoc, Category.id_comp]
      _ = e.h := by rw [hRestr, rowArrowUnit_of_family, he, Category.id_comp]; rfl
  obtain ⟨L, w, hL, hw, ht⟩ :=
    fillFixedRightRow g n l b hTarget z (rightBoundaryInitialVertex_vertical n) e heUnit hRowUnit
  obtain ⟨l', hl', hEval⟩ := extendLeftFamilyOfEvaluation n q.left L hL
  let po := rightTwistedRow_isPushout.{u} m
  let u := po.desc w v.l hw
  have hu : Tmap (boundary m).ι ≫ u = unitArrowOfFamily q := by
    rw [← rightTwistedBoundaryToShell_ι, Category.assoc, po.inr_desc, v.fac_left]
  have hTargetFull : u ≫ p = curry (composite l' r) := by
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc]
      apply uncurry_injective
      rw [ht, uncurry_natural_left, uncurry_curry, ← evaluationAlong_twisted,
        evaluationAlong_precomp, rightTwistedRow_src, rightTwistedRow_tgt,
        evaluationAlong_fixedRight, whiskerLeft_id, Category.id_comp, hEval]
    · rw [← Category.assoc, po.inr_desc, v.fac_right]
      apply uncurry_injective
      rw [uncurry_curry, uncurry_natural_left, uncurry_curry, ← evaluationAlong_twisted,
        evaluationAlong_precomp]
      have hL := evaluationAlong_restrict l' r (H.ι ≫ src (J m)) t (boundary m).ι (𝟙 (J m))
      rw [hl', Category.id_comp, opFunctor.map_id, Category.comp_id,
        rightTwistedShellTarget_ι] at hL
      exact hL
  obtain ⟨q', hq', _, hqr, hqa⟩ :=
    assemblePairedFamily (boundary m).ι (boundary_surjective_on_vertices n) a
      l' r hl' h.symm u hTargetFull hu
  refine ⟨q', hq', hqr, fun k ↦ ?_⟩
  calc
    q'.restrict (stdSimplex.δ k) =
      q'.restrict (boundary.ι k ≫ (boundary m).ι) := by rw [boundary.ι_ι]
    _ = q.restrict (boundary.ι k) := by rw [← Families.restrict_comp, hqa]
    _ = _ := familyOfPairedMap_face a _

end HigherToposTheory.AdjointFunctorCategories
