module

public import LeanFormalizations.Quasicategories.TwistedArrow
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter4.WeakExponentialLimit.Evaluation
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The twisted-arrow index of a walking arrow

In the right-fibration convention the twisted arrows of `Δ[1]` are two edges
with a common source. The source is the original nonidentity arrow; the tips
are the two identity arrows. This gives a pullback calculation of the literal
end over `Δ[1]` by restriction to the two edges.
-/

public section

open CategoryTheory Limits Opposite SSet AugmentedSimplexCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

private abbrev walkingArrow : SSet.{u} := Δ[1]

private def threshold (k : ℕ) : twistedArrowOrdinal.obj ⦋1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun j ↦ if j.val < k then 0 else 1, by
    intro i j h
    dsimp
    split_ifs with hi hj hj
    · rfl
    · decide
    · omega
    · rfl⟩

/-- The edge in `Tw(Δ[1])` from the nonidentity arrow to the identity of `0`. -/
def walkingArrowTwLeft : (Δ[1] : SSet.{u}) ⟶ twistedArrow (Δ[1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (threshold 3))

/-- The edge in `Tw(Δ[1])` from the nonidentity arrow to the identity of `1`. -/
def walkingArrowTwRight : (Δ[1] : SSet.{u}) ⟶ twistedArrow (Δ[1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (threshold 1))

private abbrev l {d : SimplexCategory} := (inl' d d).toOrderHom
private abbrev r {d : SimplexCategory} := (inr' d d).toOrderHom

private theorem mapL {d e : SimplexCategory} (f : d ⟶ e) (i : Fin (d.len + 1)) :
    (twistedArrowOrdinal.map f).toOrderHom (l i) = l (f.toOrderHom i) :=
  congrArg (fun g : d ⟶ twistedArrowOrdinal.obj e ↦ g.toOrderHom i)
    (inl_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e)
      f (SimplexCategory.rev.map f))

private theorem mapR {d e : SimplexCategory} (f : d ⟶ e) (i : Fin (d.len + 1)) :
    (twistedArrowOrdinal.map f).toOrderHom (r i) = r ((SimplexCategory.rev.map f).toOrderHom i) :=
  congrArg (fun g : d ⟶ twistedArrowOrdinal.obj e ↦ g.toOrderHom i)
    (inr_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e)
      f (SimplexCategory.rev.map f))

private abbrev asOrdinal {d : SimplexCategory} (x : (twistedArrow walkingArrow.{u}).obj (op d)) :
    twistedArrowOrdinal.obj d ⟶ ⦋1⦌ := stdSimplex.objEquiv x

private theorem left_l {d : SimplexCategory} (x : walkingArrow.{u}.obj (op d))
    (i : Fin (d.len + 1)) : (asOrdinal (walkingArrowTwLeft.app (op d) x)).toOrderHom (l i) = 0 := by
  rw [walkingArrowTwLeft, SSet.yonedaEquiv_symm_app]
  change (threshold 3).toOrderHom ((twistedArrowOrdinal.map (stdSimplex.objEquiv x)).toOrderHom
    (l i)) = _
  rw [mapL]
  generalize (stdSimplex.objEquiv x).toOrderHom i = j
  fin_cases j <;> rfl

private theorem left_r {d : SimplexCategory} (x : walkingArrow.{u}.obj (op d))
    (i : Fin (d.len + 1)) : (asOrdinal (walkingArrowTwLeft.app (op d) x)).toOrderHom (r i) =
      ((stdSimplex.objEquiv x).toOrderHom i.rev).rev := by
  rw [walkingArrowTwLeft, SSet.yonedaEquiv_symm_app]
  change (threshold 3).toOrderHom ((twistedArrowOrdinal.map (stdSimplex.objEquiv x)).toOrderHom
    (r i)) = _
  rw [mapR, SimplexCategory.rev_map_apply]
  generalize (stdSimplex.objEquiv x).toOrderHom i.rev = j
  fin_cases j <;> rfl

private theorem right_l {d : SimplexCategory} (x : walkingArrow.{u}.obj (op d))
    (i : Fin (d.len + 1)) : (asOrdinal (walkingArrowTwRight.app (op d) x)).toOrderHom (l i) =
      (stdSimplex.objEquiv x).toOrderHom i := by
  rw [walkingArrowTwRight, SSet.yonedaEquiv_symm_app]
  change (threshold 1).toOrderHom ((twistedArrowOrdinal.map (stdSimplex.objEquiv x)).toOrderHom
    (l i)) = _
  rw [mapL]
  generalize (stdSimplex.objEquiv x).toOrderHom i = j
  fin_cases j <;> rfl

private theorem right_r {d : SimplexCategory} (x : walkingArrow.{u}.obj (op d))
    (i : Fin (d.len + 1)) : (asOrdinal (walkingArrowTwRight.app (op d) x)).toOrderHom (r i) = 1 := by
  rw [walkingArrowTwRight, SSet.yonedaEquiv_symm_app]
  change (threshold 1).toOrderHom ((twistedArrowOrdinal.map (stdSimplex.objEquiv x)).toOrderHom
    (r i)) = _
  rw [mapR]
  generalize (SimplexCategory.Hom.toOrderHom
    (SimplexCategory.rev.map (stdSimplex.objEquiv x))) i = j
  fin_cases j <;> rfl

private theorem ordinal_ext {d : SimplexCategory} {f g : twistedArrowOrdinal.obj d ⟶ ⦋1⦌}
    (hl : ∀ i, f.toOrderHom (l i) = g.toOrderHom (l i))
    (hr : ∀ i, f.toOrderHom (r i) = g.toOrderHom (r i)) : f = g := by
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun j ↦ ?_
  by_cases h : j.val < d.len + 1
  · have hi : l ⟨j.val, h⟩ = j := Fin.ext (congrArg Fin.val (inl'_eval d d ⟨j.val, h⟩))
    rw [← hi, hl]
  · have hj := j.isLt
    change j.val < d.len + d.len + 1 + 1 at hj
    let i : Fin (d.len + 1) := ⟨j.val - (d.len + 1), by omega⟩
    have hi : r i = j := by
      apply Fin.ext
      rw [inr'_eval]
      change d.len + 1 + i.val = j.val
      dsimp [i]
      omega
    rw [← hi, hr]

private abbrev start : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)

private theorem start_app {d : SimplexCategory} (x : (Δ[0] : SSet.{u}).obj (op d))
    (i : Fin (d.len + 1)) : (stdSimplex.objEquiv (start.app (op d) x)).toOrderHom i = 0 := by
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv x).toOrderHom i) = _
  have h : (stdSimplex.objEquiv x).toOrderHom i = 0 :=
    Fin.ext (Nat.lt_one_iff.mp ((stdSimplex.objEquiv x).toOrderHom i).isLt)
  rw [h]
  rfl

private theorem legs_agree : start.{u} ≫ walkingArrowTwLeft = start ≫ walkingArrowTwRight := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.objEquiv.injective
  apply ordinal_ext
  · intro i
    exact (left_l _ i).trans ((right_l _ i).trans (start_app x i)).symm
  · intro i
    exact (left_r _ i).trans ((congrArg Fin.rev (start_app x i.rev)).trans (right_r _ i).symm)

private theorem left_inj (d : SimplexCategory) :
    Function.Injective (walkingArrowTwLeft.{u}.app (op d)) := by
  intro x y h
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  have e := congrArg (fun z ↦ (asOrdinal z).toOrderHom (r i.rev)) h
  rw [left_r, left_r, Fin.rev_rev] at e
  exact Fin.rev_injective e

private theorem right_inj (d : SimplexCategory) :
    Function.Injective (walkingArrowTwRight.{u}.app (op d)) := by
  intro x y h
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  have e := congrArg (fun z ↦ (asOrdinal z).toOrderHom (l i)) h
  rwa [right_l, right_l] at e

private theorem leg_cover {d : SimplexCategory} (z : (twistedArrow walkingArrow.{u}).obj (op d)) :
    (∃ x, walkingArrowTwLeft.app (op d) x = z) ∨ (∃ x, walkingArrowTwRight.app (op d) x = z) := by
  let f := (asOrdinal z).toOrderHom
  by_cases h : f (l (Fin.last d.len)) = 0
  · let x : d ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ (f (r i.rev)).rev, by
      intro i j hij
      exact Fin.rev_le_rev.mpr (f.monotone ((r (d := d)).monotone (Fin.rev_le_rev.mpr hij)))⟩
    refine Or.inl ⟨stdSimplex.objEquiv.symm x, stdSimplex.objEquiv.injective (ordinal_ext ?_ ?_)⟩
    · intro i
      rw [left_l]
      have hi := f.monotone ((l (d := d)).monotone (Fin.le_last i))
      rw [h] at hi
      exact (le_antisymm hi (Fin.zero_le _)).symm
    · intro i
      rw [left_r, Equiv.apply_symm_apply]
      change ((f (r i.rev.rev)).rev).rev = _
      rw [Fin.rev_rev, Fin.rev_rev]
  · let x : d ⟶ ⦋1⦌ := SimplexCategory.Hom.mk (f.comp l)
    refine Or.inr ⟨stdSimplex.objEquiv.symm x, stdSimplex.objEquiv.injective (ordinal_ext ?_ ?_)⟩
    · intro i
      rw [right_l, Equiv.apply_symm_apply]
      rfl
    · intro i
      rw [right_r]
      have hh : f (l (Fin.last d.len)) = 1 := by
        generalize f (l (Fin.last d.len)) = j at h ⊢
        fin_cases j <;> simp_all
      have hlr : l (Fin.last d.len) ≤ r i := by
        change (l (Fin.last d.len)).val ≤ (r i).val
        rw [inl'_eval, inr'_eval]
        change d.len ≤ d.len + 1 + i.val
        omega
      have hi := f.monotone hlr
      rw [hh] at hi
      exact le_antisymm hi (by exact Fin.le_last (f (r i)))

/-- The two edges in the twisted-arrow simplicial set of `Δ[1]` meet just at
 their source, and cover the entire simplicial set (in every degree). -/
theorem isPushout_walkingArrowTw :
    IsPushout (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (stdSimplex.δ (1 : Fin 2)) walkingArrowTwLeft walkingArrowTwRight := by
  refine ⟨⟨legs_agree⟩, ⟨evaluationJointlyReflectsColimits _ fun ⟨d⟩ ↦ ?_⟩⟩
  refine (isColimitMapCoconePushoutCoconeEquiv _ legs_agree).2 (IsPushout.isColimit ?_)
  change IsPushout (start.app (op d)) (start.app (op d))
    (walkingArrowTwLeft.app (op d)) (walkingArrowTwRight.app (op d))
  have : Mono (walkingArrowTwLeft.{u}.app (op d)) := (mono_iff_injective _).2 (left_inj d)
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ (fun x y _ _ h ↦ right_inj d h)
  · rw [Types.isPullback_iff]
    refine ⟨congr($(legs_agree).app (op d)), fun x y _ ↦ stdSimplex.objEquiv.injective ?_,
      fun x y h ↦ ?_⟩
    · apply SimplexCategory.Hom.ext
      refine DFunLike.ext _ _ fun i ↦ ?_
      exact Fin.ext ((Nat.lt_one_iff.mp (Fin.isLt _)).trans (Nat.lt_one_iff.mp (Fin.isLt _)).symm)
    · let o : (Δ[0] : SSet.{u}).obj (op d) := stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0)
      refine ⟨o, left_inj d ?_, right_inj d ?_⟩
      · apply stdSimplex.objEquiv.injective
        apply ordinal_ext
        · intro i; rw [left_l, left_l]
        · intro i
          rw [left_r, start_app]
          have e := congrArg (fun z ↦ (asOrdinal z).toOrderHom (r i)) h
          rw [left_r, right_r] at e
          exact (left_r x i).trans e |>.symm
      · apply stdSimplex.objEquiv.injective
        apply ordinal_ext
        · intro i
          rw [right_l, start_app]
          have e := congrArg (fun z ↦ (asOrdinal z).toOrderHom (l i)) h
          rw [left_l, right_l] at e
          exact e.trans (right_l y i).symm
        · intro i; rw [right_r, right_r]
  · ext z
    simpa only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true] using leg_cover z

/-- On the left edge the source stays at `0`. -/
@[reassoc]
theorem walkingArrowTwLeft_source :
    walkingArrowTwLeft.{u} ≫ twistedArrowSource _ = stdSimplex.σ 0 ≫ stdSimplex.δ 1 := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

/-- On the left edge the target runs backwards from `1` to `0`. -/
@[reassoc]
theorem walkingArrowTwLeft_target :
    walkingArrowTwLeft.{u} ≫ twistedArrowTarget _ = (stdSimplex.opIso ⦋1⦌).inv := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

/-- On the right edge the source runs from `0` to `1`. -/
@[reassoc]
theorem walkingArrowTwRight_source :
    walkingArrowTwRight.{u} ≫ twistedArrowSource _ = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

/-- On the right edge the target stays at `1`. -/
@[reassoc]
theorem walkingArrowTwRight_target :
    walkingArrowTwRight.{u} ≫ twistedArrowTarget _ =
      stdSimplex.σ 0 ≫ (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ 0) := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  refine DFunLike.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

/-! ### The two section spaces and their common value -/

variable {C : SSet.{u}} (Z E : (Δ[1] : SSet.{u}) ⟶ C)

/-- Sections over the edge varying `E`, with first coordinate `Z(0)`. -/
abbrev walkingArrowLeftEnd :=
  MappingEnd (stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ Z) ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map E)

/-- Sections over the edge varying `Z`, with second coordinate `E(1)`. -/
abbrev walkingArrowRightEnd :=
  MappingEnd Z (stdSimplex.σ 0 ≫ (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ 0 ≫ E))

/-- At the overlap, the source is `Z(0)` and the target is `E(1)`. -/
abbrev walkingArrowMiddleEnd :=
  MappingEnd (stdSimplex.δ 1 ≫ Z) ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ 0 ≫ E))

/-- Restrict the end to the edge over `E` in reverse. -/
@[expose] def walkingArrowEndLeft : comparisonEnd Z E ⟶ walkingArrowLeftEnd Z E :=
  sectionSpaceRestrictTo (twistedArrowProjection C) walkingArrowTwLeft (by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, walkingArrowTwLeft_source_assoc]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, walkingArrowTwLeft_target_assoc])

/-- Restrict the end to the edge over `Z`. -/
@[expose] def walkingArrowEndRight : comparisonEnd Z E ⟶ walkingArrowRightEnd Z E :=
  sectionSpaceRestrictTo (twistedArrowProjection C) walkingArrowTwRight (by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, walkingArrowTwRight_source_assoc]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, walkingArrowTwRight_target_assoc,
        Functor.map_comp])

/-- Evaluate at the source of the left edge. -/
@[expose] def walkingArrowLeftMiddle : walkingArrowLeftEnd Z E ⟶ walkingArrowMiddleEnd Z E :=
  sectionSpaceRestrictTo (twistedArrowProjection C) (stdSimplex.δ 1) (by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ stdSimplex.σ 0) (𝟙 _), Category.id_comp]
    · have h : (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ (stdSimplex.opIso ⦋1⦌).inv =
          (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ 0) := by
        apply SSet.yonedaEquiv.injective
        apply opObjEquiv.injective
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext
        refine DFunLike.ext _ _ fun i ↦ ?_
        fin_cases i ; rfl
      rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Category.assoc, h, Category.assoc,
        Functor.map_comp])

/-- Evaluate at the source of the right edge. -/
@[expose] def walkingArrowRightMiddle : walkingArrowRightEnd Z E ⟶ walkingArrowMiddleEnd Z E :=
  sectionSpaceRestrictTo (twistedArrowProjection C) (stdSimplex.δ 1) (by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ 1 ≫ stdSimplex.σ 0) (𝟙 _), Category.id_comp])

/-- For arbitrary diagrams on `Δ[1]` the literal end is a pullback of the two
edge section spaces over the mapping space at `(Z(0), E(1))`. -/
theorem isPullback_comparisonEnd_walkingArrow :
    IsPullback (walkingArrowEndLeft Z E) (walkingArrowEndRight Z E)
      (walkingArrowLeftMiddle Z E) (walkingArrowRightMiddle Z E) := by
  unfold walkingArrowEndLeft walkingArrowEndRight walkingArrowLeftMiddle walkingArrowRightMiddle
  exact isPullback_sectionSpaceRestrictTo_of_isPushout isPushout_walkingArrowTw _ _ _ _ _

end

end HigherToposTheory.WeakExponentialLimit
