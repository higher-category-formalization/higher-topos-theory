module

public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.CategoryTheory.SmallObject.Construction

/-! # Presentability of a small-object step

The actual cell-attachment step in the small object argument preserves an object's
presentability rank when the generators have presentable endpoints and its set of
attaching squares is smaller than the rank. This is the successor-step size bound
used in Low, *The heart of a combinatorial model category*, Theorem 4.4(iii).
-/

@[expose] public section

open CategoryTheory Limits SmallObject

universe w u t

namespace HigherToposTheory

/-- The actual cell-attachment pushout is `μ`-presentable when the attaching-square
index has cardinality below `μ`. A small generator family can be indexed in a
larger universe, as with the intrinsic family of a small morphism property. -/
theorem isCardinalPresentable_smallObjectFunctorObj_of_small
    {C : Type u} [Category.{w} C] [HasPushouts C]
    (μ : Cardinal.{w}) [Fact μ.IsRegular]
    {I : Type t} [Small.{w} I] {A B : I → C} (f : ∀ i, A i ⟶ B i)
    {X Y : C} (p : X ⟶ Y) [IsCardinalPresentable X μ]
    [HasColimitsOfShape (Discrete (FunctorObjIndex f p)) C]
    (hsource : ∀ i, IsCardinalPresentable (A i) μ)
    (htarget : ∀ i, IsCardinalPresentable (B i) μ)
    (hsquares : HasCardinalLT (FunctorObjIndex f p) μ) :
    IsCardinalPresentable (functorObj f p) μ := by
  let e := (Discrete.equivalence (equivShrink.{w} (FunctorObjIndex f p))).op
  let : HasLimitsOfShape (Discrete (FunctorObjIndex f p))ᵒᵖ (Type w) :=
    hasLimitsOfShape_of_equivalence e.symm
  have coproductPresentable (F : FunctorObjIndex f p → C)
      (hF : ∀ x, IsCardinalPresentable (F x) μ) : IsCardinalPresentable (∐ F) μ := by
    let (x : Discrete (FunctorObjIndex f p)) :
        IsCardinalPresentable ((Discrete.functor F).obj x) μ := hF x.as
    exact isCardinalPresentable_of_isColimit _ (colimit.isColimit (Discrete.functor F)) μ
      ((hasCardinalLT_arrow_discrete_iff μ).2 hsquares)
  let : IsCardinalPresentable (∐ functorObjSrcFamily f p) μ :=
    coproductPresentable _ (fun x ↦ hsource x.i)
  let : IsCardinalPresentable (∐ functorObjTgtFamily f p) μ :=
    coproductPresentable _ (fun x ↦ htarget x.i)
  let : Finite WalkingPair := Finite.of_surjective
    (fun b : Bool ↦ if b then WalkingPair.left else WalkingPair.right) (by
      rintro (_ | _)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩)
  let : Finite WalkingSpan := show Finite (Option WalkingPair) from inferInstance
  have hμ : Cardinal.aleph0 ≤ μ := (Fact.out : μ.IsRegular).aleph0_le
  have hspan : HasCardinalLT (Arrow WalkingSpan) μ :=
    (hasCardinalLT_arrow_iff_of_isThin WalkingSpan μ hμ).2 (hasCardinalLT_of_finite _ _ hμ)
  let (j : WalkingSpan) :
      IsCardinalPresentable ((span (functorObjTop f p) (functorObjLeft f p)).obj j) μ := by
    rcases j with _ | (_ | _)
    · change IsCardinalPresentable (∐ functorObjSrcFamily f p) μ
      infer_instance
    · change IsCardinalPresentable X μ
      infer_instance
    · change IsCardinalPresentable (∐ functorObjTgtFamily f p) μ
      infer_instance
  exact isCardinalPresentable_of_isColimit _ (pushoutIsPushout _ _) μ hspan

/-- The cell-attachment presentability bound for a generator family indexed in
the same universe as the rank and Hom sets. -/
theorem isCardinalPresentable_smallObjectFunctorObj
    {C : Type u} [Category.{w} C] [HasCoproducts.{w} C] [HasPushouts C]
    (μ : Cardinal.{w}) [Fact μ.IsRegular]
    {I : Type w} {A B : I → C} (f : ∀ i, A i ⟶ B i)
    {X Y : C} (p : X ⟶ Y) [IsCardinalPresentable X μ]
    (hsource : ∀ i, IsCardinalPresentable (A i) μ)
    (htarget : ∀ i, IsCardinalPresentable (B i) μ)
    (hsquares : HasCardinalLT (FunctorObjIndex f p) μ) :
    IsCardinalPresentable (functorObj f p) μ :=
  isCardinalPresentable_smallObjectFunctorObj_of_small μ f p hsource htarget hsquares

end HigherToposTheory
