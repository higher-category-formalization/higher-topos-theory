module

public import HigherToposTheory.Chapter1.SmallObjectPresentableStep
public import HigherToposTheory.Chapter1.SmallObjectSquareIndices
public import Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument

import Mathlib.CategoryTheory.Presentable.Comma

/-! # Presentability throughout the small object argument -/

@[expose] public section

open CategoryTheory Limits SmallObject

universe w u

namespace HigherToposTheory

/-- Under Low's size bounds, the actual `κ`-stage small-object construction
has a `μ`-presentable intermediate object on any arrow with `μ`-presentable endpoints.
At a successor stage use the bound on the attaching squares. Limit stages and
the final intermediate object are colimits indexed by fewer than `μ` arrows. -/
theorem isCardinalPresentable_smallObjectObj_of_sharplyLT
    {C : Type u} [Category.{w} C] {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular]
    [IsCardinalAccessibleCategory C κ] [OrderBot κ.ord.ToType] (hκ : κ.SharplyLT μ)
    (G : MorphismProperty C) [G.IsCardinalForSmallObjectArgument κ]
    (hsize : HasCardinalLT G.toSet μ)
    (hsource : ∀ a : G.toSet, IsCardinalPresentable a.1.left κ)
    (htarget : ∀ a : G.toSet, IsCardinalPresentable a.1.right κ)
    (hHom : ∀ P Q : C, IsCardinalPresentable P κ → IsCardinalPresentable Q κ →
      HasCardinalLT (P ⟶ Q) μ)
    {X Y : C} (p : X ⟶ Y) [IsCardinalPresentable X μ] [IsCardinalPresentable Y μ] :
    IsCardinalPresentable (SmallObject.obj G κ p) μ := by
  let := SmallObject.isSmall G κ
  let := SmallObject.hasPushouts G κ
  let := SmallObject.hasColimitsOfShape_discrete G κ
  let d := (relativeCellComplexιObj G κ p).toTransfiniteCompositionOfShape
  let : d.F.IsWellOrderContinuous := d.isWellOrderContinuous
  have hμ : Cardinal.aleph0 ≤ μ := (Fact.out : μ.IsRegular).aleph0_le
  have hstages : HasCardinalLT κ.ord.ToType μ := by
    simpa only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_ord_toType] using hκ.lt
  have hstage (j : κ.ord.ToType) : IsCardinalPresentable (d.F.obj j) μ := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
        rw [hj.eq_bot]
        exact isCardinalPresentable_of_iso d.isoBot.symm μ
    | succ j hj ih =>
        let q := ((iterationFunctor G κ).obj j).obj (Arrow.mk p)
        let : IsCardinalPresentable q.left μ := ih
        let : IsCardinalPresentable (Arrow.mk p).right μ :=
          inferInstanceAs (IsCardinalPresentable Y μ)
        let : IsCardinalPresentable q.right μ :=
          isCardinalPresentable_of_iso (iterationFunctorObjObjRightIso G κ (Arrow.mk p) j).symm μ
        have hsquares := hasCardinalLT_smallObjectFunctorObjIndex_of_sharplyLT hκ
          G.homFamily q.hom hsize hsource htarget hHom
        let : IsCardinalPresentable (functorObj G.homFamily q.hom) μ :=
          isCardinalPresentable_smallObjectFunctorObj_of_small μ G.homFamily q.hom
            (fun a ↦ let := hsource a; isCardinalPresentable_of_le _ hκ.le)
            (fun a ↦ let := htarget a; isCardinalPresentable_of_le _ hκ.le) hsquares
        exact isCardinalPresentable_of_iso (relativeCellComplexιObjFObjSuccIso G κ p j).symm μ
    | isSuccLimit j hj ih =>
        let (i : Set.Iio j) :
            IsCardinalPresentable (((Set.principalSegIio j).monotone.functor ⋙ d.F).obj i) μ :=
          ih i.1 i.2
        exact isCardinalPresentable_of_isColimit _ (d.F.isColimitOfIsWellOrderContinuous j hj) μ
          ((hasCardinalLT_arrow_iff_of_isThin (Set.Iio j) μ hμ).2
            (hstages.of_injective Subtype.val Subtype.val_injective))
  let := hstage
  exact isCardinalPresentable_of_isColimit _ d.isColimit μ
    ((hasCardinalLT_arrow_iff_of_isThin _ μ hμ).2 hstages)

/-- The actual left and right factors both belong to the `μ`-presentable arrow
category under the same size bounds as their intermediate object. -/
theorem isCardinalPresentable_smallObjectFactorArrows_of_sharplyLT
    {C : Type u} [Category.{w} C] {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular]
    [IsCardinalAccessibleCategory C κ] [OrderBot κ.ord.ToType] (hκ : κ.SharplyLT μ)
    (G : MorphismProperty C) [G.IsCardinalForSmallObjectArgument κ]
    (hsize : HasCardinalLT G.toSet μ)
    (hsource : ∀ a : G.toSet, IsCardinalPresentable a.1.left κ)
    (htarget : ∀ a : G.toSet, IsCardinalPresentable a.1.right κ)
    (hHom : ∀ P Q : C, IsCardinalPresentable P κ → IsCardinalPresentable Q κ →
      HasCardinalLT (P ⟶ Q) μ)
    {X Y : C} (p : X ⟶ Y) [IsCardinalPresentable X μ] [IsCardinalPresentable Y μ] :
    IsCardinalPresentable (Arrow.mk (ιObj G κ p)) μ ∧
      IsCardinalPresentable (Arrow.mk (πObj G κ p)) μ := by
  let : HasCardinalFilteredColimits C μ := HasCardinalFilteredColimits.of_le hκ.le
  let := isCardinalPresentable_smallObjectObj_of_sharplyLT hκ G hsize hsource htarget hHom p
  exact ⟨Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) _,
    Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) _⟩

/-- The actual iterated small-object functor on the arrow category preserves
`μ`-presentable objects. Its target is naturally isomorphic to the original
arrow's target. -/
theorem preservesCardinalPresentable_smallObjectIteration_of_sharplyLT
    {C : Type u} [Category.{w} C] {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular]
    [IsCardinalAccessibleCategory C κ] [OrderBot κ.ord.ToType] (hκ : κ.SharplyLT μ)
    (G : MorphismProperty C) [G.IsCardinalForSmallObjectArgument κ]
    (hsize : HasCardinalLT G.toSet μ)
    (hsource : ∀ a : G.toSet, IsCardinalPresentable a.1.left κ)
    (htarget : ∀ a : G.toSet, IsCardinalPresentable a.1.right κ)
    (hHom : ∀ P Q : C, IsCardinalPresentable P κ → IsCardinalPresentable Q κ →
      HasCardinalLT (P ⟶ Q) μ) : (iteration G κ).PreservesCardinalPresentable μ where
  le_inverseImage_isCardinalPresentable p hp := by
    let : IsCardinalAccessibleCategory C μ := hκ.isCardinalAccessibleCategory C
    let : IsCardinalPresentable p μ := hp
    let : IsCardinalPresentable ((iteration G κ).obj p).left μ :=
      isCardinalPresentable_smallObjectObj_of_sharplyLT hκ G hsize hsource htarget hHom p.hom
    let : IsCardinalPresentable ((iteration G κ).obj p).right μ :=
      isCardinalPresentable_of_iso (iterationObjRightIso G κ p) μ
    exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) ((iteration G κ).obj p).hom

end HigherToposTheory
