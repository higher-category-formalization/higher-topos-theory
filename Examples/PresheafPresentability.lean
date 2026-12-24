module

import HigherToposTheory.Chapter5.PresheafPresentability

/-!
# Examples and counterexamples for accessibility and presentability

Positive witnesses and negative separation controls for **HTT Example 5.4.2.7**,
**HTT Definition 5.5.0.1**, and **HTT Example 5.5.1.8**:

1. **Positive witnesses**:
   - `spaces.{0}` is `ℵ₀`-accessible, accessible, and presentable (and likewise for its one-step
     universe lift).
   - `printedPresheaves (Δ[1] : SSet.{0})` is `ℵ₀`-accessible, accessible, and presentable
     (and likewise for `PresheafAmbient.presheaves.{0, 2} (Δ[1] : SSet.{0})`).
2. **Negative control 1 (accessible, not presentable)**:
   - `nerve (ULift.{1} Empty)` is accessible (`IsAccessibleQuasicategory.{0, 1}`) because every
     `ℵ₀`-filtered simplicial set is nonempty, yet fails `IsPresentableQuasicategory.{0, 1}`
     because the empty diagram has no colimit cone in the empty quasicategory.
3. **Negative control 2 (neither accessible nor presentable)**:
   - The disjoint union `AllRegularOrdinals` of all `Type 0` regular initial ordinals
     `κ.ord.toType` is a `Type 1` poset whose nerve fails `HasSmallKappaFilteredColimits` at
     every regular cardinal `κ : Cardinal.{0}`, because the inclusion of `κ.ord.toType` is a
     `0`-small `κ`-filtered diagram with no upper bound. Thus `nerve AllRegularOrdinals` is
     neither accessible nor presentable.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Cardinal CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.PresheafPresentability

noncomputable section

/-! ### Positive witnesses -/

/-- `spaces.{0}` is `ℵ₀`-accessible (**HTT Example 5.4.2.7**). -/
theorem spaces_zero_aleph0_accessible :
    IsKappaAccessibleQuasicategory.{1, 0, 0} spaces.{0} Cardinal.aleph0.{0} :=
  isKappaAccessibleQuasicategory_spaces Cardinal.isRegular_aleph0

/-- `spaces.{0}` is accessible (**HTT Example 5.4.2.7**). -/
theorem spaces_zero_accessible :
    IsAccessibleQuasicategory.{0, 1} spaces.{0} :=
  isAccessibleQuasicategory_spaces

/-- `spaces.{0}` is presentable (**HTT Example 5.5.1.8**). -/
theorem spaces_zero_presentable :
    IsPresentableQuasicategory.{0, 1} spaces.{0} :=
  isPresentableQuasicategory_spaces

/-- The one-step lift of `spaces.{0}` is presentable. -/
theorem spaces_zero_ulift_presentable :
    IsPresentableQuasicategory.{0, 2} ((SSet.uliftFunctor.{2, 1}).obj spaces.{0}) :=
  isPresentableQuasicategory_spaces_ulift

/-- `printedPresheaves Δ[1]` is `ℵ₀`-accessible (**HTT Example 5.4.2.7**). -/
theorem presheaves_simplexOne_aleph0_accessible :
    IsKappaAccessibleQuasicategory.{1, 0, 0}
      (printedPresheaves (Δ[1] : SSet.{0})) Cardinal.aleph0.{0} :=
  isKappaAccessibleQuasicategory_printedPresheaves (Δ[1] : SSet.{0}) Cardinal.isRegular_aleph0

/-- `printedPresheaves Δ[1]` is presentable (**HTT Definition 5.5.0.1 / Example 5.4.2.7**). -/
theorem presheaves_simplexOne_presentable :
    IsPresentableQuasicategory.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) :=
  isPresentableQuasicategory_printedPresheaves (Δ[1] : SSet.{0})

/-- `PresheafAmbient.presheaves.{0, 2} Δ[1]` is presentable. -/
theorem presheavesAmbient_simplexOne_presentable :
    IsPresentableQuasicategory.{0, 2} (PresheafAmbient.presheaves.{0, 2} (Δ[1] : SSet.{0})) :=
  isPresentableQuasicategory_printedPresheaves_ulift (Δ[1] : SSet.{0})

/-! ### Negative control 1: accessible, not presentable -/

/-- The empty quasicategory in `SSet.{1}`, realized as `nerve (ULift.{1} Empty)`. -/
abbrev emptyQuasicategory : SSet.{1} := nerve (ULift.{1} Empty)

private theorem isEmpty_emptyQuasicategory_zero : IsEmpty (emptyQuasicategory _⦋0⦌) :=
  ⟨fun x ↦ (nerveEquiv x).down.elim⟩

private theorem nonempty_of_isKappaFiltered {K : SSet.{1}} {κ : Cardinal.{0}}
    (hK : IsKappaFiltered K κ) : Nonempty (K _⦋0⦌) := by
  have hEmptyCard : HasCardinalLT emptyQuasicategory.N κ := by
    have : IsEmpty emptyQuasicategory.N := ⟨fun x ↦ (x.simplex.obj 0).down.elim⟩
    exact hasCardinalLT_of_finite _ _ hK.2.1.aleph0_le
  let f : emptyQuasicategory ⟶ K :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ (x.obj 0).down.elim
      naturality := fun _ _ _ ↦ by
        ext x
        exact (x.obj 0).down.elim }
  obtain ⟨c, _⟩ := hK.2.2 hEmptyCard f
  exact ⟨c.app (op ⦋0⦌) (simplicialRightConeVertex emptyQuasicategory)⟩

/-- The empty quasicategory `nerve (ULift.{1} Empty)` is accessible: vacuously locally small
and `ℵ₀`-accessible because every `ℵ₀`-filtered simplicial set is nonempty. -/
theorem emptyQuasicategory_accessible :
    IsAccessibleQuasicategory.{0, 1} emptyQuasicategory := by
  refine ⟨fun x ↦ isEmpty_emptyQuasicategory_zero.elim x, Cardinal.aleph0.{0}, ?_⟩
  have hFilt : HasSmallKappaFilteredColimits.{1, 0, 0} emptyQuasicategory Cardinal.aleph0.{0} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} _ hK d ↦ ?_⟩
    obtain ⟨v⟩ := nonempty_of_isKappaFiltered hK
    exact isEmpty_emptyQuasicategory_zero.elim (d.app (op ⦋0⦌) v)
  have hSmall : FunctorToTypes.Small.{0} emptyQuasicategory := by
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      have : IsEmpty (emptyQuasicategory _⦋n⦌) :=
        ⟨fun x ↦ (x.obj 0).down.elim⟩
      infer_instance
  refine ⟨hFilt, emptyQuasicategory, inferInstance, hSmall, 𝟙 _, ?_, ?_, ?_⟩
  · rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    intro x
    exact isEmpty_emptyQuasicategory_zero.elim x
  · intro b
    exact isEmpty_emptyQuasicategory_zero.elim b
  · intro x
    exact isEmpty_emptyQuasicategory_zero.elim x

/-- The empty quasicategory is not presentable: the empty diagram has no colimit cone. -/
theorem emptyQuasicategory_not_presentable :
    ¬ IsPresentableQuasicategory.{0, 1} emptyQuasicategory := by
  intro hPres
  have hSmall : FunctorToTypes.Small.{0} emptyQuasicategory := by
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      have : IsEmpty (emptyQuasicategory _⦋n⦌) := ⟨fun x ↦ (x.obj 0).down.elim⟩
      infer_instance
  obtain ⟨q, _, _⟩ := hPres.2 (K := emptyQuasicategory) (𝟙 emptyQuasicategory)
  exact isEmpty_emptyQuasicategory_zero.elim
    (q.app (op ⦋0⦌) (simplicialRightConeVertex emptyQuasicategory))

/-! ### Negative control 2: neither accessible nor presentable -/

/-- The disjoint union of all `Type 0` regular initial ordinals, living in `Type 1`. -/
def AllRegularOrdinals : Type 1 :=
  Σ κ : {c : Cardinal.{0} // c.IsRegular}, κ.val.ord.ToType

private def allRegularOrdinalsLE (a b : AllRegularOrdinals) : Prop :=
  ∃ h : a.1 = b.1, h ▸ a.2 ≤ b.2

@[instance_reducible]
private def allRegularOrdinalsPartialOrder : PartialOrder AllRegularOrdinals where
  le := allRegularOrdinalsLE
  le_refl a := ⟨rfl, le_rfl⟩
  le_trans a b c := by
    rintro ⟨h1, hle1⟩ ⟨h2, hle2⟩
    rcases a with ⟨κ₁, x₁⟩
    rcases b with ⟨κ₂, x₂⟩
    rcases c with ⟨κ₃, x₃⟩
    dsimp only at h1 h2 hle1 hle2
    subst h1; subst h2
    exact ⟨rfl, le_trans hle1 hle2⟩
  le_antisymm a b := by
    rintro ⟨h1, hle1⟩ ⟨h2, hle2⟩
    rcases a with ⟨κ₁, x₁⟩
    rcases b with ⟨κ₂, x₂⟩
    dsimp only at h1 hle1 hle2
    subst h1
    congr 1
    exact le_antisymm hle1 hle2

private def allRegularOrdinalsNerve : SSet.{1} :=
  @nerve AllRegularOrdinals (letI := allRegularOrdinalsPartialOrder; inferInstance)

set_option backward.isDefEq.respectTransparency false in
private theorem allRegularOrdinals_not_hasSmallKappaFilteredColimits (κ : Cardinal.{0}) :
    ¬ HasSmallKappaFilteredColimits.{1, 0, 0} allRegularOrdinalsNerve κ := by
  let : PartialOrder AllRegularOrdinals := allRegularOrdinalsPartialOrder
  intro hFilt
  have hκ : κ.IsRegular := hFilt.isRegular
  have hCof : Order.cof κ.ord.ToType = κ := by
    rw [Ordinal.cof_toType, hκ.cof_ord]
  let P := ULift.{1} κ.ord.ToType
  have hSmallP : FunctorToTypes.Small.{0} (nerve P) := by
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      exact small_of_injective
        (f := fun (c : (nerve P) _⦋n⦌) (i : Fin (n + 1)) ↦ (c.obj i).down)
        (fun c₁ c₂ h ↦ ComposableArrows.ext (fun i ↦ ULift.down_injective (congrFun h i))
          (by subsingleton))
  have hUpper : ∀ S : Set P, HasCardinalLT S κ → ∃ u : P, ∀ x ∈ S, x ≤ u := by
    intro S hS
    let S₀ : Set κ.ord.ToType := ULift.down '' S
    have hS₀ : #S₀ < Order.cof κ.ord.ToType := by
      rw [hCof]
      have hCardS : #S < Cardinal.lift.{1} κ :=
        (hasCardinalLT_iff_cardinal_mk_lt S (Cardinal.lift.{1} κ)).1
          ((hasCardinalLT_lift_iff S κ).2 hS)
      have hEq : Cardinal.lift.{1} #S₀ = #S := by
        rw [← Cardinal.mk_uLift]
        exact Cardinal.mk_congr
          { toFun := fun x ↦ ⟨ULift.up x.down.val, by
              rcases x.down.property with ⟨y, hy, hyEq⟩
              simpa [← hyEq] using hy⟩
            invFun := fun y ↦ ULift.up ⟨y.val.down, ⟨y.val, y.property, rfl⟩⟩
            left_inv := fun x ↦ by cases x; rfl
            right_inv := fun y ↦ by cases y; rfl }
      exact Cardinal.lift_lt.1 (hEq.symm ▸ hCardS)
    have hNotCof : ¬ _root_.IsCofinal S₀ := fun hcof ↦ (Order.cof_le hcof).not_gt hS₀
    simp only [_root_.IsCofinal, not_forall, not_exists, not_and] at hNotCof
    obtain ⟨u₀, hu₀⟩ := hNotCof
    refine ⟨ULift.up u₀, fun x hx ↦ ?_⟩
    exact le_of_lt (lt_of_not_ge (hu₀ x.down ⟨x, hx, rfl⟩))
  have hKfilt : IsKappaFiltered (nerve P) κ :=
    (isKappaFiltered_iff_shared (nerve P) κ).2
      (LeanFormalizations.Quasicategories.isKappaFiltered_nerve_of_upperBounds hκ hUpper)
  let inclMono : P →o AllRegularOrdinals :=
    ⟨fun x ↦ ⟨⟨κ, hκ⟩, x.down⟩, fun _ _ h ↦ ⟨rfl, h⟩⟩
  let d : nerve P ⟶ allRegularOrdinalsNerve := nerveMap inclMono.monotone.functor
  obtain ⟨c, hcBase, _⟩ := hFilt.exists_colimit hKfilt d
  let top : AllRegularOrdinals := nerveEquiv (colimitConeApex c)
  have hBound : ∀ x : P, inclMono x ≤ top := by
    intro x
    let vx : (Δ[0] : SSet.{1}) ⟶ nerve P := SSet.const (nerveEquiv.symm x)
    let eJoin : (Δ[1] : SSet.{1}) ⟶ simplicialRightCone (nerve P) :=
      (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map vx
    have hInlEq : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
      ext i; fin_cases i; rfl
    have hInrEq : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
      ext i; fin_cases i; rfl
    have hSrc : stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (eJoin ≫ c) =
        SSet.const (d.app (op ⦋0⦌) (nerveEquiv.symm x)) := by
      have h1 : stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (simplicialJoinStdIso.{1} 0 0).inv =
          simplicialRightConeDiagram.app (Δ[0] : SSet.{1}) := by
        rw [Iso.comp_inv_eq, ← hInlEq]
        exact (simplicialJoinStdIso_inl.{1} 0 0).symm
      rw [← Category.assoc]
      dsimp only [eJoin]
      rw [← Category.assoc, h1]
      change (simplicialRightConeDiagram.app (Δ[0] : SSet.{1}) ≫
        simplicialRightConeFunctor.map vx) ≫ c = _
      rw [← simplicialRightConeDiagram.naturality vx, Category.assoc]
      change vx ≫ (simplicialRightConeDiagram.app (nerve P) ≫ c) = _
      rw [hcBase]
      exact SSet.const_comp _ _
    have hTgt : stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (eJoin ≫ c) =
        SSet.const (colimitConeApex c) := by
      have h0 : stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (simplicialJoinStdIso.{1} 0 0).inv =
          simplicialRightConePoint.app (Δ[0] : SSet.{1}) := by
        rw [Iso.comp_inv_eq, ← hInrEq]
        exact (simplicialJoinStdIso_inr.{1} 0 0).symm
      have hPt : simplicialRightConePoint.app (Δ[0] : SSet.{1}) ≫ simplicialRightConeFunctor.map vx =
          simplicialRightConePoint.app (nerve P) := by
        have hnat := simplicialRightConePoint.naturality vx
        simpa using hnat.symm
      rw [← Category.assoc]
      dsimp only [eJoin]
      rw [← Category.assoc, h0]
      change (simplicialRightConePoint.app (Δ[0] : SSet.{1}) ≫ simplicialRightConeFunctor.map vx) ≫ c = _
      rw [hPt]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    let edge : allRegularOrdinalsNerve _⦋1⦌ := SSet.yonedaEquiv (eJoin ≫ c)
    have hMapYoneda (f : ⦋0⦌ ⟶ ⦋1⦌) :
        SSet.yonedaEquiv (stdSimplex.map f ≫ (eJoin ≫ c)) =
          allRegularOrdinalsNerve.map f.op edge := by
      have hNat := ConcreteCategory.congr_hom ((eJoin ≫ c).naturality f.op)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})))
      have hApp : (stdSimplex.map f).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1}))) =
          (Δ[1] : SSet.{1}).map f.op (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1}))) := by
        apply ULift.down_injective
        change 𝟙 ⦋0⦌ ≫ f = f ≫ 𝟙 ⦋1⦌
        rw [Category.id_comp, Category.comp_id]
      rw [SSet.yonedaEquiv_comp]
      change (eJoin ≫ c).app (op ⦋0⦌)
        ((stdSimplex.map f).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1})))) = _
      rw [hApp]
      exact hNat
    have hObj0 : edge.obj 0 = inclMono x := by
      have h := (hMapYoneda (SimplexCategory.δ 1)).symm.trans
        ((congrArg SSet.yonedaEquiv hSrc).trans (SSet.yonedaEquiv_const _))
      exact congrArg nerveEquiv h
    have hObj1 : edge.obj 1 = top := by
      have h := (hMapYoneda (SimplexCategory.δ 0)).symm.trans
        ((congrArg SSet.yonedaEquiv hTgt).trans (SSet.yonedaEquiv_const _))
      exact congrArg nerveEquiv h
    have hHom : edge.obj 0 ⟶ edge.obj 1 := edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    rw [hObj0, hObj1] at hHom
    exact leOfHom hHom
  have hNonempty : Nonempty κ.ord.ToType :=
    Order.cof_ne_zero_iff.1 (by
      rw [hCof]
      exact ne_of_gt (Cardinal.aleph0_pos.trans_le hκ.aleph0_le))
  obtain ⟨x0⟩ := hNonempty
  obtain ⟨hEqκ, _⟩ := hBound (ULift.up x0)
  rcases top with ⟨κTop, topOrd⟩
  dsimp only [inclMono] at hEqκ
  subst hEqκ
  have hTop : IsTop topOrd := fun a ↦ by
    obtain ⟨_, hLe⟩ := hBound (ULift.up a)
    exact hLe
  have hCofOne : Order.cof κ.ord.ToType = 1 := Order.cof_eq_one_iff.2 ⟨topOrd, hTop⟩
  rw [hCof] at hCofOne
  have hLt : (1 : Cardinal.{0}) < κ :=
    (Cardinal.one_lt_aleph0).trans_le hκ.aleph0_le
  exact hLt.ne' hCofOne

/-- `nerve AllRegularOrdinals` is not accessible (fails `κ`-filtered colimits at every
regular cardinal `κ : Cardinal.{0}`). -/
theorem allRegularOrdinals_not_accessible :
    ¬ IsAccessibleQuasicategory.{0, 1} allRegularOrdinalsNerve := by
  rintro ⟨_, κ, hCol, _⟩
  exact allRegularOrdinals_not_hasSmallKappaFilteredColimits κ hCol

/-- `nerve AllRegularOrdinals` is not presentable. -/
theorem allRegularOrdinals_not_presentable :
    ¬ IsPresentableQuasicategory.{0, 1} allRegularOrdinalsNerve :=
  fun h ↦ allRegularOrdinals_not_accessible h.1

end

end HigherToposTheory.Examples.PresheafPresentability
