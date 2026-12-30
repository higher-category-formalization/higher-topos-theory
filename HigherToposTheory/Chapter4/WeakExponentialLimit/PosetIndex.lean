module

public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import LeanFormalizations.Quasicategories.TwistedArrow

/-!
# The poset in HTT Proposition A.3.6.15

The index of the original evaluation is the right-fibration twisted arrow
simplicial set of the nerve of the opposite poset.
-/

public section

open CategoryTheory Limits Opposite OrderDual SSet
open AugmentedSimplexCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

/-- The printed indexing poset, with the inherited order from `Aᵒᵈ × A`. -/
abbrev Index (A : Type u) [PartialOrder A] :=
  {p : Aᵒᵈ × A // p.2 ≤ ofDual p.1}

variable {A : Type u} [PartialOrder A]

/-- The projection on the argument of `Z`. -/
@[expose] def first : Index A ⥤ Aᵒᵖ where
  obj p := op (ofDual p.val.1)
  map f := (homOfLE (leOfHom f).1).op

/-- The projection on the argument of `Y`. -/
@[expose] def second : Index A ⥤ A where
  obj p := p.val.2
  map f := homOfLE (leOfHom f).2

/-- The index of the original diagonal evaluation at `a`. -/
@[expose] def diagonal (a : A) : Index A := ⟨(toDual a, a), le_rfl⟩

noncomputable section

private abbrev Vertices (d : SimplexCategory) :=
  Fin ((twistedArrowOrdinal.obj d).len + 1)

private def left {d : SimplexCategory} (i : Fin (d.len + 1)) : Vertices d :=
  (inl' d d).toOrderHom i

private def right {d : SimplexCategory} (i : Fin (d.len + 1)) : Vertices d :=
  (inr' d d).toOrderHom i.rev

private theorem left_val {d : SimplexCategory} (i : Fin (d.len + 1)) :
    (left (d := d) i).val = i.val :=
  congrArg Fin.val (inl'_eval d d i)

private theorem right_val {d : SimplexCategory} (i : Fin (d.len + 1)) :
    (right (d := d) i).val = d.len + d.len + 1 - i.val := by
  unfold right
  rw [inr'_eval]
  change d.len + 1 + i.rev.val = _
  rw [Fin.val_rev]
  omega

private theorem left_mono {d : SimplexCategory} : Monotone (left (d := d)) :=
  (inl' d d).toOrderHom.monotone

private theorem right_anti {d : SimplexCategory} : Antitone (right (d := d)) :=
  fun _ _ h ↦ (inr' d d).toOrderHom.monotone (Fin.rev_le_rev.mpr h)

private theorem left_le_right {d : SimplexCategory} (i j : Fin (d.len + 1)) :
    left i ≤ right j := by
  change (left (d := d) i).val ≤ (right (d := d) j).val
  rw [left_val, right_val]
  omega

private def split {d : SimplexCategory} (s : ComposableArrows Aᵒᵖ
    (twistedArrowOrdinal.obj d).len) : ComposableArrows (Index A) d.len :=
  (show Monotone (fun i : Fin (d.len + 1) ↦
    (⟨(toDual (s.obj (left i)).unop, (s.obj (right i)).unop),
      leOfHom (s.map (homOfLE (left_le_right i i))).unop⟩ : Index A)) by
    intro i j h
    exact ⟨leOfHom (s.map (homOfLE (left_mono h))).unop,
      leOfHom (s.map (homOfLE (right_anti h))).unop⟩).functor

private def joinVertex {d : SimplexCategory} (s : ComposableArrows (Index A) d.len)
    (k : Vertices d) : Aᵒᵈ :=
  if h : k.val ≤ d.len then
    (s.obj ⟨k.val, by omega⟩).val.1
  else
    toDual (s.obj ⟨d.len + d.len + 1 - k.val, by omega⟩).val.2

private theorem joinVertex_mono {d : SimplexCategory}
    (s : ComposableArrows (Index A) d.len) : Monotone (joinVertex s) := by
  intro i j hij
  change i.val ≤ j.val at hij
  unfold joinVertex
  split_ifs with hi hj hj
  · exact (leOfHom (s.map (homOfLE hij))).1
  · let last : Fin (d.len + 1) := Fin.last d.len
    have h₁ : (⟨i.val, by omega⟩ : Fin (d.len + 1)) ≤ last := Fin.le_last _
    have h₂ : (⟨d.len + d.len + 1 - j.val, by omega⟩ : Fin (d.len + 1)) ≤ last :=
      Fin.le_last _
    exact (leOfHom (s.map (homOfLE h₂))).2.trans
      ((s.obj last).property.trans (leOfHom (s.map (homOfLE h₁))).1)
  · omega
  · exact (leOfHom (s.map (homOfLE (show
      (⟨d.len + d.len + 1 - j.val, by omega⟩ : Fin (d.len + 1)) ≤
      ⟨d.len + d.len + 1 - i.val, by omega⟩ from by
        change d.len + d.len + 1 - j.val ≤ d.len + d.len + 1 - i.val
        omega)))).2

private theorem joinVertex_left {d : SimplexCategory}
    (s : ComposableArrows (Index A) d.len) (i : Fin (d.len + 1)) :
    joinVertex s (left i) = (s.obj i).val.1 := by
  unfold joinVertex
  rw [dite_eq_left (by rw [left_val]; omega)]
  exact congrArg (fun j ↦ (s.obj j).val.1) (Fin.ext (left_val i))

private theorem joinVertex_right {d : SimplexCategory}
    (s : ComposableArrows (Index A) d.len) (i : Fin (d.len + 1)) :
    joinVertex s (right i) = toDual (s.obj i).val.2 := by
  unfold joinVertex
  rw [dite_eq_right (by rw [right_val]; omega)]
  apply congrArg (fun j ↦ toDual (s.obj j).val.2)
  apply Fin.ext
  change d.len + d.len + 1 - (right i).val = _
  rw [right_val]
  omega

private theorem vertices_cases {d : SimplexCategory} (k : Vertices d) :
    (∃ i, left i = k) ∨ (∃ i, right i = k) := by
  by_cases hk : k.val ≤ d.len
  · exact Or.inl ⟨⟨k.val, by omega⟩, Fin.ext (left_val _)⟩
  · refine Or.inr ⟨⟨d.len + d.len + 1 - k.val, by omega⟩, Fin.ext ?_⟩
    have hlt : k.val < d.len + d.len + 2 := by
      simpa [twistedArrowOrdinal, tensorObjOf, Nat.add_assoc] using k.isLt
    rw [right_val]
    change d.len + d.len + 1 - (d.len + d.len + 1 - k.val) = k.val
    omega

private def join {d : SimplexCategory} (s : ComposableArrows (Index A) d.len) :
    ComposableArrows Aᵒᵖ (twistedArrowOrdinal.obj d).len where
  obj k := op (ofDual (joinVertex s k))
  map f := (homOfLE (joinVertex_mono s (leOfHom f))).op

private def splitEquiv (d : SimplexCategory) :
    ComposableArrows Aᵒᵖ (twistedArrowOrdinal.obj d).len ≃
      ComposableArrows (Index A) d.len where
  toFun := split
  invFun := join
  left_inv s := by
    apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
    intro i
    rcases vertices_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact congrArg (fun x ↦ op (ofDual x)) (joinVertex_left (split s) j)
    · exact congrArg (fun x ↦ op (ofDual x)) (joinVertex_right (split s) j)
  right_inv s := by
    apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
    intro i
    apply Subtype.ext
    exact Prod.ext (joinVertex_left s i) (congrArg ofDual (joinVertex_right s i))

private theorem map_left {d e : SimplexCategory} (f : d ⟶ e) (i : Fin (d.len + 1)) :
    (twistedArrowOrdinal.map f).toOrderHom (left i) = left (f.toOrderHom i) :=
  congrArg (fun g : d ⟶ twistedArrowOrdinal.obj e ↦ g.toOrderHom i)
    (inl_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e)
      f (SimplexCategory.rev.map f))

private theorem map_right {d e : SimplexCategory} (f : d ⟶ e) (i : Fin (d.len + 1)) :
    (twistedArrowOrdinal.map f).toOrderHom (right i) = right (f.toOrderHom i) := by
  have h := congrArg (fun g : d ⟶ twistedArrowOrdinal.obj e ↦ g.toOrderHom i.rev)
    (inr_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e)
      f (SimplexCategory.rev.map f))
  change _ = (inr' e e).toOrderHom ((SimplexCategory.rev.map f).toOrderHom i.rev) at h
  rwa [SimplexCategory.rev_map_apply, Fin.rev_rev] at h

/-- An isomorphism with the actual edgewise subdivision in the right-fibration convention. -/
def twistedIndexIso (A : Type u) [PartialOrder A] :
    twistedArrow (nerve Aᵒᵖ) ≅ nerve (Index A) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso (splitEquiv d.unop)) (by
    rintro ⟨d⟩ ⟨e⟩ ⟨f⟩
    apply ConcreteCategory.hom_ext
    intro s
    apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
    intro i
    apply Subtype.ext
    exact Prod.ext
      (congrArg (fun j ↦ toDual (s.obj j).unop) (map_left f i))
      (congrArg (fun j ↦ (s.obj j).unop) (map_right f i)))

/-- The two labels in each degree are the actual source and reversed
target blocks of the subdivided simplex. -/
theorem twistedIndexIso_hom_app_obj {d : SimplexCategory}
    (x : (twistedArrow (nerve Aᵒᵖ)).obj (op d)) (i : Fin (d.len + 1)) :
    (((twistedIndexIso A).hom.app (op d) x).obj i).val =
      (toDual (x.obj ((inl' d d).toOrderHom i)).unop,
        (x.obj ((inr' d d).toOrderHom i.rev)).unop) := by
  rfl

/-- The inverse chart identifies the first leg with the source of the twisted arrow. -/
@[reassoc]
theorem twistedIndexIso_inv_source :
    (twistedIndexIso A).inv ≫ twistedArrowSource (nerve Aᵒᵖ) = nerveMap (first (A := A)) := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  exact congrArg (fun x ↦ op (ofDual x)) (joinVertex_left s i)

/-- Regard the covariant second leg as taking values in the double opposite. -/
@[expose] def secondOp : Index A ⥤ (Aᵒᵖ)ᵒᵖ where
  obj p := op (op (second.obj p))
  map f := (second.map f).op.op

/-- The inverse chart identifies the second leg with the opposite target of the twisted arrow. -/
@[reassoc]
theorem twistedIndexIso_inv_target :
    (twistedIndexIso A).inv ≫ twistedArrowTarget (nerve Aᵒᵖ) =
      nerveMap (secondOp (A := A)) ≫ (nerveOpIso Aᵒᵖ).hom := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply SSet.opObjEquiv.injective
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, twistedArrowTarget_app]
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  refine Eq.trans ?_ (nerveOpIso_hom_app_obj Aᵒᵖ
    ((nerveMap (secondOp (A := A))).app (op ⦋n⦌) s) i).symm
  change op (ofDual (joinVertex s ((inr' ⦋n⦌ ⦋n⦌).toOrderHom i))) =
    op ((s.obj i.rev).val.2)
  rw [show (inr' ⦋n⦌ ⦋n⦌).toOrderHom i = right (d := ⦋n⦌) i.rev by simp [right]]
  exact congrArg (fun x ↦ op (ofDual x)) (joinVertex_right s i.rev)

/-- The chart sends the identity arrow to the original diagonal label. -/
@[simp]
theorem twistedIndexIso_hom_diagonal (a : A) :
    (twistedIndexIso A).hom.app (op ⦋0⦌) (ComposableArrows.mk₁ (𝟙 (op a))) =
      ComposableArrows.mk₀ (diagonal a) := by
  apply ComposableArrows.ext₀
  rfl

end

end HigherToposTheory.WeakExponentialLimit
