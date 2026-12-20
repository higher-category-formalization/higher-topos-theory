module

import HigherToposTheory.Chapter1.CellTreeRootDescent
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Data.Set.Finite.Basic

/-!
# Examples for compact-root descent of small cell trees (HTT Lemma A.1.5.11)

1. **Positive witness**: Over the infinite (non-`ℵ₀`-compact) root `ℕ` in `Type 0`,
   attaching a single finite cell `Unit ⟶ Bool` (`() ↦ false`) at `0 : ℕ` yields a
   `1`-vertex cell tree `singleTree` whose root descends via `CellTree.exists_rootDescent`
   to a genuinely finite root `X'` equipped with `f : X' ⟶ ℕ`, a descended cell tree `T'`,
   a pushout square `D.totalIsPushout` on total colimits, and `0 ∈ Set.range f`.
2. **Negative control**: Over the same root `ℕ`, an infinite discrete cell tree indexed by
   `ℕ` (violating `HasCardinalLT A ℵ₀`) attaching the same finite cell `Unit ⟶ Bool` at
   every `n : ℕ` has no `ℵ₀`-compact root descent (`IsEmpty (infiniteTree.RootDescent ℵ₀)`),
   demonstrating that the `κ`-smallness hypothesis on `A` cannot be dropped.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open HigherToposTheory

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace CellTreeRootDescentExamples

/-! ### Shared cell, pushout, and empty-predecessor range extraction -/

private def unitToBool : (Unit : Type) ⟶ Bool := ↾fun _ ↦ false

private def attachAt (n : Nat) : (Unit : Type) ⟶ Nat := ↾fun _ ↦ n

private def cellLegAt (n : Nat) : (Bool : Type) ⟶ Nat ⊕ Unit :=
  ↾fun b ↦ if b then Sum.inr () else Sum.inl n

private def inlNat : (Nat : Type) ⟶ Nat ⊕ Unit := ↾Sum.inl

private theorem attachPushout (n : Nat) :
    IsPushout unitToBool (attachAt n) (cellLegAt n) inlNat := by
  refine IsPushout.of_isColimit' ⟨by ext u; rfl⟩
    (PushoutCocone.IsColimit.mk _
      (fun s ↦ ↾Sum.elim s.inr (fun _ ↦ s.inl true)) ?_ ?_ ?_)
  · intro s
    ext b
    cases b with
    | false => exact (ConcreteCategory.congr_hom s.condition ()).symm
    | true => rfl
  · intro s
    rfl
  · intro s m hm₁ hm₂
    ext x
    cases x with
    | inl k => exact ConcreteCategory.congr_hom hm₂ k
    | inr u => exact ConcreteCategory.congr_hom hm₁ true

private noncomputable def emptyPredColimit {X : Type} {A : Type} [PartialOrder A]
    (D : A ⥤ Under X) (a : A) (hEmpty : IsEmpty (Set.Iio a)) :
    ColimitCocone (CellTree.restrict D (Set.Iio a)) where
  cocone :=
    { pt := Under.mk (𝟙 X)
      ι :=
        { app := fun b ↦ (hEmpty.false b).elim
          naturality := fun b _ _ ↦ (hEmpty.false b).elim } }
  isColimit :=
    { desc := fun s ↦ Under.mkIdInitial.to s.pt
      fac := fun _ b ↦ (hEmpty.false b).elim
      uniq := fun _ _ _ ↦ Under.mkIdInitial.hom_ext _ _ }

private noncomputable def emptyPredIso {X : Type} {A : Type} [PartialOrder A]
    (D : A ⥤ Under X) (a : A) (hEmpty : IsEmpty (Set.Iio a)) :
    Under.mk (𝟙 X) ≅ colimit (CellTree.restrict D (Set.Iio a)) :=
  (colimit.isoColimitCocone (emptyPredColimit D a hEmpty)).symm

set_option backward.isDefEq.respectTransparency false in
/-- If a vertex `a` has no strict predecessors and attaches `Unit` at `n : ℕ`, then any
`RootDescent` must hit `n` in the range of `D.rootMap`. -/
private theorem mem_range_of_empty_pred {A : Type} [PartialOrder A] [WellFoundedLT A]
    {S : MorphismProperty Type} {T : CellTree S (Nat : Type) A}
    (D : T.RootDescent Cardinal.aleph0) (a : A) (hEmpty : IsEmpty (Set.Iio a))
    (hSrcT : T.cellSource a = Unit) (n : Nat)
    (hAttT : (eqToHom hSrcT.symm ≫ T.attach a ≫ (emptyPredIso T.diagram a hEmpty).inv.right) () = n) :
    n ∈ Set.range D.rootMap := by
  let eD : Under.mk (𝟙 D.root) ≅ colimit (CellTree.restrict D.tree.diagram (Set.Iio a)) :=
    emptyPredIso D.tree.diagram a hEmpty
  let eT : Under.mk (𝟙 (Nat : Type)) ≅ colimit (CellTree.restrict T.diagram (Set.Iio a)) :=
    emptyPredIso T.diagram a hEmpty
  have hSrc : D.tree.cellSource a = Unit := (D.cellSource_eq a).trans hSrcT
  let x0 : D.root := (D.tree.attach a ≫ eD.inv.right) ((eqToHom hSrc.symm) ())
  refine ⟨x0, ?_⟩
  have hPush :
      pushout.inl (colimit (CellTree.restrict D.tree.diagram (Set.Iio a))).hom D.rootMap ≫
          (D.colimitIso (Set.Iio a)).hom.right ≫ eT.inv.right =
        eD.inv.right ≫ D.rootMap := by
    let hP : (Under.pushout D.rootMap).obj (Under.mk (𝟙 D.root)) ≅ Under.mk (𝟙 (Nat : Type)) :=
      (Under.pushout D.rootMap).mapIso eD ≪≫ D.colimitIso (Set.Iio a) ≪≫ eT.symm
    have hEqP : hP.hom = Under.homMk (pushout.desc D.rootMap (𝟙 (Nat : Type)) (Category.id_comp _))
        (pushout.inr_desc _ _ _) := by
      apply (isColimitOfPreserves (Under.pushout D.rootMap) Under.mkIdInitial).hom_ext
      intro j
      exact j.as.elim
    have hInlP : pushout.inl (𝟙 D.root) D.rootMap ≫ hP.hom.right = D.rootMap := by
      rw [hEqP]
      exact pushout.inl_desc _ _ _
    have hNat : eD.hom.right ≫
          pushout.inl (colimit (CellTree.restrict D.tree.diagram (Set.Iio a))).hom D.rootMap =
        pushout.inl (𝟙 D.root) D.rootMap ≫ ((Under.pushout D.rootMap).map eD.hom).right :=
      (pushout.inl_desc _ _ _).symm
    calc pushout.inl _ D.rootMap ≫ (D.colimitIso (Set.Iio a)).hom.right ≫ eT.inv.right
        = eD.inv.right ≫ eD.hom.right ≫ pushout.inl _ D.rootMap ≫
            (D.colimitIso (Set.Iio a)).hom.right ≫ eT.inv.right := by
          rw [← Category.assoc, ← Category.assoc, ← Under.comp_right, Iso.inv_hom_id,
            Under.id_right, Category.id_comp]
      _ = eD.inv.right ≫ pushout.inl (𝟙 D.root) D.rootMap ≫ hP.hom.right := by
          rw [← Category.assoc eD.hom.right, hNat]
          simp only [hP, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Under.comp_right,
            Category.assoc]
      _ = eD.inv.right ≫ D.rootMap := by rw [hInlP]
  have hEval := congrArg (fun m ↦ (eqToHom hSrc.symm ≫ m ≫ eT.inv.right) ()) (D.attach_eq a)
  dsimp only [CellTree.baseChange, CellTree.RootDescent.colimitIso, Iso.trans_hom,
    Under.comp_right] at hEval hPush
  have hRHS :
      (eqToHom hSrc.symm ≫ (eqToHom (D.cellSource_eq a) ≫ T.attach a) ≫ eT.inv.right) () = n := by
    rw [← Category.assoc, ← Category.assoc, eqToHom_trans]
    simpa only [Category.assoc] using hAttT
  rw [hRHS] at hEval
  have hLHS :
      (eqToHom hSrc.symm ≫
        (D.tree.attach a ≫
          pushout.inl (colimit (CellTree.restrict D.tree.diagram (Set.Iio a))).hom D.rootMap ≫
          (D.tree.baseChangeColimitIso D.rootMap (Set.Iio a)).hom.right) ≫
        (HasColimit.isoOfNatIso (Functor.isoWhiskerLeft
          (show Monotone ((↑) : Set.Iio a → A) from fun _ _ h ↦ h).functor
          D.diagramIso)).hom.right ≫ eT.inv.right) () = D.rootMap x0 := by
    have hAssoc :
        (D.tree.attach a ≫
          pushout.inl (colimit (CellTree.restrict D.tree.diagram (Set.Iio a))).hom D.rootMap ≫
          (D.tree.baseChangeColimitIso D.rootMap (Set.Iio a)).hom.right) ≫
        (HasColimit.isoOfNatIso (Functor.isoWhiskerLeft
          (show Monotone ((↑) : Set.Iio a → A) from fun _ _ h ↦ h).functor
          D.diagramIso)).hom.right ≫ eT.inv.right =
        D.tree.attach a ≫ eD.inv.right ≫ D.rootMap := by
      simp only [Category.assoc] at hPush ⊢
      exact congrArg (D.tree.attach a ≫ ·) hPush
    rw [hAssoc]
    rfl
  rw [← hLHS, ← hEval]
  simp only [Category.assoc]

/-! ### Positive witness: `1`-vertex cell tree over infinite root `ℕ` -/

private def singleDiagram : Unit ⥤ Under (Nat : Type) where
  obj _ := Under.mk inlNat
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp _).symm

private theorem unit_Iio_isEmpty (a : Unit) : IsEmpty (Set.Iio a) :=
  ⟨fun b ↦ lt_irrefl a (by cases a; cases b.1; exact b.2)⟩

private noncomputable def singleTree :
    CellTree (ofHoms (fun _ : Unit ↦ unitToBool)) (Nat : Type) Unit where
  diagram := singleDiagram
  cellSource _ := Unit
  cellTarget _ := Bool
  cell _ := unitToBool
  cell_mem _ := .mk ()
  attach a := attachAt 0 ≫ (emptyPredIso singleDiagram a (unit_Iio_isEmpty a)).hom.right
  cellMap _ := cellLegAt 0
  isPushout a := by
    let e := emptyPredIso singleDiagram a (unit_Iio_isEmpty a)
    refine (attachPushout 0).of_iso (Iso.refl _) (Iso.refl _) ((Under.forget _).mapIso e)
      (Iso.refl _) (by simp)
      (by dsimp [e]; exact (Category.id_comp _).symm)
      rfl ?_
    have hW : (e.hom ≫ CellTree.latchingMap singleDiagram a).right = inlNat :=
      congrArg Under.Hom.right
        (Under.mkIdInitial.hom_ext (e.hom ≫ CellTree.latchingMap singleDiagram a)
          (Under.homMk inlNat (Category.id_comp _)))
    exact (Category.comp_id inlNat).trans
      (show inlNat = ((Under.forget _).mapIso e).hom ≫ (CellTree.latchingMap singleDiagram a).right from
        hW.symm)

/-- Positive witness for HTT Lemma A.1.5.11: the `1`-vertex cell tree over the infinite root `ℕ`
attaching `Unit ⟶ Bool` at `0 : ℕ` descends to a finite root `X'` with `0 ∈ Set.range f` and a
pushout square on total colimits. -/
example :
    ∃ (D : singleTree.RootDescent Cardinal.aleph0),
      Finite D.root ∧
      (0 : Nat) ∈ Set.range D.rootMap ∧
      IsPushout (colimit (CellTree.restrict D.tree.diagram Set.univ)).hom D.rootMap
        (pushout.inl (colimit (CellTree.restrict D.tree.diagram Set.univ)).hom D.rootMap ≫
          (D.colimitIso Set.univ).hom.right)
        (colimit (CellTree.restrict singleTree.diagram Set.univ)).hom := by
  have hUnitSmall : HasCardinalLT Unit Cardinal.aleph0 :=
    (hasCardinalLT_aleph0_iff Unit).2 inferInstance
  have hSource : ∀ a : Unit, IsCardinalPresentable (singleTree.cellSource a) Cardinal.aleph0 :=
    fun _ ↦ hUnitSmall.isCardinalPresentable
  obtain ⟨D⟩ := singleTree.exists_rootDescent hUnitSmall hSource
  refine ⟨D, (hasCardinalLT_aleph0_iff _).1 ((Types.isCardinalPresentable_iff _).1 D.presentable),
    ?_, D.totalIsPushout⟩
  refine mem_range_of_empty_pred D () (unit_Iio_isEmpty ()) rfl 0 ?_
  change (attachAt 0 ≫ (emptyPredIso singleDiagram () (unit_Iio_isEmpty ())).hom.right ≫
    (emptyPredIso singleDiagram () (unit_Iio_isEmpty ())).inv.right) () = (0 : Nat)
  rw [← Under.comp_right, Iso.hom_inv_id]
  rfl

/-! ### Negative control: dropping `HasCardinalLT A ℵ₀` breaks compact-root descent -/

private structure DiscreteNat where
  val : Nat
  deriving DecidableEq

private instance : PartialOrder DiscreteNat where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

private theorem discreteNat_not_lt (a b : DiscreteNat) : ¬ a < b := fun h ↦ h.2 h.1.symm

private instance : WellFoundedLT DiscreteNat :=
  ⟨fun a ↦ Acc.intro a (fun b h ↦ (discreteNat_not_lt b a h).elim)⟩

private theorem discreteNat_Iio_isEmpty (a : DiscreteNat) : IsEmpty (Set.Iio a) :=
  ⟨fun b ↦ discreteNat_not_lt b.1 a b.2⟩

private def infiniteDiagram : DiscreteNat ⥤ Under (Nat : Type) where
  obj _ := Under.mk inlNat
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp _).symm

private noncomputable def infiniteTree :
    CellTree (ofHoms (fun _ : Unit ↦ unitToBool)) (Nat : Type) DiscreteNat where
  diagram := infiniteDiagram
  cellSource _ := Unit
  cellTarget _ := Bool
  cell _ := unitToBool
  cell_mem _ := .mk ()
  attach a := attachAt a.val ≫ (emptyPredIso infiniteDiagram a (discreteNat_Iio_isEmpty a)).hom.right
  cellMap a := cellLegAt a.val
  isPushout a := by
    let e := emptyPredIso infiniteDiagram a (discreteNat_Iio_isEmpty a)
    refine (attachPushout a.val).of_iso (Iso.refl _) (Iso.refl _) ((Under.forget _).mapIso e)
      (Iso.refl _) (by simp)
      (by dsimp [e]; exact (Category.id_comp _).symm)
      rfl ?_
    have hW : (e.hom ≫ CellTree.latchingMap infiniteDiagram a).right = inlNat :=
      congrArg Under.Hom.right
        (Under.mkIdInitial.hom_ext (e.hom ≫ CellTree.latchingMap infiniteDiagram a)
          (Under.homMk inlNat (Category.id_comp _)))
    exact (Category.comp_id inlNat).trans
      (show inlNat = ((Under.forget _).mapIso e).hom ≫ (CellTree.latchingMap infiniteDiagram a).right from
        hW.symm)

/-- Negative control: `infiniteTree` has every cell source `Unit` (`ℵ₀`-compact), yet because its
index poset `DiscreteNat` is not `ℵ₀`-small, it admits no `ℵ₀`-compact root descent. -/
example : IsEmpty (infiniteTree.RootDescent Cardinal.aleph0) := by
  refine ⟨fun D ↦ ?_⟩
  have hFin : Finite D.root :=
    (hasCardinalLT_aleph0_iff _).1 ((Types.isCardinalPresentable_iff _).1 D.presentable)
  have hRangeFin : (Set.range D.rootMap).Finite := Set.finite_range D.rootMap
  obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff hRangeFin).nonempty
  apply hn.2
  refine mem_range_of_empty_pred D ⟨n⟩ (discreteNat_Iio_isEmpty ⟨n⟩) rfl n ?_
  change (attachAt n ≫ (emptyPredIso infiniteDiagram ⟨n⟩ (discreteNat_Iio_isEmpty ⟨n⟩)).hom.right ≫
    (emptyPredIso infiniteDiagram ⟨n⟩ (discreteNat_Iio_isEmpty ⟨n⟩)).inv.right) () = n
  rw [← Under.comp_right, Iso.hom_inv_id]
  rfl

end CellTreeRootDescentExamples
