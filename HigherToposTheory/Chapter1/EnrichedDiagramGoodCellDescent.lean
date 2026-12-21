module

public import HigherToposTheory.Chapter1.DiagramGoodCellIntersections
public import HigherToposTheory.Chapter1.EnrichedDiagramPresentable
public import HigherToposTheory.Chapter1.LowerCellSubtrees

import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Limits.Comma
import HigherToposTheory.Chapter1.FilteredCobaseChange
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.Order.Zorn
import HigherToposTheory.Chapter1.LowerSubtreeUnion
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Good-cell stages of enriched diagrams

The component good-cell presentations of HTT A.3.3.3 are taken under the
original values of the source diagram. Factoring an action on a lower stage
uses presentability in the under-category after tensoring its root. The same
stage argument applied to arrows gives compatible intersections. Small
extensions then descend to bounded enriched pushouts.
-/

open CategoryTheory Category Limits MorphismProperty MonoidalCategory HigherToposTheory.CellTree

universe w u v a h

namespace HigherToposTheory.DiagramLowerStages

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {C : Type w} {A : Type a} [Category.{h} A]
  {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- The hom tensors and the two natural maps used to express the enriched laws.
They can also act on arrows, where the laws hold on both endpoints. -/
private structure ActionShape (C : Type w) (A : Type a) [Category.{h} A] where
  tensor (x y : C) : A ⥤ A
  unit (x : C) : 𝟭 A ⟶ tensor x x
  comp (x y z : C) : tensor x y ⋙ tensor y z ⟶ tensor x z

variable (R : ActionShape C A)

private structure Actions where
  obj : C → A
  action (x y : C) : (R.tensor x y).obj (obj x) ⟶ obj y
  unit (x : C) : (R.unit x).app (obj x) ≫ action x x = 𝟙 _
  comp (x y z : C) :
    (R.tensor y z).map (action x y) ≫ action y z = (R.comp x y z).app (obj x) ≫ action x z

attribute [reassoc] Actions.unit Actions.comp

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem actionUnit_naturality (R : ActionShape C A) (x : C) {X Y : A} (g : X ⟶ Y) :
    (R.unit x).app X ≫ (R.tensor x x).map g = g ≫ (R.unit x).app Y := by
  exact (NatTrans.naturality (R.unit x) g).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem actionComp_naturality (R : ActionShape C A) (x y z : C) {X Y : A} (g : X ⟶ Y) :
    (R.comp x y z).app X ≫ (R.tensor x z).map g =
      (R.tensor y z).map ((R.tensor x y).map g) ≫ (R.comp x y z).app Y := by
  exact (NatTrans.naturality (R.comp x y z) g).symm

private structure ActionHom (F G : Actions R) where
  app (x : C) : F.obj x ⟶ G.obj x
  naturality (x y : C) :
    F.action x y ≫ app y = (R.tensor x y).map (app x) ≫ G.action x y

private def ActionShape.arrow : ActionShape C (Arrow A) where
  tensor x y := (R.tensor x y).mapArrow
  unit x := (Functor.mapArrowFunctor A A).map (R.unit x)
  comp x y z := (Functor.mapArrowFunctor A A).map (R.comp x y z)

private def Actions.idHom (F : Actions R) : ActionHom R F F where
  app x := 𝟙 (F.obj x)
  naturality x y := by simp

variable {R} {F G H : Actions R}

private def ActionHom.arrow (f : ActionHom R F G) : Actions R.arrow where
  obj x := Arrow.mk (f.app x)
  action x y := Arrow.homMk (F.action x y) (G.action x y) (f.naturality x y)
  unit x := Arrow.hom_ext _ _ (F.unit x) (G.unit x)
  comp x y z := Arrow.hom_ext _ _ (F.comp x y z) (G.comp x y z)

private def ActionHom.arrowFromId (u : ActionHom R F G) (v : ActionHom R F H) (f : ActionHom R G H)
    (comm : ∀ x, u.app x ≫ f.app x = v.app x) :
    ActionHom R.arrow (F.idHom _).arrow f.arrow where
  app x := Arrow.homMk (u.app x) (v.app x) ((comm x).trans (id_comp _).symm)
  naturality x y := Arrow.hom_ext _ _ (u.naturality x y) (v.naturality x y)

variable (f : ActionHom R F G)
  (P : ∀ x : C, Presentation (A := A) (κ := κ) (Under.mk (f.app x)))

private noncomputable abbrev stage (x : C) (B : SmallLowerSet (P x).Vertex κ) : Under (T := A) (F.obj x) :=
  (P x).stages.obj B

private noncomputable abbrev leg (x : C) (B : SmallLowerSet (P x).Vertex κ) :
    stage f P x B ⟶ Under.mk (f.app x) :=
  (P x).target.ι.app B

private abbrev SupportFamily : Type w := ∀ x : C, SmallLowerSet (P x).Vertex κ

private noncomputable abbrev transition (x : C) {B D : SmallLowerSet (P x).Vertex κ}
    (h : B ≤ D) : (stage f P x B).right ⟶ (stage f P x D).right :=
  ((P x).stages.map (homOfLE h)).right

@[reassoc (attr := simp)]
private theorem transition_root (x : C) {B D : SmallLowerSet (P x).Vertex κ} (h : B ≤ D) :
    (stage f P x B).hom ≫ transition f P x h = (stage f P x D).hom := Under.w _

@[reassoc (attr := simp)]
private theorem transition_leg (x : C) {B D : SmallLowerSet (P x).Vertex κ} (h : B ≤ D) :
    transition f P x h ≫ (leg f P x D).right = (leg f P x B).right :=
  congrArg Under.Hom.right ((P x).target.w (homOfLE h))

@[reassoc]
private theorem transition_comp (x : C) {B D E : SmallLowerSet (P x).Vertex κ}
    (h : B ≤ D) (k : D ≤ E) :
    transition f P x h ≫ transition f P x k = transition f P x (h.trans k) :=
  congrArg Under.Hom.right ((P x).stages.map_comp
    (homOfLE h) (homOfLE k)).symm

variable (R) [HasColimitsOfSize.{w, w} A]

private structure StageStep (B : SupportFamily f P) where
  next : SupportFamily f P
  le_next (x : C) : B x ≤ next x
  action (x y : C) :
    (R.tensor x y).obj (stage f P x (B x)).right ⟶ (stage f P y (next y)).right
  root (x y : C) :
    (R.tensor x y).map (stage f P x (B x)).hom ≫ action x y =
      F.action x y ≫ (stage f P y (next y)).hom
  leg (x y : C) :
    action x y ≫ (leg f P y (next y)).right =
      (R.tensor x y).map (leg f P x (B x)).right ≫ G.action x y

attribute [reassoc] StageStep.root StageStep.leg
attribute [local simp] StageStep.root StageStep.root_assoc StageStep.leg StageStep.leg_assoc

private structure StageExtension {B : SupportFamily f P} (m : StageStep R f P B) where
  step : StageStep R f P m.next
  unit (x : C) :
    (R.unit x).app (stage f P x (B x)).right ≫ m.action x x ≫ transition f P x (step.le_next x) =
      transition f P x ((m.le_next x).trans (step.le_next x))
  naturality (x y : C) :
    (R.tensor x y).map (transition f P x (m.le_next x)) ≫ step.action x y =
      m.action x y ≫ transition f P y (step.le_next y)
  comp (x y z : C) :
    (R.tensor y z).map (m.action x y) ≫ step.action y z =
      (R.comp x y z).app (stage f P x (B x)).right ≫
        m.action x z ≫ transition f P z (step.le_next z)

private abbrev StageRelation (C : Type w) := Option (C ⊕ (C × C))

variable
  (first : ∀ B : SupportFamily f P, StageStep R f P B)
  (hcompact : ∀ x y : C, ∀ {X : A} (U : Under X), IsCardinalPresentable U κ →
    IsCardinalPresentable ((Under.post (R.tensor x y)).obj U) κ)

private noncomputable def factorStageStep (hC : HasCardinalLT C κ) (B : SupportFamily f P) :
    StageStep R f P B := Classical.choice <| by
  have factors (x y : C) := by
    let L := R.tensor x y
    let U := (Under.post L).obj (stage f P x (B x))
    let : IsCardinalPresentable U κ := hcompact x y _ ((P x).compact (B x))
    let action : U ⟶ (Under.map (F.action x y)).obj (Under.mk (f.app y)) :=
      Under.homMk (L.map (leg f P x (B x)).right ≫ G.action x y) (by
        change L.map (stage f P x (B x)).hom ≫ (L.map (leg f P x (B x)).right ≫ G.action x y) =
          F.action x y ≫ f.app y
        rw [← L.map_comp_assoc, Under.w]
        exact (f.naturality x y).symm)
    exact (P y).exists_factor (F.action x y) action (B y)
  choose E hBE m hm using fun y x ↦ factors x y
  let (y : C) : IsCardinalFiltered (SmallLowerSet (P y).Vertex κ) κ := isCardinalFiltered_smallLowerSet
  let next (y : C) := IsCardinalFiltered.max (E y) hC
  let toNext (y x : C) := IsCardinalFiltered.toMax (E y) hC x
  let j (y x : C) := (P y).stages.map (toNext y x)
  refine ⟨⟨next, fun y ↦ (hBE y y).trans (leOfHom (toNext y y)), fun x y ↦ (m y x).right ≫ (j y x).right,
    fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · change (R.tensor x y).map (stage f P x (B x)).hom ≫ ((m y x).right ≫ (j y x).right) = _
    have root : (R.tensor x y).map (stage f P x (B x)).hom ≫ (m y x).right =
        F.action x y ≫ (stage f P y (E y x)).hom := Under.w (m y x)
    rw [← assoc, root, assoc]
    exact congrArg (F.action x y ≫ ·) (Under.w (j y x))
  · have eq : (j y x).right ≫ (leg f P y (next y)).right = (leg f P y (E y x)).right :=
      congrArg Under.Hom.right ((P y).target.w (toNext y x))
    exact (assoc _ _ _).trans
      ((congrArg ((m y x).right ≫ ·) eq).trans (congrArg Under.Hom.right (hm y x)))

set_option backward.isDefEq.respectTransparency false in
private noncomputable def extendStageStep (hC : HasCardinalLT C κ)
    {B : SupportFamily f P} (m : StageStep R f P B) : StageExtension R f P m := Classical.choice <| by
  let n := first m.next
  let X (z : C) (r : StageRelation C) : A := match r with
      | none => F.obj z
      | some (.inl x) => (R.tensor x z).obj (F.obj x)
      | some (.inr (x, y)) =>
          (R.tensor y z).obj ((R.tensor x y).obj (F.obj x))
  let D (z : C) (r : StageRelation C) : Under (X z r) :=
    match r with
    | none => stage f P z (B z)
    | some (.inl x) =>
        (Under.post (R.tensor x z)).obj (stage f P x (B x))
    | some (.inr (x, y)) => (Under.post (R.tensor y z)).obj
        ((Under.post (R.tensor x y)).obj (stage f P x (B x)))
  let a (z : C) (r : StageRelation C) : X z r ⟶ F.obj z :=
    match r with
    | none => 𝟙 _
    | some (.inl x) => F.action x z
    | some (.inr (x, y)) =>
        (R.comp x y z).app (F.obj x) ≫ F.action x z
  let left (z : C) (r : StageRelation C) : (D z r).right ⟶ (stage f P z (n.next z)).right :=
    match r with
    | none => (R.unit z).app (stage f P z (B z)).right ≫ m.action z z ≫ transition f P z (n.le_next z)
    | some (.inl x) => (R.tensor x z).map (transition f P x (m.le_next x)) ≫ n.action x z
    | some (.inr (x, y)) => (R.tensor y z).map (m.action x y) ≫ n.action y z
  let right (z : C) (r : StageRelation C) : (D z r).right ⟶ (stage f P z (n.next z)).right :=
    match r with
    | none => transition f P z ((m.le_next z).trans (n.le_next z))
    | some (.inl x) => m.action x z ≫ transition f P z (n.le_next z)
    | some (.inr (x, y)) => (R.comp x y z).app (stage f P x (B x)).right ≫
        m.action x z ≫ transition f P z (n.le_next z)
  have hLeft (z : C) (r : StageRelation C) :
      (D z r).hom ≫ left z r = a z r ≫ (stage f P z (n.next z)).hom := by
    rcases r with _ | (x | ⟨x, y⟩)
    · dsimp only [D, left, a]
      rw [← actionUnit_naturality_assoc, m.root_assoc, transition_root]
      erw [F.unit_assoc, id_comp]
    · change (R.tensor x z).map (stage f P x (B x)).hom ≫
          (R.tensor x z).map (transition f P x (m.le_next x)) ≫ n.action x z = _
      rw [← Functor.map_comp_assoc, transition_root, n.root]
    · change (R.tensor y z).map ((R.tensor x y).map (stage f P x (B x)).hom) ≫
          (R.tensor y z).map (m.action x y) ≫ n.action y z = _
      rw [← Functor.map_comp_assoc, m.root, Functor.map_comp, assoc, n.root,
        ← assoc, F.comp]
  have hRight (z : C) (r : StageRelation C) :
      (D z r).hom ≫ right z r = a z r ≫ (stage f P z (n.next z)).hom := by
    rcases r with _ | (x | ⟨x, y⟩)
    · dsimp only [D, right, a]
      erw [transition_root, id_comp]
    · change (R.tensor x z).map (stage f P x (B x)).hom ≫
          m.action x z ≫ transition f P z (n.le_next z) = _
      rw [m.root_assoc, transition_root]
    · change (R.tensor y z).map ((R.tensor x y).map (stage f P x (B x)).hom) ≫
          (R.comp x y z).app (stage f P x (B x)).right ≫
            m.action x z ≫ transition f P z (n.le_next z) = _
      rw [← actionComp_naturality_assoc]
      rw [m.root_assoc, transition_root]
      exact (assoc _ _ _).symm
  let l (z : C) (r : StageRelation C) :
      D z r ⟶ (Under.map (a z r)).obj (stage f P z (n.next z)) :=
    Under.homMk (left z r) (hLeft z r)
  let r (z : C) (q : StageRelation C) :
      D z q ⟶ (Under.map (a z q)).obj (stage f P z (n.next z)) :=
    Under.homMk (right z q) (hRight z q)
  have hWhole (z : C) (q : StageRelation C) :
      l z q ≫ (Under.map (a z q)).map (leg f P z (n.next z)) =
        r z q ≫ (Under.map (a z q)).map (leg f P z (n.next z)) := by
    apply Under.UnderMorphism.ext
    change left z q ≫ (leg f P z (n.next z)).right = right z q ≫ (leg f P z (n.next z)).right
    rcases q with _ | (x | ⟨x, y⟩)
    · dsimp only [left, right]
      simp only [assoc, transition_leg, m.leg]
      erw [actionUnit_naturality_assoc, G.unit, comp_id]
    · dsimp only [left, right]
      simp only [assoc, transition_leg, m.leg, n.leg, ← Functor.map_comp_assoc]
    · dsimp only [left, right]
      simp only [assoc, transition_leg, m.leg, n.leg, ← Functor.map_comp_assoc]
      erw [Functor.map_comp, assoc, G.comp,
        ← actionComp_naturality_assoc]
  have hD (z : C) (q : StageRelation C) : IsCardinalPresentable (D z q) κ := by
    rcases q with _ | (x | ⟨x, y⟩)
    · exact (P z).compact (B z)
    · exact hcompact x z _ ((P x).compact (B x))
    · exact hcompact y z _ (hcompact x y _ ((P x).compact (B x)))
  have hRelation : HasCardinalLT (StageRelation C) κ := by
    let hκ := (Fact.out : κ.IsRegular).aleph0_le
    exact (hasCardinalLT_option_iff _ κ hκ).2
      ((hasCardinalLT_sum_iff _ _ κ hκ).2 ⟨hC, hasCardinalLT_prod hκ hC hC⟩)
  choose E hNE hEq using fun z ↦
    (P z).exists_equalities hRelation (n.next z) (a z) (D z) (hD z) (l z) (r z) (hWhole z)
  let extra (z : C) := transition f P z (hNE z)
  let step : StageStep R f P m.next :=
    ⟨E, fun z ↦ (n.le_next z).trans (hNE z), fun x y ↦ n.action x y ≫ extra y,
      fun x y ↦ by
        rw [n.root_assoc]
        exact congrArg (F.action x y ≫ ·) (transition_root f P y (hNE y)),
      fun x y ↦ by simp only [assoc, extra, transition_leg, n.leg]⟩
  have eq (z : C) (q : StageRelation C) : left z q ≫ extra z = right z q ≫ extra z :=
    congrArg Under.Hom.right (hEq z q)
  refine ⟨⟨step, fun z ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩⟩
  · simpa only [step, left, right, assoc, extra, transition_comp, transition_comp_assoc] using eq z none
  · simpa only [step, left, right, assoc, extra, transition_comp, transition_comp_assoc] using
      eq y (some (.inl x))
  · simpa only [step, left, right, assoc, extra, transition_comp, transition_comp_assoc] using
      eq z (some (.inr (x, y)))

private noncomputable def sliceStages (hC : HasCardinalLT C κ) (B : SupportFamily f P) :
    ℕ → (D : SupportFamily f P) × StageStep R f P D
  | 0 => ⟨B, first B⟩
  | n + 1 =>
    let z := sliceStages hC B n
    ⟨z.2.next, (extendStageStep R f P first hcompact hC z.2).step⟩

private structure ActionSlice where
  support : SupportFamily f P
  action (x y : C) :
    (R.tensor x y).obj (stage f P x (support x)).right ⟶ (stage f P y (support y)).right
  unit (x : C) : (R.unit x).app (stage f P x (support x)).right ≫ action x x = 𝟙 _
  comp (x y z : C) :
    (R.tensor y z).map (action x y) ≫ action y z =
      (R.comp x y z).app (stage f P x (support x)).right ≫ action x z
  root (x y : C) :
    (R.tensor x y).map (stage f P x (support x)).hom ≫ action x y =
      F.action x y ≫ (stage f P y (support y)).hom
  leg (x y : C) :
    action x y ≫ (leg f P y (support y)).right =
      (R.tensor x y).map (leg f P x (support x)).right ≫ G.action x y

include first hcompact in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_actionSlice [∀ x y : C, PreservesColimitsOfShape ℕ (R.tensor x y)]
    (hκ : Cardinal.aleph0 < κ) (hC : HasCardinalLT C κ) (B : SupportFamily f P) :
    ∃ N : ActionSlice R f P, ∀ x, B x ≤ N.support x := by
  let seq := sliceStages R f P first hcompact hC B
  let stages (x : C) (n : ℕ) : Set (P x).Vertex := (seq n).1 x
  have monotone (x : C) : Monotone (stages x) :=
    monotone_nat_of_le_succ (fun n ↦ (seq n).2.le_next x)
  let E (x : C) : SmallLowerSet (P x).Vertex κ :=
    ⟨⟨⋃ n, stages x n, isLowerSet_iUnion (fun n ↦ ((seq n).1 x).val.lower')⟩,
      hasCardinalLT_iUnion _ (by simpa [HasCardinalLT, Cardinal.mk_nat] using hκ)
        (fun n ↦ ((seq n).1 x).property)⟩
  let chain (x : C) : ℕ ⥤ SmallLowerSet (P x).Vertex κ :=
    (show Monotone (fun n ↦ (seq n).1 x) from monotone x).functor
  let D (x : C) := chain x ⋙ (P x).stages ⋙
    Under.forget (F.obj x)
  let c (x : C) : Cocone (D x) := (Under.forget (F.obj x)).mapCocone
    (DiagramLowerStages.unionCocone ((P x).stages) (chain x) (E x)
      (fun n ↦ Set.subset_iUnion (stages x) n))
  let : IsConnected ℕ := IsFiltered.isConnected _
  let hc (x : C) : IsColimit (c x) := isColimitOfPreserves (Under.forget _) <|
    (P x).union (chain x) (E x) rfl
  let inc (x : C) (n : ℕ) : (stage f P x ((seq n).1 x)).right ⟶ (stage f P x (E x)).right :=
    (c x).ι.app n
  have hInc (x : C) (n : ℕ) :
      transition f P x ((seq n).2.le_next x) ≫ inc x (n + 1) = inc x n :=
    (c x).w (homOfLE (Nat.le_succ n))
  have hCompInc (x : C) (n : ℕ) :
      transition f P x (((seq n).2.le_next x).trans ((seq (n+1)).2.le_next x)) ≫
        inc x (n + 2) = inc x n :=
    (c x).w (homOfLE (Nat.le_add_right n 2))
  have hLeg (x : C) (n : ℕ) :
      inc x n ≫ (leg f P x (E x)).right = (leg f P x ((seq n).1 x)).right :=
    transition_leg f P x (B := (seq n).1 x) (D := E x) (Set.subset_iUnion (stages x) n)
  have hRoot (x : C) (n : ℕ) :
      (stage f P x ((seq n).1 x)).hom ≫ inc x n = (stage f P x (E x)).hom :=
    transition_root f P x (B := (seq n).1 x) (D := E x) (Set.subset_iUnion (stages x) n)
  let L := R.tensor
  let hTensor (x y : C) := isColimitOfPreserves (L x y) (hc x)
  let hDouble (x y z : C) := isColimitOfPreserves (L y z) (hTensor x y)
  let actionCocone (x y : C) : Cocone (D x ⋙ L x y) :=
    ⟨(c y).pt, NatTrans.ofSequence (fun n ↦ (seq n).2.action x y ≫ inc y (n + 1)) (by
      intro n
      change (R.tensor x y).map (transition f P x ((seq n).2.le_next x)) ≫
        ((seq (n + 1)).2.action x y ≫ inc y (n + 2)) =
          ((seq n).2.action x y ≫ inc y (n + 1)) ≫ 𝟙 _
      rw [← assoc]
      erw [(extendStageStep R f P first hcompact hC (seq n).2).naturality x y, assoc, hInc y (n + 1), comp_id])⟩
  let action (x y : C) : (R.tensor x y).obj (stage f P x (E x)).right ⟶
      (stage f P y (E y)).right := (hTensor x y).desc (actionCocone x y)
  have fac (x y : C) (n : ℕ) :
      (R.tensor x y).map (inc x n) ≫ action x y =
        (seq n).2.action x y ≫ inc y (n + 1) := (hTensor x y).fac (actionCocone x y) n
  have hUnit (x : C) :
      (R.unit x).app (stage f P x (E x)).right ≫ action x x = 𝟙 _ := by
    apply (hc x).hom_ext
    intro n
    change inc x n ≫ ((R.unit x).app (stage f P x (E x)).right ≫ action x x) = inc x n ≫ 𝟙 _
    erw [← actionUnit_naturality_assoc, fac, comp_id, ← hInc x (n + 1)]
    have eq := congrArg (· ≫ inc x (n + 2)) ((extendStageStep R f P first hcompact hC (seq n).2).unit x)
    exact (by simpa only [assoc] using eq : _ = _).trans (hCompInc x n)
  have hComp (x y z : C) :
      (R.tensor y z).map (action x y) ≫ action y z =
        (R.comp x y z).app (stage f P x (E x)).right ≫ action x z := by
    apply (hDouble x y z).hom_ext
    intro n
    change (R.tensor y z).map ((R.tensor x y).map (inc x n)) ≫ _ =
      (R.tensor y z).map ((R.tensor x y).map (inc x n)) ≫ _
    rw [← Functor.map_comp_assoc, fac, Functor.map_comp, assoc, fac,
      ← assoc]
    erw [(extendStageStep R f P first hcompact hC (seq n).2).comp]
    erw [← actionComp_naturality_assoc, fac, assoc, assoc, hInc z (n + 1)]
  refine ⟨⟨E, action, hUnit, hComp, ?_, ?_⟩, fun x ↦ Set.subset_iUnion (stages x) 0⟩
  · intro x y
    rw [← hRoot x 0, Functor.map_comp, assoc, fac, ← assoc, (seq 0).2.root, assoc]
    exact congrArg (F.action x y ≫ ·) (hRoot y 1)
  · intro x y
    apply (hTensor x y).hom_ext
    intro n
    change (R.tensor x y).map (inc x n) ≫ _ = (R.tensor x y).map (inc x n) ≫ _
    rw [← assoc, fac, assoc, hLeg, ← Functor.map_comp_assoc, hLeg]
    exact (seq n).2.leg x y

end HigherToposTheory.DiagramLowerStages

public section

namespace HigherToposTheory.EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type w} [EnrichedCategory V C]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
  {κ : Cardinal.{w}} [Fact κ.IsRegular]

set_option backward.isDefEq.respectTransparency false in
/-- The two maps expressing the unit law of the action agree after
transposition along the tensor by the monoidal unit. -/
theorem diagramAction_unit (F : EnrichedFunctorCategory V C A) (x : C) :
    (T.tensorParameter (F.toEnrichedFunctor.obj x)).map (eId V x) ≫ T.diagramAction F x x =
      (T.homEquiv (F.toEnrichedFunctor.obj x) (𝟙_ V) (F.toEnrichedFunctor.obj x)).symm
        (eId V (F.toEnrichedFunctor.obj x)) := by
  apply (T.homEquiv _ _ _).injective
  erw [Equiv.apply_symm_apply, T.homEquiv_apply, eHomWhiskerLeft_comp,
    T.unit_tensorParameter_map_assoc, ← T.homEquiv_apply, EnrichedTensors.diagramAction,
    Equiv.apply_symm_apply]
  exact F.toEnrichedFunctor.map_id x

set_option backward.isDefEq.respectTransparency false in
/-- The two ways to act on a double tensor are the two sides of the enriched
composition law. The source supports the full pair of hom parameters. -/
theorem diagramAction_composition (F : EnrichedFunctorCategory V C A) (x y z : C) :
    T.coefficientMap (T.diagramAction F x y) (y ⟶[V] z) ≫ T.diagramAction F y z =
      (T.homEquiv (T.tensor (F.toEnrichedFunctor.obj x) (x ⟶[V] y)) (y ⟶[V] z)
        (F.toEnrichedFunctor.obj z)).symm
        ((T.equiv (F.toEnrichedFunctor.obj x)).symm
          (eComp V x y z ≫ F.toEnrichedFunctor.map x z)) := by
  apply (T.homEquiv _ _ _).injective
  apply (T.equiv (F.toEnrichedFunctor.obj x)).injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_coefficientMap_assoc,
    ← eHom_whisker_exchange, ← assoc, ← T.homEquiv_apply, T.equiv_precomp]
  simpa only [EnrichedTensors.diagramAction, Equiv.apply_symm_apply] using
    (F.toEnrichedFunctor.map_comp x y z).symm

section ActionLaws

variable {X Y Z : A} {K L M : V}

private theorem element_postcomp (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V f ≫ eHomWhiskerLeft V X g := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, tensorHom_def_assoc, unitors_inv_equal,
    rightUnitor_inv_naturality_assoc]

private theorem element_precomp (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V g ≫ eHomWhiskerRight V f Z := by
  rw [eHomEquiv_comp, eHomWhiskerRight, tensorHom_def'_assoc, leftUnitor_inv_naturality_assoc]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem generator_naturality (x : C) (f : X ⟶ Y) :
    T.generator x X ≫ T.coefficientMap f (x ⟶[V] x) = f ≫ T.generator x Y := by
  apply (eHomEquiv V).injective
  rw [element_postcomp, element_precomp, EnrichedTensors.generator, Equiv.apply_symm_apply,
    EnrichedTensors.generator, Equiv.apply_symm_apply, assoc, T.unit_coefficientMap, ← assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Transpose the unit law from the tensor action to the enriched hom map. -/
theorem generator_action_iff (x : C) (m : T.tensor X (x ⟶[V] x) ⟶ X) :
    T.generator x X ≫ m = 𝟙 X ↔
      eId V x ≫ T.homEquiv X (x ⟶[V] x) X m = eId V X := by
  rw [← (eHomEquiv V).injective.eq_iff, eHomEquiv_id, element_postcomp,
    EnrichedTensors.generator, Equiv.apply_symm_apply, assoc, ← T.homEquiv_apply]

@[reassoc (attr := simp)]
private theorem generator_action (H : EnrichedFunctorCategory V C A) (x : C) :
    T.generator x (H.toEnrichedFunctor.obj x) ≫ T.diagramAction H x x = 𝟙 _ :=
  (generator_action_iff T x _).2 (by
    simpa only [EnrichedTensors.diagramAction, Equiv.apply_symm_apply] using
      H.toEnrichedFunctor.map_id x)

private noncomputable def doubleEquiv (X Y : A) (K L : V) :
    (T.tensor (T.tensor X K) L ⟶ Y) ≃ (K ⊗ L ⟶ (X ⟶[V] Y)) :=
  (T.homEquiv (T.tensor X K) L Y).trans (T.equiv X)

set_option backward.isDefEq.respectTransparency false in
private theorem doubleEquiv_postcomp (m : T.tensor (T.tensor X K) L ⟶ Y) (g : Y ⟶ Z) :
    doubleEquiv T X Z K L (m ≫ g) =
      doubleEquiv T X Y K L m ≫ eHomWhiskerLeft V X g := by
  change T.equiv X (T.homEquiv _ _ _ (m ≫ g)) = _
  rw [T.homEquiv_naturality]
  exact T.equiv_postcomp X _ g

set_option backward.isDefEq.respectTransparency false in
private theorem doubleEquiv_precomp (f : X ⟶ Y) (m : T.tensor (T.tensor Y K) L ⟶ Z) :
    doubleEquiv T X Z K L (T.coefficientMap (T.coefficientMap f K) L ≫ m) =
      doubleEquiv T Y Z K L m ≫ eHomWhiskerRight V f Z := by
  change T.equiv X (T.homEquiv _ _ _ (_ ≫ m)) = _
  rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_coefficientMap_assoc,
    ← eHom_whisker_exchange, ← assoc, ← T.homEquiv_apply, T.equiv_precomp,
    T.homEquiv_apply, T.unit_coefficientMap]
  let g := T.homEquiv (T.tensor Y K) L Z m
  calc
    _ = (T.unit Y K ⊗ₘ g) ≫ (eHomWhiskerRight V f _ ▷ (T.tensor Y K ⟶[V] Z)) ≫
        eComp V X (T.tensor Y K) Z := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, comp_id]
    _ = _ := by rw [← eComp_eHomWhiskerRight, ← assoc, ← T.equiv_apply]; rfl

/-- The map from a double tensor induced by a map out of the tensor
of the enriching parameters. -/
noncomputable def tensorComposition (X : A) (c : K ⊗ L ⟶ M) :
    T.tensor (T.tensor X K) L ⟶ T.tensor X M :=
  (doubleEquiv T X _ K L).symm (c ≫ T.unit X M)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem tensorComposition_naturality (c : K ⊗ L ⟶ M) (f : X ⟶ Y) :
    tensorComposition T X c ≫ T.coefficientMap f M =
      T.coefficientMap (T.coefficientMap f K) L ≫ tensorComposition T Y c := by
  apply (doubleEquiv T X _ K L).injective
  rw [doubleEquiv_postcomp, doubleEquiv_precomp, tensorComposition, Equiv.apply_symm_apply,
    tensorComposition, Equiv.apply_symm_apply, assoc, assoc, T.unit_coefficientMap]

set_option backward.isDefEq.respectTransparency false in
/-- Transpose the composition law from the double tensor to the enriched hom map. -/
theorem composition_action_iff (c : K ⊗ L ⟶ M)
    (m : T.tensor X K ⟶ Y) (n : T.tensor Y L ⟶ Z) (p : T.tensor X M ⟶ Z) :
    T.coefficientMap m L ≫ n = tensorComposition T X c ≫ p ↔
      (T.homEquiv X K Y m ⊗ₘ T.homEquiv Y L Z n) ≫ eComp V X Y Z =
        c ≫ T.homEquiv X M Z p := by
  rw [← (doubleEquiv T X Z K L).injective.eq_iff, doubleEquiv_postcomp T (tensorComposition T X c) p,
    tensorComposition, Equiv.apply_symm_apply, assoc, ← T.homEquiv_apply]
  change T.equiv X (T.homEquiv _ _ _ (_ ≫ n)) = _ ↔ _
  rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_coefficientMap_assoc,
    ← eHom_whisker_exchange, ← assoc, ← T.homEquiv_apply, T.equiv_precomp]

@[reassoc (attr := simp)]
private theorem composition_action (H : EnrichedFunctorCategory V C A) (x y z : C) :
    T.coefficientMap (T.diagramAction H x y) (y ⟶[V] z) ≫ T.diagramAction H y z =
      tensorComposition T (H.toEnrichedFunctor.obj x) (eComp V x y z) ≫ T.diagramAction H x z :=
  (composition_action_iff T _ _ _ _).2 (by
    simpa only [EnrichedTensors.diagramAction, Equiv.apply_symm_apply] using
      (H.toEnrichedFunctor.map_comp x y z).symm)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def actionShape : DiagramLowerStages.ActionShape C A where
  tensor x y := T.tensorCoefficient (x ⟶[V] y)
  unit x :=
    { app := T.generator x
      naturality := fun _ _ f ↦ (generator_naturality T x f).symm }
  comp x y z :=
    { app := fun X ↦ tensorComposition T X (eComp V x y z)
      naturality := fun _ _ f ↦ (tensorComposition_naturality T (eComp V x y z) f).symm }

local notation "shape" => actionShape (C := C) T

private noncomputable def tensorActions (F : EnrichedFunctorCategory V C A) :
    DiagramLowerStages.Actions shape where
  obj := F.toEnrichedFunctor.obj
  action := T.diagramAction F
  unit := generator_action T F
  comp := composition_action T F

private noncomputable def tensorActionHom {F G : EnrichedFunctorCategory V C A} (f : F ⟶ G) :
    DiagramLowerStages.ActionHom shape (tensorActions T F) (tensorActions T G) where
  app := component f
  naturality := T.diagramAction_naturality f

private noncomputable def ofTensorActions (F : DiagramLowerStages.Actions shape) :
    EnrichedFunctorCategory V C A :=
  of {
    obj := F.obj
    map := fun x y ↦ T.homEquiv _ _ _ (F.action x y)
    map_id := fun x ↦ (generator_action_iff T x _).1 (F.unit x)
    map_comp := fun x y z ↦ ((composition_action_iff T _ _ _ _).1 (F.comp x y z)).symm }

private theorem ofTensorActions_action (F : DiagramLowerStages.Actions shape) (x y : C) :
    T.diagramAction (ofTensorActions T F) x y = F.action x y :=
  (T.homEquiv _ _ _).symm_apply_apply _

end ActionLaws

private theorem postUnder_presentable {D : Type*} [Category* D] {L R : D ⥤ D}
    (adj : L ⊣ R) [R.IsCardinalAccessible κ] {X : D}
    (P : Under X) [IsCardinalPresentable P κ] :
    IsCardinalPresentable ((Under.post L).obj P) κ := by
  let adjUnder := Under.postAdjunctionLeft (X := X) adj
  let : (Under.post R ⋙ Under.map (adj.unit.app X)).IsCardinalAccessible κ :=
    ⟨fun J _ _ ↦ by
      let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
      let : IsConnected J := IsFiltered.isConnected J
      refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
      apply isColimitOfReflects (Under.forget X)
      let := R.preservesColimitsOfShape_of_isCardinalAccessible κ J
      exact isColimitOfPreserves R
        (isColimitOfPreserves (Under.forget _) hc)⟩
  exact adjUnder.isCardinalPresentable_leftAdjoint_obj κ P

section ArrowTensors

set_option backward.isDefEq.respectTransparency false

private def arrowAdjunction {L R : A ⥤ A} (adj : L ⊣ R) : L.mapArrow ⊣ R.mapArrow :=
  Adjunction.mkOfUnitCounit {
    unit := (Functor.mapArrowFunctor A A).map adj.unit
    counit := (Functor.mapArrowFunctor A A).map adj.counit
    left_triangle := NatTrans.ext (funext fun _ ↦ Arrow.hom_ext _ _
      (by simp)
      (by simp))
    right_triangle := NatTrans.ext (funext fun _ ↦ Arrow.hom_ext _ _
      (by simp)
      (by simp)) }

private theorem arrowAccessible [HasColimitsOfSize.{w,w} A] (R : A ⥤ A)
    [R.IsCardinalAccessible κ] : R.mapArrow.IsCardinalAccessible κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  let : PreservesColimitsOfShape J R := R.preservesColimitsOfShape_of_isCardinalAccessible κ J
  apply Comma.fstSndJointlyReflectColimit (L := 𝟭 A) (R := 𝟭 A)
  · exact isColimitOfPreserves R (isColimitOfPreserves (Arrow.leftFunc : Arrow A ⥤ A) hc)
  · exact isColimitOfPreserves R (isColimitOfPreserves (Arrow.rightFunc : Arrow A ⥤ A) hc)

end ArrowTensors

private theorem tensorUnder_presentable (K : V)
    [(S.cotensorCoefficient T K).IsCardinalAccessible κ] {X : A}
    (P : Under X) [IsCardinalPresentable P κ] :
    IsCardinalPresentable ((Under.post (T.tensorCoefficient K)).obj P) κ :=
  postUnder_presentable (S.tensorCotensorAdjunction T K) P

variable [HasColimitsOfSize.{w, w} A] {W : MorphismProperty A}
  {F G : EnrichedFunctorCategory V C A} {f : F ⟶ G}
  (P : ∀ x : C, CellTree.GoodPresentation W κ (Under.mk (component f x)))

private noncomputable abbrev stage (x : C) (B : SmallLowerSet (P x).Vertex κ) :=
  (smallLowerSetDiagram (P x).tree.diagram κ).obj B

private noncomputable abbrev leg (x : C) (B : SmallLowerSet (P x).Vertex κ) :=
  (P x).smallStageCocone.ι.app B

set_option backward.isDefEq.respectTransparency false in
private noncomputable def rootedAction (x y : C) (B : SmallLowerSet (P x).Vertex κ) :
    (Under.post (T.tensorCoefficient (x ⟶[V] y))).obj (stage P x B) ⟶
      (Under.map (T.diagramAction F x y)).obj (Under.mk (component f y)) :=
  Under.homMk (T.coefficientMap (leg P x B).right (x ⟶[V] y) ≫ T.diagramAction G x y) (by
    let L := T.tensorCoefficient (x ⟶[V] y)
    change L.map (stage P x B).hom ≫ (L.map (leg P x B).right ≫ T.diagramAction G x y) =
      T.diagramAction F x y ≫ component f y
    erw [← assoc, ← L.map_comp, Under.w (leg P x B)]
    exact (T.diagramAction_naturality f x y).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The action out of one small good-cell stage factors through a small stage
at the target. The two equations are over the literal source and into the
literal target of the enriched transformation. -/
theorem exists_enrichedStageAction [LocallySmall.{w} A]
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (x y : C) (B : SmallLowerSet (P x).Vertex κ) (D : SmallLowerSet (P y).Vertex κ) :
    ∃ (E : SmallLowerSet (P y).Vertex κ) (_ : D ≤ E)
      (m : T.tensor ((smallLowerSetDiagram (P x).tree.diagram κ).obj B).right (x ⟶[V] y) ⟶
        ((smallLowerSetDiagram (P y).tree.diagram κ).obj E).right),
      T.coefficientMap ((smallLowerSetDiagram (P x).tree.diagram κ).obj B).hom (x ⟶[V] y) ≫ m =
        T.diagramAction F x y ≫ ((smallLowerSetDiagram (P y).tree.diagram κ).obj E).hom ∧
      m ≫ ((P y).smallStageCocone.ι.app E).right =
        T.coefficientMap ((P x).smallStageCocone.ι.app B).right (x ⟶[V] y) ≫
          T.diagramAction G x y := by
  let K := x ⟶[V] y
  let H := T.tensorCoefficient K
  let : IsCardinalPresentable (stage P x B) κ := (P x).good.isCardinalPresentable_restrict B.property
  let : IsCardinalPresentable ((Under.post H).obj (stage P x B)) κ :=
    tensorUnder_presentable T S K _
  obtain ⟨E, hDE, m, hm⟩ := (P y).exists_stageFactor
    (T.diagramAction F x y) (rootedAction T P x y B) D
  exact ⟨E, hDE, m.right, Under.w m, congrArg Under.Hom.right hm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Enlarging the input support permits enlargement of the output support
while retaining a prescribed action on the smaller stage. The equation is
imposed in the under-category and holds on the full hom-object tensor. -/
theorem exists_enrichedStageAction_extending [LocallySmall.{w} A]
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (x y : C) {B B' : SmallLowerSet (P x).Vertex κ} (b : B ≤ B')
    (D : SmallLowerSet (P y).Vertex κ)
    (m : (Under.post (T.tensorCoefficient (x ⟶[V] y))).obj
          ((smallLowerSetDiagram (P x).tree.diagram κ).obj B) ⟶
        (Under.map (T.diagramAction F x y)).obj ((smallLowerSetDiagram (P y).tree.diagram κ).obj D))
    (hm : m.right ≫ ((P y).smallStageCocone.ι.app D).right =
      T.coefficientMap ((P x).smallStageCocone.ι.app B).right (x ⟶[V] y) ≫ T.diagramAction G x y) :
    ∃ (E : SmallLowerSet (P y).Vertex κ) (d : D ≤ E)
      (n : (Under.post (T.tensorCoefficient (x ⟶[V] y))).obj
            ((smallLowerSetDiagram (P x).tree.diagram κ).obj B') ⟶
          (Under.map (T.diagramAction F x y)).obj ((smallLowerSetDiagram (P y).tree.diagram κ).obj E)),
      T.coefficientMap (inclusion (P x).tree.diagram b).right (x ⟶[V] y) ≫ n.right =
          m.right ≫ (inclusion (P y).tree.diagram d).right ∧
      n.right ≫ ((P y).smallStageCocone.ι.app E).right =
        T.coefficientMap ((P x).smallStageCocone.ι.app B').right (x ⟶[V] y) ≫ T.diagramAction G x y := by
  let L := T.tensorCoefficient (x ⟶[V] y)
  let a := T.diagramAction F x y
  let i := (Under.post L).map (inclusion (P x).tree.diagram b)
  let : IsCardinalPresentable (stage P x B) κ := (P x).good.isCardinalPresentable_restrict B.property
  let : IsCardinalPresentable (stage P x B') κ := (P x).good.isCardinalPresentable_restrict B'.property
  let : IsCardinalPresentable ((Under.post L).obj (stage P x B)) κ :=
    tensorUnder_presentable T S (x ⟶[V] y) (stage P x B)
  let : IsCardinalPresentable ((Under.post L).obj (stage P x B')) κ :=
    tensorUnder_presentable T S (x ⟶[V] y) (stage P x B')
  have hcomm : m ≫ (Under.map a).map (leg P y D) = i ≫ rootedAction T P x y B' := by
    apply Under.UnderMorphism.ext
    change m.right ≫ (leg P y D).right =
      L.map (inclusion (P x).tree.diagram b).right ≫ (L.map (leg P x B').right ≫ T.diagramAction G x y)
    have hb : (inclusion (P x).tree.diagram b).right ≫ (leg P x B').right = (leg P x B).right :=
      congrArg Under.Hom.right ((P x).smallStageCocone.w (homOfLE b))
    calc
      _ = L.map (leg P x B).right ≫ T.diagramAction G x y := hm
      _ = L.map ((inclusion (P x).tree.diagram b).right ≫ (leg P x B').right) ≫
          T.diagramAction G x y := congrArg (fun t ↦ L.map t ≫ T.diagramAction G x y) hb.symm
      _ = _ := by rw [L.map_comp, assoc]
  obtain ⟨E, d, n, hn, hl⟩ := (P y).exists_stageSquare
    (P := (Under.post L).obj (stage P x B)) (P' := (Under.post L).obj (stage P x B'))
    a D i (rootedAction T P x y B') m hcomm
  exact ⟨E, d, n, congrArg Under.Hom.right hn, congrArg Under.Hom.right hl⟩

set_option backward.isDefEq.respectTransparency false in
/-- There is a common larger small support at each target for all the
incoming enriched actions out of the prescribed small stages. -/
theorem exists_enrichedStageActions [LocallySmall.{w} A]
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (hC : HasCardinalLT C κ) (B : ∀ x, SmallLowerSet (P x).Vertex κ) :
    ∃ (E : ∀ y, SmallLowerSet (P y).Vertex κ) (_ : ∀ y, B y ≤ E y)
      (m : ∀ x y : C,
        T.tensor ((smallLowerSetDiagram (P x).tree.diagram κ).obj (B x)).right (x ⟶[V] y) ⟶
          ((smallLowerSetDiagram (P y).tree.diagram κ).obj (E y)).right),
      ∀ x y, T.coefficientMap ((smallLowerSetDiagram (P x).tree.diagram κ).obj (B x)).hom
          (x ⟶[V] y) ≫ m x y =
        T.diagramAction F x y ≫ ((smallLowerSetDiagram (P y).tree.diagram κ).obj (E y)).hom ∧
      m x y ≫ ((P y).smallStageCocone.ι.app (E y)).right =
        T.coefficientMap ((P x).smallStageCocone.ι.app (B x)).right (x ⟶[V] y) ≫
          T.diagramAction G x y := by
  classical
  choose D hBD g hg using fun (y x : C) ↦ exists_enrichedStageAction T S P x y (B x) (B y)
  let (y : C) : IsCardinalFiltered (SmallLowerSet (P y).Vertex κ) κ :=
    isCardinalFiltered_smallLowerSet
  let E (y : C) := IsCardinalFiltered.max (D y) hC
  let toE (y x : C) := IsCardinalFiltered.toMax (D y) hC x
  let j (y x : C) := (smallLowerSetDiagram (P y).tree.diagram κ).map (toE y x)
  refine ⟨E, fun y ↦ (hBD y y).trans (leOfHom (toE y y)), fun x y ↦ g y x ≫ (j y x).right,
    fun x y ↦ ⟨?_, ?_⟩⟩
  · exact (assoc _ _ _).symm.trans
      ((congrArg (· ≫ (j y x).right) (hg y x).1).trans
        ((assoc _ _ _).trans (congrArg (T.diagramAction F x y ≫ ·) (Under.w (j y x)))))
  · exact (assoc _ _ _).trans
      ((congrArg (g y x ≫ ·) (congrArg Under.Hom.right ((P y).smallStageCocone.w (toE y x)))).trans
        (hg y x).2)

/-- A small enriched slice is a family of lower stages carrying a single
enriched functor structure. Its two structure maps are the given root and
colimit legs of those stages. -/
structure GoodCellSlice where
  support (x : C) : SmallLowerSet (P x).Vertex κ
  diagram : EnrichedFunctorCategory V C A
  fromSource : F ⟶ diagram
  toTarget : diagram ⟶ G
  identify (x : C) :
    ((smallLowerSetDiagram (P x).tree.diagram κ).obj (support x)).right ≅ diagram.toEnrichedFunctor.obj x
  fromSource_component (x : C) :
    component fromSource x =
      ((smallLowerSetDiagram (P x).tree.diagram κ).obj (support x)).hom ≫ (identify x).hom
  toTarget_component (x : C) :
    component toTarget x = (identify x).inv ≫ ((P x).smallStageCocone.ι.app (support x)).right

theorem GoodCellSlice.fromSource_toTarget (M : GoodCellSlice P) :
    M.fromSource ≫ M.toTarget = f := by
  apply ordinaryComponent_ext
  intro x
  rw [component_comp, M.fromSource_component, M.toTarget_component, assoc, Iso.hom_inv_id_assoc]
  exact Under.w ((P x).smallStageCocone.ι.app (M.support x))

section SmallSliceExistence

variable [LocallySmall.{w} A]
  [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]

include T S in
set_option backward.isDefEq.respectTransparency false in
/-- HTT Lemma A.3.3.15. Prescribed small lower supports are contained in
the supports of an actual enriched slice under the source and over the target. -/
theorem exists_goodCellSlice (hκ : Cardinal.aleph0 < κ) (hC : HasCardinalLT C κ)
    (B : ∀ x, SmallLowerSet (P x).Vertex κ) :
    ∃ M : GoodCellSlice P, ∀ x, B x ≤ M.support x := by
  let R := actionShape (C := C) T
  let φ := tensorActionHom T f
  let Ps (x : C) := (P x).lowerStagePresentation
  let first (B : ∀ x, SmallLowerSet (P x).Vertex κ) :
      DiagramLowerStages.StageStep R φ Ps B := Classical.choice <| by
    obtain ⟨E, hBE, m, hm⟩ := exists_enrichedStageActions T S P hC B
    exact ⟨⟨E, hBE, m, fun x y ↦ (hm x y).1, fun x y ↦ (hm x y).2⟩⟩
  have hcompact (x y : C) {X : A} (U : Under X) (hU : IsCardinalPresentable U κ) :
      IsCardinalPresentable ((Under.post (R.tensor x y)).obj U) κ := by
    let := hU
    exact tensorUnder_presentable T S (x ⟶[V] y) U
  let (x y : C) : (R.tensor x y).IsLeftAdjoint :=
    (S.tensorCotensorAdjunction T (x ⟶[V] y)).isLeftAdjoint
  let (x y : C) : PreservesColimitsOfShape ℕ (R.tensor x y) := inferInstance
  obtain ⟨N, hN⟩ := DiagramLowerStages.exists_actionSlice R φ Ps first hcompact hκ hC B
  let H := ofTensorActions T ⟨_, N.action, N.unit, N.comp⟩
  let fromSource : F ⟶ H := homOfOrdinaryComponents (fun x ↦ ((Ps x).stages.obj (N.support x)).hom) (by
    intro x y
    apply (T.diagramAction_naturality_iff _ x y).1
    rw [ofTensorActions_action]
    exact (N.root x y).symm)
  let toTarget : H ⟶ G := homOfOrdinaryComponents (fun x ↦ ((Ps x).target.ι.app (N.support x)).right) (by
    intro x y
    apply (T.diagramAction_naturality_iff _ x y).1
    rw [ofTensorActions_action]
    exact N.leg x y)
  exact ⟨⟨N.support, H, fromSource, toTarget, fun _ ↦ Iso.refl _,
    fun x ↦ (component_homOfOrdinaryComponents _ _ x).trans (comp_id _).symm,
    fun x ↦ (component_homOfOrdinaryComponents _ _ x).trans (id_comp _).symm⟩, hN⟩

include T S in
/-- The prescribed small supports in HTT Lemma A.3.3.15 can be arbitrary
sets of vertices. A good tree has small lower closures of small sets. -/
theorem exists_goodCellSlice_containing (hκ : Cardinal.aleph0 < κ) (hC : HasCardinalLT C κ)
    (B : ∀ x, Set (P x).Vertex) (hB : ∀ x, HasCardinalLT (B x) κ) :
    ∃ M : GoodCellSlice P, ∀ x, B x ⊆ (M.support x).val := by
  obtain ⟨M, hM⟩ := exists_goodCellSlice T S P hκ hC
    (fun x ↦ smallLowerClosure (P x).good.predecessors (hB x))
  exact ⟨M, fun x ↦ subset_lowerClosure.trans (hM x)⟩

end SmallSliceExistence

section LowerSlices

/-- The object under the source given by the colimit on a lower support. -/
noncomputable abbrev goodCellLowerStage (x : C) (B : LowerSet (P x).Vertex) :=
  colimit (restrict (P x).tree.diagram (B : Set (P x).Vertex))

/-- A slice on the literal lower colimits of the component trees. The lower
supports can be large, as is needed for unions of compatible slices. -/
structure GoodCellLowerSlice where
  support (x : C) : LowerSet (P x).Vertex
  action (x y : C) :
    T.tensor (goodCellLowerStage P x (support x)).right (x ⟶[V] y) ⟶ (goodCellLowerStage P y (support y)).right
  unit (x : C) : T.generator x (goodCellLowerStage P x (support x)).right ≫ action x x = 𝟙 _
  comp (x y z : C) : T.coefficientMap (action x y) (y ⟶[V] z) ≫ action y z =
    tensorComposition T (goodCellLowerStage P x (support x)).right (eComp V x y z) ≫ action x z
  root (x y : C) :
    T.coefficientMap (goodCellLowerStage P x (support x)).hom (x ⟶[V] y) ≫ action x y =
      T.diagramAction F x y ≫ (goodCellLowerStage P y (support y)).hom
  leg (x y : C) :
    action x y ≫ ((P y).intersectionTarget (support y)).right =
      T.coefficientMap ((P x).intersectionTarget (support x)).right (x ⟶[V] y) ≫ T.diagramAction G x y

variable {T P} in
/-- Compatibility means that the canonical inclusions commute with the full
hom-tensor actions. -/
structure GoodCellLowerSlice.Extends (M N : GoodCellLowerSlice T P) : Prop where
  le (x : C) : M.support x ≤ N.support x
  naturality (x y : C) :
    M.action x y ≫ (inclusion (P y).tree.diagram (le y)).right =
      T.coefficientMap (inclusion (P x).tree.diagram (le x)).right (x ⟶[V] y) ≫ N.action x y

variable {T P} in
private noncomputable def GoodCellLowerSlice.actions (M : GoodCellLowerSlice T P) :
    DiagramLowerStages.Actions (actionShape (C := C) T) :=
  ⟨fun x ↦ (goodCellLowerStage P x (M.support x)).right, M.action, M.unit, M.comp⟩

variable {T P} in
/-- The enriched diagram carried by the lower colimits. -/
@[expose] noncomputable def GoodCellLowerSlice.diagram (M : GoodCellLowerSlice T P) :
    EnrichedFunctorCategory V C A :=
  of {
    obj := fun x ↦ (goodCellLowerStage P x (M.support x)).right
    map := fun x y ↦ T.homEquiv _ _ _ (M.action x y)
    map_id := fun x ↦ (generator_action_iff T x _).1 (M.unit x)
    map_comp := fun x y z ↦ ((composition_action_iff T _ _ _ _).1 (M.comp x y z)).symm }

variable {T P} in
@[simp] theorem GoodCellLowerSlice.diagram_action (M : GoodCellLowerSlice T P) (x y : C) :
    T.diagramAction M.diagram x y = M.action x y :=
  (T.homEquiv _ _ _).symm_apply_apply _

variable {T P} in
private noncomputable def GoodCellLowerSlice.sourceActionHom (M : GoodCellLowerSlice T P) :
    DiagramLowerStages.ActionHom (actionShape T) (tensorActions T F) M.actions :=
  ⟨fun x ↦ (goodCellLowerStage P x (M.support x)).hom, fun x y ↦ (M.root x y).symm⟩

variable {T P} in
private noncomputable def GoodCellLowerSlice.targetActionHom (M : GoodCellLowerSlice T P) :
    DiagramLowerStages.ActionHom (actionShape T) M.actions (tensorActions T G) :=
  ⟨fun x ↦ ((P x).intersectionTarget (M.support x)).right, M.leg⟩

variable {T P} in
/-- The transition of compatible enriched slices consists of the actual
inclusions of the lower colimits. -/
noncomputable def GoodCellLowerSlice.Extends.hom {M N : GoodCellLowerSlice T P} (e : M.Extends N) :
    M.diagram ⟶ N.diagram :=
  homOfOrdinaryComponents (fun x ↦ (inclusion (P x).tree.diagram (e.le x)).right) (by
    intro x y
    apply (T.diagramAction_naturality_iff _ x y).1
    rw [GoodCellLowerSlice.diagram_action, GoodCellLowerSlice.diagram_action]
    exact e.naturality x y)

variable {T P} in
@[simp] theorem GoodCellLowerSlice.Extends.component_hom {M N : GoodCellLowerSlice T P}
    (e : M.Extends N) (x : C) :
    component e.hom x = (inclusion (P x).tree.diagram (e.le x)).right :=
  component_homOfOrdinaryComponents _ _ x

variable {T P} in
/-- The original component roots define the enriched map to a slice. -/
noncomputable def GoodCellLowerSlice.fromSource (M : GoodCellLowerSlice T P) : F ⟶ M.diagram :=
  homOfOrdinaryComponents M.sourceActionHom.app (fun x y ↦
    (T.diagramAction_naturality_iff _ x y).1 (by
      rw [GoodCellLowerSlice.diagram_action]
      exact (M.root x y).symm))

variable {T P} in
/-- The original component colimit legs define the enriched map from a slice. -/
noncomputable def GoodCellLowerSlice.toTarget (M : GoodCellLowerSlice T P) : M.diagram ⟶ G :=
  homOfOrdinaryComponents M.targetActionHom.app (fun x y ↦
    (T.diagramAction_naturality_iff _ x y).1 (by
      rw [GoodCellLowerSlice.diagram_action]
      exact M.leg x y))

variable {T P} in
@[simp] theorem GoodCellLowerSlice.component_fromSource (M : GoodCellLowerSlice T P) (x : C) :
    component M.fromSource x = (goodCellLowerStage P x (M.support x)).hom :=
  component_homOfOrdinaryComponents _ _ x

variable {T P} in
@[simp] theorem GoodCellLowerSlice.component_toTarget (M : GoodCellLowerSlice T P) (x : C) :
    component M.toTarget x = ((P x).intersectionTarget (M.support x)).right :=
  component_homOfOrdinaryComponents _ _ x

variable {T P} in
@[simp] theorem GoodCellLowerSlice.fromSource_toTarget (M : GoodCellLowerSlice T P) :
    M.fromSource ≫ M.toTarget = f := by
  apply ordinaryComponent_ext
  intro x
  simp only [component_comp, component_fromSource, component_toTarget]
  exact Under.w ((P x).intersectionTarget (M.support x))

variable {T P} in
@[simp] theorem GoodCellLowerSlice.Extends.source {M N : GoodCellLowerSlice T P} (e : M.Extends N) :
    M.fromSource ≫ e.hom = N.fromSource := by
  apply ordinaryComponent_ext
  intro x
  simp only [component_comp, component_hom, component_fromSource]
  exact Under.w (inclusion (P x).tree.diagram (e.le x))

variable {T P} in
@[simp] theorem GoodCellLowerSlice.Extends.target {M N : GoodCellLowerSlice T P} (e : M.Extends N) :
    e.hom ≫ N.toTarget = M.toTarget := by
  apply ordinaryComponent_ext
  intro x
  simp only [component_comp, component_hom, component_toTarget]
  exact congrArg Under.Hom.right (inclusion_comp_assoc (P x).tree.diagram (e.le x)
    (Set.subset_univ _) (P x).totalIso.hom)

include S in
set_option backward.isDefEq.respectTransparency false in
/-- HTT Lemma A.3.3.16. The actual intersection of the new small slice
with an arbitrary slice is compatible with both of them. -/
theorem exists_goodCellSlice_intersection [LocallySmall.{w} A]
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (M : GoodCellLowerSlice T P)
    (hκ : Cardinal.aleph0 < κ) (hC : HasCardinalLT C κ)
    (B : ∀ x, SmallLowerSet (P x).Vertex κ) :
    ∃ (N I : GoodCellLowerSlice T P),
      (∀ x, (B x).val ≤ N.support x) ∧
      (∀ x, HasCardinalLT (N.support x : Set (P x).Vertex) κ) ∧
      (∀ x, I.support x = M.support x ⊓ N.support x) ∧ I.Extends M ∧ I.Extends N := by
  let R := (actionShape (C := C) T).arrow
  let φ := DiagramLowerStages.ActionHom.arrowFromId M.sourceActionHom (tensorActionHom T f) M.targetActionHom
    (fun x ↦ Under.w ((P x).intersectionTarget (M.support x)))
  let Ps (x : C) : DiagramLowerStages.Presentation (κ := κ) (Under.mk (φ.app x)) :=
    (P x).intersectionStages (M.support x)
  let : HasColimitsOfSize.{w,w} (Arrow A) :=
    inferInstanceAs (HasColimitsOfSize.{w,w} (Comma (𝟭 A) (𝟭 A)))
  let adj (x y : C) := arrowAdjunction (S.tensorCotensorAdjunction T (x ⟶[V] y))
  let (x y : C) : (R.tensor x y).IsLeftAdjoint := (adj x y).isLeftAdjoint
  let (x y : C) : PreservesColimitsOfShape ℕ (R.tensor x y) := inferInstance
  have hcompact (x y : C) {X : Arrow A} (U : Under X) (hU : IsCardinalPresentable U κ) :
      IsCardinalPresentable ((Under.post (R.tensor x y)).obj U) κ := by
    let := hU
    let := arrowAccessible (κ := κ) (S.cotensorCoefficient T (x ⟶[V] y))
    exact postUnder_presentable (adj x y) U
  obtain ⟨Q, hQ⟩ := DiagramLowerStages.exists_actionSlice R φ Ps
    (DiagramLowerStages.factorStageStep R φ Ps hcompact hC) hcompact hκ hC B
  let N : GoodCellLowerSlice T P :=
    ⟨fun x ↦ (Q.support x).val, fun x y ↦ (Q.action x y).right,
      fun x ↦ congrArg Arrow.Hom.right (Q.unit x),
      fun x y z ↦ congrArg Arrow.Hom.right (Q.comp x y z),
      fun x y ↦ congrArg Arrow.Hom.right (Q.root x y),
      fun x y ↦ congrArg Arrow.Hom.right (Q.leg x y)⟩
  have hCompat (x y : C) :
      (Q.action x y).left ≫ (inclusion (P y).tree.diagram
        (inf_le_left : M.support y ⊓ N.support y ≤ M.support y)).right =
      T.coefficientMap (inclusion (P x).tree.diagram
        (inf_le_left : M.support x ⊓ N.support x ≤ M.support x)).right (x ⟶[V] y) ≫ M.action x y := by
    have eq := congrArg Arrow.Hom.left (Q.leg x y)
    change (Q.action x y).left ≫ ((inclusion (P y).tree.diagram Set.inter_subset_left ≫ 𝟙 _).right) =
      T.coefficientMap ((inclusion (P x).tree.diagram Set.inter_subset_left ≫ 𝟙 _).right) (x ⟶[V] y) ≫
        M.action x y at eq
    simpa only [comp_id] using eq
  let I : GoodCellLowerSlice T P :=
    ⟨fun x ↦ M.support x ⊓ N.support x, fun x y ↦ (Q.action x y).left,
      fun x ↦ congrArg Arrow.Hom.left (Q.unit x),
      fun x y z ↦ congrArg Arrow.Hom.left (Q.comp x y z),
      fun x y ↦ congrArg Arrow.Hom.left (Q.root x y),
      fun x y ↦ by
        let i (x : C) := inclusion (P x).tree.diagram
          (inf_le_left : M.support x ⊓ N.support x ≤ M.support x)
        have eq (x : C) : (i x).right ≫ ((P x).intersectionTarget (M.support x)).right =
            ((P x).intersectionTarget (M.support x ⊓ N.support x)).right :=
          congrArg Under.Hom.right (inclusion_comp_assoc (P x).tree.diagram inf_le_left
            (Set.subset_univ _) (P x).totalIso.hom)
        rw [← eq y, ← assoc, hCompat x y, assoc, M.leg]
        change (T.tensorCoefficient (x ⟶[V] y)).map (i x).right ≫
          (T.tensorCoefficient (x ⟶[V] y)).map ((P x).intersectionTarget (M.support x)).right ≫
            T.diagramAction G x y = _
        rw [← Functor.map_comp_assoc, eq x]
        rfl⟩
  exact ⟨N, I, hQ, fun x ↦ (Q.support x).property, fun _ ↦ rfl,
    ⟨fun _ ↦ inf_le_left, hCompat⟩, ⟨fun _ ↦ inf_le_right, fun x y ↦ (Q.action x y).w⟩⟩

include S in
/-- HTT Lemma A.3.3.16 with arbitrary small sets of prescribed vertices. -/
theorem exists_goodCellSlice_intersection_containing [LocallySmall.{w} A]
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (M : GoodCellLowerSlice T P) (hκ : Cardinal.aleph0 < κ) (hC : HasCardinalLT C κ)
    (B : ∀ x, Set (P x).Vertex) (hB : ∀ x, HasCardinalLT (B x) κ) :
    ∃ (N I : GoodCellLowerSlice T P),
      (∀ x, B x ⊆ N.support x) ∧
      (∀ x, HasCardinalLT (N.support x : Set (P x).Vertex) κ) ∧
      (∀ x, I.support x = M.support x ⊓ N.support x) ∧ I.Extends M ∧ I.Extends N := by
  obtain ⟨N, I, hN, hsmall, hI, e, d⟩ := exists_goodCellSlice_intersection T S P M hκ hC
    (fun x ↦ smallLowerClosure (P x).good.predecessors (hB x))
  exact ⟨N, I, fun x ↦ subset_lowerClosure.trans (hN x), hsmall, hI, e, d⟩

section BinaryUnion

variable {T P} {I M N : GoodCellLowerSlice T P}
  (e : I.Extends M) (d : I.Extends N) (hI : ∀ x, I.support x = M.support x ⊓ N.support x)

private noncomputable abbrev unionLeft (x : C) :=
  (inclusion (P x).tree.diagram (le_sup_left : M.support x ≤ M.support x ⊔ N.support x)).right

private noncomputable abbrev unionRight (x : C) :=
  (inclusion (P x).tree.diagram (le_sup_right : N.support x ≤ M.support x ⊔ N.support x)).right

include hI in
private theorem unionPushout (x : C) :
    IsPushout (inclusion (P x).tree.diagram (e.le x)).right
      (inclusion (P x).tree.diagram (d.le x)).right
      (unionLeft (M := M) (N := N) x) (unionRight (M := M) (N := N) x) := by
  let L := (P x).tree.diagram
  let B := M.support x
  let D := N.support x
  have sq := isPushout_lowerUnion L B.lower' D.lower'
  suffices ∀ (U : LowerSet (P x).Vertex) (l : U ≤ B) (r : U ≤ D), U = B ⊓ D →
      IsPushout (inclusion L l).right (inclusion L r).right
        (unionLeft (M := M) (N := N) x) (unionRight (M := M) (N := N) x) from
    this _ (e.le x) (d.le x) (hI x)
  intro U l r hU
  subst U
  exact sq.map (Under.forget (F.toEnrichedFunctor.obj x))

include S hI in
private noncomputable def unionSlice :
    { Q : GoodCellLowerSlice T P // (∀ x, Q.support x = M.support x ⊔ N.support x) ∧
        M.Extends Q ∧ N.Extends Q } := by
  let (x y : C) : (T.tensorCoefficient (x ⟶[V] y)).IsLeftAdjoint :=
    (S.tensorCotensorAdjunction T (x ⟶[V] y)).isLeftAdjoint
  let B (x : C) := M.support x ⊔ N.support x
  let l (x : C) := unionLeft (M := M) (N := N) x
  let r (x : C) := unionRight (M := M) (N := N) x
  let L (x y : C) := T.tensorCoefficient (x ⟶[V] y)
  let sq (x : C) := unionPushout e d hI x
  let tensorSq (x y : C) := (sq x).map (L x y)
  let action (x y : C) : (L x y).obj (goodCellLowerStage P x (B x)).right ⟶
      (goodCellLowerStage P y (B y)).right :=
    (tensorSq x y).desc (M.action x y ≫ l y) (N.action x y ≫ r y) (by
      calc
        _ = I.action x y ≫ (inclusion (P y).tree.diagram (e.le y)).right ≫ l y :=
          (assoc _ _ _).symm.trans (congrArg (· ≫ l y) (e.naturality x y).symm) |>.trans (assoc _ _ _)
        _ = I.action x y ≫ (inclusion (P y).tree.diagram (d.le y)).right ≫ r y :=
          congrArg (I.action x y ≫ ·) (sq y).w
        _ = _ := (assoc _ _ _).symm.trans (congrArg (· ≫ r y) (d.naturality x y)) |>.trans (assoc _ _ _))
  have hl (x y : C) : (L x y).map (l x) ≫ action x y = M.action x y ≫ l y :=
    (tensorSq x y).inl_desc _ _ _
  have hr (x y : C) : (L x y).map (r x) ≫ action x y = N.action x y ≫ r y :=
    (tensorSq x y).inr_desc _ _ _
  have hRoot (x : C) :
      (goodCellLowerStage P x (M.support x)).hom ≫ l x = (goodCellLowerStage P x (B x)).hom :=
    Under.w (inclusion (P x).tree.diagram le_sup_left)
  have hLegL (x : C) : l x ≫ ((P x).intersectionTarget (B x)).right =
      ((P x).intersectionTarget (M.support x)).right :=
    congrArg Under.Hom.right (inclusion_comp_assoc (P x).tree.diagram le_sup_left
      (Set.subset_univ _) (P x).totalIso.hom)
  have hLegR (x : C) : r x ≫ ((P x).intersectionTarget (B x)).right =
      ((P x).intersectionTarget (N.support x)).right :=
    congrArg Under.Hom.right (inclusion_comp_assoc (P x).tree.diagram le_sup_right
      (Set.subset_univ _) (P x).totalIso.hom)
  let Q : GoodCellLowerSlice T P :=
    ⟨B, action, fun x ↦ by
      apply (sq x).hom_ext
      · change l x ≫ (_ ≫ _) = l x ≫ _
        erw [← generator_naturality_assoc, hl, ← assoc, M.unit, id_comp, comp_id]
      · change r x ≫ (_ ≫ _) = r x ≫ _
        erw [← generator_naturality_assoc, hr, ← assoc, N.unit, id_comp, comp_id],
    fun x y z ↦ by
      apply ((tensorSq x y).map (L y z)).hom_ext
      · change (L y z).map ((L x y).map (l x)) ≫ _ = (L y z).map ((L x y).map (l x)) ≫ _
        erw [← Functor.map_comp_assoc, hl, Functor.map_comp, assoc, hl, ← assoc, M.comp,
          ← tensorComposition_naturality_assoc, hl, assoc]
        rfl
      · change (L y z).map ((L x y).map (r x)) ≫ _ = (L y z).map ((L x y).map (r x)) ≫ _
        erw [← Functor.map_comp_assoc, hr, Functor.map_comp, assoc, hr, ← assoc, N.comp,
          ← tensorComposition_naturality_assoc, hr, assoc]
        rfl,
    fun x y ↦ by
      change (L x y).map (goodCellLowerStage P x (B x)).hom ≫ _ = _
      erw [← hRoot x, Functor.map_comp, assoc, hl, ← assoc, M.root, assoc, hRoot y]
      rfl,
    fun x y ↦ by
      apply (tensorSq x y).hom_ext
      · change (L x y).map (l x) ≫ _ = (L x y).map (l x) ≫
          ((L x y).map ((P x).intersectionTarget (B x)).right ≫ _)
        erw [← assoc, hl, assoc, hLegL, ← Functor.map_comp_assoc, hLegL]
        exact M.leg x y
      · change (L x y).map (r x) ≫ _ = (L x y).map (r x) ≫
          ((L x y).map ((P x).intersectionTarget (B x)).right ≫ _)
        erw [← assoc, hr, assoc, hLegR, ← Functor.map_comp_assoc, hLegR]
        exact N.leg x y⟩
  exact ⟨Q, fun _ ↦ rfl, ⟨fun _ ↦ le_sup_left, fun x y ↦ (hl x y).symm⟩,
    ⟨fun _ ↦ le_sup_right, fun x y ↦ (hr x y).symm⟩⟩

end BinaryUnion

section SliceColimits

variable {T P}

set_option backward.isDefEq.respectTransparency false in
private theorem GoodCellLowerSlice.Extends.trans {L M N : GoodCellLowerSlice T P}
    (e : L.Extends M) (d : M.Extends N) : L.Extends N := by
  refine ⟨fun x ↦ (e.le x).trans (d.le x), fun x y ↦ ?_⟩
  let i (x : C) := (inclusion (P x).tree.diagram (e.le x)).right
  let j (x : C) := (inclusion (P x).tree.diagram (d.le x)).right
  have eq (x : C) : (inclusion (P x).tree.diagram ((e.le x).trans (d.le x))).right = i x ≫ j x :=
    (congrArg Under.Hom.right (inclusion_comp (P x).tree.diagram (e.le x) (d.le x))).symm
  rw [eq x, eq y, ← assoc, e.naturality, assoc, d.naturality]
  exact (((T.tensorCoefficient (x ⟶[V] y)).map_comp_assoc (i x) (j x) _)).symm

private theorem GoodCellLowerSlice.Extends.comp_hom {L M N : GoodCellLowerSlice T P}
    (e : L.Extends M) (d : M.Extends N) : e.hom ≫ d.hom = (e.trans d).hom := by
  apply ordinaryComponent_ext
  intro x
  simp only [component_comp, component_hom]
  exact congrArg Under.Hom.right (inclusion_comp (P x).tree.diagram (e.le x) (d.le x))

private theorem GoodCellLowerSlice.Extends.refl (M : GoodCellLowerSlice T P) : M.Extends M :=
  ⟨fun _ ↦ le_rfl, fun x y ↦ by
    change M.action x y ≫ _ = (T.tensorCoefficient (x ⟶[V] y)).map _ ≫ M.action x y
    simp only [inclusion_refl, Under.id_right, comp_id, (T.tensorCoefficient _).map_id]
    exact (id_comp _).symm⟩

universe k l

variable {K : Type k} [Category.{l} K]
  {D : K ⥤ EnrichedFunctorCategory V C A} (U : ∀ x, LowerSet (P x).Vertex)
  (legs : ∀ x : C, D ⋙ evaluation x ⟶ (Functor.const K).obj (goodCellLowerStage P x (U x)).right)
  (hc : ∀ x : C, IsColimit (Cocone.mk _ (legs x)))

/-- The enriched colimit on prescribed actual lower-stage objects. -/
private noncomputable def lowerColimitCocone : Cocone D := by
  let (B : A) : ((eHomFunctor V A).flip.obj B).IsRightAdjoint :=
    (S.cotensorParameterAdjunction B).isRightAdjoint
  exact pointwiseColimitCocone D (fun x ↦ Cocone.mk _ (legs x)) hc

private noncomputable def lowerColimitIsColimit :
    IsColimit (lowerColimitCocone S U legs hc) := by
  let (B : A) : ((eHomFunctor V A).flip.obj B).IsRightAdjoint :=
    (S.cotensorParameterAdjunction B).isRightAdjoint
  exact pointwiseColimitIsColimit D (fun x ↦ Cocone.mk _ (legs x)) hc

private theorem lowerColimit_component (i : K) (x : C) :
    component ((lowerColimitCocone S U legs hc).ι.app i) x = (legs x).app i := by
  let (B : A) : ((eHomFunctor V A).flip.obj B).IsRightAdjoint :=
    (S.cotensorParameterAdjunction B).isRightAdjoint
  let L (x : C) : Cocone (D ⋙ evaluation x) := ⟨_, legs x⟩
  exact component_homOfOrdinaryComponents (F := D.obj i) (G := pointwiseColimit D L hc)
    (fun x ↦ (L x).ι.app i) (fun y z ↦ (colimitHom_ι D L hc y z i).symm) x

set_option backward.isDefEq.respectTransparency false in
private noncomputable def lowerColimitSlice (u : D ⟶ (Functor.const K).obj G)
    (hleg : ∀ i x, (legs x).app i ≫ ((P x).intersectionTarget (U x)).right =
      component (u.app i) x)
    (i : K) (b : F ⟶ D.obj i)
    (hroot : ∀ x, component b x ≫ (legs x).app i = (goodCellLowerStage P x (U x)).hom) :
    GoodCellLowerSlice T P := by
  let c := lowerColimitCocone S U legs hc
  let h := lowerColimitIsColimit S U legs hc
  let a : F ⟶ c.pt := b ≫ c.ι.app i
  have ha (x : C) : component a x = (goodCellLowerStage P x (U x)).hom := by
    rw [component_comp, lowerColimit_component]
    exact hroot x
  let v := h.desc (Cocone.mk G u)
  have hv (x : C) : component v x = ((P x).intersectionTarget (U x)).right := by
    apply (hc x).hom_ext
    intro j
    have eq := congrArg (fun t ↦ component t x) (h.fac (Cocone.mk G u) j)
    rw [component_comp, lowerColimit_component] at eq
    exact eq.trans (hleg j x).symm
  exact ⟨U, T.diagramAction c.pt, generator_action T c.pt, composition_action T c.pt,
    fun x y ↦ by
      have eq := (T.diagramAction_naturality a x y).symm
      rw [ha x, ha y] at eq
      exact eq,
    fun x y ↦ by
      have eq := T.diagramAction_naturality v x y
      rw [hv x, hv y] at eq
      exact eq⟩

end SliceColimits

section Exhaustion

variable {T P}

set_option backward.isDefEq.respectTransparency false in
private noncomputable def GoodCellLowerSlice.empty : GoodCellLowerSlice T P := by
  let B (x : C) : LowerSet (P x).Vertex := ⊥
  let e (x : C) : (goodCellLowerStage P x ⊥).right ≅ F.toEnrichedFunctor.obj x :=
    (Under.forget (F.toEnrichedFunctor.obj x)).mapIso (P x).tree.emptyColimitIso
  let L (x y : C) := T.tensorCoefficient (x ⟶[V] y)
  let action (x y : C) : (L x y).obj (goodCellLowerStage P x (B x)).right ⟶
      (goodCellLowerStage P y (B y)).right :=
    (L x y).map (e x).hom ≫ T.diagramAction F x y ≫ (e y).inv
  have hroot (x : C) : (goodCellLowerStage P x (B x)).hom = (e x).inv :=
    (P x).tree.emptyColimitIso_inv_right.symm
  have hleg (x : C) :
      ((P x).intersectionTarget (B x)).right = (e x).hom ≫ component f x := by
    apply (cancel_epi (e x).inv).mp
    erw [Iso.inv_hom_id_assoc, ← hroot x]
    exact Under.w ((P x).intersectionTarget (B x))
  refine ⟨B, action, fun x ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · dsimp only [action]
    erw [generator_naturality_assoc, generator_action_assoc]
    exact (e x).hom_inv_id
  · change (L y z).map (action x y) ≫ action y z = _
    dsimp only [action]
    simp only [(L y z).map_comp, assoc]
    erw [← (L y z).map_comp_assoc (e y).inv (e y).hom, Iso.inv_hom_id, (L y z).map_id,
      id_comp, composition_action_assoc, ← tensorComposition_naturality_assoc]
    rfl
  · change (L x y).map (goodCellLowerStage P x (B x)).hom ≫ action x y = _
    dsimp only [action]
    erw [hroot x, hroot y, ← (L x y).map_comp_assoc, Iso.inv_hom_id, (L x y).map_id, id_comp]
  · dsimp only [action]
    erw [hleg x, hleg y, assoc, assoc, Iso.inv_hom_id_assoc, T.diagramAction_naturality,
      ← Functor.map_comp_assoc]
    rfl

variable {J : Type k} [Preorder J] [IsDirectedOrder J] [Nonempty J]
  (M : J → GoodCellLowerSlice T P) (compatible : ∀ {i j}, i ≤ j → (M i).Extends (M j))

private noncomputable def directedSliceDiagram : J ⥤ EnrichedFunctorCategory V C A where
  obj i := (M i).diagram
  map t := (compatible (leOfHom t)).hom
  map_id i := ordinaryComponent_ext fun x ↦ by
    simp only [GoodCellLowerSlice.Extends.component_hom, component_id, inclusion_refl, Under.id_right]
    rfl
  map_comp s t := ((compatible (leOfHom s)).comp_hom (compatible (leOfHom t))).symm

variable {M compatible} in
private noncomputable def directedSliceCocone (N : GoodCellLowerSlice T P)
    (e : ∀ i, (M i).Extends N) : Cocone (directedSliceDiagram M compatible) :=
  ⟨N.diagram, ⟨fun i ↦ (e i).hom, fun i j t ↦ by
    change (compatible (leOfHom t)).hom ≫ (e j).hom = (e i).hom ≫ 𝟙 _
    rw [comp_id]
    exact (compatible (leOfHom t)).comp_hom (e j)⟩⟩

private structure DirectedSliceColimit where
  slice : GoodCellLowerSlice T P
  into (i : J) : (M i).Extends slice
  isColimit : IsColimit (directedSliceCocone (compatible := compatible) slice into)

private def directedSupport (x : C) : LowerSet (P x).Vertex :=
  ⟨⋃ i : J, ((M i).support x : Set (P x).Vertex),
    isLowerSet_iUnion (fun i : J ↦ ((M i).support x).lower')⟩

omit [Preorder J] [IsDirectedOrder J] [Nonempty J] in
private theorem le_directedSupport (i : J) (x : C) : (M i).support x ≤ directedSupport M x :=
  Set.subset_iUnion (fun j ↦ ((M j).support x : Set (P x).Vertex)) i

private def componentSupports (x : C) (i : J) : Set (P x).Vertex := (M i).support x

include compatible in
omit [IsDirectedOrder J] [Nonempty J] in
private theorem componentSupports_mono (x : C) : Monotone (componentSupports M x) :=
  fun _ _ h ↦ (compatible h).le x

set_option backward.isDefEq.respectTransparency false in
private noncomputable def componentDiagramIso (x : C) :
    stageDiagramPreorder (P x).tree.diagram (componentSupports M x) (componentSupports_mono M compatible x) ⋙
      Under.forget (F.toEnrichedFunctor.obj x) ≅ directedSliceDiagram M compatible ⋙ evaluation x :=
  NatIso.ofComponents (fun i ↦ Iso.refl _) (by
    intro i j t
    change (inclusion (P x).tree.diagram ((compatible (leOfHom t)).le x)).right ≫ 𝟙 _ =
      𝟙 _ ≫ component ((compatible (leOfHom t)).hom) x
    erw [comp_id, id_comp, GoodCellLowerSlice.Extends.component_hom])

private noncomputable abbrev componentLowerColimitCocone (x : C) :=
  (Under.forget (F.toEnrichedFunctor.obj x)).mapCocone
    (stageCoconePreorder (P x).tree.diagram (componentSupports M x) (componentSupports_mono M compatible x)
      (Set.subset_iUnion (componentSupports M x)))

private noncomputable def componentLowerColimitLegs (x : C) :
    directedSliceDiagram M compatible ⋙ evaluation x ⟶
      (Functor.const J).obj (goodCellLowerStage P x (directedSupport M x)).right :=
  ((Cocone.precompose (componentDiagramIso M compatible x).inv).obj
    (componentLowerColimitCocone M compatible x)).ι

omit [IsDirectedOrder J] [Nonempty J] in
set_option backward.isDefEq.respectTransparency false in
private theorem componentLowerColimitLegs_eq (x : C) (i : J) :
    (componentLowerColimitLegs M compatible x).app i =
      (inclusion (P x).tree.diagram (le_directedSupport M i x)).right := by
  change 𝟙 _ ≫ (inclusion (P x).tree.diagram (le_directedSupport M i x)).right = _
  exact id_comp _

private noncomputable def componentLowerColimitIsColimit (x : C) :
    IsColimit (Cocone.mk _ (componentLowerColimitLegs M compatible x)) := by
  let : IsFiltered J := inferInstance
  let : IsConnected J := IsFiltered.isConnected _
  exact ((IsColimit.precomposeInvEquiv (componentDiagramIso M compatible x)
    (componentLowerColimitCocone M compatible x)).symm)
      (isColimitOfPreserves (Under.forget (F.toEnrichedFunctor.obj x))
        (isColimit_stageUnionCoconePreorder (P x).tree.diagram (componentSupports M x)
          (componentSupports_mono M compatible x)))

include S in
set_option backward.isDefEq.respectTransparency false in
private noncomputable def directedSliceColimit : DirectedSliceColimit M compatible := by
  let U := directedSupport M
  let leU := le_directedSupport M
  let D := directedSliceDiagram M compatible
  let leg := componentLowerColimitLegs M compatible
  let hc := componentLowerColimitIsColimit M compatible
  let target : D ⟶ (Functor.const J).obj G :=
    ⟨fun i ↦ (M i).toTarget, fun i j t ↦ by
      change (compatible (leOfHom t)).hom ≫ (M j).toTarget = (M i).toTarget ≫ 𝟙 _
      rw [comp_id, GoodCellLowerSlice.Extends.target]⟩
  let i := Classical.arbitrary J
  let N : GoodCellLowerSlice T P :=
    lowerColimitSlice S U leg hc target (fun j x ↦ by
      rw [GoodCellLowerSlice.component_toTarget, componentLowerColimitLegs_eq]
      exact congrArg Under.Hom.right (inclusion_comp_assoc (P x).tree.diagram (leU j x)
        (Set.subset_univ _) (P x).totalIso.hom))
      i (M i).fromSource (fun x ↦ by
        rw [GoodCellLowerSlice.component_fromSource, componentLowerColimitLegs_eq]
        exact Under.w _)
  have e (i : J) : (M i).Extends N := by
    refine ⟨leU i, fun x y ↦ ?_⟩
    let c := lowerColimitCocone S U leg hc
    let t : (M i).diagram ⟶ c.pt := c.ι.app i
    have h := T.diagramAction_naturality t x y
    rw [GoodCellLowerSlice.diagram_action] at h
    have hcomp (x : C) : component t x = (leg x).app i := lowerColimit_component S U leg hc i x
    rw [hcomp x, hcomp y, componentLowerColimitLegs_eq, componentLowerColimitLegs_eq] at h
    exact h
  refine ⟨N, e, isColimit_of_components S _ fun x ↦ ?_⟩
  apply (hc x).ofIsoColimit
  refine Cocone.ext (Iso.refl _) (fun i ↦ ?_)
  change (leg x).app i ≫ 𝟙 _ = component (e i).hom x
  erw [comp_id, componentLowerColimitLegs_eq, GoodCellLowerSlice.Extends.component_hom]

variable {X Y : EnrichedFunctorCategory V C A} {a : F ⟶ X} {b : G ⟶ Y} {p : X ⟶ Y}

private structure SliceLift (sq : CommSq a f p b) where
  slice : GoodCellLowerSlice T P
  map : slice.diagram ⟶ X
  source : slice.fromSource ≫ map = a
  target : map ≫ p = slice.toTarget ≫ b

variable {sq : CommSq a f p b}

private instance : Preorder (SliceLift (T := T) (P := P) sq) where
  le l m := ∃ e : l.slice.Extends m.slice, e.hom ≫ m.map = l.map
  le_refl l := ⟨GoodCellLowerSlice.Extends.refl l.slice, ordinaryComponent_ext fun x ↦ by
    simp only [component_comp, GoodCellLowerSlice.Extends.component_hom, inclusion_refl, Under.id_right]
    exact id_comp _⟩
  le_trans l m n := by
    rintro ⟨e, he⟩ ⟨d, hd⟩
    exact ⟨e.trans d, by rw [← e.comp_hom d, assoc, hd, he]⟩

set_option backward.isDefEq.respectTransparency false in
private noncomputable def emptySliceLift (sq : CommSq a f p b) : SliceLift (T := T) (P := P) sq := by
  let M := GoodCellLowerSlice.empty (T := T) (P := P)
  let e (x : C) : (goodCellLowerStage P x ⊥).right ≅ F.toEnrichedFunctor.obj x :=
    (Under.forget (F.toEnrichedFunctor.obj x)).mapIso (P x).tree.emptyColimitIso
  let m : M.diagram ⟶ X := homOfOrdinaryComponents (fun x ↦ (e x).hom ≫ component a x) (by
    intro x y
    apply (T.diagramAction_naturality_iff _ x y).1
    rw [GoodCellLowerSlice.diagram_action]
    change ((T.tensorCoefficient (x ⟶[V] y)).map (e x).hom ≫ T.diagramAction F x y ≫ (e y).inv) ≫ _ = _
    erw [assoc, assoc, Iso.inv_hom_id_assoc, T.diagramAction_naturality]
    change (T.tensorCoefficient (x ⟶[V] y)).map (e x).hom ≫
        (T.tensorCoefficient (x ⟶[V] y)).map (component a x) ≫ T.diagramAction X x y =
      (T.tensorCoefficient (x ⟶[V] y)).map ((e x).hom ≫ component a x) ≫ T.diagramAction X x y
    rw [Functor.map_comp, assoc])
  have eq (x : C) : component m x = (e x).hom ≫ component a x :=
    component_homOfOrdinaryComponents _ _ x
  refine ⟨M, m, ?_, ?_⟩
  · apply ordinaryComponent_ext
    intro x
    rw [component_comp, GoodCellLowerSlice.component_fromSource, eq]
    change (goodCellLowerStage P x ⊥).hom ≫ (e x).hom ≫ component a x = _
    have h : (goodCellLowerStage P x ⊥).hom = (e x).inv :=
      (P x).tree.emptyColimitIso_inv_right.symm
    rw [h, Iso.inv_hom_id_assoc]
  · apply ordinaryComponent_ext
    intro x
    rw [component_comp, eq, component_comp, GoodCellLowerSlice.component_toTarget]
    apply (cancel_epi (e x).inv).mp
    have h : (goodCellLowerStage P x ⊥).hom = (e x).inv :=
      (P x).tree.emptyColimitIso_inv_right.symm
    have hv : (e x).inv ≫ ((P x).intersectionTarget ⊥).right = component f x := by
      rw [← h]
      exact Under.w ((P x).intersectionTarget ⊥)
    change (e x).inv ≫ ((e x).hom ≫ component a x) ≫ component p x =
      (e x).inv ≫ ((P x).intersectionTarget ⊥).right ≫ component b x
    erw [assoc, Iso.inv_hom_id_assoc, ← assoc, hv]
    simpa only [component_comp] using congrArg (fun t ↦ component t x) sq.w

include S in
set_option backward.isDefEq.respectTransparency false in
private noncomputable def unionSliceLift (L : J → SliceLift (T := T) (P := P) sq) (hL : Monotone L) :
    {m : SliceLift (T := T) (P := P) sq // ∀ i, L i ≤ m} := by
  let M (i : J) := (L i).slice
  let compat {i j : J} (h : i ≤ j) : (M i).Extends (M j) := (hL h).choose
  let Q := directedSliceColimit S M compat
  let u : Cocone (directedSliceDiagram M compat) :=
    ⟨X, ⟨fun i ↦ (L i).map, fun i j t ↦ by
      change (compat (leOfHom t)).hom ≫ (L j).map = (L i).map ≫ 𝟙 _
      rw [comp_id]
      exact (hL (leOfHom t)).choose_spec⟩⟩
  let h := Q.isColimit
  let d : Q.slice.diagram ⟶ X := h.desc u
  have fac (i : J) : (Q.into i).hom ≫ d = (L i).map := h.fac u i
  refine ⟨⟨Q.slice, d, ?_, ?_⟩, fun i ↦ ⟨Q.into i, fac i⟩⟩
  · let i := Classical.arbitrary J
    rw [← (Q.into i).source, assoc, fac]
    exact (L i).source
  · apply h.hom_ext
    intro i
    change (Q.into i).hom ≫ (d ≫ p) = (Q.into i).hom ≫ (Q.slice.toTarget ≫ b)
    rw [← assoc, fac, ← assoc, (Q.into i).target]
    exact (L i).target

include S in
set_option backward.isDefEq.respectTransparency false in
/-- Compatible partial lifts on the actual component trees extend to a lift
against the original enriched transformation. -/
theorem hasLiftingProperty_of_enrichedSlice_extensions [LocallySmall.{w} A]
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (hκ : Cardinal.aleph0 < κ) (hC : HasCardinalLT C κ) (p : X ⟶ Y)
    (step : ∀ {M N : GoodCellLowerSlice T P} (e : M.Extends N),
      (∀ x, HasCardinalLT (↥((N.support x : Set (P x).Vertex) \ (M.support x : Set (P x).Vertex))) κ) →
      HasLiftingProperty e.hom p) : HasLiftingProperty f p := by
  classical
  refine ⟨fun {a b} sq ↦ ?_⟩
  let L := SliceLift (T := T) (P := P) sq
  let : Nonempty L := ⟨emptySliceLift sq⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := L) (fun chain hc hn ↦ by
    let : Nonempty chain := hn.to_subtype
    let : IsDirectedOrder chain := ⟨fun i j ↦ by
      rcases hc.total i.property j.property with h | h
      · exact ⟨j, h, le_rfl⟩
      · exact ⟨i, le_rfl, h⟩⟩
    let u := unionSliceLift S (fun i : chain ↦ i.val) (fun _ _ h ↦ h)
    exact ⟨u.val, fun l hl ↦ u.property ⟨l, hl⟩⟩)
  have full (x : C) : m.slice.support x = ⊤ := by
    apply le_antisymm le_top
    intro v _
    let seed (y : C) : SmallLowerSet (P y).Vertex κ := if h : y = x then
      h.symm ▸ ⟨LowerSet.Iic v, hasCardinalLT_Iic v ((P x).good.predecessors v)⟩
      else ⟨⊥, show HasCardinalLT (↥(∅ : Set (P y).Vertex)) κ from
        hasCardinalLT_of_finite _ κ hκ.le⟩
    obtain ⟨N, I, hseed, hsmall, hI, e, d⟩ := exists_goodCellSlice_intersection T S P m.slice hκ hC seed
    obtain ⟨U, hU, a, _⟩ := unionSlice S e d hI
    have hd (y : C) : HasCardinalLT
        (↥((U.support y : Set (P y).Vertex) \ (m.slice.support y : Set (P y).Vertex))) κ := by
      rw [hU y]
      exact (hsmall y).of_injective
        (Set.inclusion (fun _ hx ↦ hx.1.resolve_left hx.2)) (Set.inclusion_injective _)
    let : HasLiftingProperty a.hom p := step a hd
    let s : CommSq m.map a.hom p (U.toTarget ≫ b) :=
      ⟨by rw [m.target, ← assoc, a.target]⟩
    let n : L := ⟨U, s.lift, by rw [← a.source, assoc, s.fac_left, m.source], s.fac_right⟩
    obtain ⟨back, _⟩ := hm (show m ≤ n from ⟨a, s.fac_left⟩)
    apply back.le x
    rw [hU x]
    apply Or.inr
    apply hseed x
    rw [show (seed x).val = LowerSet.Iic v by simp [seed]]
    exact le_rfl
  let (x : C) : IsIso (component m.slice.toTarget x) := by
    rw [GoodCellLowerSlice.component_toTarget]
    suffices ∀ B : LowerSet (P x).Vertex, B = ⊤ → IsIso ((P x).intersectionTarget B).right from
      this _ (full x)
    intro B hB
    subst B
    change IsIso (inclusion (P x).tree.diagram Set.Subset.rfl ≫ (P x).totalIso.hom).right
    rw [inclusion_refl, id_comp]
    exact (Under.forget _).map_isIso (P x).totalIso.hom
  let : IsIso m.slice.toTarget := isIso_of_components _
  refine CommSq.HasLift.mk' ⟨inv m.slice.toTarget ≫ m.map, ?_, ?_⟩
  · calc
      _ = (m.slice.fromSource ≫ m.slice.toTarget) ≫ inv m.slice.toTarget ≫ m.map :=
        congrArg (· ≫ inv m.slice.toTarget ≫ m.map) m.slice.fromSource_toTarget.symm
      _ = _ := by rw [assoc, IsIso.hom_inv_id_assoc, m.source]
  · rw [assoc, m.target, IsIso.inv_hom_id_assoc]

end Exhaustion

end LowerSlices

section CompactPushoutDescent

variable {K : Type w} [SmallCategory K]
  {D : K ⥤ EnrichedFunctorCategory V C A} {c : Cocone D}
  [HasPushouts A] {i₀ : K} {Y : C → A}
  {p : ∀ x, (D.obj i₀).toEnrichedFunctor.obj x ⟶ Y x}
  (g : c.pt ⟶ G) (r : ∀ x, Y x ⟶ G.toEnrichedFunctor.obj x)
  (sq : ∀ x, IsPushout (component (c.ι.app i₀) x) (p x) (component g x) (r x))

private noncomputable abbrev pushStage (x : C) : Under i₀ ⥤ A :=
  FilteredCobaseChange.diagram (D := D ⋙ evaluation x) (p x)

private abbrev pushSource (x : C) := (evaluation x).mapCocone c

include sq in
omit [HasColimitsOfSize.{w, w} A] [HasPushouts A] in
private theorem pushSquare (x : C) :
    IsPushout ((pushSource (c := c) x).ι.app i₀) (p x) (component g x) (r x) := sq x

private noncomputable abbrev pushLeg (x : C) : Cocone (pushStage (p := p) x) :=
  FilteredCobaseChange.cocone (c := pushSource (c := c) x) (p x) (pushSquare g r sq x)

private noncomputable abbrev inSource (x : C) (i : Under i₀) :
    (D.obj i.right).toEnrichedFunctor.obj x ⟶ (pushStage (p := p) x).obj i :=
  pushout.inl (component (D.map i.hom) x) (p x)

private noncomputable abbrev inCell (x : C) (i : Under i₀) :
    Y x ⟶ (pushStage (p := p) x).obj i :=
  pushout.inr (component (D.map i.hom) x) (p x)

omit [HasColimitsOfSize.{w, w} A] in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
private theorem inSource_map {i j : Under i₀} (t : i ⟶ j) (x : C) :
    inSource (p := p) x i ≫ (pushStage (p := p) x).map t =
      component (D.map t.right) x ≫ inSource (p := p) x j :=
  pushout.inl_desc _ _ _

omit [HasColimitsOfSize.{w, w} A] in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
private theorem inCell_map {i j : Under i₀} (t : i ⟶ j) (x : C) :
    inCell (p := p) x i ≫ (pushStage (p := p) x).map t = inCell (p := p) x j :=
  pushout.inr_desc _ _ _

omit [HasColimitsOfSize.{w, w} A] in
@[reassoc (attr := simp)]
private theorem inSource_leg (x : C) (i : Under i₀) :
    inSource (p := p) x i ≫ (pushLeg g r sq x).ι.app i = component (c.ι.app i.right) x ≫ component g x := by
  have h := FilteredCobaseChange.inl_cocone (D := D ⋙ evaluation x) (i := i₀)
    (c := pushSource (c := c) x) (l := component g x) (r := r x) (p x) (pushSquare g r sq x) i
  change inSource (p := p) x i ≫ (pushLeg g r sq x).ι.app i =
    component (c.ι.app i.right) x ≫ component g x at h
  exact h

omit [HasColimitsOfSize.{w, w} A] in
@[reassoc (attr := simp)]
private theorem inCell_leg (x : C) (i : Under i₀) :
    inCell (p := p) x i ≫ (pushLeg g r sq x).ι.app i = r x := by
  have h := FilteredCobaseChange.inr_cocone (D := D ⋙ evaluation x) (i := i₀)
    (c := pushSource (c := c) x) (l := component g x) (r := r x) (p x) (pushSquare g r sq x) i
  change inCell (p := p) x i ≫ (pushLeg g r sq x).ι.app i = r x at h
  exact h

include S in
private noncomputable def pushStageIsColimit [IsCardinalFiltered K κ] (hc : IsColimit c) (x : C) :
    IsColimit (pushLeg g r sq x) := by
  let : IsFiltered K := isFiltered_of_isCardinalFiltered K κ
  let : PreservesColimitsOfSize.{w, w} (evaluation (V := V) (A := A) x) :=
    evaluation_preservesColimitsOfSize S x
  exact FilteredCobaseChange.isColimit (c := pushSource (c := c) x) (p x) (pushSquare g r sq x)
    (isColimitOfPreserves (evaluation x) hc)

private abbrev cellAction (i : Under i₀) :=
  ∀ x y : C, T.tensor (Y x) (x ⟶[V] y) ⟶ (pushStage (p := p) y).obj i

private def cellBoundary {i : Under i₀} (m : cellAction (p := p) T i) : Prop :=
  ∀ x y, T.coefficientMap (p x) (x ⟶[V] y) ≫ m x y =
    T.coefficientMap (component (D.map i.hom) x) (x ⟶[V] y) ≫ T.diagramAction (D.obj i.right) x y ≫
      inSource (p := p) y i

private def cellOverTarget {i : Under i₀} (m : cellAction (p := p) T i) : Prop :=
  ∀ x y, m x y ≫ (pushLeg g r sq y).ι.app i =
    T.coefficientMap (r x) (x ⟶[V] y) ≫ T.diagramAction G x y

private noncomputable abbrev cellChange {i j : Under i₀} (m : cellAction (p := p) T i) (t : i ⟶ j) :
    cellAction (p := p) T j :=
  fun x y ↦ m x y ≫ (pushStage (p := p) y).map t

omit [HasColimitsOfSize.{w, w} A] in
private theorem cellChange_over {i j : Under i₀} {m : cellAction (p := p) T i}
    (hm : cellOverTarget T g r sq m) (t : i ⟶ j) :
    cellOverTarget T g r sq (cellChange T m t) := fun x y ↦ by
  change (m x y ≫ (pushStage (p := p) y).map t) ≫ _ = _
  rw [assoc, (pushLeg g r sq y).w t]
  exact hm x y

omit [HasColimitsOfSize.{w, w} A] in
set_option backward.isDefEq.respectTransparency false in
private theorem cellBoundary_change {i j : Under i₀} {m : cellAction (p := p) T i}
    (hm : cellBoundary T m) (t : i ⟶ j) : cellBoundary T (cellChange T m t) := by
  intro x y
  let L := T.tensorCoefficient (x ⟶[V] y)
  have he : component (D.map i.hom) x ≫ component (D.map t.right) x =
      component (D.map j.hom) x := by rw [← component_comp, ← D.map_comp, Under.w t]
  change L.map (p x) ≫ (m x y ≫ (pushStage (p := p) y).map t) =
    L.map (component (D.map j.hom) x) ≫ _
  erw [← assoc, hm x y, assoc, assoc, inSource_map, ← assoc (T.diagramAction _ _ _),
    T.diagramAction_naturality, assoc, ← L.map_comp_assoc, he]

set_option backward.isDefEq.respectTransparency false in
private noncomputable def stageAction
    [∀ x y : C, (T.tensorCoefficient (x ⟶[V] y)).IsLeftAdjoint]
    {i : Under i₀} {m : cellAction (p := p) T i} (hm : cellBoundary T m) (x y : C) :
    T.tensor ((pushStage (p := p) x).obj i) (x ⟶[V] y) ⟶ (pushStage (p := p) y).obj i :=
  ((IsPushout.of_hasPushout (component (D.map i.hom) x) (p x)).map
    (T.tensorCoefficient (x ⟶[V] y))).desc
      (T.diagramAction (D.obj i.right) x y ≫ inSource (p := p) y i) (m x y) (hm x y).symm

section StageAction

variable [∀ x y : C, (T.tensorCoefficient (x ⟶[V] y)).IsLeftAdjoint]

omit [HasColimitsOfSize.{w, w} A] in
@[reassoc (attr := simp)]
private theorem inSource_action {i : Under i₀} {m : cellAction (p := p) T i}
    (hm : cellBoundary T m) (x y : C) :
    T.coefficientMap (inSource (p := p) x i) (x ⟶[V] y) ≫ stageAction T hm x y =
      T.diagramAction (D.obj i.right) x y ≫ inSource (p := p) y i :=
  ((IsPushout.of_hasPushout (component (D.map i.hom) x) (p x)).map
    (T.tensorCoefficient (x ⟶[V] y))).inl_desc _ _ _

omit [HasColimitsOfSize.{w, w} A] in
@[reassoc (attr := simp)]
private theorem inCell_action {i : Under i₀} {m : cellAction (p := p) T i}
    (hm : cellBoundary T m) (x y : C) :
    T.coefficientMap (inCell (p := p) x i) (x ⟶[V] y) ≫ stageAction T hm x y = m x y :=
  ((IsPushout.of_hasPushout (component (D.map i.hom) x) (p x)).map
    (T.tensorCoefficient (x ⟶[V] y))).inr_desc _ _ _

omit [HasColimitsOfSize.{w, w} A] in
set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem stageAction_leg {i : Under i₀} {m : cellAction (p := p) T i}
    (hm : cellBoundary T m) (ht : cellOverTarget T g r sq m) (x y : C) :
    stageAction T hm x y ≫ (pushLeg g r sq y).ι.app i =
      T.coefficientMap ((pushLeg g r sq x).ι.app i) (x ⟶[V] y) ≫ T.diagramAction G x y := by
  let L := T.tensorCoefficient (x ⟶[V] y)
  apply ((IsPushout.of_hasPushout (component (D.map i.hom) x) (p x)).map L).hom_ext
  · change L.map (inSource (p := p) x i) ≫ _ = L.map (inSource (p := p) x i) ≫ (L.map _ ≫ _)
    erw [inSource_action_assoc, inSource_leg, ← L.map_comp_assoc, inSource_leg]
    let u := c.ι.app i.right ≫ g
    have h := T.diagramAction_naturality u x y
    simp only [u, component_comp] at h
    change T.diagramAction (D.obj i.right) x y ≫ component (c.ι.app i.right) y ≫ component g y =
      T.coefficientMap (component (c.ι.app i.right) x ≫ component g x) (x ⟶[V] y) ≫
        T.diagramAction G x y
    exact h
  · change L.map (inCell (p := p) x i) ≫ _ = L.map (inCell (p := p) x i) ≫ (L.map _ ≫ _)
    erw [inCell_action_assoc, ← L.map_comp_assoc, inCell_leg]
    exact ht x y

omit [HasColimitsOfSize.{w, w} A] in
set_option backward.isDefEq.respectTransparency false in
private theorem stageAction_change {i j : Under i₀} {m : cellAction (p := p) T i}
    (hm : cellBoundary T m) (t : i ⟶ j) (x y : C) :
    stageAction T hm x y ≫ (pushStage (p := p) y).map t =
      T.coefficientMap ((pushStage (p := p) x).map t) (x ⟶[V] y) ≫
        stageAction T (cellBoundary_change T hm t) x y := by
  let L := T.tensorCoefficient (x ⟶[V] y)
  apply ((IsPushout.of_hasPushout (component (D.map i.hom) x) (p x)).map L).hom_ext
  · change L.map (inSource (p := p) x i) ≫ _ = L.map (inSource (p := p) x i) ≫ (L.map _ ≫ _)
    erw [inSource_action_assoc, inSource_map, ← L.map_comp_assoc, inSource_map,
      L.map_comp, assoc, inSource_action, ← assoc, T.diagramAction_naturality, assoc]
    rfl
  · change L.map (inCell (p := p) x i) ≫ _ = L.map (inCell (p := p) x i) ≫ (L.map _ ≫ _)
    erw [inCell_action_assoc, ← L.map_comp_assoc, inCell_map, inCell_action]

omit [HasColimitsOfSize.{w, w} A] [HasPushouts A]
  [∀ x y : C, (T.tensorCoefficient (x ⟶[V] y)).IsLeftAdjoint] in
private theorem tensor_presentable
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (x y : C) (U : A) (hU : IsCardinalPresentable U κ) :
    IsCardinalPresentable (T.tensor U (x ⟶[V] y)) κ := by
  let := hU
  exact (S.tensorCotensorAdjunction T (x ⟶[V] y)).isCardinalPresentable_leftAdjoint_obj κ U

omit [HasColimitsOfSize.{w, w} A] [HasPushouts A] in
private theorem joint_stage_equalities {J : Type w} [SmallCategory J] [IsCardinalFiltered J κ]
    {I : Type w} (hI : HasCardinalLT I κ) (E : I → J ⥤ A)
    (t : ∀ b, Cocone (E b)) (ht : ∀ b, IsColimit (t b)) (i : J)
    (X : I → A) (hX : ∀ b, IsCardinalPresentable (X b) κ)
    (l r : ∀ b, X b ⟶ (E b).obj i)
    (comm : ∀ b, l b ≫ (t b).ι.app i = r b ≫ (t b).ι.app i) :
    ∃ (j : J) (u : i ⟶ j), ∀ b, l b ≫ (E b).map u = r b ≫ (E b).map u := by
  have one (b : I) := by
    let := hX b
    exact IsCardinalPresentable.exists_eq_of_isColimit' κ (ht b) (l b) (r b) (comm b)
  choose j u hu using one
  obtain ⟨k, v, a, hv⟩ := IsCardinalFiltered.wideSpan u hI
  exact ⟨k, a, fun b ↦ by rw [← hv b, Functor.map_comp, ← assoc, ← assoc, hu b]⟩

variable [IsCardinalFiltered K κ]
  [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]

include S in
omit [∀ x y : C, (T.tensorCoefficient (x ⟶[V] y)).IsLeftAdjoint] in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_initialCellActions (hc : IsColimit c) (hC : HasCardinalLT C κ)
    (hY : ∀ x, IsCardinalPresentable (Y x) κ) :
    ∃ (i : Under i₀) (m : cellAction (p := p) T i), cellOverTarget T g r sq m := by
  have factors (xy : C × C) :
      ∃ (i : Under i₀) (q : T.tensor (Y xy.1) (xy.1 ⟶[V] xy.2) ⟶ (pushStage (p := p) xy.2).obj i),
        q ≫ (pushLeg g r sq xy.2).ι.app i =
          T.coefficientMap (r xy.1) (xy.1 ⟶[V] xy.2) ≫ T.diagramAction G xy.1 xy.2 := by
    obtain ⟨x, y⟩ := xy
    let := tensor_presentable T S x y (Y x) (hY x)
    exact IsCardinalPresentable.exists_hom_of_isColimit κ (pushStageIsColimit (κ := κ) S g r sq hc y)
      (T.coefficientMap (r x) (x ⟶[V] y) ≫ T.diagramAction G x y)
  choose i m hm using factors
  let h := hasCardinalLT_prod (Fact.out : κ.IsRegular).aleph0_le hC hC
  let j := IsCardinalFiltered.max i h
  let u (x y : C) := IsCardinalFiltered.toMax i h (x, y)
  refine ⟨j, fun x y ↦ m (x, y) ≫ (pushStage (p := p) y).map (u x y), fun x y ↦ ?_⟩
  rw [assoc, (pushLeg g r sq y).w]
  exact hm (x, y)

include S in
omit [∀ x y : C, (T.tensorCoefficient (x ⟶[V] y)).IsLeftAdjoint] in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_cellBoundary (hc : IsColimit c) (hC : HasCardinalLT C κ)
    (h₀ : ∀ x, IsCardinalPresentable ((D.obj i₀).toEnrichedFunctor.obj x) κ)
    {i : Under i₀} {m : cellAction (p := p) T i} (hm : cellOverTarget T g r sq m) :
    ∃ (j : Under i₀) (t : i ⟶ j), cellBoundary T (cellChange T m t) := by
  let X (xy : C × C) := T.tensor ((D.obj i₀).toEnrichedFunctor.obj xy.1) (xy.1 ⟶[V] xy.2)
  let L (x y : C) := T.tensorCoefficient (x ⟶[V] y)
  let a (xy : C × C) : X xy ⟶ (pushStage (p := p) xy.2).obj i :=
    (L xy.1 xy.2).map (p xy.1) ≫ m xy.1 xy.2
  let b (xy : C × C) : X xy ⟶ (pushStage (p := p) xy.2).obj i :=
    (L xy.1 xy.2).map (component (D.map i.hom) xy.1) ≫ T.diagramAction (D.obj i.right) xy.1 xy.2 ≫
      inSource (p := p) xy.2 i
  have eq (xy : C × C) : a xy ≫ (pushLeg g r sq xy.2).ι.app i =
      b xy ≫ (pushLeg g r sq xy.2).ι.app i := by
    obtain ⟨x, y⟩ := xy
    dsimp only [a, b]
    let u := c.ι.app i.right ≫ g
    have comm : p x ≫ r x = component (D.map i.hom) x ≫ component u x := by
      have h : component (D.map i.hom) x ≫ component (c.ι.app i.right) x =
          component (c.ι.app i₀) x := by
        simpa only [component_comp] using congrArg (fun t ↦ component t x) (c.w i.hom)
      rw [← (sq x).w, component_comp, ← assoc, h]
    erw [assoc, hm, ← (L x y).map_comp_assoc, comm, (L x y).map_comp, assoc, assoc, assoc, inSource_leg]
    have he : (L x y).map (component u x) ≫ T.diagramAction G x y =
        T.diagramAction (D.obj i.right) x y ≫ component (c.ι.app i.right) y ≫ component g y := by
      calc
        _ = T.diagramAction (D.obj i.right) x y ≫ component u y :=
          (T.diagramAction_naturality u x y).symm
        _ = _ := congrArg (T.diagramAction (D.obj i.right) x y ≫ ·) (component_comp _ _ y)
    exact congrArg ((L x y).map (component (D.map i.hom) x) ≫ ·) he
  obtain ⟨j, t, ht⟩ := joint_stage_equalities
    (hasCardinalLT_prod (Fact.out : κ.IsRegular).aleph0_le hC hC)
    (fun xy ↦ pushStage (p := p) xy.2) (fun xy ↦ pushLeg g r sq xy.2)
    (fun xy ↦ pushStageIsColimit (κ := κ) S g r sq hc xy.2) i X
    (fun xy ↦ tensor_presentable T S _ _ _ (h₀ xy.1)) a b eq
  refine ⟨j, t, fun x y ↦ ?_⟩
  have e := ht (x, y)
  dsimp only [a, b] at e
  have hi : component (D.map i.hom) x ≫ component (D.map t.right) x =
      component (D.map j.hom) x := by rw [← component_comp, ← D.map_comp, Under.w t]
  erw [assoc, assoc, assoc, inSource_map, ← assoc (T.diagramAction _ _ _),
    T.diagramAction_naturality, assoc, ← (L x y).map_comp_assoc, hi] at e
  exact e

include S in
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_coherentPushoutStage (hc : IsColimit c) (hC : HasCardinalLT C κ)
    (hY : ∀ x, IsCardinalPresentable (Y x) κ)
    {i : Under i₀} {m : cellAction (p := p) T i} (hm : cellBoundary T m)
    (ht : cellOverTarget T g r sq m) :
    ∃ (j : Under i₀) (t : i ⟶ j),
      let n := stageAction T (cellBoundary_change T hm t)
      (∀ x, T.generator x ((pushStage (p := p) x).obj j) ≫ n x x = 𝟙 _) ∧
      ∀ x y z, T.coefficientMap (n x y) (y ⟶[V] z) ≫ n y z =
        tensorComposition T ((pushStage (p := p) x).obj j) (eComp V x y z) ≫ n x z := by
  let J := C × Option (C × C)
  let Z (q : J) := q.1
  let X (q : J) : A := match q.2 with
    | none => Y q.1
    | some (x, y) => T.tensor (T.tensor (Y x) (x ⟶[V] y)) (y ⟶[V] q.1)
  let a (q : J) : X q ⟶ (pushStage (p := p) (Z q)).obj i := match q with
    | (z, none) => T.generator z (Y z) ≫ m z z
    | (z, some (x, y)) => T.coefficientMap (m x y) (y ⟶[V] z) ≫ stageAction T hm y z
  let b (q : J) : X q ⟶ (pushStage (p := p) (Z q)).obj i := match q with
    | (z, none) => inCell (p := p) z i
    | (z, some (x, y)) => tensorComposition T (Y x) (eComp V x y z) ≫ m x z
  have eq (q : J) : a q ≫ (pushLeg g r sq (Z q)).ι.app i =
      b q ≫ (pushLeg g r sq (Z q)).ι.app i := by
    rcases q with ⟨z, _ | ⟨x, y⟩⟩
    · dsimp only [a, b, Z]
      erw [assoc, ht, generator_naturality_assoc, generator_action, comp_id, inCell_leg]
    · dsimp only [a, b, Z]
      let L := T.tensorCoefficient (y ⟶[V] z)
      erw [assoc, stageAction_leg T g r sq hm ht, ← L.map_comp_assoc, ht,
        L.map_comp, assoc, composition_action, ← tensorComposition_naturality_assoc, assoc, ht]
  have hX (q : J) : IsCardinalPresentable (X q) κ := by
    rcases q with ⟨z, _ | ⟨x, y⟩⟩
    · exact hY z
    · exact tensor_presentable T S y z _ (tensor_presentable T S x y _ (hY x))
  let hκ := (Fact.out : κ.IsRegular).aleph0_le
  have hJ : HasCardinalLT J κ := hasCardinalLT_prod hκ hC
    ((hasCardinalLT_option_iff _ κ hκ).2 (hasCardinalLT_prod hκ hC hC))
  obtain ⟨j, t, h⟩ := joint_stage_equalities hJ
    (fun q ↦ pushStage (p := p) (Z q)) (fun q ↦ pushLeg g r sq (Z q))
    (fun q ↦ pushStageIsColimit (κ := κ) S g r sq hc (Z q)) i X hX a b eq
  let hnew := cellBoundary_change T hm t
  refine ⟨j, t, fun x ↦ ?_, fun x y z ↦ ?_⟩
  · apply (IsPushout.of_hasPushout (component (D.map j.hom) x) (p x)).hom_ext
    · change inSource (p := p) x j ≫ _ = inSource (p := p) x j ≫ _
      erw [← generator_naturality_assoc, inSource_action, ← assoc, generator_action, id_comp, comp_id]
    · change inCell (p := p) x j ≫ _ = inCell (p := p) x j ≫ _
      erw [← generator_naturality_assoc, inCell_action, comp_id]
      have e := h (x, none)
      dsimp only [a, b, Z] at e
      erw [assoc, inCell_map] at e
      exact e
  · let L := T.tensorCoefficient (x ⟶[V] y)
    let L' := T.tensorCoefficient (y ⟶[V] z)
    let n := stageAction T hnew
    let compX := tensorComposition T ((pushStage (p := p) x).obj j) (eComp V x y z)
    apply (((IsPushout.of_hasPushout (component (D.map j.hom) x) (p x)).map L).map L').hom_ext
    · let v := inSource (p := p) x j
      change L'.map (L.map v) ≫ (L'.map (n x y) ≫ n y z) =
        L'.map (L.map v) ≫ (compX ≫ n x z)
      erw [← L'.map_comp_assoc (L.map v) (n x y), inSource_action T hnew x y,
        L'.map_comp, assoc, inSource_action T hnew y z, ← assoc,
        composition_action T (D.obj j.right) x y z,
        ← tensorComposition_naturality_assoc T (eComp V x y z) v, inSource_action T hnew x z,
        assoc]
    · let v := inCell (p := p) x j
      let kY := (pushStage (p := p) y).map t
      let kZ := (pushStage (p := p) z).map t
      let old := stageAction T hm y z
      let new := n y z
      let compY := tensorComposition T (Y x) (eComp V x y z)
      change L'.map (L.map v) ≫ (L'.map (n x y) ≫ new) =
        L'.map (L.map v) ≫ (compX ≫ n x z)
      have e : (L'.map (m x y) ≫ old) ≫ kZ = (compY ≫ m x z) ≫ kZ :=
        h (z, some (x, y))
      have ht' : old ≫ kZ = L'.map kY ≫ new := stageAction_change T hm t y z
      have left : (L'.map (m x y) ≫ old) ≫ kZ = L'.map (m x y ≫ kY) ≫ new :=
        (assoc _ _ _).trans ((congrArg (L'.map (m x y) ≫ ·) ht').trans (L'.map_comp_assoc _ _ _).symm)
      calc
        _ = L'.map (m x y ≫ kY) ≫ new :=
          (L'.map_comp_assoc (L.map v) (n x y) new).symm.trans
            (congrArg (fun q ↦ L'.map q ≫ new) (inCell_action T hnew x y))
        _ = compY ≫ m x z ≫ kZ := left.symm.trans (e.trans (assoc _ _ _))
        _ = _ :=
          (congrArg (compY ≫ ·) (inCell_action T hnew x z).symm).trans
            (tensorComposition_naturality_assoc T (eComp V x y z) v (n x z))

end StageAction

end CompactPushoutDescent

include S in
omit [HasColimitsOfSize.{w, w} A] in
set_option backward.isDefEq.respectTransparency false in
/-- Component pushouts of the original enriched transformations form a pushout. -/
theorem isPushout_of_components {H₁ H₂ H₃ H₄ : EnrichedFunctorCategory V C A}
    {u : H₁ ⟶ H₂} {v : H₁ ⟶ H₃} {l : H₂ ⟶ H₄} {r : H₃ ⟶ H₄}
    (h : ∀ x, IsPushout (component u x) (component v x) (component l x) (component r x)) :
    IsPushout u v l r := by
  have eq : u ≫ l = v ≫ r := ordinaryComponent_ext fun x ↦ by
    simpa only [component_comp] using (h x).w
  exact ⟨⟨eq⟩, ⟨isColimit_of_components S _ fun x ↦
    (PushoutCocone.isColimitMapCoconeEquiv _ _).symm (h x).isColimit⟩⟩

include T S in
omit [HasColimitsOfSize.{w, w} A] in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- HTT Lemma A.3.3.17. Pointwise compact pushout descriptions descend to a
single pushout of an arrow between presentable enriched diagrams. -/
theorem exists_boundedEnrichedDiagram_pushout [IsCardinalLocallyPresentable.{w} A κ]
    [IsCardinalAccessibleCategory.{w} (EnrichedFunctorCategory V C A) κ]
    [∀ x y : C, (S.cotensorCoefficient T (x ⟶[V] y)).IsCardinalAccessible κ]
    (hC : HasCardinalLT C κ) (f : F ⟶ G)
    (hf : ∀ x, (compactArrows W κ).pushouts (component f x)) :
    ∃ (B H : EnrichedFunctorCategory V C A) (p : B ⟶ H) (b : B ⟶ F) (d : H ⟶ G),
      IsCardinalPresentable B κ ∧ IsCardinalPresentable H κ ∧
      (∀ x, (compactArrows W κ).pushouts (component p x)) ∧ IsPushout p b d f := by
  let : HasFiniteColimits A := hasFiniteColimits_of_hasColimitsOfSize A
  have hs (x : C) :
      ∃ (X Y : A) (a : X ⟶ F.toEnrichedFunctor.obj x) (g : X ⟶ Y)
        (r : Y ⟶ G.toEnrichedFunctor.obj x),
        IsPushout a g (component f x) r ∧ compactArrows W κ g := by
    obtain ⟨X, Y, g, a, r, h, sq⟩ := hf x
    exact ⟨X, Y, a, g, r, sq, h⟩
  choose X Y a g r hs hg using hs
  obtain ⟨K, _, _, ⟨u⟩⟩ := (isCardinalFilteredGenerator_isCardinalPresentable
    (EnrichedFunctorCategory V C A) κ).exists_colimitsOfShape F
  let D : K ⥤ EnrichedFunctorCategory V C A := u.diag
  let c : Cocone D := u.toColimitPresentation.cocone
  have hc : IsColimit c := u.toColimitPresentation.isColimit
  let (x : C) : PreservesColimitsOfSize.{w,w} (evaluation (V := V) (A := A) x) :=
    evaluation_preservesColimitsOfSize S x
  let hEval (x : C) := isColimitOfPreserves (evaluation x) hc
  have factors (x : C) := by
    let : IsCardinalPresentable (X x) κ := (hg x).2.1
    exact IsCardinalPresentable.exists_hom_of_isColimit κ (hEval x) (a x)
  choose k b hb using factors
  let i₀ := IsCardinalFiltered.max k hC
  let t (x : C) := IsCardinalFiltered.toMax k hC x
  let a₀ (x : C) : X x ⟶ (D.obj i₀).toEnrichedFunctor.obj x :=
    b x ≫ component (D.map (t x)) x
  have ha₀ (x : C) : a₀ x ≫ component (c.ι.app i₀) x = a x := by
    have eq : component (D.map (t x)) x ≫ component (c.ι.app i₀) x =
        component (c.ι.app (k x)) x := by
      simpa only [component_comp] using congrArg (fun z ↦ component z x) (c.w (t x))
    erw [assoc, eq]
    exact hb x
  let Y₀ (x : C) := pushout (a₀ x) (g x)
  let p₀ (x : C) : (D.obj i₀).toEnrichedFunctor.obj x ⟶ Y₀ x := pushout.inl _ _
  let r₀ (x : C) : Y₀ x ⟶ G.toEnrichedFunctor.obj x :=
    pushout.desc (component (c.ι.app i₀) x ≫ component f x) (r x) (by
      rw [← assoc, ha₀]
      exact (hs x).w)
  have hr₀ (x : C) : pushout.inr (a₀ x) (g x) ≫ r₀ x = r x := pushout.inr_desc _ _ _
  have hp₀ (x : C) :
      p₀ x ≫ r₀ x = component (c.ι.app i₀) x ≫ component f x := pushout.inl_desc _ _ _
  have sq (x : C) : IsPushout (component (c.ι.app i₀) x) (p₀ x) (component f x) (r₀ x) := by
    have whole : IsPushout (g x) (a₀ x ≫ component (c.ι.app i₀) x)
        (pushout.inr (a₀ x) (g x) ≫ r₀ x) (component f x) := by
      rw [ha₀, hr₀]
      exact (hs x).flip
    exact (whole.of_top (hp₀ x) (IsPushout.of_hasPushout (a₀ x) (g x)).flip).flip
  have ev (i : K) (x : C) : IsCardinalPresentable ((D.obj i).toEnrichedFunctor.obj x) κ := by
    let : IsCardinalPresentable (D.obj i) κ := u.prop_diag_obj i
    exact isCardinalPresentable_evaluation C T κ S x (D.obj i)
  have colimitCompact {X B Y : A} {a : X ⟶ B} {g : X ⟶ Y}
      (hX : IsCardinalPresentable X κ) (hB : IsCardinalPresentable B κ)
      (hY : IsCardinalPresentable Y κ) : IsCardinalPresentable (pushout a g) κ := by
    let (j : WalkingSpan) : IsCardinalPresentable ((span a g).obj j) κ := by
      cases j with
      | none => exact hX
      | some j => cases j
                  · exact hB
                  · exact hY
    exact isCardinalPresentable_of_isColimit _ (IsPushout.of_hasPushout a g).isColimit κ
      (hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le)
  have hY₀ (x : C) : IsCardinalPresentable (Y₀ x) κ :=
    colimitCompact (a := a₀ x) (g := g x) (hg x).2.1 (ev i₀ x) (hg x).2.2
  let (x y : C) : (T.tensorCoefficient (x ⟶[V] y)).IsLeftAdjoint :=
    (S.tensorCotensorAdjunction T (x ⟶[V] y)).isLeftAdjoint
  obtain ⟨i, m, hm⟩ := exists_initialCellActions T S (D := D) (c := c) (i₀ := i₀) (p := p₀)
    f r₀ sq hc hC hY₀
  obtain ⟨j, t, ht⟩ := exists_cellBoundary T S (D := D) (c := c) (i₀ := i₀) (p := p₀)
    f r₀ sq hc hC (ev i₀) hm
  let hOver := cellChange_over T (D := D) (c := c) (p := p₀) f r₀ sq hm t
  obtain ⟨k, s, hunit, hcomp⟩ := exists_coherentPushoutStage T S (D := D) (c := c) (i₀ := i₀) (p := p₀)
    f r₀ sq hc hC hY₀ ht hOver
  let hbound := cellBoundary_change T (D := D) (p := p₀) ht s
  let hTarget := cellChange_over T (D := D) (c := c) (p := p₀) f r₀ sq hOver s
  let acts : DiagramLowerStages.Actions (actionShape (C := C) T) :=
    ⟨fun x ↦ (pushStage (D := D) (p := p₀) x).obj k, stageAction T hbound, hunit, hcomp⟩
  let M : EnrichedFunctorCategory V C A := ofTensorActions T acts
  let p : D.obj k.right ⟶ M := homOfOrdinaryComponents (fun x ↦ inSource (p := p₀) x k) (by
    intro x y
    apply (T.diagramAction_naturality_iff _ x y).1
    rw [ofTensorActions_action]
    exact (inSource_action T hbound x y).symm)
  let d : M ⟶ G := homOfOrdinaryComponents (fun x ↦ (pushLeg (D := D) (c := c) (p := p₀) f r₀ sq x).ι.app k) (by
    intro x y
    apply (T.diagramAction_naturality_iff _ x y).1
    rw [ofTensorActions_action]
    exact stageAction_leg T (D := D) (c := c) (p := p₀) f r₀ sq hbound hTarget x y)
  have hp (x : C) : component p x = inSource (p := p₀) x k := component_homOfOrdinaryComponents _ _ x
  have hd (x : C) : component d x = (pushLeg (D := D) (c := c) (p := p₀) f r₀ sq x).ι.app k := component_homOfOrdinaryComponents _ _ x
  have hp₀mem (x : C) : (compactArrows W κ).pushouts (p₀ x) :=
    (compactArrows W κ).pushouts_mk (IsPushout.of_hasPushout (a₀ x) (g x)) (hg x)
  let : (compactArrows W κ).pushouts.IsStableUnderCobaseChange := inferInstance
  refine ⟨_, M, p, c.ι.app k.right, d, u.prop_diag_obj _, ?_, ?_, ?_⟩
  · apply isCardinalPresentable_of_components C T κ S hC
    intro x
    exact colimitCompact (a := component (D.map k.hom) x) (g := p₀ x)
      (ev i₀ x) (ev k.right x) (hY₀ x)
  · intro x
    rw [hp]
    exact of_isPushout (IsPushout.of_hasPushout (component (D.map k.hom) x) (p₀ x)) (hp₀mem x)
  · apply isPushout_of_components S
    intro x
    rw [hp, hd]
    have outer : IsPushout (p₀ x)
        (component (D.map k.hom) x ≫ component (c.ι.app k.right) x)
        (inCell (p := p₀) x k ≫ (pushLeg (D := D) (c := c) (p := p₀) f r₀ sq x).ι.app k) (component f x) := by
      rw [inCell_leg, ← component_comp, c.w k.hom]
      exact (sq x).flip
    exact outer.of_top (inSource_leg (D := D) (c := c) (p := p₀) f r₀ sq x k)
      ((IsPushout.of_hasPushout (component (D.map k.hom) x) (p₀ x)).flip)


end HigherToposTheory.EnrichedFunctorCategory
