module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

/-- The original enriched action on underlying simplices in a fixed degree. -/
abbrev barValueAct (F : MarkedSimplicialPresheafDiagram B) {x y : B} {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) (v : (F.diagram.presheaf.value y).obj d) :
    (F.diagram.presheaf.value x).obj d :=
  (F.diagram.presheaf.action x y).app d (f, v)

/-- Compose two original label simplices in the fixed degree. -/
abbrev barLabelComp {d : SimplexCategoryᵒᵖ} {x y z : B} (f : (x ⟶[SSet.{u}] y).obj d)
    (g : (y ⟶[SSet.{u}] z).obj d) : (x ⟶[SSet.{u}] z).obj d :=
  (eComp SSet.{u} x y z).app d (f, g)

/-- The factorizations of an evaluated simplex used by the augmented bar.
The arrow and action both lie in the original labels and marked diagram. -/
@[ext] structure MarkedBarEvaluationFiber (F : MarkedSimplicialPresheafDiagram B)
    (x : B) (d : SimplexCategoryᵒᵖ) (v : (F.diagram.presheaf.value x).obj d) where
  label : B
  arrow : (x ⟶[SSet.{u}] label).obj d
  value : (F.diagram.presheaf.value label).obj d
  augmentation : barValueAct F arrow value = v

namespace MarkedBarEvaluationFiber

variable {F : MarkedSimplicialPresheafDiagram B} {x : B} {d : SimplexCategoryᵒᵖ}
  {v : (F.diagram.presheaf.value x).obj d}

local notation "L" => MarkedBarEvaluationFiber F x d v

/-- A factorization map preserves the original arrow out of the evaluation
label and the original value under the contravariant action. -/
@[expose] def Hom (a b : L) :=
  { f : (a.label ⟶[SSet.{u}] b.label).obj d //
    barLabelComp a.arrow f = b.arrow ∧ barValueAct F f b.value = a.value }

/-- Evaluation along composite arrows is contravariantly functorial. -/
theorem barAct_comp {y z w : B}
    (f : (y ⟶[SSet.{u}] z).obj d) (g : (z ⟶[SSet.{u}] w).obj d)
    (m : (F.diagram.presheaf.value w).obj d) :
    barValueAct F (barLabelComp f g) m = barValueAct F f (barValueAct F g m) :=
  SimplicialPresheafDiagram.act_comp F.diagram.presheaf f g m

/-- The original identity acts as the identity on the marked value. -/
theorem barAct_id (y : B) (m : (F.diagram.presheaf.value y).obj d) :
  barValueAct F ((eId SSet.{u} y).app d PUnit.unit) m = m :=
  SimplicialPresheafDiagram.act_id F.diagram.presheaf y m

instance : Category.{u} L where
  Hom := Hom
  id a :=
    ⟨(eId SSet.{u} a.label).app d PUnit.unit,
      @Category.comp_id B (homCategoryAtDegree B d) x a.label a.arrow,
      barAct_id a.label a.value⟩
  comp {a b c} f g := by
    refine ⟨barLabelComp f.val g.val, ?_, ?_⟩
    · exact (@Category.assoc B (homCategoryAtDegree B d) x a.label b.label c.label
        a.arrow f.val g.val).symm.trans
        ((congrArg (fun k ↦ barLabelComp k g.val) f.property.1).trans g.property.1)
    · rw [barAct_comp, g.property.2, f.property.2]
  id_comp {a b} f := by
    apply Subtype.ext
    exact @Category.id_comp B (homCategoryAtDegree B d) a.label b.label f.val
  comp_id {a b} f := by
    apply Subtype.ext
    exact @Category.comp_id B (homCategoryAtDegree B d) a.label b.label f.val
  assoc {a b c e} f g h := by
    apply Subtype.ext
    exact @Category.assoc B (homCategoryAtDegree B d) a.label b.label c.label e.label f.val g.val h.val

variable (F x d v)

/-- Insert the identity at the evaluation label, keeping the evaluated simplex. -/
def identityFactorization : L := by
  let := homCategoryAtDegree B d
  exact ⟨x, 𝟙 x, v, barAct_id x v⟩

/-- Each augmented bar evaluation fibre has its specified initial identity
factorization. This identifies the contraction at the level of the original actions. -/
def isInitial_identityFactorization : IsInitial (identityFactorization F x d v) := by
  let := homCategoryAtDegree B d
  refine IsInitial.ofUniqueHom (fun a ↦ ⟨a.arrow,
    @Category.id_comp B (homCategoryAtDegree B d) x a.label a.arrow, a.augmentation⟩) ?_
  intro a f
  apply Subtype.ext
  have h := f.property.1
  exact (@Category.id_comp B (homCategoryAtDegree B d) x a.label f.val).symm.trans h


variable {d e : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}

/-- The simplicial operators preserve transport by the original action. -/
theorem barValueAct_map (k : d ⟶ e) {y : B} (f : (x ⟶[SSet.{u}] y).obj d)
    (a : (F.diagram.presheaf.value y).obj d) :
    (F.diagram.presheaf.value x).map k (barValueAct F f a) =
      barValueAct F ((x ⟶[SSet.{u}] y).map k f) ((F.diagram.presheaf.value y).map k a) :=
  SimplicialPresheafDiagram.act_map F.diagram.presheaf k f a

/-- Acting on a simplex operator in the original enriched diagram acts on the
bar evaluation fibres by the same operator on the arrow and value. -/
def restrictDegree (k : d ⟶ e) :
    MarkedBarEvaluationFiber F x d v ⥤
      MarkedBarEvaluationFiber F x e ((F.diagram.presheaf.value x).map k v) where
  obj a :=
    { label := a.label
      arrow := (x ⟶[SSet.{u}] a.label).map k a.arrow
      value := (F.diagram.presheaf.value a.label).map k a.value
      augmentation := (barValueAct_map F x k a.arrow a.value).symm.trans
        (congrArg ((F.diagram.presheaf.value x).map k) a.augmentation) }
  map {a b} f := by
    refine ⟨(a.label ⟶[SSet.{u}] b.label).map k f.val, ?_, ?_⟩
    · exact (SimplicialPresheafDiagram.comp_map k a.arrow f.val).symm.trans
        (congrArg ((x ⟶[SSet.{u}] b.label).map k) f.property.1)
    · exact (barValueAct_map F a.label k f.val b.value).symm.trans
        (congrArg ((F.diagram.presheaf.value a.label).map k) f.property.2)
  map_id a := by
    apply Subtype.ext
    exact ((eId SSet.{u} a.label).naturality_apply k PUnit.unit).symm
  map_comp {a b c} f g := by
    apply Subtype.ext
    exact SimplicialPresheafDiagram.comp_map k f.val g.val

/-- The identity factorization is preserved by each original
simplicial operator. -/
theorem restrictDegree_identityFactorization (k : d ⟶ e) :
    (restrictDegree F x k).obj (identityFactorization F x d v) =
      identityFactorization F x e ((F.diagram.presheaf.value x).map k v) := by
  let l : (x ⟶[SSet.{u}] x).obj e :=
    (x ⟶[SSet.{u}] x).map k ((eId SSet.{u} x).app d PUnit.unit)
  let r : (x ⟶[SSet.{u}] x).obj e := (eId SSet.{u} x).app e PUnit.unit
  have h : l = r := ((eId SSet.{u} x).naturality_apply k PUnit.unit).symm
  apply MarkedBarEvaluationFiber.ext
  · rfl
  · exact heq_of_eq h
  · rfl

end MarkedBarEvaluationFiber

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
