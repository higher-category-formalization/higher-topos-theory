module

public import HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all Mathlib.AlgebraicTopology.SimplexCategory.Basic
import all Mathlib.CategoryTheory.Category.Cat
import all Mathlib.AlgebraicTopology.SimplicialSet.Nerve

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The diagonal of an evaluated bar's two simplicial indices. -/
def markedBarDiagonalFunctor : (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} where
  obj A := {
    obj d := (A.obj d).obj d
    map {d e} k := (A.map k).app d ≫ (A.obj e).map k
    map_id d := by rw [A.map_id, NatTrans.id_app, (A.obj d).map_id, Category.id_comp]
    map_comp {d e f} k l := by
      rw [A.map_comp, NatTrans.comp_app, (A.obj f).map_comp]
      simp only [Category.assoc]
      rw [← (A.map l).naturality_assoc] }
  map {A B} h := {
    app d := (h.app d).app d
    naturality d e k := by
      have hn : (A.map k).app d ≫ (h.app e).app d =
          (h.app d).app d ≫ (B.map k).app d := NatTrans.congr_app (h.naturality k) d
      rw [Category.assoc, (h.app e).naturality, ← Category.assoc, hn, Category.assoc] }
  map_id A := NatTrans.ext (by funext d; rfl)
  map_comp f g := NatTrans.ext (by funext d; rfl)

private def discreteNerveDiagonalDegreeEquiv (Z : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    (markedBarDiagonalFunctor.obj ((Z ⋙ typeToCat.{u}) ⋙ nerveFunctor)).obj d ≃ Z.obj d where
  toFun a := (a.obj 0).as
  invFun v := (Functor.const (Fin (d.unop.len + 1))).obj (Discrete.mk v)
  left_inv a := by
    let a' : ComposableArrows (Discrete (Z.obj d)) d.unop.len := a
    change (Functor.const (Fin (d.unop.len + 1))).obj (a'.obj 0) = a'
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact IsDiscrete.eq_of_hom (a'.map (homOfLE (Fin.zero_le i)))
  right_inv _ := rfl

/-- The diagonal of the discrete horizontal nerve of a simplicial set
recovers the original simplicial set. -/
def discreteNerveDiagonalIso (Z : SSet.{u}) :
    markedBarDiagonalFunctor.obj ((Z ⋙ typeToCat.{u}) ⋙ nerveFunctor) ≅ Z :=
  NatIso.ofComponents (fun d ↦ (discreteNerveDiagonalDegreeEquiv Z d).toIso) (fun {d e} k ↦ by
    apply ConcreteCategory.hom_ext
    intro a
    let j : Fin (d.unop.len + 1) := k.unop.toOrderHom 0
    let a' : ComposableArrows (Discrete (Z.obj d)) d.unop.len := a
    have h : (a'.obj 0).as = (a'.obj j).as := Discrete.eq_of_hom (a'.map (homOfLE (Fin.zero_le j)))
    change Z.map k (a'.obj j).as = Z.map k (a'.obj 0).as
    exact congrArg (Z.map k) h.symm)

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)

/-- The underlying simplicial set of the diagonal evaluated bar. -/
def markedBarEvaluationDiagonal : SSet.{u} :=
  markedBarDiagonalFunctor.obj (markedBarEvaluationBisimplicial F x)

/-- The diagonal augmentation is the actual action evaluating a chain
at its prescribed original label. -/
def markedBarEvaluationDiagonalAugmentation :
    markedBarEvaluationDiagonal F x ⟶ F.diagram.presheaf.value x :=
  markedBarDiagonalFunctor.map (markedBarEvaluationBisimplicialAugmentation F x) ≫
    (discreteNerveDiagonalIso (F.diagram.presheaf.value x)).hom


/-- The section of the diagonal bar augmentation inserts the original
identity at the evaluation label in every degree. -/
def markedBarEvaluationDiagonalIdentity :
    F.diagram.presheaf.value x ⟶ markedBarEvaluationDiagonal F x :=
  (discreteNerveDiagonalIso (F.diagram.presheaf.value x)).inv ≫
    markedBarDiagonalFunctor.map (markedBarEvaluationBisimplicialIdentity F x)

/-- The original chain represented by a simplex of the evaluated diagonal. -/
def markedBarEvaluationDiagonalChain (d : SimplexCategoryᵒᵖ)
    (a : (markedBarEvaluationDiagonal F x).obj d) :
    ComposableArrows (MarkedBarEvaluationCategory F x d) d.unop.len := a

/-- On a simplex, every vertex of the identity section is the original
identity factorization of its value. -/
theorem markedBarEvaluationDiagonalIdentity_obj (d : SimplexCategoryᵒᵖ)
    (v : (F.diagram.presheaf.value x).obj d) (j : Fin (d.unop.len + 1)) :
    let a := markedBarEvaluationDiagonalChain F x d ((markedBarEvaluationDiagonalIdentity F x).app d v)
    a.obj j = ⟨v, MarkedBarEvaluationFiber.identityFactorization F x d v⟩ := by
  unfold markedBarEvaluationDiagonalChain markedBarEvaluationDiagonalIdentity
  rfl

/-- The diagonal augmentation and identity insertion compose strictly
to the identity of the original underlying marked value. -/
theorem markedBarEvaluationDiagonalIdentity_comp :
    markedBarEvaluationDiagonalIdentity F x ≫ markedBarEvaluationDiagonalAugmentation F x =
      𝟙 (F.diagram.presheaf.value x) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro v
  rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
