module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarRelativeLifting
import all HigherToposTheory.Chapter3.MarkedPresheafScalarParametrizedAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafPresentability

public section

open CategoryTheory CategoryTheory.Functor Limits

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {D : SmallSimplicialCategory.{u}}
local notation "C" => MarkedSimplicialPresheafDiagram D

/-- A marked scalar cell lifts against a projective trivial fibration
with both its original boundary and original relative source prescribed. -/
def markedScalarRelativeCellLift {A B : MarkedSSet.{u}} {U V X Y : C}
    (i : A ⟶ B) (hi : MarkedSSet.cofibrations i)
    (j : U ⟶ V) (hj : projectiveCofibrations D j)
    (p : X ⟶ Y) (hp : projectiveTrivialFibrations D p)
    (a : (markedScalarFunctor B).obj U ⟶ X) (b : (markedScalarFunctor A).obj V ⟶ X)
    (c : (markedScalarFunctor B).obj V ⟶ Y)
    (hab : markedScalarFunctorMapParameter i U ≫ a = (markedScalarFunctor A).map j ≫ b)
    (ha : a ≫ p = (markedScalarFunctor B).map j ≫ c)
    (hb : b ≫ p = markedScalarFunctorMapParameter i V ≫ c) :
    { l : (markedScalarFunctor B).obj V ⟶ X //
      (markedScalarFunctor B).map j ≫ l = a ∧ markedScalarFunctorMapParameter i V ≫ l = b ∧ l ≫ p = c } := by
  let : HasColimitsOfShape WalkingSpan C := hasColimitsOfShape_of_markedValues
  let s : (markedScalarBifunctor (B := D)).PushoutObjObj i j := PushoutObjObj.ofHasPushout _ _ _
  let f : s.pt ⟶ X := s.isPushout.desc a b hab
  have fa : s.inl ≫ f = a := s.isPushout.inl_desc _ _ _
  have fb : s.inr ≫ f = b := s.isPushout.inr_desc _ _ _
  have hc : CommSq f s.ι p c := ⟨by
    apply s.hom_ext
    · rw [← Category.assoc s.inl, fa, s.inl_ι_assoc]
      exact ha
    · rw [← Category.assoc s.inr, fb, s.inr_ι_assoc]
      exact hb⟩
  let h := projectiveCofibrations_markedScalarPushoutProduct i hi j hj s p hp
  let l := (h.sq_hasLift hc).exists_lift.some
  have hla := congrArg (s.inl ≫ ·) l.fac_left
  have hlb := congrArg (s.inr ≫ ·) l.fac_left
  rw [← Category.assoc, s.inl_ι, fa] at hla
  rw [← Category.assoc, s.inr_ι, fb] at hlb
  exact ⟨l.l, hla, hlb, l.fac_right⟩

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
