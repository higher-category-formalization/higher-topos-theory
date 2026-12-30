module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
public import HigherToposTheory.Chapter3.MarkedDiagramHomLiftingObject
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}
  (F G : MarkedSimplicialPresheafDiagram B) (n : ℕ)

local instance : HasColimitsOfShape (Discrete (Fin (n + 1) → B))
    (MarkedSimplicialPresheafDiagram B) :=
  hasColimitsOfShape_of_markedValues

/-- Maps out of an original bar degree are the original component maps
of every marked chain, by the actual free evaluation adjunctions. -/
def markedBarDegreeHomEquiv :
    (markedBarDegree F n ⟶ G) ≃
      (∀ b : Fin (n + 1) → B, markedBarChain F n b ⟶ G.value (b 0)) where
  toFun f b := (freeMarkedEvaluationAdjunction (b 0)).homEquiv _ _
    (Sigma.ι (fun c ↦ (freeMarkedEvaluation (c 0)).obj (markedBarChain F n c)) b ≫ f)
  invFun f := Sigma.desc fun b ↦ ((freeMarkedEvaluationAdjunction (b 0)).homEquiv _ _).symm (f b)
  left_inv f := by
    apply Sigma.hom_ext
    intro b
    rw [Sigma.ι_comp_desc, Equiv.symm_apply_apply]
  right_inv f := by
    funext b
    let e (c : Fin (n + 1) → B) := (freeMarkedEvaluationAdjunction (c 0)).homEquiv (markedBarChain F n c) G
    let X (c : Fin (n + 1) → B) := (freeMarkedEvaluation (c 0)).obj (markedBarChain F n c)
    let a (c : Fin (n + 1) → B) : X c ⟶ G := (e c).symm (f c)
    change e b (Sigma.ι X b ≫ Sigma.desc a) = f b
    exact (congrArg (e b) (Sigma.ι_comp_desc a b)).trans ((e b).apply_symm_apply (f b))

/-- The degree of the coherent marked natural-transformation end is the
product of the actual sharp mapping objects associated to the bar chains. -/
def markedBarEndDegree : SSet.{u} :=
  ∏ᶜ fun b : Fin (n + 1) → B ↦
    (MarkedSSet.sharpMap (markedBarChain F n b) (G.value (b 0)) : SSet.{u})

/-- The degree represents actual sharply parametrized marked families for
each chain. This identifies its full simplicial mapping object. -/
def markedBarEndDegreeFamilies (K : SSet.{u}) :
    (K ⟶ markedBarEndDegree F G n) ≃
      (∀ b : Fin (n + 1) → B, MarkedSSet.sharp.obj K ⊗ markedBarChain F n b ⟶ G.value (b 0)) where
  toFun f b := sharpFamily K _ _ (f ≫ Pi.π _ b)
  invFun a := Pi.lift fun b ↦ (sharpFamily K _ _).symm (a b)
  left_inv f := by
    apply Pi.hom_ext
    intro b
    let X (c : Fin (n + 1) → B) : SSet.{u} := (markedBarChain F n c).sharpMap (G.value (c 0))
    let e (c : Fin (n + 1) → B) := sharpFamily K (markedBarChain F n c) (G.value (c 0))
    let a (c : Fin (n + 1) → B) : K ⟶ X c := (e c).symm (e c (f ≫ Pi.π X c))
    change Pi.lift a ≫ Pi.π X b = f ≫ Pi.π X b
    exact (Pi.lift_comp_π a b).trans ((e b).symm_apply_apply (f ≫ Pi.π X b))
  right_inv f := by
    funext b
    let X (c : Fin (n + 1) → B) : SSet.{u} := (markedBarChain F n c).sharpMap (G.value (c 0))
    let e (c : Fin (n + 1) → B) := sharpFamily K (markedBarChain F n c) (G.value (c 0))
    let a (c : Fin (n + 1) → B) : K ⟶ X c := (e c).symm (f c)
    change e b (Pi.lift a ≫ Pi.π X b) = f b
    exact (congrArg (e b) (Pi.lift_comp_π a b)).trans ((e b).apply_symm_apply (f b))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
