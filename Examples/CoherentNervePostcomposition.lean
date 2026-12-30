module

import HigherToposTheory.Chapter2.SimplicialWalkingArrow
import HigherToposTheory.Chapter5.CoherentNervePostcomposition

/-!
Two different enriched points give different edges with fixed endpoints in
the actual coherent nerve.
-/

open CategoryTheory Opposite SSet MonoidalCategory
open HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev TwoPoints : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool
private abbrev C := SimplicialWalkingArrow.asSCat TwoPoints
private abbrev source : (simplicialNerveFunctor.obj C) _⦋0⦌ :=
  (coherentNerveVertexEquiv C).symm (SimplicialWalkingArrow.source TwoPoints)
private abbrev target : (simplicialNerveFunctor.obj C) _⦋0⦌ :=
  (coherentNerveVertexEquiv C).symm (SimplicialWalkingArrow.target TwoPoints)

private def point (b : Bool) : 𝟙_ SSet.{0} ⟶ TwoPoints :=
  { app := fun _ ↦ ↾fun _ ↦ b
    naturality := fun _ _ _ ↦ rfl }

private def leg (b : Bool) :
    𝟙_ SSet.{0} ⟶ (coherentNerveVertexEquiv C source ⟶[SSet.{0}] coherentNerveVertexEquiv C target) :=
  point b ≫ eqToHom (by
    rw [(coherentNerveVertexEquiv C).apply_symm_apply
      (SimplicialWalkingArrow.source TwoPoints), (coherentNerveVertexEquiv C).apply_symm_apply
      (SimplicialWalkingArrow.target TwoPoints)]
    rfl)

example : coherentNerveSimplicialEdgeOfPoint (leg true) ≠ coherentNerveSimplicialEdgeOfPoint (leg false) := by
  intro h
  have hp := congrArg (fun e : Edge source target ↦ coherentNerveEdgePoint e) h
  simp only [coherentNerveEdgePoint_ofPoint] at hp
  have hm : point true = point false := (cancel_mono (eqToHom _)).1 hp
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋0⦌)) PUnit.unit
  exact Bool.noConfusion (show true = false from hv)
