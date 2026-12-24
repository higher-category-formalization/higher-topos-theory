module

public import HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveTargetChange
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedPresheafProjectiveTargetChange

public section

open CategoryTheory CategoryTheory.EnrichedCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {A B : SmallSimplicialCategory.{u}} (j : A ⟶ B)
  {G : MarkedSimplicialPresheafDiagram A} {H : MarkedSimplicialPresheafDiagram B}
  (f : G ⟶ (restrict j).obj H)

/-- The actual coefficient map with the canonical identification of
the value of a restricted diagram. -/
def markedBarChainRelabelValue (b : A) : G.value b ⟶ H.value (j.obj b) :=
  (evaluate b).map f ≫ (restrictionValueNatIso j b).hom.app H

/-- Relabel the actual free bar coefficient by its successive sharp
original Hom maps and the original map on its final coefficient. -/
def markedBarChainRelabel (n : ℕ) (b : Fin (n + 1) → A) :
    markedBarChain G n b ⟶ markedBarChain H n (j.obj ∘ b) := by
  induction n with
  | zero => exact markedBarChainRelabelValue j f (b 0)
  | succ n ih => exact sharp.map (j.map (b 0) (b 1)) ⊗ₘ ih (b ∘ Fin.succ)

/-- The actual coefficient relabeling keeps each original successive
arrow and final value in the prescribed positions. -/
theorem markedBarChainCoefficientEquiv_relabel (d : SimplexCategoryᵒᵖ)
    (n : ℕ) (b : Fin (n + 1) → A) (z : (markedBarChain G n b).obj.obj d) :
    markedBarChainCoefficientEquiv H d n (j.obj ∘ b) ((markedBarChainRelabel j f n b).hom.app d z) =
      ((fun l ↦ (j.map (b l.castSucc) (b l.succ)).app d ((markedBarChainCoefficientEquiv G d n b z).1 l)),
        (markedBarChainRelabelValue j f (b (Fin.last n))).hom.app d
          (markedBarChainCoefficientEquiv G d n b z).2) := by
  induction n with
  | zero =>
    exact Prod.ext (funext fun l ↦ Fin.elim0 l) rfl
  | succ n ih =>
    let c := b ∘ Fin.succ
    change (b 0 ⟶[SSet.{u}] b 1).obj d × (markedBarChain G n c).obj.obj d at z
    have h := ih c z.2
    apply Prod.ext
    · funext l
      refine Fin.cases ?_ (fun k ↦ ?_) l
      · rfl
      · exact congrFun (congrArg Prod.fst h) k
    · exact congrArg
        (fun p : markedBarConsecutiveArrows d (j.obj ∘ c) ×
          (H.diagram.presheaf.value (j.obj (c (Fin.last n)))).obj d ↦ p.2) h

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
