module

public import HigherToposTheory.Chapter3.MarkedPresheafBarNativeChainMaps
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)

/-- Forget the sharply marked label factors of a bar coefficient,
retaining its final original marked value. -/
def markedBarChainFinalValue (n : ℕ) (b : Fin (n + 1) → B) :
    markedBarChain F n b ⟶ F.value (b (Fin.last n)) :=
  Nat.rec (motive := fun n ↦ ∀ b : Fin (n + 1) → B,
    markedBarChain F n b ⟶ F.value (b (Fin.last n)))
    (fun b ↦ 𝟙 (F.value (b 0)))
    (fun n p b ↦ snd _ (markedBarChain F n (b ∘ Fin.succ)) ≫ p (b ∘ Fin.succ)) n b

/-- The marked projection literally retrieves the final coefficient simplex. -/
theorem markedBarChainFinalValue_app (d : SimplexCategoryᵒᵖ) (n : ℕ) (b : Fin (n + 1) → B)
    (a : (markedBarChain F n b).obj.obj d) :
    (markedBarChainFinalValue F n b).hom.app d a = (markedBarChainCoefficientEquiv F d n b a).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let c := b ∘ Fin.succ
    change (b 0 ⟶[SSet.{u}] b 1).obj d × (markedBarChain F n c).obj.obj d at a
    change (markedBarChainFinalValue F n c).hom.app d a.2 =
      (markedBarChainCoefficientEquiv F d n c a.2).2
    exact ih c a.2

/-- In a marked bar coefficient, the final value determines the original
marking because all preceding enriched label factors are sharp. -/
theorem markedBarChain_mem_iff (n : ℕ) (b : Fin (n + 1) → B)
    (e : (Δ[1] : SSet.{u}) ⟶ (markedBarChain F n b).obj) :
    e ∈ (markedBarChain F n b).marked ↔
      e ≫ (markedBarChainFinalValue F n b).hom ∈ F.marked (b (Fin.last n)) := by
  induction n with
  | zero =>
    let c : (Δ[1] : SSet.{u}) ⟶ F.diagram.presheaf.value (b 0) := e
    change c ∈ F.marked (b 0) ↔ c ≫ 𝟙 (F.diagram.presheaf.value (b 0)) ∈ F.marked (b 0)
    exact (congrArg (· ∈ F.marked (b 0)) (Category.comp_id c)).symm.to_iff
  | succ n ih =>
    let c := b ∘ Fin.succ
    let H := MarkedSSet.sharp.obj (b 0 ⟶[SSet.{u}] b 1)
    let X := markedBarChain F n c
    let p : (Δ[1] : SSet.{u}) ⟶ X.obj := e ≫ (snd H X).hom
    change (e ≫ (fst H X).hom ∈ H.marked ∧ p ∈ X.marked) ↔
      e ≫ ((snd H X) ≫ markedBarChainFinalValue F n c).hom ∈ F.marked (b (Fin.last (n + 1)))
    rw [MarkedSSet.comp_hom, ← Category.assoc]
    exact (and_iff_right (show e ≫ (fst H X).hom ∈ H.marked from trivial)).trans (ih c p)

/-- Forget the connector and other sharply marked labels of an evaluated
bar coefficient, retaining its final original marked value. -/
def markedEvaluatedBarFinalValue (x : B) (n : ℕ) (b : Fin (n + 1) → B) :
    markedEvaluatedBarChain F x n b ⟶ F.value (b (Fin.last n)) :=
  snd _ (markedBarChain F n b) ≫ markedBarChainFinalValue F n b

/-- The marking in an evaluated coefficient is likewise determined by
the last original value, including the sharply marked initial label factor. -/
theorem markedEvaluatedBarChain_mem_iff (x : B) (n : ℕ) (b : Fin (n + 1) → B)
    (e : (Δ[1] : SSet.{u}) ⟶ (markedEvaluatedBarChain F x n b).obj) :
    e ∈ (markedEvaluatedBarChain F x n b).marked ↔
      e ≫ (markedEvaluatedBarFinalValue F x n b).hom ∈ F.marked (b (Fin.last n)) := by
  let H := MarkedSSet.sharp.obj (x ⟶[SSet.{u}] b 0)
  let X := markedBarChain F n b
  let p : (Δ[1] : SSet.{u}) ⟶ X.obj := e ≫ (snd H X).hom
  change (e ≫ (fst H X).hom ∈ H.marked ∧ p ∈ X.marked) ↔
    e ≫ ((snd H X) ≫ markedBarChainFinalValue F n b).hom ∈ F.marked (b (Fin.last n))
  rw [MarkedSSet.comp_hom, ← Category.assoc]
  exact (and_iff_right (show e ≫ (fst H X).hom ∈ H.marked from trivial)).trans (markedBarChain_mem_iff F n b p)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
