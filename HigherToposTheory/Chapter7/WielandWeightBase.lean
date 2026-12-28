module

public import HigherToposTheory.Chapter7.WielandMixIndex
import all HigherToposTheory.Chapter7.CyclicNerveSquares
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Mixed cup coefficients on alternating cochains

The two colors index the even and odd gaps between successive cuts.
An interior gap contributes half its length to each neighboring cut.
An endpoint gap contributes its entire length to the only adjacent cut.
-/

open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialEilenbergMacLane SimplicialSteenrod ClassifyingSteenrod
noncomputable section

/-- The characteristic cochain of an alternating string with prescribed initial bit. -/
@[expose] public def alt (p s : ℕ) (x : ZMod 2) (f : ⦋s⦌ ⟶ ⦋p⦌) : ZMod 2 :=
  if ∀ j : Fin (s+1), ((f.toOrderHom j).val : ZMod 2) = x + (j.val : ZMod 2)
  then 1 else 0

/-- The mixed binomial coefficient formula. -/
@[expose] public def Weight : Prop :=
  ∀ (p i s t : ℕ) (h : s+t = p+i), s ≤ p → t ≤ p →
    (∑ x : ZMod 2, ∑ y : ZMod 2,
      cupKFun (N := p) (k := i) h (alt p s x) (alt p t y) (𝟙 ⦋p⦌)) =
      (s.choose i : ZMod 2) * (t.choose i : ZMod 2)

private def mate (i o : ℕ) (j : Fin (i+1)) : Fin (i+1) :=
  if j.val % 2 = o then ⟨j.val-1, by omega⟩ else ⟨min (j.val+1) i, by omega⟩

private def paired (i o a : ℕ) :=
  (tuplesWithSum i a).filter fun g => g ∘ mate i o = g

private def good (p i s : ℕ) :=
  Finset.univ.filter fun I : Finset (Fin (p+1)) =>
    ∃ h : I.card = i+1, (evenFaceSet I).card = s+1 ∧
      ∀ r : Fin (i+2), 1 ≤ r.val → r.val ≤ i → Even (gapOfFinset I h r)

private abbrev Gaps (i : ℕ) := Fin (i+2) → ℕ
private abbrev Slots (i : ℕ) := Fin (i+1) → ℕ

private def interior {i : ℕ} (g : Gaps i) : Prop :=
  ∀ r : Fin (i+2), 1 ≤ r.val → r.val ≤ i → Even (g r)

private def portion {i : ℕ} (g : Gaps i) (r : Fin (i+2)) : ℕ :=
  if r.val = 0 ∨ r.val = i+1 then g r else g r / 2

private def takeSlots {i : ℕ} (g : Gaps i) (o : ℕ) : Slots i := fun j =>
  if j.val % 2 = o then portion g j.castSucc else portion g j.succ

private def restore {i : ℕ} (u v : Slots i) : Gaps i := fun r =>
  let j : Fin (i+1) := ⟨min r.val i, by omega⟩
  let a := if r.val % 2 = 0 then u j else v j
  if r.val = 0 ∨ r.val = i+1 then a else 2 * a

private def colorSum {i : ℕ} (g : Gaps i) (o : ℕ) :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (i+2) => r.val % 2 = o), g r

end
end HigherToposTheory.WielandTower.ShuffleWeight
