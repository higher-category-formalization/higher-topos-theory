module

import HigherToposTheory.Chapter7.WielandWeightedVertical

/-!
# The outer orientation moves a degree-zero summand
-/

open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight.Sum
open Exchange
noncomputable section

section Witness
private abbrev V := ModuleCat.of (ZMod 2) (ZMod 2 × ZMod 2)
private abbrev P : Target := (ChainComplex.single₀ _).obj V

private def moves : Nested P
  | 0, _, _, _, _, z, _, _ =>
    ModuleCat.ofHom (LinearMap.prod ((1-z) • LinearMap.id) (z • LinearMap.id))
  | _+1, _, _, _, _, _, _, _ => 0

private def exchange : P ⟶ P :=
  (ChainComplex.single₀ _).map (ModuleCat.ofHom (LinearEquiv.prodComm (ZMod 2)
    (ZMod 2) (ZMod 2)).toLinearMap)

private def action (g : Exchange.S) : P ⟶ P := if g = b then exchange else 𝟙 P

private theorem movesFlip : Flip moves action := by
  intro n k s t h z x y
  cases n with
  | succ => simp [moves]
  | zero =>
    simp only [action, ↓reduceIte]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    change (z * w, (1-z) * w) = ((1-(z+1)) * w, (z+1) * w)
    rw [show 1-(z+1) = z by revert z; decide, show z+1 = 1-z by revert z; decide]

example : moves 0 0 0 0 rfl 0 0 0 ≫ (action b).f 0 ≠ moves 0 0 0 0 rfl 0 0 0 := by
  rw [movesFlip 0 0 0 0 rfl 0 0 0]
  intro h
  have he := congrArg (fun f : R ⟶ P.X 0 => (f 1).1) h
  change (1-(0+1)) * (1 : ZMod 2) = (1-0) * 1 at he
  simp at he

example : outer moves 0 0 0 + lower moves 0 0 1 =
    row moves 0 0 0 0 ≫ (action b).f 0 + row moves 0 0 0 0 :=
  cancel moves action movesFlip 0 0 0
end Witness

end

end HigherToposTheory.WielandTower.ShuffleWeight.Sum
