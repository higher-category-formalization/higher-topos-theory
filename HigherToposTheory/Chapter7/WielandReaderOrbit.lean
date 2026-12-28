module

public import HigherToposTheory.Chapter7.WielandToggleBase
import all HigherToposTheory.Chapter7.WielandToggleCuts

/-!
# Independent swaps of the two inner cuts

Each inner braid changes one orientation bit. A linear functional invariant under both
braids therefore reads the same value on all four choices of inner orientations.
-/

public section

open CategoryTheory MonoidalCategory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis ShuffleWeight.Sum
variable {N n : ℕ} {m : SimplexCategory} (k s t : ℕ)
    (hn : k+(s+t) = n) (z x y : ZMod 2) (β : ⦋N⦌ ⟶ m)

private theorem join_maps {X : Target} {p q d : ℕ} (h : p+q = d)
    (u : X.X p) (v : X.X q) (f g : X ⟶ X) :
    (f ⊗ₘ g).f d (joinCut (X := X) h u v) =
      joinCut (X := X) h (f.f p u) (g.f q v) := by
  subst d
  exact eq_of_heq (Sigma.mk.inj (mapPair f g ⟨p, u⟩ ⟨q, v⟩)).2

/-- Swapping outputs zero and one reverses only the left inner cut. -/
theorem four_left : (output (Equiv.swap 0 1) m).f (n+N) (fourCut k s t hn z x y β) =
    fourCut k s t hn z (x+1) y β := by
  have e : output (Equiv.swap 0 1) m =
      Swap.braid (K.obj m) (K.obj m) ⊗ₘ 𝟙 (K.obj m ⊗ K.obj m) := by
    apply Does.unique (spec _)
    intro u
    unfold quad
    rw [mapPair, flipPair, pushId]
    rfl
  rw [e]
  unfold fourCut
  apply throughCuts
  intro p q h l r
  split <;> rw [join_maps, inner_flip] <;> rfl

/-- Swapping outputs two and three reverses only the right inner cut. -/
theorem four_right : (output (Equiv.swap 2 3) m).f (n+N) (fourCut k s t hn z x y β) =
    fourCut k s t hn z x (y+1) β := by
  have e : output (Equiv.swap 2 3) m =
      𝟙 (K.obj m ⊗ K.obj m) ⊗ₘ Swap.braid (K.obj m) (K.obj m) := by
    apply Does.unique (spec _)
    intro u
    unfold quad
    rw [mapPair, flipPair, pushId]
    rfl
  rw [e]
  unfold fourCut
  apply throughCuts
  intro p q h l r
  split <;> rw [join_maps, inner_flip] <;> rfl

private theorem bit_eq (f : ZMod 2 → ZMod 2) (hf : ∀ u, f (u+1) = f u)
    (u v : ZMod 2) : f u = f v := by
  rcases (show ∀ a b : ZMod 2, a = b ∨ a = b+1 by decide) u v with h | h
  · rw [h]
  · rw [h, hf]

variable {B : Nested complex} (hB : OnCuts B)
    (L : (T m).X (n+N) →ₗ[ZMod 2] ZMod 2)
include hB

/-- Invariance under the first swap makes the left orientation irrelevant. -/
theorem OnCuts.pair_left
    (hL : ∀ u, L ((output (Equiv.swap 0 1) m).f (n+N) u) = L u) (x' : ZMod 2) :
    L (((B n k s t hn z x y) (1 : ZMod 2)).val m N (leaf β)) =
    L (((B n k s t hn z x' y) (1 : ZMod 2)).val m N (leaf β)) := by
  rw [hB, hB]
  refine bit_eq (fun u => L (fourCut k s t hn z u y β)) (fun u => ?_) x x'
  rw [← four_left, hL]

/-- Invariance under the second swap makes the right orientation irrelevant. -/
theorem OnCuts.pair_right
    (hL : ∀ u, L ((output (Equiv.swap 2 3) m).f (n+N) u) = L u) (y' : ZMod 2) :
    L (((B n k s t hn z x y) (1 : ZMod 2)).val m N (leaf β)) =
    L (((B n k s t hn z x y') (1 : ZMod 2)).val m N (leaf β)) := by
  rw [hB, hB]
  refine bit_eq (fun u => L (fourCut k s t hn z x u β)) (fun u => ?_) y y'
  rw [← four_right, hL]

omit hB in
/-- Specialize a row functional to a fixed simplex generator. -/
@[expose] noncomputable def pairLeaf : (Exchange.R ⟶ complex.X n) →ₗ[ZMod 2] ZMod 2 where
  toFun u := L ((u (1 : ZMod 2)).val m N (leaf β))
  map_add' u v := by
    change L (((u (1 : ZMod 2)).val m N (leaf β)) +
      ((v (1 : ZMod 2)).val m N (leaf β))) = _
    exact map_add L _ _
  map_smul' r u := by
    change L (r • ((u (1 : ZMod 2)).val m N (leaf β))) = _
    exact map_smul L _ _

/-- Both inner orientations may be set to zero while keeping the outer bit fixed. -/
theorem OnCuts.pair_bits
    (hl : ∀ u, L ((output (Equiv.swap 0 1) m).f (n+N) u) = L u)
    (hr : ∀ u, L ((output (Equiv.swap 2 3) m).f (n+N) u) = L u) :
    pairLeaf β L (B n k s t hn z x y) = pairLeaf β L (B n k s t hn z 0 0) :=
  (hB.pair_left k s t hn z x y β L hl 0).trans
    (hB.pair_right k s t hn z 0 y β L hr 0)

end HigherToposTheory.WielandTower.FourOp.Specialize
