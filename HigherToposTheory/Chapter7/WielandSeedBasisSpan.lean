module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Agreement on homogeneous generators

For the multiplicativity test in HTT Warning 7.2.2.31, fixing either factor
leaves two additive functions on pointed cohomology over `ZMod 2`.
-/

public section

namespace HigherToposTheory.WielandTower.SeedBasis

/-- Additive functions agreeing on generators agree on their span. -/
theorem eq_on_span {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (s : Set V) (f g : V → W)
    (hf : ∀ a b, f (a + b) = f a + f b) (hg : ∀ a b, g (a + b) = g a + g b)
    (h : ∀ a ∈ s, f a = g a) : ∀ a ∈ Submodule.span (ZMod 2) s, f a = g a := by
  have h0 : f 0 = g 0 :=
    (map_zero (AddMonoidHom.mk' f hf)).trans (map_zero (AddMonoidHom.mk' g hg)).symm
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact h0
  | add x y _ _ hx hy => rw [hf, hg, hx, hy]
  | smul c x _ hx =>
    rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) c with rfl | rfl
    · rwa [zero_smul]
    · rwa [one_smul]

/-- Agreement on a spanning family determines an additive function everywhere. -/
theorem eq_of_span {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (s : Set V) (f g : V → W)
    (hf : ∀ a b, f (a + b) = f a + f b) (hg : ∀ a b, g (a + b) = g a + g b)
    (ht : Submodule.span (ZMod 2) s = ⊤) (h : ∀ a ∈ s, f a = g a) :
    ∀ a, f a = g a :=
  fun a => eq_on_span s f g hf hg h a (Submodule.eq_top_iff'.mp ht a)

end HigherToposTheory.WielandTower.SeedBasis
