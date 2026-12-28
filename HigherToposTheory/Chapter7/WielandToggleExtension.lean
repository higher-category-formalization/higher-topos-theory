module

public import HigherToposTheory.Chapter7.WielandToggleDiagonal
public import HigherToposTheory.Chapter7.WielandToggleFlip

/-!
# Equivariant extension of the weighted nested cuts

The values on normalized generators determine both permutation laws.
The six-face differential then suffices to extend the weighted prescription.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis ShuffleWeight.Sum

/-- Extend the weighted shuffles of a family realizing the nested cuts. -/
theorem OnCuts.extension {B : Nested complex} (h : OnCuts B) (hf : Faces B) :
    ∃ F : C ⟶ complex, (∀ g, N (L g) ≫ F = F ≫ rho g) ∧
      ∀ n p, image n p ≫ F.f n = prescribed B n p :=
  ShuffleWeight.Sum.extension B hf h.diagonal h.flip

/-- The same extension realizes every permutation translate and every starting
vertex of the alternating shuffle. -/
theorem OnCuts.extension_translate {B : Nested complex} (h : OnCuts B) (hf : Faces B) :
    ∃ F : C ⟶ complex, (∀ g, N (L g) ≫ F = F ≫ rho g) ∧
      (∀ n p, image n p ≫ F.f n = prescribed B n p) ∧
      (∀ n p g, (image n p ≫ (N (L g)).f n) ≫ F.f n = prescribed B n p ≫ (rho g).f n) ∧
      ∀ n p v, (Walk.shuffle n p v ≫ (normalizedChainComplexMap inclusion R).f n) ≫ F.f n =
        prescribed B n p ≫ (rho (embed v)).f n := by
  obtain ⟨F, he, hv⟩ := h.extension hf
  let P := prescription B hf h.diagonal h.flip
  exact ⟨F, he, hv, Specialize.translated P he hv, Specialize.shuffle_translate P he hv⟩

end HigherToposTheory.WielandTower.FourOp.Specialize
