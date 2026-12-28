module

public import HigherToposTheory.Chapter7.WielandUnstableKernel

/-!
# Normalizing a family by comparison

For HTT Warning 7.2.2.31, the comparison with the original target gives a
section with image in the base pullback. Subtracting the lifted restriction
removes every square defect in that image at once.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Normalize a graded family modulo the image of `p` so that it commutes
with squares and restricts to zero along `r`. -/
theorem comparison_normalize {M A B C : UnstableModule} (p : A.Hom B) (r : B.Hom C)
    (S : C.Hom B)
    (hfix : ∀ k a, S.map k (r.map k (p.map k a)) = p.map k a)
    (hsec : ∀ k z, r.map k (S.map k z) = z)
    (hmem : ∀ k z, S.map k z ∈ LinearMap.range (p.map k))
    (V : ∀ k, M.grade k →ₗ[ZMod 2] B.grade k)
    (hV : ∀ i k a, V (k + i) (M.sq i k a) - B.sq i k (V k a) ∈ LinearMap.range (p.map (k + i))) :
    ∃ G : M.Hom B, ∀ k a, V k a - G.map k a ∈ LinearMap.range (p.map k) ∧
      r.map k (G.map k a) = 0 := by
  let G : M.Hom B := {
    map k := V k - (S.map k).comp ((r.map k).comp (V k))
    comm_sq i k a := by
      obtain ⟨b, hb⟩ := hV i k a
      have fixed := hfix (k + i) b
      rw [hb, map_sub, map_sub, r.comm_sq, S.comm_sq] at fixed
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      rw [← sub_eq_zero, sub_sub_sub_comm, fixed, sub_self] }
  refine ⟨G, fun k a => ?_⟩
  simp only [G, LinearMap.sub_apply, LinearMap.comp_apply, sub_sub_cancel, map_sub, hsec,
    sub_self, and_true]
  exact hmem k _

end HigherToposTheory.WielandTower
