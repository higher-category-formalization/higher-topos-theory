module

public import HigherToposTheory.Chapter7.WielandUnstableKernel
public import HigherToposTheory.Chapter7.WielandUnstableQuotient
import HigherToposTheory.Chapter7.WielandMapLift

/-!
# The image of the base pullback

For the simultaneous correction in HTT Warning 7.2.2.31, the defect on the
relations takes values in the image of the base pullback. Modeling this image
as the kernel of the quotient gives a surjection onto the coefficient module
even when the pullback has a nontrivial kernel.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {M A B : UnstableModule} (p : A.Hom B)

/-- A map landing degreewise in the image factors through it as an unstable map. -/
theorem image_factor (g : M.Hom B) (hg : ∀ k x, g.map k x ∈ LinearMap.range (p.map k)) :
    ∃ f : M.Hom (kerObj (quotientMap p)),
      ∀ k x, (kerIn (quotientMap p)).map k (f.map k x) = g.map k x :=
  lift_exact (kerIn (quotientMap p)) (quotientMap p) (kerIn_injective _) (kerIn_exact _) g
    (fun k x => (quotientMap_exact p k _).mpr (hg k x))

/-- The factorization of the pullback through its image is onto in each degree. -/
theorem image_projection :
    ∃ q : A.Hom (kerObj (quotientMap p)), (∀ k, Function.Surjective (q.map k)) ∧
      ∀ k x, (kerIn (quotientMap p)).map k (q.map k x) = p.map k x := by
  obtain ⟨q, hq⟩ := image_factor p p (fun _ x => ⟨x, rfl⟩)
  refine ⟨q, ?_, hq⟩
  intro k y
  obtain ⟨x, hx⟩ := (quotientMap_exact p k _).mp
    ((kerIn_exact (quotientMap p) k).apply_apply_eq_zero y)
  exact ⟨x, kerIn_injective (quotientMap p) k ((hq k x).trans hx)⟩

end HigherToposTheory.WielandUnstableSquares.TensorResolution
