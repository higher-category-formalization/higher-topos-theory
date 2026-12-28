module

public import HigherToposTheory.Chapter7.WielandUnstableQuotient

/-!
# Descent of maps of unstable modules

In the cochain argument for HTT Warning 7.2.2.31, a degree-zero cocycle
factors through the augmentation. More generally, a map killing a differential
factors through its cokernel.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {A B C D : UnstableModule}

/-- A map killing the first arrow of a degreewise exact pair descends along
the second arrow when the latter is surjective in every degree. -/
theorem descend_exact (i : A.Hom B) (p : B.Hom C)
    (he : ∀ k, Function.Exact (i.map k) (p.map k))
    (hp : ∀ k, Function.Surjective (p.map k))
    (f : B.Hom D) (h : ∀ k x, f.map k (i.map k x) = 0) :
    ∃ g : C.Hom D, ∀ k x, g.map k (p.map k x) = f.map k x := by
  have hker (k) : LinearMap.range (i.map k) ≤ LinearMap.ker (f.map k) := by
    rintro _ ⟨x, rfl⟩
    exact h k x
  let g (k) := ((i.map k).range.liftQ (f.map k) (hker k)).comp
    ((he k).linearEquivOfSurjective (hp k)).symm.toLinearMap
  have hg (k) (x) : g k (p.map k x) = f.map k x := by
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Function.Exact.linearEquivOfSurjective_symm_apply]
    rfl
  refine ⟨⟨g, ?_⟩, hg⟩
  intro a k y
  obtain ⟨x, rfl⟩ := hp k y
  rw [← p.comm_sq, hg, hg, f.comm_sq]

/-- A map killing the image of `i` factors through its unstable cokernel. -/
theorem map_out_of_coker (i : A.Hom B) (f : B.Hom D)
    (h : ∀ k x, f.map k (i.map k x) = 0) :
    ∃ g : (coker i).Hom D, ∀ k x, g.map k ((quotientMap i).map k x) = f.map k x :=
  descend_exact i (quotientMap i) (quotientMap_exact i) (quotientMap_surjective i) f h

end HigherToposTheory.WielandUnstableSquares.TensorResolution
