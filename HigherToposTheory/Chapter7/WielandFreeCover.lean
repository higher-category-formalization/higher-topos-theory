module

public import HigherToposTheory.Chapter7.WielandCochain
public import HigherToposTheory.Chapter7.WielandFreeModule

/-!
# Free covers of unstable modules

For the projective resolution used in the Sullivan argument for HTT Warning
7.2.2.31, take one generator for every homogeneous element, in its own degree.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- A map out of a free module lifts by choosing a preimage of each generator's image. -/
theorem freeOn_projective {ι : Type} (d : ι → ℕ) : Projective (freeOn d) := by
  intro A B p hp f
  choose x hx using fun i => hp (d i) (f.map (d i) (freeGen d i))
  refine ⟨freeLift d A x, free_ext d B (BrownGitler.precomp (freeLift d A x) p) f ?_⟩
  intro i
  change p.map (d i) ((freeLift d A x).map (d i) (freeGen d i)) = _
  rw [freeLift_gen, hx]

/-- The free module on the graded set underlying `M`. -/
noncomputable abbrev freeCover (M : UnstableModule) := freeOn (fun p : Σ n, M.grade n => p.1)

/-- Send each generator to the element indexing it. -/
noncomputable def coverMap (M : UnstableModule) : (freeCover M).Hom M :=
  freeLift (fun p : Σ n, M.grade n => p.1) M (fun p => p.2)

/-- Every element has a distinguished preimage in its own degree. -/
theorem coverMap_onto (M : UnstableModule) (k : ℕ) :
    Function.Surjective ((coverMap M).map k) := by
  intro x
  exact ⟨freeGen (fun p : Σ n, M.grade n => p.1) ⟨k, x⟩,
    freeLift_gen (fun p : Σ n, M.grade n => p.1) M (fun p => p.2) ⟨k, x⟩⟩

/-- The cover supplies a projective term at each stage of a resolution. -/
theorem freeCover_projective (M : UnstableModule) : Projective (freeCover M) :=
  freeOn_projective (fun p : Σ n, M.grade n => p.1)

end HigherToposTheory.WielandUnstableSquares.TensorResolution
