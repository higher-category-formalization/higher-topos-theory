module

public import HigherToposTheory.Chapter7.WielandFreeCover
public import HigherToposTheory.Chapter7.WielandUnstableKernel

/-!
# Projective resolutions of unstable modules

For the cochains used in the Sullivan argument for HTT Warning 7.2.2.31,
splice degreewise short exact sequences with projective middle terms.
The modules need no bound on their degrees or dimensions.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- The zeroth syzygy is the input. Each successor is the kernel of the
free cover of the preceding syzygy. -/
noncomputable def syzygy (M : UnstableModule) : ℕ → UnstableModule
  | 0 => M
  | s + 1 => kerObj (coverMap (syzygy M s))

/-- Resolve an arbitrary unstable module by free modules. The differential
covers the next syzygy and then includes it in the current free module. -/
noncomputable def projectiveResolution (M : UnstableModule) : Resolution M := by
  let p := fun s => coverMap (syzygy M s)
  let d := fun s => BrownGitler.precomp (p (s + 1)) (kerIn (p s))
  -- Precomposing the kernel inclusion with a surjection preserves its image.
  have hd (s k : ℕ) : Function.Exact ((d s).map k) ((p s).map k) := by
    have hr : Set.range ((d s).map k) = Set.range ((kerIn (p s)).map k) :=
      (coverMap_onto (syzygy M (s + 1)) k).range_comp ((kerIn (p s)).map k)
    intro y
    rw [hr]
    exact kerIn_exact (p s) k y
  exact {
    P := fun s => freeCover (syzygy M s)
    d := d
    aug := p 0
    projective := fun s => freeCover_projective (syzygy M s)
    onto := coverMap_onto M
    at_zero := hd 0
    exact := fun s k =>
      (hd (s + 1) k).comp_injective _ (kerIn_injective (p s) k) (map_zero ((kerIn (p s)).map k)) }

end HigherToposTheory.WielandUnstableSquares.TensorResolution
