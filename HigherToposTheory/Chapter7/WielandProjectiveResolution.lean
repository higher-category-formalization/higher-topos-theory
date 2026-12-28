module

public import HigherToposTheory.Chapter7.WielandCochain

/-!
# Projective resolutions of unstable modules

For the cochains used in the Sullivan argument for HTT Warning 7.2.2.31,
splice degreewise short exact sequences with projective middle terms.
The modules need no bound on their degrees or dimensions.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- Splice the sequences `X (s + 1) → P s → X s`. Surjectivity preserves the
incoming image and injectivity preserves the outgoing kernel. -/
private noncomputable def splice (X P : ℕ → UnstableModule)
    (p : ∀ s, (P s).Hom (X s)) (i : ∀ s, (X (s + 1)).Hom (P s))
    (proj : ∀ s, Projective (P s)) (onto : ∀ s k, Function.Surjective ((p s).map k))
    (inj : ∀ s k, Function.Injective ((i s).map k))
    (ex : ∀ s k, Function.Exact ((i s).map k) ((p s).map k)) : Resolution (X 0) := by
  let d := fun s => BrownGitler.precomp (p (s + 1)) (i s)
  have hd (s k : ℕ) : Function.Exact ((d s).map k) ((p s).map k) := by
    intro y
    rw [ex s k y, ← (onto (s + 1) k).range_comp ((i s).map k)]
    rfl
  exact {
    P := P
    d := d
    aug := p 0
    projective := proj
    onto := onto 0
    at_zero := hd 0
    exact := fun s k =>
      (hd (s + 1) k).comp_injective _ (inj s k) (map_zero ((i s).map k)) }

end HigherToposTheory.WielandUnstableSquares.TensorResolution
