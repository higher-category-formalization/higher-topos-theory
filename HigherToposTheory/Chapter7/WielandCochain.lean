module

public import HigherToposTheory.Chapter7.WielandUnstableQuotient
public import HigherToposTheory.Chapter7.BrownGitlerDetection

/-!
# Cochains on resolutions of unstable modules

We use the cocycle and coboundary equations in the proof of
[Strom, Theorem 19](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=15)
for the Sullivan argument in HTT Warning 7.2.2.31. The first variable is the
module being resolved. Its augmentation is included in the exactness hypotheses.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- Lifting against every degreewise surjection. -/
def Projective (P : UnstableModule) : Prop :=
  ∀ A B : UnstableModule, ∀ p : A.Hom B, (∀ k, Function.Surjective (p.map k)) →
    ∀ f : P.Hom B, ∃ g : P.Hom A, ∀ k x, p.map k (g.map k x) = f.map k x

/-- Extension across every degreewise injection. -/
def InjectiveTarget (I : UnstableModule) : Prop :=
  ∀ A B : UnstableModule, ∀ i : A.Hom B, (∀ k, Function.Injective (i.map k)) →
    ∀ f : A.Hom I, ∃ g : B.Hom I, ∀ k x, g.map k (i.map k x) = f.map k x

/-- An augmented projective resolution, with differential indexed by the target. -/
structure Resolution (M : UnstableModule) where
  P : ℕ → UnstableModule
  d : ∀ s, (P (s + 1)).Hom (P s)
  aug : (P 0).Hom M
  projective : ∀ s, Projective (P s)
  onto : ∀ k, Function.Surjective (aug.map k)
  at_zero : ∀ k, Function.Exact ((d 0).map k) (aug.map k)
  exact : ∀ s k, Function.Exact ((d (s + 1)).map k) ((d s).map k)

variable {M Y : UnstableModule}

/-- A cocycle kills the incoming differential. -/
def Resolution.Cycle (R : Resolution M) (s : ℕ) (f : (R.P s).Hom Y) : Prop :=
  ∀ k x, f.map k ((R.d s).map k x) = 0

/-- There are no coboundaries in degree zero except the zero morphism. -/
def Resolution.Boundary (R : Resolution M) :
    ∀ s : ℕ, (R.P s).Hom Y → Prop
  | 0, f => ∀ k x, f.map k x = 0
  | s + 1, f => ∃ g : (R.P s).Hom Y, ∀ k x, g.map k ((R.d s).map k x) = f.map k x

end HigherToposTheory.WielandUnstableSquares.TensorResolution
