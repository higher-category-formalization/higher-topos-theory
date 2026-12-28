module

public import HigherToposTheory.Chapter7.WielandFourCutBase

/-!
# The natural family of nested cuts

In each input degree we spread the cut of the identity simplex over ordinary
chains and precompose with the natural section of normalization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation Primitive Exchange ShuffleBasis

noncomputable section

variable {n : ℕ} (k s t : ℕ) (hn : k + (s + t) = n) (z x y : ZMod 2)

/-- The nested cut of the universal `j`-simplex with the three chosen orientations. -/
def fourUniversal (j : ℕ) : R ⟶ (T ⦋j⦌).X (n + j) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
    (fourCut k s t hn z x y (𝟙 ⦋j⦌)))

/-- The degree-`n` family on normalized chains determined by the universal cuts. -/
def fourFamily : Raw n := fun m j =>
  ((Δm m).fromNormalizedChainComplex R).f j ≫ spread (fourUniversal k s t hn z x y j) m

theorem four_natural : Natural (fourFamily k s t hn z x y) := by
  intro m l f i
  have e := congrArg (fun g => HomologicalComplex.Hom.f g i)
    (section_natural (stdSimplex.map f))
  change (K.map f).f i ≫ _ = ((Δm m).fromNormalizedChainComplex R).f i ≫
    (chainComplexMap (stdSimplex.map f) R).f i at e
  unfold fourFamily
  erw [← Category.assoc, e, Category.assoc, spreadNat, ← Category.assoc _ (spread _ m)]
