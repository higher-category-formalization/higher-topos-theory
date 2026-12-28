module

public import HigherToposTheory.Chapter7.BrownGitlerExtension
public import HigherToposTheory.Chapter7.WielandPolynomialTensor
import HigherToposTheory.Chapter7.WielandFiniteExtension
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite windows for the positive polynomial tensor

For the prime-two case of [Strom, Theorem 16](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=13),
a single functional in degree `e` recovers all coordinates through degree `B`.
The degree and the functional may vary with the window.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

/-- The positive polynomial module tensored with the Brown–Gitler module `J(l)`. -/
abbrev TensorTarget (l : ℕ) := positivePolynomialTensor (BrownGitler.representer l)

/-- Natural reconstruction from a degree-`e` functional, respecting squares
through degree `B` and recovering the identity there from the target trace. -/
structure TensorWindow (B l e : ℕ) where
  trace : (TensorTarget l).grade e →ₗ[ZMod 2] ZMod 2
  op : ∀ (M : UnstableModule), (L : M.grade e →ₗ[ZMod 2] ZMod 2) → (n : ℕ) →
    M.grade n →ₗ[ZMod 2] (TensorTarget l).grade n
  natural : ∀ {M N : UnstableModule} (f : M.Hom N) (L : N.grade e →ₗ[ZMod 2] ZMod 2)
    (n : ℕ) (x : M.grade n), op N L n (f.map n x) = op M (L.comp (f.map e)) n x
  normalized : ∀ n, n ≤ B → ∀ x, op (TensorTarget l) trace n x = x
  compatible : ∀ (M : UnstableModule) (L : M.grade e →ₗ[ZMod 2] ZMod 2) (n k : ℕ),
    n + k ≤ B → ∀ x, op M L (n + k) (M.sq k n x) = (TensorTarget l).sq k n (op M L n x)

/-- Windows of arbitrary size suffice for injectivity, even for infinitely
generated sources. Each finite system uses just one extension of the trace. -/
theorem tensorTarget_injective_of_windows (l : ℕ)
    (h : ∀ B : ℕ, ∃ e, Nonempty (TensorWindow B l e)) :
    ∀ M N : UnstableModule, ∀ i : M.Hom N, (∀ n, Function.Injective (i.map n)) →
      ∀ f : M.Hom (TensorTarget l), ∃ g : N.Hom (TensorTarget l),
        ∀ n x, g.map n (i.map n x) = f.map n x := by
  intro M N i hi f
  have finite : ∀ n, Finite ((TensorTarget l).grade n) := by
    intro n
    have : ∀ b : Fin (n + 1), Finite ((BrownGitler.representer l).grade b.val) :=
      fun b => BrownGitler.finite_grade l b.val
    exact Finite.of_injective (fun x : (TensorTarget l).grade n => x.val) Subtype.val_injective
  apply (finitelySolvable_iff_exists_extension i f).mp
  intro t
  let degree : Constraint M.toSquareAction N.toSquareAction → ℕ
    | .add n _ _ | .smul n _ _ | .restrict n _ => n
    | .sq k n _ => n + k
  obtain ⟨e, ⟨w⟩⟩ := h (t.sup degree)
  obtain ⟨r, hr⟩ := (i.map e).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hi e))
  let L := (w.trace.comp (f.map e)).comp r
  have hL : L.comp (i.map e) = w.trace.comp (f.map e) := by
    dsimp only [L]
    rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]
  refine ⟨fun n => w.op N L n, ?_⟩
  intro c hc
  have bound : degree c ≤ t.sup degree := Finset.le_sup hc
  cases c with
  | add n x y => exact map_add (w.op N L n) x y
  | smul n a x => exact map_smul (w.op N L n) a x
  | sq k n x => exact w.compatible N L n k bound x
  | restrict n x =>
    change w.op N L n (i.map n x) = f.map n x
    rw [w.natural i, hL, ← w.natural f, w.normalized n bound]

end HigherToposTheory.WielandUnstableSquares
