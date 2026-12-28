module

public import HigherToposTheory.Chapter7.WielandFiniteTower
public import HigherToposTheory.Chapter7.WielandFiniteSyzygy

/-!
# Degreewise finite towers indexed by the free resolution

For the Sullivan argument in HTT Warning 7.2.2.31, use the actual generator
degrees of the iterated free covers. The stage maps and their identifications
with mapping path fibers remain hypotheses.
-/

public section

open CategoryTheory Opposite

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares TensorResolution

/-- Degrees of the generators of the free cover of the `s`th kernel,
shifted down by `r` with truncation at zero. -/
def generatorDegree (M : UnstableModule) (s r : ℕ)
    (p : Σ k, (syzygy M s).grade k) : ℕ := p.1 - r

/-- If the source has finite grades, the tower requires no further
finiteness hypotheses on the successor stages. -/
theorem finite_resolutionTower (M : UnstableModule) (hM : ∀ k, Finite (M.grade k))
    (F : ℕᵒᵖ ⥤ SSet.{0}) (h₀ : ∀ k, Finite ((F.obj (op 0)).obj k))
    (stage shift : ℕ → ℕ)
    (f : ∀ n, F.obj (op n) ⟶ gem (generatorDegree M (stage n) (shift n)))
    (e : ∀ n, F.obj (op (n + 1)) ≅ gemFiber (f n)) :
    ∀ j k, Finite ((F.obj j).obj k) :=
  finite_gemTower F h₀ (fun n => generatorDegree M (stage n) (shift n))
    (fun n => (syzygy_locallyFinite hM (stage n)).shift (shift n)) f e

end HigherToposTheory.WielandTower
