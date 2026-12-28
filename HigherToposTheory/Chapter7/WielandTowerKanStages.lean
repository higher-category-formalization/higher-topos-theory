module

public import HigherToposTheory.Chapter7.WielandFiniteTower
public import HigherToposTheory.Chapter7.WielandFiberFibration
public import HigherToposTheory.Chapter7.WielandGEMKan

/-!
# Kan stages in the Wieland tower

For the Sullivan argument in HTT Warning 7.2.2.31, the Kan condition propagates
from stage zero through mapping path fibers of maps to products of
Eilenberg–MacLane spaces. The families of factors can vary with the stage.
-/

public section

open CategoryTheory Opposite HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

/-- The stagewise Kan condition needs no local finiteness assumption on the degrees. -/
theorem kan_gemTower (F : ℕᵒᵖ ⥤ SSet.{0})
    (h₀ : (F.obj (op 0)).KanComplex)
    {ι : ℕ → Type} (d : ∀ n, ι n → ℕ)
    (f : ∀ n, F.obj (op n) ⟶ gem (d n))
    (e : ∀ n, F.obj (op (n + 1)) ≅ gemFiber (f n)) :
    ∀ j, (F.obj j).KanComplex := by
  intro j
  induction j using Opposite.rec with
  | op n =>
    induction n with
    | zero => exact h₀
    | succ n ih =>
      have := gem_kanComplex (d n)
      have : (gemFiber (f n)).KanComplex := fiberOf_kanComplex (f n) (gemPoint (d n))
      exact isFibrant_of_fibration (e n).hom

end HigherToposTheory.WielandTower
