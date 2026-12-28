module

public import HigherToposTheory.Chapter7.WielandFiniteInputDimension
public import HigherToposTheory.Chapter7.WielandGEM
public import HigherToposTheory.Chapter7.WielandSingleInputDiscrete

/-!
# Positive-degree pointed cohomology of products of degree-zero coordinates

For HTT Warning 7.2.2.31, every simplex of the product comes from a vertex
along the same map in every coordinate, even for an infinite product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ZeroGEM

/-- Pointed mod-two cohomology of a product of degree-zero factors vanishes
in every positive degree. -/
theorem high (ι : Type) (k : ℕ) (hk : 0 < k) :
    Subsingleton (PointH (gemPoint (fun _ : ι => 0)) k) := by
  have : (gem (fun _ : ι => 0)).HasDimensionLT 1 := by
    constructor
    intro n hn
    apply Set.eq_univ_of_forall
    intro x
    let p := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
    have h (i : ι) : ∃ y : (EM 0) _⦋0⦌, (EM 0).map p.op y = x i := by
      obtain ⟨m, f, _, y, hy⟩ := (EM 0).exists_nonDegenerate (x i)
      obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun hm =>
        y.property (SingleInput.discrete_degenerate m hm y)
      have hf : f = p := Subsingleton.elim _ _
      exact ⟨y, hf ▸ hy.symm⟩
    choose y hy using h
    exact ⟨0, hn, p, y, funext hy⟩
  exact FiniteInput.pointH_above _ 1 k hk

end HigherToposTheory.WielandTower.ZeroGEM
