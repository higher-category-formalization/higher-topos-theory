module

public import HigherToposTheory.Chapter7.WielandBasisBase

/-!
# Left translation of normalized permutation generators
-/

public section
open CategoryTheory SSet
namespace HigherToposTheory.WielandTower.ShuffleBasis
open Exchange

/-- Translating every vertex induces left translation on the normalized generator. -/
theorem gen_move {n : ℕ} (g : Exchange.S) (x : Tuple n) :
    gen (move g x) = gen x ≫ (N (L g)).f n :=
  (ι_normalizedChainComplexMap_f (L g) R (Codiscrete.equivFun.symm x)).symm

end HigherToposTheory.WielandTower.ShuffleBasis
