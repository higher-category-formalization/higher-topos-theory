module

public import HigherToposTheory.Chapter7.WielandPolynomialTensor
public import HigherToposTheory.Chapter7.WielandSingleDegree

/-!
# The shifted positive polynomial module

In the single-degree specialization following [Strom, Lemma 17(e)](https://www.impan.pl/shop/en/publication/transaction/download/product/88690),
the only possible coordinate in total degree `k` is the coefficient of
`t^(k-n)` tensored with the generator in degree `n`. Positivity removes
this coordinate when `k = n`. Above it, the Cartan formula reduces to
the polynomial square on that monomial.
-/

public noncomputable section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- The shifted positive tensor vanishes through the shift degree itself. -/
theorem shiftedPolynomial_trivial (n k : ℕ) (hk : k ≤ n) :
    Subsingleton ((positivePolynomialTensor (single n)).grade k) := by
  constructor
  intro x y
  apply Subtype.ext
  funext b
  by_cases hb : b = Fin.last k
  · subst b
    exact ((mem_positiveTensorGrade _ _ _).mp x.property).trans
      ((mem_positiveTensorGrade _ _ _).mp y.property).symm
  · exact (single_off n b.val (by
      intro h
      exact hb (Fin.ext (by rw [Fin.val_last]; omega)))).elim _ _

/-- The only surviving component is the pure tensor in coordinate `n`. -/
private def shiftedComponent (n k : ℕ) (hk : n < k) :
    (positivePolynomialTensor (single n)).grade k ≃ₗ[ZMod 2] (single n).grade n where
  toFun x := x.val ⟨n, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨tensorPure (single n).toSquareAction k ⟨n, by omega⟩ a, by
    rw [mem_positiveTensorGrade, tensorPure, LinearMap.single_apply, Pi.single_eq_of_ne]
    exact fun h => hk.ne (congrArg Fin.val h).symm⟩
  left_inv x := by
    apply Subtype.ext
    funext b
    by_cases hb : b = ⟨n, by omega⟩
    · subst b
      exact Pi.single_eq_same _ _
    · exact (single_off n b.val (fun h => hb (Fin.ext h))).elim _ _
  right_inv _ := Pi.single_eq_same _ _

/-- Read the scalar multiplying the shifted monomial of degree `k - n`. -/
def shiftedPolynomialEquiv (n k : ℕ) (hk : n < k) :
    (positivePolynomialTensor (single n)).grade k ≃ₗ[ZMod 2] ZMod 2 :=
  (shiftedComponent n k hk).trans (singleEquiv n)

/-- In total degree `k = n + d`, the square has coefficient `d.choose i`
for every index, including zero and indices larger than `d`. -/
theorem shiftedPolynomialEquiv_sq (n k i : ℕ) (hk : n < k)
    (x : (positivePolynomialTensor (single n)).grade k) :
    shiftedPolynomialEquiv n (k + i) (by omega)
        ((positivePolynomialTensor (single n)).sq i k x) =
      ((k - n).choose i : ZMod 2) * shiftedPolynomialEquiv n k hk x := by
  obtain ⟨a, rfl⟩ := (shiftedComponent n k hk).symm.surjective x
  unfold shiftedPolynomialEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have h := tensorProj_tensorSq_pure (single n).toSquareAction i k
    ⟨n, by omega⟩ a 0 (Nat.zero_le i)
  rw [SquareAction.sq_zero, Nat.sub_zero] at h
  exact (congrArg (singleEquiv n) h).trans (map_smul (singleEquiv n) _ _)

end HigherToposTheory.WielandUnstableSquares.TensorResolution
