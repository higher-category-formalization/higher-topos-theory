module

public import HigherToposTheory.Chapter7.WielandPolynomialTensor
public import HigherToposTheory.Chapter7.BrownGitlerDetection

/-!
# Maps on the polynomial tensor

For our dimension-shifting argument toward the hypothesis of Strom's
Theorem 19, we tensor a short exact sequence in the coefficient variable.
A morphism acts on each monomial's coefficient, commutes with each block
of the Cartan square and preserves the kernel of the constant coefficient.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {M N P : UnstableModule}

private theorem map_tensorBlock (f : M.Hom N) (d k b c : ℕ) (x : M.grade b) :
    f.map c (tensorBlock M.toSquareAction d k b c x) =
      tensorBlock N.toSquareAction d k b c (f.map b x) := by
  unfold tensorBlock
  split
  · rename_i h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.1
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, sqTo_add, sqTo_add, f.comm_sq]
  · exact map_zero (f.map c)

/-- Apply the morphism to every coefficient in the full polynomial tensor. -/
def fullMap (f : M.Hom N) : (polynomialTensor M).Hom (polynomialTensor N) where
  map d := LinearMap.pi fun b => (f.map b.val).comp (LinearMap.proj b)
  comm_sq k d x := by
    change TensorGrade M.toSquareAction d at x
    funext c
    change f.map c.val (tensorSq M.toSquareAction k d x c) =
      tensorSq N.toSquareAction k d (fun b => f.map b.val (x b)) c
    rw [tensorSq_apply, map_sum, tensorSq_apply]
    exact Finset.sum_congr rfl fun b _ => map_tensorBlock f d k b.val c.val (x b)

/-- Restrict the coefficient map to the positive polynomial tensor. -/
def tensorMap (f : M.Hom N) :
    (positivePolynomialTensor M).Hom (positivePolynomialTensor N) where
  map d := ((fullMap f).map d).restrict (by
    intro x hx
    change x (Fin.last d) = 0 at hx
    change f.map d (x (Fin.last d)) = 0
    rw [hx, map_zero])
  comm_sq k d x := Subtype.ext ((fullMap f).comm_sq k d x.val)

/-- The coefficient of the monomial of degree `d - b` transforms by `f` in degree `b`. -/
theorem tensorMap_apply (f : M.Hom N) (d : ℕ) (x : (positivePolynomialTensor M).grade d)
    (b : Fin (d + 1)) :
    ((tensorMap f).map d x).val b = f.map b.val (x.val b) := rfl

/-- Tensoring the identity fixes every element. -/
theorem tensorMap_id (M : UnstableModule) (d : ℕ) (x : (positivePolynomialTensor M).grade d) :
    (tensorMap (M := M) (N := M) ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩).map d x = x := rfl

/-- Tensoring a composite acts by the two tensor maps in succession. -/
theorem tensorMap_precomp (f : M.Hom N) (g : N.Hom P) (d : ℕ)
    (x : (positivePolynomialTensor M).grade d) :
    (tensorMap (BrownGitler.precomp f g)).map d x =
      (tensorMap g).map d ((tensorMap f).map d x) := rfl

end HigherToposTheory.WielandUnstableSquares.TensorResolution
