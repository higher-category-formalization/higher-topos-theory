module

public import HigherToposTheory.Chapter7.WielandTensorMap
public import Mathlib.Algebra.Exact.Basic

/-!
# Exactness of the positive polynomial tensor

In total degree `d`, the coordinate of degree `b` in the unstable module is
the coefficient of the monomial of degree `d - b`. To lift a positive tensor,
choose preimages coefficient by coefficient and project away the constant
summand. This works even when the map has a nontrivial kernel in degree `d`.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

variable {M N P : UnstableModule}

private theorem positive_eq_iff {d : ℕ} {x y : positiveTensorGrade M.toSquareAction d} :
    x = y ↔ ∀ b, x.val b = y.val b :=
  ⟨fun h b => congrFun (congrArg Subtype.val h) b, fun h => Subtype.ext (funext h)⟩

private theorem mem_range_tensorMap_iff (f : M.Hom N) (d : ℕ)
    (y : (positivePolynomialTensor N).grade d) :
    y ∈ Set.range ((tensorMap f).map d) ↔ ∀ b : Fin (d + 1), y.val b ∈ Set.range (f.map b.val) := by
  constructor
  · rintro ⟨x, rfl⟩ b
    exact ⟨x.val b, (tensorMap_apply f d x b).symm⟩
  · intro h
    choose x hx using h
    refine ⟨(positiveTensorProjection M.toSquareAction).map d x, ?_⟩
    apply positive_eq_iff.mpr
    intro b
    refine (tensorMap_apply f d _ b).trans ?_
    change f.map b.val (if b = Fin.last d then 0 else x b) = y.val b
    split
    · subst b
      rw [map_zero]
      exact ((mem_positiveTensorGrade N.toSquareAction d _).mp y.property).symm
    · exact hx b

/-- Tensoring with the positive polynomial module preserves degreewise injections. -/
theorem tensorMap_injective (i : M.Hom N) (hi : ∀ k, Function.Injective (i.map k)) (d : ℕ) :
    Function.Injective ((tensorMap i).map d) := by
  intro x y h
  apply positive_eq_iff.mpr
  intro b
  apply hi b.val
  rw [← tensorMap_apply, ← tensorMap_apply, h]

/-- Tensoring with the positive polynomial module preserves degreewise surjections. -/
theorem tensorMap_surjective (p : N.Hom P) (hp : ∀ k, Function.Surjective (p.map k)) (d : ℕ) :
    Function.Surjective ((tensorMap p).map d) := by
  intro y
  exact (mem_range_tensorMap_iff p d y).mpr fun b => hp b.val _

/-- Tensoring with the positive polynomial module preserves exactness in each degree. -/
theorem tensorMap_exact (i : M.Hom N) (p : N.Hom P)
    (h : ∀ k, Function.Exact (i.map k) (p.map k)) (d : ℕ) :
    Function.Exact ((tensorMap i).map d) ((tensorMap p).map d) := by
  intro y
  refine positive_eq_iff.trans (Iff.trans ?_ (mem_range_tensorMap_iff i d y).symm)
  apply forall_congr'
  intro b
  exact (tensorMap_apply p d y b).symm ▸ h b.val (y.val b)

end HigherToposTheory.WielandUnstableSquares.TensorResolution
