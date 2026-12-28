module

public import HigherToposTheory.Chapter7.WielandUnaryCriterionInitial
public import HigherToposTheory.Chapter7.WielandUnaryCriterionLimit
public import HigherToposTheory.Chapter7.WielandUnaryCriterionKernel
public import HigherToposTheory.Chapter7.WielandUnaryCriterionNullity
import HigherToposTheory.Chapter7.WielandUnaryCriterionHigher
import HigherToposTheory.Chapter7.WielandSeedKernelChoose

/-!
# A criterion independent of the evaluated seed

Assume unary generation in each positive degree where the input has a
nonzero pointed class. Generation for one evaluated seed then implies
generation for every evaluated seed. If only degree zero can contribute,
the criterion needs no hypothesis about unary operations.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UnaryCriterion

open SeedKernel

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- Generation depends only on the graded groups under supported unary generation. -/
theorem generated_iff (E : Evaluated x) (hu : SupportedUnary x) :
    E.Generated ↔ Concentrated x :=
  E.kernel_iff.symm.trans (kernel_iff E hu)

/-- One evaluated seed generates exactly when all evaluated seeds generate. -/
theorem exists_iff_all (hu : SupportedUnary x) :
    (∃ E : Evaluated x, E.Generated) ↔ ∀ E : Evaluated x, E.Generated := by
  constructor
  · rintro ⟨E, h⟩ F
    exact (generated_iff F hu).mpr ((generated_iff E hu).mp h)
  · intro h
    obtain ⟨E⟩ := exists_evaluated x
    exact ⟨E, h E⟩

/-- For inputs with no pointed cohomology above degree one, the criterion
requires no unary generation hypothesis. -/
theorem low_iff (E : Evaluated x) (ho : ∀ k : ℕ, 2 ≤ k → Subsingleton (PointH x k)) :
    E.R.Kernel ↔ Concentrated x := by
  apply kernel_iff E
  apply of_above
  intro d hd h
  exact (not_nontrivial_iff_subsingleton.mpr (ho d hd) h).elim

/-- With no positive pointed cohomology, the kernel test reduces to the rank
in degree zero. The vertex set need not be finite. -/
theorem zero_iff (E : Evaluated x) (ho : ∀ k : ℕ, 0 < k → Subsingleton (PointH x k)) :
    E.R.Kernel ↔ Module.rank (ZMod 2) (PointH x 0) ≤ 1 := by
  have hu : SupportedUnary x := by
    intro d hd h
    exact (not_nontrivial_iff_subsingleton.mpr (ho d hd) h).elim
  rw [kernel_iff E hu]
  refine ⟨fun h => h.2 0, fun h => ⟨⟨0, fun k hk => ho k (Nat.pos_of_ne_zero hk)⟩, ?_⟩⟩
  rintro (_ | k)
  · exact h
  · let := ho (k + 1) (Nat.succ_pos k)
    simp

end HigherToposTheory.WielandTower.UnaryCriterion
