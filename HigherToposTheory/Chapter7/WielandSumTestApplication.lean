module

public import HigherToposTheory.Chapter7.WielandSumTestSum
public import HigherToposTheory.Chapter7.WielandSumTestLift
public import HigherToposTheory.Chapter7.WielandSumTestInput
public import HigherToposTheory.Chapter7.WielandSumTestValue
public import HigherToposTheory.Chapter7.WielandSumTestCross

/-!
# The cross-product test for the initial comparison

For HTT Warning 7.2.2.31, the unshifted kernel condition forces an identity
on products pulled back by any two pointed maps into the input.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.SumTest

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel JointTower StartTower SeedCup GEMBasis

variable {X Z : SSet.{0}} {x : X _⦋0⦌} {z : Z _⦋0⦌} {E : Evaluated z}

local notation "d" => coverDegrees (input z 0) 0
local notation "w" => fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point

/-- One pointed map to the fiber realizes the sum on every section class. -/
theorem test_sum (D : Split E) (f g : PMap x z) :
    ∃ t : PMap x w, ∀ k (a : PointH z k),
      pointPullLinear t k (D.value k a) = pointPullLinear f k a + pointPullLinear g k a := by
  let p := f.comp E.R.j (SSet.comp_const _ _)
  let q := g.comp E.R.j (SSet.comp_const _ _)
  obtain ⟨r, hr⟩ := exists_sum d p q
  obtain ⟨t, ht⟩ := lift_sum E p q r hr (input_null E f) (input_null E g)
  refine ⟨t, fun k a => ?_⟩
  refine (lift_value D t r ht k a).trans ((hr ⟨k, fun _ => a⟩).trans ?_)
  exact congrArg₂ (· + ·) (input_value E f k a) (input_value E g k a)

/-- The cross terms agree on any common pointed test space. -/
theorem cross_terms (E : Evaluated z) (hk : E.R.Kernel) (f g : PMap x z)
    {p q : ℕ} (a : PointH z p) (b : PointH z q) :
    product (pointPullLinear f p a) (pointPullLinear g q b) =
      product (pointPullLinear g p a) (pointPullLinear f q b) := by
  obtain ⟨D⟩ := exists_split E
  obtain ⟨t, ht⟩ := test_sum D f g
  exact cross D hk f g t ht a b

/-- The first pointed projection of the square of the input. -/
@[expose] noncomputable def left (z : Z _⦋0⦌) : PMap (X := Z ⊗ Z) ⟨z, z⟩ z :=
  RelativeMorphism.ofSimplex₀ (fst Z Z) _ _ rfl

/-- The second pointed projection of the square of the input. -/
@[expose] noncomputable def right (z : Z _⦋0⦌) : PMap (X := Z ⊗ Z) ⟨z, z⟩ z :=
  RelativeMorphism.ofSimplex₀ (snd Z Z) _ _ rfl

/-- Swapping the factors preserves each external product under the kernel condition. -/
theorem external (E : Evaluated z) (hk : E.R.Kernel)
    {p q : ℕ} (a : PointH z p) (b : PointH z q) :
    product (pointPullLinear (left z) p a) (pointPullLinear (right z) q b) =
      product (pointPullLinear (right z) p a) (pointPullLinear (left z) q b) :=
  cross_terms E hk _ _ a b

end HigherToposTheory.WielandTower.SumTest
