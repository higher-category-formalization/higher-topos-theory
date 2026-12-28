module

public import HigherToposTheory.Chapter7.WielandAWFaces
import HigherToposTheory.Chapter7.WielandAWLeft
import HigherToposTheory.Chapter7.WielandAWRight
import HigherToposTheory.Chapter7.WielandAWSeam
import HigherToposTheory.Chapter7.WielandAWSplit

/-!
# The integral Alexander–Whitney differential

The connecting operation used in the first-square Cartan formula needs
the signed coboundary before reduction modulo two.
-/

open CategoryTheory
open scoped Simplicial
open HigherToposTheory.SimplicialSteenrod HigherToposTheory.SimplicialEilenbergMacLane

namespace HigherToposTheory.WielandTower

/-- The graded Leibniz rule on integral cochains of a simplex. Splitting the
cofaces at vertex `p` leaves two incomplete sums. The missing terms evaluate
on the same faces and cancel with opposite signs. -/
public theorem aw_differential {p q : ℕ} {m : SimplexCategory}
    (a : (⦋p⦌ ⟶ m) → ℤ) (b : (⦋q⦌ ⟶ m) → ℤ) (β : ⦋p + q + 1⦌ ⟶ m) :
    cobdry (fun α => a (frontFace p q ≫ α) * b (backFace p q ≫ α)) β =
      cobdry a (awFront p q ≫ β) * b (awBack p q ≫ β) +
        (-1 : ℤ) ^ p * (a (frontFace p (q + 1) ≫ β) * cobdry b (backFace p (q + 1) ≫ β)) := by
  unfold cobdry
  rw [aw_split p q]
  simpa only [← Category.assoc, awLeft_front, awLeft_back, awRight_front, awRight_back,
    awSeam_front, awSeam_back] using
    aw_seam_sum p q (fun i => a (SimplexCategory.δ i ≫ awFront p q ≫ β))
      (fun j => b (SimplexCategory.δ j ≫ backFace p (q + 1) ≫ β))

end HigherToposTheory.WielandTower
