module

public import HigherToposTheory.Chapter7.WielandBasisBase
import HigherToposTheory.Chapter7.WielandBasisMove
import HigherToposTheory.Chapter7.WielandBasisSum
import HigherToposTheory.Chapter7.WielandBasisWord

/-!
# Vertices of the normalized permutation complex
-/

public section
open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.ShuffleLift
open ShuffleBasis Exchange

/-- Every vertex is a translate of the unique degree-zero shuffle. -/
theorem point (g : Exchange.S) :
    gen (fun _ : Fin 1 => g) = image 0 0 ≫ (N (L g)).f 0 := by
  rw [image_sum, Finset.powersetCard_zero, Finset.sum_singleton, ← gen_move]
  apply congrArg gen
  funext i
  rw [Subsingleton.elim i 0, move, word_zero, mul_one]

end HigherToposTheory.WielandTower.ShuffleLift
