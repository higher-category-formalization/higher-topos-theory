module

public import HigherToposTheory.Chapter7.WielandMixList
public import HigherToposTheory.Chapter7.WielandCochainPath
import HigherToposTheory.Chapter7.WielandCyclicSquare
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Relative vanishing of mixed cup corrections

The mixed primitive vanishes on any subcomplex where its first input vanishes.
For a finite list of pairs, pointedness of the inner squares gives this
vanishing for every summand of the correction.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {p q k N : ℕ}

/-- The mixed primitive restricts to zero wherever the first cocycle does. -/
theorem mixPrimitive_zero (A : X.Subcomplex) (h : p + q = N + 1 + k)
    (a : X ⟶ EM p) (b : X ⟶ EM q) (ha : A.ι ≫ a = emZero p) :
    A.ι ≫ mixPrimitive h a b = coZero N := by
  change mixPrimitive h (A.ι ≫ a) (A.ι ≫ b) = _
  rw [ha]
  ext m x
  apply Subtype.ext
  exact cupKFun_zero_left (p := p) (q := q) (k := k + 1) (N := N) (by omega) _

/-- All mixed corrections vanish on a subcomplex where the input cocycle is zero. -/
theorem mixCorrections_zero {n : ℕ} (A : X.Subcomplex) (f : X ⟶ EM n)
    (L : List (MixPair n N)) (hf : A.ι ≫ f = emZero n)
    {m : SimplexCategoryᵒᵖ} (x : A.toSSet.obj m) :
    ((mixCorrections f L).app m (A.ι.app m x)).1 = 0 := by
  rw [mixCorrections, mixCochainSum_app, List.map_map]
  apply List.sum_eq_zero
  intro _ hy
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
  have hi : A.ι ≫ f ≫ steenrodSq u.i n = emZero (n + u.i) := by
    rw [← Category.assoc, hf, emZero, SSet.const_comp, steenrodSq_point]
    rfl
  change ((A.ι ≫ mixPairCorrection f u).app m x).1 = 0
  rw [mixPairCorrection, mixPrimitive_zero A _ _ _ hi]
  rfl

end HigherToposTheory.WielandTower
