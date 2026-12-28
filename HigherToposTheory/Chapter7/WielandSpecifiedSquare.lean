module

public import HigherToposTheory.Chapter7.WielandCyclicLoopSquare
public import HigherToposTheory.Chapter7.WielandValueSquare
import all HigherToposTheory.Chapter7.WielandRealizeSquare

/-!
# Realizing a square by the specified composite

For the simultaneous realization in HTT Warning 7.2.2.31, the cyclic tests
and the pointed cohomology test must use the same map. At or above the
shift we can keep the simplicial square, including the change of degree.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod
  SimplicialEilenbergMacLane SimplicialSteenrod

/-- The specified square realizes both the cyclic coefficients and their loops. -/
theorem Realizes.sq_map {ι : Type} {d : ι → ℕ} {t k : ℕ} {v : (freeOn d).grade k}
    {q : gem (fun j => d j - t) ⟶ EM (k - t)} (h : Realizes d t k v q)
    (i : ℕ) (hk : t ≤ k) (he : k - t + i = k + i - t) :
    Realizes d t (k + i) ((freeOn d).sq i k v)
      (q ≫ steenrodSq i (k - t) ≫ eqToHom (congrArg EM he)) := by
  refine ⟨?_, fun a => ?_, fun a => ?_⟩
  · generalize k + i - t = m at he ⊢
    subst m
    rw [eqToHom_refl, Category.comp_id]
    change (steenrodSq i (k - t)).app _ (q.app _ (gemPoint _)) = _
    rw [h.point, steenrodSq_point]
  · rw [opValue_sq]
    generalize k + i - t = m at he ⊢
    subst m
    rw [eqToHom_refl, Category.comp_id, ← Category.assoc, evalAlt_steenrodSq, h.coeff]
  · let b := loopValue d t (k + i) ((freeOn d).sq i k v) a
    let b' : {z : ZMod 2 // k - t + i - 1 = 0 → z = 0} :=
      ⟨b.val, fun e => b.property (by rw [Nat.sub_add_comm hk]; exact e)⟩
    rw [← cyclicLoopCoordinate_eqToHom he b' b rfl, ← Category.assoc, ← Category.assoc]
    apply RelCylinder.postcomp
    exact composeCylinders ((h.loops a).postcomp _)
      (cyclicLoopCoordinate_steenrodSq i (k - t) _ b' (loopValue_sq d t k i v a))

end HigherToposTheory.WielandTower
