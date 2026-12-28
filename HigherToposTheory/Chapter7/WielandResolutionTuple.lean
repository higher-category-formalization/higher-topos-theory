module

public import HigherToposTheory.Chapter7.WielandGeneratorDegree
public import HigherToposTheory.Chapter7.WielandTupleHom

/-!
# Positive tuples on the free resolution

In the tower for HTT Warning 7.2.2.31, the generators of the free cover are
indexed by homogeneous elements of the syzygy. Changing the degree formula
only changes the vanishing condition on each coefficient, so generators of
the same degree retain separate coordinates.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Identify the tower's positive tuples with maps out of the corresponding
term of the projective resolution. -/
noncomputable def resolutionTupleEquiv (M : UnstableModule) (s t : ℕ) :
    PositiveTuple (generatorDegree M s t) ≃
      ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single t)) := by
  refine Equiv.trans ?_ (tupleHomEquiv (fun p : Σ k, (syzygy M s).grade k => p.1) t)
  refine Equiv.piCongrRight fun i => Equiv.subtypeEquivRight fun a => ?_
  rw [generatorDegree_apply]

/-- The zero tuple gives a map vanishing on every graded piece. -/
theorem resolutionTupleEquiv_zero (M : UnstableModule) (s t k : ℕ)
    (v : ((projectiveResolution M).P s).grade k) :
    (resolutionTupleEquiv M s t (fun _ => ⟨0, by simp⟩)).map k v = 0 :=
  tupleHomEquiv_zero (fun p : Σ n, (syzygy M s).grade n => p.1) t k v

/-- Evaluation on a generator above the shift recovers its coefficient. -/
theorem resolutionTupleEquiv_gen (M : UnstableModule) (s t : ℕ)
    (a : PositiveTuple (generatorDegree M s t)) (i : Σ k, (syzygy M s).grade k)
    (hi : t < i.1) :
    shiftedPolynomialEquiv t i.1 hi ((resolutionTupleEquiv M s t a).map i.1
      (freeGen (fun p : Σ k, (syzygy M s).grade k => p.1) i)) = (a i).val := by
  let b : PositiveTuple (fun p : Σ k, (syzygy M s).grade k => p.1 - t) :=
    fun p => ⟨(a p).val, fun h => (a p).property ((generatorDegree_apply M s t p).trans h)⟩
  exact (congrArg (shiftedPolynomialEquiv t i.1 hi)
    (tupleHomEquiv_gen (fun p : Σ k, (syzygy M s).grade k => p.1) t b i)).trans
      (shiftCoordinate_eval t i.1 hi (b i))

end HigherToposTheory.WielandTower
