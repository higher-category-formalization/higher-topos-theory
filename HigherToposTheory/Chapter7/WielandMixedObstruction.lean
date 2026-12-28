module

public import HigherToposTheory.Chapter7.WielandMixedTest
import HigherToposTheory.Chapter7.WielandMixedEvaluate
import HigherToposTheory.Chapter7.WielandMixedWeight
import HigherToposTheory.Chapter7.WielandOneAlternative
import HigherToposTheory.Chapter7.WielandOnePower
import HigherToposTheory.Chapter7.WielandPointOperation

/-!
# Mixed coefficients of a primitive class

For HTT Warning 7.2.2.31, each mixed simplex sees the full cup power on the
sum of its two coordinates. Either projection alone has a zero edge.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2) 1
local notation "P" => (EM 1 ⊗ EM 1)

/-- An odd mixed coefficient obstructs primitivity of the nonzero class. -/
theorem MixedTest.primitive_zero {k p : ℕ} (T : MixedTest k p)
    (hp : 0 < p) (hk : p < k) (ho : (k.choose p : ZMod 2) = 1)
    (a : PointH z k) (ha : UnaryPrimitive a) : a = 0 := by
  obtain ⟨f, hf, _, he⟩ := one_power k (hp.trans hk)
  rcases one_alternative f hf he a with h | rfl
  · exact h
  let x : P _⦋0⦌ := (z, z)
  let u : P ⟶ EM 1 := fst _ _
  let v : P ⟶ EM 1 := snd _ _
  have hu : u.app _ x = z := rfl
  have hv : v.app _ x = z := rfl
  change pointPullLinear (RelativeMorphism.ofSimplex₀ (emAdd u v) x _ (emAdd_point hu hv)) k
      (pointRep z f hf) =
    pointPullLinear (RelativeMorphism.ofSimplex₀ u x _ hu) k (pointRep z f hf) +
      pointPullLinear (RelativeMorphism.ofSimplex₀ v x _ hv) k (pointRep z f hf) at ha
  rw [pull_pointRep, pull_pointRep, pull_pointRep] at ha
  have hh := congrArg T.read ha
  rw [map_add, T.evaluate, T.evaluate, T.evaluate] at hh
  let I := {s : Finset (Fin k) // s.card = p}
  have hw (s : I) := mixed_weight hp hk s.val s.property (T.left s) (T.right s)
    (T.left_edge s) (T.right_edge s)
  have hs : (∑ _ : I, (1 : ZMod 2)) = 0 := by
    calc
      _ = ∑ s : I, ((emAdd u v ≫ f).app _ (T.left s, T.right s)).1.1 (𝟙 _) :=
        Finset.sum_congr rfl fun s _ => (one_mixed_evaluate f he _ _ (hw s).2.2).symm
      _ = _ := by
        rw [hh]
        change (∑ s : I, (f.app _ (T.left s)).1.1 (𝟙 _)) +
          (∑ s : I, (f.app _ (T.right s)).1.1 (𝟙 _)) = 0
        rw [Finset.sum_eq_zero (fun s _ => one_mixed_zero f (T.left s) (hw s).1),
          Finset.sum_eq_zero (fun s _ => one_mixed_zero f (T.right s) (hw s).2.1), add_zero]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, I, mixed_card, ho] at hs
  exact (one_ne_zero hs).elim

end HigherToposTheory.WielandTower
