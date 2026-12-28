module

public import HigherToposTheory.Chapter7.WielandPointNatural

/-!
# Classes that come from the base after restriction

In the tower for HTT Warning 7.2.2.31, a class need only agree with a
pullback after restriction to the next stage. This condition is stable
under sums and squares for any pair of pointed maps.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.RestrictedSpan

variable {V W X : SSet.{0}} {v : V _⦋0⦌} {w : W _⦋0⦌} {x : X _⦋0⦌}

/-- After restriction along `q`, the class agrees with a pullback along `π`. -/
def FromBase (π : PMap v x) (q : PMap w v) (n : ℕ) (a : PointH v n) : Prop :=
  ∃ b : PointH x n, pointPullLinear q n a = pointPullLinear q n (pointPullLinear π n b)

variable {π : PMap v x} {q : PMap w v} {n : ℕ} {a b : PointH v n}

theorem FromBase.add (ha : FromBase π q n a) (hb : FromBase π q n b) :
    FromBase π q n (a + b) := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  exact ⟨c + d, by rw [map_add, map_add, map_add, hc, hd]⟩

theorem FromBase.square (ha : FromBase π q n a) (i : ℕ) :
    FromBase π q (n + i) (pointSqLinear v i n a) := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨pointSqLinear x i n c, ?_⟩
  have hπ : pointPullLinear π (n + i) (pointSqLinear x i n c) =
      pointSqLinear v i n (pointPullLinear π n c) := (pointedPullHom π).comm_sq i n c
  have hq (u : PointH v n) : pointPullLinear q (n + i) (pointSqLinear v i n u) =
      pointSqLinear w i n (pointPullLinear q n u) := (pointedPullHom q).comm_sq i n u
  rw [hπ, hq, hq, hc]

end HigherToposTheory.WielandTower.RestrictedSpan
