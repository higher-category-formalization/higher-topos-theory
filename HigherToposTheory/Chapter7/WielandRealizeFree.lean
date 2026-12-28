module

public import HigherToposTheory.Chapter7.WielandCyclicLoopSquare
public import HigherToposTheory.Chapter7.WielandFreeInduction
public import HigherToposTheory.Chapter7.WielandOperationLoops
public import HigherToposTheory.Chapter7.WielandReadLoop
public import HigherToposTheory.Chapter7.WielandReadOperation
public import HigherToposTheory.Chapter7.WielandRealizeAdd
public import HigherToposTheory.Chapter7.WielandRealizeGenerator
public import HigherToposTheory.Chapter7.WielandRealizeSquare
public import HigherToposTheory.Chapter7.WielandRealizeZero

/-!
# Geometric realization of maps of free unstable modules

Induct on each homogeneous vector before taking the product. No finiteness
assumption on the set of generators or uniform bound on the number of
operations is needed. The loop action uses the same realizing map.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {ι κ : Type} (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)

/-- Every homogeneous vector is realized on coefficients and pointed loops. -/
theorem realizes_free : ∀ k (v : (freeOn d).grade k), ∃ q, Realizes d t k v q := by
  refine freeOn_induction d (fun k v => ∃ q, Realizes d t k v q)
    (fun k => ⟨_, realizes_zero d t k⟩) ?_ ?_ (fun i => ⟨_, realizes_gen d t i⟩)
  · rintro k x y ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.add hg⟩
  · rintro i k x ⟨q, hq⟩
    exact hq.sq i

/-- Assemble independently chosen coordinates into one pointed map. -/
theorem realizes_matrix (v : ∀ j, (freeOn d).grade (e j))
    {D : ι → ℕ} {E : κ → ℕ} (hD : D = fun i => d i - t) (hE : E = fun j => e j - t) :
    ∃ q : gem D ⟶ gem E, MatrixAction d e t v q := by
  subst D E
  choose q hq using fun j => realizes_free d t (e j) (v j)
  refine ⟨gemLift _ q, realizes_gemLift_point d e t v q hq, readsOn_gemLift d e t v q hq, ?_⟩
  intro a b c ha hc
  rw [pushClass_loopMap_cyclicLoopClass d e t v q hq _ a,
    loopValue_eq_of_readsOn d e t v a b c ha hc]

/-- Contravariant realization on the generator images of an unstable module map. -/
theorem realizes_free_map (L : (freeOn e).Hom (freeOn d)) :
    ∃ q : gem (fun i => d i - t) ⟶ gem (fun j => e j - t),
      MatrixAction d e t (fun j => L.map (e j) (freeGen e j)) q :=
  realizes_matrix d e t _ rfl rfl

end HigherToposTheory.WielandTower
