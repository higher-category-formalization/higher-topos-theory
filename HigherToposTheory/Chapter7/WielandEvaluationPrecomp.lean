module

public import HigherToposTheory.Chapter7.WielandConsecutiveKernels
public import HigherToposTheory.Chapter7.WielandPointEvaluation

/-!
# Precomposition of pointed evaluations

For HTT Warning 7.2.2.31, the evaluation pulled back along one differential
vanishes on the columns of the next. Only the square action on the pointed
target is needed here.
-/

@[expose] public noncomputable section

open SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} {ι κ : Type} {x : X _⦋0⦌} {d : ι → ℕ} {e : κ → ℕ} {t : ℕ}

/-- Evaluate free operations after applying a map of free unstable modules. -/
def evalPrecomp (L : (freeOn e).Hom (freeOn d)) (A : PointEvaluation x d t) :
    PointEvaluation x e t where
  map k := (A.map k).comp (L.map k)
  comm_sq i k v := by simp only [LinearMap.comp_apply, L.comm_sq, A.comm_sq]

theorem evalPrecomp_apply (L : (freeOn e).Hom (freeOn d)) (A : PointEvaluation x d t)
    (k : ℕ) (v : (freeOn e).grade k) :
    (evalPrecomp L A).map k v = A.map k (L.map k v) := rfl

/-- The next kernel vectors evaluate to zero after precomposition by the differential. -/
theorem evalPrecomp_boundary (M : UnstableModule) (s : ℕ) {X : SSet.{0}} {x : X _⦋0⦌} {t : ℕ}
    (A : PointEvaluation x (coverDegrees M s) t) (i : Σ k, (syzygy M (s + 2)).grade k) :
    (evalPrecomp ((projectiveResolution M).d s) A).map i.1 (kernelVectors M (s + 1) i) = 0 :=
  (congrArg (A.map i.1) (kernelVectors_boundary M s i)).trans (map_zero _)

end HigherToposTheory.WielandTower
