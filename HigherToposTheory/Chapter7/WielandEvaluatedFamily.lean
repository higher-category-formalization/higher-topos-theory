module

public import HigherToposTheory.Chapter7.WielandEvaluationPrecomp

/-!
# Pointed evaluation of a family of operations

For HTT Warning 7.2.2.31, the product map realizing one differential supplies
the pointed input for the next differential. Its generator values are obtained
by precomposing the original evaluation.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} {ι κ : Type}

/-- Read the lifted family on a pointed input by evaluating each coordinate. -/
theorem readsPoint_gemLift (x : X _⦋0⦌) (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
    (p : X ⟶ gem (fun i => d i - t)) (hp : p.app _ x = gemPoint _)
    (A : PointEvaluation x d t) (L : (freeOn e).Hom (freeOn d))
    (q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t))
    (hq : ∀ j, RealizesAt x d t p hp A (e j) (L.map (e j) (freeGen e j)) (q j))
    (hpoint : (p ≫ gemLift (fun j => e j - t) q).app _ x = gemPoint _) :
    ReadsPoint x e t (p ≫ gemLift (fun j => e j - t) q) hpoint (evalPrecomp L A) := by
  exact fun j hj => (hq j).value hj

/-- At the identity input the lifted family itself reads the precomposed evaluation. -/
theorem readsPoint_first (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
    (A : PointEvaluation (gemPoint (fun i => d i - t)) d t)
    (L : (freeOn e).Hom (freeOn d))
    (q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t))
    (hq : ∀ j, RealizesAt (gemPoint (fun i => d i - t)) d t (𝟙 _) rfl A
      (e j) (L.map (e j) (freeGen e j)) (q j))
    (hpoint : (gemLift (fun j => e j - t) q).app _ (gemPoint (fun i => d i - t)) = gemPoint _) :
    ReadsPoint (gemPoint (fun i => d i - t)) e t (gemLift (fun j => e j - t) q)
      hpoint (evalPrecomp L A) :=
  readsPoint_gemLift _ d e t (𝟙 _) rfl A L q hq hpoint

end HigherToposTheory.WielandTower
