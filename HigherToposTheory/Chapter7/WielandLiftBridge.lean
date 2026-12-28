module

public import HigherToposTheory.Chapter7.WielandLiftData

/-!
# From corrected coordinates to a realized lift

For the tower in HTT Warning 7.2.2.31, a visible grade has upper degree
one more than its shifted degree. The correction and the product projection
therefore specify the same relative action after transport.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftedStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open AdditiveAttachment SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (M : UnstableModule) (u : ℕ)
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "D" => (fun i : Σ k, M.grade k => Sigma.fst i - u)
local notation "B" => shiftedModule (pointedSquares v) (u + 1) (pointedSquares_adem v)

private theorem transport_action {m n : ℕ} (e : m = n + 1) (d : n = m - 1)
    (a : Y ⟶ EM m) (b : F ⟶ EM n)
    (h : RelativeAction f x y hf (n + 1) (a ≫ eqToHom (congrArg EM e)) b) :
    RelativeAction f x y hf m a (b ≫ eqToHom (congrArg EM d)) := by
  subst m
  simp only [eqToHom_refl, Category.comp_id] at h ⊢
  exact @h

/-- A corrected family realizing the classes of a single module map supplies
a lift whenever its visible upper maps agree with the prescribed projections.
At the cutoff the lower representative still has degree zero. -/
theorem Realized.of_corrected (g : Y ⟶ gem D) (G : M.Hom B)
    (p : ∀ k, M.grade k → (Y ⟶ EM (k - (u + 1) + 1)))
    (hp : ∀ k (a : M.grade k) (_ : u + 1 ≤ k),
      p k a = (g ≫ gemProjection D ⟨k, a⟩) ≫
        eqToHom (congrArg EM (show k - u = k - (u + 1) + 1 by omega)))
    (H : ∀ k a, ∀ e : u + 1 ≤ k, ∃ b : F ⟶ EM (k - (u + 1)),
      ∃ hb : Corrected f x y hf (p k a) b,
        RelativeAction f x y hf (k - (u + 1) + 1) (p k a) b ∧
        pointRep v b hb.1 = G.map k a e) :
    Realized f x y hf M u g G := by
  intro k a e
  obtain ⟨b, hb, hact, hclass⟩ := H k a e
  refine ⟨b, hb.1, ?_, hclass⟩
  rw [hp k a e] at hact
  exact transport_action f x y hf (by omega) (Nat.sub_sub k u 1).symm _ b hact

end HigherToposTheory.WielandTower.LiftedStage
