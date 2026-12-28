module

public import HigherToposTheory.Chapter7.WielandLiftData

/-!
# A compatible successor in the Wieland tower

The prescribed lower differential controls the restriction along the
connecting map. The realized lift controls the entire mapping fiber,
so the same successor admits another link.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftedStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- A realization and unit descent for the same upper representative.
Indexing by the four degree families lets us use resolution products
without transporting the maps or the basepoint witnesses separately. -/
inductive RealizedPair {ι : Type} (d : ι → ℕ) (N : UnstableModule) (u : ℕ)
    {X : SSet.{0}} (x : X _⦋0⦌) :
    {D : ι → ℕ} → {E : (Σ k, N.grade k) → ℕ} →
    {D' : ι → ℕ} → {E' : (Σ k, N.grade k) → ℕ} →
    (f : X ⟶ gem D) → f.app _ x = gemPoint _ →
    (gem D ⟶ gem E) → (gem D' ⟶ gem E') → Prop where
  | mk {f : X ⟶ gem (fun i => d i - u)} {hf : f.app _ x = gemPoint _}
      {g : gem (fun i => d i - u) ⟶ gem (fun i : Σ k, N.grade k => i.1 - u)}
      {r : gem (fun i => d i - (u + 1)) ⟶ gem (fun i : Σ k, N.grade k => i.1 - (u + 1))}
      {G : N.Hom (shiftedModule (pointedSquares (fiberPoint f x _ hf)) (u + 1)
        (pointedSquares_adem _))}
      (H : Realized f x _ hf N u g G)
      (hd : ∀ i : Σ k, N.grade k, UnitDescent d u i.1 (g ≫ gemProjection _ i) (r ≫ gemProjection _ i)) :
      RealizedPair d N u x f hf g r
end HigherToposTheory.WielandTower.LiftedStage
