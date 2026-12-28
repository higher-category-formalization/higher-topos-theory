module

public import HigherToposTheory.Chapter7.WielandGeometricConnecting
public import HigherToposTheory.Chapter7.WielandMatrixDifferential
public import HigherToposTheory.Chapter7.WielandUnitDescentStep

/-!
# Attaching the next resolution stage

The lower representative of the differential compares with the attachment
on the whole shifted product, relative to its basepoint.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- Coordinate descent with the degree presentations carried by the two maps. -/
inductive UnitDescentPair {ι κ : Type} (d : ι → ℕ) (e : κ → ℕ) (t : ℕ) :
    {D : ι → ℕ} → {F : κ → ℕ} → {D' : ι → ℕ} → {F' : κ → ℕ} →
      (gem D ⟶ gem F) → (gem D' ⟶ gem F') → Prop where
  | mk {g : gem (fun i => d i - t) ⟶ gem (fun j => e j - t)}
      {r : gem (fun i => d i - (t + 1)) ⟶ gem (fun j => e j - (t + 1))}
      (hd : ∀ j, UnitDescent d t (e j) (g ≫ gemProjection _ j) (r ≫ gemProjection _ j)) :
      UnitDescentPair d e t g r

/-- Extend a pair presented on arbitrary degree families along the specified loop unit. -/
theorem UnitDescentPair.exists_attachment {ι κ : Type} {d : ι → ℕ} {e : κ → ℕ} {t : ℕ}
    {D D' : ι → ℕ} {F F' : κ → ℕ} {g : gem D ⟶ gem F} {r : gem D' ⟶ gem F'}
    (hd : UnitDescentPair d e t g r) (hdeg : D' = fun i => D i - 1)
    {X V : SSet.{0}} {p : V ⟶ X} {x : X _⦋0⦌} {v : V _⦋0⦌}
    {f : X ⟶ gem D} (E : FiberStep p f x v (gemPoint _))
    (hg : g.app _ (gemPoint _) = gemPoint _) (hr : r.app _ (gemPoint _) = gemPoint _)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint _))) :
    ∃ a : V ⟶ gem F', a.app _ v = gemPoint _ ∧
      RelCylinder (.ofSimplex (gemPoint D')) ((shiftLoopUnit D D' hdeg ≫ E.connectMap) ≫ a) r := by
  cases hd with
  | mk hcoord => exact exists_unit_step d e t E _ _ hg hr h hcoord

/-- Coordinate descent and a pointed null composite give a pointed attachment
whose restriction along the geometric connecting map realizes the next differential. -/
theorem exists_resolution_unit_step (M : UnstableModule) (s t : ℕ)
    {X V : SSet.{0}} {p : V ⟶ X} {x : X _⦋0⦌} {v : V _⦋0⦌}
    {f : X ⟶ gem (generatorDegree M (s + 1) (s + t))}
    (E : FiberStep p f x v (gemPoint _))
    {g : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t))}
    {r : gem (generatorDegree M (s + 1) (s + t + 1)) ⟶
      gem (generatorDegree M (s + 2) (s + t + 1))}
    (hg : g.app _ (gemPoint _) = gemPoint _)
    (hr : MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t + 1)
      (kernelVectors M (s + 1)) r)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint _)))
    (hd : UnitDescentPair (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t) g r) :
    ∃ a : V ⟶ gem (generatorDegree M (s + 2) (s + 1 + t)), a.app _ v = gemPoint _ ∧
      ∃ r' : gem (generatorDegree M (s + 1) (s + 1 + t)) ⟶
          gem (generatorDegree M (s + 2) (s + 1 + t)),
        MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + 1 + t)
          (kernelVectors M (s + 1)) r' ∧
        RelCylinder (.ofSimplex (gemPoint _)) (geometricConnecting M s t E ≫ a) r' := by
  -- Reindex the loop unit and both products together, retaining the same lower map.
  unfold geometricConnecting
  generalize_proofs hdeg
  revert hdeg
  rw [Nat.succ_add s t]
  intro hdeg
  obtain ⟨a, ha, hc⟩ := hd.exists_attachment hdeg E hg hr.point h
  exact ⟨a, ha, r, hr, hc⟩

end HigherToposTheory.WielandTower
