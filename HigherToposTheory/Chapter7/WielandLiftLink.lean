module

public import HigherToposTheory.Chapter7.WielandLiftUnit
public import HigherToposTheory.Chapter7.WielandLiftRead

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
      (hd : ∀ i : Σ k, N.grade k,
        UnitDescent d u i.1 (g ≫ gemProjection _ i) (r ≫ gemProjection _ i)) :
      RealizedPair d N u x f hf g r

private theorem RealizedPair.attachment (M : UnstableModule) (s t : ℕ)
    {ι : Type} {d D D' : ι → ℕ}
    {E E' : (Σ k, (syzygy M (s + 2)).grade k) → ℕ}
    {X : SSet.{0}} {x : X _⦋0⦌} {f : X ⟶ gem D} {hf : f.app _ x = gemPoint _}
    {g : gem D ⟶ gem E} {r : gem D' ⟶ gem E'}
    (H : RealizedPair d (syzygy M (s + 2)) (s + t) x f hf g r)
    (hr : r.app _ (gemPoint _) = gemPoint _) (hdeg : D' = fun i => D i - 1) :
    ∃ q : fiberOf f (gemPoint _) (pathStart _) (pathEnd _) ⟶ gem E',
      ∃ hq : q.app _ (fiberPoint f x _ hf) = gemPoint _,
        StageReads M s t (fiberPoint f x _ hf) q hq ∧
        RelCylinder (.ofSimplex (gemPoint _))
          ((shiftLoopUnit D D' hdeg ≫ loopInclusion f x _ hf) ≫ q) r := by
  cases H with
  | mk h hd =>
    obtain ⟨q, hq, reads, cmp⟩ := Realized.unit d _ _ _ h _ hr hd
    exact ⟨q, hq, .mk reads, cmp⟩

variable {M : UnstableModule} {t s : ℕ} (A : GeometricStage M t s)
    {g : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t))}
    {r : gem (generatorDegree M (s + 1) (s + t + 1)) ⟶
      gem (generatorDegree M (s + 2) (s + t + 1))}
    (hr : MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t + 1)
      (kernelVectors M (s + 1)) r)
    (H : RealizedPair (coverDegrees M (s + 1)) (syzygy M (s + 2)) (s + t) A.x A.f A.point g r)

include hr H

/-- The realized attachment on the canonical mapping fiber is compatible on
the entire successor and compares to the given lower matrix along the unit. -/
theorem exists_compatible_link :
    ∃ B : GeometricStage M t (s + 1), Nonempty (StageLink A B) ∧
      StageCompatible M (s + 1) t B.x B.f B.point := by
  let v := fiberPoint A.f A.x _ A.point
  let e := canonicalFiberStep A.f A.x _ A.point
  suffices ∃ q : fiberOf A.f (gemPoint _) (pathStart _) (pathEnd _) ⟶
      gem (generatorDegree M (s + 2) (s + 1 + t)),
      ∃ hq : q.app _ v = gemPoint _, StageReads M s t v q hq ∧
        ∃ r' : gem (generatorDegree M (s + 1) (s + 1 + t)) ⟶
          gem (generatorDegree M (s + 2) (s + 1 + t)),
          MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + 1 + t)
            (kernelVectors M (s + 1)) r' ∧
          RelCylinder (.ofSimplex (gemPoint _)) (geometricConnecting M s t e ≫ q) r' by
    obtain ⟨q, hq, reads, cmp⟩ := this
    exact ⟨⟨_, v, q, hq⟩, ⟨⟨_, e, cmp⟩⟩, Reads.stage M s t v q hq reads⟩
  -- Reindex the two products and the loop unit together so that r itself is the witness.
  unfold geometricConnecting
  generalize_proofs hdeg
  revert hdeg
  rw [Nat.succ_add s t]
  intro hdeg
  obtain ⟨q, hq, reads, cmp⟩ := H.attachment M s t hr.point hdeg
  refine ⟨q, hq, reads, r, hr, ?_⟩
  simpa only [e, FiberStep.connectMap, canonicalFiberStep, Iso.refl_inv, Category.comp_id] using cmp

/-- The same compatible successor admits a further geometric link. -/
theorem exists_two_links :
    ∃ B : GeometricStage M t (s + 1), Nonempty (StageLink A B) ∧
      StageCompatible M (s + 1) t B.x B.f B.point ∧
      ∃ C : GeometricStage M t (s + 2), Nonempty (StageLink B C) := by
  obtain ⟨B, link, compatible⟩ := exists_compatible_link A hr H
  exact ⟨B, link, compatible, B.exists_link_of_compatible compatible⟩

end HigherToposTheory.WielandTower.LiftedStage
