module

import all Examples.WielandStageCoordinates
import HigherToposTheory.Chapter7.WielandActualApplication
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
A constant attachment admits a pointed non-null upper differential. On its
mapping fiber the same corrected family gives individual preimages even at
the cutoff, where the shifted degree is zero.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ActualRange

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open AdditiveAttachment ClassifyingSteenrod

variable (M : UnstableModule) (s t : ℕ) {X : SSet.{0}} (x : X _⦋0⦌)

local notation "D" => generatorDegree M (s + 1) (s + t)
local notation "E" => generatorDegree M (s + 2) (s + t)
local notation "N" => syzygy M (s + 2)
local notation "u" => s + t + 1
local notation "d" => (fun j : Σ k, (N).grade k => Sigma.fst j)
local notation "y" => gemPoint D
local notation "f" => (SSet.const y : X ⟶ gem D)
local notation "v" => fiberPoint f x y rfl
local notation "B" => shiftedModule (pointedSquares v) u (pointedSquares_adem v)

example :
    ∃ q : gem D ⟶ gem E, Tested f x y rfl (s + t) N q ∧
      ¬ RelCylinder (.ofSimplex y) q (SSet.const (gemPoint E)) ∧
      ∃ p V, Projects (s + t) N p q ∧ Corrects f x y rfl (s + t) N p V ∧
        InRange f x y rfl (s + t) N V ∧
        ∀ z, cast (congrArg (PointH v) (Nat.sub_self u))
          ((freeLift d B (fun j => V j.1 j.2)).map u ((kerIn (coverMap N)).map u z) le_rfl) ∈
            LinearMap.range (basePull f x y rfl 0) := by
  let A : GeometricStage M t s := ⟨X, x, f, rfl⟩
  obtain ⟨q, _, _, _, _, _, _, test, _, ht⟩ :=
    exists_tested_stage A (stageCompatible_const M s t x)
  refine ⟨q, ht, ?_, ?_⟩
  · obtain ⟨p, hp, h⟩ := cyclic_nonadditive M s t
    intro hnull
    apply h
    apply (test b2 p hp).mp
    simpa using hnull.precomp_pointed (.ofSimplex b2) p
      (by rw [Subcomplex.ofSimplex_ι, const_comp, hp])
  · cases ht with
    | mk hp _ hc hr _ =>
      refine ⟨_, _, hp, hc, hr, ?_⟩
      intro z
      have transport (n : ℕ) (e : n = 0) (a : PointH v n)
          (h : a ∈ LinearMap.range (basePull f x y rfl n)) :
          cast (congrArg (PointH v) e) a ∈ LinearMap.range (basePull f x y rfl 0) := by
        subst n
        exact h
      exact transport _ (Nat.sub_self u) _ (hr u z le_rfl)

end HigherToposTheory.WielandTower.ActualRange
