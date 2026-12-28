module

public import HigherToposTheory.Chapter7.WielandUniformTest

/-!
# Pullback of a universal kernel presentation

The identity evaluation determines the values of the same differential
on every pointed input by naturality of the shifted square action.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.UniformStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable (M : UnstableModule) (s t : ℕ)
local notation "d" => coverDegrees M (s + 1)
local notation "D" => (fun i => coverDegrees M (s + 1) i - (s + t))
local notation "E" => (fun i => coverDegrees M (s + 2) i - (s + t))
local notation "z" => gemPoint D

/-- A fixed representative of the kernel inclusion realizes it at every pointed input. -/
theorem Represents.at_input {q : gem D ⟶ gem E} (a : Represents M s t q)
    {X : SSet.{0}} (x : X _⦋0⦌) (p : X ⟶ gem D) (hp : p.app _ x = z) :
    ∃ A : PointEvaluation x d (s + t), ReadsPoint x d (s + t) p hp A ∧
      ∀ j : Σ k, (syzygy M (s + 2)).grade k,
        RealizesAt x d (s + t) p hp A j.1 (kernelVectors M (s + 1) j)
          (q ≫ gemProjection E j) := by
  obtain ⟨A, read, realize⟩ := a
  let f : PMap x z := RelativeMorphism.ofSimplex₀ p x z hp
  let g := shiftedActionHom (pointedPullHom f) (s + t)
  let B : PointEvaluation x d (s + t) :=
    { map := fun k => (g.map k).comp (A.map k)
      comm_sq := fun i k v => by simp only [LinearMap.comp_apply, A.comm_sq, g.comm_sq] }
  refine ⟨B, ?_, ?_⟩
  · intro i hi
    exact congrArg (pointPull f _) (read i hi)
  · intro j
    refine ⟨(realize j).toRealizes, (realize j).low, ?_⟩
    intro hj
    exact congrArg (pointPull f _) ((realize j).value hj)

end HigherToposTheory.WielandTower.UniformStage
