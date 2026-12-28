module

public import HigherToposTheory.Chapter7.WielandLiftLimitData

/-!
# A tensor criterion for simultaneous lifting

For the tested families in the tower for HTT Warning 7.2.2.31, only the
relation values need to lie in the embedded tensor. The embedding can
depend on the family.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftLimit

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open ActualRange

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (N : UnstableModule) (s : ℕ)

local notation "M" => syzygy N s
local notation "v" => fiberPoint f x y hf
local notation "B" => shiftedModule (pointedSquares v) (t + 1) (pointedSquares_adem v)
local notation "C" => shiftedModule (pointedSquares y) t (pointedSquares_adem y)
local notation "d" => (fun j : Σ k, (M).grade k => Sigma.fst j)
local notation "π" => RelativeMorphism.ofSimplex₀ (fiberProj f y (pathStart Y) (pathEnd Y))
  v x (fiberProj_fiberPoint f x y hf)
local notation "P" => shiftedPullback π (t + 1) (pointedSquares_adem v) (pointedSquares_adem x)

/-- For each tested family, one positive polynomial tensor in the image of
shifted pullback contains all its relation values. -/
def TensorCondition : Prop :=
  ∀ (g : Y ⟶ gem (fun j : Σ k, (M).grade k => j.1 - t))
    (p : ∀ k, (M).grade k → (Y ⟶ EM (k - (t + 1) + 1)))
    (L : (M).Hom C) (V : ∀ k, (M).grade k →ₗ[ZMod 2] (B).grade k),
    Projects t M p g → Inputs f x y t M p L → Corrects f x y hf t M p V →
      InRange f x y hf t M V →
      ∃ (T : UnstableModule) (b : ℕ) (i : (positivePolynomialTensor T).Hom (kerObj (quotientMap P))),
        (∀ k, b < k → Subsingleton (T.grade k)) ∧ (∀ k, Finite (T.grade k)) ∧
        (∀ k, Function.Injective (i.map k)) ∧
        ∀ k z, ∃ a, (kerIn (quotientMap P)).map k (i.map k a) =
          (freeLift d B (fun j => V j.1 j.2)).map k ((kerIn (coverMap M)).map k z)

/-- Boundedness of the original module suffices at every syzygy index. -/
theorem canLift_of_tensor {m : ℕ} (hm : ∀ k, m < k → Subsingleton (N.grade k))
    (h : TensorCondition f x y hf t N s) : CanLift f x y hf t M := by
  intro g p L V hg hL hV hr
  obtain ⟨T, b, i, hb, hfin, hi, hfactor⟩ := h g p L V hg hL hV hr
  exact relation_lift_of_tensor N s P (freeLift d B (fun j => V j.1 j.2))
    hm hb hfin i hi hfactor

end HigherToposTheory.WielandTower.LiftLimit
