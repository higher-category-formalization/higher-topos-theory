module

public import HigherToposTheory.Chapter7.WielandComparisonUnit
public import HigherToposTheory.Chapter7.WielandTargetStepVanish
import HigherToposTheory.Chapter7.WielandComparisonComposite

/-!
# A tested attachment lifting the original comparison

For HTT Warning 7.2.2.31, use the realization vanishing on the target
to obtain both the loop comparison and a strict lift for one attachment.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TargetStep

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open LiftedStage ActualRange NextComparison

variable (M : UnstableModule) (s t : ℕ)
    {ι : Type} {d D D' : ι → ℕ}
    {E E' : (Σ k, (syzygy M (s + 2)).grade k) → ℕ}
    {X : SSet.{0}} {x : X _⦋0⦌} {f : X ⟶ gem D} {hf : f.app _ x = gemPoint _}
    {g : gem D ⟶ gem E} {r : gem D' ⟶ gem E'}

local notation "v" => fiberPoint f x _ hf
local notation "π" => RelativeMorphism.ofSimplex₀
  (fiberProj f (gemPoint _) (pathStart _) (pathEnd _)) v x (fiberProj_fiberPoint f x _ hf)

/-- Unit descent for the tested map gives a successor reading the shifted syzygy.
The lift of the original comparison remains surjective on pointed classes. -/
theorem attachment
    (hd : UnitDescentPair d (fun i : Σ k, (syzygy M (s + 2)).grade k => i.1) (s + t) g r)
    (ht : Tested f x _ hf (s + t) (syzygy M (s + 2)) g)
    (hr : r.app _ (gemPoint _) = gemPoint _) (hdeg : D' = fun i => D i - 1)
    {Z : SSet.{0}} (z : Z _⦋0⦌) (j : PMap z v)
    (hsur : ∀ n, Function.Surjective (pointPullLinear (j.comp π (by simp)) n))
    (hker : ∀ n, LinearMap.ker (pointPullLinear (j.comp π (by simp)) n) =
      LinearMap.ker (pointPullLinear π n)) :
    ∃ q : fiberOf f (gemPoint _) (pathStart _) (pathEnd _) ⟶ gem E',
      ∃ hq : q.app _ v = gemPoint _, StageReads M s t v q hq ∧
        RelCylinder (.ofSimplex (gemPoint _))
          ((shiftLoopUnit D D' hdeg ≫ loopInclusion f x _ hf) ≫ q) r ∧
        ∃ b : PMap z (fiberPoint q v _ hq),
          b.map ≫ fiberProj q (gemPoint _) (pathStart _) (pathEnd _) = j.map ∧
          ∀ n, Function.Surjective (pointPullLinear b n) := by
  have hj := pointPullLinear_surjective_of_comp π j hsur
  cases hd with
  | mk descent =>
    obtain ⟨G, H, hv⟩ := exists_vanishing f x _ hf (syzygy M (s + 2)) (s + t)
      z j hsur hker _ ht
    obtain ⟨q, hq, reads, cmp, b, hb, surj⟩ :=
      exists_unit_comparison d _ _ hf H _ hr descent z j hv
    exact ⟨q, hq, .mk reads, cmp, b, hb,
      fun n => surj n (hj n)⟩

end HigherToposTheory.WielandTower.TargetStep
