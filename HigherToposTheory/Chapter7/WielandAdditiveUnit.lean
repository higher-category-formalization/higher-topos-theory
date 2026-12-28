module

public import HigherToposTheory.Chapter7.WielandAdditiveProduct
public import HigherToposTheory.Chapter7.WielandAdditiveComparison
public import HigherToposTheory.Chapter7.WielandUnitDescent

/-!
# Additive attachment along the loop unit

For the tower in HTT Warning 7.2.2.31, compare the corrected attachment
itself on the loop unit so that the comparison preserves the choice of
additive representatives, including in degree zero.
-/

public section

open CategoryTheory SSet Simplicial
namespace HigherToposTheory.WielandTower.AdditiveAttachment
open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- On the canonical mapping fiber the same attachment is additive in every
lower grade and realizes the prescribed unit descent relative to the point. -/
theorem exists_additive_unit {ι : Type} {I : ℕ → Type} [∀ k, AddCommGroup (I k)]
    (d : ι → ℕ) (t : ℕ) {X : SSet.{0}} {x : X _⦋0⦌}
    {f : X ⟶ gem (fun i => d i - t)} (hf : f.app _ x = gemPoint _)
    (g : gem (fun i => d i - t) ⟶ gem (fun j : Σ k, I k => j.1 - t))
    (r : gem (fun i => d i - (t + 1)) ⟶ gem (fun j : Σ k, I k => j.1 - (t + 1)))
    (hg : g.app _ (gemPoint _) = gemPoint _)
    (hr : r.app _ (gemPoint _) = gemPoint _)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint _)))
    (ha : GradeAdditive (fun k => k - t) (gemPoint _) g hg)
    (hd : ∀ j : Σ k, I k, UnitDescent d t j.1 (g ≫ gemProjection _ j)
      (r ≫ gemProjection _ j)) :
    ∃ q : fiberOf f (gemPoint _) (pathStart _) (pathEnd _) ⟶
          gem (fun j : Σ k, I k => j.1 - (t + 1)),
      ∃ hq : q.app _ (fiberPoint f x _ hf) = gemPoint _,
        AllAdditive (fun k => k - (t + 1)) (fiberPoint f x _ hf) q hq ∧
        RelCylinder (.ofSimplex (gemPoint (fun i => d i - (t + 1))))
          ((unitFamily d t ≫ loopInclusion f x _ hf) ≫ q) r := by
  have lower (n : ℕ → ℕ) (hn : n = fun k => k - t - 1) :
      ∃ q : fiberOf f (gemPoint _) (pathStart _) (pathEnd _) ⟶
            gem (fun j : Σ k, I k => n j.1),
        ∃ hq : q.app _ (fiberPoint f x _ hf) = gemPoint _,
          AllAdditive n (fiberPoint f x _ hf) q hq ∧
          ∀ j : Σ k, I k, RelativeAction f x _ hf (j.1 - t) (g ≫ gemProjection _ j)
            ((q ≫ gemProjection _ j) ≫ eqToHom (congrArg EM (congrFun hn j.1))) := by
    subst n
    simpa only [eqToHom_refl, Category.comp_id] using
      exists_product f x _ hf (fun k => k - t) g hg h ha
  obtain ⟨q, hq, hadd, action⟩ := lower _ (unitShiftDegrees id t)
  exact ⟨q, hq, hadd, compare_family f x _ hf _ _ (unitShiftDegrees (fun j : Σ k, I k => j.1) t)
    g q action _ (unitFamily d t) (unitFamily_point d t) r hr hd⟩

end HigherToposTheory.WielandTower.AdditiveAttachment
