module

import HigherToposTheory.Chapter5.RelativeCoskeletonFactorization
import HigherToposTheory.Chapter1.SingularKanComplex

open CategoryTheory Limits HomotopicalAlgebra Opposite Convexity HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.RelativeCoskeletonMoving

noncomputable section

private abbrev T : TopCat.{0} := TopCat.of ℝ
private abbrev X : SSet.{0} := TopCat.toSSet.obj T

private def simplex (k : ℕ) (a : ℝ) : X _⦋k⦌ :=
  (T.toSSetObjEquiv (op ⦋k⦌)).symm (ContinuousMap.const _ a)

private theorem distinctSimplex (k : ℕ) : simplex k 0 ≠ simplex k 1 := by
  intro h
  have e := congrArg (fun v : X _⦋k⦌ ↦
    T.toSSetObjEquiv (op ⦋k⦌) v (StdSimplex.single 0)) h
  simp [simplex] at e

theorem actualSingularFactorization (m : ℕ) :
    ∃ (Z : SSet.{0}) (g : X ⟶ Z) (p : Z ⟶ ⊤_ (SSet.{0})),
      g ≫ p = terminal.from X ∧ Fibration p ∧
      (∀ k ≤ m, g.app (op ⦋k⦌) (simplex k 0) ≠ g.app (op ⦋k⦌) (simplex k 1)) ∧
      ∀ a : (∂Δ[m + 1] : SSet.{0}) ⟶ Z,
        ∃ l : Δ[m + 1] ⟶ Z, (SSet.boundary (m + 1)).ι ≫ l = a := by
  let : X.KanComplex := singularSet_kanComplex T
  obtain ⟨Z, g, p, hgp, hp, hg, hlift⟩ := exists_relativeCoskeletonFactorization (terminal.from X) m
  refine ⟨Z, g, p, hgp, hp, ?_, ?_⟩
  · intro k hk h
    exact distinctSimplex k ((hg k hk).1 h)
  · intro a
    let sq : CommSq a (SSet.boundary (m + 1)).ι p (terminal.from _) := ⟨by subsingleton⟩
    obtain ⟨l⟩ := ((hlift (m + 1) (Nat.lt_succ_self m)).sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_left⟩

theorem actualZeroStageMoving :
    ∃ (Z : SSet.{0}) (g : X ⟶ Z) (p : Z ⟶ ⊤_ (SSet.{0})),
      g ≫ p = terminal.from X ∧ Fibration p ∧
      ∃ (l₀ l₁ : Δ[1] ⟶ Z),
        (SSet.boundary 1).ι ≫ l₀ = SSet.const (g.app (op ⦋0⦌) (simplex 0 0)) ∧
        (SSet.boundary 1).ι ≫ l₁ = SSet.const (g.app (op ⦋0⦌) (simplex 0 1)) ∧ l₀ ≠ l₁ := by
  obtain ⟨Z, g, p, hgp, hp, hg, hlift⟩ := actualSingularFactorization 0
  obtain ⟨l₀, h₀⟩ := hlift (SSet.const (g.app (op ⦋0⦌) (simplex 0 0)))
  obtain ⟨l₁, h₁⟩ := hlift (SSet.const (g.app (op ⦋0⦌) (simplex 0 1)))
  refine ⟨Z, g, p, hgp, hp, l₀, l₁, h₀, h₁, ?_⟩
  intro h
  subst l₁
  let x : (∂Δ[1] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2))
  have e := congrArg (fun q : (∂Δ[1] : SSet.{0}) ⟶ Z ↦ q.app (op ⦋0⦌) x)
    (h₀.symm.trans h₁)
  exact (hg 0 le_rfl) (by simpa [SSet.const, SimplexCategory.const_eq_id] using e)

end

end HigherToposTheory.Examples.RelativeCoskeletonMoving
