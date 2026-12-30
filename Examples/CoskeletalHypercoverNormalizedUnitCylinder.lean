module

import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.CoskeletalBridge

/-!
For every quasicategory with countable limits, every truncation level `k` and every
simplicial object `U` on the literal opposite simplex nerve, the actual coskeleton right
extension of Book #1214 and an adjunction unit for it exist, and the normalized unit gives a
cylinder on the simplex index that is constant on the `k`-truncation, begins at `U` and ends
at the coskeleton of `U`. At each apex `[d]` its edge is the evaluated normalized unit, whose
homotopy class is the evaluated unit followed by an automorphism. No coskeletality
assumption on `U` is used, and the coskeleton is `k`-coskeletal, which is the `hV`
premise of the finite matching chain.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.SemiSimplexCoskeletal
open HigherToposTheory.SimplicialCoskeleton
open HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.Examples.CoskeletalHypercoverNormalizedUnitCylinder

universe u

/-- The normalized unit cylinder exists unconditionally once the target has countable limits. -/
example {X : SSet.{u}} [X.Quasicategory] (hX : AdmitsCountableLimits X) (k d : ℕ)
    (U : (simplexCategoryNerve.{u}).op ⟶ X) :
    ∃ (R : RightExtension (k : WithBot ℕ) X) (T : SimplexIndex.{u} ⊗ Δ[1] ⟶ X),
      (let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op;
        (i ▷ Δ[1]) ≫ T = fst _ Δ[1] ≫ i ≫ simplexIndexIso.hom ≫ U) ∧
      coneEndMap SimplexIndex.{u} 0 ≫ T = simplexIndexIso.hom ≫ U ∧
      coneEndMap SimplexIndex.{u} 1 ≫ T =
        simplexIndexIso.hom ≫ R.diagram (inclusion (k : WithBot ℕ) ≫ U) ∧
      ∃ (a b : X _⦋0⦌) (e u : Edge a b) (w : HomotopyCategory.mk b ⟶ HomotopyCategory.mk b),
        cylinderEdgeAt T k d = e.edge ∧ IsIso w ∧
          HomotopyCategory.homMk e = HomotopyCategory.homMk u ≫ w := by
  obtain ⟨R⟩ := nonempty_rightExtension (k : WithBot ℕ) X hX
  obtain ⟨η, hη⟩ := exists_isUnit_of_rightExtension R
  obtain ⟨t, w, hw, hClass, T, hT, hT₀, hT₁, hEdge⟩ := exists_normalizedUnitCylinder k R η hη U
  let ev := evalAtVertex (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋d⦌))) X
  obtain ⟨w', hw', hClass'⟩ := exists_isIso_homMk_map ev hw hClass
  exact ⟨R, T, hT, hT₀, hT₁, _, _, t.map ev, (η.component _).map ev, w', hEdge d, hw', hClass'⟩

/-- Countable limits give the horn pushouts required by the finite matching chain. -/
example {X : SSet.{u}} [X.Quasicategory] (hX : AdmitsCountableLimits X)
    (p : (Λ[2, 0] : SSet.{u}) ⟶ X.op) :
    ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ X.op,
      simplicialRightConeDiagram.app _ ≫ q = p ∧ IsColimitDiagram q :=
  hPush_of_admitsCountableLimits hX p

/-- The actual coskeleton, obtained from countable limits, is coskeletal in its own degree:
the `hV` premise holds for every simplicial object. -/
example {X : SSet.{u}} [X.Quasicategory] (hX : AdmitsCountableLimits X) (k : ℕ)
    (U : (simplexCategoryNerve.{u}).op ⟶ X) :
    ∃ R : RightExtension (k : WithBot ℕ) X,
      IsCoskeletal k (simplexIndexIso.hom ≫ R.diagram (inclusion (k : WithBot ℕ) ≫ U)) := by
  obtain ⟨R⟩ := nonempty_rightExtension (k : WithBot ℕ) X hX
  exact ⟨R, isCoskeletal_coskeleton k R U⟩

end HigherToposTheory.Examples.CoskeletalHypercoverNormalizedUnitCylinder
