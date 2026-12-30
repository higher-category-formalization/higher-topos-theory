module

import HigherToposTheory.Chapter5.AllShapesCocompletion

open CategoryTheory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.AllShapes

universe u

/-- A caller can lift an arbitrary parameterized family, with uniqueness
in the original simplicial functor space, using the narrow public import. -/
example (K C : SSet.{u}) [C.Quasicategory] (Q : Type u) [CompleteLattice Q]
    (g : K ⟶ (ihom C).obj (nerve Q)) :
    let p := functorsPreservingColimits (⊤ : ObjectProperty SSet.{u}) (lowerSetCompletion C) (nerve Q)
    let r := p.ι ≫ (pre (lowerSetUnit C)).app (nerve Q)
    ∃! l : K ⟶ (p : SSet.{u}), l ≫ r = g := by
  let r := (functorsPreservingColimits (⊤ : ObjectProperty SSet.{u})
    (lowerSetCompletion C) (nerve Q)).ι ≫ (pre (lowerSetUnit C)).app (nerve Q)
  have : IsIso r := isIso_lowerSetRestriction C Q
  refine ⟨g ≫ inv r, by change (g ≫ inv r) ≫ r = g; simp, ?_⟩
  intro y hy
  apply (cancel_mono r).1
  simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using hy
