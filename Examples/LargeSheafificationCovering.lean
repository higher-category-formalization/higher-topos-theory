module

import HigherToposTheory.Chapter6.LargeSheafificationCovering

/-!
# Sheafification of maps with small fibers

The example applies HTT Lemma 6.3.5.28 (3) to a map between presheaves with essentially small
values, whose homotopy fibers are then essentially small, and to an actual left adjoint of the
inclusion of large sheaves, from clause (1).
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.LargeUniverseToposSheaves
open scoped Simplicial

universe u

/-- For a sheafification `L` of large presheaves on an ∞-topos, as in clause (1), and a map
`α : F ⟶ G` between presheaves with essentially small values, every homotopy fiber of
`LF(c) ⟶ LG(c)` is essentially small. -/
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {F G : (printedPresheaves X) _⦋0⦌} (α : Edge F G)
    (hF : HasEssentiallySmallValues F) (hG : HasEssentiallySmallValues G) :
    ∃ L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2}),
      IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι ∧
      ∀ c b, HasEssentiallySmallFiberAt
        (presheaves.kanValueMap (α.map (L ≫ (largeSheaves.{u} X).ι)) c).hom b := by
  obtain ⟨L, hL⟩ := exists_leftAdjoint_largeSheaves_ι X
  exact ⟨L, hL, hasEssentiallySmallFiberAt_sheafification hX hL α
    (hasEssentiallySmallFiberAt_kanValueMap_of_smallValues α hF hG)⟩
