module

import HigherToposTheory.Chapter5.ReflectorUnitEdges
import HigherToposTheory.Chapter6.LargeSheafificationLiftable

/-!
# Liftable points for sheafification of large presheaves

The example instantiates the cylinder in HTT Lemma 6.3.5.28 (3″) with the unit of the
sheafification adjunction, and the map `α` with any map between presheaves with essentially small
values. The conclusion is then about the actual unit `G ⟶ LG`.
-/

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.LargeUniverseToposSheaves
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u

/-- For the unit `u : G ⟶ LG` of the sheafification adjunction and a map `α : F ⟶ G` between
presheaves with essentially small values, the homotopy fibers of `LF(c) ⟶ LG(c)` over the points
`u(g)` are essentially small. -/
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {F G : (printedPresheaves X) _⦋0⦌} (α : Edge F G)
    (hF : HasEssentiallySmallValues F) (hG : HasEssentiallySmallValues G) :
    ∃ (H : printedPresheaves X ⊗ (Δ[1] : SSet.{u + 2}) ⟶ printedPresheaves X)
      (h₀ : ι₀ ≫ H = 𝟙 _) (h₁ : ι₁ ≫ H = L ≫ (largeSheaves.{u} X).ι),
      (∀ x, IsEquivalenceEdge ((lift (SSet.const x) (𝟙 _) ≫ H) ≫ L)) ∧
      ∀ c g, HasEssentiallySmallFiberAt
        (presheaves.kanValueMap (α.map (L ≫ (largeSheaves.{u} X).ι)) c).hom
        ((presheaves.kanValueMap (cylinderComponent h₀ h₁ G) c).hom.app _ g) := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨H, h₀, h₁, hH⟩ := hL.exists_unitCylinder
  exact ⟨H, h₀, h₁, fun x ↦ (hH x).2, fun c g ↦
    hasEssentiallySmallFiberAt_sheafification_cylinderComponent hX hL α
      (hasEssentiallySmallFiberAt_kanValueMap_of_smallValues α hF hG) h₀ h₁ c g⟩
