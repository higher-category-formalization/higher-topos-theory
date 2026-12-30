module

import HigherToposTheory.Chapter7.ProperGeometricMorphismStability

/-!
# Examples for the Composition Clause of HTT Proposition 7.3.1.6

1. **Mate algebra with the given adjunctions.** For the given adjunctions `adj : q^* ⊣ q_*` and
   `adj' : q'^* ⊣ q'_*` and the given comparison isomorphism `η`, the push-pull transformation of
   the conjugated square is computed componentwise from the push-pull transformation of `η`. No
   left adjoint is chosen again.
2. **A moving ordinary instance.** On `Type`, the square with identity horizontal functors is
   conjugated on both vertical sides along the nontrivial isomorphism
   `uliftFunctorTrivial : ULift X ≅ X`, and stays left adjointable.
3. **Composition in `rTop`.** HTT Proposition 7.3.1.6(4) with the grid input and the prism
   coherence passed as hypotheses, applied to a composite with an identity morphism.
-/

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

namespace ProperGeometricMorphismStabilityExamples

noncomputable section

universe v u

/-- The conjugation formula keeps the given adjunctions and comparison isomorphism. -/
example {C' D' C D : Type u} [Category.{v} C'] [Category.{v} D'] [Category.{v} C]
    [Category.{v} D] {p' p'₂ : C' ⥤ C} {q' : C' ⥤ D'} {p p₂ : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (η : q' ⋙ p₂ ≅ p'₂ ⋙ q) (α : p ≅ p₂) (β : p' ≅ p'₂) (X : D') :
    (pushPullTransform adj adj'
        (Functor.isoWhiskerLeft q' α ≪≫ η ≪≫ Functor.isoWhiskerRight β.symm q).hom).app X =
      qL.map (α.hom.app X) ≫ (pushPullTransform adj adj' η.hom).app X ≫
        β.inv.app (q'L.obj X) := by
  have h := congrArg (fun τ ↦ τ.app X)
    (pushPullTransform_conj adj adj' α.hom β.inv η.hom)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
  exact h

/-- Conjugating along an isomorphism of vertical functors preserves left adjointability, and the
given push-pull transformation is invertible exactly when the conjugated one is. -/
example {C' D' C D : Type u} [Category.{v} C'] [Category.{v} D'] [Category.{v} C]
    [Category.{v} D] {p' p'₂ : C' ⥤ C} {q' : C' ⥤ D'} {p p₂ : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (η : q' ⋙ p₂ ≅ p'₂ ⋙ q) (α : p ≅ p₂) (β : p' ≅ p'₂)
    (h : IsIso (pushPullTransform adj adj' η.hom)) :
    IsIso (pushPullTransform adj adj'
      (Functor.isoWhiskerLeft q' α ≪≫ η ≪≫ Functor.isoWhiskerRight β.symm q).hom) :=
  (isLeftAdjointable_iff_isIso_pushPullTransform adj adj' _).1
    (isLeftAdjointable_conj η α β ⟨qL, q'L, adj, adj', h⟩)

/-- A moving instance on `Type u`: the identity square conjugated on both vertical sides along the
nontrivial isomorphism `uliftFunctorTrivial : ULift X ≅ X` is left adjointable. -/
example :
    IsLeftAdjointable
      (Functor.isoWhiskerLeft (𝟭 (Type u)) uliftFunctorTrivial.{u} ≪≫
        ((Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm) :
          𝟭 (Type u) ⋙ 𝟭 (Type u) ≅ 𝟭 (Type u) ⋙ 𝟭 (Type u)) ≪≫
        Functor.isoWhiskerRight uliftFunctorTrivial.{u}.symm (𝟭 (Type u))) :=
  isLeftAdjointable_conj _ uliftFunctorTrivial uliftFunctorTrivial
    (isLeftAdjointable_of_isEquivalence _)

/-- HTT Proposition 7.3.1.6(4) for a composite with an identity, from properness of the two
factors, the grid input, and the prism coherence. -/
example {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (hp : IsProperGeometricMorphism p)
    (hGrid : HasCompositionGrids p (identityGeometricMorphism p.targetTopos))
    (hCoh : ToposPrismCoherence.{u}) :
    IsProperGeometricMorphism (p.comp (identityGeometricMorphism p.targetTopos)) :=
  isProperGeometricMorphism_comp hp (isProperGeometricMorphism_id p.targetTopos) hGrid hCoh

/-- In a prism, the top functor of the outer square is the top functor of the upper square, up to
the identifications of the shared corners. -/
example (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u}) :
    squareTop (prismOuterSquare P) =
      eqToHom (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 0)) ≫
        squareTop (prismTopSquare P) ≫
        eqToHom (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 1)).symm :=
  squareTop_eq_of_squareTopEdge_eq (squareTopEdge_prismOuterSquare P)
    (squareCornerVertex_prismOuterSquare_zero P 0) (squareCornerVertex_prismOuterSquare_zero P 1)

/-- The left square of the outer rectangle of a grid is the outer square of its left prism. -/
example (G : (Δ[2] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u}) :
    leftSquareInclusion ≫ gridOuterRectangle G = prismOuterSquare (gridLeftPrism G) :=
  leftSquareInclusion_comp_gridOuterRectangle G

end

end ProperGeometricMorphismStabilityExamples
