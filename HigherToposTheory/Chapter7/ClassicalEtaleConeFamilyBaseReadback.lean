module

import all HigherToposTheory.Chapter7.ClassicalEtaleUniformConeExtension

/-! Use the fixed colimit completion with exact endpoint identifications. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem lift_coefficientClassifierComparison {T B : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} T]
    {q r : B ⟶ (ihom (simplicialRightCone T)).obj spaces.{u}}
    {a b : B ⟶ (ihom T).obj spaces.{u}}
    (hq : ∀ j : B _⦋0⦌, IsColimitDiagram
      ((functionSpaceVertexEquiv _ _).symm (q.app (op ⦋0⦌) j)))
    (hr : ∀ j : B _⦋0⦌, IsColimitDiagram
      ((functionSpaceVertexEquiv _ _).symm (r.app (op ⦋0⦌) j)))
    (ha : q ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u} = a)
    (hb : r ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u} = b)
    (E : SSet.Homotopy a b) (hE : IsIso (natTransHom E)) :
    let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u}
    ∃ t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r),
      IsIso (homMk t) ∧ ((ihom B).map p).app (op ⦋1⦌) t.edge = (natTransEdge E).edge := by
  subst a b
  exact exists_spaceColimitConeFamilyComparison hq hr (natTransEdge E) hE

end

end HigherToposTheory.HoyoisEquivalenceRecognition
