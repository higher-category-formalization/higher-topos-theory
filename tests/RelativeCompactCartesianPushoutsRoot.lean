module

import HigherToposTheory

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint)
open scoped Simplicial

universe s c a

local notation "I" => Δ[1]
local notation "Box" => I ⊗ I
local notation "atZero" => (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

-- Use the literal span edges and test the literal fourth edge by an arbitrary pullback.
set_option backward.isDefEq.respectTransparency false in
example {X : SSet.{max (s + 1) a}} [X.Quasicategory] {κ τ : Cardinal.{c}}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hPres : IsPresentableQuasicategory.{s, max (s + 1) a} X)
    (hAcc : IsKappaAccessibleQuasicategoryInAmbient.{s,c,a} X κ)
    (hU : HasSmallUniversalColimits.{max (s + 1) a,s} X)
    (hPull : ∀ P : Box ⟶ X, IsPullbackSquare P →
      IsKappaCompactObject.{max (s + 1) a,c,s} τ
        (P.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) →
      IsKappaCompactObject.{max (s + 1) a,c,s} τ
        (P.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) →
      IsKappaCompactObject.{max (s + 1) a,c,s} τ
        (P.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)) →
      IsKappaCompactObject.{max (s + 1) a,c,s} τ
        (P.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)))
    (source target : Box ⟶ X) (hs : IsPushoutSquare source) (ht : IsPushoutSquare target)
    (α : Box ⟶ (ihom I).obj X) (hα : IsCartesianTransformation α)
    (hSource : α ≫ arrowEndpoint X 0 = source) (hTarget : α ≫ arrowEndpoint X 1 = target)
    (hf : IsRelativelyKappaCompact.{max (s + 1) a,c,s} τ
      (arrowVertexEquiv X (α.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0))))
    (hg : IsRelativelyKappaCompact.{max (s + 1) a,c,s} τ
      (arrowVertexEquiv X (α.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0))))
    (hf' : IsRelativelyKappaCompact.{max (s + 1) a,c,s} τ
      (arrowVertexEquiv X (α.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1))))
    (P : Box ⟶ X) (hP : IsPullbackSquare P)
    (hRight : leftCylinderEndpoint 1 I ≫ P =
      arrowVertexEquiv X (α.app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)))
    (hZ : IsKappaCompactObject.{max (s + 1) a,c,s} τ ((SSet.ι₁ ≫ P).app (op ⦋0⦌) atZero)) :
    IsKappaCompactObject.{max (s + 1) a,c,s} τ ((SSet.ι₀ ≫ P).app (op ⦋0⦌) atZero) := by
  have hFourth := isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares.{s,c,a}
    hκ hτ hκτ hPres hAcc hU hPull α hα
    ⟨hSource.symm ▸ hs, hTarget.symm ▸ ht⟩ hf hg hf'
  exact hFourth P hRight hP hZ
