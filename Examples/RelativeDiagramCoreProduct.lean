module

import HigherToposTheory.Chapter7.RelativeDiagramCoreProduct
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! A single product comparison over the moving compact comma site commutes with the
middle face of a 2-simplex and retains the literal site projection. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let e : S.op ≅ S := stdSimplex.opIso ⦋1⦌
    let b := e.hom ≫ baseChange
    let a : (Δ[1] : SSet.{1}) ⟶ Δ[2] := stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      let p := opFunctor.map (pullback.snd pointedSpacesProjection b)
      let Q := opFunctor.map q
      let g := opFunctor.map (pullback.snd pointedSpacesProjection (q ≫ b))
      let ht := isCartesianFibration_pointedPresheafDiagonalRelativeProjection q b hq.1
      (relativeDiagramCoreProductRestrict p hq.1 a ≫ pointedPresheafDiagonalRelativeCoreMap q b hq.1 Δ[1] =
        pointedPresheafDiagonalRelativeCoreMap q b hq.1 Δ[2] ≫ relativeDiagramCoreRestrict ht a) ∧
      pointedPresheafDiagonalRelativeCoreMap q b hq.1 Δ[2] ≫ relativeDiagramCoreBase (g ≫ Q) Δ[2] =
        pullback.fst p (relativeDiagramCoreBase Q Δ[2]) ≫ p := by
  intro S e b a
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  exact ⟨χ, J, q, hq, pointedPresheafDiagonalRelativeCoreMap_pre q b hq.1 a,
    pointedPresheafDiagonalRelativeCoreMap_base q b hq.1 Δ[2]⟩
