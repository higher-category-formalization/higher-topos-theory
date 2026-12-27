module

import HigherToposTheory.Chapter7.RelativeDiagramCoreProductFiber
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The original empty-to-point presheaf and its actual compact comma give a degree-two
equivalence over the whole opposite site. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let e : S.op ≅ S := stdSimplex.opIso ⦋1⦌
    let b := e.hom ≫ baseChange
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      let D : SSet.{1} := Δ[2]
      let p := opFunctor.map (pullback.snd pointedSpacesProjection b)
      let Q := opFunctor.map q
      let g := opFunctor.map (pullback.snd pointedSpacesProjection (q ≫ b))
      let d := relativeDiagramCoreBase Q D
      HasSimplicialHomotopyInverseOver
        (Over.homMk (U := Over.mk (pullback.fst p d ≫ p))
          (V := Over.mk (relativeDiagramCoreBase (g ≫ Q) D))
          (pointedPresheafDiagonalRelativeCoreMap q b hq.1 D)
          (pointedPresheafDiagonalRelativeCoreMap_base q b hq.1 D)) := by
  intro S e b
  let : S.Quasicategory := quasicategory_stdSimplex 1
  let : S.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : S.op.op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  exact ⟨χ, J, q, hq, hasSimplicialHomotopyInverseOver_pointedPresheafDiagonalRelativeCoreMap q b hq.1 2⟩
