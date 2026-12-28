module

import HigherToposTheory.Chapter7.CompactCommaPresheafDiagonalDegrees
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! Check the degree-two diagonal on both ends of the original compact comma's site edge,
including one literal simplex face and the projection to the original index. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let e : S.op ≅ S := stdSimplex.opIso ⦋1⦌
    let b := e.hom ≫ baseChange
    let s (i : Fin 2) := e.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)
    let a : (Δ[1] : SSet.{1}) ⟶ Δ[2] := stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op)
      (hq : ClassifiesLargeCocartesianFibration q χ),
      let hq' : InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq.1 |>.1
      ∀ i : Fin 2,
        let t : (Δ[0] : SSet.{1}) ⟶ S.op := SSet.const (s i)
        let A := pullback q t
        let B := pullback pointedSpacesProjection (SSet.const (X := Δ[0]) (b.app (op ⦋0⦌) (s i)))
        let r := pullback.snd pointedSpacesProjection (q ≫ b)
        let P := pullback (r ≫ q) t
        simplicialGeometricWeakEquivalences (pointedPresheafDiagonalDegreeMap q b (s i) hq' Δ[2]) ∧
          (𝟙 B ⊗ₘ equivalenceCoreMap ((pre a).app A)) ≫
              pointedPresheafDiagonalDegreeMap q b (s i) hq' Δ[1] =
            pointedPresheafDiagonalDegreeMap q b (s i) hq' Δ[2] ≫ equivalenceCoreMap ((pre a).app P) ∧
          pointedPresheafDiagonalDegreeMap (D := Δ[2]) q b (s i) hq' ≫
              equivalenceCoreMap ((ihom (Δ[2] : SSet.{1})).map (pullback.fst (r ≫ q) t ≫ r)) =
            snd _ _ ≫ equivalenceCoreMap ((ihom (Δ[2] : SSet.{1})).map (pullback.fst q t)) := by
  intro S e b s a
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  refine ⟨χ, J, q, hq, ?_⟩
  intro hq' i t A B r P
  exact ⟨pointedPresheafDiagonalDegreeMap_weakEquivalence q b (s i) hq' 2,
    pointedPresheafDiagonalDegreeMap_pre q b (s i) hq' a,
    pointedPresheafDiagonalDegreeMap_index q b (s i) hq'⟩
