module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellDiagonal
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierTop
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SquareBridge
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.DoubleFaces
import all HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import all HigherToposTheory.Chapter6.LTopEtaleDuality
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
HTT 6.3.5.13 (b″), p. 625. For the terminal shift comparison of Keima Akasaka
(Hub #4060, comment 8021263839), identify both classifier triangles of the
lifted square, retaining the original fillers and their common diagonal.
-/

open CategoryTheory MonoidalCategory Opposite SSet LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u

namespace HigherToposTheory.ShiftSection
open ProperGeometricMorphisms PointwiseKanExtension BicartesianDualClassification
noncomputable section

/-- The four inputs ht, hf, hg, hh of the joined top evaluation, in order.
The long edge is the one supplied by the original composition structure. -/
private def ReverseFace (t : Δ[2] ⟶ ambientOppositeCatInfinity.{u + 1})
    {x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (c : Edge.CompStruct f g h) : Prop :=
  let τ := SSet.yonedaEquiv.symm c.simplex.1
  t = (stdSimplex.opIso ⦋2⦌).inv ≫ opFunctor.map τ ≫ catInfinity.oppositeIso.hom ∧
  stdSimplex.δ 2 ≫ τ = ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x.1)
    (catInfinity.vertexEquiv y.1)).symm (edgeInverseImage f)).val ∧
  stdSimplex.δ 0 ≫ τ = ((catInfinity.edgeEquiv (catInfinity.vertexEquiv y.1)
    (catInfinity.vertexEquiv z.1)).symm (edgeInverseImage g)).val ∧
  stdSimplex.δ 1 ≫ τ = ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x.1)
    (catInfinity.vertexEquiv z.1)).symm (edgeInverseImage h)).val

private theorem reverseFace_of_triangle (t : Δ[2] ⟶ ambientOppositeCatInfinity.{u + 1})
    {x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (c : Edge.CompStruct f g h)
    (ht : reverseTriangle (t ≫ catInfinity.oppositeIso.inv) =
      SSet.yonedaEquiv.symm c.simplex.1) : ReverseFace t c := by
  refine ⟨(ambientOppositeTriangle_iff _ _).2 ht, ?_, ?_, ?_⟩
  all_goals
    dsimp only [edgeInverseImage]
    rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  · exact (congrArg Subtype.val c.d₂).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  · exact (congrArg Subtype.val c.d₀).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  · exact (congrArg Subtype.val c.d₁).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm

/-- Swapping the axes and reversing both orders sends lower to across and
upper to down. Both δ₁ faces use precisely `lTopSqDiag s`. -/
private theorem liftedCellReverseFaces
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base)
    (L : Δ[1] ⊗ Δ[1] ⟶ Z) (hL : L ≫ q = square e) :
    let s := reverseShift (shiftOpSquare X e)
    ReverseFace ((lowerTriangle ≫ L) ≫ q ≫ inverseImages X) (lTopSqAcrossComp s) ∧
    ReverseFace ((upperTriangle ≫ L) ≫ q ≫ inverseImages X) (lTopSqDownComp s) := by
  have ht := reverseShift_triangles (C := catInfinity.{u + 1})
    (square e ≫ inverseImages X ≫ catInfinity.oppositeIso.inv)
  rw [← shiftPushout_classifier X e] at ht
  constructor
  · apply reverseFace_of_triangle
    simp only [Category.assoc, reassoc_of% hL]
    refine ht.1.symm.trans ?_
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · apply reverseFace_of_triangle
    simp only [Category.assoc, reassoc_of% hL]
    refine ht.2.symm.trans ?_
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- Apply the identifications to the paired diagonal from `liftedCellDiagonal`.
Both evaluations retain the lower triangle's typed mixed edge. -/
private theorem pairedDiagonalReverseFaces
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base)
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection)
    (L : Δ[1] ⊗ Δ[1] ⟶ Z) (hL : L ≫ q = square e)
    (pair : PairedDiagonal (q ≫ inverseImages X) m L) :
    let p := q ≫ inverseImages X
    let s := reverseShift (shiftOpSquare X e)
    let d := homMk (mixedEdge p m (stdSimplex.δ 1 ≫ lowerTriangle ≫ L) rfl)
    (DiagonalFace p m (lowerTriangle ≫ L) d ∧
      ReverseFace ((lowerTriangle ≫ L) ≫ p) (lTopSqAcrossComp s)) ∧
    (DiagonalFace p m (upperTriangle ≫ L) d ∧
      ReverseFace ((upperTriangle ≫ L) ≫ p) (lTopSqDownComp s)) := by
  obtain ⟨acrossFace, downFace⟩ := liftedCellReverseFaces X q e L hL
  exact ⟨⟨pair.1, acrossFace⟩, ⟨pair.2, downFace⟩⟩

end
end HigherToposTheory.ShiftSection
