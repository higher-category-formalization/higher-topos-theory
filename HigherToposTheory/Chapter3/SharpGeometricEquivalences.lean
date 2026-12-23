module

public import HigherToposTheory.Chapter3.SharpMarkingOverPoint
public import HigherToposTheory.Chapter4.SingularGroupoidCompletion
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences

public section

open CategoryTheory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

set_option backward.isDefEq.respectTransparency false in
/-- Geometric weak equivalences give absolute Cartesian equivalences after
marking every edge. The test is the Kan marked core of a natural target. -/
theorem absoluteCartesianEquivalences_sharpMap_of_geometricWeakEquivalence
    {A B : SSet.{u}} {f : A ⟶ B} (hf : simplicialGeometricWeakEquivalences f) :
    absoluteCartesianEquivalences (sharp.map f) := by
  change IsCartesianEquivalence (sharpOverPointMap f)
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
  intro Q p hp
  let Y := MarkedSSetOver.mk (natural p hp) p
  let : InnerFibration p := hp.innerFibration
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : Q.Quasicategory := quasicategory_of_innerFibration p
  have hCore : markedCore Y.left = equivalenceCore Q := markedCore_eq_equivalenceCore _ fun s ↦
    (isCartesianEdge_iff_isIso_homMk_of_isTerminal p stdSimplex.isTerminalObj₀ (Edge.mk' s)).trans
      (isIso_homMk_iff_nonempty_invStruct _)
  let : (markedCore Y.left : SSet.{u}).KanComplex := by
    rw [hCore]
    exact kanComplex_equivalenceCore Q
  let e := sharpMapOverPointIso A Y
  let d := sharpMapOverPointIso B Y
  let g := (pre f).app (markedCore Y.left : SSet.{u})
  let k := sharpMapOverPrecomp (sharpOverPointMap f) Y
  have h : k ≫ e.hom = d.hom ≫ g := sharpMapOverPointIso_precomp f Y
  have h' : g ≫ e.inv = d.inv ≫ k := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc, h,
      ← Category.assoc, d.inv_hom_id, Category.id_comp]
  let : (sharpMapOver (sharpOverPoint A) Y : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural _ hp).1
  let : (sharpMapOver (sharpOverPoint B) Y : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural _ hp).1
  exact hasSimplicialHomotopyInverse_of_iso_square g k d.inv e.inv h'
    (hasSimplicialHomotopyInverse_pre_of_geometricWeakEquivalence hf _)

end HigherToposTheory.MarkedSSet
