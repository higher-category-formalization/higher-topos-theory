module

public import HigherToposTheory.Chapter3.MappingSimplexRelativeNerve
public import HigherToposTheory.Chapter3.CartesianMappingSimplexComparison
import HigherToposTheory.Chapter3.RelativeNerveCocartesian
import HigherToposTheory.Chapter3.CartesianMappingSimplexApproximation
import HigherToposTheory.Chapter3.MarkedOppositeFamily
import HigherToposTheory.Chapter2.Bifibrations
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CocartesianComposition

/-!
# Relative-nerve models of prescribed mapping simplices

The actual comparison of the covariant mapping simplex with its relative
nerve is a quasi-equivalence for a diagram of quasicategories. By simplicial
opposition and reversal of the base, the same construction gives a Cartesian
quasi-equivalence for a prescribed contravariant diagram. This supplies the
particular replacement used in the proof of HTT Proposition 5.2.2.6,
via the relative nerve of Proposition 3.2.5.21 (April 2017, printed pp. 204 and
342, [PDF p. 222](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=222) and
[PDF p. 360](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=360)).
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The relative nerve of a prescribed ordinal diagram supplies its covariant
mapping-simplex quasi-equivalence over the original simplex. -/
theorem isCovariantMappingSimplexQuasiEquivalence_relativeNerve {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) (hA : ∀ i, (A.obj i).Quasicategory) :
    IsCovariantMappingSimplexQuasiEquivalence A (relativeNerveOrdinalProjection A)
      (covariantMappingSimplexToRelativeNerve A) := by
  let F := relativeNerveOrdinalDiagram A
  have hF (a : ULift.{u} (Fin (n + 1))) : (F.obj a).Quasicategory := hA a.down
  refine ⟨?_, covariantMappingSimplexToRelativeNerve_projection A, ?_, fun i ↦ ?_⟩
  · exact cocartesianFibrations_comp _ _
      ((isCocartesianFibration_iff_shared _).1 (isCocartesianFibration_relativeNerveProjection hF))
      (cocartesianFibrations_of_isIso _)
  · intro e he
    have hm : IsEquivalenceInTarget (e ≫ covariantMappingSimplexToRelativeNerve A) :=
      nonempty_invStruct_of_isDegenerateEdge
        ((isDegenerateEdge_iff_mem_degenerate _).2 (covariantMappingSimplexToRelativeNerve_marked A e he))
    exact LeanFormalizations.Quasicategories.isCocartesianEdge_comp _ _ _
      ((isCocartesianEdge_iff_shared _ _).1 (isCocartesianEdge_of_isEquivalenceInTarget hF hm))
      (isCocartesianEdge_of_leftFibrations _ (MorphismProperty.rlp_of_isIso _ _) _)
  · rw [covariantMappingSimplexToRelativeNerve_fiberComparison]
    exact categoricalEquivalences.of_isIso _

set_option backward.isDefEq.respectTransparency false in
/-- Every prescribed contravariant ordinal diagram of quasicategories admits
a Cartesian mapping-simplex quasi-equivalence, as needed in the proof of
HTT Proposition 5.2.2.6. -/
theorem exists_cartesianMappingSimplexQuasiEquivalence_of_prescribedDiagram {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (hD : ∀ i, (D.obj i).Quasicategory) :
    ∃ (X : SSet.{u}) (p : X ⟶ Δ[n]) (q : cartesianMappingSimplex D ⟶ X),
      IsCartesianMappingSimplexQuasiEquivalence D p q := by
  let A := cartesianMappingSimplexCovariantDiagram D
  let Y := relativeNerve (relativeNerveOrdinalDiagram A)
  let qC := covariantMappingSimplexToRelativeNerve A
  let pC := relativeNerveOrdinalProjection A
  have hA (i : Fin (n + 1)) : (A.obj i).Quasicategory := by
    let : (D.obj (op i.rev)).Quasicategory := hD _
    exact HigherToposTheory.quasicategory_op
  have hC := isCovariantMappingSimplexQuasiEquivalence_relativeNerve A hA
  let p := cartesianMappingSimplexOppositeBaseMap pC
  let E := cartesianMappingSimplexOppositeIso D
  let q := E.hom ≫ opFunctor.map qC
  have hCart : IsCartesianFibration p :=
    isCartesianFibration_comp ((isCocartesianFibration_iff_shared _).2 hC.cocartesian)
      (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋n⦌).hom)
  have hBase : q ≫ p = cartesianMappingSimplexProjection D := by
    change (E.hom ≫ opFunctor.map qC) ≫ opFunctor.map pC ≫ (stdSimplex.opIso ⦋n⦌).hom = _
    rw [Category.assoc, ← Functor.map_comp_assoc, hC.overBase]
    exact cartesianMappingSimplexOppositeIso_projection D
  refine ⟨Y.op, p, q, ⟨(isCartesianFibration_iff_shared _).1 hCart, hBase, ?_, ?_⟩⟩
  · intro e he
    let e' := MarkedSSet.unopEdge (e ≫ E.hom)
    have he' : e' ∈ covariantMappingSimplexMarkedEdges A :=
      (cartesianMappingSimplexOppositeIso_mem_marked_iff D e).2 he
    have hc' := (isCocartesianEdge_iff_shared _ _).2 (hC.carriesMarked e' he')
    change IsCartesianEdge (opFunctor.map pC) (opEdgeMap (e' ≫ qC)) at hc'
    have hEdge : opEdgeMap e' = e ≫ E.hom := opEdgeMap_unopEdge _
    rw [opEdgeMap_comp, hEdge, Category.assoc] at hc'
    exact isCartesianEdge_comp _ _ _ hc' (isCartesianEdge_of_isIso _ _)
  · let b := SSet.opFunctorCompOpFunctorIso.app Y
    let p' := cartesianMappingSimplexOppositeBaseMap p
    let q' := cartesianMappingSimplexOppositeComparison D q
    have hb : b.hom ≫ pC = p' := by
      change b.hom ≫ pC = opFunctor.map (opFunctor.map pC ≫ (stdSimplex.opIso ⦋n⦌).hom) ≫ _
      rw [Functor.map_comp, Category.assoc, oppositeStandardSimplex_involutive]
      exact (SSet.opFunctorCompOpFunctorIso.hom.naturality pC).symm
    have hb' : b.inv ≫ p' = pC := by rw [← hb, Iso.inv_hom_id_assoc]
    have hq' : q' = qC ≫ b.inv := by
      dsimp only [q', cartesianMappingSimplexOppositeComparison, q]
      change SSet.opFunctorCompOpFunctorIso.inv.app _ ≫ opFunctor.map (E.inv ≫ E.hom ≫ opFunctor.map qC) = _
      rw [Iso.inv_hom_id_assoc]
      exact (SSet.opFunctorCompOpFunctorIso.inv.naturality qC).symm
    let h' := cartesianMappingSimplexOppositeComparison_overBase D p q hBase
    have hRev (j : Fin (n + 1)) :
        categoricalEquivalences (cartesianMappingSimplexFiberComparison D p q hBase j.rev) := by
      let v := cartesianMappingSimplexVertexMap j
      have P : IsPullback (pullback.fst pC v ≫ b.inv) (pullback.snd pC v) p' v := by
        refine (IsPullback.of_hasPullback pC v).of_iso (Iso.refl _) b.symm (Iso.refl _) (Iso.refl _)
          (by simp) (by simp) ?_ (by simp)
        simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp, Iso.symm_hom] using hb'.symm
      have hEq : covariantMappingSimplexFiberComparison A p' q' h' j =
          covariantMappingSimplexFiberComparison A pC qC hC.overBase j ≫ P.isoPullback.hom := by
        apply pullback.hom_ext
        · rw [covariantMappingSimplexFiberComparison_fst, Category.assoc, P.isoPullback_hom_fst]
          dsimp only [v, cartesianMappingSimplexVertexMap]
          simp only [covariantMappingSimplexFiberComparison_fst_assoc, hq']
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hf : categoricalEquivalences (covariantMappingSimplexFiberComparison A p' q' h' j) := by
        rw [hEq]
        exact categoricalEquivalences.comp_mem _ _ (hC.fiberwise j) (categoricalEquivalences.of_isIso _)
      rw [cartesianMappingSimplexOppositeFiberComparison_eq D p q hBase j] at hf
      exact (SSet.categoricalEquivalences_op_iff _).1
        ((categoricalEquivalences.cancel_right_of_respectsIso _ _).1 hf)
    intro i
    exact Fin.rev_rev i ▸ hRev i.rev

end

end HigherToposTheory
