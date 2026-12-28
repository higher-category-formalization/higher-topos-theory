module

public import Examples.CompactArrowPointComma
public import HigherToposTheory.Chapter3.CartesianCotensorRestriction
import all HigherToposTheory.Chapter2.RightFibrationSimplexFiber
import all HigherToposTheory.Chapter3.CartesianCotensorRestriction
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter6.FunctorFamilies

/-! Evaluate a diagram at its terminal vertex during Cartesian transport
of a compact arrow along the empty-to-point map in spaces. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet Opposite
open CartesianMonoidalCategory (snd lift_snd_assoc whiskerLeft_snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

noncomputable section

private theorem isCartesianEdge_cotensor_iff {E B K : SSet.{1}} {p : E ⟶ B}
    (hp : IsCartesianFibration p) (f : Δ[1] ⟶ leftFibrationCotensor p K) :
    IsCartesianEdge (leftFibrationCotensorProjection p K) f ↔
      ∀ k : K _⦋0⦌, IsCartesianEdge p (f ≫ cotensorFst p K ≫ evalAtVertex k E) := by
  rw [(isCartesianFibration_ihom_map hp K).isCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback _ _) f, isCartesianEdge_ihom_map_iff hp K]
  simp only [Category.assoc]

private abbrev p := compactArrowPointCommaBase Y F

private abbrev terminalFace := stdSimplex.δ.{1} (0 : Fin 2)

private def terminalRestriction : cotCore p Δ[1] ⟶ cotCore p Δ[0] :=
  Subcomplex.lift (cotCoreInclusion p Δ[1] ≫ leftFibrationCotensorMap p terminalFace) (by
    rintro n _ ⟨x, rfl⟩ e
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc, ← Category.assoc]
    let d := e ≫ SSet.yonedaEquiv.symm x
    change IsCartesianEdge (leftFibrationCotensorProjection p Δ[0])
      (d ≫ cotCoreInclusion p Δ[1] ≫ leftFibrationCotensorMap p terminalFace)
    apply (isCartesianEdge_cotensor_iff
      (isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F) _).2
    intro k
    simp only [Category.assoc, leftFibrationCotensorMap_fst_assoc, SliceClassification.pre_evaluation]
    have h := (isCartesianEdge_cotensor_iff
      (isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F)
      (d ≫ cotCoreInclusion p Δ[1])).1 (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι d)
    simpa only [Category.assoc] using h (terminalFace.app (op ⦋0⦌) k))

private theorem terminalRestriction_ι :
    terminalRestriction ≫ cotCoreInclusion p Δ[0] =
      cotCoreInclusion p Δ[1] ≫ leftFibrationCotensorMap p terminalFace :=
  Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
/-- The endpoint restriction lifts the moving compact arrow family over
the actual empty-to-point map. Its evaluated source has changed from the
original four-point source. -/
theorem moving_terminalCotensorRestriction :
    let p := compactArrowPointCommaBase Y F
    ∃ l : (Δ[1] : SSet.{1}) ⟶
        (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p Δ[1])).toSSet,
      l ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p Δ[1])).ι ≫
        leftFibrationCotensorProjection p Δ[1] = baseChange ∧
      (compactArrowPointCommaSource Y F).app (op ⦋0⦌) (SSet.yonedaEquiv
        (stdSimplex.δ (1 : Fin 2) ≫ l ≫
          (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p Δ[1])).ι ≫
          pullback.fst ((ihom (Δ[1] : SSet.{1})).map p) (curry (snd Δ[1] Y)) ≫
          evalAtVertex ((stdSimplex.δ.{1} (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
            (compactArrowPointComma Y F))) ≠ A := by
  intro p
  obtain ⟨e, _, he, hCart, _, hMove, _⟩ := moving_cartesian_transport
  let I : SSet.{1} := Δ[1]
  let hp := isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F
  let c := curry (snd I I ≫ e)
  let v : I ⟶ leftFibrationCotensor p I := pullback.lift c baseChange (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry,
      whiskerLeft_snd, Category.assoc, he])
  have hv : v ≫ cotensorFst p I = c := pullback.lift_fst _ _ _
  have hvbase : v ≫ leftFibrationCotensorProjection p I = baseChange := pullback.lift_snd _ _ _
  have hvpoint (k : I _⦋0⦌) : v ≫ cotensorFst p I ≫ evalAtVertex k _ = e := by
    rw [← Category.assoc, hv, comp_evalAtVertex, uncurry_curry, lift_snd_assoc, Category.id_comp]
  have hRange : Subcomplex.range v ≤ cartesianEdgeSubcomplex (leftFibrationCotensorProjection p I) :=
    range_le_cartesianEdgeSubcomplex v fun d ↦ by
      apply (isCartesianEdge_cotensor_iff hp _).2
      intro k
      rw [Category.assoc, hvpoint]
      rcases stdSimplex_one_edge_cases d with h | hd
      · exact hp.isCartesianEdge_comp_of_apply_eq d h e
      · rw [hd, Category.id_comp]
        exact hCart
  let a := Subcomplex.lift v hRange
  have ha : a ≫ cotCoreInclusion p I = v := Subcomplex.lift_ι _ _
  let g := a ≫ terminalRestriction
  let b := terminalFace ≫ a
  have hSq : CommSq b terminalFace terminalRestriction g := ⟨Category.assoc _ _ _⟩
  have hRF := rightFibrations_cartesianCotensorRestriction hp terminalFace
    terminalRestriction terminalRestriction_ι
  obtain ⟨l⟩ := ((rightAnodyneExtensions_terminalCoface _ hRF).sq_hasLift hSq).exists_lift
  have hbase : terminalRestriction ≫ cotCoreInclusion p Δ[0] ≫
      leftFibrationCotensorProjection p Δ[0] =
        cotCoreInclusion p I ≫ leftFibrationCotensorProjection p I := by
    rw [← Category.assoc, terminalRestriction_ι, Category.assoc, leftFibrationCotensorMap_projection]
  have hretain : l.l ≫ terminalRestriction = a ≫ terminalRestriction := l.fac_right
  refine ⟨l.l, ?_, ?_⟩
  · change l.l ≫ cotCoreInclusion p I ≫ leftFibrationCotensorProjection p I = baseChange
    rw [← hbase, ← Category.assoc, hretain, Category.assoc, hbase, ← Category.assoc, ha, hvbase]
  · have hEval : l.l ≫ cotCoreInclusion p I ≫ cotensorFst p I ≫
        evalAtVertex (terminalFace.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) _ = e := by
      rw [← SliceClassification.pre_evaluation terminalFace,
        ← leftFibrationCotensorMap_fst_assoc, ← (reassoc_of% terminalRestriction_ι),
        ← Category.assoc, hretain, Category.assoc, reassoc_of% terminalRestriction_ι,
        leftFibrationCotensorMap_fst_assoc, SliceClassification.pre_evaluation,
        reassoc_of% ha, hvpoint]
    rw [hEval]
    exact hMove

end

end HigherToposTheory.Examples.CompactArrowPointComma
