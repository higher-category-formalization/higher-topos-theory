module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexSlice
import all HigherToposTheory.Chapter5.CartesianSectionLimitCriteria
import HigherToposTheory.Chapter6.LTopEtaleDuality
import HigherToposTheory.Chapter6.LTopRTopDuality

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u v
namespace HigherToposTheory.ShiftSection
open PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms
noncomputable section

/-! HTT 6.3.5.13 (b″), pp. 624–626. The terminal shift and the orientation
of its comparison follow Keima Akasaka, Hub #4060 comment 8021263839.
Time comes first in the lifting cylinder and second in the coherent square. -/

variable (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
  {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})

private abbrev shiftDiagram :=
  opFunctor.map (square e) ≫ opFunctor.map X ≫ rTopEtOpToLTopEt ≫ lTopEt.ι ≫ LTop.ι

private theorem shiftDiagram_op :
    oppositeOfClassifier (shiftDiagram X e) = square e ≫ inverseImages X := by
  unfold shiftDiagram oppositeOfClassifier inverseImages
  rw [← Category.assoc rTopEtOpToLTopEt, rTopEtOpToLTopEt_comp_ι]
  rfl

/-- Identify the entire diagram in the limit hypothesis, including both triangles. -/
private theorem shiftSquare_witness :
    arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι)) =
      cospanConeProductIso.hom ≫ (β_ Δ[1] Δ[1]).hom ≫ square e ≫ X ≫ rTopEt.{u}.ι := by
  rw [arrowCoherentSquare_eq, uncurry_natural_left, uncurry_curry, square]
  simp only [Category.assoc]

private theorem shiftSquare_class (hc : IsCartesianClassifiedBy q (inverseImages X)) :
    IsCartesianClassifiedBy (pullback.snd q (square e))
      (oppositeOfClassifier (shiftDiagram X e)) := by
  rw [shiftDiagram_op]
  exact markedFaceClassifier (hc.classifiesLargeCartesianFibration.of_isPullback
    (IsPullback.of_hasPullback q (square e)))

/-- The direct row or column pullback is a face of the same total space.
The two projections specify the comparison without choosing a new equivalence. -/
private theorem shiftSquare_face {K : SSet.{u + 2}} (a : K ⟶ Δ[1] ⊗ Δ[1]) :
    ∃ j : pullback q (a ≫ square e) ⟶ pullback q (square e),
      j ≫ pullback.fst q (square e) = pullback.fst q (a ≫ square e) ∧
      IsPullback j (pullback.snd q (a ≫ square e)) (pullback.snd q (square e)) a := by
  let j := pullback.lift (pullback.fst q (a ≫ square e))
    (pullback.snd q (a ≫ square e) ≫ a) (by rw [pullback.condition, Category.assoc] :
      pullback.fst q (a ≫ square e) ≫ q =
        (pullback.snd q (a ≫ square e) ≫ a) ≫ square e)
  have hj : j ≫ pullback.fst q (square e) = pullback.fst q (a ≫ square e) :=
    pullback.lift_fst _ _ _
  refine ⟨j, hj, IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback q (square e))⟩
  rw [hj]
  exact IsPullback.of_hasPullback _ _

private abbrev endpoint (i : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private abbrev column (i : Fin 2) : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))

private theorem shiftSquare_corner (k i : Fin 2) :
    endpoint.{v} i ≫ leftCylinderEndpoint k Δ[1] = endpoint k ≫ column i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [endpoint, column, leftCylinderEndpoint]

/-- Pulling back along the identity preserves the chosen right transport.
Use the identity on each endpoint, via the canonical total-space isomorphism. -/
private theorem shiftRight_id {M : SSet.{v}} (f : M ⟶ Δ[1])
    {g : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    (hg : (strictIntervalCorrespondence f).IsAssociatedRight g) :
    (IntervalCorrespondence.ofEdge f (𝟙 _)).IsAssociatedRight g := by
  let θ := asIso (pullback.fst f (𝟙 _))
  have hp : θ.hom ≫ f = pullback.snd f (𝟙 _) := by
    change pullback.fst f (𝟙 _) ≫ f = _
    rw [pullback.condition, Category.comp_id]
  have hi (i : Fin 2) :
      𝟙 _ ≫ 𝟙 _ ≫ pullback.fst f (endpoint i) =
        ((SimplicialCorrespondence.edgeEndpointFiberIso f (𝟙 _) i).inv ≫
          pullback.fst _ _) ≫ θ.hom := by
    rw [Category.id_comp, Category.id_comp, Category.assoc]
    exact (by rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
      Iso.inv_hom_id_assoc]; rfl :
      pullback.fst f (endpoint i) = (SimplicialCorrespondence.edgeEndpointFiberIso f (𝟙 _) i).inv ≫
        pullback.fst _ _ ≫ pullback.fst f (𝟙 _))
  have hright :=
    (isAssociatedRight_of_iso (M := IntervalCorrespondence.ofEdge f (𝟙 _))
      (N := strictIntervalCorrespondence f) θ hp (Iso.refl _) (Iso.refl _) (hi 0) (hi 1) hg)
  have he : 𝟙 _ ≫ g ≫ 𝟙 _ = g := by rw [Category.id_comp, Category.comp_id]
  exact (congrArg (IntervalCorrespondence.ofEdge f (𝟙 _)).IsAssociatedRight he).mp hright

/-- Restrict through an arbitrary edge. At the two time faces the domain
is exactly the correspondence used by transport. At a column the same
formula reads the vertical inverse image. -/
private theorem shiftSquare_interval
    (hc : IsCartesianClassifiedBy (pullback.snd q (square e))
      (oppositeOfClassifier (shiftDiagram X e)))
    (a : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) :
    let f := pullback.snd q (a ≫ square e)
    let χ := opFunctor.map a ≫ shiftDiagram X e
    IsCartesianClassifiedBy f (oppositeOfClassifier χ) ∧
      (∀ i : Fin 2, IsCartesianClassifiedBy (pullback.snd f (endpoint i))
        (endpoint i ≫ a ≫ square e ≫ inverseImages X)) ∧
      ∀ {g : correspondenceFiber f 1 ⟶ correspondenceFiber f 0},
        (strictIntervalCorrespondence f).IsAssociatedRight g →
        ∀ {C D : SmallQuasicategory.{u + 1}} {F : C.1 ⟶ D.1},
          opEdgeMap a ≫ shiftDiagram X e = catInfinityEdgeOf F →
          AreEquivalentFunctors g ((SSet.uliftFunctor.{u + 2, u + 1}).map F) := by
  intro f χ
  obtain ⟨_, _, pb⟩ := shiftSquare_face q e a
  have h := hc.classifiesLargeCartesianFibration.of_isPullback pb
  have hw : a ≫ oppositeOfClassifier (shiftDiagram X e) = oppositeOfClassifier χ := by
    rfl
  refine ⟨markedFaceClassifier (hw ▸ h), ?_, ?_⟩
  · intro i
    rw [shiftDiagram_op] at h
    exact markedFaceClassifier (h.of_isPullback (IsPullback.of_hasPullback f (endpoint i)))
  · intro g hg C D F hF
    rw [hw] at h
    exact h.areEquivalentFunctors_edge (𝟙 _) (shiftRight_id f hg) (C := C) (D := D) (F := F) (by
      have hid : opEdgeMap (𝟙 (Δ[1] : SSet.{u + 2})) ≫ opFunctor.map a = opEdgeMap a := by
        unfold opEdgeMap
        rw [Category.assoc, ← opFunctor.map_comp, Category.id_comp]
      unfold χ
      rw [← Category.assoc, hid]
      exact hF)

end
end HigherToposTheory.ShiftSection
