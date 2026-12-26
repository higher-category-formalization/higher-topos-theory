module

import all Examples.CompactSpacesFiniteRetracts
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter7.ToposShape.CompactClassifierCofinality
import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
import all HigherToposTheory.Chapter5.PresentableCorepresentability.CompactRestriction
import HigherToposTheory.Chapter5.PresentableSubcategories
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

open ToposShape PresentableCorepresentability

noncomputable section

private abbrev E := pullback pointedSpacesProjection (𝟙 spaces.{0})
private abbrev p : E ⟶ spaces.{0} := proSpaceClassifierProjection (𝟙 spaces.{0})
private abbrev A := presentableCompactSubcategory spaces.{0} Cardinal.aleph0.{0}
private abbrev t := pullback.fst p A.ι

private def discreteEdge {S T : Type} (f : S → T) : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom f))).edge

private theorem discreteEdge_src {S T : Type} (f : S → T) :
    stdSimplex.δ (1 : Fin 2) ≫ discreteEdge f = SSet.const (spaces.ofKan (discreteKan S)) :=
  (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom f))).δ_one_yonedaEquiv_symm.trans
    (SSet.yonedaEquiv_symm_zero _)

private theorem discreteEdge_tgt {S T : Type} (f : S → T) :
    stdSimplex.δ (0 : Fin 2) ≫ discreteEdge f = SSet.const (spaces.ofKan (discreteKan T)) :=
  (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom f))).δ_zero_yonedaEquiv_symm.trans
    (SSet.yonedaEquiv_symm_zero _)

private theorem liftClassifierEdge {S T : Type} (f : S → T) (z : (Δ[0] : SSet.{1}) ⟶ E)
    (hz : z ≫ p = SSet.const (spaces.ofKan (discreteKan S))) :
    ∃ g : (Δ[1] : SSet.{1}) ⟶ E, stdSimplex.δ (1 : Fin 2) ≫ g = z ∧
      g ≫ p = discreteEdge f := by
  have hp : leftFibrations p := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    leftFibrations_pointedSpacesProjection
  let sq : CommSq z (stdSimplex.δ (1 : Fin 2)) p (discreteEdge f) :=
    ⟨hz.trans (discreteEdge_src f).symm⟩
  obtain ⟨l⟩ := ((leftAnodyneExtensions_initialEndpoint p hp).sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

private theorem compactDiscrete (S : Type) [Finite S] :
    IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} (spaces.ofKan (discreteKan S)) :=
  (isCompactObject_iff_isKappaCompactObject _).1 ((isCompactObject_discreteKan_iff S).2 inferInstance)

/-- The pointed maps from a singleton to a two-point space to a countable discrete space
supply a moving edge in a compact comma. The entire edge extends to a left cone
in the comma over the original noncompact tip. -/
theorem movingCompactClassifierCone_over_nat :
    ∃ x : E _⦋0⦌, p.app (op ⦋0⦌) x = spaces.ofKan (discreteKan ℕ) ∧
      ¬ IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} (p.app (op ⦋0⦌) x) ∧
      ∃ j : (Δ[1] : SSet.{1}) ⟶ pullback t
          (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ E)),
        stdSimplex.δ (1 : Fin 2) ≫ j ≠ stdSimplex.δ (0 : Fin 2) ≫ j ∧
        ∃ r : simplicialLeftCone (Δ[1] : SSet.{1}) ⟶ pullback t
            (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ E)),
          simplicialLeftConeDiagram.app (Δ[1] : SSet.{1}) ≫ r = j := by
  let v := spaces.ofKan (discreteKan PUnit.{1})
  have hv : (onePointSpaceVertex.{0} : (Δ[0] : SSet.{1}) ⟶ spaces.{0}) = SSet.const v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  let u := (simplicialUndercategoryHomEquiv onePointSpaceVertex.{0} (Δ[0] : SSet.{1})).symm
    ⟨SSet.const v, by rw [hv, SSet.comp_const]⟩
  have hu : u ≫ pointedSpacesProjection = SSet.const v := by
    change u ≫ simplicialUndercategoryProjection onePointSpaceVertex.{0} = _
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, SSet.comp_const]
  let z : (Δ[0] : SSet.{1}) ⟶ E := pullback.lift u (SSet.const v) (by simpa only [Category.comp_id] using hu)
  obtain ⟨g, _, hg⟩ := liftClassifierEdge (fun _ : PUnit.{1} ↦ false) z (pullback.lift_snd _ _ _)
  let q := stdSimplex.δ (0 : Fin 2) ≫ g
  have hq : q ≫ p = SSet.const (spaces.ofKan (discreteKan Bool)) := by
    rw [Category.assoc, hg, discreteEdge_tgt]
  obtain ⟨b, hb₀, hb⟩ := liftClassifierEdge (fun b : Bool ↦ if b then (1 : ℕ) else 0) q hq
  let x := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ b)
  let a : (Δ[0] : SSet.{1}) ⟶ E := SSet.const x
  have ha : stdSimplex.δ (0 : Fin 2) ≫ b = a := by
    change _ = SSet.const x
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hx : p.app (op ⦋0⦌) x = spaces.ofKan (discreteKan ℕ) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hb, discreteEdge_tgt, SSet.yonedaEquiv_const]
  refine ⟨x, hx, ?_, ?_⟩
  · rw [hx, ← isCompactObject_iff_isKappaCompactObject, isCompactObject_discreteKan_iff]
    exact not_finite_iff_infinite.2 inferInstance
  let π := simplicialOvercategoryProjection a
  let b' := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ b
  let s := (simplicialOvercategoryHomEquiv a Δ[0]).symm ⟨b', by
    change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ b = a
    rw [← Category.assoc, simplicialJoinStdIso_zero_zero_inr, ha]⟩
  have hs : s ≫ π = q := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ b = q
    rw [← Category.assoc, simplicialJoinStdIso_zero_zero_inl, hb₀]
  have hp : leftFibrations p := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    leftFibrations_pointedSpacesProjection
  let : InnerFibration p := ⟨leftFibrations_le_innerFibrations _ hp⟩
  let : E.Quasicategory := quasicategory_of_innerFibration p
  have hπ := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection a)
  let square : CommSq s (stdSimplex.δ (0 : Fin 2)) π g := ⟨hs⟩
  obtain ⟨l⟩ := ((rightAnodyneExtensions_terminalEndpoint π hπ).sq_hasLift square).exists_lift
  have hgCompact : Subcomplex.range (g ≫ p) ≤ A := by
    apply range_le_fullSubcategory_of_vertices
    rw [hg]
    intro k
    have hk : ∃ i : Fin 2, SSet.yonedaEquiv (stdSimplex.δ i : (Δ[0] : SSet.{1}) ⟶ Δ[1]) = k := by
      refine ⟨(stdSimplex.obj₀Equiv k).rev, ?_⟩
      apply stdSimplex.obj₀Equiv.injective
      generalize stdSimplex.obj₀Equiv k = i
      fin_cases i <;> rfl
    obtain ⟨i, rfl⟩ := hk
    change IsKappaCompactObject Cardinal.aleph0.{0}
      ((discreteEdge _).app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ i)))
    rw [← SSet.yonedaEquiv_comp]
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i, hi⟩
    · subst i
      rw [discreteEdge_tgt, SSet.yonedaEquiv_const]
      exact compactDiscrete Bool
    · have hi' : i = 0 := Subsingleton.elim _ _
      subst i
      change _ = (1 : Fin 2) at hi
      rw [hi, discreteEdge_src, SSet.yonedaEquiv_const]
      exact compactDiscrete PUnit.{1}
  let c := pullback.lift g (A.lift (g ≫ p) hgCompact) (Subcomplex.lift_ι _ _).symm
  let j := pullback.lift c l.l ((pullback.lift_fst _ _ _).trans l.fac_right.symm)
  have hj : j ≫ pullback.fst t π ≫ t ≫ p = discreteEdge (fun _ : PUnit.{1} ↦ false) := by
    have hjc : j ≫ pullback.fst t π = c := pullback.lift_fst _ _ _
    have hcg : c ≫ t = g := pullback.lift_fst _ _ _
    calc
      _ = ((j ≫ pullback.fst t π) ≫ t) ≫ p := by simp only [Category.assoc]
      _ = _ := by rw [hjc, hcg, hg]
  refine ⟨j, ?_, ?_⟩
  · intro he
    have h := congrArg (· ≫ pullback.fst t π ≫ t ≫ p) he
    simp only [Category.assoc, hj, discreteEdge_src, discreteEdge_tgt] at h
    have hvb := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hvb
    have e := congrArg (fun w ↦ (spaces.vertexEquiv w).obj _⦋0⦌) hvb
    simp only [spaces.vertexEquiv_ofKan] at e
    change PUnit.{1} = Bool at e
    have hb : Subsingleton Bool := e ▸ (inferInstance : Subsingleton PUnit.{1})
    exact Bool.false_ne_true (hb.elim _ _)
  · have hid : IsKappaContinuousOfSize.{0, 1} (𝟙 spaces.{0}) Cardinal.aleph0.{0} :=
      ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0,
        fun _ d ↦ admitsSmallColimits_spaces d,
        fun {K} _ _ c hc ↦ (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc⟩
    have hc := (isSmallKappaContinuous_iff_isKappaContinuousOfSize _ _).2 hid
    exact exists_leftCone_of_isKappaCofiltered
      (isKappaCofiltered_compactProSpaceClassifier_over isProSpace_id.isLeftExact hc x)
      ((isKappaSmall_aleph0_iff _).2 inferInstance) j

end

end HigherToposTheory.Examples
