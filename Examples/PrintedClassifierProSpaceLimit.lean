module

import all Examples.CompactClassifierCofinality
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.ToposShape.PrintedClassifierProSpaceLimit

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.ToposShape HigherToposTheory.PresentableCorepresentability
open LeanFormalizations.Quasicategories (quasicategory_op quasicategory_ulift_iff)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev singletonToBool := discreteEdge (fun _ : PUnit.{1} ↦ false)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_compactClassifierEdge :
    ∃ g : (Δ[1] : SSet.{1}) ⟶ presentableCompactSlice p Cardinal.aleph0.{0},
      g ≫ t ≫ p = singletonToBool := by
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
  have hcompact : Subcomplex.range (g ≫ p) ≤ A := by
    apply range_le_fullSubcategory_of_vertices
    rw [hg]
    intro k
    have hk : k = SSet.yonedaEquiv (stdSimplex.δ (stdSimplex.obj₀Equiv k).rev) := by
      apply stdSimplex.obj₀Equiv.injective
      generalize stdSimplex.obj₀Equiv k = i
      fin_cases i <;> rfl
    rw [hk]
    change IsKappaCompactObject Cardinal.aleph0.{0}
      (singletonToBool.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ _)))
    rw [← SSet.yonedaEquiv_comp]
    have hcases : stdSimplex.obj₀Equiv k = 0 ∨ stdSimplex.obj₀Equiv k = 1 := by
      generalize stdSimplex.obj₀Equiv k = i
      fin_cases i <;> decide
    cases hcases with
    | inl h =>
      rw [h, show (0 : Fin 2).rev = 1 by decide, discreteEdge_src, SSet.yonedaEquiv_const]
      exact compactDiscrete PUnit.{1}
    | inr h =>
      rw [h, show (1 : Fin 2).rev = 0 by decide, discreteEdge_tgt, SSet.yonedaEquiv_const]
      exact compactDiscrete Bool
  let q := pullback.lift g (A.lift (g ≫ p) hcompact) (Subcomplex.lift_ι _ _).symm
  refine ⟨q, ?_⟩
  change q ≫ pullback.fst p A.ι ≫ p = _
  rwa [← Category.assoc, pullback.lift_fst]

private theorem singleton_bool_proSpaces_noniso :
    ¬ Nonempty (HomotopyCategory.mk
      (spacesToProSpaces.{0}.app (op ⦋0⦌) (spaces.ofKan (discreteKan PUnit.{1}))) ≅
      HomotopyCategory.mk
        (spacesToProSpaces.{0}.app (op ⦋0⦌) (spaces.ofKan (discreteKan Bool)))) := by
  rintro ⟨i⟩
  let ff := spacesToProSpaces_isFullyFaithful.{0}.ordinary.some
  let e : HomotopyCategory.mk (spaces.ofKan (discreteKan PUnit.{1})) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan Bool)) := ff.preimageIso i
  let components : π₀ (discreteKan PUnit.{1}).obj ≃ π₀ (discreteKan Bool).obj :=
    (spacesπ₀.mapIso e).toEquiv
  let equiv : PUnit.{1} ≃ Bool :=
    (π₀DiscreteKanEquiv _).symm.trans (components.trans (π₀DiscreteKanEquiv _))
  exact Bool.false_ne_true (equiv.symm.injective (Subsingleton.elim _ _))

set_option backward.isDefEq.respectTransparency false in
/-- The small compact classifier of the identity pro-space has an edge whose two
represented stages are nonisomorphic. The limit cone has the identity pro-space as apex. -/
theorem printedClassifier_identity_movingLimit :
    ∃ (I : SSet.{0})
      (q : simplicialLeftCone ((SSet.uliftFunctor.{1, 0}).obj I) ⟶ proSpaces.{0})
      (g : (Δ[1] : SSet.{1}) ⟶ (SSet.uliftFunctor.{1, 0}).obj I),
      IsLimitDiagram q ∧
      q.app (op ⦋0⦌) (simplicialLeftConeVertex _) = proVertex (𝟙 spaces.{0}) isProSpace_id ∧
      ¬ Nonempty (HomotopyCategory.mk
        ((g ≫ simplicialLeftConeDiagram.app _ ≫ q).app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)))) ≅
        HomotopyCategory.mk
          ((g ≫ simplicialLeftConeDiagram.app _ ≫ q).app
            (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))))) := by
  have hid : IsKappaContinuousOfSize.{0, 1} (𝟙 spaces.{0}) Cardinal.aleph0.{0} :=
    ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0,
      fun _ d ↦ admitsSmallColimits_spaces d,
      fun {K} _ _ c hc ↦ (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc⟩
  have hc := (isSmallKappaContinuous_iff_isKappaContinuousOfSize _ _).2 hid
  obtain ⟨I, j, q, hI, hj, _, _, _, hbase, hlim, _, hapex⟩ :=
    isProSpace_id.exists_small_limitCone_printedClassifier hc
  let e := j ≫ t
  let r := simplicialLeftConeFunctor.map e ≫ q
  obtain ⟨a, ha⟩ := exists_compactClassifierEdge
  let : I.op.Quasicategory := hI.1
  let hI' : I.op.op.Quasicategory := quasicategory_op
  let : I.Quasicategory := @quasicategory_of_iso _ _ (opFunctorCompOpFunctorIso.app I).symm hI'
  let : ((SSet.uliftFunctor.{1, 0}).obj I).Quasicategory := (quasicategory_ulift_iff I).2 inferInstance
  let T := presentableCompactSlice p Cardinal.aleph0.{0}
  let : T.op.Quasicategory := (isKappaCofiltered_compactProSpaceClassifier isProSpace_id.isLeftExact hc).1
  let hT : T.op.op.Quasicategory := quasicategory_op
  let : T.Quasicategory := @quasicategory_of_iso _ _ (opFunctorCompOpFunctorIso.app T).symm hT
  obtain ⟨k, _, hk⟩ := (categoricalEquivalences_iff_exists_inverse j).1 hj
  let g := a ≫ k
  have hg : AreHomotopic (g ≫ (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj I) ≫ r))
      (singletonToBool ≫ spacesToProSpaces) := by
    have hb : simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{1, 0}).obj I) ≫ r =
        (e ≫ p) ≫ spacesToProSpaces := hbase
    rw [hb]
    have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hk).comp_left a
    have h' := h.comp_right (t ≫ p ≫ spacesToProSpaces)
    have h'' : a ≫ t ≫ p ≫ spacesToProSpaces = singletonToBool ≫ spacesToProSpaces := by
      rw [← Category.assoc, ← Category.assoc, Category.assoc a t p, ha]
    simpa only [g, e, Category.assoc, Category.id_comp, h''] using h'
  refine ⟨I, r, g, hlim, hapex, ?_⟩
  rintro ⟨i⟩
  let x : (Δ[1] : SSet.{1}) _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))
  let y : (Δ[1] : SSet.{1}) _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))
  obtain ⟨hx⟩ := hg.nonempty_vertex_iso x
  obtain ⟨hy⟩ := hg.nonempty_vertex_iso y
  have hsource : (singletonToBool ≫ spacesToProSpaces).app (op ⦋0⦌) x =
      spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan PUnit.{1})) := by
    dsimp only [x]
    rw [← SSet.yonedaEquiv_comp, ← Category.assoc, discreteEdge_src,
      SSet.const_comp, SSet.yonedaEquiv_const]
  have htarget : (singletonToBool ≫ spacesToProSpaces).app (op ⦋0⦌) y =
      spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan Bool)) := by
    dsimp only [y]
    rw [← SSet.yonedaEquiv_comp, ← Category.assoc, discreteEdge_tgt,
      SSet.const_comp, SSet.yonedaEquiv_const]
  rw [hsource] at hx
  rw [htarget] at hy
  exact singleton_bool_proSpaces_noniso ⟨hx.symm ≪≫ i ≪≫ hy⟩

end

end HigherToposTheory.Examples
