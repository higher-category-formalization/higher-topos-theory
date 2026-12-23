module

public import HigherToposTheory.Chapter6.GroupoidRealizationSquare
import all HigherToposTheory.Chapter6.SpacesCartesianRealization
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import HigherToposTheory.Chapter4.SpacesColimitExistence
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects

/-!
# Effective groupoid objects in spaces

[HTT Corollary 6.1.3.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=574),
printed p. 556. For a realization of a groupoid object, apply Cartesian
realization to its terminal shift (HTT 6.1.3.17). The square at degree zero
is the criterion of HTT 6.1.2.11 for the given augmentation to be a Čech nerve.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Join

universe u

namespace HigherToposTheory

noncomputable section

private abbrev OrdinalIndex := (AsSmall.{u} SimplexCategory)ᵒᵖ
private abbrev Lift := SSet.uliftFunctor.{u + 1, u}

private def raiseOrdinal : OrdinalIndex.{u} ⥤ OrdinalIndex.{u + 1} :=
  (AsSmall.down ⋙ AsSmall.up).op

private def lowerOrdinal : OrdinalIndex.{u + 1} ⥤ OrdinalIndex.{u} :=
  (AsSmall.down ⋙ AsSmall.up).op

private def liftedOrdinalNerve : Lift.obj (nerve OrdinalIndex.{u}) ≅ nerve OrdinalIndex.{u + 1} where
  hom :=
    { app := fun _ ↦ ↾fun x ↦ x.down ⋙ raiseOrdinal
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun x ↦ ULift.up (x ⋙ lowerOrdinal)
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    ext d x
    apply ULift.ext
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  inv_hom_id := by
    ext d x
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)

private abbrev ordinaryIndexComparison :
    Lift.obj (nerve OrdinalIndex.{u}) ≅ (simplexCategoryNerve.{u + 1}).op :=
  liftedOrdinalNerve ≪≫ TerminalShift.indexIso

private abbrev augmentationChart : Lift.obj (nerve (OrdinaryRightCone OrdinalIndex.{u})) ≅
    augmentedSimplicialObjectIndex.{u + 1} :=
  liftedOrdinaryRightConeIso OrdinalIndex.{u} ≪≫
    simplicialRightConeFunctor.mapIso ordinaryIndexComparison ≪≫ simplicialObjectAugmentationIso

set_option backward.isDefEq.respectTransparency false in
private theorem augmentationChart_base :
    Lift.map (nerveMap (OrdinaryRightCone.incl OrdinalIndex.{u})) ≫
      augmentationChart.{u}.hom = ordinaryIndexComparison.{u}.hom ≫
        simplicialObjectAugmentationInclusion := by
  let e := ordinaryIndexComparison.{u}
  have hn : simplicialRightConeDiagram.app _ ≫ (simplicialRightConeFunctor.mapIso e).hom =
      e.hom ≫ simplicialRightConeDiagram.app _ := (simplicialRightConeDiagram.naturality e.hom).symm
  change Lift.map (nerveMap (OrdinaryRightCone.incl OrdinalIndex.{u})) ≫
      ((liftedOrdinaryRightConeIso _).hom ≫ _ ≫ _) = _
  rw [← Category.assoc, liftedOrdinaryRightConeIso_base, ← Category.assoc, hn, Category.assoc]
  exact congrArg (e.hom ≫ ·) simplicialObjectAugmentationIso_inl

set_option backward.isDefEq.respectTransparency false in
private theorem augmentationChart_apex :
    (uliftStdIso.{u, u+1} ⦋0⦌).inv ≫ Lift.map
      (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex OrdinalIndex.{u})) :
        (Δ[0] : SSet.{u}) ⟶ _) ≫ augmentationChart.{u}.hom =
      simplicialObjectAugmentationPoint := by
  have hp : Lift.map (simplicialRightConePoint.app (nerve OrdinalIndex.{u})) ≫
        (uliftJoinStdIso.{u, u+1} (nerve OrdinalIndex.{u}) ⦋0⦌).hom =
      (uliftStdIso.{u, u+1} ⦋0⦌).hom ≫
        simplicialRightConePoint.app (Lift.obj (nerve OrdinalIndex.{u})) := by
    rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc]
    exact (congrArg (· ≫ _) (uliftJoinIso_inr.{u, u+1} (nerve OrdinalIndex.{u})
      (Δ[0] : SSet.{u}))).trans
        (simplicialJoinInr_naturality (𝟙 _) (uliftStdIso ⦋0⦌).hom)
  let e := ordinaryIndexComparison.{u}
  let v : (Δ[0] : SSet.{u}) ⟶ nerve (OrdinaryRightCone OrdinalIndex.{u}) :=
    SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex OrdinalIndex.{u}))
  have hv : (uliftStdIso.{u, u+1} ⦋0⦌).inv ≫ Lift.map v ≫
      (liftedOrdinaryRightConeIso OrdinalIndex.{u}).hom =
        simplicialRightConePoint.app (Lift.obj (nerve OrdinalIndex.{u})) := by
    change (uliftStdIso.{u, u+1} ⦋0⦌).inv ≫ Lift.map v ≫
      Lift.map (OrdinaryRightCone.nerveIso OrdinalIndex.{u}).hom ≫
        (uliftJoinStdIso (nerve OrdinalIndex.{u}) ⦋0⦌).hom = _
    rw [← Category.assoc (Lift.map v), ← Functor.map_comp,
      show v ≫ (OrdinaryRightCone.nerveIso OrdinalIndex.{u}).hom = _ from
        OrdinaryRightCone.nerveIso_hom_apex _, hp, Iso.inv_hom_id_assoc]
  have hn : simplicialRightConePoint.app _ ≫ (simplicialRightConeFunctor.mapIso e).hom =
      simplicialRightConePoint.app (simplexCategoryNerve.{u+1}).op := by
    have h := (simplicialRightConePoint.naturality e.hom).symm
    refine h.trans ?_
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  change (uliftStdIso.{u, u+1} ⦋0⦌).inv ≫ Lift.map v ≫
    ((liftedOrdinaryRightConeIso OrdinalIndex.{u}).hom ≫
      (simplicialRightConeFunctor.mapIso e).hom ≫ simplicialObjectAugmentationIso.hom) = _
  calc
    _ = simplicialRightConePoint.app (Lift.obj (nerve OrdinalIndex.{u})) ≫
        (simplicialRightConeFunctor.mapIso e).hom ≫ simplicialObjectAugmentationIso.hom := by
      simpa only [Category.assoc] using
        congrArg (fun z ↦ z ≫ (simplicialRightConeFunctor.mapIso e).hom ≫
          simplicialObjectAugmentationIso.hom) hv
    _ = _ := by
      rw [← Category.assoc, hn]
      exact simplicialObjectAugmentationIso_inr

private abbrev degreeZero : OrdinalIndex.{u} := op (AsSmall.up.obj ⦋0⦌)

set_option backward.isDefEq.respectTransparency false in
private theorem augmentationChart_edge :
    liftedNerveEdgeHom ((OrdinaryRightCone.apexIsTerminal OrdinalIndex.{u}).from
        (Join.left degreeZero.{u})) ≫ augmentationChart.{u}.hom =
      augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) := by
  let k := liftedNerveEdgeHom ((OrdinaryRightCone.apexIsTerminal OrdinalIndex.{u}).from
    (Join.left degreeZero.{u}))
  let m := augmentationChart.{u}.hom
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ k ≫ m = simplicialObjectAugmentationPoint := by
    let v : (Δ[0] : SSet.{u}) ⟶ nerve (OrdinaryRightCone OrdinalIndex.{u}) :=
      SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex OrdinalIndex.{u}))
    have hv : stdSimplex.δ (0 : Fin 2) ≫ k = (uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ Lift.map v := by
      apply SSet.yonedaEquiv.injective
      apply ULift.ext
      exact ComposableArrows.ext₀ rfl
    rw [← Category.assoc, hv, Category.assoc]
    exact augmentationChart_apex
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ k ≫ m =
      SSet.const (nerveEquiv.symm (op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :
        (AsSmall.{u+1} AugmentedSimplexCategory)ᵒᵖ)) := by
    let v := (uliftStdIso.{u, u+1} ⦋0⦌).inv ≫
      Lift.map (SSet.const (nerveEquiv.symm degreeZero.{u}) :
        (Δ[0] : SSet.{u}) ⟶ nerve OrdinalIndex.{u})
    have hv : stdSimplex.δ (1 : Fin 2) ≫ k =
        v ≫ Lift.map (nerveMap (OrdinaryRightCone.incl OrdinalIndex.{u})) := by
      apply SSet.yonedaEquiv.injective
      apply ULift.ext
      exact ComposableArrows.ext₀ rfl
    rw [← Category.assoc, hv, Category.assoc, augmentationChart_base]
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl
  apply (SSet.yonedaEquiv (n := ⦋1⦌)).injective
  let w := SSet.yonedaEquiv (k ≫ m)
  have hwy : SSet.yonedaEquiv.symm w = k ≫ m := Equiv.symm_apply_apply _ _
  have hw₀ := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) h₀
  have hw₁ := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) h₁
  rw [← hwy, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
    simplicialObjectAugmentationPoint, SSet.yonedaEquiv_const] at hw₀
  rw [← hwy, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_const] at hw₁
  change w = SSet.yonedaEquiv (augmentedEdgeToEmpty _)
  rw [augmentedEdgeToEmpty, Equiv.apply_symm_apply]
  have hleft := congrArg (fun x : (augmentedSimplicialObjectIndex.{u+1}) _⦋0⦌ ↦ x.obj 0) hw₁
  have hright : w.right = op (AsSmall.up.obj WithInitial.star) :=
    congrArg (fun x : (augmentedSimplicialObjectIndex.{u+1}) _⦋0⦌ ↦ x.obj 0) hw₀
  exact ComposableArrows.ext₁ hleft hright
    ((augmentedEmptyIsTerminal.ofIso (eqToIso hright.symm)).hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The original degree-one square of any supplied geometric realization of a
groupoid object in spaces is a pullback. -/
theorem IsGeometricRealization.isLimitDiagram_augmentationPullbackSquare_spaces
    {U : SimplicialObjectIn spaces.{u}} {V : AugmentedSimplicialObjectIn spaces.{u}}
    (hV : IsGeometricRealization U V) (hU : IsGroupoidObject U) :
    IsLimitDiagram (augmentationPullbackSquare V) := by
  let s := augmentationChart.{u}.hom ≫ V.decalageTransformation
  let e := simplicialRightConeFunctor.mapIso ordinaryIndexComparison.{u}
  let R := liftedOrdinaryRightConeIso OrdinalIndex.{u}
  have he : R.inv ≫ s =
      e.hom ≫ simplicialObjectAugmentationIso.hom ≫ V.decalageTransformation := by
    change R.inv ≫ augmentationChart.{u}.hom ≫ V.decalageTransformation = _
    rw [show augmentationChart.{u} = R ≪≫ e ≪≫ simplicialObjectAugmentationIso from rfl]
    simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  have h₀ : IsColimitDiagram ((liftedOrdinaryRightConeIso OrdinalIndex.{u}).inv ≫ s ≫
      arrowEndpoint spaces.{u} 0) := by
    change IsColimitDiagram (R.inv ≫ s ≫ arrowEndpoint spaces.{u} 0)
    rw [← Category.assoc, he]
    simp only [Category.assoc, V.decalageTransformation_comp_arrowEndpoint_zero]
    exact (isColimitDiagram_iff_of_iso ordinaryIndexComparison.{u}
      (augmentedSimplicialObjectConeEquiv spaces.{u} V.decalage)).1 V.isGeometricRealization_decalage.2
  have h₁ : IsColimitDiagram ((liftedOrdinaryRightConeIso OrdinalIndex.{u}).inv ≫ s ≫
      arrowEndpoint spaces.{u} 1) := by
    change IsColimitDiagram (R.inv ≫ s ≫ arrowEndpoint spaces.{u} 1)
    rw [← Category.assoc, he]
    simp only [Category.assoc, V.decalageTransformation_comp_arrowEndpoint_one]
    exact (isColimitDiagram_iff_of_iso ordinaryIndexComparison.{u}
      (augmentedSimplicialObjectConeEquiv spaces.{u} V)).1 hV.2
  have hCart : IsCartesianTransformation
      (Lift.map (nerveMap (OrdinaryRightCone.incl OrdinalIndex.{u})) ≫ s) := by
    change IsCartesianTransformation (_ ≫ augmentationChart.{u}.hom ≫ V.decalageTransformation)
    rw [← Category.assoc, augmentationChart_base, Category.assoc,
      V.decalageTransformation_restrict]
    apply (isCartesianTransformation_iff_cartesianEdges _).2
    intro f
    exact (isCartesianTransformation_iff_cartesianEdges _).1
      (SimplicialObjectIn.isCartesianTransformation_terminalShift (hV.1.symm ▸ hU))
        (f ≫ ordinaryIndexComparison.{u}.hom)
  apply (V.isCartesianEdge_decalage_augmentation_iff).1
  have h := isCartesianEdge_liftedNerveCocone_spaces s h₀ h₁ hCart degreeZero.{u}
  change IsCartesianEdge _ (_ ≫ augmentationChart.{u}.hom ≫ V.decalageTransformation) at h
  rw [← Category.assoc, augmentationChart_edge] at h
  exact h

/-- The supplied geometric realization of a groupoid object in spaces is its
Čech nerve. -/
theorem IsGeometricRealization.isCechNerve_spaces
    {U : SimplicialObjectIn spaces.{u}} {V : AugmentedSimplicialObjectIn spaces.{u}}
    (hV : IsGeometricRealization U V) (hU : IsGroupoidObject U) : IsCechNerve V :=
  (isCechNerve_iff V).2 ⟨hV.1.symm ▸ hU, hV.isLimitDiagram_augmentationPullbackSquare_spaces hU⟩

/-- HTT Corollary 6.1.3.20. Every groupoid object in the Book's actual
infinity-category of spaces is effective. -/
theorem htt61320 (U : SimplicialObjectIn spaces.{u}) (hU : IsGroupoidObject U) :
    IsEffectiveGroupoid U := by
  let K := (simplexCategoryNerve.{u + 1}).op
  let : FunctorToTypes.Small.{u} (Lift.obj (nerve OrdinalIndex.{u})) := fun _ ↦ inferInstanceAs
    (Small.{u} (ULift.{u+1} ((nerve OrdinalIndex.{u}).obj _)))
  let : FunctorToTypes.Small.{u} K := fun d ↦ small_of_injective
    (f := ordinaryIndexComparison.{u}.inv.app d)
    ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1
      (inferInstance : Mono ordinaryIndexComparison.{u}.inv) d))
  obtain ⟨q, hq, hcolim⟩ := exists_colimitDiagram_spaces U
  let V := (augmentedSimplicialObjectConeEquiv spaces.{u}).symm q
  have hqV : augmentedSimplicialObjectConeEquiv spaces.{u} V = q := Equiv.apply_symm_apply _ _
  have hV : IsGeometricRealization U V := by
    refine ⟨?_, hqV.symm ▸ hcolim⟩
    rw [← augmentedSimplicialObjectConeEquiv_inl, hqV]
    exact hq
  exact ⟨V, hV, hV.isCechNerve_spaces hU⟩

end
end HigherToposTheory
