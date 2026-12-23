module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
public import HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpEquivalences
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpEquivalences
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {T S : SSet.{u}} (g : T ⟶ S)
  {X Y : MarkedSSetOver T} (f : X ⟶ Y) (Z : MarkedSSetOver S)

private abbrev markedCartesianBasePush := Over.map (sharp.map g)
private abbrev markedCartesianBasePull := Over.pullback (sharp.map g)

private theorem sharpMapOverPullbackIso_precomp_natural :
    sharpMapOverPrecomp ((markedCartesianBasePush g).map f) Z ≫
      (sharpMapOverPullbackIso X (sharpMappingPullback_isPullback Z g)).hom =
    (sharpMapOverPullbackIso Y (sharpMappingPullback_isPullback Z g)).hom ≫
      sharpMapOverPrecomp f (sharpMappingPullback Z g) := by
  let P := markedCartesianBasePush g
  let Z' := sharpMappingPullback Z g
  let hZ := sharpMappingPullback_isPullback Z g
  let K := (sharpMapOver (P.obj Y) Z : SSet.{u})
  let e := sharpMapOverEquiv K X Z'
  let a := sharpMapOverPrecomp (P.map f) Z
  let b := sharpMapOverPrecomp f Z'
  let u := (sharpMapOverPullbackIso X hZ).hom
  let v := (sharpMapOverPullbackIso Y hZ).hom
  let z := sharpMappingPullbackToOriginal Z g
  have hv := sharpMapOverPullbackEquiv_fst Y hZ (𝟙 K)
  have ha : (e (a ≫ u)).val ≫ z = (sharpMapOverEquiv K (P.obj X) Z a).val := by
    rw [comp_sharpMapOverPullbackIso_hom]
    exact sharpMapOverPullbackEquiv_fst X hZ a
  have hb : (e (v ≫ b)).val ≫ z =
      sharp.obj K ◁ f.left ≫ (sharpMapOverEquiv K (P.obj Y) Z (𝟙 K)).val := by
    rw [sharpMapOverEquiv_precomp, Category.assoc]
    exact congrArg (sharp.obj K ◁ f.left ≫ ·) hv
  have hp : (sharpMapOverEquiv K (P.obj X) Z a).val =
      sharp.obj K ◁ f.left ≫ (sharpMapOverEquiv K (P.obj Y) Z (𝟙 K)).val := by
    have h := sharpMapOverEquiv_precomp (P.map f) Z (𝟙 K)
    change (sharpMapOverEquiv K (P.obj X) Z (𝟙 K ≫ a)).val = _ at h
    rw [Category.id_comp] at h
    exact h
  apply e.injective
  apply Subtype.ext
  apply hZ.hom_ext
  · exact ha.trans (hp.trans hb.symm)
  · exact (e (a ≫ u)).property.trans (e (v ≫ b)).property.symm

/-- The original marked pushforward preserves Cartesian weak
equivalences, tested against the exact pullbacks of marked Cartesian
fibrations. -/
private theorem isCartesianEquivalence_markedCartesianBasePush
    (hf : IsCartesianEquivalence f) : IsCartesianEquivalence ((markedCartesianBasePush g).map f) := by
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp ((markedCartesianBasePush g).map f)).2
  intro W p hp
  let Z := MarkedSSetOver.mk (natural p hp) p
  let Z' := sharpMappingPullback Z g
  have hZ : markedAnodyne.rlp Z.hom := rlp_markedAnodyne_naturalHom hp
  have hZ' : markedAnodyne.rlp Z'.hom :=
    markedAnodyne.rlp.of_isPullback (sharpMappingPullback_isPullback Z g) hZ
  let a := sharpMapOverPrecomp ((markedCartesianBasePush g).map f) Z
  let b := sharpMapOverPrecomp f Z'
  let e := (sharpMapOverPullbackIso X (sharpMappingPullback_isPullback Z g)).hom
  let e' := (sharpMapOverPullbackIso Y (sharpMappingPullback_isPullback Z g)).hom
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp only [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have he : W e := W.of_isIso _
  have he' : W e' := W.of_isIso _
  have hb : W b := geometricWeakEquivalence_sharpMapOver_of_cartesianEquivalence f hf hZ'
  have h : a ≫ e = e' ≫ b := sharpMapOverPullbackIso_precomp_natural g f Z
  have ha : W a := W.of_postcomp _ _ he (h.symm ▸ W.comp_mem _ _ he' hb)
  let : (sharpMapOver ((markedCartesianBasePush g).obj X) Z : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ hZ).1
  let : (sharpMapOver ((markedCartesianBasePush g).obj Y) Z : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ hZ).1
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 ha)

/-- Cartesian base change is right Quillen on the original marked slices. -/
private theorem markedCartesianBaseChange_isQuillenAdjunction
    [ModelCategory (MarkedSSetOver T)] [ModelCategory (MarkedSSetOver S)]
    (hCT : HomotopicalAlgebra.cofibrations (MarkedSSetOver T) = cofibrationsOver T)
    (hCS : HomotopicalAlgebra.cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hWT : weakEquivalences (MarkedSSetOver T) = cartesianEquivalences T)
    (hWS : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S) :
    IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map g)) where
  map_cofibration := by
    intro X Y f hf
    have h : cofibrationsOver T f := hCT ▸ hf
    exact hCS.symm ▸ (show cofibrationsOver S ((markedCartesianBasePush g).map f) from h)
  map_trivialCofibration := by
    intro X Y f hf
    have hc : cofibrationsOver T f := hCT ▸ hf.1
    have hw : cartesianEquivalences T f := hWT ▸ hf.2
    exact ⟨hCS.symm ▸ (show cofibrationsOver S ((markedCartesianBasePush g).map f) from hc),
      hWS.symm ▸ isCartesianEquivalence_markedCartesianBasePush g f hw⟩

end
end HigherToposTheory.MarkedSSet
