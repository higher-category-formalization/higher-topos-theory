module

import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter1.TopologicalEquivalences
import all HigherToposTheory.Chapter1.SingularWeakEquivalences
import all HigherToposTheory.Chapter1.CoherentRealizationHoms
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

open CategoryTheory BraidedCategory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.NativeCoherentOpposite (opHom)
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private abbrev U := SSet.uliftFunctor.{u+1,u}

set_option backward.isDefEq.respectTransparency false in
private def relativeHomTransformation {A B D : SmallSimplicialCategory.{u}}
    (j : A ⟶ B) (i : B ⟶ D) (a : B) :
    (restrictedHomPresheaf j a).Transformation (restrictedHomPresheaf (j ≫ i) (i.obj a)) := by
  apply SimplicialPresheaf.Transformation.ofAction (fun x ↦ i.map (j.obj x) a)
  intro x y
  rw [restrictedHomPresheaf_action, restrictedHomPresheaf_action]
  change (j.map x y ▷ _) ≫ eComp SSet.{u} (j.obj x) (j.obj y) a ≫ i.map (j.obj x) a =
    _ ◁ i.map (j.obj y) a ≫ ((j.map x y ≫ i.map (j.obj x) (j.obj y)) ▷ _) ≫ _
  rw [i.map_comp, tensorHom_def', ← Category.assoc (j.map x y ▷ _),
    MonoidalCategory.whisker_exchange, Category.assoc]
  rw [comp_whiskerRight, Category.assoc]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc (i.map (j.obj x) (j.obj y)), ← whisker_exchange_assoc (j.map x y)]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem relativeHomTransformation_value {A B D : SmallSimplicialCategory.{u}}
    (j : A ⟶ B) (i : B ⟶ D) (a : B) (x : A) :
    SimplicialPresheaf.Transformation.mapValue (relativeHomTransformation j i a) x = i.map (j.obj x) a :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem relative_printedHomDiagram {A B D : SmallSimplicialCategory.{u}} (j : A ⟶ B) (i : B ⟶ D)
    (a : B) (hB : ∀ x, (x ⟶[SSet.{u}] a).KanComplex)
    (hD : ∀ x : D, (x ⟶[SSet.{u}] i.obj a).KanComplex)
    (hf : ∀ x : A, simplicialGeometricWeakEquivalences (i.map (j.obj x) a)) :
    AreHomotopic
      (U.map (simplicialNerveFunctor.map (opHom j)) ≫ liftedSimplicialNerveMap
        (kanLabel (coherentRepresentableDiagram a).presheaf hB))
      (U.map (simplicialNerveFunctor.map (opHom (j ≫ i))) ≫ liftedSimplicialNerveMap
        (kanLabel (coherentRepresentableDiagram (i.obj a)).presheaf hD)) := by
  rw [liftedNerve_precomp, kanLabel_precomp, liftedNerve_precomp, kanLabel_precomp]
  apply kanLabelPrism_homotopic _ _ (relativeHomTransformation j i a)
  intro x
  rw [relativeHomTransformation_value]
  exact hf x

set_option backward.isDefEq.respectTransparency false in
private theorem singularMap_geometric_at {K T : SSet.{u+1}} [K.Quasicategory] [T.Quasicategory]
    (G : K ⟶ T) (x y : K _⦋0⦌)
    (hf : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap G x y)) :
    simplicialGeometricWeakEquivalences
      ((singularMap G).map (realizationSingularCovariantObject y) (realizationSingularCovariantObject x)) := by
  let g := SSet.opFunctor.map G
  let : K.op.Quasicategory := quasicategory_op
  let : T.op.Quasicategory := quasicategory_op
  let a : K.op _⦋0⦌ := SSet.opObjEquiv.symm y
  let b : K.op _⦋0⦌ := SSet.opObjEquiv.symm x
  have hOp : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap g a b) := by
    apply geometric_rightMappingSpaceMap_of_op
    let e := SSet.opFunctorCompOpFunctorIso.app K
    let e' := SSet.opFunctorCompOpFunctorIso.app T
    have hh : SSet.opFunctor.map g ≫ e'.hom = e.hom ≫ G :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality G
    apply (geometric_rightMappingSpaceMap_iff_iso_square _ _ e e' hh _ _).2
    exact hf
  let J := topologicalCoherentRealization.map g
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap g a b
  rw [geometric_iff_shared_rightMappingSpaceMap] at hOp
  let Q := toSimplicialGeometricHomotopyCategory
  have hm : IsIso (Q.map m) := Localization.inverts Q simplicialGeometricWeakEquivalences m hOp
  have hn := rightMappingSpaceHomotopyIso_naturality g a b
  have hi : IsIso (homotopyHomMap g (x := a) (y := b) rfl rfl) := by
    apply (isIso_comp_left_iff (rightMappingSpaceHomotopyIso a b).hom _).1
    exact hn ▸ inferInstanceAs (IsIso (Q.map m ≫
      (rightMappingSpaceHomotopyIso (g.app (op ⦋0⦌) a) (g.app (op ⦋0⦌) b)).hom))
  change simplicialGeometricWeakEquivalences (cgSingular.map
    (J.map (realizationSingularCovariantObject y) (realizationSingularCovariantObject x)))
  apply (cgSingular_weakEquivalence_iff _).2
  change cgWeakEquivalences (cgGeometricRealization.map ((coherentRealization.map g).map
    (realizationSingularCovariantObject y) (realizationSingularCovariantObject x)))
  apply (cgGeometricRealization_weakEquivalence_iff _).2
  unfold homotopyHomMap LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap LeanFormalizations.Quasicategories.RightMappingComparison.homMap at hi
  rw [Functor.map_comp, isIso_comp_right_iff] at hi
  let m₀ := (coherentRealization.map g).map (realizationSingularCovariantObject y)
    (realizationSingularCovariantObject x)
  let : IsIso (Q.map m₀) := hi
  exact geometric_of_isIso_H_map m₀

set_option backward.isDefEq.respectTransparency false in
/-- Coherent relative Yoneda comparison only requires the comparison on
native mapping spaces from the representing vertex to the original base. -/
theorem covariantYonedaRestriction_homotopic_on_base {W K T : SSet.{u+1}} [K.Quasicategory]
    [T.Quasicategory] (b : W ⟶ K) (G : K ⟶ T) (x : K _⦋0⦌)
    (hf : ∀ w : W _⦋0⦌, simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap G x (b.app (op ⦋0⦌) w))) :
    AreHomotopic (U.map b ≫ printedCovariantYonedaRestriction x)
      (U.map (b ≫ G) ≫ printedCovariantYonedaRestriction (G.app (op ⦋0⦌) x)) := by
  let a := realizationSingularCovariantObject x
  let i := singularMap G
  let j := singularMap b
  have hi (w : realizationSingularCategory W.op) :
      simplicialGeometricWeakEquivalences (i.map (j.obj w) a) := by
    let e := coherentRealizationObjectsIso.{u+1}
    let w' : W _⦋0⦌ := SSet.opObjEquiv (e.hom.app W.op w)
    have hw : realizationSingularCovariantObject w' = w := by
      change e.inv.app W.op (SSet.opObjEquiv.symm (SSet.opObjEquiv (e.hom.app W.op w))) = w
      rw [Equiv.symm_apply_apply, Iso.hom_inv_id_app_apply]
    rw [← hw, singularMap_vertex]
    exact singularMap_geometric_at G x (b.app (op ⦋0⦌) w') (hf w')
  have h := relative_printedHomDiagram j i a
    (fun z ↦ realizationSingularCategory_kan K.op z a)
    (fun z ↦ realizationSingularCategory_kan T.op z _)
    hi
  have hn := h.comp_left (covariantLabelIndex W)
  rw [printedCovariantYonedaRestriction_eq_label, printedCovariantYonedaRestriction_eq_label,
    ← Category.assoc, covariantLabelIndex_natural b, Category.assoc,
    ← Category.assoc (U.map (b ≫ G)), covariantLabelIndex_natural (b ≫ G), Category.assoc]
  have he : i.obj a = realizationSingularCovariantObject (G.app (op ⦋0⦌) x) :=
    singularMap_vertex G x
  have hji : singularMap (b ≫ G) = j ≫ i := by
    simp only [singularMap, CategoryTheory.Functor.map_comp]
    rfl
  rw [← he, hji]
  exact hn

end
end HigherToposTheory.PresentableRepresentability
