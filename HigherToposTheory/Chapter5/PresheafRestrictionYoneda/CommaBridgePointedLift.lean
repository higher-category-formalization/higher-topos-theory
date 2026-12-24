module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaBridgeClassifierChart
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaBridgeOrdinary
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaIdentitySource
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTargetTransport
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PresheafYonedaChange
import all HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter4.PointedEvaluationTriangles
import all LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import HigherToposTheory.Chapter2.NerveSimplices

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u v

namespace HigherToposTheory.presheaves

noncomputable section

private abbrev W := (Δ[0] : SSet.{u + 1})
private abbrev II := (Δ[1] : SSet.{u + 1})
private abbrev oppPoint := HigherToposTheory.RelativeNerve.rightSpacesPoint.{u}
private abbrev oppSliceIso := HigherToposTheory.RelativeNerve.pointedSpacesSliceOppositeIso.{u}
private abbrev oppNerveIso := simplicialNerveOppositeIso KanCat.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem ambientPointChart_eval {X Y K T : SSet.{v}}
    (e : X ≅ Y) (p : K ⟶ X) (q : K ⟶ Y) (h : p ≫ e.hom = q)
    (m : T ⟶ simplicialOvercategory p) :
    let a := simplicialOvercategoryIsoShared p ≪≫ ambientOvercategoryIso e p q h ≪≫
      (simplicialOvercategoryIsoShared q).symm
    (simplicialOvercategoryHomEquiv q T (m ≫ a.hom)).val =
      (simplicialOvercategoryHomEquiv p T m).val ≫ e.hom := by
  subst q
  intro a
  let E := (simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk p)
  let E' := (simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk (p ≫ e.hom))
  let M := E.symm (m ≫ (simplicialOvercategoryIsoShared p).hom)
  rw [← simplicialOvercategoryIsoShared_homEquiv]
  simp only [a, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  rw [ambientOvercategoryIso_hom e p _ rfl, eqToHom_refl, Category.comp_id, ← Category.assoc m]
  have he := leftJoinExtensionsPostcomp_homEquiv p e.hom M
  change E M ≫ _ = E' _ at he
  rw [Equiv.apply_symm_apply] at he
  change (E'.symm ((m ≫ (simplicialOvercategoryIsoShared p).hom) ≫
    leftJoinExtensionsPostcomp p e.hom)).right = _
  rw [he, Equiv.symm_apply_apply]
  have hm := simplicialOvercategoryIsoShared_homEquiv p m
  exact congrArg (· ≫ e.hom) hm

private abbrev reverseClassifier {A : SSet.{u}} (x : A _⦋0⦌) :=
  (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ opFunctor.map (targetClassifierPoint x) ≫ oppSliceIso.hom

private abbrev endoSpace {A : SSet.{u}} (x : A _⦋0⦌) : KanCat.{u} :=
  (printedYonedaEvaluationLabel x).obj (printedYonedaObject x)

private abbrev identityPoint {A : SSet.{u}} (x : A _⦋0⦌) : onePointSpace.{u} ⟶ endoSpace x :=
  (eHomEquiv SSet.{u}).symm (eId SSet.{u} (printedYonedaObject x) ≫
    (unitNatIso.app (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject x)).hom)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private theorem reversedClassifier_arrow {A : SSet.{u}} (x : A _⦋0⦌) :
    (simplicialJoinStdIso.{u + 1} 0 0).inv ≫
      (simplicialOvercategoryHomEquiv oppPoint W (reverseClassifier x)).val =
      ordinaryEdge (identityPoint x).op := by
  let v := (stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ opFunctor.map (targetClassifierPoint x) ≫
    liftedSliceToOpposite.inv
  have hv : v ≫ liftedPointSliceIso.hom = reverseClassifier x := by
    simp only [v, reverseClassifier, liftedSliceToOpposite, Iso.trans_inv, Iso.symm_inv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have he := ambientPointChart_eval liftedNerveIso liftedPoint oppPoint
    liftedPoint_to_rightSpacesPoint v
  change (simplicialOvercategoryHomEquiv oppPoint W (v ≫ liftedPointSliceIso.hom)).val =
    (simplicialOvercategoryHomEquiv liftedPoint W v).val ≫ liftedNerveIso.hom at he
  rw [hv] at he
  rw [he, ← Category.assoc, printedClassifierPoint_reverse_identity]
  let a := printedYonedaObject x
  let U := SSet.uliftFunctor.{u + 1, u}
  let p : 𝟙_ SSet.{u} ⟶ op (endoSpace x) ⟶[SSet.{u}] op onePointSpace :=
    eId SSet.{u} a ≫ (unitNatIso.app (a ⟶[SSet.{u}] a)).hom
  have hp : (eHomEquiv SSet.{u}).symm p = (identityPoint x).op := rfl
  change (coherentNerveEdgeOfPoint (C := coherentOppositeSpaces.{u}) (b := op (endoSpace x))
    (c := op onePointSpace) (Functor.LaxMonoidal.ε U ≫ U.map (eId SSet.{u} a) ≫
      U.map (unitNatIso.app (a ⟶[SSet.{u}] a)).hom)).val ≫ liftedNerveIso.hom = _
  have hU : Functor.LaxMonoidal.ε U ≫ U.map (eId SSet.{u} a) ≫
      U.map (unitNatIso.app (a ⟶[SSet.{u}] a)).hom = Functor.LaxMonoidal.ε U ≫ U.map p := by
    rw [← Functor.map_comp]
  erw [hU]
  exact (liftedNerveEdgeOfPoint p).trans (congrArg ordinaryEdge hp)

variable {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌)

private abbrev rawMixedSource := (collageLabel f).obj
  (SimplicialEnrichedCollage.source (pairMap f) (originalPairObject x x))

private abbrev rawMixedTarget := (collageLabel f).obj
  (SimplicialEnrichedCollage.target (pairMap f) ((pairMap f).obj (originalPairObject x x)))

private abbrev literalMixedPoint :
    𝟙_ SSet.{u} ⟶ rawMixedSource f x ⟶[SSet.{u}] rawMixedTarget f x :=
  let a := originalPairObject x x
  let F := pairMap f
  SimplicialEnrichedCollage.mixedEdge F a ≫
    (collageLabel f).map (SimplicialEnrichedCollage.source F a) (SimplicialEnrichedCollage.target F (F.obj a))

private theorem rawMixedSource_eq : rawMixedSource f x = endoSpace x := rfl

private theorem rawMixedTarget_eq : rawMixedTarget f x = endoSpace (imageVertex f x) := by
  apply ObjectProperty.FullSubcategory.ext
  let a := printedYonedaObject x
  let b := (realizationSingularMap f).obj a
  change (b ⟶[SSet.{u}] b) = (printedYonedaObject (imageVertex f x) ⟶[SSet.{u}] printedYonedaObject (imageVertex f x))
  have h : b = printedYonedaObject (imageVertex f x) := realizationSingularMap_object f x
  rw [h]

private abbrev mixedArrow : endoSpace x ⟶ endoSpace (imageVertex f x) :=
  eqToHom (rawMixedSource_eq f x).symm ≫ (eHomEquiv SSet.{u}).symm (literalMixedPoint f x) ≫
    eqToHom (rawMixedTarget_eq f x)

private theorem ordinaryEdge_eqToHom {a b c d : KanCat.{u}} (h₀ : a = c) (h₁ : b = d)
    (g : a ⟶ b) : ordinaryEdge g = ordinaryEdge (eqToHom h₀.symm ≫ g ≫ eqToHom h₁) := by
  subst c d
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem identityBridge_ordinary :
    identityBridge f x = ordinaryEdge (mixedArrow f x) := by
  rw [printedCommaIdentityBridge_eq]
  have h := liftedLabelEdgeOfPoint (SimplicialEnrichedCollage.mixedEdge (pairMap f)
    (originalPairObject x x)) (collageLabel f)
  exact h.trans (ordinaryEdge_eqToHom (rawMixedSource_eq f x) (rawMixedTarget_eq f x) _)

private theorem identityPoint_hom {A : SSet.{u}} (x : A _⦋0⦌) :
    (identityPoint x).hom = eId SSet.{u} (printedYonedaObject x) := by
  let a := printedYonedaObject x
  change uncurry' (eId SSet.{u} a ≫ (unitNatIso.app (a ⟶[SSet.{u}] a)).hom) = _
  rw [uncurry', uncurry_natural_left, uncurry_unitNatIso]
  erw [leftUnitor_naturality]
  rw [unitors_equal, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem mixedArrow_identity :
    identityPoint x ≫ mixedArrow f x = identityPoint (imageVertex f x) := by
  apply ObjectProperty.hom_ext
  let a := printedYonedaObject x
  let b := (realizationSingularMap f).obj a
  have hObj : b = printedYonedaObject (imageVertex f x) := realizationSingularMap_object f x
  have eq_hom {p q : KanCat.{u}} (h : p = q) : (eqToHom h).hom = eqToHom (congrArg (·.obj) h) := by
    subst q
    rfl
  simp only [mixedArrow]
  erw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, eq_hom, eq_hom]
  change (identityPoint x).hom ≫ eqToHom (congrArg (·.obj) (rawMixedSource_eq f x).symm) ≫
    uncurry' (literalMixedPoint f x) ≫ eqToHom (congrArg (·.obj) (rawMixedTarget_eq f x)) = _
  simp only [identityPoint_hom, eqToHom_refl, Category.id_comp]
  have hBridge : literalMixedPoint f x = curry' (homMap f (originalPairObject x x)) :=
    printedYonedaHomPrism_bridge f x x
  rw [hBridge, uncurry'_curry', ← Category.assoc, homMap_identity]
  have hid {c d : realizationSingularCategory B} (h : c = d) :
      eId SSet.{u} c ≫ eqToHom (congrArg (fun t : realizationSingularCategory B ↦ t ⟶[SSet.{u}] t) h) =
      eId SSet.{u} d := by subst d; simp
  exact hid hObj

private def reverseStd {C : SSet.{v}} {n : SimplexCategory} :
    (stdSimplex.obj n ⟶ C) ≃ (stdSimplex.obj n ⟶ C.op) :=
  SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.trans
    ((stdSimplex.opIso n).homCongr (Iso.refl C.op))

private theorem reverseStd_apply {C : SSet.{v}} {n : SimplexCategory} (f : stdSimplex.obj n ⟶ C) :
    reverseStd f = (stdSimplex.opIso n).inv ≫ opFunctor.map f := by
  change (stdSimplex.opIso n).inv ≫ opFunctor.map f ≫ 𝟙 _ = _
  rw [Category.comp_id]

private theorem reverseStd_postcomp {C D : SSet.{v}} {n : SimplexCategory}
    (f : stdSimplex.obj n ⟶ C) (g : C ⟶ D) :
    reverseStd (f ≫ g) = reverseStd f ≫ opFunctor.map g := by
  rw [reverseStd_apply, reverseStd_apply, opFunctor.map_comp, Category.assoc]

private theorem reverseStd_face {C : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ C) (i : Fin 2) :
    reverseStd (stdSimplex.δ i ≫ f) = stdSimplex.δ i.rev ≫ reverseStd f := by
  have h (j : Fin 2) : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ j) =
      stdSimplex.δ j.rev ≫ (stdSimplex.opIso ⦋1⦌).inv := by
    fin_cases j
    · change _ ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2)) =
        stdSimplex.δ (1 : Fin 2) ≫ _
      rw [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc,
        SSet.const_comp]
      rfl
    · change _ ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) =
        stdSimplex.δ (0 : Fin 2) ≫ _
      rw [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc,
        SSet.const_comp]
      rfl
  rw [reverseStd_postcomp, reverseStd_apply, reverseStd_apply, ← Category.assoc, h, Category.assoc]

private abbrev bigTriangle {a b c : KanCat.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :=
  NerveSimplices.triangle f g ≫ ordinaryToSimplicialNerve (KanCat.{u}ᵒᵖ)

private theorem ordinaryEdge_fromNerve {a b : KanCat.{u}ᵒᵖ} (f : a ⟶ b) :
    NerveSimplices.edge f ≫ ordinaryToSimplicialNerve (KanCat.{u}ᵒᵖ) = ordinaryEdge f := by
  change SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ≫
    ordinaryToSimplicialNerve (KanCat.{u}ᵒᵖ) = _
  exact SSet.yonedaEquiv_symm_comp _ _

private theorem triangle_first {a b c : KanCat.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :
    stdSimplex.δ (2 : Fin 3) ≫ bigTriangle f g = ordinaryEdge f := by
  rw [← Category.assoc, NerveSimplices.triangle_face01, ordinaryEdge_fromNerve]

private theorem triangle_second {a b c : KanCat.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :
    stdSimplex.δ (0 : Fin 3) ≫ bigTriangle f g = ordinaryEdge g := by
  rw [← Category.assoc, NerveSimplices.triangle_face12, ordinaryEdge_fromNerve]

private theorem triangle_long {a b c : KanCat.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :
    stdSimplex.δ (1 : Fin 3) ≫ bigTriangle f g = ordinaryEdge (f ≫ g) := by
  rw [← Category.assoc, NerveSimplices.triangle_face02, ordinaryEdge_fromNerve]

set_option backward.isDefEq.respectTransparency false in
private theorem triangle_lastPoint {a b : KanCat.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ op onePointSpace) :
    simplicialJoinInr II W ≫ (simplicialJoinStdIso 1 0).hom ≫ bigTriangle f g = oppPoint := by
  have h : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ =
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by decide
  rw [← Category.assoc, simplicialJoinStdIso_inr, h, stdSimplex.map_comp, Category.assoc]
  erw [triangle_second]
  erw [← ordinaryEdge_fromNerve g, ← Category.assoc, NerveSimplices.edge_target]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem triangle_base {a b : KanCat.{u}ᵒᵖ} (f : a ⟶ b) (g : b ⟶ op onePointSpace) :
    simplicialJoinInl II W ≫ (simplicialJoinStdIso 1 0).hom ≫ bigTriangle f g = ordinaryEdge f := by
  have h : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by decide
  rw [← Category.assoc, simplicialJoinStdIso_inl, h]
  exact triangle_first f g

private def reverseLift : II ⟶ simplicialOvercategory oppPoint :=
  (simplicialOvercategoryHomEquiv oppPoint II).symm
    ⟨(simplicialJoinStdIso 1 0).hom ≫ bigTriangle (mixedArrow f x).op (identityPoint x).op,
      triangle_lastPoint _ _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem reverseLift_base :
    reverseLift f x ≫ HigherToposTheory.RelativeNerve.pointedSpacesRightProjection =
      reverseStd (identityBridge f x) ≫ oppNerveIso.hom := by
  change reverseLift f x ≫ simplicialOvercategoryProjection oppPoint = _
  rw [simplicialOvercategoryProjection_homEquiv, reverseLift, Equiv.apply_symm_apply]
  change simplicialJoinInl II W ≫ _ = _
  rw [triangle_base, identityBridge_ordinary, reverseStd_apply, Category.assoc]
  exact (reversedOrdinaryEdge (mixedArrow f x)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem reverseLift_face (i : Fin 2) :
    (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryHomEquiv oppPoint W
      (stdSimplex.δ i ≫ reverseLift f x)).val =
      if i = 0 then ordinaryEdge (identityPoint x).op
      else ordinaryEdge (identityPoint (imageVertex f x)).op := by
  rw [simplicialOvercategoryHomEquiv_naturality, reverseLift, Equiv.apply_symm_apply,
    ← stdSimplex.map_id (n := ⦋0⦌)]
  change _ ≫ simplicialJoinBifunctor.map
    (stdSimplex.map (SimplexCategory.δ i) ×ₘ stdSimplex.map (𝟙 ⦋0⦌)) ≫
      (simplicialJoinStdIso 1 0).hom ≫ _ = _
  rw [reassoc_of% simplicialJoinStdIso_naturality]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  fin_cases i
  · have hb : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (0 : Fin 3) := by decide
    change stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)) ≫ _ = _
    rw [hb]
    exact triangle_second _ _
  · have hb : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (1 : Fin 3) := by decide
    change stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)) ≫ _ = _
    rw [hb]
    erw [triangle_long]
    have h : (mixedArrow f x).op ≫ (identityPoint x).op = (identityPoint (imageVertex f x)).op :=
      (op_comp).symm.trans (congrArg (fun k ↦ k.op) (mixedArrow_identity f x))
    rw [h]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem reverseLift_at_zero :
    stdSimplex.δ (1 : Fin 2) ≫ reverseLift f x = reverseClassifier (imageVertex f x) := by
  apply (simplicialOvercategoryHomEquiv oppPoint W).injective
  apply Subtype.ext
  apply (cancel_epi ((simplicialJoinStdIso 0 0).inv)).1
  rw [reverseLift_face, ite_eq_right (by decide), reversedClassifier_arrow]

set_option backward.isDefEq.respectTransparency false in
private theorem reverseLift_at_one :
    stdSimplex.δ (0 : Fin 2) ≫ reverseLift f x = reverseClassifier x := by
  apply (simplicialOvercategoryHomEquiv oppPoint W).injective
  apply Subtype.ext
  apply (cancel_epi ((simplicialJoinStdIso 0 0).inv)).1
  rw [reverseLift_face, ite_eq_left rfl, reversedClassifier_arrow]

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the actual source identity along the bridge for the
original map has the actual target identity as its endpoint. -/
theorem printedCommaIdentityBridgeLift_original : PrintedCommaIdentityBridgeLift f x := by
  obtain ⟨l, hl⟩ := reverseStd.surjective (reverseLift f x ≫ oppSliceIso.inv)
  refine ⟨l, ?_, ?_, ?_⟩
  · apply reverseStd.injective
    apply (cancel_mono oppNerveIso.hom).1
    rw [reverseStd_postcomp, hl, Category.assoc, Category.assoc,
      ← HigherToposTheory.RelativeNerve.pointedSpacesSliceOppositeIso_projection,
      Iso.inv_hom_id_assoc, reverseLift_base]
  · apply reverseStd.injective
    apply (cancel_mono oppSliceIso.hom).1
    rw [reverseStd_face, hl, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact reverseLift_at_one f x
  · apply reverseStd.injective
    apply (cancel_mono oppSliceIso.hom).1
    rw [reverseStd_face, hl, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact reverseLift_at_zero f x

/-- The terminal class equation on the literal pointed fiber over the
image of the original vertex. -/
theorem printedCommaBridgeTerminalClass_original : PrintedCommaBridgeTerminalClass f x :=
  (printedCommaIdentityBridgeLift_iff_terminalClass f x).1 (printedCommaIdentityBridgeLift_original f x)

end
end HigherToposTheory.presheaves
