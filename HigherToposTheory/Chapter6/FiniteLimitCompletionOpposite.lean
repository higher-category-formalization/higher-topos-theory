module

public import HigherToposTheory.Chapter6.FiniteLimitCompletionRestriction
import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Opposite transport for the original completion restriction

Duality compares the actual precomposition maps on the two full functor
subcategories, including their higher simplices.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst prodComparisonIso prodComparison_fst)
open LeanFormalizations.Quasicategories (opFunctor_map_const_vertex)
open scoped Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

private abbrev O := SSet.opFunctor.{u}

private instance : O.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
private instance : PreservesLimits O.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits

private instance : MonoidalClosedFunctor O.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts O SSet.opEquivalence.toAdjunction

/-- Opposite commutes with the actual absolute function space. -/
private def completionFunctorOppositeIso (B D : SSet.{u}) :
    ((ihom B).obj D).op ≅ (ihom B.op).obj D.op :=
  asIso ((expComparison O B).app D)

private theorem completionFunctorOppositeIso_uncurry {B D T : SSet.{u}} (f : T ⟶ (ihom B).obj D) :
    uncurry (O.map f ≫ (completionFunctorOppositeIso B D).hom) =
      inv (CartesianMonoidalCategory.prodComparison O B T) ≫ O.map (uncurry f) := by
  rw [uncurry_natural_left]
  change B.op ◁ O.map f ≫ uncurry ((expComparison O B).app D) = _
  rw [uncurry_expComparison, ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
    ← Functor.map_comp, ← uncurry_eq]

private theorem completionFunctorOppositeIso_vertex {B D : SSet.{u}} (f : B ⟶ D) :
    (completionFunctorOppositeIso B D).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (functionSpaceVertexEquiv B D f)) =
        functionSpaceVertexEquiv B.op D.op (O.map f) := by
  let v := functionSpaceVertexEquiv B D f
  let q : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj D := SSet.yonedaEquiv.symm v
  let E := completionFunctorOppositeIso B D
  let j := stdSimplex.opIso.{u} ⦋0⦌
  apply SSet.yonedaEquiv.symm.injective
  have hv : SSet.yonedaEquiv.symm (opObjEquiv.symm v) = j.inv ≫ O.map q := by
    rw [SSet.yonedaEquiv_symm_zero]
    change _ = j.inv ≫ O.map (SSet.yonedaEquiv.symm v)
    rw [SSet.yonedaEquiv_symm_zero, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  have ha : SSet.yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) =
      SSet.yonedaEquiv.symm (opObjEquiv.symm v) ≫ E.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) = _
  rw [ha, hv, Category.assoc]
  apply uncurry_injective
  rw [uncurry_natural_left, completionFunctorOppositeIso_uncurry, uncurry_functionSpaceVertex]
  change B.op ◁ j.inv ≫ inv (CartesianMonoidalCategory.prodComparison O B Δ[0]) ≫ O.map (uncurry q) = _
  have hq : uncurry q = fst B Δ[0] ≫ f := uncurry_functionSpaceVertex f
  have hf : inv (CartesianMonoidalCategory.prodComparison O B Δ[0]) ≫ O.map (fst B Δ[0]) =
      fst B.op (Δ[0] : SSet.{u}).op := by
    rw [IsIso.inv_comp_eq]
    exact (CartesianMonoidalCategory.prodComparison_fst O B Δ[0]).symm
  rw [hq, Functor.map_comp, ← Category.assoc (inv (CartesianMonoidalCategory.prodComparison O B Δ[0])),
    hf, CartesianMonoidalCategory.whiskerLeft_fst_assoc, uncurry_functionSpaceVertex]

private theorem completionFunctorOppositeIso_pre {A B D : SSet.{u}} (i : A ⟶ B) :
    O.map ((pre i).app D) ≫ (completionFunctorOppositeIso A D).hom =
      (completionFunctorOppositeIso B D).hom ≫ (pre (O.map i)).app D.op := by
  exact (congrArg (fun t ↦ t.app D) (expComparison_whiskerLeft O i)).symm


private def fullSubcategoryIsoOfVertex {A B : SSet.{u}} (e : A ≅ B)
    (P : ObjectProperty A.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (h : ∀ x : A _⦋0⦌, P (HomotopyCategory.mk x) ↔ Q (HomotopyCategory.mk (e.hom.app _ x))) :
    (fullSubcategory A P).toSSet ≅ (fullSubcategory B Q).toSSet where
  hom := Subcomplex.lift ((fullSubcategory A P).ι ≫ e.hom) (range_le_fullSubcategory_of_vertices _ _
    (fun x ↦ (h x.val).1 ((mem_fullSubcategory_obj_zero _ _).1 x.property)))
  inv := Subcomplex.lift ((fullSubcategory B Q).ι ≫ e.inv) (range_le_fullSubcategory_of_vertices _ _
    (fun x ↦ (h (e.inv.app _ x.val)).2 (by
      have he := ConcreteCategory.congr_hom (e.inv_hom_id_app (op ⦋0⦌)) x.val
      rw [show e.hom.app _ (e.inv.app _ x.val) = x.val from he]
      exact (mem_fullSubcategory_obj_zero _ _).1 x.property)))
  hom_inv_id := by
    apply (cancel_mono (fullSubcategory A P).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply (cancel_mono (fullSubcategory B Q).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

open PointwiseKanExtension (fullSubcategoryOppositeIso fullSubcategoryOppositeIso_hom_ι oppositeObjectProperty
  oppositeObjectProperty_mk)

private def restrictedFunctorOppositeIso (A E : SSet.{u})
    (P : (A ⟶ E) → Prop) (P' : (A.op ⟶ E.op) → Prop)
    (h : ∀ G, P G ↔ P' (SSet.opFunctor.map G)) :
    (functorSubcategory A E P).toSSet.op ≅ (functorSubcategory A.op E.op P').toSSet :=
  fullSubcategoryOppositeIso _ ≪≫ fullSubcategoryIsoOfVertex (completionFunctorOppositeIso A E) _ _
    (fun x ↦ by
      let G := (functionSpaceVertexEquiv A E).symm (opObjEquiv x)
      have hx : opObjEquiv.symm (functionSpaceVertexEquiv A E G) = x := by
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      rw [← hx, oppositeObjectProperty_mk, completionFunctorOppositeIso_vertex]
      change P ((functionSpaceVertexEquiv A E).symm (functionSpaceVertexEquiv A E G)) ↔
        P' ((functionSpaceVertexEquiv A.op E.op).symm (functionSpaceVertexEquiv A.op E.op (O.map G)))
      simpa only [Equiv.symm_apply_apply] using h G)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem restrictedFunctorOppositeIso_hom_ι (A E : SSet.{u})
    (P : (A ⟶ E) → Prop) (P' : (A.op ⟶ E.op) → Prop)
    (h : ∀ G, P G ↔ P' (SSet.opFunctor.map G)) :
    (restrictedFunctorOppositeIso A E P P' h).hom ≫ (functorSubcategory A.op E.op P').ι =
      O.map (functorSubcategory A E P).ι ≫ (completionFunctorOppositeIso A E).hom := by
  unfold restrictedFunctorOppositeIso
  simp only [Iso.trans_hom, Category.assoc]
  unfold functorSubcategory
  dsimp only [fullSubcategoryIsoOfVertex]
  rw [Subcomplex.lift_ι, ← Category.assoc, fullSubcategoryOppositeIso_hom_ι]

/-- The two actual restricted precomposition maps agree after taking
opposites and comparing their functor subcategories. -/
theorem categoricalEquivalences_restrictFunctors_of_opposite {A B E : SSet.{u}} (F : A ⟶ B)
    {P : (B ⟶ E) → Prop} {Q : (A ⟶ E) → Prop} {P' : (B.op ⟶ E.op) → Prop}
    {Q' : (A.op ⟶ E.op) → Prop}
    (hP : ∀ G, P G ↔ P' (SSet.opFunctor.map G)) (hQ : ∀ G, Q G ↔ Q' (SSet.opFunctor.map G))
    (h : ∀ G, P G → Q (F ≫ G)) (h' : ∀ G, P' G → Q' (SSet.opFunctor.map F ≫ G))
    (he : categoricalEquivalences (restrictFunctors (SSet.opFunctor.map F) h')) :
    categoricalEquivalences (restrictFunctors F h) := by
  let eB := restrictedFunctorOppositeIso B E P P' hP
  let eA := restrictedFunctorOppositeIso A E Q Q' hQ
  have hw : O.map (restrictFunctors F h) ≫ eA.hom =
      eB.hom ≫ restrictFunctors (O.map F) h' := by
    apply (cancel_mono (functorSubcategory A.op E.op Q').ι).1
    simp only [Category.assoc, eA, eB, restrictedFunctorOppositeIso_hom_ι,
      restrictFunctors_ι, restrictedFunctorOppositeIso_hom_ι_assoc]
    rw [← Category.assoc (O.map (restrictFunctors F h)), ← Functor.map_comp,
      restrictFunctors_ι, Functor.map_comp, Category.assoc, completionFunctorOppositeIso_pre]
  apply (SSet.categoricalEquivalences_op_iff _).1
  rw [← categoricalEquivalences.cancel_right_of_respectsIso _ eA.hom, hw]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) he


private def functorPreIso {B B' : SSet.{u}} (e : B' ≅ B) (E : SSet.{u}) :
    (ihom B).obj E ≅ (ihom B').obj E where
  hom := (pre e.hom).app E
  inv := (pre e.inv).app E
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl

private def restrictedFunctorPreIso {B B' E : SSet.{u}} (e : B' ≅ B)
    (P : (B ⟶ E) → Prop) (P' : (B' ⟶ E) → Prop) (hp : ∀ G, P G ↔ P' (e.hom ≫ G)) :
    (functorSubcategory B E P).toSSet ≅ (functorSubcategory B' E P').toSSet :=
  fullSubcategoryIsoOfVertex (functorPreIso e E) _ _
    (fun x ↦ by
      let G := (functionSpaceVertexEquiv B E).symm x
      have hx : functionSpaceVertexEquiv B E G = x := Equiv.apply_symm_apply _ _
      have hv := functionSpaceVertexEquiv_pre e.hom G
      change P G ↔ P' ((functionSpaceVertexEquiv B' E).symm (((pre e.hom).app E).app _ x))
      rw [← hx, hv, Equiv.symm_apply_apply]
      exact hp _)

set_option backward.isDefEq.respectTransparency false in
/-- Replacing the completion category by an isomorphic one preserves the
equivalence of the actual restricted functor maps. -/
theorem categoricalEquivalences_restrictFunctors_of_sourceIso {A B' B E : SSet.{u}}
    (F : A ⟶ B') (e : B' ≅ B)
    {P : (B ⟶ E) → Prop} {P' : (B' ⟶ E) → Prop} {Q : (A ⟶ E) → Prop}
    (hp : ∀ G, P G ↔ P' (e.hom ≫ G)) (h : ∀ G, P G → Q ((F ≫ e.hom) ≫ G))
    (h' : ∀ G, P' G → Q (F ≫ G)) (he : categoricalEquivalences (restrictFunctors (F ≫ e.hom) h)) :
    categoricalEquivalences (restrictFunctors F h') := by
  let j := restrictedFunctorPreIso e P P' hp
  have hj : j.hom ≫ (functorSubcategory B' E P').ι =
      (functorSubcategory B E P).ι ≫ (pre e.hom).app E := by
    dsimp only [j, restrictedFunctorPreIso, fullSubcategoryIsoOfVertex, functorPreIso]
    unfold functorSubcategory
    rw [Subcomplex.lift_ι]
  have hw : j.hom ≫ restrictFunctors F h' = restrictFunctors (F ≫ e.hom) h := by
    apply (cancel_mono (functorSubcategory A E Q).ι).1
    rw [Category.assoc, restrictFunctors_ι, ← Category.assoc, hj, Category.assoc,
      ← NatTrans.comp_app, ← pre_map, restrictFunctors_ι]
  exact (categoricalEquivalences.cancel_left_of_respectsIso _ _).1 (hw ▸ he)


set_option backward.isDefEq.respectTransparency false in
/-- Replacing both the source and the completion by isomorphic simplicial sets preserves the
equivalence of the restricted precomposition maps. -/
theorem categoricalEquivalences_restrictFunctors_of_isos {C C' D D' E : SSet.{u}}
    (F : C ⟶ D) (F' : C' ⟶ D') (eC : C' ≅ C) (eD : D' ≅ D) (hw : eC.hom ≫ F = F' ≫ eD.hom)
    {P : (D ⟶ E) → Prop} {P' : (D' ⟶ E) → Prop} {Q : (C ⟶ E) → Prop} {Q' : (C' ⟶ E) → Prop}
    (hp : ∀ G, P G ↔ P' (eD.hom ≫ G)) (hq : ∀ G, Q G ↔ Q' (eC.hom ≫ G))
    (h : ∀ G, P G → Q (F ≫ G)) (h' : ∀ G, P' G → Q' (F' ≫ G))
    (he : categoricalEquivalences (restrictFunctors F h)) :
    categoricalEquivalences (restrictFunctors F' h') := by
  let jD := restrictedFunctorPreIso eD P P' hp
  let jC := restrictedFunctorPreIso eC Q Q' hq
  have hjD : jD.hom ≫ (functorSubcategory D' E P').ι =
      (functorSubcategory D E P).ι ≫ (pre eD.hom).app E := by
    dsimp only [jD, restrictedFunctorPreIso, fullSubcategoryIsoOfVertex, functorPreIso]
    unfold functorSubcategory
    rw [Subcomplex.lift_ι]
  have hjC : jC.hom ≫ (functorSubcategory C' E Q').ι =
      (functorSubcategory C E Q).ι ≫ (pre eC.hom).app E := by
    dsimp only [jC, restrictedFunctorPreIso, fullSubcategoryIsoOfVertex, functorPreIso]
    unfold functorSubcategory
    rw [Subcomplex.lift_ι]
  have hsq : restrictFunctors F h ≫ jC.hom = jD.hom ≫ restrictFunctors F' h' := by
    apply (cancel_mono (functorSubcategory C' E Q').ι).1
    rw [Category.assoc, hjC, restrictFunctors_ι_assoc, Category.assoc, restrictFunctors_ι,
      reassoc_of% hjD, ← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, hw]
  have h₁ : categoricalEquivalences (restrictFunctors F h ≫ jC.hom) :=
    categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _)
  rw [hsq] at h₁
  exact (categoricalEquivalences.cancel_left_of_respectsIso _ _).1 h₁

end

end HigherToposTheory.FiniteLimitColimit
