module

public import HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces

import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter6.FaceWedgePullbackComparison
import all HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout

/-!
# The original slice product as a Cartesian square

Join reassociation turns the evaluated product into a limit cone on
its original cospan. The chart identifies both columns and its base edge.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

set_option backward.isDefEq.respectTransparency false in
/-- Reassociating the join turns a limit in the original slice into the
limit of the extended base diagram in the ambient quasicategory. -/
theorem isLimitDiagram_iff_joinExtension {C K L : SSet.{u}} [C.Quasicategory] (p : L ⟶ C)
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory p) :
    IsLimitDiagram q ↔ IsLimitDiagram ((simplicialJoinAssociator (Δ[0] : SSet.{u}) K L).inv ≫
      (simplicialOvercategoryHomEquiv p _ q).val) := by
  let A := simplicialJoinAssociator (Δ[0] : SSet.{u}) K L
  let a := simplicialJoinInr (Δ[0] : SSet.{u}) K
  let b := simplicialJoinInr (Δ[0] : SSet.{u}) (simplicialJoin K L)
  let B := (simplicialOvercategoryHomEquiv p _ q).val
  let V := (simplicialOvercategoryHomEquiv p _ (a ≫ q)).val
  let c := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (a ×ₘ 𝟙 L)
  have hc : b ≫ A.inv = c := by
    rw [Iso.comp_inv_eq]
    exact (simplicialJoinMapInr_comp_associator _ _ _).symm
  have hd : c ≫ B = V := (simplicialOvercategoryHomEquiv_naturality p a q).symm
  let O := diagramSliceReassociation p q
  let P := diagramSliceReassociation p (a ≫ q)
  let U := restrictIso A.symm (rfl : A.inv ≫ B = A.inv ≫ B)
  let R := simplicialOvercategoryRestrict b (p := A.inv ≫ B) rfl
  let Q := simplicialOvercategoryRestrict a (p := q) rfl
  have hV : V = b ≫ A.inv ≫ B :=
    hd.symm.trans ((congrArg (· ≫ B) hc.symm).trans (Category.assoc _ _ _))
  let k := eqToHom (congrArg simplicialOvercategory hV)
  let e : simplicialOvercategory (a ≫ q) ≅ simplicialOvercategory (b ≫ A.inv ≫ B) :=
    P ≪≫ eqToIso (congrArg simplicialOvercategory hV)
  have hU : U.hom ≫ R = simplicialOvercategoryRestrict (b ≫ A.inv)
        (show (b ≫ A.inv) ≫ B = b ≫ A.inv ≫ B from Category.assoc _ _ _) :=
    restrict_comp b A.inv rfl rfl
  have hcomp : simplicialOvercategoryRestrict (b ≫ A.inv)
        (show (b ≫ A.inv) ≫ B = b ≫ A.inv ≫ B from Category.assoc _ _ _) =
      simplicialOvercategoryRestrict c hd ≫ k := by
    have hC : c ≫ B = b ≫ A.inv ≫ B := hd.trans hV
    have w := restrict_diagram_eq (a := c) (rfl : B = B) hV hd hC
    simp only [eqToHom_refl, Category.id_comp] at w
    exact (restrict_congr hc _ _).trans w
  have hO : O.hom ≫ simplicialOvercategoryRestrict c hd = Q ≫ P.hom :=
    diagramSliceReassociation_restrict p q a
  have hw : (O ≪≫ U).hom ≫ R = Q ≫ e.hom := by
    calc
      _ = O.hom ≫ (U.hom ≫ R) := Category.assoc _ _ _
      _ = O.hom ≫ (simplicialOvercategoryRestrict c hd ≫ k) :=
        congrArg (O.hom ≫ ·) (hU.trans hcomp)
      _ = (O.hom ≫ simplicialOvercategoryRestrict c hd) ≫ k := (Category.assoc _ _ _).symm
      _ = (Q ≫ P.hom) ≫ k := congrArg (· ≫ k) hO
      _ = _ := Category.assoc _ _ _
  rw [← SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_iff_isLimitDiagram q,
    ← SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_iff_isLimitDiagram (A.inv ≫ B)]
  change categoricalEquivalences Q ↔ categoricalEquivalences R
  constructor
  · intro h
    apply categoricalEquivalences.of_precomp (O ≪≫ U).hom _ (categoricalEquivalences.of_isIso _)
    rw [hw]
    exact categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences.of_isIso _)
  · intro h
    apply categoricalEquivalences.of_postcomp _ e.hom (categoricalEquivalences.of_isIso _)
    rw [← hw]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) h

/- The second factor is the base-change arrow, placed on the bottom side
of the Cartesian square. -/
private def pairEquatorIso : pairShape.{u} ≅ Equator.{u} 0 where
  hom := coprod.desc boundaryOneInr boundaryOneInl
  inv := isPushout_boundaryOne.desc coprod.inr coprod.inl (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  hom_inv_id := coprod.hom_ext
    (by rw [coprod.inl_desc_assoc, isPushout_boundaryOne.inr_desc, Category.comp_id])
    (by rw [coprod.inr_desc_assoc, isPushout_boundaryOne.inl_desc, Category.comp_id])
  inv_hom_id := isPushout_boundaryOne.hom_ext
    (by rw [isPushout_boundaryOne.inl_desc_assoc, coprod.inr_desc, Category.comp_id])
    (by rw [isPushout_boundaryOne.inr_desc_assoc, coprod.inl_desc, Category.comp_id])

private abbrev productCospanIso : simplicialJoin pairShape.{u} (Δ[0] : SSet.{u}) ≅ Λ[2, 2] :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
    (pairEquatorIso.prod (Iso.refl _)) ≪≫ suffixPointJoinBoundaryIso 0

private def productCospanCone {C : SSet.{u}} {y : C _⦋0⦌} {a b : (pointSlice C y) _⦋0⦌}
    (P : EvaluatedProduct a b) : CoherentSquare C :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ productCospanIso.inv) ≫
    (simplicialJoinAssociator (Δ[0] : SSet.{u}) pairShape (Δ[0] : SSet.{u})).inv ≫
      joinExtension (pointClass y) P.cone

/-- The actual product cone in the codomain slice yields a Cartesian
square in the ambient category. -/
def evaluatedProductCartesianSquare {C : SSet.{u}} {y : C _⦋0⦌} {a b : (pointSlice C y) _⦋0⦌}
    (P : EvaluatedProduct a b) : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  asArrow (cospanConeProductIso.inv ≫ productCospanCone P)

private theorem evaluatedProductCartesianSquare_cone {C : SSet.{u}} {y : C _⦋0⦌}
    {a b : (pointSlice C y) _⦋0⦌} (P : EvaluatedProduct a b) :
    arrowCoherentSquare (evaluatedProductCartesianSquare P) = productCospanCone P := by
  change cospanConeProductIso.hom ≫ asCylinder (asArrow _) = _
  rw [asCylinder_asArrow, Iso.hom_inv_id_assoc]

theorem evaluatedProductCartesianSquare_isCartesian {C : SSet.{u}} [C.Quasicategory]
    {y : C _⦋0⦌} {a b : (pointSlice C y) _⦋0⦌} (P : EvaluatedProduct a b) :
    IsCartesianEdge (arrowEndpoint C 1) (evaluatedProductCartesianSquare P) := by
  apply (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2
  rw [evaluatedProductCartesianSquare_cone]
  exact (isLimitDiagram_iff_of_iso productCospanIso.symm _).1
    ((isLimitDiagram_iff_joinExtension (pointClass y) P.cone).1 P.isLimit)

set_option backward.isDefEq.respectTransparency false in
private theorem productCospanCone_diagram {C : SSet.{u}} {y : C _⦋0⦌}
    {a b : (pointSlice C y) _⦋0⦌} (P : EvaluatedProduct a b) :
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ productCospanCone P =
      productCospanIso.inv ≫ joinExtension (pointClass y) (pairDiagram a b) := by
  dsimp only [productCospanCone]
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
  have w := (simplicialJoinMapInr_comp_associator (Δ[0] : SSet.{u}) pairShape Δ[0])
  have eq : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (LeanFormalizations.Quasicategories.simplicialJoin pairShape Δ[0]) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) pairShape Δ[0]).inv =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) pairShape ×ₘ 𝟙 (Δ[0] : SSet.{u})) :=
    (Iso.comp_inv_eq (simplicialJoinAssociator (Δ[0] : SSet.{u}) pairShape Δ[0])).2 w.symm
  erw [Category.assoc, ← Category.assoc _ _ (joinExtension _ _), eq, ← joinExtension_restrict, P.cone_restrict]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem productCospan_first :
    (horn₂₂.ι₀₂ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) ≫ productCospanIso.inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  symm
  apply (Iso.eq_comp_inv productCospanIso).2
  symm
  apply (cancel_mono (horn 2 (2 : Fin 3)).ι).1
  simp only [productCospanIso, Iso.trans_hom, Category.assoc, CategoryTheory.Functor.mapIso_hom]
  erw [suffixPointJoinBoundaryIso_hom_ι 0]
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
    ← CategoryTheory.Functor.map_comp, prod_comp]
  change _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      ((coprod.inr ≫ pairEquatorIso.hom) ×ₘ (𝟙 (Δ[0] : SSet.{u}) ≫ 𝟙 Δ[0])) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((boundary 1).ι ×ₘ 𝟙 _) ≫ _
  rw [Category.comp_id, pairEquatorIso, coprod.inr_desc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
    ← CategoryTheory.Functor.map_comp, prod_comp, boundaryOneInl_ι]
  have wn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
    (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at wn
  change _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ
      𝟙 (Δ[0] : SSet.{u})) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom
  erw [wn, Iso.inv_hom_id_assoc, horn.ι_ι]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem productCospan_second :
    (horn₂₂.ι₁₂ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) ≫ productCospanIso.inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  symm
  apply (Iso.eq_comp_inv productCospanIso).2
  symm
  apply (cancel_mono (horn 2 (2 : Fin 3)).ι).1
  simp only [productCospanIso, Iso.trans_hom, Category.assoc, CategoryTheory.Functor.mapIso_hom]
  erw [suffixPointJoinBoundaryIso_hom_ι 0]
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
    ← CategoryTheory.Functor.map_comp, prod_comp]
  change _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      ((coprod.inl ≫ pairEquatorIso.hom) ×ₘ (𝟙 (Δ[0] : SSet.{u}) ≫ 𝟙 Δ[0])) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((boundary 1).ι ×ₘ 𝟙 _) ≫ _
  rw [Category.comp_id, pairEquatorIso, coprod.inl_desc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
    ← CategoryTheory.Functor.map_comp, prod_comp, boundaryOneInr_ι]
  have wn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
    (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at wn
  change _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ
      𝟙 (Δ[0] : SSet.{u})) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom
  erw [wn, Iso.inv_hom_id_assoc, horn.ι_ι]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j <;> rfl

private theorem joinExtension_overcategoryVertex {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫ joinExtension (pointClass y) (pointClass (overcategoryVertex f)) = edgeSimplex f := by
  have h := const_overcategory_join (K := (Δ[0] : SSet.{u})) f
  rw [show joinExtension (pointClass y) (pointClass (overcategoryVertex f)) = _ from h]
  exact rightConeDiagram_point f

set_option backward.isDefEq.respectTransparency false in
/-- The bottom edge of the Cartesian square is the actual base-change
arrow, and its right edge is the original first product factor. -/
theorem evaluatedProductCartesianSquare_cospan {C : SSet.{u}} {x y a : C _⦋0⦌}
    (f : Edge x y) (e : Edge a y)
    (P : EvaluatedProduct (overcategoryVertex e) (overcategoryVertex f)) :
    evaluatedProductCartesianSquare P ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge ∧
      horn₂₂.ι₁₂ ≫ LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        arrowCoherentSquare (evaluatedProductCartesianSquare P) = SSet.yonedaEquiv.symm e.edge := by
  have h : cospanDiagram (evaluatedProductCartesianSquare P) =
      productCospanIso.inv ≫ joinExtension (pointClass y)
        (pairDiagram (overcategoryVertex e) (overcategoryVertex f)) := by
    change LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
      arrowCoherentSquare (evaluatedProductCartesianSquare P) = _
    rw [evaluatedProductCartesianSquare_cone, productCospanCone_diagram]
  constructor
  · change targetEdge _ = _
    erw [← cospanDiagram_first, h, ← Category.assoc, productCospan_first, Category.assoc,
      ← joinExtension_restrict]
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫ joinExtension (pointClass y) (coprod.inr ≫ _) = _
    rw [show coprod.inr ≫ pairDiagram (overcategoryVertex e) (overcategoryVertex f) =
      pointClass (overcategoryVertex f) from coprod.inr_desc _ _]
    exact joinExtension_overcategoryVertex f
  · change horn₂₂.ι₁₂ ≫ cospanDiagram (evaluatedProductCartesianSquare P) = _
    erw [h, ← Category.assoc, productCospan_second, Category.assoc, ← joinExtension_restrict]
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫ joinExtension (pointClass y) (coprod.inl ≫ _) = _
    rw [show coprod.inl ≫ pairDiagram (overcategoryVertex e) (overcategoryVertex f) =
      pointClass (overcategoryVertex e) from coprod.inl_desc _ _]
    exact joinExtension_overcategoryVertex e

private abbrev productLeftColumn : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _)

private theorem productLeftColumn_triangle :
    productLeftColumn.{u} = stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 0 := by
  apply SSet.yonedaEquiv.injective
  apply SSet.prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

private theorem joinPointIso_inl :
    LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
  rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem productCospan_first_vertex :
    stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂.{u} ≫ productCospanIso.inv =
      (coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ≫
        LeanFormalizations.Quasicategories.simplicialJoinInl pairShape Δ[0] := by
  let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor
  let j : (Δ[0] : SSet.{u}) ⟶ pairShape := coprod.inr
  let I := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  have hI : stdSimplex.δ (1 : Fin 2) ≫ I.inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] :=
    ((Iso.eq_comp_inv I).2 joinPointIso_inl).symm
  calc
    _ = stdSimplex.δ (1 : Fin 2) ≫ (I.inv ≫ J.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
      congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) productCospan_first
    _ = (stdSimplex.δ (1 : Fin 2) ≫ I.inv) ≫ J.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) :=
      (Category.assoc _ _ _).symm
    _ = _ := by
      rw [hI, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem productLeftColumn_chart :
    productLeftColumn.{u} ≫ cospanConeProductIso.inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ productCospanIso.inv) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) pairShape (Δ[0] : SSet.{u})).inv =
    limitEvaluationEdge (coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ≫
      LeanFormalizations.Quasicategories.simplicialJoinInl (simplicialJoin Δ[0] pairShape) Δ[0] := by
  rw [productLeftColumn_triangle, ← cospanConeProductIso_triangleZero]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, cospanConeTriangle]
  have w : stdSimplex.δ (2 : Fin 3) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality
      (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at h
    erw [h, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j <;> rfl
  rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), w]
  let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor
  have h : J.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      J.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂.ι₀₂) ≫
      J.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ productCospanIso.inv) =
        J.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ≫
            LeanFormalizations.Quasicategories.simplicialJoinInl pairShape Δ[0])) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, prod_comp, prod_comp,
      Category.id_comp, Category.id_comp, productCospan_first_vertex]
  let I := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let A := simplicialJoinAssociator (Δ[0] : SSet.{u}) pairShape (Δ[0] : SSet.{u})
  let j : (Δ[0] : SSet.{u}) ⟶ pairShape := coprod.inr
  let l := LeanFormalizations.Quasicategories.simplicialJoinInl pairShape (Δ[0] : SSet.{u})
  let L := LeanFormalizations.Quasicategories.simplicialJoinInl
    (simplicialJoin (Δ[0] : SSet.{u}) pairShape) (Δ[0] : SSet.{u})
  let m₀ := J.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2))
  let m₁ := J.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂.ι₀₂)
  let m₂ := J.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ productCospanIso.inv)
  let n₀ := J.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j)
  let n₁ := J.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ l)
  have hN : J.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (j ≫ l)) = n₀ ≫ n₁ := by
    dsimp only [n₀, n₁]
    rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
  have hL : n₁ ≫ A.inv = L :=
    ((Iso.eq_comp_inv A).2
      (LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator Δ[0] pairShape Δ[0])).symm
  have hJ : m₀ ≫ m₁ ≫ m₂ = n₀ ≫ n₁ := h.trans hN
  change ((I.inv ≫ m₀) ≫ m₁) ≫ m₂ ≫ A.inv = (I.inv ≫ n₀) ≫ L
  calc
    _ = I.inv ≫ (m₀ ≫ m₁ ≫ m₂) ≫ A.inv := by simp only [Category.assoc]
    _ = I.inv ≫ (n₀ ≫ n₁) ≫ A.inv := congrArg (fun t ↦ I.inv ≫ t ≫ A.inv) hJ
    _ = (I.inv ≫ n₀) ≫ (n₁ ≫ A.inv) := by simp only [Category.assoc]
    _ = _ := congrArg ((I.inv ≫ n₀) ≫ ·) hL

set_option backward.isDefEq.respectTransparency false in
/-- The left column is the image of the actual evaluation edge of the
product cone under the original slice projection. -/
theorem evaluatedProductCartesianSquare_source {C : SSet.{u}} {y : C _⦋0⦌}
    {a b : (pointSlice C y) _⦋0⦌} (P : EvaluatedProduct a b) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ evaluatedProductCartesianSquare P)) =
      SSet.yonedaEquiv.symm (P.evaluation.map (simplicialOvercategoryProjection (pointClass y))).edge := by
  rw [arrowVertexEquiv_δ_comp, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, P.evaluation_eq,
    Category.assoc, simplicialOvercategoryProjection_homEquiv]
  unfold evaluatedProductCartesianSquare asArrow
  rw [uncurry_curry, ← Category.assoc]
  have hColumn :
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) ≫
        (β_ (Δ[1] : SSet.{u}) Δ[1]).inv = productLeftColumn := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,
        CartesianMonoidalCategory.braiding_inv_fst, lift_snd, lift_fst,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_inv_snd, lift_fst, lift_snd]
  rw [hColumn]
  unfold productCospanCone
  have hEnd := congrArg (· ≫ joinExtension (pointClass y) P.cone) productLeftColumn_chart
  change _ = limitEvaluationEdge (coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ≫
    LeanFormalizations.Quasicategories.simplicialJoinInl (simplicialJoin Δ[0] pairShape) Δ[0] ≫
      joinExtension (pointClass y) P.cone
  calc
    _ = (productLeftColumn ≫ cospanConeProductIso.inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ productCospanIso.inv) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) pairShape Δ[0]).inv) ≫
        joinExtension (pointClass y) P.cone := by simp only [Category.assoc]
    _ = _ ≫ joinExtension (pointClass y) P.cone := hEnd
    _ = _ := Category.assoc _ _ _

private theorem arrowCoherentSquare_postcomp {C D : SSet.{u}} (F : C ⟶ D)
    (U : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowCoherentSquare (U ≫ (ihom (Δ[1] : SSet.{u})).map F) =
      arrowCoherentSquare U ≫ F := by
  simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]

/-- A right fibration preserves the Cartesian squares of the original
arrow-target fibration. -/
theorem rightFibration_preserves_arrowCartesian {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : IsRightFibration F) {U : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hU : IsCartesianEdge (arrowEndpoint C 1) U) :
    IsCartesianEdge (arrowEndpoint D 1) (U ≫ (ihom (Δ[1] : SSet.{u})).map F) := by
  let e := suffixPointJoinBoundaryIso.{u} 0
  let q := arrowCoherentSquare U
  have h := (isCartesianEdge_arrowTarget_iff_isLimitDiagram U).1 hU
  have hq := (isLimitDiagram_iff_of_iso e q).1 h
  have hq' := (hF.isLimitDiagram_iff_comp_rightCone _).1 hq
  apply (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2
  rw [arrowCoherentSquare_postcomp]
  apply (isLimitDiagram_iff_of_iso e (q ≫ F)).2
  exact (Category.assoc _ (arrowCoherentSquare U) F) ▸ hq'

set_option backward.isDefEq.respectTransparency false in
theorem arrowVertexEquiv_postcomp {C D : SSet.{u}} (F : C ⟶ D)
    (U : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ i ≫ U ≫ (ihom (Δ[1] : SSet.{u})).map F)) =
      arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ i ≫ U)) ≫ F := by
  rw [arrowVertexEquiv_δ_comp, arrowVertexEquiv_δ_comp,
    uncurry_natural_right, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem arrowVertexEquiv_cospan_second {C : SSet.{u}}
    (U : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ U)) =
      horn₂₂.ι₁₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ arrowCoherentSquare U := by
  change _ = horn₂₂.ι₁₂ ≫ cospanDiagram U
  rw [arrowVertexEquiv_δ_comp, cospanDiagram_second, asCylinder, lastArrow,
    uncurry_natural_left]
  have h : columnParameter ≫ (β_ (Δ[0] : SSet.{u}) interval).hom ≫
        (interval ◁ stdSimplex.δ (0 : Fin 2)) =
      lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst]
      exact (lift_fst _ _).symm
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
      rfl
  rw [← h]
  simp only [Category.assoc]

/-- The right column of the product square reads back as the first factor. -/
theorem evaluatedProductCartesianSquare_target {C : SSet.{u}} {x y a : C _⦋0⦌}
    (f : Edge x y) (e : Edge a y)
    (P : EvaluatedProduct (overcategoryVertex e) (overcategoryVertex f)) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ evaluatedProductCartesianSquare P)) =
      SSet.yonedaEquiv.symm e.edge :=
  (arrowVertexEquiv_cospan_second _).trans (evaluatedProductCartesianSquare_cospan f e P).2

end

end HigherToposTheory.RelativeHomotopyBoundary
