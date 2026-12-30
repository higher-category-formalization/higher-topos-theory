module

public import HigherToposTheory.Chapter7.WielandOuterSieveCounitCone
public import HigherToposTheory.Chapter5.LocalizationColimits

import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import all HigherToposTheory.Chapter4.GeneralLeftExtension
import all HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter6.SheafPlusCounitMate
import all HigherToposTheory.Chapter5.AdjunctionCounitMates
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionPointwiseFormulas

/-! # Limitingness of the outer Kan counit cone

The ordinary mate calculation on the opposite diagrams identifies the
counit cone with the original total limit cone.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

open IntervalCorrespondence (intervalFace)
open LeftExtensionCylinder (oppositePrismIso)
open FilteredDiagonalBaseChange SSet.HomotopyCategory

universe u

noncomputable section

set_option maxHeartbeats 1100000
set_option maxRecDepth 1800

private noncomputable abbrev vertexHomMap {P Q : SSet.{u}} (t : P ⟶ Q) {a b : P _⦋0⦌}
    (m : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    HomotopyCategory.mk (t.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk (t.app (op ⦋0⦌) b) :=
  (mapHomotopyCategory t).map m

private noncomputable abbrev unitTest {P Q : SSet.{u}} (t : P ⟶ Q)
    {a : Q _⦋0⦌} {b : P _⦋0⦌} (e : Q.Edge a (t.app (op ⦋0⦌) b))
    (y : P _⦋0⦌) (m : HomotopyCategory.mk b ⟶ HomotopyCategory.mk y) :
    HomotopyCategory.mk a ⟶ HomotopyCategory.mk (t.app (op ⦋0⦌) y) :=
  homMk e ≫ vertexHomMap t m

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem coneEdgeShape_restrict {K J : SSet.{u}} (j : K ⟶ J) :
    (j ▷ (Δ[1] : SSet.{u})) ≫ coneEdgeShape J =
      coneEdgeShape K ≫ simplicialRightConeFunctor.map j := by
  change _ = coneEdgeShape K ≫ simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  unfold coneEdgeShape
  rw [Category.assoc, ← fatJoinCylinderComparison_naturality j (𝟙 (Δ[0] : SSet.{u}))]
  simp only [← Category.assoc]
  apply congrArg (· ≫ fatJoinCylinderComparison J (Δ[0] : SSet.{u}))
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem colimitConeNaturalTransformation_restrict {K J C : SSet.{u}}
    (j : K ⟶ J) (q : simplicialRightCone J ⟶ C) :
    colimitConeNaturalTransformation (simplicialRightConeFunctor.map j ≫ q) =
      colimitConeNaturalTransformation q ≫ (MonoidalClosed.pre j).app C := by
  apply uncurry_injective
  rw [uncurry_pre_app]
  simp only [colimitConeNaturalTransformation, uncurry_curry]
  change coneEdgeShape K ≫ simplicialRightConeFunctor.map j ≫ q = (j ▷ (Δ[1] : SSet.{u})) ≫ coneEdgeShape J ≫ q
  rw [coneEdgeShape_restrict_assoc]

private abbrev radialHorizontal (i : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))

private abbrev radialVertical (i : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
private theorem colimitConeApex_restrict {K J C : SSet.{u}}
    (j : K ⟶ J) (q : simplicialRightCone J ⟶ C) :
    colimitConeApex (simplicialRightConeFunctor.map j ≫ q) = colimitConeApex q := by
  apply congrArg SSet.yonedaEquiv
  change simplicialJoinInr K Δ[0] ≫ simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  rfl

private noncomputable abbrev coconeTest {J C : SSet.{u}} (q : simplicialRightCone J ⟶ C)
    (y : C _⦋0⦌) (φ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk y) :=
  homMk (colimitConeNatTransEdge q) ≫
    eqToHom (SSet.mapHomotopyCategory_obj_mk (diagonalFunctor J C) (colimitConeApex q)).symm ≫
    (mapHomotopyCategory (diagonalFunctor J C)).map φ

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_of_coconeTest {J C : SSet.{u}} [C.Quasicategory]
    {q q' : simplicialRightCone J ⟶ C} (hq : IsColimitDiagram q)
    (hb : colimitConeDiagram q = colimitConeDiagram q')
    (ht : ∀ y, Function.Bijective (coconeTest q' y)) : IsColimitDiagram q' := by
  obtain ⟨u, hu⟩ := (bijective_colimitConeNatTransEdge_comp q hq (colimitConeApex q')).2
    (eqToHom (congrArg (fun d ↦ HomotopyCategory.mk (functionSpaceVertexEquiv J C d)) hb) ≫
      coconeTest q' (colimitConeApex q') (𝟙 _))
  have hu' : homMk (colimitConeNatTransEdge q) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk (diagonalFunctor J C) (colimitConeApex q)).symm ≫
      (mapHomotopyCategory (diagonalFunctor J C)).map u =
      eqToHom (congrArg (fun d ↦ HomotopyCategory.mk (functionSpaceVertexEquiv J C d)) hb) ≫
        homMk (colimitConeNatTransEdge q') ≫
        eqToHom (SSet.mapHomotopyCategory_obj_mk (diagonalFunctor J C) (colimitConeApex q')).symm := by
    change coconeTest q _ u = _ at hu
    unfold coconeTest at hu
    rw [(mapHomotopyCategory (diagonalFunctor J C)).map_id, Category.comp_id] at hu
    simpa only [Category.assoc] using hu
  refine (isColimitDiagram_iff_isIso_coconeComparison hb hq u hu').2
    ((isIso_iff_coyoneda_map_bijective u).2 ?_)
  intro y
  induction y using HomotopyCategory.rec with
  | mk y =>
    apply (Function.Bijective.of_comp_iff'
      (bijective_colimitConeNatTransEdge_comp q hq y) _).mp
    change Function.Bijective (fun φ ↦ coconeTest q y (u ≫ φ))
    have hEq : (fun φ ↦ coconeTest q y (u ≫ φ)) =
        fun φ ↦ eqToHom (congrArg (fun d ↦ HomotopyCategory.mk
          (functionSpaceVertexEquiv J C d)) hb) ≫ coconeTest q' y φ := by
      funext φ
      simp only [coconeTest, Functor.map_comp, ← Category.assoc]
      exact congrArg (· ≫ (mapHomotopyCategory (diagonalFunctor J C)).map φ)
        (by simpa only [Category.assoc] using hu')
    rw [hEq]
    simpa only [Iso.homCongr_apply, Function.comp_def, Iso.symm_inv, eqToIso.hom,
      Iso.refl_hom, Category.comp_id] using
      ((Iso.homCongr (eqToIso (congrArg (fun d ↦ HomotopyCategory.mk
        (functionSpaceVertexEquiv J C d)) hb)).symm (Iso.refl _)).bijective.comp (ht y))

private noncomputable def coconeLeg {K C : SSet.{u}} (q : simplicialRightCone K ⟶ C)
    {x : ((ihom K).obj C) _⦋0⦌} {z : C _⦋0⦌}
    (hx : functionSpaceVertexEquiv K C (colimitConeDiagram q) = x) (hz : colimitConeApex q = z) :
    Edge x ((diagonalFunctor K C).app (op ⦋0⦌) z) :=
  (colimitConeNatTransEdge q).ofEq hx (congrArg ((diagonalFunctor K C).app (op ⦋0⦌)) hz)

set_option backward.isDefEq.respectTransparency false in
private theorem colimitConeCylinder_comp {K C : SSet.{u}}
    (Q : simplicialRightCone (K ⊗ Δ[1]) ⟶ C)
    (q₀ q₁ : simplicialRightCone K ⟶ C)
    (h₀ : q₀ = simplicialRightConeFunctor.map (intervalFace K 0) ≫ Q)
    (h₁ : q₁ = simplicialRightConeFunctor.map (intervalFace K 1) ≫ Q)
    {a b : ((ihom K).obj C) _⦋0⦌} (e : Edge a b)
    (he : uncurry (SSet.yonedaEquiv.symm e.edge) = colimitConeDiagram Q)
    (ha : functionSpaceVertexEquiv K C (colimitConeDiagram q₀) = a)
    (hb : functionSpaceVertexEquiv K C (colimitConeDiagram q₁) = b)
    {z : C _⦋0⦌} (hza : colimitConeApex q₀ = z) (hzb : colimitConeApex q₁ = z) :
    homMk e ≫ homMk (coconeLeg q₁ hb hzb) = homMk (coconeLeg q₀ ha hza) := by
  subst q₀ q₁
  let w := curry ((α_ K (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫
    coneEdgeShape (K ⊗ Δ[1]) ≫ Q)
  have hH (i : Fin 2) :
      (K ◁ radialHorizontal i) ≫ (α_ K (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).inv =
        pointInProduct (K ⊗ Δ[1]) i := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [pointInProduct]
    · simp [pointInProduct, SSet.comp_const]
  have hV (i : Fin 2) :
      (K ◁ radialVertical i) ≫ (α_ K (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).inv =
        intervalFace K i ▷ (Δ[1] : SSet.{u}) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [intervalFace, SSet.comp_const]
    · simp
  have hHor₀ : radialHorizontal 0 ≫ w = SSet.yonedaEquiv.symm e.edge := by
    apply uncurry_injective
    rw [uncurry_natural_left]
    simp only [w, uncurry_curry]
    rw [← Category.assoc, hH, pointInProduct_zero_coneEdgeShape_assoc, he]
    rfl
  have hVert (i : Fin 2) :
      radialVertical i ≫ w =
        colimitConeNaturalTransformation (simplicialRightConeFunctor.map (intervalFace K i) ≫ Q) := by
    apply uncurry_injective
    rw [uncurry_natural_left]
    simp only [w, colimitConeNaturalTransformation, uncurry_curry]
    rw [← Category.assoc, hV, coneEdgeShape_restrict_assoc]
    rfl
  have hHor₁ : radialHorizontal 1 ≫ w =
      SSet.const ((diagonalFunctor K C).app (op ⦋0⦌) z) := by
    apply uncurry_injective
    rw [uncurry_natural_left]
    simp only [w, uncurry_curry]
    rw [← Category.assoc, hH, pointInProduct_one_coneEdgeShape_assoc, ← colimitConeApex_const]
    have hv : (diagonalFunctor K C).app (op ⦋0⦌) z =
        functionSpaceVertexEquiv K C (SSet.const (colimitConeApex Q)) := by
      rw [← hzb, colimitConeApex_restrict,
        ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        ← diagonalFunctor_vertex K C (colimitConeApex Q), Equiv.symm_apply_apply]
    rw [hv, const_functionSpaceVertexEquiv_uncurry]
    simp [SSet.comp_const]
  have h := homMk_comp_eq_of_square (s := w) (xa := e) (xb := coconeLeg _ ha hza)
      (ac := coconeLeg _ hb hzb) (bc := Edge.id _) hHor₀.symm
      (by exact (Equiv.symm_apply_apply _ _).trans (hVert 0).symm)
      (by exact (Equiv.symm_apply_apply _ _).trans (hVert 1).symm)
      (by rw [yonedaEquiv_symm_id_edge]; exact hHor₁.symm)
  simpa only [homMk_id, Category.comp_id] using h

set_option backward.isDefEq.respectTransparency false in
private theorem coconeLeg_test_bijective {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialRightCone K ⟶ C) {x : ((ihom K).obj C) _⦋0⦌} {z : C _⦋0⦌}
    (hx : functionSpaceVertexEquiv K C (colimitConeDiagram q) = x) (hz : colimitConeApex q = z)
    (q₀ : simplicialRightCone K ⟶ C) (hb : colimitConeDiagram q₀ = colimitConeDiagram q)
    (hq₀ : IsColimitDiagram q₀) :
    IsColimitDiagram q ↔ ∀ y : C _⦋0⦌, Function.Bijective
      (fun φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y ↦
        homMk (coconeLeg q hx hz) ≫ (mapHomotopyCategory (diagonalFunctor K C)).map φ) := by
  subst x z
  have heq (y : C _⦋0⦌) :
      (fun φ ↦ homMk (coconeLeg q rfl rfl) ≫ (mapHomotopyCategory (diagonalFunctor K C)).map φ) =
        coconeTest q y := by
    funext φ
    unfold coconeTest coconeLeg
    rw [show eqToHom (SSet.mapHomotopyCategory_obj_mk (diagonalFunctor K C) (colimitConeApex q)).symm =
      𝟙 _ from rfl]
    exact (congrArg (homMk (colimitConeNatTransEdge q) ≫ ·)
      (Category.id_comp ((mapHomotopyCategory (diagonalFunctor K C)).map φ))).symm
  constructor
  · intro h y
    rw [heq y]
    exact bijective_colimitConeNatTransEdge_comp q h y
  · intro h
    apply isColimitDiagram_of_coconeTest hq₀ hb
    intro y
    rw [← heq y]
    exact h y

set_option backward.isDefEq.respectTransparency false in
private theorem coconeLeg_restrict {K J C : SSet.{u}}
    (j : K ⟶ J) (q : simplicialRightCone J ⟶ C)
    {x : ((ihom J).obj C) _⦋0⦌} {z : C _⦋0⦌}
    (hx : functionSpaceVertexEquiv J C (colimitConeDiagram q) = x) (hz : colimitConeApex q = z)
    (q' : simplicialRightCone K ⟶ C) (hq' : q' = simplicialRightConeFunctor.map j ≫ q)
    (hx' : functionSpaceVertexEquiv K C (colimitConeDiagram q') =
      ((MonoidalClosed.pre j).app C).app (op ⦋0⦌) x) (hz' : colimitConeApex q' = z)
    (hd : ((MonoidalClosed.pre j).app C).app (op ⦋0⦌) ((diagonalFunctor J C).app (op ⦋0⦌) z) =
      (diagonalFunctor K C).app (op ⦋0⦌) z) :
    coconeLeg q' hx' hz' = (((coconeLeg q hx hz).map ((MonoidalClosed.pre j).app C)).ofEq rfl hd) := by
  subst q'
  apply Edge.ext
  change SSet.yonedaEquiv (colimitConeNaturalTransformation
      (simplicialRightConeFunctor.map j ≫ q)) =
      ((MonoidalClosed.pre j).app C).app (op ⦋1⦌)
        (SSet.yonedaEquiv (colimitConeNaturalTransformation q))
  rw [colimitConeNaturalTransformation_restrict, SSet.yonedaEquiv_comp]
  rfl

private theorem homMk_cast_target {C : SSet.{u}} {x y z : C _⦋0⦌} (e : Edge x y) (h : y = z) :
    homMk (e.ofEq rfl h) = homMk e ≫ eqToHom (congrArg HomotopyCategory.mk h) := by
  subst z
  rw [eqToHom_refl, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_of_coconeMate {K J C : SSet.{u}} [C.Quasicategory]
    (j : K ⟶ J) (q : simplicialRightCone J ⟶ C) (hq : IsColimitDiagram q)
    (r : simplicialRightCone K ⟶ C) (r₀ : simplicialRightCone K ⟶ C)
    (hr₀ : IsColimitDiagram r₀) (hbase : colimitConeDiagram r₀ = colimitConeDiagram r)
    {x : ((ihom K).obj C) _⦋0⦌} {b : ((ihom J).obj C) _⦋0⦌} {z : C _⦋0⦌}
    (hx : functionSpaceVertexEquiv K C (colimitConeDiagram r) = x)
    (hb : functionSpaceVertexEquiv J C (colimitConeDiagram q) = b)
    (hz : colimitConeApex q = z) (hrz : colimitConeApex r = z)
    (e : Edge x (((MonoidalClosed.pre j).app C).app (op ⦋0⦌) b))
    (he : ∀ y : ((ihom J).obj C) _⦋0⦌,
      Function.Bijective (unitTest ((MonoidalClosed.pre j).app C) e y))
    (hδ : ∀ y : C _⦋0⦌, ((MonoidalClosed.pre j).app C).app (op ⦋0⦌)
      ((diagonalFunctor J C).app (op ⦋0⦌) y) = (diagonalFunctor K C).app (op ⦋0⦌) y)
    (hcomp : homMk e ≫ homMk (((coconeLeg q hb hz).map ((MonoidalClosed.pre j).app C)).ofEq
      rfl (hδ z)) = homMk (coconeLeg r hx hrz)) : IsColimitDiagram r := by
  apply (coconeLeg_test_bijective r hx hrz r₀ hbase hr₀).2
  intro y
  let A := mapHomotopyCategory (diagonalFunctor K C)
  let B := mapHomotopyCategory (diagonalFunctor J C)
  let P := mapHomotopyCategory ((MonoidalClosed.pre j).app C)
  let a := coconeLeg r hx hrz
  let b' := coconeLeg q hb hz
  let T := (Iso.refl (HomotopyCategory.mk x)).homCongr
    (eqToIso (congrArg HomotopyCategory.mk (hδ y)))
  let outerVertex := (diagonalFunctor J C).app (op ⦋0⦌) y
  let outerTest (φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y) :
      HomotopyCategory.mk b ⟶ HomotopyCategory.mk outerVertex :=
    homMk b' ≫ vertexHomMap (diagonalFunctor J C) φ
  have hOuter : Function.Bijective outerTest :=
    (coconeLeg_test_bijective q hb hz q rfl hq).1 hq y
  have hMate : Function.Bijective (unitTest ((MonoidalClosed.pre j).app C) e outerVertex) := he _
  have hBij := T.bijective.comp (hMate.comp hOuter)

  have hfun (φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk y) :
      (T ∘ unitTest ((MonoidalClosed.pre j).app C) e outerVertex ∘ outerTest) φ =
        homMk a ≫ vertexHomMap (diagonalFunctor K C) φ := by
    have hmap : P.map (B.map φ) ≫ eqToHom (congrArg HomotopyCategory.mk (hδ y)) =
        eqToHom (congrArg HomotopyCategory.mk (hδ z)) ≫ A.map φ := by
      -- The diagonal on the total index is the restriction of the outer diagonal.
      have square {V₁ V₂ : C.HomotopyCategory ⥤ ((ihom K).obj C).HomotopyCategory} (h : V₁ = V₂)
          (hz' : V₁.obj (HomotopyCategory.mk z) = V₂.obj (HomotopyCategory.mk z))
          (hy' : V₁.obj (HomotopyCategory.mk y) = V₂.obj (HomotopyCategory.mk y)) :
          V₁.map φ ≫ eqToHom hy' = eqToHom hz' ≫ V₂.map φ := by
        subst V₂
        simp
      have hc : B ⋙ P = A :=
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (diagonalFunctor J C)
          ((MonoidalClosed.pre j).app C))).symm.trans
          (congrArg mapHomotopyCategory (diagonalFunctor_comp_pre j C))
      exact square hc _ _
    simp only [Function.comp_apply, T, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      eqToIso.hom, unitTest, vertexHomMap, outerTest]
    rw [P.map_comp (homMk b') (B.map φ)]
    simp only [Category.assoc]
    rw [hmap]
    simp only [← Category.assoc]
    rw [mapHomotopyCategory_map_homMk ((MonoidalClosed.pre j).app C) b']
    refine congrArg (· ≫ A.map φ) ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (homMk e ≫ ·)
      (homMk_cast_target (b'.map ((MonoidalClosed.pre j).app C)) (hδ z)).symm).trans hcomp
  exact (funext hfun) ▸ hBij

set_option backward.isDefEq.respectTransparency false in
private theorem oppositePrism_timeZero (K : SSet.{u}) :
    opFunctor.map (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ≫ (oppositePrismIso K).hom = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [oppositePrismIso, ← Functor.map_comp]
  · simp only [oppositePrismIso, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Category.assoc,
      CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.prodComparisonIso_hom,
      CartesianMonoidalCategory.prodComparison_snd_assoc, ← Functor.map_comp_assoc,
      SSet.ι₀_snd, SSet.ι₁_snd]
    ext n x
    exact stdSimplex.ext _ _ (fun _ ↦ rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeConeCylinder_face {K C : SSet.{u}}
    (Q : simplicialLeftCone (K ⊗ Δ[1]) ⟶ C) (i j : Fin 2)
    (h : opFunctor.map (intervalFace K i) ≫ (oppositePrismIso K).hom = intervalFace K.op j) :
    simplicialRightConeFunctor.map (intervalFace K.op j) ≫
      simplicialRightConeFunctor.map (oppositePrismIso K).inv ≫ oppositeLimitConeDiagram Q =
      oppositeLimitConeDiagram (simplicialLeftConeFunctor.map (intervalFace K i) ≫ Q) := by
  rw [← h, ← Category.assoc, ← simplicialRightConeFunctor.map_comp, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  exact (SemiSimplexCoskeletal.oppositeLimitConeDiagram_restrict _ Q).symm

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeConeCylinder_base {K C : SSet.{u}}
    (Q : simplicialLeftCone (K ⊗ Δ[1]) ⟶ C) :
    simplicialRightConeDiagram.app _ ≫
      simplicialRightConeFunctor.map (oppositePrismIso K).inv ≫ oppositeLimitConeDiagram Q =
      (oppositePrismIso K).inv ≫ opFunctor.map (simplicialLeftConeDiagram.app _ ≫ Q) := by
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
    Category.assoc, oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc,
    ← Functor.map_comp]


private theorem ho_comp_eq {X Y Z : SSet.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) :
    mapHomotopyCategory (F ≫ G) = mapHomotopyCategory F ⋙ mapHomotopyCategory G :=
  congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp F G)

private theorem ho_map_square {X Y Z W : SSet.{u}}
    {F : X ⟶ Y} {G : Y ⟶ W} {H : X ⟶ Z} {I : Z ⟶ W}
    (h : F ≫ G = H ≫ I) {x y : X _⦋0⦌} (m : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (hx : G.app (op ⦋0⦌) (F.app (op ⦋0⦌) x) = I.app (op ⦋0⦌) (H.app (op ⦋0⦌) x))
    (hy : G.app (op ⦋0⦌) (F.app (op ⦋0⦌) y) = I.app (op ⦋0⦌) (H.app (op ⦋0⦌) y)) :
    (mapHomotopyCategory G).map ((mapHomotopyCategory F).map m) ≫ eqToHom (congrArg HomotopyCategory.mk hy) =
      eqToHom (congrArg HomotopyCategory.mk hx) ≫ (mapHomotopyCategory I).map ((mapHomotopyCategory H).map m) := by
  have square {V₁ V₂ : X.HomotopyCategory ⥤ W.HomotopyCategory} (h' : V₁ = V₂)
      (hx' : V₁.obj (HomotopyCategory.mk x) = V₂.obj (HomotopyCategory.mk x)) (hy' : V₁.obj (HomotopyCategory.mk y) = V₂.obj (HomotopyCategory.mk y)) :
      V₁.map m ≫ eqToHom hy' = eqToHom hx' ≫ V₂.map m := by
    subst V₂
    simp
  exact square ((ho_comp_eq F G).symm.trans ((congrArg mapHomotopyCategory h).trans (ho_comp_eq H I))) _ _

private theorem functionSpaceOpIso_pre_vertex {A B C : SSet.{u+1}} (δ : A ⟶ B)
    (v : ((ihom B).obj C).op _⦋0⦌) :
    (functionSpaceOpIso A C).hom.app (op ⦋0⦌)
        ((opFunctor.map ((MonoidalClosed.pre δ).app C)).app (op ⦋0⦌) v) =
      ((MonoidalClosed.pre (opFunctor.map δ)).app C.op).app (op ⦋0⦌)
        ((functionSpaceOpIso B C).hom.app (op ⦋0⦌) v) := by
  let evaluate (f : ((ihom B).obj C).op ⟶ (ihom A.op).obj C.op) :
      ((ihom A.op).obj C.op) _⦋0⦌ := f.app (op ⦋0⦌) v
  exact congrArg evaluate (functionSpaceOpIso_pre (D := C) δ)

private def oppositeUnitEdge {A B C : SSet.{u+1}} (δ : A ⟶ B)
    {E : (ihom A).obj C ⟶ (ihom B).obj C}
    (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map ((MonoidalClosed.pre δ).app C)))
    (v : ((ihom A).obj C).op _⦋0⦌) :
    Edge ((functionSpaceOpIso A C).hom.app (op ⦋0⦌) v)
      (((MonoidalClosed.pre (opFunctor.map δ)).app C.op).app (op ⦋0⦌)
        ((functionSpaceOpIso B C).hom.app (op ⦋0⦌) ((opFunctor.map E).app (op ⦋0⦌) v))) :=
  ((θ.component v).map (functionSpaceOpIso A C).hom).ofEq rfl
    (functionSpaceOpIso_pre_vertex (C := C) δ ((opFunctor.map E).app (op ⦋0⦌) v))

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeUnitEdge_bijective {A B C : SSet.{u+1}} [C.Quasicategory] (δ : A ⟶ B)
    {E : (ihom A).obj C ⟶ (ihom B).obj C}
    (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map ((MonoidalClosed.pre δ).app C)))
    (hθ : letI : ((ihom A).obj C).op.Quasicategory :=
      quasicategory_op (X := (ihom A).obj C); θ.IsUnit)
    (v : ((ihom A).obj C).op _⦋0⦌) (y : ((ihom B.op).obj C.op) _⦋0⦌) :
    Function.Bijective (fun m :
        HomotopyCategory.mk ((functionSpaceOpIso B C).hom.app (op ⦋0⦌) ((opFunctor.map E).app (op ⦋0⦌) v)) ⟶ HomotopyCategory.mk y ↦
      homMk (oppositeUnitEdge δ θ v) ≫
        vertexHomMap ((MonoidalClosed.pre (opFunctor.map δ)).app C.op) m) := by
  let : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom A).obj C).op.Quasicategory := quasicategory_op
  let : ((ihom B).obj C).op.Quasicategory := quasicategory_op
  let t := functionSpaceOpIso A C
  let s := functionSpaceOpIso B C
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso (s.hom.app (op ⦋0⦌))).2 y
  let R := (MonoidalClosed.pre (opFunctor.map δ)).app C.op
  let O := opFunctor.map ((MonoidalClosed.pre δ).app C)
  let b := (opFunctor.map E).app (op ⦋0⦌) v
  let hs := functionSpaceOpIso_pre_vertex (C := C) δ b
  let ht := functionSpaceOpIso_pre_vertex (C := C) δ w
  let : (mapHomotopyCategory s.hom).IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso s)).isEquivalence_functor
  let : (mapHomotopyCategory t.hom).IsEquivalence :=
    (Cat.equivOfIso (hoFunctor.mapIso t)).isEquivalence_functor
  let SB := Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory s.hom)
  let TA := Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory t.hom)
  let e := oppositeUnitEdge δ θ v
  let H := ordinaryUnitHomEquiv θ hθ (HomotopyCategory.mk v) (HomotopyCategory.mk w)
  let P := (Iso.refl (HomotopyCategory.mk (t.hom.app (op ⦋0⦌) v))).homCongr
    (eqToIso (congrArg HomotopyCategory.mk ht))
  let lift := SB.homEquiv (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk w)
  let lift' := TA.homEquiv (X := HomotopyCategory.mk v) (Y := HomotopyCategory.mk (O.app (op ⦋0⦌) w))
  let transpose := unitTest R e (s.hom.app (op ⦋0⦌) w)
  have hEq : transpose ∘ lift = P ∘ lift' ∘ H := by
    funext m
    have hu : H m = homMk (θ.component v) ≫ vertexHomMap O m := rfl
    have hc := ho_map_square (functionSpaceOpIso_pre (D := C) δ) m hs ht
    simp only [Function.comp_apply, transpose, unitTest, lift, lift', P, Iso.homCongr_apply,
      Iso.refl_inv, Category.id_comp, eqToIso.hom]
    change homMk e ≫ vertexHomMap R (vertexHomMap s.hom m) =
      vertexHomMap t.hom (H m) ≫ eqToHom (congrArg HomotopyCategory.mk ht)
    rw [hu]
    simp only [vertexHomMap]
    rw [(mapHomotopyCategory t.hom).map_comp, Category.assoc, hc, ← Category.assoc,
      mapHomotopyCategory_map_homMk t.hom (θ.component v)]
    exact congrArg (· ≫ (mapHomotopyCategory R).map ((mapHomotopyCategory s.hom).map m))
      (homMk_cast_target ((θ.component v).map t.hom) hs)
  apply (Function.Bijective.of_comp_iff transpose lift.bijective).mp
  rw [hEq]
  exact P.bijective.comp (lift'.bijective.comp H.bijective)

end
end HigherToposTheory

namespace HigherToposTheory.WielandProfiniteSite

open SieveFactorization
open IntervalCorrespondence (intervalFace)
open LeftExtensionCylinder (oppositePrismIso)
open FilteredDiagonalBaseChange
open SSet.HomotopyCategory (homMk)

noncomputable section
set_option quotPrecheck false

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p} (R : Sieve X)

local notation "U₁" => SSet.uliftFunctor.{1,0}
local notation "TotalIndex" => (U₁).obj (nerve (Total (orbitInclusion p) R)).op
local notation "OuterIndex" => (U₁).obj (nerve R.arrows.category).op
local notation "SpaceTarget" => spaces.{0}
local notation "restrictOuter" => (MonoidalClosed.pre (orbitOuterIndexMap R)).app SpaceTarget

variable (F : (U₁).obj (nerve (WielandObj p)).op ⟶ SpaceTarget)
variable {E : (ihom ((U₁).obj (nerve (Total (orbitInclusion p) R)).op)).obj SpaceTarget ⟶
    (ihom ((U₁).obj (nerve R.arrows.category).op)).obj SpaceTarget}

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_cocone_base {J C : SSet.{u}} (q : simplicialLeftCone J ⟶ C) :
    colimitConeDiagram (oppositeLimitConeDiagram q) =
      opFunctor.map (simplicialLeftConeDiagram.app J ≫ q) := by
  change simplicialRightConeDiagram.app J.op ≫ (simplicialLeftConeOpIso J).inv ≫
    opFunctor.map q = _
  rw [simplicialLeftConeOpIso_inv_diagram_assoc, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_cocone_apex {J K C : SSet.{u}}
    (q : simplicialLeftCone J ⟶ C) (r : simplicialLeftCone K ⟶ C)
    (h : simplicialLeftConePoint.app J ≫ q = simplicialLeftConePoint.app K ≫ r) :
    colimitConeApex (oppositeLimitConeDiagram q) = colimitConeApex (oppositeLimitConeDiagram r) := by
  apply congrArg SSet.yonedaEquiv
  change simplicialRightConePoint.app J.op ≫ (simplicialLeftConeOpIso J).inv ≫ opFunctor.map q =
    simplicialRightConePoint.app K.op ≫ (simplicialLeftConeOpIso K).inv ≫ opFunctor.map r
  have hp (T : SSet.{u}) :
      simplicialRightConePoint.app T.op ≫ (simplicialLeftConeOpIso T).inv =
        (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app T) := by
    apply (Iso.comp_inv_eq (simplicialLeftConeOpIso T)).2
    rw [Category.assoc, simplicialLeftConeOpIso_point, Iso.inv_hom_id_assoc]
  calc
    _ = (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        opFunctor.map (simplicialLeftConePoint.app J ≫ q) := by
      rw [← Category.assoc, hp, Category.assoc, ← Functor.map_comp]
    _ = (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        opFunctor.map (simplicialLeftConePoint.app K ≫ r) := by rw [h]
    _ = _ := by rw [Functor.map_comp, ← Category.assoc, ← hp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The counit composition of an outer limiting cone is limiting over the
original total probe diagram. -/
public theorem OrbitOuterCounitCone.isLimit_target
    (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map restrictOuter))
    (hθ : letI : ((ihom TotalIndex).obj SpaceTarget).op.Quasicategory := quasicategory_op; θ.IsUnit)
    {q : simplicialLeftCone OuterIndex ⟶ SpaceTarget}
    (hq : simplicialLeftConeDiagram.app OuterIndex ≫ q = orbitOuterExtensionDiagram R F E)
    (hqLim : IsLimitDiagram q)
    (c : OrbitOuterCounitCone R F θ.opCounit q)
    (d : simplicialLeftCone TotalIndex ⟶ SpaceTarget)
    (hd : simplicialLeftConeDiagram.app TotalIndex ≫ d = orbitFactorizationDiagram R F)
    (hdLim : IsLimitDiagram d) : IsLimitDiagram c.target := by
  let A := TotalIndex
  let B := OuterIndex
  let C := SpaceTarget
  let : C.op.Quasicategory := quasicategory_op
  let j := opFunctor.map (orbitOuterIndexMap R)
  let f := orbitFactorizationDiagram R F
  let g := orbitOuterExtensionDiagram R F E
  let v := opObjEquiv.symm (functionSpaceVertexEquiv A C f)
  let e := oppositeUnitEdge (orbitOuterIndexMap R) θ v
  let q' : simplicialJoin B.op Δ[0] ⟶ C.op := oppositeLimitConeDiagram q
  let r : simplicialJoin A.op Δ[0] ⟶ C.op := oppositeLimitConeDiagram c.target
  let r₀ : simplicialJoin A.op Δ[0] ⟶ C.op := oppositeLimitConeDiagram d
  let z := colimitConeApex q'
  let b := (functionSpaceOpIso B C).hom.app (op ⦋0⦌) ((opFunctor.map E).app (op ⦋0⦌) v)
  let x := (functionSpaceOpIso A C).hom.app (op ⦋0⦌) v
  let U := (MonoidalClosed.pre j).app C.op
  have hq' := (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hqLim
  have hr₀ := (isLimitDiagram_iff_isColimitDiagram_opposite d).1 hdLim
  have hbase : colimitConeDiagram r₀ = colimitConeDiagram r := by
    dsimp only [r₀, r]
    rw [opposite_cocone_base, opposite_cocone_base, hd, c.target_base]
  have hb : functionSpaceVertexEquiv B.op C.op (colimitConeDiagram q') = b := by
    dsimp only [q']
    rw [opposite_cocone_base, hq]
    rw [← functionSpaceOpIso_vertex g]
    exact congrArg (fun w ↦ (functionSpaceOpIso B C).hom.app (op ⦋0⦌) (opObjEquiv.symm w))
      (Equiv.apply_symm_apply (functionSpaceVertexEquiv B C) _)
  have hx : functionSpaceVertexEquiv A.op C.op (colimitConeDiagram r) = x := by
    dsimp only [r]
    rw [opposite_cocone_base, c.target_base]
    exact (functionSpaceOpIso_vertex f).symm
  have hrz : colimitConeApex r = z := opposite_cocone_apex _ _ c.target_point
  have hδ (y : C.op _⦋0⦌) :
      U.app (op ⦋0⦌) ((diagonalFunctor B.op C.op).app (op ⦋0⦌) y) =
        (diagonalFunctor A.op C.op).app (op ⦋0⦌) y := by
    let eval (f : C.op ⟶ (ihom A.op).obj C.op) :
        ((ihom A.op).obj C.op) _⦋0⦌ := f.app (op ⦋0⦌) y
    exact congrArg eval (diagonalFunctor_comp_pre j C.op)
  refine (isLimitDiagram_iff_isColimitDiagram_opposite c.target).2
    (isColimitDiagram_of_coconeMate j q' hq' r r₀ hr₀ hbase hx hb rfl hrz e
      (oppositeUnitEdge_bijective (orbitOuterIndexMap R) θ hθ v) hδ ?_)
  let Q := simplicialRightConeFunctor.map (oppositePrismIso A).inv ≫
    oppositeLimitConeDiagram c.cylinder
  let r₁ : simplicialJoin A.op Δ[0] ⟶ C.op := simplicialRightConeFunctor.map j ≫ q'
  have h₀ : r = simplicialRightConeFunctor.map (intervalFace A.op 0) ≫ Q := by
    dsimp only [r, Q, OrbitOuterCounitCone.target]
    symm
    exact oppositeConeCylinder_face _ 1 0 (by
      rw [intervalFace_one_eq_ι₁, intervalFace_zero_eq_ι₀]
      exact LeftExtensionCylinder.oppositePrism_timeOne)
  have h₁ : r₁ = simplicialRightConeFunctor.map (intervalFace A.op 1) ≫ Q := by
    rw [show simplicialRightConeFunctor.map (intervalFace A.op 1) ≫ Q =
      oppositeLimitConeDiagram (simplicialLeftConeFunctor.map (intervalFace A 0) ≫ c.cylinder)
      from oppositeConeCylinder_face _ 0 1 (by
        rw [intervalFace_zero_eq_ι₀, intervalFace_one_eq_ι₁]
        exact oppositePrism_timeZero A), c.source]
    exact (SemiSimplexCoskeletal.oppositeLimitConeDiagram_restrict _ q).symm
  have hb₁ : functionSpaceVertexEquiv A.op C.op (colimitConeDiagram r₁) = U.app (op ⦋0⦌) b := by
    have h : colimitConeDiagram r₁ = j ≫ colimitConeDiagram q' := by
      change simplicialRightConeDiagram.app A.op ≫ (simplicialRightConeFunctor.map j ≫ q') = _
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map, Category.assoc]
      rfl
    rw [h, ← functionSpaceVertexEquiv_pre, hb]
  have hzr₁ : colimitConeApex r₁ = z := colimitConeApex_restrict j q'
  have he : uncurry (SSet.yonedaEquiv.symm e.edge) = colimitConeDiagram Q := by
    rw [show colimitConeDiagram Q = (oppositePrismIso A).inv ≫
      opFunctor.map (simplicialLeftConeDiagram.app _ ≫ c.cylinder) from oppositeConeCylinder_base _,
      c.base, orbitOuterCounitHomotopy_cylinder]
    let component := SliceClassification.homEdge θ.opCounit (functionSpaceVertexEquiv A C f)
    have he' : e.edge = ((opEdge component).map (functionSpaceOpIso A C).hom).edge := by
      change (functionSpaceOpIso A C).hom.app (op ⦋1⦌) (θ.component v).edge = _
      exact congrArg ((functionSpaceOpIso A C).hom.app (op ⦋1⦌))
        (SliceClassification.opEdge_homEdge_opCounit θ (functionSpaceVertexEquiv A C f)).symm
    rw [he']
    exact CoveringSievePlus.presheafOpIso_edge component
  rw [← coconeLeg_restrict j q' hb rfl r₁ rfl hb₁ hzr₁ (hδ z)]
  exact colimitConeCylinder_comp Q r r₁ h₀ h₁ e he hx hb₁ hrz hzr₁

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The outer limiting cone compares to the original supplied limiting
cone by an actual edge over the probe diagram, with invertible apex. -/
public theorem exists_orbitOuterCounitLimitComparison
    (hE : IsQuasicategoryLeftAdjoint restrictOuter E)
    (q : simplicialLeftCone OuterIndex ⟶ SpaceTarget)
    (hq : simplicialLeftConeDiagram.app OuterIndex ≫ q = orbitOuterExtensionDiagram R F E)
    (hqLim : IsLimitDiagram q)
    (d : simplicialLeftCone TotalIndex ⟶ SpaceTarget)
    (hd : simplicialLeftConeDiagram.app TotalIndex ≫ d = orbitFactorizationDiagram R F)
    (hdLim : IsLimitDiagram d) :
    ∃ θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map restrictOuter),
      (letI : ((ihom TotalIndex).obj SpaceTarget).op.Quasicategory := quasicategory_op; θ.IsUnit) ∧
      ∃ c : OrbitOuterCounitCone R F θ.opCounit q,
      IsLimitDiagram c.target ∧
      ∃ e : (simplicialOvercategory (orbitFactorizationDiagram R F)).Edge
          ((simplicialOvercategoryVertexEquiv _).symm ⟨c.target, c.target_base⟩)
          ((simplicialOvercategoryVertexEquiv _).symm ⟨d, hd⟩),
        IsIso (homMk (e.map (simplicialOvercategoryProjection (orbitFactorizationDiagram R F)))) := by
  let : ((ihom TotalIndex).obj SpaceTarget).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom OuterIndex).obj SpaceTarget).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom TotalIndex).obj SpaceTarget).op.Quasicategory := quasicategory_op
  let : ((ihom OuterIndex).obj SpaceTarget).op.Quasicategory := quasicategory_op
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hE.op
  obtain ⟨c⟩ := exists_orbitOuterCounitCone R F θ.opCounit q hq
  have hlim := OrbitOuterCounitCone.isLimit_target R F θ hθ hq hqLim c d hd hdLim
  obtain ⟨e, he⟩ := OrbitOuterCounitCone.exists_comparison R F c d hd hdLim
  exact ⟨θ, hθ, c, hlim, e, he.1 hlim⟩

end
end HigherToposTheory.WielandProfiniteSite
