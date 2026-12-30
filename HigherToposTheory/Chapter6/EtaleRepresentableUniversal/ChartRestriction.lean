module

import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SliceCharts
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import HigherToposTheory.Chapter6.PreservedPullbackSquares

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "t₁" => (stdSimplex.obj₀Equiv (n := 1)).symm 1

variable {P : SSet.{u + 1}} (hP : IsInfinityTopos.{u, u + 1} P)
  (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
  {X Y : LTopStrict.{u}} {π : X.val.1 ⟶ Y.val.1} (hπ : IsInverseImageFunctor π)

local notation "απ" => lTopRepresentableEdge (X := X) (Y := Y) (f := π) hπ
local notation "ψ" => (etaleSliceOpFunctor hP ≫ lTopYoneda)

private def postChart26 {A B C : SSet.{v}} {a b : A ⟶ B}
    (K : SSet.Homotopy a b) (R : B ⟶ C)
    {a' b' : A ⟶ C} (ha : a ≫ R = a') (hb : b ≫ R = b') :
    SSet.Homotopy a' b' where
  h := K.h ≫ R
  h₀ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) K.h₀).trans ha)
  h₁ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) K.h₁).trans hb)
  rel := ((SSet.Subcomplex.isInitialBot (X := A)).isInitialObj
    (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _

/-- The square in LTopᵒᵖ runs from the slice edge of d to the opposite
of the inverse image π. Its component at 1 runs from P/V to X in LTopᵒᵖ. -/
private noncomputable def chartYoneda26
    (H : SSet.Homotopy (d ≫ etaleSliceOpFunctor hP) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge))) : SSet.Homotopy (d ≫ ψ) απ := by
  have he : απ = (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge)) ≫ lTopYoneda := lTopRepresentableEdge_eq (X := X) (Y := Y) (f := π) hπ
  exact postChart26 (a' := d ≫ ψ) (b' := απ) (a := d ≫ etaleSliceOpFunctor hP)
    (b := (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge))) H lTopYoneda
    (Category.assoc d (etaleSliceOpFunctor hP) lTopYoneda) he.symm

private theorem cartesianPost26 {B C : SSet.{v}} [C.Quasicategory]
    (R : B ⟶ C) (hR : IsLeftExact R) {a b : Δ[1] ⟶ B}
    (K : SSet.Homotopy a b) (hK : IsPullbackSquare K.h) :
    IsCartesianHom (arrowEndpoint C 1) (natTransWhiskerRight R rfl rfl (natTransHom K)) := by
  let L := postChart26 K R rfl rfl
  have : ((ihom (Δ[1] : SSet.{v})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  rw [natTransWhiskerRight_natTransHom R rfl rfl K L rfl, natTransHom,
    isCartesianHom_homMk_iff, isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  change IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry L.h))))
  rw [Equiv.symm_apply_apply, uncurry_curry]
  exact isPullbackSquare_postcomp_of_isLeftExact hR hK

local notation "K₀" => (chartYoneda26 hP d (X := X) (Y := Y) hπ)

private theorem chartYonedaCartesian26
    (H : SSet.Homotopy (d ≫ etaleSliceOpFunctor hP) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge))) (h : IsPullbackSquare H.h) :
    IsCartesianHom (arrowEndpoint (largeSheaves.{u} P : SSet) 1)
      (natTransWhiskerRight (lTopSheafRestriction hP) rfl rfl (natTransHom (K₀ H))) := by
  let : P.Quasicategory := hP.quasicategory
  apply cartesianPost26 _ (isLeftExact_lTopSheafRestriction hP) (K₀ H)
  change IsPullbackSquare (H.h ≫ lTopYoneda)
  rw [IsPullbackSquare, ← Category.assoc]
  exact isLimitDiagram_lTopYoneda _ h

/-- Evaluation uses the supplied bottom edge itself, including its endpoints. -/
private theorem chartYonedaTarget26
    (H : SSet.Homotopy (d ≫ etaleSliceOpFunctor hP) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge)))
    (b : (LTop.{u} : SSet.{u + 2}).op.Edge
      ((d ≫ etaleSliceOpFunctor hP).app (op ⦋0⦌) t₁) (((opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge))).app (op ⦋0⦌) t₁))
    (hb : homEdge H t₁ = b) :
    evalNatTrans (natTransHom (K₀ H)) t₁ = (mapHomotopyCategory lTopYoneda).map (homMk b) := by
  subst b
  rw [evalNatTrans_natTransHom, mapHomotopyCategory_map_homMk]
  refine congrArg homMk (Edge.ext ?_)
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda]
  change _ = SSet.yonedaEquiv.symm (lTopYoneda.app _ (homEdge H t₁).edge)
  rw [← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc]
  rfl

variable {Q : SSet.{u + 1}} (chartMap : GeometricMorphism.{u, u + 1} Q P)

local notation "Rₚ" => lTopSheafRestriction chartMap.targetTopos

/-- Remaining data for ChartSquares26. The equation with g tests the bottom
edge in LTopᵒᵖ after Yoneda and restriction. No Cartesianity of ρ is assumed. -/
private def GeometricCharts26 : Prop :=
  let : P.Quasicategory := chartMap.targetTopos.quasicategory
  let : Q.Quasicategory := chartMap.sourceTopos.quasicategory
  let ShP : SSet.{u + 2} := largeSheaves.{u} P
  let ShQ : SSet.{u + 2} := largeSheaves.{u} Q
  let p := arrowEndpoint ShP 1
  let w := functionSpaceVertexEquiv _ _ (απ ≫ Rₚ)
  ∀ (V : P _⦋0⦌) (x : ShP _⦋0⦌) (hx : x.1 = printedYonedaVertex V)
    (g : ShP.Edge x (p.app (op ⦋0⦌) w)),
    ∃ (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
      (hd : d.app (op ⦋0⦌) t₁ = ULift.up V)
      (H : SSet.Homotopy (d ≫ etaleSliceOpFunctor chartMap.targetTopos) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge))),
      let k := natTransHom (chartYoneda26 chartMap.targetTopos d (X := X) (Y := Y) hπ H)
      let h : x = (smallToLargeSheaves P).app (op ⦋0⦌) (d.app (op ⦋0⦌) t₁) := by
        rw [hd]
        exact Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
      let τ := natTransWhiskerLeft d rfl rfl (tautSliceNatTrans chartMap.targetTopos)
      IsPullbackSquare H.h ∧
      (eqToHom (congrArg HomotopyCategory.mk h) ≫
        evalNatTrans (tautSliceNatTrans chartMap.targetTopos) (d.app (op ⦋0⦌) t₁) ≫
          (mapHomotopyCategory Rₚ).map ((mapHomotopyCategory lTopYoneda).map (homMk (homEdge H t₁))) =
        homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (απ ≫ Rₚ) t₁)) ∧
      IsCartesianHom p τ ∧
      IsCartesianHom (arrowEndpoint ShQ 1)
        (natTransWhiskerLeft d rfl rfl (natTransHom (etaleSliceComparisonSheafHomotopy chartMap)) ≫
          natTransWhiskerRight (lTopSheafRestriction chartMap.sourceTopos) rfl rfl k) ∧
      IsCartesianHom (arrowEndpoint ShQ 1)
        (natTransWhiskerLeft (d ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map chartMap.inverseImage) rfl rfl (tautSliceNatTrans chartMap.sourceTopos))

private theorem chartSquaresOfGeometric26
    (charts : GeometricCharts26 (X := X) (Y := Y) hπ chartMap) :
    ChartSquares26 chartMap απ := by
  let : P.Quasicategory := chartMap.targetTopos.quasicategory
  let : Q.Quasicategory := chartMap.sourceTopos.quasicategory
  intro V x hx g
  obtain ⟨d, hd, H, hH, hg, hτ, hQ, hτQ⟩ := charts V x hx g
  refine ⟨d, hd, natTransHom (chartYoneda26 chartMap.targetTopos d (X := X) (Y := Y) hπ H),
    ?_, hτ, chartYonedaCartesian26 chartMap.targetTopos d (X := X) (Y := Y) hπ H hH, hQ, hτQ⟩
  rw [chartYonedaTarget26 chartMap.targetTopos d (X := X) (Y := Y) hπ H _ rfl]
  exact hg

-- Test the variable slice projection and geometric morphism at the original consumer.
example
    (inputs : ∀ (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
      (π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1)) X.val.1),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1))
        π.inverseImage →
      ∀ (P Q : SSet.{u + 1}) (chartMap : GeometricMorphism.{u, u + 1} Q P),
        GeometricCharts26 (X := X) (Y := LTopStrict.of π.sourceTopos)
          (.of_geometricMorphism π) chartMap)
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α ∧
    ∀ (Z : LTopStrict.{u}) (y : (spaces.vertexEquiv _).obj _⦋0⦌),
      HasEssentiallySmallFiberAt
        (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
          (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y :=
  bothOfChartSquares26 (fun X U π hπ P Q chartMap ↦
    chartSquaresOfGeometric26 (X := X) (Y := LTopStrict.of π.sourceTopos)
      (.of_geometricMorphism π) chartMap (inputs X U π hπ P Q chartMap)) hα

end HigherToposTheory.EtaleRepresentableUniversal

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u
namespace HigherToposTheory.EtaleRepresentableUniversal

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "t₁" => (stdSimplex.obj₀Equiv (n := 1)).symm 1
variable {P : SSet.{u + 1}}
  (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
  {X Y : LTopStrict.{u}} {π : X.val.1 ⟶ Y.val.1} (hπ : IsInverseImageFunctor π)
  {Q : SSet.{u + 1}} (chartMap : GeometricMorphism.{u, u + 1} Q P)

local notation "απ" => lTopRepresentableEdge (X := X) (Y := Y) (f := π) hπ
private noncomputable abbrev pushLift26 := (SSet.uliftFunctor.{u + 2, u + 1}).map chartMap.inverseImage

local notation "F₂" => pushLift26 chartMap
local notation "Rᵩ" => lTopSheafRestriction chartMap.sourceTopos
local notation "dQ" => (d ≫ F₂)
local notation "kP" => chartYoneda26 chartMap.targetTopos d (X := X) (Y := Y) hπ
local notation "kQ" => chartYoneda26 chartMap.sourceTopos dQ (X := X) (Y := Y) hπ

/-- The geometric cylinder used in the tautological base-change identity. -/
private noncomputable def pushComparison26 :
    SSet.Homotopy (F₂ ≫ etaleSliceOpFunctor chartMap.sourceTopos)
      (etaleSliceOpFunctor chartMap.targetTopos) where
  h := etaleSliceComparisonOpCylinder chartMap
  h₀ := etaleSliceComparisonOpCylinder_zero chartMap
  h₁ := etaleSliceComparisonOpCylinder_one chartMap
  rel := ((SSet.Subcomplex.isInitialBot (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj P)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u + 2}))).hom_ext _ _

local notation "Sₚ" => etaleSliceOpFunctor chartMap.targetTopos
local notation "Sᵩ" => etaleSliceOpFunctor chartMap.sourceTopos
private noncomputable def pushAt26 :
    functorHomotopyObj (dQ ≫ Sᵩ) ⟶ functorHomotopyObj (d ≫ Sₚ) :=
  natTransWhiskerLeft d (Category.assoc d F₂ Sᵩ).symm rfl (natTransHom (pushComparison26 chartMap))

local notation "pushβ" => pushAt26 d chartMap
local notation "aQ" => Category.assoc dQ Sᵩ lTopYoneda
local notation "aP" => Category.assoc d Sₚ lTopYoneda

private theorem pushComparisonImage26 :
    natTransWhiskerRight Rᵩ rfl rfl (natTransWhiskerRight lTopYoneda aQ aP pushβ) =
      natTransWhiskerLeft d rfl rfl (natTransHom (etaleSliceComparisonSheafHomotopy chartMap)) := by
  unfold pushAt26
  have h := natTransWhiskerRight_natTransHom (lTopYoneda ≫ Rᵩ)
    (Category.assoc F₂ Sᵩ (lTopYoneda ≫ Rᵩ)) rfl
    (pushComparison26 chartMap) (etaleSliceComparisonSheafHomotopy chartMap) rfl
  have hc := natTransWhiskerRight_comp_functor lTopYoneda Rᵩ aQ aP rfl rfl
    (Category.assoc dQ Sᵩ (lTopYoneda ≫ Rᵩ) |>.trans
      ((congrArg (dQ ≫ ·) (Category.assoc Sᵩ lTopYoneda Rᵩ).symm).trans
        (Category.assoc dQ (Sᵩ ≫ lTopYoneda) Rᵩ).symm))
    (Category.assoc d Sₚ (lTopYoneda ≫ Rᵩ) |>.trans
      ((congrArg (d ≫ ·) (Category.assoc Sₚ lTopYoneda Rᵩ).symm).trans
        (Category.assoc d (Sₚ ≫ lTopYoneda) Rᵩ).symm)) pushβ
  have hx := natTransWhiskerRight_natTransWhiskerLeft d (lTopYoneda ≫ Rᵩ)
    (Category.assoc d F₂ Sᵩ).symm rfl (Category.assoc F₂ Sᵩ (lTopYoneda ≫ Rᵩ)) rfl
    (Category.assoc dQ Sᵩ (lTopYoneda ≫ Rᵩ)) (Category.assoc d Sₚ (lTopYoneda ≫ Rᵩ))
    (Category.assoc d F₂ (Sᵩ ≫ lTopYoneda ≫ Rᵩ)).symm rfl (natTransHom (pushComparison26 chartMap))
  exact hc.symm.trans (hx.trans (congrArg (natTransWhiskerLeft d rfl rfl) h))

private def IsChartPaste26 {A B : SSet.{u}} {a b c : A ⟶ B}
    (v : functorHomotopyObj a ⟶ functorHomotopyObj b)
    (chartH : SSet.Homotopy b c) (pasteK : SSet.Homotopy a c) : Prop :=
  natTransHom pasteK = v ≫ natTransHom chartH

private theorem existsPostPaste26 {A B : SSet.{u}} [B.Quasicategory] {a b c : A ⟶ B}
    (v : functorHomotopyObj a ⟶ functorHomotopyObj b)
    (chartH : SSet.Homotopy b c) :
    ∃ pasteK : SSet.Homotopy a c, IsChartPaste26 v chartH pasteK :=
  exists_natTransHom_eq (v ≫ natTransHom chartH)

/-- Yoneda and restriction carry the geometric paste to the actual composite
in the arrow category of large sheaves on Q. -/
private theorem chartPushEq26
    (chartH : SSet.Homotopy (d ≫ Sₚ) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge)))
    (pasteK : SSet.Homotopy (dQ ≫ Sᵩ) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge)))
    (hpaste : IsChartPaste26 pushβ chartH pasteK) :
    natTransWhiskerLeft d rfl rfl (natTransHom (etaleSliceComparisonSheafHomotopy chartMap)) ≫
      natTransWhiskerRight Rᵩ rfl rfl (natTransHom (kP chartH)) =
    natTransWhiskerRight Rᵩ rfl rfl (natTransHom (kQ pasteK)) := by
  unfold IsChartPaste26 at hpaste
  have he : (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge)) ≫ lTopYoneda = απ := (lTopRepresentableEdge_eq (X := X) (Y := Y) hπ).symm
  have hK := natTransWhiskerRight_natTransHom lTopYoneda aQ he pasteK (kQ pasteK) rfl
  have hH := natTransWhiskerRight_natTransHom lTopYoneda aP he chartH (kP chartH) rfl
  have hy := (congrArg (natTransWhiskerRight lTopYoneda aQ he) hpaste).trans
    (natTransWhiskerRight_comp lTopYoneda aQ aP he pushβ (natTransHom chartH))
  let b := natTransWhiskerRight lTopYoneda aQ aP pushβ
  have h := hK.symm.trans (hy.trans (congrArg (b ≫ ·) hH))
  exact ((congrArg (natTransWhiskerRight Rᵩ rfl rfl) h).trans
    ((natTransWhiskerRight_comp Rᵩ rfl rfl rfl b (natTransHom (kP chartH))).trans
      (congrArg (· ≫ natTransWhiskerRight Rᵩ rfl rfl (natTransHom (kP chartH))) (pushComparisonImage26 d chartMap)))).symm

/-- A representative always exists. Only its pullback property is geometric input. -/
private theorem existsChartPaste26 (chartH : SSet.Homotopy (d ≫ Sₚ) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge))) :
    ∃ pasteK : SSet.Homotopy (dQ ≫ etaleSliceOpFunctor chartMap.sourceTopos) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge)),
      IsChartPaste26 pushβ chartH pasteK := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact existsPostPaste26 pushβ chartH

private theorem chartPushCartesian26
    (chartH : SSet.Homotopy (d ≫ Sₚ) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge)))
    (pasteK : SSet.Homotopy (dQ ≫ Sᵩ) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge)))
    (hpaste : IsChartPaste26 pushβ chartH pasteK)
    (hK : IsPullbackSquare pasteK.h) :
    IsCartesianHom (arrowEndpoint (largeSheaves.{u} Q : SSet) 1)
      (natTransWhiskerLeft d rfl rfl (natTransHom (etaleSliceComparisonSheafHomotopy chartMap)) ≫
        natTransWhiskerRight Rᵩ rfl rfl (natTransHom (kP chartH))) := by
  rw [chartPushEq26 d (X := X) (Y := Y) hπ chartMap chartH pasteK hpaste]
  exact chartYonedaCartesian26 chartMap.sourceTopos dQ (X := X) (Y := Y) hπ pasteK hK

local notation "Rₚ" => lTopSheafRestriction chartMap.targetTopos

/-- The input of GeometricCharts26 with its pushed sheaf square replaced
by a pullback representative of the specified geometric paste. -/
private def PastedCharts26 : Prop :=
  let : P.Quasicategory := chartMap.targetTopos.quasicategory
  let : Q.Quasicategory := chartMap.sourceTopos.quasicategory
  let ShP : SSet.{u + 2} := largeSheaves.{u} P
  let ShQ : SSet.{u + 2} := largeSheaves.{u} Q
  let p := arrowEndpoint ShP 1
  let w := functionSpaceVertexEquiv _ _ (απ ≫ Rₚ)
  ∀ (V : P _⦋0⦌) (x : ShP _⦋0⦌) (hx : x.1 = printedYonedaVertex V)
    (g : ShP.Edge x (p.app (op ⦋0⦌) w)),
    ∃ (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
      (hd : d.app (op ⦋0⦌) t₁ = ULift.up V)
      (H : SSet.Homotopy (d ≫ etaleSliceOpFunctor chartMap.targetTopos) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge))),
      let h : x = (smallToLargeSheaves P).app (op ⦋0⦌) (d.app (op ⦋0⦌) t₁) := by
        rw [hd]
        exact Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
      let τ := natTransWhiskerLeft d rfl rfl (tautSliceNatTrans chartMap.targetTopos)
      IsPullbackSquare H.h ∧
      (eqToHom (congrArg HomotopyCategory.mk h) ≫
        evalNatTrans (tautSliceNatTrans chartMap.targetTopos) (d.app (op ⦋0⦌) t₁) ≫
          (mapHomotopyCategory Rₚ).map ((mapHomotopyCategory lTopYoneda).map (homMk (homEdge H t₁))) =
        homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (απ ≫ Rₚ) t₁)) ∧
      IsCartesianHom p τ ∧
      (∃ K : SSet.Homotopy ((d ≫ pushLift26 chartMap) ≫ etaleSliceOpFunctor chartMap.sourceTopos) (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge)),
        IsChartPaste26 (pushAt26 d chartMap) H K ∧ IsPullbackSquare K.h) ∧
      IsCartesianHom (arrowEndpoint ShQ 1)
        (natTransWhiskerLeft (d ≫ pushLift26 chartMap) rfl rfl (tautSliceNatTrans chartMap.sourceTopos))

private theorem geometricChartsOfPastes26
    (charts : PastedCharts26 (X := X) (Y := Y) hπ chartMap) :
    GeometricCharts26 (X := X) (Y := Y) hπ chartMap := by
  let : P.Quasicategory := chartMap.targetTopos.quasicategory
  let : Q.Quasicategory := chartMap.sourceTopos.quasicategory
  intro V x hx g
  obtain ⟨d, hd, H, hH, hg, hτ, ⟨K, hpaste, hK⟩, hτQ⟩ := charts V x hx g
  exact ⟨d, hd, H, hH, hg, hτ,
    chartPushCartesian26 d (X := X) (Y := Y) hπ chartMap H K hpaste hK, hτQ⟩

-- Test the variable slice projection and geometric morphism at the original consumer.
example
    (inputs : ∀ (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
      (π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1)) X.val.1),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1))
        π.inverseImage →
      ∀ (P Q : SSet.{u + 1}) (chartMap : GeometricMorphism.{u, u + 1} Q P),
        PastedCharts26 (X := X) (Y := LTopStrict.of π.sourceTopos)
          (.of_geometricMorphism π) chartMap)
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α ∧
    ∀ (Z : LTopStrict.{u}) (y : (spaces.vertexEquiv _).obj _⦋0⦌),
      HasEssentiallySmallFiberAt
        (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
          (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y :=
  bothOfChartSquares26 (fun X U π hπ P Q chartMap ↦
    chartSquaresOfGeometric26 (X := X) (Y := LTopStrict.of π.sourceTopos)
      (.of_geometricMorphism π) chartMap
        (geometricChartsOfPastes26 (X := X) (Y := LTopStrict.of π.sourceTopos)
          (.of_geometricMorphism π) chartMap (inputs X U π hπ P Q chartMap))) hα

end HigherToposTheory.EtaleRepresentableUniversal

end
