module

import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TautologicalRestriction
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.OppositeChart
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SlicePullback
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartRestriction
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SliceCharts
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionPath
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import HigherToposTheory.Chapter6.PreservedPullbackSquares

section
/-! HTT Remark 6.3.5.26, p. 630. Representable tests in the converse,
following the slice chart argument for the converse. -/

open CategoryTheory Opposite SSet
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

variable {P Q : SSet.{u + 1}} (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
  (π : GeometricMorphism.{u, u + 1} (sl26 U) X.val.1)

local notation "απ" => lTopRepresentableEdge (X := X) (Y := LTopStrict.of π.sourceTopos)
  (.of_geometricMorphism π)

/-- At z = V this is the point equation before choosing any chart. Keeping z
separate lets us transport the entire equation, including the source of b.
The underlying simplex of b is prescribed by γ. -/
private def SlicePointAt26 (hP : IsInfinityTopos.{u, u + 1} P)
    (V : P _⦋0⦌) (γ : GeometricMorphism.{u, u + 1} (etaleSliceObj hP V).val.1 X.val.1)
    (z : ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) _⦋0⦌) :
    let : P.Quasicategory := hP.quasicategory
    let ShP : SSet.{u + 2} := largeSheaves.{u} P
    let w := functionSpaceVertexEquiv _ _ (απ ≫ lTopSheafRestriction hP)
    ∀ x : ShP _⦋0⦌, ShP.Edge x ((arrowEndpoint ShP 1).app (op ⦋0⦌) w) → Prop := by
  let : P.Quasicategory := hP.quasicategory
  intro _ _ _ x g
  exact ∃ (h : x = (smallToLargeSheaves P).app (op ⦋0⦌) z)
    (b : (LTop.{u} : SSet.{u + 2}).op.Edge
      ((etaleSliceOpFunctor hP).app (op ⦋0⦌) z) ((opEdgeMap (SSet.yonedaEquiv.symm
        (lTopEdge (X := X) (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)).edge)).app (op ⦋0⦌) t₁)),
    b.edge = (opEdge (lTopEdge (X := X) (Y := etaleSliceObj hP V)
      (.of_geometricMorphism γ))).edge ∧
    eqToHom (congrArg HomotopyCategory.mk h) ≫
      evalNatTrans (tautSliceNatTrans hP) z ≫
        (mapHomotopyCategory (lTopSheafRestriction hP)).map
          ((mapHomotopyCategory lTopYoneda).map (homMk b)) =
      homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (απ ≫ lTopSheafRestriction hP) t₁)

private def SlicePoints26 (hP : IsInfinityTopos.{u, u + 1} P) : Prop :=
  let : P.Quasicategory := hP.quasicategory
  let ShP : SSet.{u + 2} := largeSheaves.{u} P
  let w := functionSpaceVertexEquiv _ _ (απ ≫ lTopSheafRestriction hP)
  ∀ (V : P _⦋0⦌) (x : ShP _⦋0⦌), x.1 = printedYonedaVertex V →
    ∀ g : ShP.Edge x ((arrowEndpoint ShP 1).app (op ⦋0⦌) w),
      ∃ γ, SlicePointAt26 X U π hP V γ (ULift.up V) x g

variable (f : GeometricMorphism.{u, u + 1} Q P)

/-- Only the last conjunct, on the lifted arrow reading γ(U) and with
the specified bottom simplex. -/
private def LastCartesian26 : Prop :=
  let : P.Quasicategory := f.targetTopos.quasicategory
  let : Q.Quasicategory := f.sourceTopos.quasicategory
  ∀ (V : P _⦋0⦌) (γ : GeometricMorphism.{u, u + 1}
      (etaleSliceObj f.targetTopos V).val.1 X.val.1)
    (T : P _⦋0⦌) (a : P.Edge T V),
    Reads26 f.targetTopos (γ.inverseImage.app (op ⦋0⦌) U) a →
    let d := liftSimplex (SSet.yonedaEquiv.symm a.edge)
    ∀ H : SSet.Homotopy (d ≫ etaleSliceOpFunctor f.targetTopos)
        (opEdgeMap (SSet.yonedaEquiv.symm
          (lTopEdge (X := X) (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)).edge)),
      IsPullbackSquare H.h →
      (homEdge H t₁).edge = (opEdge (lTopEdge (X := X) (Y := etaleSliceObj f.targetTopos V)
        (.of_geometricMorphism γ))).edge →
      let k := natTransHom (chartYoneda26 f.targetTopos d (X := X)
        (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π) H)
      IsCartesianHom (arrowEndpoint (largeSheaves.{u} Q : SSet) 1)
        (natTransWhiskerLeft d rfl rfl (natTransHom (etaleSliceComparisonSheafHomotopy f)) ≫
          natTransWhiskerRight (lTopSheafRestriction f.sourceTopos) rfl rfl k)

private theorem residualOfSlicePoints26
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (points : SlicePoints26 X U π f.targetTopos) (last : LastCartesian26 X U π f) :
    ResidualCharts26 (X := X) (Y := LTopStrict.of π.sourceTopos)
      (.of_geometricMorphism π) f := by
  let : P.Quasicategory := f.targetTopos.quasicategory
  let : Q.Quasicategory := f.sourceTopos.quasicategory
  intro V x hx g
  obtain ⟨γ, point⟩ := points V x hx g
  obtain ⟨T, a, ha, hd, H, hH, hs, ht, hb⟩ :=
    sliceChartOp26 f.targetTopos X U π hπ V γ
  have bottom := congrArg Edge.edge hb
  refine ⟨_, hd, H, hH, ?_, last V γ T a ha H hH bottom⟩
  rw [← hd] at point
  obtain ⟨h, b, he, hg⟩ := point
  have eb : homEdge H t₁ = b := Edge.ext (bottom.trans he.symm)
  rw [eb]
  exact hg

/-- Check the base chart at the joint consumer for a moving slice and f.
The final tautological test is passed through unchanged. -/
private theorem bothOfSlicePoints26 (test : FinalTautTest26.{u})
    (inputs : ∀ (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
      (π : GeometricMorphism.{u, u + 1} (sl26 U) X.val.1),
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage →
      ∀ (P Q : SSet.{u + 1}) (f : GeometricMorphism.{u, u + 1} Q P),
        SlicePoints26 X U π f.targetTopos ∧ LastCartesian26 X U π f)
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α ∧
    ∀ (Z : LTopStrict.{u}) (y : (spaces.vertexEquiv _).obj _⦋0⦌),
      HasEssentiallySmallFiberAt
        (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
          (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y :=
  bothOfFinalTaut26 test (fun X U π hπ P Q f ↦
    let data := inputs X U π hπ P Q f
    residualOfSlicePoints26 X U π f hπ data.1 data.2) hα

end HigherToposTheory.EtaleRepresentableUniversal

end
