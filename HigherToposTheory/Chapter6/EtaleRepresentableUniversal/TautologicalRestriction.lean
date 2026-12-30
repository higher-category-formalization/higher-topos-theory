module

import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartRestriction
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SliceCharts
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionPath
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import HigherToposTheory.Chapter6.PreservedPullbackSquares
import HigherToposTheory.Chapter4.PushoutPasting
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

section
/-! HTT Remark 6.3.5.26 (p. 630), representable base change in the converse.
The two tautological chart squares reduce to one test with final target. -/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.SiteSheaves (uliftEdge)
open scoped Simplicial

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

set_option backward.isDefEq.respectTransparency false

private theorem cartesianRestriction26 {A B : SSet.{v}} [B.Quasicategory]
    {F G : A ⟶ B} (H : SSet.Homotopy F G) (d : Δ[1] ⟶ A) :
    IsCartesianHom (arrowEndpoint B 1)
      (natTransWhiskerLeft d rfl rfl (natTransHom H)) ↔
    IsPullbackSquare (d ▷ (Δ[1] : SSet.{v}) ≫ H.h) := by
  have : ((ihom (Δ[1] : SSet.{v})).obj B).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : InnerFibration (arrowEndpoint B 1) := arrowTarget_innerFibration
  rw [natTransWhiskerLeft_natTransHom d rfl rfl H (homotopyPrecomp d H) rfl,
    natTransHom, isCartesianHom_homMk_iff, isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  change IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm
    (SSet.yonedaEquiv (curry (homotopyPrecomp d H).h)))) ↔ _
  rw [Equiv.symm_apply_apply, uncurry_curry]
  rfl

/-- Use the same representative of the transformation on all three faces. -/
private theorem cancelPrism26 {A B : SSet.{v}} [B.Quasicategory]
    {F G : A ⟶ B} (τ : functorHomotopyObj F ⟶ functorHomotopyObj G)
    (σ : Δ[2] ⟶ A)
    (hr : IsCartesianHom (arrowEndpoint B 1)
      (natTransWhiskerLeft (stdSimplex.δ (0 : Fin 3) ≫ σ) rfl rfl τ))
    (ho : IsCartesianHom (arrowEndpoint B 1)
      (natTransWhiskerLeft (stdSimplex.δ (1 : Fin 3) ≫ σ) rfl rfl τ)) :
    IsCartesianHom (arrowEndpoint B 1)
      (natTransWhiskerLeft (stdSimplex.δ (2 : Fin 3) ≫ σ) rfl rfl τ) := by
  obtain ⟨H, rfl⟩ := HigherToposTheory.exists_natTransHom_eq τ
  rw [cartesianRestriction26] at hr ho ⊢
  let prism := σ ▷ (Δ[1] : SSet.{v}) ≫ H.h
  have face (i : Fin 3) :
      (stdSimplex.δ i ⊗ₘ 𝟙 Δ[1]) ≫ prism =
        (stdSimplex.δ i ≫ σ) ▷ (Δ[1] : SSet.{v}) ≫ H.h := by
    simp only [prism, tensorHom_id, comp_whiskerRight, Category.assoc]
  rw [← face 0] at hr
  rw [← face 1] at ho
  rw [← face 2]
  exact (isPullbackSquare_left_iff_outer_of_right prism hr).2 ho

/-- One final target per topos, shared by all the edges tested there. -/
private def FinalTautTest26 : Prop :=
  ∀ {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z),
    let : Z.Quasicategory := hZ.quasicategory
    ∃ t : Z _⦋0⦌, IsFinal Z t ∧
      ∀ (X : Z _⦋0⦌) (f : Z.Edge X t),
        IsCartesianHom (arrowEndpoint (largeSheaves.{u} Z : SSet) 1)
          (natTransWhiskerLeft (SSet.yonedaEquiv.symm (uliftEdge f).edge)
            rfl rfl (tautSliceNatTrans hZ))

/-- Lower only to form the triangle in Z. The left face after lifting is
the given d, including when d is itself the image of another edge. -/
private theorem tautCartesian26 (test : FinalTautTest26.{u})
    {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj Z) :
    let : Z.Quasicategory := hZ.quasicategory
    IsCartesianHom (arrowEndpoint (largeSheaves.{u} Z : SSet) 1)
      (natTransWhiskerLeft d rfl rfl (tautSliceNatTrans hZ)) := by
  let : Z.Quasicategory := hZ.quasicategory
  obtain ⟨t, ht, check⟩ := test hZ
  let a : Z _⦋1⦌ := (SSet.yonedaEquiv d).down
  let g := SSet.Edge.mk' a
  obtain ⟨b, hb₁, hb₀⟩ := ht.exists_hom (Z.δ 0 a)
  let f : Z.Edge (Z.δ 0 a) t := Edge.mk b hb₁ hb₀
  obtain ⟨w, hw⟩ := exists_edge_of_homotopyCategory_hom (homMk g ≫ homMk f)
  obtain ⟨c⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hw.symm
  let σ := liftSimplex (SSet.yonedaEquiv.symm c.simplex)
  have left : stdSimplex.δ (2 : Fin 3) ≫ σ = d := by
    unfold σ
    rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂, liftEdge26]
    exact SSet.yonedaEquiv.symm_apply_apply d
  rw [← left]
  apply cancelPrism26 (tautSliceNatTrans hZ) σ
  · unfold σ
    rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀, liftEdge26]
    exact check _ f
  · unfold σ
    rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁, liftEdge26]
    exact check _ w

set_option quotPrecheck false
local notation "t₁" => (stdSimplex.obj₀Equiv (n := 1)).symm 1

variable {P : SSet.{u + 1}}
  {X Y : LTopStrict.{u}} {π : X.val.1 ⟶ Y.val.1} (hπ : IsInverseImageFunctor π)

local notation "απ" => lTopRepresentableEdge (X := X) (Y := Y) (f := π) hπ
variable {Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)
local notation "Rₚ" => lTopSheafRestriction f.targetTopos

/-- The remaining data from ChartYoneda26.GeometricCharts26, retaining the
same witness, bottom equation and comparison square over Q. -/
private def ResidualCharts26 : Prop :=
  let : P.Quasicategory := f.targetTopos.quasicategory
  let : Q.Quasicategory := f.sourceTopos.quasicategory
  let ShP : SSet.{u + 2} := largeSheaves.{u} P
  let ShQ : SSet.{u + 2} := largeSheaves.{u} Q
  let p := arrowEndpoint ShP 1
  let w := functionSpaceVertexEquiv _ _ (απ ≫ Rₚ)
  ∀ (V : P _⦋0⦌) (x : ShP _⦋0⦌) (hx : x.1 = printedYonedaVertex V)
    (g : ShP.Edge x (p.app (op ⦋0⦌) w)),
    ∃ (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
      (hd : d.app (op ⦋0⦌) t₁ = ULift.up V)
      (H : SSet.Homotopy (d ≫ etaleSliceOpFunctor f.targetTopos)
        (opEdgeMap (X := (LTop.{u} : SSet.{u + 2}))
          (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge))),
      let k := natTransHom (chartYoneda26 f.targetTopos d (X := X) (Y := Y) hπ H)
      let h : x = (smallToLargeSheaves P).app (op ⦋0⦌) (d.app (op ⦋0⦌) t₁) := by
        rw [hd]
        exact Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
      IsPullbackSquare H.h ∧
      (eqToHom (congrArg HomotopyCategory.mk h) ≫
        evalNatTrans (tautSliceNatTrans f.targetTopos) (d.app (op ⦋0⦌) t₁) ≫
          (mapHomotopyCategory Rₚ).map ((mapHomotopyCategory lTopYoneda).map (homMk (homEdge H t₁))) =
        homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (απ ≫ Rₚ) t₁)) ∧
      IsCartesianHom (arrowEndpoint ShQ 1)
        (natTransWhiskerLeft d rfl rfl (natTransHom (etaleSliceComparisonSheafHomotopy f)) ≫
          natTransWhiskerRight (lTopSheafRestriction f.sourceTopos) rfl rfl k)

private theorem geometricChartsOfFinal26 (test : FinalTautTest26.{u})
    (charts : ResidualCharts26 (X := X) (Y := Y) hπ f) :
    GeometricCharts26 (X := X) (Y := Y) hπ f := by
  let : P.Quasicategory := f.targetTopos.quasicategory
  let : Q.Quasicategory := f.sourceTopos.quasicategory
  intro V x hx g
  obtain ⟨d, hd, H, hH, hg, hQ⟩ := charts V x hx g
  exact ⟨d, hd, H, hH, hg, tautCartesian26 test f.targetTopos d, hQ,
    tautCartesian26 test f.sourceTopos
      (d ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage)⟩

/-- Check the moving slice and base change directly at the joint consumer. -/
private theorem bothOfFinalTaut26 (test : FinalTautTest26.{u})
    (inputs : ∀ (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
      (π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1)) X.val.1),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1))
        π.inverseImage →
      ∀ (P Q : SSet.{u + 1}) (f : GeometricMorphism.{u, u + 1} Q P),
        ResidualCharts26 (X := X) (Y := LTopStrict.of π.sourceTopos)
          (.of_geometricMorphism π) f)
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α ∧
    ∀ (Z : LTopStrict.{u}) (y : (spaces.vertexEquiv _).obj _⦋0⦌),
      HasEssentiallySmallFiberAt
        (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
          (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y :=
  bothOfSliceCharts (fun X U π hπ P Q f ↦
    chosenChartOfInputs26 f _ (chartInputsOfSquares26 f _
      (chartSquaresOfGeometric26 (X := X) (Y := LTopStrict.of π.sourceTopos)
        (.of_geometricMorphism π) f
        (geometricChartsOfFinal26 (X := X) (Y := LTopStrict.of π.sourceTopos)
          (.of_geometricMorphism π) f test (inputs X U π hπ P Q f))))) hα

end HigherToposTheory.EtaleRepresentableUniversal

end
