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
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TautologicalRestriction
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams

section
/-! HTT Remark 6.3.5.26, p. 630. Paste the slice comparison onto the chosen chart. -/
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

/-- The precise input from Dharmavati213's
`isPushoutSquare_etaleSliceComparison_of_isFinal` in the slice pullback colimit charts. -/
private def TerminalComparison26 : Prop :=
  ∀ {W Z : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} W Z)
    (e₀ : (Δ[1] : SSet.{u + 1}) ⟶ Z) (_ht : IsFinal Z (edgeVertex e₀ 1)),
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    IsPushoutSquare
      ((opEdgeMap ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ U.map e₀) ⊗ₘ
          𝟙 (Δ[1] : SSet.{u + 2})) ≫ (etaleSliceComparison f).h)

private theorem reversedFace26 {A B : SSet.{v}} (d : Δ[1] ⟶ A)
    (s : A.op ⊗ Δ[1] ⟶ B) :
    squareOpIso.inv ≫ opFunctor.map ((opEdgeMap d ⊗ₘ 𝟙 Δ[1]) ≫ s) =
      d ▷ (Δ[1] : SSet.{v}) ≫
        (opFunctorCompOpFunctorIso.app A).inv ▷ (Δ[1] : SSet.{v}) ≫
          oppositeReversedCylinder s := by
  have he : opEdgeMap (opEdgeMap d) = d ≫ (opFunctorCompOpFunctorIso.app A).inv := by
    apply (cancel_mono (opFunctorCompOpFunctorIso.app A).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact opEdgeMap_opEdgeMap_hom d
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← he]
  rfl

variable {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)

/-- Cancel the two terminal faces in the naturality prism of the geometric comparison. -/
private theorem comparisonAt26 (test : TerminalComparison26.{u})
    (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P) :
    IsCartesianHom (arrowEndpoint (LTop.{u} : SSet.{u + 2}).op 1)
      (natTransWhiskerLeft d rfl rfl (natTransHom (pushComparison26 f))) := by
  let : P.Quasicategory := f.targetTopos.quasicategory
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  obtain ⟨t, ht⟩ := f.targetTopos.connectivityAmbient.exists_isFinal
  have check (x : P _⦋0⦌) (e : P.Edge x t) :
      IsCartesianHom (arrowEndpoint (LTop.{u} : SSet.{u + 2}).op 1)
        (natTransWhiskerLeft (liftSimplex (SSet.yonedaEquiv.symm e.edge)) rfl rfl
          (natTransHom (pushComparison26 f))) := by
    have hend : edgeVertex (SSet.yonedaEquiv.symm e.edge) 1 = t := by
      rw [← edge_δ_zero, Equiv.apply_symm_apply, e.tgt_eq]
    have h := (isPushoutSquare_iff_isPullbackSquare_op _).1
      (test f (SSet.yonedaEquiv.symm e.edge) (hend.symm ▸ ht))
    rw [reversedFace26] at h
    rw [cartesianRestriction26]
    exact h
  let a : P _⦋1⦌ := (SSet.yonedaEquiv d).down
  let g := SSet.Edge.mk' a
  obtain ⟨b, hb₁, hb₀⟩ := ht.exists_hom (P.δ 0 a)
  let r : P.Edge (P.δ 0 a) t := Edge.mk b hb₁ hb₀
  obtain ⟨w, hw⟩ := exists_edge_of_homotopyCategory_hom (homMk g ≫ homMk r)
  obtain ⟨c⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hw.symm
  let σ := liftSimplex (SSet.yonedaEquiv.symm c.simplex)
  have left : stdSimplex.δ (2 : Fin 3) ≫ σ = d := by
    unfold σ
    rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂, liftEdge26]
    exact SSet.yonedaEquiv.symm_apply_apply d
  rw [← left]
  apply cancelPrism26 (natTransHom (pushComparison26 f)) σ
  · unfold σ
    rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀]
    exact check _ r
  · unfold σ
    rw [stdSimplex_δ_comp_liftSimplex, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁]
    exact check _ w

/-- A pullback representative is equivalent to Cartesianity of its arrow class. -/
private theorem cartesianClass26 {B : SSet.{v}} [B.Quasicategory] {a b : Δ[1] ⟶ B}
    (H : SSet.Homotopy a b) :
    IsCartesianHom (arrowEndpoint B 1) (natTransHom H) ↔ IsPullbackSquare H.h := by
  have : ((ihom (Δ[1] : SSet.{v})).obj B).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : InnerFibration (arrowEndpoint B 1) := arrowTarget_innerFibration
  rw [natTransHom, isCartesianHom_homMk_iff, isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  change IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)))) ↔ _
  rw [Equiv.symm_apply_apply, uncurry_curry]

/-- Keep the prescribed association of the source of pushAt26. -/
private theorem reindexComparison26 {A B : SSet.{v}} {F G : A ⟶ B}
    (d : Δ[1] ⟶ A) {a : Δ[1] ⟶ B} (ha : d ≫ F = a)
    (τ : functorHomotopyObj F ⟶ functorHomotopyObj G)
    (h : IsCartesianHom (arrowEndpoint B 1) (natTransWhiskerLeft d rfl rfl τ)) :
    IsCartesianHom (arrowEndpoint B 1) (natTransWhiskerLeft d ha rfl τ) := by
  subst a
  exact h

/-- The final conjunct of ResidualCharts26 for the original d and H. -/
private theorem residualCartesian26 (test : TerminalComparison26.{u})
    (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
    {X Y : LTopStrict.{u}} {π : X.val.1 ⟶ Y.val.1} (hπ : IsInverseImageFunctor π)
    (H : SSet.Homotopy (d ≫ etaleSliceOpFunctor f.targetTopos)
      (opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge)))
    (hH : IsPullbackSquare H.h) :
    IsCartesianHom (arrowEndpoint (largeSheaves.{u} Q : SSet) 1)
      (natTransWhiskerLeft d rfl rfl (natTransHom (etaleSliceComparisonSheafHomotopy f)) ≫
        natTransWhiskerRight (lTopSheafRestriction f.sourceTopos) rfl rfl
          (natTransHom (chartYoneda26 f.targetTopos d (X := X) (Y := Y) hπ H))) := by
  let B := (LTop.{u} : SSet.{u + 2}).op
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : B.Quasicategory := quasicategory_op
  have : ((ihom (Δ[1] : SSet.{u + 2})).obj B).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : InnerFibration (arrowEndpoint B 1) := arrowTarget_innerFibration
  obtain ⟨K, hK⟩ := existsChartPaste26 d (X := X) (Y := Y) hπ f H
  apply chartPushCartesian26 d (X := X) (Y := Y) hπ f H K hK
  rw [← cartesianClass26, show natTransHom K = _ from hK]
  apply ((cartesianClass26 H).2 hH).comp_iff.2
  exact reindexComparison26 d (Category.assoc d (pushLift26 f)
    (etaleSliceOpFunctor f.sourceTopos)).symm _ (comparisonAt26 f test d)

set_option quotPrecheck false
local notation "t₁" => (stdSimplex.obj₀Equiv (n := 1)).symm 1
local notation "Rₚ" => lTopSheafRestriction f.targetTopos

/-- The unchanged input over P, with the entire comparison over Q removed. -/
private def SourceCharts26 {X Y : LTopStrict.{u}} {π : X.val.1 ⟶ Y.val.1}
    (hπ : IsInverseImageFunctor π) : Prop :=
  let απ := lTopRepresentableEdge (X := X) (Y := Y) (f := π) hπ
  let : P.Quasicategory := f.targetTopos.quasicategory
  let ShP : SSet.{u + 2} := largeSheaves.{u} P
  let p := arrowEndpoint ShP 1
  let w := functionSpaceVertexEquiv _ _ (απ ≫ Rₚ)
  ∀ (V : P _⦋0⦌) (x : ShP _⦋0⦌) (hx : x.1 = printedYonedaVertex V)
    (g : ShP.Edge x (p.app (op ⦋0⦌) w)),
    ∃ (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
      (hd : d.app (op ⦋0⦌) t₁ = ULift.up V)
      (H : SSet.Homotopy (d ≫ etaleSliceOpFunctor f.targetTopos)
        (opEdgeMap (X := (LTop.{u} : SSet.{u + 2}))
          (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) (f := π) hπ).edge))),
      let h : x = (smallToLargeSheaves P).app (op ⦋0⦌) (d.app (op ⦋0⦌) t₁) := by
        rw [hd]
        exact Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
      IsPullbackSquare H.h ∧
      (eqToHom (congrArg HomotopyCategory.mk h) ≫
        evalNatTrans (tautSliceNatTrans f.targetTopos) (d.app (op ⦋0⦌) t₁) ≫
          (mapHomotopyCategory Rₚ).map ((mapHomotopyCategory lTopYoneda).map (homMk (homEdge H t₁))) =
        homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (απ ≫ Rₚ) t₁))

/-- Test the paste on the moving slice input of bothOfSliceCharts.
The point equation and the separate tautological test pass through unchanged. -/
private theorem bothOfSourceCharts26 (comparison : TerminalComparison26.{u})
    (test : FinalTautTest26.{u})
    (inputs : ∀ (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
      (π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1)) X.val.1),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1))
        π.inverseImage →
      ∀ (P Q : SSet.{u + 1}) (f : GeometricMorphism.{u, u + 1} Q P),
        SourceCharts26 f (X := X) (Y := LTopStrict.of π.sourceTopos)
          (.of_geometricMorphism π))
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) :
    IsUniversalLTopSheafMorphism α ∧
    ∀ (Z : LTopStrict.{u}) (y : (spaces.vertexEquiv _).obj _⦋0⦌),
      HasEssentiallySmallFiberAt
        (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
          (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y := by
  refine bothOfFinalTaut26 test ?_ hα
  intro X U π hπ P Q f
  let : P.Quasicategory := f.targetTopos.quasicategory
  let : Q.Quasicategory := f.sourceTopos.quasicategory
  intro V x hx g
  obtain ⟨d, hd, H, hH, hg⟩ := inputs X U π hπ P Q f V x hx g
  exact ⟨d, hd, H, hH, hg, residualCartesian26 f comparison d
    (X := X) (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π) H hH⟩

end HigherToposTheory.EtaleRepresentableUniversal

end
