module

import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalChart
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChartEvaluation
import all HigherToposTheory.Chapter6.SquareCorners
import HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.FreeCocompletionCriterion
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import HigherToposTheory.Chapter3.CartesianExponentials

section
open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly
set_option backward.isDefEq.respectTransparency false
open MonoidalClosed EtaleGroupoidResolution SliceClassification
open DisjointCoproductPullback

/-- Keep the triangle in the arrow category and both its evaluations. -/
private def RightComposition {C : SSet.{u}}
    (s r o : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    {x b y : C _⦋0⦌} (xb : Edge x b) (by' : Edge b y) (xy : Edge x y)
    (σ : C _⦋2⦌) : Prop :=
  ∃ (v w z : ((ihom Δ[1]).obj C) _⦋0⦌)
    (F : Edge v w) (G : Edge w z) (K : Edge v z)
    (p : Edge.CompStruct F G K) (τ : Edge.CompStruct xb by' xy),
    SSet.yonedaEquiv.symm F.edge = curry s ∧
    SSet.yonedaEquiv.symm G.edge = curry r ∧
    SSet.yonedaEquiv.symm K.edge = curry o ∧
    (p.map (arrowEndpoint C 0)).simplex = τ.simplex ∧
    (p.map (arrowEndpoint C 1)).simplex = σ

private theorem rightComposition_of_pasted {C : SSet.{u}}
    {s r o : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c y d : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} {by' : Edge b y} {cd : Edge c d} {yd : Edge y d} {ad : Edge a d}
    (hs : IsSquareWithSides s xa xb ac bc) (hr : IsSquareWithSides r bc by' cd yd)
    {xy : Edge x y} (ho : IsSquareWithSides o xa xy ad yd)
    {σ : C _⦋2⦌} (hp : Pasted s r o σ) :
    RightComposition s r o xb by' xy σ := by
  obtain ⟨P,h₂,h₀,h₁,hσ⟩ := hp
  obtain ⟨v,w,F,hF,hv,hf,_,hw⟩ := exists_edge_of_square hs.left hs.top hs.bottom hs.right
  obtain ⟨w',z,G,hG,hw',hg,_,hz⟩ := exists_edge_of_square hr.left hr.top hr.bottom hr.right
  obtain ⟨v',z',K,hK,hv',hk,_,hz'⟩ := exists_edge_of_square ho.left ho.top ho.bottom ho.right
  obtain rfl : w = w' := arrowVertex_ext (hw.symm.trans hw')
  obtain rfl : v = v' := arrowVertex_ext (hv.symm.trans hv')
  obtain rfl : z = z' := arrowVertex_ext (hz.symm.trans hz')
  let p : Edge.CompStruct F G K := Edge.CompStruct.mk (SSet.yonedaEquiv P)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, ← hF, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, ← hG, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, ← hK, Equiv.apply_symm_apply])
  let q := p.map (arrowEndpoint C 0)
  refine ⟨v,w,z,F,G,K,p,⟨q.simplex,q.d₂.trans hf.symm,q.d₀.trans hg.symm,q.d₁.trans hk.symm⟩,
    hF,hG,hK,rfl,?_⟩
  change (arrowEndpoint C 1).app _ (SSet.yonedaEquiv P) = σ
  rw [← SSet.yonedaEquiv_comp, hσ, Equiv.apply_symm_apply]


end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityAssembly
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly
set_option backward.isDefEq.respectTransparency false
open MonoidalClosed EtaleGroupoidResolution SliceClassification
open UniversalToposSheafMorphisms

/-- HTT 6.3.5.25, p. 631. Choose the transported fiber square together with
the triangle composing its two squares in the arrow category. The parameter
of the comparison homotopy is the horizontal direction of the paste. -/
private theorem EtaleFiberData.transportWithPaste
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hUniv : IsUniversalLTopSheafMorphism.{u} α)
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Y X)
    {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) tX)
    {η : (largeSheaves.{u} X : SSet.{u + 2}).Edge tX
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
    (d : EtaleFiberData.{u} α f.targetTopos tX η) :
    let L := (largeGeometricMorphism.{u} f).inverseImage
    let H := lTopBaseChangeComparisonHomotopy.{u} f
    ∃ (tr : EtaleTransportData α f d)
      (σ : Edge.CompStruct (η.map L) (homEdge H (edgeTgt α)) tr.botComp),
      RightComposition (d.square ≫ L) ((α ▷ Δ[1]) ≫ H.h) tr.squareY
        (d.topEdge.map L) (homEdge H (edgeSrc α)) tr.topComp σ.simplex := by
  intro L H
  have hL : IsLeftExact L := (largeGeometricMorphism.{u} f).leftExact
  have left := isPullbackSquare_postcomp_of_isLeftExact hL d.isPullback
  have right : IsPullbackSquare (inducedLTopSquare f α) :=
    (isUniversalLTopSheafMorphism_iff α).1 hUniv X Y f
  have sl := isSquareWithSides_postcomp L d.sides
  have sr := isSquareWithSides_inducedLTopSquare f α
  let σ := (η.map L).compStruct (homEdge H (edgeTgt α))
  obtain ⟨sq,top,hpb,hs,hpaste⟩ := pasteOver left right sl sr σ
  have comp := rightComposition_of_pasted sl sr hs hpaste
  obtain ⟨r, hCorep, hYon, hTaut⟩ :=
    exists_transportedGenerator_corepresentable_and_tautological.{u} f d.gen d.corep_gen
  refine ⟨⟨sq, top, _, hpb, hs, hL.isFinal_image htX, ?_,
    (HomotopyCategory.homMk_comp_homMk σ).symm, r, hCorep, hYon, hTaut⟩, σ, comp⟩
  obtain ⟨_,_,_,_,_,_,_,τ,_⟩ := comp
  exact (HomotopyCategory.homMk_comp_homMk τ).symm


end HigherToposTheory.EtaleRepresentabilityAssembly

end
