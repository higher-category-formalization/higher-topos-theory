module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.PresheafSpanDensity
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.PresheafSpanCurrying
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.ColimitConeTipTransport
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CounitSpanCylinder
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem evalAtVertex_postcomp {K X Y : SSet.{u}} (k : K _⦋0⦌) (l : X ⟶ Y) :
    (ihom K).map l ≫ evalAtVertex k Y = evalAtVertex k X ≫ l := by
  have h := uncurry_natural_right (𝟙 ((ihom K).obj X)) l
  simp only [Category.id_comp] at h
  rw [comp_evalAtVertex, h, ← Category.assoc]
  have hv := comp_evalAtVertex k (𝟙 ((ihom K).obj X))
  rw [← hv, Category.id_comp]

/-- The reflector carries the small coherent density cone to a colimit cone
at the supplied diagram, with all stages in the specified replete property. -/
private theorem exists_smallDiagramPresentation_of_reflector
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] (A K : SSet.{u})
    {L : PresheafAmbient.presheaves.{u,w} A ⟶ X}
    {G : X ⟶ PresheafAmbient.presheaves.{u,w} A}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hP : PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u,w} A))
    (hX : PresheafAmbient.AdmitsSmallColimits.{u} X)
    (V : X _⦋0⦌ → Prop) (hV : ∀ {x y : X _⦋0⦌},
      (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) → V x → V y)
    (hGen : ∀ a : (indexLift.{u,w} (A ⊗ K.op)) _⦋0⦌, ∀ s : (indexLift.{u,w} K) _⦋0⦌,
      V (((PresheafAmbient.yoneda.{u,w} (A ⊗ K.op)) ≫ (presheafProductOppositeIso A K).hom ≫
        evalAtVertex s _ ≫ L).app (op ⦋0⦌) a))
    (f : indexLift.{u,w} K ⟶ X) :
    ∃ (J : SSet.{max (u + 1) w}) (_ : FunctorToTypes.Small.{u} J)
      (d : simplicialRightCone J ⟶ (ihom (indexLift.{u,w} K)).obj X),
      simplicialRightConePoint.app J ≫ d = functionSpaceDiagramPoint f ∧ IsColimitDiagram d ∧
      ∀ (j : J _⦋0⦌) (s : (indexLift.{u,w} K) _⦋0⦌),
        V ((simplicialRightConeDiagram.app J ≫ d ≫ evalAtVertex s X).app (op ⦋0⦌) j) := by
  let P := PresheafAmbient.presheaves.{u,w} A
  let S := indexLift.{u,w} K
  let FX := (ihom S).obj X
  let : FX.Quasicategory := functorSimplicialSet_quasicategory S X
  let z := functionSpaceVertexEquiv S P (f ≫ G)
  obtain ⟨J, hJsmall, q, hTip, hq, π, hπ⟩ := exists_smallPresheafDiagramPresentation A K z
  let : FunctorToTypes.Small.{u} J := hJsmall
  let d := q ≫ (ihom S).map L
  have he (s : S _⦋0⦌) : d ≫ evalAtVertex s X = (q ≫ evalAtVertex s P) ≫ L := by
    dsimp only [d]
    rw [Category.assoc, evalAtVertex_postcomp, Category.assoc]
  have hd : IsColimitDiagram d := by
    apply (isColimitDiagram_functorSimplicialSet_iff d
      (fun s ↦ @hX J hJsmall ((simplicialRightConeDiagram.app J ≫ d) ≫ evalAtVertex s X))).2
    intro s
    rw [he]
    exact hAdj.isColimitDiagram_comp _ ((isColimitDiagram_functorSimplicialSet_iff q
      (fun s ↦ @hP J hJsmall ((simplicialRightConeDiagram.app J ≫ q) ≫ evalAtVertex s P))).1 hq s)
  have hGen' (j : J _⦋0⦌) (s : S _⦋0⦌) :
      V ((simplicialRightConeDiagram.app J ≫ d ≫ evalAtVertex s X).app (op ⦋0⦌) j) := by
    rw [he, Category.assoc, ← Category.assoc (simplicialRightConeDiagram.app J) q, hπ]
    exact hGen (π.app (op ⦋0⦌) j) s
  have hOld : simplicialRightConePoint.app J ≫ d = functionSpaceDiagramPoint (f ≫ G ≫ L) := by
    dsimp only [d]
    rw [← Category.assoc, hTip]
    change functionSpaceDiagramPoint (f ≫ G) ≫ (ihom S).map L = _
    rw [diagramPoint_comp_ihom, Category.assoc]
  obtain ⟨E, hE, hE₀, hE₁⟩ := exists_pointCylinder_of_localizationCounit hAdj hG f
  obtain ⟨d', hd', hTip', hIso⟩ := exists_colimitCone_at_equivalent_tip d hd E hE (hE₀.trans hOld.symm)
  refine ⟨J, hJsmall, d', hTip'.trans hE₁, hd', fun j s ↦ ?_⟩
  let t := (simplicialRightConeDiagram.app J).app (op ⦋0⦌) j
  obtain ⟨e⟩ := hIso t
  exact hV ((mapHomotopyCategory (evalAtVertex s X)).mapIso e) (hGen' j s)

end
end HigherToposTheory.RelativeCompactCartesianPushout
