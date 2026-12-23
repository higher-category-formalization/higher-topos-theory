module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
public import HigherToposTheory.Chapter3.MarkedSharpSliceRefinementRoof
public import HigherToposTheory.Chapter3.MarkedSharpSliceAdjustedTarget
public import HigherToposTheory.Chapter3.MarkedUnstraighteningProjectionNaturality
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSourceChangeComposition
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
import all HigherToposTheory.Chapter3.MarkedUnstraighteningProjectionNaturality
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpRestriction
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {A B P : SSet.{u}} (p : A ⟶ B) (q : B ⟶ P) (u : A ⟶ P)
  (h : p ≫ q = u)

private abbrev originalLocalSliceEdge (F G : MarkedRealizedDiagram P) :
    (sharpMapOver (unstraightenedLocal q F) (unstraightenedLocal q G) : SSet.{u}) ⟶
      (sharpMapOver (unstraightenedLocal u F) (unstraightenedLocal u G) : SSet.{u}) :=
  sharpMapOverRestriction (g := p)
    (isPullback_originalLocalEdgeProjection p q u F h)
    (isPullback_originalLocalEdgeProjection p q u G h)

private theorem originalLocalEdgeIso_hom_eq (F : MarkedRealizedDiagram P) :
    (originalLocalEdgeIso p q u F h).hom =
      (markedUn (S := A)).map ((sharpLabelTargetIso (coherentRealization.map q)
        (coherentRealization.map p) (coherentRealization.map u) (realizedEdge_w p q u h) F).inv) := by
  subst u
  unfold originalLocalEdgeIso realizedRestrictionPastingIso sharpLabelTargetIso
  simp only [Functor.mapIso_hom, Iso.app_hom, Iso.symm_inv, Iso.trans_inv, Iso.trans_hom,
    eqToIso.inv, eqToIso.hom, NatTrans.comp_app, eqToHom_app]

private theorem originalLocalEdgeProjection_adjustTarget (G : MarkedRealizedDiagram P) :
    ((markedUn (S := A)).map ((sharpLabelTargetIso (coherentRealization.map q)
      (coherentRealization.map p) (coherentRealization.map u) (realizedEdge_w p q u h) G).hom)).left ≫
        (originalLocalEdgeProjection p q u G h).left =
      (originalUnstraighteningProjection p (realizedLocalDiagram q G)).left := by
  let e := sharpLabelTargetIso (coherentRealization.map q) (coherentRealization.map p)
    (coherentRealization.map u) (realizedEdge_w p q u h) G
  let U := markedUn (S := A)
  let f := originalUnstraighteningProjection p (realizedLocalDiagram q G)
  change (U.map e.hom).left ≫ (originalLocalEdgeIso p q u G h).hom.left ≫ f.left = _
  rw [originalLocalEdgeIso_hom_eq]
  have hh : (U.map e.hom).left ≫ (U.map e.inv).left = 𝟙 _ :=
    congrArg (fun k : (U.obj _) ⟶ (U.obj _) ↦ k.left) ((U.mapIso e).hom_inv_id)
  change (U.map e.hom).left ≫ (U.map e.inv).left ≫ f.left = _
  rw [← Category.assoc, hh, Category.id_comp]

private theorem originalLocalEdgeProjection_sourceSquare (F : MarkedRealizedDiagram P)
    {X : MarkedRealizedDiagram A} {Y : MarkedRealizedDiagram B}
    (a : X ⟶ realizedLocalDiagram u F) (b : Y ⟶ realizedLocalDiagram q F)
    (c : X ⟶ (realizedRestriction p).obj Y)
    (hc : c ≫ (realizedRestriction p).map b =
      a ≫ (sharpLabelTargetIso (coherentRealization.map q) (coherentRealization.map p)
        (coherentRealization.map u) (realizedEdge_w p q u h) F).inv) :
    ((markedUn (S := A)).map a).left ≫ (originalLocalEdgeProjection p q u F h).left =
      ((markedUn (S := A)).map c).left ≫ (originalUnstraighteningProjection p Y).left ≫
        ((markedUn (S := B)).map b).left := by
  let U := markedUn (S := A)
  let V := markedUn (S := B)
  let R := realizedRestriction p
  let f := originalUnstraighteningProjection p (realizedLocalDiagram q F)
  let g := originalUnstraighteningProjection p Y
  let e := (sharpLabelTargetIso (coherentRealization.map q) (coherentRealization.map p)
    (coherentRealization.map u) (realizedEdge_w p q u h) F).inv
  have hh : (U.map c).left ≫ (U.map (R.map b)).left = (U.map a).left ≫ (U.map e).left := by
    have hf := congrArg (fun k : U.obj X ⟶ U.obj (R.obj (realizedLocalDiagram q F)) ↦ k.left)
      (congrArg U.map hc)
    rw [U.map_comp, U.map_comp] at hf
    exact hf
  change (U.map a).left ≫ (originalLocalEdgeIso p q u F h).hom.left ≫ f.left =
    (U.map c).left ≫ g.left ≫ (V.map b).left
  rw [originalLocalEdgeIso_hom_eq, ← Category.assoc, ← hh, Category.assoc, originalUnstraighteningProjection_left_natural]

/-- Original local sharp slice restriction commutes with the exact
fibrant refinement roof on a realized attachment edge. -/
private theorem originalLocalSliceEdge_refinementRoof (F G : MarkedRealizedDiagram P)
    {X : MarkedRealizedDiagram A} {Y : MarkedRealizedDiagram B}
    (a : X ⟶ realizedLocalDiagram u F) (b : Y ⟶ realizedLocalDiagram q F)
    (c : X ⟶ (realizedRestriction p).obj Y)
    (hc : c ≫ (realizedRestriction p).map b =
      a ≫ (sharpLabelTargetIso (coherentRealization.map q) (coherentRealization.map p)
        (coherentRealization.map u) (realizedEdge_w p q u h) F).inv) :
    originalLocalSliceEdge p q u h F G ≫
      sharpMapOverPrecomp ((markedUn (S := A)).map a) (unstraightenedLocal u G) =
      sharpMapOverPrecomp ((markedUn (S := B)).map b) (unstraightenedLocal q G) ≫
        refinedSharpSliceRestriction p Y (realizedLocalDiagram q G) X (realizedLocalDiagram u G) c
          ((sharpLabelTargetIso (coherentRealization.map q) (coherentRealization.map p)
            (coherentRealization.map u) (realizedEdge_w p q u h) G).hom) := by
  let ha := isPullback_originalLocalEdgeProjection p q u F h
  let hk := isPullback_originalUnstraighteningProjection p Y
  let hb := isPullback_originalLocalEdgeProjection p q u G h
  let hB := isPullback_originalUnstraighteningProjection p (realizedLocalDiagram q G)
  let U := markedUn (S := A)
  let V := markedUn (S := B)
  let d := (sharpLabelTargetIso (coherentRealization.map q) (coherentRealization.map p)
    (coherentRealization.map u) (realizedEdge_w p q u h) G).hom
  have he := originalLocalEdgeProjection_adjustTarget p q u h G
  have hs := originalLocalEdgeProjection_sourceSquare p q u h F a b c hc
  rw [show originalLocalSliceEdge p q u h F G = sharpMapOverRestriction ha hb from rfl,
    sharpMapOverRestriction_refinementRoof ha hk hb (V.map b) (U.map a) (U.map c) hs]
  have hw := sharpMapOverRestriction_adjustedTarget hk hB hb (U.map c) (U.map d) he
  let m := sharpMapOverPrecomp (V.map b) (unstraightenedLocal q G)
  let n := sharpMapOverRestriction (g := p) hk hB
  let v := sharpMapOverPrecomp (U.map c) (unstraightenedLocal p (realizedLocalDiagram q G))
  let w := sharpMapOverPostcomp (unstraightenedGlobal X) (U.map d)
  change m ≫ (sharpMapOverRestriction hk hb ≫ sharpMapOverPrecomp (U.map c) (unstraightenedLocal u G)) =
    m ≫ n ≫ v ≫ w
  exact congrArg (m ≫ ·) hw.symm

end
end HigherToposTheory
