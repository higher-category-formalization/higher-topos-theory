module

public import HigherToposTheory.Chapter3.MarkedSliceSharpContinuousLimits
public import HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
import all HigherToposTheory.Chapter3.MarkedSliceSharpContinuousLimits
import all HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
import all HigherToposTheory.Chapter3.MarkedPresheafBarRealizedFatContinuity
import all HigherToposTheory.Chapter3.MarkedPresheafHomotopyCartesianIso
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatCofibrant
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndFibrations
import all HigherToposTheory.Chapter3.SharpMappingColimitComparison

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite Order SSet
open HigherToposTheory.InverseLimitMatching
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u w

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {J : Type u} [LinearOrder J] [WellFoundedLT J]

/-- Transport the matching comparison to the supplied actual limit cones. -/
private theorem geometricWeakEquivalence_of_matchingLimitComparison
    {J : Type w} [LinearOrder J] [WellFoundedLT J] [HasLimitsOfSize.{w,w} SSet.{u}]
    {A B : Jᵒᵖ ⥤ SSet.{u}} (η : A ⟶ B)
    {c : Cone A} {d : Cone B} (hc : IsLimit c) (hd : IsLimit d)
    (m : c.pt ⟶ d.pt) (hm : ∀ j, m ≫ d.π.app j = c.π.app j ≫ η.app j)
    (hA : ∀ j, (A.obj (op j)).KanComplex) (hB : ∀ j, (B.obj (op j)).KanComplex)
    (hfA : ∀ j, Fibration (matchingMap A j)) (hfB : ∀ j, Fibration (matchingMap B j))
    (hη : ∀ j, simplicialGeometricWeakEquivalences (η.app (op j))) :
    simplicialGeometricWeakEquivalences m := by
  let I := (Set.univ : Set J)
  let T : Iᵒᵖ ≌ Jᵒᵖ := (OrderIso.Set.univ (α := J)).equivalence.op
  let c' := c.whisker T.functor
  let d' := d.whisker T.functor
  let hc' := hc.whiskerEquivalence T
  let hd' := hd.whiskerEquivalence T
  let η' := restrictMap η I
  let l := limMap η'
  let e : c.pt ≅ limit (InverseLimitMatching.restrict A I) := hc'.conePointUniqueUpToIso (limit.isLimit _)
  let f : d.pt ≅ limit (InverseLimitMatching.restrict B I) := hd'.conePointUniqueUpToIso (limit.isLimit _)
  have he (j : Iᵒᵖ) : e.hom ≫ limit.π _ j = c'.π.app j :=
    IsLimit.conePointUniqueUpToIso_hom_comp hc' (limit.isLimit _) j
  have hf (j : Iᵒᵖ) : f.hom ≫ limit.π _ j = d'.π.app j :=
    IsLimit.conePointUniqueUpToIso_hom_comp hd' (limit.isLimit _) j
  have hcomp : m ≫ f.hom = e.hom ≫ l := by
    apply limit.hom_ext
    intro j
    have hL : l ≫ limit.π _ j = limit.π _ j ≫ η'.app j := limMap_π η' j
    calc
      (m ≫ f.hom) ≫ limit.π _ j = m ≫ d'.π.app j :=
        (Category.assoc _ _ _).trans (congrArg (m ≫ ·) (hf j))
      _ = c'.π.app j ≫ η'.app j := hm (op j.unop.val)
      _ = (e.hom ≫ l) ≫ limit.π _ j := by rw [Category.assoc, hL, ← Category.assoc, he j]
  let q : Arrow.mk m ≅ Arrow.mk l := Arrow.isoMk e f hcomp.symm
  exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff q).2
    (geometricWeakEquivalence_limMap_of_inverseKanDiagrams η hA hB hfA hfB hη isLowerSet_univ)

variable {S : SSet.{u}} (F Z : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))
  (X Y : MarkedSSetOver S)

private theorem kanComplex_markedOriginalRestrictedSharp
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj S))]
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) =
      projectiveCofibrations (coherentRealization.obj S))
    (hZ : projectiveFibrations (coherentRealization.obj S) (terminal.from Z)) (K : Over S) :
    ((markedOriginalRestrictedSharpFunctor F Z).obj (op K)).KanComplex := by
  let W := (relativeRealizedMarkedFatDiagram F).obj K
  let : IsCofibrant W := isCofibrant_relativeRealizedMarkedFatDiagram_obj F hPC K
  have hc : projectiveCofibrations (coherentRealization.obj S) (initial.to W) :=
    hPC ▸ mem_cofibrations (initial.to W)
  let : ((originalExtendedSharp F Z).obj (op K)).KanComplex := kanComplex_markedSharpDiagramEnd hc Z hZ
  exact kanComplex_of_iso_for_square (originalExtendedToRestrictedIso F Z (op K))

/-- The actual inverse comparison of marked sharp ends and marked slice
mapping spaces upgrades to the original apex map whenever it is a weak
equivalence at the stages and commutes with the original cone maps. -/
private theorem geometricWeakEquivalence_originalMatchingComparison
    [IsFiltered J] [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj S))]
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) =
      projectiveCofibrations (coherentRealization.obj S))
    (hZ : projectiveFibrations (coherentRealization.obj S) (terminal.from Z))
    (hY : markedAnodyne.rlp Y.hom)
    (K : J ⥤ Over S) [K.IsWellOrderContinuous]
    (hK : ∀ {i j : J} (h : i ⋖ j), Mono (K.map (homOfLE h.lt.le)).left)
    {c : Cocone K} (hc : IsColimit c)
    (η : K.op ⋙ markedOriginalRestrictedSharpFunctor F Z ⟶ K.op ⋙ sharpSourceHom X Y)
    (m : (markedOriginalRestrictedSharpFunctor F Z).obj (op c.pt) ⟶ (sharpSourceHom X Y).obj (op c.pt))
    (hm : ∀ j : Jᵒᵖ, m ≫ (sharpSourceHom X Y).map (c.ι.app j.unop).op =
      (markedOriginalRestrictedSharpFunctor F Z).map (c.ι.app j.unop).op ≫ η.app j)
    (hη : ∀ j : J, simplicialGeometricWeakEquivalences (η.app (op j))) :
    simplicialGeometricWeakEquivalences m := by
  let R := markedOriginalRestrictedSharpFunctor F Z
  let T := sharpSourceHom X Y
  let C := R.mapCone c.op
  let D := T.mapCone c.op
  let hC := isLimit_markedOriginalRestrictedSharpFunctor_of_isColimit F Z hc
  let hD := isLimit_sharpSourceHom_of_isColimit X Y K hc
  have hKan (j : J) : ((K.op ⋙ T).obj (op j)).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver ((sharpMappingSource X).obj (K.obj j)) hY).1
  exact geometricWeakEquivalence_of_matchingLimitComparison η (c := C) (d := D) hC hD m hm
    (fun j ↦ kanComplex_markedOriginalRestrictedSharp F Z hPC hZ (K.obj j)) hKan
    (fibration_matchingMap_markedOriginalRestrictedSharp F Z K hK hPC hZ)
    (fibration_matchingMap_sharpSourceHom X Y K hK hY) hη

end
end HigherToposTheory
