module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRealizedFatContinuity
public import HigherToposTheory.Chapter3.MarkedPresheafRestrictedDerivedSharpExcision
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndContinuousComparison
import all HigherToposTheory.Chapter3.MarkedPresheafBarRealizedFatContinuity
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedDerivedSharpExcision
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndColimits
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps

public section

open CategoryTheory Limits Opposite Order SSet HomotopicalAlgebra
open HigherToposTheory.InverseLimitMatching
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {S : SSet.{u}}
  (F Z : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))

def originalExtendedSharp :=
  (relativeRealizedMarkedFatDiagram F).op ⋙ markedSharpEndSourceFunctor Z

def originalExtendedToRestrictedIso (X : (Over S)ᵒᵖ) :
    (originalExtendedSharp F Z).obj X ≅
      markedRestrictedFatSharpEnd (coherentRealization.map X.unop.hom) F Z := by
  exact markedRestrictedFatSharpEndIso (coherentRealization.map X.unop.hom) F Z

/-- The actual restriction of the original sharp mapping end on each
coherent realization of the supplied simplicial label. -/
@[expose] def markedOriginalRestrictedSharpFunctor : (Over S)ᵒᵖ ⥤ SSet.{u} where
  obj X := markedRestrictedFatSharpEnd (coherentRealization.map X.unop.hom) F Z
  map {X Y} f := (originalExtendedToRestrictedIso F Z X).inv ≫
    (originalExtendedSharp F Z).map f ≫ (originalExtendedToRestrictedIso F Z Y).hom
  map_id X := by
    rw [(originalExtendedSharp F Z).map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp {X Y Q} f g := by
    rw [(originalExtendedSharp F Z).map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The strict extension–restriction comparison on the original sharp
end commutes with every literal label transition. -/
def markedOriginalRestrictedSharpFunctorIso :
    (relativeRealizedMarkedFatDiagram F).op ⋙ markedSharpEndSourceFunctor Z ≅
      markedOriginalRestrictedSharpFunctor F Z :=
  NatIso.ofComponents (originalExtendedToRestrictedIso F Z) (fun f ↦ by
    change _ = (originalExtendedToRestrictedIso F Z _).hom ≫
      (originalExtendedToRestrictedIso F Z _).inv ≫ (originalExtendedSharp F Z).map f ≫
        (originalExtendedToRestrictedIso F Z _).hom
    rw [Iso.hom_inv_id_assoc]
    rfl)

private def isLimit_mapCone_of_natIso {C D J : Type*}
    [Category* C] [Category* D] [Category* J] {K : J ⥤ C} {F G : C ⥤ D}
    (e : F ≅ G) (c : Cone K) (h : IsLimit (F.mapCone c)) : IsLimit (G.mapCone c) := by
  let η := Functor.isoWhiskerLeft K e
  let h' := (IsLimit.postcomposeHomEquiv η (F.mapCone c)).2 h
  exact h'.ofIsoLimit (Cone.ext (e.app c.pt) (fun j ↦ e.hom.naturality (c.π.app j)))

private def isLimit_mapCone_op_comp {C D E J : Type*}
    [Category* C] [Category* D] [Category* E] [Category* J] {K : J ⥤ C}
    (R : C ⥤ D) (T : Dᵒᵖ ⥤ E) (c : Cocone K)
    (h : IsLimit (T.mapCone (R.mapCocone c).op)) :
    IsLimit ((R.op ⋙ T).mapCone c.op) := h

private def isLimit_originalExtendedSharp_of_isColimit
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {K : J ⥤ Over S} {c : Cocone K} (hc : IsColimit c) :
    IsLimit ((originalExtendedSharp F Z).mapCone c.op) := by
  let R := relativeRealizedMarkedFatDiagram F
  let T := markedSharpEndSourceFunctor Z
  let : PreservesColimitsOfShape J R := relativeRealizedMarkedFatDiagram_preservesFilteredColimits F
  have h : IsColimit (R.mapCocone c) := isColimitOfPreserves R hc
  exact isLimit_mapCone_op_comp R T c (isLimit_markedSharpEndSourceFunctor_of_isColimit Z h)

/-- The original marked restricted mapping end at a filtered colimit of
simplicial labels is a strict limit of the actual restricted mapping ends. -/
def isLimit_markedOriginalRestrictedSharpFunctor_of_isColimit
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {K : J ⥤ Over S} {c : Cocone K} (hc : IsColimit c) :
    IsLimit ((markedOriginalRestrictedSharpFunctor F Z).mapCone c.op) :=
  isLimit_mapCone_of_natIso (markedOriginalRestrictedSharpFunctorIso F Z) c.op
    (isLimit_originalExtendedSharp_of_isColimit F Z hc)

/-- The exact inverse diagram of original restricted marked mapping ends
has Kan fibrational matching maps, including at limit stages. -/
theorem fibration_matchingMap_markedOriginalRestrictedSharp
    {J : Type u} [LinearOrder J] (K : J ⥤ Over S) [K.IsWellOrderContinuous]
    (hK : ∀ {i j : J} (h : i ⋖ j), Mono (K.map (homOfLE h.lt.le)).left)
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj S))]
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) = projectiveCofibrations _)
    (hZ : projectiveFibrations (coherentRealization.obj S) (terminal.from Z)) (j : J) :
    Fibration (matchingMap (K.op ⋙ markedOriginalRestrictedSharpFunctor F Z) j) := by
  let R := relativeRealizedMarkedFatDiagram F
  let L := K ⋙ R
  let T := markedSharpEndSourceFunctor Z
  let A := L.op ⋙ T
  let B := K.op ⋙ markedOriginalRestrictedSharpFunctor F Z
  let η : A ≅ B := Functor.isoWhiskerLeft K.op (markedOriginalRestrictedSharpFunctorIso F Z)
  let : L.IsWellOrderContinuous := relativeRealizedMarkedFatDiagram_isWellOrderContinuous F K
  have hsucc {i j : J} (h : i ⋖ j) : projectiveCofibrations _ (L.map (homOfLE h.lt.le)) := by
    let : Mono (K.map (homOfLE h.lt.le)).left := hK h
    exact projectiveCofibrations_relativeRealizedMarkedFatDiagram_map F _
  have hcof (j : J) : projectiveCofibrations _ (initial.to (L.obj j)) := by
    let : IsCofibrant (L.obj j) := isCofibrant_relativeRealizedMarkedFatDiagram_obj F hPC (K.obj j)
    exact hPC ▸ mem_cofibrations (initial.to (L.obj j))
  have hA : Fibration (matchingMap A j) := fibration_matchingMap_markedSharpEnd L hsucc hcof Z hZ j
  let δ := lim.mapIso (Functor.isoWhiskerLeft (Set.Iio j).mono_coe.functor.op η)
  let e : Arrow.mk (matchingMap A j) ≅ Arrow.mk (matchingMap B j) :=
    Arrow.isoMk (η.app (op j)) δ (matchingMap_naturality η.hom j).symm
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    ((SSet.modelCategoryQuillen.J.rlp.arrow_mk_iso_iff e).1 ((SSet.modelCategoryQuillen.fibration_iff _).1 hA))

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
