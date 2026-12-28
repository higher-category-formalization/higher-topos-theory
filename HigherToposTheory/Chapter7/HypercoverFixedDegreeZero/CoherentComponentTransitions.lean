module

public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor
public import HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.OriginalRefinementComponents
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-! The stage chart for the ordinary components of the actual coherent
coefficient diagram. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisDegreeZero

open HoyoisLocalizedComparison CoherentHypercoverIndex HypercoverIndex

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev stageKan (P : Cᵒᵖ ⥤ SSet.{u}) (a : Index (ObjectClass.split J X)) :=
  (mappingDiagram (A := ObjectClass.split J X) P).obj (op (complete a))

private theorem stageValue (P : Cᵒᵖ ⥤ SSet.{u}) (a : Index (ObjectClass.split J X)) :
    (mappingSpaces P).app (op ⦋0⦌) (refinementStage a) = spaces.ofKan (stageKan P a) := by
  let e := E (J := J) (X := X)
  change (SimplicialNerve.map (mappingDiagram P)).app (op ⦋0⦌)
    (e.hom.app _ (e.inv.app _ ((simplicialNerveVertexEquiv ((KanIndex (ObjectClass.split J X))ᵒᵖ)).symm
      (op (complete a))))) = _
  rw [Iso.inv_hom_id_app_apply]
  apply spaces.vertexEquiv.injective
  rw [spaces.vertexEquiv_ofKan]
  rfl

private def vertexChart {A : KanCat.{u}} {v : spaces.{u} _⦋0⦌} (h : v = spaces.ofKan A) :
    π₀ A.obj ≃ spacesπ₀.obj (HomotopyCategory.mk v) := by
  subst v
  exact Equiv.cast (congrArg (fun B : KanCat.{u} => π₀ B.obj) (spaces.vertexEquiv_ofKan A)).symm

private theorem vertexChart_natural {A B : KanCat.{u}} {v w : spaces.{u} _⦋0⦌}
    (hv : v = spaces.ofKan A) (hw : w = spaces.ofKan B)
    (e : Edge v w) (f : A ⟶ B) (he : e.edge = (spacesEdgeOfHom f).edge) (c : π₀ A.obj) :
    spacesπ₀.map (HomotopyCategory.homMk e) (vertexChart hv c) =
      vertexChart hw (mapπ₀ f.hom c) := by
  subst v w
  have he' : e = spacesEdgeOfHom f := Edge.ext he
  subst e
  rw [spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom]
  rfl

/-- Stage components in the actual coherent diagram, computed using the
original mapping complex and its literal Ex∞ unit. -/
public def coherentComponentStageChart (P : Cᵒᵖ ⥤ SSet.{u}) (a : Index (ObjectClass.split J X)) :
    π₀ (simplicialPresheafMappingSpace a.obj.left P) ≃
      spacesπ₀.obj ((mapHomotopyCategory (mappingSpaces P)).obj
        (literalComponentStageFunctor.obj (op (of.{u} a)))) := by
  let D := simplicialPresheafMappingSpace a.obj.left P
  have h := simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit D)
  let i : π₀ D ≃ π₀ (exInfinity.obj D) :=
    Equiv.ofBijective (mapπ₀ (exInfinityUnit.app D)) <|
      (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _ h)
  exact i.trans (vertexChart (stageValue P a))

/-- The comparison to original components is natural on the actual image of
each original strict refinement in the completed coherent diagram. -/
public theorem coherentComponentStageChart_refinement (P : Cᵒᵖ ⥤ SSet.{u})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (c : π₀ (simplicialPresheafMappingSpace b.obj.left P)) :
    (literalComponentStageFunctor ⋙ mapHomotopyCategory (mappingSpaces P) ⋙ spacesπ₀).map
        (Quiver.Hom.op (homMk (x := a) (y := b) (vertexEquiv a b r)))
        (coherentComponentStageChart P b c) =
      coherentComponentStageChart P a (mapπ₀ (simplicialPresheafMappingPrecomp P r.hom.left) c) := by
  let p : stageKan P b ⟶ stageKan P a :=
    ObjectProperty.homMk (exInfinity.map (simplicialPresheafMappingPrecomp P r.hom.left))
  let f := literalRefinementEdge r
  let g := f.map (mappingSpaces P)
  change spacesπ₀.map ((mapHomotopyCategory (mappingSpaces P)).map
    (literalComponentStageFunctor.map _)) (coherentComponentStageChart P b c) = _
  rw [literalComponentStageFunctor_refinement, mapHomotopyCategory_map_homMk]
  have he : g.edge = (spacesEdgeOfHom p).edge :=
    mappingSpaces_completedRefinement P r
  change spacesπ₀.map (HomotopyCategory.homMk g)
    (vertexChart (stageValue P b) (mapπ₀ (exInfinityUnit.app _) c)) =
      vertexChart (stageValue P a)
        (mapπ₀ (exInfinityUnit.app _) (mapπ₀ (simplicialPresheafMappingPrecomp P r.hom.left) c))
  rw [vertexChart_natural (stageValue P b) (stageValue P a) g p he]
  apply congrArg (vertexChart (stageValue P a))
  rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
  exact congrArg (fun f => mapπ₀ f c)
    (exInfinityUnit.naturality (simplicialPresheafMappingPrecomp P r.hom.left)).symm

end

end HigherToposTheory.HoyoisDegreeZero
