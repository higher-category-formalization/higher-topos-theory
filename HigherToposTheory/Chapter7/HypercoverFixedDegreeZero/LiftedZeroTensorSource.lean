module

public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
public import HigherToposTheory.Chapter7.HypercoverZeroTensorColimit
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverZeroTensorColimit
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-! The lifted tensor colimit uses the ordinary component category of the
actual lifted completed nerve and the displayed components cocone. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

namespace HigherToposTheory.HoyoisDegreeZero

open HypercoverIndex HypercoverFiniteRefinement HypercoverZeroTensor HoyoisLocalizedComparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev U := CategoryTheory.uliftFunctor.{u + 1, u}

private abbrev tensorD (K : KanCat.{u}) :=
  HypercoverZeroTensor.zeroDiagram (.split J X) (HypercoverZeroTensor.originalCoefficient K.obj)

private theorem zeroClass_precomp {F V W : Cᵒᵖ ⥤ SSet.{u}} (p : V ⟶ W) (f : W ⟶ F)
    (c : π₀ (simplicialPresheafMappingSpace W F))
    (hc : c = π₀.mk (simplicialPresheafMappingVertexEquiv W F f)) :
    mapπ₀ (simplicialPresheafMappingPrecomp F p) c =
      π₀.mk (simplicialPresheafMappingVertexEquiv V F (p ≫ f)) := by
  subst c
  rw [mapπ₀_mk, simplicialPresheafMappingVertexEquiv_apply,
    simplicialPresheafMappingVertexEquiv_apply]
  apply congrArg π₀.mk
  apply NatTrans.ext
  funext x
  ext n z
  rfl

private theorem zeroCotensorClassesEquiv_precomp {V W F : Cᵒᵖ ⥤ SSet.{u}} (p : V ⟶ W)
    (c : π₀ (simplicialPresheafMappingSpace W F)) :
    restrict p F (zeroCotensorClassesEquiv W F c) =
      zeroCotensorClassesEquiv V F (mapπ₀ (simplicialPresheafMappingPrecomp F p) c) := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  obtain ⟨f, rfl⟩ := (simplicialPresheafMappingVertexEquiv W F).surjective x
  rw [zeroClass_precomp p f _ rfl, zeroCotensorClassesEquiv_mk, zeroCotensorClassesEquiv_mk,
    restrict_zeroTensorClass]
  apply congrArg zeroTensorClass
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ f) (by
    apply NatTrans.ext
    funext x
    exact (CartesianMonoidalCategory.whiskerRight_fst (p.app x) Δ[0]).symm)

private def strictZeroTensorDiagramIso (F : Cᵒᵖ ⥤ SSet.{u}) :
    zeroDiagram (ObjectClass.split J X) F ≅
      literalComponentStageFunctor ⋙ mapHomotopyCategory (mappingSpaces F) ⋙ spacesπ₀ :=
  NatIso.ofComponents (fun a =>
    ((zeroCotensorClassesEquiv (show Index (ObjectClass.split J X) from a.unop).obj.left F).symm.trans
      (coherentComponentStageChart F a.unop)).toIso) (by
    intro a b g
    let A : Index (ObjectClass.split J X) := a.unop
    let B : Index (ObjectClass.split J X) := b.unop
    obtain ⟨v, hv⟩ := homMk_surjective B A g.unop
    let r := (vertexEquiv B A).symm v
    have hg : (componentRefinement r).op = g := by
      apply Quiver.Hom.unop_inj
      change homMk (vertexEquiv B A ((vertexEquiv B A).symm v)) = _
      rw [Equiv.apply_symm_apply, hv]
    subst g
    apply ConcreteCategory.hom_ext
    intro c
    let y := (zeroCotensorClassesEquiv A.obj.left F).symm c
    have hy : zeroCotensorClassesEquiv A.obj.left F y = c := Equiv.apply_symm_apply _ _
    change coherentComponentStageChart F B ((zeroCotensorClassesEquiv B.obj.left F).symm
      ((zeroDiagram (ObjectClass.split J X) F).map (componentRefinement r).op c)) = _
    rw [zeroDiagram_map_refinement, ← hy, zeroCotensorClassesEquiv_precomp, Equiv.symm_apply_apply]
    change _ = (literalComponentStageFunctor ⋙ mapHomotopyCategory (mappingSpaces F) ⋙ spacesπ₀).map
      (componentRefinement r).op
      (coherentComponentStageChart F A ((zeroCotensorClassesEquiv A.obj.left F).symm
        (zeroCotensorClassesEquiv A.obj.left F y)))
    rw [Equiv.symm_apply_apply]
    exact (coherentComponentStageChart_refinement F r y).symm)

/-- The literal DHI tensor diagram in the components of the actual lifted diagram. -/
public def liftedZeroTensorDiagramIso (K : KanCat.{u}) :
    zeroDiagram (ObjectClass.split J X) (originalCoefficient K.obj) ⋙
      CategoryTheory.uliftFunctor.{u + 1, u} ≅
      liftedLiteralComponentStageFunctor ⋙
        mapHomotopyCategory (liftedMappingSpaces (originalCoefficient K.obj)) ⋙ spacesπ₀ :=
  Functor.isoWhiskerRight (strictZeroTensorDiagramIso (originalCoefficient K.obj)) U ≪≫
    liftedMappingComponentsIso (originalCoefficient K.obj)

private def liftedTensorCocone (K : KanCat.{u}) : Cocone (tensorD (J := J) (X := X) K ⋙ U) :=
  (Cocone.precompose (liftedZeroTensorDiagramIso K).hom).obj
    ((fullSourceComponents K).toCocone.whisker liftedLiteralComponentStageFunctor)

private def liftedTensorCocone_isColimit (K : KanCat.{u}) :
    IsColimit (liftedTensorCocone (J := J) (X := X) K) :=
  (IsColimit.precomposeHomEquiv (liftedZeroTensorDiagramIso K) _).symm
    ((Functor.Final.isColimitWhiskerEquiv liftedLiteralComponentStageFunctor _).2
      (fullSourceComponents K).isColimit)

/-- The DHI source colimit agrees with the component set of the actual source Kan complex. -/
public def liftedZeroTensorSourceIso (K : KanCat.{u}) :
    ULift.{u + 1} (HypercoverZeroTensor.OriginalZeroSource (.split J X) K.obj) ≅
      spacesπ₀.obj (HomotopyCategory.mk (originalComparisonSource (J := J) (X := X) K)) :=
  (isColimitOfPreserves U (colimit.isColimit (tensorD (J := J) (X := X) K))).coconePointUniqueUpToIso
    (liftedTensorCocone_isColimit K)

/-- The colimit comparison at any original tensor class uses the original lifted join leg. -/
public theorem liftedZeroTensorSourceIso_stage (K : KanCat.{u}) (a : Index (ObjectClass.split J X))
    (c : (zeroDiagram (ObjectClass.split J X) (originalCoefficient K.obj)).obj (op (of.{u} a))) :
    (liftedZeroTensorSourceIso K).hom
      (ULift.up (colimit.ι (zeroDiagram (ObjectClass.split J X) (originalCoefficient K.obj)) (op (of.{u} a)) c)) =
      (fullSourceComponents K).legs.app (liftedLiteralComponentStageFunctor.obj (op (of.{u} a)))
        ((liftedZeroTensorDiagramIso K).hom.app (op (of.{u} a)) (ULift.up c)) := by
  let hc := isColimitOfPreserves U (colimit.isColimit (tensorD (J := J) (X := X) K))
  let z : (tensorD (J := J) (X := X) K ⋙ U).obj (op (of.{u} a)) := ULift.up c
  exact ConcreteCategory.congr_hom
    (hc.comp_coconePointUniqueUpToIso_hom (liftedTensorCocone_isColimit K) (op (of.{u} a))) z

end

end HigherToposTheory.HoyoisDegreeZero
