module

public import HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningParameterSimplex
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}}

local instance (B : SmallSimplicialCategory.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram B) :=
  hasLimitsOfShape_of_markedValues

private def constantMarkedDiagramMap {B : SmallSimplicialCategory.{u}} {A A' : MarkedSSet.{u}}
    (f : A ⟶ A') : (constant A : MarkedSimplicialPresheafDiagram B) ⟶ constant A' :=
  ofMarkedComponents (fun _ ↦ f) (fun x y ↦ by
    apply MarkedSSet.hom_ext
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.whiskerLeft_hom, action_hom, action_hom]
    change (constantPresheaf A).action x y ≫ f.hom =
      (x ⟶[SSet.{u}] y) ◁ f.hom ≫ (constantPresheaf A').action x y
    rw [SimplicialPresheaf.ofAction_action, SimplicialPresheaf.ofAction_action]
    exact (whiskerLeft_snd _ f.hom).symm)

private theorem component_constantMarkedDiagramMap {B : SmallSimplicialCategory.{u}}
    {A A' : MarkedSSet.{u}} (f : A ⟶ A') (b : B) :
    component (constantMarkedDiagramMap f : (constant A : MarkedSimplicialPresheafDiagram B) ⟶ _) b = f :=
  component_ofMarkedComponents _ _ b

private def markedConstantDiagram (B : SmallSimplicialCategory.{u}) :
    MarkedSSet.{u} ⥤ MarkedSimplicialPresheafDiagram B where
  obj := constant
  map := constantMarkedDiagramMap
  map_id A := by
    apply marked_component_ext
    intro b
    exact (component_constantMarkedDiagramMap (𝟙 A) b).trans ((evaluate b).map_id (constant A)).symm
  map_comp f g := by
    apply marked_component_ext
    intro b
    rw [component_constantMarkedDiagramMap]
    change _ = (evaluate b).map (constantMarkedDiagramMap f ≫ constantMarkedDiagramMap g)
    rw [Functor.map_comp]
    exact (congrArg₂ (· ≫ ·) (component_constantMarkedDiagramMap f b)
      (component_constantMarkedDiagramMap g b)).symm

private abbrev constantParameterFunctor (S : SSet.{u}) :=
  markedConstantDiagram (coherentRealization.obj basePoint) ⋙ restrict (collapse S)

private theorem pointParameterComparison_natural {A A' : MarkedSSet.{u}} (f : A ⟶ A') :
    (st basePoint).map (pointProbe.map f) ≫ pointParameterComparison A' =
      pointParameterComparison A ≫ constantMarkedDiagramMap f := by
  apply pointEval.map_injective
  rw [Functor.map_comp, Functor.map_comp, pointParameterComparison, pointParameterComparison,
    Functor.map_preimage, Functor.map_preimage]
  have h := pointStraighteningIso.hom.naturality f
  have h' := markedPointStraighteningComparisonNat.naturality f
  change markedPointStraighteningFunctor.map f ≫ markedPointStraighteningComparison A' =
    markedPointStraighteningComparison A ≫ f at h'
  change pointEval.map ((st basePoint).map (pointProbe.map f)) ≫ pointStraighteningIso.hom.app A' =
    pointStraighteningIso.hom.app A ≫ markedPointStraighteningFunctor.map f at h
  let g := constantMarkedDiagramMap (B := coherentRealization.obj basePoint) f
  have hg : pointEval.map g = f := component_constantMarkedDiagramMap f _
  change _ = _ ≫ pointEval.map g
  rw [hg, ← Category.assoc, h, Category.assoc, h', Category.assoc]

private theorem parameterComparison_natural {A A' : MarkedSSet.{u}} (f : A ⟶ A') :
    (restrict (collapse S)).map ((st basePoint).map (pointProbe.map f)) ≫ parameterComparison A' =
      parameterComparison A ≫ (constantParameterFunctor S).map f := by
  let R := restrict (collapse S)
  change R.map ((st basePoint).map (pointProbe.map f)) ≫ R.map (pointParameterComparison A') =
    R.map (pointParameterComparison A) ≫ R.map (constantMarkedDiagramMap f)
  rw [← R.map_comp, ← R.map_comp, pointParameterComparison_natural]

private theorem markedStraighteningTensorComparison_parameter_natural {A A' : MarkedSSet.{u}}
    (f : A ⟶ A') (X : MarkedSSetOver S) :
    (st S).map (markedAttachmentProductMapParameter f X) ≫ markedStraighteningTensorComparison A' X =
      markedStraighteningTensorComparison A X ≫ Limits.prod.map ((constantParameterFunctor S).map f) (𝟙 _) := by
  let d := markedAttachmentProductMapParameter f X
  let u := (st S).map (second A X)
  let u' := (st S).map (second A' X)
  have hd : d ≫ second A' X = second A X :=
    Over.OverMorphism.ext (CartesianMonoidalCategory.whiskerRight_snd _ _)
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, markedStraighteningTensorComparison, Limits.prod.lift_fst,
      Limits.prod.map_fst, Limits.prod.lift_fst_assoc]
    rw [← Category.assoc, first_naturality_parameter, Category.assoc, parameterComparison_natural]
  · simp only [Category.assoc, markedStraighteningTensorComparison, Limits.prod.lift_snd]
    let q := (constantParameterFunctor S).map f
    let T := (st S).obj X
    have hq : Limits.prod.map q (𝟙 T) ≫ Limits.prod.snd = Limits.prod.snd :=
      (Limits.prod.map_snd q (𝟙 T)).trans (Category.comp_id _)
    have hn : (st S).map d ≫ u' = u :=
      ((st S).map_comp d _).symm.trans (congrArg (st S).map hd)
    exact hn.trans ((congrArg (Limits.prod.lift (first A X ≫ parameterComparison A) u ≫ ·) hq).trans
      (Limits.prod.lift_snd _ _)).symm

local notation "D" => MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

private def scalarDiagram (F : D) : SSet.{u} ⥤ D where
  obj K := markedConstantParameter S (sharp.obj K) ⨯ F
  map f := Limits.prod.map ((constantParameterFunctor S).map (sharp.map f)) (𝟙 _)
  map_id K := by
    rw [sharp.map_id]
    let P := constantParameterFunctor S
    let T := P.obj (sharp.obj K)
    change Limits.prod.map (P.map (𝟙 (sharp.obj K))) (𝟙 F) = 𝟙 (T ⨯ F)
    rw [P.map_id, Limits.prod.map_id_id]
  map_comp f g := by rw [sharp.map_comp, Functor.map_comp, Limits.prod.map_comp_id]

/-- The simplicial set of actual diagram maps with a sharply marked
simplicial parameter. Each simplex is a map from the product with the
constant parameter diagram to the target diagram. -/
def sharpMarkedDiagramMapping (F G : D) : SSet.{u} where
  obj d := ((scalarDiagram F).obj (stdSimplex.obj d.unop) ⟶ G)
  map f := ↾fun a ↦ (scalarDiagram F).map (stdSimplex.map f.unop) ≫ a
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro a
    change (scalarDiagram F).map (stdSimplex.map (𝟙 d.unop)) ≫ a = a
    have h := (stdSimplex.{u} : SimplexCategory ⥤ SSet.{u}).map_id d.unop
    rw [h, (scalarDiagram F).map_id, Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    change (scalarDiagram F).map (stdSimplex.map (g.unop ≫ f.unop)) ≫ a = _
    rw [stdSimplex.map_comp, Functor.map_comp, Category.assoc]
    rfl


private abbrev Un (S : SSet.{u}) := coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj S))

private abbrev stAdj (S : SSet.{u}) :=
  coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj S))

set_option maxHeartbeats 1000000 in
/-- Unstraightening of an actual marked diagram family with a sharply
marked simplicial parameter, using the original marked adjunction. -/
def markedUnstraighteningSharpFamily {F G : D} {K : SSet.{u}}
    (a : markedConstantParameter S (sharp.obj K) ⨯ F ⟶ G) :
    (markedAttachmentProduct (sharp.obj K)).obj
      ((coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj S))).obj F) ⟶
        (coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj S))).obj G :=
  (stAdj S).homEquiv _ _ (markedStraighteningTensorComparison (sharp.obj K) ((Un S).obj F) ≫
    Limits.prod.map (𝟙 _) ((stAdj S).counit.app F) ≫ a)

set_option maxHeartbeats 1000000 in
private theorem markedUnstraighteningSharpFamily_natural {F G : D} {K L : SSet.{u}}
    (f : K ⟶ L) (a : (scalarDiagram F).obj L ⟶ G) :
    markedUnstraighteningSharpFamily ((scalarDiagram F).map f ≫ a) =
      markedAttachmentProductMapParameter (sharp.map f) ((Un S).obj F) ≫ markedUnstraighteningSharpFamily a := by
  let X := (Un S).obj F
  let adj := stAdj S
  let l := markedAttachmentProductMapParameter (sharp.map f) X
  let m := (constantParameterFunctor S).map (sharp.map f)
  let h : (st S).obj X ⟶ F := adj.counit.app F
  let T₀ := markedStraighteningTensorComparison (sharp.obj K) X
  let T₁ := markedStraighteningTensorComparison (sharp.obj L) X
  change adj.homEquiv _ _ (T₀ ≫ Limits.prod.map (𝟙 _) h ≫ (Limits.prod.map m (𝟙 _) ≫ a)) =
    l ≫ adj.homEquiv _ _ (T₁ ≫ Limits.prod.map (𝟙 _) h ≫ a)
  rw [← adj.homEquiv_naturality_left]
  apply congrArg (adj.homEquiv _ _)
  have ht : (st S).map l ≫ T₁ = T₀ ≫ Limits.prod.map m (𝟙 _) :=
    markedStraighteningTensorComparison_parameter_natural (sharp.map f) X
  rw [← Category.assoc ((st S).map l), ht]
  let P := (constantParameterFunctor S).obj (sharp.obj K)
  let Q := (constantParameterFunctor S).obj (sharp.obj L)
  let Y := (st S).obj X
  have hcomm : Limits.prod.map (𝟙 P) h ≫ Limits.prod.map m (𝟙 F) =
      Limits.prod.map m (𝟙 Y) ≫ Limits.prod.map (𝟙 Q) h := Limits.prod.map_swap h m
  have hz := congrArg (fun z : P ⨯ Y ⟶ Q ⨯ F ↦ T₀ ≫ z ≫ a) hcomm
  simp only [Category.assoc] at hz
  with_unfolding_all exact hz

private def markedUnstraighteningSharpHomParam {F G : D} {K : SSet.{u}}
    (a : (scalarDiagram F).obj K ⟶ G) :
    K ⟶ (sharpMapOver ((Un S).obj F) ((Un S).obj G) : SSet.{u}) :=
  let h := markedUnstraighteningSharpFamily a
  (sharpMapOverEquiv K _ _).symm ⟨h.left, Over.w h⟩

private theorem markedUnstraighteningSharpHomParam_natural {F G : D} {K L : SSet.{u}}
    (f : K ⟶ L) (a : (scalarDiagram F).obj L ⟶ G) :
    markedUnstraighteningSharpHomParam ((scalarDiagram F).map f ≫ a) =
      f ≫ markedUnstraighteningSharpHomParam a := by
  apply (sharpMapOverEquiv K _ _).injective
  apply Subtype.ext
  rw [sharpMapOverEquiv_comp]
  simp only [markedUnstraighteningSharpHomParam, Equiv.apply_symm_apply]
  exact congrArg Over.Hom.left (markedUnstraighteningSharpFamily_natural f a)

set_option maxHeartbeats 1000000 in
/-- The map on sharp mapping simplicial sets furnished by the original marked
unstraightening. Its simplices are the original adjuncts of marked families. -/
def coherentMarkedUnstraighteningSharpMapping (F G : D) :
    sharpMarkedDiagramMapping F G ⟶ (sharpMapOver
      ((coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj S))).obj F)
      ((coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj S))).obj G) : SSet.{u}) where
  app d := ↾fun a ↦ SSet.yonedaEquiv (markedUnstraighteningSharpHomParam a)
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro a
    change SSet.yonedaEquiv (markedUnstraighteningSharpHomParam ((scalarDiagram F).map (stdSimplex.map f.unop) ≫ a)) =
      (sharpMapOver ((Un S).obj F) ((Un S).obj G) : SSet.{u}).map f
        (SSet.yonedaEquiv (markedUnstraighteningSharpHomParam a))
    rw [markedUnstraighteningSharpHomParam_natural]
    exact (SSet.yonedaEquiv_naturality f.unop _).symm

end

end HigherToposTheory
