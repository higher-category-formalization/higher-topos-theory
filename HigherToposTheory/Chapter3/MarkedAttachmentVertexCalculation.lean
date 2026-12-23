module

public import HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedStraighteningFibers
import HigherToposTheory.Chapter2.CoherentPresheafCorrespondence

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open CartesianMonoidalCategory (fst snd lift toUnit)
open scoped Simplicial MonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

variable {B : SmallSimplicialCategory.{u}}

private abbrev coefficient (a : B) (M : MarkedSSet.{u}) (x : B) :=
  sharp.obj (x ⟶[SSet.{u}] a) ⊗ M

private abbrev homValue (a : B) (M : MarkedSSet.{u}) (x : B) :=
  (x ⟶[SSet.{u}] a) ⊗ M.obj

private def coefficientAction (a : B) (M : MarkedSSet.{u}) (x y : B) :
    (x ⟶[SSet.{u}] y) ⊗ homValue a M y ⟶ homValue a M x :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ eComp SSet.{u} x y a) (snd _ _ ≫ snd _ _)

private theorem coefficientAction_app (a : B) (M : MarkedSSet.{u}) (x y : B)
    (d : SimplexCategoryᵒᵖ) (g : (x ⟶[SSet.{u}] y).obj d)
    (t : (y ⟶[SSet.{u}] a).obj d) (m : M.obj.obj d) :
    (coefficientAction a M x y).app d (g, t, m) =
      ((eComp SSet.{u} x y a).app d (g, t), m) := rfl

private def coefficientPresheaf (a : B) (M : MarkedSSet.{u}) : SimplicialPresheaf B :=
  SimplicialPresheaf.ofAction (homValue a M) (coefficientAction a M) (fun x ↦ by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, m⟩
    change ((eComp SSet.{u} x x a).app d ((eId SSet.{u} x).app d PUnit.unit, g), m) = (g, m)
    exact Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} x a) d) g) rfl)
    (fun x y z ↦ by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, h, t, m⟩
    change ((eComp SSet.{u} x z a).app d ((eComp SSet.{u} x y z).app d (g, h), t), m) =
      ((eComp SSet.{u} x y a).app d (g, (eComp SSet.{u} y z a).app d (h, t)), m)
    exact Prod.ext (congrArg (fun k ↦ k.app d (g, h, t)) (e_assoc SSet.{u} x y z a)) rfl)

private theorem coefficientPresheaf_action (a : B) (M : MarkedSSet.{u}) (x y : B) :
    (coefficientPresheaf a M).action x y = coefficientAction a M x y := by
  unfold coefficientPresheaf
  apply SimplicialPresheaf.ofAction_action

private def vertexCoefficient (a : B) (M : MarkedSSet.{u}) : MarkedSimplicialPresheafDiagram B where
  diagram := ⟨coefficientPresheaf a M⟩
  marked x := (coefficient a M x).marked
  const_mem x := (coefficient a M x).const_mem
  action_mem {x y} g e he := by
    have hz : e ≫ snd (y ⟶[SSet.{u}] a) M.obj ∈ M.marked := he.2
    refine ⟨trivial, ?_⟩
    change ((coefficientPresheaf a M).translateSimplex g e) ≫
      snd (x ⟶[SSet.{u}] a) M.obj ∈ M.marked
    rw [SimplicialPresheaf.translateSimplex_eq, coefficientPresheaf_action, Category.assoc,
      coefficientAction, CartesianMonoidalCategory.lift_snd]
    have h := CartesianMonoidalCategory.lift_snd g (show Δ[1] ⟶ homValue a M y from e)
    rw [← Category.assoc, h]
    exact hz

private def atIdentity (a : B) (M : MarkedSSet.{u}) : M ⟶ (vertexCoefficient a M).value a :=
  lift ((sharpHomEquiv M _).symm (toUnit _ ≫ eId SSet.{u} a)) (𝟙 M)

private def fromVertexCoefficient (a : B) {M : MarkedSSet.{u}}
    {F : MarkedSimplicialPresheafDiagram B} (f : M ⟶ F.value a) :
    vertexCoefficient a M ⟶ F := by
  let c (x : B) : (coefficientPresheaf a M).value x ⟶ F.diagram.presheaf.value x :=
    ((x ⟶[SSet.{u}] a) ◁ f.hom) ≫ F.diagram.presheaf.action x a
  have hc (x y : B) : (coefficientPresheaf a M).action x y ≫ c x =
      ((x ⟶[SSet.{u}] y) ◁ c y) ≫ F.diagram.presheaf.action x y := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, t, m⟩
    change (c x).app d ((coefficientPresheaf a M).action x y |>.app d (g, t, m)) = _
    rw [coefficientPresheaf_action]
    change (F.diagram.presheaf.action x a).app d ((eComp SSet.{u} x y a).app d (g, t), f.hom.app d m) =
      (F.diagram.presheaf.action x y).app d
        (g, (F.diagram.presheaf.action y a).app d (t, f.hom.app d m))
    exact congrArg (fun k ↦ k.app d (g, t, f.hom.app d m)) (F.diagram.presheaf.action_comp x y a)
  let t : (vertexCoefficient a M).diagram ⟶ F.diagram := SimplicialPresheaf.Transformation.ofAction c hc
  refine ⟨t, fun x e he ↦ ?_⟩
  change e ≫ (SimplicialPresheaf.Transformation.ofAction c hc).mapValue x ∈ F.marked x
  rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
  let k : coefficient a M x ⟶ F.value x :=
    (sharp.obj (x ⟶[SSet.{u}] a) ◁ f) ≫ F.action x a
  have eq : k.hom = c x := by
    rw [comp_hom, whiskerLeft_hom, action_hom]
  exact eq ▸ k.map_mem (show e ∈ (coefficient a M x).marked from he)

private theorem fromVertexCoefficient_component (a : B) {M : MarkedSSet.{u}}
    {F : MarkedSimplicialPresheafDiagram B} (f : M ⟶ F.value a) (x : B) :
    (component (fromVertexCoefficient a f) x).hom =
      ((x ⟶[SSet.{u}] a) ◁ f.hom) ≫ F.diagram.presheaf.action x a := by
  unfold fromVertexCoefficient
  rw [component_hom]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private theorem atIdentity_fromVertexCoefficient (a : B) {M : MarkedSSet.{u}}
    {F : MarkedSimplicialPresheafDiagram B} (f : M ⟶ F.value a) :
    atIdentity a M ≫ component (fromVertexCoefficient a f) a = f := by
  apply MarkedSSet.hom_ext
  rw [comp_hom, fromVertexCoefficient_component]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro m
  change (F.diagram.presheaf.action a a).app d ((eId SSet.{u} a).app d PUnit.unit, f.hom.app d m) =
    f.hom.app d m
  exact congrArg (fun k ↦ k.app d (f.hom.app d m)) (F.diagram.presheaf.action_id a)

private theorem fromVertexCoefficient_unique (a : B) {M : MarkedSSet.{u}}
    {F : MarkedSimplicialPresheafDiagram B} (t : vertexCoefficient a M ⟶ F) :
    fromVertexCoefficient a (atIdentity a M ≫ component t a) = t := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  change (component (fromVertexCoefficient a (atIdentity a M ≫ component t a)) x).hom =
    (component t x).hom
  rw [fromVertexCoefficient_component]
  have h := SimplicialPresheaf.Transformation.action_naturality t.hom x a
  change (coefficientPresheaf a M).action x a ≫ (component t x).hom =
    ((x ⟶[SSet.{u}] a) ◁ (component t a).hom) ≫ F.diagram.presheaf.action x a at h
  rw [coefficientPresheaf_action] at h
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨g, m⟩
  let idₐ := (eId SSet.{u} a).app d PUnit.unit
  have hg : (eComp SSet.{u} x a a).app d (g, idₐ) = g :=
    congrArg (fun k ↦ k.app d g) (e_comp_id SSet.{u} x a)
  have hAt := congrArg (fun k ↦ k.app d (g, idₐ, m)) h
  change (component t x).hom.app d ((eComp SSet.{u} x a a).app d (g, idₐ), m) =
    (F.diagram.presheaf.action x a).app d (g, (component t a).hom.app d (idₐ, m)) at hAt
  rw [hg] at hAt
  exact hAt.symm

private def vertexCoefficientHomEquiv (a : B) (M : MarkedSSet.{u})
    (F : MarkedSimplicialPresheafDiagram B) :
    (vertexCoefficient a M ⟶ F) ≃ (M ⟶ F.value a) where
  toFun t := atIdentity a M ≫ component t a
  invFun := fromVertexCoefficient a
  left_inv := fromVertexCoefficient_unique a
  right_inv := atIdentity_fromVertexCoefficient a

variable {S : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ S)
  (φ : coherentRealization.obj S ⟶ B)

private abbrev label := (coherentRealization.map s ≫ φ).obj straighteningPointObject
private abbrev vertexPush (M : MarkedSSet.{u}) := (Over.map (sharp.map s)).obj (pointProbe.obj M)
private abbrev vertexStraightening (M : MarkedSSet.{u}) :=
  (coherentMarkedStraighteningFunctor φ).obj (vertexPush s M)

private def vertexStraighteningHomEquiv (M : MarkedSSet.{u}) (F : MarkedSimplicialPresheafDiagram B) :
    (vertexStraightening s φ M ⟶ F) ≃ (markedPointStraighteningFunctor.obj M ⟶ F.value (label s φ)) :=
  let i := coherentRealization.map s ≫ φ
  let e := (coherentMarkedStraighteningRestriction s φ).app (pointProbe.obj M)
  let r := (restrictionEvaluationIso i straighteningPointObject).app F
  (Iso.homCongr e (Iso.refl F)).trans <|
    ((extendAdjunction i).homEquiv _ _).trans <|
      ({ toFun := pointEval.map
         invFun := pointEval.preimage
         left_inv := pointEval.preimage_map
         right_inv := pointEval.map_preimage } : Equiv _ _).trans <|
        Iso.homCongr (pointStraighteningIso.app M) r

private theorem vertexStraighteningHomEquiv_natural (M : MarkedSSet.{u})
    {F G : MarkedSimplicialPresheafDiagram B} (f : vertexStraightening s φ M ⟶ F) (g : F ⟶ G) :
    vertexStraighteningHomEquiv s φ M G (f ≫ g) =
      vertexStraighteningHomEquiv s φ M F f ≫ component g (label s φ) := by
  let i := coherentRealization.map s ≫ φ
  let adj := extendAdjunction i
  let e := (coherentMarkedStraighteningRestriction s φ).app (pointProbe.obj M)
  let r := restrictionEvaluationIso i straighteningPointObject
  let p := pointStraighteningIso.app M
  have h := r.hom.naturality g
  change pointEval.map ((restrict i).map g) ≫ (r.app G).hom =
    (r.app F).hom ≫ component g (label s φ) at h
  change p.inv ≫ pointEval.map (adj.homEquiv _ _ (e.inv ≫ (f ≫ g) ≫ 𝟙 G)) ≫ (r.app G).hom =
    (p.inv ≫ pointEval.map (adj.homEquiv _ _ (e.inv ≫ f ≫ 𝟙 F)) ≫ (r.app F).hom) ≫
      component g (label s φ)
  simp only [Category.comp_id, Category.assoc]
  rw [← Category.assoc e.inv f g, adj.homEquiv_naturality_right, CategoryTheory.Functor.map_comp,
    Category.assoc, h]

private theorem vertexStraighteningHomEquiv_natural_left {M N : MarkedSSet.{u}}
    (f : M ⟶ N) {F : MarkedSimplicialPresheafDiagram B} (g : vertexStraightening s φ N ⟶ F) :
    vertexStraighteningHomEquiv s φ M F
      ((coherentMarkedStraighteningFunctor φ).map ((Over.map (sharp.map s)).map (pointProbe.map f)) ≫ g) =
      markedPointStraighteningFunctor.map f ≫ vertexStraighteningHomEquiv s φ N F g := by
  let i := coherentRealization.map s ≫ φ
  let adj := extendAdjunction i
  let e := coherentMarkedStraighteningRestriction s φ
  let r := (restrictionEvaluationIso i straighteningPointObject).app F
  let p := pointStraighteningIso
  let L := coherentMarkedStraighteningFunctor φ
  let L₀ := coherentMarkedStraighteningFunctor straighteningPointIdentity.{u}
  let k := pointProbe.map f
  let Smap := Over.map (sharp.map s)
  have hn := e.inv.naturality k
  change (extend i).map (L₀.map k) ≫ e.inv.app _ = e.inv.app _ ≫ L.map (Smap.map k) at hn
  have hp := p.inv.naturality f
  change markedPointStraighteningFunctor.map f ≫ p.inv.app N =
    p.inv.app M ≫ pointEval.map (L₀.map k) at hp
  change p.inv.app M ≫ pointEval.map (adj.homEquiv _ _
      (e.inv.app _ ≫ (L.map (Smap.map k) ≫ g) ≫ 𝟙 F)) ≫ r.hom =
    markedPointStraighteningFunctor.map f ≫
      p.inv.app N ≫ pointEval.map (adj.homEquiv _ _ (e.inv.app _ ≫ g ≫ 𝟙 F)) ≫ r.hom
  simp only [Category.comp_id]
  rw [← Category.assoc (e.inv.app _) (L.map (Smap.map k)), ← hn,
    Category.assoc, adj.homEquiv_naturality_left, CategoryTheory.Functor.map_comp,
    ← Category.assoc (markedPointStraighteningFunctor.map f) (p.inv.app N), hp]
  simp only [Category.assoc]
  rfl

private def vertexStraighteningIso (M : MarkedSSet.{u}) :
    vertexStraightening s φ M ≅ vertexCoefficient (label s φ) (markedPointStraighteningFunctor.obj M) := by
  let T := vertexStraightening s φ M
  let a := label s φ
  let P := markedPointStraighteningFunctor.obj M
  let C := vertexCoefficient a P
  let e := vertexStraighteningHomEquiv s φ M
  let f : T ⟶ C := (e C).symm (atIdentity a P)
  let g : C ⟶ T := fromVertexCoefficient a (e T (𝟙 T))
  have hf : e C f = atIdentity a P := Equiv.apply_symm_apply _ _
  have hg : atIdentity a P ≫ component g a = e T (𝟙 T) :=
    atIdentity_fromVertexCoefficient _ _
  refine ⟨f, g, (e T).injective ?_, (vertexCoefficientHomEquiv a P C).injective ?_⟩
  · rw [vertexStraighteningHomEquiv_natural s φ M f g, hf, hg]
  · change atIdentity a P ≫ component (g ≫ f) a = atIdentity a P ≫ component (𝟙 C) a
    have hc : component (g ≫ f) a = component g a ≫ component f a :=
      (MarkedSimplicialPresheafDiagram.evaluate a).map_comp g f
    have hi : component (𝟙 C) a = 𝟙 (C.value a) :=
      (MarkedSimplicialPresheafDiagram.evaluate a).map_id C
    rw [hc, hi, Category.comp_id, ← Category.assoc, hg,
      ← vertexStraighteningHomEquiv_natural s φ M (𝟙 T) f, Category.id_comp, hf]


private def vertexCoefficientMap (a : B) {M N : MarkedSSet.{u}} (f : M ⟶ N) :
    vertexCoefficient a M ⟶ vertexCoefficient a N :=
  fromVertexCoefficient a (f ≫ atIdentity a N)

private theorem vertexCoefficientMap_component (a : B) {M N : MarkedSSet.{u}} (f : M ⟶ N) (x : B) :
    component (vertexCoefficientMap a f) x = sharp.obj (x ⟶[SSet.{u}] a) ◁ f := by
  apply MarkedSSet.hom_ext
  rw [vertexCoefficientMap, fromVertexCoefficient_component, whiskerLeft_hom, comp_hom]
  change (x ⟶[SSet.{u}] a) ◁ (f.hom ≫ (atIdentity a N).hom) ≫
    (coefficientPresheaf a N).action x a = _
  rw [coefficientPresheaf_action]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, m⟩
  change ((eComp SSet.{u} x a a).app d (h, (eId SSet.{u} a).app d PUnit.unit),
    f.hom.app d m) = (h, f.hom.app d m)
  exact Prod.ext (congrArg (fun k ↦ k.app d h) (e_comp_id SSet.{u} x a)) rfl

public section

/-- The original straightening of a marked set supported at a vertex has the
point-straightened value tensored with the sharply marked coherent Hom.
The representing correspondence uses the change-of-base isomorphism of
the original marked straightening. -/
def markedStraighteningVertexProductValueIso (M : MarkedSSet.{u}) (b : B) :
    ((coherentMarkedStraighteningFunctor φ).obj ((Over.map (sharp.map s)).obj (pointProbe.obj M))).value b ≅
      sharp.obj (b ⟶[SSet.{u}] (coherentRealization.map s ≫ φ).obj straighteningPointObject) ⊗
        markedPointStraighteningFunctor.obj M :=
  (MarkedSimplicialPresheafDiagram.evaluate b).mapIso (vertexStraighteningIso s φ M)

/-- The value calculation intertwines the original straightening of a map
between two inputs supported at the same vertex. -/
theorem markedStraighteningVertexProductValueIso_naturality
    {M N : MarkedSSet.{u}} (f : M ⟶ N) (b : B) :
    component ((coherentMarkedStraighteningFunctor φ).map
      ((Over.map (sharp.map s)).map (pointProbe.map f))) b ≫
        (markedStraighteningVertexProductValueIso s φ N b).hom =
      (markedStraighteningVertexProductValueIso s φ M b).hom ≫
        (sharp.obj (b ⟶[SSet.{u}] (coherentRealization.map s ≫ φ).obj straighteningPointObject) ◁
          markedPointStraighteningFunctor.map f) := by
  let q := (coherentMarkedStraighteningFunctor φ).map ((Over.map (sharp.map s)).map (pointProbe.map f))
  let a := label s φ
  let p := markedPointStraighteningFunctor.map f
  let e (L : MarkedSSet.{u}) := vertexStraighteningIso s φ L
  let v := vertexCoefficientMap a p
  let G := vertexCoefficient a (markedPointStraighteningFunctor.obj N)
  have hf (L : MarkedSSet.{u}) :
      vertexStraighteningHomEquiv s φ L _ (e L).hom =
      atIdentity a (markedPointStraighteningFunctor.obj L) :=
    Equiv.apply_symm_apply _ _
  have hv : atIdentity a (markedPointStraighteningFunctor.obj M) ≫ component v a =
      p ≫ atIdentity a (markedPointStraighteningFunctor.obj N) :=
    atIdentity_fromVertexCoefficient _ _
  have eq : q ≫ (e N).hom = (e M).hom ≫ v := by
    apply (vertexStraighteningHomEquiv s φ M G).injective
    rw [vertexStraighteningHomEquiv_natural_left s φ f, vertexStraighteningHomEquiv_natural s φ,
      hf, hf, hv]
  let E := MarkedSimplicialPresheafDiagram.evaluate b
  change E.map q ≫ E.map (e N).hom = E.map (e M).hom ≫
    (sharp.obj (b ⟶[SSet.{u}] a) ◁ p)
  rw [← vertexCoefficientMap_component a p b]
  change E.map q ≫ E.map (e N).hom = E.map (e M).hom ≫ E.map v
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, eq]

end

private abbrev markedPoint : MarkedSSet.{u} := flat.obj (Δ[0] : SSet.{u})

public section

/-- Identify the attachment product over a single vertex with the marked
parameter supported at that vertex. -/
def markedAttachmentProductAtVertexIso (M : MarkedSSet.{u}) :
    (markedAttachmentProduct M).obj ((Over.map (sharp.map s)).obj (pointProbe.obj (flat.obj (Δ[0] : SSet.{u})))) ≅
      (Over.map (sharp.map s)).obj (pointProbe.obj M) := by
  let t := isTerminalFlatStdSimplexZero.{u}
  let e : M ⊗ markedPoint ≅ M :=
    { hom := fst _ _
      inv := lift (𝟙 M) (t.from _)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact t.hom_ext _ _
      inv_hom_id := CartesianMonoidalCategory.lift_fst _ _ }
  refine Over.isoMk e ?_
  change fst M markedPoint ≫ ((pointProbe.obj M).hom ≫ sharp.map s) =
    snd M markedPoint ≫ ((pointProbe.obj markedPoint).hom ≫ sharp.map s)
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ sharp.map s) (isTerminalSharpPoint.hom_ext _ _)

end

private theorem productAtVertex_second (M : MarkedSSet.{u}) :
    second M (vertexPush s markedPoint) = (markedAttachmentProductAtVertexIso s M).hom ≫
      (Over.map (sharp.map s)).map (pointProbe.map (isTerminalFlatStdSimplexZero.from M)) :=
  Over.OverMorphism.ext (isTerminalFlatStdSimplexZero.hom_ext _ _)

private abbrev collapsedVertexDiagram {S : SSet.{u}} (M : MarkedSSet.{u}) :=
  (restrict (collapse S)).obj ((st basePoint).obj (pointProbe.obj M))

private def vertexFirstProjection (M : MarkedSSet.{u}) :
    vertexStraightening s (𝟙 _) M ⟶ collapsedVertexDiagram (S := S) M :=
  (st S).map (markedAttachmentProductAtVertexIso s M).inv ≫
    first M (vertexPush s markedPoint)

public section

/-- The first projection on the generator of the original straightened
vertex-supported attachment. This uses the original adjunction and the
projection to the marked parameter. -/
def markedAttachmentVertexFirstGenerator (M : MarkedSSet.{u}) :
    markedPointStraighteningFunctor.obj M ⟶
      markedStraighteningAttachmentParameter M
        ((coherentRealization.map s ≫ 𝟙 (coherentRealization.obj S)).obj straighteningPointObject) :=
  vertexStraighteningHomEquiv s (𝟙 _) M _ (vertexFirstProjection s M)

end

private def collapseVertexInputIso (M : MarkedSSet.{u}) :
    (Over.map (sharp.map (straighteningToPoint S))).obj (vertexPush s M) ≅ pointProbe.obj M :=
  Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)

private def vertexCollapseHomEquiv (M : MarkedSSet.{u})
    (F : MarkedSimplicialPresheafDiagram Point.{u}) :
    ((st basePoint).obj (pointProbe.obj M) ⟶ F) ≃
      (vertexStraightening s (𝟙 _) M ⟶ (restrict (collapse S)).obj F) :=
  let e := (coherentMarkedStraighteningRestriction (straighteningToPoint S) (𝟙 _)).app (vertexPush s M)
  ((Iso.homCongr ((st basePoint).mapIso (collapseVertexInputIso s M)).symm (Iso.refl F)).trans
    (Iso.homCongr e (Iso.refl F))).trans ((extendAdjunction (collapse S)).homEquiv _ _)

private theorem vertexCollapseHomEquiv_actual (M : MarkedSSet.{u})
    (F : MarkedSimplicialPresheafDiagram Point.{u}) (f : (st basePoint).obj (pointProbe.obj M) ⟶ F) :
    vertexCollapseHomEquiv s M F f =
      vertexFirstProjection s M ≫ (restrict (collapse S)).map f := by
  let X := vertexPush s markedPoint
  let L := st S
  let L₀ := st basePoint
  let P := Over.map (sharp.map (straighteningToPoint S))
  let adj := extendAdjunction (collapse S)
  let e := coherentMarkedStraighteningRestriction (straighteningToPoint S) (𝟙 _)
  let u := (markedAttachmentProductAtVertexIso s M).inv
  have hu : P.map u ≫ collapseFirst M X = (collapseVertexInputIso s M).hom :=
    Over.OverMorphism.ext (CartesianMonoidalCategory.lift_fst _ _)
  change adj.homEquiv _ _ (e.inv.app _ ≫ (L₀.map (collapseVertexInputIso s M).hom ≫ f ≫ 𝟙 F) ≫ 𝟙 F) =
    (L.map u ≫ adj.homEquiv _ _ (e.inv.app _ ≫ L₀.map (collapseFirst M X))) ≫
      (restrict (collapse S)).map f
  simp only [Category.comp_id, Category.assoc]
  rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left]
  have hn := e.inv.naturality u
  change (extend (collapse S)).map (L.map u) ≫ e.inv.app _ =
    e.inv.app _ ≫ L₀.map (P.map u) at hn
  simp only [Category.assoc]
  rw [← Category.assoc ((extend (collapse S)).map (L.map u)) (e.inv.app _), hn]
  rw [Category.assoc (e.inv.app (vertexPush s M)), ← Category.assoc (L₀.map (P.map u))
    (L₀.map (collapseFirst M X)) f, ← L₀.map_comp, hu]

private theorem vertexFirstGenerator_postcompose (M : MarkedSSet.{u})
    (F : MarkedSimplicialPresheafDiagram Point.{u}) :
    Function.Bijective (fun f : (st basePoint).obj (pointProbe.obj M) ⟶ F ↦
      markedAttachmentVertexFirstGenerator s M ≫
        (MarkedSimplicialPresheafDiagram.evaluate ((collapse S).obj (label s (𝟙 _)))).map f) := by
  let E := MarkedSimplicialPresheafDiagram.evaluate ((collapse S).obj (label s (𝟙 _)))
  let e : ((st basePoint).obj (pointProbe.obj M) ⟶ F) ≃
      (markedPointStraighteningFunctor.obj M ⟶ E.obj F) :=
    (vertexCollapseHomEquiv s M F).trans
      (vertexStraighteningHomEquiv s (𝟙 _) M ((restrict (collapse S)).obj F))
  let q : markedPointStraighteningFunctor.obj M ⟶ E.obj ((st basePoint).obj (pointProbe.obj M)) :=
    markedAttachmentVertexFirstGenerator s M
  have eq : (fun f ↦ q ≫ E.map f) = e := by
    funext f
    change _ = vertexStraighteningHomEquiv s (𝟙 _) M _ (vertexCollapseHomEquiv s M F f)
    rw [vertexCollapseHomEquiv_actual, vertexStraighteningHomEquiv_natural]
    apply congrArg (markedAttachmentVertexFirstGenerator s M ≫ ·)
    apply MarkedSSet.hom_ext
    exact SimplicialPresheafDiagram.restrict_component (collapse S) f.hom _ |>.symm
  change Function.Bijective (fun f ↦ q ≫ E.map f)
  rw [eq]
  exact e.bijective

public section

/-- The first projection on the vertex generator is an isomorphism. The
composite of the two representing bijections gives bijectivity of
postcomposition by the actual generator map. -/
theorem isIso_markedAttachmentVertexFirstGenerator (M : MarkedSSet.{u}) :
    IsIso (markedAttachmentVertexFirstGenerator s M) := by
  let a := (collapse S).obj (label s (𝟙 _))
  let E := MarkedSimplicialPresheafDiagram.evaluate a
  let Y := (st basePoint).obj (pointProbe.obj M)
  let X := markedPointStraighteningFunctor.obj M
  let q : X ⟶ E.obj Y := markedAttachmentVertexFirstGenerator s M
  let : E.Full := by
    change (MarkedSimplicialPresheafDiagram.evaluate a).Full
    rw [pointObject_unique a]
    infer_instance
  let K : MarkedSimplicialPresheafDiagram Point.{u} := MarkedSimplicialPresheafDiagram.constant X
  obtain ⟨r, hr⟩ := (vertexFirstGenerator_postcompose s M K).2 (𝟙 X)
  have hq : q ≫ E.map r = 𝟙 X := hr
  let v : Y ⟶ Y := E.preimage (E.map r ≫ q)
  have hv : E.map v = E.map r ≫ q := E.map_preimage _
  have heq : v = 𝟙 Y := by
    apply (vertexFirstGenerator_postcompose s M Y).1
    change q ≫ E.map v = q ≫ E.map (𝟙 Y)
    rw [hv, ← Category.assoc, hq, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  refine ⟨⟨E.map r, hq, ?_⟩⟩
  change E.map r ≫ q = 𝟙 (E.obj Y)
  rw [← hv, heq, CategoryTheory.Functor.map_id]

end

private theorem vertexFirstProjection_fromGenerator (M : MarkedSSet.{u}) :
    fromVertexCoefficient (label s (𝟙 _)) (markedAttachmentVertexFirstGenerator s M) =
      (vertexStraighteningIso s (𝟙 _) M).inv ≫ vertexFirstProjection s M := by
  let a := label s (𝟙 _)
  let P := markedPointStraighteningFunctor.obj M
  let T := vertexStraightening s (𝟙 _) M
  let e := vertexStraighteningIso s (𝟙 _) M
  let p := vertexFirstProjection s M
  have h : atIdentity a P ≫ component e.inv a =
      vertexStraighteningHomEquiv s (𝟙 _) M T (𝟙 T) :=
    atIdentity_fromVertexCoefficient _ _
  have hc : component (e.inv ≫ p) a = component e.inv a ≫ component p a :=
    (MarkedSimplicialPresheafDiagram.evaluate a).map_comp _ _
  have hp : atIdentity a P ≫ component (e.inv ≫ p) a = markedAttachmentVertexFirstGenerator s M := by
    rw [hc, ← Category.assoc, h, ← vertexStraighteningHomEquiv_natural s (𝟙 _) M (𝟙 T) p,
      Category.id_comp]
    rfl
  rw [← hp]
  exact fromVertexCoefficient_unique a _

private theorem vertexFirstProjection_component (M : MarkedSSet.{u}) (b : coherentRealization.obj S) :
    component (vertexFirstProjection s M) b =
      (markedStraighteningVertexProductValueIso s (𝟙 _) M b).hom ≫
        (sharp.obj (b ⟶[SSet.{u}] label s (𝟙 _)) ◁ markedAttachmentVertexFirstGenerator s M) ≫
          (collapsedVertexDiagram (S := S) M).action b (label s (𝟙 _)) := by
  let e := vertexStraighteningIso s (𝟙 _) M
  let f := fromVertexCoefficient (label s (𝟙 _)) (markedAttachmentVertexFirstGenerator s M)
  have h : e.hom ≫ f = vertexFirstProjection s M := by
    rw [show f = _ from vertexFirstProjection_fromGenerator s M, Iso.hom_inv_id_assoc]
  have hc : component (vertexFirstProjection s M) b =
      (markedStraighteningVertexProductValueIso s (𝟙 _) M b).hom ≫ component f b := by
    change (MarkedSimplicialPresheafDiagram.evaluate b).map (vertexFirstProjection s M) =
      (MarkedSimplicialPresheafDiagram.evaluate b).map e.hom ≫
        (MarkedSimplicialPresheafDiagram.evaluate b).map f
    rw [← CategoryTheory.Functor.map_comp, h]
  rw [hc]
  congr 1
  apply MarkedSSet.hom_ext
  rw [comp_hom, whiskerLeft_hom, action_hom]
  exact fromVertexCoefficient_component _ _ _

public section

/-- The second projection of the actual comparison at a supported vertex is
the map on the point-straightened coefficient, tensored with the identity
on the sharply marked coherent Hom. -/
theorem markedStraighteningAttachmentProductComparison_vertex_second
    (M : MarkedSSet.{u}) (b : coherentRealization.obj S) :
    let U := flat.obj (Δ[0] : SSet.{u})
    let X := (Over.map (sharp.map s)).obj (pointProbe.obj U)
    let φ := 𝟙 (coherentRealization.obj S)
    markedStraighteningAttachmentProductComparison M X b ≫
        snd (markedStraighteningAttachmentParameter M b) (((coherentMarkedStraighteningFunctor φ).obj X).value b) ≫
          (markedStraighteningVertexProductValueIso s φ U b).hom =
      component ((coherentMarkedStraighteningFunctor φ).map (markedAttachmentProductAtVertexIso s M).hom) b ≫
        (markedStraighteningVertexProductValueIso s φ M b).hom ≫
          (sharp.obj (b ⟶[SSet.{u}] (coherentRealization.map s ≫ φ).obj straighteningPointObject) ◁
            markedPointStraighteningFunctor.map (isTerminalFlatStdSimplexZero.from M)) := by
  intro U X φ
  let L := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj S))
  let E := MarkedSimplicialPresheafDiagram.evaluate b
  unfold markedStraighteningAttachmentProductComparison
  rw [CartesianMonoidalCategory.lift_snd_assoc]
  change E.map (L.map (second M (vertexPush s markedPoint))) ≫ _ =
    E.map (L.map (markedAttachmentProductAtVertexIso s M).hom) ≫ _ ≫ _
  rw [productAtVertex_second, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    Category.assoc]
  exact congrArg (E.map (L.map (markedAttachmentProductAtVertexIso s M).hom) ≫ ·)
    (markedStraighteningVertexProductValueIso_naturality s (𝟙 _)
      (isTerminalFlatStdSimplexZero.from M) b)

end

private theorem labelPointEq {S : SSet.{u}} (M : MarkedSSet.{u})
    (x y : coherentRealization.obj S) :
    (collapsedVertexDiagram M).value x = (collapsedVertexDiagram M).value y :=
  let F := (st basePoint).obj (pointProbe.obj M)
  (restrict_value (collapse S) F x).trans
    ((congrArg F.value ((pointObject_unique ((collapse S).obj x)).trans
        (pointObject_unique ((collapse S).obj y)).symm)).trans
      (restrict_value (collapse S) F y).symm)

private theorem pointActionWithTransport (F : MarkedSimplicialPresheafDiagram Point.{u}) (x y : Point.{u})
    (h : y = x) :
    F.diagram.presheaf.action x y = snd _ _ ≫ eqToHom (congrArg F.diagram.presheaf.value h) := by
  subst y
  rw [show congrArg F.diagram.presheaf.value (rfl : x = x) = rfl from rfl, eqToHom_refl, Category.comp_id]
  rw [pointObject_unique x]
  exact pointAction_eq_snd F.diagram.presheaf

private theorem collapsedVertexAction (M : MarkedSSet.{u}) (b x : coherentRealization.obj S) :
    (collapsedVertexDiagram M).action b x =
      snd _ _ ≫ eqToHom (labelPointEq M x b) := by
  let i := collapse S
  let F := (st basePoint).obj (pointProbe.obj M)
  let h : i.obj x = i.obj b :=
    (pointObject_unique (i.obj x)).trans (pointObject_unique (i.obj b)).symm
  have hEq : (eqToHom (labelPointEq M x b)).hom = eqToHom (congrArg F.diagram.presheaf.value h) := by
    change MarkedSSet.forget.map (eqToHom (labelPointEq M x b)) = _
    rw [eqToHom_map]
  apply MarkedSSet.hom_ext
  rw [action_hom, comp_hom, snd_hom, hEq]
  change ((SimplicialPresheafDiagram.restrict i).obj F.diagram).presheaf.action b x = _
  rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction,
    pointActionWithTransport F (i.obj b) (i.obj x) h,
    CartesianMonoidalCategory.whiskerRight_snd_assoc]
  rfl

public section

/-- The actual projection comparison is an isomorphism when the second
factor is the marked point supported at a vertex of the base. -/
theorem isIso_markedStraighteningAttachmentProductComparison_supportedVertex
    (M : MarkedSSet.{u}) (b : coherentRealization.obj S) :
    IsIso (markedStraighteningAttachmentProductComparison M
      ((Over.map (sharp.map s)).obj (pointProbe.obj (flat.obj (Δ[0] : SSet.{u})))) b) := by
  let ψ := 𝟙 (coherentRealization.obj S)
  let U := markedPoint.{u}
  let X := vertexPush s U
  let a := label s ψ
  let H := sharp.obj (b ⟶[SSet.{u}] a)
  let P := markedPointStraighteningFunctor.obj M
  let Q := markedPointStraighteningFunctor.obj U
  let V := markedStraighteningAttachmentParameter M b
  let Y := ((st S).obj X).value b
  let e := markedStraighteningVertexProductValueIso s ψ M b
  let i := markedStraighteningVertexProductValueIso s ψ U b
  let E := MarkedSimplicialPresheafDiagram.evaluate b
  let L := st S ⋙ E
  let κ := L.mapIso (markedAttachmentProductAtVertexIso s M)
  let c := markedStraighteningAttachmentProductComparison M X b
  let q := markedAttachmentVertexFirstGenerator s M
  let τ := eqToIso (labelPointEq M a b)
  let g : P ⟶ V := q ≫ τ.hom
  have : IsIso q := isIso_markedAttachmentVertexFirstGenerator s M
  have : IsIso g := inferInstance
  let pQ := markedPointStraighteningComparison U
  let hQ := isIso_markedPointStraighteningComparison_of_le_one U 0 (by decide) (Iso.refl _)
  let t : IsTerminal Q := isTerminalFlatStdSimplexZero.ofIso (asIso pQ).symm
  let hIso : H ⊗ Q ≅ H :=
    { hom := fst _ _
      inv := lift (𝟙 _) (t.from _)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact t.hom_ext _ _
      inv_hom_id := CartesianMonoidalCategory.lift_fst _ _ }
  let d := i ≪≫ hIso
  let k : (H ⊗ P) ≅ (V ⊗ H) := (β_ H P) ≪≫ (asIso g ⊗ᵢ Iso.refl H)
  have h₁ : κ.inv ≫ c ≫ fst V Y = e.hom ≫ snd H P ≫ g := by
    change component ((st S).map (markedAttachmentProductAtVertexIso s M).inv) b ≫
      c ≫ fst V Y = _
    have hc : c ≫ fst V Y = component (first M X) b := CartesianMonoidalCategory.lift_fst _ _
    rw [hc]
    change E.map ((st S).map (markedAttachmentProductAtVertexIso s M).inv) ≫
      E.map (first M X) = _
    rw [← E.map_comp]
    change component (vertexFirstProjection s M) b = _
    rw [vertexFirstProjection_component, collapsedVertexAction]
    change e.hom ≫ (H ◁ q) ≫ snd H _ ≫ τ.hom = e.hom ≫ snd H P ≫ q ≫ τ.hom
    exact congrArg (e.hom ≫ ·) (CartesianMonoidalCategory.whiskerLeft_snd_assoc H q τ.hom)
  have h₂ : c ≫ snd V Y ≫ d.hom = κ.hom ≫ e.hom ≫ fst H P := by
    have hc := markedStraighteningAttachmentProductComparison_vertex_second s M b
    change c ≫ snd V Y ≫ i.hom =
      κ.hom ≫ e.hom ≫ (H ◁ markedPointStraighteningFunctor.map (isTerminalFlatStdSimplexZero.from M)) at hc
    change c ≫ snd V Y ≫ i.hom ≫ fst H Q = _
    rw [← Category.assoc (snd V Y) i.hom, ← Category.assoc c, hc]
    simp only [Category.assoc]
    exact congrArg (fun z ↦ κ.hom ≫ e.hom ≫ z)
      (CartesianMonoidalCategory.whiskerLeft_fst H (markedPointStraighteningFunctor.map
        (isTerminalFlatStdSimplexZero.from M)))
  have eq : κ.inv ≫ c ≫ (V ◁ d.hom) = e.hom ≫ k.hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
      rw [h₁]
      simp [k, Category.assoc]
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
      rw [h₂, Iso.inv_hom_id_assoc]
      simp [k, Category.assoc]
  have : IsIso (κ.inv ≫ c ≫ (V ◁ d.hom)) := eq.symm ▸ inferInstance
  have : IsIso (c ≫ (V ◁ d.hom)) := IsIso.of_isIso_comp_left κ.inv _
  exact IsIso.of_isIso_comp_right c (V ◁ d.hom)

/-- The two objectwise final-vertex tests suffice for the canonical
comparison on a sharply marked simplex. -/
theorem absoluteCartesianEquivalences_markedStraighteningSharpProduct_of_endpoint
    (M : MarkedSSet.{u}) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S)
    (b : coherentRealization.obj S)
    (h₁ : absoluteCartesianEquivalences (component
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map (sliceCell (markedFinalVertex n) σ)) b))
    (h₂ : absoluteCartesianEquivalences (component ((coherentMarkedStraighteningFunctor (𝟙 _)).map
      ((markedAttachmentProduct M).map (sliceCell (markedFinalVertex n) σ))) b)) :
    absoluteCartesianEquivalences
      (markedStraighteningAttachmentProductComparison M (MarkedSSetOver.mk (sharp.obj _) σ) b) := by
  apply (markedStraighteningAttachmentProductComparison_iff M (sliceCell (markedFinalVertex n) σ) b h₂ h₁).2
  let s := (markedFinalVertex n).hom ≫ σ
  let X := vertexPush s markedPoint
  let Y := MarkedSSetOver.mk markedPoint s
  let e : X ≅ Y := Over.isoMk (Iso.refl _) (by
    apply MarkedSSet.hom_ext
    change 𝟙 _ ≫ s = ((pointProbe.obj markedPoint).hom).hom ≫ s
    rw [Category.id_comp, show ((pointProbe.obj markedPoint).hom).hom = 𝟙 (Δ[0] : SSet.{u})
      from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact (Category.id_comp s).symm)
  let E := MarkedSimplicialPresheafDiagram.evaluate b
  let L := st S ⋙ E
  have h {A C : MarkedSSet.{u}} (f : A ⟶ C) [IsIso f] : absoluteCartesianEquivalences f :=
    isCartesianEquivalence_of_isIso (overPointFunctor.map f)
  have hX : absoluteCartesianEquivalences (L.map e.hom) := h _
  have hY : absoluteCartesianEquivalences ((markedAttachmentProduct M ⋙ L).map e.hom) := h _
  have hC : IsIso (markedStraighteningAttachmentProductComparison M X b) :=
    isIso_markedStraighteningAttachmentProductComparison_supportedVertex s M b
  exact (markedStraighteningAttachmentProductComparison_iff M e.hom b hY hX).2 (h _)

/-- Apply the endpoint reduction once projective trivial lifts can be
evaluated in the absolute Cartesian weak class. -/
theorem absoluteCartesianEquivalences_markedStraighteningSharpProduct
    (M : MarkedSSet.{u}) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S)
    (b : coherentRealization.obj S)
    (hEval : ∀ {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
      (p : F ⟶ G), projectiveTrivialCofibrations (coherentRealization.obj S) p →
        absoluteCartesianEquivalences (component p b)) :
    absoluteCartesianEquivalences
      (markedStraighteningAttachmentProductComparison M (MarkedSSetOver.mk (sharp.obj _) σ) b) := by
  obtain ⟨h₁, h₂⟩ := markedStraighteningSharpProduct_finalVertex_lifting M σ
  exact absoluteCartesianEquivalences_markedStraighteningSharpProduct_of_endpoint M σ b
    (hEval _ h₁) (hEval _ h₂)

end

end

end HigherToposTheory
