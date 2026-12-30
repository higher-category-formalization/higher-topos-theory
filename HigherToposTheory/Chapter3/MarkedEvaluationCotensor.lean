module

public import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
import HigherToposTheory.Chapter2.SimplicialFactorizations
import all HigherToposTheory.Chapter3.CartesianPushoutProducts
public import HigherToposTheory.Chapter3.MarkedStraighteningAttachmentEvaluation
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-!
# The right adjoint of evaluation on marked simplicial presheaves

The value at `x` of the right adjoint at `b` is the marked cotensor by
`(b ⟶[SSet] x)♯`. The action is induced by the original enriched
composition maps of the indexing category.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory MonoidalClosed MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open MarkedSSet (sharp)

variable {B : SmallSimplicialCategory.{u}}

private abbrev sharpHom (x y : B) := sharp.obj (x ⟶[SSet.{u}] y)

private abbrev sharpId (x : B) : 𝟙_ MarkedSSet.{u} ⟶ sharpHom x x :=
  ⟨eId SSet.{u} x, fun _ ↦ trivial⟩

private abbrev sharpComp (x y z : B) : sharpHom x y ⊗ sharpHom y z ⟶ sharpHom x z :=
  ⟨eComp SSet.{u} x y z, fun _ ↦ trivial⟩

private abbrev cofreeValue (b x : B) (Y : MarkedSSet.{u}) := (ihom (sharpHom b x)).obj Y

private abbrev cofreeEv (b x : B) (Y : MarkedSSet.{u}) := (ihom.ev (sharpHom b x)).app Y

private def cofreeActionTranspose (b x y : B) (Y : MarkedSSet.{u}) :
    sharpHom b x ⊗ (sharpHom x y ⊗ cofreeValue b y Y) ⟶ Y :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ sharpComp b x y) (snd _ _ ≫ snd _ _) ≫
    cofreeEv b y Y

private def cofreeAction (b x y : B) (Y : MarkedSSet.{u}) :
    sharpHom x y ⊗ cofreeValue b y Y ⟶ cofreeValue b x Y :=
  curry (cofreeActionTranspose b x y Y)

set_option maxHeartbeats 1000000 in
private theorem eval_cofreeAction (b x y : B) (Y : MarkedSSet.{u})
    (d : SimplexCategoryᵒᵖ) (k : (b ⟶[SSet.{u}] x).obj d)
    (f : (x ⟶[SSet.{u}] y).obj d) (l : (cofreeValue b y Y).obj.obj d) :
    (cofreeEv b x Y).hom.app d ⟨k, (cofreeAction b x y Y).hom.app d ⟨f, l⟩⟩ =
      (cofreeEv b y Y).hom.app d ⟨(eComp SSet.{u} b x y).app d ⟨k, f⟩, l⟩ := by
  let g := cofreeActionTranspose b x y Y
  have h := congrArg MarkedSSet.Hom.hom (whiskerLeft_curry_ihom_ev_app (sharpHom b x) Y g)
  change (sharpHom b x).obj ◁ (cofreeAction b x y Y).hom ≫ (cofreeEv b x Y).hom = g.hom at h
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h d) ⟨k, f, l⟩
  exact h'

private theorem cofreeAction_id (b x : B) (Y : MarkedSSet.{u}) :
    (λ_ (cofreeValue b x Y)).inv ≫ sharpId x ▷ cofreeValue b x Y ≫ cofreeAction b x x Y = 𝟙 _ := by
  apply uncurry_injective
  simp only [uncurry_eq]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, l⟩
  change (cofreeEv b x Y).hom.app d
      ⟨k, (cofreeAction b x x Y).hom.app d ⟨(eId SSet.{u} x).app d PUnit.unit, l⟩⟩ =
    (cofreeEv b x Y).hom.app d ⟨k, l⟩
  rw [eval_cofreeAction]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} b x) d) k
  change (eComp SSet.{u} b x x).app d ⟨k, (eId SSet.{u} x).app d PUnit.unit⟩ = k at h
  rw [h]

private theorem cofreeAction_comp (b x y z : B) (Y : MarkedSSet.{u}) :
    (α_ (sharpHom x y) (sharpHom y z) (cofreeValue b z Y)).inv ≫
      sharpComp x y z ▷ cofreeValue b z Y ≫ cofreeAction b x z Y =
    sharpHom x y ◁ cofreeAction b y z Y ≫ cofreeAction b x y Y := by
  apply uncurry_injective
  simp only [uncurry_eq]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, f, g, l⟩
  change (cofreeEv b x Y).hom.app d
      ⟨k, (cofreeAction b x z Y).hom.app d ⟨(eComp SSet.{u} x y z).app d ⟨f, g⟩, l⟩⟩ =
    (cofreeEv b x Y).hom.app d
      ⟨k, (cofreeAction b x y Y).hom.app d ⟨f, (cofreeAction b y z Y).hom.app d ⟨g, l⟩⟩⟩
  rw [eval_cofreeAction, eval_cofreeAction, eval_cofreeAction]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (e_assoc SSet.{u} b x y z) d) ⟨k, f, g⟩
  change (eComp SSet.{u} b y z).app d ⟨(eComp SSet.{u} b x y).app d ⟨k, f⟩, g⟩ =
    (eComp SSet.{u} b x z).app d ⟨k, (eComp SSet.{u} x y z).app d ⟨f, g⟩⟩ at h
  rw [h]


private theorem cofreeAction_id_underlying (b x : B) (Y : MarkedSSet.{u}) :
    (λ_ (cofreeValue b x Y).obj).inv ≫ eId SSet.{u} x ▷ (cofreeValue b x Y).obj ≫
      (cofreeAction b x x Y).hom = 𝟙 _ :=
  congrArg MarkedSSet.Hom.hom (cofreeAction_id b x Y)

private theorem cofreeAction_comp_underlying (b x y z : B) (Y : MarkedSSet.{u}) :
    (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (cofreeValue b z Y).obj).inv ≫
      eComp SSet.{u} x y z ▷ (cofreeValue b z Y).obj ≫ (cofreeAction b x z Y).hom =
    (x ⟶[SSet.{u}] y) ◁ (cofreeAction b y z Y).hom ≫ (cofreeAction b x y Y).hom :=
  congrArg MarkedSSet.Hom.hom (cofreeAction_comp b x y z Y)

private abbrev cofreePresheaf (b : B) (Y : MarkedSSet.{u}) : SimplicialPresheaf B :=
  SimplicialPresheaf.ofAction (fun x ↦ (cofreeValue b x Y).obj) (fun x y ↦ (cofreeAction b x y Y).hom)
    (fun x ↦ cofreeAction_id_underlying b x Y) (fun x y z ↦ cofreeAction_comp_underlying b x y z Y)

set_option backward.isDefEq.respectTransparency false in
/-- The actual cotensor diagram for marked evaluation at `b`. -/
def cofreeMarkedDiagram (b : B) (Y : MarkedSSet.{u}) : MarkedSimplicialPresheafDiagram B where
  diagram := ⟨cofreePresheaf b Y⟩
  marked x := (cofreeValue b x Y).marked
  const_mem x := (cofreeValue b x Y).const_mem
  action_mem {x y} g {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq]
    change lift g e ≫ (cofreePresheaf b Y).action x y ∈ (cofreeValue b x Y).marked
    rw [SimplicialPresheaf.ofAction_action]
    have hm : lift g e ∈ (sharpHom x y ⊗ cofreeValue b y Y).marked := by
      change (lift g e ≫ fst _ _ ∈ Set.univ) ∧ (lift g e ≫ snd _ _ ∈ (cofreeValue b y Y).marked)
      exact ⟨trivial, by rwa [lift_snd]⟩
    exact (cofreeAction b x y Y).map_mem hm

set_option backward.isDefEq.respectTransparency false in
private theorem cofreeMarkedDiagram_action (b x y : B) (Y : MarkedSSet.{u}) :
    (cofreeMarkedDiagram b Y).action x y = cofreeAction b x y Y := by
  apply MarkedSSet.hom_ext
  rw [action_hom]
  change (cofreePresheaf b Y).action x y = _
  exact SimplicialPresheaf.ofAction_action _ _ _ _ x y

private theorem marked_component_action {F G : MarkedSimplicialPresheafDiagram B}
    (g : F ⟶ G) (x y : B) :
    F.action x y ≫ component g x = sharpHom x y ◁ component g y ≫ G.action x y := by
  apply MarkedSSet.hom_ext
  simp only [MarkedSSet.comp_hom, MarkedSSet.whiskerLeft_hom, action_hom, component_hom]
  change F.diagram.presheaf.action x y ≫ SimplicialPresheaf.Transformation.mapValue g.hom x =
    (x ⟶[SSet.{u}] y) ◁ SimplicialPresheaf.Transformation.mapValue g.hom y ≫ G.diagram.presheaf.action x y
  exact SimplicialPresheaf.Transformation.action_naturality g.hom x y

set_option backward.isDefEq.respectTransparency false in
private def ofMarkedComponents {F G : MarkedSimplicialPresheafDiagram B}
    (f : ∀ x, F.value x ⟶ G.value x)
    (hf : ∀ x y, F.action x y ≫ f x = sharpHom x y ◁ f y ≫ G.action x y) : F ⟶ G where
  hom := SimplicialPresheaf.Transformation.ofAction (fun x ↦ (f x).hom)
    (fun x y ↦ congrArg MarkedSSet.Hom.hom (hf x y))
  map_mem x e he := by
    change e ≫ (SimplicialPresheaf.Transformation.ofAction (fun x ↦ (f x).hom)
      (fun x y ↦ congrArg MarkedSSet.Hom.hom (hf x y))).mapValue x ∈ G.marked x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact (f x).map_mem he

private theorem component_ofMarkedComponents {F G : MarkedSimplicialPresheafDiagram B}
    (f : ∀ x, F.value x ⟶ G.value x) (hf) (x : B) :
    component (ofMarkedComponents f hf) x = f x := by
  apply MarkedSSet.hom_ext
  rw [component_hom]
  change (SimplicialPresheaf.Transformation.ofAction (fun x ↦ (f x).hom)
    (fun x y ↦ congrArg MarkedSSet.Hom.hom (hf x y))).mapValue x = (f x).hom
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private theorem marked_component_ext {F G : MarkedSimplicialPresheafDiagram B}
    {f g : F ⟶ G} (h : ∀ x, component f x = component g x) : f = g := by
  apply Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  have hx := congrArg MarkedSSet.Hom.hom (h x)
  rw [component_hom, component_hom] at hx
  exact hx

set_option maxHeartbeats 1000000 in
private theorem marked_eval_curry_app {K A Y : MarkedSSet.{u}} (g : K ⊗ A ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (k : K.obj.obj d) (a : A.obj.obj d) :
    ((ihom.ev K).app Y).hom.app d ⟨k, (curry g).hom.app d a⟩ = g.hom.app d ⟨k, a⟩ := by
  have h := congrArg MarkedSSet.Hom.hom (whiskerLeft_curry_ihom_ev_app K Y g)
  simp only [MarkedSSet.comp_hom, MarkedSSet.whiskerLeft_hom] at h
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h d) ⟨k, a⟩
  exact h'

private def cofreeCounit (b : B) (Y : MarkedSSet.{u}) : cofreeValue b b Y ⟶ Y :=
  lift (toUnit _ ≫ sharpId b) (𝟙 _) ≫ cofreeEv b b Y

private def cofreeLiftComponent {F : MarkedSimplicialPresheafDiagram B} {b : B} {Y : MarkedSSet.{u}}
    (f : F.value b ⟶ Y) (x : B) : F.value x ⟶ cofreeValue b x Y :=
  curry (F.action b x ≫ f)

set_option maxHeartbeats 1000000 in
private theorem cofreeLiftComponent_action {F : MarkedSimplicialPresheafDiagram B}
    {b : B} {Y : MarkedSSet.{u}} (f : F.value b ⟶ Y) (x y : B) :
    F.action x y ≫ cofreeLiftComponent f x = sharpHom x y ◁ cofreeLiftComponent f y ≫
      (cofreeMarkedDiagram b Y).action x y := by
  rw [cofreeMarkedDiagram_action]
  apply uncurry_injective
  simp only [uncurry_eq]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, j, l⟩
  change (cofreeEv b x Y).hom.app d
      ⟨k, (cofreeLiftComponent f x).hom.app d ((F.action x y).hom.app d ⟨j, l⟩)⟩ =
    (cofreeEv b x Y).hom.app d
      ⟨k, (cofreeAction b x y Y).hom.app d ⟨j, (cofreeLiftComponent f y).hom.app d l⟩⟩
  rw [eval_cofreeAction]
  simp only [cofreeLiftComponent]
  rw [marked_eval_curry_app, marked_eval_curry_app]
  change f.hom.app d ((F.action b x).hom.app d ⟨k, (F.action x y).hom.app d ⟨j, l⟩⟩) =
    f.hom.app d ((F.action b y).hom.app d ⟨(eComp SSet.{u} b x y).app d ⟨k, j⟩, l⟩)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.diagram.presheaf.action_comp b x y) d)
    ⟨k, j, l⟩
  exact congrArg (fun t ↦ f.hom.app d t) h.symm

private def cofreeLift {F : MarkedSimplicialPresheafDiagram B} {b : B} {Y : MarkedSSet.{u}}
    (f : F.value b ⟶ Y) : F ⟶ cofreeMarkedDiagram b Y :=
  ofMarkedComponents (cofreeLiftComponent f) (cofreeLiftComponent_action f)

private theorem cofreeLift_component {F : MarkedSimplicialPresheafDiagram B} {b : B}
    {Y : MarkedSSet.{u}} (f : F.value b ⟶ Y) (x : B) :
    component (cofreeLift f) x = cofreeLiftComponent f x :=
  component_ofMarkedComponents _ _ x

set_option maxHeartbeats 1000000 in
private theorem cofreeLift_counit {F : MarkedSimplicialPresheafDiagram B} {b : B}
    {Y : MarkedSSet.{u}} (f : F.value b ⟶ Y) :
    component (cofreeLift f) b ≫ cofreeCounit b Y = f := by
  rw [cofreeLift_component]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro l
  change (cofreeEv b b Y).hom.app d
      ⟨(eId SSet.{u} b).app d PUnit.unit, (cofreeLiftComponent f b).hom.app d l⟩ = f.hom.app d l
  rw [cofreeLiftComponent, marked_eval_curry_app]
  change f.hom.app d ((F.action b b).hom.app d ⟨(eId SSet.{u} b).app d PUnit.unit, l⟩) = f.hom.app d l
  exact congrArg (fun t ↦ f.hom.app d t)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.diagram.presheaf.action_id b) d) l)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem cofreeLift_unique {F : MarkedSimplicialPresheafDiagram B} {b : B}
    {Y : MarkedSSet.{u}} (g : F ⟶ cofreeMarkedDiagram b Y) :
    cofreeLift (component g b ≫ cofreeCounit b Y) = g := by
  apply marked_component_ext
  intro x
  rw [cofreeLift_component, cofreeLiftComponent]
  apply uncurry_injective
  rw [uncurry_curry]
  simp only [uncurry_eq]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, l⟩
  let t := (eId SSet.{u} b).app d PUnit.unit
  have hn := marked_component_action g b x
  rw [cofreeMarkedDiagram_action] at hn
  have hn' := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg MarkedSSet.Hom.hom hn) d) ⟨k, l⟩
  change (component g b).hom.app d ((F.action b x).hom.app d ⟨k, l⟩) =
    (cofreeAction b b x Y).hom.app d ⟨k, (component g x).hom.app d l⟩ at hn'
  change (cofreeEv b b Y).hom.app d ⟨t, (component g b).hom.app d ((F.action b x).hom.app d ⟨k, l⟩)⟩ =
    (cofreeEv b x Y).hom.app d ⟨k, (component g x).hom.app d l⟩
  rw [hn', eval_cofreeAction]
  have hi := ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} b x) d) k
  change (eComp SSet.{u} b b x).app d ⟨t, k⟩ = k at hi
  rw [hi]

private def cofreeHomEquiv (b : B) (F : MarkedSimplicialPresheafDiagram B) (Y : MarkedSSet.{u}) :
    ((evaluate b).obj F ⟶ Y) ≃ (F ⟶ cofreeMarkedDiagram b Y) where
  toFun := cofreeLift
  invFun g := component g b ≫ cofreeCounit b Y
  left_inv := cofreeLift_counit
  right_inv := cofreeLift_unique

set_option backward.isDefEq.respectTransparency false in
private theorem cofreeHomEquiv_naturality (b : B)
    (F G : MarkedSimplicialPresheafDiagram B) (Y : MarkedSSet.{u}) (f : F ⟶ G)
    (g : (evaluate b).obj G ⟶ Y) :
    cofreeHomEquiv b F Y ((evaluate b).map f ≫ g) = f ≫ cofreeHomEquiv b G Y g := by
  apply (cofreeHomEquiv b F Y).symm.injective
  rw [Equiv.symm_apply_apply]
  change component f b ≫ g = component (f ≫ cofreeLift g) b ≫ cofreeCounit b Y
  have hc : component (f ≫ cofreeLift g) b = component f b ≫ component (cofreeLift g) b :=
    (evaluate b).map_comp f (cofreeLift g)
  rw [hc, Category.assoc, cofreeLift_counit]

/-- The right adjoint to evaluation on the original marked simplicial presheaves. -/
def cofreeMarkedEvaluation (b : B) : MarkedSSet.{u} ⥤ MarkedSimplicialPresheafDiagram B :=
  Adjunction.rightAdjointOfEquiv (F := evaluate b) (G_obj := cofreeMarkedDiagram b)
    (cofreeHomEquiv b) (cofreeHomEquiv_naturality b)

/-- Evaluation is left adjoint to the original marked cotensor diagram. -/
def cofreeMarkedEvaluationAdjunction (b : B) : evaluate b ⊣ cofreeMarkedEvaluation b :=
  Adjunction.adjunctionOfEquivRight (cofreeHomEquiv b) (cofreeHomEquiv_naturality b)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem cofreeAction_counit (b x : B) (Y : MarkedSSet.{u}) :
    (cofreeMarkedDiagram b Y).action b x ≫ cofreeCounit b Y = cofreeEv b x Y := by
  rw [cofreeMarkedDiagram_action]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, l⟩
  change (cofreeEv b b Y).hom.app d
      ⟨(eId SSet.{u} b).app d PUnit.unit, (cofreeAction b b x Y).hom.app d ⟨k, l⟩⟩ =
    (cofreeEv b x Y).hom.app d ⟨k, l⟩
  rw [eval_cofreeAction]
  have hi := ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} b x) d) k
  change (eComp SSet.{u} b b x).app d ⟨(eId SSet.{u} b).app d PUnit.unit, k⟩ = k at hi
  rw [hi]

set_option backward.isDefEq.respectTransparency false in
private theorem cofreeMarkedEvaluation_component (b x : B) {Y Z : MarkedSSet.{u}} (p : Y ⟶ Z) :
    component ((cofreeMarkedEvaluation b).map p) x = (ihom (sharpHom b x)).map p := by
  change component (cofreeLift (component (𝟙 (cofreeMarkedDiagram b Y)) b ≫ cofreeCounit b Y ≫ p)) x = _
  have hi : component (𝟙 (cofreeMarkedDiagram b Y)) b = 𝟙 ((cofreeMarkedDiagram b Y).value b) :=
    (evaluate b).map_id (cofreeMarkedDiagram b Y)
  rw [hi, Category.id_comp, cofreeLift_component, cofreeLiftComponent]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_eq, ← Category.assoc, cofreeAction_counit]
  exact ((ihom.ev (sharpHom b x)).naturality p).symm

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the right adjoint to original evaluation gives exactly the marked Hom cotensor. -/
def cofreeMarkedEvaluationCotensor (b x : B) :
    cofreeMarkedEvaluation b ⋙ evaluate x ≅ ihom (sharp.obj (b ⟶[SSet.{u}] x)) :=
  NatIso.ofComponents (fun Y ↦ Iso.refl (cofreeValue b x Y)) (fun p ↦ by
    change component ((cofreeMarkedEvaluation b).map p) x ≫ 𝟙 _ =
      𝟙 _ ≫ (ihom (sharpHom b x)).map p
    rw [Category.comp_id, Category.id_comp]
    exact cofreeMarkedEvaluation_component b x p)

/-- The actual evaluation map sends projective trivial cofibrations of marked
simplicial presheaves to absolute Cartesian equivalences. -/
theorem absoluteCartesianEquivalences_evaluate
    (b : B) {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G)
    (hf : projectiveTrivialCofibrations B f) : MarkedSSet.absoluteCartesianEquivalences (component f b) :=
  absoluteCartesianEquivalences_evaluate_of_cotensor b (cofreeMarkedEvaluationAdjunction b)
    (cofreeMarkedEvaluationCotensor b) f hf


/-- Actual evaluation carries projective cofibrations to marked cofibrations. -/
theorem cofibrations_evaluate (b : B) {F G : MarkedSimplicialPresheafDiagram B}
    (f : F ⟶ G) (hf : projectiveCofibrations B f) : MarkedSSet.cofibrations (component f b) := by
  apply (MarkedSSet.cofibrations_iff _).2
  change (monomorphisms SSet.{u}) (component f b).hom
  rw [← trivialKanFibrations_llp_eq_monomorphisms]
  intro X Y p hp
  apply (MarkedSSet.sharpAdjunction.hasLiftingProperty_iff (component f b) p).2
  have hp' : MarkedSSet.cofibrations.rlp (sharp.map p) := by
    intro U V q hq
    apply (MarkedSSet.sharpAdjunction.hasLiftingProperty_iff q p).1
    have hP : (monomorphisms SSet.{u}).rlp p := by
      rw [SSet.rlp_monomorphisms]
      exact fun _ _ _ ⟨n⟩ ↦ (trivialKanFibrations_iff _).1 hp n
    exact hP _ ((MarkedSSet.cofibrations_iff q).1 hq)
  apply ((cofreeMarkedEvaluationAdjunction b).hasLiftingProperty_iff f (sharp.map p)).2
  apply hf
  intro x
  rw [cofreeMarkedEvaluation_component]
  intro A C g hg
  apply ((ihom.adjunction (sharpHom b x)).hasLiftingProperty_iff g (sharp.map p)).1
  apply hp'
  apply (MarkedSSet.cofibrations_iff _).2
  change Mono ((sharpHom b x ◁ g).hom)
  rw [MarkedSSet.whiskerLeft_hom, ← MonoidalCategory.id_tensorHom]
  let : Mono g.hom := (MarkedSSet.cofibrations_iff g).1 hg
  exact MarkedSSet.mono_tensorHom _ _

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
