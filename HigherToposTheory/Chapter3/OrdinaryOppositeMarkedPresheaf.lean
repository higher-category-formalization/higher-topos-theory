module

public import HigherToposTheory.Chapter3.RelativeNerveUnstraightening
public import HigherToposTheory.Chapter3.MarkedCoherentStraightening
public import HigherToposTheory.Chapter3.MarkedOpposite
public import LeanFormalizations.Quasicategories.CartesianEdges

/-!
# Ordinary opposite marked presheaves

For a diagram of marked simplicial sets on an ordinary category, the
objectwise opposites give an enriched marked presheaf on the discrete
opposite category. This is the target diagram for the marked relative-nerve
comparison in HTT §3.2.5.16–20.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

namespace MarkedSSet

/-- Reading an opposed edge in its original orientation recovers the original edge. -/
theorem unopEdge_opEdgeMap {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    unopEdge (opEdgeMap e) = e := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_unopEdge, opEdgeMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map]
  have h : SSet.opObjEquiv.{u} (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h]
  rfl

end MarkedSSet

namespace RelativeNerve

noncomputable section

variable {C : Type u} [SmallCategory C]

set_option backward.isDefEq.respectTransparency false in
/-- In every dimension a simplex of a discretely enriched Hom evaluates to its
original ordinary arrow on every simplex of the standard simplex. -/
theorem discreteHomSimplex_app {D : Cat.{u, u}} {a b : discreteSimplicialCategory D}
    {n : ℕ} (g : (Δ[n] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] b))
    (d : SimplexCategoryᵒᵖ) (v : (Δ[n] : SSet.{u}).obj d) :
    g.app d v = SSet.yonedaEquiv g := by
  have h := SSet.yonedaEquiv_symm_app (SSet.yonedaEquiv g) v
  rw [Equiv.symm_apply_apply] at h
  exact h.trans (discreteSimplicialHom_restrict (C := D) (x := a) (y := b) _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Translating a simplex of an original opposed value is exactly application
of the ordinary diagram arrow represented by the base Hom simplex. -/
theorem ordinaryOppositePresheaf_translate (F : C ⥤ SSet.{u}) {a b : C} {n : ℕ}
    (g : (Δ[n] : SSet.{u}) ⟶ (@EnrichedCategory.Hom SSet.{u} _ _ (OrdinaryOppositeBase C) _ (op a) (op b)))
    (e : (Δ[n] : SSet.{u}) ⟶ (F.obj b).op) :
    (ordinaryOppositePresheaf F).translateSimplex g e =
      e ≫ SSet.opFunctor.map (F.map (show (op a : Cᵒᵖ) ⟶ op b from SSet.yonedaEquiv g).unop) := by
  let f : b ⟶ a := (show (op a : Cᵒᵖ) ⟶ op b from SSet.yonedaEquiv g).unop
  rw [SimplicialPresheaf.translateSimplex_eq]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro v
  change ((ordinaryOppositePresheaf F).action (op a) (op b)).app d
    ⟨g.app d v, e.app d v⟩ = (SSet.opFunctor.map (F.map f)).app d (e.app d v)
  rw [discreteHomSimplex_app]
  exact ordinaryOppositePresheaf_action_app F a b f _

set_option backward.isDefEq.respectTransparency false in
/-- The actual marked diagram of opposite values, with the original enriched action. -/
def ordinaryOppositeMarkedPresheaf (F : C ⥤ MarkedSSet.{u}) :
    MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C) where
  diagram := ⟨ordinaryOppositePresheaf (F ⋙ MarkedSSet.forget)⟩
  marked x := (F.obj (show Cᵒᵖ from x).unop).op.marked
  const_mem x v := (F.obj (show Cᵒᵖ from x).unop).op.const_mem v
  action_mem {x y} g {e} he := by
    let a := (show Cᵒᵖ from x).unop
    let b := (show Cᵒᵖ from y).unop
    let f : b ⟶ a := (show (op a : Cᵒᵖ) ⟶ op b from SSet.yonedaEquiv g).unop
    change (ordinaryOppositePresheaf (F ⋙ MarkedSSet.forget)).translateSimplex g e ∈ (F.obj a).op.marked
    rw [ordinaryOppositePresheaf_translate (F ⋙ MarkedSSet.forget) (a := a) (b := b)]
    exact (MarkedSSet.opMap (F.map f)).map_mem he

/-- Forgetting the marks retains the prescribed original opposite presheaf. -/
theorem ordinaryOppositeMarkedPresheaf_presheaf (F : C ⥤ MarkedSSet.{u}) :
    (ordinaryOppositeMarkedPresheaf F).diagram.presheaf =
      ordinaryOppositePresheaf (F ⋙ MarkedSSet.forget) := rfl

/-- The marked value is precisely the opposite of the original marked value. -/
theorem ordinaryOppositeMarkedPresheaf_value (F : C ⥤ MarkedSSet.{u}) (a : C) :
    (ordinaryOppositeMarkedPresheaf F).value (op a) = (F.obj a).op := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The enriched natural transformation induced by an ordinary transformation.
Its components are the original opposite simplicial maps. -/
def ordinaryOppositePresheafMap {F G : C ⥤ SSet.{u}} (η : F ⟶ G) :
    (ordinaryOppositePresheaf F).Transformation (ordinaryOppositePresheaf G) :=
  SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ SSet.opFunctor.map (η.app (show Cᵒᵖ from x).unop)) (fun x y ↦ by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨k, z⟩
      let a := (show Cᵒᵖ from x).unop
      let b := (show Cᵒᵖ from y).unop
      let f : b ⟶ a := (show (op a : Cᵒᵖ) ⟶ op b from k).unop
      change (SSet.opFunctor.map (η.app a)).app d
        (((ordinaryOppositePresheaf F).action (op a) (op b)).app d ⟨f.op, z⟩) =
          ((ordinaryOppositePresheaf G).action (op a) (op b)).app d
            ⟨f.op, (SSet.opFunctor.map (η.app b)).app d z⟩
      rw [ordinaryOppositePresheaf_action_app, ordinaryOppositePresheaf_action_app]
      have h : SSet.opFunctor.map (F.map f) ≫ SSet.opFunctor.map (η.app a) =
          SSet.opFunctor.map (η.app b) ≫ SSet.opFunctor.map (G.map f) := by
        simpa only [Functor.map_comp] using congrArg SSet.opFunctor.map (η.naturality f)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) z)

/-- The component of the induced enriched map is the original opposed component. -/
@[simp] theorem ordinaryOppositePresheafMap_component {F G : C ⥤ SSet.{u}} (η : F ⟶ G)
    (a : C) : SimplicialPresheaf.Transformation.mapValue (ordinaryOppositePresheafMap η) (op a) =
      SSet.opFunctor.map (η.app a) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The enriched map induced by a marked natural transformation preserves the original marks. -/
def ordinaryOppositeMarkedPresheafMap {F G : C ⥤ MarkedSSet.{u}} (η : F ⟶ G) :
    ordinaryOppositeMarkedPresheaf F ⟶ ordinaryOppositeMarkedPresheaf G where
  hom := ordinaryOppositePresheafMap (Functor.whiskerRight η MarkedSSet.forget)
  map_mem x {e} he := by
    let a := (show Cᵒᵖ from x).unop
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (ordinaryOppositePresheafMap (Functor.whiskerRight η MarkedSSet.forget)) (op a) ∈
        (G.obj a).op.marked
    rw [ordinaryOppositePresheafMap_component]
    exact (MarkedSSet.opMap (η.app a)).map_mem he

set_option backward.isDefEq.respectTransparency false in
/-- The underlying component of the marked map is the original opposed map. -/
@[simp] theorem ordinaryOppositeMarkedPresheafMap_component {F G : C ⥤ MarkedSSet.{u}}
    (η : F ⟶ G) (a : C) :
    (MarkedSimplicialPresheafDiagram.component (ordinaryOppositeMarkedPresheafMap η) (op a)).hom =
      (MarkedSSet.opMap (η.app a)).hom := by
  rw [MarkedSimplicialPresheafDiagram.component_hom]
  change SimplicialPresheaf.Transformation.mapValue
    (ordinaryOppositePresheafMap (Functor.whiskerRight η MarkedSSet.forget)) (op a) = _
  exact ordinaryOppositePresheafMap_component (Functor.whiskerRight η MarkedSSet.forget) a

set_option backward.isDefEq.respectTransparency false in
/-- The opposite marked presheaf construction is functorial on marked ordinary diagrams. -/
def ordinaryOppositeMarkedPresheafFunctor (C : Type u) [SmallCategory C] :
    (C ⥤ MarkedSSet.{u}) ⥤ MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C) where
  obj := ordinaryOppositeMarkedPresheaf
  map := ordinaryOppositeMarkedPresheafMap
  map_id F := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    let a := (show Cᵒᵖ from x).unop
    change SimplicialPresheaf.Transformation.mapValue
      (ordinaryOppositePresheafMap (Functor.whiskerRight (𝟙 F) MarkedSSet.forget)) (op a) =
      SimplicialPresheafDiagram.component (𝟙 (ordinaryOppositeMarkedPresheaf F).diagram) (op a)
    rw [ordinaryOppositePresheafMap_component, SimplicialPresheafDiagram.component_id]
    exact SSet.opFunctor.map_id _
  map_comp η θ := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    let a := (show Cᵒᵖ from x).unop
    change SimplicialPresheaf.Transformation.mapValue
      (ordinaryOppositePresheafMap (Functor.whiskerRight (η ≫ θ) MarkedSSet.forget)) (op a) =
      SimplicialPresheafDiagram.component ((ordinaryOppositeMarkedPresheafMap η).hom ≫
        (ordinaryOppositeMarkedPresheafMap θ).hom) (op a)
    rw [ordinaryOppositePresheafMap_component, SimplicialPresheafDiagram.component_comp]
    change _ = SimplicialPresheaf.Transformation.mapValue
      (ordinaryOppositePresheafMap (Functor.whiskerRight η MarkedSSet.forget)) (op a) ≫
      SimplicialPresheaf.Transformation.mapValue
        (ordinaryOppositePresheafMap (Functor.whiskerRight θ MarkedSSet.forget)) (op a)
    rw [ordinaryOppositePresheafMap_component, ordinaryOppositePresheafMap_component]
    exact SSet.opFunctor.map_comp _ _

end
end RelativeNerve
end HigherToposTheory
