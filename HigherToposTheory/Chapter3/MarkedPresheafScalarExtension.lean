module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
public import HigherToposTheory.Chapter3.MarkedPresheafScalarFreeEvaluation
public import HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveTargetChange
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafScalarFreeEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafProjectiveTargetChange
import all HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory Limits MonoidalCategory
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2048

private abbrev Diag (C : SmallSimplicialCategory.{u}) := MarkedSimplicialPresheafDiagram C

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (A : MarkedSSet.{u})

/-- Tensor the original marked diagram with a constant marked
parameter, pointwise with its original action. -/
def markedScalarFunctor {C : SmallSimplicialCategory.{u}} :
    MarkedSimplicialPresheafDiagram C ⥤ MarkedSimplicialPresheafDiagram C where
  obj := markedScalarDiagram A
  map := markedScalarMap A
  map_id := markedScalarMap_id A
  map_comp := markedScalarMap_comp A

private def scalarCofanIsColimit {C : SmallSimplicialCategory.{u}} {J : Type u} (X : J → Diag C) :
    letI : HasColimitsOfShape (Discrete J) (Diag C) := hasColimitsOfShape_of_markedValues
    IsColimit (markedScalarCofan A X) := by
  let : HasColimitsOfShape (Discrete J) (Diag C) := hasColimitsOfShape_of_markedValues
  refine Cofan.IsColimit.mk _ (fun s ↦ markedScalarCofanDesc A X (fun j ↦ s.inj j)) ?_ ?_
  · intro s j
    exact markedScalarCofanDesc_fac A X _ j
  · intro s f h
    apply markedScalarCofan_hom_ext A X
    intro j
    exact (h j).trans (markedScalarCofanDesc_fac A X _ j).symm

private theorem preservesColimit_markedScalarFunctor {C : SmallSimplicialCategory.{u}} {J : Type u}
    (X : J → Diag C) : PreservesColimit (Discrete.functor X) (markedScalarFunctor A) := by
  let : HasColimitsOfShape (Discrete J) (Diag C) := hasColimitsOfShape_of_markedValues
  apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit (Discrete.functor X))
  let t := markedScalarFunctor (C := C) A
  let L := Discrete.functor X
  let K := Discrete.functor (fun j ↦ markedScalarDiagram A (X j))
  let e : L ⋙ t ≅ K := Discrete.natIso (fun ⟨j⟩ ↦ Iso.refl (markedScalarDiagram A (X j)))
  let c := markedScalarCofan A X
  have hc : IsColimit ((Cocone.precompose e.hom).obj c) :=
    (IsColimit.precomposeHomEquiv e c).symm (scalarCofanIsColimit A X)
  let s : t.mapCocone (colimit.cocone L) ≅ (Cocone.precompose e.hom).obj c :=
    Cocone.ext (Iso.refl _) (fun ⟨j⟩ ↦ by
      change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]
      rfl)
  exact (IsColimit.equivIsoColimit s).symm hc

private def scalarExtendMate (G : Diag B) :
    markedScalarDiagram A G ⟶ (restrict i).obj (markedScalarDiagram A ((extend i).obj G)) :=
  markedScalarMap A ((extendAdjunction i).unit.app G) ≫ (markedScalarRestrictIso i A ((extend i).obj G)).hom

/-- The canonical comparison of the original left extension with the
constant marked parameter. Its transpose uses the original extension
unit at each label. -/
def markedScalarExtend :
    markedScalarFunctor A ⋙ extend i ⟶ extend i ⋙ markedScalarFunctor A where
  app G := ((extendAdjunction i).homEquiv _ _).symm (scalarExtendMate i A G)
  naturality G H f := by
    let L := extend i
    let S := restrict i
    let e := extendAdjunction i
    apply (e.homEquiv _ _).injective
    change e.homEquiv _ _ (L.map (markedScalarMap A f) ≫ (e.homEquiv _ _).symm (scalarExtendMate i A H)) =
      e.homEquiv _ _ ((e.homEquiv _ _).symm (scalarExtendMate i A G) ≫ markedScalarMap A (L.map f))
    rw [e.homEquiv_naturality_left, e.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change markedScalarMap A f ≫ (markedScalarMap A (e.unit.app H) ≫ _) =
      (markedScalarMap A (e.unit.app G) ≫ _) ≫ S.map (markedScalarMap A (L.map f))
    have hu : f ≫ e.unit.app H = e.unit.app G ≫ S.map (L.map f) := e.unit.naturality f
    rw [Category.assoc, ← markedScalarRestrictIso_hom_natural, ← Category.assoc, ← Category.assoc,
      ← markedScalarMap_comp, ← markedScalarMap_comp, hu]

/-- The comparison also commutes with the map of constant marked
parameters. -/
def markedScalarFunctorMapParameter {C : SmallSimplicialCategory.{u}} {A A' : MarkedSSet.{u}}
    (f : A ⟶ A') (G : MarkedSimplicialPresheafDiagram C) :
    (markedScalarFunctor A).obj G ⟶ (markedScalarFunctor A').obj G :=
  markedScalarDiagramMapParameter G f

theorem markedScalarExtend_parameter {A' : MarkedSSet.{u}} (f : A ⟶ A')
    (G : MarkedSimplicialPresheafDiagram B) :
    (extend i).map (markedScalarFunctorMapParameter f G) ≫ (markedScalarExtend i A').app G =
    (markedScalarExtend i A).app G ≫ markedScalarFunctorMapParameter f ((extend i).obj G) := by
  let L := extend i
  let S := restrict i
  let e := extendAdjunction i
  apply (e.homEquiv _ _).injective
  change e.homEquiv _ _ (L.map (markedScalarDiagramMapParameter G f) ≫
    (e.homEquiv _ _).symm (scalarExtendMate i A' G)) = e.homEquiv _ _
      ((e.homEquiv _ _).symm (scalarExtendMate i A G) ≫ markedScalarDiagramMapParameter (L.obj G) f)
  rw [e.homEquiv_naturality_left, e.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold scalarExtendMate
  rw [Category.assoc, ← markedScalarRestrictIso_hom_parameter, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (markedScalarMap_comm A f (e.unit.app G)).symm

private theorem scalarSwap_connector_naturality (M : MarkedSSet.{u}) {V W : MarkedSSet.{u}} (t : V ⟶ W) :
    (A ◁ (t ▷ M)) ≫ ((α_ A W M).symm ≪≫ tensorIso (β_ A W) (Iso.refl M) ≪≫ α_ W A M).hom =
    ((α_ A V M).symm ≪≫ tensorIso (β_ A V) (Iso.refl M) ≪≫ α_ V A M).hom ≫ t ▷ (A ⊗ M) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, g, m⟩
  rfl

private theorem markedScalarFreeMate_comm (b : B) (M : MarkedSSet.{u}) :
    let H := (freeMarkedEvaluation (i.obj b)).obj M
    (markedScalarMap A (extendFreeUnit i M) ≫ (markedScalarRestrictIso i A H).hom) ≫
      (restrict i).map (markedScalarFreeEvaluationIso (i.obj b) A M).hom =
    (markedScalarFreeEvaluationIso b A M).hom ≫ extendFreeUnit i (A ⊗ M) := by
  dsimp only
  let H := (freeMarkedEvaluation (i.obj b)).obj M
  let S := restrict i
  let c := markedScalarFreeEvaluationIso b A M
  let q := markedScalarFreeEvaluationIso (i.obj b) A M
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp, E.map_comp]
  change (component (markedScalarMap A (extendFreeUnit i M)) x ≫
      component (markedScalarRestrictIso i A H).hom x) ≫ component (S.map q.hom) x =
    component c.hom x ≫ component (extendFreeUnit i (A ⊗ M)) x
  have hc : component c.hom x = (scalarFreeEvaluationSwap b A M x).hom := by
    change component (scalarFreeEvaluationHom b A M) x = _
    exact component_ofMarkedComponents _ _ x
  have hq : component q.hom (i.obj x) = (scalarFreeEvaluationSwap (i.obj b) A M (i.obj x)).hom := by
    change component (scalarFreeEvaluationHom (i.obj b) A M) (i.obj x) = _
    exact component_ofMarkedComponents _ _ (i.obj x)
  rw [markedScalarMap_component, extendFreeUnit_component, markedScalarRestrictIso_hom_component,
    markedRestrict_component, hc, hq, extendFreeUnit_component]
  let t := sharp.map (i.map x b)
  change ((A ◁ (t ▷ M)) ≫ 𝟙 (A ⊗ (sharpHom (i.obj x) (i.obj b) ⊗ M))) ≫
    (scalarFreeEvaluationSwap (i.obj b) A M (i.obj x)).hom =
    (scalarFreeEvaluationSwap b A M x).hom ≫ t ▷ (A ⊗ M)
  rw [Category.comp_id]
  exact scalarSwap_connector_naturality A M t

private theorem transpose_comp_iso {C E : Type*} [Category* C] [Category* E]
    {L : C ⥤ E} {R : E ⥤ C} (adj : L ⊣ R) {X X' : C} {Y Z W : E}
    (t : X ⟶ R.obj Y) (v : Y ⟶ Z) (w : Z ≅ W) (c : X ⟶ X') (g : L.obj X' ⟶ W)
    (h : t ≫ R.map v ≫ R.map w.hom = c ≫ adj.homEquiv _ _ g) :
    (adj.homEquiv _ _).symm t ≫ v = L.map c ≫ g ≫ w.inv := by
  apply (cancel_mono w.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left, Equiv.apply_symm_apply, R.map_comp]
  exact h

private theorem paste_scalar_mate {C : Type*} [Category* C] {P Q R S T U : C}
    {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S} {d : S ⟶ T} {e : Q ⟶ U} {f : U ⟶ S} {g : P ⟶ U}
    {h : P ⟶ T} (w : b ≫ c = e ≫ f) (hv : a ≫ e = g) (hv' : (g ≫ f) ≫ d = h) :
    (a ≫ b) ≫ c ≫ d = h := by
  rw [Category.assoc, ← Category.assoc b c, w, ← Category.assoc, ← Category.assoc, hv, hv']

private theorem markedScalarExtend_free_mate (b : B) (M : MarkedSSet.{u}) :
    let S := restrict i
    let G := (freeMarkedEvaluation b).obj M
    let k := (extendFreeMarkedEvaluationIso i b).hom.app M
    let k' := (extendFreeMarkedEvaluationIso i b).hom.app (A ⊗ M)
    let c := markedScalarFreeEvaluationIso b A M
    let q := markedScalarFreeEvaluationIso (i.obj b) A M
    scalarExtendMate i A G ≫ S.map (markedScalarMap A k) ≫ S.map q.hom =
      c.hom ≫ (extendAdjunction i).homEquiv _ _ k' := by
  dsimp only
  let L := extend i
  let S := restrict i
  let G := (freeMarkedEvaluation b).obj M
  let H := (freeMarkedEvaluation (i.obj b)).obj M
  let k := (extendFreeMarkedEvaluationIso i b).hom.app M
  let q := markedScalarFreeEvaluationIso (i.obj b) A M
  have w : (markedScalarRestrictIso i A (L.obj G)).hom ≫ S.map (markedScalarMap A k) =
      markedScalarMap A (S.map k) ≫ (markedScalarRestrictIso i A H).hom :=
    (markedScalarRestrictIso_hom_natural i A (L.obj G) k).symm
  have hv : markedScalarMap A ((extendAdjunction i).unit.app G) ≫ markedScalarMap A (S.map k) =
      markedScalarMap A (extendFreeUnit i (b := b) M) :=
    (markedScalarMap_comp A _ _).symm
  exact paste_scalar_mate w hv (markedScalarFreeMate_comm i A b M)

private theorem markedScalarExtend_free_comm (b : B) (M : MarkedSSet.{u}) :
    let L := extend i
    let G := (freeMarkedEvaluation b).obj M
    let e := extendFreeMarkedEvaluationIso i b
    (markedScalarExtend i A).app G ≫ markedScalarMap A (e.hom.app M) =
      L.map (markedScalarFreeEvaluationIso b A M).hom ≫
        e.hom.app (A ⊗ M) ≫ (markedScalarFreeEvaluationIso (i.obj b) A M).inv := by
  dsimp only
  exact transpose_comp_iso (extendAdjunction i) _ _ _ _ _ (markedScalarExtend_free_mate i A b M)

private theorem isIso_markedScalarExtend_free (b : B) (M : MarkedSSet.{u}) :
    IsIso ((markedScalarExtend i A).app ((freeMarkedEvaluation b).obj M)) := by
  let G := (freeMarkedEvaluation b).obj M
  let f := (markedScalarExtend i A).app G
  let g := (markedScalarFunctor A).map ((extendFreeMarkedEvaluationIso i b).hom.app M)
  let e := extendFreeMarkedEvaluationIso i b
  have h : f ≫ g = (extend i).map (markedScalarFreeEvaluationIso b A M).hom ≫
      e.hom.app (A ⊗ M) ≫ (markedScalarFreeEvaluationIso (i.obj b) A M).inv :=
    markedScalarExtend_free_comm i A b M
  let : IsIso (f ≫ g) := h.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right f g

/-- Constant marked scalars commute with extension on a coproduct of
original free marked diagrams. -/
theorem isIso_markedScalarExtend_coproductFree {J : Type u} (b : J → B) (M : J → MarkedSSet.{u}) :
    letI : HasColimitsOfShape (Discrete J) (MarkedSimplicialPresheafDiagram B) := hasColimitsOfShape_of_markedValues
    IsIso ((markedScalarExtend i A).app (∐ fun j ↦ (freeMarkedEvaluation (b j)).obj (M j))) := by
  let : HasColimitsOfShape (Discrete J) (Diag B) := hasColimitsOfShape_of_markedValues
  let : HasColimitsOfShape (Discrete J) (Diag D) := hasColimitsOfShape_of_markedValues
  let X := fun j ↦ (freeMarkedEvaluation (b j)).obj (M j)
  let K := Discrete.functor X
  let L := extend i
  let T := markedScalarFunctor (C := D) A
  let s := markedScalarExtend i A
  let : L.IsLeftAdjoint := (extendAdjunction i).isLeftAdjoint
  let : PreservesColimit K (markedScalarFunctor A) := preservesColimit_markedScalarFunctor A X
  let : PreservesColimit (K ⋙ L) T := by
    let Y := fun j ↦ L.obj (X j)
    let e : K ⋙ L ≅ Discrete.functor Y := Discrete.natIso (fun ⟨j⟩ ↦ Iso.refl (Y j))
    let : PreservesColimit (Discrete.functor Y) T := preservesColimit_markedScalarFunctor A Y
    exact preservesColimit_of_iso_diagram T e.symm
  let : ∀ j, IsIso ((Functor.whiskerLeft K s).app j) := fun ⟨j⟩ ↦
    isIso_markedScalarExtend_free i A (b j) (M j)
  let : IsIso (Functor.whiskerLeft K s) := NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit K s (colimit.cocone K) (colimit.isColimit K)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
