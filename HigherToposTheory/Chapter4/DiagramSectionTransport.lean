module

public import HigherToposTheory.Chapter2.LeftFibrationTransportSquare
public import HigherToposTheory.Chapter3.LeftFibrationCotensor
public import HigherToposTheory.Chapter4.SectionSpaceGluing
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Transport of the actual sections of diagrams

Exponentiating a left fibration by an indexing simplicial set gives a
left fibration of function spaces. Its strict fibre at a diagram is the
actual section space. The precomposition and vertex evaluation squares
therefore give natural transformations with the actual restriction and
evaluation maps as their components.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The homotopy-category object corresponding to a specified diagram. -/
abbrev diagramHomotopyObject {B S : SSet.{u}} (b : B ⟶ S) : ((ihom B).obj S).HomotopyCategory :=
  SSet.HomotopyCategory.mk (functionSpaceVertexEquiv B S b)

/-- The homotopy category of diagrams acts on actual section spaces by
transport in the exponential of the left fibration. -/
@[expose]
def diagramSectionTransport {E S : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p) (B : SSet.{u}) :
    ((ihom B).obj S).HomotopyCategory ⥤ KanHomotopyCategory.{u} :=
  leftFibrationTransportFunctor ((ihom B).map p) (leftFibrations_ihom_map B hp)

private theorem point_pre {A B S : SSet.{u}} (i : A ⟶ B) (b : B ⟶ S) :
    functionSpaceDiagramPoint b ≫ (pre i).app S = functionSpaceDiagramPoint (i ≫ b) := by
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply] using
    functionSpaceVertexEquiv_pre i b

private theorem point_pre_vertex {A B S : SSet.{u}} (i : A ⟶ B) (b : B ⟶ S) :
    SSet.yonedaEquiv.symm (((pre i).app S).app (op ⦋0⦌) (functionSpaceVertexEquiv B S b)) =
      functionSpaceDiagramPoint (i ≫ b) := by
  rw [functionSpaceVertexEquiv_pre]

/-- Restriction along a fixed map of indexing shapes is natural in the
homotopy category of diagrams. -/
def diagramSectionRestriction {A B E S : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p)
    (i : A ⟶ B) : diagramSectionTransport p hp B ⟶
      SSet.mapHomotopyCategory ((pre i).app S) ⋙ diagramSectionTransport p hp A :=
  leftFibrationTransportSquare (leftFibrations_ihom_map B hp) (leftFibrations_ihom_map A hp)
    ((pre i).naturality p).symm

/-- The actual section space, regarded as a Kan object. -/
abbrev diagramSectionKanObject {E S B : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p) (b : B ⟶ S) :
    KanHomotopyCategory.{u} := ⟨sectionSpace p b, kanComplex_sectionSpace_left hp b⟩

/-- A simplicial isomorphism gives an isomorphism of the actual Kan objects. -/
def kanClassIso {X Y : KanHomotopyCategory.{u}} (e : X.obj ≅ Y.obj) : X ≅ Y where
  hom := classOf e.hom
  inv := classOf e.inv
  hom_inv_id := by rw [← classOf_comp, e.hom_inv_id, classOf_id]
  inv_hom_id := by rw [← classOf_comp, e.inv_hom_id, classOf_id]

/-- The forward map of the induced isomorphism is the class of the original forward map. -/
theorem kanClassIso_hom {X Y : KanHomotopyCategory.{u}} (e : X.obj ≅ Y.obj) :
    (kanClassIso e).hom = classOf e.hom := by
  unfold kanClassIso
  rfl

/-- The target fibre of diagram restriction is the actual section space
of the restricted diagram. -/
def diagramSectionRestrictionTargetIso {A B E S : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p)
    (i : A ⟶ B) (b : B ⟶ S) :
    (SSet.mapHomotopyCategory ((pre i).app S) ⋙ diagramSectionTransport p hp A).obj (diagramHomotopyObject b) ≅
      diagramSectionKanObject p hp (i ≫ b) :=
  kanClassIso (eqToIso (congrArg (fun a ↦ pullback ((ihom A).map p) a) (point_pre_vertex i b)))

set_option backward.isDefEq.respectTransparency false in
/-- At a diagram, the comparison is the class of its actual section
restriction map. -/
@[reassoc]
theorem diagramSectionRestriction_app {A B E S : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p)
    (i : A ⟶ B) (b : B ⟶ S) :
    (diagramSectionRestriction p hp i).app (diagramHomotopyObject b) ≫
      (diagramSectionRestrictionTargetIso p hp i b).hom =
        classOf (X := (diagramSectionTransport p hp B).obj (diagramHomotopyObject b))
          (Y := diagramSectionKanObject p hp (i ≫ b)) (sectionSpaceRestriction i p b) := by
  let e := eqToIso (congrArg (fun a ↦ pullback ((ihom A).map p) a) (point_pre_vertex i b))
  let m := fibreMapOfSquare ((pre i).naturality p).symm (yonedaSimplexMap ((pre i).app S) ⦋0⦌
    (functionSpaceVertexEquiv B S b))
  have h : m ≫ e.hom = sectionSpaceRestriction i p b := by
    apply pullback.hom_ext
    · rw [Category.assoc, show e.hom ≫ pullback.fst _ _ = _ from
        pullback_fst_after_point_cast _ (point_pre_vertex i b), fibreMapOfSquare_fst]
      exact (pullback.lift_fst _ _ _).symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let X := (diagramSectionTransport p hp B).obj (diagramHomotopyObject b)
  let Y := (SSet.mapHomotopyCategory ((pre i).app S) ⋙ diagramSectionTransport p hp A).obj
    (diagramHomotopyObject b)
  let Z := diagramSectionKanObject p hp (i ≫ b)
  change classOf (X := X) (Y := Y) m ≫ classOf (X := Y) (Y := Z) e.hom = _
  exact (classOf_comp (X := X) (Y := Y) (Z := Z) m e.hom).symm.trans
    (congrArg (classOf (X := X) (Y := Z)) h)

/-- Evaluation of a diagram at a specified point. -/
@[expose]
def diagramEvaluation {B : SSet.{u}} (a : Δ[0] ⟶ B) (S : SSet.{u}) : (ihom B).obj S ⟶ S :=
  (pre a).app S ≫ pointCotensorNatIso.hom.app S

private theorem diagramEvaluation_naturality {B E S : SSet.{u}} (a : Δ[0] ⟶ B) (p : E ⟶ S) :
    diagramEvaluation a E ≫ p = (ihom B).map p ≫ diagramEvaluation a S := by
  have h := (pointCotensorNatIso.hom.naturality p).symm
  change pointCotensorNatIso.hom.app E ≫ p = (ihom (Δ[0] : SSet.{u})).map p ≫ pointCotensorNatIso.hom.app S at h
  rw [diagramEvaluation, diagramEvaluation, Category.assoc, h,
    ← Category.assoc, ← (pre a).naturality, Category.assoc]

private theorem diagramPoint_eval {B S : SSet.{u}} (a : Δ[0] ⟶ B) (b : B ⟶ S) :
    functionSpaceDiagramPoint b ≫ diagramEvaluation a S = a ≫ b := by
  let g := functionSpaceDiagramPoint (a ≫ b)
  let k := (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0])
  have h : g ≫ pointCotensorNatIso.hom.app S = lift k (𝟙 _) ≫ uncurry g := by
    rw [pointCotensorNatIso_hom_app, uncurry_eq, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ (ihom.ev Δ[0]).app S)
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd, Category.comp_id]
      rw [← Category.assoc, lift_snd, Category.id_comp]
  have hu : uncurry g = fst Δ[0] Δ[0] ≫ a ≫ b := by
    have h' := uncurry_functionSpaceDiagramPoint (a ≫ b) (Δ[0] : SSet.{u})
    change uncurry (k ≫ g) = _ at h'
    rw [show k = 𝟙 _ from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h'
    exact h'
  rw [diagramEvaluation, ← Category.assoc, point_pre, h, hu, lift_fst_assoc]
  rw [show k = 𝟙 _ from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]

/-- Evaluation at a point is natural as the diagram varies. The target
transport functor uses the left fibration over the evaluated base. -/
def diagramSectionEvaluation {B E S : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p)
    (a : Δ[0] ⟶ B) : diagramSectionTransport p hp B ⟶
      SSet.mapHomotopyCategory (diagramEvaluation a S) ⋙ leftFibrationTransportFunctor p hp :=
  leftFibrationTransportSquare (leftFibrations_ihom_map B hp) hp (diagramEvaluation_naturality a p)

/-- On a represented diagram, evaluation is the actual composite with the chosen point. -/
theorem diagramEvaluation_vertex {B S : SSet.{u}} (a : Δ[0] ⟶ B) (b : B ⟶ S) :
    SSet.yonedaEquiv.symm ((diagramEvaluation a S).app (op ⦋0⦌) (functionSpaceVertexEquiv B S b)) =
      a ≫ b := by
  rw [← yonedaSimplexMap, diagramPoint_eval]

/-- Evaluation targets the strict fibre over the value of the diagram at
that point. -/
def diagramSectionEvaluationTargetIso {B E S : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p)
    (a : Δ[0] ⟶ B) (b : B ⟶ S) :
    (SSet.mapHomotopyCategory (diagramEvaluation a S) ⋙ leftFibrationTransportFunctor p hp).obj
      (diagramHomotopyObject b) ≅ vertexFiber p hp (a ≫ b) :=
  kanClassIso (eqToIso (congrArg (fun t ↦ pullback p t) (diagramEvaluation_vertex a b)))

set_option backward.isDefEq.respectTransparency false in
/-- The component at a diagram is the actual evaluation of sections in
its strict vertex fibre. -/
@[reassoc]
theorem diagramSectionEvaluation_app {B E S : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p)
    (a : Δ[0] ⟶ B) (b : B ⟶ S) :
    (diagramSectionEvaluation p hp a).app (diagramHomotopyObject b) ≫
      (diagramSectionEvaluationTargetIso p hp a b).hom =
        classOf (X := (diagramSectionTransport p hp B).obj (diagramHomotopyObject b))
          (Y := vertexFiber p hp (a ≫ b)) (pointSectionEvaluation p b a) := by
  let e := eqToIso (congrArg (fun t ↦ pullback p t) (diagramEvaluation_vertex a b))
  let m := fibreMapOfSquare (diagramEvaluation_naturality a p)
    (yonedaSimplexMap (diagramEvaluation a S) ⦋0⦌ (functionSpaceVertexEquiv B S b))
  have h : m ≫ e.hom = pointSectionEvaluation p b a := by
    apply pullback.hom_ext
    · rw [Category.assoc, show e.hom ≫ pullback.fst _ _ = _ from
        pullback_fst_after_point_cast p (diagramEvaluation_vertex a b), fibreMapOfSquare_fst,
        pointSectionEvaluation, Category.assoc,
        pointSectionSpaceIso_hom_fst, ← Category.assoc, diagramEvaluation, Category.assoc]
      exact (sectionSpaceRestrictTo_fst_assoc p a (rfl : a ≫ b = a ≫ b)
        (pointCotensorNatIso.hom.app E)).symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let X := (diagramSectionTransport p hp B).obj (diagramHomotopyObject b)
  let Y := (SSet.mapHomotopyCategory (diagramEvaluation a S) ⋙ leftFibrationTransportFunctor p hp).obj
    (diagramHomotopyObject b)
  let Z := vertexFiber p hp (a ≫ b)
  change classOf (X := X) (Y := Y) m ≫ classOf (X := Y) (Y := Z) e.hom = _
  exact (classOf_comp (X := X) (Y := Y) (Z := Z) m e.hom).symm.trans
    (congrArg (classOf (X := X) (Y := Z)) h)

end

end HigherToposTheory
