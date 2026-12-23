module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarFreeEvaluation
public import HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
public import HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFree
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafPresentability
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpParameter

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory SSet Opposite
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

local notation "D" => MarkedSimplicialPresheafDiagram B

private theorem projectiveCofibrations_markedScalarFreeEvaluationMap
    (b : B) (M : MarkedSSet.{u}) {K L : SSet.{u}} (j : K ⟶ L) [Mono j] :
    projectiveCofibrations B
      (markedScalarDiagramMapParameter ((freeMarkedEvaluation b).obj M) (sharp.map j)) := by
  let f := sharp.map j
  have hf : MarkedSSet.cofibrations (f ▷ M) :=
    whiskerRight_cofibrations f ((cofibrations_iff f).2 (inferInstanceAs (Mono j))) M
  intro X Y p hp
  let Lb := freeMarkedEvaluation b
  let i := markedScalarDiagramMapParameter (Lb.obj M) f
  let i' := Lb.map (f ▷ M)
  let a := markedScalarFreeEvaluationIso b (sharp.obj K) M
  let c := markedScalarFreeEvaluationIso b (sharp.obj L) M
  let e : Arrow.mk i ≅ Arrow.mk i' :=
    Arrow.isoMk a c (markedScalarFreeEvaluationIso_naturality b (sharp.obj K) M f).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_left e p).2
    (((freeMarkedEvaluationAdjunction b).hasLiftingProperty_iff (f ▷ M) p).2 (hp b (f ▷ M) hf))

private theorem projectiveCofibrations_markedScalarBarDegreeMap
    (F : MarkedSimplicialPresheafDiagram B) (n : ℕ) {K L : SSet.{u}} (j : K ⟶ L) [Mono j] :
    projectiveCofibrations B (markedScalarDiagramMapParameter (markedBarDegree F n) (sharp.map j)) := by
  let A := sharp.obj K
  let A' := sharp.obj L
  let f := sharp.map j
  let E (b : Fin (n + 1) → B) := (freeMarkedEvaluation (b 0)).obj (markedBarChain F n b)
  let : HasColimitsOfShape (Discrete (Fin (n + 1) → B)) D := hasColimitsOfShape_of_markedValues
  intro X Y p hp
  let i := markedScalarDiagramMapParameter (markedBarDegree F n) f
  refine ⟨fun {a b} s ↦ ?_⟩
  change CommSq a i p b at s
  let cap (t : Fin (n + 1) → B) := Sigma.ι E t
  have hc (t : Fin (n + 1) → B) : markedScalarMap A (cap t) ≫ i =
      markedScalarDiagramMapParameter (E t) f ≫ markedScalarMap A' (cap t) :=
    markedScalarMap_comm A f (cap t)
  let c (t : Fin (n + 1) → B) : CommSq
      (markedScalarMap A (cap t) ≫ a) (markedScalarDiagramMapParameter (E t) f) p
      (markedScalarMap A' (cap t) ≫ b) := ⟨by
        rw [Category.assoc, s.w, ← Category.assoc, hc, Category.assoc]⟩
  have h (t : Fin (n + 1) → B) :
      HasLiftingProperty (markedScalarDiagramMapParameter (E t) f) p :=
    projectiveCofibrations_markedScalarFreeEvaluationMap (t 0) (markedBarChain F n t) j p hp
  let r (t : Fin (n + 1) → B) := ((h t).sq_hasLift (c t)).exists_lift.some
  let l := markedScalarCofanDesc A' E (fun t ↦ (r t).l)
  have hl : ∀ t, markedScalarMap A' (cap t) ≫ l = (r t).l :=
    markedScalarCofanDesc_fac A' E (fun t ↦ (r t).l)
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply markedScalarCofan_hom_ext A E
    intro t
    change markedScalarMap A (cap t) ≫ i ≫ l = _
    rw [← Category.assoc, hc, Category.assoc, hl]
    exact (r t).fac_left
  · apply markedScalarCofan_hom_ext A' E
    intro t
    rw [← Category.assoc, hl]
    exact (r t).fac_right

private def markedScalarMapIso (A : MarkedSSet.{u}) {F G : D} (e : F ≅ G) :
    markedScalarDiagram A F ≅ markedScalarDiagram A G := by
  let m := markedScalarMap A e.hom
  have hm : IsIso m := by
    apply isIso_of_markedComponents
    intro x
    change IsIso (component (markedScalarMap A e.hom) x)
    rw [markedScalarMap_component]
    change IsIso ((tensorLeft A).map ((evaluate x).map e.hom))
    infer_instance
  exact asIso m

/-- Multiplying an actual horizontal bar degree by a sharp monomorphism
of parameters gives an actual projective cofibration. -/
theorem projectiveCofibrations_markedScalarHorizontalMap
    (F : D) (n : ℕ) {K L : SSet.{u}} (j : K ⟶ L) [Mono j] :
    projectiveCofibrations B
      (markedScalarDiagramMapParameter (markedBarHorizontalDiagram F (op ⦋n⦌)) (sharp.map j)) := by
  let f := sharp.map j
  let e := markedBarHorizontalFreeIso F n
  let i := markedScalarDiagramMapParameter (markedBarDegree F n) f
  let i' := markedScalarDiagramMapParameter (markedBarHorizontalDiagram F (op ⦋n⦌)) f
  let a := markedScalarMapIso (sharp.obj K) e
  let c := markedScalarMapIso (sharp.obj L) e
  let w : Arrow.mk i ≅ Arrow.mk i' :=
    Arrow.isoMk a c (markedScalarMap_comm (sharp.obj K) f e.hom)
  exact ((projectiveCofibrations B).arrow_mk_iso_iff w).1
    (projectiveCofibrations_markedScalarBarDegreeMap F n j)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
