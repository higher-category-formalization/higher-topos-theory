module

public import HigherToposTheory.Chapter3.MarkedBarCofanRelabelLifting
public import HigherToposTheory.Chapter3.MarkedPresheafBarFreeExtensionRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarFreeExtensionRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFreeOperator
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalFree
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegrees
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafProjectiveModel
import all HigherToposTheory.Chapter3.MarkedPresheafPresentability
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3072
set_option maxHeartbeats 1000000

variable {A B : SmallSimplicialCategory.{u}} (j : A ⟶ B)
  {G : MarkedSimplicialPresheafDiagram A} {H : MarkedSimplicialPresheafDiagram B}
  (f : G ⟶ (restrict j).obj H)

open MarkedSSet

private theorem cofibrations_markedBarChainRelabel (hj : ∀ a b, Mono (j.map a b))
    (hf : ∀ b, MarkedSSet.cofibrations (markedBarChainRelabelValue j f b))
    (n : ℕ) (b : Fin (n + 1) → A) :
    MarkedSSet.cofibrations (markedBarChainRelabel j f n b) := by
  induction n with
  | zero => exact hf (b 0)
  | succ n ih =>
    let g := j.map (b 0) (b 1)
    let h := markedBarChainRelabel j f n (b ∘ Fin.succ)
    let : Mono g := hj _ _
    let : Mono h.hom := (cofibrations_iff h).1 (ih (b ∘ Fin.succ))
    change MarkedSSet.cofibrations (sharp.map g ⊗ₘ h)
    apply (cofibrations_iff _).2
    exact MarkedSSet.mono_tensorHom _ _

private def isColimit_markedBarHorizontalFreeChart
    {B : SmallSimplicialCategory.{u}} (H : MarkedSimplicialPresheafDiagram B) (n : ℕ) :
    IsColimit (Cofan.mk _
      (markedBarHorizontalFreeChart H n)) := by
  let : HasColimitsOfShape (Discrete (Fin (n + 1) → B)) (MarkedSimplicialPresheafDiagram B) :=
    hasColimitsOfShape_of_markedValues
  let E (b : Fin (n + 1) → B) :=
    (freeMarkedEvaluation (b 0)).obj (markedBarChain H n b)
  let c : Cofan E := Cofan.mk _ (markedBarHorizontalFreeChart H n)
  let : IsIso (Sigma.desc c.inj) := isIso_markedBarHorizontalFreeComparison H n
  exact Cofan.isColimitOfIsIsoSigmaDesc c

private theorem free_target_initial_lifts
    {B : SmallSimplicialCategory.{u}} (b : B) (M : MarkedSSet.{u})
    {Z X Y : MarkedSimplicialPresheafDiagram B} (p : X ⟶ Y)
    (hp : projectiveTrivialFibrations B p) (hZ : IsInitial Z) :
    HasLiftingProperty (hZ.to ((freeMarkedEvaluation b).obj M)) p := by
  let L := freeMarkedEvaluation b
  let A := freeMarkedEvaluationAdjunction b
  let : L.IsLeftAdjoint := A.isLeftAdjoint
  let hO := MarkedSSet.isInitialFlatBoundaryZero
  let hL := hO.isInitialObj L
  let r := hO.to M
  let e : Arrow.mk (hZ.to (L.obj M)) ≅ Arrow.mk (L.map r) :=
    Arrow.isoMk (hZ.uniqueUpToIso hL) (Iso.refl _) (hZ.hom_ext _ _)
  exact (HasLiftingProperty.iff_of_arrow_iso_left e p).2
    ((A.hasLiftingProperty_iff r p).2 (hp b r (MarkedSSet.cofibrations_isInitialFlatBoundaryZero_to M)))

private def freeObject {B : SmallSimplicialCategory.{u}}
    (G : MarkedSimplicialPresheafDiagram B) (n : ℕ) (b : Fin (n + 1) → B) :=
  (freeMarkedEvaluation (b 0)).obj (markedBarChain G n b)

private def extendedChart (n : ℕ) (b : Fin (n + 1) → A) :
    (extend j).obj (freeObject G n b) ⟶
      (extend j).obj ((markedBarSimplicialDiagram G).obj (op ⦋n⦌)) :=
  (extend j).map (markedBarHorizontalFreeChart G n b)

private def isColimit_extendedChart (n : ℕ) :
    IsColimit (Cofan.mk _ (extendedChart (G := G) j n)) := by
  let K := extend j
  let : K.IsLeftAdjoint := (extendAdjunction j).isLeftAdjoint
  exact isColimitCofanMkObjOfIsColimit (f := freeObject G n) K
    (markedBarHorizontalFreeChart G n) (isColimit_markedBarHorizontalFreeChart G n)

private def relabelSummand (n : ℕ) (b : Fin (n + 1) → A) :
    (extend j).obj (freeObject G n b) ⟶ freeObject H n (j.obj ∘ b) :=
  (extendFreeMarkedEvaluationIso j (b 0)).hom.app (markedBarChain G n b) ≫
    (freeMarkedEvaluation (j.obj (b 0))).map (markedBarChainRelabel j f n b)

private theorem hasLiftingProperty_relabelSummand
    {X Y : MarkedSimplicialPresheafDiagram B} (p : X ⟶ Y)
    (hp : projectiveTrivialFibrations B p) (hhom : ∀ a b, Mono (j.map a b))
    (hf : ∀ b, MarkedSSet.cofibrations (markedBarChainRelabelValue j f b))
    (n : ℕ) (b : Fin (n + 1) → A) : HasLiftingProperty (relabelSummand j f n b) p := by
  let a := freeMarkedEvaluationAdjunction (j.obj (b 0))
  let t := markedBarChainRelabel j f n b
  let m := (freeMarkedEvaluation (j.obj (b 0))).map t
  let ξ := (extendFreeMarkedEvaluationIso j (b 0)).app (markedBarChain G n b)
  let e : Arrow.mk (relabelSummand j f n b) ≅ Arrow.mk m :=
    Arrow.isoMk ξ (Iso.refl _) (Category.comp_id _).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_left e p).2
    ((a.hasLiftingProperty_iff t p).2 (hp _ t (cofibrations_markedBarChainRelabel j f hhom hf n b)))

private abbrev relabelIndex (n : ℕ) (b : Fin (n + 1) → A) := j.obj ∘ b

private theorem extendedChart_relabel (n : ℕ) (b : Fin (n + 1) → A) :
    extendedChart j n b ≫ markedBarFreeExtensionRelabel j f (op ⦋n⦌) =
      relabelSummand j f n b ≫ markedBarHorizontalFreeChart H n (relabelIndex j n b) := by
  rw [relabelSummand, Category.assoc]
  exact markedBarFreeExtensionRelabel_chart j f n b

private theorem hasLiftingProperty_markedBarFreeExtensionRelabel {n : ℕ}
    (hindex : Function.Injective (relabelIndex j n))
    {X Y Z : MarkedSimplicialPresheafDiagram B} (p : X ⟶ Y) (hZ : IsInitial Z)
    (hOld : ∀ b, HasLiftingProperty (relabelSummand j f n b) p)
    (hNew : ∀ b, HasLiftingProperty (hZ.to (freeObject H n b)) p) :
    HasLiftingProperty (markedBarFreeExtensionRelabel j f (op ⦋n⦌)) p :=
  hasLiftingProperty_of_cofan_relabel
    (E := fun b ↦ (extend j).obj (freeObject G n b)) (F := freeObject H n)
    (extendedChart j n) (markedBarHorizontalFreeChart H n)
    (isColimit_extendedChart j n) (isColimit_markedBarHorizontalFreeChart H n)
    (relabelIndex j n) hindex (relabelSummand j f n) (markedBarFreeExtensionRelabel j f (op ⦋n⦌))
    (extendedChart_relabel j f n) p hZ hOld hNew

/-- On each horizontal degree, embedding the original label object and
Hom simplicial sets gives a projective cofibration after left extension. -/
theorem projectiveCofibrations_markedBarFreeExtensionRelabel
    (hobj : Function.Injective j.obj) (hhom : ∀ a b, Mono (j.map a b))
    (hf : ∀ b, MarkedSSet.cofibrations (markedBarChainRelabelValue j f b)) (n : ℕ) :
    projectiveCofibrations B (markedBarFreeExtensionRelabel j f (op ⦋n⦌)) := by
  intro X Y p hp
  let : HasInitial (MarkedSimplicialPresheafDiagram B) := hasColimitsOfShape_of_markedValues
  have hindex : Function.Injective (relabelIndex j n) :=
    fun {_ _} e ↦ funext fun k ↦ hobj (congrFun e k)
  exact hasLiftingProperty_markedBarFreeExtensionRelabel j f hindex p initialIsInitial
    (hasLiftingProperty_relabelSummand j f p hp hhom hf n)
    (fun b ↦ free_target_initial_lifts (b 0) (markedBarChain H n b) p hp initialIsInitial)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
