module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFreeRelabelCofibrations
public import HigherToposTheory.Chapter3.MarkedPresheafBarComposedRelabelMate
public import HigherToposTheory.Chapter3.CoherentRealizationLabelMonomorphisms
public import HigherToposTheory.Chapter3.MarkedPresheafCofibrantUnit
import all HigherToposTheory.Chapter3.MarkedPresheafBarComposedDegreeRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafFreeExtensionComposition

public section

open CategoryTheory CategoryTheory.EnrichedCategory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D)

private theorem cofibrations_relabelCompositionValue (b : A) :
    MarkedSSet.cofibrations
      (markedBarChainRelabelValue j ((markedRestrictionCompositionIso i j).hom.app F) b) := by
  rw [relabeledCoeff_same_value i j F b]
  exact MarkedSSet.cofibrations.id_mem _

/-- The actual original relative left-adjoint relabel is a projective
cofibration in every horizontal degree for an enriched label embedding. -/
theorem projectiveCofibrations_markedExtendedBarDegreeRelabel
    (hobj : Function.Injective j.obj) (hhom : ∀ a b, Mono (j.map a b)) (n : ℕ) :
    projectiveCofibrations D ((markedExtendedBarDegreeRelabel i j F).app (op ⦋n⦌)) := by
  rw [markedExtendedBarDegreeRelabel_eq_composed]
  let τ := (markedRestrictionCompositionIso i j).hom.app F
  let r := markedBarFreeExtensionRelabel j τ (op ⦋n⦌)
  let e := (markedExtensionCompositionIso i j).hom.app
    ((markedBarSimplicialDiagram ((restrict (j ≫ i)).obj F)).obj (op ⦋n⦌))
  have he : IsIso e := inferInstance
  have hr : projectiveCofibrations B r :=
    projectiveCofibrations_markedBarFreeExtensionRelabel j τ hobj hhom
      (cofibrations_relabelCompositionValue i j F) n
  change projectiveCofibrations D (e ≫ (extend i).map r)
  exact (projectiveCofibrations D).comp_mem _ _ ((projectiveCofibrations D).of_isIso e)
    (projectiveCofibrations_extend i r hr)

/-- In particular the original relative horizontal maps for monomorphic
simplicial label attachments are projective cofibrations. -/
theorem projectiveCofibrations_markedExtendedBarDegreeRelabel_realization
    {X Y : SSet.{u}} (j : X ⟶ Y) [Mono j] (i : coherentRealization.obj Y ⟶ D) (n : ℕ) :
    projectiveCofibrations D
      ((markedExtendedBarDegreeRelabel i (coherentRealization.map j) F).app (op ⦋n⦌)) :=
  projectiveCofibrations_markedExtendedBarDegreeRelabel i (coherentRealization.map j) F
    (coherentRealization_obj_injective_of_mono j) (coherentRealization_hom_mono_of_mono j) n

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
