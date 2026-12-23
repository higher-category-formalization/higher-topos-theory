module

public import HigherToposTheory.Chapter3.MarkedEvaluationCotensor
public import HigherToposTheory.Chapter3.MarkedMappingSimplexFinalAttachment
import all HigherToposTheory.Chapter3.MarkedMappingSimplexFinalAttachment
import all HigherToposTheory.Chapter3.CartesianPushoutProducts

/-!
# Objectwise endpoint equivalences for marked mapping simplices

Evaluate the original marked straightened final-vertex maps in the absolute
Cartesian model. In particular this evaluates both endpoint maps for each
of the original last face and the full simplex in HTT Lemma 3.2.3.3.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

variable {S : SSet.{u}}

/-- The actual straightened endpoint map and its exterior product are absolute
Cartesian equivalences after evaluation at any original coherent label. -/
theorem markedStraighteningSharpProduct_finalVertex_equivalences
    (A : MarkedSSet.{u}) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S)
    (b : coherentRealization.obj S) :
    absoluteCartesianEquivalences (component
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map (sliceCell (markedFinalVertex n) σ)) b) ∧
    absoluteCartesianEquivalences (component ((coherentMarkedStraighteningFunctor (𝟙 _)).map
      ((markedAttachmentProduct A).map (sliceCell (markedFinalVertex n) σ))) b) := by
  obtain ⟨h₁, h₂⟩ := markedStraighteningSharpProduct_finalVertex_lifting A σ
  exact ⟨absoluteCartesianEquivalences_evaluate b _ h₁, absoluteCartesianEquivalences_evaluate b _ h₂⟩

/-- The canonical product comparison is an absolute Cartesian equivalence
on a sharply marked simplex over the original base. -/
theorem absoluteCartesianEquivalences_markedStraighteningSharpProductComparison
    (M : MarkedSSet.{u}) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ S)
    (b : coherentRealization.obj S) :
    absoluteCartesianEquivalences
      (markedStraighteningAttachmentProductComparison M (MarkedSSetOver.mk (sharp.obj _) σ) b) := by
  obtain ⟨h₁, h₂⟩ := markedStraighteningSharpProduct_finalVertex_equivalences M σ b
  exact absoluteCartesianEquivalences_markedStraighteningSharpProduct_of_endpoint M σ b h₁ h₂

/-- Both legs used to compare the actual final-value product attachment are
absolute Cartesian equivalences, so only the unparameterized sharp-face leg
needs to be evaluated. -/
theorem absoluteCartesianEquivalences_straightening_finalAttachment_of_sharpFace
    {n m : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (j : (Δ[m] : SSet.{u}) ⟶ Δ[n])
    (b : coherentRealization.obj (Δ[n] : SSet.{u}))
    (hBase : absoluteCartesianEquivalences (component
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map
        (sliceCell (sharp.map j) (𝟙 (Δ[n] : SSet.{u})))) b)) :
    absoluteCartesianEquivalences (component
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map (markedMappingSimplexFinalProductInclusion D j)) b) :=
  absoluteCartesianEquivalences_straightening_finalAttachment D j b
    (absoluteCartesianEquivalences_evaluate b) hBase


set_option backward.isDefEq.respectTransparency false in
/-- The final-value attachment adds no evaluated weak homotopy data once
its unparameterized sharp-face leg is a Cartesian equivalence. -/
theorem absoluteCartesianEquivalences_straightening_oldPartInclusion_of_sharpFace
    {n m : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (j : (Δ[m] : SSet.{u}) ⟶ Δ[n]) [Mono j]
    (hface : stdSimplex.face {Fin.last n}ᶜ ≤ Subcomplex.range j)
    (b : coherentRealization.obj (Δ[n] : SSet.{u}))
    (hBase : absoluteCartesianEquivalences (component
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map
        (sliceCell (sharp.map j) (𝟙 (Δ[n] : SSet.{u})))) b)) :
    absoluteCartesianEquivalences (component
      ((coherentMarkedStraighteningFunctor (𝟙 _)).map (markedMappingSimplexOldPartInclusion D j)) b) := by
  let F := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))
  let k := markedMappingSimplexFinalProductInclusion D j
  have hk : cofibrationsOver _ k := by
    apply (cofibrations_iff k.left).2
    change Mono ((flat.obj (D.obj (op (Fin.last n))) ◁ sharp.map j).hom)
    rw [whiskerLeft_hom]
    change Mono (D.obj (op (Fin.last n)) ◁ j)
    rw [← id_tensorHom]
    exact MarkedSSet.mono_tensorHom _ _
  have hc : cofibrations (component (F.map k) b) := cofibrations_evaluate b _
    (coherentMarkedStraightening_map_projectiveCofibration _ k hk)
  let : (evaluate b).IsLeftAdjoint := (cofreeMarkedEvaluationAdjunction b).isLeftAdjoint
  let : PreservesColimits (evaluate b) := (cofreeMarkedEvaluationAdjunction b).leftAdjoint_preservesColimits
  let P := (isPushout_straightenedMarkedMappingSimplexFinalAttachment D j hface).map (evaluate b)
  exact ((absoluteCartesianEquivalences ⊓ cofibrations).of_isPushout P
    ⟨absoluteCartesianEquivalences_straightening_finalAttachment_of_sharpFace D j b hBase, hc⟩).1

end HigherToposTheory
