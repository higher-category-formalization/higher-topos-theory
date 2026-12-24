module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneStrict
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneFibration
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneRadialFace
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaConeTransport
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneVertices
import all HigherToposTheory.Chapter4.FatOvercategory

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LeftKanExtension HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.presheaves

noncomputable section

private abbrev PP := (Δ[0] : SSet.{v})
private abbrev II := (Δ[1] : SSet.{v})

section Probe

variable {K C D : SSet.{v}} {a : K ⟶ C} {p : PP ⟶ C} {q : PP ⟶ D}
    (r : C ⟶ D) (hp : p ≫ r = q)

private abbrev fatChange := fatOvercategoryChange p (𝟙 PP) r ((Category.id_comp _).trans hp)
private abbrev thinChange := simplicialOvercategoryChange p (𝟙 PP) r ((Category.id_comp _).trans hp)

set_option backward.isDefEq.respectTransparency false in
private def pushFatProbe (b : Over.mk a ⟶ fatOver p) : Over.mk (a ≫ r) ⟶ fatOver q :=
  Over.homMk (b.left ≫ fatChange r hp) (by
    change (b.left ≫ fatChange r hp) ≫ fatOvercategoryProjection q = a ≫ r
    rw [Category.assoc, fatOvercategoryChange_projection, ← Category.assoc]
    exact congrArg (· ≫ r) b.w)

set_option backward.isDefEq.respectTransparency false in
private def pushThinProbe (b : Over.mk a ⟶ thinOver p) : Over.mk (a ≫ r) ⟶ thinOver q :=
  Over.homMk (b.left ≫ thinChange r hp) (by
    change b.left ≫ _ ≫ simplicialOvercategoryProjection q = _
    rw [simplicialOvercategoryChange_projection, ← Category.assoc]
    exact congrArg (· ≫ r) b.w)

set_option backward.isDefEq.respectTransparency false in
private theorem pushFatProbe_eval (b : Over.mk a ⟶ fatOver p) :
    (fatOvercategoryHomEquiv q K (pushFatProbe r hp b).left).val =
      (fatOvercategoryHomEquiv p K b.left).val ≫ r := by
  change (fatOvercategoryHomEquiv q K (b.left ≫ fatChange r hp)).val = _
  rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem pushThinProbe_eval (b : Over.mk a ⟶ thinOver p) :
    (simplicialOvercategoryHomEquiv q K (pushThinProbe r hp b).left).val =
      (simplicialOvercategoryHomEquiv p K b.left).val ≫ r := by
  change (simplicialOvercategoryHomEquiv q K (b.left ≫ thinChange r hp)).val = _
  rw [simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
private theorem pushFatProbe_thin (b : Over.mk a ⟶ thinOver p) :
    pushFatProbe r hp (b ≫ thinToFat p) = pushThinProbe r hp b ≫ thinToFat q := by
  apply Over.OverMorphism.ext
  apply (fatOvercategoryHomEquiv q K).injective
  apply Subtype.ext
  rw [pushFatProbe_eval]
  change (fatOvercategoryHomEquiv p K (b.left ≫ fatOvercategoryComparison p)).val ≫ r =
    (fatOvercategoryHomEquiv q K ((pushThinProbe r hp b).left ≫ fatOvercategoryComparison q)).val
  have hp' : (fatOvercategoryHomEquiv p K (b.left ≫ fatOvercategoryComparison p)).val =
      fatJoinComparison K PP ≫ (simplicialOvercategoryHomEquiv p K b.left).val :=
    fatOvercategoryHomEquiv_comparison p b.left
  have hq' : (fatOvercategoryHomEquiv q K ((pushThinProbe r hp b).left ≫ fatOvercategoryComparison q)).val =
      fatJoinComparison K PP ≫ (simplicialOvercategoryHomEquiv q K (pushThinProbe r hp b).left).val :=
    fatOvercategoryHomEquiv_comparison q (pushThinProbe r hp b).left
  rw [hp', hq', Category.assoc]
  exact congrArg (fatJoinComparison K PP ≫ ·) (pushThinProbe_eval r hp b).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pushFatProbe_homotopy {b c : Over.mk a ⟶ fatOver p} (H : SimplicialHomotopicOver b c) :
    SimplicialHomotopicOver (pushFatProbe r hp b) (pushFatProbe r hp c) := by
  obtain ⟨h, hh⟩ := H
  refine ⟨simplicialHomotopyOfCylinder (h.h ≫ fatChange r hp) ?_ ?_, ?_⟩
  · rw [← Category.assoc, h.h₀]
    rfl
  · rw [← Category.assoc, h.h₁]
    rfl
  · change (h.h ≫ fatChange r hp) ≫ fatOvercategoryProjection q = fst K II ≫ a ≫ r
    rw [Category.assoc, fatOvercategoryChange_projection, ← Category.assoc]
    exact congrArg (· ≫ r) hh

end Probe

variable {A B : SSet.{u}} {f : A ⟶ B} (F : PointwiseFamily f)
    (x : A _⦋0⦌) (d : B _⦋0⦌)

set_option backward.isDefEq.respectTransparency false in
private theorem chosenTimeOne_eval_apex (G : F.shape ⟶ spaces.{u})
    (hG : F.fromCylinder ≫ G = literalDiagram f (ULift.up x)) :
    q F d ≫ G = commaApex f x d := by
  let z : U.obj A _⦋0⦌ := ULift.up x
  have ht : LeftExtensionCylinder.targetIn (oppositeLift f) ≫ literalDiagram f z =
      printedYonedaPresheaf (imageVertex f x) := by
    apply (functionSpaceVertexEquiv _ _).injective
    rw [← functionSpaceVertexEquiv_pre]
    have hz : functionSpaceVertexEquiv _ _ (literalDiagram f z) =
        (printedYonedaExtensionFamily f).app (op ⦋0⦌) z := Equiv.apply_symm_apply _ _
    rw [hz]
    change ((printedYonedaExtensionFamily f ≫
      (MonoidalClosed.pre (LeftExtensionCylinder.targetIn (oppositeLift f))).app spaces.{u}).app
      (op ⦋0⦌) z) = _
    rw [printedYonedaExtensionFamily_target, ← printedYonedaPresheaf_asVertex]
    rfl
  have h : (SSet.const (X := V) (printedYonedaEvaluationVertex d)) ≫ t F =
      q F d := SSet.const_comp _ _
  rw [← h, Category.assoc]
  change _ ≫ LeftExtensionCylinder.targetIn (oppositeLift f) ≫ F.fromCylinder ≫ G = _
  rw [hG, ht, SSet.const_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem chosenTimeOne_eval_base (G : F.shape ⟶ spaces.{u})
    (hG : F.fromCylinder ≫ G = literalDiagram f (ULift.up x)) :
    a F d ≫ G = commaBase f x d := by
  change commaProjection f d ≫ s F ≫ G = _
  have hh : s F ≫ G = printedYonedaPresheaf x := by
    let z : U.obj A _⦋0⦌ := ULift.up x
    change (LeftExtensionCylinder.sourceIn (oppositeLift f) ≫ F.fromCylinder) ≫ G = _
    rw [Category.assoc, hG]
    apply (functionSpaceVertexEquiv _ _).injective
    rw [← functionSpaceVertexEquiv_pre]
    have hz : functionSpaceVertexEquiv _ _ (literalDiagram f z) =
        (printedYonedaExtensionFamily f).app (op ⦋0⦌) z := Equiv.apply_symm_apply _ _
    rw [hz]
    change ((printedYonedaExtensionFamily f ≫
      (MonoidalClosed.pre (LeftExtensionCylinder.sourceIn (oppositeLift f))).app spaces.{u}).app
      (op ⦋0⦌) z) = _
    rw [printedYonedaExtensionFamily_source, ← printedYonedaPresheaf_asVertex]
  rw [hh]

end
end HigherToposTheory.presheaves
