module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndFaces
public import HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndFaces
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F G : MarkedSimplicialPresheafDiagram B)
  (K : SSet.{u})

/-- The strict sharp enriched end of the original marked presheaves. -/
def markedSharpDiagramEnd : SSet.{u} :=
  equalizer (markedSharpEndSourceFace F G) (markedSharpEndTargetFace F G)

private abbrev MarkedFamilies :=
  ∀ x : B, MarkedSSet.sharp.obj K ⊗ F.value x ⟶ G.value x

private def zeroDegreeEquiv :
    (K ⟶ markedBarEndDegree F G 0) ≃ MarkedFamilies F G K where
  toFun t x := markedBarEndDegreeFamilies F G 0 K t (fun _ ↦ x)
  invFun a := (markedBarEndDegreeFamilies F G 0 K).symm fun b ↦ a (b 0)
  left_inv t := by
    let E := markedBarEndDegreeFamilies F G 0 K
    apply E.injective
    have h (b : Fin 1 → B) : (fun _ : Fin 1 ↦ b 0) = b := by
      funext j
      exact congrArg b (Subsingleton.elim 0 j)
    change E (E.symm fun b ↦ E t (fun _ ↦ b 0)) = E t
    rw [Equiv.apply_symm_apply]
    funext b
    let c : Fin 1 → B := fun _ ↦ b 0
    have q (c' : Fin 1 → B) (hc : c = c') : E t c ≍ E t c' := by
      cases hc
      rfl
    exact eq_of_heq (q b (h b))
  right_inv a := by
    let E := markedBarEndDegreeFamilies F G 0 K
    funext x
    change E (E.symm fun b ↦ a (b 0)) (fun _ ↦ x) = a x
    exact congrFun (E.apply_symm_apply (fun b ↦ a (b 0))) (fun _ ↦ x)

private theorem zeroDegreeEquiv_equalize (t : K ⟶ markedBarEndDegree F G 0) :
    t ≫ markedSharpEndSourceFace F G = t ≫ markedSharpEndTargetFace F G ↔
    ∀ x y : B, sharpEndActOnSource F G x y (zeroDegreeEquiv F G K t x) =
      sharpEndActOnTarget F G x y (zeroDegreeEquiv F G K t y) := by
  let E := markedBarEndDegreeFamilies F G 1 K
  constructor
  · intro h x y
    let b : Fin 2 → B := ![x, y]
    exact (markedSharpEndSourceFace_families F G t b).symm.trans
      ((congrArg (fun p ↦ E p b) h).trans (markedSharpEndTargetFace_families F G t b))
  · intro h
    apply E.injective
    funext b
    exact (markedSharpEndSourceFace_families F G t b).trans
      ((h (b 0) (b 1)).trans (markedSharpEndTargetFace_families F G t b).symm)

private theorem scalarAction_swapped (x y : B) :
    swapParameter (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y)) (F.value y) ≫
      (markedScalarDiagram (MarkedSSet.sharp.obj K) F).action x y =
    MarkedSSet.sharp.obj K ◁ F.action x y := by
  let A := MarkedSSet.sharp.obj K
  have h := diagramOfMarkedActions_action (fun z ↦ A ⊗ F.value z) (scalarAction A F)
    (scalarAction_id A F) (scalarAction_comp A F) x y
  change (markedScalarDiagram A F).action x y = scalarAction A F x y at h
  rw [h]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, l, v⟩
  rfl

private theorem swapParameter_hasLeftInverse (A H X : MarkedSSet.{u}) :
    swapParameter H A X ≫ swapParameter A H X = 𝟙 _ := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, l, v⟩
  rfl

private theorem sharpEndEquation_iff (a : MarkedFamilies F G K) (x y : B) :
    sharpEndActOnSource F G x y (a x) = sharpEndActOnTarget F G x y (a y) ↔
    (markedScalarDiagram (MarkedSSet.sharp.obj K) F).action x y ≫ a x =
      MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ a y ≫ G.action x y := by
  let A := MarkedSSet.sharp.obj K
  let H := MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y)
  let X := F.value y
  let s := swapParameter A H X
  let q := swapParameter H A X
  let u := (markedScalarDiagram A F).action x y ≫ a x
  let v := H ◁ a y ≫ G.action x y
  have h₁ : s ≫ u = sharpEndActOnSource F G x y (a x) :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ a x) (scalarAction_swapped F K x y))
  have h₂ : s ≫ v = sharpEndActOnTarget F G x y (a y) := rfl
  change _ ↔ u = v
  rw [← h₁, ← h₂]
  constructor
  · intro e
    have hqs : q ≫ s = 𝟙 (H ⊗ (A ⊗ X)) := swapParameter_hasLeftInverse A H X
    calc
      u = (q ≫ s) ≫ u :=
        (Category.id_comp u).symm.trans (congrArg (· ≫ u) hqs.symm)
      _ = q ≫ s ≫ u := Category.assoc _ _ _
      _ = q ≫ s ≫ v := congrArg (q ≫ ·) e
      _ = (q ≫ s) ≫ v := (Category.assoc _ _ _).symm
      _ = v := (congrArg (· ≫ v) hqs).trans (Category.id_comp v)
  · intro e
    exact congrArg (s ≫ ·) e

private def markedSharpEndToFamily (p : K ⟶ markedSharpDiagramEnd F G) :
    markedScalarDiagram (MarkedSSet.sharp.obj K) F ⟶ G := by
  let ι := equalizer.ι (markedSharpEndSourceFace F G) (markedSharpEndTargetFace F G)
  let a := zeroDegreeEquiv F G K (p ≫ ι)
  have h : (p ≫ ι) ≫ markedSharpEndSourceFace F G = (p ≫ ι) ≫ markedSharpEndTargetFace F G :=
    (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (equalizer.condition _ _)).trans
      (Category.assoc _ _ _).symm)
  exact ofMarkedComponents a (fun x y ↦ (sharpEndEquation_iff F G K a x y).1
    ((zeroDegreeEquiv_equalize F G K (p ≫ ι)).1 h x y))

private def markedSharpEndFromFamily
    (p : markedScalarDiagram (MarkedSSet.sharp.obj K) F ⟶ G) :
    K ⟶ markedSharpDiagramEnd F G := by
  let a : MarkedFamilies F G K := fun x ↦ component p x
  let E := zeroDegreeEquiv F G K
  have h (x y : B) : sharpEndActOnSource F G x y (a x) = sharpEndActOnTarget F G x y (a y) :=
    (sharpEndEquation_iff F G K a x y).2 (marked_component_action p x y)
  refine equalizer.lift (E.symm a) ((zeroDegreeEquiv_equalize F G K (E.symm a)).2 ?_)
  intro x y
  change sharpEndActOnSource F G x y (E (E.symm a) x) = sharpEndActOnTarget F G x y (E (E.symm a) y)
  rw [E.apply_symm_apply]
  exact h x y

/-- The actual sharp end represents maps from the original diagram tensored
with a sharply marked parameter. -/
def markedSharpEndFamilies :
    (K ⟶ markedSharpDiagramEnd F G) ≃
      (markedScalarDiagram (MarkedSSet.sharp.obj K) F ⟶ G) where
  toFun := markedSharpEndToFamily F G K
  invFun := markedSharpEndFromFamily F G K
  left_inv p := by
    apply equalizer.hom_ext
    unfold markedSharpEndFromFamily
    rw [equalizer.lift_ι]
    let E := zeroDegreeEquiv F G K
    apply E.injective
    rw [E.apply_symm_apply]
    funext x
    unfold markedSharpEndToFamily
    rw [component_ofMarkedComponents]
  right_inv p := by
    apply marked_component_ext
    intro x
    unfold markedSharpEndToFamily
    rw [component_ofMarkedComponents]
    unfold markedSharpEndFromFamily
    rw [equalizer.lift_ι]
    exact congrFun ((zeroDegreeEquiv F G K).apply_symm_apply (fun x ↦ component p x)) x

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
