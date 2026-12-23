module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatSquare
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatSquare
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalSimplicialNerve
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D)

private theorem relativeExtendedFatLabelMap_id_mk {A : SmallSimplicialCategory.{u}} (a : A ⟶ D) :
    relativeExtendedFatLabelMap F (𝟙 (Over.mk a)) = 𝟙 (relativeExtendedFatBar a F) := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  let T := relativeTotalFreshMixedMarkedNerve F x
  let Φ := relativeFatEvaluationComparison F x a
  let m := relativeExtendedFatLabelMap F (𝟙 (Over.mk a))
  have h : E.map m ≫ Φ = Φ ≫ T.map (𝟙 (Over.mk a)) :=
    relativeFatEvaluationComparison_naturality F x (𝟙 (Over.mk a))
  change E.map m = E.map (𝟙 (relativeExtendedFatBar a F))
  apply (cancel_mono Φ).1
  exact h.trans ((congrArg (Φ ≫ ·) (T.map_id _)).trans
    ((Category.comp_id Φ).trans ((Category.id_comp Φ).symm.trans
      (congrArg (· ≫ Φ) (E.map_id _).symm))))

private theorem comparison_comp {C : Type*} [Category* C] {A B D A' B' D' : C}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} [Mono d]
    {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ D}
    {f' : A' ⟶ B'} {g' : B' ⟶ D'} {h' : A' ⟶ D'}
    (hh : h' = f' ≫ g') (hf : f ≫ b = a ≫ f') (hg : g ≫ d = b ≫ g') (hj : h ≫ d = a ≫ h') :
    h = f ≫ g := by
  apply (cancel_mono d).1
  calc
    h ≫ d = a ≫ h' := hj
    _ = (a ≫ f') ≫ g' := (congrArg (a ≫ ·) hh).trans (Category.assoc _ _ _).symm
    _ = f ≫ (b ≫ g') := (congrArg (· ≫ g') hf.symm).trans (Category.assoc _ _ _)
    _ = (f ≫ g) ≫ d := (congrArg (f ≫ ·) hg.symm).trans (Category.assoc _ _ _).symm

private theorem relativeExtendedFatLabelMap_comp_mk {A B C : SmallSimplicialCategory.{u}}
    {a : A ⟶ D} {b : B ⟶ D} {c : C ⟶ D} (f : Over.mk a ⟶ Over.mk b) (g : Over.mk b ⟶ Over.mk c) :
    relativeExtendedFatLabelMap F (f ≫ g) =
      relativeExtendedFatLabelMap F f ≫ relativeExtendedFatLabelMap F g := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  let T := relativeTotalFreshMixedMarkedNerve F x
  let u := relativeExtendedFatLabelMap F f
  let v := relativeExtendedFatLabelMap F g
  let h := relativeExtendedFatLabelMap F (f ≫ g)
  have hu := relativeFatEvaluationComparison_naturality F x f
  have hv := relativeFatEvaluationComparison_naturality F x g
  have hh := relativeFatEvaluationComparison_naturality F x (f ≫ g)
  change E.map h = E.map (u ≫ v)
  exact (comparison_comp (T.map_comp f g) hu hv hh).trans (E.map_comp u v).symm

private theorem relativeExtendedFatLabelMap_id (A : Over D) :
    relativeExtendedFatLabelMap F (𝟙 A) = 𝟙 (relativeExtendedFatBar A.hom F) := by
  let P (X : Over D) : Prop :=
    relativeExtendedFatLabelMap F (𝟙 X) = 𝟙 (relativeExtendedFatBar X.hom F)
  have h₀ : P (Over.mk A.hom) := relativeExtendedFatLabelMap_id_mk F A.hom
  exact (overPointEta A) ▸ h₀

private theorem relativeExtendedFatLabelMap_comp {A B C : Over D} (f : A ⟶ B) (g : B ⟶ C) :
    relativeExtendedFatLabelMap F (f ≫ g) =
      relativeExtendedFatLabelMap F f ≫ relativeExtendedFatLabelMap F g := by
  let P (X Y Z : Over D) : Prop := ∀ (f : X ⟶ Y) (g : Y ⟶ Z),
    relativeExtendedFatLabelMap F (f ≫ g) =
      relativeExtendedFatLabelMap F f ≫ relativeExtendedFatLabelMap F g
  have h₀ : P (Over.mk A.hom) (Over.mk B.hom) (Over.mk C.hom) :=
    fun u v ↦ relativeExtendedFatLabelMap_comp_mk F u v
  have pA := overPointEta A
  have pB := overPointEta B
  have pC := overPointEta C
  have h₁ : P A B C := pA ▸ pB ▸ pC ▸ h₀
  exact h₁ f g

/-- The relative original marked fat resolutions form a strict diagram
on the original coherent labels with their actual adjoint relabels. -/
def relativeExtendedFatLabelDiagram : Over D ⥤ MarkedSimplicialPresheafDiagram D where
  obj A := relativeExtendedFatBar A.hom F
  map := relativeExtendedFatLabelMap F
  map_id := relativeExtendedFatLabelMap_id F
  map_comp f g := relativeExtendedFatLabelMap_comp F f g

private def relativeExtendedFatLabelEvaluationIsoAt (x : D) (A : Over D) :
    (relativeExtendedFatLabelDiagram F ⋙ evaluate x).obj A ≅ (relativeTotalFreshMixedMarkedNerve F x).obj A := by
  let P (X : Over D) :=
    (relativeExtendedFatLabelDiagram F ⋙ evaluate x).obj X ≅ (relativeTotalFreshMixedMarkedNerve F x).obj X
  have h : P (Over.mk A.hom) := asIso (relativeFatEvaluationComparison F x A.hom)
  exact (overPointEta A) ▸ h

private theorem relativeExtendedFatLabelEvaluationIsoAt_mk (x : D) {A : SmallSimplicialCategory.{u}} (a : A ⟶ D) :
    (relativeExtendedFatLabelEvaluationIsoAt F x (Over.mk a)).hom = relativeFatEvaluationComparison F x a :=
  rfl

private theorem relativeExtendedFatLabelEvaluationIsoAt_natural (x : D) {A B : Over D} (f : A ⟶ B) :
    (relativeExtendedFatLabelDiagram F ⋙ evaluate x).map f ≫ (relativeExtendedFatLabelEvaluationIsoAt F x B).hom =
      (relativeExtendedFatLabelEvaluationIsoAt F x A).hom ≫ (relativeTotalFreshMixedMarkedNerve F x).map f := by
  let P (A B : Over D) : Prop := ∀ f : A ⟶ B,
    (relativeExtendedFatLabelDiagram F ⋙ evaluate x).map f ≫ (relativeExtendedFatLabelEvaluationIsoAt F x B).hom =
      (relativeExtendedFatLabelEvaluationIsoAt F x A).hom ≫ (relativeTotalFreshMixedMarkedNerve F x).map f
  have h₀ : P (Over.mk A.hom) (Over.mk B.hom) := by
    intro g
    change (evaluate x).map (relativeExtendedFatLabelMap F g) ≫
        (relativeExtendedFatLabelEvaluationIsoAt F x (Over.mk B.hom)).hom =
      (relativeExtendedFatLabelEvaluationIsoAt F x (Over.mk A.hom)).hom ≫
        (relativeTotalFreshMixedMarkedNerve F x).map g
    rw [relativeExtendedFatLabelEvaluationIsoAt_mk, relativeExtendedFatLabelEvaluationIsoAt_mk]
    exact relativeFatEvaluationComparison_naturality F x g
  have h' : P A B := (overPointEta A) ▸ (overPointEta B) ▸ h₀
  exact h' f

/-- Evaluation of the strict original extended fat diagram gives the
actual fresh relative mixed marked nerve functor on the label slice. -/
def relativeExtendedFatLabelEvaluationIso (x : D) :
    relativeExtendedFatLabelDiagram F ⋙ evaluate x ≅ relativeTotalFreshMixedMarkedNerve F x :=
  NatIso.ofComponents (relativeExtendedFatLabelEvaluationIsoAt F x)
    (fun f ↦ relativeExtendedFatLabelEvaluationIsoAt_natural F x f)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
