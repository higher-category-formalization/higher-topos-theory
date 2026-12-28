module

import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero
import all Examples.CompletedStrictCocone
import all Examples.CoherentHypercoverIndex
import all HigherToposTheory.Chapter7.SplitHypercoverResolution
import HigherToposTheory.Chapter7.HypercoverZeroTensorColimit

/-! Two distinct original refinements exercise the displayed source leg and
the actual localized augmentation equation in the public zero-tensor chart. -/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisDegreeZero

open HypercoverFiniteRefinement LocalModelStructure HypercoverIndex
open HypercoverZeroTensor

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local instance] kanQuillenModelCategory

section Readback

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u}) (a : HypercoverIndex.Index (.split J X))
  (f : a.obj.left ⟶ HypercoverZeroTensor.originalCoefficient K.obj)

private def ReadsOriginalComponent : Prop :=
  let A := HypercoverIndex.ObjectClass.split J X
  let t := presheafTensorFst a.obj.left Δ[0] ≫ f
  let z := colimit.ι (zeroDiagram A (HypercoverZeroTensor.originalCoefficient K.obj))
    (op (of.{u} a)) (zeroTensorClass t)
  letI := M
  let Q := (weakEquivalences (Cᵒᵖ ⥤ SSet.{u})).Q
  (liftedZeroTensorSourceIso K).hom (ULift.up z) =
      mapπ₀ (spacesHom (originalComponentLeg K a)).hom (π₀.mk (originalComparisonStagePoint K a f)) ∧
    Q.map (presheafTensorMapLeft a.obj.hom Δ[0]) ≫
      HypercoverZeroTensor.originalZeroComparison M hMcof hMw dM K.obj A z = Q.map t

private theorem readsOriginalComponent : ReadsOriginalComponent M hMcof hMw dM K a f :=
  ⟨publicZeroSourceIso_stage K a f, originalZeroComparison_localized_map M hMcof hMw dM K.obj a _⟩

end Readback

private abbrev Site := Codiscrete Bool
private abbrev J : GrothendieckTopology Site := ⊥
private abbrev X : Site := ⟨false⟩
private abbrev Psh := Siteᵒᵖ ⥤ SSet.{0}

/-- Both distinct refinements of the original interval fixture land in the
public source chart and satisfy the localized augmentation equation. -/
theorem moving_publicDegreeZero (M : ModelCategory Psh)
    (hMcof : letI := M; cofibrations Psh = injectiveCofibrations Siteᵒᵖ SSet.{0})
    (hMw : letI := M; weakEquivalences Psh = localEquivalences J)
    (dM : letI := M; FunctorialFactorizationData (trivialCofibrations Psh) (fibrations Psh))
    (K : KanCat.{0}) :
    ∃ (a b : Index (ObjectClass.split J X)) (r s : a ⟶ b), r ≠ s ∧
      ∀ f : b.obj.left ⟶ HypercoverZeroTensor.originalCoefficient K.obj,
        ReadsOriginalComponent M hMcof hMw dM K a (r.hom.left ≫ f) ∧
        ReadsOriginalComponent M hMcof hMw dM K a (s.hom.left ≫ f) := by
  obtain ⟨r, s, T, h⟩ := HypercoverIndexExample.completedStrictCocone_moves
  let a : Index (ObjectClass.split J X) :=
    ⟨HypercoverIndexExample.source.obj, HypercoverFiniteRefinementExample.Split.id_isSplitHypercover X J⟩
  let b : Index (ObjectClass.split J X) :=
    ⟨HypercoverIndexExample.target.obj, SplitHypercoverResolution.isSplitHypercover_toBase_comp J
      (𝟙 (representableSSet X)) StrictLocalLifting.StrictLocalAcyclic.id⟩
  let r' : a ⟶ b := ObjectProperty.homMk r.hom
  let s' : a ⟶ b := ObjectProperty.homMk s.hom
  have hrs : r' ≠ s' := fun e => h (congrArg (fun k : a ⟶ b =>
    exInfinity.map (k.hom.left.app T) ≫
      (HoyoisTestSpaceNaturality.completedStrictCocone b.obj.left).ι.app T) e)
  exact ⟨a, b, r', s', hrs, fun f =>
    ⟨readsOriginalComponent M hMcof hMw dM K a (r'.hom.left ≫ f),
      readsOriginalComponent M hMcof hMw dM K a (s'.hom.left ≫ f)⟩⟩

end

end HigherToposTheory.HoyoisDegreeZero
