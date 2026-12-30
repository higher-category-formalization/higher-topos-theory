module

public import HigherToposTheory.Chapter5.SmallLeftKanAdjoint

import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import HigherToposTheory.Chapter4.FiberwiseKanExtensionCriterion
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.SmallLeftKanAdjoint

/-!
# Adjunction from an actual left extension of the universal evaluation

The chosen evaluation extension is a single diagram valued in the entire
diagram functor category. Transpose it and use the actual Kan extension
family to identify its target with the adjoint to precomposition.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open LeftKanExtension PointwiseKanExtension

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- A single extension of the universal evaluation whose evaluations are
left Kan transposes to the actual adjoint to restriction. -/
theorem isQuasicategoryLeftAdjoint_of_universalEvaluation_pointwiseLeftKan
    {A B : SSet.{u + 1}} (q : A ⟶ B) :
    let D := functorSimplicialSet A spaces.{u}
    let W := functorSimplicialSet D spaces.{u}
    let b : A ⟶ W := curry ((β_ D A).hom ≫ uncurry (𝟙 D))
    ∀ H : LeftExtensionCylinder q ⟶ W,
      LeftExtensionCylinder.sourceIn q ≫ H = b →
      (∀ d : D _⦋0⦌, IsLeftKanExtensionAlong (H ≫ evalAtVertex d spaces.{u})) →
      let f : D ⟶ functorSimplicialSet B spaces.{u} :=
        curry ((β_ B D).hom ≫ uncurry (LeftExtensionCylinder.targetIn q ≫ H))
      IsQuasicategoryLeftAdjoint f ((pre q).app spaces.{u}) := by
  intro D W b H hSource hH f
  let : W.Quasicategory := functorSimplicialSet_quasicategory _ _
  let L := LeftExtensionCylinder q
  let Q := quasicategoryReplacement.obj L
  let k := quasicategoryReplacementUnit.app L
  have hi : innerAnodyneExtensions k := innerAnodyneExtensions_quasicategoryReplacementUnit L
  let : Q.Quasicategory := inferInstance
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  let sq : CommSq (LeftExtensionCylinder.projection q) k
      (terminal.from (Δ[1] : SSet.{u + 1})) (terminal.from Q) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty k (terminal.from (Δ[1] : SSet.{u + 1})) := hi _ (mem_innerFibrations _)
  let p := sq.lift
  have hp : k ≫ p = LeftExtensionCylinder.projection q := sq.fac_left
  let sw : CommSq H k (terminal.from W) (terminal.from Q) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty k (terminal.from W) := hi _ (mem_innerFibrations _)
  let G := sw.lift
  have hG : k ≫ G = H := sw.fac_left
  let t : D ⟶ (ihom Q).obj spaces.{u} := transposeFamily G
  have hPoint (d : D _⦋0⦌) : IsLeftKanFromZeroFiber p
      ((functionSpaceVertexEquiv Q spaces.{u}).symm (t.app (op ⦋0⦌) d)) := by
    rw [← transposeFamily_apply t d, transposeFamily_twice]
    apply (isLeftKanExtensionAlong_iff_onPresentation p k hi.categoricalEquivalence hp _ ?_).1 (hH d)
    rw [← Category.assoc, hG]
  let l : D ⟶ zeroFiberLeftKanDiagrams p spaces.{u} := Subcomplex.lift t (by
    apply range_le_fullSubcategory_of_vertices
    intro d
    exact hPoint d)
  have hFamily : l ≫ cylinderFamily p spaces.{u} k = transposeFamily H := by
    let F := fullSubcategory _ (zeroFiberLeftKanObjects p spaces.{u})
    change l ≫ F.ι ≫ (pre k).app spaces.{u} = _
    rw [← Category.assoc, show l ≫ F.ι = t from Subcomplex.lift_ι _ _, ← transposeFamily_pre, hG]
  have hRestrict : l ≫ diagramRestriction p spaces.{u} k = 𝟙 D := by
    rw [diagramRestriction, ← Category.assoc, hFamily, ← transposeFamily_pre, hSource]
    exact transposeFamily_twice (𝟙 D)
  have hAdj := leftKanExtension_isLeftAdjoint hi hp l hRestrict
  rwa [hFamily, ← transposeFamily_pre] at hAdj

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- For small shapes, a left Kan extension of the literal universal
evaluation transposes to a left adjoint to restriction along its original
shape map. The adjoint is the transpose of the supplied target diagram. -/
theorem isQuasicategoryLeftAdjoint_of_universalEvaluation_leftKanExtension
    {A B : SSet.{u + 1}} [FunctorToTypes.Small.{u} A] [FunctorToTypes.Small.{u} B]
    (q : A ⟶ B) :
    let D := functorSimplicialSet A spaces.{u}
    let W := functorSimplicialSet D spaces.{u}
    let b : A ⟶ W := curry ((β_ D A).hom ≫ uncurry (𝟙 D))
    ∀ H : LeftExtensionCylinder q ⟶ W,
      letI : W.Quasicategory := functorSimplicialSet_quasicategory _ _
      LeftExtensionCylinder.sourceIn q ≫ H = b → IsLeftKanExtensionAlong H →
      let f : D ⟶ functorSimplicialSet B spaces.{u} :=
        curry ((β_ B D).hom ≫ uncurry (LeftExtensionCylinder.targetIn q ≫ H))
      IsQuasicategoryLeftAdjoint f ((pre q).app spaces.{u}) := by
  intro D W b H hSource hH f
  let : W.Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨Q, hQ, hSmall, p, k, hi, hk⟩ := SmallLeftKanAdjoint.exists_small_kanShape.{u + 1, u} q
  let : Q.Quasicategory := hQ
  let : FunctorToTypes.Small.{u} Q := hSmall
  let : Mono k := (monomorphisms.iff _).1
    ((SSet.innerAnodyneExtensions_le.trans anodyneExtensions_le_monomorphisms) _ hi)
  obtain ⟨G, hG, hKan⟩ := hH.exists_factorization_diagram p k hi.categoricalEquivalence hk
  apply isQuasicategoryLeftAdjoint_of_universalEvaluation_pointwiseLeftKan q H hSource
  intro d
  refine ⟨⟨Q, hQ, p, k, hi.categoricalEquivalence, hk, G ≫ evalAtVertex d spaces.{u}, ?_, ?_⟩⟩
  · rw [← Category.assoc, hG]
  · intro x
    let e := zeroFiberCommaIso p x
    let hSmallLink := PointwiseKanExtension.small_commaLink.{u, u + 1} (zeroVertices p) x
    let M := relativeLink (zeroFiberInclusion p) (SSet.yonedaEquiv.symm x)
    let hM : FunctorToTypes.Small.{u} M :=
      fun n ↦ by
        let : Small.{u} ((PointwiseKanExtension.commaLink (zeroVertices p) x).obj n) := hSmallLink n
        exact small_of_injective (f := e.hom.app n) ((mono_iff_injective _).1 inferInstance)
    have ht := (@isColimitDiagram_functorSpaces_iff M D hM (zeroFiberCone p G x)).1 (hKan x) d
    simpa only [zeroFiberCone, Category.assoc] using ht

end HigherToposTheory
