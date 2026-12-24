module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.SlicePresentability

import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import all HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.CompactSubobjectStability.SliceLiftCofinality
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Small-colimit closure, local smallness, and presentability of `Fun^L(C, D)`

Formalization of [HTT Proposition 5.5.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=486)
(April 9, 2017, printed p. 468):

> *Let `C` and `D` be presentable ∞-categories. The ∞-category `Fun^L(C, D)` is presentable.*

## Main results

All declarations are scoped under `HigherToposTheory.ColimitPreservingFunctorPresentability`:

1. **Definition and functoriality**: `colimitPreservingFunctors C D` defines the full subcategory
   `Fun^L(C, D) ⊆ Fun(C, D)` spanned by functors preserving all `u`-small colimits, together with
   its repleteness (`colimitPreservingProperty_isClosedUnderIsomorphisms`), quasicategory structure
   (`colimitPreservingFunctors_quasicategory`), pre- and post-composition (`precomp`, `postcomp`),
   and invariance under categorical equivalences (`categoricalEquivalences_precomp`,
   `categoricalEquivalences_postcomp`).
2. **Small-colimit stability and existence (HTT Prop. 5.1.2.2 & Lemma 5.5.2.3)**: whenever `D`
   admits `u`-small colimits, `Fun(C, D)` admits `u`-small colimits computed pointwise
   (`admitsSmallColimits_functorCategory`, `isColimitDiagram_functorCategory_iff`), and
   `Fun^L(C, D) ⊆ Fun(C, D)` is stable under all `u`-small colimits
   (`preservesSmallColimits_colimitConeApex`, `isStableUnderSmallColimits_colimitPreservingProperty`).
   Consequently, `Fun^L(C, D)` admits all `u`-small colimits (`admitsSmallColimits_colimitPreservingFunctors`),
   its inclusion into `Fun(C, D)` preserves all `u`-small colimits
   (`preservesSmallColimits_colimitPreservingFunctors_ι`), and colimits in `Fun^L(C, D)` are
   detected pointwise (`isColimitDiagram_colimitPreservingFunctors_iff`).
3. **Compact-generator Kan extension, full faithfulness, and local smallness**: for any
   `κ`-accessible quasicategory `C` witnessed by a small generating compact subcategory `f : B ⟶ C`,
   every `κ`-continuous functor (in particular every `F ∈ Fun^L(C, D)`) is a pointwise left Kan
   extension of its restriction to the vertex image of `f`
   (`isPointwiseLeftKan_of_isSmallKappaContinuous`, `isPointwiseLeftKan_of_preservesSmallColimits`),
   restriction `Fun^L(C, D) ⟶ Fun(B, D)` is fully faithful
   (`isFullyFaithful_restrictToCompactGenerators`), and `Fun^L(C, D)` is unconditionally locally
   `u`-small whenever `C` is accessible and `D` is locally `u`-small
   (`isLocallySmallQuasicategory_colimitPreservingFunctors`).
4. **Presentability**: `isPresentableQuasicategory_colimitPreservingFunctors_of_accessible`
   assembles presentability from the unconditional local-smallness and small-colimit theorems
   together with an accessibility witness (pending HTT Propositions 5.4.4.3, 5.4.6.6, 5.4.7.10,
   5.5.1.9, and 5.3.5.10 for general `C, D`). In the presheaf-over-a-point case `C = P(Δ[0]) ≃ S`,
   evaluation at the representable point induces a categorical equivalence `Fun^L(P(Δ[0]), D) ≃ D`
   (`categoricalEquivalences_evalAtRepresentablePoint`) and hence **unconditional** presentability
   of `Fun^L(P(Δ[0]), D)` for every presentable `D`
   (`isPresentableQuasicategory_colimitPreservingFunctors_presheavesPoint`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.ColimitPreservingFunctorPresentability

noncomputable section

/-! ### Section 1: The full subcategory `Fun^L(C, D)` -/

/-- The object predicate on `Fun(C, D)` selecting functors that preserve all `u`-small colimits. -/
@[expose] def colimitPreservingProperty (C D : SSet.{v}) :
    ObjectProperty ((ihom C).obj D).HomotopyCategory :=
  fun x ↦ PresheafAmbient.PreservesSmallColimits.{u, v}
    ((functionSpaceVertexEquiv C D).symm (SSet.HomotopyCategory.objEquiv x))

/-- The full subcategory `Fun^L(C, D) ⊆ Fun(C, D)` spanned by functors preserving all `u`-small
colimits. -/
@[expose] def colimitPreservingFunctors (C D : SSet.{v}) : ((ihom C).obj D).Subcomplex :=
  fullSubcategory ((ihom C).obj D) (colimitPreservingProperty.{u, v} C D)

/-- A vertex of `Fun(C, D)` lies in `Fun^L(C, D)` iff its corresponding functor preserves all
`u`-small colimits. -/
theorem mem_colimitPreservingFunctors_zero {C D : SSet.{v}} (x : ((ihom C).obj D) _⦋0⦌) :
    x ∈ (colimitPreservingFunctors.{u, v} C D).obj (op ⦋0⦌) ↔
      PresheafAmbient.PreservesSmallColimits.{u, v} ((functionSpaceVertexEquiv C D).symm x) := by
  unfold colimitPreservingFunctors colimitPreservingProperty
  rw [mem_fullSubcategory_obj_zero]
  rfl

/-- `Fun^L(C, D)` is a quasicategory whenever `D` is a quasicategory. -/
theorem colimitPreservingFunctors_quasicategory (C D : SSet.{v}) [D.Quasicategory] :
    (colimitPreservingFunctors.{u, v} C D : SSet.{v}).Quasicategory := by
  let : ((ihom C).obj D).Quasicategory := quasicategory_ihom C D
  exact quasicategory_fullSubcategory _

/-- Preserving `u`-small colimits is invariant under homotopy of functors, so
`colimitPreservingProperty C D` is replete in `h(Fun(C, D))`. -/
theorem colimitPreservingProperty_isClosedUnderIsomorphisms (C D : SSet.{v})
    [C.Quasicategory] [D.Quasicategory] :
    (colimitPreservingProperty.{u, v} C D).IsClosedUnderIsomorphisms := by
  let : ((ihom C).obj D).Quasicategory := quasicategory_ihom C D
  constructor
  intro X Y e hX
  induction X using SSet.HomotopyCategory.rec with
  | mk x =>
    induction Y using SSet.HomotopyCategory.rec with
    | mk y =>
      have hHom : AreHomotopic
          ((functionSpaceVertexEquiv C D).symm x) ((functionSpaceVertexEquiv C D).symm y) := by
        rw [areHomotopic_iff_functionSpaceIsoClass_eq]
        apply Quotient.sound
        change Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv C D ((functionSpaceVertexEquiv C D).symm x)) ≅
          HomotopyCategory.mk (functionSpaceVertexEquiv C D ((functionSpaceVertexEquiv C D).symm y)))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact ⟨e⟩
      have hIff := preservesSmallColimits_iff_of_homotopic_equivalences.{u, v}
        (SSet.categoricalEquivalences.id_mem C) (SSet.categoricalEquivalences.id_mem D)
        (by simpa only [Category.id_comp, Category.comp_id] using hHom.symm)
      exact (hIff.1 hX : PresheafAmbient.PreservesSmallColimits.{u, v} _)

/-- When the domain is `PresheafAmbient.presheaves A`, `colimitPreservingFunctors` agrees
with `PresheafAmbient.colimitPreservingFunctors`. -/
theorem colimitPreservingFunctors_presheaves_eq (A : SSet.{u}) (D : SSet.{max (u + 1) w}) :
    colimitPreservingFunctors.{u, max (u + 1) w} (PresheafAmbient.presheaves.{u, w} A) D =
      PresheafAmbient.colimitPreservingFunctors.{u, w} A D := by
  unfold colimitPreservingFunctors colimitPreservingProperty PresheafAmbient.colimitPreservingFunctors
  rfl

/-! ### Section 2: Functoriality and categorical-equivalence invariance -/

/-- Every categorical equivalence preserves all `u`-small colimits. -/
theorem preservesSmallColimits_of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e) :
    PresheafAmbient.PreservesSmallColimits.{u, v} e :=
  fun _ hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences he _).2 hq

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition along a `u`-small-colimit-preserving functor `f : C ⟶ C'` induces a map
`Fun^L(C', D) ⟶ Fun^L(C, D)`. -/
@[expose] def precomp {C C' D : SSet.{v}} (f : C ⟶ C')
    (hf : PresheafAmbient.PreservesSmallColimits.{u, v} f) :
    (colimitPreservingFunctors.{u, v} C' D : SSet.{v}) ⟶
      (colimitPreservingFunctors.{u, v} C D : SSet.{v}) :=
  Subcomplex.lift ((colimitPreservingFunctors.{u, v} C' D).ι ≫ (pre f).app D) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change PresheafAmbient.PreservesSmallColimits.{u, v}
      ((functionSpaceVertexEquiv C D).symm (((pre f).app D).app (op ⦋0⦌) x.val))
    have hx : PresheafAmbient.PreservesSmallColimits.{u, v}
        ((functionSpaceVertexEquiv C' D).symm x.val) :=
      (mem_colimitPreservingFunctors_zero x.val).1 x.property
    have hEq : (functionSpaceVertexEquiv C D).symm (((pre f).app D).app (op ⦋0⦌) x.val) =
        f ≫ (functionSpaceVertexEquiv C' D).symm x.val := by
      have h := functionSpaceVertexEquiv_pre f ((functionSpaceVertexEquiv C' D).symm x.val)
      rw [Equiv.apply_symm_apply] at h
      rw [h, Equiv.symm_apply_apply]
    rw [hEq]
    intro K _ q hq
    rw [← Category.assoc]
    exact hx (q ≫ f) (hf q hq))

@[simp, reassoc]
theorem precomp_ι {C C' D : SSet.{v}} (f : C ⟶ C')
    (hf : PresheafAmbient.PreservesSmallColimits.{u, v} f) :
    precomp.{u, v} f hf ≫ (colimitPreservingFunctors.{u, v} C D).ι =
      (colimitPreservingFunctors.{u, v} C' D).ι ≫ (pre f).app D :=
  Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition along a `u`-small-colimit-preserving functor `g : D ⟶ D'` induces a map
`Fun^L(C, D) ⟶ Fun^L(C, D')`. -/
@[expose] def postcomp {C D D' : SSet.{v}} (g : D ⟶ D')
    (hg : PresheafAmbient.PreservesSmallColimits.{u, v} g) :
    (colimitPreservingFunctors.{u, v} C D : SSet.{v}) ⟶
      (colimitPreservingFunctors.{u, v} C D' : SSet.{v}) :=
  Subcomplex.lift ((colimitPreservingFunctors.{u, v} C D).ι ≫ (ihom C).map g) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change PresheafAmbient.PreservesSmallColimits.{u, v}
      ((functionSpaceVertexEquiv C D').symm (((ihom C).map g).app (op ⦋0⦌) x.val))
    have hx : PresheafAmbient.PreservesSmallColimits.{u, v}
        ((functionSpaceVertexEquiv C D).symm x.val) :=
      (mem_colimitPreservingFunctors_zero x.val).1 x.property
    have hEq : (functionSpaceVertexEquiv C D').symm (((ihom C).map g).app (op ⦋0⦌) x.val) =
        (functionSpaceVertexEquiv C D).symm x.val ≫ g := by
      have h1 : (((ihom C).map g).app (op ⦋0⦌) x.val) =
          functionSpaceVertexEquiv C D' ((functionSpaceVertexEquiv C D).symm x.val ≫ g) := by
        apply SSet.yonedaEquiv.symm.injective
        have hcomp : SSet.yonedaEquiv.symm (((ihom C).map g).app (op ⦋0⦌) x.val) =
            SSet.yonedaEquiv.symm x.val ≫ (ihom C).map g := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hcomp]
        apply uncurry_injective
        rw [uncurry_natural_right]
        have hSymm : ∀ {Y : SSet.{v}} (k : C ⟶ Y),
            uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv C Y k)) =
              CartesianMonoidalCategory.fst C (Δ[0] : SSet.{v}) ≫ k := by
          intro Y k
          let e0 := CartesianMonoidalCategory.isTerminalTensorUnit.{v}.uniqueUpToIso
            stdSimplex.isTerminalObj₀.{v}
          have hdef : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv C Y k) =
              e0.inv ≫ curry' k := by
            change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e0.inv ≫ curry' k ≫ 𝟙 _)) = _
            rw [Equiv.symm_apply_apply, Category.comp_id]
          rw [hdef, uncurry_natural_left, curry', uncurry_curry]
          change C ◁ e0.inv ≫ CartesianMonoidalCategory.fst C (𝟙_ SSet.{v}) ≫ k = _
          rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
        rw [hSymm, ← Category.assoc, ← hSymm, Equiv.apply_symm_apply]
      rw [h1, Equiv.symm_apply_apply]
    rw [hEq]
    intro K _ q hq
    rw [← Category.assoc]
    exact hg (q ≫ (functionSpaceVertexEquiv C D).symm x.val) (hx q hq))

@[simp, reassoc]
theorem postcomp_ι {C D D' : SSet.{v}} (g : D ⟶ D')
    (hg : PresheafAmbient.PreservesSmallColimits.{u, v} g) :
    postcomp.{u, v} g hg ≫ (colimitPreservingFunctors.{u, v} C D').ι =
      (colimitPreservingFunctors.{u, v} C D).ι ≫ (ihom C).map g :=
  Subcomplex.lift_ι _ _

private theorem isFullyFaithful_of_categoricalEquivalences_local {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} (hf : SSet.categoricalEquivalences f) :
    SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf)).1

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition along a categorical equivalence `e : C ⟶ C'` induces a categorical
equivalence `Fun^L(C', D) ⟶ Fun^L(C, D)`. -/
theorem categoricalEquivalences_precomp {C C' D : SSet.{v}}
    [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    {e : C ⟶ C'} (he : SSet.categoricalEquivalences e) :
    SSet.categoricalEquivalences
      (precomp.{u, v} (D := D) e (preservesSmallColimits_of_categoricalEquivalences he)) := by
  let : ((ihom C).obj D).Quasicategory := quasicategory_ihom C D
  let : ((ihom C').obj D).Quasicategory := quasicategory_ihom C' D
  let : (colimitPreservingFunctors.{u, v} C D : SSet.{v}).Quasicategory :=
    colimitPreservingFunctors_quasicategory C D
  let : (colimitPreservingFunctors.{u, v} C' D : SSet.{v}).Quasicategory :=
    colimitPreservingFunctors_quasicategory C' D
  let F := precomp.{u, v} (D := D) e (preservesSmallColimits_of_categoricalEquivalences he)
  have hPreEquiv : SSet.categoricalEquivalences ((pre e).app D) :=
    (SSet.categoricalEquivalences_iff_pre e).1 he D
  have hFF : SimplicialMap.IsFullyFaithful F :=
    isFullyFaithful_restrict_fullSubcategories
      (isFullyFaithful_of_categoricalEquivalences_local hPreEquiv) (precomp_ι e _)
  have hEss : (SSet.mapHomotopyCategory F).EssSurj := by
    have hPreEss := ((SimplicialMap.isGeometricEquivalence_iff ((pre e).app D)).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hPreEquiv)).2
    refine ⟨fun Y ↦ ?_⟩
    induction Y using SSet.HomotopyCategory.rec with
    | mk y =>
      obtain ⟨X, ⟨iso⟩⟩ := hPreEss.mem_essImage (HomotopyCategory.mk y.val)
      induction X using SSet.HomotopyCategory.rec with
      | mk x =>
        have hHom : AreHomotopic
            (e ≫ (functionSpaceVertexEquiv C' D).symm x)
            ((functionSpaceVertexEquiv C D).symm y.val ≫ 𝟙 D) := by
          rw [Category.comp_id, areHomotopic_iff_functionSpaceIsoClass_eq]
          apply Quotient.sound
          have hx : (((pre e).app D).app (op ⦋0⦌) x) =
              functionSpaceVertexEquiv C D (e ≫ (functionSpaceVertexEquiv C' D).symm x) := by
            have h := functionSpaceVertexEquiv_pre e ((functionSpaceVertexEquiv C' D).symm x)
            rw [Equiv.apply_symm_apply] at h
            exact h
          change Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv C D (e ≫ (functionSpaceVertexEquiv C' D).symm x)) ≅
            HomotopyCategory.mk (functionSpaceVertexEquiv C D ((functionSpaceVertexEquiv C D).symm y.val)))
          rw [← hx, Equiv.apply_symm_apply]
          exact ⟨iso⟩
        have hxMem : x ∈ (colimitPreservingFunctors.{u, v} C' D).obj (op ⦋0⦌) := by
          rw [mem_colimitPreservingFunctors_zero]
          exact (preservesSmallColimits_iff_of_homotopic_equivalences.{u, v}
            he (SSet.categoricalEquivalences.id_mem D) hHom).1
            ((mem_colimitPreservingFunctors_zero y.val).1 y.property)
        let x' : (colimitPreservingFunctors.{u, v} C' D : SSet.{v}) _⦋0⦌ := ⟨x, hxMem⟩
        obtain ⟨hιFF⟩ := (isFullyFaithful_fullSubcategory_ι (colimitPreservingProperty.{u, v} C D)).ordinary
        refine ⟨HomotopyCategory.mk x', ⟨hιFF.preimageIso ?_⟩⟩
        change HomotopyCategory.mk ((F ≫ (colimitPreservingFunctors.{u, v} C D).ι).app (op ⦋0⦌) x') ≅
          HomotopyCategory.mk y.val
        rw [precomp_ι]
        exact iso
  exact SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    ((SimplicialMap.isGeometricEquivalence_iff F).2 ⟨hFF, hEss⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition along a categorical equivalence `e : D ⟶ D'` induces a categorical
equivalence `Fun^L(C, D) ⟶ Fun^L(C, D')`. -/
theorem categoricalEquivalences_postcomp {C D D' : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] [D'.Quasicategory]
    {e : D ⟶ D'} (he : SSet.categoricalEquivalences e) :
    SSet.categoricalEquivalences
      (postcomp.{u, v} (C := C) e (preservesSmallColimits_of_categoricalEquivalences he)) := by
  let : ((ihom C).obj D).Quasicategory := quasicategory_ihom C D
  let : ((ihom C).obj D').Quasicategory := quasicategory_ihom C D'
  let : (colimitPreservingFunctors.{u, v} C D : SSet.{v}).Quasicategory :=
    colimitPreservingFunctors_quasicategory C D
  let : (colimitPreservingFunctors.{u, v} C D' : SSet.{v}).Quasicategory :=
    colimitPreservingFunctors_quasicategory C D'
  let F := postcomp.{u, v} (C := C) e (preservesSmallColimits_of_categoricalEquivalences he)
  have hPostEquiv : SSet.categoricalEquivalences ((ihom C).map e) :=
    SSet.categoricalEquivalences.ihom_map he C
  have hFF : SimplicialMap.IsFullyFaithful F :=
    isFullyFaithful_restrict_fullSubcategories
      (isFullyFaithful_of_categoricalEquivalences_local hPostEquiv) (postcomp_ι e _)
  have hEss : (SSet.mapHomotopyCategory F).EssSurj := by
    have hPostEss := ((SimplicialMap.isGeometricEquivalence_iff ((ihom C).map e)).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hPostEquiv)).2
    refine ⟨fun Y ↦ ?_⟩
    induction Y using SSet.HomotopyCategory.rec with
    | mk y =>
      obtain ⟨X, ⟨iso⟩⟩ := hPostEss.mem_essImage (HomotopyCategory.mk y.val)
      induction X using SSet.HomotopyCategory.rec with
      | mk x =>
        have hPostVert : ((ihom C).map e).app (op ⦋0⦌) x =
            functionSpaceVertexEquiv C D' ((functionSpaceVertexEquiv C D).symm x ≫ e) := by
          apply SSet.yonedaEquiv.symm.injective
          have hcomp : SSet.yonedaEquiv.symm (((ihom C).map e).app (op ⦋0⦌) x) =
              SSet.yonedaEquiv.symm x ≫ (ihom C).map e := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rw [hcomp]
          apply uncurry_injective
          rw [uncurry_natural_right]
          have hSymm : ∀ {Y : SSet.{v}} (k : C ⟶ Y),
              uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv C Y k)) =
                CartesianMonoidalCategory.fst C (Δ[0] : SSet.{v}) ≫ k := by
            intro Y k
            let e0 := CartesianMonoidalCategory.isTerminalTensorUnit.{v}.uniqueUpToIso
              stdSimplex.isTerminalObj₀.{v}
            have hdef : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv C Y k) =
                e0.inv ≫ curry' k := by
              change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e0.inv ≫ curry' k ≫ 𝟙 _)) = _
              rw [Equiv.symm_apply_apply, Category.comp_id]
            rw [hdef, uncurry_natural_left, curry', uncurry_curry]
            change C ◁ e0.inv ≫ CartesianMonoidalCategory.fst C (𝟙_ SSet.{v}) ≫ k = _
            rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
          rw [hSymm, ← Category.assoc, ← hSymm, Equiv.apply_symm_apply]
        have hHom : AreHomotopic
            (𝟙 C ≫ (functionSpaceVertexEquiv C D').symm y.val)
            ((functionSpaceVertexEquiv C D).symm x ≫ e) := by
          rw [Category.id_comp, areHomotopic_iff_functionSpaceIsoClass_eq]
          apply Quotient.sound
          change Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv C D' ((functionSpaceVertexEquiv C D').symm y.val)) ≅
            HomotopyCategory.mk (functionSpaceVertexEquiv C D' ((functionSpaceVertexEquiv C D).symm x ≫ e)))
          rw [Equiv.apply_symm_apply, ← hPostVert]
          exact ⟨iso.symm⟩
        have hxMem : x ∈ (colimitPreservingFunctors.{u, v} C D).obj (op ⦋0⦌) := by
          rw [mem_colimitPreservingFunctors_zero]
          exact (preservesSmallColimits_iff_of_homotopic_equivalences.{u, v}
            (SSet.categoricalEquivalences.id_mem C) he hHom).2
            ((mem_colimitPreservingFunctors_zero y.val).1 y.property)
        let x' : (colimitPreservingFunctors.{u, v} C D : SSet.{v}) _⦋0⦌ := ⟨x, hxMem⟩
        obtain ⟨hιFF⟩ := (isFullyFaithful_fullSubcategory_ι (colimitPreservingProperty.{u, v} C D')).ordinary
        refine ⟨HomotopyCategory.mk x', ⟨hιFF.preimageIso ?_⟩⟩
        change HomotopyCategory.mk ((F ≫ (colimitPreservingFunctors.{u, v} C D').ι).app (op ⦋0⦌) x') ≅
          HomotopyCategory.mk y.val
        rw [postcomp_ι]
        exact iso
  exact SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    ((SimplicialMap.isGeometricEquivalence_iff F).2 ⟨hFF, hEss⟩)

/-! ### Section 3: Small-colimit stability of `Fun^L(C, D) ⊆ Fun(C, D)` (HTT Prop. 5.5.3.8, part 1) -/

/-- **HTT Proposition 5.1.2.2 (existence for functor categories).** If `D` admits all `u`-small
colimits, then so does `Fun(C, D)` for any simplicial set `C`. -/
theorem admitsSmallColimits_functorCategory (C : SSet.{v}) {D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} ((ihom C).obj D) :=
  fun {_} _ d ↦ exists_colimitDiagram_functorSimplicialSet d (fun s ↦ hD (d ≫ evalAtVertex s D))

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.1.2.2 (pointwise criterion for functor categories).** If `D` admits all
`u`-small colimits, a `u`-small cone in `Fun(C, D)` is a colimit diagram iff every evaluation at a
vertex of `C` is a colimit diagram in `D`. -/
theorem isColimitDiagram_functorCategory_iff {K C D : SSet.{v}} [D.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    (c : simplicialRightCone K ⟶ (ihom C).obj D) :
    IsColimitDiagram c ↔ ∀ x : C _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex x D) :=
  isColimitDiagram_functorSimplicialSet_iff c
    (fun x ↦ @hD K ‹_› ((simplicialRightConeDiagram.app K ≫ c) ≫ evalAtVertex x D))

/-- **Key colimit-closure lemma of HTT Proposition 5.5.3.8** (via Proposition 5.1.2.2 and
Lemma 5.5.2.3 / `isColimitDiagram_comp_of_pointwise`): if `q : K▷ ⟶ Fun(C, D)` is a `u`-small
colimit diagram whose base vertices all preserve `u`-small colimits, then its apex preserves all
`u`-small colimits. -/
theorem preservesSmallColimits_colimitConeApex {K C D : SSet.{v}} [D.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    (q : simplicialRightCone K ⟶ (ihom C).obj D) (hq : IsColimitDiagram q)
    (hbase : ∀ k : K _⦋0⦌, PresheafAmbient.PreservesSmallColimits.{u, v}
      ((functionSpaceVertexEquiv C D).symm
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    PresheafAmbient.PreservesSmallColimits.{u, v}
      ((functionSpaceVertexEquiv C D).symm (colimitConeApex q)) := by
  have hPointwise : ∀ x : C _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex x D) :=
    (isColimitDiagram_functorCategory_iff hD q).1 hq
  intro L _ c hc
  exact isColimitDiagram_comp_of_pointwise c q
    (fun x ↦ hPointwise (c.app (op ⦋0⦌) x))
    (fun k ↦ hbase k c hc)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.5.3.8 (colimit stability).** Whenever `D` admits `u`-small colimits, the
full subcategory `Fun^L(C, D) ⊆ Fun(C, D)` is stable under all `u`-small colimits. -/
theorem isStableUnderSmallColimits_colimitPreservingProperty (C : SSet.{v}) {D : SSet.{v}}
    [D.Quasicategory] (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    IsStableUnderSmallColimits.{u, v} (colimitPreservingProperty.{u, v} C D) := by
  intro K _ p c hp hc
  have hbase : ∀ k : K _⦋0⦌, PresheafAmbient.PreservesSmallColimits.{u, v}
      ((functionSpaceVertexEquiv C D).symm
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
    intro k
    have hk : (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k =
        (p.app (op ⦋0⦌) k).val :=
      ConcreteCategory.congr_hom (congr_app hp (op ⦋0⦌)) k
    rw [hk]
    intro L _ q hq
    exact ((mem_colimitPreservingFunctors_zero.{u, v} (p.app (op ⦋0⦌) k).val).1
      (p.app (op ⦋0⦌) k).property) q hq
  have hApex : PresheafAmbient.PreservesSmallColimits.{u, v}
      ((functionSpaceVertexEquiv C D).symm (colimitConeApex c)) :=
    @preservesSmallColimits_colimitConeApex.{u, v} K C D _ ‹_› hD c hc hbase
  have hMem : ∀ x : (simplicialRightCone K) _⦋0⦌,
      colimitPreservingProperty.{u, v} C D (HomotopyCategory.mk (c.app (op ⦋0⦌) x)) := by
    intro x
    rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{v}) x with ⟨k, rfl⟩ | ⟨y, rfl⟩
    · exact hbase k
    · have hy : c.app (op ⦋0⦌) ((simplicialJoinInr K (Δ[0] : SSet.{v})).app (op ⦋0⦌) y) =
          colimitConeApex c :=
        congrArg (fun z ↦ (simplicialJoinInr K (Δ[0] : SSet.{v}) ≫ c).app (op ⦋0⦌) z)
          (stdSimplex.objEquiv.injective
            (SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)))
      change PresheafAmbient.PreservesSmallColimits.{u, v}
        ((functionSpaceVertexEquiv C D).symm (c.app (op ⦋0⦌) _))
      rw [hy]
      exact hApex
  refine ⟨Subcomplex.lift c (range_le_fullSubcategory_of_vertices _ _ hMem), ?_,
    Subcomplex.lift_ι _ _⟩
  apply (cancel_mono (colimitPreservingFunctors.{u, v} C D).ι).1
  change (simplicialRightConeDiagram.app K ≫ Subcomplex.lift c _) ≫
      (fullSubcategory _ (colimitPreservingProperty.{u, v} C D)).ι = _
  rw [Category.assoc, Subcomplex.lift_ι, hp]
  rfl

/-- **HTT Proposition 5.5.3.8 (small colimits in `Fun^L(C, D)`).** Whenever `D` admits all
`u`-small colimits, `Fun^L(C, D)` admits all `u`-small colimits. -/
theorem admitsSmallColimits_colimitPreservingFunctors (C : SSet.{v}) {D : SSet.{v}}
    [D.Quasicategory] (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} (colimitPreservingFunctors.{u, v} C D : SSet.{v}) := by
  intro K _ p
  obtain ⟨c, hbase, hcolim⟩ :=
    admitsSmallColimits_functorCategory C hD (p ≫ (colimitPreservingFunctors.{u, v} C D).ι)
  obtain ⟨c', hbase', hι⟩ :=
    isStableUnderSmallColimits_colimitPreservingProperty C hD p c hbase hcolim
  exact ⟨c', hbase', isColimitDiagram_of_fullSubcategory (colimitPreservingProperty.{u, v} C D) c'
    (hι.symm ▸ hcolim)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Whenever `D` admits all `u`-small colimits, the inclusion `Fun^L(C, D) ⟶ Fun(C, D)` preserves
all `u`-small colimits. -/
theorem preservesSmallColimits_colimitPreservingFunctors_ι (C : SSet.{v}) {D : SSet.{v}}
    [D.Quasicategory] (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    PresheafAmbient.PreservesSmallColimits.{u, v} (colimitPreservingFunctors.{u, v} C D).ι := by
  let : ((ihom C).obj D).Quasicategory := quasicategory_ihom C D
  let : (colimitPreservingFunctors.{u, v} C D : SSet.{v}).Quasicategory :=
    colimitPreservingFunctors_quasicategory C D
  intro K _ q hq
  let p : K ⟶ (colimitPreservingFunctors.{u, v} C D : SSet.{v}) :=
    simplicialRightConeDiagram.app K ≫ q
  obtain ⟨c, hbase, hcolim⟩ :=
    @admitsSmallColimits_functorCategory.{u, v} C D _ hD K ‹_›
      (p ≫ (colimitPreservingFunctors.{u, v} C D).ι)
  obtain ⟨c', hbase', hι⟩ :=
    isStableUnderSmallColimits_colimitPreservingProperty C hD p c hbase hcolim
  have hc' : IsColimitDiagram c' :=
    isColimitDiagram_of_fullSubcategory (colimitPreservingProperty.{u, v} C D) c'
      (hι.symm ▸ hcolim)
  exact isColimitDiagram_comp_of_base_eq (colimitPreservingFunctors.{u, v} C D).ι
    (by rw [hbase']) hq hc' (hι.symm ▸ hcolim)

set_option backward.isDefEq.respectTransparency false in
/-- **Pointwise colimit criterion in `Fun^L(C, D)`.** Whenever `D` admits all `u`-small colimits,
a `u`-small cone `c : K▷ ⟶ Fun^L(C, D)` is a colimit diagram iff every evaluation at a vertex of
`C` is a colimit diagram in `D`. -/
theorem isColimitDiagram_colimitPreservingFunctors_iff {K C D : SSet.{v}} [D.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    (c : simplicialRightCone K ⟶ (colimitPreservingFunctors.{u, v} C D : SSet.{v})) :
    IsColimitDiagram c ↔
      ∀ x : C _⦋0⦌, IsColimitDiagram (c ≫ (colimitPreservingFunctors.{u, v} C D).ι ≫ evalAtVertex x D) := by
  constructor
  · intro hc x
    have hAmb : IsColimitDiagram (c ≫ (colimitPreservingFunctors.{u, v} C D).ι) :=
      preservesSmallColimits_colimitPreservingFunctors_ι C hD c hc
    have hEval := (isColimitDiagram_functorCategory_iff hD
      (c ≫ (colimitPreservingFunctors.{u, v} C D).ι)).1 hAmb x
    exact (congrArg (fun d : simplicialRightCone K ⟶ D ↦ IsColimitDiagram d)
      (Category.assoc c (colimitPreservingFunctors.{u, v} C D).ι (evalAtVertex x D))).mp hEval
  · intro h
    apply isColimitDiagram_of_fullSubcategory (colimitPreservingProperty.{u, v} C D) c
    apply (isColimitDiagram_functorCategory_iff hD _).2
    intro x
    exact (congrArg (fun d : simplicialRightCone K ⟶ D ↦ IsColimitDiagram d)
      (Category.assoc c (colimitPreservingFunctors.{u, v} C D).ι (evalAtVertex x D))).mpr (h x)

/-! ### Section 4: Compact-generator Kan extension, full faithfulness, and local smallness -/

set_option backward.isDefEq.respectTransparency false in
/-- Every `κ`-continuous functor `F : C ⟶ D` from a quasicategory generated under `u`-small
`κ`-filtered colimits by a fully faithful subcategory `f : B ⟶ C` of `κ`-compact objects is a
pointwise left Kan extension of its restriction to the vertex image of `f`. -/
theorem isPointwiseLeftKan_of_isSmallKappaContinuous {B C D : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{w}}
    (f : B ⟶ C) (hf : SimplicialMap.IsFullyFaithful f)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{v, w, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{v}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ C),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        HomotopyCategory.mk x))
    {F : C ⟶ D} (hF : IsSmallKappaContinuous.{v, w, u} F κ) :
    FullInclusionKanExtension.IsPointwiseLeftKan
      (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range (f.app (op ⦋0⦌))) F := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range (f.app (op ⦋0⦌))
  let B₀ := fullSubcategory C P
  let : B₀.toSSet.Quasicategory := quasicategory_fullSubcategory P
  let j : B ⟶ B₀ := toFullVertexImage f
  have hj : SSet.categoricalEquivalences j :=
    ((isCategoricalEquivalence_toFullVertexImage_iff f).2 hf).categoricalEquivalences
  intro x
  obtain ⟨K, hKs, hK, d, c, hcd, hcol, ⟨eIso⟩⟩ := hGen x
  let : FunctorToTypes.Small.{u} K := hKs
  let : K.Quasicategory := hK.1
  let y : C _⦋0⦌ := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
  let cOver : K ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) :=
    (simplicialOvercategoryHomEquiv (SSet.const y) K).symm ⟨c, by
      change simplicialRightConePoint.app K ≫ c = SSet.const y
      have h : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      rw [h, SSet.const_comp]⟩
  let φ : K ⟶ relativeLink f (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) :=
    pullback.lift cOver d (by
      rw [simplicialOvercategoryProjection_homEquiv]
      dsimp only [cOver]
      rw [Equiv.apply_symm_apply]
      exact hcd)
  have hφCof : IsCofinal φ :=
    isCofinal_toSlicePullback_of_filteredColimit hK f hf hComp d c hcd hcol
  let m : relativeLink f (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) ⟶
      relativeLink B₀.ι (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) :=
    linkPostcomp ((Category.comp_id f).trans (toFullVertexImage_ι f).symm)
      (Category.comp_id (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C))
  have hmEquiv : SSet.categoricalEquivalences m :=
    categoricalEquivalences_linkPostcomp ((Category.comp_id f).trans (toFullVertexImage_ι f).symm)
      (Category.comp_id (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C)) hj
      (SSet.categoricalEquivalences.id_mem C)
  have hψCof : IsCofinal (φ ≫ m) :=
    hφCof.comp (isCofinal_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences m hmEquiv))
  have hφEval : simplicialRightConeFunctor.map φ ≫
      linkEvaluation f (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) = c := by
    change simplicialJoinBifunctor.map (φ ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      linkEvaluation f (SSet.const y) = c
    rw [linkEvaluation_on_probe]
    have hfst : φ ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const y)) f = cOver :=
      pullback.lift_fst _ _ _
    rw [hfst]
    exact congrArg Subtype.val ((simplicialOvercategoryHomEquiv (SSet.const y) K).apply_symm_apply _)
  have hψEval : simplicialRightConeFunctor.map (φ ≫ m) ≫
      linkEvaluation B₀.ι (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) = c := by
    have hmEval : simplicialRightConeFunctor.map m ≫
        linkEvaluation B₀.ι (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) =
      linkEvaluation f (SSet.const y : (Δ[0] : SSet.{v}) ⟶ C) := by
      change simplicialJoinBifunctor.map (m ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ _ = _
      rw [linkPostcomp_evaluation, Category.comp_id]
    rw [Functor.map_comp, Category.assoc, hmEval, hφEval]
  have hColimY : IsColimitDiagram
      (linkEvaluation B₀.ι (SSet.yonedaEquiv.symm y) ≫ F) := by
    rw [SSet.yonedaEquiv_symm_zero]
    apply (isColimitDiagram_restrict_iff hψCof _).2
    change IsColimitDiagram (simplicialRightConeFunctor.map (φ ≫ m) ≫
      linkEvaluation B₀.ι (SSet.const y) ≫ F)
    have hComp : simplicialRightConeFunctor.map (φ ≫ m) ≫
        (linkEvaluation B₀.ι (SSet.const y) ≫ F) = c ≫ F := by
      rw [← Category.assoc, hψEval]
    exact (congrArg (fun q : simplicialRightCone K ⟶ D ↦ IsColimitDiagram q) hComp).mpr
      (hF.preserves_colimit hK c hcol)
  -- Transfer from the equivalent apex `y` to `x` via HTT Lemma 4.3.2.5.
  let T := ⊤_ SSet.{v}
  let p : D ⟶ T := terminal.from D
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩
  let : SSet.InnerFibration p :=
    ((SSet.quasicategoryIsofibrations_iff p).1
      (SSet.categoricalFibrations_le_quasicategoryIsofibrations p
        ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance))).1
  have hRelY : PointwiseKanExtension.IsRelativeColimitDiagram p (inducedCommaCone P F y) :=
    (FullInclusionKanExtension.absolute_iff_relative _).2 hColimY
  have hRelX : PointwiseKanExtension.IsRelativeColimitDiagram p (inducedCommaCone P F x) :=
    (isRelativeColimitDiagram_inducedCommaCone_iff_of_equivalentVertices P p F eIso).1 hRelY
  exact (FullInclusionKanExtension.absolute_iff_relative _).1 hRelX

/-- Specialization of `isPointwiseLeftKan_of_isSmallKappaContinuous` to functors preserving all
`u`-small colimits. -/
theorem isPointwiseLeftKan_of_preservesSmallColimits {B C D : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{w}}
    (hC : HasSmallKappaFilteredColimits.{v, w, u} C κ)
    (f : B ⟶ C) (hf : SimplicialMap.IsFullyFaithful f)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{v, w, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{v}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ C),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        HomotopyCategory.mk x))
    {F : C ⟶ D} (hF : PresheafAmbient.PreservesSmallColimits.{u, v} F) :
    FullInclusionKanExtension.IsPointwiseLeftKan
      (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range (f.app (op ⦋0⦌))) F :=
  isPointwiseLeftKan_of_isSmallKappaContinuous f hf hComp hGen
    ⟨hC, inferInstance, fun _ c hc ↦ hF c hc⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.5.3.8 (full faithfulness of restriction to compact generators).**
For any `κ`-accessible quasicategory `C` witnessed by a fully faithful compact-generator functor
`f : B ⟶ C` and any quasicategory `D`, the restriction functor `Fun^L(C, D) ⟶ Fun(B, D)` is
fully faithful. -/
theorem isFullyFaithful_restrictToCompactGenerators {B C D : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{w}}
    (hC : HasSmallKappaFilteredColimits.{v, w, u} C κ)
    (f : B ⟶ C) (hf : SimplicialMap.IsFullyFaithful f)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{v, w, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{v}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ C),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        HomotopyCategory.mk x)) :
    SimplicialMap.IsFullyFaithful
      ((colimitPreservingFunctors.{u, v} C D).ι ≫ (pre f).app D) := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range (f.app (op ⦋0⦌))
  let T := ⊤_ SSet.{v}
  let p : D ⟶ T := terminal.from D
  let G : C ⟶ T := terminal.from C
  let i := (fullSubcategory C P).ι
  let e := FullInclusionKanExtension.terminalSectionSpaceIso (D := D) G
  let e₀ := FullInclusionKanExtension.terminalSectionSpaceIso (D := D) (i ≫ G)
  let L := colimitPreservingFunctors.{u, v} C D
  let W := pointwiseExtensions P p G
  let Z := commaColimitDiagrams P p G
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩
  have hp : SSet.categoricalFibrations p :=
    (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  let : ((ihom C).obj D).Quasicategory := quasicategory_ihom C D
  let : ((ihom (fullSubcategory C P : SSet.{v})).obj D).Quasicategory := quasicategory_ihom _ D
  let : ((ihom B).obj D).Quasicategory := quasicategory_ihom B D
  let : InnerFibration e.hom := (innerFibration_iff e.hom).2 (innerFibrations.of_isIso e.hom)
  let : InnerFibration e₀.hom := (innerFibration_iff e₀.hom).2 (innerFibrations.of_isIso e₀.hom)
  let : (sectionSpace p G).Quasicategory := quasicategory_of_innerFibration e.hom
  let : (sectionSpace p (i ≫ G)).Quasicategory := quasicategory_of_innerFibration e₀.hom
  let : (L : SSet.{v}).Quasicategory := colimitPreservingFunctors_quasicategory C D
  let : (W : SSet.{v}).Quasicategory := quasicategory_fullSubcategory _
  let : (Z : SSet.{v}).Quasicategory := quasicategory_fullSubcategory _
  have hToW : SSet.Subcomplex.range (L.ι ≫ e.inv) ≤ W := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    apply (mem_fullSubcategory_obj_zero _ _).1
    rw [mem_pointwiseExtensions_vertex]
    have hxFun : (strictSectionVertexEquiv p G ((L.ι ≫ e.inv).app (op ⦋0⦌) x)).val =
        (functionSpaceVertexEquiv C D).symm x.val := by
      apply (functionSpaceVertexEquiv C D).injective
      rw [strictSectionVertex_projection, Equiv.apply_symm_apply]
      change e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x.val) = x.val
      exact Iso.inv_hom_id_app_apply e (op ⦋0⦌) x.val
    have hKan := isPointwiseLeftKan_of_preservesSmallColimits hC f hf hComp hGen
      ((mem_colimitPreservingFunctors_zero x.val).1 x.property)
    refine ⟨rfl, (strictSectionVertexEquiv p G _).property, fun z ↦ ?_⟩
    rw [hxFun]
    exact (FullInclusionKanExtension.absolute_iff_relative _).2 (hKan z)
  let liftW : (L : SSet.{v}) ⟶ (W : SSet.{v}) := SSet.Subcomplex.lift (L.ι ≫ e.inv) hToW
  have hLiftW_FF : SimplicialMap.IsFullyFaithful liftW :=
    isFullyFaithful_restrict_fullSubcategories
      (isFullyFaithful_of_categoricalEquivalences_local
        (SSet.categoricalEquivalences.of_isIso e.inv))
      (SSet.Subcomplex.lift_ι _ hToW)
  let r := pointwiseRestriction P p G
  have hrEquiv : SSet.categoricalEquivalences r := by
    have htriv := trivialKanFibrations_pointwiseRestriction P p G hp
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms htriv
  let j := toFullVertexImage f
  have hpreEquiv : SSet.categoricalEquivalences ((pre j).app D) :=
    (SSet.categoricalEquivalences_iff_pre j).1
      ((isCategoricalEquivalence_toFullVertexImage_iff f).2 hf).categoricalEquivalences D
  have hFactor : L.ι ≫ (pre f).app D = liftW ≫ r ≫ Z.ι ≫ e₀.hom ≫ (pre j).app D := by
    rw [← Category.assoc r, pointwiseRestriction_ι, Category.assoc W.ι,
      ← Category.assoc (sectionSpaceRestriction i p G),
      FullInclusionKanExtension.terminalSectionSpaceIso_restriction i G,
      ← Category.assoc liftW, Subcomplex.lift_ι]
    simp only [Category.assoc]
    have heInv : e.inv ≫ e.hom = 𝟙 ((ihom C).obj D) := e.inv_hom_id
    change L.ι ≫ (pre f).app D =
      L.ι ≫ e.inv ≫ e.hom ≫ (pre i).app D ≫ (pre j).app D
    rw [← Category.assoc e.inv e.hom, heInv, Category.id_comp,
      ← NatTrans.comp_app, ← pre_map, toFullVertexImage_ι]
  rw [hFactor]
  have h0 : SimplicialMap.IsFullyFaithful e₀.hom :=
    isFullyFaithful_of_categoricalEquivalences_local (SSet.categoricalEquivalences.of_isIso e₀.hom)
  have h1 : SimplicialMap.IsFullyFaithful (e₀.hom ≫ (pre j).app D) :=
    h0.comp (isFullyFaithful_of_categoricalEquivalences_local hpreEquiv)
  have h2 : SimplicialMap.IsFullyFaithful (Z.ι ≫ e₀.hom ≫ (pre j).app D) :=
    (isFullyFaithful_fullSubcategory_ι _).comp h1
  have h3 : SimplicialMap.IsFullyFaithful (r ≫ Z.ι ≫ e₀.hom ≫ (pre j).app D) :=
    (isFullyFaithful_of_categoricalEquivalences_local hrEquiv).comp h2
  exact hLiftW_FF.comp h3

/-- **HTT Proposition 5.5.3.8 (local smallness).** Whenever `C` is accessible and `D` is locally
`u`-small, `Fun^L(C, D)` is unconditionally locally `u`-small. -/
theorem isLocallySmallQuasicategory_colimitPreservingFunctors {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory]
    (hC : IsAccessibleQuasicategory.{u, v} C)
    (hD : IsLocallySmallQuasicategory.{u, v} D) :
    IsLocallySmallQuasicategory.{u, v} (colimitPreservingFunctors.{u, v} C D : SSet.{v}) := by
  obtain ⟨κ, hFilt, B, hBq, hBs, f, hfFF, hfComp, hGen⟩ := hC.2
  let : B.Quasicategory := hBq
  let : ((ihom B).obj D).Quasicategory := quasicategory_ihom B D
  let : (colimitPreservingFunctors.{u, v} C D : SSet.{v}).Quasicategory :=
    colimitPreservingFunctors_quasicategory C D
  have hBSmall : IsEssentiallySmallQuasicategory.{u, v} B :=
    ⟨B, hBs, hBq, 𝟙 B, SSet.categoricalEquivalences.id_mem B⟩
  have hFunSmall : IsLocallySmallQuasicategory.{u, v} ((ihom B).obj D) :=
    locallySmall_functorQuasicategory hBSmall hD
  let res := (colimitPreservingFunctors.{u, v} C D).ι ≫ (pre f).app D
  have hFF : SimplicialMap.IsFullyFaithful res :=
    isFullyFaithful_restrictToCompactGenerators hFilt f hfFF hfComp hGen
  have hInv := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
    res).1 hFF
  intro x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (rightMappingSpace (res.app (op ⦋0⦌) x) (res.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  obtain ⟨r, hr1, hr2⟩ := hInv x y
  obtain ⟨K, hKs, hKk, g, hg⟩ := hFunSmall (res.app (op ⦋0⦌) x) (res.app (op ⦋0⦌) y)
  exact ⟨K, hKs, hKk, g ≫ r, simplicialGeometricWeakEquivalences.comp_mem _ _ hg
    (simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨rightMappingSpaceMap res x y, hr2, hr1⟩)⟩

/-! ### Section 5: Presentability assembly and unconditional presheaf-over-point case -/

/-- **HTT Proposition 5.5.3.8 (presentability assembly).** For accessible `C` and presentable `D`,
`Fun^L(C, D)` is unconditionally locally `u`-small and admits all `u`-small colimits; hence it is
presentable as soon as it is `τ`-accessible for some `u`-small regular cardinal `τ`. -/
theorem isPresentableQuasicategory_colimitPreservingFunctors_of_accessible {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory]
    (hC : IsAccessibleQuasicategory.{u, v} C)
    (hD : IsPresentableQuasicategory.{u, v} D)
    (hAcc : ∃ τ : Cardinal.{u},
      IsKappaAccessibleQuasicategory.{v, u, u} (colimitPreservingFunctors.{u, v} C D : SSet.{v}) τ) :
    IsPresentableQuasicategory.{u, v} (colimitPreservingFunctors.{u, v} C D : SSet.{v}) :=
  ⟨⟨isLocallySmallQuasicategory_colimitPreservingFunctors hC hD.1.1, hAcc⟩,
    admitsSmallColimits_colimitPreservingFunctors C hD.2⟩

/-- Evaluation at the representable point `y(0) ∈ P(Δ[0])` as a functor
`Fun^L(P(Δ[0]), D) ⟶ D`. -/
@[expose] def evalAtRepresentablePoint (D : SSet.{max (u + 1) w}) :
    (colimitPreservingFunctors.{u, max (u + 1) w}
      (PresheafAmbient.presheaves.{u, w} (Δ[0] : SSet.{u})) D : SSet.{max (u + 1) w}) ⟶ D :=
  (colimitPreservingFunctors.{u, max (u + 1) w}
      (PresheafAmbient.presheaves.{u, w} (Δ[0] : SSet.{u})) D).ι ≫
    evalAtVertex
      ((PresheafAmbient.yoneda.{u, w} (Δ[0] : SSet.{u})).app (op ⦋0⦌)
        (ULift.up (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0)))) D

set_option backward.isDefEq.respectTransparency false in
/-- **Unconditional universal property `Fun^L(P(Δ[0]), D) ≃ D`** (from HTT Theorem 5.1.5.6):
for any quasicategory `D` admitting `u`-small colimits, evaluation at the representable point is a
categorical equivalence `Fun^L(P(Δ[0]), D) ⟶ D`. -/
theorem categoricalEquivalences_evalAtRepresentablePoint
    {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, max (u + 1) w} D) :
    SSet.categoricalEquivalences (evalAtRepresentablePoint.{u, w} D) := by
  let pt : (PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}))) _⦋0⦌ :=
    ULift.up (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0))
  have hFactor : evalAtRepresentablePoint.{u, w} D =
      PresheafAmbient.yonedaRestriction.{u, w} (Δ[0] : SSet.{u}) D ≫ evalAtVertex pt D := by
    unfold evalAtRepresentablePoint
    rw [PresheafAmbient.yonedaRestriction_eq, Category.assoc]
    congr 1
  rw [hFactor]
  apply SSet.categoricalEquivalences.comp_mem _ _
    (PresheafAmbient.categoricalEquivalences_yonedaRestriction (Δ[0] : SSet.{u}) hD)
  -- `evalAtVertex pt D : Fun(ulift (Δ[0]), D) ⟶ D` is a simplicial isomorphism.
  let P0 := PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}))
  have hP0Sub : ∀ d : SimplexCategoryᵒᵖ, Subsingleton (P0.obj d) := fun d ↦
    ⟨fun a b ↦ by
      apply ULift.ext; apply ULift.ext
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)⟩
  have hP0Term : IsTerminal P0 :=
    IsTerminal.ofUniqueHom (fun X ↦
      { app := fun d ↦ TypeCat.ofHom fun _ ↦
          ULift.up (ULift.up (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)))
        naturality := fun _ _ _ ↦ by
          ext _
          exact @Subsingleton.elim _ (hP0Sub _) _ _ })
      (fun X f ↦ by
        ext d x
        exact @Subsingleton.elim _ (hP0Sub d) _ _)
  let invMap : D ⟶ (ihom P0).obj D := curry (CartesianMonoidalCategory.snd P0 D)
  have hIso : IsIso (evalAtVertex pt D) := ⟨⟨invMap, by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]
    have hId : CartesianMonoidalCategory.lift (SSet.const pt) (𝟙 ((ihom P0).obj D)) ≫
        (ihom.ev P0).app D = evalAtVertex pt D := by
      have h : (𝟙 ((ihom P0).obj D)) ≫ evalAtVertex pt D =
          CartesianMonoidalCategory.lift (SSet.const pt) (𝟙 ((ihom P0).obj D)) ≫
            uncurry (𝟙 ((ihom P0).obj D)) :=
        comp_evalAtVertex pt (𝟙 ((ihom P0).obj D))
      simpa [uncurry_eq] using h.symm
    have hEq : CartesianMonoidalCategory.snd P0 ((ihom P0).obj D) ≫
        CartesianMonoidalCategory.lift (SSet.const pt) (𝟙 ((ihom P0).obj D)) =
        𝟙 (P0 ⊗ (ihom P0).obj D) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact hP0Term.hom_ext _ _
      · simp
        rfl
    calc
      CartesianMonoidalCategory.snd P0 ((ihom P0).obj D) ≫ evalAtVertex pt D
        = CartesianMonoidalCategory.snd P0 ((ihom P0).obj D) ≫
            CartesianMonoidalCategory.lift (SSet.const pt) (𝟙 ((ihom P0).obj D)) ≫
            (ihom.ev P0).app D := by rw [hId]
      _ = (ihom.ev P0).app D := by rw [← Category.assoc, hEq, Category.id_comp]
      _ = uncurry (𝟙 ((ihom P0).obj D)) := by simp [uncurry_eq], by
    rw [comp_evalAtVertex, uncurry_curry]
    simp⟩⟩
  exact SSet.categoricalEquivalences.of_isIso (evalAtVertex pt D)

/-- **HTT Proposition 5.5.3.8 (unconditional spaces-domain theorem).** For every presentable
∞-category `D`, `Fun^L(P(Δ[0]), D)` is unconditionally presentable. -/
theorem isPresentableQuasicategory_colimitPreservingFunctors_presheavesPoint
    {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D) :
    IsPresentableQuasicategory.{u, max (u + 1) w}
      (colimitPreservingFunctors.{u, max (u + 1) w}
        (PresheafAmbient.presheaves.{u, w} (Δ[0] : SSet.{u})) D : SSet.{max (u + 1) w}) := by
  let : (colimitPreservingFunctors.{u, max (u + 1) w}
      (PresheafAmbient.presheaves.{u, w} (Δ[0] : SSet.{u})) D : SSet.{max (u + 1) w}).Quasicategory :=
    colimitPreservingFunctors_quasicategory _ D
  exact (isPresentableQuasicategory_iff_of_categoricalEquivalences
    (categoricalEquivalences_evalAtRepresentablePoint.{u, w} hD.2)).2 hD

end

end HigherToposTheory.ColimitPreservingFunctorPresentability
