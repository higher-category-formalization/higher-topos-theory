module

public import HigherToposTheory.Chapter5.StrictDiagramFullyFaithful
public import HigherToposTheory.Chapter5.ProductPreservingDiagramEquivalence
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
import all HigherToposTheory.Chapter5.ProductPreservingDiagramSimplicial

/-!
# Mapping spaces of strictly product-preserving diagrams

Let `C` be a small category with finite products, and let `D` and `E` be strictly
product-preserving diagrams of simplicial sets on `C`. If `D` is cofibrant and `E` is fibrant in
the model category of such diagrams, then the mapping space from `D` to `E` is the derived mapping
space of all diagrams (`isDerivedHom_of_isCofibrant`). In general `D` is not projectively
cofibrant as a diagram on `C`. The proof compares `D` with the reflection of a projectively
cofibrant replacement, and uses that the unit of the reflection is a weak equivalence there.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite EnrichedCategory EnrichedOrdinaryCategory
open HomotopicalAlgebra

universe u

namespace HigherToposTheory.ProductPreservingDiagramModel

noncomputable section

open ProductPreservingDiagramSimplicial StrictDiagram

variable {C : Type u} [SmallCategory C]

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (J : Type u) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{u} (J ⥤ SSet.{u}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J

/-- Maps from `K` to the mapping space of two diagrams are maps to the pointwise cotensor. -/
private def cotensorHomEquiv (K : SSet.{u}) (X Y : C ⥤ SSet.{u}) :
    (X ⟶ (postcompose (ihom K)).obj Y) ≃ (K ⟶ (X ⟶[SSet.{u}] Y)) :=
  (((ihom.adjunction K).whiskerRight C).homEquiv X Y).symm.trans endAdj

private theorem cotensorHomEquiv_precomp (K : SSet.{u}) {X X' Y : C ⥤ SSet.{u}} (f : X ⟶ X')
    (g : X' ⟶ (postcompose (ihom K)).obj Y) :
    cotensorHomEquiv K X Y (f ≫ g) =
      cotensorHomEquiv K X' Y g ≫ eHomWhiskerRight SSet.{u} f Y := by
  refine (congrArg endAdj (Adjunction.homEquiv_naturality_left_symm _ f g)).trans ?_
  exact endAdj_pre f _

variable [HasFiniteProducts C]

/-- The mapping space into a strictly product-preserving diagram does not change when the source
is replaced by its strictly product-preserving reflection. -/
theorem isIso_eHomWhiskerRight_unit (X : C ⥤ SSet.{u}) (D : Diagram C) :
    IsIso (eHomWhiskerRight SSet.{u} ((reflectionAdjunction (C := C)).unit.app X) D.obj) := by
  refine isIso_of_yoneda_map_bijective _ fun K ↦ ?_
  let a := reflectionAdjunction (C := C)
  have h : Function.Bijective (fun g : (a.unit.app X |> fun _ ↦ (inclusion C).obj
      (reflection.obj X)) ⟶ (inclusion C).obj ((cotensorAt K).obj D) ↦ a.unit.app X ≫ g) := by
    have e : (fun g : (inclusion C).obj (reflection.obj X) ⟶
        (inclusion C).obj ((cotensorAt K).obj D) ↦ a.unit.app X ≫ g) =
        a.homEquiv X ((cotensorAt K).obj D) ∘
          (strictPredicate C).fullyFaithfulι.homEquiv.symm := by
      funext g
      rw [Function.comp_apply, Adjunction.homEquiv_unit]
      rfl
    exact e ▸ (a.homEquiv X ((cotensorAt K).obj D)).bijective.comp (Equiv.bijective _)
  have e : (fun k : K ⟶ (_ ⟶[SSet.{u}] D.obj) ↦
        k ≫ eHomWhiskerRight SSet.{u} (a.unit.app X) D.obj) =
      cotensorHomEquiv K X D.obj ∘ (fun g ↦ a.unit.app X ≫ g) ∘
        (cotensorHomEquiv K _ D.obj).symm := by
    funext k
    obtain ⟨g, rfl⟩ := (cotensorHomEquiv K _ D.obj).surjective k
    rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
    exact (cotensorHomEquiv_precomp K _ g).symm
  exact e ▸ (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

section Model

attribute [local instance] projectiveKanQuillenModelCategory

/-- The values of a fibrant object of the model category of strictly product-preserving diagrams
are Kan complexes. -/
theorem kanComplex_obj_of_isFibrant (D : Diagram C)
    (hD : letI := modelCategory (C := C); IsFibrant D) (c : C) : (D.obj.obj c).KanComplex := by
  let := kanQuillenModelCategory.{u}
  let strict := modelCategory (C := C)
  exact (isFibrant_iff_kanComplex D.obj).1
    ((reflection_isQuillenAdjunction (C := C)).isFibrant_obj D) c

/-- Let `D` be a cofibrant and `E` a fibrant object of the model category of strictly
product-preserving diagrams. Then the mapping space from `D` to `E` is a derived mapping space of
diagrams, although `D` need not be projectively cofibrant. -/
theorem isDerivedHom_of_isCofibrant (D E : Diagram C)
    (hD : letI := modelCategory (C := C); IsCofibrant D)
    (hE : letI := modelCategory (C := C); IsFibrant E) : IsDerivedHom D.obj E.obj := by
  intro X w hX _ hw
  let strict := modelCategory (C := C)
  let : CategoryWithWeakEquivalences (Diagram C) := strict.categoryWithWeakEquivalences
  let a := reflectionAdjunction (C := C)
  have := (isCofDiagram_iff X).1 hX
  have hw' : WeakEquivalence w := (weakEquivalence_iff_isPointwise w).2 hw
  have := D.property
  have hp : WeaklyPreservesFiniteProducts X :=
    (weaklyPreservesFiniteProducts_iff_of_weakEquivalence w hw).2
      (weaklyPreservesFiniteProducts_of_preserves D.obj)
  have hη : WeakEquivalence (a.unit.app X) := unit_weakEquivalence X hp
  let v : reflection.obj X ⟶ D := (a.homEquiv X D).symm w
  have hv : a.unit.app X ≫ (inclusion C).map v = w :=
    (a.homEquiv_unit X D v).symm.trans ((a.homEquiv X D).apply_symm_apply w)
  have hv' : WeakEquivalence ((inclusion C).map v) := by
    have : WeakEquivalence (a.unit.app X ≫ (inclusion C).map v) := hv ▸ hw'
    exact weakEquivalence_of_precomp (a.unit.app X) _
  have hvs : WeakEquivalence v := (weakEquivalence_iff _).2
    ((weakEquivalences_iff v).2 ((weakEquivalence_iff_isPointwise _).1 hv'))
  have : IsCofibrant (reflection.obj X) :=
    (reflection_isQuillenAdjunction (C := C)).isCofibrant_obj X
  obtain ⟨T, hT⟩ := isSimplicialModelCategory (C := C)
  have : IsIso ((weakEquivalences (Diagram C)).Q.map v) :=
    (weakEquivalence_iff_localization_isIso v).1 inferInstance
  have h₁ : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} v E) :=
    (isIso_derivedMappingInto_map_iff T hT E v).1 inferInstance
  have h₂ := isIso_eHomWhiskerRight_unit X E
  have h : eHomWhiskerRight SSet.{u} w E.obj =
      eHomWhiskerRight SSet.{u} ((inclusion C).map v) E.obj ≫
        eHomWhiskerRight SSet.{u} (a.unit.app X) E.obj := by
    rw [← eHomWhiskerRight_comp, hv]
  rw [h]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ h₁
    (MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _)

end Model

end

end HigherToposTheory.ProductPreservingDiagramModel
