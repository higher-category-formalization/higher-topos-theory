module

import HigherToposTheory.Chapter3.EnrichedModel.InvertibilityFibrantReduction
import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Testing condition (∗) on a fibrant replacement

HTT Remark A.3.2.13 for categories enriched in sets, with the model structure of A.3.2.4
over the trivial model structure on sets (HTT Example A.3.2.19). Take the free arrow
`[1]_S` itself, classified by its identity, and a fibrant replacement `F : [1]_S → C'`
obtained by factoring `[1]_S → ∗` as a trivial cofibration followed by a fibration. Inverting
the free arrow is not a weak equivalence, since the free arrow has no morphism back. The
remark transports this failure along `F`: inverting the image of the arrow in the fibrant
category `C'` is not a weak equivalence either, and the comparison of the two strict pushouts
is a weak equivalence that commutes with both pushout legs.

For simplicial sets with the Kan–Quillen model structure (HTT Example A.3.2.18), the
invertibility hypothesis then holds in its fibrant form.

In the same model structure on simplicial categories the collapse `[1]^~ → [0]` is a trivial
fibration. The arrow from the source to the target of `[1]^~` is an equivalence sent to the
identity of the point, so by HTT Remark A.3.2.15 the two distinct objects are homotopic over
the point through the cylinder `E` of Remark A.3.2.14.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace InvertibilityFibrantReductionExamples

noncomputable section

section Sets

attribute [local instance] enrichedCategory trivialModelStructure

local instance : (weakEquivalences (Type)).IsMonoidal := weakEquivalences_isMonoidal_trivial _

local instance M : ModelCategory (EnrichedCat.{0, 1, 0} (Type)) :=
  (isExcellentModelCategory_trivial (Type)).enrichedModel

private theorem hW :
    weakEquivalences (EnrichedCat.{0, 1, 0} (Type)) = enrichedWeakEquivalences (Type) :=
  (isExcellentModelCategory_trivial (Type)).enrichedModel_weakEquivalences

/-- The free arrow on the unit, as an enriched category over sets. -/
private abbrev A : EnrichedCat.{0, 1, 0} (Type) := walkingArrow (𝟙_ (Type))

/-- The factorization of `A → ∗` into a trivial cofibration and a fibration. -/
private abbrev d := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
  (terminal.from A)

local instance : Cofibration d.i := ((mem_trivialCofibrations_iff _).1 d.hi).1
local instance : WeakEquivalence d.i := ((mem_trivialCofibrations_iff _).1 d.hi).2

private theorem isFibrant_d : IsFibrant d.Z := by
  let : Fibration d.p := (fibration_iff _).2 d.hp
  rw [isFibrant_iff, Subsingleton.elim (terminal.from d.Z) d.p]
  infer_instance

/-- The inclusion of the free arrow in the walking isomorphism is not a weak equivalence: the
map from the empty set of morphisms back to the unit is not a bijection. -/
private theorem not_weakEquivalence_walkingArrowToIsomorphism :
    ¬ WeakEquivalence (walkingArrowToIsomorphism (Type)) := by
  intro h
  rw [weakEquivalence_iff, hW] at h
  have h' := h.1 WalkingArrow.Obj.target WalkingArrow.Obj.source
  rw [trivialModelStructure_weakEquivalence_iff] at h'
  let e : (⊥_ (Type) : Type) := inv ((walkingArrowToIsomorphism (Type)).map
    WalkingArrow.Obj.target WalkingArrow.Obj.source) PUnit.unit
  exact (initial.to PEmpty.{1} e).elim

/-- Inverting the free arrow in `A` is not a weak equivalence. -/
private theorem not_weakEquivalence_inr :
    ¬ WeakEquivalence (pushout.inr (walkingArrowToIsomorphism (Type)) (𝟙 A)) := by
  intro h
  have sq := IsPushout.id_vert (walkingArrowToIsomorphism (Type))
  apply not_weakEquivalence_walkingArrowToIsomorphism
  rw [← sq.inr_isoPushout_inv]
  infer_instance

/-- HTT Remark A.3.2.13 on the free arrow: its fibrant replacement `C'` is fibrant, and inverting
the image of the arrow in `C'` is not a weak equivalence either. -/
example : IsFibrant d.Z ∧
    ¬ WeakEquivalence (pushout.inr (walkingArrowToIsomorphism (Type)) (𝟙 A ≫ d.i)) :=
  ⟨isFibrant_d, fun h ↦ not_weakEquivalence_inr
    ((weakEquivalence_inr_iff_of_trivialCofibration (𝟙 A) d.i).2 h)⟩

/-- The comparison of the two strict pushouts is an equivalence of enriched categories, and it
commutes with both pushout legs. -/
example :
    enrichedWeakEquivalences (Type)
        (derivedInversionMap (walkingArrowToIsomorphism (Type)) (𝟙 A) d.i) ∧
      pushout.inl _ _ ≫ derivedInversionMap (walkingArrowToIsomorphism (Type)) (𝟙 A) d.i =
        pushout.inl (walkingArrowToIsomorphism (Type)) (𝟙 A ≫ d.i) ∧
      pushout.inr _ _ ≫ derivedInversionMap (walkingArrowToIsomorphism (Type)) (𝟙 A) d.i =
        d.i ≫ pushout.inr (walkingArrowToIsomorphism (Type)) (𝟙 A ≫ d.i) :=
  ⟨enrichedWeakEquivalences_derivedInversionMap hW (𝟙 A) d.i,
    inl_derivedInversionMap _ _ _, inr_derivedInversionMap _ _ _⟩

end Sets

section SimplicialSets

open SSet

attribute [local instance] enrichedCategory kanQuillenModelCategory
  isMonoidal_weakEquivalences_kan preservesColimits_tensorLeft_sset
  preservesColimits_tensorRight_sset

local instance : ModelCategory (EnrichedCat.{0, 1, 0} SSet.{0}) :=
  isExcellentModelCategory_kan.{0}.enrichedModel

/-- The invertibility hypothesis for simplicial sets in its fibrant form. -/
example : ∀ ⦃C : EnrichedCat.{0, 1, 0} SSet.{0}⦄ [IsFibrant C]
    (f : walkingArrow (𝟙_ SSet.{0}) ⟶ C), enrichedCofibrations SSet.{0} f →
    IsEnrichedEquivalence (homotopyBase SSet.{0})
      (f.map WalkingArrow.Obj.source WalkingArrow.Obj.target) →
    ∀ ⦃P : EnrichedCat.{0, 1, 0} SSet.{0}⦄ (h : walkingIsomorphism SSet.{0} ⟶ P) (j : C ⟶ P),
      IsPushout (walkingArrowToIsomorphism SSet.{0}) f h j →
        enrichedWeakEquivalences SSet.{0} j :=
  (invertibilityHypothesis_iff_fibrant isExcellentModelCategory_kan.{0}.enrichedModel_cofibrations
    isExcellentModelCategory_kan.{0}.enrichedModel_weakEquivalences).1 invertibilityHypothesis_kan

end SimplicialSets

section Cylinders

open SSet

namespace CylinderExample

attribute [local instance] enrichedCategory kanQuillenModelCategory
  isMonoidal_weakEquivalences_kan preservesColimits_tensorLeft_sset
  preservesColimits_tensorRight_sset

local instance M : ModelCategory (EnrichedCat.{0, 1, 0} SSet.{0}) :=
  isExcellentModelCategory_kan.{0}.enrichedModel

private theorem hC : cofibrations (EnrichedCat.{0, 1, 0} SSet.{0}) = enrichedCofibrations SSet.{0} :=
  isExcellentModelCategory_kan.{0}.enrichedModel_cofibrations

private theorem hW :
    weakEquivalences (EnrichedCat.{0, 1, 0} SSet.{0}) = enrichedWeakEquivalences SSet.{0} :=
  isExcellentModelCategory_kan.{0}.enrichedModel_weakEquivalences

private abbrev d := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
  (walkingArrowToIsomorphism SSet.{0})

local instance : Cofibration d.i := (cofibration_iff _).2 d.hi
local instance : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2

private theorem hInv : EnrichedDerivedInvertibility d.i :=
  (enrichedInvertibility_iff_derived hW isExcellentModelCategory_kan.{0}.enrichedModel_isLeftProper
    d.i d.p d.fac).1 isExcellentModelCategory_kan.{0}.enrichedModel_enrichedInvertibility

private abbrev collapse := walkingIsomorphismToPoint.{0} SSet.{0}

local instance : Fibration collapse := by
  have h : (enrichedCells SSet.{0}).rlp collapse := by
    rw [enrichedCells_rlp_iff]
    refine ⟨fun _ ↦ ⟨WalkingIsomorphismObject.source, rfl⟩, fun _ _ ↦ ?_⟩
    rw [mem_trivialFibrations_iff]
    exact ⟨inferInstanceAs (Fibration (𝟙 _)), inferInstanceAs (WeakEquivalence (𝟙 _))⟩
  rw [← rlp_llp_rlp, ← enrichedCofibrations, ← hC, cofibrations_rlp,
    mem_trivialFibrations_iff] at h
  exact h.1

private abbrev src : walkingIsomorphism.{0} SSet.{0} := WalkingIsomorphismObject.source
private abbrev tgt : walkingIsomorphism.{0} SSet.{0} := WalkingIsomorphismObject.target

private abbrev arrow (x y : walkingIsomorphism.{0} SSet.{0}) :
    𝟙_ SSet.{0} ⟶ (x ⟶[SSet.{0}] y) := 𝟙 (𝟙_ SSet.{0})

private theorem arrow_isEquivalence (x y : walkingIsomorphism.{0} SSet.{0}) :
    IsEnrichedEquivalence (homotopyBase SSet.{0}) (arrow x y) := by
  have h (x y : walkingIsomorphism.{0} SSet.{0}) :
      (λ_ (𝟙_ SSet.{0})).inv ≫ (arrow x y ⊗ₘ arrow y x) ≫ eComp SSet.{0} x y x =
        eId SSet.{0} x := by
    change (λ_ (𝟙_ SSet.{0})).inv ≫ (𝟙 (𝟙_ SSet.{0}) ⊗ₘ 𝟙 (𝟙_ SSet.{0})) ≫
      (λ_ (𝟙_ SSet.{0})).hom = 𝟙 (𝟙_ SSet.{0})
    simp
  exact isEnrichedEquivalence_of_inverse _ (arrow y x) (h x y) (h y x)

private theorem collapse_edge :
    WalkingArrow.desc (𝟙_ SSet.{0}) src tgt (arrow src tgt) ≫ collapse =
      identityEdge (D := point.{0} SSet.{0}) PUnit.unit :=
  WalkingArrow.ext (𝟙_ SSet.{0}) rfl rfl (by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = eId SSet.{0} (C := point.{0} SSet.{0}) PUnit.unit
    simp only [Category.comp_id]
    rfl)

/-- The cylinder `E` is good: the inclusion of its two ends is a cofibration. -/
example : (walkingCylinder hW d.i d.p).IsGood :=
  haveI := isExcellentModelCategory_kan.{0}.allCofibrant (𝟙_ SSet.{0})
  walkingCylinder_isGood hW d.i d.p hC

/-- The distinct objects of `[1]^~` are homotopic over the point through `E`. -/
example : src ≠ tgt ∧
    ∃ (hX : selectObject SSet.{0} src ≫ collapse =
        selectObject SSet.{0} (C := point.{0} SSet.{0}) PUnit.unit)
      (hY : selectObject SSet.{0} tgt ≫ collapse =
        selectObject SSet.{0} (C := point.{0} SSet.{0}) PUnit.unit),
      Nonempty ((walkingCylinderOver hW d.i d.p (D := point.{0} SSet.{0}) PUnit.unit).LeftHomotopy
        (Over.homMk (U := Over.mk (selectObject SSet.{0} (C := point.{0} SSet.{0}) PUnit.unit))
          (V := Over.mk collapse) (selectObject SSet.{0} src) hX)
        (Over.homMk (U := Over.mk (selectObject SSet.{0} (C := point.{0} SSet.{0}) PUnit.unit))
          (V := Over.mk collapse) (selectObject SSet.{0} tgt) hY)) :=
  ⟨walkingIsomorphism_source_ne_target SSet.{0},
    nonempty_leftHomotopy_over_of_isEnrichedEquivalence hW d.i d.p d.fac hInv collapse
      (arrow src tgt) (arrow_isEquivalence src tgt) PUnit.unit collapse_edge⟩

end CylinderExample

end Cylinders

end

end InvertibilityFibrantReductionExamples
