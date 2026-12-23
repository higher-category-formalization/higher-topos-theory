module

import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.InvertibilityFibrantReduction

/-!
# Homotopic endpoints of an equivalence over simplicial sets

In the model structure on simplicial categories obtained from the excellent Kan–Quillen
model structure, the collapse `[1]^~ → [0]` is a trivial fibration. The arrow from the
source to the target of `[1]^~` is an equivalence sent to the identity of the point, so by
HTT Remark A.3.2.15 the two distinct objects are homotopic over the point through the
cylinder `E` of Remark A.3.2.14. By Remark A.3.2.13 the invertibility hypothesis for
simplicial sets is also its fibrant form.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace InvertibilityFibrantReductionExamples

noncomputable section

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

/-- The invertibility hypothesis for simplicial sets in its fibrant form (Remark A.3.2.13). -/
example : ∀ ⦃C : EnrichedCat.{0, 1, 0} SSet.{0}⦄ [IsFibrant C]
    (f : walkingArrow (𝟙_ SSet.{0}) ⟶ C), enrichedCofibrations SSet.{0} f →
    IsEnrichedEquivalence (homotopyBase SSet.{0})
      (f.map WalkingArrow.Obj.source WalkingArrow.Obj.target) →
    ∀ ⦃P : EnrichedCat.{0, 1, 0} SSet.{0}⦄ (h : walkingIsomorphism SSet.{0} ⟶ P) (j : C ⟶ P),
      IsPushout (walkingArrowToIsomorphism SSet.{0}) f h j →
        enrichedWeakEquivalences SSet.{0} j :=
  (invertibilityHypothesis_iff_fibrant hC hW).1 invertibilityHypothesis_kan

end

end InvertibilityFibrantReductionExamples
