module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedFibrations
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.KanLocalFibrations
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

/-!
# Fibrant simplicial categories and fibrations over fibrant targets

HTT Theorem A.3.2.24 for simplicial sets with the Kan–Quillen model structure and the
Cartesian product, in the model structure obtained from `isExcellentModelCategory_kan`:

* for every simplicial set `K`, the walking arrow `[1]_K` is fibrant exactly when `K` is a
  Kan complex. For `K = Δ¹` it is not fibrant;
* the walking isomorphism and the point are fibrant;
* the collapse `[1]^~ → [0]` is a fibration. The inclusion `[0] → [1]^~` of the source is
  not a fibration, although its maps of mapping objects are fibrations between fibrant
  categories: its target object is not reached by lifting an equivalence.
-/

open CategoryTheory MonoidalCategory HomotopicalAlgebra Limits SSet
open HigherToposTheory HigherToposTheory.EnrichedModel
open scoped Simplicial

namespace EnrichedFibrationsExamples

attribute [local instance] enrichedCategory kanQuillenModelCategory isMonoidal_weakEquivalences_kan
  preservesColimits_tensorLeft_sset preservesColimits_tensorRight_sset

local instance (X : SSet.{0}) : IsCofibrant X :=
  (modelCategoryQuillen.cofibration_iff _).mpr inferInstance

private theorem unit_isFibrant : IsFibrant (𝟙_ SSet.{0}) :=
  (isFibrant_iff_of_isTerminal (𝟙 (𝟙_ SSet.{0}))
    CartesianMonoidalCategory.isTerminalTensorUnit).2 inferInstance

/-- The empty simplicial set is a Kan complex: a horn has a vertex. -/
private theorem initial_isFibrant : IsFibrant (⊥_ SSet.{0}) :=
  KanComplex.iff.2 fun _ i f _ ↦
    ((initial.to ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})).app _
      (yonedaEquiv (f _ (Fin.succAbove_ne i 0)))).property.elim

/-- HTT Theorem A.3.2.24 (1) for the walking arrows: `[1]_K` is fibrant exactly when `K` is a
Kan complex. -/
theorem isFibrant_walkingArrow_iff (K : SSet.{0}) :
    (letI := isExcellentModelCategory_kan.{0}.enrichedModel;
      IsFibrant (walkingArrow (V := SSet.{0}) K)) ↔ K.KanComplex := by
  rw [isExcellentModelCategory_kan.isFibrant_iff_isLocallyFibrant]
  refine ⟨fun h ↦ h WalkingArrow.Obj.source WalkingArrow.Obj.target, fun hK x y ↦ ?_⟩
  cases x <;> cases y
  · exact unit_isFibrant
  · exact hK
  · exact initial_isFibrant
  · exact unit_isFibrant

/-- The walking arrow on the non-Kan complex `Δ¹` is not fibrant, the walking arrow on the
terminal simplicial set is. -/
example : (letI := isExcellentModelCategory_kan.{0}.enrichedModel;
      ¬ IsFibrant (walkingArrow (V := SSet.{0}) Δ[1])) ∧
    (letI := isExcellentModelCategory_kan.{0}.enrichedModel;
      IsFibrant (walkingArrow (V := SSet.{0}) (𝟙_ SSet.{0}))) :=
  ⟨fun h ↦ not_kanComplex_stdSimplex_one ((isFibrant_walkingArrow_iff _).1 h),
    (isFibrant_walkingArrow_iff _).2 unit_isFibrant⟩

private noncomputable abbrev Iso1 := walkingIsomorphism.{0} SSet.{0}
private noncomputable abbrev Pt := point.{0} SSet.{0}
private abbrev src : Iso1 := WalkingIsomorphismObject.source
private abbrev tgt : Iso1 := WalkingIsomorphismObject.target

private noncomputable abbrev arrow (x y : Iso1) : 𝟙_ SSet.{0} ⟶ (x ⟶[SSet.{0}] y) :=
  𝟙 (𝟙_ SSet.{0})

private theorem arrow_isEquivalence (x y : Iso1) :
    IsEnrichedEquivalence (homotopyBase SSet.{0}) (arrow x y) := by
  have h (x y : Iso1) :
      (λ_ (𝟙_ SSet.{0})).inv ≫ (arrow x y ⊗ₘ arrow y x) ≫ eComp SSet.{0} x y x =
        eId SSet.{0} x := by
    change (λ_ (𝟙_ SSet.{0})).inv ≫ (𝟙 (𝟙_ SSet.{0}) ⊗ₘ 𝟙 (𝟙_ SSet.{0})) ≫
      (λ_ (𝟙_ SSet.{0})).hom = 𝟙 (𝟙_ SSet.{0})
    simp
  exact isEnrichedEquivalence_of_inverse _ (arrow y x) (h x y) (h y x)

private noncomputable abbrev collapse : Iso1 ⟶ Pt := walkingIsomorphismToPoint SSet.{0}

private noncomputable abbrev atSource : Pt ⟶ Iso1 := selectObject SSet.{0} src

private theorem unit_subsingleton (f g : 𝟙_ SSet.{0} ⟶ 𝟙_ SSet.{0}) : f = g :=
  CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext f g

private theorem pt_isFibrant : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    IsFibrant Pt :=
  isExcellentModelCategory_kan.isFibrant_of_isLocallyFibrant _ fun _ _ ↦ unit_isFibrant

private theorem iso_isFibrant : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    IsFibrant Iso1 :=
  isExcellentModelCategory_kan.isFibrant_of_isLocallyFibrant _ fun _ _ ↦ unit_isFibrant

/-- The walking isomorphism is fibrant and its collapse to the point is a fibration. The
inclusion of the source is not a fibration, although its maps of mapping objects are
fibrations and both categories are fibrant. -/
example : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    IsFibrant Iso1 ∧ Fibration collapse ∧ HasHomFibrations atSource ∧ ¬ Fibration atSource := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  refine ⟨iso_isFibrant, ?_, fun _ _ ↦ inferInstanceAs (Fibration (𝟙 (𝟙_ SSet.{0}))), ?_⟩
  · refine (isExcellentModelCategory_kan.fibration_iff_isLocalFibration collapse pt_isFibrant).2
      ((isLocalFibration_iff_hasEquivalenceLifts _ collapse fun _ _ ↦ unit_isFibrant).2
        ⟨fun _ _ ↦ inferInstanceAs (Fibration (𝟙 (𝟙_ SSet.{0}))), fun x _ _ _ ↦
          ⟨x, rfl, arrow x x, arrow_isEquivalence _ _, unit_subsingleton _ _⟩⟩)
  · intro hF
    have hl := ((isLocalFibration_iff_hasEquivalenceLifts _ atSource fun _ _ ↦ unit_isFibrant).1
      ((isExcellentModelCategory_kan.fibration_iff_isLocalFibration atSource iso_isFibrant).1
        hF)).2
    obtain ⟨_, hx, _⟩ := hl PUnit.unit tgt (arrow src tgt) (arrow_isEquivalence _ _)
    exact walkingIsomorphism_source_ne_target SSet.{0} hx

end EnrichedFibrationsExamples
