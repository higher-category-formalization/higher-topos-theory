module

public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelComparison

import all HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementStability
import all HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelTests
import HigherToposTheory.Chapter1.CardinalFilteredLiftingClasses

/-! # Presentability and filtered colimits in the generated enlarged model -/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SmallObject

namespace HigherToposTheory.EnrichedModel.SharedSmallCore

universe w v u u'

variable {C : Type u} {D : Type u'} [Category.{w} C] [Category.{max w v} D]
  [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} D]
  {F : C ⥤ D} (h : SharedSmallCore F)
  [ModelCategory C] (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : h.rank ≤ κ)
  (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
  (hleft : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.left κ)
  (hright : ∀ b (a : (G b).toSet), IsCardinalPresentable a.1.right κ)
  (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C)

/-- Axiom (A1) for the actual generated enlargement. The two weak saturations
are those of the specified image families, and both families are already
small in the original universe. -/
theorem imageModelStructure_generators :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    IsLocallyPresentable.{max w v} D ∧
      (∀ b, Small.{w} (imageGenerators F (G b)).toSet) ∧
      cofibrations D = weakSaturation.{max w v} (imageGenerators F (G true)) ∧
      trivialCofibrations D = weakSaturation.{max w v} (imageGenerators F (G false)) := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := h.isCardinalLocallyPresentable_target
  have hD : IsLocallyPresentable.{max w v} D := ⟨⟨Cardinal.lift.{v, w} h.rank, inferInstance, inferInstance⟩⟩
  let G' := fun b ↦ imageGenerators F (G b)
  have hSmall (b : Bool) : Small.{w} (G' b).toSet :=
    small_of_surjective (imageGenerator_surjective (F := F) (G b))
  let (b : Bool) : IsSmall.{max w v} (G' b) := by
    have := hSmall b
    exact ⟨small_max_of_small.{w, v}⟩
  refine ⟨hD, hSmall, ?_, ?_⟩
  · exact (weakSaturation_eq_llp_rlp_of_isLocallyPresentable (G' true)).symm
  · rw [← fibrations_llp]
    exact (weakSaturation_eq_llp_rlp_of_isLocallyPresentable (G' false)).symm

/-- At the lifted original rank of the generator endpoints, the exact
enlarged weak-equivalence test is closed under filtered colimits of that
rank in the arrow category. -/
theorem imageModelStructure_weakEquivalences_cardinalFiltered
    (K : Type (max w v)) [SmallCategory K]
    [letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalFiltered K (Cardinal.lift.{v, w} κ)] :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    (weakEquivalences D).IsStableUnderColimitsOfShape K := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  let κ' := Cardinal.lift.{v, w} κ
  have : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := cardinalIterationOrderBot κ'
  let G' := fun b ↦ imageGenerators F (G b)
  let := h.imageGenerators_isCardinalForSmallObjectArgument κ hκ (G false) (hG false) (hleft false)
  have hSmall : Small.{w} (G' false).toSet :=
    small_of_surjective (imageGenerator_surjective (F := F) (G false))
  let : IsSmall.{max w v} (G' false) := ⟨small_max_of_small.{w, v}⟩
  have hLeft (b : Bool) : ∀ a : (G' b).toSet, IsCardinalPresentable a.1.left κ' := by
    rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    have := hleft b a
    exact h.isCardinalPresentable_obj κ hκ a.1.left
  have hRight (b : Bool) : ∀ a : (G' b).toSet, IsCardinalPresentable a.1.right κ' := by
    rintro ⟨⟨_, _, _⟩, ⟨a⟩⟩
    have := hright b a
    exact h.isCardinalPresentable_obj κ hκ a.1.right
  let d := SmallObject.functorialFactorizationData (G' false) κ'
  let R := rightFactor d
  let : d.Z.IsCardinalAccessible κ' :=
    isCardinalAccessible_smallObject_Z (G' false) κ' (hLeft false) (hRight false)
  let : R.IsCardinalAccessible κ' := rightFactor_accessible d
  let := R.preservesColimitsOfShape_of_isCardinalAccessible κ' K
  have : ObjectProperty.IsClosedUnderColimitsOfShape
      (fun f : Arrow D ↦ (G' true).rlp f.hom) K :=
    isClosedUnderColimitsOfShape_rlp_of_isCardinalPresentable
      (G' true) κ' (hLeft true) (hRight true) K
  have test (f : Arrow D) : weakEquivalences D f.hom ↔ (G' true).rlp (R.obj f).hom := Iff.rfl
  have : ObjectProperty.IsClosedUnderColimitsOfShape
      (fun f : Arrow D ↦ weakEquivalences D f.hom) K := by
    constructor
    rintro f ⟨p⟩
    apply (test f).2
    exact ObjectProperty.prop_of_isColimit (fun g : Arrow D ↦ (G' true).rlp g.hom)
      (isColimitOfPreserves R p.isColimit) (fun j ↦ (test _).1 (p.prop_diag_obj j))
  exact isStableUnderColimitsOfShape_of_arrow (weakEquivalences D) K

/-- Axiom (A3) holds at the full enlarged size when the common source rank
and the generator endpoints are finitely presentable. -/
theorem imageModelStructure_weakEquivalences_filtered_of_aleph0 (hω : κ = Cardinal.aleph0.{w}) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    (weakEquivalences D).IsStableUnderFilteredColimits.{max w v, max w v} := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  constructor
  intro K _ _
  have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : Fact (Cardinal.aleph0.{max w v}).IsRegular := Cardinal.fact_isRegular_aleph0
  have hEq : Cardinal.lift.{v, w} κ = Cardinal.aleph0 := by rw [hω, Cardinal.lift_aleph0]
  have cast {a b : Cardinal.{max w v}} [Fact a.IsRegular] [Fact b.IsRegular] (hab : a = b) :
      IsCardinalFiltered K a → IsCardinalFiltered K b := by
    subst b
    exact id
  have : IsCardinalFiltered K (Cardinal.lift.{v, w} κ) :=
    cast hEq.symm ((isCardinalFiltered_aleph0_iff K).2 inferInstance)
  exact h.imageModelStructure_weakEquivalences_cardinalFiltered κ hκ G hG hleft hright hI hJ K

/-- The source model's ordinary filtered-colimit axiom transfers to actual
colimits of original-small diagrams mapped from the source. -/
theorem imageModelStructure_weakEquivalences_mappedFilteredColimit
    (hOld : (weakEquivalences C).IsStableUnderFilteredColimits.{w, w})
    {K : Type w} [SmallCategory K] [CategoryTheory.IsFiltered K]
    {X Y : K ⥤ C} (f : X ⟶ Y) {cX : Cocone X} {cY : Cocone Y} (hX : IsColimit cX)
    (hY : IsColimit cY) :
    letI := h.imageModelStructure κ hκ G hG hleft hright hI hJ
    letI := h.preservesColimits
    (∀ k, weakEquivalences D (F.map (f.app k))) →
      weakEquivalences D ((isColimitOfPreserves F hX).desc
        (Cocone.mk (F.obj cY.pt) (Functor.whiskerRight f F ≫ (F.mapCocone cY).ι))) := by
  let := h.imageModelStructure κ hκ G hG hleft hright hI hJ
  let := h.preservesColimits
  intro hF
  have hold₀ (k : K) : weakEquivalences C (f.app k) :=
    (h.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ (f.app k)).1.1 (hF k)
  let := hOld
  let g := hX.desc (Cocone.mk cY.pt (f ≫ cY.ι))
  have hg : weakEquivalences C g := MorphismProperty.colimitsOfShape_le
    (W := weakEquivalences C) g ⟨X, Y, cX, cY, hX, hY, f, hold₀⟩
  have hmap : weakEquivalences D (F.map g) :=
    (h.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ g).1.2 hg
  have heq : (isColimitOfPreserves F hX).desc
      (Cocone.mk (F.obj cY.pt) (Functor.whiskerRight f F ≫ (F.mapCocone cY).ι)) = F.map g := by
    apply (isColimitOfPreserves F hX).hom_ext
    intro k
    rw [(isColimitOfPreserves F hX).fac]
    change F.map (f.app k) ≫ F.map (cY.ι.app k) = F.map (cX.ι.app k) ≫ F.map g
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (hX.fac (Cocone.mk cY.pt (f ≫ cY.ι)) k).symm
  exact heq.symm ▸ hmap

end HigherToposTheory.EnrichedModel.SharedSmallCore
