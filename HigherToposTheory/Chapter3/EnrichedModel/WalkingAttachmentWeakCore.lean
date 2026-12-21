module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentDesc
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingComparisonMap
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingStageWeakEquivalence
public import HigherToposTheory.Chapter3.EnrichedModel.FilteredEnrichedWeakEquivalences

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

set_option backward.isDefEq.respectTransparency false
attribute [local instance] enrichedCategory

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorLeft K) :=
  preservesSmallestColimits_of_preservesColimits (tensorLeft K)

noncomputable section

variable {S T : V} {C D : EnrichedCat.{w,u,w} V}
    (i : S ⟶ T) (p : walkingArrow S ⟶ C) (f : C ⟶ D)

theorem compareAttachment_comm :
    walkingArrowMap i ≫ attachmentNew i (p ≫ f) = p ≫ (f ≫ attachmentOld i (p ≫ f)) :=
  (attachment_comm i (p ≫ f)).trans (Category.assoc _ _ _)

abbrev comparisonTarget : Over (inferInstance : EnrichedCategory V C) (enrichment i (attaching (p ≫ f))) f.obj :=
  toOver (f ≫ attachmentOld i (p ≫ f))

theorem comparisonGenerator_restrict :
    i ≫ generator i (attaching (p ≫ f)) =
      attaching p ≫ (comparisonTarget i p f).map (src p) (tgt p) := by
  exact (generator_restrict i (attaching (p ≫ f))).trans (Category.assoc _ _ _)

abbrev comparisonOver : Over (enrichment i (attaching p)) (enrichment i (attaching (p ≫ f))) f.obj :=
  desc (comparisonTarget i p f) (generator i (attaching (p ≫ f)))
    (comparisonGenerator_restrict i p f)

def compareAttachment : attachment i p ⟶ attachment i (p ≫ f) where
  obj := f.obj
  map := (comparisonOver i p f).map
  map_id := (comparisonOver i p f).id
  map_comp := (comparisonOver i p f).comp

theorem compareAttachment_hom (x y : C) :
    (compareAttachment i p f).map x y = (rowComparison (toOver f) i (attaching p) x).app y := by
  exact map_eq_rowComparison (F := toOver f) (i := i) (h := attaching p) (comparisonOver i p f)
    (oldHom_liftRow (comparisonTarget i p f) _ (comparisonGenerator_restrict i p f))
    (generator_liftRow (comparisonTarget i p f) _ (comparisonGenerator_restrict i p f)) x y

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]
  (allCofibrant : ∀ K : V, IsCofibrant K)
  (productCof : ∀ (P Q : Arrow V), Cofibration P.hom → Cofibration Q.hom → Cofibration (P □ Q).hom)
  [Cofibration i]

include allCofibrant productCof in
theorem compareAttachment_weak (hf : enrichedWeakEquivalences V f) :
    enrichedWeakEquivalences V (compareAttachment i p f) := by
  constructor
  · intro x y
    rw [compareAttachment_hom]
    exact rowComparison_weak (toOver f) i (attaching p) allCofibrant productCof hf.1 x y
  · constructor
    intro y
    obtain ⟨x, ⟨e⟩⟩ := hf.2.mem_essImage (show D from y)
    exact ⟨x, ⟨(forgetHo (attachmentOld i (p ≫ f))).mapIso e⟩⟩


end

end HigherToposTheory.EnrichedModel.WalkingRightModule
