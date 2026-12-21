module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedAddObject
public import Mathlib.CategoryTheory.Limits.Comma

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open HigherToposTheory
open HigherToposTheory.EnrichedModel.FilteredEnrichedColimits

namespace HigherToposTheory.EnrichedModel

universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [HasColimitsOfSize.{w,w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]

local instance enrichedHasFilteredColimits (J : Type w) [SmallCategory J] [IsFiltered J] :
    HasColimitsOfShape J (EnrichedCat.{w,u,w} V) :=
  ⟨fun F ↦ ⟨_, enrichedIsColimit F⟩⟩

variable [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]

/-- The directed Arrow-colimit field of perfectness, at the universe of recognition. -/
theorem enrichedWeakEquivalences_arrowColimit
    {J : Type w} [PartialOrder J] [IsFiltered J]
    {D : J ⥤ Arrow (EnrichedCat.{w,u,w} V)} {c : Cocone D}
    (hc : IsColimit c) (hD : ∀ j, enrichedWeakEquivalences V (D.obj j).hom) :
    enrichedWeakEquivalences V c.pt.hom := by
  let η : D ⋙ Arrow.leftFunc ⟶ D ⋙ Arrow.rightFunc :=
    { app j := (D.obj j).hom
      naturality _ _ f := Arrow.w (D.map f) }
  exact enrichedWeakEquivalences_colimitComparison η hD
    (isColimitOfPreserves Arrow.leftFunc hc) (isColimitOfPreserves Arrow.rightFunc hc)
    c.pt.hom (fun j ↦ Arrow.w (c.ι.app j))

end HigherToposTheory.EnrichedModel
