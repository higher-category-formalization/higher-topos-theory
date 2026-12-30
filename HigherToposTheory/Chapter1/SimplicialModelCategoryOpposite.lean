module

public import HigherToposTheory.Chapter1.EnrichedModelCategories
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.Enriched.Opposite
import all HigherToposTheory.Chapter1.SimplicialHomotopyColimitRealization

/-!
# Opposites of simplicial model categories

The original tensors and cotensors exchange roles. The enriched hom
comparison for the opposite pair of arrows is the original comparison
with the two pullback projections exchanged.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory.SimplicialHomotopyColimitRealization

namespace HigherToposTheory

universe u v w

attribute [local instance] kanQuillenModelCategory kanQuillen_isMonoidalModelCategory

set_option backward.isDefEq.respectTransparency false

variable {A : Type v} [Category.{w} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- The opposite model category has the opposite simplicial enrichment,
with tensors and cotensors exchanged. -/
theorem IsSimplicialModelCategory.op (hA : IsSimplicialModelCategory.{u} A) :
    IsSimplicialModelCategory.{u} Aᵒᵖ := by
  obtain ⟨⟨T⟩, ⟨R⟩, h⟩ := isEnrichedModelCategory_iff_pullbackComparison.1
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hA)
  apply isEnrichedModelCategory_iff_isSimplicialModelCategory.1
  apply isEnrichedModelCategory_iff_pullbackComparison.2
  refine ⟨⟨oppositeEnrichedTensors R⟩, ⟨oppositeEnrichedCotensors T⟩, ?_⟩
  intro X Y U V i p P hi hp
  let Q := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{u} Aᵒᵖ) i p
  let Q' := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{u} A) p.unop i.unop
  let e₀ := P.isPullback.isoPullback
  have he₀ : P.π ≫ e₀.hom = Q.π := by
    apply pullback.hom_ext
    · simp [e₀, Q]
    · simp [e₀, Q]
  let e₁ : Arrow.mk P.π ≅ Arrow.mk Q.π :=
    Arrow.isoMk (Iso.refl _) e₀ (by simpa using he₀.symm)
  let e := e₁ ≪≫ mappingComparison_op_arrowIso i p
  obtain ⟨hf, hw⟩ := h p.unop i.unop Q' ((cofibration_unop_iff _).2 hp) ((fibration_unop_iff _).2 hi)
  exact ⟨(fibration_iff _).2 (((fibrations _).arrow_mk_iso_iff e).2 ((fibration_iff _).1 hf)),
    fun ht ↦ ((trivialFibrations _).arrow_mk_iso_iff e).2 (hw
      (ht.symm.imp (weakEquivalences_unop_iff _).2 (weakEquivalences_unop_iff _).2))⟩

end HigherToposTheory
