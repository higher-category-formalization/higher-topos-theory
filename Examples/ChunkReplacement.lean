module

import HigherToposTheory.Chapter3.EnrichedModel.ChunkReplacement
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow
import HigherToposTheory.Chapter1.KanModelStructure

/-!
# A small simplicial category as the bifibrant part of a chunk

HTT Lemma A.3.4.6 for Kan complexes. The source is the simplicially enriched
walking arrow whose only nonidentity mapping space is the simplex `Δ[1]`,
with two distinct objects and an empty mapping space in the reverse direction.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open scoped Simplicial
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.ChunkReplacement

noncomputable section

attribute [local instance] kanQuillenModelCategory

local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory.{0}

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorLeft X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorLeft X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorLeft X)
  inferInstance

local instance (X : SSet.{0}) : PreservesColimit (Functor.empty.{0} SSet.{0}) (tensorRight X) :=
  have := isExcellentModelCategory_kan.{0}.preservesColimits_tensorRight X
  have := preservesColimitsOfSize_shrink.{0, 0, 0, 0} (tensorRight X)
  inferInstance

/-- Excellence alone yields the monoidal model structure and the limits used by the
chunk condition. -/
example : IsMonoidalModelCategory SSet.{0} :=
  isExcellentModelCategory_kan.{0}.isMonoidalModelCategory

example : HasLimitsOfSize.{0, 0} SSet.{0} :=
  isExcellentModelCategory_kan.{0}.hasLimitsOfSize₀

/-- The simplicial walking arrow on `Δ[1]`. -/
abbrev Arrow₁ : Type := WalkingArrow.Obj.{0} (Δ[1] : SSet.{0})

/-- The two objects are distinct and the forward mapping space is `Δ[1]`. -/
example : (WalkingArrow.Obj.source : Arrow₁) ≠ WalkingArrow.Obj.target := by
  intro h; cases h

example : ((WalkingArrow.Obj.source : Arrow₁) ⟶[SSet.{0}] (WalkingArrow.Obj.target : Arrow₁)) =
    Δ[1] :=
  rfl

/-- The enriched Yoneda embedding supplies the first step of the printed proof. -/
example : RepresentableEmbedding SSet.{0} :=
  representableEmbedding SSet.{0} isExcellentModelCategory_kan.{0}

/-- Lemma A.3.4.6 applied to the simplicial walking arrow on `Δ[1]`. -/
example (hChunk : ChunkEnlargement SSet.{0}) :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : EnrichedOrdinaryCategory SSet.{0} A)
      (_ : ModelCategory A),
      IsCombinatorialModelCategory.{0} A ∧ IsEnrichedModelCategory SSet.{0} A ∧
      ∃ U : ObjectProperty A, EnrichedChunk.IsChunk SSet.{0} U ∧
        ∃ F : EnrichedFunctor SSet.{0} Arrow₁ (bifibrantPart U).FullSubcategory,
          letI := isExcellentModelCategory_kan.{0}.weakEquivalences_isMonoidal
          IsEnrichedWeakEquivalence (homotopyBase SSet.{0}) (weakEquivalences SSet.{0}) F :=
  exists_enrichedWeakEquivalence_bifibrantChunk isExcellentModelCategory_kan hChunk Arrow₁

/-- The functor into the bifibrant part acts on the forward mapping space by
the original map. -/
example {A : Type 1} [Category.{0} A] [EnrichedOrdinaryCategory SSet.{0} A]
    [ModelCategory A] (Y : EnrichedFunctor SSet.{0} Arrow₁ A) (U : ObjectProperty A)
    (hU : ∀ x, U (Y.obj x)) (hY : ∀ x, IsCofibrant (Y.obj x) ∧ IsFibrant (Y.obj x)) :
    (toBifibrantPart Y U hU hY).map WalkingArrow.Obj.source WalkingArrow.Obj.target =
      Y.map WalkingArrow.Obj.source WalkingArrow.Obj.target :=
  rfl

end

end HigherToposTheory.Examples.ChunkReplacement
