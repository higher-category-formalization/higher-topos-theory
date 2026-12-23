module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEnrichedAction
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory Limits MonoidalCategory
  MonoidalClosed SSet
open scoped Simplicial MonoidalCategory CategoryTheory.MonoidalClosed

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def sharpUnitIso : sharp.obj (𝟙_ SSet.{u}) ≅ 𝟙_ MarkedSSet.{u} := by
  let : PreservesLimits sharp.{u} := sharpAdjunction.rightAdjoint_preservesLimits
  exact ((isTerminalTensorUnit (C := SSet.{u})).isTerminalObj sharp).uniqueUpToIso
    (isTerminalTensorUnit (C := MarkedSSet.{u}))

/-- Maximal marking and taking the marked core identify maps from the two tensor units. -/
def sharpHomFromUnitEquiv (M : MarkedSSet.{u}) :
    (𝟙_ MarkedSSet.{u} ⟶ M) ≃ (𝟙_ SSet.{u} ⟶ markedCoreFunctor.obj M) :=
  (sharpUnitIso.symm.homCongr (Iso.refl M)).trans (sharpCoreAdjunction.homEquiv _ _)

/-- The unit comparison is the unit of the lax monoidal marked-core functor. -/
theorem sharpHomFromUnitEquiv_eq (M : MarkedSSet.{u}) (f : 𝟙_ MarkedSSet.{u} ⟶ M) :
    sharpHomFromUnitEquiv M f = Functor.LaxMonoidal.ε markedCoreFunctor.{u} ≫ markedCoreFunctor.map f := by
  let C := markedCoreFunctor.{u}
  let adj := sharpCoreAdjunction.{u}
  let : PreservesLimits C := adj.rightAdjoint_preservesLimits
  have t : IsTerminal (C.obj (𝟙_ MarkedSSet.{u})) :=
    (isTerminalTensorUnit (C := MarkedSSet.{u})).isTerminalObj C
  have h : adj.homEquiv _ _ sharpUnitIso.hom = Functor.LaxMonoidal.ε C := t.hom_ext _ _
  change adj.homEquiv _ _ ((sharpUnitIso.hom ≫ f) ≫ 𝟙 M) = _
  rw [Category.comp_id, adj.homEquiv_naturality_right, h]

/-- The sharp enrichment has the original ordinary marked morphisms. -/
instance sharpEnrichmentOrdinary : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} :=
  TransportEnrichment.enrichedOrdinaryCategory MarkedSSet.{u} markedCoreFunctor.{u}
    sharpHomFromUnitEquiv sharpHomFromUnitEquiv_eq

private theorem sharpEnrichment_homEquiv_eq {X Y : SharpEnrichment.{u}} (f : X ⟶ Y) :
    eHomEquiv SSet.{u} f = Functor.LaxMonoidal.ε markedCoreFunctor.{u} ≫
      markedCoreFunctor.map (eHomEquiv MarkedSSet.{u} (X := (show MarkedSSet.{u} from X))
        (Y := (show MarkedSSet.{u} from Y)) f) :=
  sharpHomFromUnitEquiv_eq _ _

/-- Whiskering in the sharp enrichment is the actual marked precomposition
map followed by taking the marked core. -/
theorem sharpEnrichment_eHomWhiskerRight {X Y : SharpEnrichment.{u}} (f : X ⟶ Y)
    (Z : SharpEnrichment.{u}) :
    eHomWhiskerRight SSet.{u} f Z = markedCoreFunctor.map
      ((MonoidalClosed.pre (C := MarkedSSet.{u}) (show (X : MarkedSSet.{u}) ⟶ Y from f)).app (show MarkedSSet.{u} from Z)) := by
  let C := markedCoreFunctor.{u}
  let X' : MarkedSSet.{u} := X
  let Y' : MarkedSSet.{u} := Y
  let Z' : MarkedSSet.{u} := Z
  have h := enrichedOrdinaryCategorySelf_eHomWhiskerRight
    (C := MarkedSSet.{u}) (show X' ⟶ Y' from f) Z'
  rw [← h, eHomWhiskerRight, eHomWhiskerRight, sharpEnrichment_homEquiv_eq]
  change (λ_ _).inv ≫ (Functor.LaxMonoidal.ε C ≫ C.map (eHomEquiv MarkedSSet.{u} _)) ▷ _ ≫
    Functor.LaxMonoidal.μ C _ _ ≫ C.map (eComp MarkedSSet.{u} X' Y' Z') = C.map _
  rw [comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc, ← C.map_comp, ← C.map_comp]

/-- Whiskering in the sharp enrichment is the actual marked postcomposition
map followed by taking the marked core. -/
theorem sharpEnrichment_eHomWhiskerLeft (X : SharpEnrichment.{u}) {Y Z : SharpEnrichment.{u}}
    (f : Y ⟶ Z) : eHomWhiskerLeft SSet.{u} X f = markedCoreFunctor.map
      ((ihom (show MarkedSSet.{u} from X)).map (show (Y : MarkedSSet.{u}) ⟶ Z from f)) := by
  let C := markedCoreFunctor.{u}
  let X' : MarkedSSet.{u} := X
  let Y' : MarkedSSet.{u} := Y
  let Z' : MarkedSSet.{u} := Z
  have h := enrichedOrdinaryCategorySelf_eHomWhiskerLeft
    (C := MarkedSSet.{u}) X' (show Y' ⟶ Z' from f)
  rw [← h, eHomWhiskerLeft, eHomWhiskerLeft, sharpEnrichment_homEquiv_eq]
  change (ρ_ _).inv ≫ _ ◁ (Functor.LaxMonoidal.ε C ≫ C.map (eHomEquiv MarkedSSet.{u} _)) ≫
    Functor.LaxMonoidal.μ C _ _ ≫ C.map (eComp MarkedSSet.{u} X' Y' Z') = C.map _
  rw [whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc, ← C.map_comp, ← C.map_comp]

end

end HigherToposTheory.MarkedSSet
