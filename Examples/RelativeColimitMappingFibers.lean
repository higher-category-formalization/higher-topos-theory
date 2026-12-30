module

import HigherToposTheory.Chapter4.RelativeColimitMappingFibers
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-! Over the terminal simplicial set the relative mapping-space criterion recovers the absolute
criterion of HTT Lemma 4.2.4.3. Undercategories of a terminal simplicial set are terminal, so
every restriction of strict fibers in the base is an isomorphism, hence a trivial Kan fibration.
The packaged relative criterion then reduces the `terminal.from C`-colimit condition to the
mapping-space comparisons, and HTT Example 4.3.1.3 identifies that condition with being a
colimit diagram. The result agrees with
`isColimitDiagram_iff_hasSimplicialHomotopyInverse_colimitMappingSpaceComposition`. -/

open CategoryTheory Limits MorphismProperty
open HigherToposTheory
open scoped Simplicial

noncomputable section

universe u

private def isTerminalUndercategory {K : SSet.{u}} (r : K ⟶ ⊤_ SSet.{u}) :
    IsTerminal (simplicialUndercategory r) := by
  refine IsTerminal.ofUniqueHom
    (fun T ↦ (simplicialUndercategoryHomEquiv r T).symm
      ⟨terminal.from _, terminalIsTerminal.hom_ext _ _⟩) fun T z ↦ ?_
  apply (simplicialUndercategoryHomEquiv r T).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact terminalIsTerminal.hom_ext _ _

/-- A strict fiber of an undercategory of the terminal simplicial set is terminal. -/
private def isTerminalUndercategoryFiber {K : SSet.{u}} (r : K ⟶ ⊤_ SSet.{u})
    (w : (Δ[0] : SSet.{u}) ⟶ ⊤_ SSet.{u}) : IsTerminal (simplicialUndercategoryFiber r w) :=
  IsTerminal.ofUniqueHom
    (fun T ↦ pullback.lift ((isTerminalUndercategory r).from T)
      (SSet.stdSimplex.isTerminalObj₀.from T) (terminalIsTerminal.hom_ext _ _))
    fun _ _ ↦ pullback.hom_ext ((isTerminalUndercategory r).hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The relative mapping-space criterion over `⊤_ SSet` gives the absolute criterion of HTT
Lemma 4.2.4.3. -/
example {K C : SSet.{u}} [C.Quasicategory] (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram p ↔ ∀ y : C _⦋0⦌,
      LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
        (colimitMappingSpaceComposition p y) := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (SSet.quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from C) :=
    (SSet.quasicategory_iff_innerFibration C).1 inferInstance
  have htriv : ∀ y : C _⦋0⦌, trivialKanFibrations
      (simplicialUndercategoryFiberRestrict (p ≫ terminal.from C) (simplicialJoinInl K Δ[0])
        (SSet.const y ≫ terminal.from C)) := fun y ↦ by
    have : IsIso (simplicialUndercategoryFiberRestrict (p ≫ terminal.from C)
        (simplicialJoinInl K Δ[0]) (SSet.const y ≫ terminal.from C)) :=
      isIso_of_isTerminal (isTerminalUndercategoryFiber _ _) (isTerminalUndercategoryFiber _ _) _
    exact MorphismProperty.of_isIso _ _
  rw [← isRelativeColimitDiagram_terminal_iff]
  change IsPRelativeColimitDiagram (terminal.from C) p ↔ _
  rw [isPRelativeColimitDiagram_iff_colimitMappingSpaceComposition_of_baseFibers _ p
      (fun y ↦ Or.inl (htriv y))]
  exact forall_congr' fun y ↦ ⟨fun h ↦ h (htriv y), fun h _ ↦ h⟩

end
