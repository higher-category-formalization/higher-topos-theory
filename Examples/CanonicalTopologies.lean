module

import all Examples.UniversalColimits
import all Examples.ColimitTransformations
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter2.InitialFinalObjects

/-! Witnesses for HTT Definition 6.2.4.1 and Proposition 6.2.4.2.

The terminal quasicategory `Δ[0]` has pullbacks, universal colimits and colimits of every shape
(private helpers of `Examples/ColimitTransformations` and `Examples/UniversalColimits`, reached
through `import all`), and the identity carries pullback squares to pullback squares. So the
canonical topology relative to the identity of `Δ[0]` exists. In it the empty sieve covers: the
empty coproduct maps to the point by an effective epimorphism, since every monomorphism of `Δ[0]`
is an equivalence. Hence this topology is not the trivial one of HTT Example 6.2.2.2.

The statement is also instantiated with large ∞-categories in `SSet.{u+1}` and smallness measured
in `Type u`, the Book's convention for `spaces.{u}`: the terminal quasicategory of `SSet.{u+1}`
meets all hypotheses with `w = u`. The helpers of `Examples/UniversalColimits` and
`Examples/ColimitTransformations` are stated for `SSet.{0}`; their arguments are repeated below
for every universe. A non-thin model (an ∞-topos with universal colimits) is not yet available in
the Book. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples

noncomputable section

/-- The vertex of the terminal quasicategory. -/
private abbrev pt : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The canonical topology relative to the identity of `Δ[0]`. -/
private def canonicalPoint : InfinityGrothendieckTopology (Δ[0] : SSet.{0}) :=
  canonicalInfinityGrothendieckTopology.{0} (𝟙 _) (hasUniversalColimitsOfShape_point Δ[0]).1
    (fun σ hσ ↦ by rwa [Category.comp_id]) (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (fun _ _ ↦ hasUniversalColimitsOfShape_point _)
    (fun _ _ ↦ exists_isInfinityColimit_point)

/-- The empty sieve on the point is a canonical covering relative to the identity of `Δ[0]`. -/
example : IsCanonicalCovering.{0} (𝟙 (Δ[0] : SSet.{0})) (⊥ : Sieve (HomotopyCategory.mk pt)) :=
  (isCanonicalCovering_iff_forall_isIso _ (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (fun _ _ ↦ hasUniversalColimitsOfShape_point _)
    (fun _ _ ↦ exists_isInfinityColimit_point) _).2 fun _ _ ↦ isIso_homMk_point _

/-- The canonical topology relative to the identity of `Δ[0]` is not the trivial topology: the
empty sieve covers in the first but not in the second. -/
example : canonicalPoint ≠ trivialInfinityGrothendieckTopology (Δ[0] : SSet.{0}) := by
  intro h
  have hbot : (⊥ : ObjectSieve pt) ∈ canonicalPoint.sieves pt := by
    rw [canonicalPoint, mem_canonicalInfinityGrothendieckTopology_iff, OrderIso.map_bot]
    exact (isCanonicalCovering_iff_forall_isIso.{0} _ (hasUniversalColimitsOfShape_point _)
      exists_isInfinityColimit_point (fun _ _ ↦ hasUniversalColimitsOfShape_point _)
      (fun _ _ ↦ exists_isInfinityColimit_point) _).2 fun _ _ ↦ isIso_homMk_point _
  rw [h] at hbot
  have hEq : (⊥ : ObjectSieve pt) = ⊤ := hbot
  exact InfinitySieve.bot_obj (HomotopyCategory.mk (overcategoryVertex (SSet.Edge.id pt)))
    (hEq ▸ InfinitySieve.top_obj _)

/-! ### Large ∞-categories: `SSet.{u+1}` with `Type u`-small coproducts -/

/-- The internal hom `Fun(Δ¹, Δ[0])` of `SSet.{u}` is terminal. -/
private def isTerminal_ihom_pointU : IsTerminal ((ihom (Δ[1] : SSet.{u})).obj Δ[0]) := by
  refine IsTerminal.ofUniqueHom (fun Y ↦ curry (stdSimplex.isTerminalObj₀.from _)) fun Y f ↦ ?_
  apply uncurry_injective
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Every cone into a terminal simplicial set is a colimit diagram. -/
private theorem isColimitDiagram_of_isTerminalU {K T : SSet.{u}} (hT : IsTerminal T)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ T) : IsColimitDiagram q := by
  have hUnder : IsTerminal (simplicialUndercategory (simplicialJoinInl K Δ[0] ≫ q)) := by
    refine IsTerminal.ofUniqueHom
      (fun Y ↦ (simplicialUndercategoryHomEquiv _ Y).symm ⟨hT.from _, hT.hom_ext _ _⟩)
      fun Y z ↦ ?_
    apply (simplicialUndercategoryHomEquiv _ Y).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (hT.hom_ext _ _)
  dsimp only [IsColimitDiagram, IsInfinityColimit]
  rw [isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection]
  have hUnder2 : IsTerminal
      (simplicialUndercategory
        (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ q)).symm
          ⟨q, rfl⟩) : (Δ[0] : SSet.{u}) ⟶ _)) := by
    refine IsTerminal.ofUniqueHom
      (fun Y ↦ (simplicialUndercategoryHomEquiv _ Y).symm ⟨hUnder.from _, hUnder.hom_ext _ _⟩)
      fun Y z ↦ ?_
    apply (simplicialUndercategoryHomEquiv _ Y).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (hUnder.hom_ext _ _)
  let : IsIso (simplicialUndercategoryProjection
      (SSet.const ((simplicialUndercategoryVertexEquiv (simplicialJoinInl K Δ[0] ≫ q)).symm
        ⟨q, rfl⟩) : (Δ[0] : SSet.{u}) ⟶ _)) :=
    isIso_of_isTerminal hUnder2 hUnder _
  exact trivialKanFibrations.of_isIso _

/-- `Δ[0]` of `SSet.{u}` has universal colimits of every shape. -/
private theorem hasUniversalColimitsOfShape_pointU (K : SSet.{u}) :
    HasUniversalColimitsOfShape K (Δ[0] : SSet.{u}) := by
  have hp : IsCartesianFibration (arrowEndpoint (Δ[0] : SSet.{u}) 1) := by
    let : IsIso (arrowEndpoint (Δ[0] : SSet.{u}) 1) :=
      isIso_of_isTerminal isTerminal_ihom_pointU stdSimplex.isTerminalObj₀ _
    exact isCartesianFibration_of_isIso (arrowEndpoint (Δ[0] : SSet.{u}) 1)
  refine ⟨hp, fun f g _ q _ ↦ ?_⟩
  have hFib : IsTerminal (fixedTargetArrowFiber (edgeEndpointPoint f 0)) := by
    refine IsTerminal.ofUniqueHom
      (fun Y ↦ pullback.lift (isTerminal_ihom_pointU.from Y) (stdSimplex.isTerminalObj₀.from Y)
        (stdSimplex.isTerminalObj₀.hom_ext _ _))
      fun Y z ↦ pullback.hom_ext (isTerminal_ihom_pointU.hom_ext _ _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact isColimitDiagram_of_isTerminalU hFib (q ≫ g)

/-- Every diagram in `Δ[0]` of `SSet.{u}` has a colimit. -/
private theorem exists_isInfinityColimit_pointU {K : SSet.{u}} (d : K ⟶ (Δ[0] : SSet.{u})) :
    ∃ c, IsInfinityColimit d c := by
  let q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.from _
  have hq : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q = d := stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact isColimitDiagram_of_isTerminalU stdSimplex.isTerminalObj₀ q

/-- The simplices of `Δ[0]` of `SSet.{u+1}` form `u`-small sets: there is one in each degree. -/
private instance : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun n ↦
  small_of_injective (f := fun _ : (Δ[0] : SSet.{u + 1}).obj n ↦ PUnit.unit.{u + 1})
    fun _ _ _ ↦ stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-- The canonical topology for large ∞-categories: with `C = X = Δ[0]` in `SSet.{u+1}`,
smallness measured in `Type u`, and the coproduct hypotheses asked only for `u`-small index sets.
-/
example : InfinityGrothendieckTopology (Δ[0] : SSet.{u + 1}) :=
  canonicalInfinityGrothendieckTopology.{u} (𝟙 _) (hasUniversalColimitsOfShape_pointU Δ[0]).1
    (fun σ hσ ↦ by rwa [Category.comp_id]) (hasUniversalColimitsOfShape_pointU _)
    exists_isInfinityColimit_pointU (fun _ _ ↦ hasUniversalColimitsOfShape_pointU _)
    (fun _ _ ↦ exists_isInfinityColimit_pointU)

end

end HigherToposTheory.Examples
