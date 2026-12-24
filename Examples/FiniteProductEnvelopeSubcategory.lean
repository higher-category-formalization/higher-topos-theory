module

import HigherToposTheory.Chapter5.FiniteProductEnvelopeSubcategory
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Lattice

/-!
# Examples for HTT Notation 5.5.9.4 (`Env(C) ⊆ Env⁺(C)`)

Concrete positive and negative witnesses exercising:
1. A genuine morphism in `Env(SimplexCategory)` with surjective index map `Fin 3 → Fin 2`
   and nontrivial component morphism `collapse : ⦋1⦌ ⟶ ⦋1⦌`.
2. Full faithfulness of `θ : SimplexCategory ⥤ Env(SimplexCategory)` on distinct morphisms
   `δ 0 ≠ δ 1 : ⦋0⦌ ⟶ ⦋1⦌`, factoring `FiniteProductEnvelope.theta`.
3. A concrete non-surjective morphism `(⦋1⦌, ⦋1⦌) ⟶ (⦋1⦌)` in `Env⁺(SimplexCategory)` between
   objects of `Env(SimplexCategory)` (with index map `Fin 1 → Fin 2`) that does NOT lift to
   `Env(SimplexCategory)`, witnessing `¬ (inclusion SimplexCategory).Full`.
4. The empty-index terminal object `(PEmpty, PEmpty.elim)` in `Env⁺(SimplexCategory)` lying
   strictly outside the essential image of `inclusion : Env(SimplexCategory) ⥤ Env⁺(SimplexCategory)`.
5. The empty-category boundary case `Discrete PEmpty`: `Env(Discrete PEmpty)` is empty and
   `inclusion` is vacuously full, confirming `[Nonempty C]` is essential for non-fullness.
6. Product retractions `φ⁺`, `φ`, diagram extensions `E⁺`, `E`, left Kan extensions `L`, `L⁺`,
   and natural transformations `α : id ⟶ L`, `β : L ⟶ L⁺` instantiated on the nontrivial
   small category `Bool` (with finite products given by lattice meets).
-/

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherToposTheory.FiniteProductEnvelopeSubcategory
open scoped Simplicial

namespace FiniteProductEnvelopeSubcategoryExamples

noncomputable section

private abbrev pairObj : FiniteProductEnvelopeSubcategory.{0} SimplexCategory :=
  ofFamily (Fin 2) (fun _ ↦ ⦋1⦌)

private abbrev tripleObj : FiniteProductEnvelopeSubcategory.{0} SimplexCategory :=
  ofFamily (Fin 3) (fun _ ↦ ⦋1⦌)

private abbrev singleObj : FiniteProductEnvelopeSubcategory.{0} SimplexCategory :=
  ofFamily (Fin 1) (fun _ ↦ ⦋1⦌)

private def collapse : ⦋1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.σ 0 ≫ SimplexCategory.δ 1

private def surjIndex : Fin 3 → Fin 2 :=
  fun i ↦ if i = 2 then 0 else 1

private theorem surjIndex_surjective : Function.Surjective surjIndex := by
  intro j
  fin_cases j
  · exact ⟨2, rfl⟩
  · exact ⟨0, rfl⟩

/-- Positive witness (a): a genuine morphism in `Env(SimplexCategory)` with surjective index map
`Fin 3 → Fin 2` and nontrivial component map `collapse` on coordinate `0`. -/
private def surjDuplicate : pairObj ⟶ tripleObj :=
  homMk surjIndex surjIndex_surjective (fun i : Fin 3 ↦ if i = 0 then collapse else 𝟙 _)

example :
    Function.Surjective (reindex surjDuplicate) ∧
      componentMap surjDuplicate (0 : Fin 3) = collapse ∧
      componentMap surjDuplicate (2 : Fin 3) = 𝟙 ⦋1⦌ :=
  ⟨reindex_surjective surjDuplicate, rfl, rfl⟩

/-- Positive witness (b): `θ : SimplexCategory ⥤ Env(SimplexCategory)` is fully faithful on
nontrivial distinct arrows `δ 0 ≠ δ 1 : ⦋0⦌ ⟶ ⦋1⦌` and factors `FiniteProductEnvelope.theta`. -/
example :
    (theta.{0} SimplexCategory).map (SimplexCategory.δ (0 : Fin 2)) ≠
      (theta.{0} SimplexCategory).map (SimplexCategory.δ (1 : Fin 2)) ∧
    (fullyFaithfulTheta.{0} SimplexCategory).preimage
      ((theta.{0} SimplexCategory).map (SimplexCategory.δ (0 : Fin 2))) =
        SimplexCategory.δ (0 : Fin 2) ∧
    (inclusion.{0} SimplexCategory).map
      ((theta.{0} SimplexCategory).map (SimplexCategory.δ (0 : Fin 2))) =
        (FiniteProductEnvelope.theta.{0} SimplexCategory).map (SimplexCategory.δ (0 : Fin 2)) := by
  refine ⟨fun h ↦ ?_, (fullyFaithfulTheta.{0} SimplexCategory).preimage_map _, rfl⟩
  have hδ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) :=
    (theta.{0} SimplexCategory).map_injective h
  have h0 := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) hδ
  exact absurd h0 (by decide)

/-- Negative witness (c): a morphism in `Env⁺(SimplexCategory)` between objects of
`Env(SimplexCategory)` whose index map `Fin 1 → Fin 2` is constant (`0 ↦ 0`), hence not
surjective, so it does not lift to `Env(SimplexCategory)`. -/
private def nonSurjMap :
    (inclusion.{0} SimplexCategory).obj pairObj ⟶
      (inclusion.{0} SimplexCategory).obj singleObj :=
  FiniteProductEnvelope.homMk (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ ↦ 𝟙 ⦋1⦌)

example :
    ¬ (∃ g : pairObj ⟶ singleObj, (inclusion.{0} SimplexCategory).map g = nonSurjMap) ∧
      ¬ (inclusion.{0} SimplexCategory).Full := by
  have : Nonempty SimplexCategory := ⟨⦋0⦌⟩
  refine ⟨?_, not_full_inclusion_of_nonempty.{0} SimplexCategory⟩
  rw [exists_map_inclusion_iff]
  intro hsurj
  obtain ⟨_, h01⟩ := hsurj (1 : Fin 2)
  have h : (0 : Fin 2) = 1 := h01
  exact absurd h (by decide)

/-- Negative witness (d): the empty-index terminal object `(∅, !)` lies in `Env⁺(SimplexCategory)`
and is terminal there, yet lies outside the essential image of `inclusion`. -/
example :
    Nonempty (IsTerminal (emptyFamily.{0} SimplexCategory)) ∧
      ¬ (inclusion.{0} SimplexCategory).essImage (emptyFamily.{0} SimplexCategory) :=
  ⟨⟨isTerminal_emptyFamily.{0} SimplexCategory⟩,
    emptyFamily_not_mem_essImage_inclusion.{0} SimplexCategory⟩

/-- Boundary check (e): for an empty category `Discrete PEmpty`, `Env(Discrete PEmpty)` is empty
and `inclusion` is vacuously full. -/
example :
    IsEmpty (FiniteProductEnvelopeSubcategory.{0} (Discrete PEmpty.{1})) ∧
      (inclusion.{0} (Discrete PEmpty.{1})).Full :=
  ⟨isEmpty_of_isEmpty.{0} (Discrete PEmpty.{1}),
    full_inclusion_of_isEmpty.{0} (Discrete PEmpty.{1})⟩

/-- Positive witness (f): on the nontrivial small lattice category `Bool` (which has all finite
products), `φ⁺_Bool` evaluates `(false, true)` to `false`, `θ ⋙ φ_Bool ≅ 𝟭 Bool`, and the
simplicial diagram extensions `E⁺`, `E`, left Kan extensions `L`, `L⁺`, and natural
transformations `α`, `β` instantiate cleanly and satisfy the defining `β ∘ α` identity. -/
private def boolPair : FiniteProductEnvelopeSubcategory.{0} Bool :=
  ofFamily (Fin 2) (fun i ↦ i == 1)

example :
    ((phi.{0} Bool).obj boolPair = false) ∧
      ((phi.{0} Bool).obj ((theta.{0} Bool).obj false) = false) := by
  refine ⟨?_, ?_⟩
  · have hle : (phi.{0} Bool).obj boolPair ≤ false :=
      leOfHom (Pi.π boolPair.toEnvelope.component (0 : Fin 2))
    exact le_antisymm hle bot_le
  · exact le_antisymm (leOfHom ((thetaCompPhiIso.{0} Bool).hom.app false)) bot_le

example (F : Bool ⥤ SSet.{0}) (b : Bool) :
    ((simplicialAlpha.{0} Bool ≫ simplicialBeta.{0} Bool).app F).app b =
      ((thetaRestrictCompEIso.{0} Bool SSet.{0}).inv.app F).app b ≫
        ((phiPlus.{0} Bool).lanUnit.app ((simplicialEPlus.{0} Bool).obj F)).app
          ((FiniteProductEnvelope.theta.{0} Bool).obj b) ≫
        ((simplicialLPlus.{0} Bool).obj F).map ((thetaCompPhiPlusIso.{0} Bool).hom.app b) :=
  alpha_comp_beta_app_app.{0} Bool SSet.{0} F b

end

end FiniteProductEnvelopeSubcategoryExamples
