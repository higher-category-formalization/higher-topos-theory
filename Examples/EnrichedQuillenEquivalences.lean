module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedQuillenEquivalences
import HigherToposTheory.Chapter3.SquareZeroCofibrancyModel

/-!
# A simplicial right Quillen functor that is only fully faithful up to weak equivalence

Let `D` be the category of simplicial sets with the monomorphisms as cofibrations and with all maps
as weak equivalences, and let `C` be the category of simplicial sets with the Kan–Quillen model
structure. The identity is a simplicial right Quillen functor `D ⥤ C`. Its maps on the mapping
spaces of bifibrant objects are identities, hence weak equivalences. By HTT A.3.1.10 it is not a
weak equivalence `D° ⥤ C°`, because the identity adjunction is not a Quillen equivalence. Nor does
it become an equivalence of categories enriched in the homotopy category of simplicial sets.

By contrast, the identity Quillen equivalence of the Kan–Quillen model structure restricts to an
equivalence of such enriched categories of bifibrant simplicial sets.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory.EnrichedModel
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)
open scoped Simplicial MonoidalClosed

namespace HigherToposTheory.Examples.EnrichedQuillenEquivalences

noncomputable section

-- The enrichment used here is the one by internal homs.
attribute [-instance] CategoryTheory.Enriched.Functor.instEnrichedCategoryFunctorType

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory
local instance : (weakEquivalences SSet.{0}).IsMonoidal :=
  inferInstanceAs simplicialGeometricWeakEquivalences.{0}.IsMonoidal

/-- Simplicial sets, to be used with all maps as weak equivalences. -/
private def Collapsed := SSet.{0}

private instance : Category Collapsed := inferInstanceAs (Category SSet.{0})
private instance : EnrichedOrdinaryCategory SSet.{0} Collapsed :=
  inferInstanceAs (EnrichedOrdinaryCategory SSet.{0} SSet.{0})
private instance : HasLimits Collapsed := inferInstanceAs (HasLimits SSet.{0})
private instance : HasColimits Collapsed := inferInstanceAs (HasColimits SSet.{0})

private instance : ModelCategory Collapsed :=
  SquareZeroCofibrancy.modelFromWFS SSet.{0} (cofibrations _) (trivialFibrations _)

private theorem kan_isSimplicial : IsSimplicialModelCategory.{0} SSet.{0} :=
  isEnrichedModelCategory_iff_isSimplicialModelCategory.1 isEnrichedModelCategory_self

private theorem collapsed_weakEquivalence {X Y : Collapsed} (f : X ⟶ Y) : WeakEquivalence f :=
  ⟨trivial⟩

private theorem collapsed_isSimplicial : IsSimplicialModelCategory.{0} Collapsed := by
  obtain ⟨T, hT⟩ := kan_isSimplicial
  have hc : ∀ ⦃A B : SSet.{0}⦄ ⦃K L : SSet.{0}⦄ (i : A ⟶ B) (j : K ⟶ L),
      cofibrations SSet.{0} i → Mono j → cofibrations SSet.{0} (T.pushoutProduct i j) :=
    fun _ _ _ _ i j hi hj ↦ (cofibration_iff _).1 (hT.1 i j ((cofibration_iff i).2 hi) hj)
  exact ⟨T, fun _ _ _ _ i j hi hj ↦ ⟨hc i j hi.mem hj⟩, fun _ _ _ _ i j hi hj _ ↦
    ⟨hc i j hi.mem hj, trivial⟩⟩

private def right : EnrichedFunctor SSet.{0} Collapsed SSet.{0} :=
  EnrichedFunctor.id SSet.{0} SSet.{0}

private def left : SSet.{0} ⥤ Collapsed := 𝟭 SSet.{0}

private def rightIso : 𝟭 SSet.{0} ≅ enrichedUnderlying (EnrichedFunctor.id SSet.{0} SSet.{0}) :=
  NatIso.ofComponents (fun X ↦ Iso.refl X) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ (eHomEquiv SSet.{0}).symm (eHomEquiv SSet.{0} f ≫ 𝟙 _)
    simp)

private def adj : left ⊣ enrichedUnderlying right :=
  (Adjunction.id (C := SSet.{0})).ofNatIsoRight rightIso

private theorem quillen : IsQuillenAdjunction adj where
  map_cofibration _ _ _ hf := hf
  map_trivialCofibration _ _ _ hf := ⟨hf.1, trivial⟩

private theorem allCofibrant (X : SSet.{0}) : IsCofibrant X := by
  rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
  infer_instance

/-- The empty simplicial set and the point are identified in `D`, but not in `C`. -/
private theorem not_quillenEquivalence : ¬ quillen.WeakEquivalenceCriterion := by
  intro h
  let P : Collapsed := (Δ[0] : SSet.{0})
  have hP : IsTerminal P := stdSimplex.isTerminalObj₀
  have : IsFibrant P := by
    have : IsIso (terminal.from P) := isIso_of_isTerminal hP terminalIsTerminal _
    rw [isFibrant_iff]
    infer_instance
  let e : (⊥_ SSet.{0}) ⟶ (enrichedUnderlying right).obj P := initial.to (Δ[0] : SSet.{0})
  have he : simplicialGeometricWeakEquivalences.{0} e :=
    (weakEquivalence_iff e).1 ((h (⊥_ SSet.{0}) P e).2 (collapsed_weakEquivalence _))
  have hb : Function.Bijective (mapπ₀ e) :=
    (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components e he)
  obtain ⟨a, -⟩ := hb.2 (π₀.mk (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
  obtain ⟨x, -⟩ := a.mk_surjective
  exact ((initial.to ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})).app (op ⦋0⦌) x).2

example : (∀ X Y : BifibrantObject Collapsed,
      WeakEquivalence ((quillen.bifibrantRestriction allCofibrant).map X Y)) ∧
    ¬ IsEnrichedWeakEquivalence (homotopyBase SSet.{0}) (weakEquivalences SSet.{0})
      (quillen.bifibrantRestriction allCofibrant) := by
  refine ⟨fun X Y ↦ inferInstanceAs (WeakEquivalence (𝟙 _)), fun h ↦ not_quillenEquivalence ?_⟩
  exact (quillenEquivalence_iff_isEnrichedWeakEquivalence_simplicial kan_isSimplicial
    collapsed_isSimplicial quillen allCofibrant).2 h

/-- The bifibrant restriction is the identity on every mapping object, but it is not an
equivalence of enriched categories after change of enrichment along `SSet ⥤ hSSet`. -/
example : (∀ X Y : BifibrantObject Collapsed,
      WeakEquivalence ((quillen.bifibrantRestriction allCofibrant).map X Y)) ∧
    ¬ LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
      (enrichedFunctorTransport (homotopyBase SSet.{0})
        (quillen.bifibrantRestriction allCofibrant)) := by
  refine ⟨fun X Y ↦ inferInstanceAs (WeakEquivalence (𝟙 _)), fun h ↦ not_quillenEquivalence ?_⟩
  exact quillen.left_isEquivalence_iff_criterion.1
    ((leftDerived_isEquivalence_iff_isEquivalence_simplicial kan_isSimplicial
      collapsed_isSimplicial quillen allCofibrant).2 h)

/-! ### The identity Quillen equivalence -/

private def adjId : 𝟭 SSet.{0} ⊣ enrichedUnderlying (EnrichedFunctor.id SSet.{0} SSet.{0}) :=
  (Adjunction.id (C := SSet.{0})).ofNatIsoRight rightIso

private theorem quillenId : IsQuillenAdjunction adjId where
  map_cofibration _ _ _ hf := hf
  map_trivialCofibration _ _ _ hf := hf

private theorem criterionId : quillenId.WeakEquivalenceCriterion := by
  intro X Y _ _ f
  change WeakEquivalence f ↔ WeakEquivalence (f ≫ 𝟙 _)
  rw [Category.comp_id]

/-- The identity Quillen equivalence of the Kan–Quillen model structure restricts to an
equivalence of categories of bifibrant simplicial sets enriched in `hSSet`. -/
example :
    LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
      (enrichedFunctorTransport (homotopyBase SSet.{0})
        (quillenId.bifibrantRestriction allCofibrant)) :=
  (leftDerived_isEquivalence_iff_isEquivalence_simplicial kan_isSimplicial kan_isSimplicial
    quillenId allCofibrant).1 (quillenId.left_isEquivalence_iff_criterion.2 criterionId)

end

end HigherToposTheory.Examples.EnrichedQuillenEquivalences
