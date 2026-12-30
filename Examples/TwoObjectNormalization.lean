import HigherToposTheory.Chapter1.TwoObjectNormalization

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.EnrichedModel.WalkingArrow
open SSet

namespace HigherToposTheory.TwoObjectNormalizationTests
noncomputable section
abbrev K : SSet.{0} := (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj Bool
abbrev Y : Obj.{0} K := .source
abbrev X : Obj.{0} K := .target

def collapse : K ⟶ K := (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).map (↾fun _ : Bool ↦ false)
def flip : K ⟶ K := (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).map (↾Bool.not)

private theorem unitContract :
    simplicialGeometricWeakEquivalences (toUnit (𝟙_ SSet.{0})) := by
  rw [toUnit_unit]
  change IsWeakHomotopyEquivalence (SSet.toTop.map (𝟙 _)).hom
  rw [CategoryTheory.Functor.map_id]
  exact isWeakHomotopyEquivalence_id _

/-- The two-point forward Hom has two different components. -/
private def readLabel : π₀ K → Bool :=
  π₀.lift id (fun {_ _} e ↦ e.src_eq.symm.trans e.tgt_eq)

theorem actualPresentation :
    SimplicialFunctor.IsFullyFaithful (desc.{0} K Y X (𝟙 K)) ∧
      Function.Surjective (desc.{0} K Y X (𝟙 K)).obj :=
  TwoObjectNormalization.normalization Y X initialIsInitial unitContract unitContract
    (by rintro (_ | _) <;> simp [Y,X])

/-- A bijective nonidentity comparison on the surviving Hom passes. -/
theorem flipPasses : SimplicialFunctor.IsFullyFaithful (desc.{0} K Y X flip) := by
  apply (TwoObjectNormalization.fullyFaithful_iff Y X initialIsInitial unitContract unitContract flip).2
  have hflip : flip ≫ flip = 𝟙 K := by
    apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    intro b
    change (!(!b)) = b
    cases b <;> rfl
  have : IsIso flip := ⟨⟨flip, hflip, hflip⟩⟩
  exact simplicialGeometricWeakEquivalences.Q.map_isIso (show K ⟶ K from flip)

/-- A constant comparison fixes both objects but is not fully faithful. -/
theorem collapseFails : ¬ SimplicialFunctor.IsFullyFaithful (desc.{0} K Y X collapse) := by
  intro h
  have hi := h.bijective_mapπ₀ (Obj.source : Obj.{0} K) .target
  have he : (π₀.mk (X := K) false) = π₀.mk (X := K) true :=
    hi.1 (show mapπ₀ collapse (.mk false) = mapπ₀ collapse (.mk true) from rfl)
  have : false = true := congrArg readLabel he
  contradiction

/-- Composing the two genuine enriched functors computes postcomposition on K. -/
example :
    (EnrichedFunctor.comp SSet (desc.{0} K Y X flip) (desc.{0} K Y X collapse)).map
      .source .target = flip ≫ collapse := rfl

end
end HigherToposTheory.TwoObjectNormalizationTests
