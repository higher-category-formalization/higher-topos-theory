import HigherToposTheory.Chapter5.PrRKappaLimitsUnconditional
import Examples.CompactlyGeneratedCategories

/-!
# Examples for HTT Proposition 5.5.7.6

1. **A limit of a nonconstant diagram in `Pr^R_ω`.** The non-identity functor `upperMap` of
   `Examples.CompactlyGeneratedCategories`, between compactly generated `∞`-categories, is an edge
   of `Pr^R_ω`. The resulting diagram `Δ[1] → Pr^R_ω` has a limit cone in `Pr^R_ω` whose image in
   `Ĉat∞` is a limit cone.
2. **The empty diagram at `κ = ℵ₁`.** `Pr^R_{ℵ₁}` has a limit of the empty diagram, that is, a
   final object, and the inclusion into `Ĉat∞` carries it to a final object.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial
open HigherToposTheory.Examples.CompactlyGeneratedCategories

namespace HigherToposTheory.Examples.PrRKappaLimitsUnconditional

/-- The diagram `Δ[1] → Pr^R_ω` given by the edge `upperEdge`. -/
private noncomputable def upperDiagram :
    (Δ[1] : SSet.{2}) ⟶ (largePrRKappa.{0} Cardinal.aleph0 : SSet.{2}) :=
  Subcomplex.lift upperEdge.val (by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact mem_prRKappa_upperEdge)

private theorem small_stdSimplex_one : FunctorToTypes.Small.{0} (Δ[1] : SSet.{2}) := by
  intro d
  let : Finite ((Δ[1] : SSet.{2}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

/-- **HTT Proposition 5.5.7.6** for a nonconstant diagram in `Pr^R_ω`. -/
example : ∃ c : simplicialJoin (Δ[0] : SSet.{2}) (Δ[1] : SSet.{2}) ⟶
      (largePrRKappa.{0} Cardinal.aleph0 : SSet.{2}),
    simplicialJoinInr _ _ ≫ c = upperDiagram ∧ IsLimitDiagram c ∧
      IsLimitDiagram (c ≫ (largePrRKappa.{0} Cardinal.aleph0).ι) := by
  obtain ⟨hlim, hpres⟩ := admitsSmallLimits_largePrRKappa_and_preservesSmallLimits_ι
    Cardinal.isRegular_aleph0
  obtain ⟨c, hcp, hc⟩ := @hlim (Δ[1] : SSet.{2}) small_stdSimplex_one upperDiagram
  exact ⟨c, hcp, hc, @hpres (Δ[1] : SSet.{2}) small_stdSimplex_one c hc⟩

private theorem small_empty :
    FunctorToTypes.Small.{0} ((⊥ : (Δ[0] : SSet.{2}).Subcomplex) : SSet.{2}) := by
  intro d
  have : IsEmpty (((⊥ : (Δ[0] : SSet.{2}).Subcomplex) : SSet.{2}).obj d) :=
    ⟨fun x ↦ x.2.elim⟩
  infer_instance

/-- **HTT Proposition 5.5.7.6** for the empty diagram in `Pr^R_{ℵ₁}`. -/
example (p : ((⊥ : (Δ[0] : SSet.{2}).Subcomplex) : SSet.{2}) ⟶
      (largePrRKappa.{0} (Cardinal.aleph 1) : SSet.{2})) :
    ∃ c : simplicialJoin (Δ[0] : SSet.{2}) ((⊥ : (Δ[0] : SSet.{2}).Subcomplex) : SSet.{2}) ⟶
        (largePrRKappa.{0} (Cardinal.aleph 1) : SSet.{2}),
      IsLimitDiagram c ∧ IsLimitDiagram (c ≫ (largePrRKappa.{0} (Cardinal.aleph 1)).ι) := by
  obtain ⟨hlim, hpres⟩ := admitsSmallLimits_largePrRKappa_and_preservesSmallLimits_ι
    Cardinal.isRegular_aleph_one
  obtain ⟨c, -, hc⟩ := @hlim _ small_empty p
  exact ⟨c, hc, @hpres _ small_empty c hc⟩

end HigherToposTheory.Examples.PrRKappaLimitsUnconditional
