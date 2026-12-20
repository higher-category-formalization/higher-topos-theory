module

public import HigherToposTheory.Chapter5.CartesianCocartesianAdjoints
public import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter5.AdjunctionIntervalStrictification
import HigherToposTheory.Chapter2.OneSidedFibrationDuality

/-!
# Left adjoints to the associated edge functors

HTT Corollary 5.2.2.5 (April 2017, printed pp. 341–342,
[PDF pp. 359–360](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=359)).
For each edge of an arbitrary simplicial base, the actual pullback of a
Cartesian fibration has a right-associated functor. Its left adjoint exists
exactly when the pullback is coCartesian. The printed proof reduces global
coCartesian fibrancy to these edge pullbacks by Corollary 5.2.2.4.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace IntervalCorrespondence

variable {C D : SSet.{u}} (M : IntervalCorrespondence C D)

/-- The coCartesian dual of the existence clause of HTT Proposition 5.2.1.4. -/
theorem exists_isAssociatedLeft [D.Quasicategory] (hp : IsCocartesianFibration M.projection) :
    ∃ f : C ⟶ D, M.IsAssociatedLeft f := by
  let : D.op.Quasicategory := quasicategory_op
  obtain ⟨g, hg⟩ := M.opposite.exists_isAssociatedRight (M.isCartesianFibration_opposite_iff.2 hp)
  let ff : opFunctor.{u}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  let f := ff.preimage g
  refine ⟨f, (M.isAssociatedRight_opposite_iff f).1 ?_⟩
  rw [show opFunctor.map f = g from ff.map_preimage g]
  exact hg

/-- In a Cartesian interval correspondence whose specified source is the
actual zero fiber by an isomorphism, a given associated right functor admits
a left adjoint exactly when the correspondence is coCartesian. -/
theorem isCocartesianFibration_iff_exists_leftAdjoint [C.Quasicategory] [D.Quasicategory]
    [IsIso M.source] (hp : IsCartesianFibration M.projection) {g : D ⟶ C}
    (hg : M.IsAssociatedRight g) :
    IsCocartesianFibration M.projection ↔ ∃ f : C ⟶ D, IsQuasicategoryLeftAdjoint f g := by
  constructor
  · intro hc
    obtain ⟨f, hf⟩ := M.exists_isAssociatedLeft hc
    exact ⟨f, ⟨{ toIntervalCorrespondence := M
                 sourceQuasicategory := inferInstance
                 targetQuasicategory := inferInstance
                 cartesian := hp
                 cocartesian := hc }, hf, hg⟩⟩
  · rintro ⟨f, A, hAf, hAg⟩
    obtain ⟨N, rM, rA, hN, _, hEqM, hEqA, hOverM, hOverA, hM0, hA0, hM1, hA1⟩ :=
      CartesianIntervalCorrespondence.exists_commonCartesianIntervalCorrespondence M
        A.toIntervalCorrespondence g hp A.cartesian hg hAg
    have hNL := (isAssociatedLeft_iff_of_equivalence N A.toIntervalCorrespondence rA f
      hOverA hA0 hA1 hEqA hN A.cartesian).2 hAf
    have hML := (isAssociatedLeft_iff_of_equivalence N M rM f hOverM hM0 hM1 hEqM hN hp).1 hNL
    let : InnerFibration M.projection := hp.innerFibration
    exact M.isCocartesianFibration_of_associatedLeft hML

end IntervalCorrespondence

namespace IsCartesianFibration

variable {X S : SSet.{u}} {p : X ⟶ S}

private theorem edgeAdjointConditions (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ S) :
    (IsCocartesianFibration (pullback.snd p e) ↔
      ∀ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g →
        ∃ f, IsQuasicategoryLeftAdjoint f g) ∧
    (IsCocartesianFibration (pullback.snd p e) ↔
      ∃ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g ∧
        ∃ f, IsQuasicategoryLeftAdjoint f g) := by
  let M := IntervalCorrespondence.ofEdge p e
  let : InnerFibration p := hp.innerFibration
  let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)).Quasicategory :=
    inferInstance
  let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)).Quasicategory :=
    inferInstance
  let : IsIso M.source := inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv)
  have hM : IsCartesianFibration M.projection := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback p e) hp
  obtain ⟨g, hg⟩ := M.exists_isAssociatedRight hM
  have h (g') (hg' : M.IsAssociatedRight g') := M.isCocartesianFibration_iff_exists_leftAdjoint hM hg'
  refine ⟨⟨fun hc g' hg' ↦ (h g' hg').1 hc, fun ha ↦ (h g hg).2 (ha g hg)⟩,
    ⟨fun hc ↦ ⟨g, hg, (h g hg).1 hc⟩, ?_⟩⟩
  rintro ⟨g', hg', ha⟩
  exact (h g' hg').2 ha

/-- **HTT Corollary 5.2.2.5.** A Cartesian fibration of simplicial sets is
coCartesian exactly when every associated right functor of every actual
edge pullback has a left adjoint. The associated functors exist by
Proposition 5.2.1.4. -/
theorem isCocartesianFibration_iff_forall_associatedRight_hasLeftAdjoint
    (hp : IsCartesianFibration p) : IsCocartesianFibration p ↔
      ∀ (e : (Δ[1] : SSet.{u}) ⟶ S) g, (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g →
        ∃ f, IsQuasicategoryLeftAdjoint f g := by
  rw [hp.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback]
  exact forall_congr' fun e ↦ (edgeAdjointConditions hp e).1

/-- Equivalently, each edge admits an associated right functor with a left
adjoint, giving the existential choice of the functors in 5.2.2.5. -/
theorem isCocartesianFibration_iff_forall_exists_associatedRight_hasLeftAdjoint
    (hp : IsCartesianFibration p) : IsCocartesianFibration p ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ S, ∃ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g ∧
        ∃ f, IsQuasicategoryLeftAdjoint f g := by
  rw [hp.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback]
  exact forall_congr' fun e ↦ (edgeAdjointConditions hp e).2

end IsCartesianFibration

end HigherToposTheory
