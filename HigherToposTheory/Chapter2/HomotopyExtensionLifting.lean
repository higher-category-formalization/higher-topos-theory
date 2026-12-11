module

public import HigherToposTheory.Chapter2.LeftAnodynePrism
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct

/-!

# Homotopy extension lifting

HTT Corollary 2.1.2.10 characterizes left fibrations by the trivial Kan
fibration condition on the map from the simplicial internal hom out of the
interval to the pullback of its initial endpoint and the base interval.

-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The initial-endpoint comparison sends an interval in `X` to its initial
vertex in `X` and its image interval in `S`. -/
noncomputable def initialEndpointComparison {X S : SSet.{u}} (p : X ⟶ S) :
    (ihom (Δ[1] : SSet.{u})).obj X ⟶
      pullback ((ihom (initialEndpoint : SSet.{u})).map p)
        ((pre initialEndpoint.ι).app S) :=
  (Functor.PullbackObjObj.ofHasPullback internalHom initialEndpoint.ι p).π

/-- The first projection is restriction to the initial vertex. -/
@[reassoc (attr := simp)]
theorem initialEndpointComparison_fst {X S : SSet.{u}} (p : X ⟶ S) :
    initialEndpointComparison p ≫ pullback.fst _ _ =
      (pre initialEndpoint.ι).app X :=
  (Functor.PullbackObjObj.ofHasPullback internalHom initialEndpoint.ι p).π_fst

/-- The second projection applies `p` to the interval. -/
@[reassoc (attr := simp)]
theorem initialEndpointComparison_snd {X S : SSet.{u}} (p : X ⟶ S) :
    initialEndpointComparison p ≫ pullback.snd _ _ =
      (ihom (Δ[1] : SSet.{u})).map p :=
  (Functor.PullbackObjObj.ofHasPullback internalHom initialEndpoint.ι p).π_snd

/-- The initial-endpoint comparison is a trivial Kan fibration precisely when
`p` is a left fibration (HTT Corollary 2.1.2.10). Trivial Kan fibrations are
tested by every boundary inclusion, including the empty boundary in degree zero. -/
theorem isLeftFibration_iff_initialEndpointComparison {X S : SSet.{u}} (p : X ⟶ S) :
    IsLeftFibration p ↔
      ∀ n : ℕ, HasLiftingProperty (boundary n).ι (initialEndpointComparison p) := by
  have hboundary :
      (∀ n : ℕ, HasLiftingProperty (boundary n).ι (initialEndpointComparison p)) ↔
        SSet.modelCategoryQuillen.I.rlp (initialEndpointComparison p) := by
    constructor
    · intro h
      rintro _ _ _ ⟨n⟩
      exact h n
    · intro h n
      exact h _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n)
  rw [hboundary, ← SSet.rlp_monomorphisms,
    isLeftFibration_iff_initialEndpoint_pushoutProduct]
  have adjointTest {A B : SSet.{u}} (f : A ⟶ B) :
      HasLiftingProperty (f □ initialEndpoint.ι).hom p ↔
        HasLiftingProperty f (initialEndpointComparison p) :=
    Arrow.PushoutProduct.hasLiftingProperty_mk_iff'
  constructor
  · intro h A B f hf
    exact (adjointTest f).1 (h f)
  · intro h A B f hf
    exact (adjointTest f).2 (h f hf)

end HigherToposTheory
