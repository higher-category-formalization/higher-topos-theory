module

public import HigherToposTheory.Chapter2.SimplicialCorrespondences
public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Left adjoints of the edge functors of a Cartesian fibration

HTT Corollary 5.2.2.5 (April 9, 2017, printed pp. 341–342,
[PDF pp. 359–360](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=359)).

Fix a Cartesian fibration `p : X ⟶ S` and an edge `f : Δ¹ ⟶ S`. Base change along `f` gives the
Cartesian fibration `X ×_S Δ¹ ⟶ Δ¹`. The interval correspondence `IntervalCorrespondence.ofEdge`
records it, with its fibers over the two vertices identified with the strict fibers of `p` over
`f(0)` and `f(1)` by the pasting isomorphisms of `SimplicialCorrespondence.ofEdge`. HTT takes the
edge functor `f^* : X_{f(1)} ⟶ X_{f(0)}` to be a functor associated with this correspondence in
the sense of Definition 5.2.1.1. By Proposition 5.2.1.4 such a functor exists and is determined
up to equivalence.

The printed proof replaces condition (2) by the requirement that each of these correspondences
is also a coCartesian fibration, so that it underlies an adjunction in the sense of
Definition 5.2.2.1 (`QuasicategoryAdjunction`). This module proves the corollary in that
printed-proof form. Condition (2) as printed asks for a left adjoint of `f^*`
(`IsQuasicategoryLeftAdjoint`). The literal criterion is established in
`Chapter5.EdgeFunctorAdjoints` using Proposition 5.2.1.4, its dual, and the
endpoint-preserving cylinder comparison of Proposition 5.2.1.3.

## Main results

* `IsCartesianFibration.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback`:
  `p` is a coCartesian fibration exactly when every base change of `p` along an edge of `S` is
  one.
* `IsCartesianFibration.isCocartesianFibration_iff_forall_exists_quasicategoryAdjunction`: the
  same equivalence, with the condition on each edge phrased through Definition 5.2.2.1.
* `IsCartesianFibration.isCocartesianFibration_iff_forall_exists_isLocallyCocartesianEdge`:
  condition (1) holds exactly when every vertex over the source of an edge of `S` has a locally
  `p`-coCartesian lift of that edge, the intermediate condition of the printed proof.

## Proof

Corollary 5.2.2.4 (`IsCartesianFibration.isCocartesianEdge_iff_isLocallyCocartesianEdge`) shows
that coCartesian lifts and locally coCartesian lifts are the same thing for `p`. A coCartesian
lift in the base change along `f` maps to a locally `p`-coCartesian lift of `f`, by invariance of
local coCartesianness under base change. Conversely, coCartesian fibrations are stable under base
change.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X S : SSet.{u}}

/-- The condition of the printed proof. For a Cartesian fibration, a coCartesian fibration is the
same as a map in which each vertex over the source of an edge of the base starts a locally
coCartesian lift of that edge. This rewrites `IsCocartesianFibration` by Corollary 5.2.2.4. -/
theorem IsCartesianFibration.isCocartesianFibration_iff_forall_exists_isLocallyCocartesianEdge
    {p : X ⟶ S} (hp : IsCartesianFibration p) :
    IsCocartesianFibration p ↔
      ∀ (f : (Δ[1] : SSet.{u}) ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X),
        x ≫ p = stdSimplex.δ (1 : Fin 2) ≫ f →
        ∃ e : (Δ[1] : SSet.{u}) ⟶ X,
          stdSimplex.δ (1 : Fin 2) ≫ e = x ∧ e ≫ p = f ∧ IsLocallyCocartesianEdge p e := by
  rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
  simp only [hp.isCocartesianEdge_iff_isLocallyCocartesianEdge]
  exact and_iff_right hp.innerFibration

/-- **HTT Corollary 5.2.2.5** (printed-proof form). A Cartesian fibration `p : X ⟶ S` is a
coCartesian fibration if and only if, for every edge `f : Δ¹ ⟶ S`, the base change
`X ×_S Δ¹ ⟶ Δ¹` of `p` along `f` is a coCartesian fibration. The latter says that
`IntervalCorrespondence.ofEdge p f` underlies an adjunction; see
`IsCartesianFibration.isCocartesianFibration_iff_forall_exists_quasicategoryAdjunction`. -/
theorem IsCartesianFibration.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback
    {p : X ⟶ S} (hp : IsCartesianFibration p) :
    IsCocartesianFibration p ↔
      ∀ f : (Δ[1] : SSet.{u}) ⟶ S, IsCocartesianFibration (pullback.snd p f) := by
  refine ⟨fun hc f ↦ (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
      (IsPullback.of_hasPullback p f) ((isCocartesianFibration_iff_shared p).1 hc)), fun h ↦ ?_⟩
  refine hp.isCocartesianFibration_iff_forall_exists_isLocallyCocartesianEdge.2 fun f x hx ↦ ?_
  obtain ⟨e, he₀, he₁, he⟩ := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 (h f)).2
    (𝟙 _) (pullback.lift x (stdSimplex.δ 1) hx) (by rw [pullback.lift_snd, Category.comp_id])
  refine ⟨e ≫ pullback.fst p f, ?_, ?_, ?_⟩
  · rw [← Category.assoc, he₀, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, he₁, Category.id_comp]
  · exact (isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p f) e).1
      he.isLocallyCocartesianEdge

/-! ### The correspondence of an edge functor -/

/-- The base change `X ×_S Δ¹ ⟶ Δ¹` of `p` along an edge `f`, as an interval correspondence from
the strict fiber over `f(0)` to the strict fiber over `f(1)`. The endpoint comparisons are the
pasting isomorphisms `SimplicialCorrespondence.edgeEndpointFiberIso` also used by
`SimplicialCorrespondence.ofEdge`. When `p` is a Cartesian fibration, HTT takes the edge functor
`f^*` to be a functor associated with this correspondence in the sense of Definition 5.2.1.1
(`IntervalCorrespondence.IsAssociatedRight`). -/
@[expose]
def IntervalCorrespondence.ofEdge (p : X ⟶ S) (f : (Δ[1] : SSet.{u}) ⟶ S) :
    IntervalCorrespondence
      (pullback p (SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S))
      (pullback p (SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)) where
  total := pullback p f
  projection := pullback.snd p f
  source := (SimplicialCorrespondence.edgeEndpointFiberIso p f 0).inv
  target := (SimplicialCorrespondence.edgeEndpointFiberIso p f 1).inv
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

/-- Definition 5.2.2.1 for the correspondence of an edge `f`: when its base change is also a
coCartesian fibration, the correspondence is an adjunction between the strict fibers over the
endpoints of `f`. -/
@[expose]
def edgePullbackAdjunction {p : X ⟶ S} (hp : IsCartesianFibration p)
    (f : (Δ[1] : SSet.{u}) ⟶ S) (hf : IsCocartesianFibration (pullback.snd p f)) :
    QuasicategoryAdjunction
      (pullback p (SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S))
      (pullback p (SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)) where
  toIntervalCorrespondence := IntervalCorrespondence.ofEdge p f
  sourceQuasicategory := by have := hp.innerFibration; infer_instance
  targetQuasicategory := by have := hp.innerFibration; infer_instance
  cartesian := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p f) hp
  cocartesian := hf

/-- The correspondence of a single edge `f` underlies an adjunction in the sense of
Definition 5.2.2.1 if and only if the base change of `p` along `f` is a coCartesian fibration. -/
theorem IsCartesianFibration.exists_quasicategoryAdjunction_iff {p : X ⟶ S}
    (hp : IsCartesianFibration p) (f : (Δ[1] : SSet.{u}) ⟶ S) :
    (∃ M : QuasicategoryAdjunction
        (pullback p (SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S))
        (pullback p (SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)),
        M.toIntervalCorrespondence = IntervalCorrespondence.ofEdge p f) ↔
      IsCocartesianFibration (pullback.snd p f) := by
  refine ⟨?_, fun hf ↦ ⟨edgePullbackAdjunction hp f hf, rfl⟩⟩
  rintro ⟨⟨M, -, -, -, hM⟩, rfl⟩
  exact hM

/-- **HTT Corollary 5.2.2.5** (printed-proof form), with the condition on each edge phrased
through Definition 5.2.2.1. A Cartesian fibration `p` is a coCartesian fibration if and only if,
for every edge `f` of `S`, the correspondence `IntervalCorrespondence.ofEdge p f` underlies an
adjunction between the strict fibers of `p` over the endpoints of `f`. -/
theorem IsCartesianFibration.isCocartesianFibration_iff_forall_exists_quasicategoryAdjunction
    {p : X ⟶ S} (hp : IsCartesianFibration p) :
    IsCocartesianFibration p ↔ ∀ f : (Δ[1] : SSet.{u}) ⟶ S,
      ∃ M : QuasicategoryAdjunction
        (pullback p (SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S))
        (pullback p (SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)),
        M.toIntervalCorrespondence = IntervalCorrespondence.ofEdge p f := by
  rw [hp.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback]
  exact forall_congr' fun f ↦ (hp.exists_quasicategoryAdjunction_iff f).symm

end

end HigherToposTheory
