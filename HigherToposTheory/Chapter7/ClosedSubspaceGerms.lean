module

public import HigherToposTheory.Chapter7.GermComparisonInduction
public import HigherToposTheory.Chapter7.ProperDirectImage
public import HigherToposTheory.Chapter7.SheafGerms

/-!
# Germs along closed subspaces (toward HTT Corollary 7.1.5.6)

[HTT Corollary 7.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726): let `X` be a
paracompact space, `Y ⊆ X` a closed subset with inclusion `i`, and `F ∈ Shv(X)`. Then the map
`α_F : colim_{Y ⊆ U} F(U) ⟶ (i^* F)(Y)` is a homotopy equivalence.

On the open neighbourhoods `U` of `Y` the sheaf `i_* i^* F` takes the value `(i^* F)(Y)`, so `α_F`
is the map of germs along `Y` induced by the restriction morphism `u : F ⟶ i_* i^* F`
(`SheafGerms`). The corollary says that `u` is an equivalence on germs along `Y`
(`IsGermEquivalence`).

## Proof structure

The printed proof shows that `α_F` is `n`-connective by induction on `n`, for all data
`(X, Y, F)` at once:

- `n = 0` is [HTT Corollary 7.1.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725).
- In the inductive step, for two points of `colim F(U)` one shrinks to a paracompact neighbourhood
  `U` on which both points are sections and identifies the induced map of fibre products with
  `α_G` for `G = 1 ×_F 1 ∈ Shv(U)`, using the left exactness of `i^*` and
  [HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=399).

This module proves the induction (`ClosedGermDatum.isGermEquivalence_of_isFiberProductClosed`) for
any class of data whose germ maps are effective epimorphisms and which is closed under the fibre
product step (`IsFiberProductClosed`). These two inputs are explicit hypotheses here: the Book does
not yet have the restriction functor `i^*` for paracompact (not locally compact) spaces, nor its
left exactness. The last step uses Whitehead's theorem in `spaces`
(`IsNConnective.isIso_homMk_spaces`). `GermEffectiveEpimorphisms` derives the case `n = 0` from
the Book's form of HTT Corollary 7.1.5.5
(`ClosedGermDatum.isGermEquivalence_of_cellularRepresentation`).

## Main definitions and results

- `germEdge f Y`: the map of germs along `Y` induced by `f`, as an edge of `spaces`.
- `isGermEquivalence_iff_isIso_germEdge`: `f` is an equivalence on germs iff `germEdge f Y` is an
  equivalence.
- `isGermEquivalence_of_isFiberProductClosed`: connectivity induction for germ maps.
- `ClosedGermDatum`: the data of HTT Corollary 7.1.5.6, with an arbitrary restriction morphism
  `u : F ⟶ i_* G`.
- `ClosedGermDatum.isGermEquivalence_of_isFiberProductClosed`: HTT Corollary 7.1.5.6 for every
  class of data satisfying the two inputs of the printed proof.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

section GermEdge

variable {X : Type u} [TopologicalSpace X]
  {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}

/-- The map of germs `colim_{Y ⊆ V} F(V) ⟶ colim_{Y ⊆ V} G(V)` along a subset `Y` induced by a
morphism `f : F ⟶ G` of sheaves of spaces, as an edge of `spaces`, for one choice of germ
transformation. -/
@[expose] def germEdge (f : Edge F G) (Y : Set (ULift.{u + 1} X)) :=
  Edge.mk' (SSet.yonedaEquiv
    (transformationEdge (exists_isGermTransformation f Y).choose (simplicialRightConeVertex _)))

/-- `f` is an equivalence on germs along `Y` iff the chosen map of germs is an equivalence. -/
theorem isGermEquivalence_iff_isIso_germEdge (f : Edge F G) (Y : Set (ULift.{u + 1} X)) :
    IsGermEquivalence f Y ↔ IsIso (homMk (germEdge f Y)) :=
  (exists_isGermTransformation f Y).choose_spec.isGermEquivalence_iff

/-- **Connectivity induction for germs.** Let `f i : F i ⟶ G i` be a family of morphisms of
sheaves of spaces and `Y i` subsets. If every map of germs along `Y i` is an effective epimorphism
and the family of maps of germs is closed under fibre products, then every `f i` is an equivalence on
germs along `Y i`. -/
theorem isGermEquivalence_of_isFiberProductClosed {ι : Type v} {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)]
    {F G : ∀ i, (sheavesOfSpace (ULift.{u + 1} (X i)) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : ∀ i, Edge (F i) (G i)) (Y : ∀ i, Set (ULift.{u + 1} (X i)))
    (h0 : ∀ i, IsEffectiveEpimorphism (germEdge (f i) (Y i)))
    (hstep : IsFiberProductClosed fun i ↦ germEdge (f i) (Y i)) (i : ι) :
    IsGermEquivalence (f i) (Y i) :=
  (isGermEquivalence_iff_isIso_germEdge (f i) (Y i)).2 (hstep.isIso_homMk h0 i)

end GermEdge

/-- The data of [HTT Corollary 7.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726):
a paracompact Hausdorff space `X`, a closed subset `Y` with inclusion `i`, a sheaf of spaces `F` on
`X`, a sheaf of spaces `G` on `Y` (in the corollary `G = i^* F`), and a morphism `u : F ⟶ i_* G`
(in the corollary the unit of `i^* ⊣ i_*`). Sheaves are taken on the universe lifts, as everywhere
for sheaves of small spaces in the Book. -/
structure ClosedGermDatum where
  /-- The ambient space. -/
  X : Type u
  [topologicalSpace : TopologicalSpace X]
  [t2Space : T2Space X]
  [paracompactSpace : ParacompactSpace X]
  /-- The closed subset. -/
  Y : Set X
  isClosed : IsClosed Y
  /-- The sheaf on `X`. -/
  F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌
  /-- The sheaf on `Y`, in the corollary `i^* F`. -/
  G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌
  /-- The morphism `F ⟶ i_* G`, in the corollary the restriction morphism. -/
  u : Edge F ((sheafDirectImage
    (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))
    spaces.{u}).app (op ⦋0⦌) G)

attribute [instance] ClosedGermDatum.topologicalSpace ClosedGermDatum.t2Space
  ClosedGermDatum.paracompactSpace

namespace ClosedGermDatum

/-- The closed subset `Y`, in the universe lift of `X`. -/
abbrev liftedY (d : ClosedGermDatum.{u}) : Set (ULift.{u + 1} d.X) := ULift.down ⁻¹' d.Y

/-- The printed map `α_F : colim_{Y ⊆ U} F(U) ⟶ (i^* F)(Y)`: the map of germs along `Y` induced by
`u : F ⟶ i_* G`. -/
abbrev α (d : ClosedGermDatum.{u}) := germEdge d.u d.liftedY

/-- **HTT Corollary 7.1.5.6, by connectivity induction.** Let `S` be a class of data as in the
corollary. Suppose that

1. for every datum in `S` the map `α_F` is surjective on path components (an effective
   epimorphism), which is the content of HTT Corollary 7.1.5.5, and
2. the maps `α_F` for data in `S` are closed under fibre products: for two points of
   `colim F(U)`, the induced map of fibre products is equivalent to `α_G` for a datum in `S` (in the
   printed proof `G = 1 ×_F 1` on a paracompact neighbourhood of `Y`, by left exactness of `i^*` and
   HTT Proposition 5.3.3.3).

Then for every datum in `S` the morphism `u : F ⟶ i_* G` is an equivalence on germs along `Y`,
that is, `α_F` is a homotopy equivalence. -/
theorem isGermEquivalence_of_isFiberProductClosed (S : Set ClosedGermDatum.{u})
    (h0 : ∀ d ∈ S, IsEffectiveEpimorphism d.α)
    (hstep : IsFiberProductClosed fun d : S ↦ d.1.α) {d : ClosedGermDatum.{u}} (hd : d ∈ S) :
    IsGermEquivalence d.u d.liftedY :=
  HigherToposTheory.isGermEquivalence_of_isFiberProductClosed (fun d : S ↦ d.1.u)
    (fun d : S ↦ d.1.liftedY) (fun d ↦ h0 d.1 d.2) hstep ⟨d, hd⟩

end ClosedGermDatum

end

end HigherToposTheory
