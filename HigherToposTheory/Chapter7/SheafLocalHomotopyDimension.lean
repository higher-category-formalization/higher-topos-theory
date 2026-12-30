module

public import HigherToposTheory.Chapter7.CoveringDimension
public import HigherToposTheory.Chapter7.EnoughPointsSheaves
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Sets.Opens

import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.KSheavesToSheaves
import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SheafGenerators
import HigherToposTheory.Chapter7.SheafSectionsCoveringDimension
import all HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Spaces whose sheaves are locally of finite homotopy dimension

Let `X` be a topological space. We show that the ∞-topos `Shv(X)` is locally of homotopy dimension
at most `n` in the sense of [HTT Definition
7.2.1.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738) in the following cases.

- `X` has a basis closed under binary intersections whose members are paracompact and normal of
  covering dimension at most `n`. This holds for a paracompact Hausdorff space of covering dimension
  at most `n`, with the open `Fσ` subsets as basis, and for a space with an open cover by metrizable
  spaces of covering dimension at most `n`. The latter need not be paracompact or Hausdorff.
- `n = 0`, and every point of `X` has a finite open neighbourhood. This holds for finite spaces.

By [HTT Corollary 7.2.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742) the ∞-topos
`Shv(X)` has enough points in these cases.

## Proof

Let `B` be a set of open subsets such that every sheaf is the right Kan extension of its restriction
to `B`. Then `Shv(X)` is generated under small colimits by objects `h V` with `V` in `B`, such that
morphisms from `h V` to a sheaf `F` in the homotopy category are the path components of `F(V)`
(`exists_generators_sheavesOfSpace`). So the slice over `h V` has homotopy dimension at most `n` as
soon as `F(V) ⟶ G(V)` is surjective on path components for every `n`-connective morphism `F ⟶ G`.

In the first case we take the given basis, and the surjectivity is a relative form of
[HTT Theorem 7.2.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=757).

In the second case `B` consists of the open subsets `V` which are the smallest neighbourhood of one
of their points. The surjectivity for `n = 0` holds since every cover of `V` contains `V`. A sheaf
is a right Kan extension from `B` by induction (`IsSheaf.isLimitDiagram_posetCone_smallest`): let
`U` be a finite open subset which does not belong to `B`. The open subsets `W` of `U` with `W ≠ U`
cover `U`, so `F(U)` is the limit of the `F(W)`, and each `F(W)` is the limit of `F` over the
members of `B` contained in `W`.

The finiteness condition cannot be dropped. Consider the points `aₙ`, `bₙ` for `n ≥ 0`, where the
nonempty open subsets are `Pₙ = {aₘ, bₘ | m ≥ n}`, `Aₙ = {aₙ} ∪ Pₙ₊₁` and `Bₙ = {bₙ} ∪ Pₙ₊₁`. There
is a sheaf with `F(Pₙ) = K(ℤ, n)` and contractible `F(Aₙ)` and `F(Bₙ)`, since the sheaf condition
for `Pₙ = Aₙ ∪ Bₙ` is that `F(Pₙ)` is the loop space of `F(Pₙ₊₁)`. Its stalks `F(Aₙ)` and `F(Bₙ)`
at the points are contractible, but `F` is not a final object.

## Main results

- `isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_basis`: the general criterion.
- `isLocallyOfHomotopyDimensionLE_of_isBasis_hasCoveringDimLE`: bases of paracompact normal
  open subsets of covering dimension at most `n`.
- `HasCoveringDimLE.isLocallyOfHomotopyDimensionLE_sheavesOfSpace`: paracompact Hausdorff spaces.
- `isLocallyOfHomotopyDimensionLE_of_forall_metrizableSpace`: locally metrizable spaces.
- `isLocallyOfHomotopyDimensionLE_zero_of_forall_finite`: locally finite spaces.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### The general criterion -/

private theorem surjective_mapπ₀_spacesHom_ofEq {x y x' y' : spaces.{u} _⦋0⦌} (e : Edge x y)
    (hx : x = x') (hy : y = y') (h : Function.Surjective (mapπ₀ (spacesHom (e.ofEq hx hy)).hom)) :
    Function.Surjective (mapπ₀ (spacesHom e).hom) := by
  subst hx hy
  exact h

/-- **A criterion for local homotopy dimension at most `n`.** Let `B` be a set of open subsets of
`X` such that for every sheaf of spaces `F` and every open subset `U` the value `F(U)` is the limit
of `F` over the members of `B` contained in `U`. Suppose that for every `n`-connective morphism
`F ⟶ G` of sheaves and every `V` in `B` the map `F(V) ⟶ G(V)` is surjective on path components. Then
`Shv(X)` is locally of homotopy dimension at most `n`. -/
theorem isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_basis {X : Type (u + 1)}
    [TopologicalSpace X] [Small.{u} X] {B : Set (Opens X)}
    (hB : ∀ F : nerve (Opens X)ᵒᵖ ⟶ spaces.{u}, IsSheaf F →
      ∀ U, IsLimitDiagram (posetCone (· ∈ B) U ≫ F)) (n : WithBot ℕ)
    (hn : ∀ V ∈ B, ∀ {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G),
      IsNConnective (n.map fun k : ℕ ↦ (k : WithTop ℕ)) f →
        Function.Surjective (mapπ₀ (sheafSectionsMap f V))) :
    IsLocallyOfHomotopyDimensionLE.{u} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) n := by
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  have hC := (isInfinityTopos_sheavesOfSpace X).connectivityAmbient
  have := hC.quasicategory
  obtain ⟨h, hgen, hrep⟩ := exists_generators_sheavesOfSpace B hB
  have hdim (V : B) : HasHomotopyDimensionLE (simplicialOvercategory
      (SSet.const (h V) : (Δ[0] : SSet.{u + 1}) ⟶ sheavesOfSpace X spaces.{u}))
      (overcategoryVertex (Edge.id (h V))) n := by
    obtain ⟨Y⟩ := hrep V
    refine hasHomotopyDimensionLE_slice_of_forall_section hC.exists_isInfinityColimit _ n
      fun F p hp ↦ exists_comp_eq_of_corepresentableBy _ Y p ?_ (𝟙 _)
    have hs := hn V V.2 p hp
    unfold sheafSectionsMap sheafValueMap at hs
    exact surjective_mapπ₀_spacesHom_ofEq _ _ _ hs
  refine ⟨Shrink.{u} B, fun i ↦ h ((equivShrink B).symm i), ?_, fun i ↦ hdim _⟩
  have hr : Set.range (fun i ↦ h ((equivShrink B).symm i)) = Set.range h :=
    (equivShrink B).symm.surjective.range_comp h
  rwa [hr]

/-! ### Covering dimension -/

/-- **Bases of open subsets of covering dimension at most `n`.** Let `B` be a basis of `X` which is
closed under binary intersections. Suppose that the members of `B` are paracompact and normal and
have covering dimension at most `n`. Then `Shv(X)` is locally of homotopy dimension at most `n`. -/
theorem isLocallyOfHomotopyDimensionLE_of_isBasis_hasCoveringDimLE {X : Type u}
    [TopologicalSpace X] {B : Set (Opens (ULift.{u + 1} X))} (hB : Opens.IsBasis B)
    (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B) {n : ℕ}
    (hn : ∀ V ∈ B, NormalSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V) ∧
      ParacompactSpace ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V) ∧
      HasCoveringDimLE ((Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr V) n) :
    IsLocallyOfHomotopyDimensionLE.{u}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) n :=
  isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_basis
    (fun _ hF ↦ hF.isLimitDiagram_posetCone_basis hB hinf) n fun V hV _ _ _ hf ↦
      have ⟨_, _, hV⟩ := hn V hV
      hf.surjective_mapπ₀_of_hasCoveringDimLE _ hV

/-- **Paracompact Hausdorff spaces of covering dimension at most `n`.** Let `X` be a paracompact
Hausdorff space of covering dimension at most `n`. Then `Shv(X)` is locally of homotopy dimension at
most `n`. The open subsets of `X` need not be paracompact. -/
theorem HasCoveringDimLE.isLocallyOfHomotopyDimensionLE_sheavesOfSpace {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {n : ℕ} (hX : HasCoveringDimLE X n) :
    IsLocallyOfHomotopyDimensionLE.{u}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) n :=
  isLocallyOfHomotopyDimensionLE_of_isBasis_hasCoveringDimLE (isBasis_liftedParacompactOpenBasis X)
    (fun _ hV _ hW ↦ inter_mem_paracompactOpenBasis hV hW) fun _ hV ↦
      have := paracompactSpace_of_mem_paracompactOpenBasis hV
      ⟨inferInstance, this, hX.of_isOpen (Opens.isOpen _)⟩

/-- **Locally metrizable spaces of covering dimension at most `n`.** Suppose that every point of `X`
has an open neighbourhood which is metrizable and has covering dimension at most `n`. Then `Shv(X)`
is locally of homotopy dimension at most `n`. The space `X` need not be paracompact or Hausdorff. -/
theorem isLocallyOfHomotopyDimensionLE_of_forall_metrizableSpace {X : Type u} [TopologicalSpace X]
    {n : ℕ} (hX : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ MetrizableSpace U ∧ HasCoveringDimLE U n) :
    IsLocallyOfHomotopyDimensionLE.{u}
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) n := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  refine isLocallyOfHomotopyDimensionLE_of_isBasis_hasCoveringDimLE
    (B := {V | ∃ U : Opens X, φ V ≤ U ∧ MetrizableSpace U ∧ HasCoveringDimLE U n})
    (Opens.isBasis_iff_nbhd.2 fun {V x} hx ↦ ?_)
    (fun _ ⟨U, hVU, hU⟩ _ _ ↦ ⟨U, (φ.monotone inf_le_left).trans hVU, hU⟩)
    fun V ⟨U, hVU, _, hU⟩ ↦ ?_
  · obtain ⟨U, hxU, hU⟩ := hX x.down
    obtain ⟨U, rfl⟩ := φ.surjective U
    exact ⟨V ⊓ U, ⟨φ U, φ.monotone inf_le_right, hU⟩, ⟨hx, hxU⟩, inf_le_left⟩
  · -- An open subset of a metrizable space of covering dimension at most `n`.
    let e : ((↑) ⁻¹' (φ V : Set X) : Set U) ≃ₜ φ V :=
      { toFun x := ⟨x.1.1, x.2⟩
        invFun x := ⟨⟨x.1, hVU x.2⟩, x.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have : MetrizableSpace (φ V) := (Topology.IsEmbedding.inclusion hVU).metrizableSpace
    have : ParacompactSpace (φ V) := by
      let := metrizableSpaceMetric (φ V)
      infer_instance
    have := e.isClosedEmbedding.paracompactSpace
    exact ⟨inferInstance, inferInstance,
      (hU.of_isOpen ((φ V).isOpen.preimage continuous_subtype_val)).of_homeomorph e⟩

/-! ### Locally finite spaces -/

section Finite

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- The open subsets which are the smallest open neighbourhood of one of their points. -/
@[expose] def smallestNeighborhoods (X : Type u) [TopologicalSpace X] : Set (Opens X) :=
  {U | ∃ x ∈ U, ∀ V : Opens X, x ∈ V → U ≤ V}

/-- **Sheaves are determined by the smallest neighbourhoods.** Suppose that every point of `X` has a
finite open neighbourhood. Let `F` be a sheaf on `X` with values in a quasicategory. Then `F(U)` is
the limit of `F` over the open subsets of `U` which are the smallest neighbourhood of a point. -/
theorem IsSheaf.isLimitDiagram_posetCone_smallest {X : Type u} [TopologicalSpace X] {C : SSet.{u}}
    [C.Quasicategory] (hX : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ (U : Set X).Finite)
    {F : nerve (Opens X)ᵒᵖ ⟶ C} (hF : IsSheaf F) (U : Opens X) :
    IsLimitDiagram (posetCone (· ∈ smallestNeighborhoods X) U ≫ F) := by
  let B : Set (Opens X) := {U | (U : Set X).Finite}
  have hB : Opens.IsBasis B := Opens.isBasis_iff_nbhd.2 fun {V x} hx ↦ by
    obtain ⟨W, hxW, hW⟩ := hX x
    exact ⟨V ⊓ W, hW.subset (Set.inter_subset_right), ⟨hx, hxW⟩, inf_le_left⟩
  have hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B := fun V hV W _ ↦ hV.subset Set.inter_subset_left
  have hsub {V : Opens X} (hV : V ∈ smallestNeighborhoods X) : V ∈ B := by
    obtain ⟨x, -, hx⟩ := hV
    obtain ⟨W, hxW, hW⟩ := hX x
    exact hW.subset (hx W hxW)
  -- Finite open subsets, by induction on the number of points.
  have key (m : ℕ) : ∀ V : Opens X, V ∈ B → (V : Set X).ncard = m →
      IsLimitDiagram (posetCone (· ∈ smallestNeighborhoods X) V ≫ F) := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro V hV hm
      by_cases hVs : V ∈ smallestNeighborhoods X
      · exact isLimitDiagram_posetCone_of_prop F hVs
      let S : Set (Opens X) := {W | W < V}
      have hS : IsCoveringSieve V S := by
        refine ⟨fun W₁ W₂ h h₁ ↦ lt_of_le_of_lt h h₁, fun W hW ↦ le_of_lt hW, fun x hx ↦ ?_⟩
        have hx' : ¬ ∀ W : Opens X, x ∈ W → V ≤ W := fun h ↦ hVs ⟨x, hx, h⟩
        push Not at hx'
        obtain ⟨W, hxW, hW⟩ := hx'
        exact Set.mem_iUnion₂.2 ⟨V ⊓ W, inf_lt_left.2 hW, hx, hxW⟩
      exact (isLimitDiagram_posetCone_iff_of_middle F
        (fun W (hW : W ≤ V) hWs ↦ lt_of_le_of_ne hW (by rintro rfl; exact hVs hWs)) fun W hWV hW ↦
          ih _ (hm ▸ Set.ncard_lt_ncard hW hV) W (hV.subset hWV) rfl).1 (hF V S hS)
  exact (isLimitDiagram_posetCone_iff_of_middle F (fun _ _ ↦ hsub) fun V _ hV ↦
    key _ V hV rfl).1 (hF.isLimitDiagram_posetCone_basis hB hinf U)

/-- **Locally finite spaces.** Suppose that every point of `X` has a finite open neighbourhood, for
example that `X` is finite. Then `Shv(X)` is locally of homotopy dimension at most `0`. -/
theorem isLocallyOfHomotopyDimensionLE_zero_of_forall_finite [Small.{u} X]
    (hX : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ (U : Set X).Finite) :
    IsLocallyOfHomotopyDimensionLE.{u} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) 0 :=
  isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_basis
    (fun _ hF ↦ hF.isLimitDiagram_posetCone_smallest hX) 0 fun _ ⟨_, hx, hV⟩ _ _ _ hf ↦
      IsNConnective.surjective_mapπ₀_of_forall_le hf hx hV

end Finite

end HigherToposTheory
