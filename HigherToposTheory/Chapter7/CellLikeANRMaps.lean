module

public import HigherToposTheory.Chapter7.CellLikeSheafMaps
public import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.TietzeExtension

import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

/-!
# Cell-like maps of locally compact ANRs

[HTT Proposition 7.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800) compares three
conditions on a proper map `p : X ⟶ Y` of locally compact absolute neighborhood retracts (ANRs):

1. the geometric morphism `p_* : Shv(X) ⟶ Shv(Y)` is cell-like, that is, `p^*` is fully faithful;
2. for every open subset `U ⊆ Y` the restriction `X ×_Y U ⟶ U` is a homotopy equivalence;
3. every fibre `X_y` has trivial shape.

Properness of `p_*` (HTT Definition 7.3.1.4), which is the other half of HTT Definition 7.3.6.1,
is not yet available in the Book. For a proper map of locally compact Hausdorff spaces it is HTT
Theorem 7.3.1.16, so condition (1) is stated as full faithfulness of `p^*`, as in the treatment of
HTT Corollary 7.3.6.5 in `HigherToposTheory.Chapter7.CellLikeSheafMaps`.

* `IsAbsoluteNeighborhoodRetract`: the definition at the start of HTT §7.3.6.
* `isAbsoluteNeighborhoodRetract_of_tietzeExtension`: metrizable Tietze extension spaces, such
  as `ℝ` and `ℝ × [0, 1]`, are ANRs.
* `isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence`: `p^*` is fully faithful if and
  only if `Γ(U, F) ⟶ Γ(p⁻¹ U, p^* F)` is an equivalence for every sheaf `F` and every open `U`.
  This holds for every continuous map and is the reduction in the proof of (2) ⇒ (1).
* `hasTrivialSheafShape_fibre_of_isFullyFaithful_of_isAbsoluteNeighborhoodRetract`: (1) ⇒ (3).
* `cellLike_tfae`: the three conditions are equivalent, given the three inputs of the printed
  proof that are not yet in the Book, as explicit hypotheses:
  - `ShapeEquivalenceHomotopyEquivalence` for (1) ⇒ (2): HTT Remark 7.3.6.3 and Proposition
    7.1.6.8, with the classical fact that ANRs have the homotopy type of CW complexes;
  - `HomotopyEquivalenceSectionsEquivalence` for (2) ⇒ (1): HTT Corollary 7.1.4.4 and Proposition
    7.1.5.1, for a proper map of locally compact ANRs satisfying (2) for every open subset;
  - `CellLikeRestrictionHomotopyEquivalence` for (3) ⇒ (2): the classical theorem cited as [37].
-/

public section

open CategoryTheory SSet TopologicalSpace Topology
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Absolute neighborhood retracts -/

/-- **Absolute neighborhood retracts.** A topological space `X` is an absolute neighborhood retract
if `X` is metrizable and, for every closed embedding `i : X ⟶ M` in a metric space `M`, there is an
open set `U ⊆ M` containing `i(X)` such that `i : X ⟶ U` has a left inverse. This is the definition
at the start of [HTT §7.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=798). -/
@[expose] def IsAbsoluteNeighborhoodRetract (X : Type u) [TopologicalSpace X] : Prop :=
  MetrizableSpace X ∧
    ∀ (M : Type u) [MetricSpace M] (i : X → M), IsClosedEmbedding i →
      ∃ U : Set M, IsOpen U ∧ Set.range i ⊆ U ∧
        ∃ r : C(U, X), ∀ x (hx : i x ∈ U), r ⟨i x, hx⟩ = x

/-- A metrizable space with the Tietze extension property, such as `ℝ`, `ℝ × ℝ` or a point, is an
absolute neighborhood retract. In fact one may take `U = M`. -/
theorem isAbsoluteNeighborhoodRetract_of_tietzeExtension (X : Type u) [TopologicalSpace X]
    [MetrizableSpace X] [TietzeExtension.{u, u} X] : IsAbsoluteNeighborhoodRetract X := by
  refine ⟨inferInstance, fun M _ i hi ↦ ?_⟩
  let e := hi.isEmbedding.toHomeomorph
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hi.isClosed_range (e.symm : C(_, X))
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, g.comp ⟨Subtype.val, continuous_subtype_val⟩,
    fun x _ ↦ ?_⟩
  have h := congrArg (fun f : C(Set.range i, X) ↦ f (e x)) hg
  exact h.trans (e.symm_apply_apply x)

theorem IsAbsoluteNeighborhoodRetract.metrizableSpace {X : Type u} [TopologicalSpace X]
    (h : IsAbsoluteNeighborhoodRetract X) : MetrizableSpace X :=
  h.1

theorem IsAbsoluteNeighborhoodRetract.t2Space {X : Type u} [TopologicalSpace X]
    (h : IsAbsoluteNeighborhoodRetract X) : T2Space X :=
  have := h.1
  inferInstance

/-! ### Homotopy equivalences over open subsets -/

/-- A continuous map `f` is a homotopy equivalence if it is the underlying map of a homotopy
equivalence. -/
@[expose] def IsHomotopyEquivalence {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv A B, e.toFun = f

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Condition (2) of HTT Proposition 7.3.6.6: for every open subset `U ⊆ Y` the restriction
`X ×_Y U ⟶ U` of `p` is a homotopy equivalence. -/
@[expose] def RestrictsToHomotopyEquivalences (p : C(X, Y)) : Prop :=
  ∀ U : Opens Y, IsHomotopyEquivalence (p.restrictPreimage U)

/-- The open subset of the copy of `Y` in the next universe that corresponds to `U`. -/
@[expose] def uliftOpens (U : Opens Y) : Opens (ULift.{u + 1} Y) :=
  ⟨ULift.down ⁻¹' U, U.isOpen.preimage continuous_uliftDown⟩

theorem exists_uliftOpens_eq (V : Opens (ULift.{u + 1} Y)) : ∃ U : Opens Y, uliftOpens U = V :=
  ⟨⟨ULift.up ⁻¹' V, V.isOpen.preimage continuous_uliftUp⟩, rfl⟩

/-- The unit `F ⟶ p_* p^* F` is an equivalence on sections over `U`, that is,
`Γ(U, F) ⟶ Γ(p⁻¹ U, p^* F)` is an equivalence. This does not depend on the choice of the unit. -/
@[expose] def IsSectionsEquivalence (p : C(X, Y)) (U : Opens Y)
    (F : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ η : AdjunctionUnitTransformation (sheafPullback (uliftContinuousMap.{u, u + 1} p))
      (sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}), η.IsUnit →
    IsIso (homMk ((η.component F).map (sheafEvaluation spaces.{u} (uliftOpens U))))

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem isIso_homMk_ofEq_iff' {C : SSet.{u}} {x y x' y' : C _⦋0⦌} (e : Edge x y)
    (hx : x = x') (hy : y = y') : IsIso (homMk (e.ofEq hx hy)) ↔ IsIso (homMk e) := by
  subst hx hy
  rfl

/-- **Full faithfulness on sections.** For every continuous map `p : X ⟶ Y`, the inverse image
`p^* : Shv(Y) ⟶ Shv(X)` is fully faithful if and only if `Γ(U, F) ⟶ Γ(p⁻¹ U, p^* F)` is an
equivalence for every sheaf `F` on `Y` and every open subset `U ⊆ Y`. The implication from right to
left is the first reduction in the proof of (2) ⇒ (1) of HTT Proposition 7.3.6.6. -/
theorem isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence (p : C(X, Y)) :
    SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)) ↔
      ∀ U F, IsSectionsEquivalence p U F := by
  constructor
  · intro h U F η hη
    exact isIso_unit_map_sheafEvaluation h η hη F (uliftOpens U)
  · intro h
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
      (sheafPullback_isLeftAdjoint (uliftContinuousMap.{u, u + 1} p))
    refine (η.isFullyFaithful_iff_isIso_component hη).2 fun F ↦ ?_
    refine isIso_homMk_iff_forall_isIso_sheafValueMap.2 fun V ↦ ?_
    obtain ⟨U, rfl⟩ := exists_uliftOpens_eq V
    unfold sheafValueMap
    rw [isIso_homMk_ofEq_iff']
    exact h U F η hη

/-! ### The equivalence of the three conditions -/

/-- **Shape equivalences of ANRs (input for (1) ⇒ (2)).** Let `p : X ⟶ Y` be a map of ANRs and let
`U ⊆ Y` be open. If `Γ(U, F) ⟶ Γ(p⁻¹ U, p^* F)` is an equivalence for every sheaf `F` on `Y`, then
`X ×_Y U ⟶ U` is a homotopy equivalence. In the printed proof this is HTT Remark 7.3.6.3 (the
restriction is a shape equivalence) followed by HTT Proposition 7.1.6.8 and the classical fact that
ANRs have the homotopy type of CW complexes. The printed argument only uses constant sheaves `F`,
so assuming the equivalence for all sheaves `F` makes the premise stronger and the input weaker. -/
@[expose] def ShapeEquivalenceHomotopyEquivalence : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X, Y)),
    IsAbsoluteNeighborhoodRetract X → IsAbsoluteNeighborhoodRetract Y → ∀ U : Opens Y,
      (∀ F, IsSectionsEquivalence p U F) → IsHomotopyEquivalence (p.restrictPreimage U)

/-- **Sections along restriction homotopy equivalences (input for (2) ⇒ (1)).** Let `p : X ⟶ Y` be
a proper map of locally compact ANRs such that, for every open `U ⊆ Y`, the restriction
`X ×_Y U ⟶ U` is a homotopy equivalence. Then `Γ(U, F) ⟶ Γ(p⁻¹ U, p^* F)` is an equivalence for
every sheaf `F` on `Y` and every open `U ⊆ Y`. In the printed proof this follows from HTT Corollary
7.1.4.4 (`F` is the sheaf of sections of a fibration `Ỹ ⟶ U`) and HTT Proposition 7.1.5.1
(`p^* F` is the sheaf of sections of `X ×_Y Ỹ`), together with the fact that
`Map_Y(Y, Ỹ) ⟶ Map_Y(X, Ỹ)` is a homotopy equivalence. That last step uses that `p` is a fibrewise
homotopy equivalence over `Y`, which for a proper map of locally compact ANRs follows from (2) for
the whole family of open sets.

Neither the whole family nor properness can be dropped. For the inclusion of a point in `ℝ` and
`U = ℝ` the restriction is a homotopy equivalence, but the comparison for the subterminal sheaf of
`(-∞, 1)` over `ℝ` is `∅ ⟶ *`. The inclusion `(0, ∞) ⟶ [0, ∞)` restricts to a homotopy equivalence
over every open set, but is not proper, and the comparison for the subterminal sheaf of `(0, ∞)`
over `[0, ∞)` is again `∅ ⟶ *`. -/
@[expose] def HomotopyEquivalenceSectionsEquivalence : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X]
    [LocallyCompactSpace Y] (p : C(X, Y)),
    IsAbsoluteNeighborhoodRetract X → IsAbsoluteNeighborhoodRetract Y → IsProperMap p →
      RestrictsToHomotopyEquivalences p → ∀ U F, IsSectionsEquivalence p U F

/-- **Cell-like maps of ANRs (input for (3) ⇒ (2)).** Let `p : X ⟶ Y` be a proper map of locally
compact ANRs whose fibres have trivial shape. Then the restriction `X ×_Y U ⟶ U` is a homotopy
equivalence for every open `U ⊆ Y`. This is the classical theorem cited as [37] in the proof of
HTT Proposition 7.3.6.6. -/
@[expose] def CellLikeRestrictionHomotopyEquivalence : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X]
    [LocallyCompactSpace Y] (p : C(X, Y)),
    IsAbsoluteNeighborhoodRetract X → IsAbsoluteNeighborhoodRetract Y → IsProperMap p →
      (∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))) → RestrictsToHomotopyEquivalences p

/-- **(1) ⇒ (3) of HTT Proposition 7.3.6.6.** Let `p : X ⟶ Y` be a proper map of ANRs with `Y`
locally compact. If `p^*` is fully faithful, then every fibre of `p` has trivial shape. -/
theorem hasTrivialSheafShape_fibre_of_isFullyFaithful_of_isAbsoluteNeighborhoodRetract
    [LocallyCompactSpace Y] {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y) (hp : IsProperMap p)
    (h : SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p))) (y : Y) :
    HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y})) :=
  have := hX.t2Space
  have := hY.t2Space
  hasTrivialSheafShape_preimage_of_isFullyFaithful hp h y

/-- **Cell-like maps of locally compact ANRs.** Let `p : X ⟶ Y` be a proper map of locally compact
ANRs. The following are equivalent:
1. `p^* : Shv(Y) ⟶ Shv(X)` is fully faithful (`p_*` is cell-like);
2. for every open `U ⊆ Y` the restriction `X ×_Y U ⟶ U` is a homotopy equivalence;
3. every fibre `X_y` has trivial shape.

This is [HTT Proposition 7.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800), given
the three inputs of the printed proof that are not yet in the Book as hypotheses. The implication
(1) ⇒ (3) and the reduction of (1) to sections over open subsets use none of them. -/
theorem cellLike_tfae (h₁₂ : ShapeEquivalenceHomotopyEquivalence.{u})
    (h₂₁ : HomotopyEquivalenceSectionsEquivalence.{u})
    (h₃₂ : CellLikeRestrictionHomotopyEquivalence.{u}) [LocallyCompactSpace X]
    [LocallyCompactSpace Y] {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y) (hp : IsProperMap p) :
    [SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)),
      RestrictsToHomotopyEquivalences p,
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))].TFAE := by
  tfae_have 1 → 2 := fun h U ↦
    h₁₂ p hX hY U ((isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence p).1 h U)
  tfae_have 2 → 1 := fun h ↦
    (isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence p).2 (h₂₁ p hX hY hp h)
  tfae_have 1 → 3 :=
    hasTrivialSheafShape_fibre_of_isFullyFaithful_of_isAbsoluteNeighborhoodRetract hX hY hp
  tfae_have 3 → 2 := h₃₂ p hX hY hp
  tfae_finish

end HigherToposTheory
