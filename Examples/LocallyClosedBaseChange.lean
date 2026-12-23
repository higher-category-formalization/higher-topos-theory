module

import HigherToposTheory.Chapter7.DirectImageStalks
import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.LocallyClosedBaseChange
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval
import all HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import all HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter7.LocalFillersHomotopyGroups

/-!
# Examples for base change along locally closed embeddings, and for the test on fibres

Let `p : ℝ × [0, 1] ⟶ ℝ` be the projection. It is proper.

1. Base change holds along the inclusion of the half-open interval `[0, 1)`, and the canonical map
   is an isomorphism for every choice of left adjoints of the direct images on homotopy categories.
   The interval is locally closed in `ℝ`, but neither open nor closed, so this follows neither from
   open base change nor from base change along closed embeddings.
2. Open base change does not need a proper map. For the inclusion of the open interval `(0, 1)` it
   holds for the projection `ℝ × ℝ ⟶ ℝ`, and for all coefficients.
3. The test on fibres detects equivalences after `p_*`, not before. Let `f` be a morphism from the
   subterminal sheaf of the empty set to the one of `U = ℝ × [0, 1)`. It is not an equivalence, but
   both sheaves have no sections over `p⁻¹(V)` if `V` is not empty, so `p_* f` is an equivalence.
   Hence by the theorem `f` induces an equivalence on global sections over every segment
   `{t} × [0, 1]`.
-/

open CategoryTheory Opposite SSet TopologicalSpace Topology
open HigherToposTheory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial unitInterval

universe u

namespace Examples.LocallyClosedBaseChange

noncomputable section

/-- The projection of `ℝ × [0, 1]` to the real line. -/
def projection : C(ℝ × I, ℝ) := ContinuousMap.fst

theorem isProperMap_projection : IsProperMap projection := isProperMap_fst_of_compactSpace

/-! ### Base change to a half-open interval -/

/-- The half-open interval `[0, 1)`. -/
abbrev T : Set ℝ := Set.Ico 0 1

theorem isLocallyClosed_T : IsLocallyClosed T :=
  isClosed_Ici.isLocallyClosed.inter isOpen_Iio.isLocallyClosed

theorem not_isOpen_T : ¬ IsOpen T := fun h ↦ by
  have h' : (0 : ℝ) ∈ interior T := h.interior_eq.symm ▸ ⟨le_rfl, one_pos⟩
  rw [interior_Ico] at h'
  exact lt_irrefl _ h'.1

theorem not_isClosed_T : ¬ IsClosed T := fun h ↦ by
  have h' : (1 : ℝ) ∈ closure T := by
    rw [closure_Ico (zero_ne_one' ℝ)]
    exact ⟨zero_le_one, le_rfl⟩
  exact lt_irrefl _ (h.closure_eq ▸ h').2

/-- The inclusion of the half-open interval. -/
def interval : C(T, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

theorem isEmbedding_interval : IsEmbedding interval := .subtypeVal

theorem range_interval : Set.range interval = T := Subtype.range_coe

/-- The inclusion of `T × [0, 1]`. -/
def strip : C(T × I, ℝ × I) := interval.prodMap (ContinuousMap.id I)

/-- Direct images of sheaves of spaces commute with the restriction to the half-open interval: the
canonical transformation is an isomorphism, for all left adjoints of the two direct images. -/
example {L : (sheavesOfSpace (ULift.{1} ℝ) spaces.{0} : SSet.{1}).HomotopyCategory ⥤
      (sheavesOfSpace (ULift.{1} T) spaces.{0} : SSet.{1}).HomotopyCategory}
    {L' : (sheavesOfSpace (ULift.{1} (ℝ × I)) spaces.{0} : SSet.{1}).HomotopyCategory ⥤
      (sheavesOfSpace (ULift.{1} (T × I)) spaces.{0} : SSet.{1}).HomotopyCategory}
    (adj : L ⊣ mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{0, 1} interval)
      spaces.{0}))
    (adj' : L' ⊣ mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{0, 1} strip)
      spaces.{0})) :
    IsIso (pushPullTransform adj adj' (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{0, 1} projection)
      (p' := uliftContinuousMap.{0, 1} (ContinuousMap.fst : C(T × I, T)))
      spaces.{0} fun _ ↦ rfl)).hom) :=
  (isLeftAdjointable_iff_isIso_pushPullTransform adj adj' _).1
    (isLeftAdjointableSquare_sheafDirectImage_locallyClosed_spaces isProperMap_projection
      isEmbedding_interval (isEmbedding_interval.prodMap .id)
      (range_interval.symm ▸ isLocallyClosed_T) (fun _ ↦ rfl)
      fun x z h ↦ ⟨(z, x.2), Prod.ext h.symm rfl, rfl⟩)

/-! ### Open base change for a map which is not proper -/

/-- The projection of the plane to a line. -/
def planeProjection : C(ℝ × ℝ, ℝ) := ContinuousMap.fst

/-- The projection of the plane to a line is not proper. -/
theorem not_isProperMap_planeProjection : ¬ IsProperMap planeProjection := fun h ↦ by
  have h' := (h.isCompact_preimage (isCompact_singleton (x := (0 : ℝ)))).image continuous_snd
  exact noncompact_univ ℝ (h'.of_isClosed_subset isClosed_univ fun t _ ↦ ⟨(0, t), rfl, rfl⟩)

/-- The inclusion of the open interval `(0, 1)`. -/
def openInterval : C(Set.Ioo (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

theorem isOpenEmbedding_openInterval : IsOpenEmbedding openInterval :=
  isOpen_Ioo.isOpenEmbedding_subtypeVal

/-- The inclusion of `(0, 1) × ℝ`. -/
def openStrip : C(Set.Ioo (0 : ℝ) 1 × ℝ, ℝ × ℝ) := openInterval.prodMap (.id ℝ)

theorem isOpenEmbedding_openStrip : IsOpenEmbedding openStrip :=
  isOpenEmbedding_openInterval.prodMap .id

/-- Open base change along `(0, 1) ⟶ ℝ` for the projection of the plane, with coefficients in any
quasicategory. -/
example (C : SSet.{0}) [C.Quasicategory] : IsLeftAdjointableSquare (strictSquareIso
    (sheafDirectImage_square (p := planeProjection) (i := openInterval) (p' := ContinuousMap.fst)
      (i' := openStrip) C fun _ ↦ rfl)) :=
  isLeftAdjointableSquare_sheafDirectImage_open C isOpenEmbedding_openInterval
    isOpenEmbedding_openStrip (fun _ ↦ rfl) fun x z h ↦ ⟨(z, x.2), Prod.ext h.symm rfl, rfl⟩

/-! ### The test on fibres -/

/-- The strip `ℝ × [0, 1]` in `Type 1`. -/
abbrev Strip : Type 1 := ULift.{1} (ℝ × I)

/-- The open subset `ℝ × [0, 1)` of the strip. -/
def U : Opens Strip := ⟨{x | x.down.2 < 1}, isOpen_lt (by fun_prop) continuous_const⟩

/-- The segment `{t} × [0, 1]`, as a map from the unit interval. -/
def segment (t : ℝ) : C(I, ℝ × I) := ⟨fun s ↦ (t, s), by fun_prop⟩

theorem injective_segment (t : ℝ) : Function.Injective (segment t) :=
  fun _ _ h ↦ congrArg Prod.snd h

theorem range_segment (t : ℝ) : Set.range (segment t) = projection ⁻¹' {t} :=
  Set.ext fun x ↦ ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨x.2, Prod.ext (Eq.symm h) rfl⟩⟩

variable (f : Edge (openSubterminal (⊥ : Opens Strip)) (openSubterminal U))

/-- A morphism from the subterminal sheaf of the empty set to that of `U`. -/
theorem nonempty_edge : Nonempty (Edge (openSubterminal (⊥ : Opens Strip)) (openSubterminal U)) :=
  nonempty_edge_openSubterminal fun _ hV ↦ isFinal_sheafValue_openSubterminal (hV.trans bot_le)

/-- The morphism is not an equivalence, because only the second sheaf has a section over `U`. -/
theorem not_isIso : ¬ IsIso (homMk f) := fun h ↦ by
  have hU := isIso_homMk_iff_forall_isIso_sheafValueMap.1 h U
  have h₁ : ¬ U ≤ ⊥ := fun h ↦ h (show (⟨(0, 0)⟩ : Strip) ∈ U from zero_lt_one' I)
  obtain ⟨e, -⟩ := homMk_surjective (inv (homMk (sheafValueMap f U)))
  exact not_nonempty_iff.2 (isEmpty_sheafSections_openSubterminal h₁)
    (presheaves.spaceNonempty_of_edge e
      (nonempty_sheafSections_openSubterminal_iff.2 le_rfl))

/-- The direct image of the morphism to the real line is an equivalence. -/
theorem isIso_directImage :
    IsIso (homMk (f.map (sheafDirectImage (uliftContinuousMap projection) spaces.{0}))) := by
  refine isIso_homMk_iff_forall_isIso_sheafValueMap.2 fun V ↦ ?_
  by_cases hV : V ≤ ⊥
  · have h (O : Opens Strip) : LeanFormalizations.Quasicategories.IsFinal spaces.{0}
        (sheafValue ((sheafDirectImage (uliftContinuousMap projection) _).app (op ⦋0⦌)
          (openSubterminal O)) V) := by
      rw [sheafValue_sheafDirectImage]
      exact isFinal_sheafValue_openSubterminal fun x hx ↦ (hV hx).elim
    exact isIso_homMk_of_isFinal (h _) (h _) _
  · obtain ⟨t, ht, -⟩ := IsConcreteLE.not_le_iff_exists.1 hV
    refine isIso_homMk_of_isEmpty _ ?_
    rw [sheafValue_sheafDirectImage]
    exact isEmpty_sheafSections_openSubterminal fun h ↦
      lt_irrefl (1 : I) (h (show (⟨(t.down, 1)⟩ : Strip) ∈ _ from ht))

/-- The morphism induces an equivalence of global sections on every segment. -/
theorem isIso_segment (t : ℝ) : IsIso (homMk (f.map (sheafInverseImage
    hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      (i := uliftContinuousMap (segment t)) (ULift.map_injective.2 (injective_segment t)) ≫
        sheafGlobalSections (ULift.{1} I) spaces.{0}))) :=
  (hasCoveringDimLE_one_real.isIso_homMk_sheafDirectImage_iff f isProperMap_projection
    injective_segment range_segment).1 (isIso_directImage f) t

end

end Examples.LocallyClosedBaseChange
