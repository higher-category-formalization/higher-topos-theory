module

import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import HigherToposTheory.Chapter6.ZeroToposClassification
import LeanFormalizations.Quasicategories.RightMappingSpaces

/-!
HTT Proposition 5.5.4.2 for the poset of subsets of `ℕ` and the localization `L X = X ∪ A`, where
`A` is a fixed subset. The functor `L` inverts every inclusion `X ⊆ Y` with `X ∪ A = Y ∪ A`, but
one of these arrows is enough: an object `X` is local for the single arrow `∅ ⟶ A` exactly when
`A ⊆ X`, that is, when `X` lies in the image of `L`. So `L` is accessible by clause (3), and by
clause (2) the arrows inverted by `L` are the equivalences local for `∅ ⟶ A`.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace LocalizationAccessibilityCriterionExamples

/-- The poset of subsets of `ℕ`, in the next universe. -/
private abbrev Subsets := ULift.{1} (Set ℕ)

private abbrev N : SSet.{1} := nerve Subsets

private abbrev vert (X : Set ℕ) : N _⦋0⦌ := nerveEquiv.symm (ULift.up X)

private theorem accessible : IsAccessibleQuasicategory.{0} N := by
  let κ : Cardinal.{0} := Order.succ (max Cardinal.aleph0 (Cardinal.mk (Set ℕ)))
  have hκ : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hP : HasCardinalLT (Set ℕ) κ :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (Order.lt_succ_of_le (le_max_right _ _))
  have h := isKappaAccessibleQuasicategory_of_smallPoset (C := N) hκ hP
    (categoricalEquivalences.of_isIso (𝟙 N))
  exact ⟨locallySmall_of_isKappaAccessible h, κ, h⟩

variable (A : Set ℕ)

/-- The subsets containing `A`. -/
private abbrev Above := {X : Subsets // A ⊆ X.down}

private def adjoin : Subsets ⥤ Above A :=
  Monotone.functor (f := fun X ↦ ⟨⟨X.down ∪ A⟩, Set.subset_union_right⟩)
    fun _ _ h ↦ Set.union_subset_union_left A h

private def forget : Above A ⥤ Subsets :=
  Monotone.functor (f := Subtype.val) fun _ _ h ↦ h

private def adjunction : adjoin A ⊣ forget A :=
  GaloisConnection.adjunction (X := Subsets) (Y := Above A)
    fun X Y ↦ ⟨fun h ↦ (Set.subset_union_left (s := X.down) (t := A)).trans h,
      fun h ↦ Set.union_subset h Y.2⟩

/-- The localization `X ↦ X ∪ A`. -/
private abbrev L : N ⟶ N := nerveMap (adjoin A) ≫ nerveMap (forget A)

private theorem isLocalization : IsLocalizationEndofunctor (L A) :=
  ⟨_, inferInstance, _, _, isQuasicategoryLeftAdjoint_nerveMap (adjunction A),
    isFullyFaithful_nerveMap { preimage := fun f ↦ homOfLE (leOfHom f) }, .refl _⟩

/-- An inclusion as an arrow of the nerve. -/
private def arrow {X Y : Set ℕ} (h : X ⊆ Y) : (Δ[1] : SSet.{1}) ⟶ N :=
  SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE h : ULift.up X ⟶ ULift.up Y)).edge

private abbrev generator : (Δ[1] : SSet.{1}) ⟶ N := arrow (Set.empty_subset A)

private theorem le_of_edge {X Y : Set ℕ} (e : (N).Edge (vert X) (vert Y)) : X ⊆ Y :=
  leOfHom (X := Subsets) (nerve.homEquiv e)

private theorem arrow_source {X Y : Set ℕ} (h : X ⊆ Y) :
    stdSimplex.δ 1 ≫ arrow h = SSet.const (vert X) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const, arrow, Equiv.apply_symm_apply]
  exact Edge.src_eq _

private theorem arrow_target {X Y : Set ℕ} (h : X ⊆ Y) :
    stdSimplex.δ 0 ≫ arrow h = SSet.const (vert Y) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const, arrow, Equiv.apply_symm_apply]
  exact Edge.tgt_eq _

private theorem arrow_mem_invertedArrows_iff {X Y : Set ℕ} (h : X ⊆ Y) :
    arrow h ∈ invertedArrows (L A) ↔ X ∪ A = Y ∪ A := by
  let e := Edge.mk' (SSet.yonedaEquiv (arrow h ≫ L A))
  have hi : arrow h ∈ invertedArrows (L A) ↔ IsIso (nerve.homEquiv e) :=
    (isIso_homMk_iff_nonempty_invStruct e).symm.trans (isIso_homMk_nerve_iff e)
  have he : SSet.yonedaEquiv (arrow h ≫ L A) =
      ((nerve.edgeMk (homOfLE h : ULift.up X ⟶ ULift.up Y)).map (L A)).edge := by
    rw [SSet.yonedaEquiv_comp, arrow, Equiv.apply_symm_apply]
    rfl
  have hs : nerveEquiv (N.δ 1 (SSet.yonedaEquiv (arrow h ≫ L A))) = ULift.up (X ∪ A) := by
    rw [he]
    rfl
  have ht : nerveEquiv (N.δ 0 (SSet.yonedaEquiv (arrow h ≫ L A))) = ULift.up (Y ∪ A) := by
    rw [he]
    rfl
  rw [hi]
  constructor
  · intro hiso
    exact congrArg ULift.down (hs.symm.trans (((leOfHom (X := Subsets) (nerve.homEquiv e)).antisymm
      (leOfHom (X := Subsets) (inv (nerve.homEquiv e)))).trans ht))
  · intro hXY
    have hle := (ht.trans ((congrArg ULift.up hXY).symm.trans hs.symm)).le
    exact ⟨homOfLE (X := Subsets) hle, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- An object local for `∅ ⟶ A` contains `A`: the map `Map(A, X) ⟶ Map(∅, X)` is an equivalence
with nonempty target. -/
private theorem subset_of_isLocal {X : Set ℕ} (h : IsLocal {generator A} (vert X)) : A ⊆ X := by
  have := (isLocal_iff_nativePrecomposition _ _).1 h _ rfl
  obtain ⟨g⟩ := inv (nativePrecomposition (vert X) (generator A))
  let p := leftJoinExtensionsProjection (SSet.const (X := Δ[0]) (vert X))
  have hs : LeanFormalizations.Quasicategories.rightMappingSpace (vert ∅) (vert X) =
      Limits.pullback p (stdSimplex.δ 1 ≫ generator A) :=
    congrArg (fun v : (Δ[0] : SSet.{1}) ⟶ N ↦ Limits.pullback p v) (arrow_source _).symm
  have ht : Limits.pullback p (stdSimplex.δ 0 ≫ generator A) =
      LeanFormalizations.Quasicategories.rightMappingSpace (vert A) (vert X) :=
    congrArg (fun v : (Δ[0] : SSet.{1}) ⟶ N ↦ Limits.pullback p v) (arrow_target _)
  let a := (rightMappingSpaceVertexEquiv (vert ∅) (vert X)).symm
    (nerve.edgeMk (homOfLE (Set.empty_subset X)))
  exact le_of_edge (rightMappingSpaceVertexEquiv (vert A) (vert X)
    ((eqToHom hs ≫ g ≫ eqToHom ht).app (op ⦋0⦌) a))

private theorem generator_mem : {generator A} ⊆ invertedArrows (L A) := by
  rintro _ rfl
  exact (arrow_mem_invertedArrows_iff A _).2 (by simp)

/-- An object local for `∅ ⟶ A` is local for all arrows inverted by `L`. -/
private theorem isLocal_of_generator (z : N _⦋0⦌) (hz : IsLocal {generator A} z) :
    IsLocal (invertedArrows (L A)) z := by
  obtain ⟨⟨X⟩, rfl⟩ := nerveEquiv.symm.surjective z
  refine ((isLocalization A).isLocal_invertedArrows_iff _).2
    ⟨HomotopyCategory.mk (vert X), ⟨eqToIso (congrArg (HomotopyCategory.mk (X := N)) ?_)⟩⟩
  exact nerveEquiv.injective
    (ULift.ext (Set.union_eq_self_of_subset_right (subset_of_isLocal A hz)))

/-- Clause (3): `X ↦ X ∪ A` is accessible, because the single arrow `∅ ⟶ A` generates. -/
example : ∃ κ : Cardinal.{0}, IsKappaContinuousOfSize (L A) κ :=
  ((isLocalization A).exists_isKappaContinuousOfSize_iff accessible).2
    ⟨{generator A}, generator_mem A, inferInstance, isLocal_of_generator A⟩

/-- Clause (2): `X ⊆ Y` is an equivalence local for `∅ ⟶ A` exactly when `X ∪ A = Y ∪ A`. -/
private theorem isLocalEquivalence_generator_iff {X Y : Set ℕ} (h : X ⊆ Y) :
    IsLocalEquivalence {generator A} (arrow h) ↔ X ∪ A = Y ∪ A := by
  rw [← arrow_mem_invertedArrows_iff A h]
  exact (isLocalization A).isLocalEquivalence_iff_mem_invertedArrows (generator_mem A)
    (isLocal_of_generator A) _

/-- For `A = {0}` the arrow `{1} ⟶ {0, 1}` is a local equivalence and `∅ ⟶ {1}` is not. -/
example : IsLocalEquivalence {generator {0}} (arrow (X := {1}) (Y := {0, 1}) (by simp)) ∧
    ¬ IsLocalEquivalence {generator {0}} (arrow (Set.empty_subset {1})) := by
  rw [isLocalEquivalence_generator_iff, isLocalEquivalence_generator_iff]
  refine ⟨by ext n; simp [or_comm], fun h ↦ ?_⟩
  have h₁ : (1 : ℕ) ∈ (∅ ∪ {0} : Set ℕ) := h ▸ Or.inl rfl
  simp at h₁

end LocalizationAccessibilityCriterionExamples
