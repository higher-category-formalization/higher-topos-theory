module

import HigherToposTheory.Chapter7.ClosedSubspaceGerms
import all Examples.SheafStalks

/-!
# Germs of a skyscraper sheaf along moving closed intervals

Let `F` be the skyscraper sheaf at `0` on the real line with values in the discrete space `Bool`,
and let `f` be a morphism from `F` to the final sheaf. For every closed subset `Y` of the real line
which does not contain `0`, for instance the moving intervals `[t, t + 1]` with `t > 0` or `t < -1`,
the morphism `f` is an equivalence on germs along `Y`: the open neighbourhoods of `Y` avoiding `0`
are cofinal, and on them both sheaves have contractible sections. But `f` itself is not an
equivalence, so these germ equivalences are not inherited from an equivalence of sheaves.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SheafStalks
open scoped Simplicial

namespace HigherToposTheory.Examples.ClosedSubspaceGerms

variable {t : (sheavesOfSpace Line spaces.{0} : SSet.{1}) _⦋0⦌}

/-- The skyscraper sheaf at `0` has contractible sections over open subsets avoiding `0`, so
`f` is an equivalence on germs along every subset of the real line not containing `0`. -/
theorem isGermEquivalence_of_not_mem (ht : IsFinal _ t) (f : Edge skyscraper t) {Y : Set Line}
    (hY : ULift.up 0 ∉ Y) : IsGermEquivalence f Y := by
  refine isGermEquivalence_of_forall_exists fun V hV ↦
    ⟨V ⊓ ⟨{ULift.up 0}ᶜ, isOpen_compl_singleton⟩, inf_le_left,
      fun y hy ↦ ⟨hV hy, fun h ↦ hY (h ▸ hy)⟩,
      isIso_homMk_of_isFinal ?_ (isFinal_sheafValue ht _) _⟩
  rw [sheafValue_skyscraperSheaf]
  have : IsEmpty (PLift ((ULift.up 0 : Line) ∈
      V ⊓ (⟨{ULift.up 0}ᶜ, isOpen_compl_singleton⟩ : Opens Line))) := ⟨fun h ↦ h.down.2 rfl⟩
  let : Unique (PLift ((ULift.up 0 : Line) ∈
      V ⊓ (⟨{ULift.up 0}ᶜ, isOpen_compl_singleton⟩ : Opens Line)) → Bool) := Pi.uniqueOfIsEmpty _
  exact isFinal_ofKan_discreteKan _

/-- The closed interval `[s, s + 1]` in the real line. -/
def movingInterval (s : ℝ) : Set Line := ULift.down ⁻¹' Set.Icc s (s + 1)

/-- The moving intervals are closed. -/
theorem isClosed_movingInterval (s : ℝ) : IsClosed (movingInterval s) :=
  isClosed_Icc.preimage continuous_uliftDown

/-- The moving intervals are pairwise distinct. -/
theorem movingInterval_injective : Function.Injective movingInterval := by
  intro s s' h
  have hs : ULift.up s ∈ movingInterval s' := h ▸ ⟨le_rfl, by linarith⟩
  have hs' : ULift.up s' ∈ movingInterval s := h.symm ▸ ⟨le_rfl, by linarith⟩
  exact le_antisymm hs'.1 hs.1

/-- **Moving germ equivalences.** Along each interval `[s, s + 1]` with `s > 0` or `s < -1` the
morphism `f` is an equivalence on germs. -/
theorem isGermEquivalence_movingInterval (ht : IsFinal _ t) (f : Edge skyscraper t) {s : ℝ}
    (hs : 0 < s ∨ s + 1 < 0) : IsGermEquivalence f (movingInterval s) := by
  refine isGermEquivalence_of_not_mem ht f fun h ↦ ?_
  obtain ⟨h₁, h₂⟩ := h
  rcases hs with hs | hs
  · exact absurd h₁ (not_le.2 hs)
  · exact absurd h₂ (not_le.2 hs)

/-- A final sheaf and such a morphism exist, so the statements above are not vacuous: `f` is an
equivalence on germs along all intervals `[s, s + 1]` avoiding `0`, but not an equivalence. -/
theorem exists_edge : ∃ (t : (sheavesOfSpace Line spaces.{0} : SSet.{1}) _⦋0⦌) (_ : IsFinal _ t)
    (f : Edge skyscraper t),
      (∀ s : ℝ, 0 < s ∨ s + 1 < 0 → IsGermEquivalence f (movingInterval s)) ∧
      ¬ IsIso (homMk f) := by
  obtain ⟨e, h₁, h₀⟩ := (isFinal_openSubterminal_top (X := Line)).exists_hom skyscraper
  exact ⟨_, isFinal_openSubterminal_top, Edge.mk e h₁ h₀,
    fun _ hs ↦ isGermEquivalence_movingInterval isFinal_openSubterminal_top _ hs,
    not_isIso isFinal_openSubterminal_top _⟩

/-- An equivalence of sheaves is an equivalence on germs along every subset, for example the
identity of the skyscraper sheaf along the interval `[-1/2, 1/2]` which contains `0`. -/
theorem isGermEquivalence_id :
    IsGermEquivalence (Edge.id skyscraper) (movingInterval (-1 / 2)) :=
  isGermEquivalence_of_isIso (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance) _

/-- The fibre-product hypothesis `IsFiberProductClosed` quantifies over pairs of points of the
sources, so it holds for any family of morphisms of spaces whose sources have no points. With
`h0` the connectivity induction then shows that every member is an equivalence. -/
theorem isIso_homMk_of_isEmpty {ι : Type} {a b : ι → spaces.{0} _⦋0⦌} (α : ∀ i, Edge (a i) (b i))
    (ha : ∀ i, IsEmpty ((spaces.vertexEquiv (a i)).obj _⦋0⦌))
    (h0 : ∀ i, IsEffectiveEpimorphism (α i)) (i : ι) : IsIso (homMk (α i)) :=
  IsFiberProductClosed.isIso_homMk (fun i x ↦ (ha i).elim x) h0 i

end HigherToposTheory.Examples.ClosedSubspaceGerms
