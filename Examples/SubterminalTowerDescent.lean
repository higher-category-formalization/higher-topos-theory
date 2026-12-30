module

import HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens
import HigherToposTheory.Chapter7.SubterminalOpenSheaves
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Order.Real

/-!
A covering sequence of closed subspaces of the Hausdorff paracompact real
line need not have its final topology. The singleton origin is open in each
stage, giving a compatible family for which no ambient open restricts to all
the stage opens.

The stages and counterexample are adapted from Yonoha's handoff on
[Hub #3861](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3861#issuecomment-7982988508).
-/

open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open HigherToposTheory.TopologicalTowerProducts

namespace HigherToposTheory.TopologicalTowerProducts.Subterminal

/-- The origin is isolated in each stage but accumulates nonzero points
in the ambient space. -/
def realStage (n : ℕ) : Set ℝ := {0} ∪ {x | 1 / ((n : ℝ) + 1) ≤ |x|}

theorem realStage_closed (n : ℕ) : IsClosed (realStage n) :=
  isClosed_singleton.union (isClosed_le continuous_const continuous_abs)

theorem realStage_mono : Monotone realStage := by
  intro n m h x hx
  rcases hx with hzero | hlarge
  · exact Or.inl hzero
  · exact Or.inr ((one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) + 1)
       (add_le_add_left (Nat.cast_le.mpr h) 1)).trans hlarge)

theorem realStage_cover : (⋃ n, realStage n) = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x = 0
  · exact mem_iUnion.2 ⟨0, Or.inl hx⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
    exact mem_iUnion.2 ⟨n, Or.inr hn.le⟩

theorem realStage_origin_open (n : ℕ) :
    IsOpen (Subtype.val ⁻¹' ({0} : Set ℝ) : Set (realStage n)) := by
  have e : (Subtype.val ⁻¹' ({0} : Set ℝ) : Set (realStage n)) =
      {x : realStage n | |(x : ℝ)| < 1 / ((n : ℝ) + 1)} := by
    ext x
    change (x.val = 0) ↔ |x.val| < 1 / ((n : ℝ) + 1)
    constructor
    · intro h
      rw [h, abs_zero]
      positivity
    · intro h
      rcases x.property with hz | hl
      · exact hz
      · exact False.elim ((not_lt_of_ge hl) h)
  rw [e]
  exact isOpen_lt (continuous_abs.comp continuous_subtype_val) continuous_const

/-- The compatible opens obtained by taking just the origin in each stage. -/
def realStageOriginFamily : Family realStage realStage_mono :=
  ⟨fun n => ⟨Subtype.val ⁻¹' {0}, realStage_origin_open n⟩, fun _ _ _ _ => Iff.rfl⟩

theorem no_global_origin :
    ¬ ∃ U, restriction realStage realStage_mono U = realStageOriginFamily := by
  intro h
  have ho := (support_isOpen_iff_lifts _ _ realStage_cover _).2 h
  have he : support realStage realStage_mono realStageOriginFamily = ({0} : Set ℝ) := by
    ext x
    obtain ⟨n, hn⟩ := mem_iUnion.1 (realStage_cover.symm ▸ mem_univ x : x ∈ ⋃ n, realStage n)
    exact support_on_stage _ _ _ n ⟨x, hn⟩
  rw [he] at ho
  exact not_isOpen_singleton (0 : ℝ) ho

theorem realTower_not_book_colimit :
    ¬ Nonempty (IsColimit (subsetTowerCocone realStage realStage_mono)) :=
  fun h => no_global_origin (((restrict_bijective_iff_book_colimit _ _ realStage_cover).2 h).2 _)

example : T2Space ℝ := inferInstance
example : ParacompactSpace ℝ := inferInstance


open HigherToposTheory.SpaceSheafSubterminalOpens
open HigherToposTheory.ClosedComplementSubtopos

-- Lift the real line to the universe of the Book's spaces-valued sheaf site.
def liftedRealStage (n : ℕ) : Set (ULift.{1} ℝ) := ULift.down ⁻¹' realStage n

theorem liftedRealStage_mono : Monotone liftedRealStage :=
  fun _ _ h ↦ Set.preimage_mono (realStage_mono h)

theorem liftedRealStage_closed (n : ℕ) : IsClosed (liftedRealStage n) :=
  (realStage_closed n).preimage Homeomorph.ulift.continuous

theorem liftedRealStage_cover : (⋃ n, liftedRealStage n) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := mem_iUnion.1 (realStage_cover.symm ▸ mem_univ x.down : x.down ∈ ⋃ n, realStage n)
  exact mem_iUnion.2 ⟨n, hn⟩

example : T2Space (ULift.{1} ℝ) := Homeomorph.ulift.symm.t2Space
example : ParacompactSpace (ULift.{1} ℝ) := Homeomorph.ulift.isClosedEmbedding.paracompactSpace

def liftedOriginFamily : Family liftedRealStage liftedRealStage_mono :=
  ⟨fun n ↦ Opens.comap ⟨fun x ↦ (⟨x.val.down, x.property⟩ : realStage n),
      (Homeomorph.ulift.continuous.comp continuous_subtype_val).subtype_mk _⟩
      (realStageOriginFamily.val n), fun _ _ _ _ ↦ Iff.rfl⟩

theorem no_global_lifted_origin :
    ¬ ∃ U, restriction liftedRealStage liftedRealStage_mono U = liftedOriginFamily := by
  intro h
  have ho := (support_isOpen_iff_lifts _ _ liftedRealStage_cover _).2 h
  have he : support liftedRealStage liftedRealStage_mono liftedOriginFamily =
      ULift.down ⁻¹' ({0} : Set ℝ) := by
    ext x
    obtain ⟨n, hn⟩ := mem_iUnion.1 (liftedRealStage_cover.symm ▸ mem_univ x : x ∈ ⋃ n, liftedRealStage n)
    exact support_on_stage _ _ _ n ⟨x, hn⟩
  rw [he] at ho
  have hnot : IsOpen ({0} : Set ℝ) := by
    have hpre := ho.preimage (Homeomorph.ulift.symm.continuous : Continuous (ULift.up : ℝ → ULift.{1} ℝ))
    exact hpre
  exact not_isOpen_singleton (0 : ℝ) hnot

/-- A compatible family of actual subterminal sheaf classes on closed real stages. -/
noncomputable def liftedOriginClasses : CompatibleClasses liftedRealStage liftedRealStage_mono :=
  familyOrderIso _ _ liftedOriginFamily

/-- No ambient subterminal sheaf restricts to this family, even up to equivalence. -/
theorem no_effective_subterminal_origin :
    ¬ ∃ c, restrictClasses liftedRealStage liftedRealStage_mono c = liftedOriginClasses := by
  rintro ⟨c, hc⟩
  apply no_global_lifted_origin
  refine ⟨(opensOrderIso (ULift.{1} ℝ)).symm c, ?_⟩
  apply (familyOrderIso liftedRealStage liftedRealStage_mono).injective
  exact hc


/-- The compatible family also has no effective realization by an ordinary subterminal
sheaf, using Mathlib's actual inverse-image functor along each stage inclusion. -/
theorem no_effective_stock_origin (F : TopCat.Sheaf (Type) (TopCat.of ℝ)) (hF : IsSubterminal F) :
    ¬ ∀ n, Nonempty ((TopCat.Sheaf.pullback (Type)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).obj F ≅
      HigherToposTheory.SubterminalOpenSheaves.reprOpen (realStageOriginFamily.val n)) := by
  intro h
  apply no_global_origin
  refine ⟨HigherToposTheory.SubterminalOpenSheaves.support F, Subtype.ext (funext fun n ↦ ?_)⟩
  obtain ⟨e⟩ := h n
  exact (HigherToposTheory.SubterminalOpenSheaves.nonempty_iso_reprOpen_iff _ _).1
    ⟨(HigherToposTheory.SubterminalOpenSheaves.pullbackIsoReprSupport _ F hF).symm ≪≫ e⟩

end HigherToposTheory.TopologicalTowerProducts.Subterminal
