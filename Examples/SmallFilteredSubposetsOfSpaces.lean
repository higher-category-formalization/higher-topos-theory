module

import HigherToposTheory.Chapter5.SmallFilteredSubposetsOfSpaces
import HigherToposTheory.Chapter5.SmallKanColimitEquivalencesEquality
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import Mathlib.Basic.Real.Basic

/-!
# Restricting an equivalence of colimits of spaces to a countable set of real numbers

Let `J` be a linear order. `collapse J` is the transformation of diagrams `N(J) ⟶ spaces` from the
constant diagram at a point to the diagram with value the discrete space `{0, 1}` in which every
strict transition map sends both points to `0`. The point is sent to `0`.

* For `J = ℝ` the map of colimits is an equivalence. By the corrected HTT Lemma 5.5.4.4 with
  `κ = ℵ₀` and `τ = ℵ₁`, every countable set of real numbers lies in a countable directed set `U`
  for which the map of colimits over `U` is still an equivalence. Such a `U` has no greatest
  element. So enlarging the set to a directed one is not enough: a finite set of real numbers with
  its greatest element is directed, but the map of colimits is the inclusion of `0` into `{0, 1}`.
* For `J = κ`, an uncountable regular cardinal, the map of colimits is an equivalence, but it is not
  an equivalence over any `κ`-filtered subset with fewer than `κ` elements. If `κ` is strongly
  inaccessible, then `κ` and `τ = κ` satisfy the cardinal bound of the lemma. So the hypothesis
  `κ < τ` cannot be replaced by `κ ≤ τ`.
-/

open Cardinal CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.SmallKanColimitEquivalences
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.SmallFilteredSubposetsOfSpaces

noncomputable section

section Collapse

variable (J : Type u) [LinearOrder J]

private theorem values (a : J) :
    ((pointDiagram J).obj a).KanComplex ∧ ((collapseDiagram J).obj a).KanComplex ∧
      IsKappaSmall ((pointDiagram J).obj a) Cardinal.aleph0.{u} ∧
        IsKappaSmall ((collapseDiagram J).obj a) Cardinal.aleph0.{u} :=
  pointIntoCollapse_values J le_rfl a

/-- The inclusion of the point `0` into the collapsing two-point spaces. -/
def collapse : (SSet.uliftFunctor.{u + 1, u}).obj (nerve J) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  strictKanTransformation (pointIntoCollapse J) (fun a ↦ (values J a).1) fun a ↦ (values J a).2.1

theorem isEssentiallyCardinalSmallSpace_collapse {τ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ) (v) :
    IsEssentiallyCardinalSmallSpace τ ((collapse J).app (op ⦋0⦌) v) := by
  obtain ⟨a, h⟩ | ⟨a, h⟩ := strictKanTransformation_vertex (pointIntoCollapse J)
    (fun a ↦ (values J a).1) (fun a ↦ (values J a).2.1) v
  · exact h ▸ isEssentiallyCardinalSmallSpace_of_kan _ ((values J a).2.2.1.of_le hτ)
  · exact h ▸ isEssentiallyCardinalSmallSpace_of_kan _ ((values J a).2.2.2.of_le hτ)

theorem inducesColimitEquivalence_collapse [Nonempty J] [NoMaxOrder J] :
    InducesColimitEquivalence (collapse J) := by
  have := isIso_colimMap_pointIntoCollapse J
  have h := (inducesColimitEquivalence_strictKanTransformation_iff (pointIntoCollapse J)
    (fun a ↦ (values J a).1) (fun a ↦ (values J a).2.1) (𝟭 J)).2
      (hasSimplicialHomotopyInverse_of_isIso (colimMap (pointIntoCollapse J)))
  exact h

/-- Over a subset with a greatest element, the map of colimits is the inclusion of a point into a
space with two components. -/
theorem not_inducesColimitEquivalence_collapse_of_isGreatest (U : Set J) (a : J)
    (ha : IsGreatest U a) :
    ¬ InducesColimitEquivalence (restrictTransformation U (collapse J)) := by
  have : Nonempty U := ⟨⟨a, ha.1⟩⟩
  rw [restrictTransformation, collapse, inducesColimitEquivalence_strictKanTransformation_iff]
  exact not_hasHomotopyInverse_colimMap_pointIntoCollapse_of_greatest J U ⟨a, ha.1⟩
    fun j ↦ ha.2 j.property

end Collapse

/-! ### The real numbers -/

private theorem sharp_aleph_one : HasSharpCardinalBound ℵ₀ ℵ₁ := by
  intro a ha b hb
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hb
  exact ((Cardinal.power_le_power_right (Cardinal.lt_aleph_one_iff.mp ha)).trans
    (Cardinal.power_nat_le le_rfl)).trans_lt Cardinal.aleph0_lt_aleph_one

/-- Every countable set of real numbers lies in a countable directed set `U` without greatest
element such that the map of colimits over `U` is an equivalence. -/
theorem exists_countable_real (S : Set ℝ) (hS : S.Countable) :
    ∃ U : Set ℝ, S ⊆ U ∧ U.Countable ∧ IsDirectedOrder U ∧ (∀ a, ¬ IsGreatest U a) ∧
      InducesColimitEquivalence (restrictTransformation U (collapse ℝ)) := by
  have : Fact (ℵ₀ : Cardinal.{0}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have : Fact (ℵ₁ : Cardinal.{0}).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  have : IsCardinalFiltered ℝ ℵ₀ := (isCardinalFiltered_aleph0_iff ℝ).2 inferInstance
  have hC (V : Set ℝ) : HasCardinalLT V ℵ₁ ↔ V.Countable := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.lt_aleph_one_iff,
      Cardinal.le_aleph0_iff_set_countable]
  obtain ⟨U, hSU, hU, hUκ, h⟩ :=
    exists_smallFilteredSubposet_inducesColimitEquivalence_of_essentiallySmall
      Cardinal.aleph0_lt_aleph_one sharp_aleph_one Cardinal.aleph0_lt_aleph_one
      (hasCardinalLT_of_finite Unit _ Cardinal.aleph0_lt_aleph_one.le) (fun _ ↦ collapse ℝ)
      (fun _ ↦ isEssentiallyCardinalSmallSpace_collapse ℝ Cardinal.aleph0_lt_aleph_one.le)
      (fun _ ↦ inducesColimitEquivalence_collapse ℝ) S ((hC S).2 hS)
  have : CategoryTheory.IsFiltered U := (isCardinalFiltered_aleph0_iff U).1 hUκ
  exact ⟨U, hSU, (hC U).1 hU, inferInstance,
    fun a ha ↦ not_inducesColimitEquivalence_collapse_of_isGreatest ℝ U a ha (h ()), h ()⟩

/-- For the set `{0}` the map of colimits is not an equivalence. -/
example : ¬ InducesColimitEquivalence (restrictTransformation {0} (collapse ℝ)) :=
  not_inducesColimitEquivalence_collapse_of_isGreatest ℝ {0} 0 isGreatest_singleton

/-! ### The case `κ = τ` -/

/-- The conclusion of the lemma fails if both cardinals are `κ`. -/
theorem not_exists_restriction_collapse (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : ℵ₀ < κ) :
    (∀ v, IsEssentiallyCardinalSmallSpace κ ((collapse κ.ord.ToType).app (op ⦋0⦌) v)) ∧
      InducesColimitEquivalence (collapse κ.ord.ToType) ∧
      ¬ ∃ U : Set κ.ord.ToType, HasCardinalLT U κ ∧ IsCardinalFiltered U κ ∧
        InducesColimitEquivalence (restrictTransformation U (collapse κ.ord.ToType)) := by
  have : Nonempty κ.ord.ToType :=
    Cardinal.nonempty_ord_toType (Cardinal.IsRegular.ne_zero Fact.out)
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.le
  refine ⟨isEssentiallyCardinalSmallSpace_collapse _ hκ.le,
    inducesColimitEquivalence_collapse _, ?_⟩
  rintro ⟨U, hU, hUκ, h⟩
  let a := IsCardinalFiltered.max (id : U → U) hU
  exact not_inducesColimitEquivalence_collapse_of_isGreatest _ U a
    ⟨a.property, fun j hj ↦ leOfHom (IsCardinalFiltered.toMax (id : U → U) hU ⟨j, hj⟩)⟩ h

end

end HigherToposTheory.Examples.SmallFilteredSubposetsOfSpaces
