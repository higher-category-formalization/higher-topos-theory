module

import HigherToposTheory.Chapter7.ConnectiveMorphismsAccessible
import HigherToposTheory.Chapter7.InfinityToposPoints
import all Examples.ConnectiveMorphisms
import all Examples.InfinityToposTruncationConnectivity
import all Examples.SpacesEffectiveEpimorphisms

/-!
# The accessible ∞-categories of `n`-connective maps of spaces

Let `D(n) ⊆ Fun(Δ¹, 𝒮)` be the full subcategory on the `n`-connective maps of spaces. By HTT Lemma
6.5.2.7 it is accessible and stable under small colimits.

1. `D(∞) ⊊ D(1) ⊊ D(0)`, by the maps `B(ℤ/2) ⟶ *` and `{0, 1} ⟶ *`. Both inclusions are between
   presentable ∞-categories.
2. The map `{0, 1} ⟶ *` is `0`-connective and `0`-truncated, and not an equivalence. So it is its
   own `0`-truncation in `Fun(Δ¹, 𝒮)`, and `D(0)` does not consist of the maps whose `0`-truncation
   is an equivalence. The proof of the lemma has to use the `(n - 1)`-truncation for `D(n)`.
3. The union of the `D(m)` over all finite `m` is `D(0)` and not `D(∞)`. The proof of the lemma has
   to use the intersection for `n = ∞`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.InfinityToposTruncationConnectivity
open scoped Simplicial

namespace HigherToposTheory.Examples.ConnectiveMorphismsAccessible

/-- The full subcategory of `Fun(Δ¹, 𝒮)` on the `n`-connective maps. -/
abbrev D (n : WithBot (WithTop ℕ)) : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}).Subcomplex :=
  fullSubcategory _ (rightClassArrowObjects (connectiveEdges spaces.{0} n))

/-- A map of spaces as an object of `Fun(Δ¹, 𝒮)`. -/
noncomputable def arrow {x y : spaces.{0} _⦋0⦌} (e : Edge x y) :
    ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) _⦋0⦌ :=
  arrowVertex (SSet.yonedaEquiv.symm e.edge)

theorem arrow_mem_iff {x y : spaces.{0} _⦋0⦌} (e : Edge x y) (n : WithBot (WithTop ℕ)) :
    arrow e ∈ (D n).obj (op ⦋0⦌) ↔ IsNConnective n e :=
  (mem_fullSubcategory_obj_zero _ _).trans ((rightClassArrowObjects_mk_arrowVertex _ _).trans
    (yonedaEquiv_symm_edge_mem_connectiveEdges_iff e))

theorem D_antitone {m n : WithBot (WithTop ℕ)} (h : m ≤ n) : D n ≤ D m :=
  fun _ _ hx v ↦ IsNConnective.mono (hx v) h

theorem isNConnective_zero_fold : IsNConnective 0 (spacesEdge (toPt discBool)) :=
  isNConnective_zero_toPt_discBool

theorem not_isNConnective_one_fold : ¬ IsNConnective 1 (spacesEdge (toPt discBool)) :=
  fun h ↦ not_surjective_mapπ₀_inlBool ((isNConnective_one_iff inlBool).1 h)

theorem not_isNConnective_top_toPt_B2 : ¬ IsNConnective ⊤ (spacesEdge (toPt B2)) :=
  fun h ↦ not_isIso_basepoint (isIso_of_isIso_toPt basepoint h.isIso_homMk_spaces)

/-- The accessible ∞-categories `D(∞)`, `D(1)` and `D(0)` are different. -/
theorem D_top_lt_one_lt_zero : D ⊤ < D 1 ∧ D 1 < D 0 := by
  refine ⟨lt_of_le_not_ge (D_antitone le_top) fun h ↦ not_isNConnective_top_toPt_B2 ?_,
    lt_of_le_not_ge (D_antitone zero_le_one) fun h ↦ not_isNConnective_one_fold ?_⟩
  · exact (arrow_mem_iff _ _).1 (h _ ((arrow_mem_iff _ _).2
      ((isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint)))
  · exact (arrow_mem_iff _ _).1 (h _ ((arrow_mem_iff _ _).2 isNConnective_zero_fold))

-- They are presentable, and their inclusions into `Fun(Δ¹, 𝒮)` are accessible functors.
example (n : WithBot (WithTop ℕ)) : IsPresentableQuasicategory.{0, 1} (D n : SSet.{1}) ∧
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} (D n).ι :=
  ⟨isInfinityTopos_spaces.isPresentableQuasicategory_connectiveArrows n,
    isInfinityTopos_spaces.isAccessibleFunctor_connectiveArrows_ι n⟩

/-- The union of the `D(m)` over all finite `m` is `D(0)`, and not `D(∞)`. -/
theorem iSup_D_natCast : (⨆ m : ℕ, D ((m : WithTop ℕ) : WithBot (WithTop ℕ))) = D 0 ∧
    (⨆ m : ℕ, D ((m : WithTop ℕ) : WithBot (WithTop ℕ))) ≠ D ⊤ := by
  have h : (⨆ m : ℕ, D ((m : WithTop ℕ) : WithBot (WithTop ℕ))) = D 0 :=
    le_antisymm (iSup_le fun m ↦ D_antitone (by exact_mod_cast m.zero_le))
      (le_iSup (fun m : ℕ ↦ D ((m : WithTop ℕ) : WithBot (WithTop ℕ))) 0)
  exact ⟨h, fun h' ↦ (D_top_lt_one_lt_zero.1.trans D_top_lt_one_lt_zero.2).ne (h'.symm.trans h)⟩

/-- The intersection of the `D(m)` over all finite `m` is `D(∞)`. -/
theorem iInf_D_natCast : (⨅ m : ℕ, D ((m : WithTop ℕ) : WithBot (WithTop ℕ))) = D ⊤ := by
  refine le_antisymm (fun d x hx v ↦ ?_) (le_iInf fun m ↦ D_antitone le_top)
  refine (isNConnective_iff_forall_natCast_le _ _).2 fun m _ ↦ ?_
  rw [Subfunctor.iInf_obj, Set.mem_iInter] at hx
  exact hx m v

/-- The map `{0, 1} ⟶ *` lies in `D(0)` and is `0`-truncated, and it is not an equivalence. -/
example : arrow (spacesEdge (toPt discBool)) ∈ (D 0).obj (op ⦋0⦌) ∧
    IsTruncatedMorphism 0 (spacesEdge (toPt discBool)) ∧
      ¬ IsIso (homMk (spacesEdge (toPt discBool))) := by
  exact ⟨(arrow_mem_iff _ _).2 isNConnective_zero_fold,
    (isTruncatedObject_source_iff_isTruncatedMorphism
      (((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by norm_num)) _).1
        (isTruncatedObject_ofKan_discreteKan Bool), not_isIso_toPt_discBool⟩

end HigherToposTheory.Examples.ConnectiveMorphismsAccessible
