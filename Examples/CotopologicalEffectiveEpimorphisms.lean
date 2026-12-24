module

import HigherToposTheory.Chapter6.CotopologicalEffectiveEpimorphisms
import Mathlib.CategoryTheory.Limits.FunctorToTypes
import all Examples.GeometricMorphismHomotopyDimension
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Examples for HTT Remark 6.5.2.18

Both examples are about the evaluation `F ↦ F(x)` from `Fun(K, spaces)` to `spaces` at a vertex `x`
of `K`. It is left exact and preserves small colimits.

1. Let `K` consist of two points `a` and `b`. The evaluation at `a` inverts the monomorphism
   `(1, ∅) → (1, 1)`, which is not an effective epimorphism. So the remark needs the condition on
   monomorphisms.
2. Let `K` have only one vertex. Then the evaluation inverts only equivalences, and it detects
   `n`-connective morphisms for every `n`. For a group `G` this is about spaces with an action of
   `G` and the underlying spaces.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension
open scoped Simplicial

namespace HigherToposTheoryExamples.CotopologicalEffectiveEpimorphisms

noncomputable section

private local instance (K : SSet.{1}) : ((ihom K).obj spaces.{0}).Quasicategory :=
  functorSimplicialSet_quasicategory _ _

private theorem isColimitDiagram_eval {K : SSet.{1}} (x : K _⦋0⦌)
    (q : simplicialJoin (simplexCategoryNerve.{1}).op (Δ[0] : SSet.{1}) ⟶ (ihom K).obj spaces.{0})
    (hq : IsColimitDiagram q) : IsColimitDiagram (q ≫ evalAtVertex x spaces.{0}) :=
  (@isColimitDiagram_functorSpaces_iff _ _ small_simplexCategoryNerve_op q).1 hq x

/-! ### Two points -/

/-- The vertex of a simplicial set given by a map from the point. -/
private abbrev vertex {K : SSet.{1}} (i : (Δ[0] : SSet.{1}) ⟶ K) : K _⦋0⦌ := SSet.yonedaEquiv i

/-- The pair `(1, ∅)`. -/
private def pair : (twoPoints : SSet.{1}) ⟶ spaces.{0} :=
  coprod.desc (SSet.const (spaces.ofKan onePointSpace.{0}))
    (SSet.const (spaces.ofKan presheaves.emptySpace.{0}))

private theorem pair_inl : pair.app (op ⦋0⦌) (vertex coprod.inl) = spaces.ofKan onePointSpace := by
  rw [← SSet.yonedaEquiv_comp, pair, coprod.inl_desc, SSet.yonedaEquiv_const]

private theorem pair_inr :
    pair.app (op ⦋0⦌) (vertex coprod.inr) = spaces.ofKan presheaves.emptySpace := by
  rw [← SSet.yonedaEquiv_comp, pair, coprod.inr_desc, SSet.yonedaEquiv_const]

private theorem vertex_cases (s : (twoPoints : SSet.{1}) _⦋0⦌) :
    s = vertex coprod.inl ∨ s = vertex coprod.inr := by
  obtain ⟨j, y, rfl⟩ := FunctorToTypes.jointly_surjective' _ _ s
  have h (y z : (Δ[0] : SSet.{1}) _⦋0⦌) : y = z := stdSimplex.obj₀Equiv.injective (Fin.ext (by lia))
  match j with
  | ⟨.left⟩ => exact .inl (congrArg _ (h y _))
  | ⟨.right⟩ => exact .inr (congrArg _ (h y _))

-- The evaluation at the first point is left exact and preserves colimits of simplicial objects, but
-- it inverts a monomorphism `s` which is not an effective epimorphism.
example : IsLeftExact (evalAtVertex (K := twoPoints) (vertex coprod.inl) spaces.{0}) ∧
    (∀ q : simplicialJoin (simplexCategoryNerve.{1}).op (Δ[0] : SSet.{1}) ⟶
        (ihom twoPoints).obj spaces.{0},
      IsColimitDiagram q → IsColimitDiagram (q ≫ evalAtVertex (vertex coprod.inl) spaces.{0})) ∧
    ∃ (F T : ((ihom (twoPoints : SSet.{1})).obj spaces.{0}) _⦋0⦌) (s : Edge F T),
      IsMonomorphism s ∧ IsEffectiveEpimorphism (s.map (evalAtVertex (vertex coprod.inl) _)) ∧
        ¬ IsEffectiveEpimorphism s := by
  refine ⟨presheaves.isLeftExact_value _ _, isColimitDiagram_eval _, ?_⟩
  have hT := isFinal_functionSpace_of_forall
    (SSet.const (spaces.ofKan onePointSpace.{0}) : (twoPoints : SSet.{1}) ⟶ _)
    fun _ ↦ isFinal_onePointSpace
  obtain ⟨g, h₁, h₀⟩ := hT.exists_hom (functionSpaceVertexEquiv _ _ pair)
  refine ⟨_, _, Edge.mk g h₁ h₀, ?_, isEffectiveEpimorphism_of_isIso _ ?_, fun h ↦ ?_⟩
  · refine (isTruncatedObject_source_iff_isTruncatedMorphism
      (isTruncatedObject_of_isFinal _ hT) _).1 (isTruncatedObject_functionSpace_of_forall _ ?_)
    intro s
    obtain rfl | rfl := vertex_cases s
    · rw [pair_inl]
      exact presheaves.onePoint_truncated
    · rw [pair_inr]
      exact presheaves.empty_truncated
  · have h (x : spaces.{0} _⦋0⦌) (hx : IsFinal _ x) :
        Nonempty (IsTerminal (HomotopyCategory.mk x)) :=
      ((isTruncatedObject_neg_two_iff_isHFinal _).1
        ((isTruncatedObject_neg_two_iff_isFinal x).2 hx)).isTerminal_homotopyCategory
    refine isIso_of_isTerminal (h _ ?_).some (h _ ?_).some _
    · rw [evalAtVertex_functionSpaceVertexEquiv, pair_inl]
      exact isFinal_onePointSpace
    · rw [evalAtVertex_functionSpaceVertexEquiv]
      exact isFinal_onePointSpace
  · obtain ⟨p⟩ := h.nonempty_value_of_isFinal hT (vertex coprod.inr)
    rw [evalAtVertex_functionSpaceVertexEquiv, pair_inr, spaces.vertexEquiv_ofKan] at p
    exact PEmpty.elim p

/-! ### One point -/

/-- If `K` has only one vertex `x`, then the evaluation at `x` inverts only equivalences. -/
private theorem reflectsIso_eval {K : SSet.{1}} [Subsingleton (K _⦋0⦌)] (x : K _⦋0⦌) :
    ReflectsIsoOnMonomorphisms (evalAtVertex x spaces.{0}) := fun s _ hs ↦
  (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff s).2 fun y ↦ Subsingleton.elim x y ▸ hs

/-- The classifying ∞-category of a group. -/
private abbrev classifying (G : Type) [Group G] : SSet.{0} := nerve (SingleObj G)

/-- The index simplicial set of the presheaves on `classifying G`. -/
private abbrev Index (G : Type) [Group G] : SSet.{1} :=
  (SSet.uliftFunctor.{1, 0}).obj (classifying G).op

private def base (G : Type) [Group G] : (Index G) _⦋0⦌ :=
  ULift.up (nerveEquiv.symm (SingleObj.star G))

private instance (G : Type) [Group G] : Subsingleton ((Index G) _⦋0⦌) :=
  ⟨fun _ _ ↦ ULift.down_injective (nerveEquiv.injective (Subsingleton.elim (α := Unit) _ _))⟩

-- A map of spaces with an action of `G` is `n`-connective if and only if the map of the underlying
-- spaces is.
example (G : Type) [Group G] (n : WithBot (WithTop ℕ))
    {F F' : (printedPresheaves (classifying G)) _⦋0⦌}
    (s : Edge F F') :
    IsNConnective n (s.map (evalAtVertex (base G) spaces.{0})) ↔ IsNConnective n s := by
  let : (printedPresheaves (classifying G)).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hX : IsInfinityTopos.{0, 1} (printedPresheaves (classifying G)) :=
    isInfinityTopos_of_iso (Iso.refl _)
  have h : ReflectsIsoOnMonomorphisms (evalAtVertex (base G) spaces.{0}) :=
    reflectsIso_eval (base G)
  exact ReflectsIsoOnMonomorphisms.isNConnective_map_iff hX.connectivityAmbient
    spacesTopos.connectivityAmbient hX.exists_isCechNerveOf (presheaves.isLeftExact_value _ _)
    (isColimitDiagram_eval _) h n s

end

end HigherToposTheoryExamples.CotopologicalEffectiveEpimorphisms
