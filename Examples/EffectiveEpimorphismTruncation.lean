module

import all Examples.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphismTruncation
import HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for HTT Corollary 6.2.3.5 with `τ≤−1(f)` as a localization morphism

1. **The comparison of universal properties in `nerve (Fin 3)`.** Every object of the nerve of a
   poset is `(-1)`-truncated. The identity of `0` is therefore a `(-1)`-truncation of `0`, and the
   edge `0 → 1` is not one: `0` maps to the `(-1)`-truncated object `0` and `1` does not.
   `isLocalizationMorphism_truncatedObjectProperty_neg_one_iff` separates the two.
2. **The corollary in the ∞-topos of spaces.** `spaces.{0}` is an ∞-topos, hence a semitopos.
   - The basepoint `pt → B(ℤ/2)` is an effective epimorphism which is not an equivalence
     (`Examples/SpacesEffectiveEpimorphisms`). Every `(-1)`-truncation of it in the slice over
     `B(ℤ/2)` is a final object.
   - The inclusion `pt → {false, true}` is not an effective epimorphism. It has a
     `(-1)`-truncation in the slice, and none of its `(-1)`-truncations is final.
3. **Remark 6.2.3.6.** The inverse image of every geometric morphism to `spaces.{0}` carries the
   basepoint `pt → B(ℤ/2)` to an effective epimorphism.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.EffectiveEpimorphismTruncation

open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms

noncomputable section

/-! ### 1. The comparison in `nerve (Fin 3)` -/

private abbrev N3 : SSet.{0} := nerve (Fin 3)

private def v3 (i : Fin 3) : N3 _⦋0⦌ := nerveVertex i

private def e01 : SSet.Edge (v3 0) (v3 1) :=
  nerve.edgeMk (homOfLE (by decide : (0 : Fin 3) ≤ 1))

private theorem isTruncatedObject_v3 (i : Fin 3) : IsTruncatedObject (-1) (v3 i) :=
  (isTruncatedObject_neg_one_nerve_iff i).2 fun _ ↦ inferInstance

private theorem le_of_edge_v3 {i j : Fin 3} (e : SSet.Edge (v3 i) (v3 j)) : i ≤ j := by
  have h0 : e.edge.obj 0 = i :=
    congrArg (fun x : N3 _⦋0⦌ ↦ (nerveEquiv x : Fin 3)) e.src_eq
  have h1 : e.edge.obj 1 = j :=
    congrArg (fun x : N3 _⦋0⦌ ↦ (nerveEquiv x : Fin 3)) e.tgt_eq
  exact leOfHom (eqToHom h0.symm ≫ e.edge.hom ≫ eqToHom h1)

/-- The identity of `0` exhibits `0` as its own `(-1)`-truncation. -/
example :
    IsLocalizationMorphism (truncatedObjectProperty (-1) N3)
      (SSet.yonedaEquiv.symm (SSet.Edge.id (v3 0)).edge) :=
  (isLocalizationMorphism_truncatedObjectProperty_neg_one_iff _).2
    ⟨isTruncatedObject_v3 0, fun _ _ h ↦ h⟩

/-- The edge `0 → 1` is not a `(-1)`-truncation of `0`, although its target is `(-1)`-truncated:
the `(-1)`-truncated object `0` receives a map from `0` and none from `1`. -/
example :
    ¬ IsLocalizationMorphism (truncatedObjectProperty (-1) N3)
      (SSet.yonedaEquiv.symm e01.edge) := fun h ↦ by
  obtain ⟨e⟩ := ((isLocalizationMorphism_truncatedObjectProperty_neg_one_iff e01).1 h).2
    (v3 0) (isTruncatedObject_v3 0) ⟨SSet.Edge.id _⟩
  exact absurd (le_of_edge_v3 e) (by decide)

/-! ### 2. The corollary in the ∞-topos of spaces -/

/-- `spaces.{0}` satisfies HTT Definition 6.2.3.1. -/
example : IsSemitopos.{0, 1} spaces.{0} := isInfinityTopos_spaces.{0}.isSemitopos

/-- Every `(-1)`-truncation of the effective epimorphism `pt → B(ℤ/2)` in the slice of spaces
over `B(ℤ/2)` is a final object. -/
example
    {q : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of B2)) :
      (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌}
    (e : SSet.Edge (overcategoryVertex (spacesEdge basepoint)) q)
    (he : IsLocalizationMorphism (truncatedObjectProperty (-1) _)
      (SSet.yonedaEquiv.symm e.edge)) :
    IsFinal _ q :=
  (isInfinityTopos_spaces.{0}.isFinal_truncation_iff_isEffectiveEpimorphism e he).2
    isEffectiveEpimorphism_basepoint

/-- The inclusion `pt → {false, true}` has a `(-1)`-truncation in the slice of spaces over
`{false, true}`, and it is not a final object. -/
example :
    ∃ (q : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of discBool)) :
        (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
      (e : SSet.Edge (overcategoryVertex (spacesEdge inlBool)) q),
      IsLocalizationMorphism (truncatedObjectProperty (-1) _)
        (SSet.yonedaEquiv.symm e.edge) ∧ ¬ IsFinal _ q := by
  have := isInfinityTopos_spaces.{0}.quasicategory
  obtain ⟨q, e, he⟩ :=
    isInfinityTopos_spaces.{0}.isSemitopos.exists_isLocalizationMorphism_truncation
      (spacesEdge inlBool)
  exact ⟨q, e, he, fun h ↦ not_isEffectiveEpimorphism_inlBool
    ((isInfinityTopos_spaces.{0}.isFinal_truncation_iff_isEffectiveEpimorphism e he).1 h)⟩

/-- No `(-1)`-truncation of `pt → {false, true}` is final. -/
example
    {q : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of discBool)) :
      (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌}
    (e : SSet.Edge (overcategoryVertex (spacesEdge inlBool)) q)
    (he : IsLocalizationMorphism (truncatedObjectProperty (-1) _)
      (SSet.yonedaEquiv.symm e.edge)) :
    ¬ IsFinal _ q := fun h ↦
  not_isEffectiveEpimorphism_inlBool
    ((isInfinityTopos_spaces.{0}.isFinal_truncation_iff_isEffectiveEpimorphism e he).1 h)

/-! ### 3. Remark 6.2.3.6 -/

/-- The inverse image of a geometric morphism to spaces carries the basepoint of `B(ℤ/2)` to an
effective epimorphism. -/
example {X : SSet.{1}} (g : GeometricMorphism.{0, 1} X spaces.{0}) :
    IsEffectiveEpimorphism ((spacesEdge basepoint).map g.inverseImage) :=
  g.isEffectiveEpimorphism_map_inverseImage isEffectiveEpimorphism_basepoint

end

end HigherToposTheory.Examples.EffectiveEpimorphismTruncation
