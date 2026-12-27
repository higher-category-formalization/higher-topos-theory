module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.CompactArrowPointComma
import HigherToposTheory.Chapter7.CompactEtalePushouts

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.SliceClassification (sliceOver)
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactEtalePushouts

noncomputable section

private abbrev point : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan (Fin 1))
private abbrev two : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Bool)

private def collapse : spaces.{0}.Edge two point :=
  spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom (fun _ : Bool ↦ (0 : Fin 1))))

private abbrev K : SSet.{1} := Λ[2, 0]

private def span : K ⟶ spaces.{0} :=
  horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm collapse.edge)
    (SSet.yonedaEquiv.symm (Edge.id two).edge)
    (collapse.δ_one_yonedaEquiv_symm.trans (Edge.id two).δ_one_yonedaEquiv_symm.symm)

private theorem edgeMap_zero {a b : spaces.{0} _⦋0⦌} (f : spaces.{0}.Edge a b) :
    (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
  have h := congrArg SSet.yonedaEquiv f.δ_one_yonedaEquiv_symm
  simpa only [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using h

private theorem edgeMap_one {a b : spaces.{0} _⦋0⦌} (f : spaces.{0}.Edge a b) :
    (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
  have h := congrArg SSet.yonedaEquiv f.δ_zero_yonedaEquiv_symm
  simpa only [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using h

private theorem compact_edgeMap {a b : spaces.{0} _⦋0⦌} (f : spaces.{0}.Edge a b)
    (ha : IsCompactObject.{1, 0} a) (hb : IsCompactObject.{1, 0} b)
    (z : (Δ[1] : SSet.{1}) _⦋0⦌) :
    IsCompactObject.{1, 0} ((SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) z) := by
  rw [← Equiv.symm_apply_apply stdSimplex.obj₀Equiv z]
  generalize stdSimplex.obj₀Equiv z = i
  fin_cases i
  · change IsCompactObject.{1, 0}
      ((SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    rw [edgeMap_zero]
    exact ha
  · change IsCompactObject.{1, 0}
      ((SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    rw [edgeMap_one]
    exact hb

private theorem point_ne_two : point ≠ two := by
  intro h
  have hc := congrArg (fun x : spaces.{0} _⦋0⦌ ↦
    Nat.card ((spaces.vertexEquiv x).obj _⦋0⦌)) h
  change Nat.card (Fin 1) = Nat.card Bool at hc
  simp at hc

/-- The span with the collapse of two points on one leg and their identity on the other
gives a compact constant pushout in the actual slice of spaces over two points. -/
theorem exists_compact_pushout_moving_span :
    let Y := sliceOver two
    ∃ (q : GeometricMorphism.{0, 1} Y spaces.{0})
      (c : simplicialRightCone K ⟶ Y),
      IsColimitDiagram c ∧
      span.app (op ⦋0⦌) (horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ≠
        span.app (op ⦋0⦌) (horn₂₀.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∧
      (simplicialRightConeDiagram.app K ≫ c = span ≫ q.inverseImage) ∧
      ∃ C : spaces.{0} _⦋0⦌, IsCompactObject.{1, 0} C ∧
        Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅
          (mapHomotopyCategory q.inverseImage).obj (HomotopyCategory.mk C)) := by
  let hY := isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces two
  obtain ⟨q⟩ := hY.nonempty_geometricMorphism_to_spaces
  let : FunctorToTypes.Small.{0} K := fun o ↦
    small_of_injective (f := (horn 2 (0 : Fin 3)).ι.app o) Subtype.val_injective
  obtain ⟨b, hb, hc⟩ := exists_colimitDiagram_spaces span
  have h₀ : horn₂₀.ι₀₁ ≫ span = SSet.yonedaEquiv.symm collapse.edge :=
    horn₂₀.isPushout.inl_desc _ _ _
  have h₁ : horn₂₀.ι₀₂ ≫ span = SSet.yonedaEquiv.symm (Edge.id two).edge :=
    horn₂₀.isPushout.inr_desc _ _ _
  have hpoint : IsCompactObject.{1, 0} point := isCompactObject_of_finite_discreteKan (Fin 1)
  have htwo : IsCompactObject.{1, 0} two := isCompactObject_of_finite_discreteKan Bool
  have hK (k : K _⦋0⦌) : IsCompactObject.{1, 0} (span.app (op ⦋0⦌) k) := by
    let ev := (evaluation SimplexCategoryᵒᵖ (Type 1)).obj (op ⦋0⦌)
    obtain (⟨z, rfl⟩ | ⟨z, rfl⟩) := Types.eq_or_eq_of_isPushout (horn₂₀.isPushout.map ev) k
    · change IsCompactObject.{1, 0} ((horn₂₀.ι₀₁ ≫ span).app (op ⦋0⦌) z)
      rw [h₀]
      exact compact_edgeMap collapse htwo hpoint z
    · change IsCompactObject.{1, 0} ((horn₂₀.ι₀₂ ≫ span).app (op ⦋0⦌) z)
      rw [h₁]
      exact compact_edgeMap (Edge.id two) htwo htwo z
  let c := b ≫ q.inverseImage
  have hcol := q.adjunction.isColimitDiagram_comp b hc
  have hbase : simplicialRightConeDiagram.app K ≫ c = span ≫ q.inverseImage := by
    rw [← Category.assoc, hb]
  refine ⟨q, c, hcol, ?_, hbase,
    exists_compact_constant_pushout_of_span_comparison q c hcol span hK ?_⟩
  · change (horn₂₀.ι₀₁ ≫ span).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) ≠
      (horn₂₀.ι₀₂ ≫ span).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    rw [h₀, h₁, edgeMap_one, edgeMap_one]
    exact point_ne_two
  · rw [hbase]
    exact ⟨Iso.refl _⟩

end

end HigherToposTheory.Examples.CompactEtalePushouts
