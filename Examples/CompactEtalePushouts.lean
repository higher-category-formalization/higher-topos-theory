module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.CompactArrowPointComma
import HigherToposTheory.Chapter7.CompactEtalePushouts
import Examples.EtaleLocallyConstantMaps

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.SliceClassification (sliceOver)
open SSet.HomotopyCategory (homMk)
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

private theorem edgeMap_zero {X : SSet.{1}} {a b : X _⦋0⦌} (f : X.Edge a b) :
    (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
  have h := congrArg SSet.yonedaEquiv f.δ_one_yonedaEquiv_symm
  simpa only [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using h

private theorem edgeMap_one {X : SSet.{1}} {a b : X _⦋0⦌} (f : X.Edge a b) :
    (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
  have h := congrArg SSet.yonedaEquiv f.δ_zero_yonedaEquiv_symm
  simpa only [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using h

private theorem vertexProperty_edgeMap {X : SSet.{1}} {a b : X _⦋0⦌} (f : X.Edge a b)
    (P : X _⦋0⦌ → Prop) (ha : P a) (hb : P b)
    (z : (Δ[1] : SSet.{1}) _⦋0⦌) :
    P ((SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) z) := by
  rw [← Equiv.symm_apply_apply stdSimplex.obj₀Equiv z]
  generalize stdSimplex.obj₀Equiv z = i
  fin_cases i
  · change P
      ((SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    rw [edgeMap_zero]
    exact ha
  · change P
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
      exact vertexProperty_edgeMap collapse IsCompactObject htwo hpoint z
    · change IsCompactObject.{1, 0} ((horn₂₀.ι₀₂ ≫ span).app (op ⦋0⦌) z)
      rw [h₁]
      exact vertexProperty_edgeMap (Edge.id two) IsCompactObject htwo htwo z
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

/-- The compact closure theorem applies when one actual span leg varies across the two
components of the base and cannot come from any globally constant map of spaces. -/
theorem exists_compact_pushout_of_nonconstant_leg :
    let Y := sliceOver two
    letI : Y.Quasicategory := quasicategory_simplicialOvercategory (SSet.const two)
    ∃ (q : GeometricMorphism.{0, 1} Y spaces.{0})
      (f : Edge (q.inverseImage.app (op ⦋0⦌) two) (q.inverseImage.app (op ⦋0⦌) two))
      (c : simplicialRightCone K ⟶ Y),
      (∀ a : spaces.{0}.Edge two two,
        homMk f ≠ (mapHomotopyCategory q.inverseImage).map (homMk a)) ∧
      horn₂₀.ι₀₁ ≫ simplicialRightConeDiagram.app K ≫ c = SSet.yonedaEquiv.symm f.edge ∧
      horn₂₀.ι₀₂ ≫ simplicialRightConeDiagram.app K ≫ c =
        SSet.yonedaEquiv.symm (collapse.map q.inverseImage).edge ∧
      IsColimitDiagram c ∧ IsEtaleLocallyConstantCompact (colimitConeApex c) := by
  let Y := sliceOver two
  obtain ⟨q, htwo, _, f, hf, _⟩ :=
    HigherToposTheory.Examples.EtaleLocallyConstantMaps.exists_moving_twoPoint_constant_map
  let : Y.Quasicategory := q.sourceTopos.quasicategory_ambient
  let g := collapse.map q.inverseImage
  let d := horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge)
    (f.δ_one_yonedaEquiv_symm.trans g.δ_one_yonedaEquiv_symm.symm)
  have h₀ : horn₂₀.ι₀₁ ≫ d = SSet.yonedaEquiv.symm f.edge := horn₂₀.isPushout.inl_desc _ _ _
  have h₁ : horn₂₀.ι₀₂ ≫ d = SSet.yonedaEquiv.symm g.edge := horn₂₀.isPushout.inr_desc _ _ _
  let : FunctorToTypes.Small.{0} K := fun o ↦
    small_of_injective (f := (horn 2 (0 : Fin 3)).ι.app o) Subtype.val_injective
  obtain ⟨c, hc, hcol⟩ := q.sourceTopos.admitsSmallColimits d
  refine ⟨q, f, c, hf, by rw [hc]; exact h₀, by rw [hc]; exact h₁, hcol, ?_⟩
  refine hcol.isEtaleLocallyConstantCompact_pushout q.sourceTopos fun z ↦ ?_
  rw [hc]
  have htwo' := IsEtaleLocallyConstantCompact.of_constant q htwo
  have hpoint' := IsEtaleLocallyConstantCompact.of_constant q
    (isCompactObject_of_finite_discreteKan (Fin 1))
  let ev := (evaluation SimplexCategoryᵒᵖ (Type 1)).obj (op ⦋0⦌)
  obtain (⟨w, rfl⟩ | ⟨w, rfl⟩) := Types.eq_or_eq_of_isPushout (horn₂₀.isPushout.map ev) z
  · change IsEtaleLocallyConstantCompact ((horn₂₀.ι₀₁ ≫ d).app (op ⦋0⦌) w)
    rw [h₀]
    exact vertexProperty_edgeMap f IsEtaleLocallyConstantCompact htwo' htwo' w
  · change IsEtaleLocallyConstantCompact ((horn₂₀.ι₀₂ ≫ d).app (op ⦋0⦌) w)
    rw [h₁]
    exact vertexProperty_edgeMap g IsEtaleLocallyConstantCompact htwo' hpoint' w

end

end HigherToposTheory.Examples.CompactEtalePushouts
