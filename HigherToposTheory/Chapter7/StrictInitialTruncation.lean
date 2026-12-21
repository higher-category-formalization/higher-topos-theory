module

public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter6.ZeroTopoiLocales

import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions

/-!
# Truncation of strict initial objects

[HTT Lemma 7.3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=776).
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped MonoidalCategory Simplicial

namespace HigherToposTheory

universe u

private theorem edgeMapEndpoints {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) :
    let q : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm f.edge
    q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x ∧
      q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
  dsimp only
  constructor
  · rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, f.src_eq]
  · rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, f.tgt_eq]

private theorem isTruncatedObject_neg_one_of_strict_initial
    {X : SSet.{u}} [X.Quasicategory] (z : X _⦋0⦌)
    (hStrict : ∀ {x : X _⦋0⦌}, Edge x z → LeanFormalizations.Quasicategories.IsInitial X x) :
    IsTruncatedObject (-1) z := by
  intro x
  let : (rightMappingSpace x z).KanComplex := rightMappingSpace_kanComplex x z
  by_cases hv : Nonempty ((rightMappingSpace x z) _⦋0⦌)
  · obtain ⟨v⟩ := hv
    let e := rightMappingSpaceIso x z
    let f : Edge x z := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x z
      (e.hom.app (op ⦋0⦌) v)
    have hx := hStrict f
    have hContractible : IsHomotopyTruncated (-2) (rightMappingSpace x z) := by
      rw [isHomotopyTruncated_iff_exists_simplex_extension]
      intro n _ a
      obtain ⟨b, hb⟩ := LeanFormalizations.Quasicategories.rightMappingSpace_boundaryFilling_of_isInitial
        x z hx n (a ≫ e.hom)
      exact ⟨b ≫ e.inv, by rw [← Category.assoc, hb, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
    exact hContractible.mono (by decide)
  · let : IsEmpty ((rightMappingSpace x z) _⦋0⦌) := not_nonempty_iff.mp hv
    exact isHomotopyTruncated_of_isEmpty le_rfl

/-- The initial vertex of an ∞-topos is `(-1)`-truncated. Universality of
empty colimits suffices for this statement. -/
theorem isTruncatedObject_neg_one_of_isInitial
    {X : SSet.{u}} [X.Quasicategory] (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    {z : X _⦋0⦌} (hz : LeanFormalizations.Quasicategories.IsInitial X z) :
    IsTruncatedObject (-1) z := by
  apply isTruncatedObject_neg_one_of_strict_initial z
  intro x f
  let q : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm f.edge
  obtain ⟨hSource, hTarget⟩ := edgeMapEndpoints f
  exact hSource ▸ isInitial_of_edge_to_isInitial hUniv q (hTarget.symm ▸ hz)

/-- The same truncation criterion for the cone-cylinder formulation of
universal small colimits. An empty diagram gives no pullback-square tests. -/
theorem HasUniversalSmallColimits.isTruncatedObject_neg_one_of_isInitial
    {X : SSet.{u}} [X.Quasicategory] (hUniv : HasUniversalSmallColimits X)
    {z : X _⦋0⦌} (hz : LeanFormalizations.Quasicategories.IsInitial X z) :
    IsTruncatedObject (-1) z := by
  apply isTruncatedObject_neg_one_of_strict_initial z
  intro x f
  let K := ⊥_ SSet.{u}
  let P := simplicialJoin K (Δ[0] : SSet.{u})
  let e := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})
  let q : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm f.edge
  let α : P ⊗ Δ[1] ⟶ X := CartesianMonoidalCategory.snd P Δ[1] ≫ q
  have hEnd (i : Fin 2) : coneCylinderEndpoint K i ≫ α =
      e.inv ≫ SSet.const (q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
    dsimp only [α, P, coneCylinderEndpoint]
    rw [CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp, SSet.comp_const]
  obtain ⟨hSource, hTarget⟩ := edgeMapEndpoints f
  have hColimTarget : IsColimitDiagram (coneCylinderEndpoint K 1 ≫ α) := by
    rw [hEnd 1, hTarget]
    exact (isInitial_iff_isColimitDiagram_empty z).1 hz
  have hColimSource := hUniv K α hColimTarget (fun k ↦ by
    let toEmpty : K ⟶ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
      initialIsInitial.to _
    exact ((toEmpty.app (op ⦋0⦌) k).property : False).elim)
  rw [hEnd 0, hSource] at hColimSource
  exact (isInitial_iff_isColimitDiagram_empty x).2 hColimSource

end HigherToposTheory

end
