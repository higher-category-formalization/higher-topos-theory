module

import all HigherToposTheory.Chapter6.OriginalStrictHemisphereChartProvider
import all Examples.OriginalHemisphereChartIdentity

/-! Exercise the two identity marks on a moving edge of the original iterated slice. -/

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.Examples.OriginalHemisphereNaturality
open HigherToposTheory.Examples.NativeHemisphereComparison
open HigherToposTheory.Examples.VaryingHemispherePrism
open scoped Simplicial

namespace HigherToposTheory.Examples.OriginalStrictHemisphereChartProvider

noncomputable section

open HigherToposTheory.Examples.OriginalHemisphereChartIdentity

attribute [local instance] quasicategory_simplicialOvercategory

set_option backward.isDefEq.respectTransparency false

private abbrev σ := coherentIso.homInvId.{1}
private abbrev e := triangleEdgeInSlice σ
private abbrev B := boundarySlice e

set_option maxHeartbeats 2400000 in
/-- The chart marks use the supplied product of the upper sphere and the
supplied degree-zero equator. Transport along the marked edge is exercised
with two different vertices, and the reconstructed edge retains both ends. -/
example :
    ∃ (τ : SphereTruncation (overcategoryVertex coherentIso.inv.{1}) 1)
      (P : BoundarySourceProduct e τ) (υ : SphereTruncation (overcategoryVertex e) 0)
      (b : B _⦋0⦌) (r : pointRepresentable (overcategoryVertex P.evaluation) ⟶ pointRepresentable b)
      (S : pointRepresentable (overcategoryVertex P.evaluation) ⟶ fatHemisphereSourceInSlice e 0)
      (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e 0)
      (E : pointRepresentable (overcategoryVertex P.evaluation) ⟶ nativeTargetCones e 0)
      (L : (Δ[1] : SSet.{1}) ⟶ (fatHemisphereTargetInSlice e 0).left),
      overcategoryVertex P.evaluation ≠ b ∧ r ≫ T = E ≫ nativeJoinedLeg e 0 ∧
      L ≫ (fatHemisphereTargetInSlice e 0).hom = SSet.yonedaEquiv.symm (representedEdge r).edge ∧
      stdSimplex.δ 1 ≫ L = (chartIdentity (overcategoryVertex P.evaluation) ≫ S ≫
        fatHemisphereRestrictionInSlice e 0).left ∧
      stdSimplex.δ 0 ≫ L = (chartIdentity b ≫ T).left ∧
      Nonempty (HemisphereIdentityComparison (nativeBoundaryRepresentableMap e 0 τ P υ) r) := by
  let τ := constantSphere middle_fillsMonos (overcategoryVertex coherentIso.inv.{1}) 1
  obtain ⟨P⟩ := product_exists (C := middle) product_fillsMonos
    (overcategoryVertex τ.evaluation) (overcategoryVertex e)
  let υ := constantSphere (C := middle) product_fillsMonos (overcategoryVertex e) 0
  let a := overcategoryVertex P.evaluation
  let t := overcategoryVertex υ.evaluation
  have hB : fillsMonos B := fillsMonos_overcategory product_fillsMonos (pointClass (overcategoryVertex e))
  obtain ⟨b₀, b₁, hb⟩ := two_boundary_vertices
  obtain ⟨b, hab⟩ : ∃ b : B _⦋0⦌, a ≠ b := by
    by_cases ha : a = b₀
    · exact ⟨b₁, by simpa only [ha] using hb⟩
    · exact ⟨b₀, ha⟩
  obtain ⟨k⟩ := exists_edge_of_fillsMonos hB a b
  obtain ⟨r, _⟩ := exists_representedEdge_eq k
  obtain ⟨l⟩ := exists_edge_of_fillsMonos hB a t
  obtain ⟨m, _⟩ := exists_representedEdge_eq l
  have cat {c d : B _⦋0⦌} (f : pointRepresentable c ⟶ pointRepresentable d) :
      categoricalEquivalences f.left :=
    mapsOfContractible (pointRepresentable_fillsMonos hB c) (pointRepresentable_fillsMonos hB d) f.left
  obtain ⟨_, E, T, hE, _, hT, _⟩ := exists_hemisphereConstantUpperMark e 0 υ r (cat r) m (cat m)
  let v := chartIdentity a ≫ (sourceRepresentableComparisonData e 0 τ P).val
  have hv : (chartIdentity a ≫ 𝟙 (pointRepresentable a) ≫ 𝟙 (pointRepresentable a) ≫
      (sourceRepresentableComparisonData e 0 τ P).val).left ≫ hemisphereSourceComparison e 0 =
        v.left ≫ hemisphereSourceComparison e 0 := by
    simp only [Category.id_comp, v]
  obtain ⟨S, _, ⟨HS⟩⟩ := exists_hemisphereSourceMark_atIdentity e 0
    (τ := τ) (P := P) (𝟙 (pointRepresentable a)) (𝟙 (pointRepresentable a)) v hv
  have hυ : IsFinal B t := final_of_fillsMonos hB t
  let marks := exists_markedHemisphereRestriction_iff e 0 r S T
  have H := marks.1 (exists_markedHemisphereRestriction_of_final e 0 υ hυ r S T)
  obtain ⟨L, hL, h₀, h₁⟩ := marks.2 H
  obtain ⟨W, _, _, _, _⟩ := exists_originalHemisphereIdentityComparison
    (τ := τ) (P := P) (υ := υ) (𝟙 (pointRepresentable a)) (𝟙 (pointRepresentable a)) r E r S T
    (cat _) (cat _) (cat r) hE HS hT L hL h₀ h₁
  exact ⟨τ, P, υ, b, r, S, T, E, L, hab, hT, hL, h₀, h₁, ⟨W⟩⟩

end

end HigherToposTheory.Examples.OriginalStrictHemisphereChartProvider
