module

import all Examples.NativeHemisphereComparison
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictHemisphereVarying

/-! Run the comparison on the moving walking-isomorphism triangle and on
the whole original boundary base as a probe. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory
open HigherToposTheory.RelativeHomotopyBoundary
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.VaryingHemispherePrism

noncomputable section

open HigherToposTheory.Examples.OriginalHemisphereNaturality
open HigherToposTheory.Examples.NativeHemisphereComparison

attribute [local instance] quasicategory_simplicialOvercategory

set_option backward.isDefEq.respectTransparency false

private abbrev σ := coherentIso.homInvId.{1}
private abbrev e := triangleEdgeInSlice σ
private abbrev B := boundarySlice e
private abbrev I := SSet.coherentIso.{1}

private theorem two_boundary_vertices : ∃ a b : B _⦋0⦌, a ≠ b := by
  let Q := triangleBoundaryProjection σ
  have hQ := triangleBoundaryProjection_trivialKanFibrations σ
  obtain ⟨j, _, hj, _, _, _⟩ :=
    exists_coherentSection_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hQ)
  let a := overcategoryVertex (Edge.id SSet.coherentIso.x₀.{1})
  let b := overcategoryVertex SSet.coherentIso.inv.{1}
  have hab : a ≠ b := by
    intro h
    have he := congrArg (fun v ↦ (simplicialOvercategoryProjection
      (pointClass coherentIso.x₀.{1})).app (op ⦋0⦌) v) h
    dsimp only [a, b] at he
    rw [pointProjection_vertex, pointProjection_vertex] at he
    exact (by decide : SSet.coherentIso.x₀.{1} ≠ SSet.coherentIso.x₁) he
  refine ⟨j.app _ a, j.app _ b, fun h ↦ hab ?_⟩
  have he := congrArg (Q.app (op ⦋0⦌)) h
  change (j ≫ Q).app _ a = (j ≫ Q).app _ b at he
  rw [hj] at he
  exact he

private def boundaryProbe : Over.mk (𝟙 B) ⟶ fatHemisphereSourceInSlice e 0 :=
  let v : Over.mk (𝟙 B) ⟶ sourceOver e 0 := Over.homMk
    ((nativeBaseIso e).hom ≫ hemisphereSourcePoint e 0) (by
      change ((nativeBaseIso e).hom ≫ hemisphereSourcePoint e 0) ≫
        (hemisphereSourceEvaluation e 0 ≫ (nativeBaseIso e).inv) = 𝟙 B
      rw [Category.assoc, ← Category.assoc (hemisphereSourcePoint e 0),
        hemisphereSourcePoint_evaluation, Category.id_comp, Iso.hom_inv_id])
  v ≫ thinToFatSourceInSlice e 0

/-- The whole original base gives a probe with distinct vertices. The
transport fixes this entire subfamily of the fat source. -/
example :
    ∃ (R : HemisphereProbeTransport e 0) (a b : B _⦋0⦌),
      ((boundaryProbe ≫ R.includeSource).left ≫ R.sourceOverBase.hom).app _ a ≠
        ((boundaryProbe ≫ R.includeSource).left ≫ R.sourceOverBase.hom).app _ b ∧
      ((boundaryProbe ≫ R.includeSource).left ▷ I) ≫ R.sourcePrism =
        fst B I ≫ (boundaryProbe ≫ R.includeSource).left := by
  obtain ⟨R⟩ := nonempty_hemisphereProbeTransport e 0
  obtain ⟨a, b, hab⟩ := two_boundary_vertices
  have w : (boundaryProbe ≫ R.includeSource).left ≫ R.sourceOverBase.hom = 𝟙 B :=
    CategoryTheory.Over.w (boundaryProbe ≫ R.includeSource)
  refine ⟨R, a, b, ?_, ?_⟩
  · rw [w]
    exact hab
  · rw [Over.comp_left, comp_whiskerRight_assoc]
    change (boundaryProbe.left ▷ I) ≫
      (pullback.fst (fatHemisphereSourceEvaluation e 0) (fatBoundaryBaseMap e) ▷ I) ≫
        R.sourcePrism = fst B I ≫ boundaryProbe.left ≫ pullback.fst _ _
    rw [R.source_relative]
    exact whiskerRight_fst_assoc boundaryProbe.left I _

private abbrev middle :=
  pointSlice (pointSlice coherentIso.{1} coherentIso.x₀) (overcategoryVertex coherentIso.inv.{1})

private theorem projectedRightFace {a b : B _⦋0⦌}
    (m r : pointRepresentable a ⟶ pointRepresentable b)
    (H : (pointRepresentable a).left ⊗ I ⟶ (pointRepresentable b).left)
    (h₀ : endInclusion _ SSet.coherentIso.x₀ ≫ H = m.left)
    (h₁ : endInclusion _ SSet.coherentIso.x₁ ≫ H = r.left)
    (hb : H ≫ (pointRepresentable b).hom = fst _ _ ≫ (pointRepresentable a).hom) :
    ∃ V : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ pointSlice coherentIso.{1} coherentIso.x₀,
      SSet.ι₁ ≫ V = SSet.yonedaEquiv.symm
        ((representedEdge r).map (triangleBoundaryProjection σ)).edge := by
  obtain ⟨V, _, _, _, hv, _⟩ := exists_representedBoundarySquare_of_prism (D := B) m
    (𝟙 (pointRepresentable a)) (𝟙 (pointRepresentable b)) r H
    (by simpa only [Category.comp_id] using h₀) (by simpa only [Category.id_comp] using h₁) hb
  exact ⟨V ≫ triangleBoundaryProjection σ, by
    rw [← Category.assoc, hv]
    exact SSet.yonedaEquiv_symm_comp _ _⟩

set_option maxHeartbeats 1600000 in
/-- The native map is the literal terminal end of the varying comparison
for the two supplied truncations and the original limiting product. -/
example :
    ∃ (τ : SphereTruncation (overcategoryVertex coherentIso.inv.{1}) 1)
      (P : BoundarySourceProduct e τ) (υ : SphereTruncation (overcategoryVertex e) 0)
      (R : HemisphereProbeTransport e 0)
      (s : pointRepresentable (overcategoryVertex P.evaluation) ⟶ fatHemisphereSourceInSlice e 0)
      (t : fatHemisphereTargetInSlice e 0 ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (H : R.sourceOverBase.left ⊗ I ⟶ (pointRepresentable (overcategoryVertex υ.evaluation)).left),
      ((boundaryProbe ≫ R.includeSource).left ▷ I) ≫ H ≫
        (pointRepresentable (overcategoryVertex υ.evaluation)).hom = fst B I ∧
      nativeBoundaryRepresentableMap e 0 τ P υ = s ≫ fatHemisphereRestrictionInSlice e 0 ≫ t ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ (((s ≫ R.includeSource).left ▷ I) ≫ H) =
        (nativeBoundaryRepresentableMap e 0 τ P υ).left ∧
      ∃ V : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ pointSlice coherentIso.{1} coherentIso.x₀,
        SSet.ι₁ ≫ V = SSet.yonedaEquiv.symm (triangleBoundaryEdge σ 0 τ P υ).edge := by
  let τ := constantSphere middle_fillsMonos (overcategoryVertex coherentIso.inv.{1}) 1
  obtain ⟨P⟩ := product_exists (C := middle) product_fillsMonos
    (overcategoryVertex τ.evaluation) (overcategoryVertex e)
  let υ := constantSphere (C := middle) product_fillsMonos (overcategoryVertex e) 0
  obtain ⟨R⟩ := nonempty_hemisphereProbeTransport e 0
  obtain ⟨s, t, k, a, _, H, _, _, _, _, hfact, _, _, _, _, hb', h₀, h₁, hb⟩ :=
    exists_nativeBoundaryVaryingPrism e 0 τ P υ R
  refine ⟨τ, P, υ, R, s, t, H, ?_, hfact, h₁, ?_⟩
  · have w : (boundaryProbe ≫ R.includeSource).left ≫ R.sourceOverBase.hom = 𝟙 B :=
      CategoryTheory.Over.w (boundaryProbe ≫ R.includeSource)
    rw [hb, whiskerRight_fst_assoc, w]
    exact Category.comp_id (fst B I)
  · let m : pointRepresentable (overcategoryVertex P.evaluation) ⟶
        pointRepresentable (overcategoryVertex υ.evaluation) :=
      (sourceRepresentableComparisonData e 0 τ P).val ≫ nativeHemisphereRestriction e 0 ≫
        k ≫ a ≫ evaluatedSphereToRepresentable e 0 υ
    let r := nativeBoundaryRepresentableMap e 0 τ P υ
    exact projectedRightFace m r (((s ≫ R.includeSource).left ▷ I) ≫ H) h₀ h₁
      (by rw [Category.assoc]; exact hb')


end

end HigherToposTheory.Examples.VaryingHemispherePrism
