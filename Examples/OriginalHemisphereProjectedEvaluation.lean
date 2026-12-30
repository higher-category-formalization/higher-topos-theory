module

import all HigherToposTheory.Chapter6.OriginalHemisphereProjectedEvaluation
import all Examples.OriginalHemisphereMarkedProductPrism

/-!
Test a product evaluation chosen before comparing it with the moving
probe. Read both restriction classes through the absolute equator and
through the fixed native evaluation.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.Examples.OriginalHemisphereNaturality
open HigherToposTheory.Examples.NativeHemisphereComparison
open HigherToposTheory.Examples.VaryingHemispherePrism
open HigherToposTheory.Examples.OriginalHemisphereChartIdentity
open HigherToposTheory.Examples.OriginalHemisphereMarkedProductPrism
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereProjectedEvaluation

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory
set_option backward.isDefEq.respectTransparency false

private abbrev triangle := coherentIso.homInvId.{1}
private abbrev sliceEdge := triangleEdgeInSlice triangle
private abbrev slice := boundarySlice sliceEdge
private abbrev Pt := (Δ[0] : SSet.{1})

set_option maxHeartbeats 800000 in
private theorem sphereRestriction_rlp :
    (monomorphisms SSet.{1}).rlp (fatSphereEvaluation (y := overcategoryVertex coherentIso.inv.{1}) 0) := by
  let K := Sphere.{1} 0
  let y := overcategoryVertex coherentIso.inv.{1}
  let p : K ⟶ pointSlice coherentIso.{1} coherentIso.x₀ := SSet.const y
  let i : Pt ⟶ K := sphereLast 0
  let : Mono i := SSet.stdSimplex.isTerminalObj₀.mono_from _
  let r := fatRestrict i (SSet.comp_const i y)
  change (monomorphisms SSet.{1}).rlp r
  intro A B j hj
  let : Mono j := hj
  constructor
  intro f g sq
  let a := (fatOvercategoryHomEquiv p A f).val
  let b := (fatOvercategoryHomEquiv (pointClass y) B g).val
  have agree : fatJoin.map j (𝟙 Pt) ≫ b = fatJoin.map (𝟙 A) i ≫ a := by
    have hr : f ≫ r = j ≫ g := sq.w
    have h := congrArg (fun z ↦ (fatOvercategoryHomEquiv (pointClass y) A z).val) hr
    rw [fatOvercategoryHomEquiv_naturality (pointClass y) j g] at h
    change (fatOvercategoryHomEquiv (pointClass y) A
      (f ≫ fatRestrict i (SSet.comp_const i y))).val = _ at h
    rw [fatRestrict_probe] at h
    exact h.symm
  let v := fatJoinPushoutMap j i
  let : Mono v := mono_fatJoinPushoutMap j i
  obtain ⟨m, hm⟩ := extendProbe middle_fillsMonos v (pushout.desc b a agree)
  have ha : fatJoin.map j (𝟙 K) ≫ m = a := by
    rw [← show pushout.inr _ _ ≫ v = fatJoin.map j (𝟙 K) from pushout.inr_desc _ _ _,
      Category.assoc, hm, pushout.inr_desc]
  have hb : fatJoin.map (𝟙 B) i ≫ m = b := by
    rw [← show pushout.inl _ _ ≫ v = fatJoin.map (𝟙 B) i from pushout.inl_desc _ _ _,
      Category.assoc, hm, pushout.inl_desc]
  have hp : fatJoinInr B K ≫ m = p := by
    have h := fatJoin.inr_map j (𝟙 K)
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, ha]
    exact (fatOvercategoryHomEquiv p A f).property
  let l := (fatOvercategoryHomEquiv p B).symm ⟨m, hp⟩
  have hl : (fatOvercategoryHomEquiv p B l).val = m := by
    dsimp only [l]
    rw [Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (fatOvercategoryHomEquiv p A).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality, hl, ha]
  · apply (fatOvercategoryHomEquiv (pointClass y) B).injective
    apply Subtype.ext
    rw [fatRestrict_probe, hl, hb]

private theorem sphereCoordinate_last {a : slice _⦋0⦌}
    (v : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice sliceEdge 0) :
    sphereCoordinate sliceEdge 0 a v ≫ fatSphereEvaluation 0 =
      pointClass a ≫ fatBoundaryBaseMap sliceEdge ≫ fatEdgeTarget sliceEdge := by
  let p := fatSourcePair sliceEdge 0
  have hb : v.left ≫ fatSourceUnbased sliceEdge 0 ≫ fatHemisphereSourceEvaluation sliceEdge 0 =
      pointClass a ≫ fatBoundaryBaseMap sliceEdge := by
    rw [pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ fatBoundaryBaseMap sliceEdge) (Over.w v)
  have hp := congrArg (v.left ≫ fatSourceUnbased sliceEdge 0 ≫ p ≫ ·) (pullback.condition
    (f := fatSphereEvaluation (y := overcategoryVertex coherentIso.inv.{1}) 0)
    (g := fatEdgeTarget sliceEdge))
  simp only [p, fatSourcePair, pullback.lift_fst_assoc, pullback.lift_snd_assoc] at hp
  exact hp.trans ((reassoc_of% hb) _)

set_option maxHeartbeats 2000000 in
/-- The source moves from one vertex to another in the original iterated
slice. Its selected product stays fixed through the sphere comparison.
The represented restriction retains the two marked endpoints. -/
example :
    ∃ (τ : SphereTruncation (overcategoryVertex coherentIso.inv.{1}) 1)
      (P : BoundarySourceProduct sliceEdge τ)
      (υ : SphereTruncation (overcategoryVertex sliceEdge) 0)
      (a₀ a : slice _⦋0⦌) (r : pointRepresentable a ⟶ pointRepresentable a₀)
      (m : pointRepresentable a₀ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (v : Over.mk (pointClass a) ⟶ sourceOver sliceEdge 0)
      (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice sliceEdge 0)
      (T : pointRepresentable a₀ ⟶ fatHemisphereTargetInSlice sliceEdge 0)
      (t : fatHemisphereTargetInSlice sliceEdge 0 ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (L : (Δ[1] : SSet.{1}) ⟶ (fatHemisphereTargetInSlice sliceEdge 0).left),
      a₀ ≠ a ∧
      (chartIdentity a ≫ r ≫ m ≫ (sourceRepresentableComparisonData sliceEdge 0 τ P).val).left ≫
        hemisphereSourceComparison sliceEdge 0 = v.left ≫ hemisphereSourceComparison sliceEdge 0 ∧
      Nonempty (HemisphereChartPrism (v ≫ thinToFatSourceInSlice sliceEdge 0) s) ∧
      thinToFatTargetInSlice sliceEdge 0 ≫ t = (targetRepresentableComparisonData sliceEdge 0 υ).val ∧
      projectedPointClass (triangleBoundaryProjection triangle)
        ((v ≫ thinToFatSourceInSlice sliceEdge 0 ≫ fatHemisphereRestrictionInSlice sliceEdge 0) ≫ t) =
      projectedPointClass (triangleBoundaryProjection triangle) ((chartIdentity a ≫ r ≫ T) ≫ t) ∧
      L ≫ (fatHemisphereTargetInSlice sliceEdge 0).hom = SSet.yonedaEquiv.symm (representedEdge r).edge ∧
      stdSimplex.δ 1 ≫ L =
        (v ≫ thinToFatSourceInSlice sliceEdge 0 ≫ fatHemisphereRestrictionInSlice sliceEdge 0).left ∧
      stdSimplex.δ 0 ≫ L = (chartIdentity a₀ ≫ T).left := by
  let τ := constantSphere middle_fillsMonos (overcategoryVertex coherentIso.inv.{1}) 1
  obtain ⟨P⟩ := product_exists (C := middle) product_fillsMonos
    (overcategoryVertex τ.evaluation) (overcategoryVertex sliceEdge)
  let υ := constantSphere (C := middle) product_fillsMonos (overcategoryVertex sliceEdge) 0
  have hSlice : fillsMonos slice := fillsMonos_overcategory product_fillsMonos
    (pointClass (overcategoryVertex sliceEdge))
  obtain ⟨a₀, a, ha⟩ := two_boundary_vertices
  obtain ⟨l⟩ := exists_edge_of_fillsMonos hSlice a a₀
  obtain ⟨r, _⟩ := exists_representedEdge_eq l
  obtain ⟨m₀⟩ := exists_edge_of_fillsMonos hSlice a₀ (overcategoryVertex P.evaluation)
  obtain ⟨m, _⟩ := exists_representedEdge_eq m₀
  let n := chartIdentity a ≫ r ≫ m ≫ nativeSourceLeg sliceEdge 0 τ P
  obtain ⟨k⟩ := exists_edge_of_fillsMonos hSlice a₀ a
  obtain ⟨s, _⟩ := transportedPoint hSlice k
  have hn := sphereCoordinate_last n
  have hs := sphereCoordinate_last s
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    sphereRestriction_rlp (f := sphereCoordinate sliceEdge 0 a n)
    (g := sphereCoordinate sliceEdge 0 a s) hn hs
  let j := lift (SSet.stdSimplex.isTerminalObj₀.from coherentIso) (𝟙 coherentIso)
  let H := j ≫ G
  have hj (w : SSet.coherentIso.{1} _⦋0⦌) : pointClass w ≫ j = endInclusion Pt w := by
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [j, pointClass, endInclusion]
  obtain ⟨v, S, hv, hS, _, hSource⟩ := exists_selectedProductSource_of_sphereInterval
    sliceEdge 0 r m s H
    (by rw [show H = j ≫ G from rfl, ← Category.assoc, hj]; exact hG₀)
    (by rw [show H = j ≫ G from rfl, ← Category.assoc, hj]; exact hG₁)
    (by rw [show H = j ≫ G from rfl, Category.assoc, hG]; exact lift_fst_assoc _ _ _)
  have cat {b c : slice _⦋0⦌} (w : pointRepresentable b ⟶ pointRepresentable c) :
      categoricalEquivalences w.left :=
    mapsOfContractible (pointRepresentable_fillsMonos hSlice b) (pointRepresentable_fillsMonos hSlice c) _
  obtain ⟨u₀⟩ := exists_edge_of_fillsMonos hSlice a (overcategoryVertex υ.evaluation)
  obtain ⟨u, _⟩ := exists_representedEdge_eq u₀
  obtain ⟨tAbs, htAbs, htAbsEquiv⟩ := exists_fatTargetEvaluation_onJoinedCone sliceEdge 0 υ
  let Q := triangleBoundaryProjection triangle
  obtain ⟨T, _⟩ := exists_constantUpperMark_projectedClass sliceEdge 0 Q υ r (cat r) u (cat u) tAbs htAbs
  obtain ⟨t, ht, htEquiv⟩ := exists_nativeFatTargetComparison sliceEdge 0 υ
  have final : IsFinal _ (Q.app _ (overcategoryVertex υ.evaluation)) := final_of_fillsMonos middle_fillsMonos _
  have hFinal := (isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 final)
  obtain ⟨term⟩ := hFinal.isTerminal_homotopyCategory
  have he := projectedRestrictionClass_of_absoluteEvaluation triangle 0 v r T υ tAbs t htAbsEquiv
    (term.hom_ext _ _)
  have h := exists_originalRestrictionPrism_of_projectedClass triangle 0 v r T υ t htEquiv he
  have h' : Nonempty (HemisphereChartPrism
      (chartIdentity a ≫ S ≫ fatHemisphereRestrictionInSlice sliceEdge 0)
      (chartIdentity a ≫ r ≫ T)) := by
    simpa only [← Category.assoc, hS] using h
  obtain ⟨L, hL, h₀, h₁⟩ := (exists_markedHemisphereRestriction_iff sliceEdge 0 r S T).2 h'
  exact ⟨τ, P, υ, a₀, a, r, m, v, s, T, t, L, ha, hv, hSource, ht, he, hL,
    by simpa only [← Category.assoc, hS] using h₀, h₁⟩

end

end HigherToposTheory.Examples.OriginalHemisphereProjectedEvaluation
