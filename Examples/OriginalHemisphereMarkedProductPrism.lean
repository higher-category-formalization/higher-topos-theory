module

import all HigherToposTheory.Chapter6.OriginalHemisphereMarkedProductPrism
import all Examples.OriginalHemisphereChartIdentity

/-! Move the last vertex in the walking-isomorphism slice before reading
the marked product and the restriction at its new source. -/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.Examples.OriginalHemisphereNaturality
open HigherToposTheory.Examples.NativeHemisphereComparison
open HigherToposTheory.Examples.VaryingHemispherePrism
open HigherToposTheory.Examples.OriginalHemisphereChartIdentity
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereMarkedProductPrism

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory
set_option backward.isDefEq.respectTransparency false

private abbrev σ := coherentIso.homInvId.{1}
private abbrev e := triangleEdgeInSlice σ
private abbrev B := boundarySlice e
private abbrev Pt := (Δ[0] : SSet.{1})
private abbrev E := (Δ[1] : SSet.{1})
private abbrev I := coherentIso.{1}

set_option maxHeartbeats 1600000 in
private theorem transportedPoint (hB : fillsMonos B) {a₀ a : B _⦋0⦌} (k : Edge a₀ a) :
    ∃ s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e 0,
      (s ≫ fatHemisphereRestrictionInSlice e 0).left ≫ fatTargetUnbased e 0 ≫ fatTargetEquator e 0 =
        (s.left ≫ fatSourceUnbased e 0 ≫ fatSourceLower e 0) ≫
          fatCylinderRestrict e (equatorLower 0) := by
  let j := SSet.yonedaEquiv.symm coherentIso.hom.{1}.edge
  have hFib : Fibration (terminal.from B) := by
    exact (SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hB)
  let sq : CommSq (SSet.yonedaEquiv.symm k.edge) j (terminal.from B) (terminal.from I) :=
    ⟨terminal.hom_ext _ _⟩
  let : sq.HasLift := (anodyneExtensions_coherentIso_forwardEdge _ (by
    rw [← fibration_iff]; exact hFib)).sq_hasLift sq
  let J := sq.lift
  have h₀ : pointClass coherentIso.x₀ ≫ J = pointClass a₀ := by
    rw [show pointClass coherentIso.x₀ = stdSimplex.δ (1 : Fin 2) ≫ j from
      coherentIso.hom.δ_one_yonedaEquiv_symm.symm, Category.assoc, sq.fac_left,
      k.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have h₁ : pointClass coherentIso.x₁ ≫ J = pointClass a := by
    rw [show pointClass coherentIso.x₁ = stdSimplex.δ (0 : Fin 2) ≫ j from
      coherentIso.hom.δ_zero_yonedaEquiv_symm.symm, Category.assoc, sq.fac_left,
      k.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let V₀ := (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) I (J ≫ fatBoundaryBaseMap e)).val
  let V := fatConeFamilyProduct E I ≫ V₀
  let W := fst E I ≫ SSet.yonedaEquiv.symm e.edge
  have hV : (fatJoinInr Pt E ▷ I) ≫ V = W := by
    dsimp only [V]
    rw [← Category.assoc, fatConeFamilyProduct_base, Category.assoc]
    exact congrArg (fst E I ≫ ·) (fatOvercategoryHomEquiv _ _ _).property
  have atPoint (w : I _⦋0⦌) (c : B _⦋0⦌) (hc : pointClass w ≫ J = pointClass c) :
      transportEnd (fatJoin Pt E) w ≫ V =
        (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) Pt
          (pointClass c ≫ fatBoundaryBaseMap e)).val := by
    dsimp only [V]
    rw [← Category.assoc, fatConeFamilyProduct_at, ← fatOvercategoryHomEquiv_naturality,
      ← Category.assoc, hc]
  let s₀ := pointClass a₀ ≫ (nativeBaseIso e).hom ≫ hemisphereSourcePoint e 0
  let f₀ := s₀ ≫ thinToFatHemisphereSource e 0
  have hf₀ : f₀ ≫ fatHemisphereSourceEvaluation e 0 = pointClass a₀ ≫ fatBoundaryBaseMap e := by
    dsimp only [f₀, s₀]
    simp only [Category.assoc, hemisphereSource_thinToFat_evaluation]
    rw [reassoc_of% hemisphereSourcePoint_evaluation]
    rfl
  obtain ⟨_, _, s, _, _, _, _, _, _, _, hr, _⟩ := exists_fatHemisphereTransport_atIdentity e e 0
    f₀ a W (by simp [W]) (by simp [W]) V hV (by rw [hf₀]; exact atPoint _ _ h₀) (atPoint _ _ h₁)
  exact ⟨s, hr⟩

set_option maxHeartbeats 2300000 in
/-- The last vertex moves from `a₀` to `a` and the marked restriction
continues from `a` back to `a₀`. The thin point retains its native
pair, and the lifted restriction retains both endpoints. -/
example :
    ∃ (τ : SphereTruncation (overcategoryVertex coherentIso.inv.{1}) 1)
      (P : BoundarySourceProduct e τ)
      (a₀ a : B _⦋0⦌)
      (r : pointRepresentable a ⟶ pointRepresentable a₀)
      (m : pointRepresentable a₀ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (v : Over.mk (pointClass a) ⟶ sourceOver e 0)
      (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e 0)
      (T : pointRepresentable a₀ ⟶ fatHemisphereTargetInSlice e 0)
      (L : E ⟶ (fatHemisphereTargetInSlice e 0).left),
      a₀ ≠ a ∧
      (chartIdentity a ≫ r ≫ m ≫ (sourceRepresentableComparisonData e 0 τ P).val).left ≫
        hemisphereSourceComparison e 0 = v.left ≫ hemisphereSourceComparison e 0 ∧
      Nonempty (HemisphereChartPrism (v ≫ thinToFatSourceInSlice e 0) s) ∧
      L ≫ (fatHemisphereTargetInSlice e 0).hom = SSet.yonedaEquiv.symm (representedEdge r).edge ∧
      stdSimplex.δ 1 ≫ L = (v ≫ thinToFatSourceInSlice e 0 ≫ fatHemisphereRestrictionInSlice e 0).left ∧
      stdSimplex.δ 0 ≫ L = (chartIdentity a₀ ≫ T).left := by
  let τ := constantSphere middle_fillsMonos (overcategoryVertex coherentIso.inv.{1}) 1
  obtain ⟨P⟩ := product_exists (C := middle) product_fillsMonos
    (overcategoryVertex τ.evaluation) (overcategoryVertex e)
  let υ := constantSphere (C := middle) product_fillsMonos (overcategoryVertex e) 0
  let t := overcategoryVertex υ.evaluation
  have hB : fillsMonos B := fillsMonos_overcategory product_fillsMonos (pointClass (overcategoryVertex e))
  obtain ⟨a₀, a, ha⟩ := two_boundary_vertices
  obtain ⟨k⟩ := exists_edge_of_fillsMonos hB a₀ a
  obtain ⟨s, _⟩ := transportedPoint hB k
  obtain ⟨l⟩ := exists_edge_of_fillsMonos hB a a₀
  obtain ⟨r, _⟩ := exists_representedEdge_eq l
  have cat {b c : B _⦋0⦌} (w : pointRepresentable b ⟶ pointRepresentable c) :
      categoricalEquivalences w.left :=
    mapsOfContractible (pointRepresentable_fillsMonos hB b) (pointRepresentable_fillsMonos hB c) _
  obtain ⟨m, v, S, hpair, hS, _, H⟩ :=
    exists_markedProductSource_of_fatPoint e 0 (τ := τ) (P := P) r (cat r) s
  obtain ⟨u₀⟩ := exists_edge_of_fillsMonos hB a t
  obtain ⟨u, _⟩ := exists_representedEdge_eq u₀
  obtain ⟨_, _, T, _, _, _, _⟩ := exists_hemisphereConstantUpperMark e 0 υ r (cat r) u (cat u)
  let t' := (triangleBoundaryProjection σ).app _ t
  have hυ : IsFinal _ t' := final_of_fillsMonos middle_fillsMonos t'
  have hυ' : SimplicialMap.IsHFinal t' := (isTruncatedObject_neg_two_iff_isHFinal t').1
    ((isTruncatedObject_neg_two_iff_isFinal t').2 hυ)
  obtain ⟨term⟩ := hυ'.isTerminal_homotopyCategory
  obtain ⟨ev, _, hev⟩ := exists_nativeFatTargetComparison e 0 υ
  have h := exists_originalRestrictionPrism_of_projectedClass σ 0 v r T υ ev hev
    (term.hom_ext _ _)
  have h' : Nonempty (HemisphereChartPrism
      (chartIdentity a ≫ S ≫ fatHemisphereRestrictionInSlice e 0) (chartIdentity a ≫ r ≫ T)) := by
    simpa only [← Category.assoc, hS] using h
  obtain ⟨L, hL, h₀, h₁⟩ := (exists_markedHemisphereRestriction_iff e 0 r S T).2 h'
  have h₀' : stdSimplex.δ 1 ≫ L =
      (v ≫ thinToFatSourceInSlice e 0 ≫ fatHemisphereRestrictionInSlice e 0).left := by
    simpa only [← Category.assoc, hS] using h₀
  exact ⟨τ, P, a₀, a, r, m, v, s, T, L, ha, hpair, H, hL, h₀', h₁⟩

end

end HigherToposTheory.Examples.OriginalHemisphereMarkedProductPrism
