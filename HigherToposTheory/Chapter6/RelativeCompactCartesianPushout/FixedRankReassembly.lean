module

import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import HigherToposTheory.Chapter4.InfinityColimitComparison

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal Simplicial

universe u v w

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

open DiagramDecomposition

private theorem small_subcomplex_indices (J : SSet.{u}) [hJ : FunctorToTypes.Small.{w} J] (τ : Cardinal.{v}) :
    Small.{w} (SmallSubcomplex J τ) := by
  let : ∀ n : ℕ, Small.{w} (J _⦋n⦌) := fun n ↦ hJ (op ⦋n⦌)
  let code (A : SmallSubcomplex J τ) : Set (Σ n : ℕ, J _⦋n⦌) :=
    { x | x.2 ∈ A.val.obj (op ⦋x.1⦌) }
  apply small_of_injective.{w} (f := code)
  intro a b h
  apply Subtype.ext
  ext ⟨⟨n⟩⟩ x
  change (⟨n, x⟩ : Σ n : ℕ, J _⦋n⦌) ∈ code a ↔ (⟨n, x⟩ : Σ n : ℕ, J _⦋n⦌) ∈ code b
  rw [h]

private theorem small_nerve_rankIndex (J : SSet.{u}) [FunctorToTypes.Small.{w} J] (τ : Cardinal.{v}) :
    FunctorToTypes.Small.{w} (nerve (SmallSubcomplex J τ)) := by
  let : Small.{w} (SmallSubcomplex J τ) := small_subcomplex_indices J τ
  rintro ⟨n⟩
  induction n using SimplexCategory.rec with
  | _ n =>
    change Small.{w} (ComposableArrows (SmallSubcomplex J τ) n)
    apply small_of_injective.{w} (f := fun (x : ComposableArrows (SmallSubcomplex J τ) n)
      (i : Fin (n + 1)) ↦ x.obj i)
    intro x y h
    exact ComposableArrows.ext (fun i ↦ congrFun h i) (by subsingleton)

private abbrev CompactSmallColimitsClosed (C : SSet.{u}) (τ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (_hK : LeanFormalizations.Quasicategories.IsKappaSmall K τ)
    (c : simplicialRightCone K ⟶ C), IsColimitDiagram c →
    (∀ k : K _⦋0⦌, IsKappaCompactObject.{u,v,w} τ
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
    IsKappaCompactObject.{u,v,w} τ (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))

private theorem underVertex_projection {J C : SSet.{u}} {d : J ⟶ C}
    (x : (simplicialUndercategory d) _⦋0⦌) :
    (simplicialUndercategoryProjection d).app (op ⦋0⦌) x =
      SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ (simplicialUndercategoryVertexEquiv d x).val) := by
  have h := simplicialUndercategoryProjection_homEquiv d (SSet.yonedaEquiv.symm x)
  rw [← simplicialUndercategoryVertexEquiv_apply_val] at h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
  exact h'

set_option backward.isDefEq.respectTransparency false in
/-- Reassemble the given small colimit using its actual poset of rank-bounded
subcomplexes. Each small piece may be arbitrary, and their colimits combine
at the original apex without a sharp cardinal hypothesis. -/
private theorem exists_fixedRank_presentation
    {J C : SSet.{u}} [C.Quasicategory] [FunctorToTypes.Small.{w} J]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w,u} C) {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (V : C _⦋0⦌ → Prop)
    (hClose : ∀ {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
      (_hK : LeanFormalizations.Quasicategories.IsKappaSmall K τ)
      (c : simplicialRightCone K ⟶ C), IsColimitDiagram c →
      (∀ k : K _⦋0⦌, V ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
      V (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)))
    (c : simplicialRightCone J ⟶ C) (hc : IsColimitDiagram c)
    (hJ : ∀ j : J _⦋0⦌, V ((simplicialRightConeDiagram.app J ≫ c).app (op ⦋0⦌) j)) :
    ∃ (K : SSet.{u}) (_ : FunctorToTypes.Small.{w} K) (d : simplicialRightCone K ⟶ C),
      IsKappaFiltered K τ ∧ IsColimitDiagram d ∧
      simplicialRightConePoint.app K ≫ d = simplicialRightConePoint.app J ≫ c ∧
      ∀ k : K _⦋0⦌, V ((simplicialRightConeDiagram.app K ≫ d).app (op ⦋0⦌) k) := by
  let p := simplicialRightConeDiagram.app J ≫ c
  let F := subcomplexDiagram (smallSubcomplexFamily J τ)
  have smallStage (A : SmallSubcomplex J τ) : FunctorToTypes.Small.{w} (F.obj A).left := by
    intro n
    change Small.{w} (A.val.obj n)
    exact small_of_injective (f := fun x : A.val.obj n ↦ (x.val : J.obj n)) Subtype.val_injective
  have ex (A : SmallSubcomplex J τ) : ∃ b : simplicialRightCone (F.obj A).left ⟶ C,
      simplicialRightConeDiagram.app (F.obj A).left ≫ b = (F.obj A).hom ≫ p ∧ IsColimitDiagram b := by
    let : FunctorToTypes.Small.{w} (F.obj A).left := smallStage A
    exact hC ((F.obj A).hom ≫ p)
  choose b hb hbc using ex
  obtain ⟨r, hr, hStage⟩ := exists_decomposition_extension F p b hb hbc
  let K := nerve (SmallSubcomplex J τ)
  let s : K ⟶ C := nerveInclusion F ≫ r
  have hF : IsKappaFiltered K τ := SmallSubcomplex.isKappaFiltered_nerve hτ
  have hK : FunctorToTypes.Small.{w} K := small_nerve_rankIndex J τ
  have hStageColim (A : SmallSubcomplex J τ) : IsColimitDiagram (coneMap F A ≫ r) :=
    (hStage A).symm ▸ hbc A
  let x := SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c)
  let t := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have ht : (simplicialUndercategoryVertexEquiv p t).val = c := by
    dsimp only [t]
    rw [Equiv.apply_symm_apply]
  have htColim : IsInfinityColimit p t :=
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (ht.symm ▸ hc)
  have htTip : (simplicialUndercategoryProjection p).app (op ⦋0⦌) t = x := by
    rw [underVertex_projection, ht]
    rfl
  obtain ⟨hnd, hd⟩ := smallSubcomplexFamily_simplexLiftConditions J hτ
  obtain ⟨z, hzTip, hz⟩ := (exists_colimit_at_iff_of_simplexLiftConditions F p r hr hStageColim hnd hd x).1
    ⟨t, htTip, (isInfinityColimit_iff_isHInitial _ _).1 htColim⟩
  let D := (simplicialUndercategoryVertexEquiv s z).val
  have hBase : simplicialRightConeDiagram.app K ≫ D = s :=
    (simplicialUndercategoryVertexEquiv s z).property
  have hD : IsColimitDiagram D := (isInfinityColimit_iff_isColimitDiagram _ _).1
    ((isInfinityColimit_iff_isHInitial _ _).2 hz)
  refine ⟨K, hK, D, hF, hD, SSet.yonedaEquiv.injective ?_, ?_⟩
  · exact (underVertex_projection z).symm.trans hzTip
  · intro k
    let A : SmallSubcomplex J τ := nerveEquiv k
    have hk : k = ComposableArrows.mk₀ A := by
      change k = nerveEquiv.symm A
      exact (Equiv.symm_apply_apply _ _).symm
    have hV : s.app (op ⦋0⦌) k =
        SSet.yonedaEquiv (simplicialRightConePoint.app (F.obj A).left ≫ b A) := by
      change (nerveInclusion F ≫ r).app (op ⦋0⦌) k = _
      rw [hk]
      change r.app (op ⦋0⦌) (vertex F A) = _
      rw [← hStage A, ← Category.assoc, SSet.yonedaEquiv_comp]
      change r.app (op ⦋0⦌) (vertex F A) = r.app (op ⦋0⦌)
        ((coneMap F A).app _ (simplicialRightConeVertex (F.obj A).left))
      rw [coneMap_vertex]
    rw [hBase]
    change V (s.app (op ⦋0⦌) k)
    rw [hV]
    let : FunctorToTypes.Small.{w} (F.obj A).left := smallStage A
    refine @hClose (F.obj A).left (smallStage A) A.property (b A) (hbc A) (fun j ↦ ?_)
    rw [hb A]
    exact hJ ((F.obj A).hom.app (op ⦋0⦌) j)

end
end HigherToposTheory.RelativeCompactCartesianPushout
