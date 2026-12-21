module

public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.UniversalColimits

import HigherToposTheory.Chapter4.InitialObjectDuality

/-!
# Monomorphisms from initial objects

[HTT Lemma 7.3.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=776).
The self-pullback of an edge from a strict initial object has initial apex.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u

private noncomputable def selfPullbackConeFirstLeg {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y)
    (v : (simplicialOvercategory (cospanDiag f)) _⦋0⦌) :
    Edge ((simplicialOvercategoryProjection (cospanDiag f)).app (op ⦋0⦌) v) x := by
  let Q := (simplicialOvercategoryVertexEquiv (cospanDiag f) v).val
  let k : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2] := stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂
  let j := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k)
  let e := simplicialJoinStdIso.{u} 0 0
  let a : (Δ[1] : SSet.{u}) ⟶ X := e.inv ≫ j ≫ Q
  have hδSource : stdSimplex.δ (1 : Fin 2) ≫ e.inv = simplicialJoinInl Δ[0] Δ[0] := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    have hδ : SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ := by
      ext i
      fin_cases i
      rfl
    exact (congrArg SSet.stdSimplex.map hδ).trans
      (simplicialJoinStdIso_inl.{u} 0 0).symm
  have hδTarget : stdSimplex.δ (0 : Fin 2) ≫ e.inv = simplicialJoinInr Δ[0] Δ[0] := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    have hδ : SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ := by
      ext i
      fin_cases i
      rfl
    exact (congrArg SSet.stdSimplex.map hδ).trans
      (simplicialJoinStdIso_inr.{u} 0 0).symm
  refine ⟨SSet.yonedaEquiv a, ?_, ?_⟩
  · change X.δ 1 (SSet.yonedaEquiv a) = _
    dsimp only [a]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc, hδSource]
    dsimp only [j]
    rw [simplicialJoinInl_naturality, Category.id_comp]
    dsimp only [Q]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryProjection_homEquiv,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · change X.δ 0 (SSet.yonedaEquiv a) = _
    dsimp only [a]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc, hδTarget]
    dsimp only [j]
    rw [simplicialJoinInr_naturality, Category.assoc]
    dsimp only [Q, k]
    rw [(simplicialOvercategoryVertexEquiv (cospanDiag f) v).property, Category.assoc,
      horn₂₂_ι₀₂_comp_cospanDiag, f.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]

/-- The projected diagonal of a cone over `x → y ← x` is invertible when
`x` is initial and every vertex admitting an edge to `x` is initial. -/
theorem isIso_selfPullbackDiagonal_of_strictInitialSource
    {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌} (f : Edge x y)
    (hx : LeanFormalizations.Quasicategories.IsInitial X x)
    (hStrict : ∀ {z : X _⦋0⦌}, Edge z x → LeanFormalizations.Quasicategories.IsInitial X z)
    {v : (simplicialOvercategory (cospanDiag f)) _⦋0⦌}
    (a : Edge (selfPullbackVertex f) v) :
    IsIso (SSet.HomotopyCategory.homMk (a.map (simplicialOvercategoryProjection (cospanDiag f)))) := by
  let π := simplicialOvercategoryProjection (cospanDiag f)
  have hSource : LeanFormalizations.Quasicategories.IsInitial X
      (π.app (op ⦋0⦌) (selfPullbackVertex f)) := by
    rw [selfPullbackVertex_projection]
    exact hx
  have hTarget := hStrict (selfPullbackConeFirstLeg f v)
  let hSourceHo := ((SimplicialMap.isHInitial_iff_isInitial _).2 hSource).isInitial_homotopyCategory.some
  let hTargetHo := ((SimplicialMap.isHInitial_iff_isInitial _).2 hTarget).isInitial_homotopyCategory.some
  let e := hSourceHo.uniqueUpToIso hTargetHo
  have he : SSet.HomotopyCategory.homMk (a.map π) = e.hom := hSourceHo.hom_ext _ _
  rw [he]
  infer_instance

/-- A map with strict initial source is monic whenever its self-pullback exists. -/
theorem isMonomorphism_of_strictInitialSource
    {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌} (f : Edge x y)
    (hx : LeanFormalizations.Quasicategories.IsInitial X x)
    (hStrict : ∀ {z : X _⦋0⦌}, Edge z x → LeanFormalizations.Quasicategories.IsInitial X z)
    {v : (simplicialOvercategory (cospanDiag f)) _⦋0⦌} (hv : IsInfinityLimit (cospanDiag f) v) :
    IsMonomorphism f := by
  obtain ⟨a, hSrc, hTgt⟩ := hv.exists_hom (selfPullbackVertex f)
  let eDiag : Edge (selfPullbackVertex f) v := ⟨a, hSrc, hTgt⟩
  exact (isTruncatedMorphism_iff_diagonal le_rfl f hv eDiag).2
    ((isTruncatedMorphism_neg_two_iff_isIso _).2
      (isIso_selfPullbackDiagonal_of_strictInitialSource f hx hStrict eDiag))

/-- HTT Lemma 7.3.2.2. An arrow from an initial object of an ∞-topos is
monic. Only universality of empty colimits and the self-pullback are used. -/
theorem isMonomorphism_of_isInitial_of_universalEmptyColimits
    {X : SSet.{u}} [X.Quasicategory] (hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u}) X)
    {x y : X _⦋0⦌} (f : Edge x y) (hx : LeanFormalizations.Quasicategories.IsInitial X x)
    (hPullback : ∃ v, IsInfinityLimit (cospanDiag f) v) :
    IsMonomorphism f := by
  obtain ⟨v, hv⟩ := hPullback
  refine isMonomorphism_of_strictInitialSource f hx (fun {z} e ↦ ?_) hv
  let q : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  have hSource : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = z := by
    dsimp only [q]
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const,
      e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hTarget : q.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = x := by
    dsimp only [q]
    rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const,
      e.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
  exact hSource ▸ isInitial_of_edge_to_isInitial hUniv q (hTarget.symm ▸ hx)

end HigherToposTheory

end
