module

public import HigherToposTheory.Chapter6.ColimitCompletion.Construction
public import HigherToposTheory.Chapter6.AdjunctionUniverseLift

/-!
# Undercategory edges under a change of universe

Clause (3) of HTT Lemma 6.3.4.2 compares the localization `L : P(C) → X` with functors into an
∞-category in a larger universe. This module transports edges of undercategories, and with them
the cone comparison `isInfinityColimit_iff_isIso_projection`, along the degreewise universe lift.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (uliftStdIso uliftJoinStdIso uliftJoinStdIso_inl
  uliftJoinStdIso_naturality uliftJoinIso uliftJoinIso_inr fullyFaithfulSSetULift
  quasicategory_ulift_iff)
open scoped Simplicial CategoryTheory.Prod

universe u v w

local notation "LFJ" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "LFJB" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor
local notation "LFInr" => LeanFormalizations.Quasicategories.simplicialJoinInr

namespace HigherToposTheory.ColimitCompletion

noncomputable section

/-! ### Edges of undercategories as join maps -/

section JoinEdge

variable {K Y : SSet.{u}} [Y.Quasicategory]

/-- The face of `K ⋆ Δ¹` over a vertex of `Δ¹`. -/
abbrev joinFace (K : SSet.{u}) (i : Fin 2) : LFJ K Δ[0] ⟶ LFJ K Δ[1] :=
  (LFJB).map (𝟙 K ×ₘ stdSimplex.δ i)

/-- Let `T : K ⋆ Δ¹ → Y` restrict over the vertex `0` to a colimit diagram. Then `T` restricts
over the vertex `1` to a colimit diagram exactly when its restriction to `Δ¹` is an
equivalence. -/
theorem isColimitDiagram_joinFace_zero_iff (T : LFJ K Δ[1] ⟶ Y)
    (h₀ : IsColimitDiagram (joinFace K 1 ≫ T)) :
    IsColimitDiagram (joinFace K 0 ≫ T) ↔ IsEquivalenceEdge (LFInr K Δ[1] ≫ T) := by
  let p := simplicialJoinInl K Δ[1] ≫ T
  let τ := (simplicialUndercategoryHomEquiv p Δ[1]).symm ⟨T, rfl⟩
  have hτ : (simplicialUndercategoryHomEquiv p Δ[1] τ).val = T :=
    congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryHomEquiv p Δ[1]) ⟨T, rfl⟩)
  let t := Edge.mk' (SSet.yonedaEquiv τ)
  have hv (i : Fin 2) (c : (simplicialUndercategory p) _⦋0⦌)
      (hc : c = SSet.yonedaEquiv (stdSimplex.δ i ≫ τ)) :
      (simplicialUndercategoryVertexEquiv p c).val = joinFace K i ≫ T := by
    rw [simplicialUndercategoryVertexEquiv_apply_val, hc, Equiv.symm_apply_apply,
      simplicialUndercategoryHomEquiv_naturality, hτ]
    rfl
  have h0 : (simplicialUndercategoryVertexEquiv p ((simplicialUndercategory p).δ 1
      (SSet.yonedaEquiv τ))).val = joinFace K 1 ≫ T :=
    hv 1 _ (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  have h1 : (simplicialUndercategoryVertexEquiv p ((simplicialUndercategory p).δ 0
      (SSet.yonedaEquiv τ))).val = joinFace K 0 ≫ T :=
    hv 0 _ (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  have hc₀ : IsInfinityColimit p ((simplicialUndercategory p).δ 1 (SSet.yonedaEquiv τ)) := by
    rw [isInfinityColimit_iff_isColimitDiagram, h0]
    exact h₀
  have h := isInfinityColimit_iff_isIso_projection t hc₀
  rw [isInfinityColimit_iff_isColimitDiagram, h1] at h
  refine h.trans ?_
  have hproj : τ ≫ simplicialUndercategoryProjection p = LFInr K Δ[1] ≫ T := by
    rw [simplicialUndercategoryProjection_homEquiv, hτ]
    rfl
  unfold IsEquivalenceEdge
  refine ⟨fun hi ↦ isIso_homMk_of_edge_eq _ _ ?_ hi, fun hi ↦ isIso_homMk_of_edge_eq _ _ ?_ hi⟩
  · change _ = SSet.yonedaEquiv (LFInr K Δ[1] ≫ T)
    rw [← hproj, SSet.yonedaEquiv_comp]
    rfl
  · change SSet.yonedaEquiv (LFInr K Δ[1] ≫ T) = _
    rw [← hproj, SSet.yonedaEquiv_comp]
    rfl

end JoinEdge

/-! ### Join maps under the universe lift -/

section LiftedJoinEdge

/-- The faces of `K ⋆ Δ¹` commute with the comparison of joins under the universe lift. -/
theorem joinFace_uliftJoinStdIso_inv (K : SSet.{v}) (i : Fin 2) :
    joinFace ((SSet.uliftFunctor.{w, v}).obj K) i ≫ (uliftJoinStdIso.{v, w} K ⦋1⦌).inv =
      (uliftJoinStdIso.{v, w} K ⦋0⦌).inv ≫ (SSet.uliftFunctor.{w, v}).map (joinFace K i) := by
  refine (Iso.comp_inv_eq _).2 ?_
  rw [Category.assoc]
  refine (Iso.eq_inv_comp _).2 ?_
  exact (uliftJoinStdIso_naturality K (SimplexCategory.δ i)).symm

/-- The second factor of a join commutes with the comparison of joins under the universe lift. -/
theorem simplicialJoinInr_uliftJoinStdIso_inv (K : SSet.{v}) (d : SimplexCategory) :
    LFInr ((SSet.uliftFunctor.{w, v}).obj K) (stdSimplex.obj d) ≫
        (uliftJoinStdIso.{v, w} K d).inv =
      (uliftStdIso.{v, w} d).inv ≫
        (SSet.uliftFunctor.{w, v}).map (LFInr K (stdSimplex.obj d)) := by
  refine (Iso.comp_inv_eq _).2 ?_
  rw [Category.assoc]
  refine (Iso.eq_inv_comp _).2 ?_
  change _ = _ ≫ (uliftJoinIso.{v, w} K (stdSimplex.obj d)).hom ≫ _
  rw [← Category.assoc, uliftJoinIso_inr]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality _ _).symm

/-- The lift of an edge `Δ¹ → Z` to the larger universe. -/
abbrev liftEdge {Z : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ Z) :
    (Δ[1] : SSet.{max v w}) ⟶ (SSet.uliftFunctor.{w, v}).obj Z :=
  (uliftStdIso.{v, w} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{w, v}).map f

/-- `isColimitDiagram_joinFace_zero_iff` for the lift of a join map `T : K ⋆ Δ¹ → Z`, followed by
a functor `Φ` defined in the larger universe. -/
theorem isColimitDiagram_liftCone_joinFace_zero_iff {K Z : SSet.{v}} {Y : SSet.{max v w}}
    [Y.Quasicategory] (T : LFJ K Δ[1] ⟶ Z) (Φ : (SSet.uliftFunctor.{w, v}).obj Z ⟶ Y)
    (h₀ : IsColimitDiagram (IndAmbient.liftCone.{v, w} (joinFace K 1 ≫ T) ≫ Φ)) :
    IsColimitDiagram (IndAmbient.liftCone.{v, w} (joinFace K 0 ≫ T) ≫ Φ) ↔
      IsEquivalenceEdge (liftEdge.{v, w} (LFInr K Δ[1] ≫ T) ≫ Φ) := by
  let T' := (uliftJoinStdIso.{v, w} K ⦋1⦌).inv ≫ (SSet.uliftFunctor.{w, v}).map T ≫ Φ
  have hface (i : Fin 2) : joinFace _ i ≫ T' =
      IndAmbient.liftCone.{v, w} (joinFace K i ≫ T) ≫ Φ := by
    simp only [T', IndAmbient.liftCone, ← Category.assoc, joinFace_uliftJoinStdIso_inv]
    rfl
  have hinr : LFInr _ Δ[1] ≫ T' =
      liftEdge.{v, w} (LFInr K Δ[1] ≫ T) ≫ Φ := by
    simp only [T', liftEdge, ← Category.assoc, simplicialJoinInr_uliftJoinStdIso_inv]
    rfl
  have h := isColimitDiagram_joinFace_zero_iff T' ((hface 1).symm ▸ h₀)
  rw [hinr] at h
  exact (Iff.of_eq (congrArg (fun x ↦ IsColimitDiagram x) (hface 0))).symm.trans h

/-- The join map `K ⋆ Δ¹ → Z` of an edge of the undercategory `Z_{p/}`. -/
def undercategoryEdgeJoin {K Z : SSet.{v}} {p : K ⟶ Z} {c₀ c₁ : (simplicialUndercategory p) _⦋0⦌}
    (t : Edge c₀ c₁) : LFJ K Δ[1] ⟶ Z :=
  (simplicialUndercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm t.edge)).val

theorem joinFace_undercategoryEdgeJoin {K Z : SSet.{v}} {p : K ⟶ Z}
    {c₀ c₁ : (simplicialUndercategory p) _⦋0⦌} (t : Edge c₀ c₁) (i : Fin 2) :
    joinFace K i ≫ undercategoryEdgeJoin t =
      (simplicialUndercategoryVertexEquiv p
        ((simplicialUndercategory p).δ i t.edge)).val := by
  have hδ : SSet.yonedaEquiv.symm ((simplicialUndercategory p).δ i t.edge) =
      stdSimplex.δ i ≫ SSet.yonedaEquiv.symm t.edge := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  rw [simplicialUndercategoryVertexEquiv_apply_val, hδ,
    simplicialUndercategoryHomEquiv_naturality]
  rfl

theorem simplicialJoinInr_undercategoryEdgeJoin {K Z : SSet.{v}} {p : K ⟶ Z}
    {c₀ c₁ : (simplicialUndercategory p) _⦋0⦌} (t : Edge c₀ c₁) :
    LFInr K Δ[1] ≫ undercategoryEdgeJoin t =
      SSet.yonedaEquiv.symm (t.map (simplicialUndercategoryProjection p)).edge := by
  have h := simplicialUndercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm t.edge)
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, Edge.map_edge]
  refine (congrArg SSet.yonedaEquiv h).symm.trans ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Let `t : c₀ → c₁` be an edge of `Z_{p/}` and `Φ` a functor out of the lift of `Z`. If `Φ`
carries the lift of the cone `c₀` to a colimit diagram, then it carries the lift of `c₁` to a
colimit diagram exactly when it carries the lift of the projection of `t` to an equivalence. -/
theorem isColimitDiagram_liftCone_undercategoryVertex_iff {K Z : SSet.{v}} {Y : SSet.{max v w}}
    [Y.Quasicategory] {p : K ⟶ Z} {c₀ c₁ : (simplicialUndercategory p) _⦋0⦌} (t : Edge c₀ c₁)
    (Φ : (SSet.uliftFunctor.{w, v}).obj Z ⟶ Y)
    (h₀ : IsColimitDiagram
      (IndAmbient.liftCone.{v, w} (simplicialUndercategoryVertexEquiv p c₀).val ≫ Φ)) :
    IsColimitDiagram
        (IndAmbient.liftCone.{v, w} (simplicialUndercategoryVertexEquiv p c₁).val ≫ Φ) ↔
      IsEquivalenceEdge (liftEdge.{v, w}
        (SSet.yonedaEquiv.symm (t.map (simplicialUndercategoryProjection p)).edge) ≫ Φ) := by
  have h₁ := joinFace_undercategoryEdgeJoin t 1
  have h₀' := joinFace_undercategoryEdgeJoin t 0
  rw [t.src_eq] at h₁
  rw [t.tgt_eq] at h₀'
  rw [← h₀', ← simplicialJoinInr_undercategoryEdgeJoin]
  exact isColimitDiagram_liftCone_joinFace_zero_iff _ Φ (h₁ ▸ h₀)

end LiftedJoinEdge

end

end HigherToposTheory.ColimitCompletion
