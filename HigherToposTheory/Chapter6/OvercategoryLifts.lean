module

public import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter5.ArrowLimits
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Lifting a functor to an overcategory of its target

Let `F : S ⟶ D` be a functor, let `t` be a final object of `S` and let `e : F t ⟶ y` be a morphism.
Then `F` lifts to a functor `S ⟶ D_{/y}` whose value at `s` is the composite `F s ⟶ F t ⟶ y`
(`exists_lift_simplicialOvercategory`). It is the composite of a section of `S_{/t} ⟶ S` with the
functors `S_{/t} ⟶ D_{/F t} ⟶ D_{/y}`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {S D : SSet.{u}}

/-- The structure morphism `d ⟶ y` of an object of `D_{/y}`. -/
@[expose] def overStructureEdge {y : D _⦋0⦌}
    (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌) :
    Edge ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) v) y :=
  Edge.mk (SSet.yonedaEquiv (overVertexEdge y v))
    ((SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) (overVertexEdge y v)).trans
      ((congrArg SSet.yonedaEquiv (edgeVertex_δ_one (overVertexEdge y v))).trans
        ((SSet.yonedaEquiv_const _).trans (overVertexEdge_source y v))))
    ((SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) (overVertexEdge y v)).trans
      ((congrArg SSet.yonedaEquiv (edgeVertex_δ_zero (overVertexEdge y v))).trans
        ((SSet.yonedaEquiv_const _).trans (overVertexEdge_target y v))))

private theorem δ_zero_joinStdIso :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv = simplicialJoinInr _ _ := by
  apply (cancel_mono (simplicialJoinStdIso 0 1).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
  exact congrArg (stdSimplex.{u}.map) (by decide)

private theorem δ_succ_joinStdIso (i : Fin 2) :
    stdSimplex.δ.{u} i.succ ≫ (simplicialJoinStdIso 0 1).inv = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ i) := by
  have h : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ i.succ := by fin_cases i <;> decide
  have hn := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [h, CategoryTheory.Functor.map_id] at hn
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact hn.symm

private theorem overVertexEdge_restrict {e : (Δ[1] : SSet.{u}) ⟶ D} (i : Fin 2) {y : D _⦋0⦌}
    (h : stdSimplex.δ i ≫ e = SSet.const y) (z : (simplicialOvercategory e) _⦋0⦌) :
    overVertexEdge y ((simplicialOvercategoryRestrict (stdSimplex.δ i) h).app (op ⦋0⦌) z) =
      stdSimplex.δ i.succ ≫ (simplicialJoinStdIso 0 1).inv ≫
        (simplicialOvercategoryVertexEquiv e z).val := by
  rw [← Category.assoc, δ_succ_joinStdIso, overVertexEdge,
    simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, Category.assoc]

/-- An object of `D_{/e}` for a morphism `e : x ⟶ y` is a 2-simplex: the structure morphism to `y`
is the composite of the structure morphism to `x` with `e`. -/
private theorem homMk_overVertexEdge_restrict {x y : D _⦋0⦌} (e : Edge x y)
    (h₁ : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const x)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const y)
    (z : (simplicialOvercategory (SSet.yonedaEquiv.symm e.edge)) _⦋0⦌) {d : D _⦋0⦌}
    (a : Edge d x) (c : Edge d y)
    (ha : a.edge = SSet.yonedaEquiv (overVertexEdge x
      ((simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) h₁).app (op ⦋0⦌) z)))
    (hc : c.edge = SSet.yonedaEquiv (overVertexEdge y
      ((simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) h₀).app (op ⦋0⦌) z))) :
    homMk a ≫ homMk e = homMk c := by
  let τ := (simplicialJoinStdIso 0 1).inv ≫
    (simplicialOvercategoryVertexEquiv (SSet.yonedaEquiv.symm e.edge) z).val
  refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv τ) ?_ ?_ ?_)
  · refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ?_
    rw [ha, overVertexEdge_restrict]
    rfl
  · refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ?_
    dsimp only [τ]
    rw [← Category.assoc, δ_zero_joinStdIso]
    exact (congrArg SSet.yonedaEquiv
      (simplicialOvercategoryVertexEquiv _ z).property).trans (Equiv.apply_symm_apply _ _)
  · refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ?_
    rw [hc, overVertexEdge_restrict]
    rfl

private theorem overVertexEdge_change (F : S ⟶ D) {t : S _⦋0⦌}
    (h : 𝟙 _ ≫ (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S) ≫ F = SSet.const (F.app (op ⦋0⦌) t))
    (z : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌) :
    overVertexEdge (F.app (op ⦋0⦌) t)
        ((simplicialOvercategoryChange (SSet.const t) (𝟙 _) F h).app (op ⦋0⦌) z) =
      overVertexEdge t z ≫ F := by
  rw [overVertexEdge, overVertexEdge, simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.assoc]

/-- **Lifting to an overcategory.** Let `F : S ⟶ D` be a functor, `t` a final object of `S` and
`e : F t ⟶ y` a morphism of `D`. Then `F` lifts along the projection `D_{/y} ⟶ D` to a functor which
sends `s` to the composite of `F` of a morphism `s ⟶ t` with `e`. -/
theorem exists_lift_simplicialOvercategory [S.Quasicategory] [D.Quasicategory] (F : S ⟶ D)
    {t : S _⦋0⦌} (ht : IsFinal S t) {y : D _⦋0⦌} (e : Edge (F.app (op ⦋0⦌) t) y) :
    ∃ G : S ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D),
      G ≫ simplicialOvercategoryProjection (SSet.const y) = F ∧
        ∀ s : S _⦋0⦌, ∃ (a : Edge s t) (c : Edge (F.app (op ⦋0⦌) s) y),
          c.edge = (overStructureEdge (G.app (op ⦋0⦌) s)).edge ∧
            homMk (a.map F) ≫ homMk e = homMk c := by
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht)
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.const (F.app (op ⦋0⦌) t) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
    exact SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const y := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
    exact SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])
  have hc : (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S) ≫ F = SSet.const (F.app (op ⦋0⦌) t) :=
    SSet.const_comp _ _
  let P : simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S) ⟶
      simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) t) : (Δ[0] : SSet.{u}) ⟶ D) :=
    simplicialOvercategoryChange (SSet.const t) (𝟙 _) F (by rw [Category.id_comp, hc])
  obtain ⟨ρ, hρ⟩ := exists_section_of_trivialKanFibrations
    (Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (stdSimplex.δ (1 : Fin 2)) leftAnodyneExtensions_initialEndpoint h₁)
  let R := simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) h₀
  have hP : P ≫ simplicialOvercategoryProjection _ = simplicialOvercategoryProjection _ ≫ F :=
    simplicialOvercategoryChange_projection _ _ _ _
  have hρ' : ρ ≫ simplicialOvercategoryProjection _ = simplicialOvercategoryProjection _ := by
    rw [← simplicialOvercategoryRestrict_projection (stdSimplex.δ (1 : Fin 2)) h₁,
      ← Category.assoc, hρ, Category.id_comp]
  have hG : (σ ≫ P ≫ ρ ≫ R) ≫ simplicialOvercategoryProjection _ = F := by
    rw [Category.assoc, Category.assoc, Category.assoc,
      simplicialOvercategoryRestrict_projection, hρ', hP, ← Category.assoc, hσ, Category.id_comp]
  refine ⟨σ ≫ P ≫ ρ ≫ R, hG, fun s ↦ ?_⟩
  let z := (σ ≫ P ≫ ρ).app (op ⦋0⦌) s
  have hz : (simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) h₁).app (op ⦋0⦌) z =
      P.app (op ⦋0⦌) (σ.app (op ⦋0⦌) s) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (show (σ ≫ P ≫ ρ) ≫
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) h₁ = σ ≫ P by
        rw [Category.assoc, Category.assoc, hρ, Category.comp_id]) (op ⦋0⦌)) s
  let a : Edge s t := (overStructureEdge (σ.app (op ⦋0⦌) s)).ofEq
    (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌)) s) rfl
  let c : Edge (F.app (op ⦋0⦌) s) y := (overStructureEdge ((σ ≫ P ≫ ρ ≫ R).app (op ⦋0⦌) s)).ofEq
    (ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋0⦌)) s) rfl
  refine ⟨a, c, rfl, homMk_overVertexEdge_restrict e h₁ h₀ z (a.map F) c ?_ rfl⟩
  rw [hz, overVertexEdge_change, SSet.yonedaEquiv_comp]
  rfl

end

end HigherToposTheory
