module

public import HigherToposTheory.Chapter7.InfinityToposLimits
public import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import all HigherToposTheory.Chapter7.PostnikovTowerExtension
import all HigherToposTheory.Chapter7.PostnikovTowerConvergence
import all HigherToposTheory.Chapter5.PostnikovTowers

/-!
# Postnikov towers are limits: the implication (1) ⇒ (2) in HTT Proposition 7.2.1.10

In the proof of [HTT Proposition 7.2.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738)
(April 9, 2017, printed p. 720) the implication (1) ⇒ (2) of HTT Proposition 5.5.6.26 is deduced
from the implication (2) ⇒ (1). Let `F` be a Postnikov tower in an ∞-topos `X` which is locally of
homotopy dimension `≤ n`. Let `F'` be a limit of the underlying pretower of `F`. By (2) ⇒ (1) the
tower `F'` is a Postnikov tower. The cone `F` maps to the limit cone `F'`, and the comparison
`α : F(∞) ⟶ F'(∞)` satisfies `α ≫ (F'(∞) ⟶ F(k)) ≃ (F(∞) ⟶ F(k))` for all `k`. Both maps to
`F(k)` are `τ≤k`-localizations, hence `(k + 1)`-connective, so `α` is `k`-connective for every
`k` (HTT Proposition 6.5.1.16), i.e. `∞`-connective. Since `X` is locally of finite homotopy
dimension, `α` is an equivalence (HTT Corollary 7.2.1.12), so `F` is a limit cone as well.

The `(k + 1)`-connectivity of `τ≤k`-localization morphisms in an ∞-topos is
`IsInfinityTopos.isNConnective_of_isLocalizationMorphism` (HTT Proposition 6.5.1.12 and Corollary
6.5.1.13). The implication (2) ⇒ (1) of HTT Proposition 5.5.6.26, the first half of the source
proof (criterion (∗) of HTT Remark 5.5.6.27), is reduced to its connectivity statement
`LimitTowerLegsConnective X`: in a limit tower with `(j + 1)`-connective steps `F(j + 1) ⟶ F(j)`
the legs `F(∞) ⟶ F(k)` are `(k + 1)`-connective. That statement remains a hypothesis here.

## Main results

* `towerLeg`: the leg `F(∞) ⟶ F(k)` of a tower.
* `IsLimitTower.exists_comparison`: a cone over the pretower of a limit tower maps to it,
  compatibly with the legs, and the cone is a limit cone if the comparison is an equivalence.
* `IsInfinityTopos.isLimitTower_of_isPostnikovTower`: (1) ⇒ (2) of HTT Proposition 5.5.6.26.
* `IsInfinityTopos.postnikovCriterion_of_forall`: HTT Proposition 5.5.6.26 (1) ⇔ (2) for all towers.
* `IsInfinityTopos.hasConvergentPostnikovTowers_of_forall`: HTT Proposition 7.2.1.10, conditional on
  `hPost`.
* `IsInfinityTopos.isPostnikovTower_of_isLimitTower`: (2) ⇒ (1) of HTT Proposition 5.5.6.26, given
  `LimitTowerLegsConnective X`.
* `IsInfinityTopos.hasConvergentPostnikovTowers_of_limitTowerLegsConnective`: HTT Proposition 7.2.1.10,
  conditional on `LimitTowerLegsConnective X`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.PostnikovTowers (pretowerIndexVertex pretowerIndexIncl_app_vertex
  pretowerIndex pretowerPosetIncl pretowerIndexIncl pretowerIndexEdge_comp_incl_assoc
  IsPostnikovPretower HasConvergentPostnikovTowers)

universe u

namespace HigherToposTheory

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### Edges of `N(ℤ_{≥ 0}^∞)^op` -/

private theorem δ_one_comp_eq_const {S : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ S) :
    stdSimplex.δ 1 ≫ f = SSet.const (f.app (op ⦋0⦌) (iv 0)) := by
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp]

private theorem δ_zero_comp_eq_const {S : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ S) :
    stdSimplex.δ 0 ≫ f = SSet.const (f.app (op ⦋0⦌) (iv 1)) := by
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]

/-- Two edges of `N(ℤ_{≥ 0}^∞)^op` with the same endpoints are equal. -/
private theorem postnikovIndex_edge_ext {f g : (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u}}
    (h₀ : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g) (h₁ : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) :
    f = g := by
  obtain ⟨b, a, hba, rfl⟩ := eq_postnikovIndexEdge f
  obtain ⟨b', a', hba', rfl⟩ := eq_postnikovIndexEdge g
  rw [δ_one_comp_eq_const, δ_one_comp_eq_const] at h₀
  rw [δ_zero_comp_eq_const, δ_zero_comp_eq_const] at h₁
  have ha := congrArg (fun t : (Δ[0] : SSet.{u}) ⟶ postnikovIndex.{u} ↦
    postnikovIndexVertex (SSet.yonedaEquiv t)) h₀
  have hb := congrArg (fun t : (Δ[0] : SSet.{u}) ⟶ postnikovIndex.{u} ↦
    postnikovIndexVertex (SSet.yonedaEquiv t)) h₁
  simp only [SSet.yonedaEquiv_const, postnikovIndexEdge_zero, postnikovIndexEdge_one,
    postnikovIndexVertex_of] at ha hb
  subst ha hb
  rfl

/-! ### Faces of `Δ¹ ⋆ Δ⁰ ≅ Δ²` -/

private theorem δ_two_comp_simplicialJoinStdIso_one_zero_inv :
    stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) := by
  apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl

private theorem δ_zero_comp_simplicialJoinStdIso_one_zero_inv :
    stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  apply (cancel_epi (simplicialJoinStdIso 0 0).hom).1
  rw [Iso.hom_inv_id_assoc]
  have hnat := simplicialJoinStdIso_naturality.{u}
    (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
  have hδ : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (0 : Fin 3) := by
    ext i; fin_cases i <;> rfl
  rw [hδ, CategoryTheory.Functor.map_id] at hnat
  exact hnat.symm

private theorem δ_one_comp_simplicialJoinStdIso_one_zero_inv :
    stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  apply (cancel_epi (simplicialJoinStdIso 0 0).hom).1
  rw [Iso.hom_inv_id_assoc]
  have hnat := simplicialJoinStdIso_naturality.{u}
    (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
  have hδ : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (1 : Fin 3) := by
    ext i; fin_cases i <;> rfl
  rw [hδ, CategoryTheory.Functor.map_id] at hnat
  exact hnat.symm

private theorem δ_one_comp_simplicialJoinStdIso_zero_zero_inv :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
  apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl

private theorem δ_zero_comp_simplicialJoinStdIso_zero_zero_inv :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
  apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl

/-- A `2`-simplex gives a commutative triangle in the homotopy category. -/
private theorem homMk_comp_of_simplex {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X)
    {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (ha : stdSimplex.δ 2 ≫ σ = SSet.yonedaEquiv.symm a.edge)
    (hb : stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm b.edge)
    (hc : stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm c.edge) :
    homMk a ≫ homMk b = homMk c :=
  SSet.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv σ)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ha, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hb, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hc, Equiv.apply_symm_apply]))

/-- Isomorphisms in the homotopy category depend only on the underlying `1`-simplex. -/
private theorem isIso_homMk_congr {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {a : Edge x y}
    {b : Edge x' y'} (h : a.edge = b.edge) (ha : IsIso (homMk a)) : IsIso (homMk b) := by
  obtain rfl : x = x' := by rw [← a.src_eq, h, b.src_eq]
  obtain rfl : y = y' := by rw [← a.tgt_eq, h, b.tgt_eq]
  rwa [← Edge.ext h]

/-! ### Legs of a tower -/

/-- The step `F(j + 1) ⟶ F(j)` of a tower. -/
def towerStep {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) (j : ℕ) :
    Edge (F.app (op ⦋0⦌) (postnikovNatVertex.{u} (j + 1)))
      (F.app (op ⦋0⦌) (postnikovNatVertex.{u} j)) :=
  Edge.mk (SSet.yonedaEquiv (postnikovNatToNatEdge.{u} j.le_succ ≫ F))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_comp_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const, postnikovNatToNatEdge, postnikovIndexEdge_zero]
        rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_comp_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const, postnikovNatToNatEdge, postnikovIndexEdge_one]
        rfl)

theorem yonedaEquiv_symm_towerStep_edge {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) (j : ℕ) :
    SSet.yonedaEquiv.symm (towerStep F j).edge = postnikovNatToNatEdge.{u} j.le_succ ≫ F :=
  Equiv.symm_apply_apply _ _

/-- The leg `F(∞) ⟶ F(k)` of a tower. -/
def towerLeg {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) (k : ℕ) :
    Edge (F.app (op ⦋0⦌) postnikovTopVertex.{u}) (F.app (op ⦋0⦌) (postnikovNatVertex.{u} k)) :=
  Edge.mk (SSet.yonedaEquiv (postnikovTopToNatEdge.{u} k ≫ F))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_comp_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const, postnikovTopToNatEdge, postnikovIndexEdge_zero]
        rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_comp_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const, postnikovTopToNatEdge, postnikovIndexEdge_one]
        rfl)

theorem yonedaEquiv_symm_towerLeg_edge {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) (k : ℕ) :
    SSet.yonedaEquiv.symm (towerLeg F k).edge = postnikovTopToNatEdge.{u} k ≫ F :=
  Equiv.symm_apply_apply _ _

/-- Towers with the same underlying pretower have the same finite stages. -/
theorem towerLeg_target_eq {X : SSet.{u}} {F F' : postnikovIndex.{u} ⟶ X}
    (h : pretowerIndexIncl.{u} ≫ F = pretowerIndexIncl.{u} ≫ F') (k : ℕ) :
    F.app (op ⦋0⦌) (postnikovNatVertex.{u} k) = F'.app (op ⦋0⦌) (postnikovNatVertex.{u} k) := by
  rw [← pretowerIndexIncl_app_vertex]
  exact ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) (pretowerIndexVertex k)

/-- The leg of the tower chart at `k` is the edge `∞ → k`. -/
private theorem towerLeftConeIso_leg (k : ℕ) :
    (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (pretowerIndexVertex.{u} k)) ≫
          towerLeftConeIso.{u}.hom = postnikovTopToNatEdge.{u} k := by
  apply postnikovIndex_edge_ext
  · rw [δ_one_comp_eq_const (postnikovTopToNatEdge.{u} k), postnikovTopToNatEdge,
      postnikovIndexEdge_zero]
    change ((stdSimplex.δ 1 ≫ (simplicialJoinStdIso 0 0).inv) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (pretowerIndexVertex.{u} k))) ≫
        towerLeftConeIso.{u}.hom = _
    rw [δ_one_comp_simplicialJoinStdIso_zero_zero_inv, simplicialJoinInl_naturality,
      Category.id_comp]
    change simplicialLeftConePoint.app pretowerIndex.{u} ≫ towerLeftConeIso.{u}.hom = _
    rw [simplicialLeftConePoint_towerLeftConeIso]
    rfl
  · rw [δ_zero_comp_eq_const (postnikovTopToNatEdge.{u} k), postnikovTopToNatEdge,
      postnikovIndexEdge_one]
    change ((stdSimplex.δ 0 ≫ (simplicialJoinStdIso 0 0).inv) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (pretowerIndexVertex.{u} k))) ≫
        towerLeftConeIso.{u}.hom = _
    rw [δ_zero_comp_simplicialJoinStdIso_zero_zero_inv, simplicialJoinInr_naturality]
    change SSet.const (pretowerIndexVertex.{u} k) ≫
      (simplicialLeftConeDiagram.app pretowerIndex.{u} ≫ towerLeftConeIso.{u}.hom) = _
    rw [simplicialLeftConeDiagram_towerLeftConeIso, SSet.const_comp,
      pretowerIndexIncl_app_vertex]
    rfl

/-! ### Comparison with a limit tower -/

/-- **Comparison with a limit tower.** Let `F'` be a limit tower and let `F` be a tower with the
same underlying pretower. There is a morphism `α : F(∞) ⟶ F'(∞)` compatible with the legs, and if
`α` is an equivalence then `F` is a limit tower too. -/
theorem IsLimitTower.exists_comparison {X : SSet.{u}} [X.Quasicategory]
    {F F' : postnikovIndex.{u} ⟶ X} (hF' : IsLimitTower F')
    (h : pretowerIndexIncl.{u} ≫ F = pretowerIndexIncl.{u} ≫ F') :
    ∃ α : Edge (F.app (op ⦋0⦌) postnikovTopVertex.{u}) (F'.app (op ⦋0⦌) postnikovTopVertex.{u}),
      (∀ k : ℕ, homMk α ≫ homMk (towerLeg F' k) =
        homMk ((towerLeg F k).ofEq rfl (towerLeg_target_eq h k))) ∧
        (IsIso (homMk α) → IsLimitTower F) := by
  let p := pretowerIndexIncl.{u} ≫ F'
  let K := pretowerIndex.{u}
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let π := simplicialOvercategoryProjection p
  have hc : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ towerCone F = p := by
    change simplicialLeftConeDiagram.app K ≫ towerCone F = p
    rw [simplicialLeftConeDiagram_towerCone, h]
  have hc' : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ towerCone F' = p :=
    simplicialLeftConeDiagram_towerCone F'
  let v := (simplicialOvercategoryVertexEquiv p).symm ⟨towerCone F, hc⟩
  let v' := (simplicialOvercategoryVertexEquiv p).symm ⟨towerCone F', hc'⟩
  have hv (w : (simplicialOvercategory p) _⦋0⦌) :
      IsInfinityLimit p w ↔ IsLimitDiagram (simplicialOvercategoryVertexEquiv p w).val :=
    isInfinityLimit_iff_isLimitDiagram p w
  have hv' : IsFinal (simplicialOvercategory p) v' := by
    change IsInfinityLimit p v'
    rw [hv, Equiv.apply_symm_apply]
    exact hF'
  obtain ⟨e₁, he₀, he₁⟩ := LeanFormalizations.Quasicategories.IsFinal.exists_hom hv' v
  let e : Edge v v' := Edge.mk e₁ he₀ he₁
  let E := (simplicialOvercategoryHomEquiv p Δ[1] (SSet.yonedaEquiv.symm e.edge)).val
  have hK (i : Fin 2) (w : (simplicialOvercategory p) _⦋0⦌)
      (hw : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm w) :
      simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) ≫ E =
        (simplicialOvercategoryVertexEquiv p w).val := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← hw,
      simplicialOvercategoryHomEquiv_naturality]
  have hE₀ : simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ E = towerCone F :=
    (hK 1 v e.δ_one_yonedaEquiv_symm).trans (by rw [Equiv.apply_symm_apply])
  have hE₁ : simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ 𝟙 K) ≫ E = towerCone F' :=
    (hK 0 v' e.δ_zero_yonedaEquiv_symm).trans (by rw [Equiv.apply_symm_apply])
  -- The cone points.
  have hπ (w : (simplicialOvercategory p) _⦋0⦌) :
      π.app (op ⦋0⦌) w = SSet.yonedaEquiv
        (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ (simplicialOvercategoryVertexEquiv p w).val) := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryProjection_homEquiv,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hapex (G : postnikovIndex.{u} ⟶ X) :
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ towerCone G) =
        G.app (op ⦋0⦌) postnikovTopVertex.{u} := by
    change SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ towerCone G) = _
    rw [simplicialLeftConePoint_towerCone, SSet.yonedaEquiv_const]
  have hπv : π.app (op ⦋0⦌) v = F.app (op ⦋0⦌) postnikovTopVertex.{u} := by
    rw [hπ, Equiv.apply_symm_apply, hapex]
  have hπv' : π.app (op ⦋0⦌) v' = F'.app (op ⦋0⦌) postnikovTopVertex.{u} := by
    rw [hπ, Equiv.apply_symm_apply, hapex]
  let α := (e.map π).ofEq hπv hπv'
  have hα : SSet.yonedaEquiv.symm α.edge = simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ E := by
    change SSet.yonedaEquiv.symm (π.app _ e.edge) = _
    rw [← simplicialOvercategoryProjection_homEquiv, ← SSet.yonedaEquiv_symm_comp]
  refine ⟨α, fun k ↦ ?_, fun hiso ↦ ?_⟩
  · -- The triangle at the vertex `k`.
    let i : (Δ[0] : SSet.{u}) ⟶ K := SSet.const (pretowerIndexVertex.{u} k)
    let σ : (Δ[2] : SSet.{u}) ⟶ X := (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ i) ≫ E
    have hswap (j : Fin 2) :
        simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ i) =
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 K) := by
      simp only [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
    have hleg := towerLeftConeIso_leg.{u} k
    refine homMk_comp_of_simplex σ ?_ ?_ ?_
    · rw [hα]
      dsimp only [σ]
      rw [← Category.assoc, δ_two_comp_simplicialJoinStdIso_one_zero_inv, ← Category.assoc,
        simplicialJoinInl_naturality, Category.id_comp]
    · rw [yonedaEquiv_symm_towerLeg_edge]
      dsimp only [σ]
      rw [← Category.assoc, δ_zero_comp_simplicialJoinStdIso_one_zero_inv, Category.assoc,
        reassoc_of% (hswap 0), hE₁]
      have := congrArg (· ≫ F') hleg
      simp only [Category.assoc] at this
      exact this
    · change _ = SSet.yonedaEquiv.symm (towerLeg F k).edge
      rw [yonedaEquiv_symm_towerLeg_edge]
      dsimp only [σ]
      rw [← Category.assoc, δ_one_comp_simplicialJoinStdIso_one_zero_inv, Category.assoc,
        reassoc_of% (hswap 1), hE₀]
      have := congrArg (· ≫ F) hleg
      simp only [Category.assoc] at this
      exact this
  · -- If `α` is an equivalence then so is `e`, and `v` is final.
    have he : IsIso (homMk e) := isIso_homMk_of_isRightFibration π
      (isRightFibration_simplicialOvercategoryProjection p) e
      (isIso_homMk_congr (a := α) rfl hiso)
    have hfin : IsFinal (simplicialOvercategory p) v :=
      (SimplicialMap.isHFinal_iff_isFinal v).1
        ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (homMk e))).2
          ((SimplicialMap.isHFinal_iff_isFinal v').2 hv'))
    have h' := (hv v).1 hfin
    rwa [Equiv.apply_symm_apply] at h'

/-! ### HTT Proposition 7.2.1.10, the implication (1) ⇒ (2) -/

/-- In an ∞-topos, a `τ≤k`-localization morphism is `(k + 1)`-connective (HTT Proposition
6.5.1.12), stated with a natural number `k`. -/
theorem IsInfinityTopos.isNConnective_succ_of_isLocalizationMorphism {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (k : ℕ) {x y : X _⦋0⦌} {e : Edge x y}
    (he : IsLocalizationMorphism (truncatedObjectProperty (k : ℤ) X)
      (SSet.yonedaEquiv.symm e.edge)) :
    IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) e := by
  have h := hX.isNConnective_of_isLocalizationMorphism (n := (k : ℤ)) (by omega) he
  rwa [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
    connectivityDegreeOfInt_natCast] at h

/-- **HTT Proposition 7.2.1.10, (1) ⇒ (2) of HTT Proposition 5.5.6.26.** Let `X` be an ∞-topos
which is locally of homotopy dimension `≤ n`. Suppose that limit towers in `X` with Postnikov
pretowers are Postnikov towers (`hPost`, the implication (2) ⇒ (1)). Then every Postnikov tower in
`X` is a limit tower. -/
theorem IsInfinityTopos.isLimitTower_of_isPostnikovTower {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n)
    (hPost : ∀ F : postnikovIndex.{u + 1} ⟶ X, IsLimitTower F →
      IsPostnikovPretower (pretowerIndexIncl.{u + 1} ≫ F) → IsPostnikovTower F)
    {F : postnikovIndex.{u + 1} ⟶ X} (hF : IsPostnikovTower F) : IsLimitTower F := by
  have hC := hX.connectivityAmbient
  let := hC.quasicategory
  obtain ⟨c, hcG, hc⟩ := hX.exists_isLimitDiagram_pretower (pretowerIndexIncl.{u + 1} ≫ F)
  let F' : postnikovIndex.{u + 1} ⟶ X := towerLeftConeIso.{u + 1}.inv ≫ c
  have hcF' : towerCone F' = c := towerLeftConeIso.{u + 1}.hom_inv_id_assoc c
  have hiF : pretowerIndexIncl.{u + 1} ≫ F = pretowerIndexIncl.{u + 1} ≫ F' := by
    rw [← simplicialLeftConeDiagram_towerCone F', hcF', hcG]
  have hF'lim : IsLimitTower F' := by
    change IsLimitDiagram (towerCone F')
    rw [hcF']
    exact hc
  have hF' : IsPostnikovTower F' := hPost F' hF'lim (by
    rw [← hiF]
    exact PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict hF)
  obtain ⟨α, hα, hlim⟩ := IsLimitTower.exists_comparison hF'lim hiF
  refine hlim (IsLocallyOfHomotopyDimensionLE.isIso_homMk_of_isNConnective_top hX hn
    (isNConnective_top_iff.2 fun k ↦ ?_))
  have hg := hX.isNConnective_succ_of_isLocalizationMorphism k (e := towerLeg F' k) (by
    rw [yonedaEquiv_symm_towerLeg_edge]
    exact hF' k)
  have hh := hX.isNConnective_succ_of_isLocalizationMorphism k
    (e := (towerLeg F k).ofEq rfl (towerLeg_target_eq hiF k)) (by
    change IsLocalizationMorphism _ (SSet.yonedaEquiv.symm (towerLeg F k).edge)
    rw [yonedaEquiv_symm_towerLeg_edge]
    exact hF k)
  exact hC.isNConnective_of_comp_of_succ (hα k) hg
    (hh.mono (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 k.le_succ)))

/-- **HTT Proposition 5.5.6.26 (1) ⇔ (2) in an ∞-topos**, under the hypotheses of
`IsInfinityTopos.isLimitTower_of_isPostnikovTower`. -/
theorem IsInfinityTopos.postnikovCriterion_of_forall {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n)
    (hPost : ∀ F : postnikovIndex.{u + 1} ⟶ X, IsLimitTower F →
      IsPostnikovPretower (pretowerIndexIncl.{u + 1} ≫ F) → IsPostnikovTower F) :
    PostnikovCriterion X := fun F ↦
  let := hX.connectivityAmbient.quasicategory
  ⟨fun hF ↦ ⟨hX.isLimitTower_of_isPostnikovTower hn hPost hF, PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict hF⟩,
    fun h ↦ hPost F h.1 h.2⟩

/-- **HTT Proposition 7.2.1.10, conditional form.** Let `X` be an ∞-topos which is locally of
homotopy dimension `≤ n`. If the implication (2) ⇒ (1) of HTT Proposition 5.5.6.26 holds for
towers in `X`, then Postnikov towers in `X` are convergent. -/
theorem IsInfinityTopos.hasConvergentPostnikovTowers_of_forall {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n)
    (hPost : ∀ F : postnikovIndex.{u + 1} ⟶ X, IsLimitTower F →
      IsPostnikovPretower (pretowerIndexIncl.{u + 1} ≫ F) → IsPostnikovTower F) :
    letI := hX.connectivityAmbient.quasicategory
    HasConvergentPostnikovTowers X :=
  hX.hasConvergentPostnikovTowers_of_postnikovCriterion (hX.postnikovCriterion_of_forall hn hPost)

/-! ### The implication (2) ⇒ (1), reduced to the connectivity of the legs -/

/-- The connectivity statement which the source proves in the first half of the proof of HTT
Proposition 7.2.1.10, by criterion (∗) of HTT Remark 5.5.6.27: in a limit tower `F` whose steps
`F(j + 1) ⟶ F(j)` are `(j + 1)`-connective, every leg `F(∞) ⟶ F(k)` is `(k + 1)`-connective. -/
@[expose]
def LimitTowerLegsConnective (X : SSet.{u}) : Prop :=
  ∀ F : postnikovIndex.{u} ⟶ X, IsLimitTower F →
    (∀ j : ℕ, IsNConnective (((j + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (towerStep F j)) →
    ∀ k : ℕ, IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (towerLeg F k)

/-- **The implication (2) ⇒ (1) of HTT Proposition 5.5.6.26 in an ∞-topos**, given the
connectivity of the legs of limit towers. The steps of a Postnikov pretower are truncation
morphisms, hence connective (HTT Proposition 6.5.1.12). A `(k + 1)`-connective leg
`F(∞) ⟶ F(k)` with `k`-truncated target is a `τ≤k`-localization (HTT Proposition 6.5.1.12 and
Corollary 6.5.1.14 via `ConnectivityAmbient.isIso_nativePrecomposition`). -/
theorem IsInfinityTopos.isPostnikovTower_of_isLimitTower {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (hLeg : LimitTowerLegsConnective X)
    {F : postnikovIndex.{u + 1} ⟶ X} (hF : IsLimitTower F)
    (hP : IsPostnikovPretower (pretowerIndexIncl.{u + 1} ≫ F)) : IsPostnikovTower F := by
  have hC := hX.connectivityAmbient
  let := hC.quasicategory
  have hstep (j : ℕ) : IsLocalizationMorphism (truncatedObjectProperty (j : ℤ) X)
      (SSet.yonedaEquiv.symm (towerStep F j).edge) := by
    rw [yonedaEquiv_symm_towerStep_edge, ← pretowerIndexEdge_comp_incl_assoc]
    exact hP j
  intro k
  have hleg := hLeg F hF (fun j ↦ hX.isNConnective_succ_of_isLocalizationMorphism j (hstep j)) k
  have ht := ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).1 (hstep k)).1
  rw [← yonedaEquiv_symm_towerLeg_edge]
  refine (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2
    ⟨ht, fun z hz ↦ hC.isIso_nativePrecomposition (n := (k : ℤ)) _ ?_ hz⟩
  rwa [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, connectivityDegreeOfInt_natCast]

/-- **HTT Proposition 7.2.1.10, reduced to the connectivity of the legs of limit towers.** Let `X`
be an ∞-topos which is locally of homotopy dimension `≤ n`. If the legs of limit towers with
connective steps are connective (`LimitTowerLegsConnective X`), then Postnikov towers in `X` are
convergent. -/
theorem IsInfinityTopos.hasConvergentPostnikovTowers_of_limitTowerLegsConnective {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n) (hLeg : LimitTowerLegsConnective X) :
    letI := hX.connectivityAmbient.quasicategory
    HasConvergentPostnikovTowers X :=
  hX.hasConvergentPostnikovTowers_of_forall hn fun _ hF hP ↦ hX.isPostnikovTower_of_isLimitTower hLeg hF hP

end

end HigherToposTheory
