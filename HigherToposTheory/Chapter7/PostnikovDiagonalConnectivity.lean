module

public import HigherToposTheory.Chapter7.PostnikovDiagonalTower
public import HigherToposTheory.Chapter6.LeftExactDetection
public import HigherToposTheory.Chapter7.InfinityToposLimits
import all HigherToposTheory.Chapter7.PostnikovDiagonalTower
import all HigherToposTheory.Chapter6.SelfProductSquares
import all HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# Connectivity along the diagonal tower

In the proof of [HTT Proposition 7.2.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=738)
(April 9, 2017, printed p. 720) the case `m > 0` uses HTT Proposition 6.5.1.18: the leg
`F(∞) ⟶ F(0)` is `(m + 1)`-connective if and only if it is an effective epimorphism and its diagonal
`F(∞) ⟶ F(∞) ×_{F(0)} F(∞)` is `m`-connective. The diagonal is equivalent to the base leg of the
diagonal tower (`IsLimitTower.exists_diagonalTower_leg`).

This file turns the morphism of cones `κ` of `IsLimitTower.exists_diagonalTower_leg`, from the
constant cone at `F(∞)` to a pullback cone over `F(∞) ⟶ F(0) ⟵ F(∞)`, into a pullback square with
both sides the leg `F(∞) ⟶ F(0)` and a section of its first projection, so that the pullback square
form of HTT Proposition 6.5.1.18 (`ConnectivityAmbient.isNConnective_succ_iff_of_isPullbackSquare`)
applies.

## Main results

* `isNConnective_succ_iff_of_diagonalCone`: the diagonal criterion for the leg `F(∞) ⟶ F(0)`,
  with the diagonal given by a morphism of cones as in `IsLimitTower.exists_diagonalTower_leg`.
* `IsLimitTower.exists_diagonalTower_isNConnective_succ_iff`: in a limit tower `F` there is a
  limit tower `G` (the diagonal tower) such that `F(∞) ⟶ F(0)` is `(m + 1)`-connective if and only
  if it is an effective epimorphism and `G(∞) ⟶ G(0)` is `m`-connective.
* `limitTowerBaseConnective_succ`, `forall_limitTowerBaseConnective`: the induction on `m` of the
  source proof, relative to the connectivity of the steps `G(j + 1) ⟶ G(j)` of diagonal towers
  (`DiagonalTowerStepsConnective`, the observation of the source that these steps are base changes
  of the diagonals of the steps of `F`).
* `IsInfinityTopos.hasConvergentPostnikovTowers_of_covers`: HTT Proposition 7.2.1.10, relative to covers
  with lifts along `n`-connective morphisms and to `DiagonalTowerStepsConnective`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_whiskerLeft lift_whiskerRight comp_lift)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod
open HigherToposTheory.PostnikovTowers (HasConvergentPostnikovTowers)

universe u

namespace HigherToposTheory

open KSheafLocality

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-- The vertex `0` of `Λ²₂`. -/
private def horn22VertexZero : (Λ[2, 2] : SSet.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)

/-- The vertex `1` of `Λ²₂`. -/
private def horn22VertexOne : (Λ[2, 2] : SSet.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)

private theorem const_horn22VertexZero :
    (SSet.const horn22VertexZero.{u} : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2]) = stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ := by
  rw [← SSet.yonedaEquiv_symm_zero, horn22VertexZero, Equiv.symm_apply_apply]

private theorem const_horn22VertexOne :
    (SSet.const horn22VertexOne.{u} : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2]) = stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂ := by
  rw [← SSet.yonedaEquiv_symm_zero, horn22VertexOne, Equiv.symm_apply_apply]

@[reassoc]
private theorem inr_horn22LeftConeIsoSquare :
    simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ horn22LeftConeIsoSquare.hom =
      productSquareCospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  rw [horn22LeftConeIsoSquare_hom_eq]
  exact (Category.assoc _ _ _).symm

/-- Maps `Δ¹ ⟶ Δ¹` agree if they agree on both vertices. -/
private theorem stdSimplexOne_edge_ext {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1]}
    (h₁ : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ 1 ≫ g)
    (h₀ : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ 0 ≫ g) : f = g :=
  MarkedSSet.stdSimplex_edge_ext (by
      have e := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv k 0) h₁
      simp only [stdSimplex.yonedaEquiv_δ_comp] at e
      exact e)
    (by
      have e := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv k 0) h₀
      simp only [stdSimplex.yonedaEquiv_δ_comp] at e
      exact e)

/-- The cone legs at the vertex `0` of `Λ²₂` of the cone `Δ⁰ ⋆ Λ²₂ ≅ Δ¹ × Δ¹` is the left side. -/
private theorem leg_zero_horn22LeftConeIsoSquare :
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.const horn22VertexZero.{u} : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2])) ≫
        horn22LeftConeIsoSquare.hom = lift (𝟙 _) (SSet.const (iv 0)) := by
  apply square_edge_ext
  · rw [← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp, horn22LeftConeIsoSquare_inl]
    apply square_vertex_ext
    rfl
  · rw [← Category.assoc, CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInr_naturality, Category.assoc, inr_horn22LeftConeIsoSquare, const_horn22VertexZero, Category.assoc,
      ← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
    apply square_vertex_ext
    rfl

private theorem leg_one_horn22LeftConeIsoSquare :
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.const horn22VertexOne.{u} : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2])) ≫
        horn22LeftConeIsoSquare.hom = lift (SSet.const (iv 0)) (𝟙 _) := by
  apply square_edge_ext
  · rw [← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp, horn22LeftConeIsoSquare_inl]
    apply square_vertex_ext
    rfl
  · rw [← Category.assoc, CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInr_naturality, Category.assoc, inr_horn22LeftConeIsoSquare, const_horn22VertexOne, Category.assoc,
      ← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second]
    apply square_vertex_ext
    rfl

/-- The bottom side of `Δ⁰ ⋆ Λ²₂ ≅ Δ¹ × Δ¹` is the edge `0 ⟶ 2` of `Λ²₂`. -/
private theorem bottom_horn22LeftConeIsoSquare_inv :
    lift (SSet.const (iv 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ horn22LeftConeIsoSquare.inv =
      SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) := by
  rw [Iso.comp_inv_eq, Category.assoc, inr_horn22LeftConeIsoSquare, ← Category.assoc,
    productSquareCospan_first]
  rfl

/-- The right side of `Δ⁰ ⋆ Λ²₂ ≅ Δ¹ × Δ¹` is the edge `1 ⟶ 2` of `Λ²₂`. -/
private theorem right_horn22LeftConeIsoSquare_inv :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (iv 1)) ≫ horn22LeftConeIsoSquare.inv =
      SSet.horn₂₂.ι₁₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) := by
  rw [Iso.comp_inv_eq, Category.assoc, inr_horn22LeftConeIsoSquare, ← Category.assoc,
    productSquareCospan_second]
  rfl

@[reassoc]
private theorem horn22_ι₀₂_σ :
    SSet.horn₂₂.ι₀₂ ≫ Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [← Category.assoc, horn.ι_ι]
  change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.σ 0) = _
  rw [← Functor.map_comp]
  exact (congrArg stdSimplex.map (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 2)))).trans
    (CategoryTheory.Functor.map_id _ _)

@[reassoc]
private theorem horn22_ι₁₂_σ :
    SSet.horn₂₂.ι₁₂ ≫ Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [← Category.assoc, horn.ι_ι]
  change stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.σ 0) = _
  rw [← Functor.map_comp]
  exact (congrArg stdSimplex.map (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2)))).trans
    (CategoryTheory.Functor.map_id _ _)

/-- The constant cone over the vertex `0` of `Λ²₂` collapses to the vertex `0`. -/
private theorem map_const_horn22VertexZero_diagonalConeCollapse :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.const horn22VertexZero.{u} : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2])) ≫
      diagonalConeCollapse.{u} = SSet.const (iv 0) := by
  rw [← cancel_epi (simplicialJoinStdIso.{u} 0 0).inv]
  apply stdSimplexOne_edge_ext
  · rw [← Category.assoc, ← Category.assoc, CechTruncation.δ_one_comp_simplicialJoinStdIso_inv,
      ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, simplicialJoinInl_diagonalConeCollapse,
      SSet.comp_const]
  · rw [← Category.assoc, ← Category.assoc, CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv,
      ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      simplicialJoinInr_diagonalConeCollapse, const_horn22VertexZero, SSet.comp_const]
    simp only [Category.assoc]
    rw [horn22_ι₀₂_σ, Category.comp_id]
    exact stdSimplex.δ_one_eq_const

/-- **HTT Proposition 6.5.1.18 for the leg `F(∞) ⟶ F(0)`.** Let `κ` be a morphism from the
constant cone at `F(∞)` (with legs `F(∞) ⟶ F(0)`) to a limit cone over the cospan
`F(∞) ⟶ F(0) ⟵ F(∞)`, as in `IsLimitTower.exists_diagonalTower_leg`, and let `d` be equivalent to
the edge between the cone points (the diagonal). Then `F(∞) ⟶ F(0)` is `(m + 1)`-connective if and
only if it is an effective epimorphism and `d` is `m`-connective. -/
theorem isNConnective_succ_iff_of_diagonalCone {X : SSet.{u}} (hC : ConnectivityAmbient X)
    {F : postnikovIndex.{u} ⟶ X}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ X}
    (h₁ : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ κ =
      diagonalConeCollapse.{u} ≫ postnikovTopToNatEdge.{u} 0 ≫ F)
    (hlim : IsLimitDiagram (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ κ))
    (hbase : simplicialJoinInr _ _ ≫
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ κ =
        Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) ≫ postnikovTopToNatEdge.{u} 0 ≫ F)
    {a b : X _⦋0⦌} {d : Edge a b}
    (hd : AreHomotopic (simplicialJoinInl _ _ ≫ κ) (SSet.yonedaEquiv.symm d.edge)) (m : ℕ) :
    IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (towerLeg F 0) ↔
      IsEffectiveEpimorphism (towerLeg F 0) ∧
        IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) d := by
  let := hC.quasicategory
  let q := simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫ κ
  let S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := horn22LeftConeIsoSquare.inv ≫ q
  have hS : IsPullbackSquare S := by
    change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ horn22LeftConeIsoSquare.inv ≫ q)
    rw [Iso.hom_inv_id_assoc]
    exact hlim
  let w := F.app (op ⦋0⦌) postnikovTopVertex.{u}
  let j : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2] := SSet.const horn22VertexZero.{u}
  let q' := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫ q
  let κ' := simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ j) ≫ κ
  have hswap (i : Fin 2) : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ κ' =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫ κ := by
    simp only [κ', ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      Category.comp_id]
  have he0 : (postnikovTopToNatEdge.{u} 0).app (op ⦋0⦌) (iv 0) = postnikovTopVertex.{u} :=
    postnikovIndexEdge_zero _
  have hκ' : IsConstantConeMorphism w q' κ' := by
    refine ⟨?_, hswap 0⟩
    rw [hswap 1, h₁, ← Category.assoc, map_const_horn22VertexZero_diagonalConeCollapse,
      SSet.const_comp]
    exact congrArg SSet.const (congrArg (fun v ↦ F.app (op ⦋0⦌) v) he0)
  have hconst (k : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2])
      (hk : k ≫ Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) = stdSimplex.δ (1 : Fin 2)) :
      k ≫ simplicialJoinInr _ _ ≫ q = SSet.const w := by
    rw [hbase, ← Category.assoc, ← Category.assoc, Category.assoc k, hk, stdSimplex.δ_one_eq_const,
      SSet.const_comp]
    exact congrArg SSet.const (congrArg (fun v ↦ F.app (op ⦋0⦌) v) he0)
  have hk₀ : j ≫ Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) = stdSimplex.δ (1 : Fin 2) := by
    simp only [j]
    rw [const_horn22VertexZero, Category.assoc, horn22_ι₀₂_σ, Category.comp_id]
  have hk₁ : (SSet.const horn22VertexOne.{u} : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2]) ≫ Λ[2, 2].ι ≫
      stdSimplex.map (SimplexCategory.σ 0) = stdSimplex.δ (1 : Fin 2) := by
    rw [const_horn22VertexOne, Category.assoc, horn22_ι₁₂_σ, Category.comp_id]
  have hQ : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ q) =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ q') := by
    simp only [q', ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  -- The sides from the cone point to `F(∞)`.
  let legEdge (k : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2])
      (hk : k ≫ Λ[2, 2].ι ≫ stdSimplex.map (SimplexCategory.σ 0) = stdSimplex.δ (1 : Fin 2)) :
      Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ q')) w :=
    Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫ q))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
            CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, ← Category.assoc,
            simplicialJoinInl_naturality, Category.id_comp, hQ])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
            CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, ← Category.assoc,
            simplicialJoinInr_naturality, Category.assoc, hconst k hk, SSet.yonedaEquiv_const])
  let ev₁ := legEdge j hk₀
  let ev₂ := legEdge _ hk₁
  have hev₁ : SSet.yonedaEquiv.symm ev₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (iv 0)) ≫ q' := by
    refine (Equiv.symm_apply_apply _ _).trans ?_
    simp only [q', ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]
    rfl
  have hδ : homMk hκ'.apexEdge ≫ homMk ev₁ = 𝟙 _ := hκ'.homMk_apexEdge_comp (iv 0) hev₁
  have hsq : IsSquareWithSides S ev₁ ev₂ (towerLeg F 0) (towerLeg F 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (Equiv.symm_apply_apply _ _).trans ?_
      rw [← leg_zero_horn22LeftConeIsoSquare]
      simp only [S, Category.assoc, Iso.hom_inv_id_assoc]
      rfl
    · refine (Equiv.symm_apply_apply _ _).trans ?_
      rw [← leg_one_horn22LeftConeIsoSquare]
      simp only [S, Category.assoc, Iso.hom_inv_id_assoc]
    · rw [yonedaEquiv_symm_towerLeg_edge, ← Category.assoc, bottom_horn22LeftConeIsoSquare_inv,
        Category.assoc, hbase, horn22_ι₀₂_σ_assoc]
    · rw [yonedaEquiv_symm_towerLeg_edge, ← Category.assoc, right_horn22LeftConeIsoSquare_inv,
        Category.assoc, hbase, horn22_ι₁₂_σ_assoc]
  rw [hC.isNConnective_succ_iff_of_isPullbackSquare hS hsq hδ m,
    isNConnective_iff_of_areHomotopic (g := d) ?_]
  rw [hκ'.yonedaEquiv_symm_apexEdge_edge]
  simpa only [κ', ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp] using hd

/-- **The diagonal tower and HTT Proposition 6.5.1.18.** Let `F` be a limit tower in a
quasicategory with pullbacks and a connectivity structure. Then there is a limit tower `G` (the
diagonal tower `G(a) = F(∞) ×_{F(a)} F(∞)`) such that for every `m` the leg `F(∞) ⟶ F(0)` is
`(m + 1)`-connective if and only if it is an effective epimorphism and the leg `G(∞) ⟶ G(0)` is
`m`-connective. -/
theorem IsLimitTower.exists_diagonalTower_isNConnective_succ_iff {X : SSet.{u}}
    (hC : ConnectivityAmbient X)
    (hpb : ∀ d : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      simplicialLeftConeDiagram.app _ ≫ c = d ∧ IsLimitDiagram c)
    {F : postnikovIndex.{u} ⟶ X} (hF : IsLimitTower F) :
    ∃ G : postnikovIndex.{u} ⟶ X, IsLimitTower G ∧ ∀ m : ℕ,
      (IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (towerLeg F 0) ↔
        IsEffectiveEpimorphism (towerLeg F 0) ∧
          IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (towerLeg G 0)) := by
  let := hC.quasicategory
  obtain ⟨G, κ, hG, h₁, hlim, hbase, hh⟩ := hF.exists_diagonalTower_leg hpb
  exact ⟨G, hG, fun m ↦ isNConnective_succ_iff_of_diagonalCone hC h₁ hlim hbase hh m⟩

/-! ### The induction on `m` -/

/-- The steps of diagonal towers: for every tower `F` and every pointwise pullback `G` of
`F(∞) ⟶ F ⟵ F(∞)` (so `G(a) = F(∞) ×_{F(a)} F(∞)`), the map `G(j + 1) ⟶ G(j)` induced by a
`(k + 1)`-connective step `F(j + 1) ⟶ F(j)` is `k`-connective. In the source this is the
observation that `G(j + 1) ⟶ G(j)` is a base change of the diagonal of `F(j + 1) ⟶ F(j)`
(HTT Proposition 6.5.1.18 and HTT Proposition 6.5.1.16(6)). -/
@[expose]
def DiagonalTowerStepsConnective (X : SSet.{u}) : Prop :=
  ∀ (F : postnikovIndex.{u} ⟶ X)
    (c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ (ihom postnikovIndex.{u}).obj X),
    simplicialLeftConeDiagram.app _ ≫ c = diagonalTowerCospan F →
    (∀ a, IsLimitDiagram (c ≫ evalAtVertex a X)) →
    ∀ k j : ℕ, IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (towerStep F j) →
      IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) (towerStep
        ((functionSpaceVertexEquiv postnikovIndex.{u} X).symm
          (c.app (op ⦋0⦌) (simplicialLeftConeVertex _))) j)

/-- **The inductive step of the proof of HTT Proposition 7.2.1.10.** If the base legs of limit
towers with `j`-connective steps are effective epimorphisms and the base legs of limit towers
with `(m + j)`-connective steps are `m`-connective, then the base legs of limit towers with
`(m + 1 + j)`-connective steps are `(m + 1)`-connective: apply the inductive hypothesis to the
diagonal tower `F(∞) ×_{F(j)} F(∞)` and use HTT Proposition 6.5.1.18. -/
theorem limitTowerBaseConnective_succ {X : SSet.{u}} (hC : ConnectivityAmbient X)
    (hpb : ∀ d : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      simplicialLeftConeDiagram.app _ ≫ c = d ∧ IsLimitDiagram c)
    (hStep : DiagonalTowerStepsConnective X) (h₀ : LimitTowerBaseConnective X 0) {m : ℕ}
    (hm : LimitTowerBaseConnective X m) : LimitTowerBaseConnective X (m + 1) := by
  let := hC.quasicategory
  intro F hF hstep
  obtain ⟨c, hc, hlim, hpt⟩ := exists_pointwiseLimitDiagram (diagonalTowerCospan F)
    (fun a ↦ hpb _)
  obtain ⟨κ, hG, h₁, hlim', hbase, hh⟩ := hF.exists_diagonalTower_leg_of_cone hc hlim hpt
  refine (isNConnective_succ_iff_of_diagonalCone hC h₁ hlim' hbase hh m).2 ⟨?_, ?_⟩
  · refine (isNConnective_zero_iff _).1 (h₀ F hF fun j ↦ (hstep j).mono ?_)
    exact_mod_cast (show 0 + j ≤ m + 1 + j by omega)
  · refine hm _ hG fun j ↦ hStep F c hc hpt (m + j) j ?_
    rw [show m + j + 1 = m + 1 + j by omega]
    exact hstep j

/-- **The claim "we can take `k = 0`" in the proof of HTT Proposition 7.2.1.10**, for all `m`, from
the case `m = 0` by induction on `m`. -/
theorem forall_limitTowerBaseConnective {X : SSet.{u}} (hC : ConnectivityAmbient X)
    (hpb : ∀ d : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      simplicialLeftConeDiagram.app _ ≫ c = d ∧ IsLimitDiagram c)
    (hStep : DiagonalTowerStepsConnective X) (h₀ : LimitTowerBaseConnective X 0) :
    ∀ m : ℕ, LimitTowerBaseConnective X m := by
  intro m
  induction m with
  | zero => exact h₀
  | succ m ih => exact limitTowerBaseConnective_succ hC hpb hStep h₀ ih

private instance : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := by
  intro d
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Λ[2, 2] : SSet.{u + 1}).obj d)
  exact Small.mk' (e.trans (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm)

/-- An ∞-topos has pullbacks. -/
theorem IsInfinityTopos.exists_isLimitDiagram_horn22 {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (d : (Λ[2, 2] : SSet.{u + 1}) ⟶ X) :
    ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ X,
      simplicialLeftConeDiagram.app _ ≫ c = d ∧ IsLimitDiagram c :=
  hX.admitsSmallLimits d

/-- **HTT Proposition 7.2.1.10, relative to covers and the steps of diagonal towers.** Let `X` be
an ∞-topos which is locally of homotopy dimension `≤ n`. Suppose that every object `y` admits an
effective epimorphism `W ⟶ y` along which `n`-connective morphisms have lifts (for example a
coproduct of the generators `U` mapping to `y`), and that the maps of fibre products in diagonal
towers satisfy `DiagonalTowerStepsConnective`. Then Postnikov towers in `X` are convergent. -/
theorem IsInfinityTopos.hasConvergentPostnikovTowers_of_covers {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ}
    (hn : IsLocallyOfHomotopyDimensionLE.{u} X n)
    (hCover : ∀ y : X _⦋0⦌, ∃ (W : X _⦋0⦌) (c : Edge W y), IsEffectiveEpimorphism c ∧
      HasNConnectiveLifts (((n : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) W)
    (hStep : DiagonalTowerStepsConnective X) :
    letI := hX.connectivityAmbient.quasicategory
    HasConvergentPostnikovTowers X :=
  hX.hasConvergentPostnikovTowers_of_limitTowerBaseConnective hn
    (forall_limitTowerBaseConnective hX.connectivityAmbient hX.exists_isLimitDiagram_horn22 hStep
      (limitTowerBaseConnective_zero_of_covers hX.connectivityAmbient n hCover))

end

end HigherToposTheory
