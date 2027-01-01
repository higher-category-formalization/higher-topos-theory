module

public import HigherToposTheory.Chapter4.FatJoinGeneral
public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherToposTheory.Chapter4.FatJoinGeneral

/-!
# Cartesian edges of a fat cone

The two triangles of the cylinder on a base edge detect the Cartesian edges
needed in the proof of [HTT Lemma 6.1.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=563)
(April 2017, printed p. 545).
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory

universe u

noncomputable section

private def fatConeCylinderMap {T K : SSet.{u}} (e : T ⟶ K) (t : T ⟶ Δ[1]) :
    T ⟶ fatJoin K Δ[0] :=
  lift (lift e (stdSimplex.isTerminalObj₀.from T)) t ≫ fatJoinCylinder K Δ[0]

private theorem comp_fatConeCylinderMap {U T K : SSet.{u}} (f : U ⟶ T)
    (e : T ⟶ K) (t : T ⟶ Δ[1]) :
    f ≫ fatConeCylinderMap e t = fatConeCylinderMap (f ≫ e) (f ≫ t) := by
  rw [fatConeCylinderMap, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.comp_lift]
  congr 2

private theorem fatConeCylinderMap_zero {T K : SSet.{u}} (e : T ⟶ K) :
    fatConeCylinderMap e (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
      e ≫ fatJoinInl K Δ[0] := by
  have h : lift e (stdSimplex.isTerminalObj₀.from T) ≫ SSet.ι₀ =
      lift (lift e (stdSimplex.isTerminalObj₀.from T))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [fatConeCylinderMap, ← h, Category.assoc, ι₀_fatJoinCylinder, CartesianMonoidalCategory.lift_fst_assoc]

private theorem fatConeCylinderMap_one {T K : SSet.{u}} (e : T ⟶ K) :
    fatConeCylinderMap e (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
      SSet.const (SSet.yonedaEquiv (fatJoinInr K Δ[0])) := by
  have h : lift e (stdSimplex.isTerminalObj₀.from T) ≫ SSet.ι₁ =
      lift (lift e (stdSimplex.isTerminalObj₀.from T))
        (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [fatConeCylinderMap, ← h, Category.assoc, ι₁_fatJoinCylinder,
    CartesianMonoidalCategory.lift_snd_assoc]
  have htop : fatJoinInr K Δ[0] = SSet.const (SSet.yonedaEquiv (fatJoinInr K Δ[0])) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  conv_lhs => rw [htop, SSet.comp_const]

/-- The vertical cylinder edge at the given vertex of the base of a fat cone. -/
@[expose]
def fatConeRadialEdge {K : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ K) :
    (Δ[1] : SSet.{u}) ⟶ fatJoin K Δ[0] :=
  lift (lift (stdSimplex.σ 0 ≫ v) (stdSimplex.isTerminalObj₀.from _)) (𝟙 _) ≫
    fatJoinCylinder K Δ[0]

/-- The actual vertical edge of the fat cone is natural in the base. -/
@[reassoc]
theorem fatConeRadialEdge_naturality {K L : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ K)
    (f : K ⟶ L) :
    fatConeRadialEdge v ≫ fatJoin.map f (𝟙 (Δ[0] : SSet.{u})) =
      fatConeRadialEdge (v ≫ f) := by
  unfold fatConeRadialEdge
  rw [Category.assoc, fatJoin.cylinder_map, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerRight, CartesianMonoidalCategory.lift_map,
    Category.comp_id, Category.assoc]

private theorem stdSimplex_one_cases (t : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    t = SSet.const (stdSimplex.obj₀Equiv.symm 0) ∨
    t = SSet.const (stdSimplex.obj₀Equiv.symm 1) ∨ t = 𝟙 _ := by
  rcases stdSimplex_one_edge_cases t with h | h
  · rw [stdSimplex_edge_eq_of_apply_eq t h]
    let y := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ t)
    have hy : stdSimplex.δ (0 : Fin 2) ≫ t = SSet.const y := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    rw [hy, SSet.comp_const]
    generalize hi : stdSimplex.obj₀Equiv y = i
    have he : y = stdSimplex.obj₀Equiv.symm i := (stdSimplex.obj₀Equiv.symm_apply_eq.mpr hi.symm).symm
    rw [he]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr h)

private theorem yonedaEquiv_lift {n : ℕ} {A B : SSet.{u}}
    (a : Δ[n] ⟶ A) (b : Δ[n] ⟶ B) :
    SSet.yonedaEquiv (lift a b) = (SSet.yonedaEquiv a, SSet.yonedaEquiv b) := rfl

private theorem fatCone_edge_cases {K : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ fatJoin K Δ[0]) :
    (∃ a : (Δ[1] : SSet.{u}) ⟶ K, e = a ≫ fatJoinInl K Δ[0]) ∨
    e = SSet.const (SSet.yonedaEquiv (fatJoinInr K Δ[0])) ∨
    ∃ a : (Δ[1] : SSet.{u}) ⟶ K, e = fatConeCylinderMap a (𝟙 _) := by
  rcases fatJoin_cases (SSet.yonedaEquiv e) with ⟨x, hx⟩ | ⟨y, hy⟩ | ⟨⟨⟨x, y⟩, t⟩, hc⟩
  · refine Or.inl ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective ?_⟩
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hx.symm
  · have he : e = SSet.yonedaEquiv.symm y ≫ fatJoinInr K Δ[0] := by
      apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hy.symm
    have h : SSet.yonedaEquiv.symm y = SSet.const
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [he, h, SSet.const_comp, ← SSet.yonedaEquiv_comp, Category.id_comp]
    exact Or.inr (Or.inl rfl)
  · let a : (Δ[1] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm x
    let b : (Δ[1] : SSet.{u}) ⟶ Δ[1] := SSet.yonedaEquiv.symm t
    have he : e = fatConeCylinderMap a b := by
      apply SSet.yonedaEquiv.injective
      rw [fatConeCylinderMap, SSet.yonedaEquiv_comp]
      have hh : SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) = y := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [yonedaEquiv_lift (n := 1), yonedaEquiv_lift (n := 1), hh]
      simpa [a, b] using hc.symm
    rw [he]
    rcases stdSimplex_one_cases b with hb | hb | hb
    · exact Or.inl ⟨a, hb ▸ fatConeCylinderMap_zero a⟩
    · exact Or.inr (Or.inl (hb ▸ fatConeCylinderMap_one a))
    · exact Or.inr (Or.inr ⟨a, hb ▸ rfl⟩)

private theorem face_middle (i : Fin 2) :
    (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ i = 𝟙 _ := by
  fin_cases i
  · exact CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
  · exact CosimplicialObject.δ_comp_σ_self' stdSimplex rfl

private theorem face_last_zero :
    (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 0 = 𝟙 _ := by
  exact CosimplicialObject.δ_comp_σ_self' stdSimplex rfl

private theorem face_first_one :
    (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 1 = 𝟙 _ := by
  exact CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl

private theorem face_collapsed (i : Fin 2) :
    (stdSimplex.δ (if i = 0 then 2 else 0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
      stdSimplex.σ i = stdSimplex.σ 0 ≫ stdSimplex.δ (1 - i) := by
  fin_cases i
  · exact CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide)
  · exact CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) (by decide)

private theorem face_collapsed_zero :
    (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 0 =
      stdSimplex.σ 0 ≫ stdSimplex.δ 1 :=
  face_collapsed (0 : Fin 2)

private theorem face_collapsed_one :
    (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ 1 =
      stdSimplex.σ 0 ≫ stdSimplex.δ 0 :=
  face_collapsed (1 : Fin 2)

private theorem collapsed_endpoint (i : Fin 2) :
    (stdSimplex.σ (0 : Fin 1) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫ stdSimplex.δ (1 - i) =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  have h : (stdSimplex.δ (1 - i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply stdSimplex.ext
    intro j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, SSet.comp_const]

private theorem collapsed_endpoint_zero :
    (stdSimplex.σ (0 : Fin 1) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫ stdSimplex.δ 1 =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
  collapsed_endpoint (0 : Fin 2)

private theorem collapsed_endpoint_one :
    (stdSimplex.σ (0 : Fin 1) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫ stdSimplex.δ 0 =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
  collapsed_endpoint (1 : Fin 2)

/-- A map on a fat cone sends every edge to a Cartesian edge as soon as it sends
each vertical edge from a base vertex to the apex to a Cartesian edge. The upper
triangle of the cylinder gives the diagonal, and the lower triangle recovers the
base edge by cancellation. Edges in the right factor are degenerate. -/
theorem fatCone_cartesianEdges_of_radial {K X S : SSet.{u}} [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] (g : fatJoin K Δ[0] ⟶ X)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ K, IsCartesianEdge p (fatConeRadialEdge v ≫ g))
    (e : (Δ[1] : SSet.{u}) ⟶ fatJoin K Δ[0]) :
    IsCartesianEdge p (e ≫ g) := by
  have apex : IsCartesianEdge p
      (SSet.const (SSet.yonedaEquiv (fatJoinInr K Δ[0])) ≫ g) := by
    rw [SSet.const_comp]
    exact isPCartesianEdge_const p _
  have both (a : (Δ[1] : SSet.{u}) ⟶ K) :
      IsCartesianEdge p (a ≫ fatJoinInl K Δ[0] ≫ g) ∧
        IsCartesianEdge p (fatConeCylinderMap a (𝟙 _) ≫ g) := by
    let upper := fatConeCylinderMap (stdSimplex.σ 0 ≫ a) (stdSimplex.σ 1)
    let lower := fatConeCylinderMap (stdSimplex.σ 1 ≫ a) (stdSimplex.σ 0)
    have hu₀ : stdSimplex.δ 0 ≫ upper =
        SSet.const (SSet.yonedaEquiv (fatJoinInr K Δ[0])) := by
      dsimp only [upper]
      rw [comp_fatConeCylinderMap, ← Category.assoc, face_last_zero, Category.id_comp,
        face_collapsed_one, collapsed_endpoint_one, fatConeCylinderMap_one]
    have hu₂ : stdSimplex.δ 2 ≫ upper = fatConeRadialEdge (stdSimplex.δ 1 ≫ a) := by
      dsimp only [upper]
      rw [comp_fatConeCylinderMap, ← Category.assoc, face_collapsed_zero,
        face_first_one, fatConeRadialEdge, Category.assoc]
      rfl
    have hu₁ : stdSimplex.δ 1 ≫ upper = fatConeCylinderMap a (𝟙 _) := by
      dsimp only [upper]
      rw [comp_fatConeCylinderMap, ← Category.assoc, face_middle, Category.id_comp,
        face_middle]
    have hu₀' : IsCartesianEdge p (stdSimplex.δ 0 ≫ (upper ≫ g)) := by
      rw [← Category.assoc, hu₀]
      exact apex
    have hu₂' : IsCartesianEdge p (stdSimplex.δ 2 ≫ (upper ≫ g)) := by
      rw [← Category.assoc, hu₂]
      exact h _
    have hd := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p
      (upper ≫ g) hu₀').1 hu₂'
    rw [← Category.assoc, hu₁] at hd
    have hl₀ : stdSimplex.δ 0 ≫ lower = fatConeRadialEdge (stdSimplex.δ 0 ≫ a) := by
      dsimp only [lower]
      rw [comp_fatConeCylinderMap, ← Category.assoc, face_collapsed_one,
        face_last_zero, fatConeRadialEdge, Category.assoc]
      rfl
    have hl₂ : stdSimplex.δ 2 ≫ lower = a ≫ fatJoinInl K Δ[0] := by
      dsimp only [lower]
      rw [comp_fatConeCylinderMap, ← Category.assoc, face_first_one, Category.id_comp,
        face_collapsed_zero, collapsed_endpoint_zero, fatConeCylinderMap_zero]
    have hl₁ : stdSimplex.δ 1 ≫ lower = fatConeCylinderMap a (𝟙 _) := by
      dsimp only [lower]
      rw [comp_fatConeCylinderMap, ← Category.assoc, face_middle, Category.id_comp,
        face_middle]
    have hl₀' : IsCartesianEdge p (stdSimplex.δ 0 ≫ (lower ≫ g)) := by
      rw [← Category.assoc, hl₀]
      exact h _
    have hl₁' : IsCartesianEdge p (stdSimplex.δ 1 ≫ (lower ≫ g)) := by
      rw [← Category.assoc, hl₁]
      exact hd
    have hb := (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p
      (lower ≫ g) hl₀').2 hl₁'
    rw [← Category.assoc, hl₂, Category.assoc] at hb
    exact ⟨hb, hd⟩
  rcases fatCone_edge_cases e with ⟨a, rfl⟩ | rfl | ⟨a, rfl⟩
  · rw [Category.assoc]
    exact (both a).1
  · exact apex
  · exact (both a).2

end

end HigherToposTheory
