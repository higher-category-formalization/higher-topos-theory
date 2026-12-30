module

import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonKanTriangle
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory

open CategoryTheory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open BifibrantSliceNerve KanAmbientComparison

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

local notation "V" => SSet.{u}
local notation "W" => SSet.{u+1}
local notation "S" => spaces.{u}

local instance (priority := 2000) : EnrichedOrdinaryCategory V V :=
  MonoidalClosed.enrichedOrdinaryCategorySelf V

local instance : ModelCategory V := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

private theorem fillTriangularComparison {C : SSet.{u}} [C.Quasicategory]
    {a b c d : C _⦋0⦌} {f : Edge a b} {j : Edge b c} {q : Edge c d}
    {k : Edge a c} {g : Edge b d} {h : Edge a d}
    (t : Edge.CompStruct f j k) (r : Edge.CompStruct j q g) (σ : Edge.CompStruct f g h) :
    ∃ (v : Edge.CompStruct k q h) (T : (Δ[3] : SSet.{u}) ⟶ C),
      stdSimplex.δ (0 : Fin 4) ≫ T = SSet.yonedaEquiv.symm r.simplex ∧
      stdSimplex.δ (1 : Fin 4) ≫ T = SSet.yonedaEquiv.symm v.simplex ∧
      stdSimplex.δ (2 : Fin 4) ≫ T = SSet.yonedaEquiv.symm σ.simplex ∧
      stdSimplex.δ (3 : Fin 4) ≫ T = SSet.yonedaEquiv.symm t.simplex := by
  obtain ⟨H, h₀, h₂, h₃⟩ := horn₃₁.exists_desc (SSet.yonedaEquiv.symm r.simplex)
      (SSet.yonedaEquiv.symm σ.simplex) (SSet.yonedaEquiv.symm t.simplex) (by simp) (by simp) (by simp)
  obtain ⟨T, hT⟩ := Quasicategory.hornFilling (by decide) (by decide) H
  have hT₀ : stdSimplex.δ (0 : Fin 4) ≫ T = SSet.yonedaEquiv.symm r.simplex := by simp [← h₀, hT]
  have hT₂ : stdSimplex.δ (2 : Fin 4) ≫ T = SSet.yonedaEquiv.symm σ.simplex := by simp [← h₂, hT]
  have hT₃ : stdSimplex.δ (3 : Fin 4) ≫ T = SSet.yonedaEquiv.symm t.simplex := by simp [← h₃, hT]
  let w := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 4) ≫ T)
  have checked : SSet.yonedaEquiv.symm w = _ := Equiv.symm_apply_apply _ _
  let v : Edge.CompStruct k q h := ⟨w, SSet.yonedaEquiv.symm.injective (by
    change SSet.yonedaEquiv.symm (C.δ 2 w) = _
    simp [← stdSimplex.δ_comp_yonedaEquiv_symm, checked,
      ← dsimp% stdSimplex.δ_comp_δ_assoc (n := 1) (i := 1) (j := 2) (by simp), hT₃]),
    SSet.yonedaEquiv.symm.injective (by
      change SSet.yonedaEquiv.symm (C.δ 0 w) = _
      simp [← stdSimplex.δ_comp_yonedaEquiv_symm, checked,
        dsimp% stdSimplex.δ_comp_δ_assoc (n := 1) (i := 0) (j := 0) (by simp), hT₀]),
    SSet.yonedaEquiv.symm.injective (by
      change SSet.yonedaEquiv.symm (C.δ 1 w) = _
      simp [← stdSimplex.δ_comp_yonedaEquiv_symm, checked,
        dsimp% stdSimplex.δ_comp_δ_self_assoc (i := 1), hT₂])⟩
  exact ⟨v, T, hT₀, checked.symm, hT₂, hT₃⟩

private theorem fillTriangularComparison' {C : SSet.{u}} [C.Quasicategory]
    {a b c d : C _⦋0⦌} {f : Edge a b} {p : Edge b c} {q : Edge c d}
    {k : Edge a c} {g : Edge b d} {h : Edge a d}
    (t : Edge.CompStruct f p k) (r : Edge.CompStruct p q g) (σ : Edge.CompStruct k q h) :
    ∃ (v : Edge.CompStruct f g h) (T : (Δ[3] : SSet.{u}) ⟶ C),
      stdSimplex.δ (0 : Fin 4) ≫ T = SSet.yonedaEquiv.symm r.simplex ∧
      stdSimplex.δ (1 : Fin 4) ≫ T = SSet.yonedaEquiv.symm σ.simplex ∧
      stdSimplex.δ (2 : Fin 4) ≫ T = SSet.yonedaEquiv.symm v.simplex ∧
      stdSimplex.δ (3 : Fin 4) ≫ T = SSet.yonedaEquiv.symm t.simplex := by
  obtain ⟨H, h₀, h₁, h₃⟩ := horn₃₂.exists_desc (SSet.yonedaEquiv.symm r.simplex)
      (SSet.yonedaEquiv.symm σ.simplex) (SSet.yonedaEquiv.symm t.simplex) (by simp) (by simp) (by simp)
  obtain ⟨T, hT⟩ := Quasicategory.hornFilling (by decide) (by decide) H
  have hT₀ : stdSimplex.δ (0 : Fin 4) ≫ T = SSet.yonedaEquiv.symm r.simplex := by simp [← h₀, hT]
  have hT₁ : stdSimplex.δ (1 : Fin 4) ≫ T = SSet.yonedaEquiv.symm σ.simplex := by simp [← h₁, hT]
  have hT₃ : stdSimplex.δ (3 : Fin 4) ≫ T = SSet.yonedaEquiv.symm t.simplex := by simp [← h₃, hT]
  let w := SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 4) ≫ T)
  have checked : SSet.yonedaEquiv.symm w = _ := Equiv.symm_apply_apply _ _
  let v : Edge.CompStruct f g h := ⟨w, SSet.yonedaEquiv.symm.injective (by
    change SSet.yonedaEquiv.symm (C.δ 2 w) = _
    simp [← stdSimplex.δ_comp_yonedaEquiv_symm, checked,
      dsimp% stdSimplex.δ_comp_δ_self_assoc (n := 1) (i := 2), hT₃]),
    SSet.yonedaEquiv.symm.injective (by
      change SSet.yonedaEquiv.symm (C.δ 0 w) = _
      simp [← stdSimplex.δ_comp_yonedaEquiv_symm, checked,
        dsimp% stdSimplex.δ_comp_δ_assoc (n := 1) (i := 0) (j := 1) (by simp), hT₀]),
    SSet.yonedaEquiv.symm.injective (by
      change SSet.yonedaEquiv.symm (C.δ 1 w) = _
      simp [← stdSimplex.δ_comp_yonedaEquiv_symm, checked,
        dsimp% stdSimplex.δ_comp_δ_assoc (n := 1) (i := 1) (j := 1) (by simp), hT₁])⟩
  exact ⟨v, T, hT₀, hT₁, checked.symm, hT₃⟩

/-- Two tetrahedra compare the actual supplied 2-simplex with the
strict composition triangle. The common face and all specified faces
are given by literal simplicial identities. -/
theorem CommonKanTriangle.exists_coherentComparison {x y z : S _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (R : CommonKanTriangle f g h)
    (σ : Edge.CompStruct f g h) :
    let q := (ambientEdge R.q).ofEq rfl R.target
    let pq := (ambientEdge (R.p ≫ R.q)).ofEq rfl R.target
    ∃ (s : Edge.CompStruct (ambientEdge R.p) q pq)
      (k : Edge.CompStruct R.k q h) (c : Edge.CompStruct R.jX pq h)
      (T T' : (Δ[3] : W) ⟶ S),
      stdSimplex.δ (0 : Fin 4) ≫ T = SSet.yonedaEquiv.symm R.right.simplex ∧
      stdSimplex.δ (1 : Fin 4) ≫ T = SSet.yonedaEquiv.symm k.simplex ∧
      stdSimplex.δ (2 : Fin 4) ≫ T = SSet.yonedaEquiv.symm σ.simplex ∧
      stdSimplex.δ (3 : Fin 4) ≫ T = SSet.yonedaEquiv.symm R.top.simplex ∧
      stdSimplex.δ (0 : Fin 4) ≫ T' = SSet.yonedaEquiv.symm s.simplex ∧
      stdSimplex.δ (1 : Fin 4) ≫ T' = SSet.yonedaEquiv.symm k.simplex ∧
      stdSimplex.δ (2 : Fin 4) ≫ T' = SSet.yonedaEquiv.symm c.simplex ∧
      stdSimplex.δ (3 : Fin 4) ≫ T' = SSet.yonedaEquiv.symm R.bottom.simplex := by
  intro q pq
  let s : Edge.CompStruct (ambientEdge R.p) q pq :=
    (ambientEdge_comp R.p R.q).some.ofEq rfl rfl rfl
  obtain ⟨k, T, hT₀, hT₁, hT₂, hT₃⟩ := fillTriangularComparison R.top R.right σ
  obtain ⟨c, T', hT'₀, hT'₁, hT'₂, hT'₃⟩ := fillTriangularComparison' R.bottom s k
  exact ⟨s, k, c, T, T', hT₀, hT₁, hT₂, hT₃, hT'₀, hT'₁, hT'₂, hT'₃⟩

end
end HigherToposTheory.RelativeHomotopyBoundary
