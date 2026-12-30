module

import all HigherToposTheory.Chapter6.OriginalHemisphereTargetEdgeTransport

/-!
# Cartesian square comparison and shifted restriction-edge boundary assembly

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678).
This module proves:

1. `homMk_square_comm` and `homMk_coherentCylinder_comm` for squares and
   coherent isomorphism cylinders in quasicategories.
2. `fiber_edge_cancel_isCartesianEdge` and `exists_edgeComparison_of_cartesianSquare`
   comparing two squares in an inner fibration `p : E ⟶ Δ[1]` over `snd Δ[1] Δ[1]`
   with matching `left` edge, homotopic `top` edges in `E₁`, and `p`-Cartesian
   `right` edges, producing an isomorphism `φ` in `HomotopyCategory E₀` with
   `[b₁] ≫ φ.hom = [b₂]`.
3. `exists_originalHemisphereBoundaryAssembly_of_shiftedRestrictionEdge`
   turning a shifted final target restriction edge `(w_b', hw_b', k₁', L₁, φ)`
   into the full boundary assembly and lower marked restriction equality for
   arbitrary degree `i : ℕ` without terminality.
-/

open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

section CartesianSquareComparison

private abbrev sqTri₀ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))

private abbrev sqTri₁ : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))

private theorem sqTri₀_faces :
    stdSimplex.δ (2 : Fin 3) ≫ sqTri₀.{u} = SSet.ι₀ ∧
    stdSimplex.δ (0 : Fin 3) ≫ sqTri₀.{u} = leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ∧
    stdSimplex.δ (1 : Fin 3) ≫ sqTri₀.{u} = lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
  refine ⟨?_, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.ι₀, lift_fst]
      exact CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
    · rw [Category.assoc, lift_snd, SSet.ι₀, lift_snd,
        stdSimplex_δ_two_comp_σ_zero, stdSimplex.δ_one_eq_const, SSet.comp_const]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, leftCylinderEndpoint, lift_fst]
      have h : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
        CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 1) (by decide)
      rw [h, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    · rw [Category.assoc, lift_snd, leftCylinderEndpoint, lift_snd]
      exact CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      exact CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      exact CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl

private theorem sqTri₁_faces :
    stdSimplex.δ (2 : Fin 3) ≫ sqTri₁.{u} = leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ∧
    stdSimplex.δ (0 : Fin 3) ≫ sqTri₁.{u} = SSet.ι₁ ∧
    stdSimplex.δ (1 : Fin 3) ≫ sqTri₁.{u} = lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) := by
  refine ⟨?_, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, leftCylinderEndpoint, lift_fst,
        stdSimplex_δ_two_comp_σ_zero, stdSimplex.δ_one_eq_const, SSet.comp_const]
    · rw [Category.assoc, lift_snd, leftCylinderEndpoint, lift_snd]
      exact CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.ι₁, lift_fst]
      exact CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
    · rw [Category.assoc, lift_snd, SSet.ι₁, lift_snd]
      have h : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
        CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 1) (by decide)
      rw [h, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      exact CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl
    · rw [Category.assoc, lift_snd, lift_snd]
      exact CosimplicialObject.δ_comp_σ_self' stdSimplex rfl

/-- Any square `S : Δ[1] ⊗ Δ[1] ⟶ C` in a quasicategory commutes in
`HomotopyCategory C`: `[bottom] ≫ [right] = [left] ≫ [top]`. -/
theorem homMk_square_comm {C : SSet.{u}} [C.Quasicategory]
    (S : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    {a b c d : C _⦋0⦌}
    (eb : Edge a b) (er : Edge b d) (el : Edge a c) (et : Edge c d)
    (hb : SSet.ι₀ ≫ S = SSet.yonedaEquiv.symm eb.edge)
    (hr : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ S = SSet.yonedaEquiv.symm er.edge)
    (hl : leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ S = SSet.yonedaEquiv.symm el.edge)
    (ht : SSet.ι₁ ≫ S = SSet.yonedaEquiv.symm et.edge) :
    HomotopyCategory.homMk eb ≫ HomotopyCategory.homMk er =
      HomotopyCategory.homMk el ≫ HomotopyCategory.homMk et := by
  let diagMap : (Δ[1] : SSet.{u}) ⟶ C := lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ S
  have hdiag_src : C.δ (1 : Fin 2) (SSet.yonedaEquiv diagMap) = a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [← Category.assoc, h0, Category.assoc, hb, eb.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const]
  have hdiag_tgt : C.δ (0 : Fin 2) (SSet.yonedaEquiv diagMap) = d := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc, ht, et.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const]
  let diag : Edge a d := ⟨SSet.yonedaEquiv diagMap, hdiag_src, hdiag_tgt⟩
  have h0 : Edge.CompStruct eb er diag :=
    compStructOfFaces (sqTri₀ ≫ S)
      (by rw [← Category.assoc, sqTri₀_faces.1, hb])
      (by rw [← Category.assoc, sqTri₀_faces.2.1, hr])
      (by rw [← Category.assoc, sqTri₀_faces.2.2]; exact (Equiv.symm_apply_apply _ _).symm)
  have h1 : Edge.CompStruct el et diag :=
    compStructOfFaces (sqTri₁ ≫ S)
      (by rw [← Category.assoc, sqTri₁_faces.1, hl])
      (by rw [← Category.assoc, sqTri₁_faces.2.1, ht])
      (by rw [← Category.assoc, sqTri₁_faces.2.2]; exact (Equiv.symm_apply_apply _ _).symm)
  rw [HomotopyCategory.homMk_comp_homMk h0, HomotopyCategory.homMk_comp_homMk h1]

/-- A coherent isomorphism cylinder `H : Δ[1] ⊗ coherentIso ⟶ C` constant at
`δ 1` induces an isomorphism `φ` between the targets of its `x₀` and `x₁` edges
such that `[e₀] ≫ φ.hom = [e₁]` in `HomotopyCategory C`. -/
theorem homMk_coherentCylinder_comm {C : SSet.{u}} [C.Quasicategory]
    (H : (Δ[1] : SSet.{u}) ⊗ coherentIso.{u} ⟶ C)
    {a b₀ b₁ : C _⦋0⦌} (e₀ : Edge a b₀) (e₁ : Edge a b₁)
    (h₀ : transportEnd (Δ[1] : SSet.{u}) SSet.coherentIso.x₀ ≫ H = SSet.yonedaEquiv.symm e₀.edge)
    (h₁ : transportEnd (Δ[1] : SSet.{u}) SSet.coherentIso.x₁ ≫ H = SSet.yonedaEquiv.symm e₁.edge)
    (hfix : (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u}) ≫ H =
      fst (Δ[0] : SSet.{u}) coherentIso.{u} ≫ pointClass a) :
    ∃ φ : HomotopyCategory.mk b₀ ≅ HomotopyCategory.mk b₁,
      HomotopyCategory.homMk e₀ ≫ φ.hom = HomotopyCategory.homMk e₁ := by
  let j : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let S : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C := ((Δ[1] : SSet.{u}) ◁ j) ≫ H
  have hS₀ : SSet.ι₀ ≫ S = SSet.yonedaEquiv.symm e₀.edge := by
    dsimp only [S]
    rw [← Category.assoc,
      show SSet.ι₀ ≫ ((Δ[1] : SSet.{u}) ◁ j) = transportEnd (Δ[1] : SSet.{u}) SSet.coherentIso.x₀ by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀]
        · simp only [SSet.ι₀, lift_snd, Category.assoc]
          have h0 : SSet.const (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) ≫ j =
              SSet.const SSet.coherentIso.x₀ := by
            rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from _), Category.assoc]
            rw [show SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) ≫ j =
                SSet.const SSet.coherentIso.x₀ by
              rw [← stdSimplex.δ_one_eq_const, coherentIso.hom.δ_one_yonedaEquiv_symm,
                SSet.yonedaEquiv_symm_zero], SSet.comp_const]
          exact h0,
      h₀]
  have hS₁ : SSet.ι₁ ≫ S = SSet.yonedaEquiv.symm e₁.edge := by
    dsimp only [S]
    rw [← Category.assoc,
      show SSet.ι₁ ≫ ((Δ[1] : SSet.{u}) ◁ j) = transportEnd (Δ[1] : SSet.{u}) SSet.coherentIso.x₁ by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁]
        · simp only [SSet.ι₁, lift_snd, Category.assoc]
          have h1 : SSet.const (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) ≫ j =
              SSet.const SSet.coherentIso.x₁ := by
            rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from _), Category.assoc]
            rw [show SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) ≫ j =
                SSet.const SSet.coherentIso.x₁ by
              rw [← stdSimplex.δ_zero_eq_const, coherentIso.hom.δ_zero_yonedaEquiv_symm,
                SSet.yonedaEquiv_symm_zero], SSet.comp_const]
          exact h1,
      h₁]
  have hSl : leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ S =
      SSet.yonedaEquiv.symm (Edge.id a).edge := by
    dsimp only [S]
    have hl : leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ ((Δ[1] : SSet.{u}) ◁ j) =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) j ≫
          (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u}) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [← Category.assoc, hl, Category.assoc, hfix, lift_fst_assoc, SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  let γ : coherentIso.{u} ⟶ C :=
    lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 _) ≫ H
  have hSr_eq : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ S = j ≫ γ := by
    dsimp only [S, γ]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  have hγ₀ : SSet.const SSet.coherentIso.x₀ ≫ γ = pointClass b₀ := by
    dsimp only [γ]
    rw [← Category.assoc,
      show SSet.const SSet.coherentIso.x₀ ≫
          lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 _) =
        stdSimplex.δ (0 : Fin 2) ≫ transportEnd (Δ[1] : SSet.{u}) SSet.coherentIso.x₀ by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, Category.assoc]
          rw [← Category.assoc, show SSet.const SSet.coherentIso.x₀ ≫
            SSet.stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
            SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, Category.comp_id]
        · simp [SSet.comp_const],
      Category.assoc, h₀, e₀.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hγ₁ : SSet.const SSet.coherentIso.x₁ ≫ γ = pointClass b₁ := by
    dsimp only [γ]
    rw [← Category.assoc,
      show SSet.const SSet.coherentIso.x₁ ≫
          lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 _) =
        stdSimplex.δ (0 : Fin 2) ≫ transportEnd (Δ[1] : SSet.{u}) SSet.coherentIso.x₁ by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [lift_fst, Category.assoc]
          rw [← Category.assoc, show SSet.const SSet.coherentIso.x₁ ≫
            SSet.stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
            SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, Category.comp_id]
        · simp [SSet.comp_const],
      Category.assoc, h₁, e₁.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let eφ : Edge b₀ b₁ :=
    (coherentIso.hom.map γ).ofEq
      (by
        change γ.app _ coherentIso.x₀ = b₀
        simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hγ₀)
      (by
        change γ.app _ coherentIso.x₁ = b₁
        simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hγ₁)
  have hSr : leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ S = SSet.yonedaEquiv.symm eφ.edge := by
    rw [hSr_eq]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have : IsIso (HomotopyCategory.homMk coherentIso.hom.{u}) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩
  have heφ_iso : IsIso (HomotopyCategory.homMk eφ) := by
    have heq : HomotopyCategory.homMk (coherentIso.hom.map γ) =
        (mapHomotopyCategory γ).map (HomotopyCategory.homMk coherentIso.hom) :=
      (mapHomotopyCategory_map_homMk γ coherentIso.hom).symm
    have hiso' : IsIso (HomotopyCategory.homMk (coherentIso.hom.map γ)) := by
      rw [heq]
      exact (mapHomotopyCategory γ).map_isIso _
    exact isIso_homMk_of_edge_eq (coherentIso.hom.map γ) eφ rfl hiso'
  refine ⟨asIso (HomotopyCategory.homMk eφ), ?_⟩
  have hcomm := homMk_square_comm S e₀ eφ (Edge.id a) e₁ hS₀ hSr hSl hS₁
  rw [HomotopyCategory.homMk_id, Category.id_comp] at hcomm
  exact hcomm

private theorem exists_compStruct_of_edges {C : SSet.{u}} [C.Quasicategory]
    {a b c : C _⦋0⦌} (f : Edge a b) (g : Edge b c) :
    ∃ d : Edge a c, Nonempty (Edge.CompStruct f g d) := by
  let H := horn₂₁.isPushout.{u}
  have hglue : stdSimplex.δ (0 : Fin 2) ≫ edgeMap f = stdSimplex.δ (1 : Fin 2) ≫ edgeMap g := by
    rw [f.δ_zero_yonedaEquiv_symm, g.δ_one_yonedaEquiv_symm]
  let hMap : (Λ[2, 1] : SSet.{u}) ⟶ C := H.desc (edgeMap f) (edgeMap g) hglue
  obtain ⟨T, hT⟩ := SSet.Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide) hMap
  have hT₂ : stdSimplex.δ (2 : Fin 3) ≫ T = edgeMap f := by
    have hδ₂ : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
    rw [← hδ₂, Category.assoc, ← hT]
    exact H.inl_desc _ _ _
  have hT₀ : stdSimplex.δ (0 : Fin 3) ≫ T = edgeMap g := by
    have hδ₀ : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
    rw [← hδ₀, Category.assoc, ← hT]
    exact H.inr_desc _ _ _
  let d : Edge a c :=
    edgeOfMap (stdSimplex.δ (1 : Fin 3) ≫ T)
      (by
        rw [← Category.assoc,
          show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) by
            simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide,
          Category.assoc, hT₂, f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
      (by
        rw [← Category.assoc,
          show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) by
            simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1,
          Category.assoc, hT₀, g.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  exact ⟨d, ⟨compStructOfFaces T hT₂ hT₀ (edgeOfMap_edge _ _ _).symm⟩⟩

private theorem map_to_deltaOne_const_zero {n : ℕ} (f : (Δ[n] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    (h : ∀ v : Fin (n + 1),
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ v) ≫ f = stdSimplex.δ (1 : Fin 2)) :
    f = SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.objEquiv.injective
  ext j
  have hev (g : (Δ[n] : SSet.{u}) ⟶ Δ[1]) :
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom j =
        (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) ≫ g))).toOrderHom 0 := by
    have hnat := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op)
      (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
    rw [SSet.yonedaEquiv_comp]
    change (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom j =
      (SSet.stdSimplex.objEquiv (g.app (op ⦋0⦌) ((Δ[n] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))))).toOrderHom 0
    rw [← ConcreteCategory.comp_apply, hnat]; rfl
  have hv := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom 0) (h j)
  have hr : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) ≫
      SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫ stdSimplex.δ (1 : Fin 2) =
      stdSimplex.δ (1 : Fin 2) := by
    rw [← Category.assoc,
      show stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) ≫
        SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) = 𝟙 _ from
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  exact congrArg Fin.val ((hev f).trans (hv.trans (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom 0) hr.symm |>.trans (hev _).symm)))

private theorem map_deltaTwo_to_deltaOne_of_vertices (f : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    (h₀ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ f = stdSimplex.δ (1 : Fin 2))
    (h₁ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ f = stdSimplex.δ (1 : Fin 2))
    (h₂ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ f = stdSimplex.δ (0 : Fin 2)) :
    f = stdSimplex.σ (0 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.objEquiv.injective
  ext j
  have hev (g : (Δ[2] : SSet.{u}) ⟶ Δ[1]) :
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom j =
        (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j) ≫ g))).toOrderHom 0 := by
    have hnat := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op)
      (SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u})))
    rw [SSet.yonedaEquiv_comp]
    change (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom j =
      (SSet.stdSimplex.objEquiv (g.app (op ⦋0⦌) ((Δ[2] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op (SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u})))))).toOrderHom 0
    rw [← ConcreteCategory.comp_apply, hnat]; rfl
  fin_cases j
  · have hσ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ stdSimplex.σ (0 : Fin 2) =
        stdSimplex.δ (1 : Fin 2) := by
      simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp]; congr 1; decide
    exact congrArg Fin.val ((hev f).trans ((congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom 0) (h₀.trans hσ.symm)).trans
      (hev _).symm))
  · have hσ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ stdSimplex.σ (0 : Fin 2) =
        stdSimplex.δ (1 : Fin 2) := by
      simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp]; congr 1; decide
    exact congrArg Fin.val ((hev f).trans ((congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom 0) (h₁.trans hσ.symm)).trans
      (hev _).symm))
  · have hσ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ stdSimplex.σ (0 : Fin 2) =
        stdSimplex.δ (0 : Fin 2) := by
      simp only [CosimplicialObject.δ, CosimplicialObject.σ, ← Functor.map_comp]; congr 1; decide
    exact congrArg Fin.val ((hev f).trans ((congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[1] =>
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom 0) (h₂.trans hσ.symm)).trans
      (hev _).symm))

private def twoPtIsoBoundaryOne :
    (ePt.{u} ⨿ ePt.{u}) ≅ ((boundary 1 : Subcomplex (Δ[1] : SSet.{u})) : SSet.{u}) :=
  let bd := (boundary 1 : Subcomplex (Δ[1] : SSet.{u}))
  let i₀ : ePt.{u} ⟶ (bd : SSet.{u}) :=
    Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
      intro d x hx
      rcases hx with ⟨y, rfl⟩
      rw [mem_boundary_iff_notMem_range]
      refine ⟨1, fun ⟨j, hj⟩ => ?_⟩
      have h0 : (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 2)).app d y)).toOrderHom j = 0 := by
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((stdSimplex.objEquiv y).toOrderHom j) = 0
        rw [Fin.eq_zero ((stdSimplex.objEquiv y).toOrderHom j)]; rfl
      change (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 2)).app d y)).toOrderHom j = 1 at hj
      rw [hj] at h0
      exact absurd h0 (by decide))
  let i₁ : ePt.{u} ⟶ (bd : SSet.{u}) :=
    Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
      intro d x hx
      rcases hx with ⟨y, rfl⟩
      rw [mem_boundary_iff_notMem_range]
      refine ⟨0, fun ⟨j, hj⟩ => ?_⟩
      have h1 : (stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 2)).app d y)).toOrderHom j = 1 := by
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((stdSimplex.objEquiv y).toOrderHom j) = 1
        rw [Fin.eq_zero ((stdSimplex.objEquiv y).toOrderHom j)]; rfl
      change (stdSimplex.objEquiv ((stdSimplex.δ (0 : Fin 2)).app d y)).toOrderHom j = 0 at hj
      rw [hj] at h1
      exact absurd h1 (by decide))
  let hom : (ePt.{u} ⨿ ePt.{u}) ⟶ (bd : SSet.{u}) := coprod.desc i₀ i₁
  let inv : (bd : SSet.{u}) ⟶ (ePt.{u} ⨿ ePt.{u}) :=
    { app d := ↾fun x =>
        if (stdSimplex.objEquiv x.val).toOrderHom 0 = 0 then
          (coprod.inl : ePt.{u} ⟶ ePt.{u} ⨿ ePt.{u}).app d
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
        else
          (coprod.inr : ePt.{u} ⟶ ePt.{u} ⨿ ePt.{u}).app d
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
      naturality {d d'} φ := by
        apply ConcreteCategory.hom_ext
        intro x
        have hconst : ∀ j : Fin (d.unop.len + 1),
            (stdSimplex.objEquiv x.val).toOrderHom j =
              (stdSimplex.objEquiv x.val).toOrderHom 0 := by
          obtain ⟨k, hk⟩ := (mem_boundary_iff_notMem_range x.val).1 x.property
          intro j
          fin_cases k
          · have h1 : ∀ t, (stdSimplex.objEquiv x.val).toOrderHom t = 1 := fun t => by
              have hne : (stdSimplex.objEquiv x.val).toOrderHom t ≠ 0 := fun h0 => hk ⟨t, h0⟩
              match hval : (stdSimplex.objEquiv x.val).toOrderHom t with
              | ⟨0, _⟩ => exact absurd hval hne
              | ⟨1, _⟩ => rfl
            rw [h1 j, h1 0]
          · have h0 : ∀ t, (stdSimplex.objEquiv x.val).toOrderHom t = 0 := fun t => by
              have hne : (stdSimplex.objEquiv x.val).toOrderHom t ≠ 1 := fun h1 => hk ⟨t, h1⟩
              match hval : (stdSimplex.objEquiv x.val).toOrderHom t with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => exact absurd hval hne
            rw [h0 j, h0 0]
        have hmap : (stdSimplex.objEquiv ((((bd : SSet.{u}).map φ) x).val)).toOrderHom 0 =
            (stdSimplex.objEquiv x.val).toOrderHom 0 := hconst (φ.unop.toOrderHom 0)
        change (if (stdSimplex.objEquiv ((((bd : SSet.{u}).map φ) x).val)).toOrderHom 0 = 0 then _ else _) =
          ((ePt.{u} ⨿ ePt.{u}).map φ) (if (stdSimplex.objEquiv x.val).toOrderHom 0 = 0 then _ else _)
        rw [hmap]
        by_cases h0 : (stdSimplex.objEquiv x.val).toOrderHom 0 = 0
        · simp only [h0, ↓reduceIte]
          have h := ConcreteCategory.congr_hom
            ((coprod.inl : ePt.{u} ⟶ ePt.{u} ⨿ ePt.{u}).naturality φ)
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
          have hx : ePt.map φ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) =
              stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
            stdSimplex.objEquiv.injective (by ext j; simp [Fin.eq_zero])
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx] at h
          exact h
        · simp only [h0, ↓reduceIte]
          have h := ConcreteCategory.congr_hom
            ((coprod.inr : ePt.{u} ⟶ ePt.{u} ⨿ ePt.{u}).naturality φ)
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
          have hx : ePt.map φ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) =
              stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
            stdSimplex.objEquiv.injective (by ext j; simp [Fin.eq_zero])
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx] at h
          exact h }
  { hom := hom
    inv := inv
    hom_inv_id := by
      apply coprod.hom_ext
      · rw [Category.comp_id, coprod.inl_desc_assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        have hx : x = stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
          stdSimplex.objEquiv.injective (by ext j; simp [Fin.eq_zero])
        subst hx
        have h0 : (stdSimplex.objEquiv (i₀.app d
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))).val).toOrderHom 0 = 0 := by
          change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
            ((stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm
              (SimplexCategory.const _ _ 0))).toOrderHom 0) = 0
          rw [Equiv.apply_symm_apply]; rfl
        change (if (stdSimplex.objEquiv (i₀.app d
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))).val).toOrderHom 0 = 0 then
            (coprod.inl : ePt.{u} ⟶ ePt.{u} ⨿ ePt.{u}).app d
              (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
            else (coprod.inr : ePt.{u} ⟶ ePt.{u} ⨿ ePt.{u}).app d
              (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) = _
        simp only [h0, ↓reduceIte]
      · rw [Category.comp_id, coprod.inr_desc_assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        have hx : x = stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
          stdSimplex.objEquiv.injective (by ext j; simp [Fin.eq_zero])
        subst hx
        have h1 : (stdSimplex.objEquiv (i₁.app d
            (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))).val).toOrderHom 0 = 1 := by
          change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
            ((stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm
              (SimplexCategory.const d.unop ⦋0⦌ 0))).toOrderHom 0) = 1
          rw [Equiv.apply_symm_apply]; rfl
        change (if (stdSimplex.objEquiv (i₁.app d
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))).val).toOrderHom 0 = 0 then
            (coprod.inl : ePt.{u} ⟶ ePt.{u} ⨿ ePt.{u}).app d
              (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
            else (coprod.inr : ePt.{u} ⟶ ePt.{u} ⨿ ePt.{u}).app d
              (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) = _
        have h1ne : (stdSimplex.objEquiv (i₁.app d
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))).val).toOrderHom 0 ≠ 0 := by
          rw [h1]; decide
        simp only [h1ne, ↓reduceIte]
    inv_hom_id := by
      apply (cancel_mono bd.ι).1
      rw [Category.id_comp, Category.assoc]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      obtain ⟨k, hk⟩ := (mem_boundary_iff_notMem_range x.val).1 x.property
      fin_cases k
      · have h1 : ∀ t, (stdSimplex.objEquiv x.val).toOrderHom t = 1 := fun t => by
          have hne : (stdSimplex.objEquiv x.val).toOrderHom t ≠ 0 := fun h0 => hk ⟨t, h0⟩
          match hval : (stdSimplex.objEquiv x.val).toOrderHom t with
          | ⟨0, _⟩ => exact absurd hval hne
          | ⟨1, _⟩ => rfl
        have h10 : (stdSimplex.objEquiv x.val).toOrderHom 0 ≠ 0 := by rw [h1 0]; decide
        have hr : (hom ≫ bd.ι).app d (inv.app d x) =
            (stdSimplex.δ (0 : Fin 2)).app d
              (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) := by
          change (hom ≫ bd.ι).app d (if (stdSimplex.objEquiv x.val).toOrderHom 0 = 0 then _ else _) = _
          simp only [h10, ↓reduceIte]
          have hc := ConcreteCategory.congr_hom
            (congr_app (coprod.inr_desc_assoc i₀ i₁ bd.ι) d)
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
          exact hc.trans (ConcreteCategory.congr_hom
            (congr_app (Subcomplex.lift_ι _ _) d) _)
        change (hom ≫ bd.ι).app d (inv.app d x) = x.val
        rw [hr]
        apply stdSimplex.objEquiv.injective
        ext t
        have hδ : (stdSimplex.objEquiv.{u} ((stdSimplex.δ (0 : Fin 2)).app d
            ((stdSimplex.objEquiv.{u}).symm (SimplexCategory.const _ _ 0)))).toOrderHom t = 1 := by
          change (SimplexCategory.δ (0 : Fin 2)).toOrderHom
            ((stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm
              (SimplexCategory.const _ _ 0))).toOrderHom t) = 1
          rw [Equiv.apply_symm_apply]; rfl
        exact congrArg Fin.val (hδ.trans (h1 t).symm)
      · have h0 : ∀ t, (stdSimplex.objEquiv x.val).toOrderHom t = 0 := fun t => by
          have hne : (stdSimplex.objEquiv x.val).toOrderHom t ≠ 1 := fun h1 => hk ⟨t, h1⟩
          match hval : (stdSimplex.objEquiv x.val).toOrderHom t with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => exact absurd hval hne
        have h00 : (stdSimplex.objEquiv x.val).toOrderHom 0 = 0 := h0 0
        have hl : (hom ≫ bd.ι).app d (inv.app d x) =
            (stdSimplex.δ (1 : Fin 2)).app d
              (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) := by
          change (hom ≫ bd.ι).app d (if (stdSimplex.objEquiv x.val).toOrderHom 0 = 0 then _ else _) = _
          simp only [h00, ↓reduceIte]
          have hc := ConcreteCategory.congr_hom
            (congr_app (coprod.inl_desc_assoc i₀ i₁ bd.ι) d)
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
          exact hc.trans (ConcreteCategory.congr_hom
            (congr_app (Subcomplex.lift_ι _ _) d) _)
        change (hom ≫ bd.ι).app d (inv.app d x) = x.val
        rw [hl]
        apply stdSimplex.objEquiv.injective
        ext t
        have hδ : (stdSimplex.objEquiv.{u} ((stdSimplex.δ (1 : Fin 2)).app d
            ((stdSimplex.objEquiv.{u}).symm (SimplexCategory.const _ _ 0)))).toOrderHom t = 0 := by
          change (SimplexCategory.δ (1 : Fin 2)).toOrderHom
            ((stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm
              (SimplexCategory.const _ _ 0))).toOrderHom t) = 0
          rw [Equiv.apply_symm_apply]; rfl
        exact congrArg Fin.val (hδ.trans (h0 t).symm) }

private theorem twoPtIsoBoundaryOne_inl :
    (coprod.inl : ePt.{u} ⟶ ePt.{u} ⨿ ePt.{u}) ≫
      twoPtIsoBoundaryOne.{u}.hom ≫ (boundary 1 : Subcomplex (Δ[1] : SSet.{u})).ι =
    stdSimplex.δ (1 : Fin 2) := by
  dsimp only [twoPtIsoBoundaryOne]
  rw [coprod.inl_desc_assoc, Subcomplex.lift_ι]

private theorem twoPtIsoBoundaryOne_inr :
    (coprod.inr : ePt.{u} ⟶ ePt.{u} ⨿ ePt.{u}) ≫
      twoPtIsoBoundaryOne.{u}.hom ≫ (boundary 1 : Subcomplex (Δ[1] : SSet.{u})).ι =
    stdSimplex.δ (0 : Fin 2) := by
  dsimp only [twoPtIsoBoundaryOne]
  rw [coprod.inr_desc_assoc, Subcomplex.lift_ι]

set_option maxHeartbeats 1500000 in
/-- Right cancellation of a `p`-Cartesian edge over `𝟙 Δ[1]` in an inner
fibration `p : E ⟶ Δ[1]`: if two edges `u, v : Edge a b` in the `0`-fiber
`E₀ = pullback p (δ 1)` become equal in `HomotopyCategory E` after
postcomposing with a `p`-Cartesian edge `r` over `𝟙 Δ[1]`, then
`HomotopyCategory.homMk u = HomotopyCategory.homMk v` in `HomotopyCategory E₀`. -/
theorem fiber_edge_cancel_isCartesianEdge {E : SSet.{u}}
    (p : E ⟶ (Δ[1] : SSet.{u})) [InnerFibration p]
    {a b : (pullback p (stdSimplex.δ (1 : Fin 2))) _⦋0⦌}
    (u v : Edge a b)
    {c : E _⦋0⦌} (r : Edge ((pullback.fst p (stdSimplex.δ (1 : Fin 2))).app _ b) c)
    (hr_base : SSet.yonedaEquiv.symm r.edge ≫ p = 𝟙 (Δ[1] : SSet.{u}))
    (hr_cart : IsCartesianEdge p (SSet.yonedaEquiv.symm r.edge))
    (heq : HomotopyCategory.homMk (u.map (pullback.fst p (stdSimplex.δ (1 : Fin 2)))) ≫
        HomotopyCategory.homMk r =
      HomotopyCategory.homMk (v.map (pullback.fst p (stdSimplex.δ (1 : Fin 2)))) ≫
        HomotopyCategory.homMk r) :
    HomotopyCategory.homMk u = HomotopyCategory.homMk v := by
  let ι₀ := pullback.fst p (stdSimplex.δ (1 : Fin 2))
  let : E.Quasicategory := quasicategory_of_innerFibration p
  let : InnerFibration (pullback.snd p (stdSimplex.δ (1 : Fin 2))) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback p (stdSimplex.δ (1 : Fin 2)))
      ((innerFibration_iff p).1 inferInstance))
  let : (pullback p (stdSimplex.δ (1 : Fin 2))).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (stdSimplex.δ (1 : Fin 2)))
  obtain ⟨d, ⟨cu⟩⟩ := exists_compStruct_of_edges (u.map ι₀) r
  have hv_comp : HomotopyCategory.homMk (v.map ι₀) ≫ HomotopyCategory.homMk r =
      HomotopyCategory.homMk d := heq.symm.trans (HomotopyCategory.homMk_comp_homMk cu)
  obtain ⟨cv⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hv_comp
  let f_r : (Δ[1] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm r.edge
  let σu : (Δ[2] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm cu.simplex
  let σv : (Δ[2] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm cv.simplex
  have hσu₀ : stdSimplex.δ (0 : Fin 3) ≫ σu = f_r := by
    dsimp only [σu, f_r]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm cu.d₀
  have hσv₀ : stdSimplex.δ (0 : Fin 3) ≫ σv = f_r := by
    dsimp only [σv, f_r]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm cv.d₀
  have hσu₁ : stdSimplex.δ (1 : Fin 3) ≫ σu = SSet.yonedaEquiv.symm d.edge := by
    dsimp only [σu]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm cu.d₁
  have hσv₁ : stdSimplex.δ (1 : Fin 3) ≫ σv = SSet.yonedaEquiv.symm d.edge := by
    dsimp only [σv]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm cv.d₁
  have hσu₂ : stdSimplex.δ (2 : Fin 3) ≫ σu = SSet.yonedaEquiv.symm u.edge ≫ ι₀ := by
    dsimp only [σu]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm cu.d₂
  have hσv₂ : stdSimplex.δ (2 : Fin 3) ≫ σv = SSet.yonedaEquiv.symm v.edge ≫ ι₀ := by
    dsimp only [σv]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm cv.d₂
  have hinr01 : HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
      (simplicialJoinStdIso 0 1).hom = stdSimplex.δ (0 : Fin 3) := by
    rw [simplicialJoinStdIso_inr]
    simp only [CosimplicialObject.δ]; congr 1; decide
  let xu : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory f_r :=
    (simplicialOvercategoryHomEquiv f_r (Δ[0] : SSet.{u})).symm
      ⟨(simplicialJoinStdIso 0 1).hom ≫ σu, by rw [← Category.assoc, hinr01, hσu₀]⟩
  let xv : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory f_r :=
    (simplicialOvercategoryHomEquiv f_r (Δ[0] : SSet.{u})).symm
      ⟨(simplicialJoinStdIso 0 1).hom ≫ σv, by rw [← Category.assoc, hinr01, hσv₀]⟩
  have hσ_base (σ : (Δ[2] : SSet.{u}) ⟶ E)
      (h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = f_r)
      (h₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm u.edge ≫ ι₀ ∨
            stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm v.edge ≫ ι₀) :
      σ ≫ p = stdSimplex.σ (0 : Fin 2) := by
    apply map_deltaTwo_to_deltaOne_of_vertices
    · have h0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide
      rw [h0, Category.assoc]
      rcases h₂ with h₂ | h₂ <;>
        rw [reassoc_of% h₂, pullback.condition, ← Category.assoc, ← Category.assoc] <;>
        exact (congrArg (· ≫ stdSimplex.δ (1 : Fin 2))
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
    · have h1 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide
      rw [h1, Category.assoc]
      rcases h₂ with h₂ | h₂ <;>
        rw [reassoc_of% h₂, pullback.condition, ← Category.assoc, ← Category.assoc] <;>
        exact (congrArg (· ≫ stdSimplex.δ (1 : Fin 2))
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
    · have h2 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide
      rw [h2, Category.assoc, reassoc_of% h₀, hr_base, Category.comp_id]
  let cmp := simplicialOvercategoryRelativeComparison (stdSimplex.δ (0 : Fin 2)) f_r p
  have hsame : xu ≫ cmp = xv ≫ cmp := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      dsimp only [cmp]
      rw [simplicialOvercategoryRelativeComparison_fst]
      apply (simplicialOvercategoryHomEquiv (stdSimplex.δ (0 : Fin 2) ≫ f_r) _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_restrict,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
      rw [CategoryTheory.Functor.map_id stdSimplex ⦋0⦌] at hnat
      rw [← Category.assoc, ← Category.assoc]
      have h00 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
          (simplicialJoinStdIso 0 1).hom =
          (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
        refine hnat.trans ?_
        congr 1; apply congrArg stdSimplex.map; decide
      rw [h00, Category.assoc, Category.assoc, hσu₁, hσv₁]
    · rw [Category.assoc, Category.assoc]
      dsimp only [cmp]
      rw [simplicialOvercategoryRelativeComparison_snd]
      apply (simplicialOvercategoryHomEquiv (f_r ≫ p) _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_postcomp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, Category.assoc,
        hσ_base σu hσu₀ (Or.inl hσu₂), hσ_base σv hσv₀ (Or.inr hσv₂)]
  let bd := (boundary 1 : Subcomplex (Δ[1] : SSet.{u}))
  let bdIso := twoPtIsoBoundaryOne.{u}
  let topMap : (bd : SSet.{u}) ⟶ simplicialOvercategory f_r :=
    bdIso.inv ≫ coprod.desc xu xv
  let botMap : (Δ[1] : SSet.{u}) ⟶ relativeSimplicialOvercategory (stdSimplex.δ (0 : Fin 2)) f_r p :=
    SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ xu ≫ cmp
  let sq : CommSq topMap bd.ι cmp botMap := ⟨by
    apply (cancel_epi bdIso.hom).1
    apply coprod.hom_ext
    · simp only [topMap, botMap, Category.assoc]
      rw [Iso.hom_inv_id_assoc, coprod.inl_desc_assoc,
        show coprod.inl ≫ bdIso.hom ≫ bd.ι ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ xu ≫ cmp =
          (coprod.inl ≫ bdIso.hom ≫ bd.ι) ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ xu ≫ cmp by
          simp only [Category.assoc],
        twoPtIsoBoundaryOne_inl, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.isTerminalObj₀.from _ =
          𝟙 (Δ[0] : SSet.{u}) from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
    · simp only [topMap, botMap, Category.assoc]
      rw [Iso.hom_inv_id_assoc, coprod.inr_desc_assoc,
        show coprod.inr ≫ bdIso.hom ≫ bd.ι ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ xu ≫ cmp =
          (coprod.inr ≫ bdIso.hom ≫ bd.ι) ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ xu ≫ cmp by
          simp only [Category.assoc],
        twoPtIsoBoundaryOne_inr, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.isTerminalObj₀.from _ =
          𝟙 (Δ[0] : SSet.{u}) from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, hsame]⟩
  let : sq.HasLift := (hr_cart bd.ι ⟨1⟩).sq_hasLift sq
  let H : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory f_r := sq.lift
  have hH_δ₁ : stdSimplex.δ (1 : Fin 2) ≫ H = xu := by
    rw [← twoPtIsoBoundaryOne_inl, Category.assoc, Category.assoc, sq.fac_left]
    dsimp only [topMap]
    rw [Iso.hom_inv_id_assoc, coprod.inl_desc]
  have hH_δ₀ : stdSimplex.δ (0 : Fin 2) ≫ H = xv := by
    rw [← twoPtIsoBoundaryOne_inr, Category.assoc, Category.assoc, sq.fac_left]
    dsimp only [topMap]
    rw [Iso.hom_inv_id_assoc, coprod.inr_desc]
  let H_b : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (stdSimplex.δ (1 : Fin 2) ≫ f_r) :=
    H ≫ simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) rfl
  let τ : (Δ[2] : SSet.{u}) ⟶ E :=
    (simplicialJoinStdIso 1 0).inv ≫
      (simplicialOvercategoryHomEquiv (stdSimplex.δ (1 : Fin 2) ≫ f_r) (Δ[1] : SSet.{u}) H_b).val
  have hτ_δ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.const (ι₀.app _ a) := by
    have hinl10 : HigherToposTheory.simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (simplicialJoinStdIso 1 0).hom = stdSimplex.δ (2 : Fin 3) := by
      rw [simplicialJoinStdIso_inl]
      simp only [CosimplicialObject.δ]; congr 1; decide
    rw [← hinl10, Category.assoc, Iso.hom_inv_id_assoc]
    change HigherToposTheory.simplicialJoinInl _ _ ≫
        (simplicialOvercategoryHomEquiv _ _ H_b).val = _
    rw [← simplicialOvercategoryProjection_homEquiv]
    dsimp only [H_b]
    rw [Category.assoc, simplicialOvercategoryRestrict_projection]
    have hproj_cmp : simplicialOvercategoryProjection f_r =
        cmp ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection (stdSimplex.δ (0 : Fin 2) ≫ f_r) := by
      dsimp only [cmp]
      rw [simplicialOvercategoryRelativeComparison_fst_assoc,
        simplicialOvercategoryRestrict_projection]
    rw [hproj_cmp, ← Category.assoc H cmp, sq.fac_right]
    dsimp only [botMap]
    rw [Category.assoc, Category.assoc, ← hproj_cmp, simplicialOvercategoryProjection_homEquiv]
    have hxu_proj : HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        (simplicialOvercategoryHomEquiv f_r (Δ[0] : SSet.{u}) xu).val = pointClass (ι₀.app _ a) := by
      rw [Equiv.apply_symm_apply, ← Category.assoc]
      have hinl01 : HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫
          (simplicialJoinStdIso 0 1).hom = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        rw [simplicialJoinStdIso_inl]
        simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide
      rw [hinl01, Category.assoc, hσu₂, ← Category.assoc, u.δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    rw [hxu_proj, SSet.comp_const]
  have hτ_face (j : Fin 2) (σ : (Δ[2] : SSet.{u}) ⟶ E)
      (hσ : (simplicialOvercategoryHomEquiv f_r (Δ[0] : SSet.{u}) (stdSimplex.δ j ≫ H)).val =
        (simplicialJoinStdIso 0 1).hom ≫ σ) :
      stdSimplex.δ j.castSucc ≫ τ = stdSimplex.δ (2 : Fin 3) ≫ σ := by
    have hnat₁ := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ j) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id stdSimplex ⦋0⦌] at hnat₁
    have hnat₂ := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id stdSimplex ⦋0⦌] at hnat₂
    have h1 : (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ j.castSucc =
        simplicialJoinBifunctor.map (stdSimplex.δ j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso 1 0).hom := by
      refine Eq.trans ?_ hnat₁.symm
      congr 1; fin_cases j <;> (apply congrArg stdSimplex.map; decide)
    have h2 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (2 : Fin 3) := by
      refine hnat₂.trans ?_
      congr 1; apply congrArg stdSimplex.map; decide
    apply (cancel_epi (simplicialJoinStdIso 0 0).hom).1
    rw [← Category.assoc, h1, Category.assoc]
    dsimp only [τ]
    rw [Iso.hom_inv_id_assoc, ← simplicialOvercategoryHomEquiv_naturality]
    dsimp only [H_b]
    rw [← Category.assoc, simplicialOvercategoryHomEquiv_restrict, hσ, ← Category.assoc, h2,
      Category.assoc]
  have hτ_δ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm u.edge ≫ ι₀ := by
    have := hτ_face 1 σu (by rw [hH_δ₁, Equiv.apply_symm_apply])
    exact this.trans hσu₂
  have hτ_δ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm v.edge ≫ ι₀ := by
    have := hτ_face 0 σv (by rw [hH_δ₀, Equiv.apply_symm_apply])
    exact this.trans hσv₂
  have hτ_base : τ ≫ p = SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
    apply map_to_deltaOne_const_zero
    intro k
    fin_cases k
    · have h0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
        simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide
      change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) ≫ τ ≫ p = stdSimplex.δ (1 : Fin 2)
      rw [h0, Category.assoc, reassoc_of% hτ_δ₁, pullback.condition, ← Category.assoc,
        ← Category.assoc]
      exact (congrArg (· ≫ stdSimplex.δ (1 : Fin 2))
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
    · have h1 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide
      change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ τ ≫ p = stdSimplex.δ (1 : Fin 2)
      rw [h1, Category.assoc, reassoc_of% hτ_δ₀, pullback.condition, ← Category.assoc,
        ← Category.assoc]
      exact (congrArg (· ≫ stdSimplex.δ (1 : Fin 2))
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
    · have h2 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide
      change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ τ ≫ p = stdSimplex.δ (1 : Fin 2)
      rw [h2, Category.assoc, reassoc_of% hτ_δ₀, pullback.condition, ← Category.assoc,
        ← Category.assoc]
      exact (congrArg (· ≫ stdSimplex.δ (1 : Fin 2))
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
  let τ₀ : (Δ[2] : SSet.{u}) ⟶ pullback p (stdSimplex.δ (1 : Fin 2)) :=
    pullback.lift τ (SSet.stdSimplex.isTerminalObj₀.from _) hτ_base
  have hτ₀_comp : Edge.CompStruct (Edge.id a) v u :=
    compStructOfFaces τ₀
      (by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hτ_δ₂]
          have hid : edgeMap (Edge.id a) = SSet.const a := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
              stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
          rw [hid, SSet.const_comp]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hτ_δ₀]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hτ_δ₁]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hres := HomotopyCategory.homMk_comp_homMk hτ₀_comp
  rw [HomotopyCategory.homMk_id, Category.id_comp] at hres
  exact hres.symm

set_option maxHeartbeats 1500000 in
/-- Comparing two squares `S₁, S₂ : Δ[1] ⊗ Δ[1] ⟶ E` in an inner fibration
`p : E ⟶ Δ[1]` over `snd Δ[1] Δ[1]`: if their left edges agree, their top edges
agree in `HomotopyCategory E₁`, and their right edges are both `p`-Cartesian,
then there is an isomorphism `φ : x₁ ≅ x₂` in `HomotopyCategory E₀` such that
`HomotopyCategory.homMk b₁ ≫ φ.hom = HomotopyCategory.homMk b₂`. -/
theorem exists_edgeComparison_of_cartesianSquare {E : SSet.{u}}
    (p : E ⟶ (Δ[1] : SSet.{u})) [InnerFibration p]
    (S₁ S₂ : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E)
    (hS₁ : S₁ ≫ p = snd (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}))
    (hS₂ : S₂ ≫ p = snd (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}))
    {a x₁ x₂ : (pullback p (stdSimplex.δ (1 : Fin 2))) _⦋0⦌}
    {a' y : (pullback p (stdSimplex.δ (0 : Fin 2))) _⦋0⦌}
    (b₁ : Edge a x₁) (b₂ : Edge a x₂)
    (t₁ t₂ : Edge a' y)
    (hb₁ : SSet.ι₀ ≫ S₁ = SSet.yonedaEquiv.symm b₁.edge ≫ pullback.fst p (stdSimplex.δ (1 : Fin 2)))
    (hb₂ : SSet.ι₀ ≫ S₂ = SSet.yonedaEquiv.symm b₂.edge ≫ pullback.fst p (stdSimplex.δ (1 : Fin 2)))
    (ht₁ : SSet.ι₁ ≫ S₁ = SSet.yonedaEquiv.symm t₁.edge ≫ pullback.fst p (stdSimplex.δ (0 : Fin 2)))
    (ht₂ : SSet.ι₁ ≫ S₂ = SSet.yonedaEquiv.symm t₂.edge ≫ pullback.fst p (stdSimplex.δ (0 : Fin 2)))
    (hleft : leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ S₁ =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ S₂)
    (hr₁ : IsCartesianEdge p (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ S₁))
    (hr₂ : IsCartesianEdge p (leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ S₂))
    (htop : HomotopyCategory.homMk t₁ = HomotopyCategory.homMk t₂) :
    ∃ φ : HomotopyCategory.mk x₁ ≅ HomotopyCategory.mk x₂,
      HomotopyCategory.homMk b₁ ≫ φ.hom = HomotopyCategory.homMk b₂ := by
  let ι₀ := pullback.fst p (stdSimplex.δ (1 : Fin 2))
  let ι₁ := pullback.fst p (stdSimplex.δ (0 : Fin 2))
  let : E.Quasicategory := quasicategory_of_innerFibration p
  let : InnerFibration (pullback.snd p (stdSimplex.δ (1 : Fin 2))) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback p (stdSimplex.δ (1 : Fin 2)))
      ((innerFibration_iff p).1 inferInstance))
  let : (pullback p (stdSimplex.δ (1 : Fin 2))).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (stdSimplex.δ (1 : Fin 2)))
  let r₁_map := leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ S₁
  let r₂_map := leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ S₂
  let l_map := leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ S₁
  have hr₁_base : r₁_map ≫ p = 𝟙 (Δ[1] : SSet.{u}) := by
    dsimp only [r₁_map]
    rw [Category.assoc, hS₁, leftCylinderEndpoint, lift_snd]
  have hr₂_base : r₂_map ≫ p = 𝟙 (Δ[1] : SSet.{u}) := by
    dsimp only [r₂_map]
    rw [Category.assoc, hS₂, leftCylinderEndpoint, lift_snd]
  have hr_src (S : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E)
      {x : (pullback p (stdSimplex.δ (1 : Fin 2))) _⦋0⦌} (b : Edge a x)
      (hb : SSet.ι₀ ≫ S = SSet.yonedaEquiv.symm b.edge ≫ ι₀) :
      stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ S =
        pointClass (ι₀.app _ x) := by
    rw [← Category.assoc,
      show stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₀ by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [leftCylinderEndpoint, SSet.ι₀, stdSimplex.δ_zero_eq_const,
            stdSimplex.δ_one_eq_const, SSet.comp_const],
      Category.assoc, hb, ← Category.assoc, b.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have hr_tgt (S : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E) (t : Edge a' y)
      (ht : SSet.ι₁ ≫ S = SSet.yonedaEquiv.symm t.edge ≫ ι₁) :
      stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ S =
        pointClass (ι₁.app _ y) := by
    rw [← Category.assoc,
      show stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁ by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [leftCylinderEndpoint, SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const],
      Category.assoc, ht, ← Category.assoc, t.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have hl_src : stdSimplex.δ (1 : Fin 2) ≫ l_map = pointClass (ι₀.app _ a) := by
    dsimp only [l_map]
    rw [← Category.assoc,
      show stdSimplex.δ (1 : Fin 2) ≫ leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₀ by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [leftCylinderEndpoint, SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const],
      Category.assoc, hb₁, ← Category.assoc, b₁.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have hl_tgt : stdSimplex.δ (0 : Fin 2) ≫ l_map = pointClass (ι₁.app _ a') := by
    dsimp only [l_map]
    rw [← Category.assoc,
      show stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [leftCylinderEndpoint, SSet.ι₁, stdSimplex.δ_zero_eq_const,
            stdSimplex.δ_one_eq_const, SSet.comp_const],
      Category.assoc, ht₁, ← Category.assoc, t₁.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  let r₁ : Edge (ι₀.app _ x₁) (ι₁.app _ y) :=
    edgeOfMap r₁_map (hr_src S₁ b₁ hb₁) (hr_tgt S₁ t₁ ht₁)
  let r₂ : Edge (ι₀.app _ x₂) (ι₁.app _ y) :=
    edgeOfMap r₂_map (hr_src S₂ b₂ hb₂) (hr_tgt S₂ t₂ ht₂)
  let el : Edge (ι₀.app _ a) (ι₁.app _ a') :=
    edgeOfMap l_map hl_src hl_tgt
  obtain ⟨tri₁₂, h12₀, h12₁, h12p⟩ := exists_triangle_of_isCartesianEdge p hr₂
    ((hr_tgt S₂ t₂ ht₂).trans (hr_tgt S₁ t₁ ht₁).symm) (hr₂_base.trans hr₁_base.symm)
  obtain ⟨tri₂₁, h21₀, h21₁, h21p⟩ := exists_triangle_of_isCartesianEdge p hr₁
    ((hr_tgt S₁ t₁ ht₁).trans (hr_tgt S₂ t₂ ht₂).symm) (hr₁_base.trans hr₂_base.symm)
  have h12_base : (stdSimplex.δ (2 : Fin 3) ≫ tri₁₂) ≫ p =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
    rw [Category.assoc, h12p, hr₁_base, Category.comp_id, stdSimplex_δ_two_comp_σ_zero]
    exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h21_base : (stdSimplex.δ (2 : Fin 3) ≫ tri₂₁) ≫ p =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
    rw [Category.assoc, h21p, hr₂_base, Category.comp_id, stdSimplex_δ_two_comp_σ_zero]
    exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let φ_map : (Δ[1] : SSet.{u}) ⟶ pullback p (stdSimplex.δ (1 : Fin 2)) :=
    pullback.lift (stdSimplex.δ (2 : Fin 3) ≫ tri₁₂)
      (SSet.stdSimplex.isTerminalObj₀.from _) h12_base
  let ψ_map : (Δ[1] : SSet.{u}) ⟶ pullback p (stdSimplex.δ (1 : Fin 2)) :=
    pullback.lift (stdSimplex.δ (2 : Fin 3) ≫ tri₂₁)
      (SSet.stdSimplex.isTerminalObj₀.from _) h21_base
  have hφ_src : stdSimplex.δ (1 : Fin 2) ≫ φ_map = pointClass x₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) by
          simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide,
        Category.assoc, h12₁, hr_src S₁ b₁ hb₁, SSet.const_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hφ_tgt : stdSimplex.δ (0 : Fin 2) ≫ φ_map = pointClass x₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) by
          simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide,
        Category.assoc, h12₀, hr_src S₂ b₂ hb₂, SSet.const_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hψ_src : stdSimplex.δ (1 : Fin 2) ≫ ψ_map = pointClass x₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) by
          simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide,
        Category.assoc, h21₁, hr_src S₂ b₂ hb₂, SSet.const_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hψ_tgt : stdSimplex.δ (0 : Fin 2) ≫ ψ_map = pointClass x₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) by
          simp only [CosimplicialObject.δ, ← CategoryTheory.Functor.map_comp]; congr 1; decide,
        Category.assoc, h21₀, hr_src S₁ b₁ hb₁, SSet.const_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let φ_edge : Edge x₁ x₂ := edgeOfMap φ_map hφ_src hφ_tgt
  let ψ_edge : Edge x₂ x₁ := edgeOfMap ψ_map hψ_src hψ_tgt
  have hφ_comp : HomotopyCategory.homMk (φ_edge.map ι₀) ≫ HomotopyCategory.homMk r₂ =
      HomotopyCategory.homMk r₁ :=
    HomotopyCategory.homMk_comp_homMk
      (compStructOfFaces tri₁₂
        (by
          change stdSimplex.δ (2 : Fin 3) ≫ tri₁₂ = SSet.yonedaEquiv.symm (φ_edge.map ι₀).edge
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, edgeOfMap_edge]
          exact (pullback.lift_fst _ _ _).symm)
        (h12₀.trans (edgeOfMap_edge _ _ _).symm)
        (h12₁.trans (edgeOfMap_edge _ _ _).symm))
  have hψ_comp : HomotopyCategory.homMk (ψ_edge.map ι₀) ≫ HomotopyCategory.homMk r₁ =
      HomotopyCategory.homMk r₂ :=
    HomotopyCategory.homMk_comp_homMk
      (compStructOfFaces tri₂₁
        (by
          change stdSimplex.δ (2 : Fin 3) ≫ tri₂₁ = SSet.yonedaEquiv.symm (ψ_edge.map ι₀).edge
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, edgeOfMap_edge]
          exact (pullback.lift_fst _ _ _).symm)
        (h21₀.trans (edgeOfMap_edge _ _ _).symm)
        (h21₁.trans (edgeOfMap_edge _ _ _).symm))
  obtain ⟨φψ, ⟨cφψ⟩⟩ := exists_compStruct_of_edges φ_edge ψ_edge
  obtain ⟨ψφ, ⟨cψφ⟩⟩ := exists_compStruct_of_edges ψ_edge φ_edge
  have hφψ_id : HomotopyCategory.homMk φ_edge ≫ HomotopyCategory.homMk ψ_edge =
      𝟙 (HomotopyCategory.mk x₁) := by
    rw [HomotopyCategory.homMk_comp_homMk cφψ, ← HomotopyCategory.homMk_id x₁]
    refine fiber_edge_cancel_isCartesianEdge p φψ (Edge.id x₁) r₁
      (by rw [edgeOfMap_edge]; exact hr₁_base)
      (by rw [edgeOfMap_edge]; exact hr₁) ?_
    rw [← HomotopyCategory.homMk_comp_homMk (cφψ.map ι₀), Category.assoc, hψ_comp, hφ_comp,
      show (Edge.id x₁).map ι₀ = Edge.id (ι₀.app _ x₁) from Edge.map_id x₁ ι₀,
      HomotopyCategory.homMk_id, Category.id_comp]
  have hψφ_id : HomotopyCategory.homMk ψ_edge ≫ HomotopyCategory.homMk φ_edge =
      𝟙 (HomotopyCategory.mk x₂) := by
    rw [HomotopyCategory.homMk_comp_homMk cψφ, ← HomotopyCategory.homMk_id x₂]
    refine fiber_edge_cancel_isCartesianEdge p ψφ (Edge.id x₂) r₂
      (by rw [edgeOfMap_edge]; exact hr₂_base)
      (by rw [edgeOfMap_edge]; exact hr₂) ?_
    rw [← HomotopyCategory.homMk_comp_homMk (cψφ.map ι₀), Category.assoc, hφ_comp, hψ_comp,
      show (Edge.id x₂).map ι₀ = Edge.id (ι₀.app _ x₂) from Edge.map_id x₂ ι₀,
      HomotopyCategory.homMk_id, Category.id_comp]
  let φ : HomotopyCategory.mk x₁ ≅ HomotopyCategory.mk x₂ :=
    { hom := HomotopyCategory.homMk φ_edge
      inv := HomotopyCategory.homMk ψ_edge
      hom_inv_id := hφψ_id
      inv_hom_id := hψφ_id }
  obtain ⟨b₁φ, ⟨cb₁φ⟩⟩ := exists_compStruct_of_edges b₁ φ_edge
  refine ⟨φ, ?_⟩
  change HomotopyCategory.homMk b₁ ≫ HomotopyCategory.homMk φ_edge = HomotopyCategory.homMk b₂
  rw [HomotopyCategory.homMk_comp_homMk cb₁φ]
  refine fiber_edge_cancel_isCartesianEdge p b₁φ b₂ r₂
    (by rw [edgeOfMap_edge]; exact hr₂_base)
    (by rw [edgeOfMap_edge]; exact hr₂) ?_
  have hsq₁ : HomotopyCategory.homMk (b₁.map ι₀) ≫ HomotopyCategory.homMk r₁ =
      HomotopyCategory.homMk el ≫ HomotopyCategory.homMk (t₁.map ι₁) :=
    homMk_square_comm S₁ (b₁.map ι₀) r₁ el (t₁.map ι₁)
      (hb₁.trans (SSet.yonedaEquiv_symm_comp b₁.edge ι₀))
      (edgeOfMap_edge _ _ _).symm
      (edgeOfMap_edge _ _ _).symm
      (ht₁.trans (SSet.yonedaEquiv_symm_comp t₁.edge ι₁))
  have hsq₂ : HomotopyCategory.homMk (b₂.map ι₀) ≫ HomotopyCategory.homMk r₂ =
      HomotopyCategory.homMk el ≫ HomotopyCategory.homMk (t₂.map ι₁) :=
    homMk_square_comm S₂ (b₂.map ι₀) r₂ el (t₂.map ι₁)
      (hb₂.trans (SSet.yonedaEquiv_symm_comp b₂.edge ι₀))
      (edgeOfMap_edge _ _ _).symm
      (hleft.symm.trans (edgeOfMap_edge _ _ _).symm)
      (ht₂.trans (SSet.yonedaEquiv_symm_comp t₂.edge ι₁))
  have htop_E : HomotopyCategory.homMk (t₁.map ι₁) = HomotopyCategory.homMk (t₂.map ι₁) := by
    rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk, htop]
  rw [← HomotopyCategory.homMk_comp_homMk (cb₁φ.map ι₀), Category.assoc, hφ_comp, hsq₁,
    htop_E, ← hsq₂]

end CartesianSquareComparison

section ShiftedRestrictionEdgeAssembly

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "bσ" => strictChartVertex J' (strictHemisphereTarget p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)
local notation "dσ" => strictChartVertex J' (strictEvaluatedEquator p i)

set_option maxHeartbeats 2800000 in
/-- Shifted restriction-edge assembly theorem for arbitrary degree `i : ℕ`
without terminality: given a joint-final source `s`, a final target cone `w_b'`
over any vertex `b'` isomorphic to `bσ` via `φ`, and a target edge `L₁` from
`s ≫ fatHemisphereRestrictionInSlice eσ i` to `w_b'` over `k₁' : Edge aσ b'`
matching `representedEdge M.restriction ≫ φ`, construct a categorical-equivalence
target mark `T₀` with a prism from `s ≫ fatHemisphereRestrictionInSlice eσ i`
and discharge the full boundary comparison and lower marked restriction equality. -/
theorem exists_originalHemisphereBoundaryAssembly_of_shiftedRestrictionEdge
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct eσ τ}
    [Y.KanComplex] [Z.KanComplex]
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
    (υ : SphereTruncation (overcategoryVertex eσ) i)
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
    (b' : (boundarySlice eσ) _⦋0⦌)
    (φ : HomotopyCategory.mk bσ ≅ HomotopyCategory.mk b')
    (k₁' : Edge aσ b')
    (hk₁' : HomotopyCategory.homMk (representedEdge M.restriction) ≫ φ.hom =
      HomotopyCategory.homMk k₁')
    (w_b' : Over.mk (pointClass b') ⟶ fatHemisphereTargetInSlice eσ i)
    (hw_b' : SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b'.left ≫ fatTargetUnbased eσ i)))
    (L₁ : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left)
    (hL₁ : L₁ ≫ (fatHemisphereTargetInSlice eσ i).hom = SSet.yonedaEquiv.symm k₁'.edge)
    (hδ₁ : stdSimplex.δ 1 ≫ L₁ = (s ≫ fatHemisphereRestrictionInSlice eσ i).left)
    (hδ₀ : stdSimplex.δ 0 ≫ L₁ = w_b'.left) :
    let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
    ∃ (_hγ : IsIso γ)
      (equator : HomotopyCategory.mk dσ ≅ HomotopyCategory.mk (overcategoryVertex υ.evaluation))
      (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (u : pointRepresentable dσ ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (equatorMap : pointRepresentable dσ ⟶ nativeTargetCones eσ i)
      (S : pointRepresentable aσ ⟶ fatHemisphereSourceInSlice eσ i)
      (T : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
      (tAbs t : fatHemisphereTargetInSlice eσ i ⟶
        pointRepresentable (overcategoryVertex υ.evaluation))
      (L : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left)
      (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap eσ i τ P υ) M.restriction),
      let η := transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)
      categoricalEquivalences m.left ∧
      HasFixedSphereTransport σ p q i J' M.product m s ∧
      Nonempty (HemisphereChartPrism (chartIdentity aσ ≫ S) s) ∧
      Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice eσ i)
        (chartIdentity aσ ≫ M.restriction ≫ T)) ∧
      M.inclusion ≫ T = equatorMap ≫ nativeJoinedLeg eσ i ∧
      HomotopyCategory.homMk (representedEdge u) = equator.hom ∧
      nativeJoinedLeg eσ i ≫ tAbs = evaluatedSphereToRepresentable eσ i υ ∧
      thinToFatTargetInSlice eσ i ≫ t = (targetRepresentableComparisonData eσ i υ).val ∧
      projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
        projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs) ∧
      projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ t) ≫
          HomotopyCategory.homMk (υ.unit.map Qσ) =
        projectedRepresentedClass Qσ M.product ≫
          eqToHom (congrArg HomotopyCategory.mk
            (strictMateComponent_source σ p q (i := i) CX J' hJ').symm) ≫
          η.hom ≫ (mapHomotopyCategory F).map sphere.hom ≫
          HomotopyCategory.homMk (originalSphereUnit τ F) ≫
          HomotopyCategory.homMk B.boundary ∧
      L ≫ (fatHemisphereTargetInSlice eσ i).hom =
        SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
      stdSimplex.δ 1 ≫ L =
        (chartIdentity aσ ≫ S ≫ fatHemisphereRestrictionInSlice eσ i).left ∧
      stdSimplex.δ 0 ≫ L = (chartIdentity bσ ≫ T).left ∧
      Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
        (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) := by
  have hR := classifierTarget_rightFibrations eσ i
  obtain ⟨r_k, hr_k⟩ := exists_representedEdge_eq k₁'
  obtain ⟨T_b', hT_b'eq, ⟨K_wk⟩⟩ := exists_targetMark_of_markedRestrictionEdge eσ i r_k
    (s ≫ fatHemisphereRestrictionInSlice eσ i) w_b' L₁
    (hL₁.trans (congrArg (fun e ↦ SSet.yonedaEquiv.symm e.edge) hr_k.symm)) hδ₁ hδ₀
  have hT_b' : categoricalEquivalences T_b'.left :=
    (targetMark_categorical_iff_isHFinal eσ i υ T_b' w_b' hT_b'eq).2.1.2 hw_b'
  obtain ⟨Φ, hΦCat, hΦClass⟩ := exists_representedEquivalence_of_iso φ
  let T₀ : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i := Φ ≫ T_b'
  have hT₀ : categoricalEquivalences T₀.left :=
    categoricalEquivalences.comp_mem _ _ hΦCat hT_b'
  have hr_class : HomotopyCategory.homMk (readPoint (chartIdentity aσ ≫ r_k)) =
      HomotopyCategory.homMk (readPoint (chartIdentity aσ ≫ M.restriction ≫ Φ)) := by
    have h1 : HomotopyCategory.homMk (readPoint (chartIdentity aσ ≫ r_k)) =
        HomotopyCategory.homMk k₁' := by
      change HomotopyCategory.homMk (representedEdge r_k) = _
      exact congrArg HomotopyCategory.homMk hr_k
    have h2 : HomotopyCategory.homMk (readPoint (chartIdentity aσ ≫ M.restriction ≫ Φ)) =
        HomotopyCategory.homMk (representedEdge M.restriction) ≫
          HomotopyCategory.homMk (representedEdge Φ) := by
      obtain ⟨w₁⟩ := representedEdge_comp M.restriction Φ
      change HomotopyCategory.homMk (representedEdge (M.restriction ≫ Φ)) = _
      rw [← HomotopyCategory.homMk_comp_homMk w₁]
    rw [h1, h2, hΦClass]
    exact hk₁'.symm
  obtain ⟨K_rep⟩ := exists_pointRepresentablePrism_of_class
    (chartIdentity aσ ≫ r_k) (chartIdentity aσ ≫ M.restriction ≫ Φ) hr_class
  have K_wT : HemisphereChartPrism (chartIdentity aσ ≫ r_k ≫ T_b')
      (chartIdentity aσ ≫ M.restriction ≫ T₀) := by
    simpa only [T₀, Category.id_comp, Category.assoc] using K_rep.whisker (𝟙 _) T_b'
  obtain ⟨K₀⟩ := K_wk.transAtPoint hR K_wT
  exact exists_originalHemisphereBoundaryAssembly_of_targetMark σ p q i J' M s hs υ B
    CX CY hJ' sphere T₀ hT₀ K₀

end ShiftedRestrictionEdgeAssembly

end

end HigherToposTheory.RelativeHomotopyBoundary
