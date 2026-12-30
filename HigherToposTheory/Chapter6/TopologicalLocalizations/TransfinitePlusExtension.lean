module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusUnitFactorization
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafLocalization

import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafLocalization
import all HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlus
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Extension along plus-split arrows into the last stage of a transfinite plus construction

Let `κ` be a regular cardinal and let `T : [0, κ] ⟶ P(C)` be a transfinite plus construction:
the edges `T_β ⟶ T_{β+1}` are the plus units `u_{T_β}` and the limit stages are colimits. Step (b)
of the printed proof of
[HTT Proposition 6.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
(April 9, 2017, printed p. 583) asserts that `T_κ` is a sheaf.

Call an arrow `f : A ⟶ B` of `P(C)` *plus-split* if the plus unit `u_A : A ⟶ A†` extends along
`f` up to homotopy (`PlusSplit J f`). By HTT Remark 6.2.2.15 every covering monomorphism is
plus-split. This file proves, with no hypothesis on `J`, that every map `g : A ⟶ T_κ` extends along
a plus-split `f` as soon as `A` is `κ`-compact. The proof is the printed argument, applied to a
single map, and needs no coherence between different stages:

* by `κ`-compactness of `A`, `g` factors through a stage, `g ≃ ℓ_β ∘ g'` with `g' : A ⟶ T_β`;
* with `x : B ⟶ A†` and `x ∘ f ≃ u_A`, the map `v = ℓ_{β+1} ∘ g'† ∘ x` satisfies
  `v ∘ f ≃ ℓ_{β+1} ∘ g'† ∘ u_A ≃ ℓ_{β+1} ∘ u_{T_β} ∘ g' ≃ ℓ_β ∘ g' ≃ g`, by naturality of the plus
  unit and since `T_β ⟶ T_{β+1}` is `u_{T_β}`.

Locality of `T_κ` with respect to `i` is detected by this extension property along the arrows
`sphereLiftArrow i n`, `n ≥ 0` (`isEquivalenceEdge_representedEdge_of_sphereLiftArrow_extensions`).
At `n = 0` this arrow is `i`. Hence step (b), and HTT Proposition 6.2.2.7, follow once every
`sphereLiftArrow i n` is plus-split (`PlusSplitSpheres J`). The case `n = 0` is proved here. The
cases `n ≥ 1` (codiagonal-type arrows built from `i`) are proved downstream, in
`PlusInvertsHigherSpheres` and `SphereLiftCocone`, and HTT Proposition 6.2.2.7 is
`isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves` in
`SiteSheavesTopologicalLocalization`.

Main results:

- `exists_homMk_comp_eq_of_plusSplit`: extension along plus-split arrows with `κ`-compact source
  into the `κ`-th stage of a transfinite plus construction, in the homotopy category of `P(C)`.
- `exists_homMk_comp_eq_of_isTransfinitePlus`: the case of a covering monomorphism.
- `plusSplit_of_mem_coveringMonos`, `plusSplit_sphereLiftArrow_zero`.
- `plusIterationIsSheaf_of_plusSplitSpheres`, `exists_plusIterationIsSheaf_of_plusSplitSpheres`:
  step (b) from `PlusSplitSpheres J`.
- `isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusSplitSpheres`:
  HTT Proposition 6.2.2.7 from `PlusSplitSpheres J`.
- `plusSplit_of_isIso_plus_map`, `plusSplitSpheres_of_plusInvertsHigherSpheres`, and the
  corresponding form of HTT Proposition 6.2.2.7: `PlusSplitSpheres J` follows if `†` inverts the
  arrows `sphereLiftArrow i (n + 1)` (`PlusInvertsHigherSpheres J`, proved in
  `PlusInvertsHigherSpheres` from the sphere base changes of `SphereLiftCocone`).
- Helpers on diagrams `[0, α] ⟶ X`: `coneLeg_nerveIicRightConeIso`, `stageEdge`,
  `homMk_stageEdge_comp`, `homMk_comp_homMk_of_triangle`, `exists_edge_of_triangle`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "ho" => SSet.HomotopyCategory.homMk

/-! ### Edges and triangles of `nerve [0, α]` in a diagram -/

section Stages

variable {X : SSet.{u + 1}}

private theorem δ₁_comp_joinStdIso_inv :
    stdSimplex.δ.{u + 1} (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

private theorem δ₀_comp_joinStdIso_inv :
    stdSimplex.δ.{u + 1} (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

/-- The leg at `β` of the cone `[0, α)^▷ ≅ [0, α]` is the edge `β ≤ α`. -/
theorem coneLeg_nerveIicRightConeIso (α : Ordinal.{u}) (k : (nerve (Set.Iio α)) _⦋0⦌) :
    (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫
        (nerveIicRightConeIso α).hom =
      nerveIicEdge (α := α) (β := ⟨(k.obj 0).1, Set.mem_Iic.2 (k.obj 0).2.le⟩)
        (γ := ⟨α, Set.mem_Iic.2 le_rfl⟩) (k.obj 0).2.le := by
  let leg : (Δ[1] : SSet.{u + 1}) ⟶ nerve (Set.Iic α) :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫
      (nerveIicRightConeIso α).hom
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ leg =
      SSet.const (nerveIicVertex α ⟨(k.obj 0).1, Set.mem_Iic.2 (k.obj 0).2.le⟩) := by
    dsimp only [leg]
    rw [← Category.assoc, δ₁_comp_joinStdIso_inv]
    change (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 Δ[0])) ≫ (nerveIicRightConeIso α).hom = _
    rw [simplicialJoinInl_naturality, Category.assoc,
      show simplicialJoinInl (nerve (Set.Iio α)) Δ[0] ≫ (nerveIicRightConeIso α).hom =
        simplicialRightConeDiagram.app (nerve (Set.Iio α)) ≫ (nerveIicRightConeIso α).hom from rfl,
      nerveIicRightConeIso_inl α, SSet.const_comp]
    apply congrArg SSet.const
    exact ComposableArrows.ext₀ rfl
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ leg =
      SSet.const (nerveIicVertex α ⟨α, Set.mem_Iic.2 le_rfl⟩) := by
    dsimp only [leg]
    rw [← Category.assoc, δ₀_comp_joinStdIso_inv]
    change (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 Δ[0])) ≫ (nerveIicRightConeIso α).hom = _
    rw [simplicialJoinInr_naturality, Category.id_comp]
    exact nerveIicRightConeIso_inr α
  change leg = _
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun m ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases m
  · change ((nerve (Set.Iic α)).δ 1 (SSet.yonedaEquiv leg)).obj 0 = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, SSet.yonedaEquiv_const]; rfl
  · change ((nerve (Set.Iic α)).δ 0 (SSet.yonedaEquiv leg)).obj 0 = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, SSet.yonedaEquiv_const]; rfl

/-- The edge `D(β) ⟶ D(γ)` of a diagram `D : [0, α] ⟶ X`, for `β ≤ γ`. -/
abbrev stageEdge {α : Ordinal.{u}} (D : nerve (Set.Iic α) ⟶ X) {β γ : Set.Iic α} (h : β ≤ γ) :
    Edge (D.app (op ⦋0⦌) (nerveIicVertex α β)) (D.app (op ⦋0⦌) (nerveIicVertex α γ)) :=
  Edge.mk (SSet.yonedaEquiv (nerveIicEdge h ≫ D))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← edgeSource_nerveIicEdge_comp h D,
        stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← edgeTarget_nerveIicEdge_comp h D,
        stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])

/-- A `2`-simplex with the given faces gives a composite in the homotopy category. -/
theorem homMk_comp_homMk_of_triangle {x y z : X _⦋0⦌} (T : (Δ[2] : SSet.{u + 1}) ⟶ X)
    (e₀₁ : Edge x y) (e₁₂ : Edge y z) (e₀₂ : Edge x z)
    (h₂ : stdSimplex.δ 2 ≫ T = SSet.yonedaEquiv.symm e₀₁.edge)
    (h₀ : stdSimplex.δ 0 ≫ T = SSet.yonedaEquiv.symm e₁₂.edge)
    (h₁ : stdSimplex.δ 1 ≫ T = SSet.yonedaEquiv.symm e₀₂.edge) :
    ho e₀₁ ≫ ho e₁₂ = ho e₀₂ :=
  HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv T)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]))

private theorem δ_one_δ_two :
    (stdSimplex.δ 1 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
      stdSimplex.δ 1 ≫ stdSimplex.δ (1 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j; (with_unfolding_all rfl)

private theorem δ_zero_δ_two :
    (stdSimplex.δ 0 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) =
      stdSimplex.δ 1 ≫ stdSimplex.δ (0 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j; (with_unfolding_all rfl)

/-- The third face of a `2`-simplex whose other two faces are given edges. -/
theorem exists_edge_of_triangle {x y z : X _⦋0⦌} (T : (Δ[2] : SSet.{u + 1}) ⟶ X)
    (e₁₂ : Edge y z) (e₀₂ : Edge x z)
    (h₀ : stdSimplex.δ 0 ≫ T = SSet.yonedaEquiv.symm e₁₂.edge)
    (h₁ : stdSimplex.δ 1 ≫ T = SSet.yonedaEquiv.symm e₀₂.edge) :
    ∃ e₀₁ : Edge x y, ho e₀₁ ≫ ho e₁₂ = ho e₀₂ := by
  refine ⟨Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ T)) ?_ ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_δ_two, Category.assoc, h₁,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e₀₂.src_eq]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_δ_two, Category.assoc, h₀,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e₁₂.src_eq]
  · exact homMk_comp_homMk_of_triangle T _ e₁₂ e₀₂ (Equiv.symm_apply_apply _ _).symm h₀ h₁

/-- Composition of the edges of a diagram `D : [0, α] ⟶ X` in the homotopy category of `X`. -/
theorem homMk_stageEdge_comp {α : Ordinal.{u}} (D : nerve (Set.Iic α) ⟶ X) {β γ δ : Set.Iic α}
    (h₁ : β ≤ γ) (h₂ : γ ≤ δ) :
    ho (stageEdge D h₁) ≫ ho (stageEdge D h₂) = ho (stageEdge D (h₁.trans h₂)) :=
  homMk_comp_homMk_of_triangle (nerveIicTriangle h₁ h₂ ≫ D) _ _ _
    (by rw [← Category.assoc, nerveIicTriangle_δ_two]; exact (Equiv.symm_apply_apply _ _).symm)
    (by rw [← Category.assoc, nerveIicTriangle_δ_zero]; exact (Equiv.symm_apply_apply _ _).symm)
    (by rw [← Category.assoc, nerveIicTriangle_δ_one]; exact (Equiv.symm_apply_apply _ _).symm)

end Stages

/-! ### Extension along plus-split arrows -/

variable {C : SSet.{u}} [C.Quasicategory] {J : InfinityGrothendieckTopology C}

variable (J) in
/-- An arrow `f : A ⟶ B` of `P(C)` is **plus-split** if the plus unit `u_A : A ⟶ A†` extends along
`f`: there is `x : B ⟶ A†` with `x ∘ f ≃ u_A` in the homotopy category of `P(C)`. By HTT Remark
6.2.2.15 every covering monomorphism is plus-split (`plusSplit_of_mem_coveringMonos`). -/
@[expose] def PlusSplit (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) : Prop :=
  ∃ x : Edge (edgeTarget f) ((CoveringSievePlus.plus J).app (op ⦋0⦌) (edgeSource f)),
    ho (coveringEdge f) ≫ ho x = ho (CoveringSievePlus.plusUnitAt J (edgeSource f))

variable (J) in
/-- Every covering monomorphism is plus-split, by the filler of HTT Remark 6.2.2.15. -/
theorem plusSplit_of_mem_coveringMonos {i : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C}
    (hi : i ∈ coveringMonos J) : PlusSplit J i := by
  obtain ⟨x, -, hx⟩ := CoveringSievePlus.plusFiller J i hi
  exact ⟨x, hx⟩

/-- **Maps into the last stage of a transfinite plus construction extend along plus-split
arrows.** Let `κ` be a regular cardinal, `T : [0, κ] ⟶ P(C)` a transfinite plus construction
(successor edges are plus units, limit stages are colimits), and `f : A ⟶ B` a plus-split arrow
with `A` `κ`-compact. Then every morphism `A ⟶ T_κ` of the homotopy category of `P(C)` factors
through `f`.

This is the printed argument of step (b) of HTT Proposition 6.2.2.7, applied to one map: factor
`g : A ⟶ T_κ` as `ℓ_β ∘ g'` through a stage by compactness, and take
`ℓ_{β+1} ∘ g'† ∘ x : B ⟶ A† ⟶ T_β† = T_{β+1} ⟶ T_κ`. Then
`ℓ_{β+1} ∘ g'† ∘ x ∘ f ≃ ℓ_{β+1} ∘ g'† ∘ u_A ≃ ℓ_{β+1} ∘ u_{T_β} ∘ g' ≃ ℓ_β ∘ g' ≃ g`. -/
theorem exists_homMk_comp_eq_of_plusSplit {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (d : nerve (Set.Iic κ.ord) ⟶ presheaves C)
    (hsucc : ∀ (β : Ordinal.{u}) (hβ : β < κ.ord),
      nerveIicEdge (α := κ.ord) (β := ⟨β, Set.mem_Iic.2 hβ.le⟩)
        (γ := ⟨Order.succ β, Set.mem_Iic.2 (Order.succ_le_of_lt hβ)⟩) (Order.le_succ β) ≫ d =
        SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J
          (d.app (op ⦋0⦌) (nerveIicVertex κ.ord ⟨β, Set.mem_Iic.2 hβ.le⟩))).edge)
    (hlim : ∀ (γ : Ordinal.{u}) (hγ : γ ≤ κ.ord), Order.IsSuccLimit γ →
      IsColimitDiagram ((nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hγ ≫ d))
    {f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C} (hf : PlusSplit J f)
    (hA : IsKappaCompactObject.{u + 1, u, u} κ (edgeSource f))
    (φ : HomotopyCategory.mk (edgeSource f) ⟶
      HomotopyCategory.mk (d.app (op ⦋0⦌) (nerveIicVertex κ.ord ⟨κ.ord, Set.mem_Iic.2 le_rfl⟩))) :
    ∃ ψ, ho (coveringEdge f) ≫ ψ = φ := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hα : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_le
  let vκ : Set.Iic κ.ord := ⟨κ.ord, Set.mem_Iic.2 le_rfl⟩
  let c := (nerveIicRightConeIso κ.ord).hom ≫ d
  have hc : IsColimitDiagram c := by
    have := hlim κ.ord le_rfl hα
    rwa [nerveIicInclusion_refl, Category.id_comp] at this
  have := small_nerve_Iio κ.ord
  have hK := isKappaFiltered_nerve_Iio hκ
  have hy : simplicialRightConePoint.app _ ≫ c =
      SSet.const (d.app (op ⦋0⦌) (nerveIicVertex κ.ord vκ)) := by
    rw [← Category.assoc, nerveIicRightConeIso_inr, SSet.const_comp]
  obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨k, T, hT0, hT1⟩ := hA.exists_triangle_along_filteredConeLeg hK c hc hy g
  let β : Ordinal.{u} := (k.obj 0).1
  have hβ : β < κ.ord := (k.obj 0).2
  let vβ : Set.Iic κ.ord := ⟨β, Set.mem_Iic.2 hβ.le⟩
  let vβ' : Set.Iic κ.ord := ⟨Order.succ β, Set.mem_Iic.2 (hα.succ_lt hβ).le⟩
  have hββ' : vβ ≤ vβ' := Order.le_succ β
  have hβ'κ : vβ' ≤ vκ := (hα.succ_lt hβ).le
  -- Factor `g` through the stage `T_β`.
  obtain ⟨g', hg'⟩ := exists_edge_of_triangle T (stageEdge d (show vβ ≤ vκ from hβ.le)) g
    (by
      refine hT0.trans (Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm)
      dsimp only [c]
      rw [← coneLeg_nerveIicRightConeIso κ.ord k]
      simp only [Category.assoc])
    hT1
  -- The successor edge `T_β ⟶ T_{β+1}` is the plus unit `u_{T_β}`.
  have hs := hsucc β hβ
  have hβ'eq : d.app (op ⦋0⦌) (nerveIicVertex κ.ord vβ') =
      (CoveringSievePlus.plus J).app (op ⦋0⦌) (d.app (op ⦋0⦌) (nerveIicVertex κ.ord vβ)) := by
    rw [← edgeTarget_nerveIicEdge_comp hββ' d]
    exact (congrArg edgeTarget hs).trans (PlusDiagonalAux.edgeTarget_edge _)
  let leg' := (stageEdge d hβ'κ).ofEq hβ'eq rfl
  have hu : ho (CoveringSievePlus.plusUnitAt J (d.app (op ⦋0⦌) (nerveIicVertex κ.ord vβ))) ≫
      ho leg' = ho (stageEdge d (hββ'.trans hβ'κ)) :=
    homMk_comp_homMk_of_triangle (nerveIicTriangle hββ' hβ'κ ≫ d) _ _ _
      (by rw [← Category.assoc, nerveIicTriangle_δ_two]; exact hs)
      (by rw [← Category.assoc, nerveIicTriangle_δ_zero]; exact (Equiv.symm_apply_apply _ _).symm)
      (by rw [← Category.assoc, nerveIicTriangle_δ_one]; exact (Equiv.symm_apply_apply _ _).symm)
  obtain ⟨x, hx⟩ := hf
  refine ⟨ho x ≫ ho (g'.map (CoveringSievePlus.plus J)) ≫ ho leg', ?_⟩
  rw [← Category.assoc, hx, ← Category.assoc, ← plusUnitAt_naturality, Category.assoc, hu, ← hg']

/-- **Maps into the last stage of a transfinite plus construction extend along covering
monomorphisms with `κ`-compact source** (the special case of `exists_homMk_comp_eq_of_plusSplit`
given by HTT Remark 6.2.2.15). -/
theorem exists_homMk_comp_eq_of_isTransfinitePlus {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (d : nerve (Set.Iic κ.ord) ⟶ presheaves C)
    (hsucc : ∀ (β : Ordinal.{u}) (hβ : β < κ.ord),
      nerveIicEdge (α := κ.ord) (β := ⟨β, Set.mem_Iic.2 hβ.le⟩)
        (γ := ⟨Order.succ β, Set.mem_Iic.2 (Order.succ_le_of_lt hβ)⟩) (Order.le_succ β) ≫ d =
        SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J
          (d.app (op ⦋0⦌) (nerveIicVertex κ.ord ⟨β, Set.mem_Iic.2 hβ.le⟩))).edge)
    (hlim : ∀ (γ : Ordinal.{u}) (hγ : γ ≤ κ.ord), Order.IsSuccLimit γ →
      IsColimitDiagram ((nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hγ ≫ d))
    {i : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C} (hi : i ∈ coveringMonos J)
    (hU : IsKappaCompactObject.{u + 1, u, u} κ (edgeSource i))
    (φ : HomotopyCategory.mk (edgeSource i) ⟶
      HomotopyCategory.mk (d.app (op ⦋0⦌) (nerveIicVertex κ.ord ⟨κ.ord, Set.mem_Iic.2 le_rfl⟩))) :
    ∃ ψ, ho (coveringEdge i) ≫ ψ = φ :=
  exists_homMk_comp_eq_of_plusSplit hκ d hsucc hlim (plusSplit_of_mem_coveringMonos J hi) hU φ

/-! ### Step (b) from plus-split sphere arrows -/

variable (J) in
/-- **Plus-splitting of the sphere arrows.** For every covering monomorphism `i` and every `n`,
the arrow `sphereLiftArrow i n` is plus-split. At `n = 0` this arrow is `i` itself, which is
plus-split by HTT Remark 6.2.2.15 (`plusSplit_sphereLiftArrow_zero`); for `n ≥ 1` it is the
canonical arrow out of the `∂Δ[n]`-fold codiagonal construction on `i`. The cases `n ≥ 1` are
proved downstream, through `PlusInvertsHigherSpheres J`. -/
@[expose] def PlusSplitSpheres : Prop :=
  ∀ i ∈ coveringMonos J, ∀ n : ℕ, PlusSplit J (sphereLiftArrow i n)

variable (J) in
/-- The `n = 0` case of `PlusSplitSpheres J` holds for every Grothendieck topology. -/
theorem plusSplit_sphereLiftArrow_zero {i : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C}
    (hi : i ∈ coveringMonos J) : PlusSplit J (sphereLiftArrow i 0) := by
  unfold sphereLiftArrow
  exact plusSplit_of_mem_coveringMonos J hi

/-- An arrow inverted by the plus construction is plus-split: if `f† : A† ⟶ B†` is an isomorphism
in the homotopy category, then `x = (f†)⁻¹ ∘ u_B` satisfies `x ∘ f ≃ (f†)⁻¹ ∘ f† ∘ u_A = u_A`. -/
theorem plusSplit_of_isIso_plus_map {f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C}
    (hf : IsIso (ho ((coveringEdge f).map (CoveringSievePlus.plus J)))) : PlusSplit J f := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨x, hx⟩ : ∃ x : Edge (edgeTarget f)
      ((CoveringSievePlus.plus J).app (op ⦋0⦌) (edgeSource f)),
      ho x = ho (CoveringSievePlus.plusUnitAt J (edgeTarget f)) ≫
        inv (ho ((coveringEdge f).map (CoveringSievePlus.plus J))) :=
    exists_edge_of_homotopyCategory_hom (ho (CoveringSievePlus.plusUnitAt J (edgeTarget f)) ≫
      inv (ho ((coveringEdge f).map (CoveringSievePlus.plus J))))
  refine ⟨x, ?_⟩
  rw [hx, ← Category.assoc, plusUnitAt_naturality, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

variable (J) in
/-- **The plus construction inverts the higher sphere arrows.** For every covering monomorphism
`i` and every `n`, `(sphereLiftArrow i (n + 1))†` is an isomorphism in the homotopy category of
`P(C)`. This is proved downstream, by `plusInvertsHigherSpheres_of_sphereBaseChange` and
`sphereBaseChange_of_mem_coveringMonos`. -/
@[expose] def PlusInvertsHigherSpheres : Prop :=
  ∀ i ∈ coveringMonos J, ∀ n : ℕ,
    IsIso (ho ((coveringEdge (sphereLiftArrow i (n + 1))).map (CoveringSievePlus.plus J)))

/-- `PlusSplitSpheres J` follows from `PlusInvertsHigherSpheres J`: the case `n = 0` is HTT
Remark 6.2.2.15, and the higher cases are `plusSplit_of_isIso_plus_map`. -/
theorem plusSplitSpheres_of_plusInvertsHigherSpheres (h : PlusInvertsHigherSpheres J) :
    PlusSplitSpheres J := by
  intro i hi n
  cases n with
  | zero => exact plusSplit_sphereLiftArrow_zero J hi
  | succ n => exact plusSplit_of_isIso_plus_map (h i hi n)

/-- **Step (b) of HTT Proposition 6.2.2.7 from plus-split sphere arrows.** Let `κ` be a regular
cardinal such that the sources of all arrows `sphereLiftArrow i n` (`i` a covering monomorphism)
are `κ`-compact. If these arrows are plus-split, then the `κ`-th stage of every transfinite plus
construction is a sheaf: it has the extension property along every `sphereLiftArrow i n`
(`exists_homMk_comp_eq_of_plusSplit`), and this detects locality
(`isEquivalenceEdge_representedEdge_of_sphereLiftArrow_extensions`). -/
theorem plusIterationIsSheaf_of_plusSplitSpheres (hS : PlusSplitSpheres J) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular)
    (hcpt : ∀ i ∈ coveringMonos J, ∀ n : ℕ,
      IsKappaCompactObject.{u + 1, u, u} κ (edgeSource (sphereLiftArrow i n))) :
    PlusIterationIsSheaf J κ := by
  unfold PlusIterationIsSheaf
  intro d hsucc hlim i hi
  exact isEquivalenceEdge_representedEdge_of_sphereLiftArrow_extensions i _ fun n φ ↦
    exists_homMk_comp_eq_of_plusSplit hκ d hsucc hlim (hS i hi n) (hcpt i hi n) φ

/-- There is a regular cardinal `κ` for which the sources of all arrows `sphereLiftArrow i n`, for
`i` a covering monomorphism, are `κ`-compact. -/
theorem exists_isKappaCompactObject_sphereLiftArrow :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ ∀ i ∈ coveringMonos J, ∀ n : ℕ,
      IsKappaCompactObject.{u + 1, u, u} κ (edgeSource (sphereLiftArrow i n)) := by
  let := small_coveringMonos J
  let F : Shrink.{u} (coveringMonos J) × ULift.{u} ℕ → (presheaves C) _⦋0⦌ := fun p ↦
    edgeSource (sphereLiftArrow ((equivShrink (coveringMonos J)).symm p.1).1 p.2.down)
  obtain ⟨κ, hκ, h⟩ := exists_common_compact_cardinal_presheaves F
  refine ⟨κ, hκ, fun i hi n ↦ ?_⟩
  have := h (equivShrink (coveringMonos J) ⟨i, hi⟩, ULift.up n)
  simpa only [F, Equiv.symm_apply_apply] using this

/-- **Step (b) of HTT Proposition 6.2.2.7 at some cardinal, from plus-split sphere arrows.** -/
theorem exists_plusIterationIsSheaf_of_plusSplitSpheres (hS : PlusSplitSpheres J) :
    ∃ κ : Cardinal.{u}, PlusIterationIsSheaf J κ :=
  let ⟨κ, hκ, hcpt⟩ := exists_isKappaCompactObject_sphereLiftArrow (J := J)
  ⟨κ, plusIterationIsSheaf_of_plusSplitSpheres hS hκ hcpt⟩

/-- **HTT Proposition 6.2.2.7 from plus-split sphere arrows.** If every arrow
`sphereLiftArrow i n` (`i` a covering monomorphism) is plus-split, then `Shv(C) ⊆ P(C)` is a
topological localization and `Shv(C)` is an ∞-topos. -/
theorem isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusSplitSpheres
    (hS : PlusSplitSpheres J) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  let ⟨_, hκ⟩ := exists_plusIterationIsSheaf_of_plusSplitSpheres hS
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_isLeftExact
    (isLeftExactSheafification_of_plusIterationIsSheaf hκ)

/-- **HTT Proposition 6.2.2.7 from the plus construction inverting the higher sphere arrows.** -/
theorem
    isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusInvertsHigherSpheres
    (h : PlusInvertsHigherSpheres J) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusSplitSpheres
    (plusSplitSpheres_of_plusInvertsHigherSpheres h)


end

end HigherToposTheory
