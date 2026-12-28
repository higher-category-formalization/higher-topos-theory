module

public import HigherToposTheory.Chapter6.RelativeHomotopyBoundary
public import HigherToposTheory.Chapter6.SphereHomotopyGroups
public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter4.FatJoinGeneral
public import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence

import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.SphereHomotopyGroups

/-!
# Arrow-shape limits and hemisphere restriction maps

For an edge `f : x ⟶ y` in a quasicategory `C` with finite limits and any map `i : A ⟶ B`
of finite simplicial sets, we form the pushout
`arrowShape i := (A ⊗ Δ[1]) ⨿_{A × {1}} B`
over `Δ[1]`. The limit of `arrowShapeProj i ≫ f` models `x ^ A ×_{y ^ A} y ^ B` uniformly
and functorially in squares `(u, v) : (A', B') ⟶ (A, B)`.

For each degree `n : ℕ`, the hemisphere pushout `S^{n+1} = D⁻ ⨿_{Sⁿ} D⁺` of
[HTT Remark 6.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678) yields shape maps
over `Δ[1]` inducing the pre-truncated morphisms
- `i_n : f^{Sⁿ} ⟶ x^{Sⁿ}`,
- `j_n : x^{Sⁿ} ⟶ x ×_y y^{Sⁿ}`,
- `δ_{n+1} : x ×_y y^{S^{n+1}} ⟶ f^{Sⁿ}`
in `ho(C_{/x})`, together with all three composite-vanishing factorizations and functorial
preservation under any finite-limit-preserving functor.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeHomotopySequence

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem const_app_zero {K X : SSet.{u}} (x : X _⦋0⦌) (k : K _⦋0⦌) :
    (SSet.const x : K ⟶ X).app (op ⦋0⦌) k = x := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [SimplexCategory.const_eq_id]; simp

@[reassoc (attr := simp)]
theorem const_zero_comp_edge {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) {K : SSet.{u}} :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]) ≫ SSet.yonedaEquiv.symm f.edge =
      SSet.const x := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from K) (stdSimplex.obj₀Equiv.symm 0),
    Category.assoc, ← stdSimplex.δ_one_eq_const, f.δ_one_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

@[reassoc (attr := simp)]
theorem const_one_comp_edge {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) {K : SSet.{u}} :
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]) ≫ SSet.yonedaEquiv.symm f.edge =
      SSet.const y := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from K) (stdSimplex.obj₀Equiv.symm 1),
    Category.assoc, ← stdSimplex.δ_zero_eq_const, f.δ_zero_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem simplicialOvercategoryRestrict_id {C K : SSet.{u}} (p : K ⟶ C) :
    simplicialOvercategoryRestrict (𝟙 K) (Category.id_comp p) = 𝟙 (simplicialOvercategory p) := by
  apply (simplicialOvercategoryHomEquiv p (simplicialOvercategory p)).injective
  apply Subtype.ext
  rw [← Category.id_comp (simplicialOvercategoryRestrict (𝟙 K) (Category.id_comp p)),
    simplicialOvercategoryHomEquiv_restrict]
  simp [← prod_id]

private theorem simplicialOvercategoryRestrict_comp_eq {C A B D : SSet.{u}} {p : D ⟶ C}
    {r : B ⟶ C} {s : A ⟶ C} (g : A ⟶ B) (k : B ⟶ D)
    (hk : k ≫ p = r) (hg : g ≫ r = s) :
    simplicialOvercategoryRestrict k hk ≫ simplicialOvercategoryRestrict g hg =
      simplicialOvercategoryRestrict (g ≫ k) (by rw [Category.assoc, hk, hg]) := by
  apply (simplicialOvercategoryHomEquiv s (simplicialOvercategory p)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict k hk),
    simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict (g ≫ k) _),
    simplicialOvercategoryHomEquiv_restrict,
    ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

private theorem simplicialOvercategoryRestrict_congr {C A B : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    {g g' : A ⟶ B} (h : g = g') (hg : g ≫ p = r) (hg' : g' ≫ p = r) :
    simplicialOvercategoryRestrict g hg = simplicialOvercategoryRestrict g' hg' := by
  subst h; rfl

/-! ### Arrow shapes `K(A, B) = (A ⊗ Δ[1]) ⨿_{A × {1}} B` over `Δ[1]` -/

section ArrowShape

/-- The pushout `(A ⊗ Δ[1]) ⨿_{A × {1}} B` associated to a morphism `i : A ⟶ B`. -/
abbrev arrowShape {A B : SSet.{u}} (i : A ⟶ B) : SSet.{u} :=
  pushout (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) i

/-- The cylinder inclusion `A ⊗ Δ[1] ⟶ arrowShape i`. -/
abbrev arrowShapeInl {A B : SSet.{u}} (i : A ⟶ B) : A ⊗ (Δ[1] : SSet.{u}) ⟶ arrowShape i :=
  pushout.inl (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) i

/-- The target inclusion `B ⟶ arrowShape i`. -/
abbrev arrowShapeInr {A B : SSet.{u}} (i : A ⟶ B) : B ⟶ arrowShape i :=
  pushout.inr (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) i

/-- The source-zero inclusion `A ⟶ arrowShape i`. -/
abbrev arrowShapeZero {A B : SSet.{u}} (i : A ⟶ B) : A ⟶ arrowShape i :=
  SSet.ι₀ ≫ arrowShapeInl i

/-- The structural projection `arrowShape i ⟶ Δ[1]`, sending `A ⊗ Δ[1]` by `snd` and `B` to `1`. -/
def arrowShapeProj {A B : SSet.{u}} (i : A ⟶ B) : arrowShape i ⟶ (Δ[1] : SSet.{u}) :=
  pushout.desc (snd A (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (by
    rw [SSet.ι₁_snd, SSet.comp_const])

@[reassoc (attr := simp)]
theorem arrowShapeInl_proj {A B : SSet.{u}} (i : A ⟶ B) :
    arrowShapeInl i ≫ arrowShapeProj i = snd A (Δ[1] : SSet.{u}) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem arrowShapeInr_proj {A B : SSet.{u}} (i : A ⟶ B) :
    arrowShapeInr i ≫ arrowShapeProj i = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
theorem arrowShapeZero_proj {A B : SSet.{u}} (i : A ⟶ B) :
    arrowShapeZero i ≫ arrowShapeProj i = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [arrowShapeZero, Category.assoc, arrowShapeInl_proj, SSet.ι₀_snd]

/-- The retraction `arrowShape i ⟶ B` collapsing `A ⊗ Δ[1]` to `A ⟶ B`. -/
def arrowShapeRetract {A B : SSet.{u}} (i : A ⟶ B) : arrowShape i ⟶ B :=
  pushout.desc (fst A (Δ[1] : SSet.{u}) ≫ i) (𝟙 B) (by
    rw [SSet.ι₁_fst_assoc, Category.comp_id])

@[reassoc (attr := simp)]
theorem arrowShapeInr_retract {A B : SSet.{u}} (i : A ⟶ B) :
    arrowShapeInr i ≫ arrowShapeRetract i = 𝟙 B :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
theorem arrowShapeZero_retract {A B : SSet.{u}} (i : A ⟶ B) :
    arrowShapeZero i ≫ arrowShapeRetract i = i := by
  rw [arrowShapeZero, Category.assoc, arrowShapeRetract, pushout.inl_desc, SSet.ι₀_fst_assoc]

/-- The pushout `arrowShape i` of finite simplicial sets is finite. -/
instance finite_arrowShape {A B : SSet.{u}} [A.Finite] [B.Finite] (i : A ⟶ B) :
    (arrowShape i).Finite := by
  apply SSet.finite_of_isColimit (pushoutIsPushout (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) i)
  rintro (_ | _ | _) <;> dsimp <;> infer_instance

/-- Functoriality of `arrowShape` on commutative squares. -/
def arrowShapeMap {A' B' A B : SSet.{u}} {i' : A' ⟶ B'} {i : A ⟶ B}
    (u : A' ⟶ A) (v : B' ⟶ B) (w : u ≫ i = i' ≫ v) :
    arrowShape i' ⟶ arrowShape i :=
  pushout.desc ((u ▷ (Δ[1] : SSet.{u})) ≫ arrowShapeInl i) (v ≫ arrowShapeInr i) (by
    rw [SSet.ι₁_comp_assoc, pushout.condition, ← Category.assoc, w, Category.assoc])

@[reassoc (attr := simp)]
theorem arrowShapeInl_map {A' B' A B : SSet.{u}} {i' : A' ⟶ B'} {i : A ⟶ B}
    (u : A' ⟶ A) (v : B' ⟶ B) (w : u ≫ i = i' ≫ v) :
    arrowShapeInl i' ≫ arrowShapeMap u v w = (u ▷ (Δ[1] : SSet.{u})) ≫ arrowShapeInl i :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem arrowShapeInr_map {A' B' A B : SSet.{u}} {i' : A' ⟶ B'} {i : A ⟶ B}
    (u : A' ⟶ A) (v : B' ⟶ B) (w : u ≫ i = i' ≫ v) :
    arrowShapeInr i' ≫ arrowShapeMap u v w = v ≫ arrowShapeInr i :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
theorem arrowShapeZero_map {A' B' A B : SSet.{u}} {i' : A' ⟶ B'} {i : A ⟶ B}
    (u : A' ⟶ A) (v : B' ⟶ B) (w : u ≫ i = i' ≫ v) :
    arrowShapeZero i' ≫ arrowShapeMap u v w = u ≫ arrowShapeZero i := by
  rw [arrowShapeZero, Category.assoc, arrowShapeInl_map, SSet.ι₀_comp_assoc]

@[reassoc (attr := simp)]
theorem arrowShapeMap_proj {A' B' A B : SSet.{u}} {i' : A' ⟶ B'} {i : A ⟶ B}
    (u : A' ⟶ A) (v : B' ⟶ B) (w : u ≫ i = i' ≫ v) :
    arrowShapeMap u v w ≫ arrowShapeProj i = arrowShapeProj i' := by
  apply pushout.hom_ext
  · rw [arrowShapeInl_map_assoc, arrowShapeInl_proj, whiskerRight_snd, arrowShapeInl_proj]
  · rw [arrowShapeInr_map_assoc, arrowShapeInr_proj, SSet.comp_const, arrowShapeInr_proj]

theorem arrowShapeMap_id {A B : SSet.{u}} (i : A ⟶ B) :
    arrowShapeMap (𝟙 A) (𝟙 B) (by simp) = 𝟙 (arrowShape i) := by
  apply pushout.hom_ext
  · simp [arrowShapeInl_map]
  · simp [arrowShapeInr_map]

theorem arrowShapeMap_comp {A'' B'' A' B' A B : SSet.{u}}
    {i'' : A'' ⟶ B''} {i' : A' ⟶ B'} {i : A ⟶ B}
    (u' : A'' ⟶ A') (v' : B'' ⟶ B') (w' : u' ≫ i' = i'' ≫ v')
    (u : A' ⟶ A) (v : B' ⟶ B) (w : u ≫ i = i' ≫ v) :
    arrowShapeMap u' v' w' ≫ arrowShapeMap u v w =
      arrowShapeMap (u' ≫ u) (v' ≫ v) (by rw [Category.assoc, w, ← Category.assoc, w', Category.assoc]) := by
  apply pushout.hom_ext
  · rw [arrowShapeInl_map_assoc, arrowShapeInl_map, arrowShapeInl_map, ← Category.assoc,
      comp_whiskerRight]
  · rw [arrowShapeInr_map_assoc, arrowShapeInr_map, arrowShapeInr_map, Category.assoc]

end ArrowShape

/-! ### Diagrams over an edge and canonical restriction maps in `ho(C_{/x})` -/

section EdgeDiagrams

/-- The canonical cone collapse `Δ[0] ★ Δ[1] ⟶ Δ[1]` sending the cone apex to `0` and acting as
the identity on `Δ[1]`. -/
def collapseConeMap : simplicialJoin (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2)

@[reassoc (attr := simp)]
theorem inl_collapseConeMap :
    simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ collapseConeMap =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [collapseConeMap, ← Category.assoc, simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext; intro i; fin_cases i; rfl

@[reassoc (attr := simp)]
theorem inr_collapseConeMap :
    simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ collapseConeMap =
      𝟙 (Δ[1] : SSet.{u}) := by
  rw [collapseConeMap, ← Category.assoc, simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext; intro i; fin_cases i <;> rfl

@[reassoc]
theorem leg_zero_collapseConeMap :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫
      collapseConeMap =
    (simplicialJoinStdIso 0 0).hom ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [collapseConeMap, ← Category.assoc]
  have hNat :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ≫
        (simplicialJoinStdIso 0 1).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (2 : Fin 3) := by
    rw [← stdSimplex.δ_one_eq_const]
    have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality
      (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    have h0 : stdSimplex.map (𝟙 (⦋0⦌ : SimplexCategory)) = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.map_id ⦋0⦌
    rw [h0] at h
    refine h.trans ?_
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  rw [hNat, Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl

variable {C : SSet.{u}} {x y : C _⦋0⦌}

/-- The diagram `K ⟶ C` obtained by pulling an edge `f : x ⟶ y` back along `π : K ⟶ Δ[1]`. -/
abbrev edgeDiagram (f : Edge x y) {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) : K ⟶ C :=
  π ≫ SSet.yonedaEquiv.symm f.edge

theorem edgeDiagram_precomp (f : Edge x y) {K' K : SSet.{u}}
    {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (φ : K' ⟶ K) (hφ : φ ≫ π = π') :
    φ ≫ edgeDiagram f π = edgeDiagram f π' := by
  rw [← Category.assoc, hφ]

theorem edgeDiagram_postcomp {D : SSet.{u}} (F : C ⟶ D) (f : Edge x y)
    {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) :
    edgeDiagram f π ≫ F = edgeDiagram (f.map F) π := by
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]; rfl

/-- The canonical cone with apex `x` over `edgeDiagram f π`. -/
def constEdgeCone (f : Edge x y) {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) :
    simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ π) ≫ collapseConeMap ≫
    SSet.yonedaEquiv.symm f.edge

@[reassoc (attr := simp)]
theorem inr_constEdgeCone (f : Edge x y) {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) :
    simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ constEdgeCone f π = edgeDiagram f π := by
  rw [constEdgeCone, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    inr_collapseConeMap_assoc]

@[reassoc (attr := simp)]
theorem inl_constEdgeCone (f : Edge x y) {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) :
    simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ constEdgeCone f π = SSet.const x := by
  rw [constEdgeCone, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
    inl_collapseConeMap_assoc, const_zero_comp_edge]

theorem precomp_constEdgeCone (f : Edge x y) {K' K : SSet.{u}}
    {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (φ : K' ⟶ K) (hφ : φ ≫ π = π') :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ φ) ≫ constEdgeCone f π =
      constEdgeCone f π' := by
  rw [constEdgeCone, constEdgeCone, ← Category.assoc, ← Functor.map_comp, prod_comp,
    Category.id_comp, hφ]

theorem comp_constEdgeCone {D : SSet.{u}} (F : C ⟶ D) (f : Edge x y)
    {K : SSet.{u}} (π : K ⟶ (Δ[1] : SSet.{u})) :
    constEdgeCone f π ≫ F = constEdgeCone (f.map F) π := by
  rw [constEdgeCone, constEdgeCone, Category.assoc, Category.assoc, SSet.yonedaEquiv_symm_comp]
  rfl

/-- Restriction of a diagram over `Δ[1]` to a vertex `v₀` over `0` is `const x`. -/
theorem const_edgeDiagram_eq (f : Edge x y) {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ K) ≫ edgeDiagram f π = SSet.const x := by
  rw [← Category.assoc, SSet.const_comp, hv₀, const_zero_comp_edge]

/-- Evaluating a cone over `edgeDiagram f π` at a vertex `v₀` over `0` yields an object of `C_{/x}`. -/
def edgeConeEval (f : Edge x y) {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  (simplicialOvercategoryRestrict (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ K)
    (const_edgeDiagram_eq f v₀ hv₀)).app (op ⦋0⦌) (coneSliceVertex q hq)

theorem edgeConeEval_constEdgeCone (f : Edge x y) {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    edgeConeEval f (constEdgeCone f π) (inr_constEdgeCone f π) v₀ hv₀ =
      overcategoryVertex (Edge.id x) := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex, edgeConeEval,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    coneSliceVertex, Equiv.apply_symm_apply]
  have h1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.const v₀ : Δ[0] ⟶ K)) ≫
      constEdgeCone f π =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.const x := by
    rw [constEdgeCone, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      SSet.const_comp, hv₀, leg_zero_collapseConeMap_assoc, const_zero_comp_edge]
  rw [h1]
  have hid : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) x,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rw [hid, SSet.comp_const]

theorem edgeConeEval_comp {D : SSet.{u}} (F : C ⟶ D) (f : Edge x y)
    {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    (pointSliceMap F x).app (op ⦋0⦌) (edgeConeEval f q hq v₀ hv₀) =
      edgeConeEval (f.map F) (q ≫ F)
        (by rw [← Category.assoc, hq, edgeDiagram_postcomp]) v₀ hv₀ := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [edgeConeEval, edgeConeEval,
    simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
    pointSliceMap, simplicialOvercategoryHomEquiv_change,
    ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_restrict,
    simplicialOvercategoryHomEquiv_restrict,
    ← simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryVertexEquiv_apply_val,
    coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]

/-- The final object in `simplicialOvercategory p` given by a limit cone. -/
theorem isTerminal_coneSliceVertex [C.Quasicategory] {K : SSet.{u}} {p : K ⟶ C}
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C}
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = p) (hlim : IsLimitDiagram q) :
    Nonempty (IsTerminal (HomotopyCategory.mk (coneSliceVertex q hq))) := by
  subst hq
  let : (simplicialOvercategory (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact ((SimplicialMap.isHFinal_iff_isFinal _).2 hlim).isTerminal_homotopyCategory

/-- The canonical basepoint morphism `id_x ⟶ edgeConeEval f q hq v₀ hv₀` in `ho(C_{/x})`. -/
def edgeConeBasePoint [C.Quasicategory] (f : Edge x y) {K : SSet.{u}} {π : K ⟶ (Δ[1] : SSet.{u})}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (hlim : IsLimitDiagram q)
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶
      HomotopyCategory.mk (edgeConeEval f q hq v₀ hv₀) :=
  eqToHom (congrArg HomotopyCategory.mk (edgeConeEval_constEdgeCone f v₀ hv₀).symm) ≫
    (mapHomotopyCategory (simplicialOvercategoryRestrict (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ K)
      (const_edgeDiagram_eq f v₀ hv₀))).map
      ((isTerminal_coneSliceVertex hq hlim).some.from
        (HomotopyCategory.mk (coneSliceVertex (constEdgeCone f π) (inr_constEdgeCone f π))))

/-- Restricting a cone over `K` along `φ : K' ⟶ K` gives the same evaluation at `v'`. -/
theorem edgeConeEval_restrict (f : Edge x y) {K' K : SSet.{u}}
    {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (φ : K' ⟶ K) (hφ : φ ≫ π = π')
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (hφv : φ.app (op ⦋0⦌) v' = v₀) :
    (simplicialOvercategoryRestrict (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ K')
      (const_edgeDiagram_eq f v' hv')).app (op ⦋0⦌)
      ((simplicialOvercategoryRestrict φ (edgeDiagram_precomp f φ hφ)).app
        (op ⦋0⦌) (coneSliceVertex q hq)) =
      edgeConeEval f q hq v₀ hv₀ := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [edgeConeEval, simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_restrict,
    ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_restrict,
    ← simplicialOvercategoryVertexEquiv_apply_val,
    coneSliceVertex, Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp,
    prod_comp, Category.id_comp, SSet.const_comp, hφv]

/-- The canonical contravariant restriction morphism `edgeConeEval(q) ⟶ edgeConeEval(q')` in
`ho(C_{/x})` induced by a map `φ : K' ⟶ K` over `Δ[1]` preserving the basepoint. -/
def edgeConeResMap [C.Quasicategory] (f : Edge x y) {K' K : SSet.{u}}
    {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (q' : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ C)
    (hq' : simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q' = edgeDiagram f π')
    (hlim' : IsLimitDiagram q')
    (φ : K' ⟶ K) (hφ : φ ≫ π = π')
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (hφv : φ.app (op ⦋0⦌) v' = v₀) :
    HomotopyCategory.mk (edgeConeEval f q hq v₀ hv₀) ⟶
      HomotopyCategory.mk (edgeConeEval f q' hq' v' hv') :=
  eqToHom (congrArg HomotopyCategory.mk
    (edgeConeEval_restrict f φ hφ q hq v' hv' v₀ hv₀ hφv).symm) ≫
  (mapHomotopyCategory (simplicialOvercategoryRestrict (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ K')
    (const_edgeDiagram_eq f v' hv'))).map
    ((isTerminal_coneSliceVertex hq' hlim').some.from
      (HomotopyCategory.mk ((simplicialOvercategoryRestrict φ
        (edgeDiagram_precomp f φ hφ)).app (op ⦋0⦌) (coneSliceVertex q hq))))

private theorem simplicialOvercategoryRestrict_constEdgeCone (f : Edge x y) {K' K : SSet.{u}}
    {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (φ : K' ⟶ K) (hφ : φ ≫ π = π') :
    (simplicialOvercategoryRestrict φ (edgeDiagram_precomp f φ hφ)).app (op ⦋0⦌)
      (coneSliceVertex (constEdgeCone f π) (inr_constEdgeCone f π)) =
      coneSliceVertex (constEdgeCone f π') (inr_constEdgeCone f π') := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.apply_symm_apply]
  exact precomp_constEdgeCone f φ hφ

private theorem mapHomotopyCategory_comp_eq {A B D : SSet.{u}} (F : A ⟶ B) (G : B ⟶ D) :
    mapHomotopyCategory (F ≫ G) = mapHomotopyCategory F ⋙ mapHomotopyCategory G := by
  let e : mapHomotopyCategory (F ≫ G) ≅ mapHomotopyCategory F ⋙ mapHomotopyCategory G :=
    Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _)
      fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ φ ↦ ?_)
  change (mapHomotopyCategory (F ≫ G)).map φ =
    eqToHom rfl ≫ (mapHomotopyCategory G).map ((mapHomotopyCategory F).map φ) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Category.comp_id _).symm.trans ((e.hom.naturality φ).trans (Category.id_comp _))

/-- Every `edgeConeResMap` preserves the canonical basepoints in `ho(C_{/x})`. -/
theorem edgeConeBasePoint_comp_resMap [C.Quasicategory] (f : Edge x y) {K' K : SSet.{u}}
    {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (hlim : IsLimitDiagram q)
    (q' : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ C)
    (hq' : simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q' = edgeDiagram f π')
    (hlim' : IsLimitDiagram q')
    (φ : K' ⟶ K) (hφ : φ ≫ π = π')
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (hφv : φ.app (op ⦋0⦌) v' = v₀) :
    edgeConeBasePoint f q hq hlim v₀ hv₀ ≫
        edgeConeResMap f q hq q' hq' hlim' φ hφ v₀ hv₀ v' hv' hφv =
      edgeConeBasePoint f q' hq' hlim' v' hv' := by
  let R := simplicialOvercategoryRestrict φ (edgeDiagram_precomp f φ hφ)
  let E' := simplicialOvercategoryRestrict (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ K')
    (const_edgeDiagram_eq f v' hv')
  let E := simplicialOvercategoryRestrict (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ K)
    (const_edgeDiagram_eq f v₀ hv₀)
  have hRE' : R ≫ E' = E := by
    refine (simplicialOvercategoryRestrict_comp_eq _ _ _ _).trans ?_
    exact simplicialOvercategoryRestrict_congr (by rw [SSet.const_comp, hφv]) _ _
  let tq := (isTerminal_coneSliceVertex hq hlim).some
  let tq' := (isTerminal_coneSliceVertex hq' hlim').some
  let c := coneSliceVertex (constEdgeCone f π) (inr_constEdgeCone f π)
  let c' := coneSliceVertex (constEdgeCone f π') (inr_constEdgeCone f π')
  have hc : R.app (op ⦋0⦌) c = c' := simplicialOvercategoryRestrict_constEdgeCone f φ hφ
  have hNat :
      (mapHomotopyCategory E).map (tq.from (HomotopyCategory.mk c)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (edgeConeEval_restrict f φ hφ q hq v' hv' v₀ hv₀ hφv).symm) =
      eqToHom (congrArg HomotopyCategory.mk (by
        change E.app (op ⦋0⦌) c = E'.app (op ⦋0⦌) (R.app (op ⦋0⦌) c)
        rw [← hRE']; rfl)) ≫
      (mapHomotopyCategory E').map ((mapHomotopyCategory R).map (tq.from (HomotopyCategory.mk c))) := by
    have hMap : mapHomotopyCategory E = mapHomotopyCategory R ⋙ mapHomotopyCategory E' := by
      rw [← hRE']; exact mapHomotopyCategory_comp_eq R E'
    have hEq := Functor.congr_hom hMap (tq.from (HomotopyCategory.mk c))
    simpa only [Functor.comp_map, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using
      congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk
        (edgeConeEval_restrict f φ hφ q hq v' hv' v₀ hv₀ hφv).symm)) hEq
  dsimp only [edgeConeBasePoint, edgeConeResMap]
  rw [Category.assoc, ← Category.assoc ((mapHomotopyCategory E).map _), hNat, Category.assoc,
    ← (mapHomotopyCategory E').map_comp]
  have hFrom :
      (mapHomotopyCategory R).map (tq.from (HomotopyCategory.mk c)) ≫
        tq'.from (HomotopyCategory.mk (R.app (op ⦋0⦌) (coneSliceVertex q hq))) =
      eqToHom (congrArg HomotopyCategory.mk hc) ≫ tq'.from (HomotopyCategory.mk c') :=
    tq'.hom_ext _ _
  rw [hFrom, (mapHomotopyCategory E').map_comp, ← Category.assoc, ← Category.assoc]
  rw [eqToHom_map, eqToHom_trans, eqToHom_trans]

/-- Contravariant functoriality of `edgeConeResMap` under composition of shape maps over `Δ[1]`. -/
theorem edgeConeResMap_comp [C.Quasicategory] (f : Edge x y) {K'' K' K : SSet.{u}}
    {π'' : K'' ⟶ (Δ[1] : SSet.{u})} {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (q' : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ C)
    (hq' : simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q' = edgeDiagram f π')
    (hlim' : IsLimitDiagram q')
    (q'' : simplicialJoin (Δ[0] : SSet.{u}) K'' ⟶ C)
    (hq'' : simplicialJoinInr (Δ[0] : SSet.{u}) K'' ≫ q'' = edgeDiagram f π'')
    (hlim'' : IsLimitDiagram q'')
    (φ : K' ⟶ K) (hφ : φ ≫ π = π')
    (ψ : K'' ⟶ K') (hψ : ψ ≫ π' = π'')
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (v'' : K'' _⦋0⦌) (hv'' : π''.app (op ⦋0⦌) v'' = stdSimplex.obj₀Equiv.symm 0)
    (hφv : φ.app (op ⦋0⦌) v' = v₀) (hψv : ψ.app (op ⦋0⦌) v'' = v') :
    edgeConeResMap f q hq q' hq' hlim' φ hφ v₀ hv₀ v' hv' hφv ≫
        edgeConeResMap f q' hq' q'' hq'' hlim'' ψ hψ v' hv' v'' hv'' hψv =
      edgeConeResMap f q hq q'' hq'' hlim'' (ψ ≫ φ) (by rw [Category.assoc, hφ, hψ])
        v₀ hv₀ v'' hv'' (by change φ.app (op ⦋0⦌) (ψ.app (op ⦋0⦌) v'') = v₀; rw [hψv, hφv]) := by
  let Rφ := simplicialOvercategoryRestrict φ (edgeDiagram_precomp f φ hφ)
  let Rψ := simplicialOvercategoryRestrict ψ (edgeDiagram_precomp f ψ hψ)
  let Rψφ := simplicialOvercategoryRestrict (ψ ≫ φ)
    (edgeDiagram_precomp f (ψ ≫ φ) (by rw [Category.assoc, hφ, hψ]))
  let E' := simplicialOvercategoryRestrict (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ K')
    (const_edgeDiagram_eq f v' hv')
  let E'' := simplicialOvercategoryRestrict (SSet.const v'' : (Δ[0] : SSet.{u}) ⟶ K'')
    (const_edgeDiagram_eq f v'' hv'')
  have hRcomp : Rφ ≫ Rψ = Rψφ := simplicialOvercategoryRestrict_comp_eq _ _ _ _
  have hRE : Rψ ≫ E'' = E' := by
    refine (simplicialOvercategoryRestrict_comp_eq _ _ _ _).trans ?_
    exact simplicialOvercategoryRestrict_congr (by rw [SSet.const_comp, hψv]) _ _
  let tq' := (isTerminal_coneSliceVertex hq' hlim').some
  let tq'' := (isTerminal_coneSliceVertex hq'' hlim'').some
  let u := Rφ.app (op ⦋0⦌) (coneSliceVertex q hq)
  have hu : Rψ.app (op ⦋0⦌) u = Rψφ.app (op ⦋0⦌) (coneSliceVertex q hq) := by
    rw [← hRcomp]; rfl
  have hNat :
      (mapHomotopyCategory E').map (tq'.from (HomotopyCategory.mk u)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (edgeConeEval_restrict f ψ hψ q' hq' v'' hv'' v' hv' hψv).symm) =
      eqToHom (congrArg HomotopyCategory.mk (by
        change E'.app (op ⦋0⦌) u = E''.app (op ⦋0⦌) (Rψ.app (op ⦋0⦌) u)
        rw [← hRE]; rfl)) ≫
      (mapHomotopyCategory E'').map ((mapHomotopyCategory Rψ).map (tq'.from (HomotopyCategory.mk u))) := by
    have hMap : mapHomotopyCategory E' = mapHomotopyCategory Rψ ⋙ mapHomotopyCategory E'' := by
      rw [← hRE]; exact mapHomotopyCategory_comp_eq Rψ E''
    have hEq := Functor.congr_hom hMap (tq'.from (HomotopyCategory.mk u))
    simpa only [Functor.comp_map, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using
      congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk
        (edgeConeEval_restrict f ψ hψ q' hq' v'' hv'' v' hv' hψv).symm)) hEq
  dsimp only [edgeConeResMap]
  rw [Category.assoc, ← Category.assoc ((mapHomotopyCategory E').map _), hNat, Category.assoc,
    ← (mapHomotopyCategory E'').map_comp]
  have hFrom :
      (mapHomotopyCategory Rψ).map (tq'.from (HomotopyCategory.mk u)) ≫
        tq''.from (HomotopyCategory.mk (Rψ.app (op ⦋0⦌) (coneSliceVertex q' hq'))) =
      eqToHom (congrArg HomotopyCategory.mk hu) ≫
        tq''.from (HomotopyCategory.mk (Rψφ.app (op ⦋0⦌) (coneSliceVertex q hq))) :=
    tq''.hom_ext _ _
  rw [hFrom, (mapHomotopyCategory E'').map_comp, ← Category.assoc, ← Category.assoc]
  rw [eqToHom_map, eqToHom_trans, eqToHom_trans]

/-- Identity law for `edgeConeResMap`. -/
theorem edgeConeResMap_id [C.Quasicategory] (f : Edge x y) {K : SSet.{u}}
    {π : K ⟶ (Δ[1] : SSet.{u})}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (hlim : IsLimitDiagram q)
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0) :
    edgeConeResMap f q hq q hq hlim (𝟙 K) (Category.id_comp π) v₀ hv₀ v₀ hv₀ rfl = 𝟙 _ := by
  let R := simplicialOvercategoryRestrict (𝟙 K) (edgeDiagram_precomp f (𝟙 K) (Category.id_comp π))
  have hRid : R = 𝟙 _ := simplicialOvercategoryRestrict_id (edgeDiagram f π)
  have hObj : R.app (op ⦋0⦌) (coneSliceVertex q hq) = coneSliceVertex q hq := by
    rw [hRid]; rfl
  let tq := (isTerminal_coneSliceVertex hq hlim).some
  have hFrom : tq.from (HomotopyCategory.mk (R.app (op ⦋0⦌) (coneSliceVertex q hq))) =
      eqToHom (congrArg HomotopyCategory.mk hObj) :=
    tq.hom_ext _ _
  dsimp only [edgeConeResMap]
  rw [hFrom, eqToHom_map, eqToHom_trans, eqToHom_refl]

/-- Congruence of `edgeConeResMap` in the shape morphism `φ`. -/
theorem edgeConeResMap_congr [C.Quasicategory] (f : Edge x y) {K' K : SSet.{u}}
    {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (q' : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ C)
    (hq' : simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q' = edgeDiagram f π')
    (hlim' : IsLimitDiagram q')
    {φ₁ φ₂ : K' ⟶ K} (hφeq : φ₁ = φ₂)
    (hφ₁ : φ₁ ≫ π = π') (hφ₂ : φ₂ ≫ π = π')
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (hφv₁ : φ₁.app (op ⦋0⦌) v' = v₀) (hφv₂ : φ₂.app (op ⦋0⦌) v' = v₀) :
    edgeConeResMap f q hq q' hq' hlim' φ₁ hφ₁ v₀ hv₀ v' hv' hφv₁ =
      edgeConeResMap f q hq q' hq' hlim' φ₂ hφ₂ v₀ hv₀ v' hv' hφv₂ := by
  subst hφeq; rfl

/-- When `simplicialOvercategoryRestrict φ` is a categorical equivalence (so restricting a limit
cone along `φ` stays a limit cone), `edgeConeResMap` is an isomorphism in `ho(C_{/x})`. -/
theorem isIso_edgeConeResMap_of_categoricalEquivalence [C.Quasicategory] (f : Edge x y)
    {K' K : SSet.{u}} {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (hlim : IsLimitDiagram q)
    (q' : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ C)
    (hq' : simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q' = edgeDiagram f π')
    (hlim' : IsLimitDiagram q')
    (φ : K' ⟶ K) (hφ : φ ≫ π = π')
    (hφCat : categoricalEquivalences (simplicialOvercategoryRestrict φ
      (edgeDiagram_precomp f φ hφ)))
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (hφv : φ.app (op ⦋0⦌) v' = v₀) :
    IsIso (edgeConeResMap f q hq q' hq' hlim' φ hφ v₀ hv₀ v' hv' hφv) := by
  let R := simplicialOvercategoryRestrict φ (edgeDiagram_precomp f φ hφ)
  let : (simplicialOvercategory (edgeDiagram f π)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeDiagram f π')).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hEq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences R hφCat
  have hFin : IsFinal (simplicialOvercategory (edgeDiagram f π)) (coneSliceVertex q hq) := by
    have key {p : K ⟶ C} (hp : simplicialJoinInr _ _ ≫ q = p) :
        IsFinal (simplicialOvercategory p) (coneSliceVertex q hp) := by
      subst hp; exact hlim
    exact key hq
  have hFinalR : SimplicialMap.IsHFinal (R.app (op ⦋0⦌) (coneSliceVertex q hq)) :=
    (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hEq _).2
      ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin)
  let tq' := (isTerminal_coneSliceVertex hq' hlim').some
  let hTgt : IsTerminal (HomotopyCategory.mk (R.app (op ⦋0⦌) (coneSliceVertex q hq))) :=
    hFinalR.isTerminal_homotopyCategory.some
  have hIsoFrom : IsIso (tq'.from (HomotopyCategory.mk (R.app (op ⦋0⦌) (coneSliceVertex q hq)))) := by
    let e := hTgt.uniqueUpToIso tq'
    have he : e.hom = tq'.from (HomotopyCategory.mk (R.app (op ⦋0⦌) (coneSliceVertex q hq))) :=
      tq'.hom_ext _ _
    rw [← he]
    infer_instance
  dsimp only [edgeConeResMap]
  let : IsIso ((mapHomotopyCategory (simplicialOvercategoryRestrict
      (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ K') (const_edgeDiagram_eq f v' hv'))).map
      (tq'.from (HomotopyCategory.mk (R.app (op ⦋0⦌) (coneSliceVertex q hq))))) :=
    Functor.map_isIso _ _
  exact IsIso.comp_isIso

/-- Any functor `F : C ⟶ D` that preserves the target limit cone carries `edgeConeResMap` to
`edgeConeResMap` for `f.map F`, up to the vertex equality `edgeConeEval_comp`. -/
theorem map_edgeConeResMap [C.Quasicategory] {D : SSet.{u}} [D.Quasicategory]
    (F : C ⟶ D) (f : Edge x y) {K' K : SSet.{u}}
    {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (q' : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ C)
    (hq' : simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q' = edgeDiagram f π')
    (hlim' : IsLimitDiagram q')
    (hlim'F : IsLimitDiagram (q' ≫ F))
    (φ : K' ⟶ K) (hφ : φ ≫ π = π')
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (hφv : φ.app (op ⦋0⦌) v' = v₀) :
    (mapHomotopyCategory (pointSliceMap F x)).map
        (edgeConeResMap f q hq q' hq' hlim' φ hφ v₀ hv₀ v' hv' hφv) ≫
      eqToHom (congrArg HomotopyCategory.mk (edgeConeEval_comp F f q' hq' v' hv')) =
    eqToHom (congrArg HomotopyCategory.mk (edgeConeEval_comp F f q hq v₀ hv₀)) ≫
      edgeConeResMap (f.map F) (q ≫ F) (by rw [← Category.assoc, hq, edgeDiagram_postcomp])
        (q' ≫ F) (by rw [← Category.assoc, hq', edgeDiagram_postcomp]) hlim'F φ hφ v₀ hv₀ v' hv' hφv := by
  let R := simplicialOvercategoryRestrict φ (edgeDiagram_precomp f φ hφ)
  let RF := simplicialOvercategoryRestrict φ (edgeDiagram_precomp (f.map F) φ hφ)
  let E' := simplicialOvercategoryRestrict (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ K')
    (const_edgeDiagram_eq f v' hv')
  let E'F := simplicialOvercategoryRestrict (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ K')
    (const_edgeDiagram_eq (f.map F) v' hv')
  let P' := simplicialOvercategoryChange (edgeDiagram f π') (𝟙 K') F
    (by rw [Category.id_comp, edgeDiagram_postcomp])
  have hComm : E' ≫ pointSliceMap F x = P' ≫ E'F := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [pointSliceMap, simplicialOvercategoryHomEquiv_change,
      ← Category.id_comp E', simplicialOvercategoryHomEquiv_restrict,
      simplicialOvercategoryHomEquiv_restrict,
      ← Category.id_comp P', simplicialOvercategoryHomEquiv_change]
    simp [← prod_id, Category.assoc]
  have hPostR : P'.app (op ⦋0⦌) (R.app (op ⦋0⦌) (coneSliceVertex q hq)) =
      RF.app (op ⦋0⦌) (coneSliceVertex (q ≫ F) (by rw [← Category.assoc, hq, edgeDiagram_postcomp])) := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_change, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_restrict,
      ← simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [← prod_id, Category.assoc]
  have hPostQ' : P'.app (op ⦋0⦌) (coneSliceVertex q' hq') =
      coneSliceVertex (q' ≫ F) (by rw [← Category.assoc, hq', edgeDiagram_postcomp]) := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_change, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp [← prod_id]
  let tq' := (isTerminal_coneSliceVertex hq' hlim').some
  let tq'F := (isTerminal_coneSliceVertex
    (by rw [← Category.assoc, hq', edgeDiagram_postcomp]) hlim'F).some
  have hFromF :
      (mapHomotopyCategory P').map
          (tq'.from (HomotopyCategory.mk (R.app (op ⦋0⦌) (coneSliceVertex q hq)))) ≫
        eqToHom (congrArg HomotopyCategory.mk hPostQ') =
      eqToHom (congrArg HomotopyCategory.mk hPostR) ≫
        tq'F.from (HomotopyCategory.mk (RF.app (op ⦋0⦌)
          (coneSliceVertex (q ≫ F) (by rw [← Category.assoc, hq, edgeDiagram_postcomp])))) :=
    tq'F.hom_ext _ _
  have hMapEq : mapHomotopyCategory E' ⋙ mapHomotopyCategory (pointSliceMap F x) =
      mapHomotopyCategory P' ⋙ mapHomotopyCategory E'F := by
    rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq, hComm]
  have hNat := Functor.congr_hom hMapEq
    (tq'.from (HomotopyCategory.mk (R.app (op ⦋0⦌) (coneSliceVertex q hq))))
  dsimp only [edgeConeResMap]
  rw [Functor.map_comp, eqToHom_map, Category.assoc]
  have hStep :
      (mapHomotopyCategory (pointSliceMap F x)).map
          ((mapHomotopyCategory E').map
            (tq'.from (HomotopyCategory.mk (R.app (op ⦋0⦌) (coneSliceVertex q hq))))) ≫
        eqToHom (congrArg HomotopyCategory.mk (edgeConeEval_comp F f q' hq' v' hv')) =
      eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app hComm (op ⦋0⦌)) _)) ≫
        (mapHomotopyCategory E'F).map
          ((mapHomotopyCategory P').map
            (tq'.from (HomotopyCategory.mk (R.app (op ⦋0⦌) (coneSliceVertex q hq)))) ≫
          eqToHom (congrArg HomotopyCategory.mk hPostQ')) := by
    rw [(mapHomotopyCategory E'F).map_comp, eqToHom_map]
    simpa only [Functor.comp_map, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using
      congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk (edgeConeEval_comp F f q' hq' v' hv'))) hNat
  rw [hStep, hFromF, (mapHomotopyCategory E'F).map_comp, eqToHom_map]
  simp only [← Category.assoc, eqToHom_trans]
  rfl

/-- Any morphism in `ho(C_{/x})` that factors through a terminal object equals `toTerminal ≫ b`. -/
theorem comp_eq_terminal_basePoint [C.Quasicategory] {t a b : (simplicialOvercategory
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (ht : IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) t)
    (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk t)
    (ψ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk b)
    (bp : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶ HomotopyCategory.mk b)
    (e : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶ HomotopyCategory.mk t)
    (hψ : e ≫ ψ = bp) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    φ ≫ ψ =
      ((SimplicialMap.isHFinal_iff_isFinal _).2
        (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some.from _ ≫ bp := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let hT := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory.some
  let hI := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some
  have h1 : φ = hI.from (HomotopyCategory.mk a) ≫ e := hT.hom_ext _ _
  rw [h1, Category.assoc, hψ]

end EdgeDiagrams

/-! ### Categorical equivalences of overcategories for arrow shapes -/

section ArrowShapeEquivalences

variable {C : SSet.{u}} {x y : C _⦋0⦌}

private theorem mono_ι₁ (A : SSet.{u}) : Mono (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) :=
  @IsSplitMono.mono _ _ _ _ _ ⟨⟨fst A (Δ[1] : SSet.{u}), SSet.ι₁_fst A⟩⟩

/-- Restriction of cones over `A ⊗ Δ[1]` (with diagram `snd ≫ f`) to `A × {0}` is a trivial
Kan fibration, hence a categorical equivalence. -/
theorem trivialKanFibrations_restrict_cylinder_zero [C.Quasicategory] (f : Edge x y) (A : SSet.{u}) :
    trivialKanFibrations (simplicialOvercategoryRestrict (SSet.ι₀ : A ⟶ A ⊗ Δ[1])
      (p := edgeDiagram f (snd A (Δ[1] : SSet.{u})))
      (r := SSet.const x) (by
        rw [← Category.assoc, SSet.ι₀_snd, const_zero_comp_edge])) :=
  Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) (leftAnodyneExtensions_initialCylinderEndpoint A) _

/-- If `u : A' ⟶ A` and `v : B' ⟶ B` induce categorical equivalences on constant overcategories
at `x` and `y`, then `arrowShapeMap u v w` induces a categorical equivalence on overcategories
for `edgeDiagram f`. -/
theorem categoricalEquivalences_restrict_arrowShapeMap [C.Quasicategory] (f : Edge x y)
    {A' B' A B : SSet.{u}} {i' : A' ⟶ B'} {i : A ⟶ B}
    (u : A' ⟶ A) (v : B' ⟶ B) (w : u ≫ i = i' ≫ v)
    (huX : categoricalEquivalences (simplicialOvercategoryRestrict u (p := SSet.const x)
      (r := SSet.const x) (SSet.comp_const u x)))
    (huY : categoricalEquivalences (simplicialOvercategoryRestrict u (p := SSet.const y)
      (r := SSet.const y) (SSet.comp_const u y)))
    (hvY : categoricalEquivalences (simplicialOvercategoryRestrict v (p := SSet.const y)
      (r := SSet.const y) (SSet.comp_const v y))) :
    categoricalEquivalences (simplicialOvercategoryRestrict (arrowShapeMap u v w)
      (p := edgeDiagram f (arrowShapeProj i))
      (r := edgeDiagram f (arrowShapeProj i'))
      (edgeDiagram_precomp f _ (arrowShapeMap_proj u v w))) := by
  let d := edgeDiagram f (arrowShapeProj i)
  let d' := edgeDiagram f (arrowShapeProj i')
  let dCyl := edgeDiagram f (snd A (Δ[1] : SSet.{u}))
  let dCyl' := edgeDiagram f (snd A' (Δ[1] : SSet.{u}))
  have hInl : arrowShapeInl i ≫ d = dCyl := edgeDiagram_precomp f _ (arrowShapeInl_proj i)
  have hInl' : arrowShapeInl i' ≫ d' = dCyl' := edgeDiagram_precomp f _ (arrowShapeInl_proj i')
  have hInr : arrowShapeInr i ≫ d = SSet.const y := by
    rw [← Category.assoc, arrowShapeInr_proj, const_one_comp_edge]
  have hInr' : arrowShapeInr i' ≫ d' = SSet.const y := by
    rw [← Category.assoc, arrowShapeInr_proj, const_one_comp_edge]
  have hTop : (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫ dCyl = SSet.const y := by
    rw [← Category.assoc, SSet.ι₁_snd, const_one_comp_edge]
  have hTop' : (SSet.ι₁ : A' ⟶ A' ⊗ Δ[1]) ≫ dCyl' = SSet.const y := by
    rw [← Category.assoc, SSet.ι₁_snd, const_one_comp_edge]
  have sq := isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) i) hInl hInr hTop (SSet.comp_const i y)
  have sq' := isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : A' ⟶ A' ⊗ Δ[1]) i') hInl' hInr' hTop' (SSet.comp_const i' y)
  have hCyl : categoricalEquivalences (simplicialOvercategoryRestrict (u ▷ (Δ[1] : SSet.{u}))
      (p := dCyl) (r := dCyl') (edgeDiagram_precomp f _ (whiskerRight_snd u (Δ[1] : SSet.{u})))) := by
    have h0 := categoricalEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_restrict_cylinder_zero f A)
    have h0' := categoricalEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_restrict_cylinder_zero f A')
    apply categoricalEquivalences.of_postcomp _ _ h0'
    rw [simplicialOvercategoryRestrict_comp_eq]
    have hComp : simplicialOvercategoryRestrict ((SSet.ι₀ : A' ⟶ A' ⊗ Δ[1]) ≫ (u ▷ Δ[1]))
        (by rw [Category.assoc, edgeDiagram_precomp f _ (whiskerRight_snd u _), ← Category.assoc,
          SSet.ι₀_snd, const_zero_comp_edge]) =
        simplicialOvercategoryRestrict (SSet.ι₀ : A ⟶ A ⊗ Δ[1])
          (by rw [← Category.assoc, SSet.ι₀_snd, const_zero_comp_edge]) ≫
          simplicialOvercategoryRestrict u (SSet.comp_const u x) := by
      rw [simplicialOvercategoryRestrict_comp_eq]
      exact simplicialOvercategoryRestrict_congr (SSet.ι₀_comp u) _ _
    rw [hComp]
    exact categoricalEquivalences.comp_mem _ _ h0 huX
  let : (simplicialOvercategory dCyl).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory dCyl').Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : A ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : A' ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : B ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : B' ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : Mono (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) := mono_ι₁ A
  let : Mono (SSet.ι₁ : A' ⟶ A' ⊗ Δ[1]) := mono_ι₁ A'
  have hf : quasicategoryIsofibrations
      (simplicialOvercategoryRestrict (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) hTop) :=
    quasicategoryIsofibrations_of_isRightFibration
      (isRightFibration_simplicialOvercategoryRestrict (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) hTop)
  have hf' : quasicategoryIsofibrations
      (simplicialOvercategoryRestrict (SSet.ι₁ : A' ⟶ A' ⊗ Δ[1]) hTop') :=
    quasicategoryIsofibrations_of_isRightFibration
      (isRightFibration_simplicialOvercategoryRestrict (SSet.ι₁ : A' ⟶ A' ⊗ Δ[1]) hTop')
  exact categoricalEquivalences_of_pullbackMap sq.flip sq'.flip hf hf'
    (by
      rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
      exact simplicialOvercategoryRestrict_congr w _ _)
    (by
      rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
      exact simplicialOvercategoryRestrict_congr (SSet.ι₁_comp u).symm _ _)
    hvY huY hCyl
    (by
      rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
      exact simplicialOvercategoryRestrict_congr (arrowShapeInr_map u v w) _ _)
    (by
      rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
      exact simplicialOvercategoryRestrict_congr (arrowShapeInl_map u v w) _ _)

/-- The constant map `from K : K ⟶ Δ[0]` induces a categorical equivalence on constant
overcategories whenever `K` admits a left-anodyne vertex inclusion `Δ[0] ⟶ K`. -/
theorem categoricalEquivalences_restrict_from_of_leftAnodyneVertex [C.Quasicategory] (z : C _⦋0⦌)
    {K : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ K) (hv : leftAnodyneExtensions v) :
    categoricalEquivalences (simplicialOvercategoryRestrict
      (stdSimplex.isTerminalObj₀.from K) (p := SSet.const z) (r := SSet.const z)
      (SSet.comp_const _ z)) := by
  have hV := categoricalEquivalences_of_trivialKanFibrations
    (Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      v hv (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z))
  apply categoricalEquivalences.of_postcomp _ _ hV
  rw [simplicialOvercategoryRestrict_comp_eq]
  have hvId : v ≫ stdSimplex.isTerminalObj₀.from K = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [simplicialOvercategoryRestrict_congr hvId _ (Category.id_comp (SSet.const z)),
    simplicialOvercategoryRestrict_id]
  exact categoricalEquivalences.id_mem _

/-- Any vertex `w : Δ[0] ⟶ K` of a shape `K` with a left-anodyne vertex inclusion induces a
categorical equivalence on constant overcategories. -/
theorem categoricalEquivalences_restrict_vertex_of_leftAnodyneVertex [C.Quasicategory] (z : C _⦋0⦌)
    {K : SSet.{u}} (v w : (Δ[0] : SSet.{u}) ⟶ K) (hv : leftAnodyneExtensions v) :
    categoricalEquivalences (simplicialOvercategoryRestrict w
      (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z)) := by
  have hFrom := categoricalEquivalences_restrict_from_of_leftAnodyneVertex z v hv
  apply categoricalEquivalences.of_precomp _ _ hFrom
  rw [simplicialOvercategoryRestrict_comp_eq]
  have hwId : w ≫ stdSimplex.isTerminalObj₀.from K = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [simplicialOvercategoryRestrict_congr hwId _ (Category.id_comp (SSet.const z)),
    simplicialOvercategoryRestrict_id]
  exact categoricalEquivalences.id_mem _

/-- For `K = Δ[m]`, the initial vertex `Δ[0] ⟶ Δ[m]` is left anodyne. -/
theorem leftAnodyneExtensions_initialVertex_stdSimplex (m : ℕ) :
    leftAnodyneExtensions (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1))) :
      (Δ[0] : SSet.{u}) ⟶ Δ[m]) := by
  cases m with
  | zero =>
    have hId : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) =
        𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hId]
    exact fun _ _ _ _ ↦ inferInstance
  | succ m =>
    have h : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (m + 2))) :
        (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) =
        simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[m] : SSet.{u}) ≫
          (simplicialJoinStdIso 0 m).hom ≫ eqToHom (by simp) := by
      rw [← Category.assoc, simplicialJoinStdIso_inl]
      have hObj : ⦋0 + m + 1⦌ = ⦋m + 1⦌ := congrArg SimplexCategory.mk (by omega)
      have hEq : (eqToHom (by simp) : (Δ[0 + m + 1] : SSet.{u}) ⟶ Δ[m + 1]) =
          stdSimplex.map (eqToHom hObj) := (eqToHom_map stdSimplex hObj).symm
      have hConst : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (m + 2))) :
          (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hEq, ← Functor.map_comp, hConst]
      congr 1
      ext i
      fin_cases i
      change (0 : ℕ) = ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m⦌ ≫ eqToHom hObj).toOrderHom 0).val
      have hCast : ∀ {a b : SimplexCategory} (hab : a = b) (x : Fin (a.len + 1)),
          ((eqToHom hab).toOrderHom x).val = x.val := by
        rintro a _ rfl x; rfl
      rw [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, hCast]
      exact (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋0⦌ ⦋m⦌ 0)).symm
    rw [h]
    exact leftFibrations.llp.comp_mem _ _
      (leftAnodyneExtensions_simplicialJoinInl_point (Δ[m] : SSet.{u}))
      (fun _ _ _ _ ↦ inferInstance)

/-- For `Upper n = Δ[n + 1]`, collapsing `Upper n ⟶ Δ[0]` induces a categorical equivalence on
constant overcategories. -/
theorem categoricalEquivalences_restrict_from_upper [C.Quasicategory] (z : C _⦋0⦌) (n : ℕ) :
    categoricalEquivalences (simplicialOvercategoryRestrict
      (stdSimplex.isTerminalObj₀.from (RelativeHomotopyBoundary.Upper.{u} n))
      (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z)) :=
  categoricalEquivalences_restrict_from_of_leftAnodyneVertex z
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2))))
    (leftAnodyneExtensions_initialVertex_stdSimplex (n + 1))

/-- For `Lower n = Δ[0] ★ Equator n`, restricting to `lowerPoint n` induces a categorical
equivalence on constant overcategories. -/
theorem categoricalEquivalences_restrict_lowerPoint [C.Quasicategory] (z : C _⦋0⦌) (n : ℕ) :
    categoricalEquivalences (simplicialOvercategoryRestrict
      (RelativeHomotopyBoundary.lowerPoint.{u} n)
      (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z)) :=
  categoricalEquivalences_restrict_vertex_of_leftAnodyneVertex z
    (simplicialJoinInl (Δ[0] : SSet.{u}) (RelativeHomotopyBoundary.Equator n))
    (RelativeHomotopyBoundary.lowerPoint n)
    (leftAnodyneExtensions_simplicialJoinInl_point (RelativeHomotopyBoundary.Equator n))

/-- The inclusion `arrowShapeZero (𝟙 A) : A ⟶ arrowShape (𝟙 A)` is left anodyne, hence induces a
trivial Kan fibration on overcategories. -/
theorem trivialKanFibrations_restrict_domZero [C.Quasicategory] (f : Edge x y) (A : SSet.{u}) :
    trivialKanFibrations (simplicialOvercategoryRestrict (arrowShapeZero (𝟙 A))
      (p := edgeDiagram f (arrowShapeProj (𝟙 A))) (r := SSet.const x) (by
        rw [← Category.assoc, arrowShapeZero_proj, const_zero_comp_edge])) := by
  let : IsIso (arrowShapeInl (𝟙 A)) :=
    (IsPushout.of_hasPushout (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) (𝟙 A)).isIso_inl_of_isIso
  have hLA : leftAnodyneExtensions (arrowShapeZero (𝟙 A)) :=
    leftFibrations.llp.comp_mem _ _ (leftAnodyneExtensions_initialCylinderEndpoint A)
      (fun _ _ _ _ ↦ inferInstance)
  exact Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (arrowShapeZero (𝟙 A)) hLA _

end ArrowShapeEquivalences

/-! ### The four hemisphere shapes and all three vanishing factorizations -/

section HemisphereShapes

open RelativeHomotopyBoundary (Equator Sphere Lower Upper equatorLower equatorUpper
  lowerSphere upperSphere isPushout_hemispheres lowerPoint)

/-- Shape for `x^{Sⁿ}`: `arrowShape (𝟙 (Equator n))`. -/
abbrev domShape (n : ℕ) : SSet.{u} := arrowShape (𝟙 (Equator.{u} n))

/-- Shape for `x ×_y y^{Sⁿ}`: `arrowShape (const (boundaryLastVertex n) : Δ[0] ⟶ Equator n)`. -/
abbrev pullShape (n : ℕ) : SSet.{u} :=
  arrowShape (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator n)

/-- Shape for `x^{D⁻} ×_{y^{D⁻}} y^{S^{n+1}}`: `arrowShape (lowerSphere n)`. -/
abbrev hemiSrcShape (n : ℕ) : SSet.{u} := arrowShape (lowerSphere.{u} n)

/-- Shape for `x^{Sⁿ} ×_{y^{Sⁿ}} y^{D⁺}`: `arrowShape (equatorUpper n)`. -/
abbrev hemiTgtShape (n : ℕ) : SSet.{u} := arrowShape (equatorUpper.{u} n)

/-- Shape for `x^{Sⁿ} ×_{y^{Sⁿ}} y` via `arrowShape`: `arrowShape (from (Equator n))`. -/
abbrev fibArrowShape (n : ℕ) : SSet.{u} :=
  arrowShape (stdSimplex.isTerminalObj₀.from (Equator.{u} n))

/-- Shape for `f^{Sⁿ}` in `C_{/y}`: the right cone `Equator n ★ Δ[0]`. -/
abbrev fibJoinShape (n : ℕ) : SSet.{u} := simplicialJoin (Equator.{u} n) (Δ[0] : SSet.{u})

/-- Projection `Equator n ★ Δ[0] ⟶ Δ[1]` sending `Equator n` to `0` and `Δ[0]` to `1`. -/
def fibJoinProj (n : ℕ) : fibJoinShape.{u} n ⟶ (Δ[1] : SSet.{u}) :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from (Equator n) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    (simplicialJoinStdIso 0 0).hom

@[reassoc (attr := simp)]
theorem inl_fibJoinProj (n : ℕ) :
    simplicialJoinInl (Equator.{u} n) (Δ[0] : SSet.{u}) ≫ fibJoinProj n =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  rw [fibJoinProj, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    simplicialJoinStdIso_inl]
  have h0 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  rw [h0, SSet.comp_const]

@[reassoc (attr := simp)]
theorem inr_fibJoinProj (n : ℕ) :
    simplicialJoinInr (Equator.{u} n) (Δ[0] : SSet.{u}) ≫ fibJoinProj n =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  rw [fibJoinProj, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl

/-- Basepoints (all lying over `0 ∈ Δ[1]`) for the shapes. -/
abbrev domBase (n : ℕ) : (domShape.{u} n) _⦋0⦌ :=
  (arrowShapeZero (𝟙 (Equator n))).app (op ⦋0⦌) (boundaryLastVertex n)

abbrev pullBase (n : ℕ) : (pullShape.{u} n) _⦋0⦌ :=
  (arrowShapeZero (SSet.const (boundaryLastVertex n) : Δ[0] ⟶ Equator n)).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0)

abbrev hemiSrcBase (n : ℕ) : (hemiSrcShape.{u} n) _⦋0⦌ :=
  (arrowShapeZero (lowerSphere n)).app (op ⦋0⦌)
    ((equatorLower n).app (op ⦋0⦌) (boundaryLastVertex n))

abbrev hemiTgtBase (n : ℕ) : (hemiTgtShape.{u} n) _⦋0⦌ :=
  (arrowShapeZero (equatorUpper n)).app (op ⦋0⦌) (boundaryLastVertex n)

abbrev fibArrowBase (n : ℕ) : (fibArrowShape.{u} n) _⦋0⦌ :=
  (arrowShapeZero (stdSimplex.isTerminalObj₀.from (Equator n))).app (op ⦋0⦌)
    (boundaryLastVertex n)

abbrev fibJoinBase (n : ℕ) : (fibJoinShape.{u} n) _⦋0⦌ :=
  (simplicialJoinInl (Equator n) (Δ[0] : SSet.{u})).app (op ⦋0⦌) (boundaryLastVertex n)

theorem arrowShapeProj_zero_app {A B : SSet.{u}} (i : A ⟶ B) (a : A _⦋0⦌) :
    (arrowShapeProj i).app (op ⦋0⦌) ((arrowShapeZero i).app (op ⦋0⦌) a) =
      stdSimplex.obj₀Equiv.symm 0 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (arrowShapeZero_proj i) (op ⦋0⦌)) a
  exact h.trans (const_app_zero _ a)

theorem fibJoinProj_base (n : ℕ) :
    (fibJoinProj.{u} n).app (op ⦋0⦌) (fibJoinBase n) = stdSimplex.obj₀Equiv.symm 0 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (inl_fibJoinProj n) (op ⦋0⦌))
    (boundaryLastVertex n)
  exact h.trans (const_app_zero _ (boundaryLastVertex n))

/-! #### The shape maps over `Δ[1]` -/

/-- Shape map inducing `j_n : x^{Sⁿ} ⟶ x ×_y y^{Sⁿ}`: `pullShape n ⟶ domShape n`. -/
def pullToDom (n : ℕ) : pullShape.{u} n ⟶ domShape n :=
  arrowShapeMap (SSet.const (boundaryLastVertex n) : Δ[0] ⟶ Equator n) (𝟙 (Equator n))
    (by simp)

/-- Shape map inducing `i_n : x^{Sⁿ} ×_{y^{Sⁿ}} y^{D⁺} ⟶ x^{Sⁿ}`: `domShape n ⟶ hemiTgtShape n`. -/
def domToHemiTgt (n : ℕ) : domShape.{u} n ⟶ hemiTgtShape n :=
  arrowShapeMap (𝟙 (Equator n)) (equatorUpper n) (by simp)

/-- Shape equivalence map `pullShape (n + 1) ⟶ hemiSrcShape n`. -/
def pullToHemiSrc (n : ℕ) : pullShape.{u} (n + 1) ⟶ hemiSrcShape n :=
  arrowShapeMap (lowerPoint n) (𝟙 (Sphere n)) (by
    rw [Category.comp_id, lowerPoint, Category.assoc]
    exact RelativeHomotopyBoundary.equatorLastVertex_lowerSphere n)

/-- Shape boundary map `hemiTgtShape n ⟶ hemiSrcShape n` (hemisphere restriction). -/
def hemiTgtToHemiSrc (n : ℕ) : hemiTgtShape.{u} n ⟶ hemiSrcShape n :=
  arrowShapeMap (equatorLower n) (upperSphere n) (isPushout_hemispheres n).w

/-- Shape equivalence map `hemiTgtShape n ⟶ fibArrowShape n`. -/
def hemiTgtToFibArrow (n : ℕ) : hemiTgtShape.{u} n ⟶ fibArrowShape n :=
  arrowShapeMap (𝟙 (Equator n)) (stdSimplex.isTerminalObj₀.from (Upper n))
    (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Canonical pushout identifying `fatJoin K Δ[0]` with `arrowShape (from K)`. -/
private theorem isPushout_fatJoinPoint (K : SSet.{u}) :
    IsPushout (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from K)
      ((lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ▷ (Δ[1] : SSet.{u})) ≫
        fatJoinCylinder K (Δ[0] : SSet.{u}))
      (fatJoinInr K (Δ[0] : SSet.{u})) := by
  let pt : SSet.{u} := Δ[0]
  let addPt : K ⟶ K ⊗ pt := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  let ptIso : K ≅ K ⊗ pt :=
    ⟨addPt, fst K pt, lift_fst _ _, by
      apply CartesianMonoidalCategory.hom_ext
      · simp [addPt]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let l : (K ⊗ pt) ⊗ (Δ[1] : SSet.{u}) ⟶ fatJoinLower K pt := pushout.inl _ _
  let : IsIso (fst K pt) := ptIso.isIso_inv
  let : IsIso l := (IsPushout.of_hasPushout (SSet.ι₀ : K ⊗ pt ⟶ _) (fst K pt)).isIso_inl_of_isIso
  let e : K ⊗ (Δ[1] : SSet.{u}) ≅ fatJoinLower K pt :=
    (tensorRight (Δ[1] : SSet.{u})).mapIso ptIso ≪≫ asIso l
  refine (IsPushout.of_hasPushout (fatJoinUpperEnd K pt) (snd K pt)).of_iso'
    ptIso e (Iso.refl pt) (Iso.refl _) ?_ ?_ ?_ ?_
  · change (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ ((addPt ▷ (Δ[1] : SSet.{u})) ≫ l) =
      addPt ≫ fatJoinUpperEnd K pt
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, fatJoinUpperEnd]
  · change stdSimplex.isTerminalObj₀.from K ≫ 𝟙 pt = addPt ≫ snd K pt
    rw [Category.comp_id]; exact (lift_snd (𝟙 K) (stdSimplex.isTerminalObj₀.from K)).symm
  · change ((addPt ▷ (Δ[1] : SSet.{u})) ≫ fatJoinCylinder K pt) ≫ 𝟙 _ =
      ((addPt ▷ (Δ[1] : SSet.{u})) ≫ l) ≫ pushout.inl _ _
    rw [Category.comp_id, Category.assoc]; rfl
  · change 𝟙 pt ≫ pushout.inr (fatJoinUpperEnd K pt) (snd K pt) = fatJoinInr K pt ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]; rfl

/-- Canonical isomorphism `arrowShape (from K) ≅ fatJoin K Δ[0]`. -/
def fibArrowIsoFatJoin (K : SSet.{u}) :
    arrowShape (stdSimplex.isTerminalObj₀.from K) ≅ fatJoin K (Δ[0] : SSet.{u}) :=
  (pushoutIsPushout (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from K)).coconePointUniqueUpToIso
    (isPushout_fatJoinPoint K).isColimit

theorem arrowShapeInl_fibArrowIsoFatJoin (K : SSet.{u}) :
    arrowShapeInl (stdSimplex.isTerminalObj₀.from K) ≫ (fibArrowIsoFatJoin K).hom =
      (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ▷ (Δ[1] : SSet.{u})) ≫
        fatJoinCylinder K (Δ[0] : SSet.{u}) :=
  (pushoutIsPushout (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from K)).fac
    (isPushout_fatJoinPoint K).cocone WalkingSpan.left

theorem arrowShapeInr_fibArrowIsoFatJoin (K : SSet.{u}) :
    arrowShapeInr (stdSimplex.isTerminalObj₀.from K) ≫ (fibArrowIsoFatJoin K).hom =
      fatJoinInr K (Δ[0] : SSet.{u}) :=
  (pushoutIsPushout (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from K)).fac
    (isPushout_fatJoinPoint K).cocone WalkingSpan.right

/-- The categorical equivalence `fibArrowShape n ⟶ fibJoinShape n` over `Δ[1]` (HTT 4.2.1.2). -/
def fibArrowToJoin (n : ℕ) : fibArrowShape.{u} n ⟶ fibJoinShape n :=
  (fibArrowIsoFatJoin (Equator n)).hom ≫ fatJoinComparison (Equator n) (Δ[0] : SSet.{u})

theorem categoricalEquivalences_fibArrowToJoin (n : ℕ) :
    categoricalEquivalences (fibArrowToJoin.{u} n) :=
  categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_fatJoinComparison (Equator n) (Δ[0] : SSet.{u}))

theorem fibArrowToJoin_proj (n : ℕ) :
    fibArrowToJoin.{u} n ≫ fibJoinProj n =
      arrowShapeProj (stdSimplex.isTerminalObj₀.from (Equator n)) := by
  have hFat : fatJoinComparison (Equator.{u} n) (Δ[0] : SSet.{u}) ≫ fibJoinProj n =
      fatJoinProjection (Equator n) (Δ[0] : SSet.{u}) := by
    have h1 : (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})) = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hProj := fatJoinComparison_comp_projection (Equator.{u} n) (Δ[0] : SSet.{u})
    rw [h1] at hProj
    exact hProj
  rw [fibArrowToJoin, Category.assoc, hFat]
  apply pushout.hom_ext
  · rw [← Category.assoc, arrowShapeInl_fibArrowIsoFatJoin, Category.assoc, arrowShapeInl_proj,
      fatJoinCylinder_projection, whiskerRight_snd]
  · rw [← Category.assoc, arrowShapeInr_fibArrowIsoFatJoin, arrowShapeInr_proj,
      fatJoinInr_projection]

theorem fibArrowToJoin_zero (n : ℕ) :
    arrowShapeZero (stdSimplex.isTerminalObj₀.from (Equator.{u} n)) ≫ fibArrowToJoin n =
      simplicialJoinInl (Equator n) (Δ[0] : SSet.{u}) := by
  rw [arrowShapeZero, fibArrowToJoin, Category.assoc, ← Category.assoc (arrowShapeInl _),
    arrowShapeInl_fibArrowIsoFatJoin, Category.assoc, SSet.ι₀_comp_assoc,
    ι₀_fatJoinCylinder_assoc, lift_fst_assoc, fatJoinInl_comparison, Category.id_comp]

theorem fibArrowToJoin_base (n : ℕ) :
    (fibArrowToJoin.{u} n).app (op ⦋0⦌) (fibArrowBase n) = fibJoinBase n :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (fibArrowToJoin_zero n) (op ⦋0⦌))
    (boundaryLastVertex n)

/-! #### Basepoint preservation for all shape maps -/

theorem pullToDom_base (n : ℕ) :
    (pullToDom.{u} n).app (op ⦋0⦌) (pullBase n) = domBase n := by
  let v : (Δ[0] : SSet.{u}) ⟶ Equator.{u} n := SSet.const (boundaryLastVertex.{u} n)
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := v) (i := 𝟙 (Equator.{u} n))
      v (𝟙 (Equator.{u} n)) (by simp)) (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  have h0 : v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = boundaryLastVertex.{u} n :=
    const_app_zero _ _
  exact h.trans (congrArg ((arrowShapeZero (𝟙 (Equator.{u} n))).app (op ⦋0⦌)) h0)

theorem domToHemiTgt_base (n : ℕ) :
    (domToHemiTgt.{u} n).app (op ⦋0⦌) (domBase n) = hemiTgtBase n :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := 𝟙 (Equator n)) (i := equatorUpper n)
      (𝟙 (Equator n)) (equatorUpper n) (by simp)) (op ⦋0⦌)) (boundaryLastVertex n)

theorem pullToHemiSrc_base (n : ℕ) :
    (pullToHemiSrc.{u} n).app (op ⦋0⦌) (pullBase (n + 1)) = hemiSrcBase n := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := SSet.const (boundaryLastVertex (n + 1)))
      (i := lowerSphere n) (lowerPoint n) (𝟙 (Sphere n)) (by
        rw [Category.comp_id, lowerPoint, Category.assoc]
        exact RelativeHomotopyBoundary.equatorLastVertex_lowerSphere n))
      (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
  refine h.trans (congrArg ((arrowShapeZero (lowerSphere n)).app (op ⦋0⦌)) ?_)
  change (equatorLower n).app (op ⦋0⦌) ((SSet.const (boundaryLastVertex n) : Δ[0] ⟶ Equator n).app
    (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
  rw [const_app_zero]

theorem hemiTgtToHemiSrc_base (n : ℕ) :
    (hemiTgtToHemiSrc.{u} n).app (op ⦋0⦌) (hemiTgtBase n) = hemiSrcBase n :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := equatorUpper n) (i := lowerSphere n)
      (equatorLower n) (upperSphere n) (isPushout_hemispheres n).w) (op ⦋0⦌))
    (boundaryLastVertex n)

theorem hemiTgtToFibArrow_base (n : ℕ) :
    (hemiTgtToFibArrow.{u} n).app (op ⦋0⦌) (hemiTgtBase n) = fibArrowBase n :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := equatorUpper n)
      (i := stdSimplex.isTerminalObj₀.from (Equator n))
      (𝟙 (Equator n)) (stdSimplex.isTerminalObj₀.from (Upper n))
      (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)) (op ⦋0⦌))
    (boundaryLastVertex n)

/-! #### Equivalence theorems for the three comparison shape maps -/

theorem categoricalEquivalences_restrict_pullToHemiSrc {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y) (n : ℕ) :
    categoricalEquivalences (simplicialOvercategoryRestrict (pullToHemiSrc n)
      (p := edgeDiagram f (arrowShapeProj (lowerSphere n)))
      (r := edgeDiagram f (arrowShapeProj (SSet.const (boundaryLastVertex (n + 1)))))
      (edgeDiagram_precomp f _ (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _))) :=
  categoricalEquivalences_restrict_arrowShapeMap f (lowerPoint n) (𝟙 (Sphere n)) _
    (categoricalEquivalences_restrict_lowerPoint x n)
    (categoricalEquivalences_restrict_lowerPoint y n)
    (by
      rw [simplicialOvercategoryRestrict_congr rfl (SSet.comp_const _ y) (Category.id_comp _),
        simplicialOvercategoryRestrict_id]
      exact categoricalEquivalences.id_mem _)

theorem categoricalEquivalences_restrict_hemiTgtToFibArrow {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y) (n : ℕ) :
    categoricalEquivalences (simplicialOvercategoryRestrict (hemiTgtToFibArrow n)
      (p := edgeDiagram f (arrowShapeProj (stdSimplex.isTerminalObj₀.from (Equator n))))
      (r := edgeDiagram f (arrowShapeProj (equatorUpper n)))
      (edgeDiagram_precomp f _ (by unfold hemiTgtToFibArrow; exact arrowShapeMap_proj _ _ _))) :=
  categoricalEquivalences_restrict_arrowShapeMap f (𝟙 (Equator n))
    (stdSimplex.isTerminalObj₀.from (Upper n)) _
    (by
      rw [simplicialOvercategoryRestrict_congr rfl (SSet.comp_const _ x) (Category.id_comp _),
        simplicialOvercategoryRestrict_id]
      exact categoricalEquivalences.id_mem _)
    (by
      rw [simplicialOvercategoryRestrict_congr rfl (SSet.comp_const _ y) (Category.id_comp _),
        simplicialOvercategoryRestrict_id]
      exact categoricalEquivalences.id_mem _)
    (categoricalEquivalences_restrict_from_upper y n)

theorem categoricalEquivalences_restrict_fibArrowToJoin {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y) (n : ℕ) :
    categoricalEquivalences (simplicialOvercategoryRestrict (fibArrowToJoin n)
      (p := edgeDiagram f (fibJoinProj n))
      (r := edgeDiagram f (arrowShapeProj (stdSimplex.isTerminalObj₀.from (Equator n))))
      (edgeDiagram_precomp f _ (fibArrowToJoin_proj n))) := by
  have hLC : IsLeftCofinal (fibArrowToJoin.{u} n) :=
    (isLeftCofinal_iff_isCofinal_opFunctor _).2
      (isCofinal_of_isCategoricalEquivalence
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
          ((categoricalEquivalences_op_iff _).2 (categoricalEquivalences_fibArrowToJoin n))))
  let F := MorphismProperty.factorizationData leftAnodyneExtensions leftFibrations (fibArrowToJoin.{u} n)
  have hp := (isLeftCofinal_iff_rlp_leftFactor (fibArrowToJoin.{u} n) F).1 hLC
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms hp
  have hS := categoricalEquivalences_of_trivialKanFibrations
    (Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne s
      (leftAnodyneExtensions_of_section hp s hs)
      (p := F.p ≫ edgeDiagram f (fibJoinProj n)) (r := edgeDiagram f (fibJoinProj n))
      (by rw [← Category.assoc, hs, Category.id_comp]))
  have hP : categoricalEquivalences (simplicialOvercategoryRestrict F.p
      (p := edgeDiagram f (fibJoinProj n)) rfl) := by
    apply categoricalEquivalences.of_postcomp _ _ hS
    rw [simplicialOvercategoryRestrict_comp_eq,
      simplicialOvercategoryRestrict_congr hs _ (Category.id_comp _),
      simplicialOvercategoryRestrict_id]
    exact categoricalEquivalences.id_mem _
  have hI := categoricalEquivalences_of_trivialKanFibrations
    (Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      F.i F.hi (p := F.p ≫ edgeDiagram f (fibJoinProj n))
      (r := edgeDiagram f (arrowShapeProj (stdSimplex.isTerminalObj₀.from (Equator n))))
      (by rw [← Category.assoc, F.fac, edgeDiagram_precomp f _ (fibArrowToJoin_proj n)]))
  have hComp : simplicialOvercategoryRestrict F.p (p := edgeDiagram f (fibJoinProj n)) rfl ≫
      simplicialOvercategoryRestrict F.i
        (by rw [← Category.assoc, F.fac, edgeDiagram_precomp f _ (fibArrowToJoin_proj n)]) =
      simplicialOvercategoryRestrict (fibArrowToJoin n)
        (edgeDiagram_precomp f _ (fibArrowToJoin_proj n)) := by
    rw [simplicialOvercategoryRestrict_comp_eq]
    exact simplicialOvercategoryRestrict_congr F.fac _ _
  rw [← hComp]
  exact categoricalEquivalences.comp_mem _ _ hP hI

/-! #### The three shape-level vanishing factorizations -/

/-- Vanishing of `j_n ∘ i_n`: `pullToDom n ≫ domToHemiTgt n ≫ hemiTgtToFibArrow n` factors
through `arrowShape (𝟙 Δ[0])` (whose limit over `f` is `id_x`). -/
theorem pullToDom_comp_domToHemiTgt_comp_fibArrow (n : ℕ) :
    pullToDom.{u} n ≫ domToHemiTgt n ≫ hemiTgtToFibArrow n =
      arrowShapeMap (i' := SSet.const (boundaryLastVertex n)) (i := 𝟙 (Δ[0] : SSet.{u}))
        (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Equator n))
        (stdSimplex.isTerminalObj₀.hom_ext _ _) ≫
      arrowShapeMap (i' := 𝟙 (Δ[0] : SSet.{u})) (i := stdSimplex.isTerminalObj₀.from (Equator n))
        (SSet.const (boundaryLastVertex n) : Δ[0] ⟶ Equator n) (𝟙 (Δ[0] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.hom_ext _ _) := by
  rw [domToHemiTgt, hemiTgtToFibArrow, pullToDom, arrowShapeMap_comp, arrowShapeMap_comp,
    arrowShapeMap_comp]
  congr 1

/-- Vanishing of `i_n ∘ δ_{n+1}`: `domToHemiTgt n ≫ hemiTgtToHemiSrc n` factors through
`arrowShape (𝟙 (Lower n))` (whose limit over `f` is `x^{D⁻} ≃ x`, terminal in `C_{/x}`). -/
theorem domToHemiTgt_comp_hemiTgtToHemiSrc (n : ℕ) :
    domToHemiTgt.{u} n ≫ hemiTgtToHemiSrc n =
      arrowShapeMap (i' := 𝟙 (Equator n)) (i := 𝟙 (Lower n))
        (equatorLower n) (equatorLower n) (by simp) ≫
      arrowShapeMap (i' := 𝟙 (Lower n)) (i := lowerSphere n)
        (𝟙 (Lower n)) (lowerSphere n) (by simp) := by
  rw [domToHemiTgt, hemiTgtToHemiSrc, arrowShapeMap_comp, arrowShapeMap_comp]
  congr 1
  · exact (isPushout_hemispheres n).w.symm

/-- Shape map `hemiSrcShape n ⟶ domShape (n + 1)` restricting from `S^{n+1} ⊗ Δ[1]`. -/
def hemiSrcToDom (n : ℕ) : hemiSrcShape.{u} n ⟶ domShape (n + 1) :=
  arrowShapeMap (i' := lowerSphere n) (i := 𝟙 (Sphere n)) (lowerSphere n) (𝟙 (Sphere n)) (by simp)

theorem hemiSrcToDom_base (n : ℕ) :
    (hemiSrcToDom.{u} n).app (op ⦋0⦌) (hemiSrcBase n) = domBase (n + 1) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowShapeZero_map (i' := lowerSphere n) (i := 𝟙 (Sphere n))
      (lowerSphere n) (𝟙 (Sphere n)) (by simp)) (op ⦋0⦌))
    ((equatorLower n).app (op ⦋0⦌) (boundaryLastVertex n))
  have hv : (lowerSphere.{u} n).app (op ⦋0⦌) ((equatorLower n).app (op ⦋0⦌) (boundaryLastVertex n)) =
      boundaryLastVertex (n + 1) := by
    have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (RelativeHomotopyBoundary.equatorLastVertex_lowerSphere.{u} n) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    have h3 : (SSet.const (boundaryLastVertex n) : Δ[0] ⟶ Equator n).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = boundaryLastVertex n := const_app_zero _ _
    have h4 : (SSet.const (boundaryLastVertex (n + 1)) : Δ[0] ⟶ Sphere n).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = boundaryLastVertex (n + 1) := const_app_zero _ _
    change (lowerSphere n).app (op ⦋0⦌) ((equatorLower n).app (op ⦋0⦌)
      ((SSet.const (boundaryLastVertex n) : Δ[0] ⟶ Equator n).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))) =
      (SSet.const (boundaryLastVertex (n + 1)) : Δ[0] ⟶ Sphere n).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) at h2
    rwa [h3, h4] at h2
  exact h.trans (congrArg ((arrowShapeZero (𝟙 (Sphere n))).app (op ⦋0⦌)) hv)

theorem pullToHemiSrc_comp_hemiSrcToDom (n : ℕ) :
    pullToHemiSrc.{u} n ≫ hemiSrcToDom n = pullToDom (n + 1) := by
  rw [pullToHemiSrc, hemiSrcToDom, pullToDom, arrowShapeMap_comp]
  congr 1
  · rw [lowerPoint, Category.assoc]
    exact RelativeHomotopyBoundary.equatorLastVertex_lowerSphere n

theorem hemiTgtToHemiSrc_comp_hemiSrcToDom (n : ℕ) :
    hemiTgtToHemiSrc.{u} n ≫ hemiSrcToDom n =
      arrowShapeMap (i' := equatorUpper n) (i := 𝟙 (Upper n))
        (equatorUpper n) (𝟙 (Upper n)) (by simp) ≫
      arrowShapeMap (i' := 𝟙 (Upper n)) (i := 𝟙 (Sphere n))
        (upperSphere n) (upperSphere n) (by simp) := by
  rw [hemiTgtToHemiSrc, hemiSrcToDom, arrowShapeMap_comp, arrowShapeMap_comp]
  congr 1
  · exact (isPushout_hemispheres n).w

/-- For any shape `K` with a left-anodyne vertex inclusion (such as `Δ[0]`, `Lower n`, `Upper n`),
the limit of `edgeDiagram f (arrowShapeProj (𝟙 K))` is terminal in `C_{/x}`. -/
theorem isFinal_edgeConeEval_of_leftAnodyneVertex {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y) {K : SSet.{u}}
    (v : (Δ[0] : SSet.{u}) ⟶ K) (hv : leftAnodyneExtensions v)
    (v₀ : K _⦋0⦌)
    (q : simplicialJoin (Δ[0] : SSet.{u}) (arrowShape (𝟙 K)) ⟶ C)
    (hq : simplicialJoinInr _ _ ≫ q = edgeDiagram f (arrowShapeProj (𝟙 K)))
    (hlim : IsLimitDiagram q) :
    IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (edgeConeEval f q hq ((arrowShapeZero (𝟙 K)).app (op ⦋0⦌) v₀)
        (arrowShapeProj_zero_app (𝟙 K) v₀)) := by
  let R₁ := simplicialOvercategoryRestrict (arrowShapeZero (𝟙 K))
    (p := edgeDiagram f (arrowShapeProj (𝟙 K))) (r := SSet.const x) (by
      rw [← Category.assoc, arrowShapeZero_proj, const_zero_comp_edge])
  let R₂ := simplicialOvercategoryRestrict (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ K)
    (p := SSet.const x) (r := SSet.const x) (SSet.comp_const _ x)
  have hComp : R₁ ≫ R₂ =
      simplicialOvercategoryRestrict (SSet.const ((arrowShapeZero (𝟙 K)).app (op ⦋0⦌) v₀) :
        (Δ[0] : SSet.{u}) ⟶ arrowShape (𝟙 K))
        (const_edgeDiagram_eq f _ (arrowShapeProj_zero_app (𝟙 K) v₀)) := by
    refine (simplicialOvercategoryRestrict_comp_eq _ _ _ _).trans ?_
    exact simplicialOvercategoryRestrict_congr (SSet.const_comp v₀ (arrowShapeZero (𝟙 K))) _ _
  have hCat₁ : categoricalEquivalences R₁ :=
    categoricalEquivalences_of_trivialKanFibrations (trivialKanFibrations_restrict_domZero f K)
  have hCat₂ : categoricalEquivalences R₂ :=
    categoricalEquivalences_restrict_vertex_of_leftAnodyneVertex x v (SSet.const v₀) hv
  have hCat : categoricalEquivalences (R₁ ≫ R₂) := categoricalEquivalences.comp_mem _ _ hCat₁ hCat₂
  let : (simplicialOvercategory (edgeDiagram f (arrowShapeProj (𝟙 K)))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hFin : IsFinal (simplicialOvercategory (edgeDiagram f (arrowShapeProj (𝟙 K))))
      (coneSliceVertex q hq) := by
    have key {p : arrowShape (𝟙 K) ⟶ C} (hp : simplicialJoinInr _ _ ≫ q = p) :
        IsFinal (simplicialOvercategory p) (coneSliceVertex q hp) := by
      subst hp; exact hlim
    exact key hq
  have hEq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCat
  have hFinalMap := (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hEq
    (coneSliceVertex q hq)).2 ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin)
  have hApp : (R₁ ≫ R₂).app (op ⦋0⦌) (coneSliceVertex q hq) =
      edgeConeEval f q hq ((arrowShapeZero (𝟙 K)).app (op ⦋0⦌) v₀)
        (arrowShapeProj_zero_app (𝟙 K) v₀) := by
    rw [hComp]; rfl
  rw [hApp] at hFinalMap
  exact (SimplicialMap.isHFinal_iff_isFinal _).1 hFinalMap

end HemisphereShapes

end

end HigherToposTheory.RelativeHomotopySequence
