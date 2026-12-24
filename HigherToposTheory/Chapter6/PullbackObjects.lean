module

public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
public import HigherToposTheory.Chapter6.SelfProductSquares

import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.SliceCounitSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter6.SelfProductSquares
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.PullbackSquareFibres

/-!
# Pullback objects of cospans of the homotopy category

Let `C` be an ∞-category. A cospan `φ : a ⟶ c ⟵ b : ψ` of the homotopy category of `C` lifts to a
cospan of `C`, uniquely up to a non-unique equivalence. So the pullback of the lift is well defined
up to equivalence, although it is not a pullback in the homotopy category. `IsPullbackObject φ ψ x`
says that `x` is this pullback: it is the corner of a pullback square of `C` whose sides represent
`φ` and `ψ`.

* `exists_isPullbackObject`, `IsPullbackObject.nonempty_iso`: existence, if `C` has pullbacks, and
  uniqueness.
* `IsPullbackObject.symm`, `IsPullbackObject.isIso_comp`, `IsPullbackObject.comp_isIso`: invariance
  under the symmetry and the equivalences of cospans.
* `IsPullbackSquare.exists_paste`: pasting of pullback squares with a prescribed bottom side.
* `IsStableUnderFiniteLimits.prop_of_isPullbackObject`: a full subcategory which is stable under
  finite limits contains the pullback objects of its cospans.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open MonoidalClosed (curry uncurry uncurry_curry)
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-- The square of an edge of `Fun(Δ¹, C)`, with its sides. -/
theorem isSquareWithSides_uncurry_edge {v₀ v₁ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (F : Edge v₀ v₁) :
    IsSquareWithSides (uncurry (SSet.yonedaEquiv.symm F.edge)) (arrowVertexEdge v₀)
      (F.map (arrowEndpoint C 0)) (F.map (arrowEndpoint C 1)) (arrowVertexEdge v₁) := by
  have hside (i : Fin 2) : SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        uncurry (SSet.yonedaEquiv.symm F.edge) := by
    change SSet.yonedaEquiv.symm ((arrowEndpoint C i).app _ F.edge) = _
    rw [← SSet.yonedaEquiv_symm_comp, ← MonoidalClosed.curry_uncurry (SSet.yonedaEquiv.symm F.edge),
      LeanFormalizations.Quasicategories.curry_arrowEndpoint, MonoidalClosed.curry_uncurry]
    rfl
  refine ⟨?_, hside 0, hside 1, ?_⟩
  · rw [arrowVertexEdge_edge_of_eq _ (stdSimplex.obj₀Equiv.symm 0), Equiv.symm_apply_apply]
    rw [← stdSimplex.δ_one_eq_const, F.δ_one_yonedaEquiv_symm]
  · rw [arrowVertexEdge_edge_of_eq _ (stdSimplex.obj₀Equiv.symm 1), Equiv.symm_apply_apply]
    rw [← stdSimplex.δ_zero_eq_const, F.δ_zero_yonedaEquiv_symm]

/-- The sides of a square may be replaced by edges with the same underlying simplices. -/
theorem IsSquareWithSides.of_edge_eq {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c x' a' b' c' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {xa' : Edge x' a'} {xb' : Edge x' b'} {ac' : Edge a' c'} {bc' : Edge b' c'}
    (h : IsSquareWithSides s xa xb ac bc) (h₁ : xa'.edge = xa.edge) (h₂ : xb'.edge = xb.edge)
    (h₃ : ac'.edge = ac.edge) (h₄ : bc'.edge = bc.edge) : IsSquareWithSides s xa' xb' ac' bc' :=
  ⟨h₁ ▸ h.left, h₂ ▸ h.top, h₃ ▸ h.bottom, h₄ ▸ h.right⟩

/-- The object `x` is a pullback of the cospan `φ : a ⟶ c ⟵ b : ψ` of the homotopy category: it is
the corner of a pullback square of `C` whose sides represent `φ` and `ψ`. -/
@[expose] def IsPullbackObject {a b c : C _⦋0⦌} (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c)
    (ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) (x : C _⦋0⦌) : Prop :=
  ∃ (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (xa : Edge x a) (xb : Edge x b) (ac : Edge a c)
    (bc : Edge b c), IsPullbackSquare s ∧ IsSquareWithSides s xa xb ac bc ∧
      homMk ac = φ ∧ homMk bc = ψ

/-- The corner of a pullback square is a pullback of the classes of its two other sides. -/
theorem IsPullbackSquare.isPullbackObject {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs : IsPullbackSquare s) {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc) :
    IsPullbackObject (homMk ac) (homMk bc) x :=
  ⟨s, xa, xb, ac, bc, hs, h, rfl, rfl⟩

/-- Pullback objects are symmetric in the two sides of the cospan. -/
theorem IsPullbackObject.symm {a b c : C _⦋0⦌}
    {φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c}
    {ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c} {x : C _⦋0⦌}
    (h : IsPullbackObject φ ψ x) : IsPullbackObject ψ φ x := by
  obtain ⟨s, xa, xb, ac, bc, hs, hsq, h₁, h₂⟩ := h
  exact ⟨_, xb, xa, bc, ac, (isPullbackSquare_swap s).2 hs, hsq.swap, h₂, h₁⟩

/-- The corners of a square with prescribed sides. -/
theorem IsSquareWithSides.corners {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) :
    s.app (op ⦋0⦌) (squareShapeVertex 0 0) = x ∧ s.app (op ⦋0⦌) (squareShapeVertex 1 0) = a ∧
      s.app (op ⦋0⦌) (squareShapeVertex 0 1) = b ∧ s.app (op ⦋0⦌) (squareShapeVertex 1 1) = c := by
  have h₀ {y z : C _⦋0⦌} (e : Edge y z) :
      (SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = y := by
    have h := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  have h₁ {y z : C _⦋0⦌} (e : Edge y z) :
      (SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1) = z := by
    have h := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h₀ xa, h.left]; rfl
  · rw [← h₁ xa, h.left]; rfl
  · rw [← h₁ xb, h.top]; rfl
  · rw [← h₁ bc, h.right]; rfl

/-- A full subcategory which is stable under finite limits contains the pullback objects of its
cospans. -/
theorem IsStableUnderFiniteLimits.prop_of_isPullbackObject {P : ObjectProperty C.HomotopyCategory}
    (hP : IsStableUnderFiniteLimits P) {x a b c : C _⦋0⦌}
    {φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c}
    {ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c} (h : IsPullbackObject φ ψ x)
    (ha : P (HomotopyCategory.mk a)) (hb : P (HomotopyCategory.mk b))
    (hc : P (HomotopyCategory.mk c)) : P (HomotopyCategory.mk x) := by
  obtain ⟨s, xa, xb, ac, bc, hs, hsq, -, -⟩ := h
  obtain ⟨h₀₀, h₁₀, h₀₁, h₁₁⟩ := hsq.corners
  have h := hP.prop_of_isPullbackSquare hs (h₁₀ ▸ ha) (h₀₁ ▸ hb) (h₁₁ ▸ hc)
  rwa [h₀₀] at h

variable [C.Quasicategory]

private theorem exists_edge_homMk {x y : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : ∃ e : Edge x y, homMk e = φ :=
  exists_edge_of_homotopyCategory_hom φ

/-- **Pasting of pullback squares** with a prescribed bottom side `a ⟶ c'` in the class of the
composite `a ⟶ c ⟶ c'`:
```
x ⟶ b ⟶ b'
|    |    |
a ⟶ c ⟶ c'
``` -/
theorem IsPullbackSquare.exists_paste
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₂ : IsPullbackSquare s₂) {x a b c b' c' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'} {ac' : Edge a c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc')
    (hac : homMk ac ≫ homMk cc = homMk ac') :
    ∃ (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (xb' : Edge x b'), IsPullbackSquare s ∧
      IsSquareWithSides s xa xb' ac' bc' := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨w₀, w₁, F₂, hF₂, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain rfl : v₁ = w₀ := arrowVertex_ext (h₁₃.symm.trans h₂₀)
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hac
  obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm F₁.edge) (g := SSet.yonedaEquiv.symm F₂.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, h₁₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
  have hE : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 1 ≫ τ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact isCartesianEdge_of_square hs₂ hF₂)).1
        (by rw [hτ₂]; exact isCartesianEdge_of_square hs₁ hF₁)
  let G : Edge v₀ w₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ τ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← stdSimplex_δ_one_δ_two,
      Category.assoc, hτ₂, F₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
        CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h,
        Category.assoc, hτ₀, F₂.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hG : SSet.yonedaEquiv.symm G.edge = stdSimplex.δ 1 ≫ τ := Equiv.symm_apply_apply _ _
  have hs : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm G.edge)) := by
    rw [← isCartesianEdge_arrowTarget_iff_isPullbackSquare, hG]
    exact hE
  have hb : ac'.edge = (G.map (arrowEndpoint C 1)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← hedge, hG, Category.assoc, hτ, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]
  have hx : (arrowEndpoint C 0).app (op ⦋0⦌) v₀ = x := by
    rw [← xa.src_eq, h₁₀]
    exact (arrowVertexEdge v₀).src_eq.symm
  have hy : (arrowEndpoint C 0).app (op ⦋0⦌) w₁ = b' := by
    rw [← bc'.src_eq, h₂₃]
    exact (arrowVertexEdge w₁).src_eq.symm
  refine ⟨_, Edge.mk (G.map (arrowEndpoint C 0)).edge
    ((G.map (arrowEndpoint C 0)).src_eq.trans hx) ((G.map (arrowEndpoint C 0)).tgt_eq.trans hy),
    hs, (isSquareWithSides_uncurry_edge G).of_edge_eq h₁₀ rfl hb h₂₃⟩

/-- A square whose two horizontal sides are equivalences is a pullback square. -/
theorem IsSquareWithSides.isPullbackSquare_of_isIso {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) (hxb : IsIso (homMk xb)) (hac : IsIso (homMk ac)) :
    IsPullbackSquare s := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F, hF, -, h₁, h₂, -⟩ := exists_edge_of_square h.left h.top h.bottom h.right
  have hedge (i : Fin 2) : SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
      SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge := SSet.yonedaEquiv_symm_comp _ _
  have hiso {x y x' y' : C _⦋0⦌} {e : Edge x y} {e' : Edge x' y'} (h : e.edge = e'.edge)
      (he : IsIso (homMk e)) : IsEquivalenceEdge (SSet.yonedaEquiv.symm e'.edge) :=
    isIso_homMk_of_edge_eq e _ (h.trans (Equiv.apply_symm_apply _ _).symm) he
  have hE : IsEquivalenceEdge (SSet.yonedaEquiv.symm F.edge) :=
    isEquivalenceEdge_of_arrowEndpoints _ (by rw [hedge]; exact hiso h₁ hxb)
      (by rw [hedge]; exact hiso h₂ hac)
  have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)
    (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm F.edge)))).1 hE).1
  rw [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] at h
  have h' : IsPullbackSquare (uncurry (curry s)) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 (hF ▸ h)
  rwa [uncurry_curry] at h'

section

variable {a b c : C _⦋0⦌} {φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c}
  {ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c} {x : C _⦋0⦌}

/-- Every cospan has a pullback object, if `C` has pullbacks. -/
theorem exists_isPullbackObject (hC : IsCartesianFibration (arrowEndpoint C 1))
    (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c)
    (ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) : ∃ x, IsPullbackObject φ ψ x := by
  obtain ⟨ac, rfl⟩ := exists_edge_homMk φ
  obtain ⟨bc, rfl⟩ := exists_edge_homMk ψ
  obtain ⟨x, xa, xb, s, hs, h⟩ := exists_isPullbackSquare_isSquareWithSides hC ac bc
  exact ⟨x, hs.isPullbackObject h⟩

/-- A pullback object of an equivalent cospan with prescribed representing edges. -/
private theorem IsPullbackObject.exists_square (h : IsPullbackObject φ ψ x) {c' : C _⦋0⦌}
    (γ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk c') [IsIso γ] (ac' : Edge a c')
    (bc' : Edge b c') (hac : homMk ac' = φ ≫ γ) (hbc : homMk bc' = ψ ≫ γ) :
    ∃ (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (xa : Edge x a) (xb' : Edge x b), IsPullbackSquare s ∧
      IsSquareWithSides s xa xb' ac' bc' := by
  obtain ⟨s, xa, xb, ac, bc, hs, hsq, rfl, rfl⟩ := h
  obtain ⟨cc, rfl⟩ := exists_edge_homMk γ
  obtain ⟨t, ht⟩ := SliceClassification.exists_square_of_comp_eq bc (Edge.id b) cc bc' (by
    rw [hbc, HomotopyCategory.homMk_id, Category.id_comp])
  have ht' : IsPullbackSquare t := ht.isPullbackSquare_of_isIso
    (by rw [HomotopyCategory.homMk_id]; infer_instance) inferInstance
  obtain ⟨r, xb', hr, hr'⟩ := hs.exists_paste ht' hsq ht hac.symm
  exact ⟨r, xa, xb', hr, hr'⟩

/-- Replacing the target of the cospan by an equivalent object. -/
theorem IsPullbackObject.comp_isIso (h : IsPullbackObject φ ψ x) {c' : C _⦋0⦌}
    (γ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk c') [IsIso γ] :
    IsPullbackObject (φ ≫ γ) (ψ ≫ γ) x := by
  obtain ⟨ac', hac⟩ := exists_edge_homMk (φ ≫ γ)
  obtain ⟨bc', hbc⟩ := exists_edge_homMk (ψ ≫ γ)
  obtain ⟨s, xa, xb', hs, hsq⟩ := h.exists_square γ ac' bc' hac hbc
  exact hac ▸ hbc ▸ hs.isPullbackObject hsq

/-- **Uniqueness of pullbacks.** -/
theorem IsPullbackObject.nonempty_iso {x' : C _⦋0⦌} (h : IsPullbackObject φ ψ x)
    (h' : IsPullbackObject φ ψ x') :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk x') := by
  obtain ⟨s', xa', xb', ac', bc', hs', hsq', h₁, h₂⟩ := h'
  obtain ⟨s, xa, xb, hs, hsq⟩ := h.exists_square (𝟙 _) ac' bc' (by rw [h₁, Category.comp_id])
    (by rw [h₂, Category.comp_id])
  obtain ⟨i⟩ := (hs.areHomotopic_left hs' hsq hsq').nonempty_iso_app (stdSimplex.obj₀Equiv.symm 0)
  have hv {y z : C _⦋0⦌} (e : Edge y z) :
      (SSet.yonedaEquiv.symm e.edge : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = y := by
    have h := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  exact ⟨eqToIso (congrArg _ (hv xa).symm) ≪≫ i ≪≫ eqToIso (congrArg _ (hv xa'))⟩

/-- Replacing an object of the cospan by an equivalent one. -/
theorem IsPullbackObject.isIso_comp (h : IsPullbackObject φ ψ x) {a' : C _⦋0⦌}
    (χ : HomotopyCategory.mk a' ⟶ HomotopyCategory.mk a) [IsIso χ] :
    IsPullbackObject (χ ≫ φ) ψ x := by
  obtain ⟨s, xa, xb, ac, bc, hs, hsq, rfl, rfl⟩ := h
  obtain ⟨ac', hac'⟩ := exists_edge_homMk (χ ≫ homMk ac)
  obtain ⟨xa', hxa'⟩ := exists_edge_homMk (homMk xa ≫ inv χ)
  obtain ⟨cc, rfl⟩ := exists_edge_homMk χ
  obtain ⟨t, ht⟩ := SliceClassification.exists_square_of_comp_eq xa' (Edge.id x) cc xa (by
    rw [hxa', HomotopyCategory.homMk_id, Category.id_comp, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id])
  have ht' : IsPullbackSquare t := ht.isPullbackSquare_of_isIso
    (by rw [HomotopyCategory.homMk_id]; infer_instance) inferInstance
  obtain ⟨r, xb', hr, hr'⟩ := ht'.exists_paste hs ht hsq hac'.symm
  exact hac' ▸ hr.isPullbackObject hr'

end

end

end HigherToposTheory
