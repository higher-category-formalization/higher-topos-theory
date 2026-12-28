module

import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Foundations.SimplicialEilenbergMacLane

/-!
# Example: the base equation of a relative homotopy (HTT §2.3.3)

A control for `HigherToposTheory.IsHomotopicRelOver` in which the two maps fill the same square
and the relation still fails. It was suggested in review on Hub #4944.

Let `p : C¹ ⟶ K(ℤ, 2)` be the coboundary from normalized integral `1`-cochains to `2`-cocycles,
a Kan fibration (`SimplicialEilenbergMacLane.fibration_coboundaryToCocycles`). An edge of `C¹` is
an integer label. The edges with labels `0` and `1` agree on `∂Δ[1]`
(`boundary_ι_edgeMap`) and lie over the same constant map to `K(ℤ, 2)`
(`edgeMap_comp_coboundary`), so both fill one square. They are not homotopic relative to
`∂Δ[1]` over `K(ℤ, 2)` (`edgeMap_not_homotopicRelOver`): a cylinder `Δ[1] ⊗ Δ[1] ⟶ C¹` over the
constant map is a `1`-cocycle on the square, its vertical edges have label `0`, and the lower
and upper triangles then give the diagonal the labels `0` and `1`.

Only the equations on the cylinder are used. The proof does not use the condition on the edges
of the cylinder at the vertices of `Δ[1]`. A cylinder between the two edges in `C¹` that is
constant on `∂Δ[1]` but does not lie over the constant map is not constructed here.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.SimplicialEilenbergMacLane
open scoped Simplicial

namespace HigherToposTheory.Examples.RelativeHomotopyBaseEquation

noncomputable section

/-- The coboundary from normalized integral `1`-cochains to `K(ℤ, 2)`. -/
private abbrev p : cochains ℤ 1 ⟶ (cocycles ℤ 2 : SSet.{0}) := coboundaryToCocycles ℤ 1

/-- The edge of `cochains ℤ 1` with label `a`. -/
private def edgeMap (a : ℤ) : (Δ[1] : SSet.{0}) ⟶ cochains ℤ 1 :=
  yonedaEquiv.symm ⟨fun α ↦ if α = 𝟙 _ then a else 0, fun α hα ↦ by
    rw [ite_eq_right_iff]
    rintro rfl
    exact (hα inferInstance).elim⟩

/-- The value of a map to `cochains ℤ 1` on an edge. -/
private def label {Y : SSet.{0}} (G : Y ⟶ cochains ℤ 1) (e : Y _⦋1⦌) : ℤ :=
  (G.app _ e).1 (𝟙 _)

private abbrev zeroMap : (Δ[1] : SSet.{0}) ⟶ (cocycles ℤ 2 : SSet.{0}) :=
  SSet.const (zeroVertex ℤ 2)

private theorem label_cocycle {Y B : SSet.{0}} (G : Y ⟶ cochains ℤ 1) (q : Y ⟶ B)
    (hG : G ≫ p = q ≫ SSet.const (zeroVertex ℤ 2)) (y : Y _⦋2⦌) :
    label G (Y.δ 0 y) - label G (Y.δ 1 y) + label G (Y.δ 2 y) = 0 := by
  have h := congrArg (fun z ↦ z.1.1 (𝟙 _))
    (ConcreteCategory.congr_hom (congr_app hG (op ⦋2⦌)) y)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, coboundaryToCocycles_app_val,
    SSet.const_app] at h
  have hδ : ∀ i : Fin 3, label G (Y.δ i y) = (G.app _ y).1 (SimplexCategory.δ i) := fun i ↦ by
    have hn := ConcreteCategory.congr_hom (G.naturality (SimplexCategory.δ i).op) y
    simp only [ConcreteCategory.comp_apply] at hn
    change (G.app _ (Y.map (SimplexCategory.δ i).op y)).1 (𝟙 _) = _
    rw [hn, cochains_map_val]
    simp
  rw [hδ, hδ, hδ]
  have h0 : cobdry (G.app _ y).1 (𝟙 _) = 0 := h
  simpa [cobdry, Fin.sum_univ_three, sub_eq_add_neg] using h0

/-- The lower triangle `(0,0), (1,0), (1,1)` of the square. -/
private def lower : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋2⦌ :=
  (stdSimplex.objEquiv.symm (SimplexCategory.σ 1), stdSimplex.objEquiv.symm (SimplexCategory.σ 0))

/-- The upper triangle `(0,0), (0,1), (1,1)` of the square. -/
private def upper : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋2⦌ :=
  (stdSimplex.objEquiv.symm (SimplexCategory.σ 0), stdSimplex.objEquiv.symm (SimplexCategory.σ 1))

private def idEdge : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)

private theorem lower_δ₂ : (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 2 lower = ι₀.app _ idEdge := by
  apply Prod.ext
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl

private theorem upper_δ₀ : (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 upper = ι₁.app _ idEdge := by
  apply Prod.ext
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl

private theorem lower_δ₁ :
    (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 lower = (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 1 upper := by
  apply Prod.ext
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl

private theorem label_edgeMap (a : ℤ) (e : (Δ[1] : SSet.{0}) _⦋1⦌) :
    label (edgeMap a) e = if stdSimplex.objEquiv e = 𝟙 _ then a else 0 := by
  change (if 𝟙 _ ≫ stdSimplex.objEquiv e = 𝟙 _ then a else 0) = _
  rw [Category.id_comp]

/-- The edge of `∂Δ[1]` that is constant at the vertex `1`. -/
private def constOne : (∂Δ[1] : SSet.{0}) _⦋1⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.σ 0 ≫ SimplexCategory.δ 0),
    (mem_boundary_iff_notMem_range _).2 ⟨0, by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd hi (by decide)⟩⟩

/-- The edge of `∂Δ[1]` that is constant at the vertex `0`. -/
private def constZero : (∂Δ[1] : SSet.{0}) _⦋1⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1),
    (mem_boundary_iff_notMem_range _).2 ⟨1, by
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd hi (by decide)⟩⟩

private def vertOne : (∂Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌ := (constOne, idEdge)

private def vertZero : (∂Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌ := (constZero, idEdge)

private theorem lower_δ₀ : (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 0 lower =
    ((boundary 1).ι ▷ Δ[1]).app _ vertOne := by
  apply Prod.ext
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl

private theorem upper_δ₂ : (Δ[1] ⊗ Δ[1] : SSet.{0}).δ 2 upper =
    ((boundary 1).ι ▷ Δ[1]).app _ vertZero := by
  apply Prod.ext
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl
  · apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl

/-- Both labelled edges restrict to the same map on `∂Δ[1]`. -/
theorem boundary_ι_edgeMap (a : ℤ) :
    (boundary 1).ι ≫ edgeMap a = (boundary 1).ι ≫ edgeMap 0 := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (funext fun α ↦ ?_))
  change (if α ≫ stdSimplex.objEquiv x.1 = 𝟙 _ then a else 0) =
    (if α ≫ stdSimplex.objEquiv x.1 = 𝟙 _ then 0 else 0)
  rw [ite_self, ite_eq_right_iff]
  intro h
  refine (x.2 fun j ↦ ⟨α.toOrderHom j, ?_⟩).elim
  exact congrArg (fun β : ⦋1⦌ ⟶ ⦋1⦌ ↦ β.toOrderHom j) h

/-- Both labelled edges lie over the constant map at the base point of `K(ℤ, 2)`. -/
theorem edgeMap_comp_coboundary (a : ℤ) : edgeMap a ≫ p = zeroMap := by
  have := subsingleton_cocycles_obj (A := ℤ) (m := 2) (n := 1) (by omega)
  exact yonedaEquiv.injective (Subsingleton.elim _ _)

/-- The edges of `cochains ℤ 1` with labels `0` and `1` fill the same square, but they are not
homotopic relative to `∂Δ[1]` over `K(ℤ, 2)`. -/
theorem edgeMap_not_homotopicRelOver :
    ¬ IsHomotopicRelOver p (boundary 1).ι ((boundary 1).ι ≫ edgeMap 0) zeroMap
      (edgeMap 0) (edgeMap 1) := by
  rintro ⟨F, h₀, h₁, hp, hA, -⟩
  have hl := label_cocycle F (fst _ _) hp lower
  have hu := label_cocycle F (fst _ _) hp upper
  have e₀ : ∀ x, label F (ι₀.app _ x) = label (edgeMap 0) x := fun x ↦ by rw [← h₀]; rfl
  have e₁ : ∀ x, label F (ι₁.app _ x) = label (edgeMap 1) x := fun x ↦ by rw [← h₁]; rfl
  have eA : ∀ x : (∂Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌,
      label F (((boundary 1).ι ▷ Δ[1]).app _ x) = 0 := fun x ↦ by
    have := congrArg (fun G ↦ label G x) hA
    refine this.trans ?_
    change label (edgeMap 0) _ = 0
    rw [label_edgeMap]
    simp
  rw [lower_δ₀, lower_δ₁, lower_δ₂, eA, e₀, label_edgeMap] at hl
  rw [upper_δ₀, upper_δ₂, eA, e₁, label_edgeMap] at hu
  simp [idEdge] at hl hu
  omega

end

end HigherToposTheory.Examples.RelativeHomotopyBaseEquation
