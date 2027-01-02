module

import HigherToposTheory.Chapter4.DoldKanMappingFibers

/-! Moving witnesses for the Dold–Kan path objects of Hub #4097.

* The adjacent horn-kernel exchange on the simplicial abelian group of integer vertex tuples sends
  the simplex `(3, 0)`, whose only nonzero face is `d₀`, to `(0, -3)`: neither the zero tuple nor
  the input.
* For `K = ℤ[0]`, a degree-`0` cocycle of the path object `Q(K)` has equal endpoints, so the
  endpoint map on vertices misses `(0, 1)`, while `Γ T Q(K) ⟶ Γ T (K × K)` is a Kan fibration.
* For `K = ℤ[1]` (concentrated in degree `-1`), the degree-`0` cocycles of `Q(K)` over the zero
  vertex are exactly the triples `(0, 0, h)`, `h ∈ ℤ`, so the path fiber over the zero vertex has
  vertex group `ℤ` (a brutal truncation or a terminal fiber would give `0`).
* For the complex `K'` with `ℤ` in every degree and differential `𝟙 : K'⁻¹ ⟶ K'⁰`, the endpoints
  `0 ≠ 1` are joined by the degree-`0` cocycle `(0, 1, -1)` of `Q(K')`.
-/

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial

namespace HigherToposTheory.DoldKanMappingFibers.Examples

/-- The simplicial set of integer vertex tuples, `[n] ↦ ℤ^{n+1}`. -/
def TupleSpace : SSet.{0} where
  obj t := Fin (t.unop.len + 1) → ℤ
  map f := ↾fun x j ↦ x (f.unop.toOrderHom j)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (n : SimplexCategoryᵒᵖ) : AddCommGroup (TupleSpace.obj n) :=
  inferInstanceAs (AddCommGroup (Fin (n.unop.len + 1) → ℤ))

theorem tupleSpace_map_add {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (a b : TupleSpace.obj m) :
    TupleSpace.map f (a + b) = TupleSpace.map f a + TupleSpace.map f b :=
  rfl

/-- The edge `(3, 0)`: its face `d₀` vanishes and its face `d₁` is `3`. -/
def edge : TupleSpace _⦋1⦌ := fun j ↦ if j = 0 then 3 else 0

theorem edge_mem : edge ∈ hornKernel TupleSpace ((0 : Fin 1).succ) := by
  intro j hj
  fin_cases j
  · funext q; fin_cases q; rfl
  · exact absurd rfl hj

/-- The exchange `z ↦ z - s₀ d₁ z` sends `(3, 0)` to `(0, -3)`. -/
theorem edge_exchange :
    edge - TupleSpace.σ 0 (TupleSpace.δ (0 : Fin 1).succ edge) =
      fun j ↦ if j = 0 then 0 else -3 := by
  funext j; fin_cases j <;> rfl

example : edge - TupleSpace.σ 0 (TupleSpace.δ (0 : Fin 1).succ edge) ∈
    hornKernel TupleSpace ((0 : Fin 1).castSucc) :=
  sub_σ_δ_succ_mem tupleSpace_map_add 0 edge_mem

/-- The degree-`q` group of `ℤ[n]`: `ℤ` if `q = n` and `0` otherwise, as subgroups of `ℤ`. -/
abbrev concentratedX (n q : ℤ) : AddSubgroup ℤ := if q = n then ⊤ else ⊥

/-- `ℤ[n]`: the cochain complex with `ℤ` in degree `n`, `0` elsewhere and zero differentials. -/
abbrev concentrated (n : ℤ) : CochainComplex AddCommGrpCat.{0} ℤ where
  X q := AddCommGrpCat.of (concentratedX n q)
  d _ _ := 0

/-- The generator `1` of `ℤ[n]` in degree `n`. -/
def concentratedOne (n : ℤ) : (concentrated n).X n :=
  (⟨1, by rw [concentratedX, ite_eq_left rfl]; exact AddSubgroup.mem_top _⟩ :
    concentratedX n n)

theorem concentratedOne_ne_zero (n : ℤ) : concentratedOne n ≠ 0 := by
  intro h
  have := congrArg (fun x : concentratedX n n ↦ x.1) h
  exact one_ne_zero this

/-- A degree-`0` cocycle of `Q(ℤ[0])` has equal endpoints. -/
theorem pathComplex_concentrated_zero_cocycle_endpoints (v : (pathComplex (concentrated 0)).X 0)
    (hv : (pathComplex (concentrated 0)).d 0 1 v = 0) : v.1 = v.2.1 := by
  obtain ⟨x₀, x₁, h⟩ := v
  rw [fiberComplex_d_apply _ _ 0 1 rfl] at hv
  have h₃ : x₀ - x₁ - 0 = 0 := congrArg (fun w ↦ w.2.2) hv
  exact sub_eq_zero.mp ((sub_zero _).symm.trans h₃)

open SSet.modelCategoryQuillen HomotopicalAlgebra in
/-- **Discriminator for `K = ℤ[0]`.** The endpoint map `Γ T Q(ℤ[0]) ⟶ Γ T (ℤ[0] × ℤ[0])` is a Kan
fibration, although the distinct vertices `0` and `1` are not the endpoints of any degree-`0`
cocycle of `Q(ℤ[0])`: the endpoint map is not surjective on vertices. -/
theorem concentrated_zero_discriminator :
    Fibration (Functor.whiskerRight (doldKanMap (pathEndpoints (concentrated 0)))
        (forget AddCommGrpCat.{0})) ∧
      ¬ ∃ v : (pathComplex (concentrated 0)).X 0, (pathComplex (concentrated 0)).d 0 1 v = 0 ∧
        v.1 = 0 ∧ v.2.1 = concentratedOne 0 := by
  refine ⟨fibration_doldKanMap_pathEndpoints _, ?_⟩
  rintro ⟨v, hv, h₀, h₁⟩
  have := pathComplex_concentrated_zero_cocycle_endpoints v hv
  rw [h₀, h₁] at this
  exact concentratedOne_ne_zero 0 this.symm

/-- **Discriminator for `K = ℤ[1]`** (concentrated in degree `-1`). The degree-`0` cocycles of
`Q(ℤ[1])` over the zero vertex are exactly the triples `(0, 0, h)` for `h ∈ ℤ`: the path fiber over
the zero vertex has vertex group `ℤ`, not `0` as for a brutal truncation or the terminal fiber. -/
def concentrated_neg_one_fiberVertices :
    {v : (pathComplex (concentrated (-1))).X 0 //
      (pathComplex (concentrated (-1))).d 0 1 v = 0 ∧ v.1 = 0 ∧ v.2.1 = 0} ≃ ℤ where
  toFun v := (v.1.2.2 : concentratedX (-1) (0 - 1)).1
  invFun h := ⟨((0 : (concentrated (-1)).X 0), (0 : (concentrated (-1)).X 0),
      (⟨h, by rw [concentratedX, ite_eq_left (by norm_num)]; exact AddSubgroup.mem_top _⟩ :
        concentratedX (-1) (0 - 1))),
    by rw [fiberComplex_d_apply _ _ 0 1 rfl]; rfl, rfl, rfl⟩
  left_inv v := by
    obtain ⟨⟨x₀, x₁, h⟩, -, h₀, h₁⟩ := v
    change x₀ = 0 at h₀
    change x₁ = 0 at h₁
    subst h₀ h₁
    rfl
  right_inv _ := rfl

/-- `ℤ` in every degree with differential `𝟙 : K⁻¹ ⟶ K⁰` and zero otherwise. -/
def unitStep : CochainComplex AddCommGrpCat.{0} ℤ where
  X _ := AddCommGrpCat.of ℤ
  d i j := if i = -1 ∧ j = 0 then 𝟙 _ else 0
  shape i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    rw [ite_eq_right (by omega)]
  d_comp_d' i j k _ _ := by
    by_cases hj : j = -1 ∧ k = 0
    · rw [ite_eq_right (show ¬ (i = -1 ∧ j = 0) by omega), zero_comp]
    · rw [ite_eq_right hj, comp_zero]

/-- The distinct endpoints `0` and `1` of `unitStep` are joined by the degree-`0` cocycle
`(0, 1, -1)` of `Q(unitStep)`. -/
theorem unitStep_d_zero_one : unitStep.d 0 1 = 0 := by
  change (if (0 : ℤ) = -1 ∧ (1 : ℤ) = 0 then 𝟙 _ else 0) = _
  exact ite_eq_right (by decide)

theorem unitStep_d_neg_one_zero : unitStep.d (0 - 1) (1 - 1) = 𝟙 _ := by
  change (if (0 - 1 : ℤ) = -1 ∧ (1 - 1 : ℤ) = 0 then 𝟙 _ else 0) = _
  exact ite_eq_left (by decide)

theorem pathComplex_unitStep_cocycle :
    (pathComplex unitStep).d 0 1 ((0 : ℤ), (1 : ℤ), (-1 : ℤ)) = 0 := by
  rw [fiberComplex_d_apply _ _ 0 1 rfl]
  simp only [fiberDHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, unitStep_d_zero_one,
    unitStep_d_neg_one_zero]
  rfl

/-- The actual good truncation retains the mapping-fiber pullback for the
nonconstant-differential complex and the two different maps zero and identity. -/
theorem unitStep_truncated_zero_id_pullback :
    IsPullback
      (truncLE'Map (fiberToPath (0 : unitStep ⟶ unitStep) (𝟙 unitStep))
        ComplexShape.embeddingDownNat)
      (truncLE'Map (fiberEndpoints (0 : unitStep ⟶ unitStep) (𝟙 unitStep))
        ComplexShape.embeddingDownNat)
      (truncLE'Map (pathEndpoints unitStep) ComplexShape.embeddingDownNat)
      (truncLE'Map (prodComplexMap (0 : unitStep ⟶ unitStep) (𝟙 unitStep))
        ComplexShape.embeddingDownNat) :=
  isPullback_truncLE' (isPullback_fiberComplex (0 : unitStep ⟶ unitStep) (𝟙 unitStep))

end HigherToposTheory.DoldKanMappingFibers.Examples
