module

public import HigherToposTheory.Chapter3.MappingSimplexRelativeNerve
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexFunctoriality
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.SetTheory.Cardinal.Finite
import all HigherToposTheory.Chapter3.MappingSimplexRelativeNerve

/-!
# Remark 3.2.5.3 erratum repair and strict-isomorphism criterion

[HTT Remark 3.2.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=214)
(April 9, 2017, printed p. 196) states that for a functor `f : [n] → Set_Δ`
corresponding to a composable sequence `φ : X₀ → ⋯ → Xₙ`, there is a canonical
map `N_f([n]) → M^op(φ)` over `Δ^n` inducing an isomorphism on each fiber.
As recorded in
[Hub #3384](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3384),
the printed direction is reversed: the canonical comparison goes from the
covariant mapping simplex `M^op(φ)` (`covariantMappingSimplex`) to the relative
nerve `N_f([n])` (`relativeNerve (relativeNerveOrdinalDiagram A)`), already
mounted in `HigherToposTheory.Chapter3.MappingSimplexRelativeNerve` as
`covariantMappingSimplexToRelativeNerve`.

This module formalizes:
1. Public characterizing equations, diagram naturality, and vertex-fiber
   isomorphism of `covariantMappingSimplexToRelativeNerve`.
2. Formal refutation of the printed direction `N_f([1]) → M^op(φ)` (following
   `@Dharmavati213`,
   [Hub #3384](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3384)):
   for `φ₀ : Δ[0] ⟶ Δ[1]` picking vertex `0`, we construct explicit
   isomorphisms `N_{φ₀}([1]) ≅ Δ[2]` and `M^op(φ₀) ≅ Λ[2, 1]` under which
   `covariantMappingSimplexToRelativeNerve` corresponds to `Λ[2, 1].ι`, and
   prove that no morphism `N_{φ₀}([1]) ⟶ M^op(φ₀)` over `Δ[1]` is injective
   on the fiber over vertex `1` (hence none induces fiberwise isomorphisms).
3. Exact one-arrow strict-isomorphism criterion and degree-1 insufficiency
   negative control (following `@Yonoha`,
   [Hub #3384#issuecomment-7942660438](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3384#issuecomment-7942660438)):
   for any `f : X ⟶ Y` in `SSet.{u}`, on every mixed base simplex
   `α_{p, k} : ⦋k⦌ ⟶ ⦋1⦌` (`p < k`), the relative-nerve fiber over `α_{p, k}`
   is equivalent to the pullback `X_p ×_{Y_p} Y_k` and the comparison map is
   `z ↦ (z|_{[p]}, f_k(z))`. The comparison
   `covariantMappingSimplexToRelativeNerve (arrowDiagram f)` is a strict
   isomorphism if and only if all mixed-chart maps (`p < k`) are bijective,
   equivalently if and only if all `p = 0` initial-vertex chart maps (`k ≥ 1`)
   are bijective (equivalently, `f` has unique right lifting against
   `0 : Δ[0] ⟶ Δ[k]` for all `k ≥ 1`). Positive controls include isomorphisms,
   summand inclusions `coprod.inl : X ⟶ X ⨿ Z`, and fold maps
   `coprod.desc (𝟙 X) (𝟙 X) : X ⨿ X ⟶ X`. Testing degree `k = 1` alone does
   not suffice: for `∂Δ[2].ι : ∂Δ[2] ⟶ Δ[2]`, the `α = (0, 1)` chart is a
   bijection (`6 → 6`), whereas the `α = (0, 0, 1)` chart maps `9 → 10` and
   misses `(face 01, 𝟙 ⦋2⦌)`.

## Attribution

- Printed-direction refutation and `Δ[0] ⟶ Δ[1]` counterexample (`N_f([1]) ≅ Δ[2]`,
  `M^op(φ) ≅ Λ[2, 1]`): adapted from `@Dharmavati213`,
  [Hub #3384](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3384)
  (`not_injective_vertexOne_of_over_deltaOne`,
  `no_degreeZero_injective_relativeNerve_to_covariantMappingSimplex`,
  `no_fiberwiseIso_relativeNerve_to_covariantMappingSimplex`,
  `relativeNerve_initialVertexArrow_iso`,
  `covariantMappingSimplex_initialVertexArrow_iso`,
  `covariantMappingSimplexToRelativeNerve_initialVertexArrow_eq_horn`,
  `not_isIso_covariantMappingSimplexToRelativeNerve_initialVertexArrow`).
- Exact one-arrow strict-isomorphism criterion, reduction to `p = 0`, and the
  `∂Δ[2] ↪ Δ[2]` degree-1 insufficiency witness (`6 → 6`, `9 → 10`, missing
  `(face 01, 𝟙 ⦋2⦌)`): adapted from `@Yonoha`,
  [Hub #3384#issuecomment-7942660438](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3384#issuecomment-7942660438)
  (`relativeNerveMixedFiberEquiv`, `relativeNerveMixedFiberEquiv_comparison`,
  `bijective_mixedChartMap_of_initialVertex`,
  `isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_mixedChart`,
  `isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_initialVertex`,
  `isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_uniqueInitialLift`,
  `bijective_initialVertexChartMap_boundaryTwo_one`,
  `card_boundaryTwo_one`, `card_mixedChartPullback_boundaryTwo_zero_one`,
  `card_boundaryTwo_two`, `card_mixedChartPullback_boundaryTwo_one_two`,
  `boundaryTwoMissingElement`, `boundaryTwoMissingElement_notMem_range`,
  `not_surjective_mixedChartMap_boundaryTwo_one_two`,
  `not_isIso_covariantMappingSimplexToRelativeNerve_boundaryTwo`,
  `exists_bijective_degreeOne_not_isIso_comparison`).
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.MappingSimplexRelativeNerveCriterion

noncomputable section

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin2_eq_one_of_ne_zero {i : Fin 2} (h : i ≠ 0) : i = 1 :=
  (fin2_eq_zero_or_one i).resolve_left h

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma prefixInclusion_refl (n : ℕ) : prefixInclusion (le_refl n) = 𝟙 ⦋n⦌ := by
  ext r : 3
  rfl

private lemma eq_heq_of_eqToHom_comp {X A B : SSet.{u}} (hAB : A = B) {f : X ⟶ A} {g : X ⟶ B}
    (h : f ≫ eqToHom hAB = g) : HEq f g := by
  subst hAB
  simpa using h

private lemma uliftFin_functor_ext {m n : ℕ}
    {F G : Fin (m + 1) ⥤ ULift.{u} (Fin (n + 1))}
    (h : ∀ j, F.obj j = G.obj j) : F = G :=
  CategoryTheory.Functor.ext h (fun _ _ _ ↦ Subsingleton.elim _ _)

private lemma stdSimplex_objEquiv_map {m n : SimplexCategoryᵒᵖ} {r : ℕ}
    (a : m ⟶ n) (s : (Δ[r] : SSet.{u}).obj m) :
    SSet.stdSimplex.objEquiv (Δ[r].map a s) = a.unop ≫ SSet.stdSimplex.objEquiv s := by
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  rw [SSet.stdSimplex.map_objEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma heq_of_subsingleton_eq {α β : Type u} (h : α = β) [Subsingleton β]
    (a : α) (b : β) : HEq a b := by
  subst h
  exact heq_of_eq (Subsingleton.elim a b)

private lemma heq_of_eqToHom_app {A B : SSet.{u}} (hAB : A = B) (d : SimplexCategoryᵒᵖ)
    (u : A.obj d) (v : B.obj d) (h : (eqToHom hAB).app d u = v) : HEq u v := by
  subst hAB
  simpa [eqToHom_refl] using h

private lemma subsingleton_deltaZero (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{u}).obj d) := by
  refine ⟨fun a b ↦ ?_⟩
  apply stdSimplex.ext
  intro i
  exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm

/-! ### 1. Characterizing equations, naturality, and fiberwise isomorphism -/

set_option backward.isDefEq.respectTransparency false in
/-- The base chain of the relative-nerve comparison applied to a mapping-simplex
cell `(f, x)` is the lifted monotone map `f`. -/
theorem covariantMappingSimplexToRelativeNerve_app_base {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (f : d.unop ⟶ ⦋n⦌) (x : (A.obj (f.toOrderHom 0)).obj d) :
    ((covariantMappingSimplexToRelativeNerve A).app d ⟨f, x⟩).base =
      ((ULift.orderIso : ULift.{u} (Fin (n + 1)) ≃o Fin (n + 1)).symm.monotone.comp
        f.toOrderHom.monotone).functor := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The `j`-th initial-segment value of the relative-nerve comparison applied to
`(f, x)` restricts `x` to `[j]` and transports it along `f(0) ≤ f(j)`
(heterogeneous form usable from downstream `module`s without `import all`). -/
theorem covariantMappingSimplexToRelativeNerve_app_value_heq {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (f : d.unop ⟶ ⦋n⦌) (x : (A.obj (f.toOrderHom 0)).obj d) (j : Fin (d.unop.len + 1)) :
    HEq (((covariantMappingSimplexToRelativeNerve A).app d ⟨f, x⟩).value j)
      (SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
        SSet.yonedaEquiv.symm x ≫ A.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le j)))) := by
  exact HEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- Equation form of `covariantMappingSimplexToRelativeNerve_app_value_heq`
composed with the object-level transport along `app_base`. -/
theorem covariantMappingSimplexToRelativeNerve_app_value {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (f : d.unop ⟶ ⦋n⦌) (x : (A.obj (f.toOrderHom 0)).obj d) (j : Fin (d.unop.len + 1)) :
    ((covariantMappingSimplexToRelativeNerve A).app d ⟨f, x⟩).value j ≫
      eqToHom (congrArg (fun b : ComposableArrows (ULift.{u} (Fin (n + 1))) d.unop.len ↦
        (relativeNerveOrdinalDiagram A).obj (b.obj j))
        (covariantMappingSimplexToRelativeNerve_app_base A d f x)) =
      SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
        SSet.yonedaEquiv.symm x ≫ A.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le j))) := by
  change ((covariantMappingSimplexToRelativeNerve A).app d ⟨f, x⟩).value j ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The corrected comparison `covariantMappingSimplexToRelativeNerve` is natural
in the ordinal diagram `A : Fin (n + 1) ⥤ SSet.{u}`. -/
theorem covariantMappingSimplexToRelativeNerve_naturality {n : ℕ}
    {A B : Fin (n + 1) ⥤ SSet.{u}} (η : A ⟶ B) :
    covariantMappingSimplexDiagramMap η ≫ covariantMappingSimplexToRelativeNerve B =
      covariantMappingSimplexToRelativeNerve A ≫
        relativeNerveMap (Functor.whiskerLeft
          (ULift.orderIso : ULift.{u} (Fin (n + 1)) ≃o Fin (n + 1)).monotone.functor η) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, x⟩
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  change SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
      SSet.yonedaEquiv.symm ((η.app (f.toOrderHom 0)).app d x) ≫
        B.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le j))) =
    (SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
      SSet.yonedaEquiv.symm x ≫
        A.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le j)))) ≫
      η.app (f.toOrderHom j)
  have hη : SSet.yonedaEquiv.symm ((η.app (f.toOrderHom 0)).app d x) =
      SSet.yonedaEquiv.symm x ≫ η.app (f.toOrderHom 0) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hη, Category.assoc, Category.assoc, Category.assoc,
    ← η.naturality (homOfLE (f.toOrderHom.monotone (Fin.zero_le j)))]

/-- The corrected comparison `M^op(A) ⟶ N_A([n])` induces an isomorphism on
every strict vertex fiber `i : Fin (n + 1)`. -/
theorem isIso_covariantMappingSimplexFiberComparison_relativeNerve {n : ℕ}
    (A : Fin (n + 1) ⥤ SSet.{u}) (i : Fin (n + 1)) :
    IsIso (covariantMappingSimplexFiberComparison A (relativeNerveOrdinalProjection A)
      (covariantMappingSimplexToRelativeNerve A)
      (covariantMappingSimplexToRelativeNerve_projection A) i) := by
  rw [covariantMappingSimplexToRelativeNerve_fiberComparison]
  infer_instance

/-! ### 2. One-arrow diagrams and mixed base simplices -/

/-- The covariant ordinal diagram on `Fin 2` corresponding to a single arrow
`f : X ⟶ Y` in `SSet.{u}`. -/
@[expose] def arrowDiagram {X Y : SSet.{u}} (f : X ⟶ Y) : Fin 2 ⥤ SSet.{u} where
  obj
    | ⟨0, _⟩ => X
    | ⟨1, _⟩ => Y
  map {i j} a :=
    match i, j, a with
    | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 X
    | ⟨0, _⟩, ⟨1, _⟩, _ => f
    | ⟨1, _⟩, ⟨1, _⟩, _ => 𝟙 Y
    | ⟨1, _⟩, ⟨0, _⟩, a => absurd (show (1 : ℕ) ≤ 0 from a.le) (Nat.not_succ_le_zero 0)
  map_id
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  map_comp {i j k} a b :=
    match i, j, k, a, b with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => (Category.id_comp _).symm
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => (Category.id_comp _).symm
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => (Category.comp_id _).symm
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => (Category.id_comp _).symm
    | ⟨1, _⟩, ⟨0, _⟩, _, a, _ => absurd (show (1 : ℕ) ≤ 0 from a.le) (Nat.not_succ_le_zero 0)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, b => absurd (show (1 : ℕ) ≤ 0 from b.le) (Nat.not_succ_le_zero 0)

@[simp]
theorem arrowDiagram_obj_zero {X Y : SSet.{u}} (f : X ⟶ Y) :
    (arrowDiagram f).obj 0 = X :=
  rfl

@[simp]
theorem arrowDiagram_obj_one {X Y : SSet.{u}} (f : X ⟶ Y) :
    (arrowDiagram f).obj 1 = Y :=
  rfl

@[simp]
theorem arrowDiagram_map_zero_one {X Y : SSet.{u}} (f : X ⟶ Y) :
    (arrowDiagram f).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = f :=
  rfl

/-- The mixed base simplex `α_{p, k} : ⦋k⦌ ⟶ ⦋1⦌` whose last initial zero is
`p < k`: it sends `j ≤ p` to `0` and `j > p` to `1`. -/
@[expose] def mixedBaseSimplex {p k : ℕ} (_h : p < k) : ⦋k⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun j ↦ if j.val ≤ p then 0 else 1
      monotone' := fun i j hij ↦ by
        by_cases hi : i.val ≤ p <;> by_cases hj : j.val ≤ p <;> simp [hi, hj]
        exact absurd (le_trans (show i.val ≤ j.val from hij) hj) hi }

theorem mixedBaseSimplex_apply_le {p k : ℕ} (h : p < k) {j : Fin (k + 1)} (hj : j.val ≤ p) :
    (mixedBaseSimplex h).toOrderHom j = 0 := by
  change (if j.val ≤ p then (0 : Fin 2) else 1) = 0
  simp [hj]

theorem mixedBaseSimplex_apply_gt {p k : ℕ} (h : p < k) {j : Fin (k + 1)} (hj : p < j.val) :
    (mixedBaseSimplex h).toOrderHom j = 1 := by
  have hnot : ¬ j.val ≤ p := Nat.not_le.mpr hj
  change (if j.val ≤ p then (0 : Fin 2) else 1) = 1
  simp [hnot]

@[simp]
theorem mixedBaseSimplex_apply_zero {p k : ℕ} (h : p < k) :
    (mixedBaseSimplex h).toOrderHom 0 = 0 :=
  mixedBaseSimplex_apply_le h (Nat.zero_le p)

@[simp]
theorem mixedBaseSimplex_apply_last {p k : ℕ} (h : p < k) :
    (mixedBaseSimplex h).toOrderHom (Fin.last k) = 1 :=
  mixedBaseSimplex_apply_gt h h

/-- Every `k`-simplex `α : ⦋k⦌ ⟶ ⦋1⦌` is constant `0`, constant `1`, or a
mixed simplex `mixedBaseSimplex h` for a unique last initial zero `p < k`. -/
theorem simplexToOne_cases {k : ℕ} (α : ⦋k⦌ ⟶ ⦋1⦌) :
    α = SimplexCategory.const ⦋k⦌ ⦋1⦌ 0 ∨
    α = SimplexCategory.const ⦋k⦌ ⦋1⦌ 1 ∨
    ∃ (p : ℕ) (h : p < k), α = mixedBaseSimplex h := by
  by_cases hlast : α.toOrderHom (Fin.last k) = 0
  · left
    ext j : 3
    exact le_antisymm (hlast ▸ α.toOrderHom.monotone (Fin.le_last j)) (Fin.zero_le _)
  · by_cases hzero : α.toOrderHom 0 = 1
    · right; left
      ext j : 3
      have h1 : (1 : Fin 2) ≤ α.toOrderHom j := hzero ▸ α.toOrderHom.monotone (Fin.zero_le j)
      exact le_antisymm (Fin.le_last _) h1
    · right; right
      have h0 : α.toOrderHom 0 = 0 := (fin2_eq_zero_or_one _).resolve_right hzero
      have h1 : α.toOrderHom (Fin.last k) = 1 := fin2_eq_one_of_ne_zero hlast
      let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun j ↦ α.toOrderHom j = 0)
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      let m : Fin (k + 1) := S.max' hSne
      have hm0 : α.toOrderHom m = 0 := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      have hmne : m ≠ Fin.last k := by
        intro heq
        rw [heq, h1] at hm0
        exact absurd hm0 (by decide)
      have hmk : m.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt) (by
        intro hval
        exact hmne (Fin.ext hval))
      refine ⟨m.val, hmk, ?_⟩
      ext j : 3
      by_cases hj : j.val ≤ m.val
      · have hle : j ≤ m := hj
        have hα : α.toOrderHom j = 0 :=
          le_antisymm (hm0 ▸ α.toOrderHom.monotone hle) (Fin.zero_le _)
        exact hα.trans (mixedBaseSimplex_apply_le hmk hj).symm
      · have hgt : m < j := Nat.lt_of_not_ge hj
        have hαne : α.toOrderHom j ≠ 0 := by
          intro hj0
          have hjmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
          exact absurd (S.le_max' j hjmem) (not_le.mpr hgt)
        have hα1 : α.toOrderHom j = 1 := fin2_eq_one_of_ne_zero hαne
        exact hα1.trans (mixedBaseSimplex_apply_gt hmk hgt).symm

/-! ### 3. Refutation of printed HTT Remark 3.2.5.3 (Hub #3384) -/

/-- The vertex-0 inclusion `Δ[0] ⟶ Δ[1]`, used in Hub #3384 to refute the
printed direction `N_f([1]) → M^op(φ)` of HTT Remark 3.2.5.3. -/
@[expose] def initialVertexArrow : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)

/-- The one-arrow diagram `Δ[0] ⟶ Δ[1]` picking vertex `0`. -/
abbrev initialVertexArrowDiagram : Fin 2 ⥤ SSet.{u} :=
  arrowDiagram initialVertexArrow.{u}

/-- The 0-simplex `(1, v)` in the fiber over vertex `1` of `N_{φ₀}([1])`. -/
@[expose] def initialVertexRefutationVertex (v : Fin 2) :
    RelativeNerve.Simplex (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) 0 where
  base := (Functor.const _).obj (ULift.up (1 : Fin 2))
  value j := SSet.stdSimplex.map (SimplexCategory.const ⦋j.val⦌ ⦋1⦌ v)
  compatible {i j} _ := by
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi hj
    change SSet.stdSimplex.map (prefixInclusion (le_refl 0)) ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) ≫ 𝟙 Δ[1]
    have hpre : prefixInclusion (le_refl 0) = 𝟙 ⦋0⦌ := by ext r : 3; rfl
    rw [hpre, SSet.stdSimplex.{u}.map_id ⦋0⦌, Category.id_comp, Category.comp_id]

private def refutationEdgeHom (v : Fin 2) : ⦋1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun r ↦ if r = 0 then 0 else v
      monotone' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ }

private def initialVertexRefutationEdge (v : Fin 2) :
    RelativeNerve.Simplex (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) 1 where
  base := ((ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.comp
    (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).toOrderHom.monotone).functor
  value := fun j ↦
    match j with
    | ⟨0, _⟩ => 𝟙 Δ[0]
    | ⟨1, _⟩ => SSet.stdSimplex.map (refutationEdgeHom v)
  compatible {i j} h := by
    fin_cases i <;> fin_cases j
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · change SSet.stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) ≫
          SSet.stdSimplex.map (refutationEdgeHom v) = 𝟙 Δ[0] ≫ initialVertexArrow.{u}
      rw [Category.id_comp, ← SSet.stdSimplex.{u}.map_comp]
      congr 1
      ext k : 3
      fin_cases k
      rfl
    · exact absurd h (by decide)
    · change SSet.stdSimplex.map (prefixInclusion (le_refl 1)) ≫ _ = _ ≫ 𝟙 _
      rw [prefixInclusion_refl, SSet.stdSimplex.{u}.map_id ⦋1⦌, Category.id_comp, Category.comp_id]

theorem initialVertexRefutationVertex_zero_ne_one :
    initialVertexRefutationVertex.{u} 0 ≠ initialVertexRefutationVertex.{u} 1 := by
  intro h
  have hval : HEq ((initialVertexRefutationVertex.{u} 0).value 0)
      ((initialVertexRefutationVertex.{u} 1).value 0) := by
    rw [h]
  have hEq : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := eq_of_heq hval
  have hv := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 0) hEq
  exact absurd hv (by decide)

private theorem initialVertexRefutationEdge_d0 (v : Fin 2) :
    (initialVertexRefutationEdge.{u} v).restrict (SimplexCategory.δ (0 : Fin 2)) =
      initialVertexRefutationVertex.{u} v := by
  refine Simplex.ext_value ?_ fun j ↦ ?_
  · exact uliftFin_functor_ext (fun a ↦ by fin_cases a; rfl)
  · have hj : j = 0 := Fin.eq_zero j
    subst hj
    refine eq_heq_of_eqToHom_comp rfl ?_
    rw [eqToHom_refl, Category.comp_id]
    have hpre : prefixRestriction (SimplexCategory.δ (0 : Fin 2)) 0 ≫ refutationEdgeHom v =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ v := by
      ext k : 3
      fin_cases k
      rfl
    exact (SSet.stdSimplex.{u}.map_comp (prefixRestriction (SimplexCategory.δ (0 : Fin 2)) 0)
      (refutationEdgeHom v)).symm.trans (congrArg SSet.stdSimplex.map hpre)

set_option backward.isDefEq.respectTransparency false in
/-- Hub #3384 core obstruction: every simplicial map
`N_{φ₀}([1]) ⟶ M^op(φ₀)` over `Δ[1]` sends the two distinct vertices `(1, 0)`
and `(1, 1)` of the vertex-1 fiber to the same vertex. -/
theorem not_injective_vertexOne_of_over_deltaOne
    (g : relativeNerve (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) ⟶
      covariantMappingSimplex initialVertexArrowDiagram.{u})
    (hg : g ≫ covariantMappingSimplexProjection _ = relativeNerveOrdinalProjection _) :
    g.app (op ⦋0⦌) (initialVertexRefutationVertex.{u} 0) =
      g.app (op ⦋0⦌) (initialVertexRefutationVertex.{u} 1) := by
  have hbase (v : Fin 2) :
      (g.app (op ⦋1⦌) (initialVertexRefutationEdge.{u} v)).1 = 𝟙 ⦋1⦌ := by
    have hproj := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋1⦌))
      (initialVertexRefutationEdge.{u} v)
    have h1 : SSet.stdSimplex.objEquiv.symm
        (g.app (op ⦋1⦌) (initialVertexRefutationEdge.{u} v)).1 =
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      refine hproj.trans ?_
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    exact SSet.stdSimplex.objEquiv.symm.injective h1
  have hedge : g.app (op ⦋1⦌) (initialVertexRefutationEdge.{u} 0) =
      g.app (op ⦋1⦌) (initialVertexRefutationEdge.{u} 1) := by
    rcases hg0 : g.app (op ⦋1⦌) (initialVertexRefutationEdge.{u} 0) with ⟨f0, x0⟩
    rcases hg1 : g.app (op ⦋1⦌) (initialVertexRefutationEdge.{u} 1) with ⟨f1, x1⟩
    have hf0 : f0 = 𝟙 ⦋1⦌ := by simpa [hg0] using hbase 0
    have hf1 : f1 = 𝟙 ⦋1⦌ := by simpa [hg1] using hbase 1
    subst hf0 hf1
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (subsingleton_deltaZero (op ⦋1⦌)).elim x0 x1
  have hnat (v : Fin 2) :
      g.app (op ⦋0⦌) (initialVertexRefutationVertex.{u} v) =
        (covariantMappingSimplex initialVertexArrowDiagram.{u}).map
          (SimplexCategory.δ (0 : Fin 2)).op
          (g.app (op ⦋1⦌) (initialVertexRefutationEdge.{u} v)) := by
    rw [← initialVertexRefutationEdge_d0 v]
    exact (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (initialVertexRefutationEdge.{u} v))
  rw [hnat 0, hnat 1, hedge]

/-- Refutation of printed HTT Remark 3.2.5.3 (Hub #3384): for the initial
vertex arrow `Δ[0] ⟶ Δ[1]`, there is no map `N_f([1]) ⟶ M^op(φ)` over `Δ[1]`
whose degree-0 component is injective. -/
theorem no_degreeZero_injective_relativeNerve_to_covariantMappingSimplex :
    ¬ ∃ (g : relativeNerve (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) ⟶
        covariantMappingSimplex initialVertexArrowDiagram.{u}),
        g ≫ covariantMappingSimplexProjection _ = relativeNerveOrdinalProjection _ ∧
        Function.Injective (g.app (op ⦋0⦌)) := by
  rintro ⟨g, hg, hinj⟩
  exact initialVertexRefutationVertex_zero_ne_one
    (hinj (not_injective_vertexOne_of_over_deltaOne g hg))

/-- The induced morphism on strict pullback fibers over vertex `i` of `Δ[n]`
determined by a morphism `g : X ⟶ Y` over `Δ[n]`. -/
@[expose] def vertexFiberOverMap {n : ℕ} {X Y : SSet.{u}}
    (p : X ⟶ Δ[n]) (q : Y ⟶ Δ[n]) (g : X ⟶ Y) (hg : g ≫ q = p) (i : Fin (n + 1)) :
    pullback p (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ⟶
      pullback q (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) :=
  pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _)
    (by rw [Category.assoc, hg, pullback.condition])

set_option backward.isDefEq.respectTransparency false in
/-- Refutation of printed HTT Remark 3.2.5.3 (Hub #3384): for the initial
vertex arrow `Δ[0] ⟶ Δ[1]`, there is no map `N_f([1]) ⟶ M^op(φ)` over `Δ[1]`
inducing an isomorphism on every strict vertex fiber (indeed, already failing
at vertex `1`). -/
theorem no_fiberwiseIso_relativeNerve_to_covariantMappingSimplex :
    ¬ ∃ (g : relativeNerve (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) ⟶
        covariantMappingSimplex initialVertexArrowDiagram.{u})
        (hg : g ≫ covariantMappingSimplexProjection _ = relativeNerveOrdinalProjection _),
        ∀ i : Fin 2, IsIso (vertexFiberOverMap
          (relativeNerveOrdinalProjection initialVertexArrowDiagram.{u})
          (covariantMappingSimplexProjection initialVertexArrowDiagram.{u}) g hg i) := by
  rintro ⟨g, hg, hiso⟩
  let fibMap := vertexFiberOverMap
    (relativeNerveOrdinalProjection initialVertexArrowDiagram.{u})
    (covariantMappingSimplexProjection initialVertexArrowDiagram.{u}) g hg 1
  have : IsIso fibMap := hiso 1
  let e := relativeNerveOrdinalFiberIso initialVertexArrowDiagram.{u} 1
  have hcomp : e.hom ≫ fibMap ≫
      pullback.fst (covariantMappingSimplexProjection initialVertexArrowDiagram.{u})
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) =
      relativeNerveFiberInclusion (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u})
        (ULift.up 1) ≫ g := by
    have hfst : fibMap ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g := pullback.lift_fst _ _ _
    rw [hfst, ← Category.assoc, relativeNerveOrdinalFiberIso_hom_fst]
  have : ∀ d : SimplexCategoryᵒᵖ,
      Mono ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
        (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d) := fun d ↦
    (mono_iff_injective _).mpr (fun a b _ ↦ (subsingleton_deltaZero d).elim a b)
  have : Mono (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) := NatTrans.mono_of_mono_app _
  have : Mono (pullback.fst (covariantMappingSimplexProjection initialVertexArrowDiagram.{u})
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))) :=
    pullback.fst_of_mono
  have : Mono (relativeNerveFiberInclusion
      (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) (ULift.up 1) ≫ g) := by
    rw [← hcomp]
    exact mono_comp _ _
  let v0 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  let v1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  have hfib (v : Fin 2) :
      (relativeNerveFiberInclusion
        (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) (ULift.up 1)).app (op ⦋0⦌)
        (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v))) =
      initialVertexRefutationVertex.{u} v := by
    refine Simplex.ext_value rfl fun j ↦ ?_
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    apply heq_of_eq
    change SSet.stdSimplex.map (prefixInclusion (le_refl 0)) ≫
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v))) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
    rw [prefixInclusion_refl, SSet.stdSimplex.{u}.map_id ⦋0⦌, Category.id_comp,
      Equiv.symm_apply_apply]
  have hvEq : v0 ≫ (relativeNerveFiberInclusion
      (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) (ULift.up 1) ≫ g) =
      v1 ≫ (relativeNerveFiberInclusion
      (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) (ULift.up 1) ≫ g) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    change g.app (op ⦋0⦌) ((relativeNerveFiberInclusion
        (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) (ULift.up 1)).app (op ⦋0⦌)
        (SSet.yonedaEquiv v0)) =
      g.app (op ⦋0⦌) ((relativeNerveFiberInclusion
        (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) (ULift.up 1)).app (op ⦋0⦌)
        (SSet.yonedaEquiv v1))
    rw [hfib 0, hfib 1]
    exact not_injective_vertexOne_of_over_deltaOne g hg
  have heq : v0 = v1 := (cancel_mono _).mp hvEq
  have hne : v0 ≠ v1 := by
    intro h
    have hv := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom 0) h
    exact absurd hv (by decide)
  exact hne heq

/-! #### Explicit structural identifications `N_{φ₀}([1]) ≅ Δ[2]` and `M^op(φ₀) ≅ Λ[2, 1]` -/

private lemma initialVertex_obj_eq_zero {b : Fin 2} (h : b = 0) :
    (initialVertexArrowDiagram.{u}).obj b = Δ[0] := by
  subst h; rfl

private lemma initialVertex_obj_eq_one {b : Fin 2} (h : b = 1) :
    (initialVertexArrowDiagram.{u}).obj b = Δ[1] := by
  subst h; rfl

private lemma initialVertex_map_zero_one {a b : Fin 2} (hab : a ≤ b) (ha : a = 0) (hb : b = 1) :
    eqToHom (initialVertex_obj_eq_zero.{u} ha).symm ≫
      (initialVertexArrowDiagram.{u}).map (homOfLE hab) ≫
      eqToHom (initialVertex_obj_eq_one.{u} hb) = initialVertexArrow.{u} := by
  subst ha hb
  change eqToHom rfl ≫ initialVertexArrow.{u} ≫ eqToHom rfl = initialVertexArrow.{u}
  simp [eqToHom_refl]

private lemma initialVertex_map_one_one {a b : Fin 2} (hab : a ≤ b) (ha : a = 1) (hb : b = 1) :
    eqToHom (initialVertex_obj_eq_one.{u} ha).symm ≫
      (initialVertexArrowDiagram.{u}).map (homOfLE hab) ≫
      eqToHom (initialVertex_obj_eq_one.{u} hb) = 𝟙 Δ[1] := by
  subst ha hb
  change eqToHom rfl ≫ (𝟙 Δ[1]) ≫ eqToHom rfl = 𝟙 Δ[1]
  simp [eqToHom_refl]

private lemma initialVertex_map_zero_one' {a b : Fin 2} (hab : a ≤ b) (ha : a = 0) (hb : b = 1) :
    (initialVertexArrowDiagram.{u}).map (homOfLE hab) ≫
      eqToHom (initialVertex_obj_eq_one.{u} hb) =
      eqToHom (initialVertex_obj_eq_zero.{u} ha) ≫ initialVertexArrow.{u} := by
  subst ha hb
  change initialVertexArrow.{u} ≫ eqToHom rfl = eqToHom rfl ≫ initialVertexArrow.{u}
  simp [eqToHom_refl]

private lemma initialVertex_map_one_one' {a b : Fin 2} (hab : a ≤ b) (ha : a = 1) (hb : b = 1) :
    (initialVertexArrowDiagram.{u}).map (homOfLE hab) ≫
      eqToHom (initialVertex_obj_eq_one.{u} hb) =
      eqToHom (initialVertex_obj_eq_one.{u} ha) := by
  subst ha hb
  change (𝟙 Δ[1]) ≫ eqToHom rfl = eqToHom rfl
  simp [eqToHom_refl]

private def deltaTwoFiberOneMap {d : SimplexCategoryᵒᵖ} (s : (Δ[2] : SSet.{u}).obj d)
    (j : Fin (d.unop.len + 1)) : ⦋j.val⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom
    { toFun := fun r ↦ if (SSet.stdSimplex.objEquiv s).toOrderHom
        (r.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))) = 2 then 1 else 0
      monotone' := fun r₁ r₂ hr ↦ by
        by_cases h₁ : (SSet.stdSimplex.objEquiv s).toOrderHom
            (r₁.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))) = 2 <;>
          by_cases h₂ : (SSet.stdSimplex.objEquiv s).toOrderHom
            (r₂.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))) = 2 <;>
          simp [h₁, h₂]
        have hle : (2 : Fin 3) ≤ (SSet.stdSimplex.objEquiv s).toOrderHom
            (r₂.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))) :=
          h₁ ▸ (SSet.stdSimplex.objEquiv s).toOrderHom.monotone (show r₁.castLE _ ≤ r₂.castLE _ from hr)
        exact absurd (le_antisymm (Fin.le_last _) hle) h₂ }

set_option backward.isDefEq.respectTransparency false in
/-- Map `Δ[2] ⟶ N_{φ₀}([1])` sending a monotone map `β : [k] → [2]` to the
relative simplex over `j ↦ (if β j = 0 then 0 else 1)` with fiber-1 coordinates
given by `j ↦ (if β j = 2 then 1 else 0)`. -/
def deltaTwoToRelativeNerveInitialVertex :
    (Δ[2] : SSet.{u}) ⟶ relativeNerve (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) where
  app d := ↾fun s ↦
    let β := SSet.stdSimplex.objEquiv s
    let baseOrder : Fin (d.unop.len + 1) →o ULift.{u} (Fin 2) :=
      { toFun := fun j ↦ ULift.up (if β.toOrderHom j = 0 then 0 else 1)
        monotone' := fun i j hij ↦ by
          change (if β.toOrderHom i = 0 then (0 : Fin 2) else 1) ≤
            (if β.toOrderHom j = 0 then 0 else 1)
          by_cases hi : β.toOrderHom i = 0 <;> by_cases hj : β.toOrderHom j = 0 <;> simp [hi, hj]
          exact absurd (le_antisymm (hj ▸ β.toOrderHom.monotone hij) (Fin.zero_le _)) hi }
    { base := baseOrder.monotone.functor
      value := fun j ↦
        if h0 : β.toOrderHom j = 0 then
          (SSet.stdSimplex.isTerminalObj₀.from Δ[j.val]) ≫
            eqToHom (initialVertex_obj_eq_zero.{u}
              (show (baseOrder j).down = 0 by
                change (if β.toOrderHom j = 0 then (0 : Fin 2) else 1) = 0; simp [h0])).symm
        else
          SSet.stdSimplex.map (deltaTwoFiberOneMap s j) ≫
            eqToHom (initialVertex_obj_eq_one.{u}
              (show (baseOrder j).down = 1 by
                change (if β.toOrderHom j = 0 then (0 : Fin 2) else 1) = 1; simp [h0])).symm
      compatible := fun {i j} hij ↦ by
        by_cases hj0 : β.toOrderHom j = 0
        · have hbj : (baseOrder j).down = 0 := by
            change (if β.toOrderHom j = 0 then (0 : Fin 2) else 1) = 0; simp [hj0]
          have hterm : IsTerminal ((initialVertexArrowDiagram.{u}).obj (baseOrder j).down) := by
            rw [hbj]; exact SSet.stdSimplex.isTerminalObj₀
          exact hterm.hom_ext _ _
        · have hbj : (baseOrder j).down = 1 := by
            change (if β.toOrderHom j = 0 then (0 : Fin 2) else 1) = 1; simp [hj0]
          by_cases hi0 : β.toOrderHom i = 0
          · have hbi : (baseOrder i).down = 0 := by
              change (if β.toOrderHom i = 0 then (0 : Fin 2) else 1) = 0; simp [hi0]
            simp only [hi0, hj0, ↓reduceDIte]
            apply (cancel_mono (eqToHom (initialVertex_obj_eq_one.{u} hbj))).1
            rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
              Category.assoc, Category.assoc]
            erw [initialVertex_map_zero_one.{u} _ hbi hbj]
            rw [← SSet.stdSimplex.{u}.map_comp]
            have hterm : SSet.stdSimplex.isTerminalObj₀.from Δ[i.val] =
                SSet.stdSimplex.map (SimplexCategory.const ⦋i.val⦌ ⦋0⦌ 0) :=
              SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [hterm, initialVertexArrow, ← SSet.stdSimplex.{u}.map_comp]
            congr 1
            ext r : 3
            have hrle : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
                ((prefixInclusion (show i.val ≤ j.val from hij)).toOrderHom r) ≤ i :=
              Nat.le_of_lt_succ r.isLt
            have hr0 : β.toOrderHom (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
                ((prefixInclusion (show i.val ≤ j.val from hij)).toOrderHom r)) = 0 :=
              le_antisymm (hi0 ▸ β.toOrderHom.monotone hrle) (Fin.zero_le _)
            have hrne2 : β.toOrderHom (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
                ((prefixInclusion (show i.val ≤ j.val from hij)).toOrderHom r)) ≠ 2 := by
              rw [hr0]; decide
            change (if β.toOrderHom _ = 2 then (1 : Fin 2) else 0) = 0
            simp [hrne2]
          · have hbi : (baseOrder i).down = 1 := by
              change (if β.toOrderHom i = 0 then (0 : Fin 2) else 1) = 1; simp [hi0]
            simp only [hi0, hj0, ↓reduceDIte]
            apply (cancel_mono (eqToHom (initialVertex_obj_eq_one.{u} hbj))).1
            rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
              Category.assoc, Category.assoc]
            erw [initialVertex_map_one_one.{u} _ hbi hbj]
            rw [Category.comp_id, ← SSet.stdSimplex.{u}.map_comp]
            congr 1 }
  naturality {d d'} a := by
    apply ConcreteCategory.hom_ext
    intro s
    have hbase : SSet.stdSimplex.objEquiv (Δ[2].map a s) = a.unop ≫ SSet.stdSimplex.objEquiv s :=
      stdSimplex_objEquiv_map a s
    refine Simplex.ext_value ?_ fun j ↦ ?_
    · apply uliftFin_functor_ext
      intro j
      apply ULift.ext
      change (if (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j = 0 then (0 : Fin 2) else 1) =
        (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) = 0 then 0 else 1)
      rw [hbase]; rfl
    · have hj_eq : (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j =
          (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) := by
        rw [hbase]; rfl
      have hobj : (if (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j = 0
          then (0 : Fin 2) else 1) =
          (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) = 0
          then 0 else 1) := by rw [hj_eq]
      have hEqObj : (initialVertexArrowDiagram.{u}).obj
          (if (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j = 0 then 0 else 1) =
          (initialVertexArrowDiagram.{u}).obj
          (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) = 0 then 0 else 1) :=
        congrArg (initialVertexArrowDiagram.{u}).obj hobj
      refine eq_heq_of_eqToHom_comp hEqObj ?_
      by_cases h0 : (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) = 0
      · have hterm : IsTerminal ((initialVertexArrowDiagram.{u}).obj
            (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) = 0 then 0 else 1)) := by
          simp only [h0, ↓reduceIte, arrowDiagram_obj_zero]
          exact SSet.stdSimplex.isTerminalObj₀
        exact hterm.hom_ext _ _
      · have h0' : (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j ≠ 0 := by
          rw [hj_eq]; exact h0
        have hb1 : (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) = 0
            then (0 : Fin 2) else 1) = 1 := by simp [h0]
        apply (cancel_mono (eqToHom (initialVertex_obj_eq_one.{u} hb1))).1
        change ((if h : (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j = 0
            then _ else SSet.stdSimplex.map (deltaTwoFiberOneMap (Δ[2].map a s) j) ≫ eqToHom _) ≫
            eqToHom hEqObj) ≫ eqToHom _ =
          (SSet.stdSimplex.map (prefixRestriction a.unop j) ≫
            (if h : (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) = 0
              then _ else SSet.stdSimplex.map (deltaTwoFiberOneMap s (a.unop.toOrderHom j)) ≫
                eqToHom _)) ≫ eqToHom _
        simp only [h0, h0', ↓reduceDIte]
        rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans, eqToHom_refl,
          Category.comp_id, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id, ← SSet.stdSimplex.{u}.map_comp]
        congr 1

/-- Map `N_{φ₀}([1]) ⟶ Δ[2]` inverse to `deltaTwoToRelativeNerveInitialVertex`:
for a relative `k`-simplex `x`, vertex `j` maps to `0` if `x.base j = 0`, and to
`(value_j(j)).succ ∈ {1, 2}` if `x.base j = 1`. -/
def relativeNerveInitialVertexToDeltaTwo :
    relativeNerve (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) ⟶ Δ[2] where
  app d := ↾fun (x : RelativeNerve.Simplex (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) d.unop.len) ↦
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      { toFun := fun j ↦
          if h0 : (x.base.obj j).down = 0 then 0
          else
            let h1 : (x.base.obj j).down = 1 := fin2_eq_one_of_ne_zero h0
            ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
              (x.value j ≫ eqToHom (initialVertex_obj_eq_one.{u} h1)))).toOrderHom
              (Fin.last j.val)).succ
        monotone' := fun i j hij ↦ by
          by_cases hi0 : (x.base.obj i).down = 0
          · simp [hi0]
          · have hi1 : (x.base.obj i).down = 1 := fin2_eq_one_of_ne_zero hi0
            have hj1 : (x.base.obj j).down = 1 :=
              le_antisymm (Fin.le_last _) (hi1 ▸ (x.base.map (homOfLE hij)).le)
            have hj0 : (x.base.obj j).down ≠ 0 := by rw [hj1]; decide
            simp only [hi0, hj0, ↓reduceDIte]
            apply Fin.succ_le_succ_iff.mpr
            have hcast :
                SSet.stdSimplex.map (prefixInclusion (show i.val ≤ j.val from hij)) ≫
                  (x.value j ≫ eqToHom (initialVertex_obj_eq_one.{u} hj1)) =
                x.value i ≫ eqToHom (initialVertex_obj_eq_one.{u} hi1) := by
              rw [← Category.assoc, x.compatible hij, Category.assoc]
              exact congrArg (x.value i ≫ ·) (initialVertex_map_one_one'.{u} _ hi1 hj1)
            have hval := congrArg (fun f : (Δ[i.val] : SSet.{u}) ⟶ Δ[1] ↦
              (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom (Fin.last i.val)) hcast
            have hlhs : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
                (SSet.stdSimplex.map (prefixInclusion (show i.val ≤ j.val from hij)) ≫
                  (x.value j ≫ eqToHom (initialVertex_obj_eq_one.{u} hj1))))).toOrderHom
                  (Fin.last i.val) =
                (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
                  (x.value j ≫ eqToHom (initialVertex_obj_eq_one.{u} hj1)))).toOrderHom
                  ⟨i.val, Nat.lt_succ_of_le hij⟩ := by
              rw [← SSet.yonedaEquiv_naturality, stdSimplex_objEquiv_map]
              rfl
            rw [← hval, hlhs]
            exact (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv _)).toOrderHom.monotone
              (Fin.le_last ⟨i.val, Nat.lt_succ_of_le hij⟩) })
  naturality {d d'} a := by
    apply ConcreteCategory.hom_ext
    intro (x : RelativeNerve.Simplex (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) d.unop.len)
    apply stdSimplex.ext
    intro j
    change (if h0 : (x.base.obj (a.unop.toOrderHom j)).down = 0 then (0 : Fin 3) else _) =
      (SSet.stdSimplex.objEquiv (Δ[2].map a (SSet.stdSimplex.objEquiv.symm _))).toOrderHom j
    rw [stdSimplex_objEquiv_map, Equiv.apply_symm_apply]
    change (if h0 : (x.base.obj (a.unop.toOrderHom j)).down = 0 then (0 : Fin 3) else _) =
      (if h0 : (x.base.obj (a.unop.toOrderHom j)).down = 0 then (0 : Fin 3) else _)
    by_cases h0 : (x.base.obj (a.unop.toOrderHom j)).down = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte]
      congr 1
      change (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
        ((SSet.stdSimplex.map (prefixRestriction a.unop j) ≫
          x.value (a.unop.toOrderHom j)) ≫ eqToHom _))).toOrderHom (Fin.last j.val) = _
      rw [Category.assoc, ← SSet.yonedaEquiv_naturality, stdSimplex_objEquiv_map]
      rfl

/-- Hub #3384 structural identification: for `φ₀ : Δ[0] ⟶ Δ[1]` picking vertex
`0`, the relative nerve `N_{φ₀}([1])` is isomorphic to `Δ[2]`. -/
def relativeNerve_initialVertexArrow_iso :
    relativeNerve (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) ≅ Δ[2] where
  hom := relativeNerveInitialVertexToDeltaTwo.{u}
  inv := deltaTwoToRelativeNerveInitialVertex.{u}
  hom_inv_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro (x : RelativeNerve.Simplex (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) d.unop.len)
    have hbase : ∀ j : Fin (d.unop.len + 1),
        (if (SSet.stdSimplex.objEquiv
            (relativeNerveInitialVertexToDeltaTwo.app d x)).toOrderHom j = 0
          then (0 : Fin 2) else 1) = (x.base.obj j).down := by
      intro j
      change (if (if h0 : (x.base.obj j).down = 0 then (0 : Fin 3) else Fin.succ _) = 0
        then (0 : Fin 2) else 1) = (x.base.obj j).down
      by_cases h0 : (x.base.obj j).down = 0
      · simp [h0]
      · have h1 : (x.base.obj j).down = 1 := fin2_eq_one_of_ne_zero h0
        simp [h1]
    refine Simplex.ext_value ?_ fun j ↦ ?_
    · apply uliftFin_functor_ext
      intro j
      apply ULift.ext
      exact hbase j
    · have hEqObj : (initialVertexArrowDiagram.{u}).obj
          (if (SSet.stdSimplex.objEquiv
            (relativeNerveInitialVertexToDeltaTwo.app d x)).toOrderHom j = 0
          then (0 : Fin 2) else 1) =
          (initialVertexArrowDiagram.{u}).obj (x.base.obj j).down :=
        congrArg (initialVertexArrowDiagram.{u}).obj (hbase j)
      refine eq_heq_of_eqToHom_comp hEqObj ?_
      by_cases h0 : (x.base.obj j).down = 0
      · have hterm : IsTerminal ((initialVertexArrowDiagram.{u}).obj (x.base.obj j).down) := by
          rw [h0]; exact SSet.stdSimplex.isTerminalObj₀
        exact hterm.hom_ext _ _
      · have h1 : (x.base.obj j).down = 1 := fin2_eq_one_of_ne_zero h0
        have hβne0 : (SSet.stdSimplex.objEquiv
            (relativeNerveInitialVertexToDeltaTwo.app d x)).toOrderHom j ≠ 0 := by
          change (if h : (x.base.obj j).down = 0 then (0 : Fin 3) else Fin.succ _) ≠ 0
          simp [h0]
        apply (cancel_mono (eqToHom (initialVertex_obj_eq_one.{u} h1))).1
        change ((if h : (SSet.stdSimplex.objEquiv
              (relativeNerveInitialVertexToDeltaTwo.app d x)).toOrderHom j = 0
            then _ else SSet.stdSimplex.map
              (deltaTwoFiberOneMap (relativeNerveInitialVertexToDeltaTwo.app d x) j) ≫ eqToHom _) ≫
            eqToHom hEqObj) ≫ eqToHom (initialVertex_obj_eq_one.{u} h1) =
          x.value j ≫ eqToHom (initialVertex_obj_eq_one.{u} h1)
        simp only [hβne0, ↓reduceDIte]
        rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans, eqToHom_refl,
          Category.comp_id]
        apply SSet.yonedaEquiv.injective
        apply SSet.stdSimplex.objEquiv.injective
        ext r : 3
        let r' : Fin (d.unop.len + 1) := r.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
        have hrj : r' ≤ j := Nat.le_of_lt_succ r.isLt
        have hval : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
            (SSet.stdSimplex.map
              (deltaTwoFiberOneMap (relativeNerveInitialVertexToDeltaTwo.app d x) j)))).toOrderHom r =
            (if (SSet.stdSimplex.objEquiv (relativeNerveInitialVertexToDeltaTwo.app d x)).toOrderHom r' = 2
              then (1 : Fin 2) else 0) := rfl
        rw [hval]
        have hlhs : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
            (SSet.stdSimplex.map (prefixInclusion (show r'.val ≤ j.val from hrj)) ≫
              (x.value j ≫ eqToHom (initialVertex_obj_eq_one.{u} h1))))).toOrderHom
              (Fin.last r'.val) =
            (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
              (x.value j ≫ eqToHom (initialVertex_obj_eq_one.{u} h1)))).toOrderHom r := by
          rw [← SSet.yonedaEquiv_naturality, stdSimplex_objEquiv_map]
          rfl
        by_cases hr0 : (x.base.obj r').down = 0
        · have hβr : (SSet.stdSimplex.objEquiv
              (relativeNerveInitialVertexToDeltaTwo.app d x)).toOrderHom r' = 0 := by
            change (if h : (x.base.obj r').down = 0 then (0 : Fin 3) else _) = 0
            simp [hr0]
          rw [hβr]
          simp only [show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte]
          have hcomp0 : SSet.stdSimplex.map (prefixInclusion (show r'.val ≤ j.val from hrj)) ≫
              (x.value j ≫ eqToHom (initialVertex_obj_eq_one.{u} h1)) =
              SSet.stdSimplex.map (SimplexCategory.const ⦋r'.val⦌ ⦋1⦌ 0) := by
            rw [← Category.assoc, x.compatible hrj, Category.assoc]
            erw [initialVertex_map_zero_one'.{u} _ hr0 h1, ← Category.assoc]
            have hterm : x.value r' ≫ eqToHom (initialVertex_obj_eq_zero.{u} hr0) =
                SSet.stdSimplex.map (SimplexCategory.const ⦋r'.val⦌ ⦋0⦌ 0) :=
              SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            erw [hterm]
            rw [initialVertexArrow, ← SSet.stdSimplex.{u}.map_comp]
            rfl
          have heval := congrArg (fun f : (Δ[r'.val] : SSet.{u}) ⟶ Δ[1] ↦
            (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom (Fin.last r'.val)) hcomp0
          exact (hlhs.symm.trans heval).symm
        · have hr1 : (x.base.obj r').down = 1 := fin2_eq_one_of_ne_zero hr0
          have hcomp1 : SSet.stdSimplex.map (prefixInclusion (show r'.val ≤ j.val from hrj)) ≫
              (x.value j ≫ eqToHom (initialVertex_obj_eq_one.{u} h1)) =
              x.value r' ≫ eqToHom (initialVertex_obj_eq_one.{u} hr1) := by
            rw [← Category.assoc, x.compatible hrj, Category.assoc]
            exact congrArg (x.value r' ≫ ·) (initialVertex_map_one_one'.{u} _ hr1 h1)
          have heval := congrArg (fun f : (Δ[r'.val] : SSet.{u}) ⟶ Δ[1] ↦
            (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom (Fin.last r'.val)) hcomp1
          have hβr : (SSet.stdSimplex.objEquiv
              (relativeNerveInitialVertexToDeltaTwo.app d x)).toOrderHom r' =
              ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
                (x.value j ≫ eqToHom (initialVertex_obj_eq_one.{u} h1)))).toOrderHom r).succ := by
            change (if h : (x.base.obj r').down = 0 then (0 : Fin 3) else Fin.succ _) = _
            simp only [hr0, ↓reduceDIte]
            congr 1
            exact heval.symm.trans hlhs
          rw [hβr]
          rcases fin2_eq_zero_or_one ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
              (x.value j ≫ eqToHom (initialVertex_obj_eq_one.{u} h1)))).toOrderHom r) with hv | hv <;>
            simp [hv]
  inv_hom_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    apply stdSimplex.ext
    intro j
    change (if h0 : (if (SSet.stdSimplex.objEquiv s).toOrderHom j = 0 then (0 : Fin 2) else 1) = 0
      then (0 : Fin 3) else _) = (SSet.stdSimplex.objEquiv s).toOrderHom j
    by_cases h0 : (SSet.stdSimplex.objEquiv s).toOrderHom j = 0
    · simp [h0]
    · have h0' : (if (SSet.stdSimplex.objEquiv s).toOrderHom j = 0 then (0 : Fin 2) else 1) ≠ 0 := by
        simp [h0]
      simp only [h0', ↓reduceDIte]
      have hγ : ((deltaTwoToRelativeNerveInitialVertex.app d s).value j) ≫
          eqToHom (initialVertex_obj_eq_one.{u} (fin2_eq_one_of_ne_zero h0')) =
          SSet.stdSimplex.map (deltaTwoFiberOneMap s j) := by
        change (if h : (SSet.stdSimplex.objEquiv s).toOrderHom j = 0
            then _ else SSet.stdSimplex.map (deltaTwoFiberOneMap s j) ≫ eqToHom _) ≫
            eqToHom _ = _
        simp only [h0, ↓reduceDIte]
        rw [Category.assoc]
        erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
      have hsucc : ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
          (((deltaTwoToRelativeNerveInitialVertex.app d s).value j) ≫
            eqToHom (initialVertex_obj_eq_one.{u} (fin2_eq_one_of_ne_zero h0'))))).toOrderHom
          (Fin.last j.val)).succ = (SSet.stdSimplex.objEquiv s).toOrderHom j := by
        rw [hγ]
        change (if (SSet.stdSimplex.objEquiv s).toOrderHom j = 2 then (1 : Fin 2) else 0).succ = _
        rcases fin3_cases ((SSet.stdSimplex.objEquiv s).toOrderHom j) with h | h | h
        · exact absurd h h0
        · simp [h]
        · simp [h]
      exact hsucc

/-- Characterizing equation for the forward morphism of
`relativeNerve_initialVertexArrow_iso`. -/
@[simp]
theorem relativeNerve_initialVertexArrow_iso_hom :
    relativeNerve_initialVertexArrow_iso.{u}.hom = relativeNerveInitialVertexToDeltaTwo.{u} := by
  rfl

/-- Characterizing equation for the inverse morphism of
`relativeNerve_initialVertexArrow_iso`. -/
@[simp]
theorem relativeNerve_initialVertexArrow_iso_inv :
    relativeNerve_initialVertexArrow_iso.{u}.inv = deltaTwoToRelativeNerveInitialVertex.{u} := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Explicit formula for the composite `M^op(φ₀) ⟶ N_{φ₀}([1]) ≅ Δ[2]` on
vertices of any simplex `(f, v)`. -/
private theorem initialVertex_comparison_toDeltaTwo_apply
    (d : SimplexCategoryᵒᵖ) (f : d.unop ⟶ ⦋1⦌)
    (v : (initialVertexArrowDiagram.{u}.obj (f.toOrderHom 0)).obj d)
    (j : Fin (d.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv
      ((covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u} ≫
        relativeNerve_initialVertexArrow_iso.{u}.hom).app d ⟨f, v⟩)).toOrderHom j =
      if h0 : f.toOrderHom 0 = 0 then
        if f.toOrderHom j = 0 then 0 else 1
      else
        ((SSet.stdSimplex.objEquiv
          ((eqToHom (initialVertex_obj_eq_one.{u} (fin2_eq_one_of_ne_zero h0))).app d v)).toOrderHom j).succ := by
  change (if hfj : f.toOrderHom j = 0 then (0 : Fin 3) else
    ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
      (((covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u}).app d ⟨f, v⟩).value j ≫
        eqToHom (initialVertex_obj_eq_one.{u} (fin2_eq_one_of_ne_zero hfj))))).toOrderHom
      (Fin.last j.val)).succ) = _
  by_cases hf0 : f.toOrderHom 0 = 0
  · simp only [hf0, ↓reduceDIte]
    by_cases hfj : f.toOrderHom j = 0
    · simp [hfj]
    · have hfj1 : f.toOrderHom j = 1 := fin2_eq_one_of_ne_zero hfj
      simp only [hfj, ↓reduceDIte, ↓reduceIte]
      have hv_const :
          ((covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u}).app d ⟨f, v⟩).value j ≫
          eqToHom (initialVertex_obj_eq_one.{u} hfj1) =
          SSet.stdSimplex.map (SimplexCategory.const ⦋j.val⦌ ⦋1⦌ 0) := by
        have hv0 := covariantMappingSimplexToRelativeNerve_app_value initialVertexArrowDiagram.{u} d f v j
        change ((covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u}).app d ⟨f, v⟩).value j ≫
          eqToHom rfl = _ at hv0
        rw [eqToHom_refl, Category.comp_id] at hv0
        rw [hv0, Category.assoc, Category.assoc,
          initialVertex_map_zero_one'.{u} _ hf0 hfj1, ← Category.assoc, ← Category.assoc]
        have hterm : (SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
            SSet.yonedaEquiv.symm v) ≫ eqToHom (initialVertex_obj_eq_zero.{u} hf0) =
            SSet.stdSimplex.map (SimplexCategory.const ⦋j.val⦌ ⦋0⦌ 0) :=
          SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hterm, initialVertexArrow, ← SSet.stdSimplex.{u}.map_comp]
        rfl
      rw [hv_const]
      rfl
  · have hf01 : f.toOrderHom 0 = 1 := fin2_eq_one_of_ne_zero hf0
    have hfj1 : f.toOrderHom j = 1 :=
      le_antisymm (Fin.le_last _) (hf01 ▸ f.toOrderHom.monotone (Fin.zero_le j))
    have hfj0 : f.toOrderHom j ≠ 0 := by rw [hfj1]; decide
    simp only [hf0, hfj0, ↓reduceDIte]
    congr 1
    have hv0 := covariantMappingSimplexToRelativeNerve_app_value initialVertexArrowDiagram.{u} d f v j
    change ((covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u}).app d ⟨f, v⟩).value j ≫
      eqToHom rfl = _ at hv0
    rw [eqToHom_refl, Category.comp_id] at hv0
    rw [hv0, Category.assoc, Category.assoc, initialVertex_map_one_one'.{u} _ hf01 hfj1,
      ← Category.assoc]
    have hyon : SSet.yonedaEquiv.symm v ≫ eqToHom (initialVertex_obj_eq_one.{u} hf01) =
        SSet.yonedaEquiv.symm ((eqToHom (initialVertex_obj_eq_one.{u} hf01)).app d v) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [Category.assoc, hyon, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply,
      stdSimplex_objEquiv_map]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Hub #3384 structural identification: the composite
`M^op(φ₀) ⟶ N_{φ₀}([1]) ≅ Δ[2]` lands inside the inner horn `Λ[2, 1]`. -/
theorem covariantMappingSimplexToRelativeNerve_initialVertex_mem_horn
    (d : SimplexCategoryᵒᵖ) (x : (covariantMappingSimplex initialVertexArrowDiagram.{u}).obj d) :
    ((covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u} ≫
      relativeNerve_initialVertexArrow_iso.{u}.hom).app d x) ∈
      (Λ[2, (1 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex).obj d := by
  rcases x with ⟨f, v⟩
  rw [SSet.mem_horn_iff_notMem_range]
  by_cases hf0 : f.toOrderHom 0 = 0
  · refine ⟨2, by decide, ?_⟩
    rintro ⟨j, hj⟩
    change (SSet.stdSimplex.objEquiv
      ((covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u} ≫
        relativeNerve_initialVertexArrow_iso.{u}.hom).app d ⟨f, v⟩)).toOrderHom j = 2 at hj
    rw [initialVertex_comparison_toDeltaTwo_apply] at hj
    simp only [hf0, ↓reduceDIte] at hj
    split_ifs at hj <;> exact absurd hj (by decide)
  · refine ⟨0, by decide, ?_⟩
    rintro ⟨j, hj⟩
    change (SSet.stdSimplex.objEquiv
      ((covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u} ≫
        relativeNerve_initialVertexArrow_iso.{u}.hom).app d ⟨f, v⟩)).toOrderHom j = 0 at hj
    rw [initialVertex_comparison_toDeltaTwo_apply] at hj
    simp only [hf0, ↓reduceDIte] at hj
    exact Fin.succ_ne_zero _ hj

private def hornToMappingSimplexApp (d : SimplexCategoryᵒᵖ)
    (s : (Λ[2, (1 : Fin 3)] : SSet.{u}).obj d) :
    (covariantMappingSimplex initialVertexArrowDiagram.{u}).obj d :=
  let β := SSet.stdSimplex.objEquiv s.1
  if h0 : β.toOrderHom 0 = 0 then
    let f : d.unop ⟶ ⦋1⦌ := SimplexCategory.mkHom
      { toFun := fun j ↦ if β.toOrderHom j = 0 then 0 else 1
        monotone' := fun i j hij ↦ by
          by_cases hi : β.toOrderHom i = 0 <;> by_cases hj : β.toOrderHom j = 0 <;> simp [hi, hj]
          exact absurd (le_antisymm (hj ▸ β.toOrderHom.monotone hij) (Fin.zero_le _)) hi }
    have hf0 : f.toOrderHom 0 = 0 := by
      change (if β.toOrderHom 0 = 0 then (0 : Fin 2) else 1) = 0; simp [h0]
    ⟨f, (eqToHom (initialVertex_obj_eq_zero.{u} hf0).symm).app d
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))⟩
  else
    let γ : d.unop ⟶ ⦋1⦌ := SimplexCategory.mkHom
      { toFun := fun j ↦ if β.toOrderHom j = 2 then 1 else 0
        monotone' := fun i j hij ↦ by
          by_cases hi : β.toOrderHom i = 2 <;> by_cases hj : β.toOrderHom j = 2 <;> simp [hi, hj]
          have h2 : (2 : Fin 3) ≤ β.toOrderHom j := hi ▸ β.toOrderHom.monotone hij
          exact absurd (le_antisymm (Fin.le_last _) h2) hj }
    ⟨SimplexCategory.const d.unop ⦋1⦌ 1, SSet.stdSimplex.objEquiv.symm γ⟩

set_option backward.isDefEq.respectTransparency false in
/-- Hub #3384 structural identification: the covariant mapping simplex `M^op(φ₀)`
for `φ₀ : Δ[0] ⟶ Δ[1]` is isomorphic to the inner horn `Λ[2, 1]`. -/
def covariantMappingSimplex_initialVertexArrow_iso :
    covariantMappingSimplex initialVertexArrowDiagram.{u} ≅ (Λ[2, (1 : Fin 3)] : SSet.{u}) where
  hom := Subcomplex.lift
    (covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u} ≫
      relativeNerve_initialVertexArrow_iso.{u}.hom)
    (by
      rintro d _ ⟨x, rfl⟩
      exact covariantMappingSimplexToRelativeNerve_initialVertex_mem_horn d x)
  inv :=
    { app := fun d ↦ ↾hornToMappingSimplexApp d
      naturality := fun {d d'} a ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨s, hs⟩
        have hβ : SSet.stdSimplex.objEquiv (Δ[2].map a s) = a.unop ≫ SSet.stdSimplex.objEquiv s :=
          stdSimplex_objEquiv_map a s
        change hornToMappingSimplexApp d' ⟨Δ[2].map a s, _⟩ =
          (covariantMappingSimplex initialVertexArrowDiagram.{u}).map a
            (hornToMappingSimplexApp d ⟨s, hs⟩)
        unfold hornToMappingSimplexApp
        by_cases h0 : (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0
        · by_cases h0' : (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom 0 = 0
          · simp only [h0, h0', ↓reduceDIte]
            refine Sigma.ext ?_ ?_
            · ext j : 3
              change (if (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j = 0 then (0 : Fin 2) else 1) =
                (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) = 0 then 0 else 1)
              rw [hβ]; rfl
            · have hf1 : (if (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom 0 = 0
                  then (0 : Fin 2) else 1) = 0 := by simp [h0']
              have hf2 : (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom 0) = 0
                  then (0 : Fin 2) else 1) = 0 := by
                have : (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom 0) = 0 := by
                  rw [← h0', hβ]; rfl
                simp [this]
              have hEqObj : (initialVertexArrowDiagram.{u}).obj
                  (if (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom 0 = 0 then 0 else 1) =
                  (initialVertexArrowDiagram.{u}).obj
                  (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom 0) = 0 then 0 else 1) := by
                rw [hf1, hf2]
              have hsub' : Subsingleton (((initialVertexArrowDiagram.{u}).obj
                  (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom 0) = 0 then 0 else 1)).obj d') := by
                rw [hf2]; exact subsingleton_deltaZero d'
              exact heq_of_subsingleton_eq (congrArg (fun X : SSet.{u} ↦ X.obj d') hEqObj) _ _
          · have h2not : ∀ j, (SSet.stdSimplex.objEquiv s).toOrderHom j ≠ 2 := by
              rw [SSet.mem_horn_iff_notMem_range] at hs
              rcases hs with ⟨v, hvne, hvnot⟩
              rcases fin3_cases v with rfl | rfl | rfl
              · exact absurd ⟨0, h0⟩ hvnot
              · exact absurd rfl hvne
              · intro j hj; exact hvnot ⟨j, hj⟩
            have h0'_ne : (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom 0) ≠ 0 := by
              intro h; apply h0'; rw [hβ]; exact h
            simp only [h0, h0', ↓reduceDIte]
            refine Sigma.ext ?_ ?_
            · ext j : 3
              have hne : (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) ≠ 0 := by
                intro hj
                exact h0'_ne (le_antisymm (hj ▸ (SSet.stdSimplex.objEquiv s).toOrderHom.monotone
                  (a.unop.toOrderHom.monotone (Fin.zero_le j))) (Fin.zero_le _))
              change (1 : Fin 2) = (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) = 0 then 0 else 1)
              simp [hne]
            · have hf1 : (if (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0 then (0 : Fin 2) else 1) = 0 := by
                simp [h0]
              have hf2 : (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom 0) = 0
                  then (0 : Fin 2) else 1) = 1 := by simp [h0'_ne]
              have hEq : (SimplexCategory.mkHom
                  { toFun := fun j ↦ if (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j = 2
                      then (1 : Fin 2) else 0
                    monotone' := fun i j hij ↦ by
                      by_cases hi : (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom i = 2 <;>
                        by_cases hj : (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j = 2 <;>
                        simp [hi, hj]
                      have h2 : (2 : Fin 3) ≤ (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j :=
                        hi ▸ (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom.monotone hij
                      exact absurd (le_antisymm (Fin.le_last _) h2) hj }) =
                  SimplexCategory.const d'.unop ⦋1⦌ 0 := by
                ext j : 3
                have hj2 : (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j ≠ 2 := by
                  rw [hβ]; exact h2not _
                change (if (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j = 2 then (1 : Fin 2) else 0) = 0
                simp [hj2]
              have hle12 : (if (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0 then (0 : Fin 2) else 1) ≤
                  (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom 0) = 0 then 0 else 1) := by
                rw [hf1, hf2]; decide
              have hGoal : (eqToHom (initialVertex_obj_eq_one.{u} hf2).symm).app d'
                  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d'.unop ⦋1⦌ 0)) =
                  ((initialVertexArrowDiagram.{u}).map (homOfLE hle12)).app d'
                    (((initialVertexArrowDiagram.{u}).obj _).map a
                      ((eqToHom (initialVertex_obj_eq_zero.{u} hf1).symm).app d
                        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)))) := by
                have hnat : ((initialVertexArrowDiagram.{u}).obj _).map a
                    ((eqToHom (initialVertex_obj_eq_zero.{u} hf1).symm).app d
                      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))) =
                    (eqToHom (initialVertex_obj_eq_zero.{u} hf1).symm).app d'
                      (Δ[0].map a (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))) := by
                  simpa only [NatTrans.comp_app, types_comp_apply] using (ConcreteCategory.congr_hom
                    ((eqToHom (initialVertex_obj_eq_zero.{u} hf1).symm).naturality a)
                    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))).symm
                rw [hnat]
                have hmap : eqToHom (initialVertex_obj_eq_zero.{u} hf1).symm ≫
                    (initialVertexArrowDiagram.{u}).map (homOfLE hle12) =
                    initialVertexArrow.{u} ≫ eqToHom (initialVertex_obj_eq_one.{u} hf2).symm := by
                  apply (cancel_mono (eqToHom (initialVertex_obj_eq_one.{u} hf2))).1
                  rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
                    initialVertex_map_zero_one.{u} hle12 hf1 hf2]
                have happ : ((initialVertexArrowDiagram.{u}).map (homOfLE hle12)).app d'
                    ((eqToHom (initialVertex_obj_eq_zero.{u} hf1).symm).app d'
                      (Δ[0].map a (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)))) =
                    (eqToHom (initialVertex_obj_eq_one.{u} hf2).symm).app d'
                      (initialVertexArrow.app d' (Δ[0].map a
                        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)))) := by
                  simpa only [NatTrans.comp_app, types_comp_apply] using ConcreteCategory.congr_hom
                    (NatTrans.congr_app hmap d')
                    (Δ[0].map a (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)))
                rw [happ]
                congr 1
              rw [hEq]
              exact heq_of_eqToHom_app (initialVertex_obj_eq_one.{u} hf2).symm d' _ _ hGoal
        · have h0' : (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom 0 ≠ 0 := by
            intro h
            rw [hβ] at h
            exact h0 (le_antisymm (h ▸ (SSet.stdSimplex.objEquiv s).toOrderHom.monotone (Fin.zero_le _))
              (Fin.zero_le _))
          simp only [h0, h0', ↓reduceDIte]
          refine Sigma.ext rfl (heq_of_eq ?_)
          change SSet.stdSimplex.objEquiv.symm _ = Δ[1].map a (SSet.stdSimplex.objEquiv.symm _)
          apply stdSimplex.ext
          intro j
          rw [SSet.stdSimplex.map_objEquiv_symm]
          change (if (SSet.stdSimplex.objEquiv (Δ[2].map a s)).toOrderHom j = 2 then (1 : Fin 2) else 0) =
            (if (SSet.stdSimplex.objEquiv s).toOrderHom (a.unop.toOrderHom j) = 2 then 1 else 0)
          rw [hβ]
          rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    let t : (Δ[2] : SSet.{u}).obj d :=
      (covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u} ≫
        relativeNerve_initialVertexArrow_iso.{u}.hom).app d ⟨f, v⟩
    have htmem : t ∈ (Λ[2, (1 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex).obj d :=
      covariantMappingSimplexToRelativeNerve_initialVertex_mem_horn d ⟨f, v⟩
    change hornToMappingSimplexApp d ⟨t, htmem⟩ = ⟨f, v⟩
    unfold hornToMappingSimplexApp
    have hcomp (j : Fin (d.unop.len + 1)) :
        (SSet.stdSimplex.objEquiv t).toOrderHom j =
          if h0 : f.toOrderHom 0 = 0 then
            if f.toOrderHom j = 0 then 0 else 1
          else
            ((SSet.stdSimplex.objEquiv
              ((eqToHom (initialVertex_obj_eq_one.{u} (fin2_eq_one_of_ne_zero h0))).app d v)).toOrderHom j).succ :=
      initialVertex_comparison_toDeltaTwo_apply d f v j
    by_cases hf0 : f.toOrderHom 0 = 0
    · have hβ0 : (SSet.stdSimplex.objEquiv t).toOrderHom 0 = 0 := by
        rw [hcomp 0]; simp [hf0]
      simp only [hβ0, ↓reduceDIte]
      refine Sigma.ext ?_ ?_
      · ext j : 3
        change (if (SSet.stdSimplex.objEquiv t).toOrderHom j = 0 then (0 : Fin 2) else 1) =
          f.toOrderHom j
        rw [hcomp j]
        simp only [hf0, ↓reduceDIte]
        by_cases hfj : f.toOrderHom j = 0
        · simp [hfj]
        · have hfj1 : f.toOrderHom j = 1 := fin2_eq_one_of_ne_zero hfj
          simp [hfj1]
      · have h0eq : (if (SSet.stdSimplex.objEquiv t).toOrderHom 0 = 0 then (0 : Fin 2) else 1) = 0 := by
          simp [hβ0]
        have hEqObj : (initialVertexArrowDiagram.{u}).obj
            (if (SSet.stdSimplex.objEquiv t).toOrderHom 0 = 0 then 0 else 1) =
            (initialVertexArrowDiagram.{u}).obj (f.toOrderHom 0) := by
          rw [h0eq, hf0]
        have : Subsingleton (((initialVertexArrowDiagram.{u}).obj (f.toOrderHom 0)).obj d) := by
          rw [hf0]; exact subsingleton_deltaZero d
        exact heq_of_subsingleton_eq (congrArg (fun X : SSet.{u} ↦ X.obj d) hEqObj) _ _
    · have hf01 : f.toOrderHom 0 = 1 := fin2_eq_one_of_ne_zero hf0
      have hfall : ∀ j, f.toOrderHom j = 1 := fun j ↦
        le_antisymm (Fin.le_last _) (hf01 ▸ f.toOrderHom.monotone (Fin.zero_le j))
      have hβ0 : (SSet.stdSimplex.objEquiv t).toOrderHom 0 ≠ 0 := by
        rw [hcomp 0]; simp only [hf0, ↓reduceDIte]; exact Fin.succ_ne_zero _
      simp only [hβ0, ↓reduceDIte]
      have hfeq : f = SimplexCategory.const d.unop ⦋1⦌ 1 := by
        ext j : 3; exact hfall j
      subst hfeq
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply stdSimplex.ext
      intro j
      change (if (SSet.stdSimplex.objEquiv t).toOrderHom j = 2 then (1 : Fin 2) else 0) =
        (SSet.stdSimplex.objEquiv v).toOrderHom j
      rw [hcomp j]
      simp only [hf0, ↓reduceDIte, eqToHom_refl, NatTrans.id_app]
      rcases fin2_eq_zero_or_one ((SSet.stdSimplex.objEquiv v).toOrderHom j) with h | h <;> simp [h]
  inv_hom_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨s, hs⟩
    apply Subtype.ext
    apply stdSimplex.ext
    intro j
    change (SSet.stdSimplex.objEquiv
      ((covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u} ≫
        relativeNerve_initialVertexArrow_iso.{u}.hom).app d
        (hornToMappingSimplexApp d ⟨s, hs⟩))).toOrderHom j =
      (SSet.stdSimplex.objEquiv s).toOrderHom j
    unfold hornToMappingSimplexApp
    by_cases h0 : (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0
    · have h2not : ∀ r, (SSet.stdSimplex.objEquiv s).toOrderHom r ≠ 2 := by
        rw [SSet.mem_horn_iff_notMem_range] at hs
        rcases hs with ⟨v, hvne, hvnot⟩
        rcases fin3_cases v with rfl | rfl | rfl
        · exact absurd ⟨0, h0⟩ hvnot
        · exact absurd rfl hvne
        · intro r hr; exact hvnot ⟨r, hr⟩
      simp only [h0, ↓reduceDIte]
      rw [initialVertex_comparison_toDeltaTwo_apply]
      have hf0 : (SimplexCategory.mkHom
          { toFun := fun r ↦ if (SSet.stdSimplex.objEquiv s).toOrderHom r = 0 then (0 : Fin 2) else 1
            monotone' := fun i₁ i₂ hi ↦ by
              by_cases h₁ : (SSet.stdSimplex.objEquiv s).toOrderHom i₁ = 0 <;>
                by_cases h₂ : (SSet.stdSimplex.objEquiv s).toOrderHom i₂ = 0 <;> simp [h₁, h₂]
              exact absurd (le_antisymm (h₂ ▸ (SSet.stdSimplex.objEquiv s).toOrderHom.monotone hi)
                (Fin.zero_le _)) h₁ }).toOrderHom 0 = 0 := by
        change (if (SSet.stdSimplex.objEquiv s).toOrderHom 0 = 0 then (0 : Fin 2) else 1) = 0
        simp [h0]
      simp only [hf0, ↓reduceDIte]
      change (if (if (SSet.stdSimplex.objEquiv s).toOrderHom j = 0 then (0 : Fin 2) else 1) = 0
        then (0 : Fin 3) else 1) = (SSet.stdSimplex.objEquiv s).toOrderHom j
      rcases fin3_cases ((SSet.stdSimplex.objEquiv s).toOrderHom j) with h | h | h
      · simp [h]
      · simp [h]
      · exact absurd h (h2not j)
    · have hjne0 : (SSet.stdSimplex.objEquiv s).toOrderHom j ≠ 0 := by
        intro hj
        exact h0 (le_antisymm (hj ▸ (SSet.stdSimplex.objEquiv s).toOrderHom.monotone (Fin.zero_le j))
          (Fin.zero_le _))
      simp only [h0, ↓reduceDIte]
      rw [initialVertex_comparison_toDeltaTwo_apply]
      have hconst1 : (SimplexCategory.const d.unop ⦋1⦌ 1).toOrderHom 0 ≠ 0 := by
        change (1 : Fin 2) ≠ 0; decide
      simp only [hconst1, ↓reduceDIte, eqToHom_refl, NatTrans.id_app]
      change (if (SSet.stdSimplex.objEquiv s).toOrderHom j = 2 then (1 : Fin 2) else 0).succ =
        (SSet.stdSimplex.objEquiv s).toOrderHom j
      rcases fin3_cases ((SSet.stdSimplex.objEquiv s).toOrderHom j) with h | h | h
      · exact absurd h hjne0
      · simp [h]
      · simp [h]

/-- Under the structural isomorphisms `M^op(φ₀) ≅ Λ[2, 1]` and
`N_{φ₀}([1]) ≅ Δ[2]`, the corrected comparison
`covariantMappingSimplexToRelativeNerve` is literally the horn inclusion
`Λ[2, 1].ι : Λ[2, 1] ⟶ Δ[2]` (Hub #3384). -/
theorem covariantMappingSimplexToRelativeNerve_initialVertexArrow_eq_horn :
    covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u} ≫
      relativeNerve_initialVertexArrow_iso.{u}.hom =
    covariantMappingSimplex_initialVertexArrow_iso.{u}.hom ≫
      (Λ[2, (1 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex).ι := by
  dsimp only [covariantMappingSimplex_initialVertexArrow_iso]
  exact (Subcomplex.lift_ι _ _).symm

/-- The corrected comparison `M^op(φ₀) ⟶ N_{φ₀}([1])` is not an isomorphism
(it corresponds to `Λ[2, 1] ↪ Δ[2]`, missing the edge `0 → 2` and the 2-simplex). -/
theorem not_isIso_covariantMappingSimplexToRelativeNerve_initialVertexArrow :
    ¬ IsIso (covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u}) := by
  intro hiso
  have : IsIso (covariantMappingSimplex_initialVertexArrow_iso.{u}.hom ≫
      (Λ[2, (1 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex).ι) := by
    rw [← covariantMappingSimplexToRelativeNerve_initialVertexArrow_eq_horn]
    infer_instance
  have : IsIso (Λ[2, (1 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex).ι :=
    IsIso.of_isIso_comp_left covariantMappingSimplex_initialVertexArrow_iso.{u}.hom _
  have hsurj : Function.Surjective
      ((Λ[2, (1 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex).ι.app (op ⦋2⦌)) :=
    ((isIso_iff_bijective _).mp inferInstance).2
  obtain ⟨⟨s, hs⟩, heq⟩ := hsurj (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hs' : SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) ∈
      (Λ[2, (1 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋2⦌) := heq ▸ hs
  rw [SSet.mem_horn_iff_notMem_range] at hs'
  rcases hs' with ⟨j, _, hj⟩
  exact hj ⟨j, rfl⟩

/-! ### 4. `@Yonoha`'s exact one-arrow strict-isomorphism criterion (Hub #3384) -/

/-- The pullback `X_p ×_{Y_p} Y_k` classifying relative-nerve `k`-simplices of
`arrowDiagram f` over the mixed base simplex `α_{p, k}` (`p ≤ k`). -/
@[expose] def MixedChartPullback {X Y : SSet.{u}} (f : X ⟶ Y) {p k : ℕ} (h : p ≤ k) : Type u :=
  { q : X _⦋p⦌ × Y _⦋k⦌ // Y.map (prefixInclusion h).op q.2 = f.app (op ⦋p⦌) q.1 }

/-- The mixed-chart comparison map `X_k → X_p ×_{Y_p} Y_k`,
`z ↦ (z|_{[p]}, f_k(z))`. -/
@[expose] def mixedChartMap {X Y : SSet.{u}} (f : X ⟶ Y) {p k : ℕ} (h : p ≤ k) :
    X _⦋k⦌ → MixedChartPullback f h :=
  fun z ↦ ⟨(X.map (prefixInclusion h).op z, f.app (op ⦋k⦌) z),
    ConcreteCategory.congr_hom (f.naturality (prefixInclusion h).op).symm z⟩

/-- The `p = 0` initial-vertex chart map `X_k → X_0 ×_{Y_0} Y_k`,
`z ↦ (z|_{[0]}, f_k(z))`. -/
abbrev initialVertexChartMap {X Y : SSet.{u}} (f : X ⟶ Y) (k : ℕ) :
    X _⦋k⦌ → MixedChartPullback f (Nat.zero_le k) :=
  mixedChartMap f (Nat.zero_le k)

/-- The fiber of `relativeNerve (relativeNerveOrdinalDiagram (arrowDiagram f))`
in degree `k` over the mixed base simplex `α_{p, k}` (`p < k`). -/
@[expose] def RelativeNerveMixedFiber {X Y : SSet.{u}} (f : X ⟶ Y) {p k : ℕ} (h : p < k) : Type u :=
  { s : RelativeNerve.Simplex (relativeNerveOrdinalDiagram (arrowDiagram f)) k //
    s.base = ((ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.comp
      (mixedBaseSimplex h).toOrderHom.monotone).functor }

private lemma arrowDiagram_obj_eq_zero {X Y : SSet.{u}} (f : X ⟶ Y) {a : Fin 2} (ha : a = 0) :
    (arrowDiagram f).obj a = X := by
  subst ha; rfl

private lemma arrowDiagram_obj_eq_one {X Y : SSet.{u}} (f : X ⟶ Y) {a : Fin 2} (ha : a = 1) :
    (arrowDiagram f).obj a = Y := by
  subst ha; rfl

private lemma arrowDiagram_map_zero_zero {X Y : SSet.{u}} (f : X ⟶ Y) {a b : Fin 2}
    (hab : a ≤ b) (ha : a = 0) (hb : b = 0) :
    (arrowDiagram f).map (homOfLE hab) ≫ eqToHom (arrowDiagram_obj_eq_zero f hb) =
      eqToHom (arrowDiagram_obj_eq_zero f ha) := by
  subst ha hb; change (𝟙 X) ≫ eqToHom rfl = eqToHom rfl; simp [eqToHom_refl]

private lemma arrowDiagram_map_one_one {X Y : SSet.{u}} (f : X ⟶ Y) {a b : Fin 2}
    (hab : a ≤ b) (ha : a = 1) (hb : b = 1) :
    (arrowDiagram f).map (homOfLE hab) ≫ eqToHom (arrowDiagram_obj_eq_one f hb) =
      eqToHom (arrowDiagram_obj_eq_one f ha) := by
  subst ha hb; change (𝟙 Y) ≫ eqToHom rfl = eqToHom rfl; simp [eqToHom_refl]

private lemma arrowDiagram_map_zero_one' {X Y : SSet.{u}} (f : X ⟶ Y) {a b : Fin 2}
    (hab : a ≤ b) (ha : a = 0) (hb : b = 1) :
    (arrowDiagram f).map (homOfLE hab) ≫ eqToHom (arrowDiagram_obj_eq_one f hb) =
      eqToHom (arrowDiagram_obj_eq_zero f ha) ≫ f := by
  subst ha hb; change f ≫ eqToHom rfl = eqToHom rfl ≫ f; simp [eqToHom_refl]

private lemma arrowDiagram_mixed_obj_le {X Y : SSet.{u}} (f : X ⟶ Y) {p k : ℕ} (h : p < k)
    {j : Fin (k + 1)} (hj : j.val ≤ p) :
    (relativeNerveOrdinalDiagram (arrowDiagram f)).obj
      (((ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.comp
        (mixedBaseSimplex h).toOrderHom.monotone).functor.obj j) = X :=
  arrowDiagram_obj_eq_zero f (mixedBaseSimplex_apply_le h hj)

private lemma arrowDiagram_mixed_obj_gt {X Y : SSet.{u}} (f : X ⟶ Y) {p k : ℕ} (h : p < k)
    {j : Fin (k + 1)} (hj : p < j.val) :
    (relativeNerveOrdinalDiagram (arrowDiagram f)).obj
      (((ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.comp
        (mixedBaseSimplex h).toOrderHom.monotone).functor.obj j) = Y :=
  arrowDiagram_obj_eq_one f (mixedBaseSimplex_apply_gt h hj)

private lemma arrowDiagram_mixed_map_le_le {X Y : SSet.{u}} (f : X ⟶ Y) {p k : ℕ} (h : p < k)
    {i j : Fin (k + 1)} (hij : i ≤ j) (hi : i.val ≤ p) (hj : j.val ≤ p) :
    (relativeNerveOrdinalDiagram (arrowDiagram f)).map
      (((ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.comp
        (mixedBaseSimplex h).toOrderHom.monotone).functor.map (homOfLE hij)) ≫
      eqToHom (arrowDiagram_mixed_obj_le f h hj) =
      eqToHom (arrowDiagram_mixed_obj_le f h hi) :=
  arrowDiagram_map_zero_zero f _ (mixedBaseSimplex_apply_le h hi) (mixedBaseSimplex_apply_le h hj)

private lemma arrowDiagram_mixed_map_gt_gt {X Y : SSet.{u}} (f : X ⟶ Y) {p k : ℕ} (h : p < k)
    {i j : Fin (k + 1)} (hij : i ≤ j) (hi : p < i.val) (hj : p < j.val) :
    (relativeNerveOrdinalDiagram (arrowDiagram f)).map
      (((ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.comp
        (mixedBaseSimplex h).toOrderHom.monotone).functor.map (homOfLE hij)) ≫
      eqToHom (arrowDiagram_mixed_obj_gt f h hj) =
      eqToHom (arrowDiagram_mixed_obj_gt f h hi) :=
  arrowDiagram_map_one_one f _ (mixedBaseSimplex_apply_gt h hi) (mixedBaseSimplex_apply_gt h hj)

private lemma arrowDiagram_mixed_map_le_gt {X Y : SSet.{u}} (f : X ⟶ Y) {p k : ℕ} (h : p < k)
    {i j : Fin (k + 1)} (hij : i ≤ j) (hi : i.val ≤ p) (hj : p < j.val) :
    (relativeNerveOrdinalDiagram (arrowDiagram f)).map
      (((ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.comp
        (mixedBaseSimplex h).toOrderHom.monotone).functor.map (homOfLE hij)) ≫
      eqToHom (arrowDiagram_mixed_obj_gt f h hj) =
      eqToHom (arrowDiagram_mixed_obj_le f h hi) ≫ f :=
  arrowDiagram_map_zero_one' f _ (mixedBaseSimplex_apply_le h hi) (mixedBaseSimplex_apply_gt h hj)

/-- Following `@Yonoha` (Hub #3384#issuecomment-7942660438), the fiber of the
relative nerve `N_f([1])_k` over the mixed base simplex `α_{p, k}` (`p < k`) is
in explicit bijection with `MixedChartPullback f h.le = X_p ×_{Y_p} Y_k`. -/
def relativeNerveMixedFiberEquiv {X Y : SSet.{u}} (f : X ⟶ Y) {p k : ℕ} (h : p < k) :
    RelativeNerveMixedFiber f h ≃ MixedChartPullback f h.le where
  toFun := fun ⟨s, hs⟩ ↦
    let pFin : Fin (k + 1) := ⟨p, Nat.lt_succ_of_lt h⟩
    have hpObj : (relativeNerveOrdinalDiagram (arrowDiagram f)).obj (s.base.obj pFin) = X := by
      rw [hs]; exact arrowDiagram_mixed_obj_le f h le_rfl
    have hkObj : (relativeNerveOrdinalDiagram (arrowDiagram f)).obj (s.base.obj (Fin.last k)) = Y := by
      rw [hs]; exact arrowDiagram_mixed_obj_gt f h h
    ⟨(SSet.yonedaEquiv (s.value pFin ≫ eqToHom hpObj),
      SSet.yonedaEquiv (s.value (Fin.last k) ≫ eqToHom hkObj)), by
      rw [SSet.yonedaEquiv_naturality, ← Category.assoc]
      have hcompat := s.compatible (Fin.le_last pFin)
      have hmap : (relativeNerveOrdinalDiagram (arrowDiagram f)).map
          (s.base.map (homOfLE (Fin.le_last pFin))) ≫ eqToHom hkObj =
          eqToHom hpObj ≫ f := by
        obtain ⟨b, val, hc⟩ := s
        change b = _ at hs
        subst b
        exact arrowDiagram_mixed_map_le_gt f h (Fin.le_last pFin) le_rfl h
      calc
        SSet.yonedaEquiv ((SSet.stdSimplex.map (prefixInclusion h.le) ≫ s.value (Fin.last k)) ≫
            eqToHom hkObj) =
          SSet.yonedaEquiv ((s.value pFin ≫
            (relativeNerveOrdinalDiagram (arrowDiagram f)).map
              (s.base.map (homOfLE (Fin.le_last pFin)))) ≫ eqToHom hkObj) := by
            rw [hcompat]
        _ = SSet.yonedaEquiv ((s.value pFin ≫ eqToHom hpObj) ≫ f) := by
            rw [Category.assoc, hmap, ← Category.assoc]
        _ = f.app (op ⦋p⦌) (SSet.yonedaEquiv (s.value pFin ≫ eqToHom hpObj)) :=
            SSet.yonedaEquiv_comp _ _⟩
  invFun := fun ⟨⟨x, y⟩, hxy⟩ ↦
    ⟨{ base := ((ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.comp
          (mixedBaseSimplex h).toOrderHom.monotone).functor
       value := fun j ↦
         if hj : j.val ≤ p then
           SSet.stdSimplex.map (prefixInclusion hj) ≫ SSet.yonedaEquiv.symm x ≫
             eqToHom (arrowDiagram_mixed_obj_le f h hj).symm
         else
           SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
             SSet.yonedaEquiv.symm y ≫
             eqToHom (arrowDiagram_mixed_obj_gt f h (Nat.lt_of_not_ge hj)).symm
       compatible := fun {i j} hij ↦ by
         by_cases hj : j.val ≤ p
         · have hi : i.val ≤ p := le_trans hij hj
           simp only [hi, hj, ↓reduceDIte]
           apply (cancel_mono (eqToHom (arrowDiagram_mixed_obj_le f h hj))).1
           simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
           rw [arrowDiagram_mixed_map_le_le f h hij hi hj, eqToHom_trans, eqToHom_refl,
             Category.comp_id, ← Category.assoc, ← SSet.stdSimplex.{u}.map_comp,
             prefixInclusion_comp]
         · have hjgt : p < j.val := Nat.lt_of_not_ge hj
           by_cases hi : i.val ≤ p
           · simp only [hi, hj, ↓reduceDIte]
             apply (cancel_mono (eqToHom (arrowDiagram_mixed_obj_gt f h hjgt))).1
             simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
             rw [arrowDiagram_mixed_map_le_gt f h hij hi hjgt,
               eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
               ← Category.assoc, ← SSet.stdSimplex.{u}.map_comp, prefixInclusion_comp]
             have hyx : SSet.stdSimplex.map (prefixInclusion h.le) ≫ SSet.yonedaEquiv.symm y =
                 SSet.yonedaEquiv.symm x ≫ f := by
               apply SSet.yonedaEquiv.injective
               rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
                 Equiv.apply_symm_apply]
               exact hxy
             rw [← prefixInclusion_comp hi h.le, SSet.stdSimplex.{u}.map_comp, Category.assoc,
               hyx]
           · have higt : p < i.val := Nat.lt_of_not_ge hi
             simp only [hi, hj, ↓reduceDIte]
             apply (cancel_mono (eqToHom (arrowDiagram_mixed_obj_gt f h hjgt))).1
             simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
             rw [arrowDiagram_mixed_map_gt_gt f h hij higt hjgt, eqToHom_trans, eqToHom_refl,
               Category.comp_id, ← Category.assoc, ← SSet.stdSimplex.{u}.map_comp,
               prefixInclusion_comp] }, rfl⟩
  left_inv := fun ⟨s, hs⟩ ↦ by
    apply Subtype.ext
    refine Simplex.ext_value hs.symm fun j ↦ ?_
    obtain ⟨b, val, hc⟩ := s
    change b = _ at hs
    subst b
    apply heq_of_eq
    by_cases hj : j.val ≤ p
    · simp only [hj, ↓reduceDIte]
      apply (cancel_mono (eqToHom (arrowDiagram_mixed_obj_le f h hj))).1
      rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Equiv.symm_apply_apply]
      have hjp : j ≤ ⟨p, Nat.lt_succ_of_lt h⟩ := hj
      have hcompat := hc hjp
      rw [← Category.assoc, hcompat, Category.assoc,
        arrowDiagram_mixed_map_le_le f h hjp hj le_rfl]
    · have hjgt : p < j.val := Nat.lt_of_not_ge hj
      simp only [hj, ↓reduceDIte]
      apply (cancel_mono (eqToHom (arrowDiagram_mixed_obj_gt f h hjgt))).1
      rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Equiv.symm_apply_apply]
      have hcompat := hc (Fin.le_last j)
      rw [← Category.assoc, hcompat, Category.assoc,
        arrowDiagram_mixed_map_gt_gt f h (Fin.le_last j) hjgt h]
  right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      simp only [le_refl p, ↓reduceDIte]
      rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        prefixInclusion_refl, SSet.stdSimplex.{u}.map_id ⦋p⦌, Category.id_comp, Equiv.apply_symm_apply]
    · dsimp only
      have hnot : ¬ (Fin.last k).val ≤ p := Nat.not_le.mpr h
      simp only [hnot, ↓reduceDIte]
      rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        prefixInclusion_refl, SSet.stdSimplex.{u}.map_id ⦋(Fin.last k).val⦌]
      change SSet.yonedaEquiv (𝟙 Δ[k] ≫ SSet.yonedaEquiv.symm y) = y
      rw [Category.id_comp, Equiv.apply_symm_apply]

/-- Characterizing equation for the forward map of `relativeNerveMixedFiberEquiv`:
it reads off the initial-prefix simplex in `X_p` and the final-colour simplex in `Y_k`. -/
theorem relativeNerveMixedFiberEquiv_apply {X Y : SSet.{u}} (f : X ⟶ Y)
    {p k : ℕ} (h : p < k) (r : RelativeNerveMixedFiber f h) :
    (relativeNerveMixedFiberEquiv f h r).1 =
      (SSet.yonedaEquiv (r.1.value ⟨p, Nat.lt_succ_of_lt h⟩ ≫
          eqToHom (show (relativeNerveOrdinalDiagram (arrowDiagram f)).obj
            (r.1.base.obj ⟨p, Nat.lt_succ_of_lt h⟩) = X by
            rw [r.2]; exact arrowDiagram_mixed_obj_le f h le_rfl)),
       SSet.yonedaEquiv (r.1.value (Fin.last k) ≫
          eqToHom (show (relativeNerveOrdinalDiagram (arrowDiagram f)).obj
            (r.1.base.obj (Fin.last k)) = Y by
            rw [r.2]; exact arrowDiagram_mixed_obj_gt f h h))) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On any mixed base simplex `α_{p, k}` (`p < k`), the relative-nerve
comparison `covariantMappingSimplexToRelativeNerve (arrowDiagram f)` corresponds
under `relativeNerveMixedFiberEquiv` to `mixedChartMap f h.le`. -/
theorem relativeNerveMixedFiberEquiv_comparison {X Y : SSet.{u}} (f : X ⟶ Y)
    {p k : ℕ} (h : p < k) (z : X _⦋k⦌) :
    relativeNerveMixedFiberEquiv f h
      ⟨(covariantMappingSimplexToRelativeNerve (arrowDiagram f)).app (op ⦋k⦌)
        ⟨mixedBaseSimplex h, z⟩,
        covariantMappingSimplexToRelativeNerve_app_base (arrowDiagram f) (op ⦋k⦌)
          (mixedBaseSimplex h) z⟩ =
    mixedChartMap f h.le z := by
  apply Subtype.ext
  apply Prod.ext
  · change SSet.yonedaEquiv
      (((covariantMappingSimplexToRelativeNerve (arrowDiagram f)).app (op ⦋k⦌)
        ⟨mixedBaseSimplex h, z⟩).value ⟨p, Nat.lt_succ_of_lt h⟩ ≫
        eqToHom (arrowDiagram_mixed_obj_le f h le_rfl)) =
      X.map (prefixInclusion h.le).op z
    have hv := covariantMappingSimplexToRelativeNerve_app_value (arrowDiagram f) (op ⦋k⦌)
      (mixedBaseSimplex h) z ⟨p, Nat.lt_succ_of_lt h⟩
    change _ ≫ eqToHom rfl = _ at hv
    rw [eqToHom_refl, Category.comp_id] at hv
    rw [hv, Category.assoc, Category.assoc,
      arrowDiagram_map_zero_zero f _ (mixedBaseSimplex_apply_zero h) (mixedBaseSimplex_apply_le h le_rfl),
      eqToHom_refl, Category.comp_id, ← SSet.yonedaEquiv_naturality]
    erw [Equiv.apply_symm_apply]
  · change SSet.yonedaEquiv
      (((covariantMappingSimplexToRelativeNerve (arrowDiagram f)).app (op ⦋k⦌)
        ⟨mixedBaseSimplex h, z⟩).value (Fin.last k) ≫
        eqToHom (arrowDiagram_mixed_obj_gt f h h)) =
      f.app (op ⦋k⦌) z
    have hv := covariantMappingSimplexToRelativeNerve_app_value (arrowDiagram f) (op ⦋k⦌)
      (mixedBaseSimplex h) z (Fin.last k)
    change _ ≫ eqToHom rfl = _ at hv
    rw [eqToHom_refl, Category.comp_id] at hv
    rw [hv, prefixInclusion_refl, SSet.stdSimplex.{u}.map_id ⦋(Fin.last k).val⦌]
    change SSet.yonedaEquiv ((𝟙 Δ[k] ≫ SSet.yonedaEquiv.symm z ≫
      (arrowDiagram f).map (homOfLE ((mixedBaseSimplex h).toOrderHom.monotone (Fin.zero_le (Fin.last k))))) ≫
      eqToHom (arrowDiagram_mixed_obj_gt f h h)) = f.app (op ⦋k⦌) z
    rw [Category.id_comp, Category.assoc,
      arrowDiagram_map_zero_one' f _ (mixedBaseSimplex_apply_zero h) (mixedBaseSimplex_apply_last h),
      eqToHom_refl, Category.id_comp, SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]

/-- At degree `k = 0`, `initialVertexChartMap f 0` is always bijective. -/
theorem bijective_initialVertexChartMap_zero {X Y : SSet.{u}} (f : X ⟶ Y) :
    Function.Bijective (initialVertexChartMap f 0) := by
  have hpre : prefixInclusion (Nat.zero_le 0) = 𝟙 ⦋0⦌ := prefixInclusion_refl 0
  refine ⟨fun z₁ z₂ h ↦ ?_, fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
  · have h1 := congrArg (fun q : MixedChartPullback f (Nat.zero_le 0) ↦ q.1.1) h
    change X.map (prefixInclusion (Nat.zero_le 0)).op z₁ =
      X.map (prefixInclusion (Nat.zero_le 0)).op z₂ at h1
    simpa [hpre] using h1
  · refine ⟨x, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change X.map (prefixInclusion (Nat.zero_le 0)).op x = x
      simp [hpre]
    · change f.app (op ⦋0⦌) x = y
      have hy : Y.map (prefixInclusion (Nat.zero_le 0)).op y = y := by simp [hpre]
      exact hxy.symm.trans hy

/-- `@Yonoha`'s reduction (Hub #3384#issuecomment-7942660438): if the `p = 0`
initial-vertex chart map is bijective in every degree `k ≥ 1`, then every mixed
chart map `mixedChartMap f h` (`p ≤ k`) is bijective. -/
theorem bijective_mixedChartMap_of_initialVertex {X Y : SSet.{u}} (f : X ⟶ Y)
    (h0 : ∀ k : ℕ, 1 ≤ k → Function.Bijective (initialVertexChartMap f k))
    {p k : ℕ} (h : p ≤ k) :
    Function.Bijective (mixedChartMap f h) := by
  have hall : ∀ m : ℕ, Function.Bijective (initialVertexChartMap f m) := fun m ↦
    match m with
    | 0 => bijective_initialVertexChartMap_zero f
    | m + 1 => h0 (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  have hcomp_pre : prefixInclusion (Nat.zero_le p) ≫ prefixInclusion h =
      prefixInclusion (Nat.zero_le k) := prefixInclusion_comp (Nat.zero_le p) h
  constructor
  · intro z₁ z₂ heq
    have h1 := congrArg (fun q : MixedChartPullback f h ↦ q.1.1) heq
    have h2 := congrArg (fun q : MixedChartPullback f h ↦ q.1.2) heq
    apply (hall k).1
    apply Subtype.ext
    apply Prod.ext
    · change X.map (prefixInclusion (Nat.zero_le k)).op z₁ =
        X.map (prefixInclusion (Nat.zero_le k)).op z₂
      rw [← hcomp_pre, op_comp, Functor.map_comp]
      exact congrArg (X.map (prefixInclusion (Nat.zero_le p)).op) h1
    · exact h2
  · rintro ⟨⟨xp, yk⟩, hxy⟩
    let x0 : X _⦋0⦌ := X.map (prefixInclusion (Nat.zero_le p)).op xp
    have hx0y : Y.map (prefixInclusion (Nat.zero_le k)).op yk = f.app (op ⦋0⦌) x0 := by
      rw [← hcomp_pre, op_comp, Functor.map_comp, types_comp_apply, hxy]
      exact ConcreteCategory.congr_hom (f.naturality (prefixInclusion (Nat.zero_le p)).op).symm xp
    obtain ⟨z, hz⟩ := (hall k).2 ⟨(x0, yk), hx0y⟩
    have hz0 : X.map (prefixInclusion (Nat.zero_le k)).op z = x0 :=
      congrArg (fun q : MixedChartPullback f (Nat.zero_le k) ↦ q.1.1) hz
    have hzf : f.app (op ⦋k⦌) z = yk :=
      congrArg (fun q : MixedChartPullback f (Nat.zero_le k) ↦ q.1.2) hz
    have hzp : X.map (prefixInclusion h).op z = xp := by
      apply (hall p).1
      apply Subtype.ext
      apply Prod.ext
      · change X.map (prefixInclusion (Nat.zero_le p)).op (X.map (prefixInclusion h).op z) =
          X.map (prefixInclusion (Nat.zero_le p)).op xp
        rw [← types_comp_apply (X.map (prefixInclusion h).op), ← Functor.map_comp,
          ← op_comp, hcomp_pre]
        exact hz0
      · change f.app (op ⦋p⦌) (X.map (prefixInclusion h).op z) = f.app (op ⦋p⦌) xp
        have hnat : f.app (op ⦋p⦌) (X.map (prefixInclusion h).op z) =
            Y.map (prefixInclusion h).op (f.app (op ⦋k⦌) z) := by
          simpa only [NatTrans.comp_app, types_comp_apply] using
            ConcreteCategory.congr_hom (f.naturality (prefixInclusion h).op) z
        rw [hnat, hzf, hxy]
    exact ⟨z, Subtype.ext (Prod.ext hzp hzf)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem constantBaseSimplex_bijective {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u})
    (i : Fin (n + 1)) (k : ℕ) :
    Function.Bijective (fun x : (A.obj i) _⦋k⦌ ↦
      (⟨(covariantMappingSimplexToRelativeNerve A).app (op ⦋k⦌)
          ⟨SimplexCategory.const ⦋k⦌ ⦋n⦌ i, x⟩, by
        apply uliftFin_functor_ext
        intro j; rfl⟩ :
        { s : RelativeNerve.Simplex (relativeNerveOrdinalDiagram A) k //
          s.base = (Functor.const _).obj (ULift.up i) })) := by
  constructor
  · intro x₁ x₂ h
    have hv := congrArg (fun q : { s : RelativeNerve.Simplex (relativeNerveOrdinalDiagram A) k //
        s.base = (Functor.const _).obj (ULift.up i) } ↦
      SSet.yonedaEquiv (q.1.value (Fin.last k) ≫
        eqToHom (show (relativeNerveOrdinalDiagram A).obj (q.1.base.obj (Fin.last k)) = A.obj i by
          rw [q.2]; rfl))) h
    have hsimp (x : (A.obj i) _⦋k⦌) :
        SSet.yonedaEquiv (((covariantMappingSimplexToRelativeNerve A).app (op ⦋k⦌)
          ⟨SimplexCategory.const ⦋k⦌ ⦋n⦌ i, x⟩).value (Fin.last k) ≫ eqToHom rfl) = x := by
      have hv0 := covariantMappingSimplexToRelativeNerve_app_value A (op ⦋k⦌)
        (SimplexCategory.const ⦋k⦌ ⦋n⦌ i) x (Fin.last k)
      change _ ≫ eqToHom rfl = _ at hv0
      rw [eqToHom_refl, Category.comp_id] at hv0
      rw [eqToHom_refl, Category.comp_id, hv0]
      change SSet.yonedaEquiv (SSet.stdSimplex.map (prefixInclusion (le_refl k)) ≫
        SSet.yonedaEquiv.symm x ≫ A.map (homOfLE (le_rfl : i ≤ i))) = x
      rw [prefixInclusion_refl, SSet.stdSimplex.{u}.map_id ⦋k⦌, Category.id_comp]
      have hid : homOfLE (le_rfl : i ≤ i) = 𝟙 i := Subsingleton.elim _ _
      rw [hid, A.map_id, Category.comp_id, Equiv.apply_symm_apply]
    exact (hsimp x₁).symm.trans (hv.trans (hsimp x₂))
  · rintro ⟨s, hs⟩
    have hlastObj : (relativeNerveOrdinalDiagram A).obj (s.base.obj (Fin.last k)) = A.obj i := by
      rw [hs]; rfl
    refine ⟨SSet.yonedaEquiv (s.value (Fin.last k) ≫ eqToHom hlastObj), Subtype.ext ?_⟩
    obtain ⟨b, val, hc⟩ := s
    change b = _ at hs
    subst b
    refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    dsimp only
    rw [eqToHom_refl, Category.comp_id]
    have hv0 := covariantMappingSimplexToRelativeNerve_app_value A (op ⦋k⦌)
      (SimplexCategory.const ⦋k⦌ ⦋n⦌ i)
      (SSet.yonedaEquiv (val (Fin.last k))) j
    change _ ≫ eqToHom rfl = _ at hv0
    rw [eqToHom_refl, Category.comp_id] at hv0
    refine hv0.trans ?_
    have hid : homOfLE (le_rfl : i ≤ i) = 𝟙 i := Subsingleton.elim _ _
    rw [hid]
    erw [A.map_id, Category.comp_id, Equiv.symm_apply_apply]
    have hcompat := hc (Fin.le_last j)
    change SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫ val (Fin.last k) =
      val j ≫ A.map (𝟙 i) at hcompat
    erw [A.map_id, Category.comp_id] at hcompat
    exact hcompat

set_option backward.isDefEq.respectTransparency false in
/-- Exact strict-isomorphism criterion (all mixed charts): for any arrow
`f : X ⟶ Y` in `SSet.{u}`, the corrected comparison
`covariantMappingSimplexToRelativeNerve (arrowDiagram f)` is a strict
isomorphism if and only if every mixed-chart map `mixedChartMap f h.le`
(`p < k`) is bijective (`@Yonoha`, Hub #3384#issuecomment-7942660438). -/
theorem isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_mixedChart
    {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsIso (covariantMappingSimplexToRelativeNerve (arrowDiagram f)) ↔
      ∀ {p k : ℕ} (h : p < k), Function.Bijective (mixedChartMap f h.le) := by
  constructor
  · intro hiso p k h
    have hbij : Function.Bijective
        ((covariantMappingSimplexToRelativeNerve (arrowDiagram f)).app (op ⦋k⦌)) :=
      (isIso_iff_bijective _).mp inferInstance
    constructor
    · intro z₁ z₂ heq
      have hrel : (covariantMappingSimplexToRelativeNerve (arrowDiagram f)).app (op ⦋k⦌)
          ⟨mixedBaseSimplex h, z₁⟩ =
          (covariantMappingSimplexToRelativeNerve (arrowDiagram f)).app (op ⦋k⦌)
          ⟨mixedBaseSimplex h, z₂⟩ := by
        have h1 := (relativeNerveMixedFiberEquiv_comparison f h z₁).trans
          (heq.trans (relativeNerveMixedFiberEquiv_comparison f h z₂).symm)
        exact congrArg Subtype.val ((relativeNerveMixedFiberEquiv f h).injective h1)
      have hpair := hbij.1 hrel
      exact eq_of_heq (Sigma.mk.inj_iff.mp hpair).2
    · intro q
      let r := (relativeNerveMixedFiberEquiv f h).symm q
      obtain ⟨⟨α, z⟩, hαz⟩ := hbij.2 r.1
      have hα : α = mixedBaseSimplex h := by
        have hb := congrArg (fun t : RelativeNerve.Simplex _ k ↦ t.base) hαz
        rw [r.2] at hb
        ext j : 3
        exact congrArg (fun F : Fin (k + 1) ⥤ ULift.{u} (Fin 2) ↦ (F.obj j).down) hb
      subst hα
      refine ⟨z, ?_⟩
      rw [← relativeNerveMixedFiberEquiv_comparison f h z]
      have hsub : (⟨(covariantMappingSimplexToRelativeNerve (arrowDiagram f)).app (op ⦋k⦌)
          ⟨mixedBaseSimplex h, z⟩,
          covariantMappingSimplexToRelativeNerve_app_base (arrowDiagram f) (op ⦋k⦌)
            (mixedBaseSimplex h) z⟩ : RelativeNerveMixedFiber f h) = r :=
        Subtype.ext hαz
      rw [hsub]
      exact (relativeNerveMixedFiberEquiv f h).apply_symm_apply q
  · intro hmixed
    have : ∀ d : SimplexCategoryᵒᵖ,
        IsIso ((covariantMappingSimplexToRelativeNerve (arrowDiagram f)).app d) := by
      intro d
      rw [isIso_iff_bijective]
      let k := d.unop.len
      have hd : d = op ⦋k⦌ := rfl
      rw [hd]
      constructor
      · rintro ⟨α₁, z₁⟩ ⟨α₂, z₂⟩ heq
        have hα : α₁ = α₂ := by
          have hb := congrArg (fun t : RelativeNerve.Simplex _ k ↦ t.base) heq
          ext j : 3
          exact congrArg (fun F : Fin (k + 1) ⥤ ULift.{u} (Fin 2) ↦ (F.obj j).down) hb
        subst hα
        refine Sigma.ext rfl (heq_of_eq ?_)
        rcases simplexToOne_cases α₁ with rfl | rfl | ⟨p, h, rfl⟩
        · exact (constantBaseSimplex_bijective (arrowDiagram f) 0 k).1 (Subtype.ext heq)
        · exact (constantBaseSimplex_bijective (arrowDiagram f) 1 k).1 (Subtype.ext heq)
        · apply (hmixed h).1
          rw [← relativeNerveMixedFiberEquiv_comparison f h z₁,
            ← relativeNerveMixedFiberEquiv_comparison f h z₂]
          exact congrArg (relativeNerveMixedFiberEquiv f h) (Subtype.ext heq)
      · intro s
        let α : ⦋k⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom
          { toFun := fun j ↦ (s.base.obj j).down
            monotone' := fun i j hij ↦ (s.base.map (homOfLE hij)).le }
        have hsbase : s.base = ((ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.comp
            α.toOrderHom.monotone).functor :=
          uliftFin_functor_ext (fun _ ↦ rfl)
        rcases simplexToOne_cases α with hα | hα | ⟨p, h, hα⟩
        · have hs0 : s.base = (Functor.const _).obj (ULift.up (0 : Fin 2)) := by
            rw [hsbase, hα]
            exact uliftFin_functor_ext (fun _ ↦ rfl)
          obtain ⟨x, hx⟩ := (constantBaseSimplex_bijective (arrowDiagram f) 0 k).2 ⟨s, hs0⟩
          exact ⟨⟨SimplexCategory.const ⦋k⦌ ⦋1⦌ 0, x⟩, congrArg Subtype.val hx⟩
        · have hs1 : s.base = (Functor.const _).obj (ULift.up (1 : Fin 2)) := by
            rw [hsbase, hα]
            exact uliftFin_functor_ext (fun _ ↦ rfl)
          obtain ⟨y, hy⟩ := (constantBaseSimplex_bijective (arrowDiagram f) 1 k).2 ⟨s, hs1⟩
          exact ⟨⟨SimplexCategory.const ⦋k⦌ ⦋1⦌ 1, y⟩, congrArg Subtype.val hy⟩
        · have hsm : s.base = ((ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.comp
              (mixedBaseSimplex h).toOrderHom.monotone).functor := by
            rw [hsbase, hα]
          obtain ⟨z, hz⟩ := (hmixed h).2 (relativeNerveMixedFiberEquiv f h ⟨s, hsm⟩)
          rw [← relativeNerveMixedFiberEquiv_comparison f h z] at hz
          have hsub := (relativeNerveMixedFiberEquiv f h).injective hz
          exact ⟨⟨mixedBaseSimplex h, z⟩, congrArg Subtype.val hsub⟩
    exact NatIso.isIso_of_isIso_app _

/-- `@Yonoha`'s exact `p = 0` strict-isomorphism criterion
(Hub #3384#issuecomment-7942660438): `covariantMappingSimplexToRelativeNerve (arrowDiagram f)`
is a strict isomorphism if and only if `initialVertexChartMap f k` is bijective
for every `k ≥ 1`. -/
theorem isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_initialVertex
    {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsIso (covariantMappingSimplexToRelativeNerve (arrowDiagram f)) ↔
      ∀ k : ℕ, 1 ≤ k → Function.Bijective (initialVertexChartMap f k) := by
  rw [isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_mixedChart]
  exact ⟨fun h k hk ↦ h hk, fun h {_ _} hpk ↦
    bijective_mixedChartMap_of_initialVertex f h hpk.le⟩

/-- Geometric reformulation of the `p = 0` criterion: the comparison
`M^op(f) ⟶ N_f([1])` is a strict isomorphism if and only if `f` has the unique
right lifting property against the initial vertex `0 : Δ[0] ⟶ Δ[k]` for every
`k ≥ 1`. -/
theorem isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_uniqueInitialLift
    {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsIso (covariantMappingSimplexToRelativeNerve (arrowDiagram f)) ↔
      ∀ (k : ℕ), 1 ≤ k →
        ∀ (x : (Δ[0] : SSet.{u}) ⟶ X) (y : (Δ[k] : SSet.{u}) ⟶ Y),
          x ≫ f = SSet.stdSimplex.map (prefixInclusion (Nat.zero_le k)) ≫ y →
          ∃! z : (Δ[k] : SSet.{u}) ⟶ X,
            SSet.stdSimplex.map (prefixInclusion (Nat.zero_le k)) ≫ z = x ∧ z ≫ f = y := by
  rw [isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_initialVertex]
  constructor
  · intro h k hk x y hxy
    have hxy' : Y.map (prefixInclusion (Nat.zero_le k)).op (SSet.yonedaEquiv y) =
        f.app (op ⦋0⦌) (SSet.yonedaEquiv x) := by
      rw [SSet.yonedaEquiv_naturality, ← hxy, SSet.yonedaEquiv_comp]
    obtain ⟨z₀, hz₀⟩ := (h k hk).2 ⟨(SSet.yonedaEquiv x, SSet.yonedaEquiv y), hxy'⟩
    refine ⟨SSet.yonedaEquiv.symm z₀, ⟨?_, ?_⟩, ?_⟩
    · apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact congrArg (fun q : MixedChartPullback f (Nat.zero_le k) ↦ q.1.1) hz₀
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact congrArg (fun q : MixedChartPullback f (Nat.zero_le k) ↦ q.1.2) hz₀
    · intro z ⟨hzx, hzy⟩
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply (h k hk).1
      rw [hz₀]
      apply Subtype.ext
      apply Prod.ext
      · change X.map (prefixInclusion (Nat.zero_le k)).op (SSet.yonedaEquiv z) = SSet.yonedaEquiv x
        rw [SSet.yonedaEquiv_naturality, hzx]
      · change f.app (op ⦋k⦌) (SSet.yonedaEquiv z) = SSet.yonedaEquiv y
        rw [← SSet.yonedaEquiv_comp, hzy]
  · intro h k hk
    constructor
    · intro z₁ z₂ heq
      have h1 := congrArg (fun q : MixedChartPullback f (Nat.zero_le k) ↦ q.1.1) heq
      have h2 := congrArg (fun q : MixedChartPullback f (Nat.zero_le k) ↦ q.1.2) heq
      let x := SSet.yonedaEquiv.symm (X.map (prefixInclusion (Nat.zero_le k)).op z₁)
      let y := SSet.yonedaEquiv.symm (f.app (op ⦋k⦌) z₁)
      have hxy : x ≫ f = SSet.stdSimplex.map (prefixInclusion (Nat.zero_le k)) ≫ y := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality,
          Equiv.apply_symm_apply]
        exact ConcreteCategory.congr_hom (f.naturality (prefixInclusion (Nat.zero_le k)).op) z₁
      obtain ⟨z, _, huniq⟩ := h k hk x y hxy
      have hEq1 : SSet.yonedaEquiv.symm z₁ = z := huniq _ ⟨by
        apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply], by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
      have hEq2 : SSet.yonedaEquiv.symm z₂ = z := huniq _ ⟨by
        apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h1.symm, by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h2.symm⟩
      exact SSet.yonedaEquiv.symm.injective (hEq1.trans hEq2.symm)
    · rintro ⟨⟨x₀, y₀⟩, hxy⟩
      have hxy' : SSet.yonedaEquiv.symm x₀ ≫ f =
          SSet.stdSimplex.map (prefixInclusion (Nat.zero_le k)) ≫ SSet.yonedaEquiv.symm y₀ := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality,
          Equiv.apply_symm_apply]
        exact hxy.symm
      obtain ⟨z, ⟨hzx, hzy⟩, _⟩ := h k hk (SSet.yonedaEquiv.symm x₀) (SSet.yonedaEquiv.symm y₀) hxy'
      refine ⟨SSet.yonedaEquiv z, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change X.map (prefixInclusion (Nat.zero_le k)).op (SSet.yonedaEquiv z) = x₀
        rw [SSet.yonedaEquiv_naturality, hzx, Equiv.apply_symm_apply]
      · change f.app (op ⦋k⦌) (SSet.yonedaEquiv z) = y₀
        rw [← SSet.yonedaEquiv_comp, hzy, Equiv.apply_symm_apply]

/-! ### 5. Positive controls and `@Yonoha`'s `∂Δ[2] ↪ Δ[2]` negative control -/

/-- Positive control 1: every isomorphism `f : X ⟶ Y` induces a strict
isomorphism `M^op(f) ≅ N_f([1])`. -/
theorem isIso_covariantMappingSimplexToRelativeNerve_of_isIso {X Y : SSet.{u}}
    (f : X ⟶ Y) [IsIso f] :
    IsIso (covariantMappingSimplexToRelativeNerve (arrowDiagram f)) := by
  rw [isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_uniqueInitialLift]
  intro k _ x y hxy
  refine ⟨y ≫ inv f, ⟨?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, ← hxy, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro z ⟨_, hzy⟩
    rw [← hzy, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private def optionSSet (X : SSet.{u}) : SSet.{u} where
  obj d := Option (X.obj d)
  map a := ↾fun o ↦ o.map (X.map a)
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro o
    cases o with
    | none => rfl
    | some x =>
      change some (X.map (𝟙 d) x) = some x
      rw [X.map_id]; rfl
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro o
    cases o with
    | none => rfl
    | some x =>
      change some (X.map (a ≫ b) x) = some (X.map b (X.map a x))
      rw [X.map_comp]; rfl

private def optionSomeHom (X : SSet.{u}) : X ⟶ optionSSet X where
  app _ := ↾Option.some
  naturality _ _ _ := rfl

private def optionNoneHom (Z X : SSet.{u}) : Z ⟶ optionSSet X where
  app _ := ↾fun _ ↦ Option.none
  naturality _ _ _ := rfl

private lemma coprod_app_decomp {X Z : SSet.{u}} (d : SimplexCategoryᵒᵖ) (u : (X ⨿ Z).obj d) :
    (∃ a : X.obj d, u = (coprod.inl : X ⟶ X ⨿ Z).app d a) ∨
    (∃ b : Z.obj d, u = (coprod.inr : Z ⟶ X ⨿ Z).app d b) := by
  let c := ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d).mapCocone
    (Limits.colimit.cocone (pair X Z))
  have hc : Limits.IsColimit c :=
    Limits.isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
      (Limits.colimit.isColimit (pair X Z))
  obtain ⟨⟨j⟩, a, rfl⟩ := Limits.Types.jointly_surjective_of_isColimit hc u
  cases j with
  | left => exact Or.inl ⟨a, rfl⟩
  | right => exact Or.inr ⟨a, rfl⟩

private lemma coprod_desc_inl_app {X Z W : SSet.{u}} (f : X ⟶ W) (g : Z ⟶ W)
    (d : SimplexCategoryᵒᵖ) (a : X.obj d) :
    (coprod.desc f g).app d ((coprod.inl : X ⟶ X ⨿ Z).app d a) = f.app d a := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc f g) d) a
  simpa only [NatTrans.comp_app, types_comp_apply] using h

private lemma coprod_desc_inr_app {X Z W : SSet.{u}} (f : X ⟶ W) (g : Z ⟶ W)
    (d : SimplexCategoryᵒᵖ) (b : Z.obj d) :
    (coprod.desc f g).app d ((coprod.inr : Z ⟶ X ⨿ Z).app d b) = g.app d b := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc f g) d) b
  simpa only [NatTrans.comp_app, types_comp_apply] using h

private lemma coprod_inl_ne_inr {X Z : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (a : X.obj d) (b : Z.obj d) :
    (coprod.inl : X ⟶ X ⨿ Z).app d a ≠ (coprod.inr : Z ⟶ X ⨿ Z).app d b := by
  intro heq
  let r : X ⨿ Z ⟶ optionSSet X := coprod.desc (optionSomeHom X) (optionNoneHom Z X)
  have h1 : r.app d ((coprod.inl : X ⟶ X ⨿ Z).app d a) = some a :=
    coprod_desc_inl_app (optionSomeHom X) (optionNoneHom Z X) d a
  have h2 : r.app d ((coprod.inr : Z ⟶ X ⨿ Z).app d b) = none :=
    coprod_desc_inr_app (optionSomeHom X) (optionNoneHom Z X) d b
  exact Option.some_ne_none a (h1.symm.trans ((congrArg (r.app d) heq).trans h2))

private lemma coprod_inl_injective {X Z : SSet.{u}} (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((coprod.inl : X ⟶ X ⨿ Z).app d) := by
  intro a₁ a₂ heq
  let r : X ⨿ Z ⟶ optionSSet X := coprod.desc (optionSomeHom X) (optionNoneHom Z X)
  have h1 : r.app d ((coprod.inl : X ⟶ X ⨿ Z).app d a₁) = some a₁ :=
    coprod_desc_inl_app (optionSomeHom X) (optionNoneHom Z X) d a₁
  have h2 : r.app d ((coprod.inl : X ⟶ X ⨿ Z).app d a₂) = some a₂ :=
    coprod_desc_inl_app (optionSomeHom X) (optionNoneHom Z X) d a₂
  exact Option.some.inj (h1.symm.trans ((congrArg (r.app d) heq).trans h2))

/-- Positive control 2 (non-isomorphism summand inclusion): for any simplicial
sets `X, Z : SSet.{u}`, `coprod.inl : X ⟶ X ⨿ Z` satisfies `@Yonoha`'s
criterion and therefore induces a strict isomorphism
`M^op(coprod.inl) ≅ N_{coprod.inl}([1])`. -/
theorem isIso_covariantMappingSimplexToRelativeNerve_coprod_inl (X Z : SSet.{u}) :
    IsIso (covariantMappingSimplexToRelativeNerve (arrowDiagram (coprod.inl : X ⟶ X ⨿ Z))) := by
  rw [isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_initialVertex]
  intro k _
  constructor
  · intro z₁ z₂ heq
    have h2 := congrArg (fun q : MixedChartPullback (coprod.inl : X ⟶ X ⨿ Z) (Nat.zero_le k) ↦ q.1.2) heq
    exact coprod_inl_injective (op ⦋k⦌) h2
  · rintro ⟨⟨x₀, y⟩, hxy⟩
    rcases coprod_app_decomp (op ⦋k⦌) y with ⟨z, rfl⟩ | ⟨b, rfl⟩
    · refine ⟨z, Subtype.ext (Prod.ext ?_ rfl)⟩
      change X.map (prefixInclusion (Nat.zero_le k)).op z = x₀
      apply coprod_inl_injective (op ⦋0⦌)
      have hnat : (coprod.inl : X ⟶ X ⨿ Z).app (op ⦋0⦌) (X.map (prefixInclusion (Nat.zero_le k)).op z) =
          (X ⨿ Z).map (prefixInclusion (Nat.zero_le k)).op ((coprod.inl : X ⟶ X ⨿ Z).app (op ⦋k⦌) z) := by
        simpa only [NatTrans.comp_app, types_comp_apply] using
          ConcreteCategory.congr_hom ((coprod.inl : X ⟶ X ⨿ Z).naturality (prefixInclusion (Nat.zero_le k)).op) z
      exact hnat.trans hxy
    · exfalso
      have hnat : (coprod.inr : Z ⟶ X ⨿ Z).app (op ⦋0⦌) (Z.map (prefixInclusion (Nat.zero_le k)).op b) =
          (X ⨿ Z).map (prefixInclusion (Nat.zero_le k)).op ((coprod.inr : Z ⟶ X ⨿ Z).app (op ⦋k⦌) b) := by
        simpa only [NatTrans.comp_app, types_comp_apply] using
          ConcreteCategory.congr_hom ((coprod.inr : Z ⟶ X ⨿ Z).naturality (prefixInclusion (Nat.zero_le k)).op) b
      exact coprod_inl_ne_inr (op ⦋0⦌) x₀ (Z.map (prefixInclusion (Nat.zero_le k)).op b)
        (hxy.symm.trans hnat.symm)

/-- Non-triviality of positive control 2: `coprod.inl : Δ[1] ⟶ Δ[1] ⨿ Δ[0]` is
not an isomorphism (even though its mapping-simplex-to-relative-nerve
comparison is a strict isomorphism). -/
theorem not_isIso_coprod_inl_deltaOne_deltaZero :
    ¬ IsIso (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]) := by
  intro hiso
  have hsurj : Function.Surjective ((coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]).app (op ⦋0⦌)) :=
    ((isIso_iff_bijective _).mp inferInstance).2
  obtain ⟨a, ha⟩ := hsurj ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]).app (op ⦋0⦌)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
  exact coprod_inl_ne_inr (op ⦋0⦌) a _ ha

/-- Positive control 3 (non-monomorphic 2-sheeted fold): for any simplicial set
`X : SSet.{u}`, the fold map `coprod.desc (𝟙 X) (𝟙 X) : X ⨿ X ⟶ X` satisfies
`@Yonoha`'s criterion and therefore induces a strict isomorphism
`M^op(fold) ≅ N_{fold}([1])`. -/
theorem isIso_covariantMappingSimplexToRelativeNerve_coprod_fold (X : SSet.{u}) :
    IsIso (covariantMappingSimplexToRelativeNerve
      (arrowDiagram (coprod.desc (𝟙 X) (𝟙 X) : X ⨿ X ⟶ X))) := by
  have hfold_inl (d : SimplexCategoryᵒᵖ) (a : X.obj d) :
      (coprod.desc (𝟙 X) (𝟙 X)).app d ((coprod.inl : X ⟶ X ⨿ X).app d a) = a :=
    coprod_desc_inl_app (𝟙 X) (𝟙 X) d a
  have hfold_inr (d : SimplexCategoryᵒᵖ) (b : X.obj d) :
      (coprod.desc (𝟙 X) (𝟙 X)).app d ((coprod.inr : X ⟶ X ⨿ X).app d b) = b :=
    coprod_desc_inr_app (𝟙 X) (𝟙 X) d b
  rw [isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_initialVertex]
  intro k _
  constructor
  · intro z₁ z₂ heq
    have h1 := congrArg (fun q : MixedChartPullback (coprod.desc (𝟙 X) (𝟙 X)) (Nat.zero_le k) ↦ q.1.1) heq
    have h2 := congrArg (fun q : MixedChartPullback (coprod.desc (𝟙 X) (𝟙 X)) (Nat.zero_le k) ↦ q.1.2) heq
    rcases coprod_app_decomp (op ⦋k⦌) z₁ with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
      rcases coprod_app_decomp (op ⦋k⦌) z₂ with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
    · change (coprod.desc (𝟙 X) (𝟙 X)).app (op ⦋k⦌) ((coprod.inl : X ⟶ X ⨿ X).app (op ⦋k⦌) a₁) =
        (coprod.desc (𝟙 X) (𝟙 X)).app (op ⦋k⦌) ((coprod.inl : X ⟶ X ⨿ X).app (op ⦋k⦌) a₂) at h2
      rw [hfold_inl, hfold_inl] at h2
      rw [h2]
    · exfalso
      have hn1 : (coprod.inl : X ⟶ X ⨿ X).app (op ⦋0⦌) (X.map (prefixInclusion (Nat.zero_le k)).op a₁) =
          (X ⨿ X).map (prefixInclusion (Nat.zero_le k)).op ((coprod.inl : X ⟶ X ⨿ X).app (op ⦋k⦌) a₁) := by
        simpa only [NatTrans.comp_app, types_comp_apply] using
          ConcreteCategory.congr_hom ((coprod.inl : X ⟶ X ⨿ X).naturality (prefixInclusion (Nat.zero_le k)).op) a₁
      have hn2 : (coprod.inr : X ⟶ X ⨿ X).app (op ⦋0⦌) (X.map (prefixInclusion (Nat.zero_le k)).op b₂) =
          (X ⨿ X).map (prefixInclusion (Nat.zero_le k)).op ((coprod.inr : X ⟶ X ⨿ X).app (op ⦋k⦌) b₂) := by
        simpa only [NatTrans.comp_app, types_comp_apply] using
          ConcreteCategory.congr_hom ((coprod.inr : X ⟶ X ⨿ X).naturality (prefixInclusion (Nat.zero_le k)).op) b₂
      exact coprod_inl_ne_inr (op ⦋0⦌) _ _ (hn1.trans (h1.trans hn2.symm))
    · exfalso
      have hn1 : (coprod.inr : X ⟶ X ⨿ X).app (op ⦋0⦌) (X.map (prefixInclusion (Nat.zero_le k)).op b₁) =
          (X ⨿ X).map (prefixInclusion (Nat.zero_le k)).op ((coprod.inr : X ⟶ X ⨿ X).app (op ⦋k⦌) b₁) := by
        simpa only [NatTrans.comp_app, types_comp_apply] using
          ConcreteCategory.congr_hom ((coprod.inr : X ⟶ X ⨿ X).naturality (prefixInclusion (Nat.zero_le k)).op) b₁
      have hn2 : (coprod.inl : X ⟶ X ⨿ X).app (op ⦋0⦌) (X.map (prefixInclusion (Nat.zero_le k)).op a₂) =
          (X ⨿ X).map (prefixInclusion (Nat.zero_le k)).op ((coprod.inl : X ⟶ X ⨿ X).app (op ⦋k⦌) a₂) := by
        simpa only [NatTrans.comp_app, types_comp_apply] using
          ConcreteCategory.congr_hom ((coprod.inl : X ⟶ X ⨿ X).naturality (prefixInclusion (Nat.zero_le k)).op) a₂
      exact coprod_inl_ne_inr (op ⦋0⦌) _ _ (hn2.trans (h1.symm.trans hn1.symm))
    · change (coprod.desc (𝟙 X) (𝟙 X)).app (op ⦋k⦌) ((coprod.inr : X ⟶ X ⨿ X).app (op ⦋k⦌) b₁) =
        (coprod.desc (𝟙 X) (𝟙 X)).app (op ⦋k⦌) ((coprod.inr : X ⟶ X ⨿ X).app (op ⦋k⦌) b₂) at h2
      rw [hfold_inr, hfold_inr] at h2
      rw [h2]
  · rintro ⟨⟨x₀, y⟩, hxy⟩
    rcases coprod_app_decomp (op ⦋0⦌) x₀ with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [hfold_inl] at hxy
      refine ⟨(coprod.inl : X ⟶ X ⨿ X).app (op ⦋k⦌) y, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (X ⨿ X).map (prefixInclusion (Nat.zero_le k)).op
          ((coprod.inl : X ⟶ X ⨿ X).app (op ⦋k⦌) y) = (coprod.inl : X ⟶ X ⨿ X).app (op ⦋0⦌) a
        have hnat : (coprod.inl : X ⟶ X ⨿ X).app (op ⦋0⦌) (X.map (prefixInclusion (Nat.zero_le k)).op y) =
            (X ⨿ X).map (prefixInclusion (Nat.zero_le k)).op ((coprod.inl : X ⟶ X ⨿ X).app (op ⦋k⦌) y) := by
          simpa only [NatTrans.comp_app, types_comp_apply] using
            ConcreteCategory.congr_hom ((coprod.inl : X ⟶ X ⨿ X).naturality (prefixInclusion (Nat.zero_le k)).op) y
        rw [← hnat, hxy]
      · exact hfold_inl (op ⦋k⦌) y
    · rw [hfold_inr] at hxy
      refine ⟨(coprod.inr : X ⟶ X ⨿ X).app (op ⦋k⦌) y, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (X ⨿ X).map (prefixInclusion (Nat.zero_le k)).op
          ((coprod.inr : X ⟶ X ⨿ X).app (op ⦋k⦌) y) = (coprod.inr : X ⟶ X ⨿ X).app (op ⦋0⦌) b
        have hnat : (coprod.inr : X ⟶ X ⨿ X).app (op ⦋0⦌) (X.map (prefixInclusion (Nat.zero_le k)).op y) =
            (X ⨿ X).map (prefixInclusion (Nat.zero_le k)).op ((coprod.inr : X ⟶ X ⨿ X).app (op ⦋k⦌) y) := by
          simpa only [NatTrans.comp_app, types_comp_apply] using
            ConcreteCategory.congr_hom ((coprod.inr : X ⟶ X ⨿ X).naturality (prefixInclusion (Nat.zero_le k)).op) y
        rw [← hnat, hxy]
      · exact hfold_inr (op ⦋k⦌) y

/-- Non-triviality of positive control 3: `coprod.desc (𝟙 Δ[1]) (𝟙 Δ[1])` is
not a monomorphism (hence not an isomorphism), even though its
mapping-simplex-to-relative-nerve comparison is a strict isomorphism. -/
theorem not_mono_coprod_fold_deltaOne :
    ¬ Mono (coprod.desc (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])) := by
  intro hmono
  have heq : (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[1]) = coprod.inr := by
    apply (cancel_mono (coprod.desc (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]))).mp
    rw [coprod.inl_desc, coprod.inr_desc]
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  exact coprod_inl_ne_inr (op ⦋0⦌) v v (ConcreteCategory.congr_hom (NatTrans.congr_app heq (op ⦋0⦌)) v)

/-! #### `@Yonoha`'s degree-1 insufficiency negative control: `∂Δ[2] ↪ Δ[2]` -/

/-- The raw boundary inclusion `∂Δ[2].ι : ∂Δ[2] ⟶ Δ[2]`. -/
abbrev boundaryTwoInclusion : (∂Δ[2] : SSet.{u}) ⟶ Δ[2] :=
  (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι

/-- For `∂Δ[2] ↪ Δ[2]`, the degree-1 mixed chart at `α = (0, 1)` (`p = 0`) is a
bijection (`6 → 6`), following `@Yonoha` (Hub #3384#issuecomment-7942660438). -/
theorem bijective_initialVertexChartMap_boundaryTwo_one :
    Function.Bijective (initialVertexChartMap boundaryTwoInclusion.{u} 1) := by
  have huniv1 : (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) = Set.univ :=
    SSet.boundary_obj_eq_univ 1 2 (by decide)
  constructor
  · intro z₁ z₂ heq
    have h2 := congrArg (fun q : MixedChartPullback boundaryTwoInclusion.{u} (Nat.zero_le 1) ↦ q.1.2) heq
    exact Subtype.ext h2
  · rintro ⟨⟨x₀, y₁⟩, hxy⟩
    have hy1mem : y₁ ∈ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
      rw [huniv1]; trivial
    refine ⟨⟨y₁, hy1mem⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
    apply Subtype.ext
    exact hxy

private def monotoneFunEquiv (m n : ℕ) :
    (⦋m⦌ ⟶ ⦋n⦌) ≃ { f : Fin (m + 1) → Fin (n + 1) // Monotone f } where
  toFun := fun f ↦ ⟨f.toOrderHom, f.toOrderHom.monotone⟩
  invFun := fun g ↦ SimplexCategory.mkHom ⟨g.1, g.2⟩
  left_inv := fun _ ↦ by ext i : 3; rfl
  right_inv := fun _ ↦ rfl

private lemma card_stdSimplex_one_two :
    Nat.card ((Δ[2] : SSet.{u}) _⦋1⦌) = 6 := by
  rw [Nat.card_congr (SSet.stdSimplex.objEquiv.trans (monotoneFunEquiv 1 2))]
  rw [Nat.card_eq_fintype_card]
  decide

private lemma card_stdSimplex_two_two :
    Nat.card ((Δ[2] : SSet.{u}) _⦋2⦌) = 10 := by
  rw [Nat.card_congr (SSet.stdSimplex.objEquiv.trans (monotoneFunEquiv 2 2))]
  rw [Nat.card_eq_fintype_card]
  decide

/-- Exact domain cardinality at `α = (0, 1)` (`p = 0, k = 1`) for `∂Δ[2] ↪ Δ[2]`:
`Nat.card ((∂Δ[2])_1) = 6`. -/
theorem card_boundaryTwo_one :
    Nat.card ((∂Δ[2] : SSet.{u}) _⦋1⦌) = 6 := by
  have huniv1 : (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) = Set.univ :=
    SSet.boundary_obj_eq_univ 1 2 (by decide)
  have e : (∂Δ[2] : SSet.{u}) _⦋1⦌ ≃ (Δ[2] : SSet.{u}) _⦋1⦌ :=
    { toFun := Subtype.val
      invFun := fun y ↦ ⟨y, by rw [huniv1]; trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, card_stdSimplex_one_two]

/-- Exact codomain cardinality at `α = (0, 1)` (`p = 0, k = 1`) for `∂Δ[2] ↪ Δ[2]`:
`Nat.card (MixedChartPullback ∂Δ[2].ι (0 ≤ 1)) = 6`. -/
theorem card_mixedChartPullback_boundaryTwo_zero_one :
    Nat.card (MixedChartPullback boundaryTwoInclusion.{u} (show 0 ≤ 1 by decide)) = 6 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ bijective_initialVertexChartMap_boundaryTwo_one.{u})]
  exact card_boundaryTwo_one.{u}

/-- Exact domain cardinality at `k = 2` for `∂Δ[2] ↪ Δ[2]`:
`Nat.card ((∂Δ[2])_2) = 9` (all 10 two-simplices of `Δ[2]` except `𝟙 ⦋2⦌`). -/
theorem card_boundaryTwo_two :
    Nat.card ((∂Δ[2] : SSet.{u}) _⦋2⦌) = 9 := by
  have hmem : ∀ s : (Δ[2] : SSet.{u}) _⦋2⦌,
      s ∈ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋2⦌) ↔
        s ≠ SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := by
    intro s
    constructor
    · intro hs heq
      rw [heq] at hs
      exact SSet.stdSimplex.notMem_boundary 2 hs
    · intro hne
      rw [SSet.mem_boundary_iff_notMem_range]
      by_contra hall
      push Not at hall
      apply hne
      apply SSet.stdSimplex.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hsurj : Function.Surjective (SSet.stdSimplex.objEquiv s).toOrderHom := hall
      have hinj : Function.Injective (SSet.stdSimplex.objEquiv s).toOrderHom :=
        Finite.injective_iff_surjective.mpr hsurj
      have hstrict : StrictMono (SSet.stdSimplex.objEquiv s).toOrderHom :=
        (SSet.stdSimplex.objEquiv s).toOrderHom.monotone.strictMono_of_injective hinj
      ext i : 3
      have hge : ∀ j : Fin 3, j ≤ (SSet.stdSimplex.objEquiv s).toOrderHom j := fun j ↦ by
        fin_cases j
        · exact Fin.zero_le _
        · have h01 : (SSet.stdSimplex.objEquiv s).toOrderHom 0 <
              (SSet.stdSimplex.objEquiv s).toOrderHom 1 := hstrict (by decide)
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h01)
        · have h12 : (SSet.stdSimplex.objEquiv s).toOrderHom 1 <
              (SSet.stdSimplex.objEquiv s).toOrderHom 2 := hstrict (by decide)
          have h01 : (SSet.stdSimplex.objEquiv s).toOrderHom 0 <
              (SSet.stdSimplex.objEquiv s).toOrderHom 1 := hstrict (by decide)
          have h1 : 1 ≤ ((SSet.stdSimplex.objEquiv s).toOrderHom 1).val :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h01)
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h1 h12)
      have hle : ∀ j : Fin 3, (SSet.stdSimplex.objEquiv s).toOrderHom j ≤ j := fun j ↦ by
        fin_cases j
        · have h01 : (SSet.stdSimplex.objEquiv s).toOrderHom 0 <
              (SSet.stdSimplex.objEquiv s).toOrderHom 1 := hstrict (by decide)
          have h12 : (SSet.stdSimplex.objEquiv s).toOrderHom 1 <
              (SSet.stdSimplex.objEquiv s).toOrderHom 2 := hstrict (by decide)
          have h2 : ((SSet.stdSimplex.objEquiv s).toOrderHom 2).val ≤ 2 :=
            Nat.le_of_lt_succ ((SSet.stdSimplex.objEquiv s).toOrderHom 2).isLt
          have h0v : ((SSet.stdSimplex.objEquiv s).toOrderHom 0).val = 0 := by omega
          exact le_of_eq (Fin.ext h0v)
        · have h12 : (SSet.stdSimplex.objEquiv s).toOrderHom 1 <
              (SSet.stdSimplex.objEquiv s).toOrderHom 2 := hstrict (by decide)
          have h2 : ((SSet.stdSimplex.objEquiv s).toOrderHom 2).val ≤ 2 :=
            Nat.le_of_lt_succ ((SSet.stdSimplex.objEquiv s).toOrderHom 2).isLt
          have h1v : ((SSet.stdSimplex.objEquiv s).toOrderHom 1).val ≤ 1 := by omega
          exact h1v
        · exact Fin.le_last _
      exact le_antisymm (hle i) (hge i)
  have e : (∂Δ[2] : SSet.{u}) _⦋2⦌ ≃ { f : Fin 3 → Fin 3 // Monotone f ∧ f ≠ id } :=
    { toFun := fun ⟨s, hs⟩ ↦ ⟨(SSet.stdSimplex.objEquiv s).toOrderHom,
        (SSet.stdSimplex.objEquiv s).toOrderHom.monotone, by
        intro heq
        apply (hmem s).mp hs
        apply SSet.stdSimplex.objEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext i : 3
        exact congrFun heq i⟩
      invFun := fun ⟨g, hmon, hg⟩ ↦ ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨g, hmon⟩),
        (hmem _).mpr fun heq ↦ hg (by
          funext i
          have h := congrArg (fun s ↦ (SSet.stdSimplex.objEquiv s).toOrderHom i) heq
          simpa using h)⟩
      left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by
        apply SSet.stdSimplex.objEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext i : 3
        rfl)
      right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- Exact codomain cardinality at `α = (0, 0, 1)` (`p = 1, k = 2`) for
`∂Δ[2] ↪ Δ[2]`: `Nat.card (MixedChartPullback ∂Δ[2].ι (1 ≤ 2)) = 10`. -/
theorem card_mixedChartPullback_boundaryTwo_one_two :
    Nat.card (MixedChartPullback boundaryTwoInclusion.{u} (show 1 ≤ 2 by decide)) = 10 := by
  have huniv1 : (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) = Set.univ :=
    SSet.boundary_obj_eq_univ 1 2 (by decide)
  have e : MixedChartPullback boundaryTwoInclusion.{u} (show 1 ≤ 2 by decide) ≃
      (Δ[2] : SSet.{u}) _⦋2⦌ :=
    { toFun := fun q ↦ q.1.2
      invFun := fun y ↦ ⟨(⟨Δ[2].map (prefixInclusion (show 1 ≤ 2 by decide)).op y, by
          rw [huniv1]; trivial⟩, y), rfl⟩
      left_inv := fun ⟨⟨⟨x₁, hx₁⟩, y₂⟩, hxy⟩ ↦ Subtype.ext (Prod.ext (Subtype.ext hxy) rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, card_stdSimplex_two_two]

/-- `@Yonoha`'s explicit missing element `(face 01, 𝟙 ⦋2⦌)` in
`MixedChartPullback ∂Δ[2].ι (1 ≤ 2)` at `α = (0, 0, 1)`
(Hub #3384#issuecomment-7942660438). -/
@[expose] def boundaryTwoMissingElement :
    MixedChartPullback boundaryTwoInclusion.{u} (show 1 ≤ 2 by decide) :=
  ⟨(⟨SSet.stdSimplex.objEquiv.symm (prefixInclusion (show 1 ≤ 2 by decide)), by
      rw [SSet.boundary_obj_eq_univ 1 2 (by decide)]; trivial⟩,
    SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)), by
    change Δ[2].map (prefixInclusion (show 1 ≤ 2 by decide)).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) =
      SSet.stdSimplex.objEquiv.symm (prefixInclusion (show 1 ≤ 2 by decide))
    rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
    rfl⟩

/-- `(face 01, 𝟙 ⦋2⦌)` does not lie in the image of the `α = (0, 0, 1)` mixed
chart comparison `mixedChartMap ∂Δ[2].ι (1 ≤ 2)`. -/
theorem boundaryTwoMissingElement_notMem_range :
    boundaryTwoMissingElement.{u} ∉
      Set.range (mixedChartMap boundaryTwoInclusion.{u} (show 1 ≤ 2 by decide)) := by
  rintro ⟨⟨s, hs⟩, heq⟩
  have h2 := congrArg (fun q : MixedChartPullback boundaryTwoInclusion.{u} (show 1 ≤ 2 by decide) ↦ q.1.2) heq
  change s = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) at h2
  rw [h2] at hs
  exact SSet.stdSimplex.notMem_boundary 2 hs

/-- The `α = (0, 0, 1)` chart comparison for `∂Δ[2] ↪ Δ[2]` is not surjective. -/
theorem not_surjective_mixedChartMap_boundaryTwo_one_two :
    ¬ Function.Surjective (mixedChartMap boundaryTwoInclusion.{u} (show 1 ≤ 2 by decide)) := by
  intro hsurj
  exact boundaryTwoMissingElement_notMem_range.{u} (hsurj boundaryTwoMissingElement.{u})

/-- The corrected comparison `M^op(∂Δ[2].ι) ⟶ N_{∂Δ[2].ι}([1])` is not a strict
isomorphism, even though its `α = (0, 1)` chart at degree `1` is bijective. -/
theorem not_isIso_covariantMappingSimplexToRelativeNerve_boundaryTwo :
    ¬ IsIso (covariantMappingSimplexToRelativeNerve (arrowDiagram boundaryTwoInclusion.{u})) := by
  rw [isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_mixedChart]
  intro hall
  exact not_surjective_mixedChartMap_boundaryTwo_one_two.{u}
    (hall (show 1 < 2 by decide)).2

/-- `@Yonoha`'s degree-1 insufficiency theorem (Hub #3384#issuecomment-7942660438):
testing bijectivity of the `p = 0` mixed chart in degree `1` alone does not
imply strict isomorphism of `M^op(f) ⟶ N_f([1])`. -/
theorem exists_bijective_degreeOne_not_isIso_comparison :
    ∃ (X Y : SSet.{u}) (f : X ⟶ Y),
      Function.Bijective (initialVertexChartMap f 1) ∧
      ¬ IsIso (covariantMappingSimplexToRelativeNerve (arrowDiagram f)) :=
  ⟨∂Δ[2], Δ[2], boundaryTwoInclusion.{u},
    bijective_initialVertexChartMap_boundaryTwo_one.{u},
    not_isIso_covariantMappingSimplexToRelativeNerve_boundaryTwo.{u}⟩

end

end HigherToposTheory.MappingSimplexRelativeNerveCriterion
