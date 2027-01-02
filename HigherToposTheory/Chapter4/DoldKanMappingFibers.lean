module

public import HigherToposTheory.Chapter1.SimplicialGroupFibrations
public import HigherToposTheory.Chapter1.GeometricKanLifting
public import Mathlib.AlgebraicTopology.MooreComplex
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.Algebra.Homology.Embedding.TruncLE
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Dold–Kan path objects and mapping fibers (HTT 4.4.5.1 input)

Input for the finite limits and colimits clause of
[HTT Example 4.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=321) (April 9, 2017,
printed p. 303), following the plan and sketches on Hub #4097. Cochain complexes of abelian groups
are truncated by the stock good truncation `T = embeddingDownNat.truncLE'Functor` (degree `0` is
the group of cocycles, not a brutal truncation) and sent to simplicial abelian groups by the stock
Dold–Kan functor `Γ`, whose inverse is the stock normalized Moore complex `N`.

1. **Positive Moore-degree fibration criterion.** The adjacent horn kernels
   `K^k_n = ⋂_{i ≠ k} ker d_i` are exchanged by `z ↦ z - s_i d_{i+1} z` and
   `w ↦ w - s_i d_i w`, naturally in the simplicial homomorphism (following the checked
   horn-kernel sketch in the second comment on Hub #4097). So surjectivity of the stock `N(p)_n`
   for `n > 0` implies surjectivity on every horn
   kernel, and a horn lifting problem is solved by a Kan filler in the source
   (`SSet.kanComplex_of_map_add`) corrected by a lift of the discrepancy
   (`fibration_of_surjective_normalizedMooreComplex_map`). Vertex surjectivity is not needed.
2. **Trivial fibration criterion.** If moreover `N(p)` is surjective in degree `0` and its kernel
   is acyclic (every kernel cycle, in degree `0` every kernel element, bounds a kernel element),
   then the underlying simplicial map lifts against every boundary inclusion `∂Δ[n] ⟶ Δ[n]`
   (`rlp_boundary_of_normalizedMooreComplex`): fill the zeroth horn of the boundary, then correct
   the zeroth face by a kernel simplex with vanishing positive faces (following the
   boundary-correction scheme in the third comment on Hub #4097).
3. **Transfer through `T` and `Γ`.** `T` is the original map in positive degrees and the map on
   cocycles in degree `0`; relative acyclicity of a cochain map in nonpositive degrees passes to
   its truncation (`chainRelAcyclic_truncLE'Map`), and the Dold–Kan counit `N Γ ≅ 𝟭` transports
   surjectivity and relative acyclicity (`fibration_Γ_map`, `rlp_boundary_Γ_map`).
4. **Mapping fibers and the path object.** For `a : L ⟶ K`, `b : M ⟶ K` the mapping fiber
   `F(a - b)^q = L^q × M^q × K^{q-1}`, `d(x, y, h) = (dx, dy, a x - b y - dh)` (`fiberComplex`),
   and `Q(K) = F(𝟙 - 𝟙)` (`pathComplex`) with diagonal `x ↦ (x, x, 0)`. The endpoint map
   `Γ T F(a - b) ⟶ Γ T (L × M)` is a Kan fibration (`fibration_doldKanMap_fiberEndpoints`), and the
   first endpoint `Γ T Q(K) ⟶ Γ T K` is a trivial Kan fibration with section the diagonal
   (`rlp_boundary_doldKanMap_pathFirst`, `doldKanMap_pathDiagonal_pathFirst`): its kernel cocycle
   `(0, x₁, h)` bounds `(0, -h, 0)`. By two-out-of-three for the Book geometric weak equivalences,
   the diagonal `Γ T K ⟶ Γ T Q(K)` is a geometric weak equivalence
   (`simplicialGeometricWeakEquivalences_doldKanMap_pathDiagonal`), so `Γ T Q(K)` is a path object
   of the Kan complex `Γ T K` with its literal endpoints.

5. **Pullbacks.** The good truncation preserves pullbacks (`isPullback_truncLE'`: in positive degrees
   the square is the original one, in degree `0` taking cocycles is a kernel), hence so does
   `Γ T` followed by the forgetful functor (`isPullback_doldKanMap`). The cochain square
   `F(a - b) ⟶ Q(K)`, `(x, y, h) ↦ (a x, b y, h)`, over `a × b : L × M ⟶ K × K` is a pullback
   (`isPullback_fiberComplex`), so `Γ T F(a - b)` is the pullback of the endpoint fibration of
   `Γ T Q(K)` along `Γ T (a × b)` (`isPullback_doldKanMap_fiberComplex`); with the zero complex as
   second factor it is the homotopy fiber of `Γ T a` over the zero vertex
   (`isPullback_doldKanMap_fiberComplex_zero`). In the absolute case of step 2, a simplicial
   abelian group with exact normalized Moore complex extends every boundary map over the simplex
   (`exists_boundary_extension_of_exact`).

Trivial fibrations are stated as the right lifting property against the boundary inclusions
(`SSet.modelCategoryQuillen.I.rlp`). The Hom-complex cone/fiber isomorphisms are in
`HigherToposTheory.Chapter4.HomComplexConeFiber` and their Dold–Kan homotopy fibers in
`HigherToposTheory.Chapter4.DoldKanHomConeFibers`. Not covered: the simplicial composition of
mapping spaces (Hub #4095) and the coherent-nerve (co)limit comparison.
-/

@[expose] public section

open CategoryTheory Category Limits Opposite HomotopicalAlgebra
open scoped Simplicial

universe u

namespace HigherToposTheory.DoldKanMappingFibers

section HornKernels

variable {X Y : SSet.{u}} [∀ n, AddCommGroup (X.obj n)] [∀ n, AddCommGroup (Y.obj n)]

/-- The `k`-th horn kernel in degree `n + 1`: the simplices all of whose faces other than the
`k`-th vanish. -/
def hornKernel (X : SSet.{u}) [∀ n, AddCommGroup (X.obj n)] {n : ℕ} (k : Fin (n + 2)) :
    Set (X _⦋n + 1⦌) :=
  {x | ∀ j : Fin (n + 2), j ≠ k → X.δ j x = 0}

variable (hX : ∀ {m n} (f : m ⟶ n) (a b : X.obj m), X.map f (a + b) = X.map f a + X.map f b)

/-- The structure maps of `X` as additive homomorphisms. -/
private def mapHom {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) : X.obj m →+ X.obj n :=
  AddMonoidHom.mk' (X.map f) (hX f)

include hX

private theorem map_zero' {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) : X.map f 0 = 0 :=
  (mapHom hX f).map_zero

private theorem map_sub' {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (a b : X.obj m) :
    X.map f (a - b) = X.map f a - X.map f b :=
  (mapHom hX f).map_sub a b

private theorem δ_zero {n : ℕ} (i : Fin (n + 2)) : X.δ i (0 : X _⦋n + 1⦌) = 0 :=
  map_zero' hX _

private theorem σ_zero {n : ℕ} (i : Fin (n + 1)) : X.σ i (0 : X _⦋n⦌) = 0 :=
  map_zero' hX _

private theorem δ_sub {n : ℕ} (i : Fin (n + 2)) (a b : X _⦋n + 1⦌) :
    X.δ i (a - b) = X.δ i a - X.δ i b :=
  map_sub' hX _ a b

private theorem δ_add {n : ℕ} (i : Fin (n + 2)) (a b : X _⦋n + 1⦌) :
    X.δ i (a + b) = X.δ i a + X.δ i b :=
  hX _ a b

private theorem σ_sub {n : ℕ} (i : Fin (n + 1)) (a b : X _⦋n⦌) :
    X.σ i (a - b) = X.σ i a - X.σ i b :=
  map_sub' hX _ a b

/-- Faces other than the two adjacent ones `i, i + 1` vanish on `s_i d_e x` whenever they vanish
on `x`, for `e ∈ {i, i + 1}` (following the sketch on Hub #4097). -/
theorem δ_σ_δ_eq_zero {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2))
    (x : X _⦋n + 1⦌) (hj₁ : j ≠ i.castSucc) (hj₂ : j ≠ i.succ)
    (h : X.δ j x = 0) (e : Fin (n + 2))
    (he : e = i.castSucc ∨ e = i.succ) :
    X.δ j (X.σ i (X.δ e x)) = 0 := by
  cases n with
  | zero =>
      have : j.val = i.castSucc.val ∨ j.val = i.succ.val := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      rcases this with h₁ | h₂
      · exact False.elim (hj₁ (Fin.ext h₁))
      · exact False.elim (hj₂ (Fin.ext h₂))
  | succ n =>
      by_cases hlt : j.val < i.val
      · let j' : Fin (n + 2) := j.castLT (by omega)
        let i' : Fin (n + 1) := i.pred (by
          intro hi
          have : i.val = 0 := congrArg Fin.val hi
          omega)
        have hji : j' ≤ i'.castSucc := by
          apply Fin.le_iff_val_le_val.mpr
          dsimp [j', i']
          omega
        have hj : j = j'.castSucc := Fin.ext rfl
        have hi : i = i'.succ := by
          apply Fin.ext
          dsimp [i']
          omega
        rw [hj, hi, X.δ_comp_σ_of_le_apply hji]
        have hzero : X.δ j'.castSucc x = 0 := by
          rw [← hj]; exact h
        have hsmall : X.δ j' (X.δ e x) = 0 := by
          have hrel : j'.castSucc < e := by
            rw [← hj]
            rcases he with hE | hE
            · rw [hE]; exact Fin.lt_def.mpr hlt
            · rw [hE]; apply Fin.lt_def.mpr
              simp only [Fin.val_succ]; omega
          rw [X.δ_comp_δ'_apply hrel, hzero, δ_zero hX]
        rw [hsmall, σ_zero hX]
      · have hgt : i.succ < j := by
          apply Fin.lt_def.mpr
          rw [Fin.val_succ]
          have h₁ : j.val ≠ i.val := fun t => hj₁ (Fin.ext t)
          have h₂ : j.val ≠ i.succ.val := fun t => hj₂ (Fin.ext t)
          rw [Fin.val_succ] at h₂
          omega
        rw [X.δ_comp_σ_of_gt'_apply hgt]
        have hsmall : X.δ (j.pred hgt.ne_zero) (X.δ e x) = 0 := by
          have hrel : e ≤ (j.pred hgt.ne_zero).castSucc := by
            apply Fin.le_iff_val_le_val.mpr
            rcases he with hE | hE
            · rw [hE]; simp only [Fin.val_castSucc, Fin.val_pred]
              have := Fin.lt_def.mp hgt; simp only [Fin.val_succ] at this; omega
            · rw [hE]; simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_pred]
              have := Fin.lt_def.mp hgt; simp only [Fin.val_succ] at this; omega
          rw [← X.δ_comp_δ''_apply hrel]
          have : (j.pred hgt.ne_zero).succ = j := Fin.succ_pred _ _
          rw [this, h, δ_zero hX]
        rw [hsmall, σ_zero hX]

/-- Exchange of adjacent horn kernels: `z ↦ z - s_i d_{i+1} z` maps the `(i+1)`-st horn kernel
to the `i`-th one. -/
theorem sub_σ_δ_succ_mem {n : ℕ} (i : Fin (n + 1)) {x : X _⦋n + 1⦌}
    (hx : x ∈ hornKernel X i.succ) :
    x - X.σ i (X.δ i.succ x) ∈ hornKernel X i.castSucc := by
  intro j hj
  rw [δ_sub hX]
  by_cases hj' : j = i.succ
  · subst hj'
    rw [X.δ_comp_σ_succ_apply, sub_self]
  · rw [hx j hj', δ_σ_δ_eq_zero hX i j x hj hj' (hx j hj') _ (Or.inr rfl), sub_zero]

/-- Exchange of adjacent horn kernels: `w ↦ w - s_i d_i w` maps the `i`-th horn kernel to the
`(i+1)`-st one. -/
theorem sub_σ_δ_castSucc_mem {n : ℕ} (i : Fin (n + 1)) {x : X _⦋n + 1⦌}
    (hx : x ∈ hornKernel X i.castSucc) :
    x - X.σ i (X.δ i.castSucc x) ∈ hornKernel X i.succ := by
  intro j hj
  rw [δ_sub hX]
  by_cases hj' : j = i.castSucc
  · subst hj'
    rw [X.δ_comp_σ_self_apply, sub_self]
  · rw [hx j hj', δ_σ_δ_eq_zero hX i j x hj' hj (hx j hj') _ (Or.inl rfl), sub_zero]

omit hX in
private theorem castSucc_ne_succ {n : ℕ} (i : Fin (n + 1)) : i.castSucc ≠ i.succ := by
  intro h
  have := congrArg Fin.val h
  simp at this

/-- The two exchange maps are inverse to each other. -/
theorem sub_σ_δ_castSucc_sub_σ_δ_succ {n : ℕ} (i : Fin (n + 1)) {x : X _⦋n + 1⦌}
    (hx : x ∈ hornKernel X i.succ) :
    (x - X.σ i (X.δ i.succ x)) - X.σ i (X.δ i.castSucc (x - X.σ i (X.δ i.succ x))) = x := by
  rw [δ_sub hX, X.δ_comp_σ_self_apply, hx _ (castSucc_ne_succ i), σ_sub hX, σ_zero hX, zero_sub,
    sub_neg_eq_add, sub_add_cancel]

/-- The two exchange maps are inverse to each other. -/
theorem sub_σ_δ_succ_sub_σ_δ_castSucc {n : ℕ} (i : Fin (n + 1)) {x : X _⦋n + 1⦌}
    (hx : x ∈ hornKernel X i.castSucc) :
    (x - X.σ i (X.δ i.castSucc x)) - X.σ i (X.δ i.succ (x - X.σ i (X.δ i.castSucc x))) = x := by
  rw [δ_sub hX, X.δ_comp_σ_succ_apply, hx _ (castSucc_ne_succ i).symm, σ_sub hX, σ_zero hX,
    zero_sub, sub_neg_eq_add, sub_add_cancel]

omit hX

variable (hY : ∀ {m n} (f : m ⟶ n) (a b : Y.obj m), Y.map f (a + b) = Y.map f a + Y.map f b)
  (p : X ⟶ Y) (hp : ∀ n (a b : X.obj n), p.app n (a + b) = p.app n a + p.app n b)

include hp in
private theorem app_sub (n : SimplexCategoryᵒᵖ) (a b : X.obj n) :
    p.app n (a - b) = p.app n a - p.app n b :=
  (AddMonoidHom.mk' (p.app n) (hp n)).map_sub a b

include hX hY hp

/-- Surjectivity on the zeroth horn kernel (the normalized Moore group) transfers to every horn
kernel, through the adjacent exchanges (following the sketch on Hub #4097). -/
theorem surjOn_hornKernel_of_zero {n : ℕ}
    (h : ∀ y ∈ hornKernel Y (0 : Fin (n + 2)), ∃ x ∈ hornKernel X (0 : Fin (n + 2)),
      p.app _ x = y) (k : Fin (n + 2)) :
    ∀ y ∈ hornKernel Y k, ∃ x ∈ hornKernel X k, p.app _ x = y := by
  induction k using Fin.induction with
  | zero => exact h
  | succ i ih =>
      intro y hy
      obtain ⟨x, hx, hxy⟩ := ih _ (sub_σ_δ_succ_mem hY i hy)
      refine ⟨_, sub_σ_δ_castSucc_mem hX i hx, ?_⟩
      rw [app_sub p hp _, SSet.σ_naturality_apply, SSet.δ_naturality_apply, hxy]
      exact sub_σ_δ_castSucc_sub_σ_δ_succ hY i hy

/-- The horn lift underlying `fibration_of_surjOn_hornKernel_zero`: fill the horn in `X`, then
correct the filler by a lift of the discrepancy, which lies in the horn kernel of `Y`. -/
theorem exists_horn_lift
    (h : ∀ n, ∀ y ∈ hornKernel Y (0 : Fin (n + 2)), ∃ x ∈ hornKernel X (0 : Fin (n + 2)),
      p.app _ x = y) {n : ℕ} (i : Fin (n + 2))
    (t : (Λ[n + 1, i] : SSet.{u}) ⟶ X) (b : Δ[n + 1] ⟶ Y) (sq : t ≫ p = Λ[n + 1, i].ι ≫ b) :
    ∃ l : Δ[n + 1] ⟶ X, Λ[n + 1, i].ι ≫ l = t ∧ l ≫ p = b := by
  have : X.KanComplex := by
    let : ∀ n, AddGroup (X.obj n) := fun n ↦ inferInstance
    exact SSet.kanComplex_of_map_add hX
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.hornFilling t
  have hfx (j : Fin (n + 2)) (hj : j ≠ i) :
      X.δ j (SSet.yonedaEquiv φ) = SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ t) := by
    rw [hφ, ← Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
  have hv : SSet.yonedaEquiv b - p.app _ (SSet.yonedaEquiv φ) ∈ hornKernel Y i := by
    intro j hj
    rw [δ_sub hY, ← SSet.δ_naturality_apply, hfx j hj, ← SSet.yonedaEquiv_comp, Category.assoc,
      sq, ← Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp, sub_self]
  obtain ⟨w, hw, hwv⟩ := surjOn_hornKernel_of_zero hX hY p hp (h n) i _ hv
  refine ⟨SSet.yonedaEquiv.symm (w + SSet.yonedaEquiv φ), ?_, ?_⟩
  · refine SSet.horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, SSet.horn.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, δ_add hX, hw j hj, zero_add,
      hfx j hj]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hp, hwv, sub_add_cancel]

open SSet.modelCategoryQuillen in
/-- **Positive Moore-degree fibration criterion (horn-kernel form).** A homomorphism of
simplicial abelian groups which is surjective on the zeroth horn kernels in every positive degree
(simplices whose faces `d_j`, `j ≥ 1`, vanish) is a Kan fibration. No surjectivity on vertices is
needed. -/
theorem fibration_of_surjOn_hornKernel_zero
    (h : ∀ n, ∀ y ∈ hornKernel Y (0 : Fin (n + 2)), ∃ x ∈ hornKernel X (0 : Fin (n + 2)),
      p.app _ x = y) : Fibration p := by
  rw [fibration_iff]
  intro _ _ k hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨l, h₁, h₂⟩ := exists_horn_lift hX hY p hp h i t b sq.w
  exact ⟨⟨{ l := l, fac_left := h₁, fac_right := h₂ }⟩⟩

omit [∀ n, AddCommGroup (X.obj n)] [∀ n, AddCommGroup (Y.obj n)] hX hY hp in
theorem horn_le_boundary (n : ℕ) (i : Fin (n + 1)) : Λ[n, i] ≤ ∂Δ[n] := by
  rw [SSet.horn_eq_iSup]
  exact iSup_le fun j ↦ SSet.face_singleton_compl_le_boundary j.1

omit [∀ n, AddCommGroup (X.obj n)] [∀ n, AddCommGroup (Y.obj n)] hX hY hp in
private theorem stdSimplex_δ_boundary_ι_zero {m : ℕ} (j : Fin (m + 2)) :
    SSet.stdSimplex.δ j ≫ SSet.boundary.ι.{u} (n := m + 1) 0 =
      SSet.stdSimplex.δ 0 ≫ SSet.boundary.ι j.succ := by
  rw [← cancel_mono (SSet.boundary (m + 2)).ι, Category.assoc, Category.assoc,
    SSet.boundary.ι_ι, SSet.boundary.ι_ι]
  exact (SSet.stdSimplex.δ_comp_δ (Fin.zero_le j)).symm

/-- The boundary lift underlying `rlp_boundary_of_relativeExact`: fill the zeroth horn of the
boundary by a lift, then correct the remaining zeroth face by a simplex of the kernel whose
positive faces vanish. -/
theorem exists_boundary_lift
    (h : ∀ n, ∀ y ∈ hornKernel Y (0 : Fin (n + 2)), ∃ x ∈ hornKernel X (0 : Fin (n + 2)),
      p.app _ x = y)
    (h₀ : Function.Surjective (p.app (op ⦋0⦌)))
    (hE₀ : ∀ c : X _⦋0⦌, p.app _ c = 0 →
      ∃ w : X _⦋1⦌, p.app _ w = 0 ∧ X.δ 0 w = c ∧ X.δ 1 w = 0)
    (hE : ∀ (n : ℕ) (c : X _⦋n + 1⦌), p.app _ c = 0 → (∀ j : Fin (n + 2), X.δ j c = 0) →
      ∃ w : X _⦋n + 2⦌, p.app _ w = 0 ∧ X.δ 0 w = c ∧ ∀ j : Fin (n + 2), X.δ j.succ w = 0)
    {n : ℕ} (t : (∂Δ[n] : SSet.{u}) ⟶ X) (b : Δ[n] ⟶ Y) (sq : t ≫ p = ∂Δ[n].ι ≫ b) :
    ∃ l : Δ[n] ⟶ X, ∂Δ[n].ι ≫ l = t ∧ l ≫ p = b := by
  cases n with
  | zero =>
      obtain ⟨x, hx⟩ := h₀ (SSet.yonedaEquiv b)
      refine ⟨SSet.yonedaEquiv.symm x, SSet.boundary.hom_ext₀, ?_⟩
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
  | succ m =>
      let tf : Fin (m + 2) → X _⦋m⦌ := fun j ↦ SSet.yonedaEquiv (SSet.boundary.ι j ≫ t)
      have htf (j : Fin (m + 2)) : p.app _ (tf j) = Y.δ j (SSet.yonedaEquiv b) := by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, sq, ← Category.assoc, SSet.boundary.ι_ι,
          SSet.stdSimplex.yonedaEquiv_δ_comp]
      let t' : (Λ[m + 1, 0] : SSet.{u}) ⟶ X :=
        SSet.Subcomplex.homOfLE (horn_le_boundary (m + 1) 0) ≫ t
      have sq' : t' ≫ p = Λ[m + 1, 0].ι ≫ b := by
        rw [Category.assoc, sq, ← Category.assoc, SSet.Subcomplex.homOfLE_ι]
      obtain ⟨φ, hφ₁, hφ₂⟩ := exists_horn_lift hX hY p hp h 0 t' b sq'
      have hfx (j : Fin (m + 2)) (hj : j ≠ 0) : X.δ j (SSet.yonedaEquiv φ) = tf j := by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι 0 j hj, Category.assoc, hφ₁]
        congr 1
      have hpx : p.app _ (SSet.yonedaEquiv φ) = SSet.yonedaEquiv b := by
        rw [← SSet.yonedaEquiv_comp, hφ₂]
      set x := SSet.yonedaEquiv φ
      have hc : p.app _ (tf 0 - X.δ 0 x) = 0 := by
        rw [app_sub p hp, htf, SSet.δ_naturality_apply, hpx, sub_self]
      have key : ∃ w : X _⦋m + 1⦌, p.app _ w = 0 ∧ X.δ 0 w = tf 0 - X.δ 0 x ∧
          ∀ j : Fin (m + 1), X.δ j.succ w = 0 := by
        cases m with
        | zero =>
            obtain ⟨w, hw₁, hw₂, hw₃⟩ := hE₀ _ hc
            exact ⟨w, hw₁, hw₂, fun j ↦ by fin_cases j; exact hw₃⟩
        | succ k =>
            refine hE k _ hc fun j ↦ ?_
            have h₁ : X.δ j (tf 0) = X.δ 0 (tf j.succ) := by
              simp only [tf]
              rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
                ← Category.assoc, ← Category.assoc, stdSimplex_δ_boundary_ι_zero]
            have h₂ : X.δ j (X.δ 0 x) = X.δ 0 (X.δ j.succ x) :=
              (SSet.δ_comp_δ_apply (Fin.zero_le j) x).symm
            rw [δ_sub hX, h₁, h₂, hfx j.succ (Fin.succ_ne_zero j), sub_self]
      obtain ⟨w, hw₁, hw₂, hw₃⟩ := key
      have hz (j : Fin (m + 2)) : X.δ j (x + w) = tf j := by
        rw [δ_add hX]
        induction j using Fin.cases with
        | zero => rw [hw₂, add_sub_cancel]
        | succ j => rw [hw₃ j, add_zero, hfx _ (Fin.succ_ne_zero j)]
      refine ⟨SSet.yonedaEquiv.symm (x + w), SSet.boundary.hom_ext fun j ↦ ?_, ?_⟩
      · rw [← Category.assoc, SSet.boundary.ι_ι]
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hz]
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hp, hpx, hw₁, add_zero]

open SSet.modelCategoryQuillen in
/-- **Relative trivial fibration criterion.** A homomorphism of simplicial abelian groups which is
surjective on the zeroth horn kernels in positive degrees and on vertices, and whose kernel is
acyclic in the normalized sense (every kernel simplex with vanishing faces is the zeroth face of a
kernel simplex with vanishing positive faces), has the right lifting property with respect to every
boundary inclusion `∂Δ[n] ⟶ Δ[n]`, i.e. it is a trivial Kan fibration. -/
theorem rlp_boundary_of_relativeExact
    (h : ∀ n, ∀ y ∈ hornKernel Y (0 : Fin (n + 2)), ∃ x ∈ hornKernel X (0 : Fin (n + 2)),
      p.app _ x = y)
    (h₀ : Function.Surjective (p.app (op ⦋0⦌)))
    (hE₀ : ∀ c : X _⦋0⦌, p.app _ c = 0 →
      ∃ w : X _⦋1⦌, p.app _ w = 0 ∧ X.δ 0 w = c ∧ X.δ 1 w = 0)
    (hE : ∀ (n : ℕ) (c : X _⦋n + 1⦌), p.app _ c = 0 → (∀ j : Fin (n + 2), X.δ j c = 0) →
      ∃ w : X _⦋n + 2⦌, p.app _ w = 0 ∧ X.δ 0 w = c ∧ ∀ j : Fin (n + 2), X.δ j.succ w = 0) :
    I.rlp p := by
  intro _ _ k hk
  obtain ⟨n⟩ := hk
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨l, h₁, h₂⟩ := exists_boundary_lift hX hY p hp h h₀ hE₀ hE t b sq.w
  exact ⟨⟨{ l := l, fac_left := h₁, fac_right := h₂ }⟩⟩

end HornKernels

section MooreFibration

open AlgebraicTopology AlgebraicTopology.NormalizedMooreComplex

variable {A B : SimplicialObject AddCommGrpCat.{u}}

/-- The simplices of `A` in degree `n + 1` all of whose faces `d_j`, `j ≥ 1`, vanish. -/
def positiveFaceKernel (A : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    AddSubgroup (A.obj (op ⦋n + 1⦌)) :=
  ⨅ k : Fin (n + 1), (A.δ k.succ).hom.ker

theorem mem_positiveFaceKernel {n : ℕ} {x : A.obj (op ⦋n + 1⦌)} :
    x ∈ positiveFaceKernel A n ↔ ∀ k : Fin (n + 1), A.δ k.succ x = 0 := by
  simp [positiveFaceKernel, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

/-- The stock normalized Moore subobject `N_{n+1} A = ⋂_{k} ker d_{k+1}` has, as the range of its
subobject arrow, exactly the simplices whose positive faces vanish. -/
theorem range_objX_arrow (n : ℕ) :
    Set.range (objX A (n + 1)).arrow = positiveFaceKernel A n := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rw [SetLike.mem_coe, mem_positiveFaceKernel]
    intro k
    have : (objX A (n + 1)).arrow ≫ A.δ k.succ = 0 := by
      rw [objX_add_one, ← Subobject.factorThru_arrow _ _
        (Subobject.finset_inf_arrow_factors Finset.univ _ k (by simp)), Category.assoc,
        kernelSubobject_arrow_comp, comp_zero]
    exact ConcreteCategory.congr_hom this z
  · intro hx
    let ι : AddCommGrpCat.of (positiveFaceKernel A n) ⟶ A.obj (op ⦋n + 1⦌) :=
      AddCommGrpCat.ofHom (positiveFaceKernel A n).subtype
    have hι : (objX A (n + 1)).Factors ι := by
      rw [objX_add_one]
      refine (Subobject.finset_inf_factors _).mpr fun k _ ↦ kernelSubobject_factors _ _ ?_
      ext ⟨y, hy⟩
      exact (mem_positiveFaceKernel.mp hy) k
    refine ⟨(objX A (n + 1)).factorThru ι hι ⟨x, hx⟩, ?_⟩
    exact ConcreteCategory.congr_hom (Subobject.factorThru_arrow _ ι hι) ⟨x, hx⟩

@[reassoc]
theorem normalizedMooreComplex_map_f_arrow (p : A ⟶ B) (n : ℕ) :
    ((normalizedMooreComplex AddCommGrpCat.{u}).map p).f n ≫ (objX B n).arrow =
      (objX A n).arrow ≫ p.app (op ⦋n⦌) := by
  simp only [normalizedMooreComplex, NormalizedMooreComplex.map_f]
  exact Subobject.factorThru_arrow _ _ _

theorem normalizedMooreComplex_map_f_arrow_apply (p : A ⟶ B) (n : ℕ)
    (x : ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).X n) :
    (objX B n).arrow (((normalizedMooreComplex AddCommGrpCat.{u}).map p).f n x) =
      p.app (op ⦋n⦌) ((objX A n).arrow x) :=
  ConcreteCategory.congr_hom (normalizedMooreComplex_map_f_arrow p n) x

theorem objX_arrow_injective (A : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    Function.Injective (objX A n).arrow :=
  (AddCommGrpCat.mono_iff_injective _).mp inferInstance

theorem objX_zero_arrow_surjective (A : SimplicialObject AddCommGrpCat.{u}) :
    Function.Surjective (objX A 0).arrow := by
  have : IsIso (objX A 0).arrow := by
    rw [objX_zero]; exact Subobject.isIso_top_arrow
  exact (ConcreteCategory.bijective_of_isIso (objX A 0).arrow).2

/-- The stock Moore differential is the zeroth face on the underlying subobjects. -/
@[reassoc]
theorem normalizedMooreComplex_d_arrow (A : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).d (n + 1) n ≫ (objX A n).arrow =
      (objX A (n + 1)).arrow ≫ A.δ 0 := by
  simp only [normalizedMooreComplex, NormalizedMooreComplex.obj, ChainComplex.of_d]
  cases n <;> simp

/-- Degreewise additive structure on the underlying simplicial set of a simplicial abelian
group. -/
@[instance_reducible]
def addCommGroupForgetObj (A : SimplicialObject AddCommGrpCat.{u}) (n : SimplexCategoryᵒᵖ) :
    AddCommGroup ((A ⋙ forget AddCommGrpCat.{u}).obj n) :=
  inferInstanceAs (AddCommGroup (A.obj n))

theorem surjOn_hornKernel_zero_of_surjective (p : A ⟶ B) {n : ℕ}
    (h : Function.Surjective (((normalizedMooreComplex AddCommGrpCat.{u}).map p).f (n + 1))) :
    letI := addCommGroupForgetObj A
    letI := addCommGroupForgetObj B
    ∀ y ∈ hornKernel (B ⋙ forget AddCommGrpCat.{u}) (0 : Fin (n + 2)),
      ∃ x ∈ hornKernel (A ⋙ forget AddCommGrpCat.{u}) (0 : Fin (n + 2)),
        (Functor.whiskerRight p (forget AddCommGrpCat.{u})).app _ x = y := by
  intro y hy
  have hy' : y ∈ Set.range (objX B (n + 1)).arrow := by
    rw [range_objX_arrow, SetLike.mem_coe, mem_positiveFaceKernel]
    exact fun k ↦ hy k.succ (Fin.succ_ne_zero k)
  obtain ⟨z, rfl⟩ := hy'
  obtain ⟨w, rfl⟩ := h z
  refine ⟨(objX A (n + 1)).arrow w, ?_, ?_⟩
  · have : (objX A (n + 1)).arrow w ∈ positiveFaceKernel A n := by
      rw [← SetLike.mem_coe, ← range_objX_arrow]; exact ⟨w, rfl⟩
    rw [mem_positiveFaceKernel] at this
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact this k
  · exact (ConcreteCategory.congr_hom (normalizedMooreComplex_map_f_arrow p (n + 1)) w).symm

open SSet.modelCategoryQuillen in
/-- **Positive normalized Moore-degree fibration criterion.** Let `p : A ⟶ B` be a map of
simplicial abelian groups such that the stock normalized Moore map `N(p)_n` is surjective for every
`n > 0`. Then the underlying simplicial map is a Kan fibration. Surjectivity of `N(p)_0 = p_0` is
not required. -/
theorem fibration_of_surjective_normalizedMooreComplex_map (p : A ⟶ B)
    (h : ∀ n : ℕ, Function.Surjective
      (((normalizedMooreComplex AddCommGrpCat.{u}).map p).f (n + 1))) :
    Fibration (Functor.whiskerRight p (forget AddCommGrpCat.{u})) := by
  let := addCommGroupForgetObj A
  let := addCommGroupForgetObj B
  exact fibration_of_surjOn_hornKernel_zero (fun f a b ↦ (A.map f).hom.map_add a b)
    (fun f a b ↦ (B.map f).hom.map_add a b) _ (fun n a b ↦ (p.app n).hom.map_add a b)
    (fun n ↦ surjOn_hornKernel_zero_of_surjective p (h n))

open SSet.modelCategoryQuillen in
/-- **Trivial fibration criterion from the normalized Moore complex.** Let `p : A ⟶ B` be a map of
simplicial abelian groups such that the stock `N(p)` is surjective in every degree and its kernel
is acyclic: every cycle of `N(A)` in the kernel of `N(p)` (in degree `0` every element) is the
boundary of an element of the kernel of `N(p)`. Then the underlying simplicial map has the right
lifting property with respect to every boundary inclusion `∂Δ[n] ⟶ Δ[n]`. -/
theorem rlp_boundary_of_normalizedMooreComplex (p : A ⟶ B)
    (h : ∀ n : ℕ, Function.Surjective (((normalizedMooreComplex AddCommGrpCat.{u}).map p).f n))
    (hE : ∀ (n : ℕ) (c : ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).X n),
      ((normalizedMooreComplex AddCommGrpCat.{u}).map p).f n c = 0 →
      ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).d n (n - 1) c = 0 →
      ∃ z : ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).X (n + 1),
        ((normalizedMooreComplex AddCommGrpCat.{u}).map p).f (n + 1) z = 0 ∧
        ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).d (n + 1) n z = c) :
    I.rlp (Functor.whiskerRight p (forget AddCommGrpCat.{u})) := by
  let := addCommGroupForgetObj A
  let := addCommGroupForgetObj B
  have hNp (n : ℕ) (c : ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).X n)
      (hc : p.app _ ((objX A n).arrow c) = 0) :
      ((normalizedMooreComplex AddCommGrpCat.{u}).map p).f n c = 0 := by
    apply objX_arrow_injective B n
    rw [normalizedMooreComplex_map_f_arrow_apply, hc]
    exact (objX B n).arrow.hom.map_zero.symm
  have hd (n : ℕ) (z : ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).X (n + 1)) :
      (objX A n).arrow (((normalizedMooreComplex AddCommGrpCat.{u}).obj A).d (n + 1) n z) =
        A.δ 0 ((objX A (n + 1)).arrow z) :=
    ConcreteCategory.congr_hom (normalizedMooreComplex_d_arrow A n) z
  have hpz (n : ℕ) (z : ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).X n)
      (hz : ((normalizedMooreComplex AddCommGrpCat.{u}).map p).f n z = 0) :
      p.app _ ((objX A n).arrow z) = 0 := by
    rw [← normalizedMooreComplex_map_f_arrow_apply, hz]
    exact (objX B n).arrow.hom.map_zero
  have hpos (n : ℕ) (z : ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).X (n + 1))
      (j : Fin (n + 1)) : A.δ j.succ ((objX A (n + 1)).arrow z) = 0 := by
    have : (objX A (n + 1)).arrow z ∈ positiveFaceKernel A n := by
      rw [← SetLike.mem_coe, ← range_objX_arrow]; exact ⟨z, rfl⟩
    exact mem_positiveFaceKernel.mp this j
  refine rlp_boundary_of_relativeExact (fun f a b ↦ (A.map f).hom.map_add a b)
    (fun f a b ↦ (B.map f).hom.map_add a b) _ (fun n a b ↦ (p.app n).hom.map_add a b)
    (fun n ↦ surjOn_hornKernel_zero_of_surjective p (h (n + 1))) ?_ ?_ ?_
  · intro y
    obtain ⟨y', rfl⟩ := objX_zero_arrow_surjective B y
    obtain ⟨x', rfl⟩ := h 0 y'
    exact ⟨(objX A 0).arrow x',
      (ConcreteCategory.congr_hom (normalizedMooreComplex_map_f_arrow p 0) x').symm⟩
  · intro c hc
    obtain ⟨c', rfl⟩ := objX_zero_arrow_surjective A c
    obtain ⟨z, hz₁, hz₂⟩ := hE 0 c' (hNp 0 c' hc)
      (by rw [HomologicalComplex.shape _ _ _ (by simp)]; rfl)
    refine ⟨(objX A 1).arrow z, hpz 1 z hz₁, ?_, hpos 0 z 0⟩
    change A.δ 0 _ = _
    rw [← hd, hz₂]
  · intro n c hc hfaces
    have hc' : c ∈ Set.range (objX A (n + 1)).arrow := by
      rw [range_objX_arrow, SetLike.mem_coe, mem_positiveFaceKernel]
      exact fun k ↦ hfaces k.succ
    obtain ⟨c', rfl⟩ := hc'
    have hdc : ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).d (n + 1) n c' = 0 := by
      apply objX_arrow_injective A n
      exact (hd n c').trans ((hfaces 0).trans (objX A n).arrow.hom.map_zero.symm)
    obtain ⟨z, hz₁, hz₂⟩ := hE (n + 1) c' (hNp _ c' hc) hdc
    refine ⟨(objX A (n + 2)).arrow z, hpz _ z hz₁, ?_, hpos (n + 1) z⟩
    change A.δ 0 _ = _
    rw [← hd, hz₂]


open SSet.modelCategoryQuillen in
/-- **Boundary extensions from an exact normalized complex.** If the stock normalized Moore complex
of a simplicial abelian group `A` is exact in every degree (every cycle, in degree `0` every
element, is a boundary), then every map `∂Δ[n] ⟶ A` extends over `Δ[n]`: the underlying simplicial
set of `A` is a trivial Kan fibration over the point. This is the absolute case of
`rlp_boundary_of_normalizedMooreComplex`, applied to the map to the constant zero object. -/
theorem exists_boundary_extension_of_exact (A : SimplicialObject AddCommGrpCat.{u})
    (hE : ∀ (n : ℕ) (c : ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).X n),
      ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).d n (n - 1) c = 0 →
      ∃ z : ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).X (n + 1),
        ((normalizedMooreComplex AddCommGrpCat.{u}).obj A).d (n + 1) n z = c)
    {n : ℕ} (t : (∂Δ[n] : SSet.{u}) ⟶ A ⋙ forget AddCommGrpCat.{u}) :
    ∃ l : Δ[n] ⟶ A ⋙ forget AddCommGrpCat.{u}, ∂Δ[n].ι ≫ l = t := by
  let B : SimplicialObject AddCommGrpCat.{u} :=
    (Functor.const SimplexCategoryᵒᵖ).obj (AddCommGrpCat.of PUnit)
  let p : A ⟶ B := 0
  have hsub (m : ℕ) : Subsingleton (((normalizedMooreComplex AddCommGrpCat.{u}).obj B).X m) :=
    ⟨fun x y ↦ objX_arrow_injective B m (Subsingleton.elim (α := PUnit) _ _)⟩
  have hrlp := rlp_boundary_of_normalizedMooreComplex p (fun m y ↦ ⟨0, Subsingleton.elim _ _⟩)
    (fun m c _ hc ↦ (hE m c hc).imp fun z hz ↦ ⟨Subsingleton.elim _ _, hz⟩)
  have := hrlp _ (MorphismProperty.ofHoms.mk n)
  let b : (Δ[n] : SSet.{u}) ⟶ B ⋙ forget AddCommGrpCat.{u} := SSet.yonedaEquiv.symm PUnit.unit
  have sq : CommSq t ∂Δ[n].ι (Functor.whiskerRight p (forget AddCommGrpCat.{u})) b :=
    ⟨by ext; exact Subsingleton.elim (α := PUnit) _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

end MooreFibration

section Truncation

open HomologicalComplex

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ} (f : K ⟶ L)

/-- A map of `ℕ`-graded chain complexes of abelian groups has acyclic kernel in the relative
sense: every element of its kernel which is a cycle (in degree `0` every element of the kernel) is
the boundary of an element of the kernel. -/
def ChainRelAcyclic {C D : ChainComplex AddCommGrpCat.{u} ℕ} (g : C ⟶ D) : Prop :=
  ∀ (n : ℕ) (c : C.X n), g.f n c = 0 → C.d n (n - 1) c = 0 →
    ∃ z : C.X (n + 1), g.f (n + 1) z = 0 ∧ C.d (n + 1) n z = c

/-- A map of `ℤ`-graded cochain complexes of abelian groups has acyclic kernel in nonpositive
degrees: every cocycle of its kernel in degree `q ≤ 0` is the coboundary of an element of the
kernel. -/
def CochainRelAcyclicLE (f : K ⟶ L) : Prop :=
  ∀ (p q r : ℤ), p + 1 = q → q + 1 = r → q ≤ 0 → ∀ x : K.X q, f.f q x = 0 → K.d q r x = 0 →
    ∃ y : K.X p, f.f p y = 0 ∧ K.d p q y = x

private theorem boundaryLE_embeddingDownNat_zero' : ComplexShape.embeddingDownNat.BoundaryLE 0 :=
  ComplexShape.embeddingDownNat.boundaryLE (k' := 1) (by simp) (by
    intro i hi
    change -(i : ℤ) = 1 at hi
    omega)

private theorem not_boundaryLE_embeddingDownNat_succ' (n : ℕ) :
    ¬ ComplexShape.embeddingDownNat.BoundaryLE (n + 1) :=
  ComplexShape.embeddingDownNat.not_boundaryLE_prev (j := n) (by simp)

private theorem iso_hom_inv_apply {A B : AddCommGrpCat.{u}} (e : A ≅ B) (x : A) : e.inv (e.hom x) = x :=
  ConcreteCategory.congr_hom e.hom_inv_id x

private theorem iso_inv_hom_apply {A B : AddCommGrpCat.{u}} (e : A ≅ B) (x : B) : e.hom (e.inv x) = x :=
  ConcreteCategory.congr_hom e.inv_hom_id x

/-- The degree `n + 1` term of the good truncation is the degree `-(n + 1)` term. -/
noncomputable abbrev truncXIsoSucc (K : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℕ) :
    (K.truncLE' ComplexShape.embeddingDownNat).X (n + 1) ≅ K.X (-((n + 1 : ℕ) : ℤ)) :=
  K.truncLE'XIso ComplexShape.embeddingDownNat (i' := -((n + 1 : ℕ) : ℤ)) rfl
    (ComplexShape.embeddingDownNat.not_boundaryLE_prev (j := n) (by simp))

/-- The degree `0` term of the good truncation is the group of degree `0` cocycles. -/
noncomputable abbrev truncXIsoZero (K : CochainComplex AddCommGrpCat.{u} ℤ) :
    (K.truncLE' ComplexShape.embeddingDownNat).X 0 ≅ K.cycles 0 :=
  K.truncLE'XIsoCycles ComplexShape.embeddingDownNat (i' := 0) (by simp)
    (ComplexShape.embeddingDownNat.boundaryLE (k' := 1) (by simp) (by
      intro i hi
      change -(i : ℤ) = 1 at hi
      omega))

/-- The good truncation `T` in a positive degree is the original map in the opposite degree. -/
theorem truncLE'Map_f_succ_apply (n : ℕ)
    (x : (K.truncLE' ComplexShape.embeddingDownNat).X (n + 1)) :
    (truncLE'Map f ComplexShape.embeddingDownNat).f (n + 1) x =
      (truncXIsoSucc L n).inv (f.f _ ((truncXIsoSucc K n).hom x)) := by
  rw [truncLE'Map_f_eq f ComplexShape.embeddingDownNat (not_boundaryLE_embeddingDownNat_succ' n)
    (i' := -((n + 1 : ℕ) : ℤ)) rfl]
  rfl

/-- The good truncation `T` in degree `0` is the induced map on cocycles. -/
theorem truncLE'Map_f_zero_apply (x : (K.truncLE' ComplexShape.embeddingDownNat).X 0) :
    (truncLE'Map f ComplexShape.embeddingDownNat).f 0 x =
      (truncXIsoZero L).inv (cyclesMap f 0 ((truncXIsoZero K).hom x)) := by
  rw [truncLE'Map_f_eq_cyclesMap f ComplexShape.embeddingDownNat boundaryLE_embeddingDownNat_zero'
    (i' := 0) (by simp)]
  rfl

/-- If a cochain map is surjective in every negative degree, its good truncation is surjective
in every positive degree. -/
theorem truncLE'Map_f_succ_surjective
    (hf : ∀ n : ℕ, Function.Surjective (f.f (-((n + 1 : ℕ) : ℤ)))) (n : ℕ) :
    Function.Surjective ((truncLE'Map f ComplexShape.embeddingDownNat).f (n + 1)) := by
  intro y
  obtain ⟨x, hx⟩ := hf n ((truncXIsoSucc L n).hom y)
  refine ⟨(truncXIsoSucc K n).inv x, ?_⟩
  rw [truncLE'Map_f_succ_apply, iso_inv_hom_apply, hx, iso_hom_inv_apply]

/-- A split cochain map has a split good truncation, which is therefore surjective in every
degree. -/
theorem truncLE'Map_f_surjective_of_split (s : L ⟶ K) (hs : s ≫ f = 𝟙 L) (n : ℕ) :
    Function.Surjective ((truncLE'Map f ComplexShape.embeddingDownNat).f n) := by
  intro y
  refine ⟨(truncLE'Map s ComplexShape.embeddingDownNat).f n y, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, ← truncLE'Map_comp, hs,
    truncLE'Map_id]
  rfl

omit f in
theorem truncLE'_d_succ_succ_apply (n : ℕ)
    (x : (K.truncLE' ComplexShape.embeddingDownNat).X (n + 2)) :
    (K.truncLE' ComplexShape.embeddingDownNat).d (n + 2) (n + 1) x =
      (truncXIsoSucc K n).inv (K.d _ _ ((truncXIsoSucc K (n + 1)).hom x)) := by
  rw [K.truncLE'_d_eq ComplexShape.embeddingDownNat (by simp) (i' := -((n + 2 : ℕ) : ℤ))
    (j' := -((n + 1 : ℕ) : ℤ)) rfl rfl (not_boundaryLE_embeddingDownNat_succ' n)]
  rfl

omit f in
theorem truncLE'_d_one_zero_apply
    (x : (K.truncLE' ComplexShape.embeddingDownNat).X 1) :
    (K.truncLE' ComplexShape.embeddingDownNat).d 1 0 x =
      (truncXIsoZero K).inv (K.toCycles _ 0 ((truncXIsoSucc K 0).hom x)) := by
  rw [K.truncLE'_d_eq_toCycles ComplexShape.embeddingDownNat (by simp) (i' := -((0 + 1 : ℕ) : ℤ))
    (j' := 0) rfl (by simp) boundaryLE_embeddingDownNat_zero']
  rfl

omit f in
private theorem iCycles_injective (q : ℤ) : Function.Injective (K.iCycles q) :=
  (AddCommGrpCat.mono_iff_injective _).mp inferInstance

private theorem iso_hom_injective {A B : AddCommGrpCat.{u}} (e : A ≅ B) : Function.Injective e.hom :=
  fun x y h ↦ by rw [← iso_hom_inv_apply e x, h, iso_hom_inv_apply]

private theorem iso_inv_injective {A B : AddCommGrpCat.{u}} (e : A ≅ B) : Function.Injective e.inv :=
  iso_hom_injective e.symm

/-- **Good truncation preserves relative acyclicity.** If the kernel of a cochain map is acyclic
in nonpositive degrees, then the kernel of its good truncation is acyclic (in the normalized
sense, including degree `0`). -/
theorem chainRelAcyclic_truncLE'Map (hf : CochainRelAcyclicLE f) :
    ChainRelAcyclic (truncLE'Map f ComplexShape.embeddingDownNat) := by
  intro n c hc hd
  cases n with
  | zero =>
      set c'' := (truncXIsoZero K).hom c
      have hcyc : cyclesMap f 0 c'' = 0 := by
        apply iso_inv_injective (truncXIsoZero L)
        exact ((truncLE'Map_f_zero_apply f c).symm.trans hc).trans
          (truncXIsoZero L).inv.hom.map_zero.symm
      have hfx : f.f 0 (K.iCycles 0 c'') = 0 := by
        rw [← ConcreteCategory.comp_apply, ← cyclesMap_i, ConcreteCategory.comp_apply, hcyc,
          map_zero]
      have hdx : K.d 0 1 (K.iCycles 0 c'') = 0 := by
        rw [← ConcreteCategory.comp_apply, iCycles_d]; rfl
      obtain ⟨y, hy₁, hy₂⟩ := hf (-((0 + 1 : ℕ) : ℤ)) 0 1 (by simp) (by simp) le_rfl _ hfx hdx
      refine ⟨(truncXIsoSucc K 0).inv y, ?_, ?_⟩
      · rw [truncLE'Map_f_succ_apply, iso_inv_hom_apply, hy₁, map_zero]
      · rw [truncLE'_d_one_zero_apply, iso_inv_hom_apply]
        have : K.toCycles _ 0 y = c'' := by
          apply iCycles_injective
          rw [← ConcreteCategory.comp_apply, toCycles_i, hy₂]
        rw [this, iso_hom_inv_apply]
  | succ m =>
      set x := (truncXIsoSucc K m).hom c
      have hfx : f.f _ x = 0 := by
        apply iso_inv_injective (truncXIsoSucc L m)
        rw [← truncLE'Map_f_succ_apply, hc, map_zero]
      have hdx : K.d (-((m + 1 : ℕ) : ℤ)) (-((m : ℕ) : ℤ)) x = 0 := by
        cases m with
        | zero =>
            have h0 : K.toCycles _ 0 x = 0 := by
              apply iso_inv_injective (truncXIsoZero K)
              rw [← truncLE'_d_one_zero_apply, map_zero]
              exact hd
            have := congrArg (K.iCycles 0) h0
            rw [← ConcreteCategory.comp_apply, toCycles_i, map_zero] at this
            exact this
        | succ k =>
            apply iso_inv_injective (truncXIsoSucc K k)
            rw [← truncLE'_d_succ_succ_apply, map_zero]
            exact hd
      obtain ⟨y, hy₁, hy₂⟩ := hf (-((m + 1 + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ)) (-((m : ℕ) : ℤ))
        (by push_cast; ring) (by push_cast; ring) (by omega) _ hfx hdx
      refine ⟨(truncXIsoSucc K (m + 1)).inv y, ?_, ?_⟩
      · rw [truncLE'Map_f_succ_apply, iso_inv_hom_apply, hy₁, map_zero]
      · rw [truncLE'_d_succ_succ_apply, iso_inv_hom_apply, hy₂, iso_hom_inv_apply]

end Truncation

section Pullbacks

open HomologicalComplex

/-- Pullback squares of abelian groups are detected elementwise. -/
theorem addCommGrp_isPullback_iff {P X Y Z : AddCommGrpCat.{u}} (fst : P ⟶ X) (snd : P ⟶ Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback fst snd f g ↔ fst ≫ f = snd ≫ g ∧
      (∀ x y : P, fst x = fst y → snd x = snd y → x = y) ∧
      ∀ (x : X) (y : Y), f x = g y → ∃ p : P, fst p = x ∧ snd p = y := by
  constructor
  · intro h
    have h' := (Types.isPullback_iff _ _ _ _).1 (h.map (forget AddCommGrpCat.{u}))
    exact ⟨h.w, fun x y h₁ h₂ ↦ h'.2.1 x y ⟨h₁, h₂⟩, h'.2.2⟩
  · rintro ⟨w, h₁, h₂⟩
    refine IsPullback.of_map (forget AddCommGrpCat.{u}) w ?_
    refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y h ↦ h₁ x y h.1 h.2, h₂⟩
    rw [← Functor.map_comp, w, Functor.map_comp]

/-- A commutative square of complexes of abelian groups which is a pullback in every degree is a
pullback. -/
theorem isPullback_of_f {ι : Type*} {c : ComplexShape ι}
    {P X Y Z : HomologicalComplex AddCommGrpCat.{u} c} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (w : fst ≫ f = snd ≫ g) (h : ∀ i, IsPullback (fst.f i) (snd.f i) (f.f i) (g.f i)) :
    IsPullback fst snd f g :=
  ⟨⟨w⟩, ⟨isLimitOfEval _ _ fun i ↦
    (isLimitMapConePullbackConeEquiv (eval AddCommGrpCat.{u} c i) w).symm (h i).isLimit⟩⟩

/-- A pullback of complexes of abelian groups is a pullback in every degree. -/
theorem isPullback_f {ι : Type*} {c : ComplexShape ι}
    {P X Y Z : HomologicalComplex AddCommGrpCat.{u} c} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) (i : ι) :
    IsPullback (fst.f i) (snd.f i) (f.f i) (g.f i) :=
  h.map (eval AddCommGrpCat.{u} c i)

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ}

theorem truncXIsoSucc_inv_naturality (φ : K ⟶ L) (n : ℕ) :
    φ.f _ ≫ (truncXIsoSucc L n).inv =
      (truncXIsoSucc K n).inv ≫ (truncLE'Map φ ComplexShape.embeddingDownNat).f (n + 1) := by
  ext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, truncLE'Map_f_succ_apply,
    iso_inv_hom_apply]

private theorem comm_apply' {L K : CochainComplex AddCommGrpCat.{u} ℤ} (a : L ⟶ K) (i j : ℤ)
    (x : L.X i) : a.f j (L.d i j x) = K.d i j (a.f i x) := by
  have := ConcreteCategory.congr_hom (a.comm i j) x
  simp only [ConcreteCategory.comp_apply] at this
  exact this.symm

private theorem iCycles_injective' (K : CochainComplex AddCommGrpCat.{u} ℤ) (q : ℤ) :
    Function.Injective (K.iCycles q) :=
  (AddCommGrpCat.mono_iff_injective _).mp inferInstance

/-- **The good truncation preserves pullbacks.** In positive degrees the truncated square is the
original square in the opposite degree; in degree `0` it is the square of cocycles, which is a
pullback because taking cocycles is a kernel. -/
theorem isPullback_truncLE' {P X Y Z : CochainComplex AddCommGrpCat.{u} ℤ} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) :
    IsPullback (truncLE'Map fst ComplexShape.embeddingDownNat)
      (truncLE'Map snd ComplexShape.embeddingDownNat) (truncLE'Map f ComplexShape.embeddingDownNat)
      (truncLE'Map g ComplexShape.embeddingDownNat) := by
  refine isPullback_of_f (by rw [← truncLE'Map_comp, h.w, truncLE'Map_comp]) fun n ↦ ?_
  cases n with
  | succ n =>
      exact (isPullback_f h _).of_iso (truncXIsoSucc P n).symm (truncXIsoSucc X n).symm
        (truncXIsoSucc Y n).symm (truncXIsoSucc Z n).symm (truncXIsoSucc_inv_naturality fst n)
        (truncXIsoSucc_inv_naturality snd n) (truncXIsoSucc_inv_naturality f n)
        (truncXIsoSucc_inv_naturality g n)
  | zero =>
      let h0 := isPullback_f h 0
      let h1 := isPullback_f h 1
      have w : cyclesMap fst 0 ≫ cyclesMap f 0 = cyclesMap snd 0 ≫ cyclesMap g 0 := by
        rw [← cyclesMap_comp, h.w, cyclesMap_comp]
      have hc : IsPullback (cyclesMap fst 0) (cyclesMap snd 0)
          (cyclesMap f 0) (cyclesMap g 0) := by
        refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ w) ?_)
        intro s
        have hs : (s.fst ≫ X.iCycles 0) ≫ f.f 0 = (s.snd ≫ Y.iCycles 0) ≫ g.f 0 := by
          simpa only [Category.assoc, ← cyclesMap_i] using
            congrArg (· ≫ Z.iCycles 0) s.condition
        let a := h0.lift _ _ hs
        have ha : a ≫ fst.f 0 = s.fst ≫ X.iCycles 0 := h0.lift_fst _ _ _
        have hb : a ≫ snd.f 0 = s.snd ≫ Y.iCycles 0 := h0.lift_snd _ _ _
        have hd : a ≫ P.d 0 1 = 0 := by
          apply h1.hom_ext
          · rw [Category.assoc, ← fst.comm 0 1, ← Category.assoc, ha, Category.assoc,
              iCycles_d, comp_zero, zero_comp]
          · rw [Category.assoc, ← snd.comm 0 1, ← Category.assoc, hb, Category.assoc,
              iCycles_d, comp_zero, zero_comp]
        let l := P.liftCycles a 1 (by simp) hd
        have hl : l ≫ P.iCycles 0 = a := P.liftCycles_i _ _ _ _
        refine ⟨l, ?_, ?_, ?_⟩
        · change l ≫ cyclesMap fst 0 = s.fst
          apply (cancel_mono (X.iCycles 0)).1
          rw [Category.assoc, cyclesMap_i, ← Category.assoc, hl, ha]
        · change l ≫ cyclesMap snd 0 = s.snd
          apply (cancel_mono (Y.iCycles 0)).1
          rw [Category.assoc, cyclesMap_i, ← Category.assoc, hl, hb]
        · intro m hm hn
          change m ≫ cyclesMap fst 0 = s.fst at hm
          change m ≫ cyclesMap snd 0 = s.snd at hn
          apply (cancel_mono (P.iCycles 0)).1
          rw [hl]
          apply h0.hom_ext
          · rw [Category.assoc, ← cyclesMap_i, ← Category.assoc, hm, ha]
          · rw [Category.assoc, ← cyclesMap_i, ← Category.assoc, hn, hb]
      have hnat {A B : CochainComplex AddCommGrpCat.{u} ℤ} (φ : A ⟶ B) :
          cyclesMap φ 0 ≫ (truncXIsoZero B).inv =
            (truncXIsoZero A).inv ≫ (truncLE'Map φ ComplexShape.embeddingDownNat).f 0 := by
        ext x
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, truncLE'Map_f_zero_apply,
          iso_inv_hom_apply]
      exact hc.of_iso (truncXIsoZero P).symm (truncXIsoZero X).symm
        (truncXIsoZero Y).symm (truncXIsoZero Z).symm
        (hnat fst) (hnat snd) (hnat f) (hnat g)

end Pullbacks

section DoldKan

open HomologicalComplex AlgebraicTopology CategoryTheory.Abelian.DoldKan

variable {C D C' D' : ChainComplex AddCommGrpCat.{u} ℕ}

private theorem hom_inv_f_apply (α : C' ≅ C) (n : ℕ) (x : C'.X n) : α.inv.f n (α.hom.f n x) = x := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, α.hom_inv_id]; rfl

private theorem inv_hom_f_apply (α : C' ≅ C) (n : ℕ) (x : C.X n) : α.hom.f n (α.inv.f n x) = x := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, α.inv_hom_id]; rfl

private theorem hom_f_injective (α : C' ≅ C) (n : ℕ) : Function.Injective (α.hom.f n) :=
  fun x y h ↦ by rw [← hom_inv_f_apply α n x, h, hom_inv_f_apply]

/-- Surjectivity in a degree transfers along an isomorphism of arrows. -/
theorem surjective_f_of_arrow_iso {g : C ⟶ D} {g' : C' ⟶ D'} (α : C' ≅ C) (β : D' ≅ D)
    (w : g' ≫ β.hom = α.hom ≫ g) (n : ℕ) (hg : Function.Surjective (g.f n)) :
    Function.Surjective (g'.f n) := by
  intro y
  obtain ⟨x, hx⟩ := hg (β.hom.f n y)
  refine ⟨α.inv.f n x, hom_f_injective β n ?_⟩
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, w, HomologicalComplex.comp_f,
    ConcreteCategory.comp_apply, inv_hom_f_apply, hx]

/-- Relative acyclicity transfers along an isomorphism of arrows. -/
theorem chainRelAcyclic_of_arrow_iso {g : C ⟶ D} {g' : C' ⟶ D'} (α : C' ≅ C) (β : D' ≅ D)
    (w : g' ≫ β.hom = α.hom ≫ g) (hg : ChainRelAcyclic g) : ChainRelAcyclic g' := by
  have hw (n : ℕ) (x : C'.X n) : β.hom.f n (g'.f n x) = g.f n (α.hom.f n x) := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, w, HomologicalComplex.comp_f,
      ConcreteCategory.comp_apply]
  have hd (i j : ℕ) (x : C'.X i) : α.hom.f j (C'.d i j x) = C.d i j (α.hom.f i x) := by
    rw [← ConcreteCategory.comp_apply, ← α.hom.comm, ConcreteCategory.comp_apply]
  intro n c hc hdc
  obtain ⟨z, hz₁, hz₂⟩ := hg n (α.hom.f n c) (by rw [← hw, hc, map_zero])
    (by rw [← hd, hdc, map_zero])
  refine ⟨α.inv.f (n + 1) z, hom_f_injective β _ ?_, hom_f_injective α _ ?_⟩
  · rw [hw, inv_hom_f_apply, hz₁, map_zero]
  · rw [hd, inv_hom_f_apply, hz₂]

/-- The Dold–Kan counit `N(Γ C) ≅ C`, with `N` the stock normalized Moore complex. -/
noncomputable def doldKanCounit (C : ChainComplex AddCommGrpCat.{u} ℕ) :
    (normalizedMooreComplex AddCommGrpCat.{u}).obj (Γ.obj C) ≅ C :=
  equivalence.counitIso.app C

theorem doldKanCounit_naturality (g : C ⟶ D) :
    (normalizedMooreComplex AddCommGrpCat.{u}).map (Γ.map g) ≫ (doldKanCounit D).hom =
      (doldKanCounit C).hom ≫ g :=
  equivalence.counit.naturality g

open SSet.modelCategoryQuillen in
/-- **Fibrations from Dold–Kan.** If a map of `ℕ`-graded chain complexes of abelian groups is
surjective in every positive degree, the underlying simplicial map of `Γ` of it is a Kan
fibration. -/
theorem fibration_Γ_map (g : C ⟶ D) (hg : ∀ n, Function.Surjective (g.f (n + 1))) :
    Fibration (Functor.whiskerRight (Γ.map g) (forget AddCommGrpCat.{u})) :=
  fibration_of_surjective_normalizedMooreComplex_map _ fun n ↦
    surjective_f_of_arrow_iso _ _ (doldKanCounit_naturality g) _ (hg n)

open SSet.modelCategoryQuillen in
/-- **Trivial fibrations from Dold–Kan.** If a map of `ℕ`-graded chain complexes of abelian groups
is surjective in every degree and has acyclic kernel, the underlying simplicial map of `Γ` of it has
the right lifting property with respect to every boundary inclusion. -/
theorem rlp_boundary_Γ_map (g : C ⟶ D) (hg : ∀ n, Function.Surjective (g.f n))
    (hE : ChainRelAcyclic g) :
    I.rlp (Functor.whiskerRight (Γ.map g) (forget AddCommGrpCat.{u})) :=
  rlp_boundary_of_normalizedMooreComplex _
    (fun n ↦ surjective_f_of_arrow_iso _ _ (doldKanCounit_naturality g) _ (hg n))
    (chainRelAcyclic_of_arrow_iso _ _ (doldKanCounit_naturality g) hE)

end DoldKan

section PathObject

open HomologicalComplex

variable {L M K : CochainComplex AddCommGrpCat.{u} ℤ}

private theorem XIsoOfEq_hom_d_apply (K : CochainComplex AddCommGrpCat.{u} ℤ) {p₂ p₃ : ℤ} (h : p₂ = p₃)
    (p₁ : ℤ) (x : K.X p₁) : (K.XIsoOfEq h).hom (K.d p₁ p₂ x) = K.d p₁ p₃ x := by
  subst h; rfl

private theorem d_XIsoOfEq_hom_apply (K : CochainComplex AddCommGrpCat.{u} ℤ) {p₁ p₂ : ℤ} (h : p₁ = p₂)
    (p₃ : ℤ) (x : K.X p₁) : K.d p₂ p₃ ((K.XIsoOfEq h).hom x) = K.d p₁ p₃ x := by
  subst h; rfl

private theorem XIsoOfEq_hom_hom_apply (K : CochainComplex AddCommGrpCat.{u} ℤ) {p₁ p₂ p₃ : ℤ}
    (h₁ : p₁ = p₂) (h₂ : p₂ = p₃) (x : K.X p₁) :
    (K.XIsoOfEq h₂).hom ((K.XIsoOfEq h₁).hom x) = (K.XIsoOfEq (h₁.trans h₂)).hom x := by
  subst h₁ h₂; rfl


private theorem d_d_apply (K : CochainComplex AddCommGrpCat.{u} ℤ) (i j k : ℤ) (x : K.X i) :
    K.d j k (K.d i j x) = 0 := by
  rw [← ConcreteCategory.comp_apply, K.d_comp_d]; rfl

variable (a : L ⟶ K) (b : M ⟶ K)

/-- The differential of the mapping fiber `F(a - b)`:
`(x, y, h) ↦ (dx, dy, a x - b y - dh)`. -/
def fiberDHom (i j : ℤ) (hij : i + 1 = j) :
    (L.X i × M.X i × K.X (i - 1)) →+ (L.X j × M.X j × K.X (j - 1)) where
  toFun v := (L.d i j v.1, M.d i j v.2.1,
    (K.XIsoOfEq (show i = j - 1 by omega)).hom (a.f i v.1 - b.f i v.2.1) - K.d (i - 1) (j - 1) v.2.2)
  map_zero' := by simp
  map_add' v w := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub]
    abel

/-- **The mapping fiber `F(a - b)` of two cochain maps with common target.** In degree `q` it is
`L^q × M^q × K^{q-1}` with differential `(x, y, h) ↦ (dx, dy, a x - b y - dh)`. For `a = b = 𝟙`
this is the path object `Q(K)` of Hub #4097. -/
def fiberComplex : CochainComplex AddCommGrpCat.{u} ℤ where
  X q := AddCommGrpCat.of (L.X q × M.X q × K.X (q - 1))
  d i j := if hij : i + 1 = j then AddCommGrpCat.ofHom (fiberDHom a b i j hij) else 0
  shape i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    exact dite_eq_right hij
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk
    rw [dite_eq_left hij, dite_eq_left hjk]
    refine AddCommGrpCat.ext fun v ↦ ?_
    obtain ⟨x, y, h⟩ := v
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact d_d_apply L i j k x
    · exact d_d_apply M i j k y
    · change (K.XIsoOfEq _).hom (a.f j (L.d i j x) - b.f j (M.d i j y)) -
        K.d (j - 1) (k - 1) ((K.XIsoOfEq _).hom (a.f i x - b.f i y) - K.d (i - 1) (j - 1) h) = 0
      simp only [map_sub, comm_apply', XIsoOfEq_hom_d_apply, d_XIsoOfEq_hom_apply, d_d_apply,
        sub_zero]
      exact sub_self _

@[simp]
theorem fiberComplex_d (i j : ℤ) (hij : i + 1 = j) :
    (fiberComplex a b).d i j = AddCommGrpCat.ofHom (fiberDHom a b i j hij) :=
  dite_eq_left hij

theorem fiberComplex_d_apply (i j : ℤ) (hij : i + 1 = j) (v : L.X i × M.X i × K.X (i - 1)) :
    (fiberComplex a b).d i j v = fiberDHom a b i j hij v := by
  rw [fiberComplex_d a b i j hij]
  rfl

/-- The path coordinate of the differential of `F(a - b)`: `a x - b y - dh`. -/
theorem fiberComplex_d_apply_snd_snd (i j : ℤ) (hij : i + 1 = j)
    (v : L.X i × M.X i × K.X (i - 1)) :
    ((fiberComplex a b).d i j v).2.2 =
      (K.XIsoOfEq (show i = j - 1 by omega)).hom (a.f i v.1 - b.f i v.2.1) -
        K.d (i - 1) (j - 1) v.2.2 := by
  rw [fiberComplex_d_apply a b i j hij]
  rfl

/-- The product complex `L × M`, the target of the endpoint map. -/
def prodComplex (L M : CochainComplex AddCommGrpCat.{u} ℤ) : CochainComplex AddCommGrpCat.{u} ℤ where
  X q := AddCommGrpCat.of (L.X q × M.X q)
  d i j := AddCommGrpCat.ofHom ((L.d i j).hom.prodMap (M.d i j).hom)
  shape i j hij := by
    refine AddCommGrpCat.ext fun v ↦ Prod.ext ?_ ?_
    · change L.d i j v.1 = 0
      rw [L.shape i j hij]; rfl
    · change M.d i j v.2 = 0
      rw [M.shape i j hij]; rfl
  d_comp_d' i j k _ _ := by
    refine AddCommGrpCat.ext fun v ↦ Prod.ext ?_ ?_
    · exact d_d_apply L i j k v.1
    · exact d_d_apply M i j k v.2

/-- The endpoint map `F(a - b) ⟶ L × M`, `(x, y, h) ↦ (x, y)`. -/
def fiberEndpoints : fiberComplex a b ⟶ prodComplex L M where
  f q := AddCommGrpCat.ofHom ((AddMonoidHom.fst _ _).prod
    ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)))
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun v ↦ ?_
    obtain ⟨x, y, h⟩ := v
    change (L.d i j x, M.d i j y) =
      (((fiberComplex a b).d i j (x, y, h)).1, ((fiberComplex a b).d i j (x, y, h)).2.1)
    rw [fiberComplex_d_apply a b i j hij]
    rfl

/-- The first projection `F(a - b) ⟶ L`. -/
def fiberFst : fiberComplex a b ⟶ L where
  f q := AddCommGrpCat.ofHom (AddMonoidHom.fst _ _)
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun v ↦ ?_
    obtain ⟨x, y, h⟩ := v
    change L.d i j x = ((fiberComplex a b).d i j (x, y, h)).1
    rw [fiberComplex_d_apply a b i j hij]
    rfl

/-- The second projection `F(a - b) ⟶ M`. -/
def fiberSnd : fiberComplex a b ⟶ M where
  f q := AddCommGrpCat.ofHom ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun v ↦ ?_
    obtain ⟨x, y, h⟩ := v
    change M.d i j y = ((fiberComplex a b).d i j (x, y, h)).2.1
    rw [fiberComplex_d_apply a b i j hij]
    rfl

theorem fiberEndpoints_f_surjective (q : ℤ) : Function.Surjective ((fiberEndpoints a b).f q) :=
  fun v ↦ ⟨(v.1, v.2, 0), rfl⟩

variable (K) in
/-- The two-ended path object `Q(K) = F(𝟙 - 𝟙)`: `Q(K)^q = K^q × K^q × K^{q-1}` with
`d(x₀, x₁, h) = (dx₀, dx₁, x₀ - x₁ - dh)`. -/
abbrev pathComplex : CochainComplex AddCommGrpCat.{u} ℤ := fiberComplex (𝟙 K) (𝟙 K)

variable (K) in
/-- The diagonal `K ⟶ Q(K)`, `x ↦ (x, x, 0)`. -/
def pathDiagonal : K ⟶ pathComplex K where
  f q := AddCommGrpCat.ofHom ((AddMonoidHom.id _).prod ((AddMonoidHom.id _).prod 0))
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun x ↦ ?_
    change (fiberComplex (𝟙 K) (𝟙 K)).d i j (x, x, 0) =
      ((K.d i j x, K.d i j x, 0) : K.X j × K.X j × K.X (j - 1))
    rw [fiberComplex_d_apply _ _ i j hij]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (K.XIsoOfEq _).hom (x - x) - K.d (i - 1) (j - 1) 0 = 0
    rw [sub_self, map_zero, map_zero, sub_zero]

variable (K) in
/-- The first endpoint `Q(K) ⟶ K`, `(x₀, x₁, h) ↦ x₀`. -/
abbrev pathFirst : pathComplex K ⟶ K := fiberFst (𝟙 K) (𝟙 K)

variable (K) in
/-- The second endpoint `Q(K) ⟶ K`, `(x₀, x₁, h) ↦ x₁`. -/
abbrev pathSecond : pathComplex K ⟶ K := fiberSnd (𝟙 K) (𝟙 K)

variable (K) in
/-- The two endpoints `Q(K) ⟶ K × K`. -/
abbrev pathEndpoints : pathComplex K ⟶ prodComplex K K := fiberEndpoints (𝟙 K) (𝟙 K)

variable (K) in
@[simp]
theorem pathDiagonal_pathFirst : pathDiagonal K ≫ pathFirst K = 𝟙 K := by
  ext q : 1
  exact AddCommGrpCat.ext fun _ ↦ rfl

variable (K) in
@[simp]
theorem pathDiagonal_pathSecond : pathDiagonal K ≫ pathSecond K = 𝟙 K := by
  ext q : 1
  exact AddCommGrpCat.ext fun _ ↦ rfl

variable (K) in
/-- The kernel of the first endpoint is acyclic in every degree: a cocycle `(0, x₁, h)` is the
coboundary of `(0, -h, 0)`. -/
theorem cochainRelAcyclicLE_pathFirst : CochainRelAcyclicLE (pathFirst K) := by
  intro p q r hpq hqr _ v hv hdv
  obtain ⟨x₀, x₁, h⟩ := v
  change x₀ = 0 at hv
  subst hv
  rw [fiberComplex_d_apply _ _ q r hqr] at hdv
  have h₃ := congrArg (fun w ↦ w.2.2) hdv
  simp only [fiberDHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h₃
  change (K.XIsoOfEq _).hom (0 - x₁) - K.d (q - 1) (r - 1) h = 0 at h₃
  have hx₁ : x₁ = -K.d (q - 1) q h := by
    have e : (K.XIsoOfEq (show q = r - 1 by omega)).hom (-x₁) =
        (K.XIsoOfEq (show q = r - 1 by omega)).hom (K.d (q - 1) q h) := by
      rw [XIsoOfEq_hom_d_apply, ← sub_eq_zero, ← h₃, zero_sub]
    have := iso_hom_injective _ e
    rw [← this, neg_neg]
  refine ⟨(0, -(K.XIsoOfEq (show q - 1 = p by omega)).hom h, 0), rfl, ?_⟩
  rw [fiberComplex_d_apply _ _ p q hpq]
  simp only [fiberDHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zero, map_neg]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change -K.d p q _ = x₁
    rw [d_XIsoOfEq_hom_apply, hx₁]
  · change (K.XIsoOfEq _).hom (0 - -(K.XIsoOfEq _).hom h) - 0 = h
    rw [zero_sub, neg_neg, sub_zero, XIsoOfEq_hom_hom_apply]
    rfl


/-- The first projection `L × M ⟶ L`. -/
def prodFst (L M : CochainComplex AddCommGrpCat.{u} ℤ) : prodComplex L M ⟶ L where
  f q := AddCommGrpCat.ofHom (AddMonoidHom.fst _ _)

/-- The second projection `L × M ⟶ M`. -/
def prodSnd (L M : CochainComplex AddCommGrpCat.{u} ℤ) : prodComplex L M ⟶ M where
  f q := AddCommGrpCat.ofHom (AddMonoidHom.snd _ _)

/-- The map `N ⟶ L × M` with components `a` and `b`. -/
def prodComplexLift {N : CochainComplex AddCommGrpCat.{u} ℤ} (a : N ⟶ L) (b : N ⟶ M) :
    N ⟶ prodComplex L M where
  f q := AddCommGrpCat.ofHom ((a.f q).hom.prod (b.f q).hom)
  comm' i j _ := by
    refine AddCommGrpCat.ext fun x ↦ Prod.ext ?_ ?_
    · exact (comm_apply' a i j x).symm
    · exact (comm_apply' b i j x).symm

/-- The product `a × b : L × M ⟶ L' × M'` of two cochain maps. -/
def prodComplexMap {L' M' : CochainComplex AddCommGrpCat.{u} ℤ} (a : L ⟶ L') (b : M ⟶ M') :
    prodComplex L M ⟶ prodComplex L' M' where
  f q := AddCommGrpCat.ofHom ((a.f q).hom.prodMap (b.f q).hom)
  comm' i j _ := by
    refine AddCommGrpCat.ext fun x ↦ Prod.ext ?_ ?_
    · exact (comm_apply' a i j x.1).symm
    · exact (comm_apply' b i j x.2).symm

@[simp]
theorem fiberEndpoints_prodFst : fiberEndpoints a b ≫ prodFst L M = fiberFst a b := rfl

@[simp]
theorem fiberEndpoints_prodSnd : fiberEndpoints a b ≫ prodSnd L M = fiberSnd a b := rfl

theorem fiberFst_f_surjective (q : ℤ) : Function.Surjective ((fiberFst a b).f q) :=
  fun x ↦ ⟨(x, 0, 0), rfl⟩

/-- The map `F(a - b) ⟶ Q(K)`, `(x, y, h) ↦ (a x, b y, h)`: the mapping fiber is the pullback of
the path object along `a × b` (`isPullback_fiberComplex`), and `h` is its path coordinate. -/
def fiberToPath : fiberComplex a b ⟶ pathComplex K where
  f q := AddCommGrpCat.ofHom ((a.f q).hom.prodMap ((b.f q).hom.prodMap (AddMonoidHom.id _)))
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    refine AddCommGrpCat.ext fun v ↦ ?_
    obtain ⟨x, y, h⟩ := v
    change (fiberComplex (𝟙 K) (𝟙 K)).d i j (a.f i x, b.f i y, h) =
      ((a.f j) ((fiberComplex a b).d i j (x, y, h)).1,
        (b.f j) ((fiberComplex a b).d i j (x, y, h)).2.1, ((fiberComplex a b).d i j (x, y, h)).2.2)
    rw [fiberComplex_d_apply _ _ i j hij, fiberComplex_d_apply _ _ i j hij]
    refine Prod.ext (comm_apply' a i j x).symm (Prod.ext (comm_apply' b i j y).symm rfl)

@[simp]
theorem fiberToPath_f_apply (q : ℤ) (v : L.X q × M.X q × K.X (q - 1)) :
    (fiberToPath a b).f q v = (a.f q v.1, b.f q v.2.1, v.2.2) := rfl

/-- **The mapping fiber is the pullback of the path object.** The square
`F(a - b) ⟶ Q(K)`, `F(a - b) ⟶ L × M`, `Q(K) ⟶ K × K`, `L × M ⟶ K × K` (endpoints and `a × b`) is
a pullback of cochain complexes. -/
theorem isPullback_fiberComplex :
    IsPullback (fiberToPath a b) (fiberEndpoints a b) (pathEndpoints K) (prodComplexMap a b) := by
  refine isPullback_of_f (by ext; rfl) fun q ↦
    (addCommGrp_isPullback_iff _ _ _ _).2 ⟨by ext v; rfl, ?_, ?_⟩
  · rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ h₁ h₂
    have e₁ := congrArg (fun w ↦ w.2.2) h₁
    have e₂ := congrArg Prod.fst h₂
    have e₃ := congrArg Prod.snd h₂
    simp only at e₁ e₂ e₃
    change h = h' at e₁
    change x = x' at e₂
    change y = y' at e₃
    rw [e₁, e₂, e₃]
  · rintro ⟨k₀, k₁, h⟩ ⟨x, y⟩ hxy
    have e₀ := congrArg Prod.fst hxy
    have e₁ := congrArg Prod.snd hxy
    change k₀ = a.f q x at e₀
    change k₁ = b.f q y at e₁
    exact ⟨(x, y, h), by rw [e₀, e₁]; rfl, rfl⟩

/-- Every element of a zero object of `AddCommGrpCat` vanishes. -/
theorem addCommGrp_eq_zero_of_isZero {Z : AddCommGrpCat.{u}} (hZ : IsZero Z) (z : Z) : z = 0 := by
  simpa using ConcreteCategory.congr_hom (hZ.eq_of_src (𝟙 Z) 0) z

open ZeroObject in
/-- **The homotopy fiber over the zero vertex.** For `a : L ⟶ K`, the mapping fiber `F(a - 0)`
against the zero complex is the pullback of the two endpoints `Q(K) ⟶ K × K` along
`(a, 0) : L ⟶ K × K`, with the first projection `F(a - 0) ⟶ L`. -/
theorem isPullback_fiberComplex_zero (a : L ⟶ K) :
    IsPullback (fiberToPath a (0 : HomologicalComplex.zero ⟶ K)) (fiberFst a 0) (pathEndpoints K)
      (prodComplexLift a 0) := by
  refine isPullback_of_f (by ext; rfl) fun q ↦
    (addCommGrp_isPullback_iff _ _ _ _).2 ⟨by ext v; rfl, ?_, ?_⟩
  · rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ h₁ h₂
    have e₁ := congrArg (fun w ↦ w.2.2) h₁
    change h = h' at e₁
    change x = x' at h₂
    rw [e₁, h₂, addCommGrp_eq_zero_of_isZero (isZero_zero _) y,
      addCommGrp_eq_zero_of_isZero (isZero_zero _) y']
  · rintro ⟨k₀, k₁, h⟩ x hx
    have e₀ := congrArg Prod.fst hx
    have e₁ := congrArg Prod.snd hx
    change k₀ = a.f q x at e₀
    change k₁ = 0 at e₁
    refine ⟨(x, 0, h), ?_, rfl⟩
    rw [e₀, e₁]
    exact Prod.ext rfl (Prod.ext ((0 : HomologicalComplex.zero ⟶ K).f q).hom.map_zero rfl)

end PathObject

section DoldKanPathObject

open HomologicalComplex CategoryTheory.Abelian.DoldKan SSet.modelCategoryQuillen

variable {L M K : CochainComplex AddCommGrpCat.{u} ℤ}

/-- The simplicial abelian group `Γ(T K)` of a cochain complex `K`: good nonpositive truncation
`T = embeddingDownNat.truncLE'Functor` followed by the Dold–Kan functor `Γ`. -/
noncomputable abbrev doldKanObj (K : CochainComplex AddCommGrpCat.{u} ℤ) :
    SimplicialObject AddCommGrpCat.{u} :=
  Γ.obj ((ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}).obj K)

/-- The simplicial map `Γ(T f)`. -/
noncomputable abbrev doldKanMap {K L : CochainComplex AddCommGrpCat.{u} ℤ} (f : K ⟶ L) :
    doldKanObj K ⟶ doldKanObj L :=
  Γ.map ((ComplexShape.embeddingDownNat.truncLE'Functor AddCommGrpCat.{u}).map f)

/-- **The endpoint map of the mapping fiber is a Kan fibration.** For cochain maps
`a : L ⟶ K`, `b : M ⟶ K`, the underlying simplicial map of
`Γ T F(a - b) ⟶ Γ T (L × M)` is a Kan fibration. No surjectivity on vertices is needed (the
degree-`0` cocycles of `F(a - b)` need not surject onto those of `L × M`). -/
theorem fibration_doldKanMap_fiberEndpoints (a : L ⟶ K) (b : M ⟶ K) :
    Fibration (Functor.whiskerRight (doldKanMap (fiberEndpoints a b)) (forget AddCommGrpCat.{u})) :=
  fibration_Γ_map _ (truncLE'Map_f_succ_surjective _ fun _ ↦ fiberEndpoints_f_surjective a b _)

variable (K) in
/-- **The two endpoints of the path object form a Kan fibration** `Γ T Q(K) ⟶ Γ T (K × K)`. -/
theorem fibration_doldKanMap_pathEndpoints :
    Fibration (Functor.whiskerRight (doldKanMap (pathEndpoints K)) (forget AddCommGrpCat.{u})) :=
  fibration_doldKanMap_fiberEndpoints (𝟙 K) (𝟙 K)

variable (K) in
/-- **The first endpoint of the path object is a trivial Kan fibration.** The underlying
simplicial map of `Γ T Q(K) ⟶ Γ T K`, `(x₀, x₁, h) ↦ x₀`, has the right lifting property with
respect to every boundary inclusion `∂Δ[n] ⟶ Δ[n]`. -/
theorem rlp_boundary_doldKanMap_pathFirst :
    I.rlp (Functor.whiskerRight (doldKanMap (pathFirst K)) (forget AddCommGrpCat.{u})) :=
  rlp_boundary_Γ_map _
    (truncLE'Map_f_surjective_of_split _ (pathDiagonal K) (pathDiagonal_pathFirst K))
    (chainRelAcyclic_truncLE'Map _ (cochainRelAcyclicLE_pathFirst K))

variable (K) in
/-- The diagonal `Γ T K ⟶ Γ T Q(K)` is a section of the first endpoint. -/
theorem doldKanMap_pathDiagonal_pathFirst :
    doldKanMap (pathDiagonal K) ≫ doldKanMap (pathFirst K) = 𝟙 (doldKanObj K) := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, pathDiagonal_pathFirst,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

variable (K) in
/-- The first endpoint `Γ T Q(K) ⟶ Γ T K` is a Kan fibration: it lifts against all monomorphisms,
in particular against the horn inclusions. -/
theorem fibration_doldKanMap_pathFirst :
    Fibration (Functor.whiskerRight (doldKanMap (pathFirst K)) (forget AddCommGrpCat.{u})) := by
  rw [fibration_iff]
  exact MorphismProperty.antitone_rlp J_le_monomorphisms _ (SSet.rlp_monomorphisms.symm ▸
    rlp_boundary_doldKanMap_pathFirst K)

variable (K) in
/-- **The diagonal of the path object is a geometric weak equivalence.** The first endpoint is a
Kan fibration lifting against all monomorphisms, hence a geometric weak equivalence, and the
diagonal is a section of it, so two-out-of-three applies. (Following a review probe for
Hub #4097.) -/
theorem simplicialGeometricWeakEquivalences_doldKanMap_pathDiagonal :
    simplicialGeometricWeakEquivalences
      (Functor.whiskerRight (doldKanMap (pathDiagonal K)) (forget AddCommGrpCat.{u})) := by
  have : MorphismProperty.HasTwoOutOfThreeProperty simplicialGeometricWeakEquivalences.{u} := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have := fibration_doldKanMap_pathFirst K
  have hw : simplicialGeometricWeakEquivalences
      (Functor.whiskerRight (doldKanMap (pathFirst K)) (forget AddCommGrpCat.{u})) :=
    (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1
      (SSet.rlp_monomorphisms.symm ▸ rlp_boundary_doldKanMap_pathFirst K)
  refine MorphismProperty.of_postcomp _ _ _ hw ?_
  rw [← Functor.whiskerRight_comp, doldKanMap_pathDiagonal_pathFirst, Functor.whiskerRight_id']
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms,
    MorphismProperty.inverseImage_iff, CategoryTheory.Functor.map_id]
  exact MorphismProperty.isomorphisms.infer_property _


/-- **`Γ T` preserves pullbacks.** A pullback square of cochain complexes of abelian groups is sent
by good truncation, the Dold–Kan functor and the forgetful functor to a pullback square of
simplicial sets. -/
theorem isPullback_doldKanMap {P X Y Z : CochainComplex AddCommGrpCat.{u} ℤ} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) :
    IsPullback (Functor.whiskerRight (doldKanMap fst) (forget AddCommGrpCat.{u}))
      (Functor.whiskerRight (doldKanMap snd) (forget AddCommGrpCat.{u}))
      (Functor.whiskerRight (doldKanMap f) (forget AddCommGrpCat.{u}))
      (Functor.whiskerRight (doldKanMap g) (forget AddCommGrpCat.{u})) :=
  ((isPullback_truncLE' h).map (equivalence (A := AddCommGrpCat.{u})).inverse).map
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (forget AddCommGrpCat.{u}))

/-- **The homotopy pullback via the path object.** For cochain maps `a : L ⟶ K`, `b : M ⟶ K`,
`Γ T F(a - b)` is the pullback of the endpoint fibration `Γ T Q(K) ⟶ Γ T (K × K)` along
`Γ T (a × b)`, over the original factors through `Γ T (L × M)`. -/
theorem isPullback_doldKanMap_fiberComplex (a : L ⟶ K) (b : M ⟶ K) :
    IsPullback (Functor.whiskerRight (doldKanMap (fiberToPath a b)) (forget AddCommGrpCat.{u}))
      (Functor.whiskerRight (doldKanMap (fiberEndpoints a b)) (forget AddCommGrpCat.{u}))
      (Functor.whiskerRight (doldKanMap (pathEndpoints K)) (forget AddCommGrpCat.{u}))
      (Functor.whiskerRight (doldKanMap (prodComplexMap a b)) (forget AddCommGrpCat.{u})) :=
  isPullback_doldKanMap (isPullback_fiberComplex a b)

open ZeroObject in
/-- **The homotopy fiber of `Γ T a` over the zero vertex.** `Γ T F(a - 0)` is the pullback of the
endpoint fibration `Γ T Q(K) ⟶ Γ T (K × K)` along `Γ T (a, 0) : Γ T L ⟶ Γ T (K × K)`, with the
first projection to `Γ T L`. -/
theorem isPullback_doldKanMap_fiberComplex_zero (a : L ⟶ K) :
    IsPullback (Functor.whiskerRight (doldKanMap (fiberToPath a (0 : HomologicalComplex.zero ⟶ K)))
        (forget AddCommGrpCat.{u}))
      (Functor.whiskerRight (doldKanMap (fiberFst a (0 : HomologicalComplex.zero ⟶ K)))
        (forget AddCommGrpCat.{u}))
      (Functor.whiskerRight (doldKanMap (pathEndpoints K)) (forget AddCommGrpCat.{u}))
      (Functor.whiskerRight (doldKanMap (prodComplexLift a 0)) (forget AddCommGrpCat.{u})) :=
  isPullback_doldKanMap (isPullback_fiberComplex_zero a)

/-- The first projection `Γ T F(a - b) ⟶ Γ T L` is a Kan fibration. -/
theorem fibration_doldKanMap_fiberFst (a : L ⟶ K) (b : M ⟶ K) :
    Fibration (Functor.whiskerRight (doldKanMap (fiberFst a b)) (forget AddCommGrpCat.{u})) :=
  fibration_Γ_map _ (truncLE'Map_f_succ_surjective _ fun _ ↦ fiberFst_f_surjective a b _)

end DoldKanPathObject

end HigherToposTheory.DoldKanMappingFibers
