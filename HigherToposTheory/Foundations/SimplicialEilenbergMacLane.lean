module

public import HigherToposTheory.Foundations.SimplicialHomotopyFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.Defs

/-!
# Simplicial Eilenberg–MacLane complexes from normalized cochains

For an abelian group `A` and `m : ℕ`, the simplicial set `cochains A m` has as `n`-simplices
the normalized `m`-cochains on `Δ[n]` with values in `A`: functions on the `m`-simplices
`⦋m⦌ ⟶ ⦋n⦌` of `Δ[n]` that vanish on the degenerate ones. The coboundary
`(δ c)(β) = ∑ᵢ (-1)^i c(β ∘ dⁱ)` is a map `coboundary A m : cochains A m ⟶ cochains A (m + 1)`
with `δ ∘ δ = 0`, and the cocycles form a subcomplex `cocycles A m`, the Eilenberg–MacLane
complex `K(A, m)`.

Maps `Y ⟶ cochains A m` correspond to normalized functions on the `m`-simplices of `Y`
(`cochainOfHom`, `homOfCochain`).
-/

@[expose] public section

universe u

open CategoryTheory Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherToposTheory

namespace SimplicialEilenbergMacLane

variable (A : Type u) [AddCommGroup A]

/-- A function on the `m`-simplices of `Δ[n]` is normalized if it vanishes on the degenerate
(non-monomorphic) ones. -/
def IsNormalized {m : ℕ} {n : SimplexCategory} (c : (⦋m⦌ ⟶ n) → A) : Prop :=
  ∀ α : ⦋m⦌ ⟶ n, ¬ Mono α → c α = 0

/-- The simplicial set of normalized `m`-cochains with values in `A`. -/
def cochains (m : ℕ) : SSet.{u} where
  obj n := {c : (⦋m⦌ ⟶ n.unop) → A // IsNormalized A c}
  map θ := TypeCat.ofHom fun c ↦ ⟨fun α ↦ c.1 (α ≫ θ.unop), fun α hα ↦
    c.2 _ (fun h ↦ hα (mono_of_mono α θ.unop))⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    funext α
    simp
  map_comp θ θ' := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    funext α
    simp

variable {A}

@[simp]
lemma cochains_map_val {m : ℕ} {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n')
    (c : (cochains A m).obj n) (α : ⦋m⦌ ⟶ n'.unop) :
    ((cochains A m).map θ c).1 α = c.1 (α ≫ θ.unop) := rfl

/-! ### The coboundary -/

/-- The coboundary of a function on the `m`-simplices of `Δ[n]`. -/
def cobdry {m : ℕ} {n : SimplexCategory} (c : (⦋m⦌ ⟶ n) → A) : (⦋m + 1⦌ ⟶ n) → A :=
  fun β ↦ ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • c (SimplexCategory.δ i ≫ β)

lemma cobdry_comp {m : ℕ} {n n' : SimplexCategory} (c : (⦋m⦌ ⟶ n) → A) (θ : n' ⟶ n)
    (β : ⦋m + 1⦌ ⟶ n') :
    cobdry (fun α ↦ c (α ≫ θ)) β = cobdry c (β ≫ θ) := by
  simp only [cobdry, Category.assoc]

/-- The coboundary of a normalized function is normalized. -/
lemma isNormalized_cobdry {m : ℕ} {n : SimplexCategory} {c : (⦋m⦌ ⟶ n) → A}
    (hc : IsNormalized A c) : IsNormalized A (cobdry c) := by
  intro β hβ
  rw [SimplexCategory.mono_iff_injective] at hβ
  obtain ⟨t, β', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective β hβ
  unfold cobdry
  rw [Fintype.sum_eq_add (Fin.castSucc t) t.succ (Fin.castSucc_lt_succ).ne]
  · rw [← Category.assoc, SimplexCategory.δ_comp_σ_self, ← Category.assoc,
      SimplexCategory.δ_comp_σ_succ, Category.id_comp, ← add_zsmul]
    simp [pow_succ]
  · rintro i ⟨hi₁, hi₂⟩
    rw [hc _ (fun h ↦ ?_), zsmul_zero]
    rw [SimplexCategory.mono_iff_injective] at h
    -- both `castSucc t` and `succ t` lie in the image of `δ i`
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi₁.symm
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hi₂.symm
    have hab : a ≠ b := by
      rintro rfl
      rw [ha] at hb
      exact (Fin.castSucc_lt_succ (i := t)).ne hb
    apply hab
    apply h
    have e : ∀ x, (SimplexCategory.δ i ≫ SimplexCategory.σ t ≫ β').toOrderHom x =
        β'.toOrderHom (t.predAbove (i.succAbove x)) := fun _ ↦ rfl
    rw [e, e, ha, hb, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]

/-- `δ ∘ δ = 0`. -/
lemma cobdry_cobdry {m : ℕ} {n : SimplexCategory} (c : (⦋m⦌ ⟶ n) → A) :
    cobdry (cobdry c) = 0 := by
  funext γ
  simp only [cobdry, Finset.smul_sum, smul_smul, Pi.zero_apply]
  rw [← Finset.sum_product']
  let P := Fin (m + 3) × Fin (m + 2)
  let S : Finset P := {ij : P | (ij.1 : ℕ) ≤ (ij.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun ij hij ↦ (ij.2.succ, ij.1.castLT (lt_of_le_of_lt
      (Finset.mem_filter.mp hij).2 ij.2.is_lt))) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ, Fin.val_castLT,
      not_le] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    dsimp only at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have h₂' := congrArg Fin.val h₂
    simp only [Fin.val_castLT] at h₂'
    rw [Fin.succ_inj] at h₁
    rw [Fin.ext h₂', h₁]
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(Fin.castSucc j', i'.pred (fun h ↦ by simp [h] at hij')), ?_, ?_⟩
    · simp only [S, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
      omega
    · simp
  · rintro ⟨i, j⟩ hij
    have H : i ≤ Fin.castSucc j := by
      simp only [S, Finset.mem_filter_univ] at hij
      exact Fin.le_def.2 hij
    dsimp only
    rw [← Category.assoc, ← SimplexCategory.δ_comp_δ'' H, Category.assoc, ← neg_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

lemma cobdry_add {m : ℕ} {n : SimplexCategory} (c c' : (⦋m⦌ ⟶ n) → A) :
    cobdry (c + c') = cobdry c + cobdry c' := by
  funext β
  simp only [cobdry, Pi.add_apply, zsmul_add, Finset.sum_add_distrib]

variable (A) in
/-- The coboundary `cochains A m ⟶ cochains A (m + 1)`. -/
def coboundary (m : ℕ) : cochains A m ⟶ cochains A (m + 1) where
  app n := TypeCat.ofHom fun c ↦ ⟨cobdry c.1, isNormalized_cobdry c.2⟩
  naturality n n' θ := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    funext β
    exact (cobdry_comp c.1 θ.unop β).symm

@[simp]
lemma coboundary_app_val {m : ℕ} {n : SimplexCategoryᵒᵖ} (c : (cochains A m).obj n) :
    ((coboundary A m).app n c).1 = cobdry c.1 := rfl

variable (A) in
/-- The normalized `m`-cocycles: the simplicial Eilenberg–MacLane complex `K(A, m)`. -/
def cocycles (m : ℕ) : (cochains A m).Subcomplex where
  obj n := Set.ofPred fun c ↦ cobdry c.1 = 0
  map {n n'} θ c hc := by
    change cobdry (fun α ↦ c.1 (α ≫ θ.unop)) = 0
    funext β
    rw [cobdry_comp]
    exact congrFun hc _

lemma mem_cocycles_iff {m : ℕ} {n : SimplexCategoryᵒᵖ} (c : (cochains A m).obj n) :
    c ∈ (cocycles A m).obj n ↔ cobdry c.1 = 0 := Iff.rfl

variable (A) in
/-- The coboundary as a map onto the cocycles of one degree higher. -/
def coboundaryToCocycles (m : ℕ) : cochains A m ⟶ (cocycles A (m + 1) : SSet.{u}) :=
  Subcomplex.lift (coboundary A m) (by
    rintro n _ ⟨c, rfl⟩
    exact cobdry_cobdry c.1)

@[simp]
lemma coboundaryToCocycles_app_val {m : ℕ} {n : SimplexCategoryᵒᵖ} (c : (cochains A m).obj n) :
    ((coboundaryToCocycles A m).app n c).1.1 = cobdry c.1 := rfl

/-! ### Cochains on subcomplexes of a standard simplex -/

section Restrict

variable {N m : ℕ} {S : (Δ[N] : SSet.{u}).Subcomplex}

/-- The function on the `m`-simplices of `Δ[N]` given by a map `S ⟶ cochains A m`, extended
by zero outside `S`. -/
noncomputable def restrictCochain (t : (S : SSet.{u}) ⟶ cochains A m) : (⦋m⦌ ⟶ ⦋N⦌) → A :=
  fun α ↦ by
    classical
    exact if h : stdSimplex.objEquiv.symm α ∈ S.obj (op ⦋m⦌) then
      (t.app _ ⟨stdSimplex.objEquiv.symm α, h⟩).1 (𝟙 _) else 0

lemma restrictCochain_of_mem (t : (S : SSet.{u}) ⟶ cochains A m) (α : ⦋m⦌ ⟶ ⦋N⦌)
    (h : stdSimplex.objEquiv.symm α ∈ S.obj (op ⦋m⦌)) :
    restrictCochain t α = (t.app _ ⟨stdSimplex.objEquiv.symm α, h⟩).1 (𝟙 _) := by
  simp [restrictCochain, h]

lemma restrictCochain_of_notMem (t : (S : SSet.{u}) ⟶ cochains A m) (α : ⦋m⦌ ⟶ ⦋N⦌)
    (h : stdSimplex.objEquiv.symm α ∉ S.obj (op ⦋m⦌)) :
    restrictCochain t α = 0 := by
  simp [restrictCochain, h]

/-- The value of `t` on a simplex of `S` is computed by `restrictCochain t`. -/
lemma app_val_eq_restrictCochain (t : (S : SSet.{u}) ⟶ cochains A m) {n : SimplexCategory}
    (y : (S : SSet.{u}).obj (op n)) (α : ⦋m⦌ ⟶ n) :
    (t.app _ y).1 α = restrictCochain t (α ≫ stdSimplex.objEquiv y.1) := by
  have hmem : stdSimplex.objEquiv.symm (α ≫ stdSimplex.objEquiv y.1) ∈ S.obj (op ⦋m⦌) :=
    ((S : SSet.{u}).map α.op y).2
  rw [restrictCochain_of_mem t _ hmem]
  have h2 := ConcreteCategory.congr_hom (t.naturality α.op) y
  have h3 : (⟨stdSimplex.objEquiv.symm (α ≫ stdSimplex.objEquiv y.1), hmem⟩ :
      (S : SSet.{u}).obj (op ⦋m⦌)) = (S : SSet.{u}).map α.op y := rfl
  rw [h3]
  simp only [ConcreteCategory.comp_apply] at h2
  rw [h2, cochains_map_val]
  simp

lemma restrictCochain_eq_zero (t : (S : SSet.{u}) ⟶ cochains A m) (α : ⦋m⦌ ⟶ ⦋N⦌)
    (hα : ¬ Mono α) : restrictCochain t α = 0 := by
  by_cases h : stdSimplex.objEquiv.symm α ∈ S.obj (op ⦋m⦌)
  · obtain _ | m := m
    · exact (hα (by rw [SimplexCategory.mono_iff_injective]; intro a b _; exact Subsingleton.elim (α := Fin 1) a b)).elim
    rw [SimplexCategory.mono_iff_injective] at hα
    obtain ⟨i, α', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective α hα
    have hα' : stdSimplex.objEquiv.symm α' ∈ S.obj (op ⦋m⦌) := by
      have := S.map (SimplexCategory.δ (Fin.castSucc i)).op h
      simpa [stdSimplex.map_apply, ← Category.assoc, SimplexCategory.δ_comp_σ_self] using this
    have := app_val_eq_restrictCochain t ⟨stdSimplex.objEquiv.symm α', hα'⟩ (SimplexCategory.σ i)
    simp only [Equiv.apply_symm_apply] at this
    rw [← this]
    exact (t.app _ _).2 _ (fun hm ↦ by
      rw [SimplexCategory.mono_iff_injective] at hm
      exact Fin.castSucc_lt_succ.ne (hm (by
        change i.predAbove (Fin.castSucc i) = i.predAbove i.succ
        rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self])))
  · exact restrictCochain_of_notMem t α h

/-- A map `Δ[N] ⟶ cochains A m` restricts to `t` on `S` iff its cochain agrees with
`restrictCochain t` on `S`. -/
lemma ι_comp_yonedaEquiv_symm_eq_iff (t : (S : SSet.{u}) ⟶ cochains A m)
    (c : (cochains A m).obj (op ⦋N⦌)) :
    S.ι ≫ yonedaEquiv.symm c = t ↔
      ∀ α : ⦋m⦌ ⟶ ⦋N⦌, stdSimplex.objEquiv.symm α ∈ S.obj (op ⦋m⦌) →
        c.1 α = restrictCochain t α := by
  constructor
  · rintro rfl α h
    rw [restrictCochain_of_mem _ _ h]
    simp
  · intro h
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
    apply Subtype.ext
    funext α
    obtain ⟨n⟩ := n
    rw [app_val_eq_restrictCochain t y α]
    rw [← h _ (by simpa [stdSimplex.map_apply] using S.map α.op y.2)]
    simp [yonedaEquiv_symm_app]

/-- `restrictCochain t` is normalized. -/
lemma isNormalized_restrictCochain (t : (S : SSet.{u}) ⟶ cochains A m) :
    IsNormalized A (restrictCochain t) :=
  restrictCochain_eq_zero t

/-- The coboundary of `restrictCochain t` on `S` is given by `t ≫ coboundary A m`. -/
lemma cobdry_restrictCochain (t : (S : SSet.{u}) ⟶ cochains A m) (β : ⦋m + 1⦌ ⟶ ⦋N⦌)
    (hβ : stdSimplex.objEquiv.symm β ∈ S.obj (op ⦋m + 1⦌)) :
    cobdry (restrictCochain t) β = restrictCochain (t ≫ coboundary A m) β := by
  rw [restrictCochain_of_mem _ _ hβ, NatTrans.comp_app, ConcreteCategory.comp_apply,
    coboundary_app_val]
  unfold cobdry
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [app_val_eq_restrictCochain t ⟨_, hβ⟩]
  simp

/-- Every map from a subcomplex of `Δ[N]` to `cochains A m` extends to `Δ[N]`. -/
lemma exists_extension (t : (S : SSet.{u}) ⟶ cochains A m) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ cochains A m, S.ι ≫ l = t :=
  ⟨yonedaEquiv.symm ⟨restrictCochain t, isNormalized_restrictCochain t⟩,
    (ι_comp_yonedaEquiv_symm_eq_iff t _).2 fun _ _ ↦ rfl⟩

lemma yonedaEquiv_comp_ι_val {m : ℕ} (b : (Δ[N] : SSet.{u}) ⟶ (cocycles A m : SSet.{u})) :
    (yonedaEquiv (b ≫ (cocycles A m).ι)) = (yonedaEquiv b).1 := rfl

end Restrict

/-! ### Horn extensions -/

section Horn

variable {N m : ℕ} (j : Fin (N + 1))

lemma comp_mem_horn {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (α : ⦋m⦌ ⟶ ⦋N⦌)
    (h : stdSimplex.objEquiv.symm α ∈ (horn.{u} N j).obj (op ⦋m⦌)) :
    stdSimplex.objEquiv.symm (θ ≫ α) ∈ (horn.{u} N j).obj (op ⦋m'⦌) :=
  (horn.{u} N j).map θ.op h

private lemma neg_one_pow_smul_smul (k : ℕ) (a : A) :
    ((-1 : ℤ) ^ k) • ((-1 : ℤ) ^ k) • a = a := by
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

/-- **Horn extension of cochains with prescribed coboundary.** A normalized cochain on the
horn `Λ[N, j]` whose coboundary agrees there with a normalized cocycle `ψ` on `Δ[N]` extends
to a normalized cochain on `Δ[N]` with coboundary `ψ`. -/
theorem exists_cochain_horn_extension (φ : (⦋m⦌ ⟶ ⦋N⦌) → A) (ψ : (⦋m + 1⦌ ⟶ ⦋N⦌) → A)
    (hφ : ∀ α, stdSimplex.objEquiv.symm α ∈ (horn.{u} N j).obj (op ⦋m⦌) → ¬ Mono α → φ α = 0)
    (hψ : IsNormalized A ψ) (hψ' : cobdry ψ = 0)
    (hφψ : ∀ β, stdSimplex.objEquiv.symm β ∈ (horn.{u} N j).obj (op ⦋m + 1⦌) →
      cobdry φ β = ψ β) :
    ∃ c : (⦋m⦌ ⟶ ⦋N⦌) → A, IsNormalized A c ∧
      (∀ α, stdSimplex.objEquiv.symm α ∈ (horn.{u} N j).obj (op ⦋m⦌) → c α = φ α) ∧
      cobdry c = ψ := by
  classical
  let c₀ : (⦋m⦌ ⟶ ⦋N⦌) → A := fun α ↦
    if stdSimplex.objEquiv.symm α ∈ (horn.{u} N j).obj (op ⦋m⦌) then φ α else 0
  have hc₀n : IsNormalized A c₀ := fun α hα ↦ by
    by_cases h : stdSimplex.objEquiv.symm α ∈ (horn.{u} N j).obj (op ⦋m⦌)
    · simp only [c₀, h, ↓reduceIte]; exact hφ α h hα
    · simp only [c₀, h, ↓reduceIte]
  have hc₀h : ∀ α, stdSimplex.objEquiv.symm α ∈ (horn.{u} N j).obj (op ⦋m⦌) → c₀ α = φ α :=
    fun α h ↦ by simp only [c₀, h, ↓reduceIte]
  have hc₀ψ : ∀ β, stdSimplex.objEquiv.symm β ∈ (horn.{u} N j).obj (op ⦋m + 1⦌) →
      cobdry c₀ β = ψ β := fun β h ↦ by
    rw [← hφψ β h]
    unfold cobdry
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hc₀h _ (comp_mem_horn j _ _ h)]
  have hnm : ∀ β, ¬ Mono β → cobdry c₀ β = ψ β := fun β h ↦ by
    rw [isNormalized_cobdry hc₀n β h, hψ β h]
  rcases lt_trichotomy N (m + 1) with hN | rfl | hN
  · refine ⟨c₀, hc₀n, hc₀h, funext fun β ↦ hnm β fun h ↦ ?_⟩
    have := SimplexCategory.len_le_of_mono β
    simp only at this
    omega
  · let x : A := ((-1 : ℤ) ^ (j : ℕ)) • (ψ (𝟙 _) - cobdry c₀ (𝟙 _))
    let e : (⦋m⦌ ⟶ ⦋m + 1⦌) → A := fun α ↦ if α = SimplexCategory.δ j then x else 0
    have hj : stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∉
        (horn.{u} (m + 1) j).obj (op ⦋m⦌) := by
      rw [objEquiv_symm_δ_mem_horn_iff]; simp
    have hen : IsNormalized A e := fun α hα ↦ by
      have : α ≠ SimplexCategory.δ j := by rintro rfl; exact hα inferInstance
      simp only [e, this, ↓reduceIte]
    refine ⟨c₀ + e, fun α hα ↦ by simp [hc₀n α hα, hen α hα], fun α hα ↦ ?_, ?_⟩
    · have : α ≠ SimplexCategory.δ j := by rintro rfl; exact hj hα
      simp only [Pi.add_apply, e, this, ↓reduceIte, add_zero, hc₀h α hα]
    · funext β
      rw [cobdry_add, Pi.add_apply]
      by_cases hβ : Mono β
      · obtain rfl := SimplexCategory.eq_id_of_mono β
        have : cobdry e (𝟙 _) = ((-1 : ℤ) ^ (j : ℕ)) • x := by
          unfold cobdry
          rw [Fintype.sum_eq_single j]
          · simp [e]
          · intro i hi
            have : SimplexCategory.δ i ≫ 𝟙 _ ≠ SimplexCategory.δ j := by
              rw [Category.comp_id]
              intro h
              apply hi
              have h' := congrArg (fun f : ⦋m⦌ ⟶ ⦋m + 1⦌ ↦ (Set.range f.toOrderHom)) h
              simp only [SimplexCategory.δ, SimplexCategory.mkHom,
                SimplexCategory.Hom.toOrderHom_mk] at h'
              simpa using congrArg (fun s : Set (Fin (m + 2)) ↦ i ∈ s) h'
            simp only [e, this, ↓reduceIte, zsmul_zero]
        rw [this, neg_one_pow_smul_smul]
        exact add_sub_cancel _ _
      · rw [isNormalized_cobdry hen β hβ, add_zero, hnm β hβ]
  · refine ⟨c₀, hc₀n, hc₀h, funext fun β ↦ ?_⟩
    by_cases hβh : stdSimplex.objEquiv.symm β ∈ (horn.{u} N j).obj (op ⦋m + 1⦌)
    · exact hc₀ψ β hβh
    by_cases hβm : Mono β
    swap
    · exact hnm β hβm
    have hN2 : N = m + 2 := by
      by_contra hne
      exact hβh (by rw [horn_obj_eq_univ j (m + 1) (by omega)]; trivial)
    subst hN2
    obtain ⟨k, rfl⟩ := SimplexCategory.eq_δ_of_mono β
    have hk : k = j := by
      by_contra hk
      exact hβh ((objEquiv_symm_δ_mem_horn_iff k j).2 hk)
    subst hk
    have h1 : ∑ i : Fin (m + 3), ((-1 : ℤ) ^ (i : ℕ)) •
        cobdry c₀ (SimplexCategory.δ i ≫ 𝟙 _) = 0 := congrFun (cobdry_cobdry c₀) (𝟙 _)
    have h2 : ∑ i : Fin (m + 3), ((-1 : ℤ) ^ (i : ℕ)) •
        ψ (SimplexCategory.δ i ≫ 𝟙 _) = 0 := congrFun hψ' (𝟙 _)
    let d : Fin (m + 3) → A := fun i ↦
      ((-1 : ℤ) ^ (i : ℕ)) • (cobdry c₀ (SimplexCategory.δ i) - ψ (SimplexCategory.δ i))
    have hd : ∑ i, d i = 0 := by
      simp only [Category.comp_id] at h1 h2
      simp only [d, zsmul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      rw [h1, h2]
    have hd' : ∀ i, i ≠ k → d i = 0 := fun i hi ↦ by
      simp only [d, hc₀ψ _ ((objEquiv_symm_δ_mem_horn_iff i k).2 hi), sub_self, zsmul_zero]
    rw [Fintype.sum_eq_single k hd'] at hd
    have := congrArg (fun a : A ↦ ((-1 : ℤ) ^ (k : ℕ)) • a) hd
    simp only [d, neg_one_pow_smul_smul, zsmul_zero, sub_eq_zero] at this
    exact this

end Horn

/-! ### Kan properties -/

/-- Every map from a subcomplex of a standard simplex to `cochains A m` extends. -/
instance kanComplex_cochains (m : ℕ) : KanComplex (cochains A m) := by
  rw [SSet.KanComplex, HomotopicalAlgebra.isFibrant_iff, modelCategoryQuillen.fibration_iff]
  intro X Y i hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨l, hl⟩ := exists_extension t
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := Limits.terminal.hom_ext _ _ }⟩⟩

/-- **The coboundary `cochains A m ⟶ K(A, m + 1)` is a Kan fibration.** -/
instance fibration_coboundaryToCocycles (m : ℕ) : Fibration (coboundaryToCocycles A m) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro X Y i hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  let b' := b ≫ (cocycles A (m + 1)).ι
  have hw : t ≫ coboundary A m = (horn (n + 1) j).ι ≫ b' := by
    have := sq.w =≫ (cocycles A (m + 1)).ι
    simpa [b', coboundaryToCocycles] using this
  have hb' : b' = yonedaEquiv.symm (yonedaEquiv b') := (Equiv.symm_apply_apply _ _).symm
  have hcomp : ∀ β, stdSimplex.objEquiv.symm β ∈ (horn.{u} (n + 1) j).obj (op ⦋m + 1⦌) →
      (yonedaEquiv b').1 β = restrictCochain (t ≫ coboundary A m) β := by
    intro β hβ
    rw [hw]
    exact ((ι_comp_yonedaEquiv_symm_eq_iff _ _).1 (by rw [← hb'])) β hβ
  obtain ⟨c, hcn, hch, hcψ⟩ := exists_cochain_horn_extension j (restrictCochain t)
    (yonedaEquiv b').1 (fun α _ hα ↦ restrictCochain_eq_zero t α hα) (yonedaEquiv b').2
    (yonedaEquiv b).2 (fun β hβ ↦ by rw [cobdry_restrictCochain t β hβ, hcomp β hβ])
  let lc : (cochains A m).obj (op ⦋n + 1⦌) := ⟨c, hcn⟩
  refine ⟨⟨{ l := yonedaEquiv.symm lc, fac_left := ?_, fac_right := ?_ }⟩⟩
  · exact (ι_comp_yonedaEquiv_symm_eq_iff t _).2 fun α hα ↦ hch α hα
  · rw [← cancel_mono (cocycles A (m + 1)).ι]
    change _ = b'
    rw [hb', Category.assoc, show coboundaryToCocycles A m ≫ (cocycles A (m + 1)).ι =
      coboundary A m from rfl, yonedaEquiv_symm_comp]
    congr 1
    exact Subtype.ext hcψ

/-! ### The Eilenberg–MacLane complex `K(A, m)` -/

variable (A) in
/-- The zero vertex of `K(A, m)`. -/
def zeroVertex (m : ℕ) : (cocycles A m : SSet.{u}) _⦋0⦌ :=
  ⟨⟨0, fun _ _ ↦ rfl⟩, by
    change cobdry (0 : (⦋m⦌ ⟶ ⦋0⦌) → A) = 0
    funext β
    simp [cobdry]⟩

lemma map_zeroVertex_val {m : ℕ} {n : SimplexCategoryᵒᵖ} (f : op ⦋0⦌ ⟶ n) :
    ((cocycles A m : SSet.{u}).map f (zeroVertex A m)).1.1 = 0 := rfl

/-- `K(A, m)` is the fiber of the coboundary `cochains A m ⟶ K(A, m + 1)` over zero. -/
lemma fiber_coboundaryToCocycles (m : ℕ) :
    SimplicialHomotopyGroup.fiber (coboundaryToCocycles A m) (zeroVertex A (m + 1)) =
      cocycles A m := by
  ext n c
  simp only [SimplicialHomotopyGroup.fiber, Subcomplex.preimage_obj, Set.mem_preimage]
  obtain ⟨n⟩ := n
  rw [Subcomplex.mem_ofSimplex_obj_iff, mem_cocycles_iff]
  constructor
  · rintro ⟨f, hf⟩
    have := congrArg (fun x ↦ x.1.1) hf
    simp only [map_zeroVertex_val, coboundaryToCocycles_app_val] at this
    exact this.symm
  · intro h
    refine ⟨SimplexCategory.const _ _ 0, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    exact (map_zeroVertex_val _).trans h.symm

instance kanComplex_cocycles (m : ℕ) : KanComplex (cocycles A m : SSet.{u}) := by
  rw [← fiber_coboundaryToCocycles]
  infer_instance

/-- The fiber square of the coboundary over the zero vertex is a strict pullback. -/
lemma isPullback_cocycles (m : ℕ) :
    IsPullback (cocycles A m).ι (stdSimplex.isTerminalObj₀.from _) (coboundaryToCocycles A m)
      (SSet.const (zeroVertex A (m + 1))) := by
  refine ⟨⟨?_⟩,
    ⟨Limits.PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift s.fst ?_) (fun s ↦ rfl)
      (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) fun s l h₁ _ ↦ ?_⟩⟩
  · ext n c
    apply Subtype.ext; apply Subtype.ext
    exact c.2
  · rintro n _ ⟨x, rfl⟩
    have h := congrArg (fun y ↦ y.1.1) (ConcreteCategory.congr_hom (congr_app s.condition n) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, coboundaryToCocycles_app_val,
      SSet.const_app] at h
    exact h.trans (map_zeroVertex_val _)
  · apply (cancel_mono (cocycles A m).ι).1
    exact h₁

/-- In degrees below `m`, `cochains A m` has a unique simplex. -/
lemma subsingleton_cochains_obj {m n : ℕ} (h : n < m) :
    Subsingleton ((cochains A m).obj (op ⦋n⦌)) := by
  refine ⟨fun c c' ↦ Subtype.ext (funext fun α ↦ ?_)⟩
  have hα : ¬ Mono α := fun hm ↦ by
    have := SimplexCategory.len_le_of_mono α
    simp only at this
    omega
  rw [c.2 α hα, c'.2 α hα]

lemma subsingleton_cocycles_obj {m n : ℕ} (h : n < m) :
    Subsingleton ((cocycles A m : SSet.{u}).obj (op ⦋n⦌)) := by
  have := subsingleton_cochains_obj (A := A) h
  exact ⟨fun c c' ↦ Subtype.ext (Subsingleton.elim _ _)⟩

/-- A map from a subcomplex of `Δ[N]` to `K(A, m)` extends to `Δ[N]` if the coboundary of
its cochain vanishes. -/
lemma exists_cocycle_extension {N m : ℕ} {S : (Δ[N] : SSet.{u}).Subcomplex}
    (t : (S : SSet.{u}) ⟶ (cocycles A m : SSet.{u}))
    (h : cobdry (restrictCochain (t ≫ (cocycles A m).ι)) = 0) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ (cocycles A m : SSet.{u}), S.ι ≫ l = t := by
  let c : (cochains A m).obj (op ⦋N⦌) :=
    ⟨restrictCochain (t ≫ (cocycles A m).ι), isNormalized_restrictCochain _⟩
  refine ⟨yonedaEquiv.symm ⟨c, h⟩, ?_⟩
  rw [← cancel_mono (cocycles A m).ι, Category.assoc, yonedaEquiv_symm_comp]
  exact (ι_comp_yonedaEquiv_symm_eq_iff _ c).2 fun _ _ ↦ rfl

/-- **`K(A, m)` is `m`-truncated:** every sphere `∂Δ[N] ⟶ K(A, m)` with `N ≥ m + 2` fills. -/
lemma exists_boundary_extension_cocycles {N m : ℕ} (hN : m + 2 ≤ N)
    (t : (∂Δ[N] : SSet.{u}) ⟶ (cocycles A m : SSet.{u})) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ (cocycles A m : SSet.{u}), (boundary N).ι ≫ l = t := by
  refine exists_cocycle_extension t (funext fun β ↦ ?_)
  have hβ : stdSimplex.objEquiv.symm β ∈ (boundary.{u} N).obj (op ⦋m + 1⦌) := by
    rw [boundary_obj_eq_univ (m + 1) N (by omega)]; trivial
  rw [cobdry_restrictCochain _ β hβ, restrictCochain_of_mem _ _ hβ, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  exact congrFun ((t.app _ ⟨_, hβ⟩).2) (𝟙 _)

end SimplicialEilenbergMacLane

end HigherToposTheory
