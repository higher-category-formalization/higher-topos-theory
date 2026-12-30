module

public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
public import HigherToposTheory.Foundations.HomotopyAdditionTheorem
public import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence

/-!
# Comparison of an `(n + 1)`-reduced Kan complex with `K(π_{n+2}, n + 2)`

Let `X` be a Kan complex with a vertex `x` and a unique simplex in every degree `< n + 2`, and
let `π = π_{n+2}(X, x)` (an abelian group, written additively). Sending an `(n + 2)`-simplex of
`X` to its homotopy class is a normalized cocycle by the homotopy addition theorem, so it gives
a map `classMap : X ⟶ K(π, n + 2)` to the simplicial Eilenberg–MacLane complex of
`HigherToposTheory.Foundations.SimplicialEilenbergMacLane`.

If moreover `X` is `(n + 2)`-truncated (every sphere `∂Δ[N] ⟶ X` with `N ≥ n + 4` fills), then
`classMap` is a trivial Kan fibration (`hasLiftingProperty_boundary_classMap`): in degrees
`n + 2` and `n + 3` this is the surjectivity of the class map and the converse of the homotopy
addition theorem.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial SSet Opposite

namespace HigherToposTheory

namespace SimplicialEilenbergMacLane

variable {A : Type u} [AddCommGroup A]

lemma map_map_apply (Y : SSet.{u}) {k k' k'' : SimplexCategoryᵒᵖ} (f : k ⟶ k') (g : k' ⟶ k'')
    (y : Y.obj k) : Y.map g (Y.map f y) = Y.map (f ≫ g) y := by
  rw [Functor.map_comp, ConcreteCategory.comp_apply]

/-- A normalized function on the `m`-simplices of `Y` gives a map `Y ⟶ cochains A m`. -/
def homOfCochain {Y : SSet.{u}} {m : ℕ} (φ : Y _⦋m⦌ → A)
    (hφ : ∀ (k : SimplexCategory) (y : Y.obj (op k)) (α : ⦋m⦌ ⟶ k), ¬ Mono α →
      φ (Y.map α.op y) = 0) : Y ⟶ cochains A m where
  app k := TypeCat.ofHom fun y ↦ ⟨fun α ↦ φ (Y.map α.op y), fun α hα ↦ hφ _ y α hα⟩
  naturality k k' θ := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    funext α
    change φ (Y.map α.op (Y.map θ y)) = φ (Y.map (α ≫ θ.unop).op y)
    rw [map_map_apply]
    rfl

@[simp]
lemma homOfCochain_app_val {Y : SSet.{u}} {m : ℕ} (φ : Y _⦋m⦌ → A) (hφ) {k : SimplexCategoryᵒᵖ}
    (y : Y.obj k) (α : ⦋m⦌ ⟶ k.unop) :
    ((homOfCochain φ hφ).app k y).1 α = φ (Y.map α.op y) := rfl

/-- Two maps `Δ[N] ⟶ cochains A m` with `m < N` agreeing on `∂Δ[N]` are equal. -/
lemma eq_of_boundary_ι_comp_eq {N m : ℕ} (hmN : m < N)
    (f g : (Δ[N] : SSet.{u}) ⟶ cochains A m) (h : (boundary N).ι ≫ f = (boundary N).ι ≫ g) :
    f = g := by
  rw [← yonedaEquiv.symm_apply_apply f, ← yonedaEquiv.symm_apply_apply g]
  congr 1
  have hf := (ι_comp_yonedaEquiv_symm_eq_iff ((boundary N).ι ≫ f) (yonedaEquiv f)).1
    (by rw [yonedaEquiv.symm_apply_apply])
  have hg := (ι_comp_yonedaEquiv_symm_eq_iff ((boundary N).ι ≫ f) (yonedaEquiv g)).1
    (by rw [yonedaEquiv.symm_apply_apply, h])
  apply Subtype.ext
  funext α
  have hα : stdSimplex.objEquiv.symm α ∈ (boundary.{u} N).obj (op ⦋m⦌) := by
    rw [boundary_obj_eq_univ m N hmN]; trivial
  rw [hf α hα, hg α hα]

/-- Two maps `Δ[N] ⟶ K(A, m)` with `m < N` agreeing on `∂Δ[N]` are equal. -/
lemma eq_of_boundary_ι_comp_eq_cocycles {N m : ℕ} (hmN : m < N)
    (f g : (Δ[N] : SSet.{u}) ⟶ (cocycles A m : SSet.{u}))
    (h : (boundary N).ι ≫ f = (boundary N).ι ≫ g) : f = g := by
  rw [← cancel_mono (cocycles A m).ι]
  exact eq_of_boundary_ι_comp_eq hmN _ _ (by simp only [← Category.assoc, h])

end SimplicialEilenbergMacLane

open SimplicialEilenbergMacLane SimplicialHomotopyGroup

namespace EilenbergMacLaneComparison

variable {X : SSet.{u}} {x : X _⦋0⦌} {n : ℕ}

/-- A map from `Δ[d]` to a simplicial set with a unique `d`-simplex is unique. -/
lemma stdSimplex_hom_eq {d : ℕ} (h : Subsingleton (X _⦋d⦌)) (f g : (Δ[d] : SSet.{u}) ⟶ X) :
    f = g :=
  yonedaEquiv.injective (Subsingleton.elim _ _)

variable (hX : ∀ d, d < n + 2 → Subsingleton (X _⦋d⦌))
include hX

/-- Maps `∂Δ[N] ⟶ X` with `N ≤ n + 2` are unique. -/
lemma boundary_hom_eq {N : ℕ} (hN : N ≤ n + 2) (f g : (∂Δ[N] : SSet.{u}) ⟶ X) : f = g := by
  obtain _ | N := N
  · exact boundary.hom_ext₀
  · exact boundary.hom_ext fun i ↦ stdSimplex_hom_eq (hX N (by omega)) _ _

/-- The pointed `(n + 2)`-simplex given by an `(n + 2)`-simplex of `X`. -/
def ptSimplexOf (σ : X _⦋n + 2⦌) : X.PtSimplex (n + 2) x :=
  ptSimplexOfδ (yonedaEquiv.symm σ) fun _ ↦ stdSimplex_hom_eq (hX (n + 1) (by omega)) _ _

@[simp]
lemma ptSimplexOf_map (σ : X _⦋n + 2⦌) :
    (ptSimplexOf (x := x) hX σ).map = yonedaEquiv.symm σ := rfl

lemma ptSimplexOf_yonedaEquiv (p : X.PtSimplex (n + 2) x) :
    ptSimplexOf hX (yonedaEquiv p.map) = p := by
  ext : 1
  simp

variable (x) in
/-- The class of an `(n + 2)`-simplex in `π_{n+2}(X, x)`, written additively. -/
noncomputable def classCochain (σ : X _⦋n + 2⦌) : Additive (SimplicialHomotopyGroup X (n + 2) x) :=
  Additive.ofMul (mk (ptSimplexOf (x := x) hX σ))

omit hX in
lemma exists_σ_of_not_mono {k : SimplexCategory} (α : ⦋n + 2⦌ ⟶ k) (hα : ¬ Mono α) :
    ∃ (i : Fin (n + 2)) (α' : ⦋n + 1⦌ ⟶ k), α = SimplexCategory.σ i ≫ α' := by
  rw [SimplexCategory.mono_iff_injective] at hα
  exact SimplexCategory.eq_σ_comp_of_not_injective α hα

lemma classCochain_isNormalized (k : SimplexCategory) (y : X.obj (op k)) (α : ⦋n + 2⦌ ⟶ k)
    (hα : ¬ Mono α) : classCochain x hX (X.map α.op y) = 0 := by
  obtain ⟨i, α', rfl⟩ := exists_σ_of_not_mono α hα
  have : ptSimplexOf (x := x) hX (X.map (SimplexCategory.σ i ≫ α').op y) = .const := by
    ext : 1
    simp only [ptSimplexOf_map, RelativeMorphism.const_map]
    rw [op_comp, ← map_map_apply]
    change yonedaEquiv.symm (X.σ i (X.map α'.op y)) = _
    rw [← stdSimplex.σ_comp_yonedaEquiv_symm]
    rw [stdSimplex_hom_eq (hX (n + 1) (by omega)) (yonedaEquiv.symm _) (SSet.const x)]
    rfl
  rw [classCochain, this, ← one_def, ofMul_one]

omit hX in
lemma δ_comp_yonedaEquiv_symm {d : ℕ} (z : X _⦋d + 1⦌) (i : Fin (d + 2)) :
    stdSimplex.δ i ≫ yonedaEquiv.symm z = yonedaEquiv.symm (X.δ i z) := by
  apply yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable [KanComplex X]

/-- **The class cochain is a cocycle**, by the homotopy addition theorem. -/
lemma cobdry_classCochain {k : SimplexCategory} (y : X.obj (op k)) (β : ⦋n + 3⦌ ⟶ k) :
    cobdry (fun α ↦ classCochain x hX (X.map α.op y)) β = 0 := by
  let z := X.map β.op y
  have h := homotopyAddition (yonedaEquiv.symm z) (fun i ↦ ptSimplexOf (x := x) hX (X.δ i z))
    (fun i ↦ by rw [ptSimplexOf_map, δ_comp_yonedaEquiv_symm])
  have h' := congrArg Additive.ofMul h
  rw [ofMul_one, ofMul_prod] at h'
  simp only [ofMul_zpow] at h'
  unfold cobdry
  rw [← h']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ • classCochain x hX (X.map (SimplexCategory.δ i ≫ β).op y) = _
  rw [op_comp, ← map_map_apply]
  rfl

variable (x) in
/-- The class map `X ⟶ K(π_{n+2}(X, x), n + 2)`. -/
noncomputable def classMap :
    X ⟶ (cocycles (Additive (SimplicialHomotopyGroup X (n + 2) x)) (n + 2) : SSet.{u}) :=
  Subcomplex.lift (homOfCochain (classCochain x hX) (classCochain_isNormalized hX)) (by
    rintro k _ ⟨y, rfl⟩
    obtain ⟨k⟩ := k
    funext β
    exact cobdry_classCochain hX y β)

@[simp]
lemma classMap_app_val {k : SimplexCategoryᵒᵖ} (y : X.obj k) (α : ⦋n + 2⦌ ⟶ k.unop) :
    ((classMap x hX).app k y).1.1 α = classCochain x hX (X.map α.op y) := rfl

/-- **Comparison with `K(π, n + 2)`.** If `X` is a Kan complex with a unique simplex below
degree `n + 2` and every sphere `∂Δ[N] ⟶ X` with `N ≥ n + 4` fills, then the class map
`X ⟶ K(π_{n+2}(X, x), n + 2)` has the right lifting property against every boundary inclusion,
i.e. it is a trivial Kan fibration. -/
theorem hasLiftingProperty_boundary_classMap
    (hT : ∀ N, n + 4 ≤ N → ∀ a : (∂Δ[N] : SSet.{u}) ⟶ X,
      ∃ b : (Δ[N] : SSet.{u}) ⟶ X, (boundary N).ι ≫ b = a)
    (N : ℕ) : HasLiftingProperty (boundary N).ι (classMap x hX) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  rcases lt_trichotomy N (n + 2) with hN | rfl | hN
  · exact ⟨⟨⟨SSet.const x, boundary_hom_eq hX (by omega) _ _,
      stdSimplex_hom_eq (subsingleton_cocycles_obj hN) _ _⟩⟩⟩
  · obtain ⟨p, hp⟩ := mk_surjective (Additive.toMul ((yonedaEquiv b).1.1 (𝟙 _)))
    refine ⟨⟨⟨p.map, boundary_hom_eq hX le_rfl _ _, ?_⟩⟩⟩
    rw [← yonedaEquiv.symm_apply_apply (p.map ≫ _), ← yonedaEquiv.symm_apply_apply b]
    congr 1
    apply Subtype.ext; apply Subtype.ext; funext α
    by_cases hα : Mono α
    · obtain rfl := SimplexCategory.eq_id_of_mono α
      rw [yonedaEquiv_comp, classMap_app_val]
      simp only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      rw [classCochain, ptSimplexOf_yonedaEquiv, hp]
      rfl
    · rw [(yonedaEquiv (p.map ≫ classMap x hX)).1.2 α hα, (yonedaEquiv b).1.2 α hα]
  · obtain ⟨l, hl⟩ : ∃ l : (Δ[N] : SSet.{u}) ⟶ X, (boundary N).ι ≫ l = a := by
      by_cases hN' : n + 4 ≤ N
      · exact hT N hN' a
      obtain rfl : N = n + 3 := by omega
      let f : Fin (n + 4) → X.PtSimplex (n + 2) x := fun i ↦
        ptSimplexOf hX (yonedaEquiv (boundary.ι i ≫ a))
      have hface : ∀ i : Fin (n + 4),
          (yonedaEquiv b).1.1 (SimplexCategory.δ i) = Additive.ofMul (mk (f i)) := by
        intro i
        have h₁ : boundary.ι i ≫ a ≫ classMap x hX = stdSimplex.δ i ≫ b := by
          rw [sq.w, ← Category.assoc, boundary.ι_ι]
        have h₂ := congrArg
          (fun v : (cocycles (Additive (SimplicialHomotopyGroup X (n + 2) x)) (n + 2) :
            SSet.{u}) _⦋n + 2⦌ ↦ v.1.1 (𝟙 _)) (congrArg SSet.yonedaEquiv h₁)
        rw [stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, yonedaEquiv_comp] at h₂
        simp only [classMap_app_val, op_id, CategoryTheory.Functor.map_id,
          ConcreteCategory.id_apply] at h₂
        rw [← Category.id_comp (SimplexCategory.δ i)]
        exact h₂.symm
      have hprod : ∏ i, mk (f i) ^ ((-1 : ℤ) ^ (i : ℕ)) = 1 := by
        apply Additive.ofMul.injective
        rw [ofMul_prod, ofMul_one]
        simp only [ofMul_zpow, ← hface]
        have h0 := congrFun (yonedaEquiv b).2 (𝟙 _)
        simpa [cobdry] using h0
      obtain ⟨σ, hσ⟩ := exists_of_homotopyAddition f hprod
      refine ⟨σ, boundary.hom_ext fun i ↦ ?_⟩
      rw [boundary.ι_ι_assoc, hσ i]
      simp [f]
    exact ⟨⟨⟨l, hl, eq_of_boundary_ι_comp_eq_cocycles (by omega) _ _
      (by rw [← Category.assoc, hl, sq.w])⟩⟩⟩

end EilenbergMacLaneComparison

end HigherToposTheory
