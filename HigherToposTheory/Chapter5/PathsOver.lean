module

public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.KanPullbackCospans
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.RightFibrationSimplexFiber

/-!
# Paths over a path in the base

Let `r : Q ⟶ M` be a map of simplicial sets and let `γ` be an edge of `M`.

- `PathOver r γ x y`: the points `x` and `y` of `Q` are joined by an edge over `γ`.
- `PathOver.trans_const`, `PathOver.const_trans`, `PathOver.of_common_target`: composition with
  edges over constant paths, if `r` is a Kan fibration.
- `pathOver_iff_map_eq`: two points of a fibre are joined by an edge over the constant path if and
  only if they lie in the same path component of the fibre.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

variable {Q Q' M M' : SSet.{u}}

private theorem δ_comp_σ {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (g : ⦋n⦌ ⟶ ⦋n⦌) (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = g) :
    stdSimplex.δ.{u} i ≫ stdSimplex.σ j = stdSimplex.map g := by
  rw [← h, Functor.map_comp]
  rfl

private theorem δ_zero_σ : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
  (δ_comp_σ (𝟙 _) (by ext i : 3; fin_cases i; rfl)).trans (CategoryTheory.Functor.map_id _ _)

private theorem δ_one_σ : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
  (δ_comp_σ (𝟙 _) (by ext i : 3; fin_cases i; rfl)).trans (CategoryTheory.Functor.map_id _ _)

private theorem δ_zero_σ_zero :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  (δ_comp_σ (𝟙 _) (by ext i : 3; fin_cases i <;> rfl)).trans (CategoryTheory.Functor.map_id _ _)

private theorem δ_one_σ_zero :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  (δ_comp_σ (𝟙 _) (by ext i : 3; fin_cases i <;> rfl)).trans (CategoryTheory.Functor.map_id _ _)

private theorem δ_two_σ_zero : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
  (δ_comp_σ (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2))
    (by ext i : 3; fin_cases i <;> rfl)).trans (CategoryTheory.Functor.map_comp _ _ _)

private theorem δ_zero_σ_one : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
  (δ_comp_σ (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2))
    (by ext i : 3; fin_cases i <;> rfl)).trans (CategoryTheory.Functor.map_comp _ _ _)

private theorem δ_one_σ_one :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  (δ_comp_σ (𝟙 _) (by ext i : 3; fin_cases i <;> rfl)).trans (CategoryTheory.Functor.map_id _ _)

private theorem δ_two_σ_one :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  (δ_comp_σ (𝟙 _) (by ext i : 3; fin_cases i <;> rfl)).trans (CategoryTheory.Functor.map_id _ _)

private theorem δ_comp_δ {i k : Fin 3} {j l : Fin 2}
    (h : SimplexCategory.δ j ≫ SimplexCategory.δ i = SimplexCategory.δ l ≫ SimplexCategory.δ k) :
    stdSimplex.δ.{u} j ≫ stdSimplex.δ i = stdSimplex.δ l ≫ stdSimplex.δ k :=
  (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    ((congrArg stdSimplex.map h).trans (CategoryTheory.Functor.map_comp _ _ _))

private theorem vertex_zero : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
  δ_comp_δ (by ext i : 3; fin_cases i; rfl)

private theorem vertex_one : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
  δ_comp_δ (by ext i : 3; fin_cases i; rfl)

private theorem vertex_two : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
  δ_comp_δ (by ext i : 3; fin_cases i; rfl)

private theorem δ_assoc {K L N P : SSet.{u}} {a : K ⟶ L} {b : L ⟶ N} {c : K ⟶ N} (h : a ≫ b = c)
    (f : N ⟶ P) : a ≫ b ≫ f = c ≫ f := by
  rw [← h, Category.assoc]

/-- The constant edge at a point. -/
abbrev constPath (w : (Δ[0] : SSet.{u}) ⟶ M) : (Δ[1] : SSet.{u}) ⟶ M :=
  stdSimplex.σ (0 : Fin 1) ≫ w

theorem δ_zero_constPath (w : (Δ[0] : SSet.{u}) ⟶ M) :
    stdSimplex.δ (0 : Fin 2) ≫ constPath w = w := by
  rw [← Category.assoc, δ_zero_σ, Category.id_comp]

theorem δ_one_constPath (w : (Δ[0] : SSet.{u}) ⟶ M) :
    stdSimplex.δ (1 : Fin 2) ≫ constPath w = w := by
  rw [← Category.assoc, δ_one_σ, Category.id_comp]

/-- The points `x` and `y` of `Q` are joined by an edge over the edge `γ` of the base. -/
@[expose] def PathOver (r : Q ⟶ M) (γ : (Δ[1] : SSet.{u}) ⟶ M) (x y : (Δ[0] : SSet.{u}) ⟶ Q) :
    Prop :=
  ∃ e : (Δ[1] : SSet.{u}) ⟶ Q, stdSimplex.δ (1 : Fin 2) ≫ e = x ∧
    stdSimplex.δ (0 : Fin 2) ≫ e = y ∧ e ≫ r = γ

namespace PathOver

variable {r : Q ⟶ M} {γ : (Δ[1] : SSet.{u}) ⟶ M} {x y z : (Δ[0] : SSet.{u}) ⟶ Q}

theorem map (h : PathOver r γ x y) {r' : Q' ⟶ M'} {g : Q ⟶ Q'} {m : M ⟶ M'}
    (hg : g ≫ r' = r ≫ m) : PathOver r' (γ ≫ m) (x ≫ g) (y ≫ g) := by
  obtain ⟨e, h₁, h₂, h₃⟩ := h
  exact ⟨e ≫ g, by rw [← Category.assoc, h₁], by rw [← Category.assoc, h₂],
    by rw [Category.assoc, hg, ← Category.assoc, h₃]⟩

theorem refl (x : (Δ[0] : SSet.{u}) ⟶ Q) : PathOver r (constPath (x ≫ r)) x x :=
  ⟨constPath x, by rw [← Category.assoc, δ_one_σ, Category.id_comp],
    by rw [← Category.assoc, δ_zero_σ, Category.id_comp], Category.assoc _ _ _⟩

private theorem hasLift_horn (r : Q ⟶ M) [Fibration r] {n : ℕ} [NeZero n] (i : Fin (n + 1)) :
    HasLiftingProperty Λ[n, i].ι r :=
  (SSet.modelCategoryQuillen.fibration_iff r).1 inferInstance _
    (SSet.modelCategoryQuillen.horn_ι_mem_J n i)

private theorem exists_horn₂₁_lift (r : Q ⟶ M) [Fibration r] {e f : (Δ[1] : SSet.{u}) ⟶ Q}
    (h : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ f) (s : (Δ[2] : SSet.{u}) ⟶ M)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ s = e ≫ r) (h₀ : stdSimplex.δ (0 : Fin 3) ≫ s = f ≫ r) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ Q, stdSimplex.δ (2 : Fin 3) ≫ τ = e ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ = f ∧ τ ≫ r = s := by
  have := hasLift_horn r (1 : Fin 3)
  have hp := horn₂₁.isPushout.{u}
  have sq : CommSq (hp.desc e f h) Λ[2, 1].ι r s := ⟨by
    apply hp.hom_ext
    · rw [hp.inl_desc_assoc, horn.ι_ι_assoc, h₂]
    · rw [hp.inr_desc_assoc, horn.ι_ι_assoc, h₀]⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← horn.ι_ι 1 2 (by decide), Category.assoc, sq.fac_left]
    exact hp.inl_desc _ _ _
  · rw [← horn.ι_ι 1 0 (by decide), Category.assoc, sq.fac_left]
    exact hp.inr_desc _ _ _

private theorem exists_horn₂₂_lift (r : Q ⟶ M) [Fibration r] {e f : (Δ[1] : SSet.{u}) ⟶ Q}
    (h : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (0 : Fin 2) ≫ f) (s : (Δ[2] : SSet.{u}) ⟶ M)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ s = e ≫ r) (h₀ : stdSimplex.δ (0 : Fin 3) ≫ s = f ≫ r) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ Q, stdSimplex.δ (1 : Fin 3) ≫ τ = e ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ = f ∧ τ ≫ r = s := by
  have := hasLift_horn r (2 : Fin 3)
  have hp := horn₂₂.isPushout.{u}
  have sq : CommSq (hp.desc e f h) Λ[2, 2].ι r s := ⟨by
    apply hp.hom_ext
    · rw [hp.inl_desc_assoc, horn.ι_ι_assoc, h₁]
    · rw [hp.inr_desc_assoc, horn.ι_ι_assoc, h₀]⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← horn.ι_ι 2 1 (by decide), Category.assoc, sq.fac_left]
    exact hp.inl_desc _ _ _
  · rw [← horn.ι_ι 2 0 (by decide), Category.assoc, sq.fac_left]
    exact hp.inr_desc _ _ _

/-- Composition with an edge over a constant path. -/
theorem trans_const [Fibration r] (h : PathOver r γ x y) (h' : PathOver r (constPath (y ≫ r)) y z) :
    PathOver r γ x z := by
  obtain ⟨e, h₁, h₂, h₃⟩ := h
  obtain ⟨f, k₁, k₂, k₃⟩ := h'
  obtain ⟨τ, t₂, t₀, t⟩ := exists_horn₂₁_lift r (h₂.trans k₁.symm) (stdSimplex.σ (1 : Fin 2) ≫ γ)
    (by rw [δ_assoc δ_two_σ_one, Category.id_comp, h₃])
    (by rw [δ_assoc δ_zero_σ_one, k₃, ← h₂, constPath, ← h₃, Category.assoc,
      Category.assoc])
  refine ⟨stdSimplex.δ (1 : Fin 3) ≫ τ, ?_, ?_, ?_⟩
  · rw [δ_assoc vertex_zero, Category.assoc, t₂, h₁]
  · rw [δ_assoc vertex_two, Category.assoc, t₀, k₂]
  · rw [Category.assoc, t, δ_assoc δ_one_σ_one, Category.id_comp]

/-- Composition of an edge over a constant path with an edge. -/
theorem const_trans [Fibration r] (h : PathOver r (constPath (x ≫ r)) x y) (h' : PathOver r γ y z) :
    PathOver r γ x z := by
  obtain ⟨e, h₁, h₂, h₃⟩ := h
  obtain ⟨f, k₁, k₂, k₃⟩ := h'
  have hy : x ≫ r = y ≫ r := by
    rw [← h₂, Category.assoc, h₃, ← Category.assoc, δ_zero_σ, Category.id_comp]
  obtain ⟨τ, t₂, t₀, t⟩ := exists_horn₂₁_lift r (h₂.trans k₁.symm) (stdSimplex.σ (0 : Fin 2) ≫ γ)
    (by rw [δ_assoc δ_two_σ_zero, h₃, hy, ← k₁, constPath, ← k₃, Category.assoc,
      Category.assoc])
    (by rw [δ_assoc δ_zero_σ_zero, Category.id_comp, k₃])
  refine ⟨stdSimplex.δ (1 : Fin 3) ≫ τ, ?_, ?_, ?_⟩
  · rw [δ_assoc vertex_zero, Category.assoc, t₂, h₁]
  · rw [δ_assoc vertex_two, Category.assoc, t₀, k₂]
  · rw [Category.assoc, t, δ_assoc δ_one_σ_zero, Category.id_comp]

/-- The sources of two edges over the same path with the same target are joined by an edge over a
constant path. -/
theorem of_common_target [Fibration r] (h : PathOver r γ x z) (h' : PathOver r γ y z) :
    PathOver r (constPath (x ≫ r)) x y := by
  obtain ⟨e, h₁, h₂, h₃⟩ := h
  obtain ⟨f, k₁, k₂, k₃⟩ := h'
  obtain ⟨τ, t₁, t₀, t⟩ := exists_horn₂₂_lift r (h₂.trans k₂.symm) (stdSimplex.σ (0 : Fin 2) ≫ γ)
    (by rw [δ_assoc δ_one_σ_zero, Category.id_comp, h₃])
    (by rw [δ_assoc δ_zero_σ_zero, Category.id_comp, k₃])
  refine ⟨stdSimplex.δ (2 : Fin 3) ≫ τ, ?_, ?_, ?_⟩
  · rw [δ_assoc vertex_zero.symm, Category.assoc, t₁, h₁]
  · rw [δ_assoc vertex_one, Category.assoc, t₀, k₁]
  · rw [Category.assoc, t, δ_assoc δ_two_σ_zero, ← h₁, Category.assoc, Category.assoc, h₃]

theorem symm_const [Fibration r] (h : PathOver r (constPath (x ≫ r)) x y) :
    PathOver r (constPath (y ≫ r)) y x := by
  have hy : x ≫ r = y ≫ r := by
    obtain ⟨e, h₁, h₂, h₃⟩ := h
    rw [← h₂, Category.assoc, h₃, ← Category.assoc, δ_zero_σ, Category.id_comp]
  exact of_common_target (hy ▸ refl y) h

end PathOver

/-- A Kan fibration lifts an edge of the base with a prescribed target. -/
theorem exists_pathOver_of_target (r : Q ⟶ M) [Fibration r] {γ : (Δ[1] : SSet.{u}) ⟶ M}
    {y : (Δ[0] : SSet.{u}) ⟶ Q} (h : stdSimplex.δ (0 : Fin 2) ≫ γ = y ≫ r) :
    ∃ x, PathOver r γ x y := by
  have : IsRightFibration r := fun n i hi ↦
    (SSet.modelCategoryQuillen.fibration_iff r).1 inferInstance _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
  have := rightAnodyneExtensions_terminalEndpoint r
    ((isRightFibration_iff_rightFibrations r).1 this)
  have sq : CommSq y (stdSimplex.δ (0 : Fin 2)) r γ := ⟨h.symm⟩
  exact ⟨_, sq.lift, rfl, sq.fac_left, sq.fac_right⟩

/-- A trivial Kan fibration lifts an edge of the base with prescribed endpoints. -/
theorem pathOver_of_trivialKanFibrations {r : Q ⟶ M} (hr : trivialKanFibrations r)
    {γ : (Δ[1] : SSet.{u}) ⟶ M} {x y : (Δ[0] : SSet.{u}) ⟶ Q}
    (h₁ : stdSimplex.δ (1 : Fin 2) ≫ γ = x ≫ r) (h₀ : stdSimplex.δ (0 : Fin 2) ≫ γ = y ≫ r) :
    PathOver r γ x y := by
  let b := boundaryOneOfVertices (SSet.yonedaEquiv x) (SSet.yonedaEquiv y)
  have face (i : Fin 2) : boundary.ι i ≫ b = if i = 0 then y else x :=
    boundaryOneOfVertices_face x y i
  have : HasLiftingProperty (boundary 1).ι r := (trivialKanFibrations_iff _).1 hr 1
  have sq : CommSq b (boundary 1).ι r γ := ⟨by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, face, ← Category.assoc, boundary.ι_ι]
    fin_cases i
    · exact h₀.symm
    · exact h₁.symm⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← boundary.ι_ι, Category.assoc, sq.fac_left, face]
    rfl
  · rw [← boundary.ι_ι, Category.assoc, sq.fac_left, face]
    rfl

/-! ### Fibres -/

private theorem pathOver_terminal_iff {K : SSet.{u}} [K.KanComplex] (x y : (Δ[0] : SSet.{u}) ⟶ K) :
    (∃ e : (Δ[1] : SSet.{u}) ⟶ K, stdSimplex.δ (1 : Fin 2) ≫ e = x ∧
      stdSimplex.δ (0 : Fin 2) ≫ e = y) ↔
      toKanHomotopyCategory.map x = toKanHomotopyCategory.map y := by
  constructor
  · rintro ⟨e, rfl, rfl⟩
    have h (i : Fin 2) : toKanHomotopyCategory.map (stdSimplex.δ i ≫ e) =
        localizedSimplexEquiv toKanHomotopyCategory ⦋0⦌ K
          (π₀.mk (K.δ i (SSet.yonedaEquiv e))) := by
      rw [localizedSimplexEquiv_vertex, ← stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.symm_apply_apply]
    rw [h, h]
    exact congrArg _ (π₀.sound (Edge.mk (SSet.yonedaEquiv e) rfl rfl))
  · intro h
    let r : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from K
    have : Fibration r := (isFibrant_iff_of_isTerminal r stdSimplex.isTerminalObj₀).1 inferInstance
    have h' : π₀.mk (SSet.yonedaEquiv x) = π₀.mk (SSet.yonedaEquiv y) := by
      apply (localizedSimplexEquiv toKanHomotopyCategory ⦋0⦌ K).injective
      rw [localizedSimplexEquiv_vertex, localizedSimplexEquiv_vertex, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, h]
    have key {x y : K _⦋0⦌} (h : Relation.EqvGen π₀Rel x y) (w : (Δ[0] : SSet.{u}) ⟶ Δ[0]) :
        PathOver r (constPath w) (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y) := by
      have hw (w w' : (Δ[0] : SSet.{u}) ⟶ Δ[0]) : constPath w = constPath w' :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      induction h with
      | rel x y e =>
        obtain ⟨e⟩ := e
        exact ⟨SSet.yonedaEquiv.symm e.edge, by rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq],
          by rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq],
          stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      | refl x =>
        rw [hw w (SSet.yonedaEquiv.symm x ≫ r)]
        exact PathOver.refl _
      | symm x y _ h =>
        rw [hw w (SSet.yonedaEquiv.symm x ≫ r)] at h
        rw [hw w (SSet.yonedaEquiv.symm y ≫ r)]
        exact h.symm_const
      | trans x y z _ _ h h' =>
        rw [hw w (SSet.yonedaEquiv.symm y ≫ r)] at h'
        exact h.trans_const h'
    obtain ⟨e, h₁, h₂, -⟩ := key ((π₀.mk_eq_mk_iff _ _).1 h') (𝟙 _)
    exact ⟨e, by rw [h₁, Equiv.symm_apply_apply], by rw [h₂, Equiv.symm_apply_apply]⟩

/-- Two points of a fibre of a Kan fibration are joined by an edge over the constant path if and
only if they lie in the same path component of the fibre. -/
theorem pathOver_iff_map_eq {r : Q ⟶ M} [Fibration r] {w : (Δ[0] : SSet.{u}) ⟶ M}
    [(pullback r w).KanComplex] (P P' : (Δ[0] : SSet.{u}) ⟶ pullback r w) :
    PathOver r (constPath w) (P ≫ pullback.fst r w) (P' ≫ pullback.fst r w) ↔
      toKanHomotopyCategory.map P = toKanHomotopyCategory.map P' := by
  have hs (P : (Δ[0] : SSet.{u}) ⟶ pullback r w) : P ≫ pullback.snd r w = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← pathOver_terminal_iff]
  constructor
  · rintro ⟨e, h₁, h₂, h₃⟩
    refine ⟨pullback.lift e (stdSimplex.σ (0 : Fin 1)) h₃, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, h₁]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, h₂]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rintro ⟨e, rfl, rfl⟩
    refine ⟨e ≫ pullback.fst r w, (Category.assoc _ _ _).symm, (Category.assoc _ _ _).symm, ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ w) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- An equivalence of Kan complexes meets every path component. -/
theorem exists_map_eq_of_categoricalEquivalences {K L : SSet.{u}} [K.KanComplex] [L.KanComplex]
    {f : K ⟶ L} (hf : categoricalEquivalences f) (y : (Δ[0] : SSet.{u}) ⟶ L) :
    ∃ x : (Δ[0] : SSet.{u}) ⟶ K,
      toKanHomotopyCategory.map (x ≫ f) = toKanHomotopyCategory.map y := by
  have : IsIso (toKanHomotopyCategory.map f) := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hf)
  obtain ⟨c, hc⟩ := (localizedSimplexEquiv toKanHomotopyCategory ⦋0⦌ K).surjective
    (toKanHomotopyCategory.map y ≫ inv (toKanHomotopyCategory.map f))
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  refine ⟨SSet.yonedaEquiv.symm x, ?_⟩
  rw [Functor.map_comp, ← localizedSimplexEquiv_vertex]
  exact (congrArg (· ≫ _) hc).trans (by simp)

end HigherToposTheory
