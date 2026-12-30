module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

import HigherToposTheory.Chapter5.ArrowLimits
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-!
# Fibrewise path components of a Kan fibration

Let `p : Y ⟶ X` be a Kan fibration of simplicial sets. Two vertices of `Y` lie in the same *fibre
component* (`SameFibreComponent p`) if they are joined by a zigzag of edges of `Y` lying over
degenerate edges of `X`, that is, if they lie in the same path component of a fibre of `p`. We
construct the simplicial set `fibrewiseComponents p` of fibrewise path components: its `n`-simplices
are the `n`-simplices of `Y` modulo the relation which identifies `y` and `y'` when `p y = p y'` and
corresponding vertices of `y` and `y'` lie in the same fibre component. It comes with a quotient map
`fibrewiseComponentsMap p : Y ⟶ fibrewiseComponents p` and a projection
`fibrewiseComponentsProj p : fibrewiseComponents p ⟶ X` whose composite is `p`.

This is the fibrewise version of the discrete space on the path components of a Kan complex
(`HigherToposTheory.Chapter6.SpacesZeroTruncation`), used to describe the `0`-truncation of a Kan
fibration in the slice of the ∞-category of spaces over its base
(`HigherToposTheory.Chapter6.SpacesRelativeZeroTruncation`; HTT Proposition 5.5.6.18 in the slice
∞-topos, as used in HTT §6.5.1).

## Main results

- `SameFibreComponent.tgt` and `SameFibreComponent.src`: transport of fibre components along an edge
  of `X`. Two lifts of the same edge with sources in the same fibre component have targets in the
  same fibre component, and conversely.
- `fibrewiseComponents_hom_ext`: two maps from a connected simplicial set to
  `fibrewiseComponents p` which lie over the same map to `X` and agree at one vertex are equal.
- `fibration_fibrewiseComponentsProj`: the projection is a Kan fibration.
- `hasLiftingProperty_boundary_fibrewiseComponentsProj`: it has the right lifting property against
  `∂Δ[k] ⟶ Δ[k]` for `k ≥ 2`, so its fibres are homotopy discrete.
- `hasLiftingProperty_boundary_zero_fibrewiseComponentsMap` and
  `hasLiftingProperty_boundary_one_fibrewiseComponentsMap`: the quotient map has the right lifting
  property against `∂Δ[0] ⟶ Δ[0]` and `∂Δ[1] ⟶ Δ[1]`.
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory


variable {X Y : SSet.{u}}

private theorem map_apply_congr {S : SSet.{u}} {m n : SimplexCategory} {f g : m ⟶ n} (h : f = g)
    (x : S.obj (op n)) : S.map f.op x = S.map g.op x := by rw [h]

private theorem map_apply_eq_self {S : SSet.{u}} {n : SimplexCategory} {f : n ⟶ n} (h : f = 𝟙 n)
    (x : S.obj (op n)) : S.map f.op x = x := by
  subst h; simp

macro "fibrewise_simplicial_id" : tactic => `(tactic| (
  simp only [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp_apply, ← op_comp]
  first
    | exact map_apply_congr (by ext i; fin_cases i <;> rfl) _
    | exact map_apply_eq_self (by ext i; fin_cases i <;> rfl) _
    | exact (map_apply_eq_self (by ext i; fin_cases i <;> rfl) _).symm))

theorem exists_lift_horn_two (p : Y ⟶ X) [Fibration p] (i : Fin 3)
    (s : ∀ j : Fin 3, j ≠ i → Y _⦋1⦌)
    (hs : ∀ (j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      Y.δ (k.pred (Fin.ne_zero_of_lt hjk)) (s j hj) =
        Y.δ (j.castPred (Fin.ne_last_of_lt hjk)) (s k hk))
    (σ : X _⦋2⦌) (hσ : ∀ j hj, p.app _ (s j hj) = X.δ j σ) :
    ∃ τ : Y _⦋2⦌, (∀ j hj, Y.δ j τ = s j hj) ∧ p.app _ τ = σ := by
  have hf : horn.IsCompatible (fun j hj ↦ yonedaEquiv.symm (s j hj)) := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, hs j k hj hk hjk]
  obtain ⟨φ, h₁, h₂⟩ := hf.exists_lift p (yonedaEquiv.symm σ) (fun j hj ↦ by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← hσ, yonedaEquiv_symm_comp])
  refine ⟨yonedaEquiv φ, fun j hj ↦ ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]


variable (p : Y ⟶ X)

theorem exists_lift_horn₂₀ [Fibration p] {e₀₁ e₀₂ : Y _⦋1⦌} (h : Y.δ 1 e₀₁ = Y.δ 1 e₀₂)
    {σ : X _⦋2⦌} (h₂ : p.app _ e₀₁ = X.δ 2 σ) (h₁ : p.app _ e₀₂ = X.δ 1 σ) :
    ∃ τ : Y _⦋2⦌, Y.δ 2 τ = e₀₁ ∧ Y.δ 1 τ = e₀₂ ∧ p.app _ τ = σ := by
  obtain ⟨τ, hτ, hp⟩ := exists_lift_horn_two p 0 (fun j _ ↦ ![e₀₁, e₀₂, e₀₁] j)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k
      all_goals first
        | exact absurd hjk (by decide)
        | exact (hj rfl).elim
        | simpa using h
        | simpa using h.symm) σ
    (by intro j hj; fin_cases j <;> simp_all)
  exact ⟨τ, hτ 2 (by decide), hτ 1 (by decide), hp⟩

theorem exists_lift_horn₂₁ [Fibration p] {e₀₁ e₁₂ : Y _⦋1⦌} (h : Y.δ 0 e₀₁ = Y.δ 1 e₁₂)
    {σ : X _⦋2⦌} (h₂ : p.app _ e₀₁ = X.δ 2 σ) (h₀ : p.app _ e₁₂ = X.δ 0 σ) :
    ∃ τ : Y _⦋2⦌, Y.δ 2 τ = e₀₁ ∧ Y.δ 0 τ = e₁₂ ∧ p.app _ τ = σ := by
  obtain ⟨τ, hτ, hp⟩ := exists_lift_horn_two p 1 (fun j _ ↦ ![e₁₂, e₁₂, e₀₁] j)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k
      all_goals first
        | exact absurd hjk (by decide)
        | exact (hj rfl).elim
        | exact (hk rfl).elim
        | simpa using h
        | simpa using h.symm) σ
    (by intro j hj; fin_cases j <;> simp_all)
  exact ⟨τ, hτ 2 (by decide), hτ 0 (by decide), hp⟩

theorem exists_lift_horn₂₂ [Fibration p] {e₀₂ e₁₂ : Y _⦋1⦌} (h : Y.δ 0 e₀₂ = Y.δ 0 e₁₂)
    {σ : X _⦋2⦌} (h₁ : p.app _ e₀₂ = X.δ 1 σ) (h₀ : p.app _ e₁₂ = X.δ 0 σ) :
    ∃ τ : Y _⦋2⦌, Y.δ 1 τ = e₀₂ ∧ Y.δ 0 τ = e₁₂ ∧ p.app _ τ = σ := by
  obtain ⟨τ, hτ, hp⟩ := exists_lift_horn_two p 2 (fun j _ ↦ ![e₁₂, e₀₂, e₀₂] j)
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k
      all_goals first
        | exact absurd hjk (by decide)
        | exact (hk rfl).elim
        | simpa using h
        | simpa using h.symm) σ
    (by intro j hj; fin_cases j <;> simp_all)
  exact ⟨τ, hτ 1 (by decide), hτ 0 (by decide), hp⟩


/-- A vertical edge from `u` to `v`: an edge of `Y` over a degenerate edge of `X`. -/
@[expose] def VerticalEdgeRel (u v : Y _⦋0⦌) : Prop :=
  ∃ e : Y _⦋1⦌, Y.δ 1 e = u ∧ Y.δ 0 e = v ∧ p.app _ e = X.σ 0 (p.app _ u)

/-- Two points of `Y` lie in the same path component of a fibre of `p`. -/
@[expose] def SameFibreComponent : Y _⦋0⦌ → Y _⦋0⦌ → Prop := Relation.EqvGen (VerticalEdgeRel p)

variable {p}

theorem VerticalEdgeRel.app_eq {u v : Y _⦋0⦌} (h : VerticalEdgeRel p u v) :
    p.app _ u = p.app _ v := by
  obtain ⟨e, rfl, rfl, he⟩ := h
  rw [δ_naturality_apply, δ_naturality_apply, he]
  fibrewise_simplicial_id

theorem SameFibreComponent.app_eq {u v : Y _⦋0⦌} (h : SameFibreComponent p u v) :
    p.app _ u = p.app _ v := by
  induction h with
  | rel _ _ h => exact h.app_eq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

section Construction

variable (p) in
/-- Two `n`-simplices of `Y` are fibrewise equivalent if they lie over the same simplex of `X`
and their vertices lie in the same fibre components. -/
@[expose] def fibrewiseSetoid (n : SimplexCategory) : Setoid (Y.obj (op n)) where
  r y y' := p.app _ y = p.app _ y' ∧ ∀ i : Fin (n.len + 1),
    SameFibreComponent p (Y.map (SimplexCategory.const ⦋0⦌ n i).op y)
      (Y.map (SimplexCategory.const ⦋0⦌ n i).op y')
  iseqv :=
    ⟨fun _ ↦ ⟨rfl, fun _ ↦ .refl _⟩, fun h ↦ ⟨h.1.symm, fun i ↦ .symm _ _ (h.2 i)⟩,
      fun h h' ↦ ⟨h.1.trans h'.1, fun i ↦ .trans _ _ _ (h.2 i) (h'.2 i)⟩⟩

theorem fibrewiseSetoid_map {n m : SimplexCategory} (θ : m ⟶ n) {y y' : Y.obj (op n)}
    (h : fibrewiseSetoid p n y y') : fibrewiseSetoid p m (Y.map θ.op y) (Y.map θ.op y') := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h.1]
  · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
      SimplexCategory.const_comp]
    exact h.2 _

variable (p) in
/-- **The fibrewise path components of `p : Y ⟶ X`.** Its `n`-simplices are the `n`-simplices of
`Y` up to fibrewise equivalence. -/
@[expose] def fibrewiseComponents : SSet.{u} where
  obj n := Quotient (fibrewiseSetoid p n.unop)
  map θ := ↾(Quotient.map (Y.map θ) fun _ _ h ↦ fibrewiseSetoid_map θ.unop h)
  map_id n := by
    ext y
    induction y using Quotient.inductionOn
    simp [Quotient.map_mk]
  map_comp θ θ' := by
    ext y
    induction y using Quotient.inductionOn
    simp [Quotient.map_mk]


variable (p) in
/-- The quotient map from `Y` to its fibrewise path components. -/
@[expose] def fibrewiseComponentsMap : Y ⟶ fibrewiseComponents p where
  app n := ↾(Quotient.mk (fibrewiseSetoid p n.unop))
  naturality _ _ _ := rfl

variable (p) in
/-- The projection of the fibrewise path components to the base. -/
@[expose] def fibrewiseComponentsProj : fibrewiseComponents p ⟶ X where
  app n := ↾(Quotient.lift (p.app n) fun _ _ h ↦ h.1)
  naturality n m θ := by
    ext y
    induction y using Quotient.inductionOn
    exact NatTrans.naturality_apply p θ _

@[reassoc (attr := simp)]
theorem fibrewiseComponentsMap_proj :
    fibrewiseComponentsMap p ≫ fibrewiseComponentsProj p = p := rfl

theorem fibrewiseComponentsMap_app_eq_iff {n : SimplexCategory} (y y' : Y.obj (op n)) :
    (fibrewiseComponentsMap p).app _ y = (fibrewiseComponentsMap p).app _ y' ↔
      fibrewiseSetoid p n y y' :=
  Quotient.eq

theorem fibrewiseComponentsMap_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((fibrewiseComponentsMap p).app n) :=
  Quotient.mk_surjective

theorem fibrewiseComponentsMap_app_zero_eq_iff (u v : Y _⦋0⦌) :
    (fibrewiseComponentsMap p).app _ u = (fibrewiseComponentsMap p).app _ v ↔
      SameFibreComponent p u v := by
  rw [fibrewiseComponentsMap_app_eq_iff]
  have h (w : Y _⦋0⦌) : Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op w = w := by
    rw [SimplexCategory.const_eq_id]; simp
  refine ⟨fun H ↦ by simpa only [h] using H.2 0, fun H ↦ ⟨H.app_eq, fun i ↦ ?_⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  simpa only [h] using H


theorem fibrewiseComponentsProj_app_map (n : SimplexCategoryᵒᵖ) (y : Y.obj n) :
    (fibrewiseComponentsProj p).app n ((fibrewiseComponentsMap p).app n y) = p.app n y := rfl

theorem app_eq_app_of_comp_eq {K : SSet.{u}} {f g : K ⟶ fibrewiseComponents p}
    (h : f ≫ fibrewiseComponentsProj p = g ≫ fibrewiseComponentsProj p) {n : SimplexCategoryᵒᵖ}
    {z : K.obj n} {y y' : Y.obj n} (hy : (fibrewiseComponentsMap p).app n y = f.app n z)
    (hy' : (fibrewiseComponentsMap p).app n y' = g.app n z) : p.app n y = p.app n y' := by
  have := congrArg (fun φ ↦ φ.app n z) h
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ← hy, ← hy',
    fibrewiseComponentsProj_app_map] at this
  exact this

end Construction

section Fibres

noncomputable section


private theorem hom_zero_ext' {n : SimplexCategory} (f g : n ⟶ ⦋0⦌) : f = g := by
  ext i
  have h₁ := (f.toOrderHom i).isLt
  have h₂ := (g.toOrderHom i).isLt
  simp only [SimplexCategory.len_mk] at h₁ h₂
  omega

private theorem map_hom_zero_apply {S : SSet.{u}} {n : SimplexCategory} (f g : n ⟶ ⦋0⦌)
    (x : S _⦋0⦌) : S.map f.op x = S.map g.op x := by rw [hom_zero_ext' f g]

/-- A commutative square of simplicial sets which is a pullback in each degree is a pullback. -/
theorem isPullback_of_isPullback_app {P A B C : SSet.{u}} {t : P ⟶ A} {l : P ⟶ B} {r : A ⟶ C}
    {b : B ⟶ C}
    (w : t ≫ r = l ≫ b) (h : ∀ n, IsPullback (t.app n) (l.app n) (r.app n) (b.app n)) :
    IsPullback t l r b :=
  IsPullback.of_isLimit' ⟨w⟩ (evaluationJointlyReflectsLimits _ fun n ↦
    (isLimitMapConePullbackConeEquiv ((evaluation _ _).obj n) w).symm (h n).isLimit)


variable (p) in
/-- The fibre of `p` over a vertex `z` of `X`. -/
abbrev simplicialFibre (z : X _⦋0⦌) : SSet.{u} := pullback p (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)

/-- The vertex of the fibre over `z` given by a vertex of `Y` over `z`. -/
def fibreVertex {z : X _⦋0⦌} (u : Y _⦋0⦌) (hu : p.app _ u = z) :
    (simplicialFibre p z) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm u) (𝟙 _) (by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_zero, hu, Category.id_comp]))

theorem fibre_app_fst {z : X _⦋0⦌} (w : (simplicialFibre p z) _⦋0⦌) :
    p.app _ ((pullback.fst p (SSet.const z)).app _ w) = z := by
  have := congrArg (fun φ ↦ φ.app _ w) (pullback.condition (f := p) (g := SSet.const z))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at this
  rw [this]
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
  rw [SimplexCategory.const_eq_id]
  simp

theorem fibreVertex_fst {z : X _⦋0⦌} (w : (simplicialFibre p z) _⦋0⦌) :
    fibreVertex ((pullback.fst p (SSet.const z)).app _ w) (fibre_app_fst w) = w := by
  apply SSet.yonedaEquiv.symm.injective
  rw [fibreVertex, Equiv.symm_apply_apply]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, yonedaEquiv_symm_comp]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem fst_fibreVertex {z : X _⦋0⦌} (u : Y _⦋0⦌) (hu : p.app _ u = z) :
    (pullback.fst p (SSet.const z)).app _ (fibreVertex u hu) = u := by
  rw [fibreVertex, ← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem π₀_mk_fibreVertex_eq {z : X _⦋0⦌} {u v : Y _⦋0⦌} (h : SameFibreComponent p u v)
    (hu : p.app _ u = z) (hv : p.app _ v = z) :
    π₀.mk (fibreVertex u hu) = π₀.mk (fibreVertex v hv) := by
  induction h with
  | rel u v h =>
    obtain ⟨e, h₁, h₀, he⟩ := h
    have hE : yonedaEquiv.symm e ≫ p = SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const z := by
      rw [yonedaEquiv_symm_comp, comp_const, he, hu]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact map_hom_zero_apply (SimplexCategory.σ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) z
    let E := yonedaEquiv (pullback.lift _ _ hE)
    refine π₀.sound (Edge.mk E ?_ ?_)
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, fibreVertex,
        Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
          stdSimplex.δ_comp_yonedaEquiv_symm,
          h₁]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, fibreVertex,
        Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
          stdSimplex.δ_comp_yonedaEquiv_symm,
          h₀]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  | refl => rfl
  | symm u v h ih => exact (ih hv hu).symm
  | trans u v w h h' ih ih' =>
    have hv' : p.app _ v = z := (SameFibreComponent.app_eq h).symm.trans hu
    exact (ih hu hv').trans (ih' hv' hv)


theorem fibre_app_fst_app {z : X _⦋0⦌} (n : SimplexCategoryᵒᵖ) (w : (simplicialFibre p z).obj n) :
    p.app n ((pullback.fst p (SSet.const z)).app n w) =
      X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op z := by
  have := congrArg (fun φ ↦ φ.app n w) (pullback.condition (f := p) (g := SSet.const z))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at this
  exact this

variable (p) in
/-- The vertex of the fibrewise path components given by a path component of the fibre. -/
@[expose] def fibreComponentsVertex (z : X _⦋0⦌) :
    π₀ (simplicialFibre p z) → (fibrewiseComponents p) _⦋0⦌ :=
  π₀.lift (fun w ↦ (fibrewiseComponentsMap p).app _ ((pullback.fst p (SSet.const z)).app _ w))
    fun w w' e ↦ (fibrewiseComponentsMap_app_zero_eq_iff _ _).2 (.rel _ _
      ⟨(pullback.fst p (SSet.const z)).app _ e.edge, by rw [← δ_naturality_apply, e.src_eq],
        by rw [← δ_naturality_apply, e.tgt_eq], by
          rw [fibre_app_fst_app, fibre_app_fst]
          exact map_hom_zero_apply _ (SimplexCategory.σ 0) z⟩)

theorem fibreComponentsVertex_mk {z : X _⦋0⦌} (w : (simplicialFibre p z) _⦋0⦌) :
    fibreComponentsVertex p z (π₀.mk w) =
      (fibrewiseComponentsMap p).app _ ((pullback.fst p (SSet.const z)).app _ w) :=
  rfl

theorem fibreComponentsVertex_injective (z : X _⦋0⦌) :
    Function.Injective (fibreComponentsVertex p z) := by
  intro c c' h
  induction c using π₀.rec with | _ w
  induction c' using π₀.rec with | _ w'
  rw [fibreComponentsVertex_mk, fibreComponentsVertex_mk,
    fibrewiseComponentsMap_app_zero_eq_iff] at h
  rw [← fibreVertex_fst w, ← fibreVertex_fst w']
  exact π₀_mk_fibreVertex_eq h _ _

variable (p) in
/-- The inclusion of the discrete simplicial set on the path components of the fibre over `z` into
the fibrewise path components. -/
def fibreComponentsInclusion (z : X _⦋0⦌) :
    (SimplicialObject.const (Type u)).obj (π₀ (simplicialFibre p z)) ⟶ fibrewiseComponents p where
  app n := ↾fun c ↦ (fibrewiseComponents p).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
    (fibreComponentsVertex p z c)
  naturality n m θ := by
    ext c
    change (fibrewiseComponents p).map (SimplexCategory.const m.unop ⦋0⦌ 0).op _ =
      (fibrewiseComponents p).map θ ((fibrewiseComponents p).map _ _)
    rw [← Functor.map_comp_apply]
    exact congrArg (fun f ↦ (fibrewiseComponents p).map f.op (fibreComponentsVertex p z c))
      (hom_zero_ext' _ _)

/-- **The fibres of the fibrewise path components are discrete.** The fibre of
`fibrewiseComponentsProj p` over a vertex `z` of `X` is the discrete simplicial set on the path
components of the fibre of `p` over `z`. -/
theorem isPullback_fibreComponentsInclusion (z : X _⦋0⦌) :
    IsPullback (fibreComponentsInclusion p z) (SSet.stdSimplex.isTerminalObj₀.from _)
      (fibrewiseComponentsProj p) (SSet.const z) := by
  have w : fibreComponentsInclusion p z ≫ fibrewiseComponentsProj p =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const z := by
    ext n c
    induction c using π₀.rec with | _ w
    change (fibrewiseComponentsProj p).app n ((fibrewiseComponents p).map _
      ((fibrewiseComponentsMap p).app _ _)) = X.map _ z
    rw [NatTrans.naturality_apply, fibrewiseComponentsProj_app_map, fibre_app_fst]
  refine isPullback_of_isPullback_app w fun n ↦
    (Types.isPullback_iff _ _ _ _).2 ⟨congr_app w n, ?_, ?_⟩
  · rintro c c' ⟨h, -⟩
    apply fibreComponentsVertex_injective z
    have := congrArg ((fibrewiseComponents p).map (SimplexCategory.const ⦋0⦌ n.unop 0).op) h
    change (fibrewiseComponents p).map _ ((fibrewiseComponents p).map _ _) =
      (fibrewiseComponents p).map _ ((fibrewiseComponents p).map _ _) at this
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
      hom_zero_ext' (_ ≫ _) (𝟙 _)] at this
    simpa using this
  · intro x₂ x₃ hx
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ k => ?_
    obtain ⟨y, rfl⟩ := fibrewiseComponentsMap_surjective (p := p) _ x₂
    have hy : p.app _ y = X.map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op z := hx
    have hu : p.app _ (Y.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op y) = z := by
      rw [NatTrans.naturality_apply, hy, ← Functor.map_comp_apply, ← op_comp,
        hom_zero_ext' (_ ≫ _) (𝟙 _)]
      simp
    refine ⟨π₀.mk (fibreVertex _ hu), ?_,
      stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩
    change (fibrewiseComponents p).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op
      (fibreComponentsVertex p z (π₀.mk _)) = _
    rw [fibreComponentsVertex_mk, fst_fibreVertex, ← NatTrans.naturality_apply,
      fibrewiseComponentsMap_app_eq_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [NatTrans.naturality_apply, hu, hy]
    · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        hom_zero_ext' (_ ≫ _) (𝟙 _)]
      rw [Category.id_comp]
      refine .rel _ _ ⟨Y.map (SimplexCategory.mkOfLe 0 i (Fin.zero_le i)).op y, ?_, ?_, ?_⟩
      · change Y.map _ (Y.map _ y) = _
        rw [← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun f : ⦋0⦌ ⟶ ⦋k⦌ ↦ Y.map f.op y) (by ext j; fin_cases j; rfl)
      · change Y.map _ (Y.map _ y) = _
        rw [← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun f : ⦋0⦌ ⟶ ⦋k⦌ ↦ Y.map f.op y) (by ext j; fin_cases j; rfl)
      · rw [NatTrans.naturality_apply, hy, hu, ← Functor.map_comp_apply, ← op_comp]
        exact map_hom_zero_apply _ _ z

/-- The fibre of the projection of the fibrewise path components over `z` is the discrete
simplicial set on the path components of the fibre of `p` over `z`. -/
def fibrewiseComponentsFibreIso (z : X _⦋0⦌) :
    pullback (fibrewiseComponentsProj p) (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X) ≅
      (SimplicialObject.const (Type u)).obj (π₀ (simplicialFibre p z)) :=
  (isPullback_fibreComponentsInclusion z).isoPullback.symm

end

end Fibres

variable [Fibration p]

/-- Moving the target of a lift of an edge along a vertical edge. -/
theorem exists_lift_tgt_of_verticalEdgeRel {e : Y _⦋1⦌} {v' : Y _⦋0⦌}
    (h : VerticalEdgeRel p (Y.δ 0 e) v' ∨ VerticalEdgeRel p v' (Y.δ 0 e)) :
    ∃ e' : Y _⦋1⦌, Y.δ 1 e' = Y.δ 1 e ∧ Y.δ 0 e' = v' ∧ p.app _ e' = p.app _ e := by
  rcases h with ⟨γ, hγ₁, hγ₀, hγ⟩ | ⟨γ, hγ₁, hγ₀, hγ⟩
  · obtain ⟨τ, h₂, h₀, hτ⟩ := exists_lift_horn₂₁ p (e₀₁ := e) (e₁₂ := γ) hγ₁.symm
      (σ := X.σ 1 (p.app _ e)) (by fibrewise_simplicial_id) (by
        rw [hγ, δ_naturality_apply]; fibrewise_simplicial_id)
    refine ⟨Y.δ 1 τ, ?_, ?_, ?_⟩
    · rw [← h₂]; fibrewise_simplicial_id
    · rw [← hγ₀, ← h₀]; fibrewise_simplicial_id
    · rw [δ_naturality_apply, hτ]; fibrewise_simplicial_id
  · have hv : p.app _ v' = p.app _ (Y.δ 0 e) := VerticalEdgeRel.app_eq (p := p) ⟨γ, hγ₁, hγ₀, hγ⟩
    obtain ⟨τ, h₁, h₀, hτ⟩ := exists_lift_horn₂₂ p (e₀₂ := e) (e₁₂ := γ) hγ₀.symm
      (σ := X.σ 1 (p.app _ e)) (by fibrewise_simplicial_id) (by
        rw [hγ, hv, δ_naturality_apply]; fibrewise_simplicial_id)
    refine ⟨Y.δ 2 τ, ?_, ?_, ?_⟩
    · rw [← h₁]; fibrewise_simplicial_id
    · rw [← hγ₁, ← h₀]; fibrewise_simplicial_id
    · rw [δ_naturality_apply, hτ]; fibrewise_simplicial_id

/-- Moving the source of a lift of an edge along a vertical edge. -/
theorem exists_lift_src_of_verticalEdgeRel {e : Y _⦋1⦌} {u' : Y _⦋0⦌}
    (h : VerticalEdgeRel p (Y.δ 1 e) u' ∨ VerticalEdgeRel p u' (Y.δ 1 e)) :
    ∃ e' : Y _⦋1⦌, Y.δ 1 e' = u' ∧ Y.δ 0 e' = Y.δ 0 e ∧ p.app _ e' = p.app _ e := by
  rcases h with ⟨γ, hγ₁, hγ₀, hγ⟩ | ⟨γ, hγ₁, hγ₀, hγ⟩
  · obtain ⟨τ, h₂, h₁, hτ⟩ := exists_lift_horn₂₀ p (e₀₁ := γ) (e₀₂ := e) hγ₁
      (σ := X.σ 0 (p.app _ e)) (by
        rw [hγ, δ_naturality_apply]; fibrewise_simplicial_id) (by fibrewise_simplicial_id)
    refine ⟨Y.δ 0 τ, ?_, ?_, ?_⟩
    · rw [← hγ₀, ← h₂]; fibrewise_simplicial_id
    · rw [← h₁]; fibrewise_simplicial_id
    · rw [δ_naturality_apply, hτ]; fibrewise_simplicial_id
  · have hu : p.app _ u' = p.app _ (Y.δ 1 e) := VerticalEdgeRel.app_eq (p := p) ⟨γ, hγ₁, hγ₀, hγ⟩
    obtain ⟨τ, h₂, h₀, hτ⟩ := exists_lift_horn₂₁ p (e₀₁ := γ) (e₁₂ := e) hγ₀
      (σ := X.σ 0 (p.app _ e)) (by
        rw [hγ, hu, δ_naturality_apply]; fibrewise_simplicial_id) (by fibrewise_simplicial_id)
    refine ⟨Y.δ 1 τ, ?_, ?_, ?_⟩
    · rw [← hγ₁, ← h₂]; fibrewise_simplicial_id
    · rw [← h₀]; fibrewise_simplicial_id
    · rw [δ_naturality_apply, hτ]; fibrewise_simplicial_id

/-- Two lifts of an edge with the same target have vertically connected sources. -/
theorem verticalEdgeRel_src_of_tgt_eq {e e' : Y _⦋1⦌} (h : Y.δ 0 e = Y.δ 0 e')
    (hp : p.app _ e = p.app _ e') : VerticalEdgeRel p (Y.δ 1 e) (Y.δ 1 e') := by
  obtain ⟨τ, h₁, h₀, hτ⟩ := exists_lift_horn₂₂ p (e₀₂ := e) (e₁₂ := e') h
    (σ := X.σ 0 (p.app _ e)) (by fibrewise_simplicial_id) (by rw [hp]; fibrewise_simplicial_id)
  refine ⟨Y.δ 2 τ, ?_, ?_, ?_⟩
  · rw [← h₁]; fibrewise_simplicial_id
  · rw [← h₀]; fibrewise_simplicial_id
  · rw [δ_naturality_apply, hτ, δ_naturality_apply]; fibrewise_simplicial_id

/-- Two lifts of an edge with the same source have vertically connected targets. -/
theorem verticalEdgeRel_tgt_of_src_eq {e e' : Y _⦋1⦌} (h : Y.δ 1 e = Y.δ 1 e')
    (hp : p.app _ e = p.app _ e') : VerticalEdgeRel p (Y.δ 0 e) (Y.δ 0 e') := by
  obtain ⟨τ, h₂, h₁, hτ⟩ := exists_lift_horn₂₀ p (e₀₁ := e) (e₀₂ := e') h
    (σ := X.σ 1 (p.app _ e)) (by fibrewise_simplicial_id) (by rw [hp]; fibrewise_simplicial_id)
  refine ⟨Y.δ 0 τ, ?_, ?_, ?_⟩
  · rw [← h₂]; fibrewise_simplicial_id
  · rw [← h₁]; fibrewise_simplicial_id
  · rw [δ_naturality_apply, hτ, δ_naturality_apply]; fibrewise_simplicial_id


/-- Moving the target of a lift of an edge within a fibre component. -/
theorem exists_lift_tgt {e : Y _⦋1⦌} {v' : Y _⦋0⦌} (h : SameFibreComponent p (Y.δ 0 e) v') :
    ∃ e' : Y _⦋1⦌, Y.δ 1 e' = Y.δ 1 e ∧ Y.δ 0 e' = v' ∧ p.app _ e' = p.app _ e := by
  suffices H : ∀ v v', SameFibreComponent p v v' →
      (∀ e : Y _⦋1⦌, Y.δ 0 e = v →
        ∃ e' : Y _⦋1⦌, Y.δ 1 e' = Y.δ 1 e ∧ Y.δ 0 e' = v' ∧ p.app _ e' = p.app _ e) ∧
      (∀ e : Y _⦋1⦌, Y.δ 0 e = v' →
        ∃ e' : Y _⦋1⦌, Y.δ 1 e' = Y.δ 1 e ∧ Y.δ 0 e' = v ∧ p.app _ e' = p.app _ e) from
    (H _ _ h).1 e rfl
  intro v v' h
  induction h with
  | rel a b h =>
    exact ⟨fun e he ↦ exists_lift_tgt_of_verticalEdgeRel (Or.inl (he ▸ h)),
      fun e he ↦ exists_lift_tgt_of_verticalEdgeRel (Or.inr (he ▸ h))⟩
  | refl a => exact ⟨fun e he ↦ ⟨e, rfl, he, rfl⟩, fun e he ↦ ⟨e, rfl, he, rfl⟩⟩
  | symm a b _ ih => exact ⟨ih.2, ih.1⟩
  | trans a b c _ _ ih ih' =>
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨e₁, h₁, h₁', hp₁⟩ := ih.1 e he
      obtain ⟨e₂, h₂, h₂', hp₂⟩ := ih'.1 e₁ h₁'
      exact ⟨e₂, h₂.trans h₁, h₂', hp₂.trans hp₁⟩
    · obtain ⟨e₁, h₁, h₁', hp₁⟩ := ih'.2 e he
      obtain ⟨e₂, h₂, h₂', hp₂⟩ := ih.2 e₁ h₁'
      exact ⟨e₂, h₂.trans h₁, h₂', hp₂.trans hp₁⟩

/-- Moving the source of a lift of an edge within a fibre component. -/
theorem exists_lift_src {e : Y _⦋1⦌} {u' : Y _⦋0⦌} (h : SameFibreComponent p (Y.δ 1 e) u') :
    ∃ e' : Y _⦋1⦌, Y.δ 1 e' = u' ∧ Y.δ 0 e' = Y.δ 0 e ∧ p.app _ e' = p.app _ e := by
  suffices H : ∀ u u', SameFibreComponent p u u' →
      (∀ e : Y _⦋1⦌, Y.δ 1 e = u →
        ∃ e' : Y _⦋1⦌, Y.δ 1 e' = u' ∧ Y.δ 0 e' = Y.δ 0 e ∧ p.app _ e' = p.app _ e) ∧
      (∀ e : Y _⦋1⦌, Y.δ 1 e = u' →
        ∃ e' : Y _⦋1⦌, Y.δ 1 e' = u ∧ Y.δ 0 e' = Y.δ 0 e ∧ p.app _ e' = p.app _ e) from
    (H _ _ h).1 e rfl
  intro u u' h
  induction h with
  | rel a b h =>
    exact ⟨fun e he ↦ exists_lift_src_of_verticalEdgeRel (Or.inl (he ▸ h)),
      fun e he ↦ exists_lift_src_of_verticalEdgeRel (Or.inr (he ▸ h))⟩
  | refl a => exact ⟨fun e he ↦ ⟨e, he, rfl, rfl⟩, fun e he ↦ ⟨e, he, rfl, rfl⟩⟩
  | symm a b _ ih => exact ⟨ih.2, ih.1⟩
  | trans a b c _ _ ih ih' =>
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨e₁, h₁, h₁', hp₁⟩ := ih.1 e he
      obtain ⟨e₂, h₂, h₂', hp₂⟩ := ih'.1 e₁ h₁
      exact ⟨e₂, h₂, h₂'.trans h₁', hp₂.trans hp₁⟩
    · obtain ⟨e₁, h₁, h₁', hp₁⟩ := ih'.2 e he
      obtain ⟨e₂, h₂, h₂', hp₂⟩ := ih.2 e₁ h₁
      exact ⟨e₂, h₂, h₂'.trans h₁', hp₂.trans hp₁⟩

/-- **Transport of fibre components along an edge.** Two lifts of the same edge of `X` with
sources in the same fibre component have targets in the same fibre component. -/
theorem SameFibreComponent.tgt {e e' : Y _⦋1⦌} (hp : p.app _ e = p.app _ e')
    (h : SameFibreComponent p (Y.δ 1 e) (Y.δ 1 e')) :
    SameFibreComponent p (Y.δ 0 e) (Y.δ 0 e') := by
  obtain ⟨e'', h₁, h₀, hp'⟩ := exists_lift_src (Relation.EqvGen.symm _ _ h)
  rw [← h₀]
  exact .rel _ _ (verticalEdgeRel_tgt_of_src_eq h₁.symm (hp.trans hp'.symm))

/-- Two lifts of the same edge of `X` with targets in the same fibre component have sources in
the same fibre component. -/
theorem SameFibreComponent.src {e e' : Y _⦋1⦌} (hp : p.app _ e = p.app _ e')
    (h : SameFibreComponent p (Y.δ 0 e) (Y.δ 0 e')) :
    SameFibreComponent p (Y.δ 1 e) (Y.δ 1 e') := by
  obtain ⟨e'', h₁, h₀, hp'⟩ := exists_lift_tgt (Relation.EqvGen.symm _ _ h)
  rw [← h₁]
  exact .rel _ _ (verticalEdgeRel_src_of_tgt_eq h₀.symm (hp.trans hp'.symm))


section Maps

/-- Two maps to the fibrewise components over the same map to `X` which agree at one end of an
edge agree at the other end. -/
theorem app_eq_iff_of_edge {K : SSet.{u}} {f g : K ⟶ fibrewiseComponents p}
    (h : f ≫ fibrewiseComponentsProj p = g ≫ fibrewiseComponentsProj p) {v w : K _⦋0⦌}
    (e : K.Edge v w) : f.app _ v = g.app _ v ↔ f.app _ w = g.app _ w := by
  obtain ⟨ε, hε⟩ := fibrewiseComponentsMap_surjective (p := p) _ (f.app _ e.edge)
  obtain ⟨ε', hε'⟩ := fibrewiseComponentsMap_surjective (p := p) _ (g.app _ e.edge)
  have hp := app_eq_app_of_comp_eq h hε hε'
  have key (φ : K ⟶ fibrewiseComponents p) (ε : Y _⦋1⦌)
      (hε : (fibrewiseComponentsMap p).app _ ε = φ.app _ e.edge) (i : Fin 2) :
      φ.app _ (K.δ i e.edge) = (fibrewiseComponentsMap p).app _ (Y.δ i ε) := by
    rw [δ_naturality_apply, ← hε, δ_naturality_apply]
  have hv (φ : K ⟶ fibrewiseComponents p) : φ.app _ v = φ.app _ (K.δ 1 e.edge) :=
    congrArg _ e.src_eq.symm
  have hw (φ : K ⟶ fibrewiseComponents p) : φ.app _ w = φ.app _ (K.δ 0 e.edge) :=
    congrArg _ e.tgt_eq.symm
  rw [hv f, hv g, hw f, hw g, key f ε hε, key g ε' hε', key f ε hε, key g ε' hε',
    fibrewiseComponentsMap_app_zero_eq_iff, fibrewiseComponentsMap_app_zero_eq_iff]
  exact ⟨SameFibreComponent.tgt hp, SameFibreComponent.src hp⟩

/-- **Maps to the fibrewise components are determined by one vertex.** Two maps from a connected
simplicial set `K` to the fibrewise components which lie over the same map to `X` and agree at one
vertex are equal. -/
theorem fibrewiseComponents_hom_ext {K : SSet.{u}} {f g : K ⟶ fibrewiseComponents p}
    (h : f ≫ fibrewiseComponentsProj p = g ≫ fibrewiseComponentsProj p) (v₀ : K _⦋0⦌)
    (h₀ : f.app _ v₀ = g.app _ v₀) (hK : ∀ v : K _⦋0⦌, π₀.mk v₀ = π₀.mk v) : f = g := by
  have hv (v : K _⦋0⦌) : f.app _ v = g.app _ v := by
    have H : ∀ a b, Relation.EqvGen π₀Rel a b → (f.app _ a = g.app _ a ↔ f.app _ b = g.app _ b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact app_eq_iff_of_edge h hab.some
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (H _ _ ((π₀.mk_eq_mk_iff _ _).1 (hK v))).1 h₀
  ext n z
  change f.app n z = g.app n z
  obtain ⟨y, hy⟩ := fibrewiseComponentsMap_surjective (p := p) _ (f.app _ z)
  obtain ⟨y', hy'⟩ := fibrewiseComponentsMap_surjective (p := p) _ (g.app _ z)
  rw [← hy, ← hy', fibrewiseComponentsMap_app_eq_iff]
  refine ⟨app_eq_app_of_comp_eq h hy hy', fun i ↦ ?_⟩
  rw [← fibrewiseComponentsMap_app_zero_eq_iff]
  have hfz (φ : K ⟶ fibrewiseComponents p) (y : Y.obj n) (hy : (fibrewiseComponentsMap p).app _ y = φ.app _ z) :
      (fibrewiseComponentsMap p).app _ (Y.map (SimplexCategory.const ⦋0⦌ n.unop i).op y) =
        φ.app _ (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op z) := by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy]
  rw [hfz f y hy, hfz g y' hy', hv]

end Maps

section Lifting

open LeanFormalizations.Quasicategories in
/-- A Kan fibration lifts a simplex of the base with a prescribed initial vertex. -/
theorem exists_lift_of_fibration_vertex_zero {m : ℕ} (b : Δ[m] ⟶ X) (y₀ : Y _⦋0⦌)
    (h : p.app _ y₀ = b.app _ (stdSimplex.obj₀Equiv.symm 0)) :
    ∃ y : Δ[m] ⟶ Y, y ≫ p = b ∧ y.app _ (stdSimplex.obj₀Equiv.symm 0) = y₀ := by
  have hp : fibrations SSet.{u} p := (fibration_iff p).1 inferInstance
  rw [kanFibrations_eq_left_inf_right] at hp
  have := Chapter5.ArrowLimits.leftAnodyneExtensions_firstVertex.{u} m p hp.1
  have hv : stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1)) =
      yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) :=
    stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
  have sq : CommSq (yonedaEquiv.symm y₀) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)) p b :=
    ⟨by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h, hv]⟩
  refine ⟨sq.lift, sq.fac_right, ?_⟩
  rw [hv, ← SSet.yonedaEquiv_comp, sq.fac_left, Equiv.apply_symm_apply]

/-- The vertex `k` of a subcomplex of `Δ[m]` containing it. -/
abbrev subcomplexVertex {m : ℕ} (A : (Δ[m] : SSet.{u}).Subcomplex) (k : Fin (m + 1))
    (hk : stdSimplex.obj₀Equiv.symm k ∈ A.obj (op ⦋0⦌)) : (A : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm k, hk⟩

theorem π₀_mk_subcomplexVertex_eq {m : ℕ} (A : (Δ[m] : SSet.{u}).Subcomplex) {a b : Fin (m + 1)}
    (hab : a ≤ b) (he : stdSimplex.edge m a b hab ∈ A.obj (op ⦋1⦌))
    (ha : stdSimplex.obj₀Equiv.symm a ∈ A.obj (op ⦋0⦌))
    (hb : stdSimplex.obj₀Equiv.symm b ∈ A.obj (op ⦋0⦌)) :
    π₀.mk (subcomplexVertex A a ha) = π₀.mk (subcomplexVertex A b hb) :=
  π₀.sound (Edge.mk ⟨_, he⟩ (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl))
    (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)))

/-- **Lifting against connected subcomplexes.** Let `A` be a connected subcomplex of `Δ[m]` which
contains the vertex `0`. Then the projection of the fibrewise path components has the right
lifting property against `A ⟶ Δ[m]`. -/
theorem hasLift_fibrewiseComponentsProj {m : ℕ} (A : (Δ[m] : SSet.{u}).Subcomplex)
    (h₀ : stdSimplex.obj₀Equiv.symm 0 ∈ A.obj (op ⦋0⦌))
    (hA : ∀ v : (A : SSet.{u}) _⦋0⦌, π₀.mk (subcomplexVertex A 0 h₀) = π₀.mk v)
    {a : (A : SSet.{u}) ⟶ fibrewiseComponents p} {b : Δ[m] ⟶ X}
    (sq : CommSq a A.ι (fibrewiseComponentsProj p) b) : sq.HasLift := by
  obtain ⟨y₀, hy₀⟩ := fibrewiseComponentsMap_surjective (p := p) _ (a.app _ (subcomplexVertex A 0 h₀))
  have hp : p.app _ y₀ = b.app _ (stdSimplex.obj₀Equiv.symm 0) := by
    have := congrArg (fun φ ↦ φ.app _ (subcomplexVertex A 0 h₀)) sq.w
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ← hy₀,
      fibrewiseComponentsProj_app_map] at this
    exact this
  obtain ⟨y, hy, hy0⟩ := exists_lift_of_fibration_vertex_zero b y₀ hp
  refine ⟨⟨{ l := y ≫ fibrewiseComponentsMap p, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine (fibrewiseComponents_hom_ext ?_ (subcomplexVertex A 0 h₀) ?_ hA).symm
    · rw [sq.w, Category.assoc, Category.assoc, fibrewiseComponentsMap_proj, hy]
    · rw [← hy₀]
      change _ = (fibrewiseComponentsMap p).app _ (y.app _ (stdSimplex.obj₀Equiv.symm 0))
      rw [hy0]
  · rw [Category.assoc, fibrewiseComponentsMap_proj, hy]


/-- **The fibrewise path components form a Kan fibration.** -/
instance fibration_fibrewiseComponentsProj : Fibration (fibrewiseComponentsProj p) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  constructor
  intro a b sq
  cases n with
  | zero =>
    have hc (j' : Fin 2) (hj' : j' ≠ j) := fibrewiseComponentsMap_surjective (p := p) _
      (a.app _ (yonedaEquiv (horn.ι j j' hj')))
    choose r hr using hc
    have hf : horn.IsCompatible (fun j' hj' ↦ yonedaEquiv.symm (r j' hj')) := trivial
    obtain ⟨φ, h₁, h₂⟩ := hf.exists_lift p b (fun j' hj' ↦ by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← fibrewiseComponentsProj_app_map, hr,
        ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, sq.w, horn.ι_ι_assoc])
    refine ⟨⟨{ l := φ ≫ fibrewiseComponentsMap p, fac_left := ?_, fac_right := ?_ }⟩⟩
    · refine horn.hom_ext' fun j' hj' ↦ ?_
      rw [horn.ι_ι_assoc, reassoc_of% (h₁ j' hj')]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hr, SSet.yonedaEquiv_comp]
    · rw [Category.assoc, fibrewiseComponentsMap_proj, h₂]
  | succ n =>
    have hmem (k : Fin (n + 3)) : stdSimplex.obj₀Equiv.symm k ∈ (Λ[n + 2, j]).obj (op ⦋0⦌) := by
      rw [horn_obj_zero]; trivial
    have hcard (a b c : Fin (n + 3)) (h : a = b ∨ a = c ∨ b = c) :
        ({a, b, c} : Finset (Fin (n + 3))).card ≤ n + 2 := by
      refine le_trans ?_ (show 2 ≤ n + 2 by omega)
      rcases h with rfl | rfl | rfl <;> simp [Finset.card_le_two]
    refine hasLift_fibrewiseComponentsProj _ (hmem 0) ?_ sq
    rintro ⟨x, hx⟩
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    have h0j := π₀_mk_subcomplexVertex_eq _ (Fin.zero_le j)
      (horn.edge (n + 2) j 0 j (Fin.zero_le j) (hcard _ _ _ (Or.inr (Or.inl rfl)))).2
      (hmem 0) (hmem j)
    rcases le_total j k with hjk | hkj
    · exact h0j.trans (π₀_mk_subcomplexVertex_eq _ hjk
        (horn.edge (n + 2) j j k hjk (hcard _ _ _ (Or.inl rfl))).2 (hmem j) hx)
    · exact h0j.trans (π₀_mk_subcomplexVertex_eq _ hkj
        (horn.edge (n + 2) j k j hkj (hcard _ _ _ (Or.inr (Or.inl rfl)))).2 hx (hmem j)).symm

/-- The projection of the fibrewise path components has the right lifting property against
`∂Δ[k] ⟶ Δ[k]` for `k ≥ 2`: its fibres have no higher homotopy. -/
instance hasLiftingProperty_boundary_fibrewiseComponentsProj (n : ℕ) :
    HasLiftingProperty (boundary.{u} (n + 2)).ι (fibrewiseComponentsProj p) := by
  have hmem (d : ℕ) (hd : d < n + 2) (x : (Δ[n + 2] : SSet.{u}) _⦋d⦌) :
      x ∈ (boundary.{u} (n + 2)).obj (op ⦋d⦌) := by
    rw [boundary_obj_eq_univ d (n + 2) hd]; trivial
  constructor
  intro a b sq
  refine hasLift_fibrewiseComponentsProj _ (hmem 0 (by omega) _) ?_ sq
  rintro ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  exact π₀_mk_subcomplexVertex_eq _ (Fin.zero_le k) (hmem 1 (by omega) _) _ hx

/-- The fibrewise path components of a Kan fibration over a Kan complex form a Kan complex. -/
instance kanComplex_fibrewiseComponents [KanComplex X] : KanComplex (fibrewiseComponents p) :=
  isFibrant_of_fibration (fibrewiseComponentsProj p)

/-- The quotient map to the fibrewise path components is surjective on vertices. -/
instance hasLiftingProperty_boundary_zero_fibrewiseComponentsMap :
    HasLiftingProperty (boundary.{u} 0).ι (fibrewiseComponentsMap p) := by
  constructor
  intro a b sq
  obtain ⟨y, hy⟩ := fibrewiseComponentsMap_surjective (p := p) _ (yonedaEquiv b)
  refine ⟨⟨{ l := yonedaEquiv.symm y, fac_left := boundary.hom_ext₀, fac_right := ?_ }⟩⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy]

/-- Two points of `Y` joined by an edge of the fibrewise path components are joined by an edge of
`Y` with the same image. -/
instance hasLiftingProperty_boundary_one_fibrewiseComponentsMap :
    HasLiftingProperty (boundary.{u} 1).ι (fibrewiseComponentsMap p) := by
  constructor
  intro a b sq
  obtain ⟨ε, hε⟩ := fibrewiseComponentsMap_surjective (p := p) _ (yonedaEquiv b)
  have hv (i : Fin 2) : SameFibreComponent p (Y.δ i ε)
      (yonedaEquiv (boundary.ι i ≫ a)) := by
    rw [← fibrewiseComponentsMap_app_zero_eq_iff, δ_naturality_apply, hε,
      ← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, sq.w,
      boundary.ι_ι_assoc]
  obtain ⟨ε₁, h₁, h₁', hp₁⟩ := exists_lift_src (hv 1)
  obtain ⟨ε₂, h₂, h₂', hp₂⟩ := exists_lift_tgt (e := ε₁) (h₁' ▸ hv 0)
  have hδ (i : Fin 2) : Y.δ i ε₂ = yonedaEquiv (boundary.ι i ≫ a) := by
    fin_cases i
    · exact h₂'
    · exact h₂.trans h₁
  refine ⟨⟨{ l := yonedaEquiv.symm ε₂, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine boundary.hom_ext fun i ↦ ?_
    rw [boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hδ, Equiv.symm_apply_apply]
  · apply yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← hε, fibrewiseComponentsMap_app_eq_iff]
    refine ⟨hp₂.trans hp₁, fun i ↦ ?_⟩
    have hc (i : Fin 2) : SimplexCategory.const ⦋0⦌ ⦋1⦌ i = SimplexCategory.δ (Fin.rev i) := by
      ext j; fin_cases i <;> fin_cases j <;> rfl
    rw [hc]
    change SameFibreComponent p (Y.δ (Fin.rev i) ε₂) (Y.δ (Fin.rev i) ε)
    rw [hδ]
    exact .symm _ _ (hv _)

omit [Fibration p] in
theorem π₀_mk_stdSimplex_eq {m : ℕ} (a b : Fin (m + 1)) :
    π₀.mk (stdSimplex.obj₀Equiv.symm a : (Δ[m] : SSet.{u}) _⦋0⦌) =
      π₀.mk (stdSimplex.obj₀Equiv.symm b) := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  exact π₀.sound (Edge.mk (stdSimplex.edge m a b hab)
    (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl) (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl))

/-- A simplex of the fibrewise path components is determined by its image in `X` and one of its
vertices. -/
theorem fibrewiseComponents_stdSimplex_hom_ext {m : ℕ} {l l' : Δ[m] ⟶ fibrewiseComponents p}
    (h : l ≫ fibrewiseComponentsProj p = l' ≫ fibrewiseComponentsProj p) (k : Fin (m + 1))
    (hk : l.app _ (stdSimplex.obj₀Equiv.symm k) = l'.app _ (stdSimplex.obj₀Equiv.symm k)) :
    l = l' :=
  fibrewiseComponents_hom_ext h _ hk fun v ↦ by
    obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    exact π₀_mk_stdSimplex_eq k b

/-- **The fibrewise path components form a covering.** Lifts of horns along the projection of the
fibrewise path components are unique. -/
theorem fibrewiseComponentsProj_horn_lift_unique {n : ℕ} {j : Fin (n + 2)}
    {l l' : Δ[n + 1] ⟶ fibrewiseComponents p} (h : Λ[n + 1, j].ι ≫ l = Λ[n + 1, j].ι ≫ l')
    (h' : l ≫ fibrewiseComponentsProj p = l' ≫ fibrewiseComponentsProj p) : l = l' := by
  have hj : stdSimplex.obj₀Equiv.symm j ∈ (Λ[n + 1, j]).obj (op ⦋0⦌) :=
    face_le_horn (j.succAbove 0) j (Fin.succAbove_ne j 0) _
      ((stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).2 (by simp))
  exact fibrewiseComponents_stdSimplex_hom_ext h' j
    (congrArg (fun φ ↦ φ.app _ (subcomplexVertex _ j hj)) h)

end Lifting


end HigherToposTheory
