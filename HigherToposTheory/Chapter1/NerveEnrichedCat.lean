module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Category.Cat

/-! # The simplicial category of ordinary categories, functors and natural transformations

[HTT Remark 1.1.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=36)
distinguishes locally quasicategorical enrichment from local Kan fibrancy. Here the
hom simplicial sets are the ordinary nerves of actual functor categories. The existing
Mathlib instance `CategoryTheory.Nerve.quasicategory` applies to each ordinary nerve.
We directly exhibit an outer horn with no filler. This concrete example is not a
general equivalence between models of (∞,2)-categories.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial MonoidalCategory
universe u
namespace HigherToposTheory.NerveEnrichedCat

variable {A B C D : Cat.{u,u}}

/-- Compose simultaneous strings of natural transformations pointwise; the maps are
horizontal composites, not independent composition of the vertex functors alone. -/
def pointwise {n : ℕ} (s : ComposableArrows (A ⥤ B) n) (t : ComposableArrows (B ⥤ C) n) :
    ComposableArrows (A ⥤ C) n where
  obj i := s.obj i ⋙ t.obj i
  map f := s.map f ◫ t.map f
  map_id i := by ext X; simp
  map_comp f g := by rw [s.map_comp,t.map_comp,NatTrans.exchange]

def compose (A B C : Cat.{u,u}) : nerve (A ⥤ B) ⊗ nerve (B ⥤ C) ⟶ nerve (A ⥤ C) where
  app _ := ↾fun z => pointwise z.1 z.2
  naturality _ _ _ := rfl

def identity (A : Cat.{u,u}) : 𝟙_ SSet.{u} ⟶ nerve (A ⥤ A) where
  app Δ := ↾fun _ => (CategoryTheory.Functor.const (Fin (Δ.unop.len+1))).obj (𝟭 A)
  naturality _ _ _ := rfl

theorem pointwise_left {n : ℕ} (s : ComposableArrows (A ⥤ B) n) :
    pointwise ((CategoryTheory.Functor.const _).obj (𝟭 A)) s = s := by
  refine CategoryTheory.Functor.hext (F := pointwise _ s) (G := s) (fun _ => rfl) ?_
  intro i j f
  apply heq_of_eq
  ext X
  simp [pointwise]

theorem pointwise_right {n : ℕ} (s : ComposableArrows (A ⥤ B) n) :
    pointwise s ((CategoryTheory.Functor.const _).obj (𝟭 B)) = s := by
  refine CategoryTheory.Functor.hext (F := pointwise s _) (G := s) (fun _ => rfl) ?_
  intro i j f
  apply heq_of_eq
  ext X
  simp [pointwise]

theorem pointwise_assoc {n : ℕ} (s : ComposableArrows (A ⥤ B) n)
    (t : ComposableArrows (B ⥤ C) n) (r : ComposableArrows (C ⥤ D) n) :
    pointwise (pointwise s t) r = pointwise s (pointwise t r) := by
  refine CategoryTheory.Functor.hext (F := pointwise (pointwise s t) r)
    (G := pointwise s (pointwise t r)) (fun _ => rfl) ?_
  intro i j f
  apply heq_of_eq
  ext X
  simp [pointwise]

@[instance_reducible] def enrichment : EnrichedCategory SSet.{u} Cat.{u,u} where
  Hom A B := nerve (A ⥤ B)
  id := identity
  comp := compose
  id_comp _ _ := by ext n t; exact pointwise_left t
  comp_id _ _ := by ext n t; exact pointwise_right t
  assoc _ _ _ _ := by ext n t; exact pointwise_assoc t.1 t.2.1 t.2.2


/-- Actual vertices of the mapping simplicial set are the original functors. -/
def functorEquiv (A B : Cat.{u,u}) : (enrichment.Hom A B) _⦋0⦌ ≃ (A ⥤ B) :=
  nerveEquiv

/-- Edges with fixed endpoints are natural transformations, with their original orientation. -/
def transformationEquiv {F G : A ⥤ B} :
    (enrichment.Hom A B).Edge (nerveEquiv.symm F) (nerveEquiv.symm G) ≃ (F ⟶ G) :=
  nerve.homEquiv

/-- Vertical composition is exactly witnessed by a triangle of the hom nerve. -/
theorem vertical_iff {F G H : A ⥤ B} (α : F ⟶ G) (β : G ⟶ H) (γ : F ⟶ H) :
    Nonempty (SSet.Edge.CompStruct (nerve.edgeMk α) (nerve.edgeMk β) (nerve.edgeMk γ)) ↔
      α ≫ β = γ := nerve.nonempty_compStruct_iff α β γ

/-- Inverses witnessed by actual two-sided triangles are exactly pointwise invertible
natural transformations. Merely identifying the objects of the hom category would lose this. -/
theorem invertible_twoCell_iff {F G : A ⥤ B} (α : F ⟶ G) :
    (∃ β : G ⟶ F,
      Nonempty (SSet.Edge.CompStruct (nerve.edgeMk α) (nerve.edgeMk β) (nerve.edgeMk (𝟙 F))) ∧
      Nonempty (SSet.Edge.CompStruct (nerve.edgeMk β) (nerve.edgeMk α) (nerve.edgeMk (𝟙 G)))) ↔
    ∀ X, IsIso (α.app X) := by
  rw [← NatTrans.isIso_iff_isIso_app]
  constructor
  · rintro ⟨β,h₁,h₂⟩
    exact ⟨β,(vertical_iff ..).1 h₁,(vertical_iff ..).1 h₂⟩
  · intro h
    exact ⟨inv α,(vertical_iff ..).2 (IsIso.hom_inv_id α),(vertical_iff ..).2 (IsIso.inv_hom_id α)⟩

/-- The edge of the enriched composite is Mathlib's literal horizontal composition. -/
theorem horizontal_edge {F F' : A ⥤ B} {H H' : B ⥤ C}
    (α : F ⟶ F') (β : H ⟶ H') :
    (pointwise (ComposableArrows.mk₁ α) (ComposableArrows.mk₁ β)).hom = α ◫ β := by rfl



/-- Checking all source categories detects precisely whether the target category has
only invertible arrows. The reverse direction is pointwise; in the detecting direction
constant functors on the target itself recover every original arrow. -/
theorem all_twoCells_invertible_iff (B : Cat.{u,u}) :
    (∀ (A : Cat.{u,u}) {F G : A ⥤ B} (α : F ⟶ G), IsIso α) ↔
      ∀ ⦃x y : B⦄ (f : x ⟶ y), IsIso f := by
  constructor
  · intro h x y f
    let α := (CategoryTheory.Functor.const B).map f
    have hi := (NatTrans.isIso_iff_isIso_app α).1 (h B α) x
    exact hi
  · intro h A F G α
    exact (NatTrans.isIso_iff_isIso_app α).2 (fun X => h (α.app X))

open SSet
/-- At vertices send 0,1,2 to 0,1,0. The missing edge 1→2 is the only obstruction
to monotonicity on Δ[2]; each simplex of its zeroth horn avoids either 1 or 2. -/
def foldValue (j : Fin 3) : Fin 2 := if j = 1 then 1 else 0

def foldOn {m : SimplexCategoryᵒᵖ} (z : (Λ[2, 0] : SSet.{0}).obj m) :
    Fin (m.unop.len+1) →o Fin 2 where
  toFun i := foldValue ((stdSimplex.asOrderHom z.val) i)
  monotone' i j hij := by
    let t := stdSimplex.asOrderHom z.val
    have hm := t.monotone hij
    change foldValue (t i) ≤ foldValue (t j)
    by_cases hi : t i = 1
    · by_cases hj : t j = 1
      · simp [foldValue, hi, hj]
      · have ht : t j = 2 := by
          have q : ∀ b : Fin 3, 1 ≤ b → b ≠ 1 → b = 2 := by decide
          exact q _ (hi ▸ hm) hj
        exfalso
        apply z.property
        apply Set.eq_univ_iff_forall.mpr
        intro b
        fin_cases b
        · exact Or.inr rfl
        · exact Or.inl ⟨i,hi⟩
        · exact Or.inl ⟨j,ht⟩
    · simp [foldValue,hi]

def foldHorn : (Λ[2, 0] : SSet.{0}) ⟶ nerve (Fin 2) where
  app _ := ↾fun z => (foldOn z).monotone.functor
  naturality _ _ _ := rfl

/-- The ordinary one-object test category sees the noninvertible 2-cell of walking-arrow
target. Applying the constant-functor inclusion makes the obstruction live in the genuine
mapping simplicial set of the enrichment. -/
def directedHorn : (Λ[2, 0] : SSet.{0}) ⟶ enrichment.Hom (Cat.of (Fin 1)) (Cat.of (Fin 2)) :=
  foldHorn ≫ nerveMap (CategoryTheory.Functor.const (Fin 1))

theorem directedHorn_no_extension :
    ¬ ∃ φ : Δ[2] ⟶ enrichment.Hom (Cat.of (Fin 1)) (Cat.of (Fin 2)),
      Λ[2,0].ι ≫ φ = directedHorn := by
  rintro ⟨φ,hφ⟩
  let top : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
  let σ : ComposableArrows (Fin 1 ⥤ Fin 2) 2 := φ.app (op ⦋2⦌) top
  have hv (j : Fin 3) : (σ.obj j).obj 0 = foldValue j := by
    let γ : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const _ _ j
    let v : (Λ[2,0] : SSet.{0}) _⦋0⦌ := ⟨stdSimplex.objEquiv.symm γ, by
      rw [horn_obj_zero 0]; trivial⟩
    let ev (t : ComposableArrows (Fin 1 ⥤ Fin 2) 0) := (t.obj 0).obj 0
    have h₀ := congrArg ev (ConcreteCategory.congr_hom (φ.naturality γ.op) top)
    have h₁ := congrArg ev (ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) v)
    exact h₀.symm.trans h₁
  have bad := leOfHom ((σ.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))).app 0)
  rw [hv, hv] at bad
  exact (by decide : ¬ foldValue 1 ≤ foldValue 2) bad
end HigherToposTheory.NerveEnrichedCat
