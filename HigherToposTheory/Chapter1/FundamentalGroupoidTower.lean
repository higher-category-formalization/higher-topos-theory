module

public import HigherToposTheory.Chapter1.FundamentalComponents
public import HigherToposTheory.Chapter1.FundamentalTwoLayer
public import HigherToposTheory.Chapter1.SingularKanComplex
public import HigherToposTheory.Chapter1.SingularOrdinaryComparison
public import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# The fundamental n-groupoid tower and singular ∞-groupoid

For [HTT Example 1.1.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=21)
(printed pp. 3–4), we formalize:

1. **The globular tower of `k`-morphisms for all `k : ℕ`** on a topological space `X`:
   - `0`-cells are points of `X`;
   - `(k + 1)`-cells between two parallel `k`-cells `a, b` are continuous paths `Path a b`
     in the compact-open topology on the `k`-cell space;
   - at any finite level `n`, two `n`-morphisms with the same boundary are identified iff
     they are homotopic (`TruncatedCell X n b := ZerothHomotopy (CellSpace X n b)`);
   - every `k`-morphism (`k ≥ 1`) has an inverse `p.symm` up to homotopy (and composition
     is associative and unital up to homotopy), so every `k`-morphism class is invertible in
     the `k`-level groupoid `CellGroupoid X (k - 1) b := FundamentalGroupoid (CellSpace X (k - 1) b)`.
2. **Low-dimensional identifications**:
   - at `n = 0`, `TruncatedCell X 0 PUnit.unit` is `ZerothHomotopy X` (`π₀ X`);
   - at `n = 1`, `CellGroupoid X 0 PUnit.unit` is `FundamentalGroupoid X` (`π_{≤1} X`);
   - at `n = 2`, `CellGroupoid X 1 ⟨PUnit.unit, (x, y)⟩` is `FundamentalTwoLayer.HomGroupoid x y`.
3. **The `n = ∞` model (`Sing X`)**:
   - `singularInfinityGroupoid X := TopCat.toSSet.obj (TopCat.of X)` is a Kan complex
     (`singularInfinityGroupoid_kanComplex`), hence a quasicategory whose homotopy category is
     a groupoid;
   - its `π₀` identifies with `ZerothHomotopy X` (`singularInfinityGroupoid_piZeroEquiv`);
   - its homotopy category is canonically isomorphic to Mathlib's `FundamentalGroupoid X`
     (`singularHomotopyCategoryIsoFundamentalGroupoid`).

HTT Example 1.1.1.4 introduces `π_{≤n} X` informally ("roughly") before weak `n`-categories
are modeled; a full weak `n`-category coherence structure for finite `2 ≤ n < ∞` is not
constructed here.
-/

@[expose] public section

open CategoryTheory Opposite SSet Convexity
open scoped unitInterval Simplicial

universe u

namespace HigherToposTheory.FundamentalGroupoidTower

noncomputable section

/-! ### Globular tower of `k`-morphisms and invertibility up to homotopy -/

/-- The `k`-th boundary type together with its family of topological spaces of `k`-cells. -/
structure LevelData where
  Boundary : Type u
  Cell : Boundary → TopCat.{u}

/-- Recursive construction of the globular tower of `k`-cells in `X`.
At `k = 0`, there is a single trivial boundary and the cell space is `TopCat.of X`.
At `k + 1`, a boundary is a `k`-boundary `b` together with a parallel pair `(a, a')` of
`k`-cells over `b`, and the `(k + 1)`-cell space is `TopCat.of (Path a a')` with the
compact-open topology. -/
def CellLevel (X : Type u) [TopologicalSpace X] (n : ℕ) : LevelData.{u} :=
  Nat.rec
    ⟨PUnit.{u + 1}, fun _ ↦ TopCat.of X⟩
    (fun _ L ↦
      ⟨Σ b : L.Boundary, Prod (L.Cell b) (L.Cell b),
        fun ⟨_, a, a'⟩ ↦ TopCat.of (Path a a')⟩)
    n

/-- The type of `k`-boundaries in `X` (`PUnit` at `k = 0`, parallel pairs of `(k - 1)`-cells
for `k ≥ 1`). -/
abbrev Boundary (X : Type u) [TopologicalSpace X] (k : ℕ) : Type u :=
  (CellLevel X k).Boundary

/-- The space of `k`-cells with a fixed `k`-boundary `b`. -/
abbrev CellSpace (X : Type u) [TopologicalSpace X] (k : ℕ) (b : Boundary X k) : Type u :=
  ((CellLevel X k).Cell b : Type u)

/-- The `0`-cell space is literally `X`. -/
theorem cellSpace_zero (X : Type u) [TopologicalSpace X] :
    CellSpace X 0 PUnit.unit = X := rfl

/-- The `(k + 1)`-cell space over parallel `k`-cells `a, a'` is literally `Path a a'`. -/
theorem cellSpace_succ (X : Type u) [TopologicalSpace X] {k : ℕ} {b : Boundary X k}
    (a a' : CellSpace X k b) :
    CellSpace X (k + 1) ⟨b, (a, a')⟩ = Path a a' := rfl

/-- The `1`-cell space between points `x, y : X` is `Path x y`. -/
theorem cellSpace_one (X : Type u) [TopologicalSpace X] (x y : X) :
    CellSpace X 1 ⟨PUnit.unit, (x, y)⟩ = Path x y := rfl

/-- Two `k`-morphisms with the same boundary are homotopic iff joined by a `(k + 1)`-morphism. -/
theorem joined_iff_nonempty_nextCell {X : Type u} [TopologicalSpace X] {k : ℕ}
    {b : Boundary X k} (a a' : CellSpace X k b) :
    Joined a a' ↔ Nonempty (CellSpace X (k + 1) ⟨b, (a, a')⟩) :=
  Iff.rfl

/-- At level `n < ∞`, identifying homotopic `n`-morphisms with fixed boundary gives
`ZerothHomotopy` of the `n`-cell space. -/
abbrev TruncatedCell (X : Type u) [TopologicalSpace X] (n : ℕ) (b : Boundary X n) : Type u :=
  ZerothHomotopy (CellSpace X n b)

/-- The fundamental groupoid of the `k`-cell space has `k`-cells as objects and homotopy
classes of `(k + 1)`-cells as morphisms. -/
abbrev CellGroupoid (X : Type u) [TopologicalSpace X] (k : ℕ) (b : Boundary X k) : Type u :=
  FundamentalGroupoid (CellSpace X k b)

/-- At `n = 0`, `TruncatedCell` is literally the set `π₀ X` of path components of `X`. -/
theorem truncatedCell_zero (X : Type u) [TopologicalSpace X] :
    TruncatedCell X 0 PUnit.unit = ZerothHomotopy X := rfl

/-- At `n = 1`, `CellGroupoid` at level `0` is literally `FundamentalGroupoid X`. -/
theorem cellGroupoid_zero (X : Type u) [TopologicalSpace X] :
    CellGroupoid X 0 PUnit.unit = FundamentalGroupoid X := rfl

/-- At `n = 2`, `CellGroupoid` at level `1` agrees with `FundamentalTwoLayer.HomGroupoid`. -/
theorem cellGroupoid_one (X : Type u) [TopologicalSpace X] (x y : X) :
    CellGroupoid X 1 ⟨PUnit.unit, (x, y)⟩ = FundamentalTwoLayer.HomGroupoid x y := rfl

/-- Composition of consecutive `(k + 1)`-morphisms. -/
def cellComp {X : Type u} [TopologicalSpace X] {k : ℕ} {b : Boundary X k}
    {a₀ a₁ a₂ : CellSpace X k b}
    (p : CellSpace X (k + 1) ⟨b, (a₀, a₁)⟩)
    (q : CellSpace X (k + 1) ⟨b, (a₁, a₂)⟩) :
    CellSpace X (k + 1) ⟨b, (a₀, a₂)⟩ :=
  Path.trans p q

/-- Identity `(k + 1)`-morphism on a `k`-cell. -/
def cellId {X : Type u} [TopologicalSpace X] {k : ℕ} {b : Boundary X k}
    (a : CellSpace X k b) :
    CellSpace X (k + 1) ⟨b, (a, a)⟩ :=
  Path.refl a

/-- Homotopy inverse of a `(k + 1)`-morphism. -/
def cellInv {X : Type u} [TopologicalSpace X] {k : ℕ} {b : Boundary X k}
    {a₀ a₁ : CellSpace X k b}
    (p : CellSpace X (k + 1) ⟨b, (a₀, a₁)⟩) :
    CellSpace X (k + 1) ⟨b, (a₁, a₀)⟩ :=
  Path.symm p

/-- Every `(k + 1)`-morphism has a right inverse up to a `(k + 2)`-morphism. -/
theorem cellComp_inv_right {X : Type u} [TopologicalSpace X] {k : ℕ} {b : Boundary X k}
    {a₀ a₁ : CellSpace X k b} (p : CellSpace X (k + 1) ⟨b, (a₀, a₁)⟩) :
    Nonempty (CellSpace X (k + 2) ⟨⟨b, (a₀, a₀)⟩, (cellComp p (cellInv p), cellId a₀)⟩) := by
  have h : Path.Homotopic (Path.trans p p.symm) (Path.refl a₀) := by
    have hq : (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) :
        (FundamentalGroupoid.mk a₀ : CellGroupoid X k b) ⟶ FundamentalGroupoid.mk a₁) ≫
        Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)) = 𝟙 _ :=
      Groupoid.comp_inv _
    exact Path.Homotopic.Quotient.exact hq
  exact ⟨FundamentalTwoLayer.squarePath h.some⟩

/-- Every `(k + 1)`-morphism has a left inverse up to a `(k + 2)`-morphism. -/
theorem cellComp_inv_left {X : Type u} [TopologicalSpace X] {k : ℕ} {b : Boundary X k}
    {a₀ a₁ : CellSpace X k b} (p : CellSpace X (k + 1) ⟨b, (a₀, a₁)⟩) :
    Nonempty (CellSpace X (k + 2) ⟨⟨b, (a₁, a₁)⟩, (cellComp (cellInv p) p, cellId a₁)⟩) := by
  have h : Path.Homotopic (Path.trans p.symm p) (Path.refl a₁) := by
    have hq : Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) :
        (FundamentalGroupoid.mk a₀ : CellGroupoid X k b) ⟶ FundamentalGroupoid.mk a₁) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) = 𝟙 _ :=
      Groupoid.inv_comp _
    exact Path.Homotopic.Quotient.exact hq
  exact ⟨FundamentalTwoLayer.squarePath h.some⟩

/-- Composition of `(k + 1)`-morphisms is associative up to a `(k + 2)`-morphism. -/
theorem cellComp_assoc {X : Type u} [TopologicalSpace X] {k : ℕ} {b : Boundary X k}
    {a₀ a₁ a₂ a₃ : CellSpace X k b}
    (p : CellSpace X (k + 1) ⟨b, (a₀, a₁)⟩)
    (q : CellSpace X (k + 1) ⟨b, (a₁, a₂)⟩)
    (r : CellSpace X (k + 1) ⟨b, (a₂, a₃)⟩) :
    Nonempty (CellSpace X (k + 2)
      ⟨⟨b, (a₀, a₃)⟩, (cellComp (cellComp p q) r, cellComp p (cellComp q r))⟩) := by
  have h : Path.Homotopic ((p.trans q).trans r) (p.trans (q.trans r)) := by
    have hq : ((FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) :
          (FundamentalGroupoid.mk a₀ : CellGroupoid X k b) ⟶ FundamentalGroupoid.mk a₁) ≫
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q)) ≫
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk r) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) ≫
          (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) ≫
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk r)) :=
      Category.assoc _ _ _
    exact Path.Homotopic.Quotient.exact hq
  exact ⟨FundamentalTwoLayer.squarePath h.some⟩

/-- Left unit law for `(k + 1)`-morphisms holds up to a `(k + 2)`-morphism. -/
theorem cellComp_id_left {X : Type u} [TopologicalSpace X] {k : ℕ} {b : Boundary X k}
    {a₀ a₁ : CellSpace X k b} (p : CellSpace X (k + 1) ⟨b, (a₀, a₁)⟩) :
    Nonempty (CellSpace X (k + 2) ⟨⟨b, (a₀, a₁)⟩, (cellComp (cellId a₀) p, p)⟩) := by
  have h : Path.Homotopic ((Path.refl a₀).trans p) p := by
    have hq : 𝟙 (FundamentalGroupoid.mk a₀ : CellGroupoid X k b) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) :=
      Category.id_comp _
    exact Path.Homotopic.Quotient.exact hq
  exact ⟨FundamentalTwoLayer.squarePath h.some⟩

/-- Right unit law for `(k + 1)`-morphisms holds up to a `(k + 2)`-morphism. -/
theorem cellComp_id_right {X : Type u} [TopologicalSpace X] {k : ℕ} {b : Boundary X k}
    {a₀ a₁ : CellSpace X k b} (p : CellSpace X (k + 1) ⟨b, (a₀, a₁)⟩) :
    Nonempty (CellSpace X (k + 2) ⟨⟨b, (a₀, a₁)⟩, (cellComp p (cellId a₁), p)⟩) := by
  have h : Path.Homotopic (p.trans (Path.refl a₁)) p := by
    have hq : (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) :
        (FundamentalGroupoid.mk a₀ : CellGroupoid X k b) ⟶ FundamentalGroupoid.mk a₁) ≫
        𝟙 (FundamentalGroupoid.mk a₁) =
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) :=
      Category.comp_id _
    exact Path.Homotopic.Quotient.exact hq
  exact ⟨FundamentalTwoLayer.squarePath h.some⟩

/-- Passing to homotopy classes turns every `(k + 1)`-morphism into an isomorphism in the
level-`k` groupoid. -/
theorem cellGroupoid_isIso {X : Type u} [TopologicalSpace X] {k : ℕ} {b : Boundary X k}
    {a₀ a₁ : CellSpace X k b} (p : CellSpace X (k + 1) ⟨b, (a₀, a₁)⟩) :
    IsIso (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) :
      (FundamentalGroupoid.mk a₀ : CellGroupoid X k b) ⟶ FundamentalGroupoid.mk a₁) :=
  inferInstance

/-- Truncating `CellGroupoid X k b` by isomorphism classes recovers `TruncatedCell X k b`. -/
def cellGroupoidIsomorphismClassesEquiv (X : Type u) [TopologicalSpace X] (k : ℕ)
    (b : Boundary X k) :
    TruncatedCell X k b ≃ isomorphismClasses.obj (Cat.of (CellGroupoid X k b)) :=
  pathComponentsEquivFundamentalGroupoid (CellSpace X k b)

/-! ### The `n = ∞` model (`Sing X`) and comparison with `n = 0` and `n = 1` -/

/-- The singular simplicial set `Sing(X)` models the fundamental `∞`-groupoid `π_{≤∞} X`. -/
abbrev singularInfinityGroupoid (X : Type u) [TopologicalSpace X] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of X)

/-- `Sing(X)` is a Kan complex, hence an `∞`-groupoid. -/
theorem singularInfinityGroupoid_kanComplex (X : Type u) [TopologicalSpace X] :
    (singularInfinityGroupoid X).KanComplex :=
  singularSet_kanComplex (TopCat.of X)

/-- `Sing(X)` is a quasicategory whose homotopy category is a groupoid. -/
theorem singularInfinityGroupoid_quasicategory_and_groupoid (X : Type u) [TopologicalSpace X] :
    (singularInfinityGroupoid X).Quasicategory ∧
      IsGroupoid (singularInfinityGroupoid X).HomotopyCategory :=
  (kanComplex_iff_quasicategory_and_homotopyGroupoid (singularInfinityGroupoid X)).1
    (singularInfinityGroupoid_kanComplex X)

/-- The `π₀` of `Sing(X)` identifies canonically with the path components `π₀ X`. -/
def singularInfinityGroupoid_piZeroEquiv (X : Type u) [TopologicalSpace X] :
    (singularInfinityGroupoid X).π₀ ≃ ZerothHomotopy X :=
  (TopCat.zerothHomotopyEquiv (X := TopCat.of X)).symm

section FundamentalGroupoidIso

variable (X : Type u) [TopologicalSpace X]

/-- The vertex of `Sing(X)` corresponding to a point `x : X`. -/
def singularVertex (x : X) : (singularInfinityGroupoid X) _⦋0⦌ :=
  (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x

/-- The point of `X` corresponding to a vertex of `Sing(X)`. -/
def vertexOfSingular (v : (singularInfinityGroupoid X) _⦋0⦌) : X :=
  TopCat.toSSetObj₀Equiv (X := TopCat.of X) v

/-- Extract a continuous path from an edge of `Sing(X)`. -/
def pathOfSingularEdge {v w : (singularInfinityGroupoid X) _⦋0⦌}
    (e : (singularInfinityGroupoid X).Edge v w) :
    Path (vertexOfSingular X v) (vertexOfSingular X w) where
  toFun t := TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌) e.edge (StdSimplex.homeomorphI.symm t)
  continuous_toFun :=
    (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌) e.edge).continuous.comp
      StdSimplex.homeomorphI.symm.continuous
  source' := by
    have hs : StdSimplex.map (1 : Fin 2).succAbove (StdSimplex.single (R := ℝ) (0 : Fin 1)) =
        StdSimplex.single (R := ℝ) (0 : Fin 2) := by
      rw [StdSimplex.map_single]; rfl
    rw [StdSimplex.homeomorphI_symm_zero, ← hs]
    have hδ := TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X) e.edge (1 : Fin 2)
      (StdSimplex.single (R := ℝ) (0 : Fin 1))
    change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌) ((singularInfinityGroupoid X).δ 1 e.edge) _ =
      TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌) e.edge _ at hδ
    rw [← hδ, e.src_eq]
    exact congrArg (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌) v) (Subsingleton.elim _ _)
  target' := by
    have hs : StdSimplex.map (0 : Fin 2).succAbove (StdSimplex.single (R := ℝ) (0 : Fin 1)) =
        StdSimplex.single (R := ℝ) (1 : Fin 2) := by
      rw [StdSimplex.map_single]; rfl
    rw [StdSimplex.homeomorphI_symm_one, ← hs]
    have hδ := TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X) e.edge (0 : Fin 2)
      (StdSimplex.single (R := ℝ) (0 : Fin 1))
    change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌) ((singularInfinityGroupoid X).δ 0 e.edge) _ =
      TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌) e.edge _ at hδ
    rw [← hδ, e.tgt_eq]
    exact congrArg (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌) w) (Subsingleton.elim _ _)

/-- Build an edge of `Sing(X)` from a continuous path in `X`. -/
def singularEdgeOfPath {x y : X} (p : Path x y) :
    (singularInfinityGroupoid X).Edge (singularVertex X x) (singularVertex X y) :=
  SSet.Edge.mk
    ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).symm
      (p.toContinuousMap.comp (StdSimplex.homeomorphI : C(StdSimplex ℝ (Fin 2), I))))
    (by
      apply (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).injective
      rw [singularVertex, Equiv.apply_symm_apply]
      have h0 : TopCat.toSSetObj₀Equiv (X := TopCat.of X)
          ((singularInfinityGroupoid X).δ 1
            ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).symm
              (p.toContinuousMap.comp (StdSimplex.homeomorphI : C(StdSimplex ℝ (Fin 2), I))))) =
          TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌)
            ((singularInfinityGroupoid X).δ 1
              ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).symm
                (p.toContinuousMap.comp (StdSimplex.homeomorphI : C(StdSimplex ℝ (Fin 2), I)))))
            (StdSimplex.single (R := ℝ) (0 : Fin 1)) := by
        simp [TopCat.toSSetObj₀Equiv]
        congr 1
      rw [h0, TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X), Equiv.apply_symm_apply]
      have hs : StdSimplex.map (1 : Fin 2).succAbove (StdSimplex.single (R := ℝ) (0 : Fin 1)) =
          StdSimplex.single (R := ℝ) (0 : Fin 2) := by
        rw [StdSimplex.map_single]; rfl
      change p (StdSimplex.homeomorphI (StdSimplex.map (1 : Fin 2).succAbove
        (StdSimplex.single (R := ℝ) (0 : Fin 1)))) = x
      rw [hs, StdSimplex.homeomorphI_single_zero, p.source])
    (by
      apply (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).injective
      rw [singularVertex, Equiv.apply_symm_apply]
      have h0 : TopCat.toSSetObj₀Equiv (X := TopCat.of X)
          ((singularInfinityGroupoid X).δ 0
            ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).symm
              (p.toContinuousMap.comp (StdSimplex.homeomorphI : C(StdSimplex ℝ (Fin 2), I))))) =
          TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋0⦌)
            ((singularInfinityGroupoid X).δ 0
              ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).symm
                (p.toContinuousMap.comp (StdSimplex.homeomorphI : C(StdSimplex ℝ (Fin 2), I)))))
            (StdSimplex.single (R := ℝ) (0 : Fin 1)) := by
        simp [TopCat.toSSetObj₀Equiv]
        congr 1
      rw [h0, TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X), Equiv.apply_symm_apply]
      have hs : StdSimplex.map (0 : Fin 2).succAbove (StdSimplex.single (R := ℝ) (0 : Fin 1)) =
          StdSimplex.single (R := ℝ) (1 : Fin 2) := by
        rw [StdSimplex.map_single]; rfl
      change p (StdSimplex.homeomorphI (StdSimplex.map (0 : Fin 2).succAbove
        (StdSimplex.single (R := ℝ) (0 : Fin 1)))) = y
      rw [hs, StdSimplex.homeomorphI_single_one, p.target])

private lemma pathOfSingularEdge_singularEdgeOfPath {x y : X} (p : Path x y) :
    pathOfSingularEdge X (singularEdgeOfPath X p) =
      p.cast (Equiv.apply_symm_apply (TopCat.toSSetObj₀Equiv (X := TopCat.of X)) x).symm
        (Equiv.apply_symm_apply (TopCat.toSSetObj₀Equiv (X := TopCat.of X)) y).symm := by
  ext t
  change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
    ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).symm _) (StdSimplex.homeomorphI.symm t) = p t
  rw [Equiv.apply_symm_apply]
  simp

private lemma singularEdgeOfPath_pathOfSingularEdge {v w : (singularInfinityGroupoid X) _⦋0⦌}
    (e : (singularInfinityGroupoid X).Edge v w) :
    (singularEdgeOfPath X (pathOfSingularEdge X e)).edge = e.edge := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).injective
  simp only [singularEdgeOfPath]
  ext z
  change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌) e.edge
    (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI z)) = _
  rw [Homeomorph.symm_apply_apply]

private lemma singularEdgeOfPath_refl (x : X) :
    singularEdgeOfPath X (Path.refl x) = SSet.Edge.id (singularVertex X x) := by
  apply SSet.Edge.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).injective
  simp only [singularEdgeOfPath]
  ext z
  change x = TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
    ((singularInfinityGroupoid X).σ 0 (singularVertex X x)) z
  rw [TopCat.toSSetObjEquiv_σ_apply (X := TopCat.of X)]
  have hdef : StdSimplex.map ((0 : Fin 1).predAbove) z = default := Subsingleton.elim _ _
  rw [hdef]
  exact (Equiv.apply_symm_apply (TopCat.toSSetObj₀Equiv (X := TopCat.of X)) x).symm

private lemma weights_sum_fin3 (w : StdSimplex ℝ (Fin 3)) :
    w.weights 0 + w.weights 1 + w.weights 2 = 1 := by
  have h := w.total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at h
  linarith

private lemma weights_sum_fin2 (w : StdSimplex ℝ (Fin 2)) :
    w.weights 0 + w.weights 1 = 1 := by
  have h := w.total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
  linarith

private lemma weights_map_succAbove_eq {n : ℕ} (j : Fin (n + 2)) (w : StdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) :
    (StdSimplex.map j.succAbove w).weights (j.succAbove i) = w.weights i := by
  change (w.weights.mapDomain j.succAbove) (j.succAbove i) = w.weights i
  exact Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := j)) w.weights i

private lemma weights_map_succAbove_self {n : ℕ} (j : Fin (n + 2)) (w : StdSimplex ℝ (Fin (n + 1))) :
    (StdSimplex.map j.succAbove w).weights j = 0 := by
  change (w.weights.mapDomain j.succAbove) j = 0
  exact Finsupp.mapDomain_of_notMem_range w.weights j (by
    rintro ⟨i, hi⟩
    exact Fin.succAbove_ne j i hi)

/-- Linear map `Δ² → I` sending `(w₀, w₁, w₂) ↦ w₁ / 2 + w₂`. -/
private def transProjection : C(StdSimplex ℝ (Fin 3), I) where
  toFun w := ⟨(1 / 2 : ℝ) * w.weights 1 + w.weights 2, by
    have h0 := w.weights_nonneg 0
    have h1 := w.weights_nonneg 1
    have h2 := w.weights_nonneg 2
    have hs := weights_sum_fin3 w
    constructor <;> linarith⟩
  continuous_toFun := by fun_prop

private def transCompStruct {x y z : X} (p : Path x y) (q : Path y z) :
    SSet.Edge.CompStruct (singularEdgeOfPath X p) (singularEdgeOfPath X q)
      (singularEdgeOfPath X (p.trans q)) := by
  let simp2 : (singularInfinityGroupoid X) _⦋2⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋2⦌)).symm
      ((p.trans q).toContinuousMap.comp transProjection)
  refine SSet.Edge.CompStruct.mk simp2 ?_ ?_ ?_
  · apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).injective
    simp only [singularEdgeOfPath]
    ext w
    change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
      ((singularInfinityGroupoid X).δ 2 simp2) w = _
    rw [TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X), Equiv.apply_symm_apply]
    change (p.trans q) (transProjection (StdSimplex.map (2 : Fin 3).succAbove w)) =
      p (StdSimplex.homeomorphI w)
    have h1 : (StdSimplex.map (2 : Fin 3).succAbove w).weights 1 = w.weights 1 :=
      weights_map_succAbove_eq (2 : Fin 3) w 1
    have h2 : (StdSimplex.map (2 : Fin 3).succAbove w).weights 2 = 0 :=
      weights_map_succAbove_self (2 : Fin 3) w
    have hw : (transProjection (StdSimplex.map (2 : Fin 3).succAbove w) : ℝ) =
        (1 / 2 : ℝ) * (StdSimplex.homeomorphI w : ℝ) := by
      change (1 / 2 : ℝ) * _ + _ = _
      rw [h1, h2, add_zero, StdSimplex.homeomorphI_apply_coe]
    have hle : (transProjection (StdSimplex.map (2 : Fin 3).succAbove w) : ℝ) ≤ 1 / 2 := by
      rw [hw]
      have : (StdSimplex.homeomorphI w : ℝ) ≤ 1 := (StdSimplex.homeomorphI w).2.2
      linarith
    rw [Path.trans_apply, dite_eq_left hle]
    congr 1
    apply Subtype.ext
    change 2 * (transProjection _ : ℝ) = (StdSimplex.homeomorphI w : ℝ)
    rw [hw]; ring
  · apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).injective
    simp only [singularEdgeOfPath]
    ext w
    change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
      ((singularInfinityGroupoid X).δ 0 simp2) w = _
    rw [TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X), Equiv.apply_symm_apply]
    change (p.trans q) (transProjection (StdSimplex.map (0 : Fin 3).succAbove w)) =
      q (StdSimplex.homeomorphI w)
    have h1 : (StdSimplex.map (0 : Fin 3).succAbove w).weights 1 = w.weights 0 :=
      weights_map_succAbove_eq (0 : Fin 3) w 0
    have h2 : (StdSimplex.map (0 : Fin 3).succAbove w).weights 2 = w.weights 1 :=
      weights_map_succAbove_eq (0 : Fin 3) w 1
    have hsum := weights_sum_fin2 w
    have hw : (transProjection (StdSimplex.map (0 : Fin 3).succAbove w) : ℝ) =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * (StdSimplex.homeomorphI w : ℝ) := by
      rw [StdSimplex.homeomorphI_apply_coe]
      change (1 / 2 : ℝ) * _ + _ = (1 / 2 : ℝ) + (1 / 2 : ℝ) * w.weights 1
      rw [h1, h2]; linarith
    rw [Path.trans_apply]
    split_ifs with hle
    · have hw0 : (StdSimplex.homeomorphI w : ℝ) = 0 := by
        have hnn : (0 : ℝ) ≤ (StdSimplex.homeomorphI w : ℝ) := (StdSimplex.homeomorphI w).2.1
        linarith
      have harg : (⟨2 * (transProjection _ : ℝ), by constructor <;> linarith⟩ : I) = 1 := by
        apply Subtype.ext; change 2 * (transProjection _ : ℝ) = 1; linarith
      have harg0 : StdSimplex.homeomorphI w = 0 := Subtype.ext hw0
      rw [harg, harg0, p.target, q.source]
    · congr 1
      apply Subtype.ext
      change 2 * (transProjection _ : ℝ) - 1 = (StdSimplex.homeomorphI w : ℝ)
      linarith
  · apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).injective
    simp only [singularEdgeOfPath]
    ext w
    change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
      ((singularInfinityGroupoid X).δ 1 simp2) w = _
    rw [TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X), Equiv.apply_symm_apply]
    change (p.trans q) (transProjection (StdSimplex.map (1 : Fin 3).succAbove w)) =
      (p.trans q) (StdSimplex.homeomorphI w)
    have h1 : (StdSimplex.map (1 : Fin 3).succAbove w).weights 1 = 0 :=
      weights_map_succAbove_self (1 : Fin 3) w
    have h2 : (StdSimplex.map (1 : Fin 3).succAbove w).weights 2 = w.weights 1 :=
      weights_map_succAbove_eq (1 : Fin 3) w 1
    congr 1
    apply Subtype.ext
    rw [StdSimplex.homeomorphI_apply_coe]
    change (1 / 2 : ℝ) * _ + _ = w.weights 1
    rw [h1, h2]; ring

/-- Upper triangle `Δ² → I × I` sending `(w₀, w₁, w₂) ↦ (w₂, w₁ + w₂)`. -/
private def upperTriangle : C(StdSimplex ℝ (Fin 3), I × I) where
  toFun w :=
    (⟨w.weights 2, w.weights_nonneg 2, by
        have := weights_sum_fin3 w; have h0 := w.weights_nonneg 0; have h1 := w.weights_nonneg 1
        linarith⟩,
     ⟨w.weights 1 + w.weights 2, add_nonneg (w.weights_nonneg 1) (w.weights_nonneg 2), by
        have := weights_sum_fin3 w; have h0 := w.weights_nonneg 0; linarith⟩)
  continuous_toFun := by fun_prop

/-- Lower triangle `Δ² → I × I` sending `(w₀, w₁, w₂) ↦ (w₁ + w₂, w₂)`. -/
private def lowerTriangle : C(StdSimplex ℝ (Fin 3), I × I) where
  toFun w :=
    (⟨w.weights 1 + w.weights 2, add_nonneg (w.weights_nonneg 1) (w.weights_nonneg 2), by
        have := weights_sum_fin3 w; have h0 := w.weights_nonneg 0; linarith⟩,
     ⟨w.weights 2, w.weights_nonneg 2, by
        have := weights_sum_fin3 w; have h0 := w.weights_nonneg 0; have h1 := w.weights_nonneg 1
        linarith⟩)
  continuous_toFun := by fun_prop

theorem homMk_singularEdgeOfPath_eq_of_homotopy {x y : X} {p q : Path x y}
    (H : p.Homotopy q) :
    SSet.HomotopyCategory.homMk (singularEdgeOfPath X p) =
      SSet.HomotopyCategory.homMk (singularEdgeOfPath X q) := by
  let diag : Path x y :=
    { toFun := fun t ↦ H (t, t)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_id)
      source' := H.source 0
      target' := H.target 1 }
  let s₁ : (singularInfinityGroupoid X) _⦋2⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋2⦌)).symm (H.toContinuousMap.comp upperTriangle)
  have c₁ : SSet.Edge.CompStruct (singularEdgeOfPath X p) (singularEdgeOfPath X (Path.refl y))
      (singularEdgeOfPath X diag) := by
    refine SSet.Edge.CompStruct.mk s₁ ?_ ?_ ?_
    · apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).injective
      simp only [singularEdgeOfPath]
      ext w
      change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
        ((singularInfinityGroupoid X).δ 2 s₁) w = _
      rw [TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X), Equiv.apply_symm_apply]
      have h1 : (StdSimplex.map (2 : Fin 3).succAbove w).weights 1 = w.weights 1 :=
        weights_map_succAbove_eq (2 : Fin 3) w 1
      have h2 : (StdSimplex.map (2 : Fin 3).succAbove w).weights 2 = 0 :=
        weights_map_succAbove_self (2 : Fin 3) w
      have hp : upperTriangle (StdSimplex.map (2 : Fin 3).succAbove w) =
          (0, StdSimplex.homeomorphI w) := by
        apply Prod.ext <;> apply Subtype.ext
        · exact h2
        · rw [StdSimplex.homeomorphI_apply_coe]
          change _ + _ = w.weights 1; rw [h1, h2, add_zero]
      change H (upperTriangle _) = p (StdSimplex.homeomorphI w)
      rw [hp]; exact H.apply_zero _
    · apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).injective
      simp only [singularEdgeOfPath]
      ext w
      change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
        ((singularInfinityGroupoid X).δ 0 s₁) w = _
      rw [TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X), Equiv.apply_symm_apply]
      have h1 : (StdSimplex.map (0 : Fin 3).succAbove w).weights 1 = w.weights 0 :=
        weights_map_succAbove_eq (0 : Fin 3) w 0
      have h2 : (StdSimplex.map (0 : Fin 3).succAbove w).weights 2 = w.weights 1 :=
        weights_map_succAbove_eq (0 : Fin 3) w 1
      have hsum := weights_sum_fin2 w
      have hp : upperTriangle (StdSimplex.map (0 : Fin 3).succAbove w) =
          (StdSimplex.homeomorphI w, 1) := by
        apply Prod.ext <;> apply Subtype.ext
        · rw [StdSimplex.homeomorphI_apply_coe]; exact h2
        · change _ + _ = 1; rw [h1, h2, hsum]
      change H (upperTriangle _) = y
      rw [hp]; exact H.target _
    · apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).injective
      simp only [singularEdgeOfPath]
      ext w
      change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
        ((singularInfinityGroupoid X).δ 1 s₁) w = _
      rw [TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X), Equiv.apply_symm_apply]
      have h1 : (StdSimplex.map (1 : Fin 3).succAbove w).weights 1 = 0 :=
        weights_map_succAbove_self (1 : Fin 3) w
      have h2 : (StdSimplex.map (1 : Fin 3).succAbove w).weights 2 = w.weights 1 :=
        weights_map_succAbove_eq (1 : Fin 3) w 1
      have hp : upperTriangle (StdSimplex.map (1 : Fin 3).succAbove w) =
          (StdSimplex.homeomorphI w, StdSimplex.homeomorphI w) := by
        apply Prod.ext <;> apply Subtype.ext
        · rw [StdSimplex.homeomorphI_apply_coe]; exact h2
        · rw [StdSimplex.homeomorphI_apply_coe]
          change _ + _ = w.weights 1; rw [h1, h2, zero_add]
      change H (upperTriangle _) = H (StdSimplex.homeomorphI w, StdSimplex.homeomorphI w)
      rw [hp]
  let s₂ : (singularInfinityGroupoid X) _⦋2⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋2⦌)).symm (H.toContinuousMap.comp lowerTriangle)
  have c₂ : SSet.Edge.CompStruct (singularEdgeOfPath X (Path.refl x)) (singularEdgeOfPath X q)
      (singularEdgeOfPath X diag) := by
    refine SSet.Edge.CompStruct.mk s₂ ?_ ?_ ?_
    · apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).injective
      simp only [singularEdgeOfPath]
      ext w
      change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
        ((singularInfinityGroupoid X).δ 2 s₂) w = _
      rw [TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X), Equiv.apply_symm_apply]
      have h1 : (StdSimplex.map (2 : Fin 3).succAbove w).weights 1 = w.weights 1 :=
        weights_map_succAbove_eq (2 : Fin 3) w 1
      have h2 : (StdSimplex.map (2 : Fin 3).succAbove w).weights 2 = 0 :=
        weights_map_succAbove_self (2 : Fin 3) w
      have hp : lowerTriangle (StdSimplex.map (2 : Fin 3).succAbove w) =
          (StdSimplex.homeomorphI w, 0) := by
        apply Prod.ext <;> apply Subtype.ext
        · rw [StdSimplex.homeomorphI_apply_coe]
          change _ + _ = w.weights 1; rw [h1, h2, add_zero]
        · exact h2
      change H (lowerTriangle _) = x
      rw [hp]; exact H.source _
    · apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).injective
      simp only [singularEdgeOfPath]
      ext w
      change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
        ((singularInfinityGroupoid X).δ 0 s₂) w = _
      rw [TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X), Equiv.apply_symm_apply]
      have h1 : (StdSimplex.map (0 : Fin 3).succAbove w).weights 1 = w.weights 0 :=
        weights_map_succAbove_eq (0 : Fin 3) w 0
      have h2 : (StdSimplex.map (0 : Fin 3).succAbove w).weights 2 = w.weights 1 :=
        weights_map_succAbove_eq (0 : Fin 3) w 1
      have hsum := weights_sum_fin2 w
      have hp : lowerTriangle (StdSimplex.map (0 : Fin 3).succAbove w) =
          (1, StdSimplex.homeomorphI w) := by
        apply Prod.ext <;> apply Subtype.ext
        · change _ + _ = 1; rw [h1, h2, hsum]
        · rw [StdSimplex.homeomorphI_apply_coe]; exact h2
      change H (lowerTriangle _) = q (StdSimplex.homeomorphI w)
      rw [hp]; exact H.apply_one _
    · apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).injective
      simp only [singularEdgeOfPath]
      ext w
      change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
        ((singularInfinityGroupoid X).δ 1 s₂) w = _
      rw [TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X), Equiv.apply_symm_apply]
      have h1 : (StdSimplex.map (1 : Fin 3).succAbove w).weights 1 = 0 :=
        weights_map_succAbove_self (1 : Fin 3) w
      have h2 : (StdSimplex.map (1 : Fin 3).succAbove w).weights 2 = w.weights 1 :=
        weights_map_succAbove_eq (1 : Fin 3) w 1
      have hp : lowerTriangle (StdSimplex.map (1 : Fin 3).succAbove w) =
          (StdSimplex.homeomorphI w, StdSimplex.homeomorphI w) := by
        apply Prod.ext <;> apply Subtype.ext
        · rw [StdSimplex.homeomorphI_apply_coe]
          change _ + _ = w.weights 1; rw [h1, h2, zero_add]
        · rw [StdSimplex.homeomorphI_apply_coe]; exact h2
      change H (lowerTriangle _) = H (StdSimplex.homeomorphI w, StdSimplex.homeomorphI w)
      rw [hp]
  have h1 := SSet.HomotopyCategory.homMk_comp_homMk c₁
  have h2 := SSet.HomotopyCategory.homMk_comp_homMk c₂
  rw [singularEdgeOfPath_refl, SSet.HomotopyCategory.homMk_id, Category.comp_id] at h1
  rw [singularEdgeOfPath_refl, SSet.HomotopyCategory.homMk_id, Category.id_comp] at h2
  exact h1.trans h2.symm

/-- Functor from `FundamentalGroupoid X` to the homotopy category of `Sing(X)`. -/
def fundamentalGroupoidToSingularHomotopyCategory :
    FundamentalGroupoid X ⥤ (singularInfinityGroupoid X).HomotopyCategory where
  obj x := SSet.HomotopyCategory.mk (singularVertex X x.as)
  map {x y} f := Quotient.lift (s := Path.Homotopic.setoid x.as y.as)
    (fun p : Path x.as y.as ↦ SSet.HomotopyCategory.homMk (singularEdgeOfPath X p))
    (fun _ _ h ↦ h.elim (fun H ↦ homMk_singularEdgeOfPath_eq_of_homotopy X H)) f
  map_id x := by
    change SSet.HomotopyCategory.homMk (singularEdgeOfPath X (Path.refl x.as)) = _
    rw [singularEdgeOfPath_refl, SSet.HomotopyCategory.homMk_id]
  map_comp {x y z} f g := by
    refine Quotient.inductionOn₂ f g fun p q ↦ ?_
    exact (SSet.HomotopyCategory.homMk_comp_homMk (transCompStruct X p q)).symm

private def edge01Path :
    Path (StdSimplex.single (0 : Fin 3) : StdSimplex ℝ (Fin 3))
      (StdSimplex.single (1 : Fin 3)) where
  toFun t := StdSimplex.map (2 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t)
  continuous_toFun :=
    (StdSimplex.continuous_map (R := ℝ) (2 : Fin 3).succAbove).comp
      StdSimplex.homeomorphI.symm.continuous
  source' := by rw [StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single]; rfl
  target' := by rw [StdSimplex.homeomorphI_symm_one, StdSimplex.map_single]; rfl

private def edge12Path :
    Path (StdSimplex.single (1 : Fin 3) : StdSimplex ℝ (Fin 3))
      (StdSimplex.single (2 : Fin 3)) where
  toFun t := StdSimplex.map (0 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t)
  continuous_toFun :=
    (StdSimplex.continuous_map (R := ℝ) (0 : Fin 3).succAbove).comp
      StdSimplex.homeomorphI.symm.continuous
  source' := by rw [StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single]; rfl
  target' := by rw [StdSimplex.homeomorphI_symm_one, StdSimplex.map_single]; rfl

private def brokenEdgePath :
    Path (StdSimplex.single (0 : Fin 3) : StdSimplex ℝ (Fin 3))
      (StdSimplex.single (2 : Fin 3)) :=
  edge01Path.trans edge12Path

private def straightEdgePath :
    Path (StdSimplex.single (0 : Fin 3) : StdSimplex ℝ (Fin 3))
      (StdSimplex.single (2 : Fin 3)) where
  toFun t := StdSimplex.map (1 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t)
  continuous_toFun :=
    (StdSimplex.continuous_map (R := ℝ) (1 : Fin 3).succAbove).comp
      StdSimplex.homeomorphI.symm.continuous
  source' := by rw [StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single]; rfl
  target' := by rw [StdSimplex.homeomorphI_symm_one, StdSimplex.map_single]; rfl

/-- Linear homotopy in `Δ²` from the broken path `0 → 1 → 2` to the straight edge `0 → 2`. -/
private def brokenToStraight : brokenEdgePath.Homotopy straightEdgePath where
  toFun p :=
    convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
      (brokenEdgePath p.2) (straightEdgePath p.2)
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff]
    unfold Function.comp
    refine continuous_pi fun i ↦ ?_
    have hb : Continuous (fun p : I × I ↦ (brokenEdgePath p.2).weights i) := by fun_prop
    have hs : Continuous (fun p : I × I ↦ (straightEdgePath p.2).weights i) := by fun_prop
    have h1 : Continuous (fun p : I × I ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hfun : (fun p : I × I ↦
        (convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
          (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
          (brokenEdgePath p.2) (straightEdgePath p.2)).weights i) =
        fun p : I × I ↦ (1 - (p.1 : ℝ)) * (brokenEdgePath p.2).weights i +
          (p.1 : ℝ) * (straightEdgePath p.2).weights i := by
      funext p
      simp [StdSimplex.weights_convexCombPair, unitInterval.coe_symm_eq]
    rw [hfun]
    exact ((continuous_const.sub h1).mul hb).add (h1.mul hs)
  map_zero_left t := by
    apply StdSimplex.ext
    ext i
    simp
  map_one_left t := by
    apply StdSimplex.ext
    ext i
    simp
  prop' s t ht := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · apply StdSimplex.ext
      ext i
      change (convexCombPair (R := ℝ) (unitInterval.symm s) s
        (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
        (brokenEdgePath 0) (straightEdgePath 0)).weights i = (brokenEdgePath 0).weights i
      rw [StdSimplex.weights_convexCombPair, brokenEdgePath.source, straightEdgePath.source]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        unitInterval.coe_symm_eq]
      ring
    · apply StdSimplex.ext
      ext i
      change (convexCombPair (R := ℝ) (unitInterval.symm s) s
        (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
        (brokenEdgePath 1) (straightEdgePath 1)).weights i = (brokenEdgePath 1).weights i
      rw [StdSimplex.weights_convexCombPair, brokenEdgePath.target, straightEdgePath.target]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        unitInterval.coe_symm_eq]
      ring

theorem pathOfSingularEdge_comp {u v w : (singularInfinityGroupoid X) _⦋0⦌}
    {e₁ : (singularInfinityGroupoid X).Edge u v}
    {e₂ : (singularInfinityGroupoid X).Edge v w}
    {e₃ : (singularInfinityGroupoid X).Edge u w}
    (c : SSet.Edge.CompStruct e₁ e₂ e₃) :
    Path.Homotopic ((pathOfSingularEdge X e₁).trans (pathOfSingularEdge X e₂))
      (pathOfSingularEdge X e₃) := by
  let f := TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋2⦌) c.simplex
  have h0 : f (StdSimplex.single (0 : Fin 3)) = vertexOfSingular X u := by
    have hs : StdSimplex.single (0 : Fin 3) =
        StdSimplex.map (1 : Fin 3).succAbove (StdSimplex.homeomorphI.symm 0) := by
      rw [StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single]; rfl
    rw [hs]
    have hδ := TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X) c.simplex (1 : Fin 3)
      (StdSimplex.homeomorphI.symm 0)
    change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
      ((singularInfinityGroupoid X).δ 1 c.simplex) _ = f _ at hδ
    rw [← hδ, c.d₁]
    exact (pathOfSingularEdge X e₃).source
  have h2 : f (StdSimplex.single (2 : Fin 3)) = vertexOfSingular X w := by
    have hs : StdSimplex.single (2 : Fin 3) =
        StdSimplex.map (1 : Fin 3).succAbove (StdSimplex.homeomorphI.symm 1) := by
      rw [StdSimplex.homeomorphI_symm_one, StdSimplex.map_single]; rfl
    rw [hs]
    have hδ := TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X) c.simplex (1 : Fin 3)
      (StdSimplex.homeomorphI.symm 1)
    change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
      ((singularInfinityGroupoid X).δ 1 c.simplex) _ = f _ at hδ
    rw [← hδ, c.d₁]
    exact (pathOfSingularEdge X e₃).target
  have hbroken : (brokenEdgePath.map f.continuous).cast h0.symm h2.symm =
      (pathOfSingularEdge X e₁).trans (pathOfSingularEdge X e₂) := by
    ext t
    change f (brokenEdgePath t) = ((pathOfSingularEdge X e₁).trans (pathOfSingularEdge X e₂)) t
    rw [brokenEdgePath, Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · change f (StdSimplex.map (2 : Fin 3).succAbove (StdSimplex.homeomorphI.symm _)) = _
      have hδ := TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X) c.simplex (2 : Fin 3)
        (StdSimplex.homeomorphI.symm ⟨2 * (t : ℝ), by have := t.2.1; constructor <;> linarith⟩)
      change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
        ((singularInfinityGroupoid X).δ 2 c.simplex) _ = f _ at hδ
      rw [← hδ, c.d₂]
      rfl
    · change f (StdSimplex.map (0 : Fin 3).succAbove (StdSimplex.homeomorphI.symm _)) = _
      have hδ := TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X) c.simplex (0 : Fin 3)
        (StdSimplex.homeomorphI.symm ⟨2 * (t : ℝ) - 1, by have := t.2.2; constructor <;> linarith⟩)
      change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
        ((singularInfinityGroupoid X).δ 0 c.simplex) _ = f _ at hδ
      rw [← hδ, c.d₀]
      rfl
  have hstraight : (straightEdgePath.map f.continuous).cast h0.symm h2.symm =
      pathOfSingularEdge X e₃ := by
    ext t
    change f (StdSimplex.map (1 : Fin 3).succAbove (StdSimplex.homeomorphI.symm t)) = _
    have hδ := TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of X) c.simplex (1 : Fin 3)
      (StdSimplex.homeomorphI.symm t)
    change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
      ((singularInfinityGroupoid X).δ 1 c.simplex) _ = f _ at hδ
    rw [← hδ, c.d₁]
    rfl
  rw [← hbroken, ← hstraight]
  exact Path.Homotopic.pathCast ⟨brokenToStraight.map f⟩ h0.symm h2.symm

/-- Functor from the homotopy category of `Sing(X)` to `FundamentalGroupoid X`. -/
def singularHomotopyCategoryToFundamentalGroupoid :
    (singularInfinityGroupoid X).HomotopyCategory ⥤ FundamentalGroupoid X :=
  SSet.Truncated.HomotopyCategory.lift
    (V := (SSet.truncation 2).obj (singularInfinityGroupoid X))
    (fun v ↦ FundamentalGroupoid.mk (vertexOfSingular X v))
    (fun e ↦ (Path.Homotopic.Quotient.mk (pathOfSingularEdge X (SSet.Edge.ofTruncated e)) :
      FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk _))
    (fun v ↦ by
      change Path.Homotopic.Quotient.mk
          (pathOfSingularEdge X (SSet.Edge.id v)) =
        Path.Homotopic.Quotient.mk (Path.refl (vertexOfSingular X v))
      congr 1
      ext t
      have hσ := TopCat.toSSetObjEquiv_σ_apply (X := TopCat.of X) v (0 : Fin 1)
        (StdSimplex.homeomorphI.symm t)
      change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)
        ((singularInfinityGroupoid X).σ 0 v) (StdSimplex.homeomorphI.symm t) = _ at hσ
      have hdef : StdSimplex.map ((0 : Fin 1).predAbove) (StdSimplex.homeomorphI.symm t) =
          default := Subsingleton.elim _ _
      exact hσ.trans (by rw [hdef]; rfl))
    (fun c ↦ by
      rw [FundamentalGroupoid.comp_eq]
      exact Quotient.sound (pathOfSingularEdge_comp X (SSet.Edge.CompStruct.ofTruncated c)))

/-- The homotopy category of `Sing(X)` is canonically isomorphic to `FundamentalGroupoid X`. -/
def singularHomotopyCategoryIsoFundamentalGroupoid :
    Cat.of (singularInfinityGroupoid X).HomotopyCategory ≅ Cat.of (FundamentalGroupoid X) where
  hom := (singularHomotopyCategoryToFundamentalGroupoid X).toCatHom
  inv := (fundamentalGroupoidToSingularHomotopyCategory X).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    change singularHomotopyCategoryToFundamentalGroupoid X ⋙
      fundamentalGroupoidToSingularHomotopyCategory X = 𝟭 _
    refine SSet.Truncated.HomotopyCategory.functor_ext
      (V := (SSet.truncation 2).obj (singularInfinityGroupoid X))
      (fun v ↦ by
        change SSet.HomotopyCategory.mk (singularVertex X (vertexOfSingular X v)) = _
        congr 1
        exact (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm_apply_apply v) ?_
    intro u v e
    have hu : singularVertex X (vertexOfSingular X u) = u :=
      (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm_apply_apply u
    have hv : singularVertex X (vertexOfSingular X v) = v :=
      (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm_apply_apply v
    change (fundamentalGroupoidToSingularHomotopyCategory X).map
      ((singularHomotopyCategoryToFundamentalGroupoid X).map
        (SSet.Truncated.HomotopyCategory.homMk e)) = _
    dsimp only [singularHomotopyCategoryToFundamentalGroupoid]
    rw [SSet.Truncated.HomotopyCategory.lift_map_homMk]
    change SSet.HomotopyCategory.homMk
      (singularEdgeOfPath X (pathOfSingularEdge X (SSet.Edge.ofTruncated e))) = _
    have hedge : singularEdgeOfPath X (pathOfSingularEdge X (SSet.Edge.ofTruncated e)) =
        (SSet.Edge.ofTruncated e).ofEq hu.symm hv.symm :=
      SSet.Edge.ext (singularEdgeOfPath_pathOfSingularEdge X (SSet.Edge.ofTruncated e))
    rw [hedge]
    have hofEq : ∀ {a b a' b' : (singularInfinityGroupoid X) _⦋0⦌}
        (e₀ : (singularInfinityGroupoid X).Edge a b) (ha : a = a') (hb : b = b'),
        SSet.HomotopyCategory.homMk (e₀.ofEq ha hb) =
          eqToHom (congrArg SSet.HomotopyCategory.mk ha.symm) ≫
            SSet.HomotopyCategory.homMk e₀ ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hb) := by
      rintro a b _ _ e₀ rfl rfl
      simp [SSet.Edge.ofEq]
      rfl
    exact hofEq (SSet.Edge.ofTruncated e) hu.symm hv.symm
  inv_hom_id := by
    apply Cat.Hom.ext
    change fundamentalGroupoidToSingularHomotopyCategory X ⋙
      singularHomotopyCategoryToFundamentalGroupoid X = 𝟭 _
    refine CategoryTheory.Functor.ext (fun x ↦ by
      change FundamentalGroupoid.mk (vertexOfSingular X (singularVertex X x.as)) = x
      exact congrArg FundamentalGroupoid.mk
        ((TopCat.toSSetObj₀Equiv (X := TopCat.of X)).apply_symm_apply x.as)) ?_
    intro x y f
    refine Quotient.inductionOn f fun p ↦ ?_
    change (singularHomotopyCategoryToFundamentalGroupoid X).map
      (SSet.Truncated.HomotopyCategory.homMk (singularEdgeOfPath X p).toTruncated) = _
    dsimp only [singularHomotopyCategoryToFundamentalGroupoid]
    rw [SSet.Truncated.HomotopyCategory.lift_map_homMk]
    change Path.Homotopic.Quotient.mk (pathOfSingularEdge X (singularEdgeOfPath X p)) = _
    rw [pathOfSingularEdge_singularEdgeOfPath]
    have hcast : ∀ {a b a' b' : X} (p₀ : Path a b) (ha : a' = a) (hb : b' = b),
        (Path.Homotopic.Quotient.mk (p₀.cast ha hb) :
          FundamentalGroupoid.mk a' ⟶ FundamentalGroupoid.mk b') =
          eqToHom (congrArg FundamentalGroupoid.mk ha) ≫
            (Path.Homotopic.Quotient.mk p₀ :
              FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) ≫
            eqToHom (congrArg FundamentalGroupoid.mk hb.symm) := by
      rintro a b _ _ p₀ rfl rfl
      simp
    exact hcast p _ _

end FundamentalGroupoidIso

end

end HigherToposTheory.FundamentalGroupoidTower
