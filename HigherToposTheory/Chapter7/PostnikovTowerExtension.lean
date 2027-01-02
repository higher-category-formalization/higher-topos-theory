module

public import HigherToposTheory.Chapter3.MarkedMappingSpaces
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.OvercategoryOuterHornExtension
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter3.MarkedStrongHomotopy
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Postnikov towers and trivial fibrations at `∞`

This module formalizes
[HTT Lemma 7.2.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=739)
(April 9, 2017, printed pp. 721–722), together with the definitions of towers, Postnikov towers,
and the total truncation fibration from
[HTT Definition 5.5.6.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=516) and
[HTT Remark 5.5.6.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=516)
(printed pp. 498–499).

## Main results

Let `X` be a quasicategory in which every truncation subcategory `τ≤n X ⊆ X` (`n : ℕ`) is
reflective (`∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X)` — a condition
implied by presentability via HTT Proposition 5.5.6.18 and strictly weaker than it).

* `postnikovIndex`: the simplicial set `N(ℤ_{≥ 0}^∞)^op`, where `ℤ_{≥ 0}^∞ = WithTop (ULift ℕ)`.
* `towerCategory X` and `towerEvalTop X`: the tower ∞-category `Fun(N(ℤ_{≥ 0}^∞)^op, X)` and
  evaluation at `∞`.
* `IsPostnikovTower`, `postnikovTowers X`, and `postnikovEvalTop X`: the full subcategory
  `X_τ ⊆ Fun(N(ℤ_{≥ 0}^∞)^op, X)` spanned by Postnikov towers (towers `F` for which each
  `F(∞ → n) : F(∞) → F(n)` exhibits `F(n)` as an `n`-truncation of `F(∞)`) and its restriction
  of evaluation at `∞`.
* `postnikovTotal X` and `postnikovProj X`: the full subcategory `E ⊆ X × N(ℤ_{≥ 0}^∞)^op`
  spanned by pairs `(x, k)` with `x` `n`-truncated whenever `k = n ∈ ℕ`. We prove that
  `postnikovProj X` is both a Cartesian fibration (`isCartesianFibration_postnikovProj`) and a
  coCartesian fibration (`isCocartesianFibration_postnikovProj`), and characterize its
  coCartesian edges over targets `n ∈ ℕ` as `τ≤n X`-localization morphisms
  (`isCocartesianEdge_postnikovProj_of_nat_target_iff`).
* `markedAnodyne_postnikovTopInclusion`: the sharp vertex inclusion
  `{∞}♯ ↪ N(ℤ_{≥ 0}^∞)♯` is marked anodyne.
* `postnikovTowersIsoMarkedSections` and `postnikovEvalTop_comm_markedSections`: strict
  identification of `postnikovEvalTop X : X_τ ⟶ X` with the opposite of the marked section
  restriction `Map♭_{N(ℤ_{≥ 0}^∞)}(N(ℤ_{≥ 0}^∞)♯, (E^op)♮) ⟶ Map♭_{N(ℤ_{≥ 0}^∞)}({∞}♯, (E^op)♮)`.
* `trivialKanFibrations_postnikovEvalTop` (**HTT Lemma 7.2.1.11**): `postnikovEvalTop X` is a
  trivial Kan fibration of simplicial sets.
* `exists_postnikovTower_of_vertex`: every vertex `x ∈ X` extends to a Postnikov tower
  with value `x` at `∞`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (rightAnodyneExtensions rightAnodyneExtensions_simplicialJoinInr_point
   opEdgeMap opEdgeMap_comp opEdgeMap_opEdgeMap_hom isInitial_iff_boundary boundaryFirstVertex
   prefixPointJoinBoundaryIso prefixPointJoinBoundaryIso_hom_ι
   prefixPointJoinStdIso prefixPointJoinStdIso_base prefixPointJoinStdIso_point
   simplicialJoin simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
   simplicialJoinStdIso)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### Section 1: The Postnikov index `N(ℤ_{≥ 0}^∞)^op` and tower categories -/

/-- The linearly ordered set `ℤ_{≥ 0}^∞ = ℤ_{≥ 0} ∪ {∞}` with largest element `∞`,
in universe `u`. -/
abbrev postnikovPoset : Type u := WithTop (ULift.{u} ℕ)

/-- The nerve `N(ℤ_{≥ 0}^∞)` in `SSet.{u}`. -/
abbrev postnikovNerve : SSet.{u} := nerve postnikovPoset.{u}

/-- The opposite nerve `N(ℤ_{≥ 0}^∞)^op` indexing towers `X(∞) → ⋯ → X(1) → X(0)`. -/
abbrev postnikovIndex : SSet.{u} := postnikovNerve.{u}.op

/-- The vertex `a` in `N(ℤ_{≥ 0}^∞)`. -/
def postnikovNerveVertex (a : postnikovPoset.{u}) : postnikovNerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ a

/-- The vertex `∞ = ⊤` in `N(ℤ_{≥ 0}^∞)`. -/
def postnikovTopNerveVertex : postnikovNerve.{u} _⦋0⦌ :=
  postnikovNerveVertex ⊤

/-- The vertex `n ∈ ℕ` in `N(ℤ_{≥ 0}^∞)`. -/
def postnikovNatNerveVertex (n : ℕ) : postnikovNerve.{u} _⦋0⦌ :=
  postnikovNerveVertex ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u})

/-- The vertex `a` in `N(ℤ_{≥ 0}^∞)^op`. -/
def postnikovIndexVertexOf (a : postnikovPoset.{u}) : postnikovIndex.{u} _⦋0⦌ :=
  SSet.opObjEquiv.symm (postnikovNerveVertex a)

/-- The vertex `∞ = ⊤` in `N(ℤ_{≥ 0}^∞)^op`. -/
@[expose]
def postnikovTopVertex : postnikovIndex.{u} _⦋0⦌ :=
  postnikovIndexVertexOf ⊤

/-- The vertex `n ∈ ℕ` in `N(ℤ_{≥ 0}^∞)^op`. -/
@[expose]
def postnikovNatVertex (n : ℕ) : postnikovIndex.{u} _⦋0⦌ :=
  postnikovIndexVertexOf ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u})

/-- Extract the underlying element of `ℤ_{≥ 0}^∞` from a vertex of `N(ℤ_{≥ 0}^∞)^op`. -/
def postnikovIndexVertex (v : postnikovIndex.{u} _⦋0⦌) : postnikovPoset.{u} :=
  (SSet.opObjEquiv v).obj 0

@[simp]
theorem postnikovIndexVertex_of (a : postnikovPoset.{u}) :
    postnikovIndexVertex (postnikovIndexVertexOf a) = a := by
  change (SSet.opObjEquiv (SSet.opObjEquiv.symm (postnikovNerveVertex a))).obj 0 = a
  rw [Equiv.apply_symm_apply]
  rfl

@[simp]
theorem postnikovIndexVertex_top :
    postnikovIndexVertex postnikovTopVertex.{u} = ⊤ :=
  postnikovIndexVertex_of ⊤

@[simp]
theorem postnikovIndexVertex_nat (n : ℕ) :
    postnikovIndexVertex (postnikovNatVertex.{u} n) = (ULift.up n : ULift.{u} ℕ) :=
  postnikovIndexVertex_of ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u})

theorem postnikovIndexVertex_eq_iff {v : postnikovIndex.{u} _⦋0⦌} {a : postnikovPoset.{u}} :
    postnikovIndexVertex v = a ↔ v = postnikovIndexVertexOf a := by
  constructor
  · intro h
    apply SSet.opObjEquiv.injective
    change SSet.opObjEquiv v = SSet.opObjEquiv (SSet.opObjEquiv.symm (postnikovNerveVertex a))
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin
    funext k
    fin_cases k
    exact h
  · rintro rfl
    exact postnikovIndexVertex_of a

/-- For `b ≤ a` in `ℤ_{≥ 0}^∞`, the edge `b → a` in `N(ℤ_{≥ 0}^∞)`. -/
def postnikovNerveEdge {b a : postnikovPoset.{u}} (h : b ≤ a) :
    (Δ[1] : SSet.{u}) ⟶ postnikovNerve.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE h) : postnikovNerve.{u} _⦋1⦌)

/-- For `b ≤ a` in `ℤ_{≥ 0}^∞`, the edge `a → b` in `N(ℤ_{≥ 0}^∞)^op`. -/
def postnikovIndexEdge {b a : postnikovPoset.{u}} (h : b ≤ a) :
    (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u} :=
  opEdgeMap (postnikovNerveEdge h)

/-- The canonical edge `∞ → n` in `N(ℤ_{≥ 0}^∞)^op`. -/
@[expose]
def postnikovTopToNatEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u} :=
  postnikovIndexEdge (b := ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u})) (a := ⊤) le_top

/-- The canonical edge `m → n` in `N(ℤ_{≥ 0}^∞)^op` for `n ≤ m`. -/
@[expose]
def postnikovNatToNatEdge {n m : ℕ} (h : n ≤ m) :
    (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u} :=
  postnikovIndexEdge
    (b := ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u}))
    (a := ((ULift.up m : ULift.{u} ℕ) : postnikovPoset.{u}))
    (WithTop.coe_le_coe.2 (ULift.up_le.2 h))

private theorem opEdgeMap_app_zero_aux {S : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ S) (i : Fin 2) :
    SSet.opObjEquiv ((opEdgeMap e).app (op ⦋0⦌) (iv i)) = e.app (op ⦋0⦌) (iv i.rev) := by
  have h1 : (SSet.const (iv i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        opFunctor.map (SSet.const (iv i.rev) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    apply SSet.yonedaEquiv.injective
    fin_cases i <;> rfl
  have hconst : (SSet.const (iv i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ opEdgeMap e =
      SSet.const (SSet.opObjEquiv.symm (e.app (op ⦋0⦌) (iv i.rev))) := by
    change (SSet.const (iv i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map e = _
    rw [← Category.assoc, h1, Category.assoc, ← opFunctor.map_comp, SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    rfl
  have h := congrArg SSet.yonedaEquiv hconst
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  have h' := congrArg SSet.opObjEquiv h
  simpa only [Equiv.apply_symm_apply] using h'

@[reassoc]
private theorem opOpIso_hom_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    opFunctor.map (opFunctor.map f) ≫ (SSet.opFunctorCompOpFunctorIso.app B).hom =
      (SSet.opFunctorCompOpFunctorIso.app A).hom ≫ f :=
  SSet.opFunctorCompOpFunctorIso.hom.naturality f

private theorem mem_boundary_zero (m : ℕ) (x : (Δ[m + 1] : SSet.{u}) _⦋0⦌) :
    x ∈ (SSet.boundary (m + 1)).obj (op ⦋0⦌) := by
  rw [SSet.mem_boundary_iff_notMem_range]
  let i : Fin (m + 2) := stdSimplex.obj₀Equiv x
  refine ⟨if i = 0 then 1 else 0, ?_⟩
  rintro ⟨j, hj⟩
  have hj0 : j = 0 := Fin.eq_zero j
  subst hj0
  have hval : x 0 = i := rfl
  rw [hval] at hj
  split_ifs at hj with hi
  · rw [hi] at hj; exact Nat.zero_ne_one (congrArg Fin.val hj)
  · exact hi hj

theorem postnikovIndexEdge_app_zero {b a : postnikovPoset.{u}} (h : b ≤ a) (i : Fin 2) :
    postnikovIndexVertex ((postnikovIndexEdge h).app (op ⦋0⦌) (iv i)) =
      if i = 0 then a else b := by
  unfold postnikovIndexVertex postnikovIndexEdge
  rw [opEdgeMap_app_zero_aux]
  let σ : postnikovNerve.{u} _⦋1⦌ := ComposableArrows.mk₁ (homOfLE h)
  fin_cases i
  · change ((SSet.yonedaEquiv.symm σ).app (op ⦋0⦌) (iv 1)).obj 0 = a
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm σ =
        SSet.yonedaEquiv.symm (postnikovNerveVertex a) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      apply nerve.ext_of_isThin; funext k; fin_cases k; rfl
    have h2 := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ postnikovNerve.{u} ↦ (SSet.yonedaEquiv u).obj 0) h1
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h2
    exact h2
  · change ((SSet.yonedaEquiv.symm σ).app (op ⦋0⦌) (iv 0)).obj 0 = b
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm σ =
        SSet.yonedaEquiv.symm (postnikovNerveVertex b) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      apply nerve.ext_of_isThin; funext k; fin_cases k; rfl
    have h2 := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ postnikovNerve.{u} ↦ (SSet.yonedaEquiv u).obj 0) h0
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h2
    exact h2

@[simp]
theorem postnikovIndexEdge_zero {b a : postnikovPoset.{u}} (h : b ≤ a) :
    (postnikovIndexEdge h).app (op ⦋0⦌) (iv 0) = postnikovIndexVertexOf a :=
  postnikovIndexVertex_eq_iff.1 (by simpa using postnikovIndexEdge_app_zero h 0)

@[simp]
theorem postnikovIndexEdge_one {b a : postnikovPoset.{u}} (h : b ≤ a) :
    (postnikovIndexEdge h).app (op ⦋0⦌) (iv 1) = postnikovIndexVertexOf b :=
  postnikovIndexVertex_eq_iff.1 (by simpa using postnikovIndexEdge_app_zero h 1)

private theorem opEdgeMap_opEdgeMap {S : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ S.op) :
    opEdgeMap (opEdgeMap f ≫ (SSet.opFunctorCompOpFunctorIso.app S).hom) = f := by
  rw [opEdgeMap_comp]
  have h1 : opFunctor.map (SSet.opFunctorCompOpFunctorIso.app S).hom =
      SSet.opFunctorCompOpFunctorIso.hom.app S.op := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [h1]
  exact LeanFormalizations.Quasicategories.opEdgeMap_opEdgeMap_hom f

theorem postnikovIndexEdge_refl (a : postnikovPoset.{u}) :
    postnikovIndexEdge (le_refl a) = SSet.const (postnikovIndexVertexOf a) := by
  have hnerve : postnikovNerveEdge (le_refl a) = SSet.const (postnikovNerveVertex a) := by
    apply SSet.yonedaEquiv.injective
    let σ' : postnikovNerve.{u} _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (le_refl a))
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ') =
      SSet.yonedaEquiv (SSet.const (postnikovNerveVertex a) : (Δ[1] : SSet.{u}) ⟶ postnikovNerve.{u})
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin
    funext k
    fin_cases k <;> rfl
  rw [postnikovIndexEdge, hnerve]
  apply SSet.yonedaEquiv.injective
  rfl

/-- Every edge of `N(ℤ_{≥ 0}^∞)^op` has the form `postnikovIndexEdge h` for a unique `b ≤ a`. -/
theorem eq_postnikovIndexEdge (f : (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u}) :
    ∃ (b a : postnikovPoset.{u}) (h : b ≤ a), f = postnikovIndexEdge h := by
  let g : (Δ[1] : SSet.{u}) ⟶ postnikovNerve.{u} :=
    opEdgeMap f ≫ (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).hom
  let σ : postnikovNerve.{u} _⦋1⦌ := SSet.yonedaEquiv g
  let b : postnikovPoset.{u} := σ.obj 0
  let a : postnikovPoset.{u} := σ.obj 1
  have hba : b ≤ a := leOfHom (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  refine ⟨b, a, hba, ?_⟩
  have hg : g = postnikovNerveEdge hba := by
    apply SSet.yonedaEquiv.injective
    let σ' : postnikovNerve.{u} _⦋1⦌ := ComposableArrows.mk₁ (homOfLE hba)
    change SSet.yonedaEquiv g = SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ')
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin
    funext k
    fin_cases k <;> rfl
  rw [postnikovIndexEdge, ← hg]
  exact (opEdgeMap_opEdgeMap f).symm

/-- **HTT Definition 5.5.6.23 / Lemma 7.2.1.11**: the ∞-category of towers
`Fun(N(ℤ_{≥ 0}^∞)^op, X)` in `X`. -/
abbrev towerCategory (X : SSet.{u}) : SSet.{u} :=
  (ihom postnikovIndex.{u}).obj X

/-- Evaluation at `∞`: `Fun(N(ℤ_{≥ 0}^∞)^op, X) ⟶ X`. -/
def towerEvalTop (X : SSet.{u}) : towerCategory X ⟶ X :=
  lift (SSet.const postnikovTopVertex.{u}) (𝟙 (towerCategory X)) ≫
    (ihom.ev postnikovIndex.{u}).app X

@[reassoc]
theorem comp_towerEvalTop {K X : SSet.{u}} (g : K ⟶ towerCategory X) :
    g ≫ towerEvalTop X = lift (SSet.const postnikovTopVertex.{u}) (𝟙 K) ≫ uncurry g := by
  unfold towerEvalTop
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
  change lift (SSet.const postnikovTopVertex.{u}) g ≫ (ihom.ev postnikovIndex.{u}).app X =
    lift (SSet.const postnikovTopVertex.{u}) (𝟙 K) ≫ (postnikovIndex.{u} ◁ g) ≫
      (ihom.ev postnikovIndex.{u}).app X
  rw [← Category.assoc]
  congr 1

/-- Convert a vertex of `towerCategory X` to the corresponding diagram `N(ℤ_{≥ 0}^∞)^op ⟶ X`. -/
def towerVertexDiagram {X : SSet.{u}} (v : (towerCategory X) _⦋0⦌) : postnikovIndex.{u} ⟶ X :=
  lift (𝟙 postnikovIndex.{u}) (SSet.const (iv 0)) ≫ uncurry (SSet.yonedaEquiv.symm v)

/-- Convert a diagram `N(ℤ_{≥ 0}^∞)^op ⟶ X` to the corresponding vertex of `towerCategory X`. -/
def towerDiagramVertex {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) : (towerCategory X) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst postnikovIndex.{u} Δ[0] ≫ F))

@[simp]
theorem towerVertexDiagram_towerDiagramVertex {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) :
    towerVertexDiagram (towerDiagramVertex F) = F := by
  unfold towerVertexDiagram towerDiagramVertex
  rw [Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, Category.id_comp]

@[simp]
theorem towerDiagramVertex_towerVertexDiagram {X : SSet.{u}} (v : (towerCategory X) _⦋0⦌) :
    towerDiagramVertex (towerVertexDiagram v) = v := by
  unfold towerDiagramVertex towerVertexDiagram
  have h : fst postnikovIndex.{u} Δ[0] ≫ lift (𝟙 postnikovIndex.{u}) (SSet.const (iv 0)) =
      𝟙 (postnikovIndex.{u} ⊗ Δ[0]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, h, Category.id_comp, curry_uncurry, Equiv.apply_symm_apply]

theorem towerEvalTop_app_zero {X : SSet.{u}} (v : (towerCategory X) _⦋0⦌) :
    (towerEvalTop X).app (op ⦋0⦌) v =
      (towerVertexDiagram v).app (op ⦋0⦌) postnikovTopVertex.{u} := by
  have h := congrArg SSet.yonedaEquiv (comp_towerEvalTop (SSet.yonedaEquiv.symm v))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  rw [h]
  unfold towerVertexDiagram
  have h1 : SSet.const postnikovTopVertex.{u} ≫
      lift (𝟙 postnikovIndex.{u}) (SSet.const (iv 0)) =
      lift (SSet.const postnikovTopVertex.{u}) (𝟙 Δ[0]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h2 := congrArg SSet.yonedaEquiv
    (show SSet.const postnikovTopVertex.{u} ≫
        (lift (𝟙 postnikovIndex.{u}) (SSet.const (iv 0)) ≫ uncurry (SSet.yonedaEquiv.symm v)) =
        lift (SSet.const postnikovTopVertex.{u}) (𝟙 Δ[0]) ≫ uncurry (SSet.yonedaEquiv.symm v) by
      rw [← Category.assoc, h1])
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
  exact h2.symm

/-! ### Section 2: Postnikov towers (`HTT Definition 5.5.6.23 / Lemma 7.2.1.11`) -/

/-- **HTT Definition 5.5.6.23**: a tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ X` is a *Postnikov tower* if
for every `n : ℕ`, the edge `F(∞ → n) : F(∞) → F(n)` exhibits `F(n)` as an `n`-truncation
(i.e. `τ≤n X`-localization) of `F(∞)`. -/
@[expose]
def IsPostnikovTower {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) : Prop :=
  ∀ n : ℕ, IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X) (postnikovTopToNatEdge.{u} n ≫ F)

/-- The object property on `h(Fun(N(ℤ_{≥ 0}^∞)^op, X))` selecting Postnikov towers. -/
@[expose]
def postnikovTowerProperty (X : SSet.{u}) : ObjectProperty (towerCategory X).HomotopyCategory :=
  fun v ↦ IsPostnikovTower (towerVertexDiagram (SSet.HomotopyCategory.objEquiv v))

/-- **HTT Lemma 7.2.1.11**: the full subcategory `X_τ ⊆ Fun(N(ℤ_{≥ 0}^∞)^op, X)` spanned by
the Postnikov towers. -/
abbrev postnikovTowers (X : SSet.{u}) : (towerCategory X).Subcomplex :=
  fullSubcategory (towerCategory X) (postnikovTowerProperty X)

/-- Evaluation at `∞` restricted to Postnikov towers: `X_τ ⟶ X`. -/
def postnikovEvalTop (X : SSet.{u}) : (postnikovTowers X : SSet.{u}) ⟶ X :=
  (postnikovTowers X).ι ≫ towerEvalTop X

/-- Postnikov towers have `n`-truncated value at every `n : ℕ`. -/
theorem IsPostnikovTower.isTruncatedObject {X : SSet.{u}} {F : postnikovIndex.{u} ⟶ X}
    (hF : IsPostnikovTower F) (n : ℕ) :
    IsTruncatedObject (n : ℤ) (F.app (op ⦋0⦌) (postnikovNatVertex.{u} n)) := by
  have hloc := (hF n).1
  change IsTruncatedObject (n : ℤ) ((postnikovTopToNatEdge.{u} n ≫ F).app (op ⦋0⦌) (iv 1)) at hloc
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hloc
  have h1 : (postnikovTopToNatEdge.{u} n).app (op ⦋0⦌) (iv 1) = postnikovNatVertex.{u} n :=
    postnikovIndexEdge_one _
  rwa [h1] at hloc

/-! ### Section 3: The total truncation fibration `p : E ⟶ N(ℤ_{≥ 0}^∞)^op` -/

/-- Object property on `X × N(ℤ_{≥ 0}^∞)^op` selecting pairs `(x, k)` where `x` is `n`-truncated
whenever `k = n ∈ ℕ` (and imposing no condition when `k = ∞`). -/
@[expose]
def postnikovTotalProp (X : SSet.{u}) :
    ObjectProperty (X ⊗ postnikovIndex.{u}).HomotopyCategory :=
  fun z ↦
    let v := SSet.HomotopyCategory.objEquiv z
    match postnikovIndexVertex v.2 with
    | none => True
    | some n => IsTruncatedObject (n.down : ℤ) v.1

/-- The full subcategory `E ⊆ X × N(ℤ_{≥ 0}^∞)^op` of HTT Remark 5.5.6.24 and Lemma 7.2.1.11. -/
abbrev postnikovTotalSubcomplex (X : SSet.{u}) : (X ⊗ postnikovIndex.{u}).Subcomplex :=
  fullSubcategory (X ⊗ postnikovIndex.{u}) (postnikovTotalProp X)

/-- Underlying simplicial set of the total space `E`. -/
abbrev postnikovTotal (X : SSet.{u}) : SSet.{u} :=
  (postnikovTotalSubcomplex X : SSet.{u})

/-- Projection `p : E ⟶ N(ℤ_{≥ 0}^∞)^op`. -/
@[expose]
def postnikovProj (X : SSet.{u}) : postnikovTotal X ⟶ postnikovIndex.{u} :=
  (postnikovTotalSubcomplex X).ι ≫ snd X postnikovIndex.{u}

private theorem innerFibration_snd_postnikovIndex (X : SSet.{u}) [X.Quasicategory] :
    InnerFibration (snd X postnikovIndex.{u}) := by
  have h0 : InnerFibration (stdSimplex.isTerminalObj₀.from X) :=
    (MarkedSSet.isCartesianFibration_toPoint X).innerFibration
  have pb : IsPullback (fst X postnikovIndex.{u}) (snd X postnikovIndex.{u})
      (stdSimplex.isTerminalObj₀.from X) (stdSimplex.isTerminalObj₀.from postnikovIndex.{u}) :=
    { w := stdSimplex.isTerminalObj₀.hom_ext _ _
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ lift s.fst s.snd)
        (fun s ↦ CartesianMonoidalCategory.lift_fst _ _)
        (fun s ↦ CartesianMonoidalCategory.lift_snd _ _)
        (fun s m hm₁ hm₂ ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · rw [hm₁, CartesianMonoidalCategory.lift_fst]
          · rw [hm₂, CartesianMonoidalCategory.lift_snd])⟩ }
  rw [innerFibration_iff] at h0 ⊢
  exact innerFibrations.of_isPullback pb h0

private theorem innerFibration_postnikovProj {X : SSet.{u}} [X.Quasicategory] :
    InnerFibration (postnikovProj X) := by
  have h1 := (innerFibration_iff _).1
    (innerFibration_fullSubcategory_ι (postnikovTotalProp X))
  have h2 := (innerFibration_iff _).1 (innerFibration_snd_postnikovIndex X)
  exact (innerFibration_iff _).2 (innerFibrations.comp_mem _ _ h1 h2)

private theorem isCartesianEdge_postnikovProj_of_const_fst
    {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ postnikovTotal X) (y : X _⦋0⦌)
    (hy : e ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u} = SSet.const y) :
    IsCartesianEdge (postnikovProj X) e := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n d c sq hlast
  have hCartX : IsCartesianEdge (stdSimplex.isTerminalObj₀.from X)
      (SSet.const y : (Δ[1] : SSet.{u}) ⟶ X) :=
    (MarkedSSet.isCartesianFibration_toPoint X).isCartesianEdge_const y
  have sqX : CommSq (d ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u})
      (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι (stdSimplex.isTerminalObj₀.from X)
      (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hlastX : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
      (d ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u}) = SSet.const y := by
    rw [← Category.assoc, hlast, hy]
  obtain ⟨⟨lX⟩⟩ := (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 hCartX n sqX hlastX
  let lProd : (Δ[0 + n + 2] : SSet.{u}) ⟶ X ⊗ postnikovIndex.{u} := lift lX.l c
  have hRange : Subcomplex.range lProd ≤ postnikovTotalSubcomplex X := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    let v' : (horn (0 + n + 2) (Fin.last (0 + n + 2)) : SSet.{u}) _⦋0⦌ :=
      ⟨v, by rw [horn_obj_zero]; trivial⟩
    have hv : lProd.app (op ⦋0⦌) v =
        (d ≫ (postnikovTotalSubcomplex X).ι).app (op ⦋0⦌) v' := by
      have hcomm : (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ lProd =
          d ≫ (postnikovTotalSubcomplex X).ι := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, lX.fac_left, Category.assoc]
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← sq.w, Category.assoc,
            postnikovProj]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋0⦌)) v'
    rw [← mem_fullSubcategory_obj_zero (postnikovTotalProp X), hv]
    exact (d.app (op ⦋0⦌) v').property
  let l : (Δ[0 + n + 2] : SSet.{u}) ⟶ postnikovTotal X := Subcomplex.lift lProd hRange
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (cancel_mono (postnikovTotalSubcomplex X).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, lX.fac_left, Category.assoc]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← sq.w, Category.assoc,
        postnikovProj]
  · rw [postnikovProj, ← Category.assoc, Subcomplex.lift_ι,
      CartesianMonoidalCategory.lift_snd]

/-- **HTT Lemma 7.2.1.11 (Step 1)**: the projection `p : E ⟶ N(ℤ_{≥ 0}^∞)^op` is a Cartesian
fibration, because every `m`-truncated object is also `n`-truncated for `m ≤ n`. -/
theorem isCartesianFibration_postnikovProj {X : SSet.{u}} [X.Quasicategory] :
    IsCartesianFibration (postnikovProj X) := by
  refine ⟨innerFibration_postnikovProj, fun g y hy ↦ ?_⟩
  obtain ⟨b, a, hba, rfl⟩ := eq_postnikovIndexEdge g
  let y₀ : X _⦋0⦌ :=
    (y ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u}).app (op ⦋0⦌) (iv 0)
  have hyProp : postnikovTotalProp X
      (SSet.HomotopyCategory.mk ((y ≫ (postnikovTotalSubcomplex X).ι).app (op ⦋0⦌) (iv 0))) := by
    have hmem := ((y.app (op ⦋0⦌) (iv 0))).property
    rwa [mem_fullSubcategory_obj_zero (postnikovTotalProp X)] at hmem
  have hySnd : ((y ≫ (postnikovTotalSubcomplex X).ι).app (op ⦋0⦌) (iv 0)).2 =
      postnikovIndexVertexOf b := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hy (op ⦋0⦌)) (iv 0)
    change ((y ≫ (postnikovTotalSubcomplex X).ι).app (op ⦋0⦌) (iv 0)).2 =
      (postnikovIndexEdge hba).app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (iv 0)) at h1
    have hδ0 : (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (iv 0) = iv 1 := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hδ0, postnikovIndexEdge_one] at h1
    exact h1
  have hyTrunc : ∀ n : ℕ, b = ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u}) →
      IsTruncatedObject (n : ℤ) y₀ := by
    intro n hbn
    change (match postnikovIndexVertex ((y ≫ (postnikovTotalSubcomplex X).ι).app (op ⦋0⦌) (iv 0)).2 with
      | none => True
      | some k => IsTruncatedObject (k.down : ℤ)
          ((y ≫ (postnikovTotalSubcomplex X).ι).app (op ⦋0⦌) (iv 0)).1) at hyProp
    rw [hySnd, postnikovIndexVertex_of, hbn] at hyProp
    exact hyProp
  have hRange : Subcomplex.range (lift (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ X)
      (postnikovIndexEdge hba)) ≤ postnikovTotalSubcomplex X := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hvFst : ((lift (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ X)
        (postnikovIndexEdge hba)).app (op ⦋0⦌) v).1 = y₀ := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_fst (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ X)
          (postnikovIndexEdge hba)) (op ⦋0⦌)) v
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h.trans (by simp [SSet.const_app])
    have hvSnd : ((lift (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ X)
        (postnikovIndexEdge hba)).app (op ⦋0⦌) v).2 =
        (postnikovIndexEdge hba).app (op ⦋0⦌) v := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_snd (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ X)
          (postnikovIndexEdge hba)) (op ⦋0⦌)) v
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h
    change match postnikovIndexVertex ((lift (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ X)
        (postnikovIndexEdge hba)).app (op ⦋0⦌) v).2 with
      | none => True
      | some n => IsTruncatedObject (n.down : ℤ)
          ((lift (SSet.const y₀ : (Δ[1] : SSet.{u}) ⟶ X)
            (postnikovIndexEdge hba)).app (op ⦋0⦌) v).1
    rw [hvFst, hvSnd]
    have hv : v = iv (stdSimplex.obj₀Equiv v) := (Equiv.symm_apply_apply _ _).symm
    rw [hv, postnikovIndexEdge_app_zero hba]
    split_ifs
    · cases a with
      | none => trivial
      | some m =>
        cases b with
        | none =>
          have htop : (⊤ : postnikovPoset.{u}) ≤ (m : postnikovPoset.{u}) := hba
          exact absurd htop (by simp)
        | some n =>
          have hnm : n.down ≤ m.down := ULift.up_le.1 (WithTop.coe_le_coe.1 hba)
          exact IsTruncatedObject.mono (Int.ofNat_le.2 hnm) (hyTrunc n.down rfl)
    · cases b with
      | none => trivial
      | some n => exact hyTrunc n.down rfl
  let f' : (Δ[1] : SSet.{u}) ⟶ postnikovTotal X := Subcomplex.lift _ hRange
  refine ⟨f', ?_, ?_, ?_⟩
  · apply (cancel_mono (postnikovTotalSubcomplex X).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, Category.assoc]
      exact congrArg ((y ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u}).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _))
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
      simpa only [Category.assoc, postnikovProj] using hy.symm
  · rw [postnikovProj, ← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd]
  · exact isCartesianEdge_postnikovProj_of_const_fst f' y₀
      (by rw [← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_fst])

/-! ### Section 4: CoCartesian edges and coCartesian fibration (`HTT Lemma 7.2.1.11`) -/

/-- Every degenerate edge of `postnikovTotal X` is `postnikovProj X`-coCartesian. -/
private theorem isCocartesianEdge_postnikovProj_const {X : SSet.{u}} [X.Quasicategory]
    (v : (postnikovTotal X) _⦋0⦌) :
    IsCocartesianEdge (postnikovProj X) (SSet.const v) := by
  have : InnerFibration (postnikovProj X) := innerFibration_postnikovProj
  have hInnerOp : InnerFibration (opFunctor.map (postnikovProj X)) :=
    (innerFibration_iff _).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).1
        ((innerFibration_iff _).1 inferInstance))
  have hConstOp : opEdgeMap (SSet.const v : (Δ[1] : SSet.{u}) ⟶ postnikovTotal X) =
      SSet.const (SSet.opObjEquiv.symm v) := by
    apply SSet.yonedaEquiv.injective
    rfl
  have : ((𝟭 SSet.{u}).obj postnikovNerve.{u}).Quasicategory :=
    inferInstanceAs postnikovNerve.{u}.Quasicategory
  have hInnerBase : InnerFibration
      ((SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).hom ≫
        stdSimplex.isTerminalObj₀.from postnikovNerve.{u}) :=
    (innerFibration_iff _).2 (innerFibrations.comp_mem _ _ (innerFibrations.of_isIso _)
      ((innerFibration_iff _).1 (MarkedSSet.isCartesianFibration_toPoint _).innerFibration))
  have : (opFunctor.obj postnikovIndex.{u}).Quasicategory :=
    SSet.quasicategory_of_innerFibration
      ((SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).hom ≫
        stdSimplex.isTerminalObj₀.from postnikovNerve.{u})
  unfold IsCocartesianEdge
  rw [hConstOp]
  exact isPCartesianEdge_const (opFunctor.map (postnikovProj X)) (SSet.opObjEquiv.symm v)

/-- Monotonicity of vertices along any simplex `c : Δ[m] ⟶ postnikovIndex`: if `j₁ ≤ j₂` then
`c(j₂) ≤ c(j₁)` in `ℤ_{≥ 0}^∞`. -/
private theorem postnikovIndex_simplex_antitone {m : ℕ}
    (c : (Δ[m] : SSet.{u}) ⟶ postnikovIndex.{u}) {j₁ j₂ : Fin (m + 1)} (hj : j₁ ≤ j₂) :
    postnikovIndexVertex (c.app (op ⦋0⦌) (iv j₂)) ≤
      postnikovIndexVertex (c.app (op ⦋0⦌) (iv j₁)) := by
  let cOp : (Δ[m] : SSet.{u}) ⟶ postnikovNerve.{u} :=
    (stdSimplex.opIso.{u} ⦋m⦌).inv ≫ opFunctor.map c ≫
      (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).hom
  let σ : postnikovNerve.{u} _⦋m⦌ := SSet.yonedaEquiv cOp
  have hobj (j : Fin (m + 1)) :
      σ.obj j = postnikovIndexVertex (c.app (op ⦋0⦌) (iv j.rev)) := by
    have hconst : (SSet.const (iv j) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫ (stdSimplex.opIso.{u} ⦋m⦌).inv =
        (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
          opFunctor.map (SSet.const (iv j.rev) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) := by
      apply SSet.yonedaEquiv.injective
      rfl
    have h1 : (SSet.const (iv j) : (Δ[0] : SSet.{u}) ⟶ Δ[m]) ≫ cOp =
        SSet.const (SSet.opObjEquiv (c.app (op ⦋0⦌) (iv j.rev))) := by
      dsimp only [cOp]
      rw [← Category.assoc, hconst, Category.assoc, ← opFunctor.map_comp_assoc, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rfl
    have h2 := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ postnikovNerve.{u} ↦ (SSet.yonedaEquiv u).obj 0) h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
    have h3 : ((cOp.app (op ⦋0⦌)) (iv j)).obj 0 = σ.obj j := by
      have hnat := ConcreteCategory.congr_hom
        (cOp.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))
      have hmap : (Δ[m] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) = iv j := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hmap] at hnat
      exact congrArg (fun x : postnikovNerve.{u} _⦋0⦌ ↦ x.obj 0) hnat
    exact h3.symm.trans h2
  have hrev : j₂.rev ≤ j₁.rev := Fin.rev_le_rev.2 hj
  have hle := leOfHom (σ.map (homOfLE hrev))
  rw [hobj j₂.rev, hobj j₁.rev, Fin.rev_rev, Fin.rev_rev] at hle
  exact hle

/-- Construct a simplex `Δ[m] ⟶ postnikovIndex` sending `0 ↦ a` and every `j ≥ 1` to `b`
(for `b ≤ a`). -/
private def postnikovIndexStepSimplex (m : ℕ) {b a : postnikovPoset.{u}} (hba : b ≤ a) :
    (Δ[m + 1] : SSet.{u}) ⟶ postnikovIndex.{u} :=
  let φ : Fin (m + 2) →o postnikovPoset.{u} :=
    ⟨fun j ↦ if j = Fin.last (m + 1) then a else b, fun j₁ j₂ h ↦ by
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (le_antisymm (Fin.le_last j₂) (h1 ▸ h)) h2
      · exact hba
      · exact le_rfl⟩
  let σ : postnikovNerve.{u} _⦋m + 1⦌ := φ.monotone.functor
  (stdSimplex.opIso.{u} ⦋m + 1⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm σ)

private theorem postnikovIndexStepSimplex_app_zero (m : ℕ) {b a : postnikovPoset.{u}}
    (hba : b ≤ a) (j : Fin (m + 2)) :
    postnikovIndexVertex ((postnikovIndexStepSimplex m hba).app (op ⦋0⦌) (iv j)) =
      if j = 0 then a else b := by
  have h1 : (SSet.const (iv j) : (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) ≫
      (stdSimplex.opIso.{u} ⦋m + 1⦌).inv =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        opFunctor.map (SSet.const (iv j.rev) : (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) := by
    apply SSet.yonedaEquiv.injective
    rfl
  have h2 : (SSet.const (iv j) : (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) ≫ postnikovIndexStepSimplex m hba =
      SSet.const (postnikovIndexVertexOf (if j = 0 then a else b)) := by
    unfold postnikovIndexStepSimplex
    rw [← Category.assoc, h1, Category.assoc, ← opFunctor.map_comp]
    apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    change _ = SSet.opObjEquiv (SSet.opObjEquiv.symm (postnikovNerveVertex (if j = 0 then a else b)))
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin
    funext k
    fin_cases k
    change (if j.rev = Fin.last (m + 1) then a else b) = (if j = 0 then a else b)
    have hiff : j.rev = Fin.last (m + 1) ↔ j = 0 := by
      constructor
      · intro hj; exact Fin.rev_injective (hj.trans (Fin.rev_zero (m + 1)).symm)
      · rintro rfl; exact Fin.rev_zero (m + 1)
    by_cases hj : j = 0
    · simp only [hj, Fin.rev_zero, ↓reduceIte]
    · simp only [hj, mt hiff.1 hj, ↓reduceIte]
  have h3 := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ postnikovIndex.{u} ↦
      postnikovIndexVertex (SSet.yonedaEquiv u)) h2
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const,
    postnikovIndexVertex_of] at h3
  exact h3

private theorem postnikovIndexStepSimplex_initialEdge (k : ℕ) {b a : postnikovPoset.{u}}
    (hba : b ≤ a) :
    stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + k + 3)) 1 (Fin.zero_le _)) ≫
      postnikovIndexStepSimplex (0 + k + 1) hba = postnikovIndexEdge hba := by
  let lhs := stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + k + 3)) 1 (Fin.zero_le _)) ≫
    postnikovIndexStepSimplex (0 + k + 1) hba
  obtain ⟨b', a', hba', heq⟩ := eq_postnikovIndexEdge lhs
  have h0 : a' = a := by
    have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u} ↦
      postnikovIndexVertex (f.app (op ⦋0⦌) (iv 0))) heq
    rw [postnikovIndexEdge_zero, postnikovIndexVertex_of] at h
    have hl : postnikovIndexVertex (lhs.app (op ⦋0⦌) (iv 0)) = a := by
      dsimp only [lhs]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      have hv : (stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + k + 3)) 1 (Fin.zero_le _))).app
          (op ⦋0⦌) (iv 0) = iv 0 := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [hv, postnikovIndexStepSimplex_app_zero]; rfl
    exact h.symm.trans hl
  have h1 : b' = b := by
    have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u} ↦
      postnikovIndexVertex (f.app (op ⦋0⦌) (iv 1))) heq
    rw [postnikovIndexEdge_one, postnikovIndexVertex_of] at h
    have hl : postnikovIndexVertex (lhs.app (op ⦋0⦌) (iv 1)) = b := by
      dsimp only [lhs]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      have hv : (stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + k + 3)) 1 (Fin.zero_le _))).app
          (op ⦋0⦌) (iv 1) = iv 1 := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [hv, postnikovIndexStepSimplex_app_zero]; rfl
    exact h.symm.trans hl
  subst h0 h1
  exact heq

/-- **Key characterization of coCartesian edges of `postnikovProj X`**: an edge
`e : Δ[1] ⟶ E` whose target lies over `n ∈ ℕ` is `postnikovProj X`-coCartesian if and only if
its `X`-component is a `τ≤n X`-localization morphism. -/
theorem isCocartesianEdge_postnikovProj_of_nat_target_iff {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ postnikovTotal X) (n : ℕ)
    (he1 : postnikovIndexVertex ((e ≫ postnikovProj X).app (op ⦋0⦌) (iv 1)) =
      (ULift.up n : ULift.{u} ℕ)) :
    IsCocartesianEdge (postnikovProj X) e ↔
      IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X)
        (e ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u}) := by
  let P := truncatedObjectProperty (n : ℤ) X
  let u : (Δ[1] : SSet.{u}) ⟶ X := e ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u}
  have hu1 : P (SSet.HomotopyCategory.mk (u.app (op ⦋0⦌) (iv 1))) := by
    have hmem := (e.app (op ⦋0⦌) (iv 1)).property
    rw [mem_fullSubcategory_obj_zero (postnikovTotalProp X)] at hmem
    change (match postnikovIndexVertex ((e ≫ postnikovProj X).app (op ⦋0⦌) (iv 1)) with
      | none => True
      | some k => IsTruncatedObject (k.down : ℤ) (u.app (op ⦋0⦌) (iv 1))) at hmem
    rw [he1] at hmem
    exact hmem
  let c₀ : X _⦋0⦌ := u.app (op ⦋0⦌) (iv 0)
  have hu0 : stdSimplex.δ (1 : Fin 2) ≫ u = SSet.const c₀ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const]
  -- Compare via `isCocartesianEdge_iff_hasLift_firstOuterHorn` and `isLocalizationMorphism_iff_isInitial`.
  rw [isLocalizationMorphism_iff_isInitial P u hu1, isInitial_iff_boundary,
    isCocartesianEdge_iff_hasLift_firstOuterHorn]
  have hFirstEdge (k : ℕ) :
      firstOuterHornInitialEdge.{u} k =
        LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} k := by
    apply (cancel_mono (horn (0 + k + 2) 0).ι).1
    rw [firstOuterHornInitialEdge_ι, LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
  have hStd00 : (simplicialJoinStdIso.{u} 0 0).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom :=
    LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
      ((simplicialJoinStdIso_inl 0 0).trans
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm)
      ((simplicialJoinStdIso_inr 0 0).trans
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm)
  -- Helper: `prefixPointJoinBoundaryIso` sends vertex `0` of `Δ[0]` to `0` and vertex `j` of `∂Δ[k+1]` to `j.succ`.
  have hBaseVertex (k : ℕ) (j : Fin (k + 2)) :
      (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[k + 1] ≫
        (prefixPointJoinBoundaryIso (k + 1)).hom ≫
        (horn (k + 2) 0).ι).app (op ⦋0⦌) ⟨iv j, mem_boundary_zero k (iv j)⟩ =
      iv j.succ := by
    have hcomp : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[k + 1] ≫
        (prefixPointJoinBoundaryIso (k + 1)).hom ≫ (horn (k + 2) 0).ι =
        (boundary (k + 1)).ι ≫ stdSimplex.δ (0 : Fin (k + 3)) := by
      rw [prefixPointJoinBoundaryIso_hom_ι, ← Category.assoc,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
        prefixPointJoinStdIso_base]
    rw [hcomp]
    apply stdSimplex.obj₀Equiv.injective
    rfl
  constructor
  · -- (→) From first-outer-horn lifting in `E`, lift boundaries in `(τ≤n X)_{c₀/}`.
    intro hHorn k f hf0
    revert f hf0
    rw [← Nat.zero_add k]
    intro f hf0
    let a0 : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ⟶ X :=
      (simplicialUndercategoryHomEquiv (SSet.const c₀) ∂Δ[0 + k + 1] (f ≫ pullback.fst _ _)).val
    have ha0_inl : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ≫ a0 = SSet.const c₀ :=
      (simplicialUndercategoryHomEquiv (SSet.const c₀) ∂Δ[0 + k + 1] (f ≫ pullback.fst _ _)).property
    have ha0_inr : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ≫ a0 =
        f ≫ pullback.snd _ _ ≫ (fullSubcategory X P).ι := by
      have hproj := simplicialUndercategoryProjection_homEquiv (SSet.const c₀)
        (f ≫ pullback.fst _ _)
      rw [Category.assoc, pullback.condition] at hproj
      exact hproj.symm
    let dX : (Λ[0 + k + 2, 0] : SSet.{u}) ⟶ X := (prefixPointJoinBoundaryIso (0 + k + 1)).inv ≫ a0
    have hdX_init : firstOuterHornInitialEdge k ≫ dX = u := by
      rw [← boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso k]
      change (boundaryConeInitialEdge k ≫ (prefixPointJoinBoundaryIso (0 + k + 1)).hom) ≫
        (prefixPointJoinBoundaryIso (0 + k + 1)).inv ≫ a0 = u
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      unfold boundaryConeInitialEdge
      have hf0' : SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + k)) ≫ f =
          SSet.yonedaEquiv.symm (localizationUndercategoryVertex P u hu1) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hf0
      have hFst : SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + k)) ≫ f ≫ pullback.fst _ _ =
          (simplicialUndercategoryHomEquiv (SSet.const c₀) Δ[0]).symm
            ⟨(simplicialJoinStdIso 0 0).hom ≫ u, by
              rw [hStd00]
              change LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
                (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ u = SSet.const c₀
              rw [← Category.assoc,
                LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl, hu0]⟩ := by
        rw [← Category.assoc, hf0']
        unfold localizationUndercategoryVertex
        rw [Equiv.symm_apply_apply, pullback.lift_fst]
      have hNat := simplicialUndercategoryHomEquiv_naturality (SSet.const c₀)
        (SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + k))) (f ≫ pullback.fst _ _)
      rw [hFst, Equiv.apply_symm_apply] at hNat
      rw [Category.assoc]
      have hNat' : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + k))) ≫ a0 =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ u :=
        hNat.symm.trans (congrArg (· ≫ u) hStd00)
      rw [hNat']
      exact Iso.inv_hom_id_assoc (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0) u
    obtain ⟨b, a, hba, heBase⟩ := eq_postnikovIndexEdge (e ≫ postnikovProj X)
    have hb : b = (ULift.up n : ULift.{u} ℕ) := by
      have h := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u} ↦
        postnikovIndexVertex (f.app (op ⦋0⦌) (iv 1))) heBase
      rw [he1, postnikovIndexEdge_one, postnikovIndexVertex_of] at h
      exact h.symm
    subst hb
    let c : (Δ[0 + k + 2] : SSet.{u}) ⟶ postnikovIndex.{u} :=
      postnikovIndexStepSimplex (0 + k + 1) hba
    have hRange : Subcomplex.range (lift dX ((horn (0 + k + 2) 0).ι ≫ c)) ≤
        postnikovTotalSubcomplex X := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      change match postnikovIndexVertex (c.app (op ⦋0⦌) v.val) with
        | none => True
        | some m => IsTruncatedObject (m.down : ℤ) (dX.app (op ⦋0⦌) v)
      have hv : v.val = iv (stdSimplex.obj₀Equiv v.val) := (Equiv.symm_apply_apply _ _).symm
      rw [hv, postnikovIndexStepSimplex_app_zero]
      split_ifs with h0
      · have hv0 : v = (firstOuterHornInitialEdge k).app (op ⦋0⦌) (iv 0) := by
          apply Subtype.ext
          rw [hv, h0]
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app (firstOuterHornInitialEdge_ι k) (op ⦋0⦌)) (iv 0)
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
          exact h.symm
        have hd0 : dX.app (op ⦋0⦌) v = u.app (op ⦋0⦌) (iv 0) := by
          rw [hv0]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hdX_init (op ⦋0⦌)) (iv 0)
        rw [hd0]
        have hmem := (e.app (op ⦋0⦌) (iv 0)).property
        rw [mem_fullSubcategory_obj_zero (postnikovTotalProp X)] at hmem
        change (match postnikovIndexVertex ((e ≫ postnikovProj X).app (op ⦋0⦌) (iv 0)) with
          | none => True
          | some m => IsTruncatedObject (m.down : ℤ) (u.app (op ⦋0⦌) (iv 0))) at hmem
        rw [heBase, postnikovIndexEdge_zero, postnikovIndexVertex_of] at hmem
        exact hmem
      · obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero h0
        let w : (∂Δ[0 + k + 1] : SSet.{u}) _⦋0⦌ := ⟨iv j, mem_boundary_zero (0 + k) (iv j)⟩
        have hvw : (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ≫
            (prefixPointJoinBoundaryIso (0 + k + 1)).hom).app (op ⦋0⦌) w = v := by
          apply Subtype.ext
          have hb' := hBaseVertex (0 + k) j
          rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hb'
          rw [hv, ← hj]
          exact hb'
        have hdw : dX.app (op ⦋0⦌) v =
            (f ≫ pullback.snd _ _ ≫ (fullSubcategory X P).ι).app (op ⦋0⦌) w := by
          rw [← hvw]
          change ((LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ≫
            (prefixPointJoinBoundaryIso (0 + k + 1)).hom) ≫
            (prefixPointJoinBoundaryIso (0 + k + 1)).inv ≫ a0).app (op ⦋0⦌) w = _
          rw [Category.assoc, Iso.hom_inv_id_assoc, ha0_inr]
        rw [hdw]
        exact (mem_fullSubcategory_obj_zero P _).1 ((f ≫ pullback.snd _ _).app (op ⦋0⦌) w).property
    let d : (Λ[0 + k + 2, 0] : SSet.{u}) ⟶ postnikovTotal X := Subcomplex.lift _ hRange
    have sq : CommSq d (horn (0 + k + 2) 0).ι (postnikovProj X) c :=
      ⟨by rw [postnikovProj, ← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd]⟩
    have hinit : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge k ≫ d = e := by
      rw [← hFirstEdge k]
      apply (cancel_mono (postnikovTotalSubcomplex X).ι).1
      rw [Category.assoc, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
        exact hdX_init
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
          firstOuterHornInitialEdge_ι, postnikovIndexStepSimplex_initialEdge, ← heBase]
        rfl
    obtain ⟨⟨l⟩⟩ := hHorn k sq hinit
    let lJoin : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0 + k + 1] ⟶ X :=
      (prefixPointJoinStdIso (0 + k + 1)).hom ≫ l.l ≫ (postnikovTotalSubcomplex X).ι ≫
        fst X postnikovIndex.{u}
    have hlJoin_bdy : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (boundary (0 + k + 1)).ι) ≫ lJoin = a0 := by
      dsimp only [lJoin]
      rw [← Category.assoc, ← prefixPointJoinBoundaryIso_hom_ι, Category.assoc,
        ← Category.assoc (horn (0 + k + 2) 0).ι, l.fac_left, ← Category.assoc d,
        Subcomplex.lift_ι, CartesianMonoidalCategory.lift_fst, Iso.hom_inv_id_assoc]
    have hlJoin_inl : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0 + k + 1] ≫ lJoin = SSet.const c₀ := by
      have h1 : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (boundary (0 + k + 1)).ι) =
          LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0 + k + 1] := by
        rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
      rw [← h1, Category.assoc, hlJoin_bdy, ha0_inl]
    let gU : (Δ[0 + k + 1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ X) :=
      (simplicialUndercategoryHomEquiv (SSet.const c₀) Δ[0 + k + 1]).symm ⟨lJoin, hlJoin_inl⟩
    have hgU_range : Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0 + k + 1] ≫ lJoin) ≤
        fullSubcategory X P := by
      apply range_le_fullSubcategory_of_vertices
      intro j
      let w : (∂Δ[0 + k + 1] : SSet.{u}) _⦋0⦌ := ⟨j, mem_boundary_zero (0 + k) j⟩
      have heval : (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0 + k + 1] ≫ lJoin).app (op ⦋0⦌) j =
          (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ≫ a0).app (op ⦋0⦌) w := by
        rw [← hlJoin_bdy,
          ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1]),
          LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc]
        rfl
      rw [heval, ha0_inr]
      exact (mem_fullSubcategory_obj_zero P _).1 ((f ≫ pullback.snd _ _).app (op ⦋0⦌) w).property
    let gP : (Δ[0 + k + 1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u}) :=
      Subcomplex.lift (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0 + k + 1] ≫ lJoin) hgU_range
    have hg_cond : gU ≫ simplicialUndercategoryProjection (SSet.const c₀) =
        gP ≫ (fullSubcategory X P).ι := by
      rw [simplicialUndercategoryProjection_homEquiv]
      dsimp only [gU, gP]
      rw [Equiv.apply_symm_apply, Subcomplex.lift_ι]
      rfl
    refine ⟨pullback.lift gU gP hg_cond, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply (simplicialUndercategoryHomEquiv (SSet.const c₀) ∂Δ[0 + k + 1]).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_naturality]
      dsimp only [gU]
      rw [Equiv.apply_symm_apply]
      exact hlJoin_bdy
    · apply (cancel_mono (fullSubcategory X P).ι).1
      rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Subcomplex.lift_ι,
        ← Category.assoc, ← LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
        Category.assoc, hlJoin_bdy, ha0_inr, Category.assoc]
  · -- (←) From initiality in `(τ≤n X)_{c₀/}`, solve every first outer horn in `E`.
    intro hInit k d c sq hinit
    rw [← hFirstEdge k] at hinit
    let a0 : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ⟶ X :=
      (prefixPointJoinBoundaryIso (0 + k + 1)).hom ≫ d ≫ (postnikovTotalSubcomplex X).ι ≫
        fst X postnikovIndex.{u}
    have ha0_edge : boundaryConeInitialEdge k ≫ a0 = u := by
      dsimp only [a0]
      rw [← Category.assoc (boundaryConeInitialEdge k),
        boundaryConeInitialEdge_comp_prefixPointJoinBoundaryIso k,
        ← Category.assoc (firstOuterHornInitialEdge k) d, hinit]
    have ha0_inl : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ≫ a0 = SSet.const c₀ := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ boundaryConeInitialEdge k =
          LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] := by
        unfold boundaryConeInitialEdge
        rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl,
          Category.assoc, Iso.hom_inv_id_assoc,
          LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
      rw [← h1, Category.assoc, ha0_edge, hu0]
    have ha0_range : Subcomplex.range (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ≫ a0) ≤
        fullSubcategory X P := by
      apply range_le_fullSubcategory_of_vertices
      intro w
      let j : Fin (0 + k + 2) := stdSimplex.obj₀Equiv w.val
      let v : (Λ[0 + k + 2, 0] : SSet.{u}) _⦋0⦌ :=
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ≫
          (prefixPointJoinBoundaryIso (0 + k + 1)).hom).app (op ⦋0⦌) w
      have hvVal : v.val = iv j.succ := by
        have hw : w = ⟨iv j, mem_boundary_zero (0 + k) (iv j)⟩ := by
          apply Subtype.ext; exact (Equiv.symm_apply_apply _ _).symm
        have hb' := hBaseVertex (0 + k) j
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hb'
        change ((horn (0 + k + 2) 0).ι).app (op ⦋0⦌) v = iv j.succ
        dsimp only [v]
        rw [hw]
        exact hb'
      have hmem := (d.app (op ⦋0⦌) v).property
      rw [mem_fullSubcategory_obj_zero (postnikovTotalProp X)] at hmem
      have hc : (d ≫ postnikovProj X).app (op ⦋0⦌) v = c.app (op ⦋0⦌) (iv j.succ) := by
        rw [sq.w]
        change c.app (op ⦋0⦌) v.val = c.app (op ⦋0⦌) (iv j.succ)
        rw [hvVal]
      have hc1 : postnikovIndexVertex (c.app (op ⦋0⦌) (iv 1)) = (ULift.up n : ULift.{u} ℕ) := by
        have h1 : ((firstOuterHornInitialEdge k ≫ (horn (0 + k + 2) 0).ι) ≫ c).app (op ⦋0⦌) (iv 1) =
            (e ≫ postnikovProj X).app (op ⦋0⦌) (iv 1) := by
          rw [Category.assoc, ← sq.w, ← Category.assoc (firstOuterHornInitialEdge k) d, hinit]
        rw [firstOuterHornInitialEdge_ι] at h1
        have hv1 : (stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + k + 3)) 1 (Fin.zero_le _))).app
            (op ⦋0⦌) (iv 1) = iv 1 := by
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hv1] at h1
        rw [h1, he1]
      have hle : postnikovIndexVertex (c.app (op ⦋0⦌) (iv j.succ)) ≤ (ULift.up n : ULift.{u} ℕ) := by
        rw [← hc1]
        exact postnikovIndex_simplex_antitone c (Fin.succ_le_succ_iff.2 (Fin.zero_le j))
      change (match postnikovIndexVertex ((d ≫ postnikovProj X).app (op ⦋0⦌) v) with
        | none => True
        | some m => IsTruncatedObject (m.down : ℤ) ((d ≫ (postnikovTotalSubcomplex X).ι ≫
            fst X postnikovIndex.{u}).app (op ⦋0⦌) v)) at hmem
      rw [hc] at hmem
      cases hcj : postnikovIndexVertex (c.app (op ⦋0⦌) (iv j.succ)) with
      | none =>
        rw [hcj] at hle
        have htop : (⊤ : postnikovPoset.{u}) ≤ ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u}) := hle
        exact absurd htop (by simp)
      | some m =>
        rw [hcj] at hmem hle
        have hmn : m.down ≤ n := ULift.up_le.1 (WithTop.coe_le_coe.1 hle)
        exact IsTruncatedObject.mono (Int.ofNat_le.2 hmn) hmem
    let fU : (∂Δ[0 + k + 1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ X) :=
      (simplicialUndercategoryHomEquiv (SSet.const c₀) ∂Δ[0 + k + 1]).symm ⟨a0, ha0_inl⟩
    let fP : (∂Δ[0 + k + 1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u}) :=
      Subcomplex.lift (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ≫ a0) ha0_range
    have hf_cond : fU ≫ simplicialUndercategoryProjection (SSet.const c₀) =
        fP ≫ (fullSubcategory X P).ι := by
      rw [simplicialUndercategoryProjection_homEquiv]
      dsimp only [fU, fP]
      rw [Equiv.apply_symm_apply, Subcomplex.lift_ι]
      rfl
    let f : (∂Δ[0 + k + 1] : SSet.{u}) ⟶ localizationUndercategory X P c₀ :=
      pullback.lift fU fP hf_cond
    have hf0 : f.app (op ⦋0⦌) (boundaryFirstVertex (0 + k)) = localizationUndercategoryVertex P u hu1 := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        unfold localizationUndercategoryVertex
        rw [Equiv.symm_apply_apply, pullback.lift_fst]
        apply (simplicialUndercategoryHomEquiv (SSet.const c₀) Δ[0]).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_naturality]
        dsimp only [fU]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hb0 : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + k))) ≫ a0 =
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ u := by
          rw [← ha0_edge]
          unfold boundaryConeInitialEdge
          rw [Category.assoc, Iso.hom_inv_id_assoc]
        exact hb0.trans (congrArg (· ≫ u) hStd00.symm)
      · apply (cancel_mono (fullSubcategory X P).ι).1
        rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Subcomplex.lift_ι]
        unfold localizationUndercategoryVertex
        rw [Equiv.symm_apply_apply, pullback.lift_snd]
        have hinr : SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + k)) ≫
            LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) ∂Δ[0 + k + 1] ≫ a0 =
            stdSimplex.δ (0 : Fin 2) ≫ u := by
          rw [← ha0_edge]
          unfold boundaryConeInitialEdge
          rw [← Category.assoc (SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + k))),
            ← Category.assoc (stdSimplex.δ (0 : Fin 2)),
            ← Category.assoc (stdSimplex.δ (0 : Fin 2))]
          refine congrArg (· ≫ a0) ?_
          rw [← LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u}))
              (SSet.yonedaEquiv.symm (boundaryFirstVertex (0 + k))),
            ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
            Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
        rw [hinr]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const,
          SSet.const_comp, SSet.yonedaEquiv_const]
        rfl
    obtain ⟨g, hg⟩ := hInit (0 + k) f hf0
    let lJoin' : LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0 + k + 1] ⟶ X :=
      (simplicialUndercategoryHomEquiv (SSet.const c₀) Δ[0 + k + 1] (g ≫ pullback.fst _ _)).val
    let lX : (Δ[0 + k + 2] : SSet.{u}) ⟶ X :=
      (prefixPointJoinStdIso (0 + k + 1)).inv ≫ lJoin'
    have hlX_horn : (horn (0 + k + 2) 0).ι ≫ lX =
        d ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u} := by
      apply (cancel_epi (prefixPointJoinBoundaryIso (0 + k + 1)).hom).1
      rw [← Category.assoc, prefixPointJoinBoundaryIso_hom_ι, Category.assoc]
      dsimp only [lX]
      rw [Iso.hom_inv_id_assoc]
      have hNat := simplicialUndercategoryHomEquiv_naturality (SSet.const c₀)
        (boundary (0 + k + 1)).ι (g ≫ pullback.fst _ _)
      rw [← Category.assoc, hg, pullback.lift_fst] at hNat
      dsimp only [fU] at hNat
      rw [Equiv.apply_symm_apply] at hNat
      exact hNat.symm
    have hRangeL : Subcomplex.range (lift lX c) ≤ postnikovTotalSubcomplex X := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      let v' : (Λ[0 + k + 2, 0] : SSet.{u}) _⦋0⦌ := ⟨v, by rw [horn_obj_zero]; trivial⟩
      have hv : (lift lX c).app (op ⦋0⦌) v = (d ≫ (postnikovTotalSubcomplex X).ι).app (op ⦋0⦌) v' := by
        have hcomm : (horn (0 + k + 2) 0).ι ≫ lift lX c = d ≫ (postnikovTotalSubcomplex X).ι := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hlX_horn, Category.assoc]
          · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← sq.w, Category.assoc, postnikovProj]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋0⦌)) v'
      rw [← mem_fullSubcategory_obj_zero (postnikovTotalProp X), hv]
      exact (d.app (op ⦋0⦌) v').property
    refine ⟨⟨{ l := Subcomplex.lift (lift lX c) hRangeL, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (cancel_mono (postnikovTotalSubcomplex X).ι).1
      rw [Category.assoc, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hlX_horn, Category.assoc]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← sq.w, Category.assoc, postnikovProj]
    · rw [postnikovProj, ← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd]

/-- **HTT Lemma 7.2.1.11 (Step 2)**: when every truncation subcategory `τ≤n X ⊆ X` is reflective
(which holds for every presentable ∞-category by HTT Proposition 5.5.6.18), the Cartesian
fibration `p : E ⟶ N(ℤ_{≥ 0}^∞)^op` is also a coCartesian fibration. -/
theorem isCocartesianFibration_postnikovProj {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X)) :
    IsCocartesianFibration (postnikovProj X) := by
  rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
  refine ⟨innerFibration_postnikovProj, fun f x hx ↦ ?_⟩
  obtain ⟨b, a, hba, rfl⟩ := eq_postnikovIndexEdge f
  cases b with
  | none =>
    -- `b = ⊤`, hence `a = ⊤`, so `f = const ⊤` and the degenerate lift is coCartesian.
    have ha : a = ⊤ := le_antisymm le_top hba
    subst ha
    have hconst : postnikovIndexEdge (le_refl (⊤ : postnikovPoset.{u})) =
        SSet.const postnikovTopVertex.{u} := postnikovIndexEdge_refl ⊤
    let x₀ : (postnikovTotal X) _⦋0⦌ := SSet.yonedaEquiv x
    have hx₀ : x = SSet.const x₀ := by
      rw [← SSet.yonedaEquiv_symm_zero]; exact (Equiv.symm_apply_apply _ _).symm
    refine ⟨SSet.const x₀, by rw [SSet.comp_const, ← hx₀], ?_,
      isCocartesianEdge_postnikovProj_const x₀⟩
    rw [SSet.const_comp, hconst]
    have hx' := congrArg SSet.yonedaEquiv (hx.trans (by rw [hconst, SSet.comp_const]))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hx'
    exact congrArg (fun z : postnikovIndex.{u} _⦋0⦌ ↦ (SSet.const z : (Δ[1] : SSet.{u}) ⟶ _)) hx'
  | some n =>
    let x₀ : X _⦋0⦌ := (x ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u}).app (op ⦋0⦌) (iv 0)
    obtain ⟨u, hu0, huLoc⟩ :=
      (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism _).1 (hTrunc n.down) x₀
    have hRange : Subcomplex.range (lift u (postnikovIndexEdge hba)) ≤ postnikovTotalSubcomplex X := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : v = iv (stdSimplex.obj₀Equiv v) := (Equiv.symm_apply_apply _ _).symm
      rw [hv]
      change match postnikovIndexVertex ((postnikovIndexEdge hba).app (op ⦋0⦌) (iv (stdSimplex.obj₀Equiv v))) with
        | none => True
        | some k => IsTruncatedObject (k.down : ℤ) (u.app (op ⦋0⦌) (iv (stdSimplex.obj₀Equiv v)))
      generalize stdSimplex.obj₀Equiv v = j
      fin_cases j
      · change match postnikovIndexVertex ((postnikovIndexEdge hba).app (op ⦋0⦌) (iv 0)) with
          | none => True
          | some k => IsTruncatedObject (k.down : ℤ) (u.app (op ⦋0⦌) (iv 0))
        rw [hu0]
        have hmem := (x.app (op ⦋0⦌) (iv 0)).property
        rw [mem_fullSubcategory_obj_zero (postnikovTotalProp X)] at hmem
        have hx2 := ConcreteCategory.congr_hom (NatTrans.congr_app hx (op ⦋0⦌)) (iv 0)
        change (x ≫ postnikovProj X).app (op ⦋0⦌) (iv 0) =
          (postnikovIndexEdge hba).app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (iv 0)) at hx2
        have hδ1 : (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (iv 0) = iv 0 := by
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hδ1] at hx2
        change (match postnikovIndexVertex ((x ≫ postnikovProj X).app (op ⦋0⦌) (iv 0)) with
          | none => True
          | some k => IsTruncatedObject (k.down : ℤ) x₀) at hmem
        rwa [hx2] at hmem
      · change match postnikovIndexVertex ((postnikovIndexEdge hba).app (op ⦋0⦌) (iv 1)) with
          | none => True
          | some k => IsTruncatedObject (k.down : ℤ) (u.app (op ⦋0⦌) (iv 1))
        rw [postnikovIndexEdge_app_zero hba 1]
        exact huLoc.1
    let e : (Δ[1] : SSet.{u}) ⟶ postnikovTotal X := Subcomplex.lift (lift u (postnikovIndexEdge hba)) hRange
    have he_proj : e ≫ postnikovProj X = postnikovIndexEdge hba := by
      rw [postnikovProj, ← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd]
    refine ⟨e, ?_, he_proj, ?_⟩
    · apply (cancel_mono (postnikovTotalSubcomplex X).ι).1
      rw [Category.assoc, Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const, hu0,
          Category.assoc]
        exact congrArg ((x ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u}).app (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _))
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
        simpa only [Category.assoc, postnikovProj] using hx.symm
    · apply (isCocartesianEdge_postnikovProj_of_nat_target_iff e n.down
        (by rw [he_proj]; exact (postnikovIndexEdge_app_zero hba 1))).2
      rw [← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_fst]
      exact huLoc

/-! ### Section 5: Marked anodyne inclusion `{∞}♯ ↪ N(ℤ_{≥ 0}^∞)♯` and marked section model -/

/-- The vertex inclusion `{∞} ↪ N(ℤ_{≥ 0}^∞)` is right anodyne. -/
theorem rightAnodyneExtensions_postnikovTopInclusion :
    rightAnodyneExtensions
      (SSet.const postnikovTopNerveVertex.{u} : (Δ[0] : SSet.{u}) ⟶ postnikovNerve.{u}) := by
  let e := EndpointChain.topFlagRightConeChart (ULift.{u} ℕ)
  have hApex : simplicialJoinInr (nerve (ULift.{u} ℕ)) Δ[0] ≫ e.hom =
      SSet.const postnikovTopNerveVertex.{u} :=
    EndpointChain.topFlagRightConeChart_apex (ULift.{u} ℕ)
  rw [← hApex]
  have hInr : rightAnodyneExtensions (simplicialJoinInr (nerve (ULift.{u} ℕ)) Δ[0]) :=
    rightAnodyneExtensions_simplicialJoinInr_point (nerve (ULift.{u} ℕ))
  have : IsIso e.hom := Iso.isIso_hom e
  exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _ hInr
    (MorphismProperty.llp_of_isIso _ e.hom)

/-- **HTT Lemma 7.2.1.11 (Step 3)**: the sharp vertex inclusion `{∞}♯ ↪ N(ℤ_{≥ 0}^∞)♯` is marked
anodyne. -/
theorem markedAnodyne_postnikovTopInclusion :
    MarkedSSet.markedAnodyne
      (MarkedSSet.sharp.map
        (SSet.const postnikovTopNerveVertex.{u} : (Δ[0] : SSet.{u}) ⟶ postnikovNerve.{u})) :=
  MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne rightAnodyneExtensions_postnikovTopInclusion

/-- The opposite projection `p^op : E^op ⟶ N(ℤ_{≥ 0}^∞)`. -/
def postnikovProjOp (X : SSet.{u}) : (postnikovTotal X).op ⟶ postnikovNerve.{u} :=
  opFunctor.map (postnikovProj X) ≫ (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).hom

/-- Under the truncation-reflection hypothesis, `p^op : E^op ⟶ N(ℤ_{≥ 0}^∞)` is a Cartesian
fibration. -/
theorem isCartesianFibration_postnikovProjOp {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X)) :
    IsCartesianFibration (postnikovProjOp X) := by
  have hCocart : IsCocartesianFibration (postnikovProj X) :=
    isCocartesianFibration_postnikovProj hTrunc
  have hCartOp : IsCartesianFibration (opFunctor.map (postnikovProj X)) := hCocart
  have hIso : IsCartesianFibration (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).hom :=
    isCartesianFibration_of_isIso _
  exact isCartesianFibration_comp hCartOp hIso

/-- An edge of `(postnikovTotal X).op` is `postnikovProjOp X`-Cartesian iff its opposite is
`postnikovProj X`-coCartesian. -/
private theorem isCartesianEdge_postnikovProjOp_iff {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ (postnikovTotal X).op) :
    IsCartesianEdge (postnikovProjOp X) e ↔
      IsCocartesianEdge (postnikovProj X)
        (opEdgeMap e ≫ (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom) := by
  have : InnerFibration (postnikovProj X) := innerFibration_postnikovProj
  have : InnerFibration (opFunctor.map (postnikovProj X)) :=
    (innerFibration_iff _).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).1
        ((innerFibration_iff _).1 inferInstance))
  have hIso : IsCartesianEdge (postnikovProjOp X) e ↔
      IsCartesianEdge (opFunctor.map (postnikovProj X)) e := by
    unfold postnikovProjOp
    refine ⟨fun h ↦ isCartesianEdge_of_isCartesianEdge_comp _ _ e
        (isCartesianEdge_of_isIso _ _) h,
      fun h ↦ isCartesianEdge_comp _ _ e h (isCartesianEdge_of_isIso _ _)⟩
  rw [hIso]
  unfold IsCocartesianEdge
  rw [opEdgeMap_opEdgeMap]

/-- Every transition edge `m → n` (`n ≤ m`) of a Postnikov tower is a `τ≤n X`-localization
morphism, proved by HTT Proposition 2.4.1.7 in the opposite fibration `E^op ⟶ N(ℤ_{≥ 0}^∞)`. -/
theorem IsPostnikovTower.isLocalizationMorphism_natToNat {X : SSet.{u}} [X.Quasicategory]
    {F : postnikovIndex.{u} ⟶ X} (hF : IsPostnikovTower F) {n m : ℕ} (hnm : n ≤ m) :
    IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X)
      (postnikovNatToNatEdge.{u} hnm ≫ F) := by
  have hRangeF : Subcomplex.range (lift F (𝟙 postnikovIndex.{u})) ≤ postnikovTotalSubcomplex X := by
    apply range_le_fullSubcategory_of_vertices
    intro k
    change match postnikovIndexVertex k with
      | none => True
      | some j => IsTruncatedObject (j.down : ℤ) (F.app (op ⦋0⦌) k)
    cases hk : postnikovIndexVertex k with
    | none => trivial
    | some j =>
      have hkEq : k = postnikovNatVertex.{u} j.down := postnikovIndexVertex_eq_iff.1 hk
      rw [hkEq]
      exact hF.isTruncatedObject j.down
  let s : postnikovIndex.{u} ⟶ postnikovTotal X :=
    Subcomplex.lift (lift F (𝟙 postnikovIndex.{u})) hRangeF
  have hs_proj : s ≫ postnikovProj X = 𝟙 postnikovIndex.{u} := by
    rw [postnikovProj, ← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd]
  have hs_fst : s ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u} = F := by
    rw [← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_fst]
  have hnm' : ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ (ULift.up m : ULift.{u} ℕ) :=
    WithTop.coe_le_coe.2 (ULift.up_le.2 hnm)
  let τ : (Δ[2] : SSet.{u}) ⟶ postnikovNerve.{u} :=
    SSet.yonedaEquiv.symm
      (ComposableArrows.mk₂ (homOfLE hnm') (homOfLE (le_top : _ ≤ (⊤ : postnikovPoset.{u}))) :
        postnikovNerve.{u} _⦋2⦌)
  let σ : (Δ[2] : SSet.{u}) ⟶ (postnikovTotal X).op :=
    τ ≫ (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).inv ≫ opFunctor.map s
  have : InnerFibration (postnikovProjOp X) := by
    have : InnerFibration (postnikovProj X) := innerFibration_postnikovProj
    have h1 : InnerFibration (opFunctor.map (postnikovProj X)) :=
      (innerFibration_iff _).2
        ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).1
          ((innerFibration_iff _).1 inferInstance))
    exact (innerFibration_iff _).2 (innerFibrations.comp_mem _ _ ((innerFibration_iff _).1 h1)
      (innerFibrations.of_isIso _))
  have hFace (i : Fin 3) (b a : postnikovPoset.{u}) (hba : b ≤ a)
      (hτ : stdSimplex.δ i ≫ τ = postnikovNerveEdge hba) :
      opEdgeMap (stdSimplex.δ i ≫ σ) ≫
          (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom =
        postnikovIndexEdge hba ≫ s := by
    dsimp only [σ, opEdgeMap]
    rw [← Category.assoc, hτ, opFunctor.map_comp, opFunctor.map_comp, Category.assoc,
      Category.assoc, Category.assoc, opOpIso_hom_naturality s, ← Category.assoc,
      ← Category.assoc, ← Category.assoc]
    congr 1
  have hτ0 : stdSimplex.δ (0 : Fin 3) ≫ τ =
      postnikovNerveEdge (b := ((ULift.up m : ULift.{u} ℕ) : postnikovPoset.{u})) (a := ⊤) le_top := by
    apply SSet.yonedaEquiv.injective
    let σ' : postnikovNerve.{u} _⦋1⦌ :=
      ComposableArrows.mk₁ (homOfLE (le_top : ((ULift.up m : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ ⊤))
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ τ) = SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ')
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext k; fin_cases k <;> rfl
  have hτ1 : stdSimplex.δ (1 : Fin 3) ≫ τ =
      postnikovNerveEdge (b := ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u})) (a := ⊤) le_top := by
    apply SSet.yonedaEquiv.injective
    let σ' : postnikovNerve.{u} _⦋1⦌ :=
      ComposableArrows.mk₁ (homOfLE (le_top : ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u}) ≤ ⊤))
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ) = SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ')
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext k; fin_cases k <;> rfl
  have hτ2 : stdSimplex.δ (2 : Fin 3) ≫ τ = postnikovNerveEdge hnm' := by
    apply SSet.yonedaEquiv.injective
    let σ' : postnikovNerve.{u} _⦋1⦌ := ComposableArrows.mk₁ (homOfLE hnm')
    change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ) = SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ')
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext k; fin_cases k <;> rfl
  have h0 : IsPCartesianEdge (postnikovProjOp X) (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
    change IsCartesianEdge (postnikovProjOp X) _
    rw [isCartesianEdge_postnikovProjOp_iff, hFace 0 _ _ le_top hτ0]
    refine (isCocartesianEdge_postnikovProj_of_nat_target_iff _ m ?_).2 ?_
    · rw [Category.assoc, hs_proj, Category.comp_id]
      exact postnikovIndexEdge_app_zero _ 1
    · rw [Category.assoc, hs_fst]; exact hF m
  have h1 : IsPCartesianEdge (postnikovProjOp X) (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
    change IsCartesianEdge (postnikovProjOp X) _
    rw [isCartesianEdge_postnikovProjOp_iff, hFace 1 _ _ le_top hτ1]
    refine (isCocartesianEdge_postnikovProj_of_nat_target_iff _ n ?_).2 ?_
    · rw [Category.assoc, hs_proj, Category.comp_id]
      exact postnikovIndexEdge_app_zero _ 1
    · rw [Category.assoc, hs_fst]; exact hF n
  have h2 : IsPCartesianEdge (postnikovProjOp X) (stdSimplex.δ (2 : Fin 3) ≫ σ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (postnikovProjOp X) σ h0).2 h1
  change IsCartesianEdge (postnikovProjOp X) _ at h2
  rw [isCartesianEdge_postnikovProjOp_iff, hFace 2 _ _ hnm' hτ2] at h2
  have hLoc := (isCocartesianEdge_postnikovProj_of_nat_target_iff _ n
    (by rw [Category.assoc, hs_proj, Category.comp_id]; exact postnikovIndexEdge_app_zero _ 1)).1 h2
  rw [Category.assoc, hs_fst] at hLoc
  exact hLoc

/-- The naturally marked slice object `(E^op)♮ ⟶ N(ℤ_{≥ 0}^∞)♯`. -/
def postnikovMarkedTotal {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X)) :
    MarkedSSetOver postnikovNerve.{u} :=
  MarkedSSetOver.mk
    (MarkedSSet.natural (postnikovProjOp X) (isCartesianFibration_postnikovProjOp hTrunc))
    (postnikovProjOp X)

/-- The slice object `N(ℤ_{≥ 0}^∞)♯ ⟶ N(ℤ_{≥ 0}^∞)♯`. -/
def postnikovMarkedBase : MarkedSSetOver postnikovNerve.{u} :=
  Over.mk (𝟙 (MarkedSSet.sharp.obj postnikovNerve.{u}))

/-- The slice object `{∞}♯ ⟶ N(ℤ_{≥ 0}^∞)♯`. -/
def postnikovMarkedTop : MarkedSSetOver postnikovNerve.{u} :=
  Over.mk (MarkedSSet.sharp.map
    (SSet.const postnikovTopNerveVertex.{u} : (Δ[0] : SSet.{u}) ⟶ postnikovNerve.{u}))

/-- The marked inclusion `{∞}♯ ↪ N(ℤ_{≥ 0}^∞)♯` in `MarkedSSetOver N(ℤ_{≥ 0}^∞)`. -/
def postnikovMarkedTopIncl : postnikovMarkedTop.{u} ⟶ postnikovMarkedBase.{u} :=
  Over.homMk (MarkedSSet.sharp.map
    (SSet.const postnikovTopNerveVertex.{u} : (Δ[0] : SSet.{u}) ⟶ postnikovNerve.{u}))
    (Category.comp_id _)

/-- Canonical product isomorphism `(A ⊗ B).op ≅ A.op ⊗ B.op` for simplicial sets. -/
private def opProdIso (A B : SSet.{u}) : (A ⊗ B).op ≅ A.op ⊗ B.op where
  hom := lift (opFunctor.map (fst A B)) (opFunctor.map (snd A B))
  inv :=
    { app := fun _ ↦ TypeCat.ofHom id
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

/-- Canonical isomorphism `(K ⊗ N(ℤ_{≥ 0}^∞)^op).op ≅ K.op ⊗ N(ℤ_{≥ 0}^∞)`. -/
private def opPostnikovProdIso (K : SSet.{u}) :
    (K ⊗ postnikovIndex.{u}).op ≅ K.op ⊗ postnikovNerve.{u} :=
  opProdIso K postnikovIndex.{u} ≪≫
    tensorIso (Iso.refl K.op) (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u})

private theorem opPostnikovProdIso_inv_snd (K : SSet.{u}) :
    (opPostnikovProdIso K).inv ≫ opFunctor.map (snd K postnikovIndex.{u}) ≫
      (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).hom =
    snd K.op postnikovNerve.{u} := by
  dsimp only [opPostnikovProdIso, Iso.trans_inv, tensorIso_inv, Iso.refl_inv]
  rw [Category.assoc]
  have h1 : (opProdIso K postnikovIndex.{u}).inv ≫ opFunctor.map (snd K postnikovIndex.{u}) =
      snd K.op postnikovIndex.{u}.op := by
    apply (cancel_epi (opProdIso K postnikovIndex.{u}).hom).1
    rw [Iso.hom_inv_id_assoc]
    exact CartesianMonoidalCategory.lift_snd (opFunctor.map (fst K postnikovIndex.{u}))
      (opFunctor.map (snd K postnikovIndex.{u}))
  rw [← Category.assoc]
  change ((𝟙 K.op ⊗ₘ (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).inv) ≫
      ((opProdIso K postnikovIndex.{u}).inv ≫ opFunctor.map (snd K postnikovIndex.{u}))) ≫
        (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).hom = _
  rw [h1, CartesianMonoidalCategory.tensorHom_snd, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- Transfer `K ⟶ (flatMapOver M E).op` to marked maps `K.op♭ × M ⟶ E` over `S`. -/
private def opFlatMapOverEquiv {S : SSet.{u}} (K : SSet.{u}) (M E : MarkedSSetOver S) :
    (K ⟶ (MarkedSSet.flatMapOver M E : SSet.{u}).op) ≃
      {φ : MarkedSSet.flat.obj K.op ⊗ M.left ⟶ E.left // φ ≫ E.hom = snd _ _ ≫ M.hom} :=
  Equiv.trans
    ((SSet.opEquivalence.toAdjunction.homEquiv K (MarkedSSet.flatMapOver M E : SSet.{u})).symm :
      (K ⟶ (MarkedSSet.flatMapOver M E : SSet.{u}).op) ≃
        (K.op ⟶ (MarkedSSet.flatMapOver M E : SSet.{u})))
    (MarkedSSet.flatMapOverEquiv K.op M E)

/-- Forward direction of the marked-section comparison `Hom(K, X_τ) → Hom_{/S}(K.op♭ × S♯, (E^op)♮)`. -/
private def postnikovTowersToMarkedSections {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    (K : SSet.{u}) (g : K ⟶ (postnikovTowers X : SSet.{u})) :
    {φ : MarkedSSet.flat.obj K.op ⊗ (postnikovMarkedBase.{u}).left ⟶
        (postnikovMarkedTotal hTrunc).left //
      φ ≫ (postnikovMarkedTotal hTrunc).hom = snd _ _ ≫ (postnikovMarkedBase.{u}).hom} := by
  let f : K ⊗ postnikovIndex.{u} ⟶ X :=
    (β_ K postnikovIndex.{u}).hom ≫ uncurry (g ≫ (postnikovTowers X).ι)
  have hFiber (v : K _⦋0⦌) :
      IsPostnikovTower (lift (SSet.const v) (𝟙 postnikovIndex.{u}) ≫ f) := by
    have hmem := (g.app (op ⦋0⦌) v).property
    rw [mem_fullSubcategory_obj_zero (postnikovTowerProperty X)] at hmem
    change IsPostnikovTower (towerVertexDiagram ((g ≫ (postnikovTowers X).ι).app (op ⦋0⦌) v)) at hmem
    have hdiag : lift (SSet.const v) (𝟙 postnikovIndex.{u}) ≫ f =
        towerVertexDiagram ((g ≫ (postnikovTowers X).ι).app (op ⦋0⦌) v) := by
      unfold towerVertexDiagram f
      have hv : SSet.yonedaEquiv.symm ((g ≫ (postnikovTowers X).ι).app (op ⦋0⦌) v) =
          SSet.yonedaEquiv.symm v ≫ g ≫ (postnikovTowers X).ι := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hv, uncurry_natural_left (SSet.yonedaEquiv.symm v) (g ≫ (postnikovTowers X).ι),
        ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ uncurry (g ≫ (postnikovTowers X).ι)) ?_
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      apply Prod.ext
      · rfl
      · change (SSet.const v).app d x = (SSet.yonedaEquiv.symm v).app d ((SSet.const (iv 0)).app d x)
        rw [SSet.yonedaEquiv_symm_zero]
        rfl
    rwa [hdiag]
  have hRange : Subcomplex.range (lift f (snd K postnikovIndex.{u})) ≤
      postnikovTotalSubcomplex X := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨v, k⟩
    change match postnikovIndexVertex k with
      | none => True
      | some n => IsTruncatedObject (n.down : ℤ) (f.app (op ⦋0⦌) (v, k))
    have hfst : f.app (op ⦋0⦌) (v, k) =
        (lift (SSet.const v) (𝟙 postnikovIndex.{u}) ≫ f).app (op ⦋0⦌) k := by
      change f.app (op ⦋0⦌) (v, k) = f.app (op ⦋0⦌) ((SSet.const v).app (op ⦋0⦌) k, k)
      congr 1
      exact Prod.ext (by simp [SSet.const_app]) rfl
    rw [hfst]
    cases hk : postnikovIndexVertex k with
    | none => trivial
    | some n =>
      have hkEq : k = postnikovNatVertex.{u} n.down := postnikovIndexVertex_eq_iff.1 hk
      rw [hkEq]
      exact (hFiber v).isTruncatedObject n.down
  let ψ : K ⊗ postnikovIndex.{u} ⟶ postnikovTotal X :=
    Subcomplex.lift (lift f (snd K postnikovIndex.{u})) hRange
  have hψ_proj : ψ ≫ postnikovProj X = snd K postnikovIndex.{u} := by
    rw [postnikovProj, ← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd]
  let φHom : K.op ⊗ postnikovNerve.{u} ⟶ (postnikovTotal X).op :=
    (opPostnikovProdIso K).inv ≫ opFunctor.map ψ
  refine ⟨⟨φHom, ?_⟩, ?_⟩
  · intro e he
    rcases he.1 with ⟨vOp, hvOp⟩
    let e' : (Δ[1] : SSet.{u}) ⟶ K.op ⊗ postnikovNerve.{u} := e
    have hvOp' : e' ≫ fst K.op postnikovNerve.{u} = SSet.const vOp := hvOp.symm
    change IsCartesianEdge (postnikovProjOp X) (e' ≫ φHom)
    rw [isCartesianEdge_postnikovProjOp_iff]
    let eOp : (Δ[1] : SSet.{u}) ⟶ K ⊗ postnikovIndex.{u} :=
      opEdgeMap e' ≫ opFunctor.map (opPostnikovProdIso K).inv ≫
        (SSet.opFunctorCompOpFunctorIso.app (K ⊗ postnikovIndex.{u})).hom
    have heComp : opEdgeMap (e' ≫ φHom) ≫
        (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom = eOp ≫ ψ := by
      dsimp only [opEdgeMap, φHom, eOp]
      rw [opFunctor.map_comp, opFunctor.map_comp, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, opOpIso_hom_naturality ψ]
      simp only [Category.assoc]
    rw [heComp]
    have heOp_fst : eOp ≫ fst K postnikovIndex.{u} = SSet.const (SSet.opObjEquiv vOp) := by
      have h1 : (opPostnikovProdIso K).inv ≫ opFunctor.map (fst K postnikovIndex.{u}) =
          fst K.op postnikovNerve.{u} := by
        apply (cancel_epi (opPostnikovProdIso K).hom).1
        rw [Iso.hom_inv_id_assoc]
        dsimp only [opPostnikovProdIso]
        rw [Iso.trans_hom, Category.assoc, tensorIso_hom, Iso.refl_hom,
          CartesianMonoidalCategory.tensorHom_fst, Category.comp_id]
        exact CartesianMonoidalCategory.lift_fst (opFunctor.map (fst K postnikovIndex.{u}))
          (opFunctor.map (snd K postnikovIndex.{u}))
      dsimp only [eOp, opEdgeMap]
      rw [Category.assoc, Category.assoc, Category.assoc,
        ← opOpIso_hom_naturality (fst K postnikovIndex.{u}),
        ← opFunctor.map_comp_assoc (opPostnikovProdIso K).inv, h1,
        ← opFunctor.map_comp_assoc, hvOp']
      apply SSet.yonedaEquiv.injective
      rfl
    let baseEdge : (Δ[1] : SSet.{u}) ⟶ postnikovIndex.{u} := eOp ≫ snd K postnikovIndex.{u}
    have heProj : (eOp ≫ ψ) ≫ postnikovProj X = baseEdge := by
      rw [Category.assoc, hψ_proj]
    obtain ⟨b, a, hba, hBaseEq⟩ := eq_postnikovIndexEdge baseEdge
    cases b with
    | none =>
      have ha : a = ⊤ := le_antisymm le_top hba
      subst ha
      have hBaseConst : baseEdge = SSet.const postnikovTopVertex.{u} :=
        hBaseEq.trans (postnikovIndexEdge_refl ⊤)
      let p₀ : (K ⊗ postnikovIndex.{u}) _⦋0⦌ := (SSet.opObjEquiv vOp, postnikovTopVertex.{u})
      have heOpConst : eOp = SSet.const p₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [heOp_fst]
          exact (SSet.const_comp p₀ (fst K postnikovIndex.{u})).symm
        · rw [show eOp ≫ snd K postnikovIndex.{u} = baseEdge from rfl, hBaseConst]
          exact (SSet.const_comp p₀ (snd K postnikovIndex.{u})).symm
      rw [heOpConst, SSet.const_comp]
      exact isCocartesianEdge_postnikovProj_const _
    | some n =>
      have he1 : postnikovIndexVertex (((eOp ≫ ψ) ≫ postnikovProj X).app (op ⦋0⦌) (iv 1)) =
          (ULift.up n.down : ULift.{u} ℕ) := by
        rw [heProj, hBaseEq]
        exact postnikovIndexEdge_app_zero hba 1
      rw [isCocartesianEdge_postnikovProj_of_nat_target_iff (eOp ≫ ψ) n.down he1]
      have heFst : (eOp ≫ ψ) ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u} =
          baseEdge ≫ lift (SSet.const (SSet.opObjEquiv vOp)) (𝟙 postnikovIndex.{u}) ≫ f := by
        rw [Category.assoc, Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_fst,
          ← Category.assoc baseEdge]
        refine congrArg (· ≫ f) ?_
        apply CartesianMonoidalCategory.hom_ext
        · rw [heOp_fst, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
        · rw [Category.assoc baseEdge, CartesianMonoidalCategory.lift_snd, Category.comp_id]
      rw [heFst, hBaseEq]
      cases a with
      | none =>
        exact hFiber (SSet.opObjEquiv vOp) n.down
      | some m =>
        have hnm : n.down ≤ m.down := ULift.up_le.1 (WithTop.coe_le_coe.1 hba)
        exact (hFiber (SSet.opObjEquiv vOp)).isLocalizationMorphism_natToNat hnm
  · apply MarkedSSet.hom_ext
    change φHom ≫ postnikovProjOp X = snd K.op postnikovNerve.{u} ≫ 𝟙 postnikovNerve.{u}
    rw [Category.comp_id]
    dsimp only [φHom, postnikovProjOp]
    rw [Category.assoc, ← opFunctor.map_comp_assoc, hψ_proj]
    exact opPostnikovProdIso_inv_snd K

/-- Backward direction of the marked-section comparison `Hom_{/S}(K.op♭ × S♯, (E^op)♮) → Hom(K, X_τ)`. -/
private def postnikovTowersFromMarkedSections {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    (K : SSet.{u})
    (φ : {φ : MarkedSSet.flat.obj K.op ⊗ (postnikovMarkedBase.{u}).left ⟶
        (postnikovMarkedTotal hTrunc).left //
      φ ≫ (postnikovMarkedTotal hTrunc).hom = snd _ _ ≫ (postnikovMarkedBase.{u}).hom}) :
    K ⟶ (postnikovTowers X : SSet.{u}) := by
  let φHom : K.op ⊗ postnikovNerve.{u} ⟶ (postnikovTotal X).op := φ.1.hom
  let ψ : K ⊗ postnikovIndex.{u} ⟶ postnikovTotal X :=
    (SSet.opFunctorCompOpFunctorIso.app (K ⊗ postnikovIndex.{u})).inv ≫
      opFunctor.map (opPostnikovProdIso K).hom ≫
        opFunctor.map φHom ≫
          (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom
  let gRaw : K ⟶ towerCategory X :=
    curry ((β_ postnikovIndex.{u} K).hom ≫ ψ ≫ (postnikovTotalSubcomplex X).ι ≫
      fst X postnikovIndex.{u})
  have hψ_proj : ψ ≫ postnikovProj X = snd K postnikovIndex.{u} := by
    have hφ : φHom ≫ postnikovProjOp X = snd K.op postnikovNerve.{u} := by
      have h := congrArg MarkedSSet.Hom.hom φ.2
      change φHom ≫ postnikovProjOp X = snd K.op postnikovNerve.{u} ≫ 𝟙 postnikovNerve.{u} at h
      simpa only [Category.comp_id] using h
    have h1 : opFunctor.map φHom ≫
        (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom ≫ postnikovProj X =
        opFunctor.map (snd K.op postnikovNerve.{u}) ≫
          opFunctor.map (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).inv ≫
            (SSet.opFunctorCompOpFunctorIso.app postnikovIndex.{u}).hom := by
      rw [← opOpIso_hom_naturality (postnikovProj X), ← opFunctor.map_comp_assoc]
      have h2 : φHom ≫ opFunctor.map (postnikovProj X) =
          snd K.op postnikovNerve.{u} ≫
            (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).inv := by
        rw [← hφ, postnikovProjOp, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [h2, opFunctor.map_comp, Category.assoc]
    dsimp only [ψ]
    rw [Category.assoc, Category.assoc, Category.assoc, h1]
    have h3 : (opPostnikovProdIso K).hom ≫ snd K.op postnikovNerve.{u} ≫
        (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).inv =
        opFunctor.map (snd K postnikovIndex.{u}) := by
      rw [← opPostnikovProdIso_inv_snd K, ← Category.assoc, Iso.hom_inv_id_assoc,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← opFunctor.map_comp_assoc, ← opFunctor.map_comp_assoc, Category.assoc (opPostnikovProdIso K).hom,
      h3, opOpIso_hom_naturality (snd K postnikovIndex.{u}), Iso.inv_hom_id_assoc]
  have hRange : Subcomplex.range gRaw ≤ postnikovTowers X := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change IsPostnikovTower (towerVertexDiagram (gRaw.app (op ⦋0⦌) v))
    intro n
    let eBase : (Δ[1] : SSet.{u}) ⟶ K.op ⊗ postnikovNerve.{u} :=
      lift (SSet.const (SSet.opObjEquiv.symm v))
        (postnikovNerveEdge (b := ((ULift.up n : ULift.{u} ℕ) : postnikovPoset.{u})) (a := ⊤) le_top)
    have heMarked : eBase ∈ (MarkedSSet.flat.obj K.op ⊗ MarkedSSet.sharp.obj postnikovNerve.{u}).marked := by
      refine ⟨⟨SSet.opObjEquiv.symm v, ?_⟩, trivial⟩
      exact (CartesianMonoidalCategory.lift_fst _ _).symm
    have hCart : IsCartesianEdge (postnikovProjOp X) (eBase ≫ φHom) :=
      φ.1.map_mem heMarked
    have hCocart : IsCocartesianEdge (postnikovProj X)
        (opEdgeMap (eBase ≫ φHom) ≫ (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom) :=
      (isCartesianEdge_postnikovProjOp_iff _).1 hCart
    have heEq : opEdgeMap (eBase ≫ φHom) ≫
        (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom =
        lift (SSet.const v) (postnikovTopToNatEdge.{u} n) ≫ ψ := by
      change ((stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map (eBase ≫ φHom)) ≫
          (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom =
        lift (SSet.const v) (postnikovTopToNatEdge.{u} n) ≫
          (SSet.opFunctorCompOpFunctorIso.app (K ⊗ postnikovIndex.{u})).inv ≫
            opFunctor.map (opPostnikovProdIso K).hom ≫
              opFunctor.map φHom ≫
                (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom
      rw [opFunctor.map_comp, Category.assoc, Category.assoc, ← Category.assoc (opFunctor.map eBase)]
      have hbase : (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map eBase =
          lift (SSet.const v) (postnikovTopToNatEdge.{u} n) ≫
            (SSet.opFunctorCompOpFunctorIso.app (K ⊗ postnikovIndex.{u})).inv ≫
              opFunctor.map (opPostnikovProdIso K).hom := by
        apply (cancel_mono (opFunctor.map (opPostnikovProdIso K).inv ≫
          (SSet.opFunctorCompOpFunctorIso.app (K ⊗ postnikovIndex.{u})).hom)).1
        rw [Category.assoc, Category.assoc, Category.assoc,
          ← opFunctor.map_comp_assoc (opPostnikovProdIso K).hom,
          Iso.hom_inv_id, opFunctor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
        apply CartesianMonoidalCategory.hom_ext
        · have hfst : (opPostnikovProdIso K).inv ≫ opFunctor.map (fst K postnikovIndex.{u}) =
              fst K.op postnikovNerve.{u} := by
            apply (cancel_epi (opPostnikovProdIso K).hom).1
            rw [Iso.hom_inv_id_assoc]
            dsimp only [opPostnikovProdIso]
            rw [Iso.trans_hom, Category.assoc, tensorIso_hom, Iso.refl_hom,
              CartesianMonoidalCategory.tensorHom_fst, Category.comp_id]
            exact CartesianMonoidalCategory.lift_fst (opFunctor.map (fst K postnikovIndex.{u}))
              (opFunctor.map (snd K postnikovIndex.{u}))
          rw [Category.assoc, Category.assoc, Category.assoc,
            ← opOpIso_hom_naturality (fst K postnikovIndex.{u}),
            ← opFunctor.map_comp_assoc (opPostnikovProdIso K).inv, hfst,
            ← opFunctor.map_comp_assoc,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
          apply SSet.yonedaEquiv.injective; rfl
        · rw [Category.assoc, Category.assoc, Category.assoc,
            ← opOpIso_hom_naturality (snd K postnikovIndex.{u}),
            ← opFunctor.map_comp_assoc (opPostnikovProdIso K).inv]
          have h2 : (opPostnikovProdIso K).inv ≫ opFunctor.map (snd K postnikovIndex.{u}) =
              snd K.op postnikovNerve.{u} ≫
                (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).inv := by
            rw [← opPostnikovProdIso_inv_snd K, Category.assoc, Category.assoc, Iso.hom_inv_id,
              Category.comp_id]
          rw [h2, ← opFunctor.map_comp_assoc, CartesianMonoidalCategory.lift_snd_assoc]
          apply SSet.yonedaEquiv.injective; rfl
      rw [Category.assoc (opFunctor.map eBase),
        ← Category.assoc (stdSimplex.opIso.{u} ⦋1⦌).inv, hbase]
      simp only [Category.assoc]
    rw [heEq] at hCocart
    have hproj : (lift (SSet.const v) (postnikovTopToNatEdge.{u} n) ≫ ψ) ≫ postnikovProj X =
        postnikovTopToNatEdge.{u} n := by
      rw [Category.assoc, hψ_proj, CartesianMonoidalCategory.lift_snd]
    have hLoc := (isCocartesianEdge_postnikovProj_of_nat_target_iff _ n
      (by rw [hproj]; exact postnikovIndexEdge_app_zero _ 1)).1 hCocart
    have hdiag : postnikovTopToNatEdge.{u} n ≫ towerVertexDiagram (gRaw.app (op ⦋0⦌) v) =
        (lift (SSet.const v) (postnikovTopToNatEdge.{u} n) ≫ ψ) ≫
          (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u} := by
      unfold towerVertexDiagram gRaw
      have hv : SSet.yonedaEquiv.symm (gRaw.app (op ⦋0⦌) v) =
          SSet.yonedaEquiv.symm v ≫ gRaw := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      dsimp only [gRaw] at hv
      rw [hv, uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, ← Category.assoc]
      congr 2
    rwa [hdiag]
  exact Subcomplex.lift gRaw hRange

/-- Helper: natural bijection `Hom(K, X_τ) ≃ Hom(K, Map♭_{N(ℤ_{≥ 0}^∞)}(N(ℤ_{≥ 0}^∞)♯, (E^op)♮)^op)`. -/
private def postnikovTowersHomEquiv {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    (K : SSet.{u}) :
    (K ⟶ (postnikovTowers X : SSet.{u})) ≃
      (K ⟶ (MarkedSSet.flatMapOver postnikovMarkedBase.{u} (postnikovMarkedTotal hTrunc) : SSet.{u}).op) := by
  let E := postnikovMarkedTotal hTrunc
  let B := postnikovMarkedBase.{u}
  refine Equiv.trans ?_ (opFlatMapOverEquiv K B E).symm
  refine
    { toFun := postnikovTowersToMarkedSections hTrunc K
      invFun := postnikovTowersFromMarkedSections hTrunc K
      left_inv := fun g ↦ ?_
      right_inv := fun φ ↦ ?_ }
  · apply (cancel_mono (postnikovTowers X).ι).1
    unfold postnikovTowersFromMarkedSections
    rw [Subcomplex.lift_ι]
    dsimp only [postnikovTowersToMarkedSections]
    apply uncurry_injective
    rw [uncurry_curry]
    apply (cancel_epi (β_ K postnikovIndex.{u}).hom).1
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    simp only [Category.assoc]
    rw [opFunctor.map_comp, Category.assoc, ← opFunctor.map_comp_assoc (opPostnikovProdIso K).hom,
      Iso.hom_inv_id, opFunctor.map_id, Category.id_comp, opOpIso_hom_naturality_assoc,
      Iso.inv_hom_id_assoc, Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_fst]
  · apply Subtype.ext
    apply MarkedSSet.hom_ext
    dsimp only [postnikovTowersToMarkedSections]
    let φHom : K.op ⊗ postnikovNerve.{u} ⟶ (postnikovTotal X).op := φ.1.hom
    apply (cancel_epi (opPostnikovProdIso K).hom).1
    rw [Iso.hom_inv_id_assoc]
    trans (opFunctor.map
      ((SSet.opFunctorCompOpFunctorIso.app (K ⊗ postnikovIndex.{u})).inv ≫
        opFunctor.map (opPostnikovProdIso K).hom ≫
          opFunctor.map φHom ≫
            (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom))
    · refine congrArg opFunctor.map ?_
      apply (cancel_mono (postnikovTotalSubcomplex X).ι).1
      rw [Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst]
        unfold postnikovTowersFromMarkedSections
        rw [Subcomplex.lift_ι, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
          Category.id_comp]
        simp only [Category.assoc]
        rfl
      · rw [CartesianMonoidalCategory.lift_snd]
        have hφ : φHom ≫ postnikovProjOp X = snd K.op postnikovNerve.{u} := by
          have h := congrArg MarkedSSet.Hom.hom φ.2
          change φHom ≫ postnikovProjOp X = snd K.op postnikovNerve.{u} ≫ 𝟙 postnikovNerve.{u} at h
          simpa only [Category.comp_id] using h
        have h1 : opFunctor.map φHom ≫
            (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom ≫ postnikovProj X =
            opFunctor.map (snd K.op postnikovNerve.{u}) ≫
              opFunctor.map (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).inv ≫
                (SSet.opFunctorCompOpFunctorIso.app postnikovIndex.{u}).hom := by
          rw [← opOpIso_hom_naturality (postnikovProj X), ← opFunctor.map_comp_assoc]
          have h2 : φHom ≫ opFunctor.map (postnikovProj X) =
              snd K.op postnikovNerve.{u} ≫
                (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).inv := by
            rw [← hφ, postnikovProjOp, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rw [h2, opFunctor.map_comp, Category.assoc]
        have h3 : (opPostnikovProdIso K).hom ≫ snd K.op postnikovNerve.{u} ≫
            (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).inv =
            opFunctor.map (snd K postnikovIndex.{u}) := by
          rw [← opPostnikovProdIso_inv_snd K, ← Category.assoc, Iso.hom_inv_id_assoc,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
        change snd K postnikovIndex.{u} = _ ≫ postnikovProj X
        rw [Category.assoc, Category.assoc, Category.assoc, h1,
          ← opFunctor.map_comp_assoc, ← opFunctor.map_comp_assoc,
          Category.assoc (opPostnikovProdIso K).hom, h3,
          opOpIso_hom_naturality (snd K postnikovIndex.{u}), Iso.inv_hom_id_assoc]
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

/-- Every map `K ⟶ X` embeds into the top fiber `X × {∞} ⊆ postnikovTotal X`. -/
private theorem postnikovTopSection_range_le {X K : SSet.{u}} (f : K ⟶ X) :
    Subcomplex.range (lift f (SSet.const postnikovTopVertex.{u})) ≤ postnikovTotalSubcomplex X := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  change match postnikovIndexVertex ((lift f (SSet.const postnikovTopVertex.{u})).app (op ⦋0⦌) v).2 with
    | none => True
    | some n => IsTruncatedObject (n.down : ℤ) ((lift f (SSet.const postnikovTopVertex.{u})).app (op ⦋0⦌) v).1
  have hsnd : ((lift f (SSet.const postnikovTopVertex.{u})).app (op ⦋0⦌) v).2 =
      postnikovTopVertex.{u} := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (CartesianMonoidalCategory.lift_snd f (SSet.const postnikovTopVertex.{u})) (op ⦋0⦌)) v
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact h.trans (by simp [SSet.const_app])
  rw [hsnd, postnikovIndexVertex_top]
  trivial

/-- Helper: natural bijection `Hom(K, X) ≃ Hom(K, Map♭_{N(ℤ_{≥ 0}^∞)}({∞}♯, (E^op)♮)^op)`. -/
private def postnikovTopFiberHomEquiv {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    (K : SSet.{u}) :
    (K ⟶ X) ≃
      (K ⟶ (MarkedSSet.flatMapOver postnikovMarkedTop.{u} (postnikovMarkedTotal hTrunc) : SSet.{u}).op) := by
  let E := postnikovMarkedTotal hTrunc
  let A := postnikovMarkedTop.{u}
  refine Equiv.trans ?_ (opFlatMapOverEquiv K A E).symm
  refine
    { toFun := fun f ↦ ?_
      invFun := fun φ ↦ ?_
      left_inv := fun f ↦ ?_
      right_inv := fun φ ↦ ?_ }
  · let ψ : K ⟶ postnikovTotal X :=
      Subcomplex.lift (lift f (SSet.const postnikovTopVertex.{u})) (postnikovTopSection_range_le f)
    let φHom : K.op ⊗ Δ[0] ⟶ (postnikovTotal X).op := fst K.op Δ[0] ≫ opFunctor.map ψ
    refine ⟨⟨φHom, ?_⟩, ?_⟩
    · intro e he
      rcases he.1 with ⟨vOp, hvOp⟩
      let e' : (Δ[1] : SSet.{u}) ⟶ K.op ⊗ Δ[0] := e
      have hvOp' : e' ≫ fst K.op Δ[0] = SSet.const vOp := hvOp.symm
      change IsCartesianEdge (postnikovProjOp X) (e' ≫ fst K.op Δ[0] ≫ opFunctor.map ψ)
      rw [← Category.assoc, hvOp', SSet.const_comp]
      exact (isCartesianFibration_postnikovProjOp hTrunc).isCartesianEdge_const _
    · apply MarkedSSet.hom_ext
      change fst K.op Δ[0] ≫ opFunctor.map ψ ≫ postnikovProjOp X =
        snd K.op Δ[0] ≫ SSet.const postnikovTopNerveVertex.{u}
      rw [SSet.comp_const]
      have hψ : ψ ≫ postnikovProj X = SSet.const postnikovTopVertex.{u} := by
        rw [postnikovProj, ← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd]
      rw [postnikovProjOp, ← opFunctor.map_comp_assoc, hψ]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  · let ψ : K ⟶ postnikovTotal X :=
      (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
        opFunctor.map (lift (𝟙 K.op) (stdSimplex.isTerminalObj₀.from K.op) ≫ φ.1.hom) ≫
          (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom
    exact ψ ≫ (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u}
  · dsimp only
    let ψ : K ⟶ postnikovTotal X :=
      Subcomplex.lift (lift f (SSet.const postnikovTopVertex.{u})) (postnikovTopSection_range_le f)
    have h1 : lift (𝟙 K.op) (stdSimplex.isTerminalObj₀.from K.op) ≫
        fst K.op Δ[0] ≫ opFunctor.map ψ = opFunctor.map ψ := by
      rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
    change ((SSet.opFunctorCompOpFunctorIso.app K).inv ≫
        opFunctor.map (lift (𝟙 K.op) (stdSimplex.isTerminalObj₀.from K.op) ≫
          fst K.op Δ[0] ≫ opFunctor.map ψ) ≫
          (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom) ≫
        (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u} = f
    rw [h1, Category.assoc, Category.assoc, opOpIso_hom_naturality_assoc, Iso.inv_hom_id_assoc,
      Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_fst]
  · apply Subtype.ext
    apply MarkedSSet.hom_ext
    dsimp only
    let φHom : K.op ⊗ Δ[0] ⟶ (postnikovTotal X).op := φ.1.hom
    have hφ : φHom ≫ postnikovProjOp X = SSet.const postnikovTopNerveVertex.{u} := by
      have h := congrArg MarkedSSet.Hom.hom φ.2
      change φHom ≫ postnikovProjOp X = snd K.op Δ[0] ≫ SSet.const postnikovTopNerveVertex.{u} at h
      rw [SSet.comp_const] at h
      exact h
    have hLiftEq : Subcomplex.lift (lift (((SSet.opFunctorCompOpFunctorIso.app K).inv ≫
        opFunctor.map (lift (𝟙 K.op) (stdSimplex.isTerminalObj₀.from K.op) ≫ φHom) ≫
          (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom) ≫
            (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u})
        (SSet.const postnikovTopVertex.{u})) (postnikovTopSection_range_le _) =
        (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
          opFunctor.map (lift (𝟙 K.op) (stdSimplex.isTerminalObj₀.from K.op) ≫ φHom) ≫
            (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom := by
      apply (cancel_mono (postnikovTotalSubcomplex X).ι).1
      rw [Subcomplex.lift_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst]
        simp only [Category.assoc]
      · rw [CartesianMonoidalCategory.lift_snd]
        change SSet.const postnikovTopVertex.{u} = _ ≫ postnikovProj X
        rw [Category.assoc, Category.assoc, ← opOpIso_hom_naturality (postnikovProj X),
          ← opFunctor.map_comp_assoc]
        have h2 : (lift (𝟙 K.op) (stdSimplex.isTerminalObj₀.from K.op) ≫ φHom) ≫
            opFunctor.map (postnikovProj X) =
            SSet.const postnikovTopNerveVertex.{u} ≫
              (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).inv := by
          rw [Category.assoc]
          have h3 : φHom ≫ opFunctor.map (postnikovProj X) =
              SSet.const postnikovTopNerveVertex.{u} ≫
                (SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{u}).inv := by
            rw [← hφ, postnikovProjOp, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rw [h3, ← Category.assoc, SSet.comp_const]
        rw [h2]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    change fst K.op Δ[0] ≫ opFunctor.map (Subcomplex.lift (lift (((SSet.opFunctorCompOpFunctorIso.app K).inv ≫
        opFunctor.map (lift (𝟙 K.op) (stdSimplex.isTerminalObj₀.from K.op) ≫ φHom) ≫
          (SSet.opFunctorCompOpFunctorIso.app (postnikovTotal X)).hom) ≫
            (postnikovTotalSubcomplex X).ι ≫ fst X postnikovIndex.{u})
        (SSet.const postnikovTopVertex.{u})) (postnikovTopSection_range_le _)) = φHom
    rw [hLiftEq]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    have hx : x = (lift (𝟙 K.op) (stdSimplex.isTerminalObj₀.from K.op)).app d x.1 := by
      apply Prod.ext
      · rfl
      · apply stdSimplex.objEquiv.injective
        ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    change φHom.app d ((lift (𝟙 K.op) (stdSimplex.isTerminalObj₀.from K.op)).app d x.1) =
      φHom.app d x
    rw [← hx]

private theorem postnikovTowersHomEquiv_natural {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    {L K : SSet.{u}} (a : L ⟶ K) (g : K ⟶ (postnikovTowers X : SSet.{u})) :
    postnikovTowersHomEquiv hTrunc L (a ≫ g) =
      a ≫ postnikovTowersHomEquiv hTrunc K g := by
  let E := postnikovMarkedTotal hTrunc
  let B := postnikovMarkedBase.{u}
  apply (opFlatMapOverEquiv L B E).injective
  apply Subtype.ext
  apply MarkedSSet.hom_ext
  have hAdj := SSet.opEquivalence.toAdjunction.homEquiv_naturality_left_symm a
    (postnikovTowersHomEquiv hTrunc K g)
  have hR : (opFlatMapOverEquiv L B E (a ≫ postnikovTowersHomEquiv hTrunc K g)).1 =
      MarkedSSet.flat.map (opFunctor.map a) ▷ B.left ≫
        (opFlatMapOverEquiv K B E (postnikovTowersHomEquiv hTrunc K g)).1 := by
    change (MarkedSSet.flatMapOverEquiv L.op B E
        ((SSet.opEquivalence.toAdjunction.homEquiv L _).symm
          (a ≫ postnikovTowersHomEquiv hTrunc K g))).1 = _
    erw [hAdj, MarkedSSet.flatMapOverEquiv_comp_parameter]
    rfl
  rw [hR]
  unfold postnikovTowersHomEquiv
  rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem postnikovTopFiberHomEquiv_natural {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    {L K : SSet.{u}} (a : L ⟶ K) (f : K ⟶ X) :
    postnikovTopFiberHomEquiv hTrunc L (a ≫ f) =
      a ≫ postnikovTopFiberHomEquiv hTrunc K f := by
  let E := postnikovMarkedTotal hTrunc
  let A := postnikovMarkedTop.{u}
  apply (opFlatMapOverEquiv L A E).injective
  apply Subtype.ext
  apply MarkedSSet.hom_ext
  have hAdj := SSet.opEquivalence.toAdjunction.homEquiv_naturality_left_symm a
    (postnikovTopFiberHomEquiv hTrunc K f)
  have hR : (opFlatMapOverEquiv L A E (a ≫ postnikovTopFiberHomEquiv hTrunc K f)).1 =
      MarkedSSet.flat.map (opFunctor.map a) ▷ A.left ≫
        (opFlatMapOverEquiv K A E (postnikovTopFiberHomEquiv hTrunc K f)).1 := by
    change (MarkedSSet.flatMapOverEquiv L.op A E
        ((SSet.opEquivalence.toAdjunction.homEquiv L _).symm
          (a ≫ postnikovTopFiberHomEquiv hTrunc K f))).1 = _
    erw [hAdj, MarkedSSet.flatMapOverEquiv_comp_parameter]
    rfl
  rw [hR]
  unfold postnikovTopFiberHomEquiv
  rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem postnikovHomEquiv_precomp {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    (K : SSet.{u}) (g : K ⟶ (postnikovTowers X : SSet.{u})) :
    postnikovTowersHomEquiv hTrunc K g ≫
      opFunctor.map (MarkedSSet.flatMapOverPrecomp postnikovMarkedTopIncl.{u}
        (postnikovMarkedTotal hTrunc)) =
    postnikovTopFiberHomEquiv hTrunc K (g ≫ postnikovEvalTop X) := by
  let E := postnikovMarkedTotal hTrunc
  let A := postnikovMarkedTop.{u}
  let B := postnikovMarkedBase.{u}
  apply (opFlatMapOverEquiv K A E).injective
  apply Subtype.ext
  apply MarkedSSet.hom_ext
  have hAdj := SSet.opEquivalence.toAdjunction.homEquiv_naturality_right_symm
    (postnikovTowersHomEquiv hTrunc K g)
    (MarkedSSet.flatMapOverPrecomp postnikovMarkedTopIncl.{u} E)
  have hL : (opFlatMapOverEquiv K A E
      (postnikovTowersHomEquiv hTrunc K g ≫
        opFunctor.map (MarkedSSet.flatMapOverPrecomp postnikovMarkedTopIncl.{u} E))).1 =
      MarkedSSet.flat.obj K.op ◁ postnikovMarkedTopIncl.{u}.left ≫
        (opFlatMapOverEquiv K B E (postnikovTowersHomEquiv hTrunc K g)).1 := by
    change (MarkedSSet.flatMapOverEquiv K.op A E
        ((SSet.opEquivalence.toAdjunction.homEquiv K _).symm
          (postnikovTowersHomEquiv hTrunc K g ≫
            opFunctor.map (MarkedSSet.flatMapOverPrecomp postnikovMarkedTopIncl.{u} E)))).1 = _
    erw [hAdj, MarkedSSet.flatMapOverEquiv_comp_precomp]
    rfl
  rw [hL]
  unfold postnikovTowersHomEquiv postnikovTopFiberHomEquiv
  rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply Subtype.ext
  apply Prod.ext
  · have hEval := comp_towerEvalTop (g ≫ (postnikovTowers X).ι)
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hEval d) x.1
    rw [postnikovEvalTop, ← Category.assoc]
    exact h1.symm
  · rfl

/-- **HTT Lemma 7.2.1.11 (Step 4)**: strict isomorphism identifying the ∞-category of Postnikov
towers `X_τ` with `Map♭_{N(ℤ_{≥ 0}^∞)}(N(ℤ_{≥ 0}^∞)♯, (E^op)♮)^op`. -/
def postnikovTowersIsoMarkedSections {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X)) :
    (postnikovTowers X : SSet.{u}) ≅
      (MarkedSSet.flatMapOver postnikovMarkedBase.{u} (postnikovMarkedTotal hTrunc) : SSet.{u}).op where
  hom := postnikovTowersHomEquiv hTrunc _ (𝟙 _)
  inv := (postnikovTowersHomEquiv hTrunc _).symm (𝟙 _)
  hom_inv_id := by
    apply (postnikovTowersHomEquiv hTrunc _).injective
    rw [postnikovTowersHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    have h := postnikovTowersHomEquiv_natural hTrunc
      ((postnikovTowersHomEquiv hTrunc _).symm (𝟙 _)) (𝟙 _)
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using h.symm

/-- Strict isomorphism identifying `X` with `Map♭_{N(ℤ_{≥ 0}^∞)}({∞}♯, (E^op)♮)^op`. -/
def postnikovTopFiberIsoMarkedSections {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X)) :
    X ≅
      (MarkedSSet.flatMapOver postnikovMarkedTop.{u} (postnikovMarkedTotal hTrunc) : SSet.{u}).op where
  hom := postnikovTopFiberHomEquiv hTrunc _ (𝟙 _)
  inv := (postnikovTopFiberHomEquiv hTrunc _).symm (𝟙 _)
  hom_inv_id := by
    apply (postnikovTopFiberHomEquiv hTrunc _).injective
    rw [postnikovTopFiberHomEquiv_natural, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    have h := postnikovTopFiberHomEquiv_natural hTrunc
      ((postnikovTopFiberHomEquiv hTrunc _).symm (𝟙 _)) (𝟙 _)
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using h.symm

/-- Under the two strict isomorphisms, `postnikovEvalTop X : X_τ ⟶ X` coincides with the opposite
of the marked section restriction along `{∞}♯ ↪ N(ℤ_{≥ 0}^∞)♯`. -/
theorem postnikovEvalTop_comm_markedSections {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X)) :
    (postnikovTowersIsoMarkedSections hTrunc).hom ≫
      opFunctor.map (MarkedSSet.flatMapOverPrecomp postnikovMarkedTopIncl.{u}
        (postnikovMarkedTotal hTrunc)) =
    postnikovEvalTop X ≫ (postnikovTopFiberIsoMarkedSections hTrunc).hom := by
  have h1 := postnikovHomEquiv_precomp hTrunc (postnikovTowers X : SSet.{u}) (𝟙 _)
  rw [Category.id_comp] at h1
  have h2 := postnikovTopFiberHomEquiv_natural hTrunc (postnikovEvalTop X) (𝟙 X)
  rw [Category.comp_id] at h2
  exact h1.trans h2

/-! ### Section 6: HTT Lemma 7.2.1.11 -/

private theorem trivialKanFibrations_op {A B : SSet.{u}} {f : A ⟶ B}
    (hf : trivialKanFibrations f) : trivialKanFibrations (opFunctor.map f) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf ⊢
  intro K L i hi
  let : Mono i := hi
  have hiOp : monomorphisms SSet.{u} (SSet.opFunctor.map i) :=
    inferInstanceAs (Mono (SSet.opEquivalence.{u}.functor.map i))
  have h1 : HasLiftingProperty (SSet.opFunctor.map i) f := hf _ hiOp
  have h2 : HasLiftingProperty (SSet.opFunctor.map (SSet.opFunctor.map i))
      (SSet.opFunctor.map f) :=
    (SSet.opEquivalence.{u}.functor.hasLiftingProperty_iff_of_isEquivalence
      (SSet.opFunctor.map i) f).2 h1
  let e : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map i)) ≅ Arrow.mk i :=
    Arrow.isoMk (SSet.opEquivalence.{u}.counitIso.app K)
      (SSet.opEquivalence.{u}.counitIso.app L)
      (SSet.opEquivalence.{u}.counitIso.hom.naturality i).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_left e (SSet.opFunctor.map f)).1 h2

/-- **HTT Lemma 7.2.1.11**
([April 9, 2017, printed pp. 721–722](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=739)):
Let `X` be an ∞-category in which every truncation subcategory `τ≤n X ⊆ X` (`n : ℕ`) is
reflective (in particular, any presentable ∞-category by HTT Proposition 5.5.6.18). Then
evaluation at `∞` induces a trivial Kan fibration of simplicial sets
`postnikovEvalTop X : X_τ ⟶ X`. -/
theorem trivialKanFibrations_postnikovEvalTop {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X)) :
    trivialKanFibrations (postnikovEvalTop X) := by
  have hMark : trivialKanFibrations
      (MarkedSSet.flatMapOverPrecomp postnikovMarkedTopIncl.{u} (postnikovMarkedTotal hTrunc)) :=
    MarkedSSet.trivialKanFibrations_flatMapOverPrecomp_natural
      postnikovMarkedTopIncl.{u} markedAnodyne_postnikovTopInclusion
      (isCartesianFibration_postnikovProjOp hTrunc)
  have hOp : trivialKanFibrations
      (opFunctor.map (MarkedSSet.flatMapOverPrecomp postnikovMarkedTopIncl.{u}
        (postnikovMarkedTotal hTrunc))) :=
    trivialKanFibrations_op hMark
  have hEq : postnikovEvalTop X =
      (postnikovTowersIsoMarkedSections hTrunc).hom ≫
        opFunctor.map (MarkedSSet.flatMapOverPrecomp postnikovMarkedTopIncl.{u}
          (postnikovMarkedTotal hTrunc)) ≫
        (postnikovTopFiberIsoMarkedSections hTrunc).inv := by
    rw [← Category.assoc, postnikovEvalTop_comm_markedSections, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hEq]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
    (trivialKanFibrations.comp_mem _ _ hOp (trivialKanFibrations.of_isIso _))

/-- Evaluation at `∞` on Postnikov towers is in particular a categorical equivalence. -/
theorem isCategoricalEquivalence_postnikovEvalTop {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X)) :
    SSet.categoricalEquivalences (postnikovEvalTop X) :=
  SSet.categoricalEquivalence_of_rlp_monomorphisms (by
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_postnikovEvalTop hTrunc)

/-- **HTT Lemma 7.2.1.11 ("In particular")**: every object `x ∈ X` can be extended to a
Postnikov tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ X` with `F(∞) = x`. -/
theorem exists_postnikovTower_of_vertex {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    (x : X _⦋0⦌) :
    ∃ F : postnikovIndex.{u} ⟶ X,
      IsPostnikovTower F ∧ F.app (op ⦋0⦌) postnikovTopVertex.{u} = x := by
  obtain ⟨v, hv⟩ := trivialKanFibrations_surjective_app
    (trivialKanFibrations_postnikovEvalTop hTrunc) (op ⦋0⦌) x
  refine ⟨towerVertexDiagram v.val, ?_, ?_⟩
  · have hmem := v.property
    rw [mem_fullSubcategory_obj_zero (postnikovTowerProperty X)] at hmem
    exact hmem
  · rw [← towerEvalTop_app_zero v.val]
    exact hv

end

end HigherToposTheory
