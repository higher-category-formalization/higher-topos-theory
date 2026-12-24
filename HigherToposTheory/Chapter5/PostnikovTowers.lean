module

public import HigherToposTheory.Chapter7.PostnikovTowerExtension
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter7.PostnikovTowerExtension
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Towers, Postnikov towers, pretowers, and Postnikov pretowers

This module formalizes
[HTT Definition 5.5.6.23](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=516)
(April 9, 2017, printed p. 498), unifying the tower and Postnikov tower definitions already
introduced in `HigherToposTheory.Chapter7.PostnikovTowerExtension` with pretowers, Postnikov
pretowers, the full subcategories `Post+(C)` and `Post(C)`, the forgetful functor
`φ : Post+(C) ⟶ Post(C)`, and convergence of Postnikov towers.

## Main definitions and results

Let `X` be an ∞-category (a quasicategory in `SSet.{u}`; no presentability hypothesis is needed
to state Definition 5.5.6.23 or establish its basic properties, so every definition and theorem
here applies unconditionally to all presentable ∞-categories and more generally to arbitrary
quasicategories).

* **Index posets and opposite nerves**:
  * `towerPoset`, `towerNerve`, `towerIndex`: `ℤ_{≥ 0}^∞ = WithTop (ULift ℕ)`, `N(ℤ_{≥ 0}^∞)`,
    and `N(ℤ_{≥ 0}^∞)^op`, reusing `postnikovPoset`, `postnikovNerve`, `postnikovIndex` from
    `HigherToposTheory.Chapter7.PostnikovTowerExtension`.
  * `pretowerPoset`, `pretowerNerve`, `pretowerIndex`: `ℤ_{≥ 0} = ULift ℕ`, `N(ℤ_{≥ 0})`, and
    `N(ℤ_{≥ 0})^op`.
  * `pretowerNerveIncl` and `pretowerIndexIncl`: the canonical monomorphisms
    `N(ℤ_{≥ 0}) ↪ N(ℤ_{≥ 0}^∞)` and `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op`.
* **Towers and pretowers**:
  * `Tower X`, `Pretower X`, `towerCategory X`, `pretowerCategory X`, and the natural restriction
    morphism `towerRestriction X : towerCategory X ⟶ pretowerCategory X`.
* **Postnikov towers and Postnikov pretowers (HTT Definition 5.5.6.23)**:
  * `IsPostnikovTower` and `postnikovTowers X` (`Post+(X)`), reused from
    `HigherToposTheory.Chapter7.PostnikovTowerExtension`.
  * `IsPostnikovPretower`: a pretower `F : N(ℤ_{≥ 0})^op ⟶ X` exhibits each `F(n)` as an
    `n`-truncation of `F(n + 1)` (`IsLocalizationMorphism (truncatedObjectProperty n X)` on
    `n + 1 → n`).
  * `isPostnikovPretower_iff_forall_le`: `IsPostnikovPretower F` holds if and only if for every
    `n ≤ m`, the transition edge `F(m → n)` exhibits `F(n)` as an `n`-truncation of `F(m)`.
  * `IsPostnikovTower.isPostnikovPretower_restrict`: restricting any Postnikov tower along
    `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op` yields a Postnikov pretower.
  * `postnikovPretowers X` (`Post(X)`): the full subcategory of `Fun(N(ℤ_{≥ 0})^op, X)` spanned
    by Postnikov pretowers.
  * `postnikovTowerForget X : postnikovTowers X ⟶ postnikovPretowers X`: the forgetful functor
    `φ : Post+(X) ⟶ Post(X)`.
  * `HasConvergentPostnikovTowers X`: Postnikov towers in `X` are *convergent* when
    `postnikovTowerForget X` is a categorical equivalence.
* **Constant diagrams, diagram-equivalence stability, naturality, and equivalence invariance**:
  * `isPostnikovTower_const_iff` and `isPostnikovPretower_const_iff`: the constant tower or
    pretower at `x` is Postnikov if and only if `x` is discrete (`0`-truncated).
  * `isPostnikovTower_iff_of_iso` and `isPostnikovPretower_iff_of_iso`: stability under
    isomorphisms in `h(Fun(N(ℤ_{≥ 0}^∞)^op, X))` and `h(Fun(N(ℤ_{≥ 0})^op, X))`.
  * `isPostnikovTower_comp_iff_of_categoricalEquivalence`,
    `isPostnikovPretower_comp_iff_of_categoricalEquivalence`,
    `postnikovTowerForget_naturality_of_categoricalEquivalence`,
    `categoricalEquivalences_postnikovTowersMap`,
    `categoricalEquivalences_postnikovPretowersMap`, and
    `hasConvergentPostnikovTowers_iff_of_categoricalEquivalence`: full naturality and invariance
    under categorical equivalences of ∞-categories.
  * `hasConvergentPostnikovTowers_point`: Postnikov towers converge in the terminal ∞-category
    `Δ[0]`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
   exists_edge_of_homotopyCategory_hom opEdgeMap opEdgeMap_comp stdSimplex_opIso_inv_naturality)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.PostnikovTowers

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "ho" => SSet.HomotopyCategory.homMk

/-! ### Section 1: Posets `ℤ_{≥ 0}` and `ℤ_{≥ 0}^∞`, opposite nerves, and inclusion -/

/-- The linearly ordered set `ℤ_{≥ 0}^∞ = ℤ_{≥ 0} ∪ {∞}` with largest element `∞` in universe `u`,
reused from `HigherToposTheory.Chapter7.PostnikovTowerExtension`. -/
abbrev towerPoset : Type u := HigherToposTheory.postnikovPoset.{u}

/-- The nerve `N(ℤ_{≥ 0}^∞)` in `SSet.{u}`. -/
abbrev towerNerve : SSet.{u} := HigherToposTheory.postnikovNerve.{u}

/-- The opposite nerve `N(ℤ_{≥ 0}^∞)^op` indexing towers `X_∞ → ⋯ → X_1 → X_0`. -/
abbrev towerIndex : SSet.{u} := HigherToposTheory.postnikovIndex.{u}

/-- The linearly ordered set `ℤ_{≥ 0} = ℕ` in universe `u`. -/
abbrev pretowerPoset : Type u := ULift.{u} ℕ

/-- The nerve `N(ℤ_{≥ 0})` in `SSet.{u}`. -/
abbrev pretowerNerve : SSet.{u} := nerve pretowerPoset.{u}

/-- The opposite nerve `N(ℤ_{≥ 0})^op` indexing pretowers `⋯ → X_2 → X_1 → X_0`. -/
abbrev pretowerIndex : SSet.{u} := pretowerNerve.{u}.op

/-- The order-preserving inclusion `ℤ_{≥ 0} ↪ ℤ_{≥ 0}^∞` as a functor. -/
@[expose]
def pretowerPosetIncl : pretowerPoset.{u} ⥤ towerPoset.{u} :=
  Monotone.functor (f := (WithTop.some : pretowerPoset.{u} → towerPoset.{u})) WithTop.coe_mono

/-- The nerve inclusion `N(ℤ_{≥ 0}) ↪ N(ℤ_{≥ 0}^∞)`. -/
@[expose]
def pretowerNerveIncl : pretowerNerve.{u} ⟶ towerNerve.{u} :=
  nerveMap pretowerPosetIncl.{u}

/-- The opposite nerve inclusion `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op`. -/
@[expose]
def pretowerIndexIncl : pretowerIndex.{u} ⟶ towerIndex.{u} :=
  opFunctor.map pretowerNerveIncl.{u}

private theorem pretowerNerveIncl_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective (pretowerNerveIncl.{u}.app d) := by
  intro x y h
  apply nerve.ext_of_isThin
  funext k
  have hk := congrArg (fun z : towerNerve.{u}.obj d ↦ z.obj k) h
  change (WithTop.some (x.obj k) : towerPoset.{u}) = WithTop.some (y.obj k) at hk
  exact WithTop.coe_injective hk

instance mono_pretowerNerveIncl : Mono pretowerNerveIncl.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  exact (mono_iff_injective _).2 (pretowerNerveIncl_app_injective d)

instance mono_pretowerIndexIncl : Mono pretowerIndexIncl.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  exact (mono_iff_injective _).2 (pretowerNerveIncl_app_injective d)

/-- The vertex `n ∈ ℕ` in `N(ℤ_{≥ 0})`. -/
def pretowerNerveVertex (n : ℕ) : pretowerNerve.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (ULift.up n : pretowerPoset.{u})

/-- The vertex `n ∈ ℕ` in `N(ℤ_{≥ 0})^op`. -/
@[expose]
def pretowerIndexVertex (n : ℕ) : pretowerIndex.{u} _⦋0⦌ :=
  SSet.opObjEquiv.symm (pretowerNerveVertex n)

/-- Extract the underlying natural number from a vertex of `N(ℤ_{≥ 0})^op`. -/
def pretowerIndexVertexVal (v : pretowerIndex.{u} _⦋0⦌) : ℕ :=
  ((SSet.opObjEquiv v).obj 0).down

@[simp]
theorem pretowerIndexVertexVal_of (n : ℕ) :
    pretowerIndexVertexVal (pretowerIndexVertex.{u} n) = n := by
  change ((SSet.opObjEquiv (SSet.opObjEquiv.symm (pretowerNerveVertex.{u} n))).obj 0).down = n
  rw [Equiv.apply_symm_apply]
  rfl

theorem pretowerIndexVertexVal_eq_iff {v : pretowerIndex.{u} _⦋0⦌} {n : ℕ} :
    pretowerIndexVertexVal v = n ↔ v = pretowerIndexVertex.{u} n := by
  constructor
  · intro h
    apply SSet.opObjEquiv.injective
    change SSet.opObjEquiv v = SSet.opObjEquiv (SSet.opObjEquiv.symm (pretowerNerveVertex.{u} n))
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin
    funext k
    fin_cases k
    exact ULift.ext h
  · rintro rfl
    exact pretowerIndexVertexVal_of n

@[simp]
theorem pretowerIndexIncl_app_vertex (n : ℕ) :
    pretowerIndexIncl.{u}.app (op ⦋0⦌) (pretowerIndexVertex.{u} n) =
      postnikovNatVertex.{u} n := by
  apply postnikovIndexVertex_eq_iff.1
  change (SSet.opObjEquiv (pretowerIndexIncl.{u}.app (op ⦋0⦌) (pretowerIndexVertex.{u} n))).obj 0 = _
  unfold pretowerIndexIncl pretowerIndexVertex pretowerNerveIncl pretowerPosetIncl pretowerNerveVertex
  rfl

/-- For `n ≤ m`, the edge `n → m` in `N(ℤ_{≥ 0})`. -/
def pretowerNerveEdge {n m : ℕ} (h : n ≤ m) :
    (Δ[1] : SSet.{u}) ⟶ pretowerNerve.{u} :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h : (ULift.up n : pretowerPoset.{u}) ≤ ULift.up m)) :
      pretowerNerve.{u} _⦋1⦌)

/-- For `n ≤ m`, the edge `m → n` in `N(ℤ_{≥ 0})^op`. -/
@[expose]
def pretowerIndexEdge {n m : ℕ} (h : n ≤ m) :
    (Δ[1] : SSet.{u}) ⟶ pretowerIndex.{u} :=
  opEdgeMap (pretowerNerveEdge h)

/-- The canonical step edge `n + 1 → n` in `N(ℤ_{≥ 0})^op`. -/
@[expose]
def pretowerSuccEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ pretowerIndex.{u} :=
  pretowerIndexEdge (Nat.le_succ n)

private theorem pretowerNerveEdge_comp_incl {n m : ℕ} (h : n ≤ m) :
    pretowerNerveEdge.{u} h ≫ pretowerNerveIncl.{u} =
      postnikovNerveEdge (WithTop.coe_le_coe.2 (ULift.up_le.2 h)) := by
  apply SSet.yonedaEquiv.injective
  simp only [pretowerNerveEdge, postnikovNerveEdge, SSet.yonedaEquiv_comp]
  apply nerve.ext_of_isThin
  funext k
  fin_cases k <;> rfl

/-- The inclusion `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op` carries `m → n` to the corresponding edge in
`N(ℤ_{≥ 0}^∞)^op`. -/
@[reassoc (attr := simp)]
theorem pretowerIndexEdge_comp_incl {n m : ℕ} (h : n ≤ m) :
    pretowerIndexEdge.{u} h ≫ pretowerIndexIncl.{u} = postnikovNatToNatEdge.{u} h := by
  unfold pretowerIndexEdge pretowerIndexIncl postnikovNatToNatEdge postnikovIndexEdge
  rw [← opEdgeMap_comp, pretowerNerveEdge_comp_incl]

/-- The inclusion `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op` carries `n + 1 → n` to `n + 1 → n` in
`N(ℤ_{≥ 0}^∞)^op`. -/
@[reassoc (attr := simp)]
theorem pretowerSuccEdge_comp_incl (n : ℕ) :
    pretowerSuccEdge.{u} n ≫ pretowerIndexIncl.{u} =
      postnikovNatToNatEdge.{u} (Nat.le_succ n) :=
  pretowerIndexEdge_comp_incl (Nat.le_succ n)

theorem pretowerIndexEdge_app_zero {n m : ℕ} (h : n ≤ m) (i : Fin 2) :
    pretowerIndexVertexVal ((pretowerIndexEdge.{u} h).app (op ⦋0⦌) (iv i)) =
      if i = 0 then m else n := by
  have h1 := postnikovIndexEdge_app_zero
    (b := ((ULift.up n : ULift.{u} ℕ) : towerPoset.{u}))
    (a := ((ULift.up m : ULift.{u} ℕ) : towerPoset.{u}))
    (WithTop.coe_le_coe.2 (ULift.up_le.2 h)) i
  have h2 : (postnikovNatToNatEdge.{u} h).app (op ⦋0⦌) (iv i) =
      pretowerIndexIncl.{u}.app (op ⦋0⦌) ((pretowerIndexEdge.{u} h).app (op ⦋0⦌) (iv i)) := by
    rw [← pretowerIndexEdge_comp_incl h]
    rfl
  change postnikovIndexVertex ((postnikovNatToNatEdge.{u} h).app (op ⦋0⦌) (iv i)) = _ at h1
  rw [h2] at h1
  have hval : postnikovIndexVertex
      (pretowerIndexIncl.{u}.app (op ⦋0⦌) ((pretowerIndexEdge.{u} h).app (op ⦋0⦌) (iv i))) =
      ((ULift.up (pretowerIndexVertexVal ((pretowerIndexEdge.{u} h).app (op ⦋0⦌) (iv i))) :
        ULift.{u} ℕ) : towerPoset.{u}) := by
    unfold postnikovIndexVertex pretowerIndexVertexVal pretowerIndexIncl pretowerNerveIncl
      pretowerPosetIncl
    rfl
  rw [hval] at h1
  split_ifs at h1 ⊢ with hi
  · exact ULift.up.inj (WithTop.coe_injective h1)
  · exact ULift.up.inj (WithTop.coe_injective h1)

@[simp]
theorem pretowerIndexEdge_zero {n m : ℕ} (h : n ≤ m) :
    (pretowerIndexEdge.{u} h).app (op ⦋0⦌) (iv 0) = pretowerIndexVertex.{u} m :=
  pretowerIndexVertexVal_eq_iff.1 (by simpa using pretowerIndexEdge_app_zero h 0)

@[simp]
theorem pretowerIndexEdge_one {n m : ℕ} (h : n ≤ m) :
    (pretowerIndexEdge.{u} h).app (op ⦋0⦌) (iv 1) = pretowerIndexVertex.{u} n :=
  pretowerIndexVertexVal_eq_iff.1 (by simpa using pretowerIndexEdge_app_zero h 1)

theorem pretowerIndexEdge_refl (n : ℕ) :
    pretowerIndexEdge.{u} (le_refl n) = SSet.const (pretowerIndexVertex.{u} n) := by
  apply (cancel_mono pretowerIndexIncl.{u}).1
  rw [pretowerIndexEdge_comp_incl, SSet.const_comp, pretowerIndexIncl_app_vertex]
  exact postnikovIndexEdge_refl ((ULift.up n : ULift.{u} ℕ) : towerPoset.{u})

/-- Every edge of `N(ℤ_{≥ 0})^op` has the form `pretowerIndexEdge h` for a unique `n ≤ m`. -/
theorem eq_pretowerIndexEdge (f : (Δ[1] : SSet.{u}) ⟶ pretowerIndex.{u}) :
    ∃ (n m : ℕ) (h : n ≤ m), f = pretowerIndexEdge.{u} h := by
  let g : (Δ[1] : SSet.{u}) ⟶ pretowerNerve.{u} :=
    opEdgeMap f ≫ (SSet.opFunctorCompOpFunctorIso.app pretowerNerve.{u}).hom
  let σ : pretowerNerve.{u} _⦋1⦌ := SSet.yonedaEquiv g
  let n : ℕ := (σ.obj 0).down
  let m : ℕ := (σ.obj 1).down
  have hnm : n ≤ m := ULift.up_le.1 (leOfHom (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))))
  refine ⟨n, m, hnm, ?_⟩
  have hg : g = pretowerNerveEdge hnm := by
    apply SSet.yonedaEquiv.injective
    let σ' : pretowerNerve.{u} _⦋1⦌ :=
      ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 hnm : (ULift.up n : pretowerPoset.{u}) ≤ ULift.up m))
    change SSet.yonedaEquiv g = SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ')
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin
    funext k
    fin_cases k <;> rfl
  rw [pretowerIndexEdge, ← hg]
  exact (opEdgeMap_opEdgeMap f).symm

/-- For `n ≤ m ≤ k`, the canonical 2-simplex `k → m → n` in `N(ℤ_{≥ 0})^op`. -/
private def pretowerIndexTriangle {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    (Δ[2] : SSet.{u}) ⟶ pretowerIndex.{u} :=
  (stdSimplex.opIso.{u} ⦋2⦌).inv ≫
    opFunctor.map (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₂
        (homOfLE (ULift.up_le.2 hnm : (ULift.up n : pretowerPoset.{u}) ≤ ULift.up m))
        (homOfLE (ULift.up_le.2 hmk : (ULift.up m : pretowerPoset.{u}) ≤ ULift.up k)) :
        pretowerNerve.{u} _⦋2⦌))

private theorem pretowerIndexTriangle_δ {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    stdSimplex.δ (2 : Fin 3) ≫ pretowerIndexTriangle.{u} hnm hmk = pretowerIndexEdge.{u} hmk ∧
    stdSimplex.δ (0 : Fin 3) ≫ pretowerIndexTriangle.{u} hnm hmk = pretowerIndexEdge.{u} hnm ∧
    stdSimplex.δ (1 : Fin 3) ≫ pretowerIndexTriangle.{u} hnm hmk =
      pretowerIndexEdge.{u} (le_trans hnm hmk) := by
  let τ : (Δ[2] : SSet.{u}) ⟶ pretowerNerve.{u} :=
    SSet.yonedaEquiv.symm
      (ComposableArrows.mk₂
        (homOfLE (ULift.up_le.2 hnm : (ULift.up n : pretowerPoset.{u}) ≤ ULift.up m))
        (homOfLE (ULift.up_le.2 hmk : (ULift.up m : pretowerPoset.{u}) ≤ ULift.up k)) :
        pretowerNerve.{u} _⦋2⦌)
  have hδ (i : Fin 3) :
      stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋2⦌).inv =
        (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
    have hrev : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
      ext j; fin_cases i <;> fin_cases j <;> decide
    have hnat := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ i)
    rw [hrev] at hnat
    exact hnat
  have hface (i : Fin 3) (a b : ℕ) (hab : a ≤ b)
      (hτ : stdSimplex.δ i.rev ≫ τ = pretowerNerveEdge.{u} hab) :
      stdSimplex.δ i ≫ pretowerIndexTriangle.{u} hnm hmk = pretowerIndexEdge.{u} hab := by
    change stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋2⦌).inv ≫ opFunctor.map τ =
      (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map (pretowerNerveEdge.{u} hab)
    rw [← Category.assoc, hδ i, Category.assoc, ← opFunctor.map_comp, hτ]
  refine ⟨hface 2 m k hmk ?_, hface 0 n m hnm ?_, hface 1 n k (le_trans hnm hmk) ?_⟩
  · apply SSet.yonedaEquiv.injective
    let σ' : pretowerNerve.{u} _⦋1⦌ :=
      ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 hmk : (ULift.up m : pretowerPoset.{u}) ≤ ULift.up k))
    change SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3).rev ≫ τ) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ')
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext j; fin_cases j <;> rfl
  · apply SSet.yonedaEquiv.injective
    let σ' : pretowerNerve.{u} _⦋1⦌ :=
      ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 hnm : (ULift.up n : pretowerPoset.{u}) ≤ ULift.up m))
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3).rev ≫ τ) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ')
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext j; fin_cases j <;> rfl
  · apply SSet.yonedaEquiv.injective
    let σ' : pretowerNerve.{u} _⦋1⦌ :=
      ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 (le_trans hnm hmk) :
        (ULift.up n : pretowerPoset.{u}) ≤ ULift.up k))
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3).rev ≫ τ) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ')
    rw [Equiv.apply_symm_apply]
    apply nerve.ext_of_isThin; funext j; fin_cases j <;> rfl

/-! ### Section 2: Towers, pretowers, Postnikov (pre)towers, and convergence (HTT Definition 5.5.6.23) -/

/-- **HTT Definition 5.5.6.23**: a *tower* in `X` is a functor `N(ℤ_{≥ 0}^∞)^op ⟶ X`. -/
abbrev Tower (X : SSet.{u}) : Type u := towerIndex.{u} ⟶ X

/-- **HTT Definition 5.5.6.23**: a *pretower* in `X` is a functor `N(ℤ_{≥ 0})^op ⟶ X`. -/
abbrev Pretower (X : SSet.{u}) : Type u := pretowerIndex.{u} ⟶ X

/-- The ∞-category of towers `Fun(N(ℤ_{≥ 0}^∞)^op, X)`, reused from
`HigherToposTheory.Chapter7.PostnikovTowerExtension`. -/
abbrev towerCategory (X : SSet.{u}) : SSet.{u} := HigherToposTheory.towerCategory X

/-- The ∞-category of pretowers `Fun(N(ℤ_{≥ 0})^op, X)`. -/
abbrev pretowerCategory (X : SSet.{u}) : SSet.{u} := (ihom pretowerIndex.{u}).obj X

/-- Convert a vertex of `pretowerCategory X` to the corresponding pretower `N(ℤ_{≥ 0})^op ⟶ X`. -/
@[expose]
def pretowerVertexDiagram {X : SSet.{u}} (v : (pretowerCategory X) _⦋0⦌) : Pretower X :=
  lift (𝟙 pretowerIndex.{u}) (SSet.const (iv 0)) ≫ uncurry (SSet.yonedaEquiv.symm v)

/-- Convert a pretower `N(ℤ_{≥ 0})^op ⟶ X` to the corresponding vertex of `pretowerCategory X`. -/
@[expose]
def pretowerDiagramVertex {X : SSet.{u}} (F : Pretower X) : (pretowerCategory X) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst pretowerIndex.{u} Δ[0] ≫ F))

@[simp]
theorem pretowerVertexDiagram_pretowerDiagramVertex {X : SSet.{u}} (F : Pretower X) :
    pretowerVertexDiagram (pretowerDiagramVertex F) = F := by
  unfold pretowerVertexDiagram pretowerDiagramVertex
  rw [Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, Category.id_comp]

@[simp]
theorem pretowerDiagramVertex_pretowerVertexDiagram {X : SSet.{u}}
    (v : (pretowerCategory X) _⦋0⦌) :
    pretowerDiagramVertex (pretowerVertexDiagram v) = v := by
  unfold pretowerDiagramVertex pretowerVertexDiagram
  have h : fst pretowerIndex.{u} Δ[0] ≫ lift (𝟙 pretowerIndex.{u}) (SSet.const (iv 0)) =
      𝟙 (pretowerIndex.{u} ⊗ Δ[0]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, h, Category.id_comp, curry_uncurry, Equiv.apply_symm_apply]

/-- Restriction of towers to pretowers along `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op`. -/
@[expose]
def towerRestriction (X : SSet.{u}) : towerCategory X ⟶ pretowerCategory X :=
  (MonoidalClosed.pre pretowerIndexIncl.{u}).app X

/-- Restriction of a tower vertex corresponds to precomposition with `pretowerIndexIncl`. -/
@[simp]
theorem pretowerVertexDiagram_towerRestriction {X : SSet.{u}} (v : (towerCategory X) _⦋0⦌) :
    pretowerVertexDiagram ((towerRestriction X).app (op ⦋0⦌) v) =
      pretowerIndexIncl.{u} ≫ towerVertexDiagram v := by
  unfold pretowerVertexDiagram towerVertexDiagram towerRestriction
  have hv : SSet.yonedaEquiv.symm (((MonoidalClosed.pre pretowerIndexIncl.{u}).app X).app (op ⦋0⦌) v) =
      SSet.yonedaEquiv.symm v ≫ (MonoidalClosed.pre pretowerIndexIncl.{u}).app X := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hv, uncurry_natural_left, ← Category.assoc]
  change (lift (𝟙 pretowerIndex.{u}) (SSet.const (iv 0)) ≫
      pretowerIndex.{u} ◁ SSet.yonedaEquiv.symm v) ≫
      (pretowerIndex.{u} ◁ (MonoidalClosed.pre pretowerIndexIncl.{u}).app X ≫
        (ihom.ev pretowerIndex.{u}).app X) = _
  rw [id_tensor_pre_app_comp_ev, ← Category.assoc, ← Category.assoc]
  change (lift (𝟙 pretowerIndex.{u}) (SSet.const (iv 0)) ≫
      (pretowerIndex.{u} ◁ SSet.yonedaEquiv.symm v ≫ pretowerIndexIncl.{u} ▷ towerCategory X)) ≫
      (ihom.ev towerIndex.{u}).app X =
    (pretowerIndexIncl.{u} ≫ lift (𝟙 towerIndex.{u}) (SSet.const (iv 0))) ≫
      (towerIndex.{u} ◁ SSet.yonedaEquiv.symm v ≫ (ihom.ev towerIndex.{u}).app X)
  rw [← Category.assoc (pretowerIndexIncl.{u} ≫ _)]
  refine congrArg (· ≫ (ihom.ev towerIndex.{u}).app X) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.comp_const]

/-- Naturality of tower restriction in the target simplicial set. -/
@[reassoc]
theorem towerRestriction_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    towerRestriction X ≫ (ihom pretowerIndex.{u}).map f =
      (ihom towerIndex.{u}).map f ≫ towerRestriction Y :=
  ((MonoidalClosed.pre pretowerIndexIncl.{u}).naturality f).symm

/-- **HTT Definition 5.5.6.23**: a *Postnikov tower* in `X` is a tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ X`
whose transition edge `F(∞ → n)` exhibits `F(n)` as an `n`-truncation of `F(∞)` for every `n : ℕ`.
Reused from `HigherToposTheory.Chapter7.PostnikovTowerExtension`. -/
abbrev IsPostnikovTower {X : SSet.{u}} (F : Tower X) : Prop :=
  HigherToposTheory.IsPostnikovTower F

/-- **HTT Definition 5.5.6.23**: the full subcategory `Post+(X) ⊆ Fun(N(ℤ_{≥ 0}^∞)^op, X)`
spanned by Postnikov towers, reused from `HigherToposTheory.Chapter7.PostnikovTowerExtension`. -/
abbrev postnikovTowers (X : SSet.{u}) : (towerCategory X).Subcomplex :=
  HigherToposTheory.postnikovTowers X

/-- **HTT Definition 5.5.6.23**: a *Postnikov pretower* in `X` is a pretower
`F : N(ℤ_{≥ 0})^op ⟶ X` which exhibits each `F(n)` as an `n`-truncation of `F(n + 1)`. -/
@[expose]
def IsPostnikovPretower {X : SSet.{u}} (F : Pretower X) : Prop :=
  ∀ n : ℕ, IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X) (pretowerSuccEdge.{u} n ≫ F)

/-- Every stage `F(n)` of a Postnikov pretower is `n`-truncated. -/
theorem IsPostnikovPretower.isTruncatedObject {X : SSet.{u}} {F : Pretower X}
    (hF : IsPostnikovPretower F) (n : ℕ) :
    IsTruncatedObject (n : ℤ) (F.app (op ⦋0⦌) (pretowerIndexVertex.{u} n)) := by
  have hloc := (hF n).1
  change IsTruncatedObject (n : ℤ) ((pretowerSuccEdge.{u} n ≫ F).app (op ⦋0⦌) (iv 1)) at hloc
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, pretowerSuccEdge, pretowerIndexEdge_one] at hloc
  exact hloc

/-! ### Enriched localization helpers for composition, identities, and equivalences -/

set_option backward.isDefEq.respectTransparency false in
/-- In a quasicategory, the degenerate edge `const x` is a `P`-localization morphism if and only if
`x ∈ P`. -/
theorem isLocalizationMorphism_const_iff {X : SSet.{u}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) (x : X _⦋0⦌) :
    IsLocalizationMorphism P (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ↔
      P (SSet.HomotopyCategory.mk x) := by
  rw [isLocalizationMorphism_iff]
  have h1 : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) (iv 1) = x :=
    const_vertex_app x (iv 1)
  refine ⟨fun h ↦ h1 ▸ h.1, fun hx ↦ ⟨h1.symm ▸ hx, fun z _ ↦ ?_⟩⟩
  have hconst_aux : ∀ (a b : X _⦋0⦌)
      (ha : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) (iv 0) = a)
      (hb : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌) (iv 1) = b),
      IsIso (eHomWhiskerRight H (ForgetEnrichment.homOf H (hEdgePoint (SSet.const x) ha hb))
        (ForgetEnrichment.of H (vtx X z))) := by
    intro a b ha hb
    have hax : x = a := (const_vertex_app x (iv 0)).symm.trans ha
    have hbx : x = b := (const_vertex_app x (iv 1)).symm.trans hb
    cases hax; cases hbx
    rw [hEdgePoint_const x, ForgetEnrichment.homOf_eId, eHomWhiskerRight_id]
    infer_instance
  exact hconst_aux _ _ rfl rfl

set_option backward.isDefEq.respectTransparency false in
/-- In a quasicategory, given a 2-simplex `σ` with `d₂ σ = f`, `d₀ σ = g`, `d₁ σ = h`, if `f` is
a `Q`-localization morphism, `g` is a `P`-localization morphism, and `P ≤ Q`, then `h` is a
`P`-localization morphism. -/
private theorem isLocalizationMorphism_of_triangle {X : SSet.{u}} [X.Quasicategory]
    {P Q : ObjectProperty X.HomotopyCategory} (hPQ : P ≤ Q)
    (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hf : IsLocalizationMorphism Q (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (hg : IsLocalizationMorphism P (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    IsLocalizationMorphism P (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  let f := stdSimplex.δ (2 : Fin 3) ≫ σ
  let g := stdSimplex.δ (0 : Fin 3) ≫ σ
  let h := stdSimplex.δ (1 : Fin 3) ≫ σ
  let x₀ : X _⦋0⦌ := σ.app (op ⦋0⦌) (iv 0)
  let x₁ : X _⦋0⦌ := σ.app (op ⦋0⦌) (iv 1)
  let x₂ : X _⦋0⦌ := σ.app (op ⦋0⦌) (iv 2)
  have hf0 : f.app (op ⦋0⦌) (iv 0) = x₀ := by
    change σ.app (op ⦋0⦌) ((stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) (iv 0)) = _
    congr 1
  have hf1 : f.app (op ⦋0⦌) (iv 1) = x₁ := by
    change σ.app (op ⦋0⦌) ((stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) (iv 1)) = _
    congr 1
  have hg0 : g.app (op ⦋0⦌) (iv 0) = x₁ := by
    change σ.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) (iv 0)) = _
    congr 1
  have hg1 : g.app (op ⦋0⦌) (iv 1) = x₂ := by
    change σ.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) (iv 1)) = _
    congr 1
  have hh0 : h.app (op ⦋0⦌) (iv 0) = x₀ := by
    change σ.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) (iv 0)) = _
    congr 1
  have hh1 : h.app (op ⦋0⦌) (iv 1) = x₂ := by
    change σ.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) (iv 1)) = _
    congr 1
  let ef : Edge x₀ x₁ := Edge.mk (SSet.yonedaEquiv f)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; exact hf0)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; exact hf1)
  let eg : Edge x₁ x₂ := Edge.mk (SSet.yonedaEquiv g)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; exact hg0)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; exact hg1)
  let eh : Edge x₀ x₂ := Edge.mk (SSet.yonedaEquiv h)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; exact hh0)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; exact hh1)
  let t : ef.CompStruct eg eh :=
    { simplex := SSet.yonedaEquiv σ
      d₂ := (stdSimplex.yonedaEquiv_δ_comp σ (2 : Fin 3)).symm
      d₀ := (stdSimplex.yonedaEquiv_δ_comp σ (0 : Fin 3)).symm
      d₁ := (stdSimplex.yonedaEquiv_δ_comp σ (1 : Fin 3)).symm }
  have hf' : IsLocalizationMorphism Q (SSet.yonedaEquiv.symm ef.edge) := by
    simpa [ef, Equiv.symm_apply_apply] using hf
  have hg' : IsLocalizationMorphism P (SSet.yonedaEquiv.symm eg.edge) := by
    simpa [eg, Equiv.symm_apply_apply] using hg
  suffices hh' : IsLocalizationMorphism P (SSet.yonedaEquiv.symm eh.edge) by
    simpa [eh, Equiv.symm_apply_apply] using hh'
  rw [isLocalizationMorphism_iff_isIso_precompose_edge P eh]
  refine ⟨((isLocalizationMorphism_iff_isIso_precompose_edge P eg).1 hg').1, fun z hz ↦ ?_⟩
  have h1 : IsIso (eHomWhiskerRight H (eEdge ef) (eVertex X z)) :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge Q ef).1 hf').2 z (hPQ _ hz)
  have h2 : IsIso (eHomWhiskerRight H (eEdge eg) (eVertex X z)) :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge P eg).1 hg').2 z hz
  change IsIso (eHomWhiskerRight H (eEdge eh) (eVertex X z))
  rw [← eEdge_comp t, eHomWhiskerRight_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h1

/-- In a quasicategory, every transition edge `m → n` (`n ≤ m`) of a Postnikov pretower exhibits
`F(n)` as an `n`-truncation of `F(m)`. -/
theorem IsPostnikovPretower.isLocalizationMorphism_le {X : SSet.{u}} [X.Quasicategory]
    {F : Pretower X} (hF : IsPostnikovPretower F) {n m : ℕ} (h : n ≤ m) :
    IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X) (pretowerIndexEdge.{u} h ≫ F) := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [pretowerIndexEdge_refl, SSet.const_comp]
    exact (isLocalizationMorphism_const_iff _ _).2 (hF.isTruncatedObject n)
  | succ m hnm ih =>
    have hfaces := pretowerIndexTriangle_δ.{u} hnm (Nat.le_succ m)
    have hPQ : truncatedObjectProperty (n : ℤ) X ≤ truncatedObjectProperty (m : ℤ) X :=
      fun x hx ↦ IsTruncatedObject.mono (Int.ofNat_le.2 hnm) hx
    have htri := isLocalizationMorphism_of_triangle hPQ (pretowerIndexTriangle.{u} hnm (Nat.le_succ m) ≫ F)
      (by rw [← Category.assoc, hfaces.1]; exact hF m)
      (by rw [← Category.assoc, hfaces.2.1]; exact ih)
    rwa [← Category.assoc, hfaces.2.2] at htri

/-- **HTT Definition 5.5.6.23 (equivalent all-pairs characterization)**: a pretower `F` in a
quasicategory `X` is a Postnikov pretower if and only if for every `n ≤ m`, `F(m → n)` exhibits
`F(n)` as an `n`-truncation of `F(m)`. -/
theorem isPostnikovPretower_iff_forall_le {X : SSet.{u}} [X.Quasicategory] (F : Pretower X) :
    IsPostnikovPretower F ↔
      ∀ {n m : ℕ} (h : n ≤ m),
        IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X) (pretowerIndexEdge.{u} h ≫ F) :=
  ⟨fun hF _ _ h ↦ hF.isLocalizationMorphism_le h, fun h n ↦ h (Nat.le_succ n)⟩

/-- Restricting a Postnikov tower along `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op` yields a Postnikov
pretower. -/
theorem IsPostnikovTower.isPostnikovPretower_restrict {X : SSet.{u}} [X.Quasicategory]
    {F : Tower X} (hF : IsPostnikovTower F) :
    IsPostnikovPretower (pretowerIndexIncl.{u} ≫ F) := by
  intro n
  rw [← Category.assoc, pretowerSuccEdge_comp_incl]
  exact hF.isLocalizationMorphism_natToNat (Nat.le_succ n)

/-- The object property on `h(Fun(N(ℤ_{≥ 0})^op, X))` selecting Postnikov pretowers. -/
@[expose]
def postnikovPretowerProperty (X : SSet.{u}) :
    ObjectProperty (pretowerCategory X).HomotopyCategory :=
  fun v ↦ IsPostnikovPretower (pretowerVertexDiagram (SSet.HomotopyCategory.objEquiv v))

/-- **HTT Definition 5.5.6.23**: the full subcategory `Post(X) ⊆ Fun(N(ℤ_{≥ 0})^op, X)` spanned
by the Postnikov pretowers. -/
abbrev postnikovPretowers (X : SSet.{u}) : (pretowerCategory X).Subcomplex :=
  fullSubcategory (pretowerCategory X) (postnikovPretowerProperty X)

/-- **HTT Definition 5.5.6.23**: the forgetful functor `φ : Post+(X) ⟶ Post(X)` given by
restricting Postnikov towers along `N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op`. -/
@[expose]
def postnikovTowerForget (X : SSet.{u}) [X.Quasicategory] :
    (postnikovTowers X : SSet.{u}) ⟶ (postnikovPretowers X : SSet.{u}) :=
  Subcomplex.lift ((postnikovTowers X).ι ≫ towerRestriction X) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change IsPostnikovPretower (pretowerVertexDiagram ((towerRestriction X).app (op ⦋0⦌) v.val))
    rw [pretowerVertexDiagram_towerRestriction]
    have hv : IsPostnikovTower (towerVertexDiagram v.val) :=
      (mem_fullSubcategory_obj_zero (postnikovTowerProperty X) v.val).1 v.property
    exact hv.isPostnikovPretower_restrict)

@[reassoc (attr := simp)]
theorem postnikovTowerForget_ι (X : SSet.{u}) [X.Quasicategory] :
    postnikovTowerForget X ≫ (postnikovPretowers X).ι =
      (postnikovTowers X).ι ≫ towerRestriction X :=
  Subcomplex.lift_ι _ _

/-- **HTT Definition 5.5.6.23**: Postnikov towers in `X` are *convergent* if the forgetful functor
`φ : Post+(X) ⟶ Post(X)` is an equivalence of ∞-categories (categorical equivalence). -/
@[expose]
def HasConvergentPostnikovTowers (X : SSet.{u}) [X.Quasicategory] : Prop :=
  SSet.categoricalEquivalences (postnikovTowerForget X)

/-! ### Section 3: Constant (pre)towers, diagram-equivalence stability, and equivalence invariance -/

/-- A constant tower at `x : X _⦋0⦌` is a Postnikov tower if and only if `x` is discrete
(`0`-truncated). -/
theorem isPostnikovTower_const_iff {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    IsPostnikovTower (SSet.const x : Tower X) ↔ IsDiscreteObject x := by
  constructor
  · intro h
    have h0 := h.isTruncatedObject 0
    rwa [const_vertex_app] at h0
  · intro hx n
    rw [SSet.comp_const, isLocalizationMorphism_const_iff]
    exact IsTruncatedObject.mono (Int.natCast_nonneg n) hx

/-- A constant pretower at `x : X _⦋0⦌` is a Postnikov pretower if and only if `x` is discrete
(`0`-truncated). -/
theorem isPostnikovPretower_const_iff {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    IsPostnikovPretower (SSet.const x : Pretower X) ↔ IsDiscreteObject x := by
  constructor
  · intro h
    have h0 := h.isTruncatedObject 0
    rwa [const_vertex_app] at h0
  · intro hx n
    rw [SSet.comp_const, isLocalizationMorphism_const_iff]
    exact IsTruncatedObject.mono (Int.natCast_nonneg n) hx

set_option backward.isDefEq.respectTransparency false in
/-- Helper: for any 2-simplex `σ : Δ[2] ⟶ X` with `d₂ σ = a` and `d₀ σ = b`, precomposition
with `d₁ σ` on `Map(-, z)` is an isomorphism iff the composite of precompositions with `b` and `a`
is an isomorphism. -/
private theorem isIso_preWhisker_triangle {X : SSet.{u}} [X.Quasicategory]
    (z : X _⦋0⦌) (σ : (Δ[2] : SSet.{u}) ⟶ X) {a b : (Δ[1] : SSet.{u}) ⟶ X}
    (h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = a)
    (h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = b) :
    IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (stdSimplex.δ (1 : Fin 3) ≫ σ)))
      (ForgetEnrichment.of H (vtx X z))) ↔
    IsIso (eHomWhiskerRight H
      (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge b))
      (ForgetEnrichment.of H (vtx X z)) ≫
      eqToHom (by
        have hmid : b.app (op ⦋0⦌) (iv 0) = a.app (op ⦋0⦌) (iv 1) := by
          rw [← h2, ← h0]; rfl
        rw [hmid]) ≫
      eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge a))
        (ForgetEnrichment.of H (vtx X z))) := by
  let y₀ : X _⦋0⦌ := σ.app (op ⦋0⦌) (iv 0)
  let y₁ : X _⦋0⦌ := σ.app (op ⦋0⦌) (iv 1)
  let y₂ : X _⦋0⦌ := σ.app (op ⦋0⦌) (iv 2)
  have ha0 : a.app (op ⦋0⦌) (iv 0) = y₀ := by rw [← h2]; rfl
  have ha1 : a.app (op ⦋0⦌) (iv 1) = y₁ := by rw [← h2]; rfl
  have hb0 : b.app (op ⦋0⦌) (iv 0) = y₁ := by rw [← h0]; rfl
  have hb1 : b.app (op ⦋0⦌) (iv 1) = y₂ := by rw [← h0]; rfl
  let ea : Edge y₀ y₁ := Edge.mk (SSet.yonedaEquiv a)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; exact ha0)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; exact ha1)
  let eb : Edge y₁ y₂ := Edge.mk (SSet.yonedaEquiv b)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; exact hb0)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; exact hb1)
  let ed : Edge y₀ y₂ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]; rfl)
  let t : ea.CompStruct eb ed :=
    { simplex := SSet.yonedaEquiv σ
      d₂ := (stdSimplex.yonedaEquiv_δ_comp σ (2 : Fin 3)).symm.trans (congrArg SSet.yonedaEquiv h2)
      d₀ := (stdSimplex.yonedaEquiv_δ_comp σ (0 : Fin 3)).symm.trans (congrArg SSet.yonedaEquiv h0)
      d₁ := (stdSimplex.yonedaEquiv_δ_comp σ (1 : Fin 3)).symm }
  have hcomp := eEdge_comp t
  have hwhisk := congrArg (fun m ↦ eHomWhiskerRight H m (eVertex X z)) hcomp
  rw [eHomWhiskerRight_comp] at hwhisk
  have hRaw (q : (Δ[1] : SSet.{u}) ⟶ X) {p r : X _⦋0⦌} (eq_e : Edge p r)
      (hp : q.app (op ⦋0⦌) (iv 0) = p) (hr : q.app (op ⦋0⦌) (iv 1) = r)
      (hedge : eq_e.edge = SSet.yonedaEquiv q) :
      eHomWhiskerRight H (eEdge eq_e) (eVertex X z) =
        eqToHom (congrArg (fun o ↦ vtx X o ⟶[H] vtx X z) hr.symm) ≫
          eHomWhiskerRight H (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge q))
            (eVertex X z) ≫
          eqToHom (congrArg (fun o ↦ vtx X o ⟶[H] vtx X z) hp) := by
    subst hp hr
    have : eq_e = edgeOfSimplicialMap q := Edge.ext hedge
    subst this
    simp only [eEdge, homotopyEnrichmentEdge_raw, eqToHom_refl, Category.id_comp, Category.comp_id]
  have h1a := hRaw a ea ha0 ha1 rfl
  have h1b := hRaw b eb hb0 hb1 rfl
  have h1d := hRaw (stdSimplex.δ (1 : Fin 3) ≫ σ) ed rfl rfl rfl
  rw [h1a, h1b, h1d] at hwhisk
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id] at hwhisk
  rw [← hwhisk, isIso_comp_left_iff, ← Category.assoc, ← Category.assoc, isIso_comp_right_iff,
    Category.assoc]

private def sqS011 : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨![0, 1, 1], by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | decide | exact absurd hab (by decide)⟩

private def sqS001 : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨![0, 0, 1], by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | decide | exact absurd hab (by decide)⟩

private def sqUp : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  lift (stdSimplex.map sqS011) (stdSimplex.map sqS001)

private def sqLo : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  lift (stdSimplex.map sqS001) (stdSimplex.map sqS011)

private theorem sq_faces {K X : SSet.{u}} {F₁ F₂ : K ⟶ X} (htpy : SSet.Homotopy F₁ F₂)
    (u : (Δ[1] : SSet.{u}) ⟶ K) :
    let sq := (u ▷ (Δ[1] : SSet.{u})) ≫ htpy.h
    let c₀ := lift (SSet.const (u.app (op ⦋0⦌) (iv 0))) (𝟙 (Δ[1] : SSet.{u})) ≫ htpy.h
    let c₁ := lift (SSet.const (u.app (op ⦋0⦌) (iv 1))) (𝟙 (Δ[1] : SSet.{u})) ≫ htpy.h
    stdSimplex.δ (2 : Fin 3) ≫ sqUp ≫ sq = u ≫ F₁ ∧
    stdSimplex.δ (0 : Fin 3) ≫ sqUp ≫ sq = c₁ ∧
    stdSimplex.δ (2 : Fin 3) ≫ sqLo ≫ sq = c₀ ∧
    stdSimplex.δ (0 : Fin 3) ≫ sqLo ≫ sq = u ≫ F₂ ∧
    stdSimplex.δ (1 : Fin 3) ≫ sqUp ≫ sq = stdSimplex.δ (1 : Fin 3) ≫ sqLo ≫ sq := by
  have hs011_d2 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map sqS011 = 𝟙 (Δ[1] : SSet.{u}) := by
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map sqS011 = 𝟙 _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_id]
    congr 1; ext a; fin_cases a <;> rfl
  have hs011_d0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map sqS011 = SSet.const (iv 1) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    ext a; fin_cases a <;> rfl
  have hs001_d2 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map sqS001 = SSet.const (iv 0) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    ext a; fin_cases a <;> rfl
  have hs001_d0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map sqS001 = 𝟙 (Δ[1] : SSet.{u}) := by
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map sqS001 = 𝟙 _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_id]
    congr 1; ext a; fin_cases a <;> rfl
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map sqS011 =
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map sqS001 := by
    change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map sqS011 =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map sqS001
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
    congr 1; ext a; fin_cases a <;> rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (congrArg (u ≫ ·) htpy.h₀)
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ htpy.h) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        sqUp, CartesianMonoidalCategory.lift_fst_assoc, ← Category.assoc, hs011_d2,
        Category.id_comp, Category.assoc, SSet.ι₀_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        sqUp, CartesianMonoidalCategory.lift_snd, hs001_d2, Category.assoc, SSet.ι₀_snd,
        SSet.comp_const]
  · rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ htpy.h) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        sqUp, CartesianMonoidalCategory.lift_fst_assoc, ← Category.assoc, hs011_d0,
        SSet.const_comp, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        sqUp, CartesianMonoidalCategory.lift_snd, hs001_d0, CartesianMonoidalCategory.lift_snd]
  · rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ htpy.h) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        sqLo, CartesianMonoidalCategory.lift_fst_assoc, ← Category.assoc, hs001_d2,
        SSet.const_comp, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        sqLo, CartesianMonoidalCategory.lift_snd, hs011_d2, CartesianMonoidalCategory.lift_snd]
  · refine Eq.trans ?_ (congrArg (u ≫ ·) htpy.h₁)
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ htpy.h) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        sqLo, CartesianMonoidalCategory.lift_fst_assoc, ← Category.assoc, hs001_d0,
        Category.id_comp, Category.assoc, SSet.ι₁_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        sqLo, CartesianMonoidalCategory.lift_snd, hs011_d0, Category.assoc, SSet.ι₁_snd,
        SSet.comp_const]
  · rw [← Category.assoc (stdSimplex.δ (1 : Fin 3)) sqUp,
      ← Category.assoc (stdSimplex.δ (1 : Fin 3)) sqLo]
    refine congrArg (· ≫ ((u ▷ (Δ[1] : SSet.{u})) ≫ htpy.h)) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, sqUp, CartesianMonoidalCategory.lift_fst,
        Category.assoc, sqLo, CartesianMonoidalCategory.lift_fst, hd1]
    · rw [Category.assoc, sqUp, CartesianMonoidalCategory.lift_snd,
        Category.assoc, sqLo, CartesianMonoidalCategory.lift_snd, hd1]

private theorem twoSimplex_face_vertex_0_0 {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) :
    (stdSimplex.δ (0 : Fin 3) ≫ σ).app (op ⦋0⦌) (iv 0) = σ.app (op ⦋0⦌) (iv 1) := by
  change σ.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) (iv 0)) = _
  congr 1

private theorem twoSimplex_face_vertex_2_1 {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) :
    (stdSimplex.δ (2 : Fin 3) ≫ σ).app (op ⦋0⦌) (iv 1) = σ.app (op ⦋0⦌) (iv 1) := by
  change σ.app (op ⦋0⦌) ((stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) (iv 1)) = _
  congr 1

private theorem twoSimplex_face_vertex_0_1 {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) :
    (stdSimplex.δ (0 : Fin 3) ≫ σ).app (op ⦋0⦌) (iv 1) = σ.app (op ⦋0⦌) (iv 2) := by
  change σ.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) (iv 1)) = _
  congr 1

private theorem twoSimplex_face_vertex_1_1 {X : SSet.{u}} (σ : (Δ[2] : SSet.{u}) ⟶ X) :
    (stdSimplex.δ (1 : Fin 3) ≫ σ).app (op ⦋0⦌) (iv 1) = σ.app (op ⦋0⦌) (iv 2) := by
  change σ.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) (iv 1)) = _
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- In a quasicategory `X`, if a natural transformation (edge in `Fun(K, X)`) from `F` to `G`
is an isomorphism in `h(Fun(K, X))`, then for any edge `u : Δ[1] ⟶ K` and any isomorphism-closed
object property `P`, `u ≫ F` is a `P`-localization morphism if and only if `u ≫ G` is. -/
private theorem isLocalizationMorphism_iff_of_functorIso {K X : SSet.{u}} [X.Quasicategory]
    {P : ObjectProperty X.HomotopyCategory} (hP : P.IsClosedUnderIsomorphisms)
    {v w : ((ihom K).obj X) _⦋0⦌}
    (α : SSet.HomotopyCategory.mk v ≅ SSet.HomotopyCategory.mk w)
    (u : (Δ[1] : SSet.{u}) ⟶ K) :
    IsLocalizationMorphism P (u ≫ functorSimplicialSetVertexEquiv K X v) ↔
      IsLocalizationMorphism P (u ≫ functorSimplicialSetVertexEquiv K X w) := by
  have hDir {v₁ v₂ : ((ihom K).obj X) _⦋0⦌}
      (β : SSet.HomotopyCategory.mk v₁ ≅ SSet.HomotopyCategory.mk v₂)
      (h1 : IsLocalizationMorphism P (u ≫ functorSimplicialSetVertexEquiv K X v₁)) :
      IsLocalizationMorphism P (u ≫ functorSimplicialSetVertexEquiv K X v₂) := by
    let F₁ := functorSimplicialSetVertexEquiv K X v₁
    let F₂ := functorSimplicialSetVertexEquiv K X v₂
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom β.hom
    let v₁' := (functorSimplicialSetVertexEquiv K X).symm F₁
    let v₂' := (functorSimplicialSetVertexEquiv K X).symm F₂
    have hv₁' : v₁' = v₁ := Equiv.symm_apply_apply _ _
    have hv₂' : v₂' = v₂ := Equiv.symm_apply_apply _ _
    let e' : SSet.Edge v₁' v₂' :=
      SSet.Edge.mk e.edge (e.src_eq.trans hv₁'.symm) (e.tgt_eq.trans hv₂'.symm)
    let htpy : SSet.Homotopy F₁ F₂ := functorSimplicialSetEdgeEquiv F₁ F₂ e'
    let sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X := (u ▷ (Δ[1] : SSet.{u})) ≫ htpy.h
    let k₀ : K _⦋0⦌ := u.app (op ⦋0⦌) (iv 0)
    let k₁ : K _⦋0⦌ := u.app (op ⦋0⦌) (iv 1)
    let c₀ : (Δ[1] : SSet.{u}) ⟶ X := lift (SSet.const k₀) (𝟙 (Δ[1] : SSet.{u})) ≫ htpy.h
    let c₁ : (Δ[1] : SSet.{u}) ⟶ X := lift (SSet.const k₁) (𝟙 (Δ[1] : SSet.{u})) ≫ htpy.h
    have hcIso (k : K _⦋0⦌) :
        IsIso (ho (edgeOfSimplicialMap (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ htpy.h))) := by
      let evk : (ihom K).obj X ⟶ X :=
        lift (SSet.const k) (𝟙 ((ihom K).obj X)) ≫ (ihom.ev K).app X
      have hev_edge : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ htpy.h =
          SSet.yonedaEquiv.symm e.edge ≫ evk := by
        unfold evk htpy
        rw [functorSimplicialSetEdgeEquiv_apply_h]
        change lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫
            (K ◁ SSet.yonedaEquiv.symm e.edge ≫ (ihom.ev K).app X) =
          SSet.yonedaEquiv.symm e.edge ≫ lift (SSet.const k) (𝟙 ((ihom K).obj X)) ≫
            (ihom.ev K).app X
        rw [← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ (ihom.ev K).app X) ?_
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.comp_const]
        · simp
      have hsrcEv : (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ htpy.h).app (op ⦋0⦌) (iv 0) =
          evk.app (op ⦋0⦌) v₁ := by
        rw [hev_edge]
        change evk.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (iv 0)) = _
        have h0 : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (iv 0) = v₁ := by
          have := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e.edge) (1 : Fin 2)
          rw [Equiv.apply_symm_apply, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
            SSet.yonedaEquiv_const] at this
          exact this.trans (show ((ihom K).obj X).δ 1 e.edge = v₁ from e.src_eq)
        rw [h0]
      have htgtEv : (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ htpy.h).app (op ⦋0⦌) (iv 1) =
          evk.app (op ⦋0⦌) v₂ := by
        rw [hev_edge]
        change evk.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (iv 1)) = _
        have h1 : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (iv 1) = v₂ := by
          have := stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm e.edge) (0 : Fin 2)
          rw [Equiv.apply_symm_apply, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
            SSet.yonedaEquiv_const] at this
          exact this.trans (show ((ihom K).obj X).δ 0 e.edge = v₂ from e.tgt_eq)
        rw [h1]
      have hIsIsoE : IsIso (ho e) := by rw [he]; exact β.isIso_hom
      have hmapIso : IsIso ((SSet.mapHomotopyCategory evk).map (ho e)) := inferInstance
      have hAux : ∀ {a b : X _⦋0⦌} (q : Edge a b) (ha : a = evk.app (op ⦋0⦌) v₁)
          (hb : b = evk.app (op ⦋0⦌) v₂) (hq : q.edge = (e.map evk).edge), IsIso (ho q) := by
        intro a b q ha hb hq
        subst ha hb
        have : q = e.map evk := Edge.ext hq
        subst this
        exact hmapIso
      exact hAux (edgeOfSimplicialMap (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ htpy.h))
        hsrcEv htgtEv (by
          change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ htpy.h) =
            evk.app (op ⦋1⦌) e.edge
          rw [hev_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
    obtain ⟨hUp2, hUp0, hLo2, hLo0, hDiag⟩ := sq_faces htpy u
    have hTarget1 : P (SSet.HomotopyCategory.mk ((u ≫ F₁).app (op ⦋0⦌) (iv 1))) :=
      ((isLocalizationMorphism_iff P (u ≫ F₁)).1 h1).1
    have hTarget2 : P (SSet.HomotopyCategory.mk ((u ≫ F₂).app (op ⦋0⦌) (iv 1))) := by
      have hc1_iso : IsIso (ho (edgeOfSimplicialMap c₁)) := hcIso k₁
      have hc1_src : c₁.app (op ⦋0⦌) (iv 0) = (u ≫ F₁).app (op ⦋0⦌) (iv 1) := by
        have hA := ConcreteCategory.congr_hom (NatTrans.congr_app hUp0 (op ⦋0⦌)) (iv 0)
        have hB := ConcreteCategory.congr_hom (NatTrans.congr_app hUp2 (op ⦋0⦌)) (iv 1)
        exact hA.symm.trans ((twoSimplex_face_vertex_0_0 (sqUp ≫ sq)).trans
          ((twoSimplex_face_vertex_2_1 (sqUp ≫ sq)).symm.trans hB))
      have hc1_tgt : c₁.app (op ⦋0⦌) (iv 1) = (u ≫ F₂).app (op ⦋0⦌) (iv 1) := by
        have hA := ConcreteCategory.congr_hom (NatTrans.congr_app hUp0 (op ⦋0⦌)) (iv 1)
        have hB := ConcreteCategory.congr_hom (NatTrans.congr_app hDiag (op ⦋0⦌)) (iv 1)
        have hC := ConcreteCategory.congr_hom (NatTrans.congr_app hLo0 (op ⦋0⦌)) (iv 1)
        exact hA.symm.trans ((twoSimplex_face_vertex_0_1 (sqUp ≫ sq)).trans
          ((twoSimplex_face_vertex_1_1 (sqUp ≫ sq)).symm.trans
            (hB.trans ((twoSimplex_face_vertex_1_1 (sqLo ≫ sq)).trans
              ((twoSimplex_face_vertex_0_1 (sqLo ≫ sq)).symm.trans hC)))))
      have hiso : SSet.HomotopyCategory.mk ((u ≫ F₁).app (op ⦋0⦌) (iv 1)) ≅
          SSet.HomotopyCategory.mk ((u ≫ F₂).app (op ⦋0⦌) (iv 1)) :=
        eqToIso (congrArg SSet.HomotopyCategory.mk hc1_src.symm) ≪≫
          asIso (ho (edgeOfSimplicialMap c₁)) ≪≫
          eqToIso (congrArg SSet.HomotopyCategory.mk hc1_tgt)
      exact hP.of_iso hiso hTarget1
    rw [isLocalizationMorphism_iff]
    refine ⟨hTarget2, fun z hz ↦ ?_⟩
    have hPreIso {q : (Δ[1] : SSet.{u}) ⟶ X} (hq : IsIso (ho (edgeOfSimplicialMap q))) :
        IsIso (eHomWhiskerRight H
          (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge q))
          (ForgetEnrichment.of H (vtx X z))) := by
      have : IsIso (eEdge (edgeOfSimplicialMap q)) := (isIso_eEdge_iff _).2 hq
      have heq : ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge q) =
          eEdge (edgeOfSimplicialMap q) := by
        unfold eEdge; rw [homotopyEnrichmentEdge_raw]
      rw [heq]
      exact ⟨⟨eHomWhiskerRight H (inv (eEdge (edgeOfSimplicialMap q))) (eVertex X z),
        by rw [← eHomWhiskerRight_comp, IsIso.inv_hom_id, eHomWhiskerRight_id],
        by rw [← eHomWhiskerRight_comp, IsIso.hom_inv_id, eHomWhiskerRight_id]⟩⟩
    have hF1 : IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (u ≫ F₁)))
        (ForgetEnrichment.of H (vtx X z))) :=
      ((isLocalizationMorphism_iff P (u ≫ F₁)).1 h1).2 z hz
    have hC1 : IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge c₁))
        (ForgetEnrichment.of H (vtx X z))) :=
      hPreIso (hcIso k₁)
    have hC0 : IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge c₀))
        (ForgetEnrichment.of H (vtx X z))) :=
      hPreIso (hcIso k₀)
    have hDiagIso : IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (stdSimplex.δ (1 : Fin 3) ≫ sqUp ≫ sq)))
        (ForgetEnrichment.of H (vtx X z))) :=
      (isIso_preWhisker_triangle z (sqUp ≫ sq) hUp2 hUp0).2 (by infer_instance)
    rw [hDiag] at hDiagIso
    have hLoIso := (isIso_preWhisker_triangle z (sqLo ≫ sq) hLo2 hLo0).1 hDiagIso
    have hLoIso' : IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (u ≫ F₂)))
        (ForgetEnrichment.of H (vtx X z)) ≫
        (eqToHom (by
          have hmid : (u ≫ F₂).app (op ⦋0⦌) (iv 0) = c₀.app (op ⦋0⦌) (iv 1) := by
            have hA := ConcreteCategory.congr_hom (NatTrans.congr_app hLo0 (op ⦋0⦌)) (iv 0)
            have hB := ConcreteCategory.congr_hom (NatTrans.congr_app hLo2 (op ⦋0⦌)) (iv 1)
            exact hA.symm.trans ((twoSimplex_face_vertex_0_0 (sqLo ≫ sq)).trans
              ((twoSimplex_face_vertex_2_1 (sqLo ≫ sq)).symm.trans hB))
          rw [hmid]) ≫
          eHomWhiskerRight H
            (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge c₀))
            (ForgetEnrichment.of H (vtx X z)))) := by
      simpa only [Category.assoc] using hLoIso
    exact @IsIso.of_isIso_comp_right _ _ _ _ _
      (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (u ≫ F₂)))
        (ForgetEnrichment.of H (vtx X z)))
      (eqToHom _ ≫ eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge c₀))
        (ForgetEnrichment.of H (vtx X z)))
      (by infer_instance) hLoIso'
  exact ⟨hDir α, hDir α.symm⟩

private theorem isClosedUnderIsomorphisms_truncatedObjectProperty {X : SSet.{u}} [X.Quasicategory]
    (k : ℤ) : (truncatedObjectProperty k X).IsClosedUnderIsomorphisms where
  of_iso {x y} e hx := by
    induction x using SSet.HomotopyCategory.rec with
    | mk x =>
      induction y using SSet.HomotopyCategory.rec with
      | mk y =>
        exact (isTruncatedObject_iff_of_iso e k).1 hx

private theorem towerVertexDiagram_eq_functorVertex {X : SSet.{u}} (v : (towerCategory X) _⦋0⦌) :
    towerVertexDiagram v = functorSimplicialSetVertexEquiv towerIndex.{u} X v := by
  have h1 := functorSimplicialSetVertexEquiv_apply (K := towerIndex.{u}) (C := X) v
  rw [h1]
  unfold towerVertexDiagram
  change lift (𝟙 towerIndex.{u}) (SSet.const (iv 0)) ≫
      (towerIndex.{u} ◁ SSet.yonedaEquiv.symm v ≫ (ihom.ev towerIndex.{u}).app X) =
    lift (𝟙 towerIndex.{u}) (stdSimplex.isTerminalObj₀.from towerIndex.{u}) ≫
      (towerIndex.{u} ◁ SSet.yonedaEquiv.symm v ≫ (ihom.ev towerIndex.{u}).app X)
  congr 1

private theorem pretowerVertexDiagram_eq_functorVertex {X : SSet.{u}}
    (v : (pretowerCategory X) _⦋0⦌) :
    pretowerVertexDiagram v = functorSimplicialSetVertexEquiv pretowerIndex.{u} X v := by
  have h1 := functorSimplicialSetVertexEquiv_apply (K := pretowerIndex.{u}) (C := X) v
  rw [h1]
  unfold pretowerVertexDiagram
  change lift (𝟙 pretowerIndex.{u}) (SSet.const (iv 0)) ≫
      (pretowerIndex.{u} ◁ SSet.yonedaEquiv.symm v ≫ (ihom.ev pretowerIndex.{u}).app X) =
    lift (𝟙 pretowerIndex.{u}) (stdSimplex.isTerminalObj₀.from pretowerIndex.{u}) ≫
      (pretowerIndex.{u} ◁ SSet.yonedaEquiv.symm v ≫ (ihom.ev pretowerIndex.{u}).app X)
  congr 1

/-- Being a Postnikov tower is invariant under isomorphism in `h(Fun(N(ℤ_{≥ 0}^∞)^op, X))`. -/
theorem isPostnikovTower_iff_of_iso {X : SSet.{u}} [X.Quasicategory]
    {v w : (towerCategory X) _⦋0⦌}
    (α : SSet.HomotopyCategory.mk v ≅ SSet.HomotopyCategory.mk w) :
    IsPostnikovTower (towerVertexDiagram v) ↔ IsPostnikovTower (towerVertexDiagram w) := by
  rw [towerVertexDiagram_eq_functorVertex v, towerVertexDiagram_eq_functorVertex w]
  exact forall_congr' fun n ↦
    isLocalizationMorphism_iff_of_functorIso
      (isClosedUnderIsomorphisms_truncatedObjectProperty (n : ℤ)) α (postnikovTopToNatEdge.{u} n)

/-- Being a Postnikov pretower is invariant under isomorphism in `h(Fun(N(ℤ_{≥ 0})^op, X))`. -/
theorem isPostnikovPretower_iff_of_iso {X : SSet.{u}} [X.Quasicategory]
    {v w : (pretowerCategory X) _⦋0⦌}
    (α : SSet.HomotopyCategory.mk v ≅ SSet.HomotopyCategory.mk w) :
    IsPostnikovPretower (pretowerVertexDiagram v) ↔
      IsPostnikovPretower (pretowerVertexDiagram w) := by
  rw [pretowerVertexDiagram_eq_functorVertex v, pretowerVertexDiagram_eq_functorVertex w]
  exact forall_congr' fun n ↦
    isLocalizationMorphism_iff_of_functorIso
      (isClosedUnderIsomorphisms_truncatedObjectProperty (n : ℤ)) α (pretowerSuccEdge.{u} n)

/-- `postnikovTowerProperty X` is closed under isomorphisms in `h(towerCategory X)`. -/
theorem isClosedUnderIsomorphisms_postnikovTowerProperty (X : SSet.{u}) [X.Quasicategory] :
    (postnikovTowerProperty X).IsClosedUnderIsomorphisms where
  of_iso {v w} α hv := by
    induction v using SSet.HomotopyCategory.rec with
    | mk v =>
      induction w using SSet.HomotopyCategory.rec with
      | mk w =>
        exact (isPostnikovTower_iff_of_iso α).1 hv

/-- `postnikovPretowerProperty X` is closed under isomorphisms in `h(pretowerCategory X)`. -/
theorem isClosedUnderIsomorphisms_postnikovPretowerProperty (X : SSet.{u}) [X.Quasicategory] :
    (postnikovPretowerProperty X).IsClosedUnderIsomorphisms where
  of_iso {v w} α hv := by
    induction v using SSet.HomotopyCategory.rec with
    | mk v =>
      induction w using SSet.HomotopyCategory.rec with
      | mk w =>
        exact (isPostnikovPretower_iff_of_iso α).1 hv

set_option backward.isDefEq.respectTransparency false in
/-- Categorical equivalences between quasicategories preserve and reflect `τ≤k`-localization
morphisms. -/
theorem isLocalizationMorphism_truncated_comp_iff_of_categoricalEquivalence {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f)
    {k : ℤ} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocalizationMorphism (truncatedObjectProperty k Y) (e ≫ f) ↔
      IsLocalizationMorphism (truncatedObjectProperty k X) e := by
  have hfc : SimplicialMap.IsCategoricalEquivalence f := .of_categoricalEquivalences f hf
  have hff : SimplicialMap.IsFullyFaithful f :=
    ((SimplicialMap.isGeometricEquivalence_iff f).1 hfc).1
  have hES : (SSet.mapHomotopyCategory f).EssSurj :=
    (hfc.isEquivalence_mapHomotopyCategory).essSurj
  rw [isLocalizationMorphism_iff, isLocalizationMorphism_iff]
  have hTarget : IsTruncatedObject k ((e ≫ f).app (op ⦋0⦌) (iv 1)) ↔
      IsTruncatedObject k (e.app (op ⦋0⦌) (iv 1)) :=
    isTruncatedObject_iff_of_categoricalEquivalence hf (e.app (op ⦋0⦌) (iv 1))
  have hWhisk (z : X _⦋0⦌) :
      IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (e ≫ f)))
        (ForgetEnrichment.of H (vtx Y (f.app (op ⦋0⦌) z)))) ↔
      IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge e))
        (ForgetEnrichment.of H (vtx X z))) := by
    have hnat := hMap_pre f (a := e.app (op ⦋0⦌) (iv 0)) (b := e.app (op ⦋0⦌) (iv 1)) (c := z)
      (x := (e ≫ f).app (op ⦋0⦌) (iv 0)) (y := (e ≫ f).app (op ⦋0⦌) (iv 1))
      (z := f.app (op ⦋0⦌) z) rfl rfl rfl (SimplicialMap.homotopyEnrichmentEdge e)
    have hedge : SimplicialMap.homotopyEnrichmentEdge e ≫
        hMap f (a := e.app (op ⦋0⦌) (iv 0)) (b := e.app (op ⦋0⦌) (iv 1))
          (x := (e ≫ f).app (op ⦋0⦌) (iv 0)) (y := (e ≫ f).app (op ⦋0⦌) (iv 1)) rfl rfl =
        SimplicialMap.homotopyEnrichmentEdge (e ≫ f) :=
      hEdgePoint_comp e f (e ≫ f) rfl rfl rfl rfl rfl rfl rfl
    rw [hedge] at hnat
    have hi1 : IsIso (hMap f (a := e.app (op ⦋0⦌) (iv 0)) (b := z)
        (x := (e ≫ f).app (op ⦋0⦌) (iv 0)) (y := f.app (op ⦋0⦌) z) rfl rfl) :=
      isIso_hMap_of_fullyFaithful f hff _ z
    have hi2 : IsIso (hMap f (a := e.app (op ⦋0⦌) (iv 1)) (b := z)
        (x := (e ≫ f).app (op ⦋0⦌) (iv 1)) (y := f.app (op ⦋0⦌) z) rfl rfl) :=
      isIso_hMap_of_fullyFaithful f hff _ z
    constructor
    · intro h
      have hcomp : IsIso (preWhisker (b := z) (SimplicialMap.homotopyEnrichmentEdge e) ≫
          hMap f (a := e.app (op ⦋0⦌) (iv 0)) (b := z)
            (x := (e ≫ f).app (op ⦋0⦌) (iv 0)) (y := f.app (op ⦋0⦌) z) rfl rfl) := by
        rw [hnat]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ hi2 h
      exact @IsIso.of_isIso_comp_right _ _ _ _ _
        (preWhisker (b := z) (SimplicialMap.homotopyEnrichmentEdge e))
        (hMap f (a := e.app (op ⦋0⦌) (iv 0)) (b := z)
          (x := (e ≫ f).app (op ⦋0⦌) (iv 0)) (y := f.app (op ⦋0⦌) z) rfl rfl)
        hi1 hcomp
    · intro h
      have hcomp : IsIso (hMap f (a := e.app (op ⦋0⦌) (iv 1)) (b := z)
            (x := (e ≫ f).app (op ⦋0⦌) (iv 1)) (y := f.app (op ⦋0⦌) z) rfl rfl ≫
          preWhisker (b := f.app (op ⦋0⦌) z) (SimplicialMap.homotopyEnrichmentEdge (e ≫ f))) := by
        rw [← hnat]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ h hi1
      exact @IsIso.of_isIso_comp_left _ _ _ _ _
        (hMap f (a := e.app (op ⦋0⦌) (iv 1)) (b := z)
          (x := (e ≫ f).app (op ⦋0⦌) (iv 1)) (y := f.app (op ⦋0⦌) z) rfl rfl) _ hi2 hcomp
  refine ⟨fun ⟨ht, hw⟩ ↦ ⟨hTarget.1 ht, fun z hz ↦ (hWhisk z).1 (hw (f.app (op ⦋0⦌) z)
      ((isTruncatedObject_iff_of_categoricalEquivalence hf z).2 hz))⟩,
    fun ⟨ht, hw⟩ ↦ ⟨hTarget.2 ht, fun w hwT ↦ ?_⟩⟩
  obtain ⟨a, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage (SSet.mapHomotopyCategory f)
    (SSet.HomotopyCategory.mk w)
  induction a using SSet.HomotopyCategory.rec with
  | mk z =>
    change SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) z) ≅ SSet.HomotopyCategory.mk w at iso
    have hzT : IsTruncatedObject k z :=
      (isTruncatedObject_iff_of_categoricalEquivalence hf z).1
        ((isTruncatedObject_iff_of_iso iso k).2 hwT)
    have _ : IsIso (eHomWhiskerRight H
        (ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge (e ≫ f)))
        (eVertex Y (f.app (op ⦋0⦌) z))) := (hWhisk z).2 (hw z hzT)
    exact isIso_preHom_of_targetIso _ (enrichedVertexIso iso)

/-- Categorical equivalences between quasicategories preserve and reflect Postnikov towers. -/
theorem isPostnikovTower_comp_iff_of_categoricalEquivalence {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f)
    (F : Tower X) :
    IsPostnikovTower (F ≫ f) ↔ IsPostnikovTower F :=
  forall_congr' fun n ↦ by
    rw [← Category.assoc]
    exact isLocalizationMorphism_truncated_comp_iff_of_categoricalEquivalence hf
      (postnikovTopToNatEdge.{u} n ≫ F)

/-- Categorical equivalences between quasicategories preserve and reflect Postnikov pretowers. -/
theorem isPostnikovPretower_comp_iff_of_categoricalEquivalence {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f)
    (F : Pretower X) :
    IsPostnikovPretower (F ≫ f) ↔ IsPostnikovPretower F :=
  forall_congr' fun n ↦ by
    rw [← Category.assoc]
    exact isLocalizationMorphism_truncated_comp_iff_of_categoricalEquivalence hf
      (pretowerSuccEdge.{u} n ≫ F)

private theorem towerVertexDiagram_ihom_map {X Y : SSet.{u}} (f : X ⟶ Y)
    (v : (towerCategory X) _⦋0⦌) :
    towerVertexDiagram (((ihom towerIndex.{u}).map f).app (op ⦋0⦌) v) =
      towerVertexDiagram v ≫ f := by
  unfold towerVertexDiagram
  have hv : SSet.yonedaEquiv.symm (((ihom towerIndex.{u}).map f).app (op ⦋0⦌) v) =
      SSet.yonedaEquiv.symm v ≫ (ihom towerIndex.{u}).map f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hv, uncurry_natural_right, Category.assoc]

private theorem pretowerVertexDiagram_ihom_map {X Y : SSet.{u}} (f : X ⟶ Y)
    (v : (pretowerCategory X) _⦋0⦌) :
    pretowerVertexDiagram (((ihom pretowerIndex.{u}).map f).app (op ⦋0⦌) v) =
      pretowerVertexDiagram v ≫ f := by
  unfold pretowerVertexDiagram
  have hv : SSet.yonedaEquiv.symm (((ihom pretowerIndex.{u}).map f).app (op ⦋0⦌) v) =
      SSet.yonedaEquiv.symm v ≫ (ihom pretowerIndex.{u}).map f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hv, uncurry_natural_right, Category.assoc]

/-- The functor `Post+(X) ⟶ Post+(Y)` induced by a categorical equivalence `f : X ⟶ Y`. -/
@[expose]
def postnikovTowersMap {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    (postnikovTowers X : SSet.{u}) ⟶ (postnikovTowers Y : SSet.{u}) :=
  Subcomplex.lift ((postnikovTowers X).ι ≫ (ihom towerIndex.{u}).map f) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change IsPostnikovTower (towerVertexDiagram (((ihom towerIndex.{u}).map f).app (op ⦋0⦌) v.val))
    rw [towerVertexDiagram_ihom_map]
    exact (isPostnikovTower_comp_iff_of_categoricalEquivalence hf _).2
      ((mem_fullSubcategory_obj_zero (postnikovTowerProperty X) v.val).1 v.property))

@[reassoc (attr := simp)]
theorem postnikovTowersMap_ι {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    postnikovTowersMap hf ≫ (postnikovTowers Y).ι =
      (postnikovTowers X).ι ≫ (ihom towerIndex.{u}).map f :=
  Subcomplex.lift_ι _ _

/-- The functor `Post(X) ⟶ Post(Y)` induced by a categorical equivalence `f : X ⟶ Y`. -/
@[expose]
def postnikovPretowersMap {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    (postnikovPretowers X : SSet.{u}) ⟶ (postnikovPretowers Y : SSet.{u}) :=
  Subcomplex.lift ((postnikovPretowers X).ι ≫ (ihom pretowerIndex.{u}).map f) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change IsPostnikovPretower
      (pretowerVertexDiagram (((ihom pretowerIndex.{u}).map f).app (op ⦋0⦌) v.val))
    rw [pretowerVertexDiagram_ihom_map]
    exact (isPostnikovPretower_comp_iff_of_categoricalEquivalence hf _).2
      ((mem_fullSubcategory_obj_zero (postnikovPretowerProperty X) v.val).1 v.property))

@[reassoc (attr := simp)]
theorem postnikovPretowersMap_ι {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    postnikovPretowersMap hf ≫ (postnikovPretowers Y).ι =
      (postnikovPretowers X).ι ≫ (ihom pretowerIndex.{u}).map f :=
  Subcomplex.lift_ι _ _

/-- Naturality of the forgetful functor `φ : Post+(-) ⟶ Post(-)` with respect to categorical
equivalences. -/
@[reassoc]
theorem postnikovTowerForget_naturality_of_categoricalEquivalence {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    postnikovTowersMap hf ≫ postnikovTowerForget Y =
      postnikovTowerForget X ≫ postnikovPretowersMap hf := by
  apply (cancel_mono (postnikovPretowers Y).ι).1
  rw [Category.assoc, postnikovTowerForget_ι, postnikovTowersMap_ι_assoc, Category.assoc,
    postnikovPretowersMap_ι, postnikovTowerForget_ι_assoc, towerRestriction_naturality]

/-- A categorical equivalence `g : A ⟶ B` between quasicategories restricts to a categorical
equivalence between full subcategories `A_P ⟶ B_Q` whenever `Q` is isomorphism-closed and
`g` pulls `Q` back to `P`. -/
private theorem categoricalEquivalences_fullSubcategoryLift {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory]
    {P : ObjectProperty A.HomotopyCategory} {Q : ObjectProperty B.HomotopyCategory}
    (hQ : Q.IsClosedUnderIsomorphisms)
    {g : A ⟶ B} (hg : SSet.categoricalEquivalences g)
    (hPQ : ∀ a : A _⦋0⦌, Q (SSet.HomotopyCategory.mk (g.app (op ⦋0⦌) a)) ↔
      P (SSet.HomotopyCategory.mk a))
    (g' : (fullSubcategory A P : SSet.{u}) ⟶ (fullSubcategory B Q : SSet.{u}))
    (hcomm : g' ≫ (fullSubcategory B Q).ι = (fullSubcategory A P).ι ≫ g) :
    SSet.categoricalEquivalences g' := by
  obtain ⟨hEss, hMap⟩ :=
    (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse g).1 hg
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse g').2
  refine ⟨⟨fun y ↦ ?_⟩, fun x y ↦ ?_⟩
  · induction y using SSet.HomotopyCategory.rec with
    | mk y =>
      have hyQ : Q (SSet.HomotopyCategory.mk y.val) :=
        (mem_fullSubcategory_obj_zero Q y.val).1 y.property
      obtain ⟨a, ⟨iso⟩⟩ := hEss.mem_essImage (SSet.HomotopyCategory.mk y.val)
      induction a using SSet.HomotopyCategory.rec with
      | mk a =>
        have haP : P (SSet.HomotopyCategory.mk a) :=
          (hPQ a).1 (hQ.of_iso iso.symm hyQ)
        let x : (fullSubcategory A P : SSet.{u}) _⦋0⦌ :=
          ⟨a, (mem_fullSubcategory_obj_zero P a).2 haP⟩
        have hgx : (g'.app (op ⦋0⦌) x).val = g.app (op ⦋0⦌) a := by
          have := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋0⦌)) x
          exact this
        obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι Q).ordinary
        have iso' : (SSet.mapHomotopyCategory (fullSubcategory B Q).ι).obj
              ((SSet.mapHomotopyCategory g').obj (SSet.HomotopyCategory.mk x)) ≅
            (SSet.mapHomotopyCategory (fullSubcategory B Q).ι).obj
              (SSet.HomotopyCategory.mk y) :=
          eqToIso (congrArg SSet.HomotopyCategory.mk hgx) ≪≫ iso
        exact ⟨SSet.HomotopyCategory.mk x, ⟨ff.preimageIso iso'⟩⟩
  · have hxComm : ((fullSubcategory B Q).ι.app (op ⦋0⦌)) (g'.app (op ⦋0⦌) x) =
        g.app (op ⦋0⦌) (((fullSubcategory A P).ι.app (op ⦋0⦌)) x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋0⦌)) x
    have hyComm : ((fullSubcategory B Q).ι.app (op ⦋0⦌)) (g'.app (op ⦋0⦌) y) =
        g.app (op ⦋0⦌) (((fullSubcategory A P).ι.app (op ⦋0⦌)) y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋0⦌)) y
    have hcomp :
        LeanFormalizations.Quasicategories.rightMappingSpaceMap g' x y ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory B Q).ι
            (g'.app (op ⦋0⦌) x) (g'.app (op ⦋0⦌) y) =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory A P).ι x y ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap g
            (((fullSubcategory A P).ι.app (op ⦋0⦌)) x) (((fullSubcategory A P).ι.app (op ⦋0⦌)) y) ≫
          eqToHom (by rw [hxComm, hyComm]) := by
      have hL : LeanFormalizations.Quasicategories.rightMappingSpaceMap (g' ≫ (fullSubcategory B Q).ι) x y =
          LeanFormalizations.Quasicategories.rightMappingSpaceMap g' x y ≫
            LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory B Q).ι
              (g'.app (op ⦋0⦌) x) (g'.app (op ⦋0⦌) y) :=
        LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp g' (fullSubcategory B Q).ι x y
      have hR : LeanFormalizations.Quasicategories.rightMappingSpaceMap ((fullSubcategory A P).ι ≫ g) x y =
          LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory A P).ι x y ≫
            LeanFormalizations.Quasicategories.rightMappingSpaceMap g
              (((fullSubcategory A P).ι.app (op ⦋0⦌)) x) (((fullSubcategory A P).ι.app (op ⦋0⦌)) y) :=
        LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp (fullSubcategory A P).ι g x y
      rw [← hL, ← Category.assoc, ← hR]
      have hsub : ∀ (h₁ h₂ : (fullSubcategory A P : SSet.{u}) ⟶ B) (heq : h₁ = h₂),
          LeanFormalizations.Quasicategories.rightMappingSpaceMap h₁ x y =
            LeanFormalizations.Quasicategories.rightMappingSpaceMap h₂ x y ≫
              eqToHom (by rw [heq]) := by
        rintro h₁ _ rfl; simp
      exact hsub (g' ≫ (fullSubcategory B Q).ι) ((fullSubcategory A P).ι ≫ g) hcomm
    let _ := isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
    let _ := isIso_rightMappingSpaceMap_fullSubcategory_ι Q (g'.app (op ⦋0⦌) x) (g'.app (op ⦋0⦌) y)
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (g'.app (op ⦋0⦌) x) (g'.app (op ⦋0⦌) y)
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (((fullSubcategory A P).ι.app (op ⦋0⦌)) x) (((fullSubcategory A P).ι.app (op ⦋0⦌)) y)
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (g.app (op ⦋0⦌) (((fullSubcategory A P).ι.app (op ⦋0⦌)) x))
      (g.app (op ⦋0⦌) (((fullSubcategory A P).ι.app (op ⦋0⦌)) y))
    let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (((fullSubcategory B Q).ι.app (op ⦋0⦌)) (g'.app (op ⦋0⦌) x))
      (((fullSubcategory B Q).ι.app (op ⦋0⦌)) (g'.app (op ⦋0⦌) y))
    rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan]
    have hRHS : SSet.categoricalEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory A P).ι x y ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap g
            (((fullSubcategory A P).ι.app (op ⦋0⦌)) x) (((fullSubcategory A P).ι.app (op ⦋0⦌)) y) ≫
          eqToHom (by rw [← hxComm, ← hyComm])) :=
      SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.comp_mem _ _
          ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
            (hMap (((fullSubcategory A P).ι.app (op ⦋0⦌)) x)
              (((fullSubcategory A P).ι.app (op ⦋0⦌)) y)))
          (SSet.categoricalEquivalences.of_isIso _))
    rw [← hcomp] at hRHS
    exact (SSet.categoricalEquivalences.cancel_right_of_respectsIso _ _).1 hRHS

/-- A categorical equivalence `f : X ⟶ Y` induces a categorical equivalence
`Post+(X) ⟶ Post+(Y)`. -/
theorem categoricalEquivalences_postnikovTowersMap {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    SSet.categoricalEquivalences (postnikovTowersMap hf) :=
  categoricalEquivalences_fullSubcategoryLift
    (isClosedUnderIsomorphisms_postnikovTowerProperty Y)
    (hf.ihom_map towerIndex.{u})
    (fun v ↦ by
      change IsPostnikovTower
          (towerVertexDiagram (((ihom towerIndex.{u}).map f).app (op ⦋0⦌) v)) ↔
        IsPostnikovTower (towerVertexDiagram v)
      rw [towerVertexDiagram_ihom_map]
      exact isPostnikovTower_comp_iff_of_categoricalEquivalence hf _)
    (postnikovTowersMap hf)
    (postnikovTowersMap_ι hf)

/-- A categorical equivalence `f : X ⟶ Y` induces a categorical equivalence
`Post(X) ⟶ Post(Y)`. -/
theorem categoricalEquivalences_postnikovPretowersMap {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    SSet.categoricalEquivalences (postnikovPretowersMap hf) :=
  categoricalEquivalences_fullSubcategoryLift
    (isClosedUnderIsomorphisms_postnikovPretowerProperty Y)
    (hf.ihom_map pretowerIndex.{u})
    (fun v ↦ by
      change IsPostnikovPretower
          (pretowerVertexDiagram (((ihom pretowerIndex.{u}).map f).app (op ⦋0⦌) v)) ↔
        IsPostnikovPretower (pretowerVertexDiagram v)
      rw [pretowerVertexDiagram_ihom_map]
      exact isPostnikovPretower_comp_iff_of_categoricalEquivalence hf _)
    (postnikovPretowersMap hf)
    (postnikovPretowersMap_ι hf)

/-- Convergence of Postnikov towers is invariant under categorical equivalence of ∞-categories. -/
theorem hasConvergentPostnikovTowers_iff_of_categoricalEquivalence {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    HasConvergentPostnikovTowers X ↔ HasConvergentPostnikovTowers Y := by
  unfold HasConvergentPostnikovTowers
  have hsq := postnikovTowerForget_naturality_of_categoricalEquivalence hf
  have h1 := categoricalEquivalences_postnikovTowersMap hf
  have h2 := categoricalEquivalences_postnikovPretowersMap hf
  constructor
  · intro hX
    have hcomp : SSet.categoricalEquivalences (postnikovTowersMap hf ≫ postnikovTowerForget Y) := by
      rw [hsq]
      exact SSet.categoricalEquivalences.comp_mem _ _ hX h2
    exact SSet.categoricalEquivalences.of_precomp (postnikovTowersMap hf) (postnikovTowerForget Y)
      h1 hcomp
  · intro hY
    have hcomp : SSet.categoricalEquivalences (postnikovTowerForget X ≫ postnikovPretowersMap hf) := by
      rw [← hsq]
      exact SSet.categoricalEquivalences.comp_mem _ _ h1 hY
    exact SSet.categoricalEquivalences.of_postcomp (postnikovTowerForget X)
      (postnikovPretowersMap hf) h2 hcomp

/-- Postnikov towers converge in the terminal ∞-category `Δ[0]`. -/
theorem hasConvergentPostnikovTowers_point :
    HasConvergentPostnikovTowers (Δ[0] : SSet.{u}) := by
  unfold HasConvergentPostnikovTowers
  have hPtDisc : IsDiscreteObject (iv 0 : (Δ[0] : SSet.{u}) _⦋0⦌) :=
    isTruncatedObject_iff_exists_boundary_extension.2
      fun _ _ f _ ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hIso : IsIso (postnikovTowerForget (Δ[0] : SSet.{u})) := by
    have hTermT : IsTerminal (postnikovTowers (Δ[0] : SSet.{u}) : SSet.{u}) :=
      IsTerminal.ofUniqueHom
        (fun A ↦ Subcomplex.lift (curry (stdSimplex.isTerminalObj₀.from _)) (by
          apply range_le_fullSubcategory_of_vertices
          intro a
          have hEq : towerVertexDiagram ((curry (stdSimplex.isTerminalObj₀.from _)).app (op ⦋0⦌) a) =
              SSet.const (iv 0) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          change IsPostnikovTower
            (towerVertexDiagram ((curry (stdSimplex.isTerminalObj₀.from _)).app (op ⦋0⦌) a))
          rw [hEq, isPostnikovTower_const_iff]
          exact hPtDisc))
        (fun A m ↦ by
          apply (cancel_mono (postnikovTowers (Δ[0] : SSet.{u})).ι).1
          apply ((ihom.adjunction towerIndex.{u}).homEquiv A (Δ[0] : SSet.{u})).symm.injective
          exact stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hTermP : IsTerminal (postnikovPretowers (Δ[0] : SSet.{u}) : SSet.{u}) :=
      IsTerminal.ofUniqueHom
        (fun A ↦ Subcomplex.lift (curry (stdSimplex.isTerminalObj₀.from _)) (by
          apply range_le_fullSubcategory_of_vertices
          intro a
          have hEq : pretowerVertexDiagram ((curry (stdSimplex.isTerminalObj₀.from _)).app (op ⦋0⦌) a) =
              SSet.const (iv 0) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          change IsPostnikovPretower
            (pretowerVertexDiagram ((curry (stdSimplex.isTerminalObj₀.from _)).app (op ⦋0⦌) a))
          rw [hEq, isPostnikovPretower_const_iff]
          exact hPtDisc))
        (fun A m ↦ by
          apply (cancel_mono (postnikovPretowers (Δ[0] : SSet.{u})).ι).1
          apply ((ihom.adjunction pretowerIndex.{u}).homEquiv A (Δ[0] : SSet.{u})).symm.injective
          exact stdSimplex.isTerminalObj₀.hom_ext _ _)
    have heq : postnikovTowerForget (Δ[0] : SSet.{u}) = (hTermT.uniqueUpToIso hTermP).hom :=
      hTermP.hom_ext _ _
    rw [heq]
    infer_instance
  exact SSet.categoricalEquivalences.of_isIso _

end

end HigherToposTheory.PostnikovTowers
