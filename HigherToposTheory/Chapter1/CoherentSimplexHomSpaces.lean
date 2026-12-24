module

public import HigherToposTheory.Chapter1.OrdinalThickeningEquivalence
public import HigherToposTheory.Chapter1.CoherentPosetHom
public import HigherToposTheory.Chapter1.DiagramModelStructures
public import HigherToposTheory.Chapter1.ReedySieveColimitComparison
public import HigherToposTheory.Chapter1.ReedySimplexCategory
public import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerLatching
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Data.Fintype.Card
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import Mathlib.AlgebraicTopology.ModelCategory.Transport

/-!
# Explicit mapping spaces of `ℭ[Δⁿ]` and weak-equivalence comparison with `[n]`

Formalization of [HTT Remark 1.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=39)
(April 9, 2017, printed p. 21, PDF p. 39) for the homotopy coherent standard simplex `ℭ[Δⁿ]`
(both as the ordinal thickening `cosimplicialThickening.obj ⦋n⦌` and as the native Book
realization `coherentRealization.obj Δ[n]`).

## Main results

1. **Objects and explicit mapping spaces** (`objEquiv`, `realizedObjEquiv`, `SubsetPoset`,
   `homIsoNerveSubsetPoset`, `realizedHomIsoNerveSubsetPoset`):
   The objects of `ℭ[Δⁿ]` identify with `Fin (n + 1)`, and for each `i, j : Fin (n + 1)` the
   mapping simplicial set `Map_{ℭ[Δⁿ]}(i, j)` is isomorphic to `N(P_{i, j})`, the nerve of the
   poset `P_{i, j}` of subsets `S ⊆ {i, ..., j}` containing both `i` and `j`.
2. **Three regimes of `Map_{ℭ[Δⁿ]}(i, j)`**:
   - Empty (`IsInitial`, `IsEmpty`) when `j < i` (`hom_isInitial_of_lt`, `isEmpty_hom_of_lt`).
   - Singleton / terminal (`≅ Δ[0]`) when `i = j` (`hom_isTerminal_self`, `homIsoPoint_self`).
   - Isomorphic to the `(j - i - 1)`-cube `∏_{t : Fin (j - i - 1)} Δ[1]` when `i < j`
     (`subsetPosetOrderIsoCube`, `card_subsetPoset_of_lt`, `homIsoCube`, `realizedHomIsoCube`).
3. **Composition as union and endpoint generators `p_{ij}`**:
   Composition in `ℭ[Δⁿ]` corresponds under `homIsoNerveSubsetPoset` to the nerve of the union
   map `P_{i, j} × P_{j, k} → P_{i, k}`, `(S, T) ↦ S ∪ T` (`eComp_comp_homIsoNerveSubsetPoset`,
   `realizedComp_comp_homIsoNerveSubsetPoset`). The direct endpoint vertices `p_{ij} = {i, j}`
   satisfy `p_{jk} ∘ p_{ij} = p_{ik} ↔ i = j ∨ j = k` (`endpointVertex_comp_eq_iff`), every
   vertex of `Map_{ℭ[Δⁿ]}(i, j)` is a unique strictly increasing composite of endpoint vertices
   (`homVertex_eq_iteratedEndpointComposite_existsUnique`), and for `i < j < k` the inclusion
   `{i, k} ⊆ {i, j, k}` defines a non-degenerate `1`-simplex (`nonDegenerateEdge_of_lt_lt`).
4. **Canonical comparison functor `ℭ[Δⁿ] ⟶ [n]`**:
   The unique object-preserving simplicial functor `comparisonFunctor n : ℭ[Δⁿ] ⟶ [n]`
   induces a weak homotopy equivalence on every mapping simplicial set
   (`comparisonFunctor_map_weakEquivalence`, using weak contractibility of `N(P_{i, j})` for
   `i ≤ j` via both the minimum `{i, j}` and the maximum `[i, j]`, and emptiness for `j < i`)
   and is an equivalence of simplicial categories (`comparisonFunctor_isGeometricEquivalence`,
   `comparisonFunctor_bergnerWeakEquivalence`, and the corresponding statements for
   `coherentRealization.obj Δ[n]`).
5. **Cosimplicial cofibrant replacement `ℭ[Δ^•] ⟶ [•]`**:
   The natural object-preserving augmentation `cosimplicialAugmentation : ℭ[Δ^•] ⟶ [•]`
   exhibits `cosimplicialThickening` as a cofibrant replacement of `cosimplicialOrdinal` in the
   Bergner-injective model structure on `SimplexCategory ⥤ SmallSimplicialCategory.{u}`
   (`exists_cosimplicialModelCategory_cofibrantReplacement`), and moreover satisfies the Reedy
   cofibrancy condition at every degree `n` with latching map isomorphic to
   `coherentRealization.map (SSet.boundary n).ι` (`cosimplicialThickening_latchingMapIso`,
   `cosimplicialThickening_reedyCofibrantReplacement`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
open Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.CoherentSimplexHomSpaces

noncomputable section

/-! ## 1. Objects of `ℭ[Δⁿ]` -/

/-- The object of `ℭ[Δⁿ] = cosimplicialThickening.obj ⦋n⦌` indexed by `i : Fin (n + 1)`. -/
abbrev vertex {n : ℕ} (i : Fin (n + 1)) : SimplicialThickening (ULift.{u} (Fin (n + 1))) :=
  SimplicialThickening.mk (ULift.up.{u} i)

/-- Identification of the objects of `ℭ[Δⁿ]` with `Fin (n + 1)`. -/
def objEquiv (n : ℕ) : cosimplicialThickening.{u}.obj ⦋n⦌ ≃ Fin (n + 1) where
  toFun x := x.as.down
  invFun i := vertex i
  left_inv x := by cases x with | mk a => cases a; rfl
  right_inv _ := rfl

@[simp]
theorem objEquiv_vertex {n : ℕ} (i : Fin (n + 1)) : objEquiv.{u} n (vertex i) = i :=
  rfl

@[simp]
theorem objEquiv_symm {n : ℕ} (i : Fin (n + 1)) : (objEquiv.{u} n).symm i = vertex i :=
  rfl

/-- The object of the native coherent realization `coherentRealization.obj Δ[n]` indexed by
`i : Fin (n + 1)`. -/
def realizedVertex {n : ℕ} (i : Fin (n + 1)) : coherentRealization.{u}.obj (Δ[n] : SSet.{u}) :=
  (coherentRealizationStdSimplexIso.{u}.inv.app ⦋n⦌).obj (vertex i)

/-- Identification of the objects of `coherentRealization.obj Δ[n]` with `Fin (n + 1)`. -/
def realizedObjEquiv (n : ℕ) : coherentRealization.{u}.obj (Δ[n] : SSet.{u}) ≃ Fin (n + 1) where
  toFun x := objEquiv n ((coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj x)
  invFun i := realizedVertex i
  left_inv x := by
    have h := congrArg
      (fun G : coherentRealization.{u}.obj (Δ[n] : SSet.{u}) ⟶
        coherentRealization.{u}.obj (Δ[n] : SSet.{u}) ↦ G.obj x)
      (coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).hom_inv_id
    exact h
  right_inv i := by
    have h := congrArg
      (fun G : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ cosimplicialThickening.{u}.obj ⦋n⦌ ↦
        G.obj (vertex i))
      (coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).inv_hom_id
    exact congrArg (objEquiv n) h

@[simp]
theorem realizedObjEquiv_realizedVertex {n : ℕ} (i : Fin (n + 1)) :
    realizedObjEquiv.{u} n (realizedVertex i) = i :=
  (realizedObjEquiv.{u} n).apply_symm_apply i

set_option backward.isDefEq.respectTransparency false in
/-- Under `coherentRealizationObjectsIso`, `realizedVertex i` corresponds to the vertex `i` of
`Δ[n]`. -/
theorem realizedVertex_label {n : ℕ} (i : Fin (n + 1)) :
    coherentRealizationObjectsIso.{u}.hom.app (Δ[n] : SSet.{u}) (realizedVertex i) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) := by
  rw [coherentRealizationObjectsIso_stdSimplex]
  have hi := congrArg
    (fun G : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ cosimplicialThickening.{u}.obj ⦋n⦌ ↦
      G.obj (vertex i))
    (coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).inv_hom_id
  change (coherentRealizationStdSimplexIso.{u}.hom.app ⦋n⦌).obj (realizedVertex i) = vertex i at hi
  rw [hi]

/-! ## 2. The interval-subset poset `P_{i, j}` and explicit mapping space isomorphism -/

/-- The poset `P_{i, j}` of subsets `S ⊆ {i, ..., j}` containing both `i` and `j`, ordered by
inclusion (HTT Definition 1.1.5.1 / Remark 1.1.5.2). -/
@[ext]
structure SubsetPoset {n : ℕ} (i j : Fin (n + 1)) where
  /-- The underlying subset of `Fin (n + 1)`. -/
  carrier : Set (Fin (n + 1))
  mem_left : i ∈ carrier
  mem_right : j ∈ carrier
  left_le : ∀ k ∈ carrier, i ≤ k
  le_right : ∀ k ∈ carrier, k ≤ j

namespace SubsetPoset

variable {n : ℕ} {i j : Fin (n + 1)}

/-- Any element of `P_{i, j}` witnesses `i ≤ j`. -/
theorem le (S : SubsetPoset i j) : i ≤ j :=
  S.left_le j S.mem_right

instance : PartialOrder (SubsetPoset i j) where
  le S T := S.carrier ⊆ T.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := SubsetPoset.ext (Set.Subset.antisymm h₁ h₂)

theorem le_iff (S T : SubsetPoset i j) : S ≤ T ↔ S.carrier ⊆ T.carrier :=
  Iff.rfl

/-- `SubsetPoset i j` embeds injectively into `Finset (Fin (n + 1))`, hence is finite. -/
noncomputable instance : Fintype (SubsetPoset i j) := by
  classical
  exact Fintype.ofInjective (fun S : SubsetPoset i j ↦ S.carrier.toFinset) fun S T h ↦ by
    apply SubsetPoset.ext
    ext x
    have hx := Finset.ext_iff.mp h x
    simpa only [Set.mem_toFinset] using hx

end SubsetPoset

/-- The minimum element `{i, j} ∈ P_{i, j}` when `i ≤ j`. -/
def minSubset {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) : SubsetPoset i j where
  carrier := {i, j}
  mem_left := by simp
  mem_right := by simp
  left_le k hk := by
    rcases Set.mem_insert_iff.mp hk with rfl | hj
    · exact le_rfl
    · exact (Set.mem_singleton_iff.mp hj) ▸ h
  le_right k hk := by
    rcases Set.mem_insert_iff.mp hk with rfl | hj
    · exact h
    · exact (Set.mem_singleton_iff.mp hj) ▸ le_rfl

/-- `{i, j}` is the minimum element of `P_{i, j}`. -/
theorem minSubset_isBot {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    IsBot (minSubset h) := by
  intro S k hk
  rcases Set.mem_insert_iff.mp hk with rfl | hk
  · exact S.mem_left
  · exact (Set.mem_singleton_iff.mp hk) ▸ S.mem_right

/-- The maximum element `[i, j] = {k | i ≤ k ≤ j} ∈ P_{i, j}` when `i ≤ j`. -/
def maxSubset {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) : SubsetPoset i j where
  carrier := Set.Icc i j
  mem_left := ⟨le_rfl, h⟩
  mem_right := ⟨h, le_rfl⟩
  left_le _ hk := hk.1
  le_right _ hk := hk.2

/-- `[i, j]` is the maximum element of `P_{i, j}`. -/
theorem maxSubset_isTop {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    IsTop (maxSubset h) := by
  intro S k hk
  exact ⟨S.left_le k hk, S.le_right k hk⟩

/-- Explicit bijection between `SimplicialThickening.Path (ULift.up i) (ULift.up j)` and
`SubsetPoset i j`. -/
def pathEquivSubsetPoset {n : ℕ} (i j : Fin (n + 1)) :
    SimplicialThickening.Path (ULift.up.{u} i) (ULift.up.{u} j) ≃ SubsetPoset i j where
  toFun p :=
    { carrier := Set.ofPred fun k : Fin (n + 1) ↦ ULift.up.{u} k ∈ p.I
      mem_left := p.left
      mem_right := p.right
      left_le k hk := p.left_le (ULift.up k) hk
      le_right k hk := p.le_right (ULift.up k) hk }
  invFun S :=
    { I := Set.ofPred fun x : ULift.{u} (Fin (n + 1)) ↦ x.down ∈ S.carrier
      left := S.mem_left
      right := S.mem_right
      left_le x hx := S.left_le x.down hx
      le_right x hx := S.le_right x.down hx }
  left_inv p := by
    apply SimplicialThickening.Path.ext
    ext ⟨k⟩
    rfl
  right_inv S := by
    apply SubsetPoset.ext
    ext k
    rfl

/-- Functor from the thickening hom-category `vertex i ⟶ vertex j` to `ULift (SubsetPoset i j)`. -/
def pathToSubsetPosetFunctor {n : ℕ} (i j : Fin (n + 1)) :
    (vertex.{u} i ⟶ vertex.{u} j) ⥤ ULift.{u} (SubsetPoset i j) where
  obj p := ULift.up (pathEquivSubsetPoset i j p)
  map {p q} f := homOfLE (show pathEquivSubsetPoset i j p ≤ pathEquivSubsetPoset i j q from
    fun k hk ↦ f.1.1.1 hk)

/-- Inverse functor from `ULift (SubsetPoset i j)` to `vertex i ⟶ vertex j`. -/
def subsetPosetToPathFunctor {n : ℕ} (i j : Fin (n + 1)) :
    ULift.{u} (SubsetPoset i j) ⥤ (vertex.{u} i ⟶ vertex.{u} j) where
  obj S := (pathEquivSubsetPoset i j).symm S.down
  map {S T} f := InducedCategory.homMk (homOfLE fun ⟨k⟩ hk ↦
    (leOfHom f : S ≤ T) hk)

/-- Explicit simplicial set isomorphism identifying `Map_{ℭ[Δⁿ]}(i, j)` with `N(P_{i, j})`. -/
def homIsoNerveSubsetPoset {n : ℕ} (i j : Fin (n + 1)) :
    (vertex.{u} i ⟶[SSet.{u}] vertex.{u} j) ≅ nerve (ULift.{u} (SubsetPoset i j)) where
  hom := nerveMap (pathToSubsetPosetFunctor.{u} i j)
  inv := nerveMap (subsetPosetToPathFunctor.{u} i j)
  hom_inv_id := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro p
    let : Quiver.IsThin (vertex.{u} i ⟶ vertex.{u} j) :=
      inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path (ULift.up.{u} i) (ULift.up.{u} j)))
    apply nerve.ext_of_isThin (C := vertex.{u} i ⟶ vertex.{u} j)
    funext t
    exact (pathEquivSubsetPoset.{u} i j).symm_apply_apply (p.obj t)
  inv_hom_id := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin (C := ULift.{u} (SubsetPoset i j))
    funext t
    apply ULift.ext
    exact (pathEquivSubsetPoset.{u} i j).apply_symm_apply (p.obj t).down

/-- Explicit simplicial set isomorphism identifying `Map_{coherentRealization Δ[n]}(i, j)` with
`N(P_{i, j})`. -/
def realizedHomIsoNerveSubsetPoset {n : ℕ} (i j : Fin (n + 1)) :
    (realizedVertex.{u} i ⟶[SSet.{u}] realizedVertex.{u} j) ≅
      nerve (ULift.{u} (SubsetPoset i j)) :=
  letI : IsIso ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋n⦌).map (vertex i) (vertex j)) :=
    EndpointChain.homMap_isIso (coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).symm
      (vertex i) (vertex j)
  (asIso ((coherentRealizationStdSimplexIso.{u}.inv.app ⦋n⦌).map (vertex i) (vertex j))).symm ≪≫
    homIsoNerveSubsetPoset.{u} i j

/-! ## 3. Empty (`j < i`), singleton (`i = j`), and `(j - i - 1)`-cube (`i < j`) regimes -/

/-- `P_{i, j}` is empty whenever `j < i`. -/
theorem isEmpty_subsetPoset_of_lt {n : ℕ} {i j : Fin (n + 1)} (h : j < i) :
    IsEmpty (SubsetPoset i j) :=
  ⟨fun S ↦ h.not_ge S.le⟩

/-- `Map_{ℭ[Δⁿ]}(i, j)` is initial (empty) whenever `j < i`. -/
def hom_isInitial_of_lt {n : ℕ} {i j : Fin (n + 1)} (h : j < i) :
    IsInitial (vertex.{u} i ⟶[SSet.{u}] vertex.{u} j) :=
  simplicialThickening_isInitial_of_lt (vertex i) (vertex j) h

/-- Every simplex degree of `Map_{ℭ[Δⁿ]}(i, j)` is empty whenever `j < i`. -/
theorem isEmpty_hom_of_lt {n : ℕ} {i j : Fin (n + 1)} (h : j < i) (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((vertex.{u} i ⟶[SSet.{u}] vertex.{u} j).obj d) :=
  ⟨fun p ↦ (show (ULift.up.{u} j : ULift.{u} (Fin (n + 1))) < ULift.up.{u} i from h).not_ge
    (SimplicialThickening.Path.le
      (show SimplicialThickening.Path (ULift.up.{u} i) (ULift.up.{u} j) from p.obj 0))⟩

/-- `Map_{coherentRealization Δ[n]}(i, j)` is initial (empty) whenever `j < i`. -/
def realizedHom_isInitial_of_lt {n : ℕ} {i j : Fin (n + 1)} (h : j < i) :
    IsInitial (realizedVertex.{u} i ⟶[SSet.{u}] realizedVertex.{u} j) :=
  IsInitial.ofIso (hom_isInitial_of_lt.{u} h)
    ((homIsoNerveSubsetPoset.{u} i j) ≪≫ (realizedHomIsoNerveSubsetPoset.{u} i j).symm)

/-- `P_{i, i}` has a unique element `{i}`. -/
@[instance_reducible]
def unique_subsetPoset_self {n : ℕ} (i : Fin (n + 1)) : Unique (SubsetPoset i i) where
  default := minSubset le_rfl
  uniq S := by
    apply SubsetPoset.ext
    ext k
    simp only [minSubset, Set.mem_insert_iff, Set.mem_singleton_iff, or_self]
    exact ⟨fun hk ↦ le_antisymm (S.le_right k hk) (S.left_le k hk), fun hk ↦ hk ▸ S.mem_left⟩

/-- `Map_{ℭ[Δⁿ]}(i, i)` is terminal (a point). -/
def hom_isTerminal_self {n : ℕ} (i : Fin (n + 1)) :
    IsTerminal (vertex.{u} i ⟶[SSet.{u}] vertex.{u} i) := by
  letI : Subsingleton (vertex.{u} i ⟶ vertex.{u} i) :=
    ⟨fun p q ↦ (pathEquivSubsetPoset.{u} i i).injective
      ((unique_subsetPoset_self i).uniq _ |>.trans ((unique_subsetPoset_self i).uniq _).symm)⟩
  letI : Quiver.IsThin (vertex.{u} i ⟶ vertex.{u} i) :=
    inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path (ULift.up.{u} i) (ULift.up.{u} i)))
  refine IsTerminal.ofUniqueHom
    (fun X ↦ ⟨fun d ↦ ↾fun _ ↦ ComposableArrows.mkOfObjOfMapSucc
        (fun _ ↦ (pathEquivSubsetPoset.{u} i i).symm (minSubset le_rfl))
        (fun _ ↦ 𝟙 _),
      fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        intro _
        apply nerve.ext_of_isThin (C := vertex.{u} i ⟶ vertex.{u} i)
        funext _
        exact Subsingleton.elim _ _⟩)
    (fun X f ↦ by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro _
      apply nerve.ext_of_isThin (C := vertex.{u} i ⟶ vertex.{u} i)
      funext _
      exact Subsingleton.elim _ _)

/-- `Map_{ℭ[Δⁿ]}(i, i) ≅ Δ[0]`. -/
def homIsoPoint_self {n : ℕ} (i : Fin (n + 1)) :
    (vertex.{u} i ⟶[SSet.{u}] vertex.{u} i) ≅ (Δ[0] : SSet.{u}) :=
  (hom_isTerminal_self.{u} i).uniqueUpToIso stdSimplex.isTerminalObj₀

/-- `Map_{coherentRealization Δ[n]}(i, i) ≅ Δ[0]`. -/
def realizedHomIsoPoint_self {n : ℕ} (i : Fin (n + 1)) :
    (realizedVertex.{u} i ⟶[SSet.{u}] realizedVertex.{u} i) ≅ (Δ[0] : SSet.{u}) :=
  realizedHomIsoNerveSubsetPoset.{u} i i ≪≫
    (homIsoNerveSubsetPoset.{u} i i).symm ≪≫
    homIsoPoint_self.{u} i

/-- Order isomorphism identifying `P_{i, j}` with the `(j - i - 1)`-cube poset
`Fin (j.val - i.val - 1) → Fin 2` when `i < j`. Coordinate `t` records whether the interior
vertex `i + 1 + t` belongs to the subset (`1` if present, `0` if absent). -/
def subsetPosetOrderIsoCube {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    SubsetPoset i j ≃o (Fin (j.val - i.val - 1) → Fin 2) :=
  open Classical in
  { toFun := fun S t ↦
      if (⟨i.val + 1 + t.val, by have := t.isLt; have := j.isLt; omega⟩ : Fin (n + 1)) ∈ S.carrier
        then 1 else 0
    invFun := fun f ↦
      { carrier := Set.ofPred fun k : Fin (n + 1) ↦ k = i ∨ k = j ∨
          ∃ (hk : i < k ∧ k < j),
            f ⟨k.val - i.val - 1, by have := hk.1; have := hk.2; omega⟩ = 1
        mem_left := Or.inl rfl
        mem_right := Or.inr (Or.inl rfl)
        left_le k hk := by
          rcases hk with rfl | rfl | ⟨⟨h1, _⟩, _⟩
          · exact le_rfl
          · exact h.le
          · exact h1.le
        le_right k hk := by
          rcases hk with rfl | rfl | ⟨⟨_, h2⟩, _⟩
          · exact h.le
          · exact le_rfl
          · exact h2.le }
    left_inv := fun S ↦ by
      apply SubsetPoset.ext
      ext k
      simp only [Set.mem_ofPred]
      constructor
      · rintro (rfl | rfl | ⟨hk, hval⟩)
        · exact S.mem_left
        · exact S.mem_right
        · have heq : (⟨i.val + 1 + (k.val - i.val - 1), by
              have := hk.1; have := hk.2; have := j.isLt; omega⟩ : Fin (n + 1)) = k :=
            Fin.ext (by dsimp only; have : i.val < k.val := hk.1; omega)
          by_contra hnot
          rw [heq] at hval
          rw [ite_eq_right hnot] at hval
          exact absurd hval (by decide)
      · intro hk
        by_cases hki : k = i
        · exact Or.inl hki
        · by_cases hkj : k = j
          · exact Or.inr (Or.inl hkj)
          · have hlt : i < k ∧ k < j :=
              ⟨lt_of_le_of_ne (S.left_le k hk) (Ne.symm hki),
               lt_of_le_of_ne (S.le_right k hk) hkj⟩
            refine Or.inr (Or.inr ⟨hlt, ?_⟩)
            have heq : (⟨i.val + 1 + (k.val - i.val - 1), by
                have := hlt.1; have := hlt.2; have := j.isLt; omega⟩ : Fin (n + 1)) = k :=
              Fin.ext (by dsimp only; have : i.val < k.val := hlt.1; omega)
            rw [heq, ite_eq_left hk]
    right_inv := fun f ↦ by
      funext t
      dsimp only
      let k : Fin (n + 1) := ⟨i.val + 1 + t.val, by have := t.isLt; have := j.isLt; omega⟩
      have hkv : k.val = i.val + 1 + t.val := rfl
      have hlt : i < k ∧ k < j :=
        ⟨show i.val < k.val by omega, show k.val < j.val by have := t.isLt; omega⟩
      have hki : k ≠ i := hlt.1.ne'
      have hkj : k ≠ j := hlt.2.ne
      have hidx : (⟨k.val - i.val - 1, by have := hlt.1; have := hlt.2; omega⟩ :
          Fin (j.val - i.val - 1)) = t :=
        Fin.ext (by dsimp only [k]; omega)
      by_cases hft : f t = 1
      · have hmem : k ∈ Set.ofPred (fun k : Fin (n + 1) ↦ k = i ∨ k = j ∨
            ∃ (hk : i < k ∧ k < j),
              f ⟨k.val - i.val - 1, by have := hk.1; have := hk.2; omega⟩ = 1) :=
          Or.inr (Or.inr ⟨hlt, hidx.symm ▸ hft⟩)
        exact (ite_eq_left hmem).trans hft.symm
      · have hf0 : f t = 0 := by
          have hlt2 := (f t).isLt
          have hne1 : (f t).val ≠ 1 := fun h1 ↦ hft (Fin.ext h1)
          exact Fin.ext (by omega)
        have hnot : k ∉ Set.ofPred (fun k : Fin (n + 1) ↦ k = i ∨ k = j ∨
            ∃ (hk : i < k ∧ k < j),
              f ⟨k.val - i.val - 1, by have := hk.1; have := hk.2; omega⟩ = 1) := by
          rintro (h1 | h2 | ⟨_, h3⟩)
          · exact hki h1
          · exact hkj h2
          · rw [hidx] at h3
            exact hft h3
        exact (ite_eq_right hnot).trans hf0.symm
    map_rel_iff' := fun {S T} ↦ by
      constructor
      · intro hle k hk
        by_cases hki : k = i
        · exact hki ▸ T.mem_left
        · by_cases hkj : k = j
          · exact hkj ▸ T.mem_right
          · have hlt : i < k ∧ k < j :=
              ⟨lt_of_le_of_ne (S.left_le k hk) (Ne.symm hki),
               lt_of_le_of_ne (S.le_right k hk) hkj⟩
            let t : Fin (j.val - i.val - 1) := ⟨k.val - i.val - 1, by
              have := hlt.1; have := hlt.2; omega⟩
            have ht := hle t
            dsimp only [Equiv.coe_fn_mk] at ht
            have heq : (⟨i.val + 1 + t.val, by have := t.isLt; have := j.isLt; omega⟩ :
                Fin (n + 1)) = k :=
              Fin.ext (by dsimp only [t]; have : i.val < k.val := hlt.1; omega)
            rw [heq, ite_eq_left hk] at ht
            by_contra hnot
            rw [ite_eq_right hnot] at ht
            exact (show ¬((1 : Fin 2) ≤ 0) by decide) ht
      · intro hST t
        dsimp only [Equiv.coe_fn_mk]
        by_cases hmem : (⟨i.val + 1 + t.val, by have := t.isLt; have := j.isLt; omega⟩ :
            Fin (n + 1)) ∈ S.carrier
        · rw [ite_eq_left hmem, ite_eq_left (hST hmem)]
        · rw [ite_eq_right hmem]
          exact Fin.zero_le _ }

/-- When `i < j`, `P_{i, j}` has exactly `2 ^ (j - i - 1)` elements. -/
theorem card_subsetPoset_of_lt {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    Fintype.card (SubsetPoset i j) = 2 ^ (j.val - i.val - 1) := by
  rw [Fintype.card_congr (subsetPosetOrderIsoCube h).toEquiv]
  simp

/-- Projection from the nerve of the `d`-cube poset onto the `t`-th edge factor `Δ[1]`. -/
def nerveCubeProj (d : ℕ) (t : Fin d) :
    nerve (ULift.{u} (Fin d → Fin 2)) ⟶ (Δ[1] : SSet.{u}) where
  app k := ↾fun c ↦ SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.mkHom
      ⟨fun r ↦ (c.obj r).down t,
       fun a b hab ↦ (leOfHom (c.map (homOfLE hab)) : c.obj a ≤ c.obj b) t⟩)
  naturality m n α := by
    apply ConcreteCategory.hom_ext
    intro c
    apply SSet.stdSimplex.objEquiv.injective
    ext r
    rfl

/-- Inverse map from the `d`-fold product `∏_{t : Fin d} Δ[1]` to the nerve of the `d`-cube
poset `Fin d → Fin 2`. -/
def nerveCubeInv (d : ℕ) :
    (∏ᶜ fun _ : Fin d ↦ (Δ[1] : SSet.{u})) ⟶ nerve (ULift.{u} (Fin d → Fin 2)) where
  app k := ↾fun x ↦
    { obj := fun r ↦ ULift.up fun t ↦
        (SSet.stdSimplex.objEquiv ((Pi.π (fun _ : Fin d ↦ (Δ[1] : SSet.{u})) t).app k x)).toOrderHom r
      map := fun {a b} hab ↦ homOfLE fun t ↦
        (SSet.stdSimplex.objEquiv
          ((Pi.π (fun _ : Fin d ↦ (Δ[1] : SSet.{u})) t).app k x)).toOrderHom.monotone (leOfHom hab) }
  naturality m n α := by
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin (C := ULift.{u} (Fin d → Fin 2))
    funext r
    apply ULift.ext
    funext t
    have hnat := ConcreteCategory.congr_hom
      ((Pi.π (fun _ : Fin d ↦ (Δ[1] : SSet.{u})) t).naturality α) x
    change (SSet.stdSimplex.objEquiv
        (((∏ᶜ fun _ : Fin d ↦ (Δ[1] : SSet.{u})).map α ≫
          (Pi.π (fun _ : Fin d ↦ (Δ[1] : SSet.{u})) t).app n) x)).toOrderHom r = _
    rw [hnat]
    rfl

/-- The nerve of the `d`-cube poset `Fin d → Fin 2` is isomorphic to the `d`-fold product
`∏_{t : Fin d} Δ[1]` in `SSet`. -/
def nerveCubeIso (d : ℕ) :
    nerve (ULift.{u} (Fin d → Fin 2)) ≅ ∏ᶜ (fun _ : Fin d ↦ (Δ[1] : SSet.{u})) where
  hom := Pi.lift (nerveCubeProj.{u} d)
  inv := nerveCubeInv.{u} d
  hom_inv_id := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro c
    apply nerve.ext_of_isThin (C := ULift.{u} (Fin d → Fin 2))
    funext r
    apply ULift.ext
    funext t
    have hproj : Pi.lift (nerveCubeProj.{u} d) ≫ Pi.π (fun _ : Fin d ↦ (Δ[1] : SSet.{u})) t =
        nerveCubeProj.{u} d t := limit.lift_π (Fan.mk _ (nerveCubeProj.{u} d)) ⟨t⟩
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hproj k) c
    change (SSet.stdSimplex.objEquiv
      ((Pi.lift (nerveCubeProj.{u} d) ≫ Pi.π (fun _ : Fin d ↦ (Δ[1] : SSet.{u})) t).app k c)).toOrderHom r =
        (c.obj r).down t
    rw [hpt]
    change (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm _)).toOrderHom r = _
    rw [Equiv.apply_symm_apply]
    rfl
  inv_hom_id := by
    apply Pi.hom_ext
    intro t
    have hproj : Pi.lift (nerveCubeProj.{u} d) ≫ Pi.π (fun _ : Fin d ↦ (Δ[1] : SSet.{u})) t =
        nerveCubeProj.{u} d t := limit.lift_π (Fan.mk _ (nerveCubeProj.{u} d)) ⟨t⟩
    rw [Category.assoc, hproj, Category.id_comp]
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.stdSimplex.objEquiv.injective
    change SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm _) = _
    rw [Equiv.apply_symm_apply]
    ext r
    rfl

/-- When `i < j`, `Map_{ℭ[Δⁿ]}(i, j)` is isomorphic to the `(j - i - 1)`-cube
`∏_{t : Fin (j - i - 1)} Δ[1]`. -/
def homIsoCube {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    (vertex.{u} i ⟶[SSet.{u}] vertex.{u} j) ≅
      ∏ᶜ (fun _ : Fin (j.val - i.val - 1) ↦ (Δ[1] : SSet.{u})) :=
  let e := subsetPosetOrderIsoCube h
  let f : ULift.{u} (SubsetPoset i j) ⥤ ULift.{u} (Fin (j.val - i.val - 1) → Fin 2) :=
    { obj := fun S ↦ ULift.up (e S.down)
      map := fun {S T} hle ↦ homOfLE (show e S.down ≤ e T.down from
        e.monotone (leOfHom hle : S ≤ T)) }
  let g : ULift.{u} (Fin (j.val - i.val - 1) → Fin 2) ⥤ ULift.{u} (SubsetPoset i j) :=
    { obj := fun x ↦ ULift.up (e.symm x.down)
      map := fun {x y} hle ↦ homOfLE (show e.symm x.down ≤ e.symm y.down from
        e.symm.monotone (leOfHom hle : x ≤ y)) }
  let nerveIso : nerve (ULift.{u} (SubsetPoset i j)) ≅
      nerve (ULift.{u} (Fin (j.val - i.val - 1) → Fin 2)) :=
    { hom := nerveMap f
      inv := nerveMap g
      hom_inv_id := by
        apply NatTrans.ext
        funext k
        apply ConcreteCategory.hom_ext
        intro c
        apply nerve.ext_of_isThin (C := ULift.{u} (SubsetPoset i j))
        funext r
        apply ULift.ext
        exact e.symm_apply_apply (c.obj r).down
      inv_hom_id := by
        apply NatTrans.ext
        funext k
        apply ConcreteCategory.hom_ext
        intro c
        apply nerve.ext_of_isThin (C := ULift.{u} (Fin (j.val - i.val - 1) → Fin 2))
        funext r
        apply ULift.ext
        exact e.apply_symm_apply (c.obj r).down }
  homIsoNerveSubsetPoset.{u} i j ≪≫ nerveIso ≪≫ nerveCubeIso.{u} (j.val - i.val - 1)

/-- When `i < j`, `Map_{coherentRealization Δ[n]}(i, j)` is isomorphic to the `(j - i - 1)`-cube
`∏_{t : Fin (j - i - 1)} Δ[1]`. -/
def realizedHomIsoCube {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    (realizedVertex.{u} i ⟶[SSet.{u}] realizedVertex.{u} j) ≅
      ∏ᶜ (fun _ : Fin (j.val - i.val - 1) ↦ (Δ[1] : SSet.{u})) :=
  realizedHomIsoNerveSubsetPoset.{u} i j ≪≫
    (homIsoNerveSubsetPoset.{u} i j).symm ≪≫
    homIsoCube.{u} h

/-! ## 4. Composition as union `P_{i, j} × P_{j, k} → P_{i, k}` and endpoint generators `p_{ij}` -/

/-- The monotone union map `P_{i, j} × P_{j, k} → P_{i, k}`, `(S, T) ↦ S ∪ T`. -/
def unionOrderHom {n : ℕ} (i j k : Fin (n + 1)) :
    SubsetPoset i j × SubsetPoset j k →o SubsetPoset i k where
  toFun p :=
    { carrier := p.1.carrier ∪ p.2.carrier
      mem_left := Or.inl p.1.mem_left
      mem_right := Or.inr p.2.mem_right
      left_le x hx := by
        rcases hx with h1 | h2
        · exact p.1.left_le x h1
        · exact p.1.le.trans (p.2.left_le x h2)
      le_right x hx := by
        rcases hx with h1 | h2
        · exact (p.1.le_right x h1).trans p.2.le
        · exact p.2.le_right x h2 }
  monotone' _ _ h := Set.union_subset_union h.1 h.2

/-- The induced map on nerves `N(P_{i, j}) ⊗ N(P_{j, k}) ⟶ N(P_{i, k})` given degreewise by
pointwise union `(p, q) ↦ (t ↦ p(t) ∪ q(t))`. -/
def nerveUnion {n : ℕ} (i j k : Fin (n + 1)) :
    nerve (ULift.{u} (SubsetPoset i j)) ⊗ nerve (ULift.{u} (SubsetPoset j k)) ⟶
      nerve (ULift.{u} (SubsetPoset i k)) where
  app d := ↾fun pq ↦
    { obj := fun t ↦ ULift.up (unionOrderHom i j k ((pq.1.obj t).down, (pq.2.obj t).down))
      map := fun {a b} hab ↦ homOfLE
        (show unionOrderHom i j k ((pq.1.obj a).down, (pq.2.obj a).down) ≤
              unionOrderHom i j k ((pq.1.obj b).down, (pq.2.obj b).down) from
          (unionOrderHom i j k).monotone
            ⟨(leOfHom (pq.1.map hab) : pq.1.obj a ≤ pq.1.obj b),
             (leOfHom (pq.2.map hab) : pq.2.obj a ≤ pq.2.obj b)⟩) }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro pq
    apply nerve.ext_of_isThin (C := ULift.{u} (SubsetPoset i k))
    funext t
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Composition in `ℭ[Δⁿ]` corresponds under `homIsoNerveSubsetPoset` to the nerve of union
`(S, T) ↦ S ∪ T`. -/
theorem eComp_comp_homIsoNerveSubsetPoset {n : ℕ} (i j k : Fin (n + 1)) :
    eComp SSet.{u} (vertex.{u} i) (vertex.{u} j) (vertex.{u} k) ≫
      (homIsoNerveSubsetPoset.{u} i k).hom =
    ((homIsoNerveSubsetPoset.{u} i j).hom ⊗ₘ (homIsoNerveSubsetPoset.{u} j k).hom) ≫
      nerveUnion.{u} i j k := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro pq
  apply nerve.ext_of_isThin (C := ULift.{u} (SubsetPoset i k))
  funext t
  apply ULift.ext
  apply SubsetPoset.ext
  ext x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Composition in `coherentRealization.obj Δ[n]` corresponds under
`realizedHomIsoNerveSubsetPoset` to the nerve of union `(S, T) ↦ S ∪ T`. -/
theorem realizedComp_comp_homIsoNerveSubsetPoset {n : ℕ} (i j k : Fin (n + 1)) :
    eComp SSet.{u} (realizedVertex.{u} i) (realizedVertex.{u} j) (realizedVertex.{u} k) ≫
      (realizedHomIsoNerveSubsetPoset.{u} i k).hom =
    ((realizedHomIsoNerveSubsetPoset.{u} i j).hom ⊗ₘ
        (realizedHomIsoNerveSubsetPoset.{u} j k).hom) ≫
      nerveUnion.{u} i j k := by
  let F := coherentRealizationStdSimplexIso.{u}.inv.app ⦋n⦌
  let : IsIso (F.map (vertex i) (vertex j)) :=
    EndpointChain.homMap_isIso (coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).symm
      (vertex i) (vertex j)
  let : IsIso (F.map (vertex j) (vertex k)) :=
    EndpointChain.homMap_isIso (coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).symm
      (vertex j) (vertex k)
  let : IsIso (F.map (vertex i) (vertex k)) :=
    EndpointChain.homMap_isIso (coherentRealizationStdSimplexIso.{u}.app ⦋n⦌).symm
      (vertex i) (vertex k)
  have hcomp :
      eComp SSet.{u} (vertex.{u} i) (vertex.{u} j) (vertex.{u} k) ≫
        F.map (vertex i) (vertex k) =
      (F.map (vertex i) (vertex j) ⊗ₘ F.map (vertex j) (vertex k)) ≫
        eComp SSet.{u} (realizedVertex.{u} i) (realizedVertex.{u} j) (realizedVertex.{u} k) :=
    F.map_comp (vertex i) (vertex j) (vertex k)
  have hcancel :
      (F.map (vertex i) (vertex j) ⊗ₘ F.map (vertex j) (vertex k)) ≫
        (eComp SSet.{u} (realizedVertex.{u} i) (realizedVertex.{u} j) (realizedVertex.{u} k) ≫
          (realizedHomIsoNerveSubsetPoset.{u} i k).hom) =
      (F.map (vertex i) (vertex j) ⊗ₘ F.map (vertex j) (vertex k)) ≫
        (((realizedHomIsoNerveSubsetPoset.{u} i j).hom ⊗ₘ
            (realizedHomIsoNerveSubsetPoset.{u} j k).hom) ≫
          nerveUnion.{u} i j k) := by
    rw [← Category.assoc, ← hcomp, Category.assoc]
    change eComp SSet.{u} (vertex.{u} i) (vertex.{u} j) (vertex.{u} k) ≫
        (F.map (vertex i) (vertex k) ≫
          ((asIso (F.map (vertex i) (vertex k))).inv ≫ (homIsoNerveSubsetPoset.{u} i k).hom)) =
      ((F.map (vertex i) (vertex j) ≫
          ((asIso (F.map (vertex i) (vertex j))).inv ≫ (homIsoNerveSubsetPoset.{u} i j).hom)) ⊗ₘ
        (F.map (vertex j) (vertex k) ≫
          ((asIso (F.map (vertex j) (vertex k))).inv ≫ (homIsoNerveSubsetPoset.{u} j k).hom))) ≫
        nerveUnion.{u} i j k
    simp only [asIso_inv, IsIso.hom_inv_id_assoc]
    exact eComp_comp_homIsoNerveSubsetPoset.{u} i j k
  have : IsIso (F.map (vertex i) (vertex j) ⊗ₘ F.map (vertex j) (vertex k)) := inferInstance
  exact (cancel_epi (F.map (vertex i) (vertex j) ⊗ₘ F.map (vertex j) (vertex k))).mp hcancel

set_option backward.isDefEq.respectTransparency false in
/-- The enriched identity `eId` at `i` corresponds to the constant simplex at `{i} ∈ P_{i, i}`. -/
theorem eId_comp_homIsoNerveSubsetPoset {n : ℕ} (i : Fin (n + 1)) :
    eId SSet.{u} (vertex.{u} i) ≫ (homIsoNerveSubsetPoset.{u} i i).hom =
      SSet.const (nerveEquiv.symm (ULift.up.{u} (minSubset (le_refl i)))) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply nerve.ext_of_isThin (C := ULift.{u} (SubsetPoset i i))
  funext t
  apply ULift.ext
  exact (unique_subsetPoset_self i).uniq _

/-- The direct endpoint vertex `p_{ij} ∈ Map_{ℭ[Δⁿ]}(i, j)` given by `{i, j} ∈ P_{i, j}`
(HTT Remark 1.1.5.2). -/
def endpointVertex {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    (Δ[0] : SSet.{u}) ⟶ (vertex.{u} i ⟶[SSet.{u}] vertex.{u} j) :=
  thickeningVertexOfPath (x := vertex i) (z := vertex j)
    (thickeningEndpointPath (ULift.up.{u} i) (ULift.up.{u} j) h)

set_option backward.isDefEq.respectTransparency false in
/-- Under `homIsoNerveSubsetPoset`, the endpoint vertex `p_{ij}` is the `0`-simplex `{i, j}`. -/
theorem endpointVertex_comp_homIsoNerveSubsetPoset {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    endpointVertex.{u} h ≫ (homIsoNerveSubsetPoset.{u} i j).hom =
      SSet.yonedaEquiv.symm (nerveEquiv.symm (ULift.up.{u} (minSubset h))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hv : SSet.yonedaEquiv (endpointVertex.{u} h) =
      (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up.{u} i) (ULift.up.{u} j) h) :
        (vertex.{u} i ⟶[SSet.{u}] vertex.{u} j) _⦋0⦌) :=
    Equiv.apply_symm_apply SSet.yonedaEquiv _
  rw [hv]
  apply nerve.ext_of_isThin (C := ULift.{u} (SubsetPoset i j))
  funext t
  have ht : t = 0 := Fin.ext (by have := t.isLt; change t.val < 1 at this; change t.val = 0; omega)
  subst ht
  apply ULift.ext
  apply SubsetPoset.ext
  ext x
  change ULift.up.{u} x ∈ (thickeningEndpointPath (ULift.up.{u} i) (ULift.up.{u} j) h).I ↔
    x ∈ (minSubset h).carrier
  simp [thickeningEndpointPath, minSubset]

/-- In `ℭ[Δⁿ]`, `p_{jk} ∘ p_{ij} = p_{ik}` holds if and only if `i = j ∨ j = k`
(HTT Remark 1.1.5.2). -/
theorem endpointVertex_comp_eq_iff {n : ℕ} {i j k : Fin (n + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) :
    lift (endpointVertex.{u} hij) (endpointVertex.{u} hjk) ≫
        eComp SSet.{u} (vertex.{u} i) (vertex.{u} j) (vertex.{u} k) =
      endpointVertex.{u} (hij.trans hjk) ↔ i = j ∨ j = k := by
  have h := thickeningEndpointVertices_comp_eq_iff (x := vertex.{u} i) (y := vertex.{u} j)
    (z := vertex.{u} k) hij hjk
  simpa only [endpointVertex, ULift.up.injEq] using h

/-- Every vertex of `Map_{ℭ[Δⁿ]}(i, j)` is the composite of the endpoint paths along a unique
strictly increasing chain `i = i₀ < i₁ < ⋯ < iₘ = j` (HTT Remark 1.1.5.2). -/
theorem homVertex_eq_iteratedEndpointComposite_existsUnique {n : ℕ} {i j : Fin (n + 1)}
    (v : (vertex.{u} i ⟶[SSet.{u}] vertex.{u} j) _⦋0⦌) :
    ∃! chain, ThickeningEndpointComposite (x := vertex.{u} i) (y := vertex.{u} j)
      chain (nerveEquiv v) :=
  thickeningEndpointComposite_vertex_existsUnique v

set_option backward.isDefEq.respectTransparency false in
/-- For `i < j < k`, the inclusion `{i, k} ⊆ {i, j, k}` defines a `1`-simplex in
`Map_{ℭ[Δⁿ]}(i, k)` whose faces are distinct (`{i, k} ≠ {i, j, k}`) and which is therefore
non-degenerate. -/
theorem nonDegenerateEdge_of_lt_lt {n : ℕ} {i j k : Fin (n + 1)} (hij : i < j) (hjk : j < k) :
    let e : (vertex.{u} i ⟶[SSet.{u}] vertex.{u} k) _⦋1⦌ :=
      SSet.yonedaEquiv (thickeningTriangleEdge (x := vertex.{u} i) (y := vertex.{u} j)
        (z := vertex.{u} k) hij.le hjk.le)
    e ∈ (vertex.{u} i ⟶[SSet.{u}] vertex.{u} k).nonDegenerate 1 ∧
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e = endpointVertex.{u} (hij.trans hjk).le ∧
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
        lift (endpointVertex.{u} hij.le) (endpointVertex.{u} hjk.le) ≫
          eComp SSet.{u} (vertex.{u} i) (vertex.{u} j) (vertex.{u} k) ∧
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e ≠
        stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e := by
  dsimp only
  set edge : (Δ[1] : SSet.{u}) ⟶ (vertex.{u} i ⟶[SSet.{u}] vertex.{u} k) :=
    thickeningTriangleEdge (x := vertex.{u} i) (y := vertex.{u} j)
      (z := vertex.{u} k) hij.le hjk.le
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ edge = endpointVertex.{u} (hij.trans hjk).le :=
    thickeningTriangleEdge_source (x := vertex.{u} i) (y := vertex.{u} j)
      (z := vertex.{u} k) hij.le hjk.le
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ edge =
      lift (endpointVertex.{u} hij.le) (endpointVertex.{u} hjk.le) ≫
        eComp SSet.{u} (vertex.{u} i) (vertex.{u} j) (vertex.{u} k) := by
    rw [thickeningTriangleEdge_target (x := vertex.{u} i) (y := vertex.{u} j)
      (z := vertex.{u} k) hij.le hjk.le, ← thickeningVertexOfPath_comp]
    rfl
  have hne : stdSimplex.δ (1 : Fin 2) ≫ edge ≠ stdSimplex.δ (0 : Fin 2) ≫ edge := by
    rw [hsrc, htgt]
    intro heq
    exact ((endpointVertex_comp_eq_iff hij.le hjk.le).mp heq.symm).elim hij.ne hjk.ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
    intro hdeg
    rw [SSet.mem_degenerate_iff] at hdeg
    obtain ⟨m, hm, f, hf, y, hy⟩ := hdeg
    have hm0 : m = 0 := by omega
    subst hm0
    have hcomp : edge = SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm y := by
      apply SSet.yonedaEquiv.injective
      rw [← hy]
      exact (SSet.yonedaEquiv_naturality f (SSet.yonedaEquiv.symm y)).trans
        (congrArg ((vertex.{u} i ⟶[SSet.{u}] vertex.{u} k).map f.op)
          (Equiv.apply_symm_apply SSet.yonedaEquiv y)) |>.symm
    have hfaces : SimplexCategory.δ (1 : Fin 2) ≫ f = SimplexCategory.δ (0 : Fin 2) ≫ f := by
      apply SimplexCategory.Hom.ext
      ext t
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    have hsame : stdSimplex.δ (1 : Fin 2) ≫ edge = stdSimplex.δ (0 : Fin 2) ≫ edge := by
      rw [hcomp, ← Category.assoc, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.map f = stdSimplex.map (SimplexCategory.δ 1 ≫ f) from
          (stdSimplex.map_comp _ _).symm,
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.map f = stdSimplex.map (SimplexCategory.δ 0 ≫ f) from
          (stdSimplex.map_comp _ _).symm,
        hfaces]
    exact hne hsame
  · simpa only [Equiv.symm_apply_apply] using hsrc
  · simpa only [Equiv.symm_apply_apply] using htgt
  · simpa only [Equiv.symm_apply_apply] using hne

/-! ## 5. Canonical comparison functor `ℭ[Δⁿ] ⟶ [n]` and weak-equivalence comparison -/

/-- The ordinary category `[n] = {0, ..., n}` regarded as a discrete simplicial category. -/
abbrev ordinalCategory (n : ℕ) : SmallSimplicialCategory.{u} :=
  discreteSimplicialCategory (Cat.of (ULift.{u} (Fin (n + 1))))

/-- The canonical comparison functor `ℭ[Δⁿ] ⟶ [n]`. -/
def comparisonFunctor (n : ℕ) : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ ordinalCategory.{u} n :=
  thickeningToOrdinal (ULift.{u} (Fin (n + 1)))

/-- The comparison functor acts as the identity on objects `{0, ..., n}`. -/
@[simp]
theorem comparisonFunctor_obj {n : ℕ} (i : Fin (n + 1)) :
    (comparisonFunctor.{u} n).obj (vertex i) = ULift.up.{u} i :=
  thickeningToOrdinal_obj _ _

/-- `comparisonFunctor n` is the unique simplicial functor `ℭ[Δⁿ] ⟶ [n]` acting as the identity
on objects (HTT Remark 1.1.5.2). -/
theorem comparisonFunctor_unique (n : ℕ)
    (F : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ ordinalCategory.{u} n)
    (hF : ∀ i : Fin (n + 1), F.obj (vertex i) = ULift.up.{u} i) :
    F = comparisonFunctor.{u} n :=
  thickeningToOrdinal_unique F fun x ↦ by
    cases x with
    | mk a =>
      cases a with
      | up i => exact hF i

/-- For `i ≤ j`, `N(P_{i, j})` is weakly contractible (witnessed by its minimum `{i, j}`). -/
theorem nerveSubsetPoset_isWeaklyContractible_of_le {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    IsWeaklyContractible (nerve (ULift.{u} (SubsetPoset i j))) :=
  isWeaklyContractible_nerve_of_isInitial (c := ULift.up.{u} (minSubset h))
    (IsInitial.ofUniqueHom (fun S ↦ homOfLE (minSubset_isBot h S.down))
      (fun _ _ ↦ Subsingleton.elim _ _))

/-- Alternative direct proof of weak contractibility of `N(P_{i, j})` via its maximum `[i, j]`. -/
theorem nerveSubsetPoset_isWeaklyContractible_of_top {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    IsWeaklyContractible (nerve (ULift.{u} (SubsetPoset i j))) :=
  isWeaklyContractible_nerve_of_isTerminal (c := ULift.up.{u} (maxSubset h))
    (IsTerminal.ofUniqueHom (fun S ↦ homOfLE (maxSubset_isTop h S.down))
      (fun _ _ ↦ Subsingleton.elim _ _))

/-- For `i ≤ j`, `Map_{ℭ[Δⁿ]}(i, j)` is weakly contractible. -/
theorem hom_isWeaklyContractible_of_le {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    IsWeaklyContractible (vertex.{u} i ⟶[SSet.{u}] vertex.{u} j) :=
  thickeningHom_isWeaklyContractible (vertex i) (vertex j) h

/-- The comparison functor `ℭ[Δⁿ] ⟶ [n]` induces a weak homotopy equivalence on every mapping
simplicial set (weak contractibility for `i ≤ j` and empty isomorphism for `j < i`). -/
theorem comparisonFunctor_map_weakEquivalence {n : ℕ} (i j : Fin (n + 1)) :
    simplicialGeometricWeakEquivalences
      ((comparisonFunctor.{u} n).map (vertex i) (vertex j)) :=
  thickeningToOrdinal_map_weakEquivalence (vertex i) (vertex j)

/-- The canonical comparison functor `ℭ[Δⁿ] ⟶ [n]` is an equivalence of simplicial categories
(HTT Remark 1.1.5.2). -/
theorem comparisonFunctor_isGeometricEquivalence (n : ℕ) :
    SimplicialFunctor.IsGeometricEquivalence (comparisonFunctor.{u} n) :=
  thickeningToOrdinal_isGeometricEquivalence (ULift.{u} (Fin (n + 1)))

/-- Equivalently, `comparisonFunctor n` is a Bergner weak equivalence of simplicial categories. -/
theorem comparisonFunctor_bergnerWeakEquivalence (n : ℕ) :
    JoyalBergner.bergnerWeakEquivalences (comparisonFunctor.{u} n) :=
  (JoyalBergner.bergnerWeakEquivalences_iff _).2 (comparisonFunctor_isGeometricEquivalence n)

/-- The canonical comparison functor from the native coherent realization `coherentRealization Δ[n]`
to `[n]`. -/
abbrev realizedComparisonFunctor (n : ℕ) :
    coherentRealization.{u}.obj (Δ[n] : SSet.{u}) ⟶ ordinalCategory.{u} n :=
  coherentRealizationOrdinalAugmentation.{u} n

/-- `realizedComparisonFunctor n` induces a weak homotopy equivalence on every mapping simplicial
set. -/
theorem realizedComparisonFunctor_map_weakEquivalence {n : ℕ} (i j : Fin (n + 1)) :
    simplicialGeometricWeakEquivalences
      ((realizedComparisonFunctor.{u} n).map (realizedVertex i) (realizedVertex j)) := by
  have h := (JoyalBergner.bergnerWeakEquivalences_iff _).2
    (coherentRealizationOrdinalAugmentation_isGeometricEquivalence.{u} n)
  exact h.1 (realizedVertex i) (realizedVertex j)

/-- `realizedComparisonFunctor n` is an equivalence of simplicial categories. -/
theorem realizedComparisonFunctor_isGeometricEquivalence (n : ℕ) :
    SimplicialFunctor.IsGeometricEquivalence (realizedComparisonFunctor.{u} n) :=
  coherentRealizationOrdinalAugmentation_isGeometricEquivalence.{u} n

/-! ## 6. Cosimplicial cofibrant replacement `ℭ[Δ^•] ⟶ [•]` -/

/-- The cosimplicial simplicial category `[•]` sending `⦋n⦌` to the discrete simplicial category
`[n]`. -/
def cosimplicialOrdinal : SimplexCategory ⥤ SmallSimplicialCategory.{u} where
  obj n := ordinalCategory.{u} n.len
  map f := discreteSimplicialMap f.toOrderHom.uliftMap.monotone.functor.toCatHom
  map_id n := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
    ext d f
    exact (Preorder.subsingleton_hom (α := ULift.{u} (Fin (n.len + 1))) x y).elim _ _
  map_comp {X Y Z} f g := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
    ext d h
    exact (Preorder.subsingleton_hom (α := ULift.{u} (Fin (Z.len + 1))) _ _).elim _ _

/-- The natural cosimplicial augmentation `ℭ[Δ^•] ⟶ [•]` whose component at `⦋n⦌` is
`comparisonFunctor n`. -/
def cosimplicialAugmentation : cosimplicialThickening.{u} ⟶ cosimplicialOrdinal.{u} where
  app n := comparisonFunctor.{u} n.len
  naturality m n f := by
    refine EnrichedFunctor.ext _ (fun x ↦ ?_) fun x y ↦ ?_
    · change (thickeningToOrdinal (ULift.{u} (Fin (n.len + 1)))).obj
          (SimplicialThickening.mk (f.toOrderHom.uliftMap x.as)) =
        (discreteSimplicialMap f.toOrderHom.uliftMap.monotone.functor.toCatHom).obj
          ((thickeningToOrdinal (ULift.{u} (Fin (m.len + 1)))).obj x)
      rw [discreteSimplicialMap_obj, thickeningToOrdinal_obj]
      exact congrArg f.toOrderHom.uliftMap
        (thickeningToOrdinal_obj (ULift.{u} (Fin (m.len + 1))) x).symm
    · ext d p
      exact (Preorder.subsingleton_hom (α := ULift.{u} (Fin (n.len + 1))) _ _).elim _ _

@[simp]
theorem cosimplicialAugmentation_app (n : SimplexCategory) :
    cosimplicialAugmentation.{u}.app n = comparisonFunctor.{u} n.len :=
  rfl

/-- `cosimplicialAugmentation` is the unique natural transformation `ℭ[Δ^•] ⟶ [•]` acting as the
identity on objects in every cosimplicial degree. -/
theorem cosimplicialAugmentation_unique
    (η : cosimplicialThickening.{u} ⟶ cosimplicialOrdinal.{u})
    (hη : ∀ (n : ℕ) (i : Fin (n + 1)), (η.app ⦋n⦌).obj (vertex i) = ULift.up.{u} i) :
    η = cosimplicialAugmentation.{u} := by
  ext n : 2
  exact comparisonFunctor_unique n.len (η.app n) (hη n.len)

/-- The Reedy latching map of `ℭ[Δ^•]` at `⦋n⦌` is isomorphic as an arrow to
`coherentRealization.map (∂Δ[n] ⟶ Δ[n])`. -/
def cosimplicialThickening_latchingMapIso (n : ℕ) :
    Arrow.mk (ReedyCategory.latchingMap cosimplicialThickening.{u} simplexReedyCategory ⦋n⦌) ≅
      Arrow.mk (coherentRealization.{u}.map (SSet.boundary n).ι) :=
  letI := hasColimitsOfSizeShrink.{0, u, u, u} SmallSimplicialCategory.{u}
  letI := coherentRealizationAdjunction.{u}.isLeftAdjoint
  WeakExponentialLimit.Dugger.latchingMapIso coherentRealization.{u}
    coherentRealizationStdSimplexIso.{u}.symm n

private theorem bergnerCofibration_coherentRealization_of_mono
    [ModelCategory SmallSimplicialCategory.{u}]
    (hC : cofibrations SmallSimplicialCategory.{u} =
      weakSaturation.{u} JoyalBergner.bergnerGenerators)
    {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    Cofibration (coherentRealization.{u}.map i) := by
  rw [cofibration_iff, ← trivialFibrations_llp, JoyalBergner.trivialFibrations_eq_generating_rlp hC]
  exact JoyalBergner.realization_llp_of_mono i

/-- In the Bergner model structure on `SmallSimplicialCategory.{u}`, the relative Reedy latching
map of `ℭ[Δ^•]` at every degree `n` is a cofibration. -/
theorem cosimplicialThickening_relativeLatching_cofibration
    [ModelCategory SmallSimplicialCategory.{u}]
    (hC : cofibrations SmallSimplicialCategory.{u} =
      weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (n : ℕ) :
    Cofibration
      (ReedyCategory.relativeLatchingMap (initial.to cosimplicialThickening.{u})
        simplexReedyCategory ⦋n⦌) := by
  let := hasColimitsOfSizeShrink.{0, u, u, u} SmallSimplicialCategory.{u}
  have hinit : ∀ k : SimplexCategory,
      IsInitial ((⊥_ (SimplexCategory ⥤ SmallSimplicialCategory.{u})).obj k) := fun k ↦
    IsInitial.isInitialObj ((evaluation SimplexCategory SmallSimplicialCategory.{u}).obj k)
      _ initialIsInitial
  rw [cofibration_iff,
    WeakExponentialLimit.Dugger.relativeLatching_iff
      (cofibrations SmallSimplicialCategory.{u}) (initial.to cosimplicialThickening.{u}) hinit n,
    (cofibrations SmallSimplicialCategory.{u}).arrow_mk_iso_iff
      (cosimplicialThickening_latchingMapIso.{u} n)]
  exact (cofibration_iff _).1
    (bergnerCofibration_coherentRealization_of_mono hC (SSet.boundary n).ι)

/-- In the Bergner model structure on `SmallSimplicialCategory.{u}`, each degree `ℭ[Δⁿ]` is
cofibrant. -/
theorem cosimplicialThickening_obj_cofibrant
    [ModelCategory SmallSimplicialCategory.{u}]
    (hC : cofibrations SmallSimplicialCategory.{u} =
      weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (n : SimplexCategory) :
    IsCofibrant (cosimplicialThickening.{u}.obj n) := by
  constructor
  have hinit : IsInitial (coherentRealization.{u}.obj (⊥_ SSet.{u})) :=
    initialIsInitial.isInitialObj coherentRealization.{u}
  let e : Arrow.mk (initial.to (cosimplicialThickening.{u}.obj n)) ≅
      Arrow.mk (coherentRealization.{u}.map (initial.to (SSet.stdSimplex.{u}.obj n))) :=
    Arrow.isoMk (initialIsInitial.uniqueUpToIso hinit)
      (coherentRealizationStdSimplexIso.{u}.app n).symm (initialIsInitial.hom_ext _ _)
  rw [(cofibrations SmallSimplicialCategory.{u}).arrow_mk_iso_iff e]
  have : Mono (initial.to (SSet.stdSimplex.{u}.obj n)) := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    rw [mono_iff_injective]
    intro x
    exact ((Types.initial_iff_empty _).1
      ⟨initialIsInitial.isInitialObj ((evaluation SimplexCategoryᵒᵖ (Type u)).obj k)⟩).elim x
  exact (cofibration_iff _).1
    (bergnerCofibration_coherentRealization_of_mono hC (initial.to (SSet.stdSimplex.{u}.obj n)))

/-- **HTT Remark 1.1.5.2 (cosimplicial cofibrant replacement).**
There exists a model structure on the category `SimplexCategory ⥤ SmallSimplicialCategory.{u}` of
cosimplicial simplicial categories (the injective model structure over the Bergner model structure
on `SmallSimplicialCategory.{u}`) in which `ℭ[Δ^•]` is cofibrant and the canonical augmentation
`cosimplicialAugmentation : ℭ[Δ^•] ⟶ [•]` is a weak equivalence. Moreover, `ℭ[Δ^•]` is Reedy
cofibrant in every degree `n` with respect to the Bergner model structure. -/
theorem exists_cosimplicialModelCategory_cofibrantReplacement :
    ∃ (M : ModelCategory SmallSimplicialCategory.{u})
      (N : ModelCategory (SimplexCategory ⥤ SmallSimplicialCategory.{u})),
      (letI := M
       cofibrations SmallSimplicialCategory.{u} =
         weakSaturation.{u} JoyalBergner.bergnerGenerators ∧
       weakEquivalences SmallSimplicialCategory.{u} = JoyalBergner.bergnerWeakEquivalences) ∧
      (letI := M; letI := N
       cofibrations (SimplexCategory ⥤ SmallSimplicialCategory.{u}) =
         injectiveCofibrations SimplexCategory SmallSimplicialCategory.{u} ∧
       fibrations (SimplexCategory ⥤ SmallSimplicialCategory.{u}) =
         injectiveFibrations SimplexCategory SmallSimplicialCategory.{u} ∧
       weakEquivalences (SimplexCategory ⥤ SmallSimplicialCategory.{u}) =
         diagramWeakEquivalences SimplexCategory SmallSimplicialCategory.{u} ∧
       IsCofibrant cosimplicialThickening.{u} ∧
       WeakEquivalence cosimplicialAugmentation.{u}) ∧
      (letI := M
       ∀ n : ℕ, Cofibration
         (ReedyCategory.relativeLatchingMap (initial.to cosimplicialThickening.{u})
           simplexReedyCategory ⦋n⦌)) := by
  obtain ⟨M, _, hC, hW, _, ⟨J, hJsmall, hJ⟩, _⟩ :=
    JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{u}
  let := M
  let : IsLocallyPresentable.{u} SmallSimplicialCategory.{u} :=
    JoyalBergner.isLocallyPresentable_smallSimplicialCategory
  let : MorphismProperty.IsSmall.{u} J := hJsmall
  have hI : JoyalBergner.bergnerGenerators.{u}.rlp =
      trivialFibrations SmallSimplicialCategory.{u} :=
    (JoyalBergner.trivialFibrations_eq_generating_rlp hC).symm
  have hJrlp : J.rlp = fibrations SmallSimplicialCategory.{u} := by
    rw [← rlp_weakSaturation.{u} J, ← hJ, trivialCofibrations_rlp]
  let K := AsSmall.{u} SimplexCategory
  let e : (SimplexCategory ⥤ SmallSimplicialCategory.{u}) ≌
      (K ⥤ SmallSimplicialCategory.{u}) := AsSmall.equiv.congrLeft
  obtain ⟨N', _, _, _, _, hcN', hwN', hfN', _⟩ :=
    exists_injectiveDiagramModelCategory K SmallSimplicialCategory.{u}
      JoyalBergner.bergnerGenerators.{u} J hI hJrlp
  let : ModelCategory (K ⥤ SmallSimplicialCategory.{u}) := N'
  have componentwise (P : MorphismProperty SmallSimplicialCategory.{u}) :
      P.functorCategory SimplexCategory = (P.functorCategory K).inverseImage e.functor := by
    ext A B f
    exact ⟨fun h j ↦ h (AsSmall.down.obj j), fun h j ↦ h (AsSmall.up.obj j)⟩
  let : CategoryWithCofibrations (SimplexCategory ⥤ SmallSimplicialCategory.{u}) :=
    ⟨injectiveCofibrations SimplexCategory SmallSimplicialCategory.{u}⟩
  let : CategoryWithFibrations (SimplexCategory ⥤ SmallSimplicialCategory.{u}) :=
    ⟨injectiveFibrations SimplexCategory SmallSimplicialCategory.{u}⟩
  let : CategoryWithWeakEquivalences (SimplexCategory ⥤ SmallSimplicialCategory.{u}) :=
    ⟨diagramWeakEquivalences SimplexCategory SmallSimplicialCategory.{u}⟩
  have hc : cofibrations (SimplexCategory ⥤ SmallSimplicialCategory.{u}) =
      (cofibrations (K ⥤ SmallSimplicialCategory.{u})).inverseImage e.functor := by
    rw [hcN']
    exact componentwise (cofibrations SmallSimplicialCategory.{u})
  have hw : weakEquivalences (SimplexCategory ⥤ SmallSimplicialCategory.{u}) =
      (weakEquivalences (K ⥤ SmallSimplicialCategory.{u})).inverseImage e.functor := by
    rw [hwN']
    exact componentwise (weakEquivalences SmallSimplicialCategory.{u})
  have hf : fibrations (SimplexCategory ⥤ SmallSimplicialCategory.{u}) =
      (fibrations (K ⥤ SmallSimplicialCategory.{u})).inverseImage e.functor := by
    rw [hfN']
    ext A B f
    constructor
    · intro h C D g hg
      have hLift := h (e.inverse.map g)
        ⟨fun j ↦ hg.1 (AsSmall.up.obj j), fun j ↦ hg.2 (AsSmall.up.obj j)⟩
      have hLift' := (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).2 hLift
      let eg : Arrow.mk (e.functor.map (e.inverse.map g)) ≅ Arrow.mk g :=
        Arrow.isoMk (e.counitIso.app C) (e.counitIso.app D) (e.counitIso.hom.naturality g).symm
      exact (HasLiftingProperty.iff_of_arrow_iso_left eg _).1 hLift'
    · intro h C D g hg
      apply (e.functor.hasLiftingProperty_iff_of_isEquivalence _ _).1
      exact h (e.functor.map g)
        ⟨fun j ↦ hg.1 (AsSmall.down.obj j), fun j ↦ hg.2 (AsSmall.down.obj j)⟩
  let N : ModelCategory (SimplexCategory ⥤ SmallSimplicialCategory.{u}) :=
    ModelCategory.transport e hc hf hw
  refine ⟨M, N, ⟨hC, hW⟩, ⟨rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
  · refine ⟨fun n ↦ ?_⟩
    have hinit : IsInitial ((⊥_ (SimplexCategory ⥤ SmallSimplicialCategory.{u})).obj n) :=
      IsInitial.isInitialObj ((evaluation SimplexCategory SmallSimplicialCategory.{u}).obj n)
        _ initialIsInitial
    let ea : Arrow.mk ((initial.to cosimplicialThickening.{u}).app n) ≅
        Arrow.mk (initial.to (cosimplicialThickening.{u}.obj n)) :=
      Arrow.isoMk (hinit.uniqueUpToIso initialIsInitial) (Iso.refl _) (hinit.hom_ext _ _)
    rw [(cofibrations SmallSimplicialCategory.{u}).arrow_mk_iso_iff ea]
    have := cosimplicialThickening_obj_cofibrant hC n
    exact (cofibration_iff _).1 inferInstance
  · refine (weakEquivalence_iff cosimplicialAugmentation.{u}).2 fun n ↦ ?_
    rw [hW]
    exact comparisonFunctor_bergnerWeakEquivalence n.len
  · intro n
    exact cosimplicialThickening_relativeLatching_cofibration hC n

/-- In any Reedy model structure on `SimplexCategory ⥤ SmallSimplicialCategory.{u}` whose
cofibrations are the `simplexReedyCategory` relative-latching Bergner cofibrations and whose
weak equivalences are the objectwise Bergner weak equivalences, `ℭ[Δ^•]` is a cofibrant
replacement of `[•]` via `cosimplicialAugmentation`. -/
theorem cosimplicialThickening_reedyCofibrantReplacement
    [ModelCategory SmallSimplicialCategory.{u}]
    (hC : cofibrations SmallSimplicialCategory.{u} =
      weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = JoyalBergner.bergnerWeakEquivalences)
    (R : ModelCategory (SimplexCategory ⥤ SmallSimplicialCategory.{u}))
    (hR :
      (∀ ⦃F G : SimplexCategory ⥤ SmallSimplicialCategory.{u}⦄ (f : F ⟶ G),
        (letI := R; Cofibration f) ↔ ∀ n : SimplexCategory,
          Cofibration (ReedyCategory.relativeLatchingMap f simplexReedyCategory n)) ∧
      (letI := R
       weakEquivalences (SimplexCategory ⥤ SmallSimplicialCategory.{u}) =
         diagramWeakEquivalences SimplexCategory SmallSimplicialCategory.{u})) :
    letI := R
    IsCofibrant cosimplicialThickening.{u} ∧ WeakEquivalence cosimplicialAugmentation.{u} := by
  refine ⟨⟨?_⟩, ?_⟩
  · have hcof : letI := R; Cofibration (initial.to cosimplicialThickening.{u}) :=
      (hR.1 (initial.to cosimplicialThickening.{u})).2 fun n ↦ by
        cases n with
        | mk len => exact cosimplicialThickening_relativeLatching_cofibration hC len
    exact (letI := R; cofibration_iff _).1 hcof
  · let := R
    rw [weakEquivalence_iff, hR.2]
    intro n
    rw [hW]
    exact comparisonFunctor_bergnerWeakEquivalence n.len

end

end HigherToposTheory.CoherentSimplexHomSpaces
