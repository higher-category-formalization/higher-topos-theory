/-
The vertex extraction in `nerve_hom_ext_of_isThin` and the map built in `toNerveOfUnique` adapt
`exists_lift_nerveSubset` (LeanFormalizations/Quasicategories/PosetNerveSubsets.lean),
`isEdgeHomotopic_of_compStruct` follows the gluing of two triangles into a square in the proof of
`exists_edge_of_comparison_hom` (LeanFormalizations/Quasicategories/ArrowHomotopyFull.lean), and
`categoricalEquivalences_nerve_of_unique` follows the proof of `pointProjectionGroupoidSimplex`,
contracting along the walking isomorphism as `contraction` does
(LeanFormalizations/CompleteSegalSpaces/OrdinalGroupoidHorns.lean), all at
8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.MinimalInnerFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import HigherToposTheory.Chapter1.FullSubcategory
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty

/-!
# n-categories

HTT §2.3.4, Definition 2.3.4.1 through Remark 2.3.4.6 (April 9, 2017, printed pp. 106–108,
[PDF pp. 124–126](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=124)).

## The definition

`IsNCategory n C` is indexed by an integer `n`. For `n ≥ -1` it asks for an ∞-category `C`
satisfying the two conditions of Definition 2.3.4.1:

1. two maps `Δⁿ ⟶ C` that are homotopic relative to `∂Δⁿ` are equal;
2. for every `m > n`, two maps `Δᵐ ⟶ C` that agree on `∂Δᵐ` are equal.

The homotopy in (1) is `IsHomotopicRelOver` of §2.3.3 over the point: a cylinder that is constant
on `∂Δⁿ` and whose edge at each vertex is invertible in `C`, which is the explicit description in
the preamble of §2.3.4 (`isHomotopicRelOver_iff_of_isTerminal`). Its other description, as an
equivalence in the fiber of the restriction from `Fun(Δⁿ, C)`, is not compared here. For
`n = -1` condition (1) is empty, as `Δ⁻¹ = ∅` has a single map to `C`.

The source also calls a simplicial set a `(−2)`-category when it is a final object, that is,
isomorphic to `Δ⁰` (`isNCategory_neg_two_iff`). The structure records this in its field for
`n ≤ -2`. The source defines nothing for `n < -2`; there `IsNCategory n C` also means `C ≅ Δ⁰`.
With this convention the notion is invariant under isomorphism (`IsNCategory.of_iso`) and
monotone in `n` (`IsNCategory.of_le`).

## Results

* Example 2.3.4.2: in an `n`-category with `n ≤ -1` each set of simplices has at most one
  element (`IsNCategory.subsingleton_obj`), so a `(−1)`-category is initial or isomorphic to `Δ⁰`
  (`isNCategory_neg_one_iff`).
* Remark 2.3.4.4: `IsNCategory.bijective_boundary_ι_comp`, for every integer `n`.
* Proposition 2.3.4.5: `tfae_isIso_nerveAdjunction_unit`, for the unit of Mathlib's
  `nerveAdjunction`. Nerves are `1`-categories (`isNCategory_one_nerve`), and
  `IsNCategory.isIso_nerveAdjunction_unit` follows the induction of the source. The printed proof
  cites conditions (2) and (3) of Definition 2.3.4.1, meaning the printed conditions (1) and (2).
  On edges, a homotopy relative to `∂Δ¹` amounts to the triangle relating two edges in the
  homotopy category (`exists_compStruct_of_isEdgeHomotopic`, `isEdgeHomotopic_of_compStruct`);
  for surjectivity in dimension `≥ 2` the horn `Λ[n, 1]` is filled in `C`, and the nerve, being
  strict Segal, has unique inner horn fillers.
* Example 2.3.4.3: nerves of partial orders are `0`-categories (`isNCategory_zero_nerve`), a
  `0`-category is isomorphic to the nerve of its vertices ordered by the existence of an edge
  (`IsNCategory.vertexPartialOrder`, `IsNCategory.exists_iso_nerve_vertexPartialOrder`), and the
  nerve identifies `PartOrd` with the full subcategory of `0`-categories
  (`isEquivalence_lift_partOrdNerveFunctor`).
* Remark 2.3.4.6: the nerve of a category with two distinct objects is not a `(−1)`-category
  (`not_isNCategory_neg_one_nerve`). If any two objects are joined by exactly one morphism, the
  nerve and `Δ⁰` are related by maps in the shared test `SSet.categoricalEquivalences`
  (`categoricalEquivalences_nerve_of_unique`). They are then categorical equivalences in the
  printed sense of Definition 1.1.5.14 (`isCategoricalEquivalence_nerve_of_unique` in
  `HigherToposTheory.Chapter4.CategoricalEquivalenceApplications`). The nerve of the walking
  isomorphism is a `1`-category but not a `0`-category (`not_isNCategory_zero_coherentIso`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom leftCylinderEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- HTT Definition 2.3.4.1. A simplicial set `C` is an `n`-category, for an integer `n ≥ -1`,
if it is an ∞-category in which `n`-simplices homotopic relative to their boundary are equal and,
above dimension `n`, simplices with the same boundary are equal. For `n ≤ -2` it means that `C` is
isomorphic to `Δ⁰`, the convention of the source for `n = -2`. -/
structure IsNCategory (n : ℤ) (C : SSet.{u}) : Prop where
  /-- For `n ≤ -2`, `C` is isomorphic to `Δ⁰`. -/
  nonempty_iso_of_le : n ≤ -2 → Nonempty (C ≅ Δ[0])
  /-- `C` is an ∞-category. -/
  quasicategory : C.Quasicategory
  /-- Condition (1): `n`-simplices that are homotopic relative to `∂Δⁿ` are equal. -/
  eq_of_isHomotopicRelOver : ∀ (k : ℕ), (k : ℤ) = n → ∀ σ σ' : Δ[k] ⟶ C,
    IsHomotopicRelOver (terminal.from C) (boundary k).ι ((boundary k).ι ≫ σ)
      (σ ≫ terminal.from C) σ σ' → σ = σ'
  /-- Condition (2): above dimension `n`, simplices with the same boundary are equal. -/
  eq_of_boundary_eq : ∀ (m : ℕ), n < m → ∀ σ σ' : Δ[m] ⟶ C,
    (boundary m).ι ≫ σ = (boundary m).ι ≫ σ' → σ = σ'

variable {n : ℤ} {C D : SSet.{u}}

/-- Being an ∞-category is invariant under isomorphism. -/
private theorem quasicategory_of_iso [C.Quasicategory] (e : C ≅ D) : D.Quasicategory where
  hornFilling' _ _ σ₀ h₀ hₙ := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h₀ hₙ (σ₀ ≫ e.inv)
    exact ⟨σ ≫ e.hom, by rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id,
      Category.comp_id]⟩

/-- A homotopy relative to `A` in `C` is carried by any map `C ⟶ D`. -/
theorem isHomotopicRelOver_map {A B : SSet.{u}} {i : A ⟶ B} {f f' : B ⟶ C}
    (h : IsHomotopicRelOver (terminal.from C) i (i ≫ f) (f ≫ terminal.from C) f f')
    (g : C ⟶ D) :
    IsHomotopicRelOver (terminal.from D) i (i ≫ f ≫ g) (f ≫ g ≫ terminal.from D)
      (f ≫ g) (f' ≫ g) := by
  obtain ⟨F, h₀, h₁, -, hi, hF⟩ := h
  refine ⟨F ≫ g, by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁],
    terminal.hom_ext _ _, by rw [← Category.assoc, hi, Category.assoc, Category.assoc], fun b ↦ ?_⟩
  rw [cylinderEdge_comp]
  exact IsFiberEquivalence.map (g := 𝟙 _) (terminal.hom_ext _ _) (hF b)

/-- Being an `n`-category is invariant under isomorphism. -/
theorem IsNCategory.of_iso (h : IsNCategory n C) (e : C ≅ D) : IsNCategory n D where
  nonempty_iso_of_le hn := (h.nonempty_iso_of_le hn).map fun e' ↦ e.symm ≪≫ e'
  quasicategory := by
    have := h.quasicategory
    exact quasicategory_of_iso e
  eq_of_isHomotopicRelOver k hk σ σ' hσ := by
    have := h.eq_of_isHomotopicRelOver k hk (σ ≫ e.inv) (σ' ≫ e.inv) (by
      simpa only [Category.assoc] using isHomotopicRelOver_map hσ e.inv)
    simpa only [cancel_mono] using this
  eq_of_boundary_eq m hm σ σ' hσ := by
    have := h.eq_of_boundary_eq m hm (σ ≫ e.inv) (σ' ≫ e.inv) (by
      rw [← Category.assoc, hσ, Category.assoc])
    simpa only [cancel_mono] using this

/-! ### The point, the empty simplicial set and (−1)-categories -/

/-- Maps from `Δ[m]` into a terminal simplicial set are unique. -/
private theorem hom_ext_of_isTerminal (hC : IsTerminal C) {m : ℕ} (σ σ' : Δ[m] ⟶ C) : σ = σ' :=
  hC.hom_ext _ _

/-- `Δ⁰` is an `n`-category for every `n`. -/
theorem isNCategory_stdSimplex_zero (n : ℤ) : IsNCategory n (Δ[0] : SSet.{u}) where
  nonempty_iso_of_le _ := ⟨Iso.refl _⟩
  quasicategory := inferInstance
  eq_of_isHomotopicRelOver _ _ σ σ' _ := hom_ext_of_isTerminal stdSimplex.isTerminalObj₀ σ σ'
  eq_of_boundary_eq _ _ σ σ' _ := hom_ext_of_isTerminal stdSimplex.isTerminalObj₀ σ σ'

/-- The convention for `n = -2`: a `(−2)`-category is a simplicial set isomorphic to `Δ⁰`, the
final object of simplicial sets. -/
theorem isNCategory_neg_two_iff : IsNCategory (-2) C ↔ Nonempty (C ≅ Δ[0]) :=
  ⟨fun h ↦ h.nonempty_iso_of_le le_rfl, fun ⟨e⟩ ↦ (isNCategory_stdSimplex_zero _).of_iso e.symm⟩

/-- Every simplex has a vertex. -/
private theorem isEmpty_obj_of_isEmpty_zero (h : IsEmpty (C _⦋0⦌)) (m : ℕ) :
    IsEmpty (C _⦋m⦌) :=
  ⟨fun x ↦ h.false (C.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op x)⟩

/-- A simplicial set is initial exactly when it has no vertices. -/
theorem nonempty_isInitial_iff_isEmpty : Nonempty (IsInitial C) ↔ IsEmpty (C _⦋0⦌) := by
  constructor
  · rintro ⟨hC⟩
    refine ⟨fun x ↦ ?_⟩
    have := ((hC.to (∂Δ[0] : SSet.{u})).app _ x).2
    simp only [boundary_zero] at this
    exact this
  · intro h
    exact ⟨SSet.isInitialOfNotNonempty (X := C) (fun ⟨x⟩ ↦ h.false x)⟩

/-- A simplicial set without vertices is an `n`-category for every `n ≥ -1`. -/
theorem isNCategory_of_isEmpty (h : IsEmpty (C _⦋0⦌)) (hn : -1 ≤ n) : IsNCategory n C where
  nonempty_iso_of_le hn' := absurd (hn.trans hn') (by decide)
  quasicategory := ⟨fun _ _ σ₀ _ _ ↦ (h.false (σ₀.app _ (horn.const _ _ 0 (op ⦋0⦌)))).elim⟩
  eq_of_isHomotopicRelOver _ _ σ _ _ := (h.false (σ.app _ (stdSimplex.obj₀Equiv.symm 0))).elim
  eq_of_boundary_eq _ _ σ _ _ := (h.false (σ.app _ (stdSimplex.obj₀Equiv.symm 0))).elim

/-- In an `n`-category with `n ≤ -1`, maps from a standard simplex are determined by their
dimension: there is at most one. -/
private theorem IsNCategory.subsingleton_hom (h : IsNCategory n C) (hn : n ≤ -1) (m : ℕ) :
    Subsingleton (Δ[m] ⟶ C) := by
  induction m with
  | zero => exact ⟨fun σ σ' ↦ h.eq_of_boundary_eq 0 (by omega) σ σ' (boundary.hom_ext₀)⟩
  | succ m ih =>
    refine ⟨fun σ σ' ↦ h.eq_of_boundary_eq (m + 1) (by omega) σ σ' (boundary.hom_ext fun i ↦ ?_)⟩
    exact Subsingleton.elim _ _

/-- HTT Example 2.3.4.2. An `n`-category with `n ≤ -1` has at most one simplex in each
dimension. -/
theorem IsNCategory.subsingleton_obj (h : IsNCategory n C) (hn : n ≤ -1) (m : ℕ) :
    Subsingleton (C _⦋m⦌) :=
  have := h.subsingleton_hom hn m
  SSet.yonedaEquiv.symm.injective.subsingleton

/-- A simplicial set with a vertex and at most one simplex in each dimension is isomorphic to
`Δ⁰`. -/
private theorem nonempty_iso_stdSimplex_zero (x : C _⦋0⦌) (h : ∀ m : ℕ, Subsingleton (C _⦋m⦌)) :
    Nonempty (C ≅ Δ[0]) := by
  have : IsIso (stdSimplex.isTerminalObj₀.from C) := by
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨m⟩
    induction m using SimplexCategory.rec with | _ m => ?_
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦
      ⟨C.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op x, ?_⟩⟩
    have : Subsingleton (Δ[m] ⟶ (Δ[0] : SSet.{u})) := ⟨stdSimplex.isTerminalObj₀.hom_ext⟩
    exact SSet.yonedaEquiv.symm.injective (Subsingleton.elim _ _)
  exact ⟨asIso (stdSimplex.isTerminalObj₀.from C)⟩

/-- HTT Example 2.3.4.2. Up to isomorphism the `(−1)`-categories are the empty simplicial set
and `Δ⁰`. -/
theorem isNCategory_neg_one_iff :
    IsNCategory (-1) C ↔ Nonempty (IsInitial C) ∨ Nonempty (C ≅ Δ[0]) := by
  constructor
  · intro h
    rw [nonempty_isInitial_iff_isEmpty]
    by_cases hC : IsEmpty (C _⦋0⦌)
    · exact Or.inl hC
    · obtain ⟨x⟩ := not_isEmpty_iff.1 hC
      exact Or.inr (nonempty_iso_stdSimplex_zero x (h.subsingleton_obj le_rfl))
  · rintro (h | h)
    · exact isNCategory_of_isEmpty (nonempty_isInitial_iff_isEmpty.1 h) le_rfl
    · obtain ⟨e⟩ := h
      exact (isNCategory_stdSimplex_zero _).of_iso e.symm

/-! ### Monotonicity -/

/-- A homotopy relative to a subcomplex does not move its restriction there. -/
private theorem comp_eq_of_isHomotopicRelOver {A B X S : SSet.{u}} {p : X ⟶ S} {i : A ⟶ B}
    {v : B ⟶ S} {f f' : B ⟶ X} (h : IsHomotopicRelOver p i (i ≫ f) v f f') :
    i ≫ f' = i ≫ f := by
  obtain ⟨F, -, h₁, -, hi, -⟩ := h
  rw [← h₁, ← Category.assoc, ← ι₁_comp, Category.assoc, hi, ← Category.assoc, ι₁_fst,
    Category.id_comp]

/-- An `n`-category is an `m`-category for every `m ≥ n`. For `m > n` condition (1) at `m`
follows from condition (2), since simplices homotopic relative to the boundary have the same
boundary. -/
theorem IsNCategory.of_le {m : ℤ} (h : IsNCategory n C) (hnm : n ≤ m) : IsNCategory m C := by
  by_cases hn : n ≤ -2
  · obtain ⟨e⟩ := h.nonempty_iso_of_le hn
    exact (isNCategory_stdSimplex_zero m).of_iso e.symm
  refine ⟨fun hm ↦ absurd (hnm.trans hm) hn, h.quasicategory, fun k hk σ σ' hσ ↦ ?_,
    fun k hk ↦ h.eq_of_boundary_eq k (by omega)⟩
  rcases hnm.lt_or_eq with hnm | rfl
  · exact (h.eq_of_boundary_eq k (by omega) σ σ' (comp_eq_of_isHomotopicRelOver hσ).symm)
  · exact h.eq_of_isHomotopicRelOver k hk σ σ' hσ

/-! ### Remark 2.3.4.4 -/

/-- Every horn lies in the boundary. -/
private theorem horn_le_boundary (k : ℕ) (i : Fin (k + 1)) :
    Λ[k, i] ≤ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex) := by
  rw [horn_eq_iSup]
  exact iSup_le fun j ↦ face_singleton_compl_le_boundary j.1

/-- The boundary of the face `i` of `Δ[k + 2]` lies in the horn `Λ[k + 2, i]`. -/
private theorem range_boundary_δ_le_horn (k : ℕ) (i : Fin (k + 3)) :
    Subcomplex.range ((∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).ι ≫ stdSimplex.δ i) ≤
      Λ[k + 2, i] := by
  rintro ⟨d⟩ _ ⟨⟨x, hx⟩, rfl⟩
  induction d using SimplexCategory.rec with | _ d => ?_
  rw [mem_boundary_iff_notMem_range] at hx
  obtain ⟨j, hj⟩ := hx
  rw [mem_horn_iff_notMem_range]
  refine ⟨i.succAbove j, Fin.succAbove_ne _ _, ?_⟩
  rintro ⟨a, ha⟩
  exact hj ⟨a, Fin.succAbove_right_injective ha⟩

/-- HTT Remark 2.3.4.4. In an `n`-category, for `m > n + 1` every map `∂Δᵐ ⟶ C` extends uniquely
to `Δᵐ`. -/
theorem IsNCategory.bijective_boundary_ι_comp (h : IsNCategory n C) {m : ℕ} (hm : n + 1 < m) :
    Function.Bijective (fun σ : Δ[m] ⟶ C ↦ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ) := by
  refine ⟨fun σ σ' hσ ↦ h.eq_of_boundary_eq m (by omega) σ σ' hσ, fun f₀ ↦ ?_⟩
  match m, hm, f₀ with
  | 0, hm, f₀ =>
    obtain ⟨e⟩ := h.nonempty_iso_of_le (by omega)
    exact ⟨e.inv, boundary.hom_ext₀⟩
  | 1, hm, f₀ =>
    have := h.subsingleton_hom (by omega) 0
    exact ⟨stdSimplex.σ 0 ≫ boundary.ι 0 ≫ f₀, boundary.hom_ext fun _ ↦ Subsingleton.elim _ _⟩
  | k + 2, hm, f₀ =>
    have := h.quasicategory
    let ι' : (Λ[k + 2, 1] : SSet.{u}) ⟶ ∂Δ[k + 2] := Subcomplex.homOfLE (horn_le_boundary _ _)
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (n := k + 2) (i := 1)
      (by simp) (by simp [Fin.lt_def]) (ι' ≫ f₀)
    refine ⟨σ, boundary.hom_ext fun j ↦ ?_⟩
    by_cases hj : j = 1
    · subst hj
      let β : (∂Δ[k + 1] : SSet.{u}) ⟶ Λ[k + 2, 1] :=
        Subcomplex.lift _ (range_boundary_δ_le_horn k 1)
      have hβ : β ≫ ι' = (∂Δ[k + 1]).ι ≫ boundary.ι 1 := by
        rw [← cancel_mono (∂Δ[k + 2]).ι]
        simp [β, ι']
      have := h.eq_of_boundary_eq (k + 1) (by omega) (stdSimplex.δ 1 ≫ σ) (boundary.ι 1 ≫ f₀) (by
        rw [← Category.assoc _ (boundary.ι 1), ← hβ, Category.assoc, hσ, ← Category.assoc,
          ← Category.assoc]
        congr 1)
      simpa using this
    · have : boundary.ι j = horn.ι 1 j hj ≫ ι' := by
        rw [← cancel_mono (∂Δ[k + 2]).ι]
        simp [ι']
      rw [boundary.ι_ι_assoc, ← horn.ι_ι_assoc, ← hσ, this, Category.assoc]

/-! ### Homotopies between edges relative to their endpoints -/

/-- The vertex `i` of `Δ¹`, as a vertex of `∂Δ¹`. -/
private def boundaryOneVertex (i : Fin 2) : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by simp [boundary_obj_eq_univ]⟩

/-- The source of an edge is its value at the vertex `0` of `Δ¹`. -/
private theorem yonedaEquiv_symm_app_zero {X : SSet.{u}} (s : X _⦋1⦌) :
    (SSet.yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm 0) = X.δ 1 s := by
  rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0), ← SSet.yonedaEquiv_comp,
    ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]

/-- The target of an edge is its value at the vertex `1` of `Δ¹`. -/
private theorem yonedaEquiv_symm_app_one {X : SSet.{u}} (s : X _⦋1⦌) :
    (SSet.yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm 1) = X.δ 0 s := by
  rw [← SSet.yonedaEquiv_const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 1), ← SSet.yonedaEquiv_comp,
    ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]

/-- Maps out of `∂Δ[n + 1] ⊗ Y` are determined by their restrictions to the faces. -/
private theorem boundary_whiskerRight_hom_ext {n : ℕ} {Y Z : SSet.{u}}
    {G H : (∂Δ[n + 1] : SSet.{u}) ⊗ Y ⟶ Z}
    (h : ∀ i : Fin (n + 2), (boundary.ι i ▷ Y) ≫ G = (boundary.ι i ▷ Y) ≫ H) : G = H := by
  ext m ⟨⟨x, hx⟩, y⟩
  simp only [boundary_eq_iSup, stdSimplex.face_singleton_compl, Subfunctor.iSup_obj,
    Set.mem_iUnion, Subcomplex.mem_ofSimplex_obj_iff, op_unop] at hx
  obtain ⟨i, ⟨z, rfl⟩⟩ := hx
  exact ConcreteCategory.congr_hom (congr_app (h i) m)
    ((stdSimplex.objEquiv.symm z, y) : ((Δ[n] : SSet.{u}) ⊗ Y).obj m)

/-- The homotopy relation of HTT §2.3.4 between two edges with the same endpoints, relative to
`∂Δ¹`. -/
private abbrev IsEdgeHomotopic {X : SSet.{u}} {x y : X _⦋0⦌} (e e' : Edge x y) : Prop :=
  IsHomotopicRelOver (terminal.from X) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
    ((∂Δ[1]).ι ≫ SSet.yonedaEquiv.symm e.edge) (SSet.yonedaEquiv.symm e.edge ≫ terminal.from X)
    (SSet.yonedaEquiv.symm e.edge) (SSet.yonedaEquiv.symm e'.edge)

open LeanFormalizations.Quasicategories.SimplicialSquareGluing in
/-- A homotopy relative to `∂Δ¹` from `e` to `e'` splits along the diagonal of the square into
two triangles: one exhibits the diagonal as `e` followed by an identity, the other as an
identity followed by `e'`. -/
private theorem exists_compStruct_of_isEdgeHomotopic {X : SSet.{u}} {x y : X _⦋0⦌}
    {e e' : Edge x y} (h : IsEdgeHomotopic e e') :
    ∃ d : Edge x y, Nonempty (Edge.CompStruct e (.id y) d) ∧
      Nonempty (Edge.CompStruct (.id x) e' d) := by
  obtain ⟨F, h₀, h₁, -, hi, -⟩ := h
  let t10 := triangle10 ≫ F
  let t01 := triangle01 ≫ F
  have ht : stdSimplex.δ 1 ≫ t10 = stdSimplex.δ 1 ≫ t01 := by
    simp only [t10, t01, ← Category.assoc, δ₁_triangle10, δ₁_triangle01]
  have hF : F = glue t10 t01 ht := glue_unique _ _ _ F rfl rfl
  have vertical (i : Fin 2) : SSet.yonedaEquiv (leftCylinderEndpoint i Δ[1] ≫ F) =
      X.σ 0 ((SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm i)) := by
    change cylinderEdge F ((∂Δ[1]).ι.app _ (boundaryOneVertex i)) = _
    rw [← cylinderEdge_whiskerRight, hi, cylinderEdge_fst]
    rfl
  let s10 := SSet.yonedaEquiv t10
  let s01 := SSet.yonedaEquiv t01
  have h10₂ : X.δ 2 s10 = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horizontal0_glue t10 t01 ht, ← hF, h₀,
      Equiv.apply_symm_apply]
  have h10₀ : X.δ 0 s10 = (Edge.id y).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← vertical1_glue t10 t01 ht, ← hF, vertical,
      yonedaEquiv_symm_app_one, e.tgt_eq, Edge.id_edge]
  have h01₂ : X.δ 2 s01 = (Edge.id x).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← vertical0_glue t10 t01 ht, ← hF, vertical,
      yonedaEquiv_symm_app_zero, e.src_eq, Edge.id_edge]
  have h01₀ : X.δ 0 s01 = e'.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horizontal1_glue t10 t01 ht, ← hF, h₁,
      Equiv.apply_symm_apply]
  have h₁₁ : X.δ 1 s10 = X.δ 1 s01 := by
    simp only [s10, s01, ← stdSimplex.yonedaEquiv_δ_comp, ht]
  let d : Edge x y := Edge.mk (X.δ 1 s10)
    ((SSet.δ_comp_δ_self_apply (i := (1 : Fin 2)) s10).trans (h10₂ ▸ e.src_eq))
    ((SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) s10).symm.trans (h10₀ ▸ (Edge.id y).tgt_eq))
  exact ⟨d, ⟨Edge.CompStruct.mk s10 h10₂ h10₀ rfl⟩, ⟨Edge.CompStruct.mk s01 h01₂ h01₀ h₁₁.symm⟩⟩

/-- `Δ⁰ ⊗ Y ≅ Y`: maps out of `Δ⁰ ⊗ Y` are determined after precomposing with the section of the
projection. -/
private theorem stdSimplex_zero_tensor_hom_ext {Y Z : SSet.{u}} {G H : (Δ[0] : SSet.{u}) ⊗ Y ⟶ Z}
    (h : lift (stdSimplex.isTerminalObj₀.from Y) (𝟙 Y) ≫ G =
      lift (stdSimplex.isTerminalObj₀.from Y) (𝟙 Y) ≫ H) : G = H := by
  have : IsIso (lift (stdSimplex.isTerminalObj₀.from Y) (𝟙 Y)) :=
    ⟨snd _ _, by simp,
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)⟩
  simpa only [cancel_epi] using h

/-- Restricting a map `F : Δ¹ ⊗ Δ¹ ⟶ X` along a face of `∂Δ¹ ⊗ Δ¹`, after the section of the
projection `Δ⁰ ⊗ Δ¹ ⟶ Δ¹`. -/
private theorem lift_whiskerRight_boundary_ι {X : SSet.{u}} (i : Fin 2)
    (F : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1]) ≫ boundary.ι i ▷ Δ[1] ≫
      (∂Δ[1]).ι ▷ Δ[1] ≫ F =
      lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ i) (𝟙 _) ≫ F := by
  rw [← Category.assoc (boundary.ι i ▷ Δ[1]), ← MonoidalCategory.comp_whiskerRight, boundary.ι_ι,
    ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight]

/-- The degenerate edge at `x`, as a map `Δ¹ ⟶ X`, is constant. -/
private theorem yonedaEquiv_symm_σ_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (X.σ 0 x) = SSet.const x := by
  rw [← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

open LeanFormalizations.Quasicategories.SimplicialSquareGluing in
/-- Conversely, a triangle exhibiting `e'` as `e` followed by an identity gives a homotopy
relative to `∂Δ¹` from `e` to `e'`: glue it to the degenerate triangle on `e'`. -/
private theorem isEdgeHomotopic_of_compStruct {X : SSet.{u}} {x y : X _⦋0⦌} {e e' : Edge x y}
    (c : Edge.CompStruct e (.id y) e') : IsEdgeHomotopic e e' := by
  let t10 := SSet.yonedaEquiv.symm c.simplex
  let t01 := SSet.yonedaEquiv.symm (X.σ 0 e'.edge)
  have ht : stdSimplex.δ 1 ≫ t10 = stdSimplex.δ 1 ≫ t01 := by
    simp only [t10, t01, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁]
    exact congrArg _ (SSet.δ_comp_σ_succ_apply (0 : Fin 2) e'.edge).symm
  have vertical0 : leftCylinderEndpoint 0 Δ[1] ≫ glue t10 t01 ht = SSet.const x := by
    have h₂ : X.δ 2 (X.σ 0 e'.edge) = X.σ 0 (X.δ 1 e'.edge) :=
      SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e'.edge
    rw [vertical0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, h₂, e'.src_eq,
      yonedaEquiv_symm_σ_zero]
  have vertical1 : leftCylinderEndpoint 1 Δ[1] ≫ glue t10 t01 ht = SSet.const y := by
    rw [vertical1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀, Edge.id_edge,
      yonedaEquiv_symm_σ_zero]
  have hi : (∂Δ[1]).ι ▷ Δ[1] ≫ glue t10 t01 ht =
      fst _ _ ≫ (∂Δ[1]).ι ≫ SSet.yonedaEquiv.symm e.edge := by
    refine boundary_whiskerRight_hom_ext fun i ↦ stdSimplex_zero_tensor_hom_ext ?_
    rw [lift_whiskerRight_boundary_ι, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      CartesianMonoidalCategory.lift_fst_assoc, boundary.ι_ι_assoc]
    match i with
    | 0 =>
      rw [stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.const_comp, yonedaEquiv_symm_app_one,
        e.tgt_eq]
      exact vertical1
    | 1 =>
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.const_comp, yonedaEquiv_symm_app_zero,
        e.src_eq]
      exact vertical0
  refine ⟨glue t10 t01 ht, ?_, ?_, terminal.hom_ext _ _, hi, fun b ↦ ?_⟩
  · rw [horizontal0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂]
  · have h₀ : X.δ 0 (X.σ 0 e'.edge) = e'.edge := SSet.δ_comp_σ_self_apply (0 : Fin 2) e'.edge
    rw [horizontal1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, h₀]
  · have hb : b = (∂Δ[1]).ι.app _ ⟨b, by simp [boundary_obj_eq_univ]⟩ := rfl
    rw [hb, ← cylinderEdge_whiskerRight, hi, cylinderEdge_fst]
    exact isFiberEquivalence_σ _ _

/-- A homotopy relative to `∂Δ¹` between two maps `Δ¹ ⟶ X` is a homotopy between two edges with
the same endpoints. -/
private theorem exists_isEdgeHomotopic {X : SSet.{u}} {σ σ' : Δ[1] ⟶ X}
    (h : IsHomotopicRelOver (terminal.from X) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
      ((∂Δ[1]).ι ≫ σ) (σ ≫ terminal.from X) σ σ') :
    ∃ (x y : X _⦋0⦌) (e e' : Edge x y), σ = SSet.yonedaEquiv.symm e.edge ∧
      σ' = SSet.yonedaEquiv.symm e'.edge ∧ IsEdgeHomotopic e e' := by
  have hb := comp_eq_of_isHomotopicRelOver h
  have face (i : Fin 2) : X.δ i (SSet.yonedaEquiv σ') = X.δ i (SSet.yonedaEquiv σ) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι,
      Category.assoc, Category.assoc, hb]
  let e := Edge.mk' (SSet.yonedaEquiv σ)
  let e' : Edge (X.δ 1 (SSet.yonedaEquiv σ)) (X.δ 0 (SSet.yonedaEquiv σ)) :=
    Edge.mk (SSet.yonedaEquiv σ') (face 1) (face 0)
  have hσ : σ = SSet.yonedaEquiv.symm e.edge := (Equiv.symm_apply_apply _ _).symm
  have hσ' : σ' = SSet.yonedaEquiv.symm e'.edge := (Equiv.symm_apply_apply _ _).symm
  refine ⟨_, _, e, e', hσ, hσ', ?_⟩
  dsimp only [IsEdgeHomotopic]
  rw [← hσ, ← hσ']
  exact h

/-! ### Nerves -/

/-- Maps into the nerve of a thin category are determined by their values on vertices. -/
private theorem nerve_hom_ext_of_isThin {E : Type u} [Category.{v} E] [Quiver.IsThin E]
    {K : SSet.{max u v}} {φ ψ : K ⟶ nerve E} (h : ∀ v : K _⦋0⦌, φ.app _ v = ψ.app _ v) : φ = ψ := by
  ext ⟨d⟩ x i
  induction d using SimplexCategory.rec with | _ d => ?_
  have vertex (φ : K ⟶ nerve E) : (φ.app _ x).obj i =
      (φ.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x)).obj 0 := by
    rw [NatTrans.naturality_apply]
    rfl
  exact (vertex φ).trans ((congrArg (fun t : (nerve E) _⦋0⦌ ↦ t.obj 0) (h _)).trans
    (vertex ψ).symm)

/-- In a strict Segal simplicial set, such as a nerve, two simplices agreeing on an inner horn
are equal, inner horn fillers being unique. -/
private theorem eq_of_horn_ι_comp_eq {X : SSet.{u}} [X.IsStrictSegal] {k : ℕ} {i : Fin (k + 3)}
    (h₀ : 0 < i) (hₙ : i < Fin.last (k + 2)) {g g' : Δ[k + 2] ⟶ X}
    (h : Λ[k + 2, i].ι ≫ g = Λ[k + 2, i].ι ≫ g') : g = g' :=
  (strictSegal_existsUnique_innerHornFiller (StrictSegal.ofIsStrictSegal X) h₀ hₙ _).unique rfl
    h.symm

/-- In a strict Segal simplicial set, simplices of dimension at least two are determined by their
boundaries. -/
private theorem eq_of_boundary_ι_comp_eq {X : SSet.{u}} [X.IsStrictSegal] {k : ℕ}
    {g g' : Δ[k + 2] ⟶ X} (h : (∂Δ[k + 2]).ι ≫ g = (∂Δ[k + 2]).ι ≫ g') : g = g' := by
  refine eq_of_horn_ι_comp_eq (i := 1) (by simp) (by simp [Fin.lt_def]) ?_
  rw [← Subcomplex.homOfLE_ι (horn_le_boundary (k + 2) 1), Category.assoc, Category.assoc, h]

/-- HTT Proposition 2.3.4.5, (2) ⇒ (3): the nerve of a category is a `1`-category. -/
theorem isNCategory_one_nerve (E : Type u) [Category.{v} E] : IsNCategory 1 (nerve E) where
  nonempty_iso_of_le h := absurd h (by decide)
  quasicategory := inferInstance
  eq_of_isHomotopicRelOver k hk σ σ' h := by
    obtain rfl : k = 1 := by omega
    obtain ⟨x, y, e, e', rfl, rfl, h⟩ := exists_isEdgeHomotopic h
    obtain ⟨d, ⟨c⟩, ⟨c'⟩⟩ := exists_compStruct_of_isEdgeHomotopic h
    have h₁ := nerve.homEquiv_comp c
    have h₂ := nerve.homEquiv_comp c'
    rw [show nerve.homEquiv (Edge.id y) = 𝟙 _ from nerve.homEquiv_id y, Category.comp_id] at h₁
    rw [show nerve.homEquiv (Edge.id x) = 𝟙 _ from nerve.homEquiv_id x, Category.id_comp] at h₂
    rw [nerve.homEquiv.injective (h₁.trans h₂.symm)]
  eq_of_boundary_eq m hm σ σ' h := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    exact eq_of_boundary_ι_comp_eq h

/-- HTT Example 2.3.4.3: the nerve of a partially ordered set is a `0`-category. -/
theorem isNCategory_zero_nerve (P : Type u) [PartialOrder P] : IsNCategory 0 (nerve P) where
  nonempty_iso_of_le h := absurd h (by decide)
  quasicategory := inferInstance
  eq_of_isHomotopicRelOver k hk σ σ' h := by
    obtain rfl : k = 0 := by omega
    exact (isMinimalQuasicategory_nerve P).2 0 σ σ' h
  eq_of_boundary_eq m hm σ σ' h := by
    refine nerve_hom_ext_of_isThin fun v ↦ ?_
    have hv : v ∈ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj _ := by
      rw [boundary_obj_eq_univ 0 m (by omega)]
      trivial
    exact ConcreteCategory.congr_hom (congr_app h _) ⟨v, hv⟩

/-! ### The unit of the nerve adjunction in low degrees -/

/-- The objects of the unit image of a simplex are the objects of its vertices. -/
private theorem nerveAdjunction_unit_obj {S : SSet.{u}} {d : ℕ} (x : S _⦋d⦌) (i : Fin (d + 1)) :
    ((nerveAdjunction.unit.app S).app (op ⦋d⦌) x).obj i =
      SSet.HomotopyCategory.mk (S.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x) := by
  have h := congrArg nerveEquiv
    ((nerveAdjunction.unit.app S).naturality_apply (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op x)
  exact h.symm.trans (nerveAdjunction_unit_vertex _)

/-- The homotopy category of `Δ¹` is thin. -/
private theorem subsingleton_hom_homotopyCategory_stdSimplex_one
    (a b : (Δ[1] : SSet.{u}).HomotopyCategory) : Subsingleton (a ⟶ b) := by
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
  congr 1
  apply Edge.ext
  refine stdSimplex.ext _ _ fun j ↦ ?_
  match j with
  | 0 => exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) (e.src_eq.trans e'.src_eq.symm)
  | 1 => exact congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ v 0) (e.tgt_eq.trans e'.tgt_eq.symm)

/-- At degree one the unit of the nerve adjunction sends an edge to its morphism in the homotopy
category. Naturality reduces this to `Δ¹`, whose homotopy category is thin. -/
private theorem nerveAdjunction_unit_edge {S : SSet.{u}} (s : S _⦋1⦌) :
    (nerveAdjunction.unit.app S).app (op ⦋1⦌) s =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk (Edge.mk' s)) := by
  let ι : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let p : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm s
  have hp : p.app _ ι = s := SSet.yonedaEquiv_symm_app_id s
  have hΔ : (nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) ι =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk (Edge.mk' ι)) := by
    have := subsingleton_hom_homotopyCategory_stdSimplex_one.{u}
    refine ComposableArrows.ext₁ ?_ ?_ (Subsingleton.elim _ _)
    · refine (nerveAdjunction_unit_obj ι 0).trans ?_
      rw [← SimplexCategory.δ_one_eq_const]
      rfl
    · refine (nerveAdjunction_unit_obj ι 1).trans ?_
      rw [← SimplexCategory.δ_zero_eq_const]
      rfl
  have nat : (nerveAdjunction.unit.app S).app (op ⦋1⦌) (p.app _ ι) =
      (nerveMap (SSet.mapHomotopyCategory p)).app (op ⦋1⦌)
        ((nerveAdjunction.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌) ι) :=
    ConcreteCategory.congr_hom (congr_app (nerveAdjunction.unit.naturality p) (op ⦋1⦌)) ι
  rw [hp, hΔ, nerveMap_app_mk₁, SSet.mapHomotopyCategory_map_homMk] at nat
  rw [nat]
  apply ComposableArrows.arrowEquiv.injective
  exact Truncated.HomotopyCategory.congr_arrowMk_homMk ((Edge.mk' ι).map p).toTruncated
    (Edge.mk' s).toTruncated hp

/-! ### Proposition 2.3.4.5 -/

/-- Bijectivity of a map of simplicial sets on `k`-simplices, in terms of maps from `Δ[k]`. -/
private theorem bijective_comp_iff {X Y : SSet.{u}} (f : X ⟶ Y) (k : ℕ) :
    Function.Bijective (fun σ : Δ[k] ⟶ X ↦ σ ≫ f) ↔ Function.Bijective (f.app (op ⦋k⦌)) := by
  have : (fun σ : Δ[k] ⟶ X ↦ σ ≫ f) =
      SSet.yonedaEquiv.symm ∘ (f.app (op ⦋k⦌) : X _⦋k⦌ → Y _⦋k⦌) ∘ SSet.yonedaEquiv := by
    funext σ
    simp [← SSet.yonedaEquiv_comp]
  rw [this, Equiv.comp_bijective, Equiv.bijective_comp]

/-- The unit of the nerve adjunction is bijective on vertices. -/
private theorem bijective_nerveAdjunction_unit_zero (S : SSet.{u}) :
    Function.Bijective ((nerveAdjunction.unit.app S).app (op ⦋0⦌)) := by
  refine ⟨fun x y hxy ↦ ?_, fun t ↦ ⟨SSet.HomotopyCategory.objEquiv (nerveEquiv t), ?_⟩⟩
  · have := congrArg nerveEquiv hxy
    rw [nerveAdjunction_unit_vertex, nerveAdjunction_unit_vertex] at this
    exact SSet.HomotopyCategory.objEquiv.symm.injective this
  · apply nerveEquiv.injective
    rw [nerveAdjunction_unit_vertex]
    exact SSet.HomotopyCategory.objEquiv.symm_apply_apply _

/-- HTT Proposition 2.3.4.5, (3) ⇒ (1): for a `1`-category `S` the unit `S ⟶ N(hS)` is an
isomorphism. The proof is the induction of the source on the dimension of simplices. -/
theorem IsNCategory.isIso_nerveAdjunction_unit {S : SSet.{u}} (h : IsNCategory 1 S) :
    IsIso (nerveAdjunction.unit.app S) := by
  have := h.quasicategory
  let u : S ⟶ nerve S.HomotopyCategory := nerveAdjunction.unit.app S
  have h₀ := bijective_nerveAdjunction_unit_zero S
  have hu (s : S _⦋1⦌) : u.app (op ⦋1⦌) s =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk (Edge.mk' s)) :=
    nerveAdjunction_unit_edge s
  -- Edges: two edges with the same image have the same endpoints and are homotopic relative
  -- to `∂Δ¹`; every arrow of the homotopy category is represented by an edge.
  have h₁ : Function.Bijective (u.app (op ⦋1⦌)) := by
    refine ⟨fun s s' hss' ↦ ?_, fun t ↦ ?_⟩
    · have face (i : Fin 2) : S.δ i s' = S.δ i s := by
        apply h₀.1
        change u.app _ (S.map (SimplexCategory.δ i).op s') =
          u.app _ (S.map (SimplexCategory.δ i).op s)
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hss']
      let e := Edge.mk' s
      let e' : Edge (S.δ 1 s) (S.δ 0 s) := Edge.mk s' (face 1) (face 0)
      have hee' : SSet.HomotopyCategory.homMk e = SSet.HomotopyCategory.homMk e' := by
        rw [← Arrow.mk_inj]
        have := congrArg ComposableArrows.arrowEquiv hss'
        rw [hu, hu] at this
        exact this.trans (Truncated.HomotopyCategory.congr_arrowMk_homMk
          (Edge.mk' s').toTruncated e'.toTruncated rfl)
      obtain ⟨c⟩ := compStruct_of_homMk_comp_eq (e := e) (f := .id _)
        (g := e') (by rw [SSet.HomotopyCategory.homMk_id, Category.comp_id, hee'])
      have := h.eq_of_isHomotopicRelOver 1 rfl _ _ (isEdgeHomotopic_of_compStruct c)
      exact SSet.yonedaEquiv.symm.injective this
    · obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective t
      obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
      refine ⟨e.edge, (hu _).trans ?_⟩
      apply ComposableArrows.arrowEquiv.injective
      exact Truncated.HomotopyCategory.congr_arrowMk_homMk (Edge.mk' e.edge).toTruncated
        e.toTruncated rfl
  -- Higher simplices: injectivity from condition (2) of Definition 2.3.4.1 and surjectivity by
  -- filling the inner horn `Λ[k + 2, 1]` in `S`; the nerve has unique inner horn fillers.
  have step (k : ℕ) (hk : Function.Bijective (fun σ : Δ[k] ⟶ S ↦ σ ≫ u))
      (hk₁ : Function.Bijective (fun σ : Δ[k + 1] ⟶ S ↦ σ ≫ u)) :
      Function.Bijective (fun σ : Δ[k + 2] ⟶ S ↦ σ ≫ u) := by
    refine ⟨fun σ σ' hσσ' ↦ ?_, fun τ ↦ ?_⟩
    · refine h.eq_of_boundary_eq (k + 2) (by omega) σ σ' (boundary.hom_ext fun i ↦ ?_)
      rw [boundary.ι_ι_assoc, boundary.ι_ι_assoc]
      apply hk₁.1
      dsimp only at hσσ' ⊢
      rw [Category.assoc, Category.assoc, hσσ']
    · let g := Function.surjInv hk₁.2
      have hg (t : Δ[k + 1] ⟶ nerve S.HomotopyCategory) : g t ≫ u = t :=
        Function.surjInv_eq hk₁.2 t
      let f : ∀ (j : Fin (k + 3)) (_ : j ≠ 1), Δ[k + 1] ⟶ S := fun j _ ↦ g (stdSimplex.δ j ≫ τ)
      have hτ := horn.IsCompatible.of_hom (n := k + 1) (i := 1) (Λ[k + 2, 1].ι ≫ τ)
      have hf : horn.IsCompatible f := by
        rw [horn.isCompatible_iff] at hτ ⊢
        intro j j' hj hj' hjj'
        apply hk.1
        dsimp only [f]
        rw [Category.assoc, Category.assoc, hg, hg]
        simpa only [horn.ι_ι_assoc] using hτ j j' hj hj' hjj'
      obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (n := k + 2) (i := 1)
        (by simp) (by simp [Fin.lt_def]) hf.desc
      refine ⟨σ, eq_of_horn_ι_comp_eq (i := 1) (by simp) (by simp [Fin.lt_def]) ?_⟩
      refine horn.hom_ext' fun j hj ↦ ?_
      dsimp only
      rw [← Category.assoc (Λ[k + 2, 1]).ι σ u, ← hσ, ← Category.assoc,
        horn.IsCompatible.ι_desc, hg, horn.ι_ι_assoc]
  have all (k : ℕ) : Function.Bijective (fun σ : Δ[k] ⟶ S ↦ σ ≫ u) ∧
      Function.Bijective (fun σ : Δ[k + 1] ⟶ S ↦ σ ≫ u) := by
    induction k with
    | zero => exact ⟨(bijective_comp_iff u 0).2 h₀, (bijective_comp_iff u 1).2 h₁⟩
    | succ k ih => exact ⟨ih.2, step k ih.1 ih.2⟩
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨k⟩
  induction k using SimplexCategory.rec with | _ k => ?_
  rw [isIso_iff_bijective]
  exact (bijective_comp_iff u k).1 (all k).1

/-- HTT Proposition 2.3.4.5. For a simplicial set `S` the following are equivalent: the unit
`S ⟶ N(hS)` of the nerve adjunction is an isomorphism; `S` is isomorphic to the nerve of a small
category; `S` is a `1`-category. -/
theorem tfae_isIso_nerveAdjunction_unit (S : SSet.{u}) :
    List.TFAE [IsIso (nerveAdjunction.unit.app S),
      ∃ (E : Type u) (_ : SmallCategory E), Nonempty (S ≅ nerve E),
      IsNCategory 1 S] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨S.HomotopyCategory, inferInstance, ⟨@asIso _ _ _ _ (nerveAdjunction.unit.app S) h⟩⟩
  tfae_have 2 → 3 := fun ⟨E, _, ⟨e⟩⟩ ↦ (isNCategory_one_nerve E).of_iso e.symm
  tfae_have 3 → 1 := IsNCategory.isIso_nerveAdjunction_unit
  tfae_finish

/-! ### Example 2.3.4.3: `0`-categories and partially ordered sets -/

/-- HTT Example 2.3.4.3. In a `0`-category two edges with the same endpoints are equal. -/
theorem IsNCategory.edge_ext (h : IsNCategory 0 C) {x y : C _⦋0⦌} (e e' : Edge x y) :
    e = e' := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  refine h.eq_of_boundary_eq 1 (by norm_num) _ _ (boundary.hom_ext fun i ↦ ?_)
  rw [boundary.ι_ι_assoc, boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.δ_comp_yonedaEquiv_symm]
  match i with
  | 0 => rw [e.tgt_eq, e'.tgt_eq]
  | 1 => rw [e.src_eq, e'.src_eq]

/-- HTT Example 2.3.4.3. In a `0`-category, two vertices joined by edges in both directions are
equal: the edges are mutually inverse, so condition (1) of Definition 2.3.4.1 applies to the two
vertices. -/
theorem IsNCategory.eq_of_edge_of_edge (h : IsNCategory 0 C) {x y : C _⦋0⦌}
    (e : Edge x y) (f : Edge y x) : x = y := by
  have := h.quasicategory
  let I : e.InvStruct :=
    { inv := f
      homInvId := by
        rw [← h.edge_ext (e.comp f) (.id x)]
        exact Edge.compStruct e f
      invHomId := by
        rw [← h.edge_ext (f.comp e) (.id y)]
        exact Edge.compStruct f e }
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv
    (h.eq_of_isHomotopicRelOver 0 rfl _ _ (isHomotopicRelOver_const_of_invStruct I))

/-- HTT Example 2.3.4.3. The partial order on the vertices of a `0`-category: `x ≤ y` when there
is an edge from `x` to `y`. It is antisymmetric by condition (1) of Definition 2.3.4.1. -/
@[instance_reducible]
def IsNCategory.vertexPartialOrder (h : IsNCategory 0 C) : PartialOrder (C _⦋0⦌) :=
  letI := h.quasicategory
  { le x y := Nonempty (Edge x y)
    le_refl x := ⟨Edge.id x⟩
    le_trans _ _ _ := fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.comp f⟩
    le_antisymm _ _ := fun ⟨e⟩ ⟨f⟩ ↦ h.eq_of_edge_of_edge e f }

/-- In the vertex order of a `0`-category, `x ≤ y` exactly when there is an edge from `x` to
`y`. -/
theorem IsNCategory.vertexPartialOrder_le_iff (h : IsNCategory 0 C) {x y : C _⦋0⦌} :
    h.vertexPartialOrder.le x y ↔ Nonempty (Edge x y) :=
  Iff.rfl

/-- HTT Example 2.3.4.3. A `0`-category is isomorphic to the nerve of its vertices, ordered by the
existence of an edge, by an isomorphism that is the identity on vertices. It is the unit of the
nerve adjunction (Proposition 2.3.4.5) followed by the identification of the homotopy category
with this partial order. -/
theorem IsNCategory.exists_iso_nerve_vertexPartialOrder (h : IsNCategory 0 C) :
    letI := h.vertexPartialOrder
    ∃ e : C ≅ nerve (C _⦋0⦌), ∀ x : C _⦋0⦌, nerveEquiv (e.hom.app (op ⦋0⦌) x) = x := by
  have := h.quasicategory
  let : PartialOrder (C _⦋0⦌) := h.vertexPartialOrder
  have := (h.of_le (by norm_num : (0 : ℤ) ≤ 1)).isIso_nerveAdjunction_unit
  have thin (a b : C.HomotopyCategory) : Subsingleton (a ⟶ b) := ⟨fun f g ↦ by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
    rw [h.edge_ext e e']⟩
  let Φ : C.HomotopyCategory ⥤ C _⦋0⦌ :=
    SSet.Truncated.HomotopyCategory.lift (V := (truncation 2).obj C) (fun x ↦ x)
      (fun e ↦ homOfLE ⟨Edge.ofTruncated e⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let Ψ : C _⦋0⦌ ⥤ C.HomotopyCategory :=
    { obj x := SSet.HomotopyCategory.mk x
      map f := SSet.HomotopyCategory.homMk (Classical.choice (leOfHom f))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  let E : Cat.of C.HomotopyCategory ≅ Cat.of (C _⦋0⦌) :=
    { hom := Φ.toCatHom
      inv := Ψ.toCatHom
      hom_inv_id := Cat.Hom.ext
        (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _))
      inv_hom_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)) }
  exact ⟨asIso (nerveAdjunction.unit.app C) ≪≫ nerveFunctor.mapIso E,
    fun x ↦ congrArg Φ.obj (nerveAdjunction_unit_vertex x)⟩

/-- HTT Example 2.3.4.3. Up to isomorphism, a `0`-category is the nerve of a partially ordered
set. -/
theorem IsNCategory.exists_iso_nerve_partialOrder (h : IsNCategory 0 C) :
    ∃ (P : Type u) (_ : PartialOrder P), Nonempty (C ≅ nerve P) :=
  let := h.vertexPartialOrder
  ⟨C _⦋0⦌, inferInstance, ⟨h.exists_iso_nerve_vertexPartialOrder.choose⟩⟩

/-- Monotone maps with the same nerve are equal. -/
private theorem partOrdNerveFunctor_map_injective {P Q : PartOrd.{u}} {f g : P ⟶ Q}
    (h : PartOrd.nerveFunctor.map f = PartOrd.nerveFunctor.map g) : f = g := by
  ext x
  exact congrArg (fun φ : nerve P ⟶ nerve Q ↦ nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm x))) h

/-- Every map of nerves of partially ordered sets is the nerve of a monotone map. -/
private theorem partOrdNerveFunctor_map_surjective {P Q : PartOrd.{u}}
    (φ : PartOrd.nerveFunctor.obj P ⟶ PartOrd.nerveFunctor.obj Q) :
    ∃ f : P ⟶ Q, PartOrd.nerveFunctor.map f = φ := by
  obtain ⟨F, rfl⟩ := nerveFunctor.map_surjective (X := Cat.of P) (Y := Cat.of Q) φ
  refine ⟨PartOrd.ofHom ⟨F.toFunctor.obj,
    CategoryTheory.Functor.monotone (X := P) (Y := Q) F.toFunctor⟩, ?_⟩
  change nerveMap _ = nerveMap F.toFunctor
  congr 1

/-- HTT Example 2.3.4.3, last assertion: the nerve identifies the category of partially ordered
sets with the full subcategory of simplicial sets spanned by the `0`-categories. -/
theorem isEquivalence_lift_partOrdNerveFunctor :
    (ObjectProperty.lift (IsNCategory.{u} 0) PartOrd.nerveFunctor
      fun P ↦ isNCategory_zero_nerve P).IsEquivalence where
  faithful := ⟨fun h ↦ partOrdNerveFunctor_map_injective (congrArg (·.hom) h)⟩
  full := ⟨fun φ ↦ by
    obtain ⟨f, hf⟩ := partOrdNerveFunctor_map_surjective φ.hom
    exact ⟨f, ObjectProperty.hom_ext _ hf⟩⟩
  essSurj := ⟨fun X ↦ by
    obtain ⟨P, _, ⟨e⟩⟩ := X.property.exists_iso_nerve_partialOrder
    exact ⟨PartOrd.of P, ⟨ObjectProperty.isoMk _ e.symm⟩⟩⟩

/-! ### Remark 2.3.4.6 -/

/-- The walking isomorphism `J`: its nerve is a `1`-category but not a `0`-category, its two
distinct vertices being homotopic relative to `∂Δ⁰ = ∅`. -/
theorem not_isNCategory_zero_coherentIso : ¬ IsNCategory 0 coherentIso.{u} := fun h ↦
  coherentIso_x₀_ne_x₁ (by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv
      (h.eq_of_isHomotopicRelOver 0 rfl _ _ isHomotopicRelOver_coherentIso))

/-- HTT Remark 2.3.4.6, first assertion: the nerve of a category with two distinct objects is
not a `(−1)`-category. -/
theorem not_isNCategory_neg_one_nerve {E : Type u} [Category.{v} E] {x y : E} (hxy : x ≠ y) :
    ¬ IsNCategory (-1) (nerve E) := fun h ↦ by
  have := h.subsingleton_obj le_rfl 0
  exact hxy (nerveEquiv.symm.injective (@Subsingleton.elim _ this _ _))

/-- For a category with exactly one morphism between any two objects, a function on the vertices
of `K` defines a map `K ⟶ N(E)`. -/
private def toNerveOfUnique {E : Type u} [Category.{v} E] [∀ a b : E, Unique (a ⟶ b)]
    {K : SSet.{max u v}} (f : K _⦋0⦌ → E) : K ⟶ nerve E where
  app d := TypeCat.ofHom fun σ ↦
    { obj i := f (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)
      map _ := default
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  naturality d d' g := by
    ext σ i
    change f (K.map (SimplexCategory.const ⦋0⦌ d'.unop i).op (K.map g σ)) =
      f (K.map (SimplexCategory.const ⦋0⦌ d.unop (g.unop.toOrderHom i)).op σ)
    rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop g, ← op_comp, SimplexCategory.const_comp]
    rfl

/-- The vertices of `toNerveOfUnique f`. -/
private theorem toNerveOfUnique_app_zero {E : Type u} [Category.{v} E]
    [∀ a b : E, Unique (a ⟶ b)] {K : SSet.{max u v}} (f : K _⦋0⦌ → E) (w : K _⦋0⦌) :
    nerveEquiv ((toNerveOfUnique f).app (op ⦋0⦌) w) = f w := by
  change f (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op w) = f w
  rw [SimplexCategory.const_eq_id, op_id, K.map_id_apply]

/-- A constant map takes the value `y` on vertices. -/
private theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (w : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) w = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id, op_id, Y.map_id_apply]

/-- HTT Remark 2.3.4.6, second assertion. If any two objects of `E` are related by exactly one
morphism, then `N(E) ⟶ Δ⁰` and the inclusion of any object pass the shared
categorical-equivalence test `SSet.categoricalEquivalences`: they form a coherent deformation
retraction, contracting `N(E)` along the walking isomorphism `J` onto the chosen object. -/
theorem categoricalEquivalences_nerve_of_unique {E : Type u} [Category.{v} E]
    [∀ a b : E, Unique (a ⟶ b)] (x : E) :
    SSet.categoricalEquivalences (stdSimplex.isTerminalObj₀.from (nerve E)) ∧
      SSet.categoricalEquivalences (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve E) := by
  classical
  let H : nerve E ⊗ coherentIso.{max u v} ⟶ nerve E :=
    toNerveOfUnique fun v ↦ if v.2 = coherentIso.x₀ then x else nerveEquiv v.1
  have hH (w : (nerve E ⊗ coherentIso.{max u v}) _⦋0⦌) : nerveEquiv (H.app (op ⦋0⦌) w) =
      if w.2 = coherentIso.x₀ then x else nerveEquiv w.1 :=
    toNerveOfUnique_app_zero _ w
  refine SSet.categoricalEquivalences_of_coherentDeformationRetraction
    (stdSimplex.isTerminalObj₀.hom_ext _ _) H ?_ ?_
  · refine nerve_hom_ext_of_isThin fun v ↦ nerveEquiv.injective
      ((hH ((lift (𝟙 _) (SSet.const coherentIso.x₀)).app _ v)).trans ?_)
    show (if (SSet.const coherentIso.x₀ : nerve E ⟶ coherentIso).app _ v = coherentIso.x₀
      then x else nerveEquiv v) =
        nerveEquiv ((SSet.const (nerveEquiv.symm x) : nerve E ⟶ nerve E).app _ v)
    rw [const_app_zero]
    split_ifs with hc
    · exact ((congrArg nerveEquiv (const_app_zero (Y := nerve E) (nerveEquiv.symm x) v)).trans
        (Equiv.apply_symm_apply _ _)).symm
    · exact absurd rfl hc
  · refine nerve_hom_ext_of_isThin fun v ↦ nerveEquiv.injective
      ((hH ((lift (𝟙 _) (SSet.const coherentIso.x₁)).app _ v)).trans ?_)
    show (if (SSet.const coherentIso.x₁ : nerve E ⟶ coherentIso).app _ v = coherentIso.x₀
      then x else nerveEquiv v) = nerveEquiv v
    rw [const_app_zero]
    split_ifs with hc
    · exact absurd hc coherentIso_x₀_ne_x₁.symm
    · rfl

end

end HigherToposTheory
