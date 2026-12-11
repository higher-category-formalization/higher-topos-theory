/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

Adapted from Keima Akasaka’s OrdinalJoinCofaces.lean,
SimplicialJoinSubcomplexUnions.lean and StandardBoundaryHornJoin.lean
in lean-formalizations at revision 4b62365a2b2130cb92820c178226c23c0a58192f.
This version uses the Book join and computes the horn in the left block,
allowing the boundary on the right to have dimension zero.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.SimplicialJoinPushouts
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!
# Standard horn and boundary joins

This computes the standard comparison in the right-anodyne branch of
HTT Lemma 2.1.2.3 (April 9, 2017, printed p. 62, PDF p. 80). The ordinal
sum keeps the omitted vertex of the horn in the first block.

Keima Akasaka's companion proofs of
[ordinal cofaces](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/OrdinalJoinCofaces.lean),
[nonempty unions in joins](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/SimplicialJoinSubcomplexUnions.lean)
and the [dual standard comparison](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/StandardBoundaryHornJoin.lean)
are adapted under the Apache-2.0 option of their license.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

open AugmentedSimplexCategory

/-- The ordinal obtained by increasing the left simplex degree, with the
arithmetic identification of its dimension. -/
private def joinLeftCofaceOrdinalIso (m n : ℕ) : tensorObjOf ⦋m + 1⦌ ⦋n⦌ ≅ ⦋m + n + 2⦌ :=
  eqToIso (congrArg SimplexCategory.mk (by omega : (m + 1) + n + 1 = m + n + 2))

/-- Normalizing the dimension of the joined ordinal preserves vertex indices. -/
private theorem joinLeftCofaceOrdinalIso_val (m n : ℕ)
    (i : Fin ((tensorObjOf ⦋m + 1⦌ ⦋n⦌).len + 1)) :
    ((joinLeftCofaceOrdinalIso m n).hom.toOrderHom i).val = i.val := by
  simp [joinLeftCofaceOrdinalIso, SimplexCategory.eqToHom_toOrderHom]

private theorem inl_val (A B : SimplexCategory) (i : Fin (A.len + 1)) :
    ((inl' A B).toOrderHom i).val = i.val :=
  congrArg Fin.val (inl'_eval A B i)

private theorem inr_val (A B : SimplexCategory) (i : Fin (B.len + 1)) :
    ((inr' A B).toOrderHom i).val = A.len + 1 + i.val :=
  congrArg Fin.val (inr'_eval A B i)

private theorem coface_val {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom j).val = if j.val < i.val then j.val else j.val + 1 := by
  change (i.succAbove j).val = _
  simp [Fin.succAbove, Fin.lt_def, apply_ite]

/-- Joining a left coface with an identity omits the same vertex index. -/
private theorem tensorHomOf_delta_id {m n : ℕ} (i : Fin (m + 2)) :
    tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋n⦌) ≫ (joinLeftCofaceOrdinalIso m n).hom =
      SimplexCategory.δ (⟨i.val, by have hi := i.isLt; omega⟩ : Fin (m + n + 3)) := by
  let j : Fin (m + n + 3) := ⟨i.val, by have hi := i.isLt; omega⟩
  refine tensorObj_hom_ext (x := .of ⦋m⦌) (y := .of ⦋n⦌) (z := .of ⦋m + n + 2⦌) _ _ ?_ ?_
  · have h : inl' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋n⦌) =
        SimplexCategory.δ i ≫ inl' ⦋m + 1⦌ ⦋n⦌ :=
      inl_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m + 1⦌)
        (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n⦌) (SimplexCategory.δ i) (𝟙 _)
    change inl' ⦋m⦌ ⦋n⦌ ≫ (tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋n⦌) ≫ _) = inl' _ _ ≫ SimplexCategory.δ j
    rw [← Category.assoc, h]
    ext k : 3
    apply Fin.ext
    change ((joinLeftCofaceOrdinalIso m n).hom.toOrderHom
        ((inl' ⦋m + 1⦌ ⦋n⦌).toOrderHom ((SimplexCategory.δ i).toOrderHom k))).val =
      ((SimplexCategory.δ j).toOrderHom ((inl' ⦋m⦌ ⦋n⦌).toOrderHom k)).val
    simp only [joinLeftCofaceOrdinalIso_val, inl_val, coface_val, j]
  · have h : inr' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋n⦌) =
        𝟙 ⦋n⦌ ≫ inr' ⦋m + 1⦌ ⦋n⦌ :=
      inr_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m + 1⦌)
        (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n⦌) (SimplexCategory.δ i) (𝟙 _)
    change inr' ⦋m⦌ ⦋n⦌ ≫ (tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋n⦌) ≫ _) = inr' _ _ ≫ SimplexCategory.δ j
    rw [← Category.assoc, h, Category.id_comp]
    ext k : 3
    apply Fin.ext
    change ((joinLeftCofaceOrdinalIso m n).hom.toOrderHom ((inr' ⦋m + 1⦌ ⦋n⦌).toOrderHom k)).val =
      ((SimplexCategory.δ j).toOrderHom ((inr' ⦋m⦌ ⦋n⦌).toOrderHom k)).val
    simp only [joinLeftCofaceOrdinalIso_val, inr_val, coface_val, SimplexCategory.len_mk, j]
    have hi := i.isLt
    split <;> omega

/-- Joining an identity with a right coface shifts the omitted index by the
number of vertices of the left simplex. -/
private theorem tensorHomOf_id_delta {m n : ℕ} (i : Fin (n + 2)) :
    tensorHomOf (𝟙 ⦋m⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ (⟨m + 1 + i.val, by have hi := i.isLt; omega⟩ : Fin (m + n + 3)) := by
  let j : Fin (m + n + 3) := ⟨m + 1 + i.val, by have hi := i.isLt; omega⟩
  refine tensorObj_hom_ext (x := .of ⦋m⦌) (y := .of ⦋n⦌) (z := .of ⦋m + n + 2⦌) _ _ ?_ ?_
  · have h : inl' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (𝟙 ⦋m⦌) (SimplexCategory.δ i) =
        𝟙 ⦋m⦌ ≫ inl' ⦋m⦌ ⦋n + 1⦌ :=
      inl_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m⦌)
        (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n + 1⦌) (𝟙 _) (SimplexCategory.δ i)
    change inl' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (𝟙 ⦋m⦌) (SimplexCategory.δ i) = inl' _ _ ≫ SimplexCategory.δ j
    rw [h, Category.id_comp]
    ext k : 3
    apply Fin.ext
    change ((inl' ⦋m⦌ ⦋n + 1⦌).toOrderHom k).val =
      ((SimplexCategory.δ j).toOrderHom ((inl' ⦋m⦌ ⦋n⦌).toOrderHom k)).val
    simp only [inl_val, coface_val, j]
    have hk : k.val < m + 1 := k.isLt
    split <;> omega
  · have h : inr' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (𝟙 ⦋m⦌) (SimplexCategory.δ i) =
        SimplexCategory.δ i ≫ inr' ⦋m⦌ ⦋n + 1⦌ :=
      inr_comp_tensorHom (x₁ := .of ⦋m⦌) (y₁ := .of ⦋m⦌)
        (x₂ := .of ⦋n⦌) (y₂ := .of ⦋n + 1⦌) (𝟙 _) (SimplexCategory.δ i)
    change inr' ⦋m⦌ ⦋n⦌ ≫ tensorHomOf (𝟙 ⦋m⦌) (SimplexCategory.δ i) = inr' _ _ ≫ SimplexCategory.δ j
    rw [h]
    ext k : 3
    apply Fin.ext
    change ((inr' ⦋m⦌ ⦋n + 1⦌).toOrderHom ((SimplexCategory.δ i).toOrderHom k)).val =
      ((SimplexCategory.δ j).toOrderHom ((inr' ⦋m⦌ ⦋n⦌).toOrderHom k)).val
    simp only [inr_val, coface_val, SimplexCategory.len_mk, j, Nat.add_lt_add_iff_left]
    split <;> omega

private theorem terminalAugmentation_iSup_range_iff {Y : SSet.{u}} {ι : Type*} [Nonempty ι]
    (A : ι → Y.Subcomplex) (K : AugmentedSimplexCategoryᵒᵖ)
    (z : (terminalAugmentation.obj Y).obj K) :
    z ∈ Set.range ((terminalAugmentation.map (⨆ i, A i).ι).app K) ↔
      ∃ i, z ∈ Set.range ((terminalAugmentation.map (A i).ι).app K) := by
  rcases K with ⟨K⟩
  cases K with
  | star =>
    let : Subsingleton ((terminalAugmentation.obj Y).obj (op WithInitial.star)) := by
      rw [terminalAugmentation_empty]
      infer_instance
    have mem (S : Y.Subcomplex) :
        z ∈ Set.range ((terminalAugmentation.map S.ι).app (op WithInitial.star)) :=
      ⟨cast (terminalAugmentation_empty (S : SSet)).symm PUnit.unit, Subsingleton.elim _ _⟩
    constructor
    · intro _
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨i, mem (A i)⟩
    · intro _
      exact mem (⨆ i, A i)
  | of K =>
    simp only [terminalAugmentation_mem_range_of]
    let z' := cast (terminalAugmentation_obj_of Y K) z
    change z' ∈ (SSet.Subcomplex.range (⨆ i, A i).ι).obj (op K) ↔
      ∃ i, z' ∈ (SSet.Subcomplex.range (A i).ι).obj (op K)
    simp only [Subfunctor.range_ι, Subfunctor.iSup_obj, Set.mem_iUnion]

/-- With a fixed left factor, the range of the joined union is the union of
the joined ranges, for any nonempty family of subcomplexes. -/
private theorem simplicialJoin_range_iSup_right (X : SSet.{u}) {Y : SSet.{u}} {ι : Type*}
    [Nonempty ι] (A : ι → Y.Subcomplex) :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ (⨆ i, A i).ι)) =
      ⨆ i, SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ (A i).ι)) := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj,
    simplicialJoin_map_mem_range_iff, terminalAugmentation_iSup_range_iff]
  constructor
  · rintro ⟨h, i, hi⟩
    exact ⟨i, h, hi⟩
  · rintro ⟨i, h, hi⟩
    exact ⟨h, i, hi⟩

/-- With a fixed right factor, the range of the joined union is the union of
the joined ranges, for any nonempty family of subcomplexes. -/
private theorem simplicialJoin_range_iSup_left {X : SSet.{u}} (Y : SSet.{u}) {ι : Type*}
    [Nonempty ι] (A : ι → X.Subcomplex) :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map ((⨆ i, A i).ι ×ₘ 𝟙 Y)) =
      ⨆ i, SSet.Subcomplex.range (simplicialJoinBifunctor.map ((A i).ι ×ₘ 𝟙 Y)) := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj,
    simplicialJoin_map_mem_range_iff, terminalAugmentation_iSup_range_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, h⟩

/-- The standard join comparison with the total dimension written as `m+n+2`. -/
noncomputable def standardHornBoundaryJoinIso (m n : ℕ) :
    simplicialJoin (Δ[m + 1] : SSet.{u}) Δ[n] ≅ Δ[m + n + 2] :=
  simplicialJoinStdIso (m + 1) n ≪≫ SSet.stdSimplex.mapIso (joinLeftCofaceOrdinalIso m n)

/-- The omitted left vertex has the same index after joining. -/
@[expose]
def standardHornBoundaryJoinIndex {m n : ℕ} (j : Fin (m + 2)) : Fin (m + n + 3) :=
  ⟨j.val, by have hj := j.isLt; omega⟩

/-- The omitted right vertex, counted in the joined standard simplex. -/
private def rightOmittedVertex {m n : ℕ} (j : Fin (n + 1)) : Fin (m + n + 3) :=
  ⟨m + 2 + j.val, by have hj := j.isLt; omega⟩

private theorem rightCofaceNormalized {m n : ℕ} (j : Fin (n + 2)) :
    tensorHomOf (𝟙 ⦋m + 1⦌) (SimplexCategory.δ j) ≫ (joinLeftCofaceOrdinalIso m (n + 1)).hom =
      (joinLeftCofaceOrdinalIso m n).hom ≫
        SimplexCategory.δ (rightOmittedVertex (m := m) j) := by
  rw [tensorHomOf_id_delta]
  ext k : 3
  apply Fin.ext
  change ((joinLeftCofaceOrdinalIso m (n + 1)).hom.toOrderHom
    ((⟨m + 1 + 1 + j.val, _⟩ : Fin ((m + 1) + n + 3)).succAbove k)).val =
    ((rightOmittedVertex (m := m) j).succAbove
      ((joinLeftCofaceOrdinalIso m n).hom.toOrderHom k)).val
  rw [joinLeftCofaceOrdinalIso_val]
  simp [Fin.succAbove, Fin.lt_def, apply_ite, rightOmittedVertex, joinLeftCofaceOrdinalIso_val]

private theorem range_isoHom_comp {X Y Z : SSet.{u}} (e : X ≅ Y) (f : Y ⟶ Z) :
    SSet.Subcomplex.range (e.hom ≫ f) = SSet.Subcomplex.range f := by
  rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top, SSet.Subcomplex.image_top]

private theorem joinLeftFaceRange {m n : ℕ} (j : Fin (m + 2)) :
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map ((SSet.stdSimplex.face {j}ᶜ).ι ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
        (standardHornBoundaryJoinIso m n).hom) =
      SSet.stdSimplex.face {standardHornBoundaryJoinIndex (n := n) j}ᶜ := by
  let e := simplicialJoinBifunctor.mapIso
    ((SSet.stdSimplex.faceSingletonComplIso.{u} j).prod (Iso.refl (Δ[n] : SSet.{u})))
  let f := simplicialJoinBifunctor.map
      ((SSet.stdSimplex.face {j}ᶜ).ι ×ₘ 𝟙 (Δ[n] : SSet.{u}))
  have hf : e.hom ≫ f = simplicialJoinBifunctor.map (SSet.stdSimplex.δ j ×ₘ 𝟙 Δ[n]) := by
    change simplicialJoinBifunctor.map ((SSet.stdSimplex.faceSingletonComplIso j).hom ×ₘ 𝟙 Δ[n]) ≫
      f = _
    dsimp only [f]
    rw [← CategoryTheory.Functor.map_comp, prod_comp]
    change simplicialJoinBifunctor.map
        (((SSet.stdSimplex.faceSingletonComplIso j).hom ≫ (SSet.stdSimplex.face {j}ᶜ).ι) ×ₘ
          (𝟙 Δ[n] ≫ 𝟙 Δ[n])) = _
    rw [SSet.stdSimplex.faceSingletonComplIso_hom_ι, Category.id_comp]
  have hn :
      simplicialJoinBifunctor.map (SSet.stdSimplex.{u}.δ j ×ₘ 𝟙 Δ[n]) ≫
        (simplicialJoinStdIso (m + 1) n).hom =
      (simplicialJoinStdIso m n).hom ≫
        SSet.stdSimplex.map (tensorHomOf (SimplexCategory.δ j) (𝟙 ⦋n⦌)) := by
    have hId : SSet.stdSimplex.{u}.map (𝟙 ⦋n⦌) = 𝟙 Δ[n] :=
      SSet.stdSimplex.map_id _
    rw [← hId]
    exact simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ j) (𝟙 ⦋n⦌)
  change SSet.Subcomplex.range (f ≫ (standardHornBoundaryJoinIso m n).hom) = _
  calc
    _ = SSet.Subcomplex.range ((e.hom ≫ f) ≫ (standardHornBoundaryJoinIso m n).hom) := by
      rw [Category.assoc, range_isoHom_comp]
    _ = SSet.stdSimplex.face {standardHornBoundaryJoinIndex (n := n) j}ᶜ := by
      rw [hf]
      simp only [standardHornBoundaryJoinIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
        hn]
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, tensorHomOf_delta_id, range_isoHom_comp]
      exact SSet.stdSimplex.range_δ (standardHornBoundaryJoinIndex (n := n) j)

/-- A joined right coface omits the vertex shifted by the size of the left simplex. -/
private theorem joinRightFaceRange_succ {m n : ℕ} (j : Fin (n + 2)) :
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ (SSet.stdSimplex.face {j}ᶜ).ι) ≫
        (standardHornBoundaryJoinIso m (n + 1)).hom) =
      SSet.stdSimplex.face {rightOmittedVertex (m := m) j}ᶜ := by
  let e := simplicialJoinBifunctor.mapIso
    ((Iso.refl (Δ[m + 1] : SSet.{u})).prod (SSet.stdSimplex.faceSingletonComplIso.{u} j))
  let f := simplicialJoinBifunctor.map
      (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ (SSet.stdSimplex.face {j}ᶜ).ι)
  have hf : e.hom ≫ f = simplicialJoinBifunctor.map (𝟙 Δ[m + 1] ×ₘ SSet.stdSimplex.δ j) := by
    change simplicialJoinBifunctor.map (𝟙 Δ[m + 1] ×ₘ (SSet.stdSimplex.faceSingletonComplIso j).hom) ≫
      f = _
    dsimp only [f]
    rw [← CategoryTheory.Functor.map_comp, prod_comp]
    change simplicialJoinBifunctor.map
        ((𝟙 Δ[m + 1] ≫ 𝟙 Δ[m + 1]) ×ₘ
          ((SSet.stdSimplex.faceSingletonComplIso j).hom ≫ (SSet.stdSimplex.face {j}ᶜ).ι)) = _
    rw [SSet.stdSimplex.faceSingletonComplIso_hom_ι, Category.id_comp]
  have hn :
      simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ SSet.stdSimplex.δ j) ≫
        (simplicialJoinStdIso (m + 1) (n + 1)).hom =
      (simplicialJoinStdIso (m + 1) n).hom ≫
        SSet.stdSimplex.map (tensorHomOf (𝟙 ⦋m + 1⦌) (SimplexCategory.δ j)) := by
    have hId : SSet.stdSimplex.{u}.map (𝟙 ⦋m + 1⦌) = 𝟙 Δ[m + 1] :=
      SSet.stdSimplex.map_id _
    rw [← hId]
    exact simplicialJoinStdIso_naturality.{u} (𝟙 ⦋m + 1⦌) (SimplexCategory.δ j)
  change SSet.Subcomplex.range (f ≫ (standardHornBoundaryJoinIso m (n + 1)).hom) = _
  calc
    _ = SSet.Subcomplex.range ((e.hom ≫ f) ≫ (standardHornBoundaryJoinIso m (n + 1)).hom) := by
      rw [Category.assoc, range_isoHom_comp]
    _ = SSet.stdSimplex.face {rightOmittedVertex (m := m) j}ᶜ := by
      rw [hf]
      simp only [standardHornBoundaryJoinIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
        hn]
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, rightCofaceNormalized, range_isoHom_comp,
        CategoryTheory.Functor.map_comp, ← Functor.mapIso_hom, range_isoHom_comp]
      exact SSet.stdSimplex.range_δ (rightOmittedVertex (m := m) j)

private theorem joinRightFaceRange_zero (m : ℕ) (j : Fin 1) :
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ (SSet.stdSimplex.face {j}ᶜ).ι) ≫
        (standardHornBoundaryJoinIso m 0).hom) =
      SSet.stdSimplex.face {rightOmittedVertex (m := m) (n := 0) j}ᶜ := by
  have hj : j = 0 := by
    apply Fin.ext
    have h := j.isLt
    omega
  subst j
  let B : (Δ[0] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {0}ᶜ
  have hB : B = ⊥ := by
    change SSet.stdSimplex.face ({0}ᶜ : Finset (Fin 1)) = ⊥
    rw [show ({0}ᶜ : Finset (Fin 1)) = ∅ by decide, SSet.stdSimplex.face_empty]
  have hE : Limits.IsInitial (B : SSet.{u}) := by
    rw [hB]
    exact SSet.Subcomplex.isInitialBot
  let e := simplicialJoinRightUnitIso hE (Δ[m + 1] : SSet.{u})
  let f := simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ B.ι)
  have he : e.hom ≫ f = simplicialJoinInl (Δ[m + 1] : SSet.{u}) Δ[0] := by
    change (simplicialJoinRightUnitIso hE _).hom ≫ f = _
    rw [simplicialJoinRightUnitIso_hom, simplicialJoinInl_naturality, Category.id_comp]
  have hδ : inl' ⦋m + 1⦌ ⦋0⦌ ≫ (joinLeftCofaceOrdinalIso m 0).hom =
      SimplexCategory.δ (rightOmittedVertex (m := m) (n := 0) 0) := by
    ext k : 3
    apply Fin.ext
    change ((joinLeftCofaceOrdinalIso m 0).hom.toOrderHom ((inl' ⦋m + 1⦌ ⦋0⦌).toOrderHom k)).val = _
    simp only [joinLeftCofaceOrdinalIso_val, inl_val, coface_val, rightOmittedVertex]
    rw [ite_eq_left (by exact k.isLt)]
  change SSet.Subcomplex.range (f ≫ _) = _
  calc
    _ = SSet.Subcomplex.range ((e.hom ≫ f) ≫ (standardHornBoundaryJoinIso m 0).hom) := by
      rw [Category.assoc, range_isoHom_comp]
    _ = _ := by
      rw [he]
      simp only [standardHornBoundaryJoinIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
        ← Category.assoc, simplicialJoinStdIso_inl, ← CategoryTheory.Functor.map_comp, hδ]
      exact SSet.stdSimplex.range_δ _

private theorem joinRightFaceRange {m n : ℕ} (j : Fin (n + 1)) :
    SSet.Subcomplex.range
      (simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ (SSet.stdSimplex.face {j}ᶜ).ι) ≫
        (standardHornBoundaryJoinIso m n).hom) =
      SSet.stdSimplex.face {rightOmittedVertex (m := m) j}ᶜ := by
  cases n with
  | zero => exact joinRightFaceRange_zero m j
  | succ n => exact joinRightFaceRange_succ j

private theorem faces_sup {m n : ℕ} (i : Fin (m + 2)) :
    (⨆ j : ({i}ᶜ : Set (Fin (m + 2))), SSet.stdSimplex.face.{u}
        {standardHornBoundaryJoinIndex (n := n) j.val}ᶜ) ⊔
      (⨆ j : Fin (n + 1), SSet.stdSimplex.face {rightOmittedVertex (m := m) j}ᶜ) =
      SSet.horn (m + n + 2) (standardHornBoundaryJoinIndex (n := n) i) := by
  apply le_antisymm
  · refine sup_le (iSup_le fun j ↦ SSet.face_le_horn _ _ ?_)
      (iSup_le fun j ↦ SSet.face_le_horn _ _ ?_)
    · intro h
      have hv := congrArg Fin.val h
      exact j.property (Fin.ext hv)
    · intro h
      have hv := congrArg Fin.val h
      have hi := i.isLt
      simp only [rightOmittedVertex, standardHornBoundaryJoinIndex] at hv
      omega
  · rw [SSet.horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    change j ≠ standardHornBoundaryJoinIndex (n := n) i at hj
    change SSet.stdSimplex.face {j}ᶜ ≤ _
    by_cases h : j.val < m + 2
    · let k : Fin (m + 2) := ⟨j.val, h⟩
      have hk : standardHornBoundaryJoinIndex (n := n) k = j := Fin.ext rfl
      have hki : k ≠ i := by
        intro he
        exact hj (by rw [← hk, he])
      rw [← hk]
      exact le_sup_of_le_left (le_iSup
        (fun l : ({i}ᶜ : Set (Fin (m + 2))) ↦
          SSet.stdSimplex.face {standardHornBoundaryJoinIndex (n := n) l.val}ᶜ) ⟨k, hki⟩)
    · let k : Fin (n + 1) := ⟨j.val - (m + 2), by have hjlt := j.isLt; omega⟩
      have hk : rightOmittedVertex (m := m) k = j := by
        apply Fin.ext
        simp only [rightOmittedVertex, k]
        omega
      rw [← hk]
      exact le_sup_of_le_right (le_iSup
        (fun l : Fin (n + 1) ↦ SSet.stdSimplex.face {rightOmittedVertex (m := m) l}ᶜ) k)

/-- The joined horn and boundary images form the horn omitting the same left vertex. -/
theorem standardHornBoundaryJoin_range_sup {m n : ℕ} (i : Fin (m + 2)) :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.horn (m + 1) i).ι ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
          (standardHornBoundaryJoinIso m n).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ (SSet.boundary n).ι) ≫
          (standardHornBoundaryJoinIso m n).hom) =
      SSet.horn (m + n + 2) (standardHornBoundaryJoinIndex (n := n) i) := by
  let : Nonempty ({i}ᶜ : Set (Fin (m + 2))) :=
    let ⟨j, hj⟩ := exists_ne i
    ⟨⟨j, hj⟩⟩
  rw [SSet.Subcomplex.range_comp, SSet.horn_eq_iSup, simplicialJoin_range_iSup_left,
    SSet.Subcomplex.image_iSup, SSet.Subcomplex.range_comp, SSet.boundary_eq_iSup,
    simplicialJoin_range_iSup_right, SSet.Subcomplex.image_iSup]
  simp only [← SSet.Subcomplex.range_comp, joinLeftFaceRange, joinRightFaceRange]
  exact faces_sup i

/-- The free edge in the join with a standard simplex is the first edge. -/
theorem standardHornBoundaryJoinIso_firstEdge (n : ℕ) :
    simplicialJoinInl (Δ[1] : SSet.{u}) Δ[n] ≫ (standardHornBoundaryJoinIso 0 n).hom =
      SSet.stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + n + 3)) 1 (Fin.zero_le _)) := by
  simp only [standardHornBoundaryJoinIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    ← Category.assoc, simplicialJoinStdIso_inl, ← CategoryTheory.Functor.map_comp]
  apply congrArg SSet.stdSimplex.map
  ext i : 3
  apply Fin.ext
  change ((joinLeftCofaceOrdinalIso 0 n).hom.toOrderHom ((inl' ⦋1⦌ ⦋n⦌).toOrderHom i)).val =
    ((SimplexCategory.mkOfLe (0 : Fin (0 + n + 3)) 1 (Fin.zero_le _)).toOrderHom i).val
  rw [joinLeftCofaceOrdinalIso_val, inl_val]
  fin_cases i <;> rfl

/-- The standard joined pushout comparison is isomorphic as an arrow to the actual horn inclusion. -/
noncomputable def standardHornBoundaryJoinArrowIso {m n : ℕ} (i : Fin (m + 2))
    {Q : SSet.{u}} {s : simplicialJoin (Λ[m + 1, i] : SSet) Δ[n] ⟶ Q}
    {t : simplicialJoin (Δ[m + 1] : SSet) ∂Δ[n] ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 (Λ[m + 1, i] : SSet) ×ₘ (SSet.boundary n).ι))
      (simplicialJoinBifunctor.map ((SSet.horn (m + 1) i).ι ×ₘ 𝟙 (∂Δ[n] : SSet))) s t)
    {v : Q ⟶ simplicialJoin (Δ[m + 1] : SSet.{u}) Δ[n]}
    (hs : s ≫ v = simplicialJoinBifunctor.map ((SSet.horn (m + 1) i).ι ×ₘ 𝟙 Δ[n]))
    (ht : t ≫ v = simplicialJoinBifunctor.map (𝟙 Δ[m + 1] ×ₘ (SSet.boundary n).ι)) :
    { e : Arrow.mk v ≅ Arrow.mk (SSet.horn (m + n + 2) (standardHornBoundaryJoinIndex (n := n) i)).ι //
      e.hom.right = (standardHornBoundaryJoinIso m n).hom } := by
  let k := (SSet.horn.{u} (m + 1) i).ι
  let j := (SSet.boundary.{u} n).ι
  let a := simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[n] : SSet.{u}))
  let b := simplicialJoinBifunctor.map (𝟙 (Δ[m + 1] : SSet.{u}) ×ₘ j)
  let W := SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b
  have pW : IsPushout _ _ (W.lift a le_sup_left) (W.lift b le_sup_right) :=
    simplicialJoin_isPushout k j rfl
  let e := po.isoIsPushout _ _ pW
  have h : e.hom ≫ W.ι = v := by
    apply po.hom_ext
    · rw [← Category.assoc, IsPushout.inl_isoIsPushout_hom _ _ po pW, SSet.Subcomplex.lift_ι]
      exact hs.symm
    · rw [← Category.assoc, IsPushout.inr_isoIsPushout_hom _ _ po pW, SSet.Subcomplex.lift_ι]
      exact ht.symm
  let S := standardHornBoundaryJoinIso.{u} m n
  have hG : GaloisConnection (fun T ↦ SSet.Subcomplex.image T S.hom)
      (fun T ↦ SSet.Subcomplex.preimage T S.hom) :=
    fun T U ↦ SSet.Subcomplex.image_le_iff T S.hom U
  have hr : SSet.Subcomplex.range (v ≫ S.hom) =
      SSet.horn (m + n + 2) (standardHornBoundaryJoinIndex (n := n) i) := by
    rw [← h, Category.assoc, range_isoHom_comp, ← SSet.Subcomplex.image_eq_range]
    change (SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b).image S.hom = _
    rw [hG.l_sup, ← SSet.Subcomplex.range_comp, ← SSet.Subcomplex.range_comp]
    exact standardHornBoundaryJoin_range_sup i
  let : Mono v := mono_of_isPushout_join k j po hs ht
  let eRange := asIso (SSet.Subcomplex.toRange (v ≫ S.hom)) ≪≫ SSet.Subcomplex.eqToIso hr
  refine ⟨Arrow.isoMk eRange S ?_, rfl⟩
  change eRange.hom ≫ (SSet.horn (m + n + 2) (standardHornBoundaryJoinIndex (n := n) i)).ι =
    v ≫ S.hom
  rw [Iso.trans_hom, asIso_hom, SSet.Subcomplex.eqToIso_hom, Category.assoc,
    SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι]

/-- In the standard right-horn case the comparison from the actual joined
pushout is inner anodyne, including when the boundary has dimension zero. -/
theorem standardHornBoundaryJoin_innerAnodyne {m n : ℕ} (i : Fin (m + 2)) (hi : 0 < i)
    {Q : SSet.{u}} {s : simplicialJoin (Λ[m + 1, i] : SSet) Δ[n] ⟶ Q}
    {t : simplicialJoin (Δ[m + 1] : SSet) ∂Δ[n] ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 (Λ[m + 1, i] : SSet) ×ₘ (SSet.boundary n).ι))
      (simplicialJoinBifunctor.map ((SSet.horn (m + 1) i).ι ×ₘ 𝟙 (∂Δ[n] : SSet))) s t)
    {v : Q ⟶ simplicialJoin (Δ[m + 1] : SSet.{u}) Δ[n]}
    (hs : s ≫ v = simplicialJoinBifunctor.map ((SSet.horn (m + 1) i).ι ×ₘ 𝟙 Δ[n]))
    (ht : t ≫ v = simplicialJoinBifunctor.map (𝟙 Δ[m + 1] ×ₘ (SSet.boundary n).ι)) :
    SSet.innerAnodyneExtensions v := by
  apply (SSet.innerAnodyneExtensions.arrow_mk_iso_iff
    (standardHornBoundaryJoinArrowIso i po hs ht).val).2
  apply SSet.innerAnodyneExtensions.horn_ι
  · exact hi
  · have hi' := i.isLt
    change i.val < m + n + 2
    omega

end HigherToposTheory
