module

import HigherToposTheory.Chapter1.ReedyGoodFiltrations
import HigherToposTheory.Chapter1.ReedySimplexCategory
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Positive and negative witnesses for HTT Notation A.2.9.11

1. Explicit good filtration of the three-object linear Reedy category `Fin 3`, verifying
   adjoined objects, earlier stages, Remark A.2.9.13 factorization inheritance, and the
   canonical bijection `goodFiltrationEquiv`.
2. Explicit infinite good filtration of length `ω` on `SimplexCategory` (HTT Example A.2.9.5).
3. Explicit negative witness on `Fin 3`: an exhaustive single-object-adjunction filtration
   (`J_0 = {0}`, `J_1 = {0, 2}`, `J_2 = {0, 1, 2}`) that violates clause (b) because `1 ≺ 2`
   while `1 ∉ J_{<1}`.
4. Explicit non-existence witness on `ℤ`: an infinite descending chain prevents any good
   filtration from existing, illustrating the converse direction of HTT Remark A.2.9.12.
-/

namespace HigherToposTheory.Examples.ReedyGoodFiltrations

open CategoryTheory HigherToposTheory.ReedyGoodFiltrations

section IsoTopFactorization

universe u v

private theorem isOrthogonalFactorizationSystem_isomorphisms_top
    {J : Type u} [Category.{v} J] :
    IsOrthogonalFactorizationSystem (MorphismProperty.isomorphisms J) (⊤ : MorphismProperty J) := by
  have liftIso {A B X Y : J} (i : A ⟶ B) (p : X ⟶ Y) [IsIso i] :
      HasUniqueLiftingProperty i p := by
    refine hasUniqueLiftingProperty_iff.mpr fun {f g} sq ↦ ⟨inv i ≫ f, ⟨by simp, ?_⟩, ?_⟩
    · rw [Category.assoc, sq.w, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    · intro d hd
      rw [← hd.1, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  refine ⟨⟨fun f ↦ ⟨⟨_, 𝟙 _, f, Category.id_comp _, inferInstance, trivial⟩⟩⟩, ?_, ?_⟩
  · intro A B i
    refine ⟨fun hi {_ _} p _ ↦ @liftIso _ _ _ _ i p hi, fun h ↦ ?_⟩
    obtain ⟨d, hd, _⟩ := hasUniqueLiftingProperty_iff.mp (h i trivial)
      (show CommSq (𝟙 _) i i (𝟙 _) from ⟨by simp⟩)
    exact ⟨⟨d, hd.1, hd.2⟩⟩
  · exact fun p ↦ ⟨fun _ {_ _} i hi ↦ @liftIso _ _ _ _ i p hi, fun _ ↦ trivial⟩

private theorem reedyStep_iso_top_iff {α : Type u} [PartialOrder α] {a b : α} :
    reedyStep (MorphismProperty.isomorphisms α) (⊤ : MorphismProperty α) a b ↔ a < b := by
  rw [reedyStep_iff]
  constructor
  · rintro ⟨hne, ⟨f, _⟩ | ⟨g, hg⟩⟩
    · exact lt_of_le_of_ne (leOfHom f) hne
    · let : IsIso g := hg
      exact lt_of_le_of_ne (leOfHom (inv g)) hne
  · intro h
    exact ⟨ne_of_lt h, Or.inl ⟨homOfLE h.le, trivial⟩⟩

private theorem reedyStrictClosure_iso_top_iff {α : Type u} [PartialOrder α] {a b : α} :
    reedyStrictClosure (MorphismProperty.isomorphisms α) (⊤ : MorphismProperty α) a b ↔ a < b := by
  constructor
  · intro h
    induction h with
    | single hs => exact reedyStep_iso_top_iff.1 hs
    | tail _ hs ih => exact lt_trans ih (reedyStep_iso_top_iff.1 hs)
  · intro h
    exact .single (reedyStep_iso_top_iff.2 h)

end IsoTopFactorization

private theorem nat_lt_omega0 (n : ℕ) : (n : Ordinal.{0}) ∈ Set.Iio Ordinal.omega0.{0} :=
  Set.mem_Iio.mpr (Ordinal.lt_omega0.2 ⟨n, rfl⟩)

private theorem nat_lt_three_ord (n : ℕ) (h : n < 3) :
    (n : Ordinal.{0}) ∈ Set.Iio ((3 : ℕ) : Ordinal.{0}) :=
  Set.mem_Iio.mpr ((Nat.cast_lt (α := Ordinal.{0})).mpr h)

private theorem ord_lt_three_exists {β : Ordinal.{0}} (h : β < ((3 : ℕ) : Ordinal.{0})) :
    ∃ n : ℕ, n < 3 ∧ β = (n : Ordinal.{0}) := by
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (lt_trans h (nat_lt_omega0 3))
  exact ⟨n, Nat.cast_lt.mp (hn ▸ h), hn⟩

/-! ## Positive witness 1: explicit good filtration on `Fin 3` -/

private def fin3Reedy : ReedyCategory (Fin 3) where
  left := MorphismProperty.isomorphisms (Fin 3)
  right := ⊤
  factorizationSystem := isOrthogonalFactorizationSystem_isomorphisms_top
  iso_eqToHom f := ⟨le_antisymm (leOfHom f) (leOfHom (inv f)), Subsingleton.elim _ _⟩
  wellFounded_step := Subrelation.wf (fun h ↦ reedyStep_iso_top_iff.1 h) wellFounded_lt

private noncomputable def fin3StageEquiv : Fin 3 ≃ Set.Iio ((3 : ℕ) : Ordinal.{0}) where
  toFun i := ⟨(i.val : Ordinal.{0}), nat_lt_three_ord i.val i.isLt⟩
  invFun β :=
    ⟨(ord_lt_three_exists β.property).choose, (ord_lt_three_exists β.property).choose_spec.1⟩
  left_inv i := by
    apply Fin.ext
    exact Nat.cast_injective
      (ord_lt_three_exists (nat_lt_three_ord i.val i.isLt)).choose_spec.2.symm
  right_inv β := by
    apply Subtype.ext
    exact (ord_lt_three_exists β.property).choose_spec.2.symm

/-- Explicit good filtration of `Fin 3` with `J_0 = {0}`, `J_1 = {0, 1}`, `J_2 = {0, 1, 2}`. -/
private noncomputable def fin3GoodFiltration :
    GoodFiltration fin3Reedy.left fin3Reedy.right :=
  GoodFiltration.ofOrdinalStages ((3 : ℕ) : Ordinal.{0}) fin3StageEquiv fun _ _ h ↦
    Nat.cast_lt.mpr (Fin.lt_def.mp (reedyStrictClosure_iso_top_iff.1 h))

private abbrev fin3Stage0 : Set.Iio ((3 : ℕ) : Ordinal.{0}) :=
  ⟨((0 : ℕ) : Ordinal.{0}), nat_lt_three_ord 0 (by decide)⟩

private abbrev fin3Stage1 : Set.Iio ((3 : ℕ) : Ordinal.{0}) :=
  ⟨((1 : ℕ) : Ordinal.{0}), nat_lt_three_ord 1 (by decide)⟩

private abbrev fin3Stage2 : Set.Iio ((3 : ℕ) : Ordinal.{0}) :=
  ⟨((2 : ℕ) : Ordinal.{0}), nat_lt_three_ord 2 (by decide)⟩

/-- Verify the exact adjoined objects, earlier stage, Remark A.2.9.13 stage factorization,
and roundtrip bijection on `Fin 3`. -/
example :
    fin3GoodFiltration.adjoined fin3Stage0 = 0 ∧
    fin3GoodFiltration.adjoined fin3Stage1 = 1 ∧
    fin3GoodFiltration.adjoined fin3Stage2 = 2 ∧
    fin3GoodFiltration.earlier fin3Stage1 0 ∧
    ¬ fin3GoodFiltration.earlier fin3Stage1 1 ∧
    (goodFiltrationEquiv fin3Reedy).symm (goodFiltrationEquiv fin3Reedy fin3GoodFiltration) =
      fin3GoodFiltration ∧
    IsOrthogonalFactorizationSystem
      (fin3Reedy.left.inverseImage (fin3GoodFiltration.stage fin3Stage1).ι)
      (fin3Reedy.right.inverseImage (fin3GoodFiltration.stage fin3Stage1).ι) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, (goodFiltrationEquiv fin3Reedy).symm_apply_apply _,
    fin3GoodFiltration.orthogonalFactorizationSystem_stage fin3Reedy fin3Stage1⟩
  · exact (GoodFiltration.ofOrdinalStages_adjoined _ _ _ fin3Stage0).trans
      (fin3StageEquiv.symm_apply_apply 0)
  · exact (GoodFiltration.ofOrdinalStages_adjoined _ _ _ fin3Stage1).trans
      (fin3StageEquiv.symm_apply_apply 1)
  · exact (GoodFiltration.ofOrdinalStages_adjoined _ _ _ fin3Stage2).trans
      (fin3StageEquiv.symm_apply_apply 2)
  · exact (GoodFiltration.ofOrdinalStages_earlier_iff _ _ _ fin3Stage1 0).2
      ((Nat.cast_lt (α := Ordinal.{0})).mpr (by decide : 0 < 1))
  · intro h
    have hlt := (GoodFiltration.ofOrdinalStages_earlier_iff _ _ _ fin3Stage1 1).1 h
    exact lt_irrefl ((1 : ℕ) : Ordinal.{0}) hlt

/-! ## Positive witness 2: explicit good filtration of length `ω` on `SimplexCategory` -/

private noncomputable def simplexStageEquiv :
    SimplexCategory ≃ Set.Iio Ordinal.omega0.{0} where
  toFun x := ⟨(x.len : Ordinal.{0}), nat_lt_omega0 x.len⟩
  invFun β := SimplexCategory.mk (Ordinal.lt_omega0.1 β.property).choose
  left_inv x := by
    apply SimplexCategory.ext
    exact Nat.cast_injective (Ordinal.lt_omega0.1 (nat_lt_omega0 x.len)).choose_spec.symm
  right_inv β := by
    apply Subtype.ext
    exact (Ordinal.lt_omega0.1 β.property).choose_spec.symm

/-- The canonical good filtration of length `ω` on `SimplexCategory` (HTT Example A.2.9.5),
adjoining `⦋n⦌` at stage `n < ω`. -/
private noncomputable def simplexGoodFiltration :
    GoodFiltration simplexReedyCategory.left simplexReedyCategory.right :=
  GoodFiltration.ofOrdinalStages Ordinal.omega0.{0} simplexStageEquiv fun a b h ↦ by
    have hlt : a.len < b.len := by
      induction h with
      | single hs =>
        exact SimplexCategory.reedyStructure.deg_lt_of_reedyStep hs
      | tail _ hs ih =>
        exact lt_trans ih (SimplexCategory.reedyStructure.deg_lt_of_reedyStep hs)
    exact Nat.cast_lt.mpr hlt

/-- At every finite stage `n < ω`, `simplexGoodFiltration` adjoins `⦋n⦌`, puts `⦋0⦌` before
stage `1` and excludes `⦋1⦌`, and restricts the simplex factorization system to `J_n`. -/
example (n : ℕ) :
    simplexGoodFiltration.adjoined ⟨(n : Ordinal.{0}), nat_lt_omega0 n⟩ =
      SimplexCategory.mk n ∧
    simplexGoodFiltration.earlier ⟨((1 : ℕ) : Ordinal.{0}), nat_lt_omega0 1⟩
      (SimplexCategory.mk 0) ∧
    ¬ simplexGoodFiltration.earlier ⟨((1 : ℕ) : Ordinal.{0}), nat_lt_omega0 1⟩
      (SimplexCategory.mk 1) ∧
    IsOrthogonalFactorizationSystem
      (simplexReedyCategory.left.inverseImage
        (simplexGoodFiltration.stage ⟨(n : Ordinal.{0}), nat_lt_omega0 n⟩).ι)
      (simplexReedyCategory.right.inverseImage
        (simplexGoodFiltration.stage ⟨(n : Ordinal.{0}), nat_lt_omega0 n⟩).ι) := by
  refine ⟨?_, ?_, ?_,
    simplexGoodFiltration.orthogonalFactorizationSystem_stage simplexReedyCategory
      ⟨(n : Ordinal.{0}), nat_lt_omega0 n⟩⟩
  · exact (GoodFiltration.ofOrdinalStages_adjoined _ _ _
      ⟨(n : Ordinal.{0}), nat_lt_omega0 n⟩).trans
      (simplexStageEquiv.symm_apply_apply (SimplexCategory.mk n))
  · exact (GoodFiltration.ofOrdinalStages_earlier_iff _ _ _
      ⟨((1 : ℕ) : Ordinal.{0}), nat_lt_omega0 1⟩ (SimplexCategory.mk 0)).2
      ((Nat.cast_lt (α := Ordinal.{0})).mpr (by decide : 0 < 1))
  · intro h
    have hlt := (GoodFiltration.ofOrdinalStages_earlier_iff _ _ _
      ⟨((1 : ℕ) : Ordinal.{0}), nat_lt_omega0 1⟩ (SimplexCategory.mk 1)).1 h
    exact lt_irrefl ((1 : ℕ) : Ordinal.{0}) hlt

/-! ## Negative witness 1: a filtration on `Fin 3` violating clause (b) -/

/-- A permutation of `Fin 3` placing `2` at stage `1` before its predecessor `1` at stage `2`. -/
private def badRank : Fin 3 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

private theorem badRank_lt_three (x : Fin 3) : badRank x < 3 := by
  fin_cases x <;> decide

private theorem badRank_injective : Function.Injective badRank := by
  intro x y h
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)

private def badStage (β : Set.Iio ((3 : ℕ) : Ordinal.{0})) : ObjectProperty (Fin 3) :=
  fun x ↦ (badRank x : Ordinal.{0}) ≤ β.val

private def badEarlier (β : Set.Iio ((3 : ℕ) : Ordinal.{0})) : ObjectProperty (Fin 3) :=
  fun x ↦ ∃ γ : Set.Iio ((3 : ℕ) : Ordinal.{0}), γ < β ∧ badStage γ x

private theorem badStage_exhaustive :
    ∀ x : Fin 3, ∃ β₀ : Set.Iio ((3 : ℕ) : Ordinal.{0}),
      ∀ β : Set.Iio ((3 : ℕ) : Ordinal.{0}), β₀ ≤ β → badStage β x :=
  fun x ↦ ⟨⟨(badRank x : Ordinal.{0}), nat_lt_three_ord (badRank x) (badRank_lt_three x)⟩,
    fun _ hle ↦ hle⟩

private theorem badEarlier_iff (β : Set.Iio ((3 : ℕ) : Ordinal.{0})) (x : Fin 3) :
    badEarlier β x ↔ (badRank x : Ordinal.{0}) < β.val := by
  constructor
  · rintro ⟨γ, hγ, hx⟩
    exact lt_of_le_of_lt hx hγ
  · intro hlt
    exact ⟨⟨(badRank x : Ordinal.{0}), nat_lt_three_ord (badRank x) (badRank_lt_three x)⟩,
      hlt, le_rfl⟩

/-- `badStage` satisfies exhaustiveness and adjoins a single new object at every stage,
yet violates clause (b) of HTT Notation A.2.9.11 at stage `1` because `1 ≺ 2` while `1 ∉ J_{<1}`. -/
example :
    (∀ x : Fin 3, ∃ β₀ : Set.Iio ((3 : ℕ) : Ordinal.{0}),
      ∀ β : Set.Iio ((3 : ℕ) : Ordinal.{0}), β₀ ≤ β → badStage β x) ∧
    (∀ β : Set.Iio ((3 : ℕ) : Ordinal.{0}), ∃ j : Fin 3,
      ¬ badEarlier β j ∧ ∀ x : Fin 3, badStage β x ↔ badEarlier β x ∨ x = j) ∧
    ¬ (∀ β : Set.Iio ((3 : ℕ) : Ordinal.{0}), ∃ j : Fin 3,
      ¬ badEarlier β j ∧
      (∀ x : Fin 3, badStage β x ↔ badEarlier β x ∨ x = j) ∧
      (∀ x : Fin 3, reedyStrictClosure fin3Reedy.left fin3Reedy.right x j → badEarlier β x)) := by
  refine ⟨badStage_exhaustive, ?_, ?_⟩
  · intro β
    obtain ⟨n, hn, hβ⟩ := ord_lt_three_exists β.property
    let j : Fin 3 := match n with
      | 0 => 0
      | 1 => 2
      | _ => 1
    have hjrank : (badRank j : Ordinal.{0}) = β.val := by
      rw [hβ]
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> rfl
    refine ⟨j, ?_, ?_⟩
    · rw [badEarlier_iff, hjrank]
      exact lt_irrefl _
    · intro x
      rw [badStage, badEarlier_iff, le_iff_lt_or_eq]
      refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ h ▸ hjrank⟩
      exact badRank_injective (Nat.cast_injective (h.trans hjrank.symm))
  · intro hgood
    let β₁ : Set.Iio ((3 : ℕ) : Ordinal.{0}) :=
      ⟨((1 : ℕ) : Ordinal.{0}), nat_lt_three_ord 1 (by decide)⟩
    obtain ⟨j, _, hiff, hpred⟩ := hgood β₁
    have hj2 : j = 2 := by
      have h2mem : badStage β₁ 2 := le_rfl
      rcases (hiff 2).1 h2mem with hear | hEq
      · exfalso
        rw [badEarlier_iff] at hear
        exact lt_irrefl ((1 : ℕ) : Ordinal.{0}) hear
      · exact hEq.symm
    subst hj2
    have h12 : reedyStrictClosure fin3Reedy.left fin3Reedy.right 1 2 :=
      reedyStrictClosure_iso_top_iff.2 (by decide : (1 : Fin 3) < 2)
    have h1ear : badEarlier β₁ 1 := hpred 1 h12
    rw [badEarlier_iff] at h1ear
    have h21 : 2 < 1 := Nat.cast_lt.mp h1ear
    omega

/-! ## Negative witness 2: no good filtration exists on `ℤ` (converse of Remark A.2.9.12) -/

/-- Because `ℤ` has an infinite descending chain `0 ≻ -1 ≻ -2 ≻ ⋯`, there is no good
filtration of `ℤ` for `(isomorphisms, ⊤)`. -/
example :
    IsEmpty (GoodFiltration (MorphismProperty.isomorphisms ℤ) (⊤ : MorphismProperty ℤ)) := by
  refine ⟨fun F ↦ ?_⟩
  have hwf : WellFounded (reedyStep (MorphismProperty.isomorphisms ℤ) (⊤ : MorphismProperty ℤ)) :=
    (wellFounded_reedyStep_iff_nonempty_goodFiltration _ _).2 ⟨F⟩
  have hempty := (wellFounded_reedyStep_iff.1 hwf)
  exact hempty.false ⟨fun n : ℕ ↦ -(n : ℤ), fun n ↦
    reedyStep_iso_top_iff.2 (by dsimp only; omega)⟩

end HigherToposTheory.Examples.ReedyGoodFiltrations
