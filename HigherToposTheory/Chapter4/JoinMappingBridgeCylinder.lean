module

public import HigherToposTheory.Chapter4.JoinMappingFourArrowChain
import all HigherToposTheory.Chapter4.JoinMappingFourArrowChain
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter4.JoinMappingBridge
import all HigherToposTheory.Chapter4.JoinMappingBridgeStructure
import all HigherToposTheory.Chapter4.JoinParameterComparison
import all HigherToposTheory.Chapter4.NaturalJoinMappingComparison
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import all LeanFormalizations.Quasicategories.RightMappingSpaces
import all LeanFormalizations.Quasicategories.StandardCylinderPointJoin

/-!
# Cylinder comparison between the join bridge and the common fat cylinder

This module constructs the canonical simplicial map
`bridgeCylinderToTarget p q : cylinderMappingFiber x y ⟶ joinMappingComparisonTarget p q`
from the fixed-endpoint cylinder fiber of the two-object bridge `D = joinMappingBridge p q`
to the common cylinder target of HTT Lemma 4.1.1.5, and proves that it strictly intertwines
both one-sided comparisons:

* `(joinLeftMappingIsoBridgeRightMapping p q).hom ≫ rightMappingSpaceCylinderInclusion x y ≫
    bridgeCylinderToTarget p q = joinLeftMappingComparison p q`
* `(joinRightMappingIsoBridgeLeftMapping p q).hom ≫ leftMappingSpaceToCylinderFiber x y ≫
    bridgeCylinderToTarget p q = joinRightMappingToCommon p q`

Consequently, comparing `joinMappingFourArrowIso p q` with `joinMappingHomotopyIso p q` in
`KanHomotopyCategory` reduces directly to comparing the four-arrow isomorphism and the
cylinder zigzag between `rightMappingSpace x y` and `leftMappingSpace x y` for an arbitrary
quasicategory `D`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

section CutDiagonal

private theorem fin2_eq_zero_or_one_cyl (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private theorem stdSimplex_hom_ext_eval {m n : SimplexCategory}
    {f g : SSet.stdSimplex.{u}.obj m ⟶ SSet.stdSimplex.{u}.obj n}
    (h : ∀ i : Fin (m.len + 1),
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom i =
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv g)).toOrderHom i) :
    f = g := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  exact congrArg Fin.val (h i)

private theorem cut_split_exists {n : SimplexCategory} (cut : n ⟶ ⦋1⦌)
    (h0 : ¬ ∀ i, cut.toOrderHom i = 0) (h1 : ¬ ∀ i, cut.toOrderHom i = 1) :
    ∃ a b : ℕ, a + b + 1 = n.len ∧
      (∀ i : Fin (n.len + 1), i.val ≤ a → cut.toOrderHom i = 0) ∧
      (∀ i : Fin (n.len + 1), a < i.val → cut.toOrderHom i = 1) := by
  have hzero : cut.toOrderHom 0 = 0 := by
    rcases fin2_eq_zero_or_one_cyl (cut.toOrderHom 0) with hc | hc
    · exact hc
    · exfalso; apply h1; intro i
      exact le_antisymm (Fin.le_last _) (hc ▸ cut.toOrderHom.monotone (Fin.zero_le i))
  have hone : cut.toOrderHom (Fin.last n.len) = 1 := by
    rcases fin2_eq_zero_or_one_cyl (cut.toOrderHom (Fin.last n.len)) with hc | hc
    · exfalso; apply h0; intro i
      exact le_antisymm (hc ▸ cut.toOrderHom.monotone (Fin.le_last i)) (Fin.zero_le _)
    · exact hc
  let S : Finset (Fin (n.len + 1)) := Finset.univ.filter (fun i ↦ cut.toOrderHom i = 0)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
  let m : Fin (n.len + 1) := S.max' hS
  have hm0 : cut.toOrderHom m = 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hm_lt : m.val < n.len := by
    by_contra hge
    have hmeq : m = Fin.last n.len := Fin.ext (by have := m.isLt; simp only [Fin.val_last]; omega)
    rw [hmeq, hone] at hm0
    exact absurd hm0 (by decide)
  refine ⟨m.val, n.len - 1 - m.val, by omega, ?_, ?_⟩
  · intro i hi
    have hle : i ≤ m := hi
    exact le_antisymm (hm0 ▸ cut.toOrderHom.monotone hle) (Fin.zero_le _)
  · intro i hi
    rcases fin2_eq_zero_or_one_cyl (cut.toOrderHom i) with hc | hc
    · exfalso
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      have hle : i ≤ m := Finset.le_max' S i hmem
      exact absurd hle (not_le_of_gt hi)
    · exact hc

private theorem eqToHom_simplex_toOrderHom {m n : SimplexCategory} (h : m = n)
    (i : Fin (m.len + 1)) :
    ((eqToHom h).toOrderHom i).val = i.val := by
  subst h; rfl

private theorem inl'_toOrderHom_val (a b : ℕ) (i : Fin (a + 1)) :
    ((AugmentedSimplexCategory.inl' ⦋a⦌ ⦋b⦌).toOrderHom i).val = i.val := by
  simp only [AugmentedSimplexCategory.inl'_eval, Fin.val_cast, Fin.val_castAdd]

private theorem inr'_toOrderHom_val (a b : ℕ) (i : Fin (b + 1)) :
    ((AugmentedSimplexCategory.inr' ⦋a⦌ ⦋b⦌).toOrderHom i).val = a + 1 + i.val := by
  simp only [AugmentedSimplexCategory.inr'_eval, Fin.val_cast, Fin.val_natAdd]

private theorem rev_map_toOrderHom_val {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    ((SimplexCategory.rev.map f).toOrderHom i).val = n.len - (f.toOrderHom i.rev).val := by
  change ((f.toOrderHom i.rev).rev).val = _
  rw [Fin.val_rev]
  omega

private def cutDiagSplitιL {a b : ℕ} {n : SimplexCategory} (hab : a + b + 1 = n.len)
    (cut : n ⟶ ⦋1⦌)
    (hle : ∀ i : Fin (n.len + 1), i.val ≤ a → cut.toOrderHom i = 0) :
    (Δ[a] : SSet.{u}) ⟶ (cutLeftFiber.{u} cut : SSet.{u}) :=
  let hneq : (⦋a + b + 1⦌ : SimplexCategory) = n := by cases n; congr 1
  let fL : ⦋a⦌ ⟶ n := AugmentedSimplexCategory.inl' ⦋a⦌ ⦋b⦌ ≫ eqToHom hneq
  { app d := ↾fun α ↦ ⟨(SSet.stdSimplex.map fL).app d α, fun i ↦ by
      apply hle
      have hval : ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map fL).app d α)).toOrderHom i).val =
          ((SSet.stdSimplex.objEquiv α).toOrderHom i).val := by
        change ((eqToHom hneq).toOrderHom
          ((AugmentedSimplexCategory.inl' ⦋a⦌ ⦋b⦌).toOrderHom
            ((SSet.stdSimplex.objEquiv α).toOrderHom i))).val = _
        rw [eqToHom_simplex_toOrderHom hneq, inl'_toOrderHom_val]
      rw [hval]
      exact Nat.lt_succ_iff.mp ((SSet.stdSimplex.objEquiv α).toOrderHom i).isLt⟩
    naturality _ _ _ := by
      apply ConcreteCategory.hom_ext; intro α; apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective; rfl }

private def cutDiagSplitιR {a b : ℕ} {n : SimplexCategory} (hab : a + b + 1 = n.len)
    (cut : n ⟶ ⦋1⦌)
    (hgt : ∀ i : Fin (n.len + 1), a < i.val → cut.toOrderHom i = 1) :
    (Δ[b] : SSet.{u}) ⟶ (cutRightFiber.{u} cut : SSet.{u}) :=
  let hneq : (⦋a + b + 1⦌ : SimplexCategory) = n := by cases n; congr 1
  let fR : ⦋b⦌ ⟶ n := AugmentedSimplexCategory.inr' ⦋a⦌ ⦋b⦌ ≫ eqToHom hneq
  { app d := ↾fun α ↦ ⟨(SSet.stdSimplex.map fR).app d α, fun i ↦ by
      apply hgt
      have hval : ((SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map fR).app d α)).toOrderHom i).val =
          a + 1 + ((SSet.stdSimplex.objEquiv α).toOrderHom i).val := by
        change ((eqToHom hneq).toOrderHom
          ((AugmentedSimplexCategory.inr' ⦋a⦌ ⦋b⦌).toOrderHom
            ((SSet.stdSimplex.objEquiv α).toOrderHom i))).val = _
        rw [eqToHom_simplex_toOrderHom hneq, inr'_toOrderHom_val]
      rw [hval]
      omega⟩
    naturality _ _ _ := by
      apply ConcreteCategory.hom_ext; intro α; apply Subtype.ext
      apply SSet.stdSimplex.objEquiv.injective; rfl }

private def cutDiagSplit {a b : ℕ} {n : SimplexCategory} (hab : a + b + 1 = n.len)
    (cut : n ⟶ ⦋1⦌)
    (hle : ∀ i : Fin (n.len + 1), i.val ≤ a → cut.toOrderHom i = 0)
    (hgt : ∀ i : Fin (n.len + 1), a < i.val → cut.toOrderHom i = 1) :
    SSet.stdSimplex.{u}.obj n ⟶
      simplicialJoin (cutLeftFiber.{u} cut : SSet.{u}) (cutRightFiber.{u} cut : SSet.{u}) :=
  let hneq : (⦋a + b + 1⦌ : SimplexCategory) = n := by cases n; congr 1
  SSet.stdSimplex.map (eqToHom hneq.symm) ≫
    (simplicialJoinStdIso.{u} a b).inv ≫
    simplicialJoinBifunctor.map (cutDiagSplitιL.{u} hab cut hle ×ₘ cutDiagSplitιR.{u} hab cut hgt)

private def cutLeftAll {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) (h0 : ∀ i, cut.toOrderHom i = 0) :
    SSet.stdSimplex.{u}.obj n ⟶ (cutLeftFiber.{u} cut : SSet.{u}) where
  app _ := ↾fun α ↦ ⟨α, fun _ ↦ h0 _⟩
  naturality _ _ _ := rfl

private def cutRightAll {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) (h1 : ∀ i, cut.toOrderHom i = 1) :
    SSet.stdSimplex.{u}.obj n ⟶ (cutRightFiber.{u} cut : SSet.{u}) where
  app _ := ↾fun α ↦ ⟨α, fun _ ↦ h1 _⟩
  naturality _ _ _ := rfl

/-- The diagonal simplex `Δ[n] ⟶ cutLeftFiber cut ⋆ cutRightFiber cut` placing vertices with
`cut i = 0` in the left cut fiber and vertices with `cut i = 1` in the right cut fiber. -/
def cutDiagSimplex {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    SSet.stdSimplex.{u}.obj n ⟶
      simplicialJoin (cutLeftFiber.{u} cut : SSet.{u}) (cutRightFiber.{u} cut : SSet.{u}) := by
  classical
  by_cases h0 : ∀ i, cut.toOrderHom i = 0
  · exact cutLeftAll.{u} cut h0 ≫ simplicialJoinInl _ _
  · by_cases h1 : ∀ i, cut.toOrderHom i = 1
    · exact cutRightAll.{u} cut h1 ≫ simplicialJoinInr _ _
    · let hs := cut_split_exists cut h0 h1
      exact cutDiagSplit.{u} hs.choose_spec.choose_spec.1 cut
        hs.choose_spec.choose_spec.2.1
        hs.choose_spec.choose_spec.2.2

private theorem cylinderToJoinBlocks_comp_stdIso {m a b : ℕ}
    (f : ⦋m⦌ ⟶ ⦋a⦌) (g : ⦋m⦌ ⟶ ⦋b⦌) :
    cylinderToJoinBlocks.{u} f g ≫ (HigherToposTheory.simplicialJoinStdIso.{u} a b).hom =
      cylinderToOrdinalBlocks.{u} f g := by
  simp only [cylinderToJoinBlocks, HigherToposTheory.simplicialJoinStdIso, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem cutDiagSplit_comp_ι {a b len : ℕ} (hab : a + b + 1 = len)
    (cut : ⦋len⦌ ⟶ ⦋1⦌)
    (hle : ∀ i : Fin (len + 1), i.val ≤ a → cut.toOrderHom i = 0)
    (hgt : ∀ i : Fin (len + 1), a < i.val → cut.toOrderHom i = 1) :
    cutDiagSplit.{u} hab cut hle hgt ≫
        simplicialJoinBifunctor.map ((cutLeftFiber.{u} cut).ι ×ₘ (cutRightFiber.{u} cut).ι) ≫
        (HigherToposTheory.simplicialJoinStdIso.{u} len len).hom =
      lift (SSet.stdSimplex.map cut) (𝟙 (Δ[len] : SSet.{u})) ≫
        cylinderToOrdinalBlocks (𝟙 ⦋len⦌) (𝟙 ⦋len⦌) := by
  subst hab
  unfold cutDiagSplit
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  rw [← Functor.map_comp_assoc]
  change (simplicialJoinStdIso.{u} a b).inv ≫
      simplicialJoinBifunctor.map
        (SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋a⦌ ⦋b⦌) ×ₘ
          SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋a⦌ ⦋b⦌)) ≫
      (simplicialJoinStdIso.{u} (a + b + 1) (a + b + 1)).hom = _
  rw [simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]
  apply stdSimplex_hom_ext_eval
  intro i
  change (AugmentedSimplexCategory.tensorHomOf
      (AugmentedSimplexCategory.inl' ⦋a⦌ ⦋b⦌)
      (AugmentedSimplexCategory.inr' ⦋a⦌ ⦋b⦌)).toOrderHom i =
    cylinderOrdinalBlocks (𝟙 ⦋a + b + 1⦌) (𝟙 ⦋a + b + 1⦌) (cut.toOrderHom i, i)
  by_cases hi : i.val ≤ a
  · have hci : cut.toOrderHom i = 0 := hle i hi
    simp only [cylinderOrdinalBlocks, OrderHom.coe_mk, hci, ↓reduceIte]
    let i' : Fin (a + 1) := ⟨i.val, Nat.lt_succ_of_le hi⟩
    have hi_eq : i = (AugmentedSimplexCategory.inl' ⦋a⦌ ⦋b⦌).toOrderHom i' := by
      apply Fin.ext
      exact (inl'_toOrderHom_val a b i').symm
    rw [hi_eq]
    exact (congrArg (fun φ ↦ φ.toOrderHom i')
      (AugmentedSimplexCategory.inl_comp_tensorHom
        (x₁ := .of ⦋a⦌) (y₁ := .of ⦋a + b + 1⦌) (x₂ := .of ⦋b⦌) (y₂ := .of ⦋a + b + 1⦌)
        (AugmentedSimplexCategory.inl' ⦋a⦌ ⦋b⦌) (AugmentedSimplexCategory.inr' ⦋a⦌ ⦋b⦌))).trans
      (Fin.ext rfl)
  · have hgt_i : a < i.val := Nat.lt_of_not_ge hi
    have hci : cut.toOrderHom i = 1 := hgt i hgt_i
    simp only [cylinderOrdinalBlocks, OrderHom.coe_mk, hci, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ↓reduceIte]
    let i' : Fin (b + 1) := ⟨i.val - (a + 1), by
      have hlt : i.val < a + b + 1 + 1 := i.isLt
      omega⟩
    have hi_eq : i = (AugmentedSimplexCategory.inr' ⦋a⦌ ⦋b⦌).toOrderHom i' := by
      apply Fin.ext
      rw [inr'_toOrderHom_val]
      dsimp only [i']
      omega
    rw [hi_eq]
    exact (congrArg (fun φ ↦ φ.toOrderHom i')
      (AugmentedSimplexCategory.inr_comp_tensorHom
        (x₁ := .of ⦋a⦌) (y₁ := .of ⦋a + b + 1⦌) (x₂ := .of ⦋b⦌) (y₂ := .of ⦋a + b + 1⦌)
        (AugmentedSimplexCategory.inl' ⦋a⦌ ⦋b⦌) (AugmentedSimplexCategory.inr' ⦋a⦌ ⦋b⦌))).trans
      (Fin.ext rfl)

/-- Including the cut fibers back into `Δ[n]`, `cutDiagSimplex cut` recovers the standard block
cylinder map `cylinderToJoinBlocks (𝟙 n) (𝟙 n)` evaluated at `cut`. -/
theorem cutDiagSimplex_comp_ι {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    cutDiagSimplex.{u} cut ≫
        simplicialJoinBifunctor.map ((cutLeftFiber.{u} cut).ι ×ₘ (cutRightFiber.{u} cut).ι) =
      lift (SSet.stdSimplex.map cut) (𝟙 (SSet.stdSimplex.{u}.obj n)) ≫
        cylinderToJoinBlocks (𝟙 ⦋n.len⦌) (𝟙 ⦋n.len⦌) := by
  classical
  apply (cancel_mono (HigherToposTheory.simplicialJoinStdIso.{u} n.len n.len).hom).1
  rw [Category.assoc, Category.assoc, cylinderToJoinBlocks_comp_stdIso]
  unfold cutDiagSimplex
  split_ifs with h0 h1
  · simp only [Category.assoc]
    rw [reassoc_of% (simplicialJoinInl_naturality (cutLeftFiber.{u} cut).ι (cutRightFiber.{u} cut).ι)]
    have hι : cutLeftAll.{u} cut h0 ≫ (cutLeftFiber.{u} cut).ι = 𝟙 (SSet.stdSimplex.{u}.obj n) := rfl
    rw [← Category.assoc _ (cutLeftFiber.{u} cut).ι, hι, Category.id_comp,
      simplicialJoinStdIso_inl]
    apply stdSimplex_hom_ext_eval
    intro i
    change (AugmentedSimplexCategory.inl' ⦋n.len⦌ ⦋n.len⦌).toOrderHom i =
      cylinderOrdinalBlocks (𝟙 ⦋n.len⦌) (𝟙 ⦋n.len⦌) (cut.toOrderHom i, i)
    simp only [cylinderOrdinalBlocks, OrderHom.coe_mk, h0 i, ↓reduceIte]
    rfl
  · simp only [Category.assoc]
    rw [reassoc_of% (simplicialJoinInr_naturality (cutLeftFiber.{u} cut).ι (cutRightFiber.{u} cut).ι)]
    have hι : cutRightAll.{u} cut h1 ≫ (cutRightFiber.{u} cut).ι = 𝟙 (SSet.stdSimplex.{u}.obj n) := rfl
    rw [← Category.assoc _ (cutRightFiber.{u} cut).ι, hι, Category.id_comp,
      simplicialJoinStdIso_inr]
    apply stdSimplex_hom_ext_eval
    intro i
    change (AugmentedSimplexCategory.inr' ⦋n.len⦌ ⦋n.len⦌).toOrderHom i =
      cylinderOrdinalBlocks (𝟙 ⦋n.len⦌) (𝟙 ⦋n.len⦌) (cut.toOrderHom i, i)
    simp only [cylinderOrdinalBlocks, OrderHom.coe_mk, h1 i, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ↓reduceIte]
    rfl
  · cases n with | mk len =>
    exact cutDiagSplit_comp_ι _ cut _ _

/-- `cutDiagSimplex` is strictly natural in simplex operators `f : m ⟶ n`. -/
theorem cutDiagSimplex_natural {m n : SimplexCategory} (f : m ⟶ n) (cut : n ⟶ ⦋1⦌) :
    SSet.stdSimplex.map f ≫ cutDiagSimplex.{u} cut =
      cutDiagSimplex.{u} (f ≫ cut) ≫
        simplicialJoinBifunctor.map (cutLeftFiberMap.{u} f cut ×ₘ cutRightFiberMap.{u} f cut) := by
  have : Mono (simplicialJoinBifunctor.map
      ((cutLeftFiber.{u} cut).ι ×ₘ (cutRightFiber.{u} cut).ι)) :=
    simplicialJoin_map_mono _ _
  apply (cancel_mono (simplicialJoinBifunctor.map
    ((cutLeftFiber.{u} cut).ι ×ₘ (cutRightFiber.{u} cut).ι))).1
  rw [Category.assoc, cutDiagSimplex_comp_ι, Category.assoc, ← Functor.map_comp]
  have hL : cutLeftFiberMap.{u} f cut ≫ (cutLeftFiber.{u} cut).ι =
      (cutLeftFiber.{u} (f ≫ cut)).ι ≫ SSet.stdSimplex.map f := rfl
  have hR : cutRightFiberMap.{u} f cut ≫ (cutRightFiber.{u} cut).ι =
      (cutRightFiber.{u} (f ≫ cut)).ι ≫ SSet.stdSimplex.map f := rfl
  have hfac : (cutLeftFiberMap.{u} f cut ×ₘ cutRightFiberMap.{u} f cut) ≫
      ((cutLeftFiber.{u} cut).ι ×ₘ (cutRightFiber.{u} cut).ι) =
      ((cutLeftFiber.{u} (f ≫ cut)).ι ×ₘ (cutRightFiber.{u} (f ≫ cut)).ι) ≫
        (SSet.stdSimplex.map f ×ₘ SSet.stdSimplex.map f) := by
    apply Prod.hom_ext <;> simp [hL, hR]
  rw [hfac, Functor.map_comp, ← Category.assoc (cutDiagSimplex.{u} (f ≫ cut)),
    cutDiagSimplex_comp_ι, Category.assoc]
  cases m with | mk mlen =>
  cases n with | mk nlen =>
  dsimp only [SimplexCategory.len_mk, HigherToposTheory.simplicialJoinBifunctor]
  rw [cylinderToJoinBlocks_postcomp]
  simp only [Category.id_comp]
  have hpre : SSet.stdSimplex.map f ≫ lift (SSet.stdSimplex.map cut) (𝟙 (Δ[nlen] : SSet.{u})) =
      lift (SSet.stdSimplex.map (f ≫ cut)) (𝟙 (Δ[mlen] : SSet.{u})) ≫
        ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map f) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.stdSimplex.map_comp]
    · simp
  rw [← Category.assoc, hpre, Category.assoc, cylinderToJoinBlocks_precomp, Category.comp_id]

private theorem joinOpIso_stdSimplex_stdIso_ab (a b : ℕ) :
    (joinOpIso (Δ[a] : SSet.{u}) Δ[b]).hom ≫
        simplicialJoinBifunctor.map
          ((SSet.stdSimplex.opIso ⦋b⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋a⦌).hom) ≫
        (simplicialJoinStdIso.{u} b a).hom =
      SSet.opFunctor.map (simplicialJoinStdIso.{u} a b).hom ≫
        (SSet.stdSimplex.opIso ⦋a + b + 1⦌).hom ≫
        SSet.stdSimplex.map (eqToHom (by congr 1; omega) : ⦋a + b + 1⦌ ⟶ ⦋b + a + 1⦌) := by
  apply (cancel_epi (SSet.opFunctor.map (simplicialJoinStdIso.{u} a b).inv)).1
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp]
  apply (cancel_epi (SSet.stdSimplex.opIso ⦋a + b + 1⦌).inv).1
  rw [Iso.inv_hom_id_assoc]
  have heq_ab : (⦋a + b + 1⦌ : SimplexCategory) = ⦋b + a + 1⦌ := by congr 1; omega
  have hinl : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋b⦌ ⦋a⦌ ≫ eqToHom heq_ab.symm) ≫
      ((SSet.stdSimplex.opIso ⦋a + b + 1⦌).inv ≫
        SSet.opFunctor.map (simplicialJoinStdIso.{u} a b).inv ≫
        (joinOpIso _ _).hom ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋b⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋a⦌).hom) ≫
        (simplicialJoinStdIso.{u} b a).hom) =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋b⦌ ⦋a⦌) := by
    have hrev : SimplexCategory.rev.map (AugmentedSimplexCategory.inl' ⦋b⦌ ⦋a⦌ ≫ eqToHom heq_ab.symm) =
        AugmentedSimplexCategory.inr' ⦋a⦌ ⦋b⦌ := by
      ext i
      rw [rev_map_toOrderHom_val]
      dsimp only [SimplexCategory.rev_obj]
      rw [inr'_toOrderHom_val]
      change (a + b + 1) - ((eqToHom heq_ab.symm).toOrderHom
        ((AugmentedSimplexCategory.inl' ⦋b⦌ ⦋a⦌).toOrderHom i.rev)).val = a + 1 + i.val
      rw [eqToHom_simplex_toOrderHom heq_ab.symm, inl'_toOrderHom_val, Fin.val_rev]
      have hi : i.val ≤ b := Nat.lt_succ_iff.mp i.isLt
      omega
    have h1 := stdSimplex_opIso_inv_naturality.{u} (AugmentedSimplexCategory.inl' ⦋b⦌ ⦋a⦌ ≫ eqToHom heq_ab.symm)
    rw [hrev] at h1
    rw [← Category.assoc, h1, Category.assoc, ← Functor.map_comp_assoc]
    have hinr : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋a⦌ ⦋b⦌) ≫
        (simplicialJoinStdIso.{u} a b).inv = simplicialJoinInr _ _ := by
      rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hinr, reassoc_of% (joinOpIso_inr (Δ[a] : SSet.{u}) Δ[b]),
      reassoc_of% (simplicialJoinInl_naturality (SSet.stdSimplex.opIso ⦋b⦌).hom (SSet.stdSimplex.opIso ⦋a⦌).hom),
      Iso.inv_hom_id_assoc, simplicialJoinStdIso_inl]
  have hinr : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋b⦌ ⦋a⦌ ≫ eqToHom heq_ab.symm) ≫
      ((SSet.stdSimplex.opIso ⦋a + b + 1⦌).inv ≫
        SSet.opFunctor.map (simplicialJoinStdIso.{u} a b).inv ≫
        (joinOpIso _ _).hom ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso ⦋b⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋a⦌).hom) ≫
        (simplicialJoinStdIso.{u} b a).hom) =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋b⦌ ⦋a⦌) := by
    have hrev : SimplexCategory.rev.map (AugmentedSimplexCategory.inr' ⦋b⦌ ⦋a⦌ ≫ eqToHom heq_ab.symm) =
        AugmentedSimplexCategory.inl' ⦋a⦌ ⦋b⦌ := by
      ext i
      rw [rev_map_toOrderHom_val]
      dsimp only [SimplexCategory.rev_obj]
      rw [inl'_toOrderHom_val]
      change (a + b + 1) - ((eqToHom heq_ab.symm).toOrderHom
        ((AugmentedSimplexCategory.inr' ⦋b⦌ ⦋a⦌).toOrderHom i.rev)).val = i.val
      rw [eqToHom_simplex_toOrderHom heq_ab.symm, inr'_toOrderHom_val, Fin.val_rev]
      have hi : i.val ≤ a := Nat.lt_succ_iff.mp i.isLt
      omega
    have h1 := stdSimplex_opIso_inv_naturality.{u} (AugmentedSimplexCategory.inr' ⦋b⦌ ⦋a⦌ ≫ eqToHom heq_ab.symm)
    rw [hrev] at h1
    rw [← Category.assoc, h1, Category.assoc, ← Functor.map_comp_assoc]
    have hinl' : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋a⦌ ⦋b⦌) ≫
        (simplicialJoinStdIso.{u} a b).inv = simplicialJoinInl _ _ := by
      rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hinl', reassoc_of% (joinOpIso_inl (Δ[a] : SSet.{u}) Δ[b]),
      reassoc_of% (simplicialJoinInr_naturality (SSet.stdSimplex.opIso ⦋b⦌).hom (SSet.stdSimplex.opIso ⦋a⦌).hom),
      Iso.inv_hom_id_assoc, simplicialJoinStdIso_inr]
  apply stdSimplex_hom_ext_eval
  intro i
  have hcomp_eval : ∀ {m : SimplexCategory} (α : m ⟶ ⦋a + b + 1⦌)
      (ψ : (Δ[a + b + 1] : SSet.{u}) ⟶ Δ[b + a + 1]) (j : Fin (m.len + 1)),
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.stdSimplex.map α ≫ ψ))).toOrderHom j =
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv ψ)).toOrderHom (α.toOrderHom j) := by
    intro m α ψ j
    rw [← SSet.yonedaEquiv_naturality]
    rfl
  by_cases hi : i.val ≤ b
  · let i' : Fin (b + 1) := ⟨i.val, Nat.lt_succ_of_le hi⟩
    have hi_eq : i = (AugmentedSimplexCategory.inl' ⦋b⦌ ⦋a⦌ ≫ eqToHom heq_ab.symm).toOrderHom i' := by
      apply Fin.ext
      change i.val = ((eqToHom heq_ab.symm).toOrderHom
        ((AugmentedSimplexCategory.inl' ⦋b⦌ ⦋a⦌).toOrderHom i')).val
      rw [eqToHom_simplex_toOrderHom heq_ab.symm, inl'_toOrderHom_val]
    rw [hi_eq, ← hcomp_eval]
    have h := congrArg (fun φ ↦ (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv φ)).toOrderHom i') hinl
    refine h.trans (Fin.ext ?_)
    have hR : ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
        (SSet.stdSimplex.{u}.map (eqToHom heq_ab)))).toOrderHom
          ((AugmentedSimplexCategory.inl' ⦋b⦌ ⦋a⦌ ≫ eqToHom heq_ab.symm).toOrderHom i')).val =
        ((AugmentedSimplexCategory.inl' ⦋b⦌ ⦋a⦌).toOrderHom i').val := by
      change ((eqToHom heq_ab).toOrderHom ((eqToHom heq_ab.symm).toOrderHom
        ((AugmentedSimplexCategory.inl' ⦋b⦌ ⦋a⦌).toOrderHom i'))).val = _
      rw [eqToHom_simplex_toOrderHom heq_ab, eqToHom_simplex_toOrderHom heq_ab.symm]
    exact hR.symm
  · let i' : Fin (a + 1) := ⟨i.val - (b + 1), by have hi_lt : i.val < a + b + 2 := i.isLt; omega⟩
    have hi_eq : i = (AugmentedSimplexCategory.inr' ⦋b⦌ ⦋a⦌ ≫ eqToHom heq_ab.symm).toOrderHom i' := by
      apply Fin.ext
      change i.val = ((eqToHom heq_ab.symm).toOrderHom
        ((AugmentedSimplexCategory.inr' ⦋b⦌ ⦋a⦌).toOrderHom i')).val
      rw [eqToHom_simplex_toOrderHom heq_ab.symm, inr'_toOrderHom_val]
      dsimp only [i']
      omega
    rw [hi_eq, ← hcomp_eval]
    have h := congrArg (fun φ ↦ (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv φ)).toOrderHom i') hinr
    refine h.trans (Fin.ext ?_)
    have hR : ((SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
        (SSet.stdSimplex.{u}.map (eqToHom heq_ab)))).toOrderHom
          ((AugmentedSimplexCategory.inr' ⦋b⦌ ⦋a⦌ ≫ eqToHom heq_ab.symm).toOrderHom i')).val =
        ((AugmentedSimplexCategory.inr' ⦋b⦌ ⦋a⦌).toOrderHom i').val := by
      change ((eqToHom heq_ab).toOrderHom ((eqToHom heq_ab.symm).toOrderHom
        ((AugmentedSimplexCategory.inr' ⦋b⦌ ⦋a⦌).toOrderHom i'))).val = _
      rw [eqToHom_simplex_toOrderHom heq_ab, eqToHom_simplex_toOrderHom heq_ab.symm]
    exact hR.symm

private theorem joinOpIso_stdSimplex_stdIso (n : ℕ) :
    (joinOpIso (Δ[n] : SSet.{u}) Δ[n]).hom ≫
        simplicialJoinBifunctor.map
          ((SSet.stdSimplex.opIso ⦋n⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋n⦌).hom) ≫
        (simplicialJoinStdIso.{u} n n).hom =
      SSet.opFunctor.map (simplicialJoinStdIso.{u} n n).hom ≫
        (SSet.stdSimplex.opIso ⦋n + n + 1⦌).hom := by
  simpa only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] using
    joinOpIso_stdSimplex_stdIso_ab.{u} n n

private theorem joinOpIso_invol_std (a b : ℕ) :
    SSet.opFunctor.map (joinOpIso (Δ[a] : SSet.{u}) Δ[b]).hom ≫
        (joinOpIso (Δ[b] : SSet.{u}).op (Δ[a] : SSet.{u}).op).hom =
      SSet.opFunctorCompOpFunctorIso.hom.app (simplicialJoin (Δ[a] : SSet.{u}) Δ[b]) ≫
        simplicialJoinBifunctor.map
          (SSet.opFunctorCompOpFunctorIso.inv.app Δ[a] ×ₘ
            SSet.opFunctorCompOpFunctorIso.inv.app Δ[b]) := by
  have : Mono (simplicialJoinBifunctor.map
      (SSet.opFunctorCompOpFunctorIso.hom.app (Δ[a] : SSet.{u}) ×ₘ
        SSet.opFunctorCompOpFunctorIso.hom.app Δ[b])) :=
    simplicialJoin_map_mono _ _
  apply (cancel_mono (simplicialJoinBifunctor.map
    (SSet.opFunctorCompOpFunctorIso.hom.app Δ[a] ×ₘ
      SSet.opFunctorCompOpFunctorIso.hom.app Δ[b]))).1
  apply (cancel_mono (simplicialJoinStdIso.{u} a b).hom).1
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc]
  have hid : (SSet.opFunctorCompOpFunctorIso.inv.app (Δ[a] : SSet.{u}) ×ₘ
      SSet.opFunctorCompOpFunctorIso.inv.app Δ[b]) ≫
      (SSet.opFunctorCompOpFunctorIso.hom.app Δ[a] ×ₘ
      SSet.opFunctorCompOpFunctorIso.hom.app Δ[b]) = 𝟙 ((Δ[a] : SSet.{u}), Δ[b]) := by
    apply Prod.hom_ext <;> exact SSet.opFunctorCompOpFunctorIso.inv_hom_id_app _
  rw [hid, simplicialJoinBifunctor.map_id, Category.id_comp]
  have hop_a : SSet.opFunctorCompOpFunctorIso.hom.app (Δ[a] : SSet.{u}) =
      SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋a⦌).hom ≫ (SSet.stdSimplex.opIso ⦋a⦌).hom := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply SSet.stdSimplex.objEquiv.injective
    exact (rev_map_rev_map _).symm
  have hop_b : SSet.opFunctorCompOpFunctorIso.hom.app (Δ[b] : SSet.{u}) =
      SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋b⦌).hom ≫ (SSet.stdSimplex.opIso ⦋b⦌).hom := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply SSet.stdSimplex.objEquiv.injective
    exact (rev_map_rev_map _).symm
  have hprod : (SSet.opFunctorCompOpFunctorIso.hom.app (Δ[a] : SSet.{u}) ×ₘ
      SSet.opFunctorCompOpFunctorIso.hom.app Δ[b]) =
      (SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋a⦌).hom ×ₘ
        SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋b⦌).hom) ≫
      ((SSet.stdSimplex.opIso ⦋a⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋b⦌).hom) := by
    apply Prod.hom_ext <;> [exact hop_a; exact hop_b]
  rw [hprod, Functor.map_comp, Category.assoc,
    ← Category.assoc (joinOpIso _ _).hom, ← joinOpIso_naturality,
    Category.assoc, joinOpIso_stdSimplex_stdIso_ab b a]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Category.assoc (joinOpIso _ _).hom, joinOpIso_stdSimplex_stdIso_ab a b]
  simp only [Functor.map_comp, Category.assoc]
  rw [← opFunctorCompOpFunctorIso_hom_nat (simplicialJoinStdIso.{u} a b).hom]
  congr 1
  have heq_nat : ∀ {m₁ m₂ : ℕ} (h : ⦋m₁⦌ = ⦋m₂⦌),
      SSet.opFunctor.map (SSet.stdSimplex.opIso ⦋m₁⦌).hom ≫
        SSet.opFunctor.map (SSet.stdSimplex.map (eqToHom h)) ≫
        (SSet.stdSimplex.opIso ⦋m₂⦌).hom ≫ SSet.stdSimplex.map (eqToHom h.symm) =
        SSet.opFunctorCompOpFunctorIso.hom.app (Δ[m₁] : SSet.{u}) := by
    intro m₁ m₂ h
    cases h
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply SSet.stdSimplex.objEquiv.injective
    exact rev_map_rev_map _
  exact heq_nat (by congr 1; omega)

private theorem terminalAugmentation_star_range {X : SSet.{u}} {u : AugmentedSimplexCategoryᵒᵖ}
    (hu : u.unop = WithInitial.star)
    (x : (LeanFormalizations.Quasicategories.terminalAugmentation.obj X).obj u) :
    x ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map (initial.to X)).app u) := by
  rcases u with ⟨u⟩
  dsimp only at hu
  subst hu
  exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩

private theorem terminalAugmentation_of_range {X : SSet.{u}} {m : SimplexCategory}
    {u : AugmentedSimplexCategoryᵒᵖ} (hu : u.unop = WithInitial.of m)
    (x : (LeanFormalizations.Quasicategories.terminalAugmentation.obj X).obj u) :
    ∃ (f : SSet.stdSimplex.{u}.obj m ⟶ X),
      x ∈ Set.range ((LeanFormalizations.Quasicategories.terminalAugmentation.map f).app u) := by
  rcases u with ⟨u⟩
  dsimp only at hu
  subst hu
  exact ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv (𝟙 _), SSet.yonedaEquiv_symm_app_id x⟩

private theorem joinOpIso_invol (X Y : SSet.{u}) :
    SSet.opFunctor.map (joinOpIso X Y).hom ≫ (joinOpIso Y.op X.op).hom =
      SSet.opFunctorCompOpFunctorIso.hom.app (simplicialJoin X Y) ≫
        simplicialJoinBifunctor.map
          (SSet.opFunctorCompOpFunctorIso.inv.app X ×ₘ
            SSet.opFunctorCompOpFunctorIso.inv.app Y) := by
  have hinl : ∀ (A B : SSet.{u}),
      SSet.opFunctor.map (SSet.opFunctor.map (simplicialJoinInl A B)) ≫
        SSet.opFunctor.map (joinOpIso A B).hom ≫ (joinOpIso B.op A.op).hom =
      SSet.opFunctor.map (SSet.opFunctor.map (simplicialJoinInl A B)) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app (simplicialJoin A B) ≫
        simplicialJoinBifunctor.map
          (SSet.opFunctorCompOpFunctorIso.inv.app A ×ₘ
            SSet.opFunctorCompOpFunctorIso.inv.app B) := by
    intro A B
    rw [← Functor.map_comp_assoc, joinOpIso_inl, joinOpIso_inr,
      ← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.hom.app _),
      opFunctorCompOpFunctorIso_hom_nat, Category.assoc]
    have hnat_inl := simplicialJoinInl_naturality
      (SSet.opFunctorCompOpFunctorIso.inv.app A)
      (SSet.opFunctorCompOpFunctorIso.inv.app B)
    dsimp only [Functor.id_obj] at hnat_inl
    rw [hnat_inl, Iso.hom_inv_id_app_assoc]
    rfl
  have hinr : ∀ (A B : SSet.{u}),
      SSet.opFunctor.map (SSet.opFunctor.map (simplicialJoinInr A B)) ≫
        SSet.opFunctor.map (joinOpIso A B).hom ≫ (joinOpIso B.op A.op).hom =
      SSet.opFunctor.map (SSet.opFunctor.map (simplicialJoinInr A B)) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app (simplicialJoin A B) ≫
        simplicialJoinBifunctor.map
          (SSet.opFunctorCompOpFunctorIso.inv.app A ×ₘ
            SSet.opFunctorCompOpFunctorIso.inv.app B) := by
    intro A B
    rw [← Functor.map_comp_assoc, joinOpIso_inr, joinOpIso_inl,
      ← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.hom.app _),
      opFunctorCompOpFunctorIso_hom_nat, Category.assoc]
    have hnat_inr := simplicialJoinInr_naturality
      (SSet.opFunctorCompOpFunctorIso.inv.app A)
      (SSet.opFunctorCompOpFunctorIso.inv.app B)
    dsimp only [Functor.id_obj] at hnat_inr
    rw [hnat_inr, Iso.hom_inv_id_app_assoc]
    rfl
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  let z₀ : (simplicialJoin X Y) _⦋n⦌ := SSet.opObjEquiv (SSet.opObjEquiv z)
  have hz : z = SSet.opObjEquiv.symm (SSet.opObjEquiv.symm z₀) := rfl
  obtain ⟨⟨k, p⟩, hp⟩ :=
    (LeanFormalizations.Quasicategories.simplicialJoinDegreeEquiv X Y (op ⦋n⦌)).surjective z₀
  cases hB1 : (joinCutObject (WithInitial.of ⦋n⦌) k).left.1.unop with
  | star =>
    have hmem : z₀ ∈ Set.range ((simplicialJoinBifunctor.map (initial.to X ×ₘ 𝟙 Y)).app (op ⦋n⦌)) := by
      rw [← hp]
      refine (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
        (initial.to X) (𝟙 Y) (op ⦋n⦌) k p).2 ⟨terminalAugmentation_star_range hB1 p.1, ?_⟩
      exact ⟨p.2, by rw [CategoryTheory.Functor.map_id]; rfl⟩
    obtain ⟨a, ha⟩ := hmem
    have : IsIso (simplicialJoinInr (⊥_ SSet.{u}) Y) :=
      LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Y
    have hfac : inv (simplicialJoinInr (⊥_ SSet.{u}) Y) ≫ simplicialJoinInr X Y =
        simplicialJoinBifunctor.map (initial.to X ×ₘ 𝟙 Y) := by
      have h := simplicialJoinInr_naturality (initial.to X) (𝟙 Y)
      rw [Category.id_comp] at h
      rw [← h, IsIso.inv_hom_id_assoc]
    let y : Y _⦋n⦌ := (inv (simplicialJoinInr (⊥_ SSet.{u}) Y)).app (op ⦋n⦌) a
    have hy : (simplicialJoinInr X Y).app (op ⦋n⦌) y = z₀ :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op ⦋n⦌)) a).trans ha
    have hy' : (SSet.opFunctor.map (SSet.opFunctor.map (simplicialJoinInr X Y))).app (op ⦋n⦌)
        (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm y)) = z := by
      rw [hz]; exact congrArg (fun t ↦ SSet.opObjEquiv.symm (SSet.opObjEquiv.symm t)) hy
    rw [← hy']
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hinr X Y) (op ⦋n⦌)) _
  | of m₁ =>
    cases hB2 : (joinCutObject (WithInitial.of ⦋n⦌) k).left.2.unop with
    | star =>
      have hmem : z₀ ∈ Set.range ((simplicialJoinBifunctor.map (𝟙 X ×ₘ initial.to Y)).app (op ⦋n⦌)) := by
        rw [← hp]
        refine (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
          (𝟙 X) (initial.to Y) (op ⦋n⦌) k p).2 ⟨?_, terminalAugmentation_star_range hB2 p.2⟩
        exact ⟨p.1, by rw [CategoryTheory.Functor.map_id]; rfl⟩
      obtain ⟨a, ha⟩ := hmem
      have : IsIso (simplicialJoinInl X (⊥_ SSet.{u})) :=
        LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial X
      have hfac : inv (simplicialJoinInl X (⊥_ SSet.{u})) ≫ simplicialJoinInl X Y =
          simplicialJoinBifunctor.map (𝟙 X ×ₘ initial.to Y) := by
        have h := simplicialJoinInl_naturality (𝟙 X) (initial.to Y)
        rw [Category.id_comp] at h
        rw [← h, IsIso.inv_hom_id_assoc]
      let x : X _⦋n⦌ := (inv (simplicialJoinInl X (⊥_ SSet.{u}))).app (op ⦋n⦌) a
      have hx : (simplicialJoinInl X Y).app (op ⦋n⦌) x = z₀ :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op ⦋n⦌)) a).trans ha
      have hx' : (SSet.opFunctor.map (SSet.opFunctor.map (simplicialJoinInl X Y))).app (op ⦋n⦌)
          (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x)) = z := by
        rw [hz]; exact congrArg (fun t ↦ SSet.opObjEquiv.symm (SSet.opObjEquiv.symm t)) hx
      rw [← hx']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hinl X Y) (op ⦋n⦌)) _
    | of m₂ =>
      obtain ⟨fx, hfx⟩ := terminalAugmentation_of_range hB1 p.1
      obtain ⟨fy, hfy⟩ := terminalAugmentation_of_range hB2 p.2
      have hmem : z₀ ∈ Set.range ((simplicialJoinBifunctor.map (fx ×ₘ fy)).app (op ⦋n⦌)) := by
        rw [← hp]
        exact (LeanFormalizations.Quasicategories.simplicialJoin_map_mem_range_iff
          fx fy (op ⦋n⦌) k p).2 ⟨hfx, hfy⟩
      obtain ⟨w, hw⟩ := hmem
      have hw' : (SSet.opFunctor.map (SSet.opFunctor.map
          (simplicialJoinBifunctor.map (fx ×ₘ fy)))).app (op ⦋n⦌)
          (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm w)) = z := by
        rw [hz]; exact congrArg (fun t ↦ SSet.opObjEquiv.symm (SSet.opObjEquiv.symm t)) hw
      have hnat :
          SSet.opFunctor.map (SSet.opFunctor.map (simplicialJoinBifunctor.map (fx ×ₘ fy))) ≫
            SSet.opFunctor.map (joinOpIso X Y).hom ≫ (joinOpIso Y.op X.op).hom =
          SSet.opFunctor.map (SSet.opFunctor.map (simplicialJoinBifunctor.map (fx ×ₘ fy))) ≫
            SSet.opFunctorCompOpFunctorIso.hom.app (simplicialJoin X Y) ≫
            simplicialJoinBifunctor.map
              (SSet.opFunctorCompOpFunctorIso.inv.app X ×ₘ
                SSet.opFunctorCompOpFunctorIso.inv.app Y) := by
        rw [← Functor.map_comp_assoc, joinOpIso_naturality, Functor.map_comp, Category.assoc,
          joinOpIso_naturality, ← Category.assoc, joinOpIso_invol_std m₁.len m₂.len,
          Category.assoc, ← Functor.map_comp,
          ← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.hom.app _),
          opFunctorCompOpFunctorIso_hom_nat, Category.assoc, ← Functor.map_comp]
        congr 2
      rw [← hw']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op ⦋n⦌)) _

/-- Reversal symmetry of `cutDiagSimplex` under `SSet.opFunctor`. -/
theorem cutDiagSimplex_rev {n : SimplexCategory} (cut : n ⟶ ⦋1⦌) :
    cutDiagSimplex.{u} (cutRev cut) ≫
        simplicialJoinBifunctor.map
          ((cutLeftFiberRevIso.{u} cut).hom ×ₘ (cutRightFiberRevIso.{u} cut).hom) ≫
        (joinOpIso (cutLeftFiber.{u} cut : SSet.{u}) (cutRightFiber.{u} cut : SSet.{u})).inv =
      (SSet.stdSimplex.opIso n).inv ≫ SSet.opFunctor.map (cutDiagSimplex.{u} cut) := by
  have : Mono (simplicialJoinBifunctor.map
      ((cutLeftFiber.{u} cut).ι ×ₘ (cutRightFiber.{u} cut).ι)) :=
    simplicialJoin_map_mono _ _
  have : Mono (SSet.opFunctor.map (simplicialJoinBifunctor.map
      ((cutLeftFiber.{u} cut).ι ×ₘ (cutRightFiber.{u} cut).ι))) :=
    SSet.opEquivalence.functor.map_mono _
  apply (cancel_mono (SSet.opFunctor.map (simplicialJoinBifunctor.map
    ((cutLeftFiber.{u} cut).ι ×ₘ (cutRightFiber.{u} cut).ι)))).1
  apply (cancel_mono (joinOpIso (SSet.stdSimplex.{u}.obj n) (SSet.stdSimplex.{u}.obj n)).hom).1
  have : Mono (simplicialJoinBifunctor.map
      ((SSet.stdSimplex.opIso n).hom ×ₘ (SSet.stdSimplex.opIso n).hom)) :=
    simplicialJoin_map_mono _ _
  apply (cancel_mono (simplicialJoinBifunctor.map
    ((SSet.stdSimplex.opIso n).hom ×ₘ (SSet.stdSimplex.opIso n).hom))).1
  apply (cancel_mono (simplicialJoinStdIso.{u} n.len n.len).hom).1
  have hιL : (cutLeftFiberRevIso.{u} cut).hom ≫ SSet.opFunctor.map (cutRightFiber.{u} cut).ι ≫
      (SSet.stdSimplex.opIso n).hom = (cutLeftFiber.{u} (cutRev cut)).ι := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨α, hα⟩
    apply SSet.stdSimplex.objEquiv.injective
    exact rev_map_rev_map _
  have hιR : (cutRightFiberRevIso.{u} cut).hom ≫ SSet.opFunctor.map (cutLeftFiber.{u} cut).ι ≫
      (SSet.stdSimplex.opIso n).hom = (cutRightFiber.{u} (cutRev cut)).ι := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨α, hα⟩
    apply SSet.stdSimplex.objEquiv.injective
    exact rev_map_rev_map _
  have hLHS :
      ((cutDiagSimplex.{u} (cutRev cut) ≫
          simplicialJoinBifunctor.map
            ((cutLeftFiberRevIso.{u} cut).hom ×ₘ (cutRightFiberRevIso.{u} cut).hom) ≫
          (joinOpIso _ _).inv) ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map
          ((cutLeftFiber.{u} cut).ι ×ₘ (cutRightFiber.{u} cut).ι))) ≫
        (joinOpIso _ _).hom ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso n).hom ×ₘ (SSet.stdSimplex.opIso n).hom) ≫
        (simplicialJoinStdIso.{u} n.len n.len).hom =
      lift (SSet.stdSimplex.map (cutRev cut)) (𝟙 (SSet.stdSimplex.{u}.obj n)) ≫
        cylinderToOrdinalBlocks (𝟙 ⦋n.len⦌) (𝟙 ⦋n.len⦌) := by
    simp only [Category.assoc]
    rw [← Category.assoc (SSet.opFunctor.map _), joinOpIso_naturality, Category.assoc,
      Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    have hprod :
        ((cutLeftFiberRevIso.{u} cut).hom ×ₘ (cutRightFiberRevIso.{u} cut).hom) ≫
          (SSet.opFunctor.map (cutRightFiber.{u} cut).ι ×ₘ
            SSet.opFunctor.map (cutLeftFiber.{u} cut).ι) ≫
          ((SSet.stdSimplex.opIso n).hom ×ₘ (SSet.stdSimplex.opIso n).hom) =
        ((cutLeftFiber.{u} (cutRev cut)).ι ×ₘ (cutRightFiber.{u} (cutRev cut)).ι) := by
      apply Prod.hom_ext
      · change (cutLeftFiberRevIso.{u} cut).hom ≫ SSet.opFunctor.map (cutRightFiber.{u} cut).ι ≫
            (SSet.stdSimplex.opIso n).hom = _
        exact hιL
      · change (cutRightFiberRevIso.{u} cut).hom ≫ SSet.opFunctor.map (cutLeftFiber.{u} cut).ι ≫
            (SSet.stdSimplex.opIso n).hom = _
        exact hιR
    rw [show (((cutLeftFiberRevIso.{u} cut).hom ×ₘ (cutRightFiberRevIso.{u} cut).hom) ≫
        (SSet.opFunctor.map (cutRightFiber.{u} cut).ι ×ₘ
          SSet.opFunctor.map (cutLeftFiber.{u} cut).ι)) ≫
        ((SSet.stdSimplex.opIso n).hom ×ₘ (SSet.stdSimplex.opIso n).hom) =
        ((cutLeftFiber.{u} (cutRev cut)).ι ×ₘ (cutRightFiber.{u} (cutRev cut)).ι) by
        rw [Category.assoc]; exact hprod,
      ← Category.assoc (cutDiagSimplex.{u} (cutRev cut)), cutDiagSimplex_comp_ι,
      Category.assoc, cylinderToJoinBlocks_comp_stdIso]
  have hRHS :
      (((SSet.stdSimplex.opIso n).inv ≫ SSet.opFunctor.map (cutDiagSimplex.{u} cut)) ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map
          ((cutLeftFiber.{u} cut).ι ×ₘ (cutRightFiber.{u} cut).ι))) ≫
        (joinOpIso _ _).hom ≫
        simplicialJoinBifunctor.map ((SSet.stdSimplex.opIso n).hom ×ₘ (SSet.stdSimplex.opIso n).hom) ≫
        (simplicialJoinStdIso.{u} n.len n.len).hom =
      (SSet.stdSimplex.opIso n).inv ≫
        SSet.opFunctor.map (lift (SSet.stdSimplex.map cut) (𝟙 (SSet.stdSimplex.{u}.obj n)) ≫
          cylinderToOrdinalBlocks (𝟙 ⦋n.len⦌) (𝟙 ⦋n.len⦌)) ≫
        (SSet.stdSimplex.opIso ⦋n.len + n.len + 1⦌).hom := by
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, cutDiagSimplex_comp_ι, joinOpIso_stdSimplex_stdIso n.len,
      ← Functor.map_comp_assoc, Category.assoc, cylinderToJoinBlocks_comp_stdIso]
  simp only [Category.assoc] at hLHS hRHS ⊢
  rw [hLHS, hRHS]
  apply stdSimplex_hom_ext_eval
  intro i
  have hL_eval : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
      (lift (SSet.stdSimplex.map (cutRev cut)) (𝟙 (SSet.stdSimplex.{u}.obj n)) ≫
        cylinderToOrdinalBlocks (𝟙 ⦋n.len⦌) (𝟙 ⦋n.len⦌)))).toOrderHom i =
      cylinderOrdinalBlocks (𝟙 ⦋n.len⦌) (𝟙 ⦋n.len⦌) ((cutRev cut).toOrderHom i, i) := rfl
  have hR_eval : (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv
      ((SSet.stdSimplex.opIso n).inv ≫
        SSet.opFunctor.map (lift (SSet.stdSimplex.map cut) (𝟙 (SSet.stdSimplex.{u}.obj n)) ≫
          cylinderToOrdinalBlocks (𝟙 ⦋n.len⦌) (𝟙 ⦋n.len⦌)) ≫
        (SSet.stdSimplex.opIso ⦋n.len + n.len + 1⦌).hom))).toOrderHom i =
      (cylinderOrdinalBlocks (𝟙 ⦋n.len⦌) (𝟙 ⦋n.len⦌) (cut.toOrderHom i.rev, i.rev)).rev := by
    change (SimplexCategory.rev.map (SSet.stdSimplex.objEquiv
        ((lift (SSet.stdSimplex.map cut) (𝟙 (SSet.stdSimplex.{u}.obj n)) ≫
          cylinderToOrdinalBlocks (𝟙 ⦋n.len⦌) (𝟙 ⦋n.len⦌)).app (op n)
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.rev.map (𝟙 n)))))).toOrderHom i = _
    have hrev_id : SimplexCategory.rev.map (𝟙 n) = 𝟙 n := CategoryTheory.Functor.map_id _ _
    rw [hrev_id]
    rfl
  rw [hL_eval, hR_eval, cutRev_apply]
  have hrev0 : (0 : Fin 2).rev = 1 := rfl
  have hrev1 : (1 : Fin 2).rev = 0 := rfl
  rcases fin2_eq_zero_or_one_cyl (cut.toOrderHom i.rev) with hc | hc
  · rw [hc, hrev0]
    apply Fin.ext
    simp only [cylinderOrdinalBlocks, OrderHom.coe_mk, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ↓reduceIte, inl'_toOrderHom_val, inr'_toOrderHom_val, Fin.val_rev,
      SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
    have hi : i.val ≤ n.len := Nat.lt_succ_iff.mp i.isLt
    omega
  · rw [hc, hrev1]
    apply Fin.ext
    simp only [cylinderOrdinalBlocks, OrderHom.coe_mk, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ↓reduceIte, inl'_toOrderHom_val, inr'_toOrderHom_val, Fin.val_rev,
      SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
    have hi : i.val ≤ n.len := Nat.lt_succ_iff.mp i.isLt
    omega

private theorem cylinderToJoinBlocks_rev (n : ℕ) :
    (cylinderReverse (Δ[n] : SSet.{u})).hom ≫
        SSet.opFunctor.map (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌)) ≫
        (joinOpIso (Δ[n] : SSet.{u}) Δ[n]).hom =
      ((Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.opIso ⦋n⦌).hom) ≫
        cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
        simplicialJoinBifunctor.map
          ((SSet.stdSimplex.opIso ⦋n⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋n⦌).inv) := by
  have : Mono (simplicialJoinBifunctor.map
      ((SSet.stdSimplex.opIso ⦋n⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋n⦌).hom)) :=
    simplicialJoin_map_mono _ _
  apply (cancel_mono (simplicialJoinBifunctor.map
    ((SSet.stdSimplex.opIso ⦋n⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋n⦌).hom))).1
  apply (cancel_mono (simplicialJoinStdIso.{u} n n).hom).1
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc]
  have hid : ((SSet.stdSimplex.opIso ⦋n⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋n⦌).inv) ≫
      ((SSet.stdSimplex.opIso ⦋n⦌).hom ×ₘ (SSet.stdSimplex.opIso ⦋n⦌).hom) = 𝟙 _ := by
    apply Prod.hom_ext <;> simp
  rw [hid, simplicialJoinBifunctor.map_id, Category.id_comp, joinOpIso_stdSimplex_stdIso n,
    ← Functor.map_comp_assoc, cylinderToJoinBlocks_comp_stdIso]
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨t, α⟩
  apply SSet.stdSimplex.ext
  intro i
  change (cylinderOrdinalBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌)
      ((t i.rev.rev).rev, (SSet.opObjEquiv α) i.rev)).rev =
    cylinderOrdinalBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) (t i, ((SSet.opObjEquiv α) i.rev).rev)
  rw [Fin.rev_rev]
  have hrev0 : (0 : Fin 2).rev = 1 := rfl
  have hrev1 : (1 : Fin 2).rev = 0 := rfl
  rcases fin2_eq_zero_or_one_cyl (t i) with hti | hti
  · rw [hti, hrev0]
    apply Fin.ext
    simp only [cylinderOrdinalBlocks, OrderHom.coe_mk, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ↓reduceIte, inl'_toOrderHom_val, inr'_toOrderHom_val, Fin.val_rev,
      SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
    have hlt := ((SSet.opObjEquiv α) i.rev).isLt
    omega
  · rw [hti, hrev1]
    apply Fin.ext
    simp only [cylinderOrdinalBlocks, OrderHom.coe_mk, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ↓reduceIte, inl'_toOrderHom_val, inr'_toOrderHom_val, Fin.val_rev,
      SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
    have hlt := ((SSet.opObjEquiv α) i.rev).isLt
    omega

end CutDiagonal

section BridgeCylinder

variable {K L C : SSet.{u}} (p : K ⟶ C) (q : L ⟶ C)

private theorem cylinderBridge_cut_eq {T : SSet.{u}}
    (f : T ⟶ cylinderMappingFiber
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q))
    {n : SimplexCategory} (t : (Δ[1] : SSet.{u}).obj (op n)) (u : T.obj (op n)) :
    ((cylinderMappingFiberHomEquiv
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) f).val.app (op n) (t, u)).cut =
      SSet.stdSimplex.objEquiv t := by
  let c := (cylinderMappingFiberHomEquiv
    (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) f).val
  have hc0 := (cylinderMappingFiberHomEquiv
    (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) f).property.1
  have hc1 := (cylinderMappingFiberHomEquiv
    (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) f).property.2
  ext i
  let v : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n i
  have hv : ((c.app (op n) (t, u)).cut.toOrderHom i) =
      ((c.app (op ⦋0⦌) (((Δ[1] : SSet.{u}) ⊗ T).map v.op (t, u))).cut.toOrderHom 0) := by
    let ptu : ((Δ[1] : SSet.{u}) ⊗ T).obj (op n) := (t, u)
    have hnat : (joinMappingBridge p q).map v.op (c.app (op n) ptu) =
        c.app (op ⦋0⦌) (((Δ[1] : SSet.{u}) ⊗ T).map v.op ptu) :=
      (ConcreteCategory.congr_hom (c.naturality v.op) ptu).symm
    have hcut := congrArg JoinMappingBridgeSimplex.cut hnat
    have hval := congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ ↦ φ.toOrderHom 0) hcut
    exact hval
  rw [hv]
  have hconst0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext j; fin_cases j; rfl
  rcases fin2_eq_zero_or_one_cyl ((SSet.stdSimplex.objEquiv t).toOrderHom i) with hti | hti
  · have hpair : ((Δ[1] : SSet.{u}) ⊗ T).map v.op (t, u) =
        (leftCylinderEndpoint 0 T).app (op ⦋0⦌) (T.map v.op u) := by
      refine Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) rfl
      ext j
      fin_cases j
      exact congrArg Fin.val hti
    rw [hpair]
    have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hc0 (op ⦋0⦌)) (T.map v.op u)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.const_app] at h0
    have h0' : c.app (op ⦋0⦌) ((leftCylinderEndpoint 0 T).app (op ⦋0⦌) (T.map v.op u)) =
        joinMappingBridgeLeftVertex p q := by
      refine h0.trans ?_
      change (joinMappingBridge p q).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (joinMappingBridgeLeftVertex p q) = _
      rw [hconst0, op_id, CategoryTheory.Functor.map_id]; rfl
    rw [h0', hti]
    rfl
  · have hpair : ((Δ[1] : SSet.{u}) ⊗ T).map v.op (t, u) =
        (leftCylinderEndpoint 1 T).app (op ⦋0⦌) (T.map v.op u) := by
      refine Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) rfl
      ext j
      fin_cases j
      exact congrArg Fin.val hti
    rw [hpair]
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hc1 (op ⦋0⦌)) (T.map v.op u)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.const_app] at h1
    have h1' : c.app (op ⦋0⦌) ((leftCylinderEndpoint 1 T).app (op ⦋0⦌) (T.map v.op u)) =
        joinMappingBridgeRightVertex p q := by
      refine h1.trans ?_
      change (joinMappingBridge p q).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (joinMappingBridgeRightVertex p q) = _
      rw [hconst0, op_id, CategoryTheory.Functor.map_id]; rfl
    rw [h1', hti]
    rfl

private theorem cutJoinDomain_eqToHom_restrict {d e : SimplexCategory} (g : e ⟶ d)
    (cut : d ⟶ ⦋1⦌) (s : (joinMappingBridge p q).obj (op d))
    (s' : (joinMappingBridge p q).obj (op e))
    (hs' : s' = JoinMappingBridgeSimplex.restrict p q g s)
    (hsc : cut = s.cut) (hsc' : g ≫ cut = s'.cut) :
    eqToHom (congrArg (cutJoinDomain K L) hsc') ≫ s'.ext =
      cutJoinDomainMap K L g cut ≫ eqToHom (congrArg (cutJoinDomain K L) hsc) ≫ s.ext := by
  subst hs'
  rcases s with ⟨cs, vs, hls, hrs⟩
  dsimp only at hsc
  subst hsc
  rw [JoinMappingBridgeSimplex.restrict_ext]
  simp only [eqToHom_refl, Category.id_comp]

/-- Assemble the cylinder map `Δ[1] ⊗ ((K ⊗ L) ⊗ T) ⟶ C` from any map `f : T ⟶ cylinderMappingFiber x y`
into the bridge `D = joinMappingBridge p q`. -/
private def bridgeCylinderMap {T : SSet.{u}}
    (f : T ⟶ cylinderMappingFiber
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)) :
    (Δ[1] : SSet.{u}) ⊗ ((K ⊗ L) ⊗ T) ⟶ C where
  app d := ↾fun ⟨t, ⟨k, l⟩, u⟩ ↦
    let cut := SSet.stdSimplex.objEquiv t
    let s := (cylinderMappingFiberHomEquiv
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) f).val.app d (t, u)
    let hcut : cut = s.cut := (cylinderBridge_cut_eq p q f t u).symm
    let φ : SSet.stdSimplex.{u}.obj d.unop ⟶ cutJoinDomain K L cut :=
      cutDiagSimplex.{u} cut ≫
        simplicialJoinBifunctor.map
          (lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ×ₘ
           lift ((cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _))
    (φ ≫ eqToHom (congrArg (cutJoinDomain K L) hcut) ≫ s.ext).app d
      (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj d.unop)))
  naturality d e g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨t, ⟨k, l⟩, u⟩
    let c := (cylinderMappingFiberHomEquiv
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) f).val
    let cut := SSet.stdSimplex.objEquiv t
    let cut' := SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map g t)
    let ptu : ((Δ[1] : SSet.{u}) ⊗ T).obj d := (t, u)
    let s := c.app d ptu
    let s' := c.app e (((Δ[1] : SSet.{u}) ⊗ T).map g ptu)
    have hs' : s' = JoinMappingBridgeSimplex.restrict p q g.unop s :=
      ConcreteCategory.congr_hom (c.naturality g) ptu
    have hsext : eqToHom (congrArg (cutJoinDomain K L) (cylinderBridge_cut_eq p q f
        ((Δ[1] : SSet.{u}).map g t) (T.map g u)).symm) ≫ s'.ext =
        cutJoinDomainMap K L g.unop cut ≫
          eqToHom (congrArg (cutJoinDomain K L) (cylinderBridge_cut_eq p q f t u).symm) ≫ s.ext :=
      cutJoinDomain_eqToHom_restrict p q g.unop cut s s' hs'
        (cylinderBridge_cut_eq p q f t u).symm
        (cylinderBridge_cut_eq p q f ((Δ[1] : SSet.{u}).map g t) (T.map g u)).symm
    have hφ :
        (cutDiagSimplex.{u} cut' ≫
          simplicialJoinBifunctor.map
            (lift ((cutLeftFiber.{u} cut').ι ≫ SSet.yonedaEquiv.symm (K.map g k)) (𝟙 _) ×ₘ
             lift ((cutRightFiber.{u} cut').ι ≫ SSet.yonedaEquiv.symm (L.map g l)) (𝟙 _))) ≫
          cutJoinDomainMap K L g.unop cut =
        SSet.stdSimplex.map g.unop ≫
          cutDiagSimplex.{u} cut ≫
          simplicialJoinBifunctor.map
            (lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ×ₘ
             lift ((cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _)) := by
      rw [← Category.assoc (SSet.stdSimplex.map g.unop), cutDiagSimplex_natural g.unop cut,
        Category.assoc, Category.assoc]
      congr 1
      unfold cutJoinDomainMap
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      apply Prod.hom_ext
      · change lift ((cutLeftFiber.{u} cut').ι ≫ SSet.yonedaEquiv.symm (K.map g k)) (𝟙 _) ≫
            (K ◁ cutLeftFiberMap.{u} g.unop cut) =
          cutLeftFiberMap.{u} g.unop cut ≫
            lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _)
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.whiskerLeft_fst]
          have hk : SSet.yonedaEquiv.symm (K.map g k) =
              SSet.stdSimplex.map g.unop ≫ SSet.yonedaEquiv.symm k := by
            simpa using (SSet.yonedaEquiv_symm_naturality_left g.unop k).symm
          rw [hk, ← Category.assoc]
          rfl
        · simp
      · change lift ((cutRightFiber.{u} cut').ι ≫ SSet.yonedaEquiv.symm (L.map g l)) (𝟙 _) ≫
            (L ◁ cutRightFiberMap.{u} g.unop cut) =
          cutRightFiberMap.{u} g.unop cut ≫
            lift ((cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _)
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.whiskerLeft_fst]
          have hl : SSet.yonedaEquiv.symm (L.map g l) =
              SSet.stdSimplex.map g.unop ≫ SSet.yonedaEquiv.symm l := by
            simpa using (SSet.yonedaEquiv_symm_naturality_left g.unop l).symm
          rw [hl, ← Category.assoc]
          rfl
        · simp
    let ψ := cutDiagSimplex.{u} cut ≫
      simplicialJoinBifunctor.map
        (lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ×ₘ
         lift ((cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _)) ≫
      eqToHom (congrArg (cutJoinDomain K L) (cylinderBridge_cut_eq p q f t u).symm) ≫ s.ext
    have hcomp :
        (cutDiagSimplex.{u} cut' ≫
          simplicialJoinBifunctor.map
            (lift ((cutLeftFiber.{u} cut').ι ≫ SSet.yonedaEquiv.symm (K.map g k)) (𝟙 _) ×ₘ
             lift ((cutRightFiber.{u} cut').ι ≫ SSet.yonedaEquiv.symm (L.map g l)) (𝟙 _))) ≫
          eqToHom (congrArg (cutJoinDomain K L) (cylinderBridge_cut_eq p q f
            ((Δ[1] : SSet.{u}).map g t) (T.map g u)).symm) ≫ s'.ext =
        SSet.stdSimplex.map g.unop ≫ ψ := by
      rw [hsext, ← Category.assoc, hφ]
      simp only [ψ, Category.assoc]
    have hmap : ((Δ[1] : SSet.{u}) ⊗ ((K ⊗ L) ⊗ T)).map g (t, ((k, l), u)) =
        ((Δ[1] : SSet.{u}).map g t, ((K.map g k, L.map g l), T.map g u)) := rfl
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
    rw [hmap]
    change ((cutDiagSimplex.{u} cut' ≫
        simplicialJoinBifunctor.map
          (lift ((cutLeftFiber.{u} cut').ι ≫ SSet.yonedaEquiv.symm (K.map g k)) (𝟙 _) ×ₘ
           lift ((cutRightFiber.{u} cut').ι ≫ SSet.yonedaEquiv.symm (L.map g l)) (𝟙 _))) ≫
        eqToHom (congrArg (cutJoinDomain K L) (cylinderBridge_cut_eq p q f
          ((Δ[1] : SSet.{u}).map g t) (T.map g u)).symm) ≫ s'.ext).app e
        (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj e.unop))) =
      C.map g (ψ.app d (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj d.unop))))
    rw [hcomp]
    have hnat := ConcreteCategory.congr_hom (ψ.naturality g)
      (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj d.unop)))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    rw [← hnat]
    change ψ.app e ((SSet.stdSimplex.map g.unop).app e
        (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj e.unop)))) =
      ψ.app e ((SSet.stdSimplex.obj d.unop).map g
        (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj d.unop))))
    congr 1

private theorem bridgeCylinderMap_endpoint_zero {T : SSet.{u}}
    (f : T ⟶ cylinderMappingFiber
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)) :
    leftCylinderEndpoint 0 ((K ⊗ L) ⊗ T) ≫ bridgeCylinderMap p q f =
      fst (K ⊗ L) T ≫ fst K L ≫ p := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨k, l⟩, u⟩
  let t0 : (Δ[1] : SSet.{u}).obj (op n) :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n ⦋1⦌ 0)
  let cut := SSet.stdSimplex.objEquiv t0
  have hcut0 : ∀ i, cut.toOrderHom i = 0 := fun _ ↦ rfl
  let s := (cylinderMappingFiberHomEquiv
    (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) f).val.app (op n) (t0, u)
  have hsc : cut = s.cut := (cylinderBridge_cut_eq p q f t0 u).symm
  have hdiag : cutDiagSimplex.{u} cut = cutLeftAll.{u} cut hcut0 ≫ simplicialJoinInl _ _ := by
    unfold cutDiagSimplex
    rw [dite_eq_left hcut0]
  have hpt : (leftCylinderEndpoint 0 ((K ⊗ L) ⊗ T)).app (op n) ((k, l), u) = (t0, ((k, l), u)) := rfl
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hpt]
  change ((cutDiagSimplex.{u} cut ≫ _) ≫ eqToHom (congrArg (cutJoinDomain K L) hsc) ≫ s.ext).app
      (op n) (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj n))) = p.app (op n) k
  have hcomp : cutDiagSimplex.{u} cut ≫
      simplicialJoinBifunctor.map
        (lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ×ₘ
         lift ((cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _)) ≫
      eqToHom (congrArg (cutJoinDomain K L) hsc) ≫ s.ext =
      SSet.yonedaEquiv.symm k ≫ p := by
    rw [hdiag, Category.assoc, reassoc_of% (simplicialJoinInl_naturality _ _)]
    have hleft : simplicialJoinInl (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
        (L ⊗ (cutRightFiber.{u} cut : SSet.{u})) ≫
        eqToHom (congrArg (cutJoinDomain K L) hsc) ≫ s.ext = fst K _ ≫ p := by
      rcases s with ⟨cs, vs, hls, hrs⟩
      dsimp only at hsc
      subst hsc
      simp only [eqToHom_refl, Category.id_comp]
      exact hls
    rw [hleft, CartesianMonoidalCategory.lift_fst_assoc]
    rfl
  rw [Category.assoc, hcomp]
  change p.app (op n) ((SSet.yonedaEquiv.symm k).app (op n)
    (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj n)))) = p.app (op n) k
  rw [SSet.yonedaEquiv_symm_app_id]

private theorem bridgeCylinderMap_endpoint_one {T : SSet.{u}}
    (f : T ⟶ cylinderMappingFiber
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)) :
    leftCylinderEndpoint 1 ((K ⊗ L) ⊗ T) ≫ bridgeCylinderMap p q f =
      fst (K ⊗ L) T ≫ snd K L ≫ q := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨k, l⟩, u⟩
  let t1 : (Δ[1] : SSet.{u}).obj (op n) :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const n ⦋1⦌ 1)
  let cut := SSet.stdSimplex.objEquiv t1
  have hcut1 : ∀ i, cut.toOrderHom i = 1 := fun _ ↦ rfl
  have hnot0 : ¬ ∀ i, cut.toOrderHom i = 0 := fun h ↦
    absurd ((hcut1 0).symm.trans (h 0)) (by decide)
  let s := (cylinderMappingFiberHomEquiv
    (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) f).val.app (op n) (t1, u)
  have hsc : cut = s.cut := (cylinderBridge_cut_eq p q f t1 u).symm
  have hdiag : cutDiagSimplex.{u} cut = cutRightAll.{u} cut hcut1 ≫ simplicialJoinInr _ _ := by
    unfold cutDiagSimplex
    rw [dite_eq_right hnot0, dite_eq_left hcut1]
  have hpt : (leftCylinderEndpoint 1 ((K ⊗ L) ⊗ T)).app (op n) ((k, l), u) = (t1, ((k, l), u)) := rfl
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hpt]
  change ((cutDiagSimplex.{u} cut ≫ _) ≫ eqToHom (congrArg (cutJoinDomain K L) hsc) ≫ s.ext).app
      (op n) (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj n))) = q.app (op n) l
  have hcomp : cutDiagSimplex.{u} cut ≫
      simplicialJoinBifunctor.map
        (lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ×ₘ
         lift ((cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _)) ≫
      eqToHom (congrArg (cutJoinDomain K L) hsc) ≫ s.ext =
      SSet.yonedaEquiv.symm l ≫ q := by
    rw [hdiag, Category.assoc, reassoc_of% (simplicialJoinInr_naturality _ _)]
    have hright : simplicialJoinInr (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
        (L ⊗ (cutRightFiber.{u} cut : SSet.{u})) ≫
        eqToHom (congrArg (cutJoinDomain K L) hsc) ≫ s.ext = fst L _ ≫ q := by
      rcases s with ⟨cs, vs, hls, hrs⟩
      dsimp only at hsc
      subst hsc
      simp only [eqToHom_refl, Category.id_comp]
      exact hrs
    rw [hright, CartesianMonoidalCategory.lift_fst_assoc]
    rfl
  rw [Category.assoc, hcomp]
  change q.app (op n) ((SSet.yonedaEquiv.symm l).app (op n)
    (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj n)))) = q.app (op n) l
  rw [SSet.yonedaEquiv_symm_app_id]

private theorem bridgeCylinderMap_natural {T U : SSet.{u}} (a : T ⟶ U)
    (f : U ⟶ cylinderMappingFiber
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)) :
    Δ[1] ◁ ((K ⊗ L) ◁ a) ≫ bridgeCylinderMap p q f =
      bridgeCylinderMap p q (a ≫ f) := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨t, ⟨k, l⟩, u⟩
  have hc : (cylinderMappingFiberHomEquiv
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) (a ≫ f)).val =
      (Δ[1] ◁ a) ≫ (cylinderMappingFiberHomEquiv
        (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) f).val :=
    cylinderMappingFiberHomEquiv_naturality _ _ a f
  change (bridgeCylinderMap p q f).app (op n) (t, ((k, l), a.app (op n) u)) =
    (bridgeCylinderMap p q (a ≫ f)).app (op n) (t, ((k, l), u))
  have hs : (cylinderMappingFiberHomEquiv
        (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) (a ≫ f)).val.app
        (op n) (t, u) =
      (cylinderMappingFiberHomEquiv
        (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) f).val.app
        (op n) (t, a.app (op n) u) := by
    rw [hc]; rfl
  simp only [bridgeCylinderMap, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
  generalize_proofs h1 h2
  generalize (cylinderMappingFiberHomEquiv
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) (a ≫ f)).val.app
      (op n) (t, u) = s₁ at hs h2 ⊢
  generalize (cylinderMappingFiberHomEquiv
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) f).val.app
      (op n) (t, a.app (op n) u) = s₂ at hs h1 ⊢
  subst hs
  rfl

/-- Canonical comparison from the fixed-endpoint cylinder fiber of `D = joinMappingBridge p q`
to the common cylinder target `joinMappingComparisonTarget p q` of HTT Lemma 4.1.1.5. -/
def bridgeCylinderToTarget :
    cylinderMappingFiber (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) ⟶
      joinMappingComparisonTarget p q :=
  (joinMappingComparisonTargetHomEquiv p q _).symm
    ⟨bridgeCylinderMap p q (𝟙 _),
      bridgeCylinderMap_endpoint_zero p q (𝟙 _),
      bridgeCylinderMap_endpoint_one p q (𝟙 _)⟩

private theorem bridgeCylinderToTarget_homEquiv {T : SSet.{u}}
    (f : T ⟶ cylinderMappingFiber
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)) :
    (joinMappingComparisonTargetHomEquiv p q T (f ≫ bridgeCylinderToTarget p q)).val =
      bridgeCylinderMap p q f := by
  rw [joinMappingComparisonTargetHomEquiv_naturality, bridgeCylinderToTarget, Equiv.apply_symm_apply]
  exact (bridgeCylinderMap_natural p q f (𝟙 _)).trans (by rw [Category.comp_id])

/-- The left cylinder `joinLeftMappingCylinder` is computed pointwise by `cylinderToJoinBlocks`. -/
private theorem joinLeftMappingCylinder_app (K L T : SSet.{u}) {n : ℕ}
    (t : (Δ[1] : SSet.{u}) _⦋n⦌) (k : K _⦋n⦌) (l : L _⦋n⦌) (u : T _⦋n⦌) :
    (joinLeftMappingCylinder K L T).app (op ⦋n⦌) (t, ((k, l), u)) =
      (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
        simplicialJoinBifunctor.map
          (lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm k) ×ₘ
            SSet.yonedaEquiv.symm l)).app (op ⦋n⦌)
          (t, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) := by
  have hnat := joinLeftMappingCylinder_naturality
    (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm l) (SSet.yonedaEquiv.symm u)
  let ιn : (Δ[n] : SSet.{u}) _⦋n⦌ := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
  let pt : ((Δ[1] : SSet.{u}) ⊗ ((Δ[n] ⊗ Δ[n]) ⊗ Δ[n])) _⦋n⦌ := (t, ((ιn, ιn), ιn))
  have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op ⦋n⦌)) pt
  have hLHS : ((Δ[1] ◁ ((SSet.yonedaEquiv.symm k ⊗ₘ SSet.yonedaEquiv.symm l) ⊗ₘ
      SSet.yonedaEquiv.symm u)) ≫ joinLeftMappingCylinder K L T).app (op ⦋n⦌)
      (t, ((SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})), SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))),
        SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) =
      (joinLeftMappingCylinder K L T).app (op ⦋n⦌) (t, ((k, l), u)) := by
    change (joinLeftMappingCylinder K L T).app (op ⦋n⦌)
      (t, (((SSet.yonedaEquiv.symm k).app _ (SSet.yonedaEquiv (𝟙 _)),
            (SSet.yonedaEquiv.symm l).app _ (SSet.yonedaEquiv (𝟙 _))),
           (SSet.yonedaEquiv.symm u).app _ (SSet.yonedaEquiv (𝟙 _)))) = _
    rw [SSet.yonedaEquiv_symm_app_id, SSet.yonedaEquiv_symm_app_id, SSet.yonedaEquiv_symm_app_id]
  rw [hLHS] at happ
  rw [happ]
  let δ : (Δ[1] : SSet.{u}) ⊗ Δ[n] ⟶ (Δ[1] : SSet.{u}) ⊗ ((Δ[n] ⊗ Δ[n]) ⊗ Δ[n]) :=
    (Δ[1] : SSet.{u}) ◁ lift (lift (𝟙 (Δ[n] : SSet.{u})) (𝟙 (Δ[n] : SSet.{u}))) (𝟙 (Δ[n] : SSet.{u}))
  have hbase : δ ≫ joinLeftMappingCylinder (Δ[n] : SSet.{u}) Δ[n] Δ[n] =
      cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
        simplicialJoinBifunctor.map (lift (𝟙 (Δ[n] : SSet.{u})) (𝟙 (Δ[n] : SSet.{u})) ×ₘ 𝟙 Δ[n]) := by
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    change SSet.opFunctor.map _ = SSet.opFunctor.map _
    apply (cancel_epi (cylinderReverse (Δ[n] : SSet.{u})).hom).1
    apply (cancel_mono (joinOpIso ((Δ[n] : SSet.{u}) ⊗ Δ[n]) Δ[n]).hom).1
    rw [Functor.map_comp, joinLeftMappingCylinder_op, leftCylinderOppositeMap]
    simp only [Category.assoc, fatJoinCylinder_comparison_assoc]
    have hpre : (cylinderReverse (Δ[n] : SSet.{u})).hom ≫ SSet.opFunctor.map δ ≫
        (reversedTestShape (Δ[n] : SSet.{u}) Δ[n] Δ[n]).inv ≫
        (rightCylinderIso (Δ[n] : SSet.{u}).op (Δ[n] : SSet.{u}).op (Δ[n] : SSet.{u}).op).hom =
        ((Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.opIso ⦋n⦌).hom) ≫
          ((Δ[1] : SSet.{u}) ◁ lift (𝟙 (Δ[n] : SSet.{u})) (𝟙 (Δ[n] : SSet.{u}))) ≫
          (β_ (Δ[1] : SSet.{u}) ((Δ[n] : SSet.{u}) ⊗ Δ[n])).hom ≫
          (((SSet.stdSimplex.opIso ⦋n⦌).inv ⊗ₘ
            lift (SSet.stdSimplex.opIso ⦋n⦌).inv (SSet.stdSimplex.opIso ⦋n⦌).inv) ▷ Δ[1]) := by
      apply (cancel_mono ((rightCylinderIso (Δ[n] : SSet.{u}).op
        (Δ[n] : SSet.{u}).op (Δ[n] : SSet.{u}).op).inv)).1
      apply (cancel_mono (reversedTestShape (Δ[n] : SSet.{u}) Δ[n] Δ[n]).hom).1
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨t', α⟩
      apply SSet.opObjEquiv.injective
      refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
        exact congrArg SSet.opObjEquiv
          (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.opIso ⦋n⦌).hom_inv_id d) α).symm
    rw [← Category.assoc (SSet.opFunctor.map δ), ← Category.assoc (cylinderReverse Δ[n]).hom,
      ← Category.assoc ((cylinderReverse Δ[n]).hom ≫ _), Category.assoc (cylinderReverse Δ[n]).hom,
      Category.assoc (SSet.opFunctor.map δ), hpre]
    simp only [Category.assoc]
    rw [fatJoinCylinderComparison_naturality_assoc]
    have hbraid : ((Δ[1] : SSet.{u}) ◁ lift (𝟙 (Δ[n] : SSet.{u})) (𝟙 (Δ[n] : SSet.{u}))) ≫
        (β_ (Δ[1] : SSet.{u}) ((Δ[n] : SSet.{u}) ⊗ Δ[n])).hom ≫
        fatJoinCylinderComparison (Δ[n] : SSet.{u}) Δ[n] =
        cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) := by
      apply SSet.hom_ext
      rintro ⟨⟨m⟩⟩
      apply ConcreteCategory.hom_ext
      rintro ⟨τ, α⟩
      change (fatJoinCylinderComparison (Δ[n] : SSet.{u}) Δ[n]).app (op ⦋m⦌) ((α, α), τ) =
        (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌)).app (op ⦋m⦌) (τ, α)
      rw [fatJoinCylinderComparison_app]
      have hα : SSet.yonedaEquiv.symm α = SSet.stdSimplex.map (SSet.stdSimplex.objEquiv α) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SSet.stdSimplex.objEquiv.injective
        exact (Category.id_comp _).symm
      rw [hα, cylinderToJoinBlocks_postcomp,
        show SSet.stdSimplex.objEquiv α = SSet.stdSimplex.objEquiv α ≫ 𝟙 ⦋n⦌ from
          (Category.comp_id _).symm,
        ← cylinderToJoinBlocks_precomp]
      change (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌)).app (op ⦋m⦌)
        (τ, (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv α)).app (op ⦋m⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u})))) = _
      congr 2
      rw [← hα, SSet.yonedaEquiv_symm_app_id]
    rw [reassoc_of% hbraid]
    have hRHS_op : (cylinderReverse (Δ[n] : SSet.{u})).hom ≫
        SSet.opFunctor.map (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
          simplicialJoinBifunctor.map (lift (𝟙 (Δ[n] : SSet.{u})) (𝟙 Δ[n]) ×ₘ 𝟙 Δ[n])) ≫
        (joinOpIso ((Δ[n] : SSet.{u}) ⊗ Δ[n]) Δ[n]).hom =
        ((Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.opIso ⦋n⦌).hom) ≫
          cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
          simplicialJoinBifunctor.map
            ((SSet.stdSimplex.opIso ⦋n⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋n⦌).inv) ≫
          simplicialJoinBifunctor.map
            (SSet.opFunctor.map (𝟙 (Δ[n] : SSet.{u})) ×ₘ
              SSet.opFunctor.map (lift (𝟙 (Δ[n] : SSet.{u})) (𝟙 Δ[n]))) := by
      rw [Functor.map_comp, Category.assoc, joinOpIso_naturality,
        ← Category.assoc _ (joinOpIso Δ[n] Δ[n]).hom,
        ← Category.assoc (cylinderReverse Δ[n]).hom, cylinderToJoinBlocks_rev n]
      simp only [Category.assoc]
    rw [hRHS_op]
    congr 2
    rw [reverseProbeJoin_hom, Category.assoc]
    have hj_inv : (joinOppositeIso ((Δ[n] : SSet.{u}) ⊗ Δ[n]) Δ[n]).inv ≫
        (joinOpIso ((Δ[n] : SSet.{u}) ⊗ Δ[n]) Δ[n]).hom = 𝟙 _ :=
      (joinOpIso ((Δ[n] : SSet.{u}) ⊗ Δ[n]) Δ[n]).inv_hom_id
    rw [hj_inv, Category.comp_id, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
  let pt0 : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) _⦋n⦌ := (t, ιn)
  have hev := ConcreteCategory.congr_hom (NatTrans.congr_app hbase (op ⦋n⦌)) pt0
  change (joinLeftMappingCylinder (Δ[n] : SSet.{u}) Δ[n] Δ[n]).app (op ⦋n⦌)
      (t, ((SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})), SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))),
        SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) = _ at hev
  change (simplicialJoinBifunctor.map
      ((SSet.yonedaEquiv.symm u ⊗ₘ SSet.yonedaEquiv.symm k) ×ₘ SSet.yonedaEquiv.symm l)).app
      (op ⦋n⦌) ((joinLeftMappingCylinder (Δ[n] : SSet.{u}) Δ[n] Δ[n]).app (op ⦋n⦌)
        (t, ((SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})), SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))),
          SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))))) = _
  rw [hev]
  change ((cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
      simplicialJoinBifunctor.map (lift (𝟙 (Δ[n] : SSet.{u})) (𝟙 Δ[n]) ×ₘ 𝟙 Δ[n])) ≫
      simplicialJoinBifunctor.map
        ((SSet.yonedaEquiv.symm u ⊗ₘ SSet.yonedaEquiv.symm k) ×ₘ SSet.yonedaEquiv.symm l)).app
      (op ⦋n⦌) (t, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) = _
  rw [Category.assoc, ← Functor.map_comp]
  congr 2

private theorem joinLeftMapping_cutDiag_factor (K L : SSet.{u}) {n : ℕ}
    (t : (Δ[1] : SSet.{u}) _⦋n⦌) (k : K _⦋n⦌) (l : L _⦋n⦌)
    (cut : ⦋n⦌ ⟶ ⦋1⦌) (hcut_t : cut = SSet.stdSimplex.objEquiv t)
    (φ_t : ⦋n⦌ ⟶ ⦋n + 0 + 1⦌)
    (hφ_t : φ_t = SSet.stdSimplex.objEquiv ((cylinderToOrdinalBlocks (𝟙 ⦋n⦌)
      (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).app (op ⦋n⦌)
      (t, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))))
    (hcut_φ : cut = φ_t ≫ rightCut ⦋n⦌) :
    cutDiagSimplex.{u} cut ≫
        simplicialJoinBifunctor.map
          (lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ×ₘ
           lift ((cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _)) ≫
        eqToHom (congrArg (cutJoinDomain K L) hcut_φ) ≫
        cutJoinDomainMap K L φ_t (rightCut ⦋n⦌) ≫
        (rightCutJoinDomainIso K L ⦋n⦌).inv =
      lift (SSet.stdSimplex.map cut) (𝟙 (Δ[n] : SSet.{u})) ≫
        cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
        simplicialJoinBifunctor.map (lift (𝟙 (Δ[n] : SSet.{u})) (SSet.yonedaEquiv.symm k) ×ₘ
          SSet.yonedaEquiv.symm l) := by
  have hcd := cutDiagSimplex_comp_ι.{u} cut
  rw [← Category.assoc (lift (SSet.stdSimplex.map cut) (𝟙 (Δ[n] : SSet.{u}))), ← hcd,
    Category.assoc]
  congr 1
  rw [← eqToHom_cutJoinDomain K L hcut_φ]
  unfold cutJoinDomainMap rightCutJoinDomainIso
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv, ← Functor.map_comp]
  congr 1
  apply Prod.hom_ext
  · have hL : eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) hcut_φ) ≫
        cutLeftFiberMap.{u} φ_t (rightCut ⦋n⦌) ≫ (rightCutLeftFiberIso.{u} ⦋n⦌).inv =
        (cutLeftFiber.{u} cut).ι := by
      apply (cancel_mono (rightCutLeftFiberIso.{u} ⦋n⦌).hom).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply (cancel_mono (cutLeftFiber.{u} (rightCut ⦋n⦌)).ι).1
      apply SSet.hom_ext
      rintro ⟨d⟩
      apply ConcreteCategory.hom_ext
      intro α
      apply SSet.stdSimplex.objEquiv.injective
      ext j
      have hval := cutLeftFiber_eqToHom_val hcut_φ (op d) α
      have hcomp_lhs :
          (((eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) hcut_φ) ≫
            cutLeftFiberMap.{u} φ_t (rightCut ⦋n⦌) ≫
            (cutLeftFiber.{u} (rightCut ⦋n⦌)).ι).app (op d) α)) =
          SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv α.1 ≫ φ_t) := by
        change (SSet.stdSimplex.map φ_t).app (op d)
            (((eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) hcut_φ)).app (op d) α).1) = _
        rw [hval]
        rfl
      have hcomp_rhs :
          (((cutLeftFiber.{u} cut).ι ≫ (rightCutLeftFiberIso.{u} ⦋n⦌).hom ≫
            (cutLeftFiber.{u} (rightCut ⦋n⦌)).ι).app (op d) α) =
          SSet.stdSimplex.objEquiv.symm
            (SSet.stdSimplex.objEquiv α.1 ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) := rfl
      simp only [Category.assoc]
      rw [hcomp_lhs, hcomp_rhs]
      simp only [Equiv.apply_symm_apply]
      have hα0 : cut.toOrderHom ((SSet.stdSimplex.objEquiv α.1).toOrderHom j) = 0 := α.2 j
      rw [hφ_t]
      change (cylinderOrdinalBlocks (𝟙 ⦋n⦌) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
          ((SSet.stdSimplex.objEquiv t).toOrderHom ((SSet.stdSimplex.objEquiv α.1).toOrderHom j),
            (SSet.stdSimplex.objEquiv α.1).toOrderHom j) : ℕ) = _
      rw [← hcut_t, hα0]
      rfl
    apply CartesianMonoidalCategory.hom_ext
    · change lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ≫
          (K ◁ eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) hcut_φ)) ≫
          (K ◁ cutLeftFiberMap.{u} φ_t (rightCut ⦋n⦌)) ≫
          (K ◁ (rightCutLeftFiberIso.{u} ⦋n⦌).inv) ≫ (β_ (Δ[n] : SSet.{u}) K).inv ≫
          fst (Δ[n] : SSet.{u}) K = (cutLeftFiber.{u} cut).ι ≫ 𝟙 (Δ[n] : SSet.{u})
      have hbf : (β_ (Δ[n] : SSet.{u}) K).inv ≫ fst (Δ[n] : SSet.{u}) K = snd K (Δ[n] : SSet.{u}) := rfl
      rw [hbf, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc,
        CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, hL, Category.comp_id]
    · change lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ≫
          (K ◁ eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) hcut_φ)) ≫
          (K ◁ cutLeftFiberMap.{u} φ_t (rightCut ⦋n⦌)) ≫
          (K ◁ (rightCutLeftFiberIso.{u} ⦋n⦌).inv) ≫ (β_ (Δ[n] : SSet.{u}) K).inv ≫
          snd (Δ[n] : SSet.{u}) K = (cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm k
      have hbs : (β_ (Δ[n] : SSet.{u}) K).inv ≫ snd (Δ[n] : SSet.{u}) K = fst K (Δ[n] : SSet.{u}) := rfl
      rw [hbs, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.lift_fst]
  · change lift ((cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _) ≫
        (L ◁ eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) hcut_φ)) ≫
        (L ◁ cutRightFiberMap.{u} φ_t (rightCut ⦋n⦌)) ≫
        (L ◁ (rightCutRightFiberIso.{u} ⦋n⦌).inv) ≫ (terminalRightUnitorIso L).inv =
      (cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm l
    have hterm : (terminalRightUnitorIso L).inv = fst L (Δ[0] : SSet.{u}) := rfl
    rw [hterm, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.lift_fst]

private theorem joinLeftMapping_restrict_ext {n : ℕ}
    (u : (joinLeftMapping p q) _⦋n⦌) (cut : ⦋n⦌ ⟶ ⦋1⦌) (φ : ⦋n⦌ ⟶ ⦋n + 0 + 1⦌)
    (s : (joinMappingBridge p q).obj (op ⦋n⦌))
    (hs : s = JoinMappingBridgeSimplex.restrict p q φ (joinLeftToBridgeSimplex p q u))
    (hcut_s : cut = s.cut) (hcut_φ : cut = φ ≫ rightCut ⦋n⦌) :
    eqToHom (congrArg (cutJoinDomain K L) hcut_s) ≫ s.ext =
      eqToHom (congrArg (cutJoinDomain K L) hcut_φ) ≫
        cutJoinDomainMap K L φ (rightCut ⦋n⦌) ≫
        (rightCutJoinDomainIso K L ⦋n⦌).inv ≫
        (joinLeftMappingHomEquiv p q (Δ[n] : SSet.{u}) (SSet.yonedaEquiv.symm u)).val := by
  subst hs
  rw [JoinMappingBridgeSimplex.restrict_ext, joinLeftToBridgeSimplex_ext]
  rfl

/-- The first compatibility triangle: `bridgeCylinderToTarget` intertwines `joinLeftMappingComparison`
with the right mapping space cylinder inclusion of the bridge `D`. -/
theorem joinLeftMappingIsoBridgeRightMapping_comp_cylinder_comp_target :
    (joinLeftMappingIsoBridgeRightMapping p q).hom ≫
        rightMappingSpaceCylinderInclusion
          (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) ≫
        bridgeCylinderToTarget p q =
      joinLeftMappingComparison p q := by
  let T := joinLeftMapping p q
  let x := joinMappingBridgeLeftVertex p q
  let y := joinMappingBridgeRightVertex p q
  apply (joinMappingComparisonTargetHomEquiv p q T).injective
  apply Subtype.ext
  rw [← Category.assoc (joinLeftMappingIsoBridgeRightMapping p q).hom,
    bridgeCylinderToTarget_homEquiv,
    ← Category.id_comp (joinLeftMappingComparison p q), joinLeftMappingComparison_homEquiv]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨t, ⟨k, l⟩, u⟩
  let cut := SSet.stdSimplex.objEquiv t
  let f : T ⟶ cylinderMappingFiber x y :=
    (joinLeftMappingIsoBridgeRightMapping p q).hom ≫ rightMappingSpaceCylinderInclusion x y
  let c := (cylinderMappingFiberHomEquiv x y f).val
  let s := c.app (op ⦋n⦌) (t, u)
  -- Express `s` as the restriction of `joinLeftToBridgeSimplex p q u` along `φ_t`.
  let φ_t : ⦋n⦌ ⟶ ⦋n + 0 + 1⦌ :=
    SSet.stdSimplex.objEquiv ((cylinderToOrdinalBlocks (𝟙 ⦋n⦌)
      (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).app (op ⦋n⦌)
      (t, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))))
  have hc_u : (Δ[1] ◁ SSet.yonedaEquiv.symm u) ≫ c =
      cylinderToOrdinalBlocks (𝟙 ⦋n⦌) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫
        SSet.yonedaEquiv.symm (joinLeftToBridgeSimplex p q u) := by
    rw [← cylinderMappingFiberHomEquiv_naturality x y (SSet.yonedaEquiv.symm u) f]
    have hcomp : SSet.yonedaEquiv.symm u ≫ f =
        (SSet.yonedaEquiv.symm u ≫ (joinLeftMappingIsoBridgeRightMapping p q).hom ≫
          (rightMappingSpaceIso x y).hom) ≫ rightMappingSpaceToCylinderFiber x y := by
      simp only [f, rightMappingSpaceCylinderInclusion, Category.assoc]
    rw [hcomp, rightMappingSpaceToCylinderFiber_computation]
    have hr : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) x y
        (SSet.yonedaEquiv.symm u ≫ (joinLeftMappingIsoBridgeRightMapping p q).hom ≫
          (rightMappingSpaceIso x y).hom)).val =
        (rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) x y
          (SSet.yonedaEquiv.symm ((joinLeftMappingToBridgeRightMapping p q).app (op ⦋n⦌) u))).val := by
      have h1 : SSet.yonedaEquiv.symm ((joinLeftMappingToBridgeRightMapping p q).app (op ⦋n⦌) u) =
          SSet.yonedaEquiv.symm u ≫ (joinLeftMappingIsoBridgeRightMapping p q).hom := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [h1, ← Category.assoc]
      exact rightMappingSpaceIso_probe x y _
    rw [hr]
    have hval := joinLeftToBridgeRightSimplex_val p q u
    have hval' : (rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) x y
        (SSet.yonedaEquiv.symm ((joinLeftMappingToBridgeRightMapping p q).app (op ⦋n⦌) u))).val =
        (simplicialJoinStdIso.{u} n 0).hom ≫ SSet.yonedaEquiv.symm (joinLeftToBridgeSimplex p q u) := by
      apply (cancel_epi (simplicialJoinStdIso.{u} n 0).inv).1
      rw [Iso.inv_hom_id_assoc]
      exact hval
    rw [hval', cylinderToSuffixPointJoin, ← Category.assoc, cylinderToJoinBlocks_comp_stdIso]
  have hs_eq : s = JoinMappingBridgeSimplex.restrict p q φ_t (joinLeftToBridgeSimplex p q u) := by
    let pt0 : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) _⦋n⦌ := (t, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
    have hev := ConcreteCategory.congr_hom (NatTrans.congr_app hc_u (op ⦋n⦌)) pt0
    have hL : ((Δ[1] ◁ SSet.yonedaEquiv.symm u) ≫ c).app (op ⦋n⦌) pt0 = s := by
      change c.app (op ⦋n⦌) (t, (SSet.yonedaEquiv.symm u).app (op ⦋n⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) = s
      rw [SSet.yonedaEquiv_symm_app_id]
    rw [hL] at hev
    rw [hev, NatTrans.comp_app, ConcreteCategory.comp_apply]
    have hφ : (cylinderToOrdinalBlocks (𝟙 ⦋n⦌) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).app (op ⦋n⦌) pt0 =
        SSet.stdSimplex.objEquiv.symm φ_t :=
      (SSet.stdSimplex.objEquiv.symm_apply_apply _).symm
    rw [hφ]
    change (SSet.yonedaEquiv.symm (joinLeftToBridgeSimplex p q u)).app (op ⦋n⦌)
        ((SSet.stdSimplex.map φ_t).app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) = _
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_app_id]
    rfl
  have hcut_φ : cut = φ_t ≫ rightCut ⦋n⦌ := by
    have h : cut = s.cut := (cylinderBridge_cut_eq p q f t u).symm
    rw [hs_eq, JoinMappingBridgeSimplex.restrict_cut, joinLeftToBridgeSimplex_cut] at h
    exact h
  have hsext := joinLeftMapping_restrict_ext p q u cut φ_t s hs_eq
    (cylinderBridge_cut_eq p q f t u).symm hcut_φ
  -- Compute the composite into `(Δ[n] ⊗ K) ⋆ L`
  have hfactor := joinLeftMapping_cutDiag_factor K L t k l cut rfl φ_t rfl hcut_φ
  -- Evaluate both sides on `ι_n`
  change ((cutDiagSimplex.{u} cut ≫
      simplicialJoinBifunctor.map
        (lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ×ₘ
         lift ((cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _))) ≫
      eqToHom (congrArg (cutJoinDomain K L) (cylinderBridge_cut_eq p q f t u).symm) ≫ s.ext).app
      (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) =
    (joinLeftMappingHomEquiv p q T (𝟙 T)).val.app (op ⦋n⦌)
      ((joinLeftMappingCylinder K L T).app (op ⦋n⦌) (t, ((k, l), u)))
  rw [hsext]
  simp only [Category.assoc]
  rw [reassoc_of% hfactor]
  rw [joinLeftMappingCylinder_app K L T t k l u]
  have hprobe : (joinLeftMappingHomEquiv p q (Δ[n] : SSet.{u}) (SSet.yonedaEquiv.symm u)).val =
      simplicialJoinBifunctor.map ((SSet.yonedaEquiv.symm u ▷ K) ×ₘ 𝟙 L) ≫
        (joinLeftMappingHomEquiv p q T (𝟙 T)).val := by
    have h := joinLeftMappingHomEquiv_naturality p q (SSet.yonedaEquiv.symm u) (𝟙 T)
    rwa [Category.comp_id] at h
  rw [hprobe, ← Functor.map_comp_assoc]
  have hprod :
      (lift (𝟙 (Δ[n] : SSet.{u})) (SSet.yonedaEquiv.symm k) ×ₘ SSet.yonedaEquiv.symm l) ≫
        ((SSet.yonedaEquiv.symm u ▷ K) ×ₘ 𝟙 L) =
      lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm k) ×ₘ SSet.yonedaEquiv.symm l := by
    apply Prod.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  rw [hprod]
  change (joinLeftMappingHomEquiv p q T (𝟙 T)).val.app (op ⦋n⦌)
      ((cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
        simplicialJoinBifunctor.map
          (lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm k) ×ₘ
            SSet.yonedaEquiv.symm l)).app (op ⦋n⦌)
        ((SSet.stdSimplex.map cut).app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))),
          SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) = _
  congr 3

/-- Opposite duality of `bridgeCylinderMap`: reversing the cylinder test of a bridge cylinder
map equals `bridgeCylinderMap` on the opposite bridge `joinMappingBridge q^op p^op`. -/
private theorem bridgeCylinderMap_op {T : SSet.{u}}
    (f : T ⟶ cylinderMappingFiber
      (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)) :
    (reversedTestShape K L T).hom ≫ SSet.opFunctor.map (bridgeCylinderMap p q f) =
      bridgeCylinderMap (SSet.opFunctor.map q) (SSet.opFunctor.map p)
        (SSet.opFunctor.map f ≫
          (cylinderMappingFiberOpIso
            (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)).hom ≫
          cylinderMappingFiberMap (joinMappingBridgeOpIso p q).hom _ _ ≫
          eqToHom (by rw [joinMappingBridgeOpIso_hom_leftVertex, joinMappingBridgeOpIso_hom_rightVertex])) := by
  let x := joinMappingBridgeLeftVertex p q
  let y := joinMappingBridgeRightVertex p q
  let x' := joinMappingBridgeLeftVertex (SSet.opFunctor.map q) (SSet.opFunctor.map p)
  let y' := joinMappingBridgeRightVertex (SSet.opFunctor.map q) (SSet.opFunctor.map p)
  let f' : T.op ⟶ cylinderMappingFiber x' y' :=
    SSet.opFunctor.map f ≫
      (cylinderMappingFiberOpIso x y).hom ≫
      cylinderMappingFiberMap (joinMappingBridgeOpIso p q).hom _ _ ≫
      eqToHom (by rw [joinMappingBridgeOpIso_hom_leftVertex, joinMappingBridgeOpIso_hom_rightVertex])
  have hc' : (cylinderMappingFiberHomEquiv x' y' f').val =
      (cylinderReverse T).hom ≫
        SSet.opFunctor.map (cylinderMappingFiberHomEquiv x y f).val ≫
        (joinMappingBridgeOpIso p q).hom := by
    have h1 : ∀ {X : SSet.{u}} {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b')
        {U : SSet.{u}} (g : U ⟶ cylinderMappingFiber a b),
        (cylinderMappingFiberHomEquiv a' b' (g ≫ eqToHom (by rw [ha, hb]))).val =
          (cylinderMappingFiberHomEquiv a b g).val := by
      intro X a a' b b' ha hb U g; subst ha; subst hb; simp
    dsimp only [f']
    rw [← Category.assoc, ← Category.assoc, h1 (joinMappingBridgeOpIso_hom_leftVertex p q)
        (joinMappingBridgeOpIso_hom_rightVertex p q),
      cylinderMappingFiberMap_homEquiv, cylinderMappingFiberOpIso_computation, Category.assoc]
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨t, ⟨l, k⟩, u⟩
  let cut' := SSet.stdSimplex.objEquiv t
  let cut := cutRev cut'
  let tRev : (Δ[1] : SSet.{u}).obj (op n) := SSet.stdSimplex.objEquiv.symm cut
  let c := (cylinderMappingFiberHomEquiv x y f).val
  let s := c.app (op n) (tRev, SSet.opObjEquiv u)
  let s' := (cylinderMappingFiberHomEquiv x' y' f').val.app (op n) (t, u)
  have hs' : s' = (joinMappingBridgeOpIso p q).hom.app (op n) (SSet.opObjEquiv.symm s) := by
    let ptu : ((Δ[1] : SSet.{u}) ⊗ T.op).obj (op n) := (t, u)
    have hev := ConcreteCategory.congr_hom (NatTrans.congr_app hc' (op n)) ptu
    exact hev
  have hsc : s.cut = cut := cylinderBridge_cut_eq p q f tRev (SSet.opObjEquiv u)
  have hcut' : cut' = cutRev cut := (cutRev_cutRev cut').symm
  -- Compute LHS
  have hLHS : ((reversedTestShape K L T).hom ≫ SSet.opFunctor.map (bridgeCylinderMap p q f)).app
      (op n) (t, ((l, k), u)) =
      SSet.opObjEquiv.symm ((bridgeCylinderMap p q f).app (op n)
        (tRev, ((SSet.opObjEquiv k, SSet.opObjEquiv l), SSet.opObjEquiv u))) := by
    have hrev_pt : (reversedTestShape K L T).hom.app (op n) (t, ((l, k), u)) =
        SSet.opObjEquiv.symm (tRev, ((SSet.opObjEquiv k, SSet.opObjEquiv l), SSet.opObjEquiv u)) := rfl
    change (SSet.opFunctor.map (bridgeCylinderMap p q f)).app (op n)
      ((reversedTestShape K L T).hom.app (op n) (t, ((l, k), u))) = _
    rw [hrev_pt]
    rfl
  rw [hLHS]
  -- Both sides evaluate `s.ext` on `n`-simplices via `cutDiagSimplex_rev`
  let ψL : SSet.stdSimplex.{u}.obj n ⟶ cutJoinDomain K L cut :=
    cutDiagSimplex.{u} cut ≫
      simplicialJoinBifunctor.map
        (lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm (SSet.opObjEquiv k)) (𝟙 _) ×ₘ
         lift ((cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm (SSet.opObjEquiv l)) (𝟙 _))
  let ψR : SSet.stdSimplex.{u}.obj n ⟶ cutJoinDomain L.op K.op cut' :=
    cutDiagSimplex.{u} cut' ≫
      simplicialJoinBifunctor.map
        (lift ((cutLeftFiber.{u} cut').ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _) ×ₘ
         lift ((cutRightFiber.{u} cut').ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _))
  have hψ : ψR ≫ eqToHom (congrArg (cutJoinDomain L.op K.op) hcut') ≫
      (cutJoinDomainRevIso K L cut).hom =
      (SSet.stdSimplex.opIso n).inv ≫ SSet.opFunctor.map ψL := by
    dsimp only [ψR, ψL]
    rw [Functor.map_comp, ← Category.assoc (SSet.stdSimplex.opIso n).inv, ← cutDiagSimplex_rev cut]
    have hdiag_eq : ∀ {c₁ c₂ : n ⟶ ⦋1⦌} (h : c₁ = c₂),
        cutDiagSimplex.{u} c₁ ≫
          simplicialJoinBifunctor.map
            (eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) h) ×ₘ
             eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) h)) =
          cutDiagSimplex.{u} c₂ := by
      intro c₁ c₂ h; subst h; simp
    rw [← hdiag_eq hcut', Category.assoc, Category.assoc, Category.assoc]
    congr 1
    rw [← eqToHom_cutJoinDomain L.op K.op hcut']
    unfold cutJoinDomainRevIso
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom, Category.assoc]
    have hcomm :
        (joinOpIso (cutLeftFiber.{u} cut : SSet.{u}) (cutRightFiber.{u} cut : SSet.{u})).inv ≫
          SSet.opFunctor.map (simplicialJoinBifunctor.map
            (lift ((cutLeftFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm (SSet.opObjEquiv k)) (𝟙 _) ×ₘ
             lift ((cutRightFiber.{u} cut).ι ≫ SSet.yonedaEquiv.symm (SSet.opObjEquiv l)) (𝟙 _))) =
        simplicialJoinBifunctor.map
          (SSet.opFunctor.map (lift ((cutRightFiber.{u} cut).ι ≫
              SSet.yonedaEquiv.symm (SSet.opObjEquiv l)) (𝟙 _)) ×ₘ
           SSet.opFunctor.map (lift ((cutLeftFiber.{u} cut).ι ≫
              SSet.yonedaEquiv.symm (SSet.opObjEquiv k)) (𝟙 _))) ≫
          (joinOpIso (K ⊗ (cutLeftFiber.{u} cut : SSet.{u}))
            (L ⊗ (cutRightFiber.{u} cut : SSet.{u}))).inv := by
      have hgen : ∀ {A B A' B' : SSet.{u}} (f₁ : A ⟶ A') (f₂ : B ⟶ B'),
          (joinOpIso A B).inv ≫ SSet.opFunctor.map (simplicialJoinBifunctor.map (f₁ ×ₘ f₂)) =
            simplicialJoinBifunctor.map (SSet.opFunctor.map f₂ ×ₘ SSet.opFunctor.map f₁) ≫
              (joinOpIso A' B').inv := by
        intro A B A' B' f₁ f₂
        apply (cancel_epi (joinOpIso A B).hom).1
        apply (cancel_mono (joinOpIso A' B').hom).1
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
        exact joinOpIso_naturality f₁ f₂
      exact hgen _ _
    rw [hcomm]
    simp only [← Functor.map_comp_assoc]
    congr 2
    have hpair_eq : ∀ (c₁ : n ⟶ ⦋1⦌) (hc₁ : c₁ = cutRev cut),
        (lift ((cutLeftFiber.{u} c₁).ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _) ×ₘ
         lift ((cutRightFiber.{u} c₁).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _)) ≫
        ((L.op ◁ eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) hc₁)) ×ₘ
         (K.op ◁ eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) hc₁))) ≫
        ((L.op ◁ (cutLeftFiberRevIso.{u} cut).hom ≫
          (Functor.Monoidal.μIso SSet.opFunctor L (cutRightFiber.{u} cut : SSet.{u})).hom) ×ₘ
         (K.op ◁ (cutRightFiberRevIso.{u} cut).hom ≫
          (Functor.Monoidal.μIso SSet.opFunctor K (cutLeftFiber.{u} cut : SSet.{u})).hom)) =
        (eqToHom (congrArg (fun c ↦ (cutLeftFiber.{u} c : SSet.{u})) hc₁) ×ₘ
         eqToHom (congrArg (fun c ↦ (cutRightFiber.{u} c : SSet.{u})) hc₁)) ≫
        ((cutLeftFiberRevIso.{u} cut).hom ×ₘ (cutRightFiberRevIso.{u} cut).hom) ≫
        (SSet.opFunctor.map (lift ((cutRightFiber.{u} cut).ι ≫
            SSet.yonedaEquiv.symm (SSet.opObjEquiv l)) (𝟙 _)) ×ₘ
         SSet.opFunctor.map (lift ((cutLeftFiber.{u} cut).ι ≫
            SSet.yonedaEquiv.symm (SSet.opObjEquiv k)) (𝟙 _))) := by
      intro c₁ hc₁; subst hc₁
      apply Prod.hom_ext
      · change lift ((cutLeftFiber.{u} (cutRev cut)).ι ≫ SSet.yonedaEquiv.symm l) (𝟙 _) ≫
            (L.op ◁ eqToHom rfl) ≫ (L.op ◁ (cutLeftFiberRevIso.{u} cut).hom) ≫
            (Functor.Monoidal.μIso SSet.opFunctor L (cutRightFiber.{u} cut : SSet.{u})).hom =
          eqToHom rfl ≫ (cutLeftFiberRevIso.{u} cut).hom ≫
            SSet.opFunctor.map (lift ((cutRightFiber.{u} cut).ι ≫
              SSet.yonedaEquiv.symm (SSet.opObjEquiv l)) (𝟙 _))
        simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨α, hα⟩
        apply SSet.opObjEquiv.injective
        refine Prod.ext ?_ rfl
        change SSet.opObjEquiv ((SSet.yonedaEquiv.symm l).app d α) =
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv l)).app d
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.rev.map (SSet.stdSimplex.objEquiv α)))
        rfl
      · change lift ((cutRightFiber.{u} (cutRev cut)).ι ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ≫
            (K.op ◁ eqToHom rfl) ≫ (K.op ◁ (cutRightFiberRevIso.{u} cut).hom) ≫
            (Functor.Monoidal.μIso SSet.opFunctor K (cutLeftFiber.{u} cut : SSet.{u})).hom =
          eqToHom rfl ≫ (cutRightFiberRevIso.{u} cut).hom ≫
            SSet.opFunctor.map (lift ((cutLeftFiber.{u} cut).ι ≫
              SSet.yonedaEquiv.symm (SSet.opObjEquiv k)) (𝟙 _))
        simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨α, hα⟩
        apply SSet.opObjEquiv.injective
        refine Prod.ext ?_ rfl
        change SSet.opObjEquiv ((SSet.yonedaEquiv.symm k).app d α) =
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv k)).app d
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.rev.map (SSet.stdSimplex.objEquiv α)))
        rfl
    simpa only [Category.assoc, MonoidalCategory.tensorIso_hom, Iso.refl_hom, id_tensorHom] using
      hpair_eq cut' hcut'
  have hs'_ext : eqToHom (congrArg (cutJoinDomain L.op K.op)
        (cylinderBridge_cut_eq (SSet.opFunctor.map q) (SSet.opFunctor.map p) f' t u).symm) ≫
      s'.ext =
      eqToHom (congrArg (cutJoinDomain L.op K.op) hcut') ≫
        (cutJoinDomainRevIso K L cut).hom ≫
        SSet.opFunctor.map (eqToHom (congrArg (cutJoinDomain K L) hsc.symm) ≫ s.ext) := by
    have haux : ∀ (s₀ : (joinMappingBridge (SSet.opFunctor.map q) (SSet.opFunctor.map p)).obj (op n))
        (hs₀ : s₀ = (joinMappingBridgeOpIso p q).hom.app (op n) (SSet.opObjEquiv.symm s))
        (hcut₀ : cut' = s₀.cut),
        eqToHom (congrArg (cutJoinDomain L.op K.op) hcut₀) ≫ s₀.ext =
          eqToHom (congrArg (cutJoinDomain L.op K.op) hcut') ≫
            (cutJoinDomainRevIso K L cut).hom ≫
            SSet.opFunctor.map (eqToHom (congrArg (cutJoinDomain K L) hsc.symm) ≫ s.ext) := by
      intro s₀ hs₀ hcut₀
      subst hs₀
      rcases s with ⟨cs, vs, hls, hrs⟩
      dsimp only at hsc hcut₀
      subst hsc
      simp only [eqToHom_refl, Category.id_comp]
      have hcomp : ((joinMappingBridgeOpIso p q).hom.app (op n)
          (SSet.opObjEquiv.symm ⟨cut, vs, hls, hrs⟩)).ext =
          (cutJoinDomainRevIso K L cut).hom ≫
            SSet.opFunctor.map (JoinMappingBridgeSimplex.ext p q ⟨cut, vs, hls, hrs⟩) :=
        joinMappingBridgeOpSimplex_ext p q ⟨cut, vs, hls, hrs⟩
      rw [hcomp]
    exact haux s' hs' (cylinderBridge_cut_eq (SSet.opFunctor.map q) (SSet.opFunctor.map p) f' t u).symm
  change SSet.opObjEquiv.symm
      ((ψL ≫ eqToHom (congrArg (cutJoinDomain K L) hsc.symm) ≫ s.ext).app (op n)
        (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj n)))) =
    (ψR ≫ eqToHom (congrArg (cutJoinDomain L.op K.op)
        (cylinderBridge_cut_eq (SSet.opFunctor.map q) (SSet.opFunctor.map p) f' t u).symm) ≫
      s'.ext).app (op n) (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj n)))
  rw [hs'_ext, ← Category.assoc (eqToHom _), ← Category.assoc ψR, hψ,
    Category.assoc (SSet.stdSimplex.opIso n).inv, ← Functor.map_comp]
  have hid : ((SSet.stdSimplex.opIso n).inv.app (op n)
      (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj n)))) =
      SSet.opObjEquiv.symm (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj n))) := by
    apply SSet.opObjEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    change ((SimplexCategory.rev.map (𝟙 n)).toOrderHom i : ℕ) = i.val
    rw [CategoryTheory.Functor.map_id]
    rfl
  change SSet.opObjEquiv.symm _ =
    (SSet.opFunctor.map (ψL ≫ eqToHom (congrArg (cutJoinDomain K L) hsc.symm) ≫ s.ext)).app (op n)
      ((SSet.stdSimplex.opIso n).inv.app (op n) (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.{u}.obj n))))
  rw [hid]
  rfl

private theorem rightMappingSpaceHomEquiv_standard_val {X : SSet.{u}} (x y : X _⦋0⦌) (n : ℕ)
    (f : (Δ[n] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y) :
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) x y f).val =
      (SSet.yonedaEquiv (f ≫ pullback.fst
        (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))).right := by
  let K : SSet.{u} := Δ[0]
  let p : Under K := Under.mk (SSet.const y)
  let e := (simplicialJoinUnderRightAdjunction K).homEquiv (Δ[n] : SSet.{u}) p
  let g : (Δ[n] : SSet.{u}) ⟶ (leftJoinExtensionsArrow K ⋙ Arrow.leftFunc).obj p :=
    f ≫ pullback.fst (leftJoinExtensionsProjection p.hom) (SSet.const x : K ⟶ X)
  let a := e.symm g
  change a.right = (SSet.yonedaEquiv g).right
  have he := simplicialJoinUnderRight_homEquiv_app_right a (op ⦋n⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  rw [show e a = g from e.apply_symm_apply g] at he
  have hv : g.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) = SSet.yonedaEquiv g := by
    have h := SSet.yonedaEquiv_comp (𝟙 (Δ[n] : SSet.{u})) g
    rw [Category.id_comp] at h
    exact h.symm
  rw [hv, Equiv.symm_apply_apply] at he
  change (SSet.yonedaEquiv g).right =
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 ((Δ[n] : SSet.{u}), K)) ≫
      a.right at he
  exact (he.trans ((congrArg (fun h ↦ h ≫ a.right)
    (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id ((Δ[n] : SSet.{u}), K))).trans
    (Category.id_comp _))).symm

private theorem leftMappingSpaceToCylinderFiber_op {X : SSet.{u}} (x y : X _⦋0⦌) :
    SSet.opFunctor.map (leftMappingSpaceToCylinderFiber x y) ≫
        (cylinderMappingFiberOpIso x y).hom =
      (leftMappingSpaceOpIso x y).hom ≫ (rightMappingSpaceIso _ _).inv ≫
        rightMappingSpaceCylinderInclusion (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) := by
  have hop_eq : (cylinderMappingFiberOpIso x y).hom =
      LeanFormalizations.Quasicategories.oppositeCylinderHom x y := by
    apply (cylinderMappingFiberHomEquiv (SSet.opObjEquiv.symm y)
      (SSet.opObjEquiv.symm x)).injective
    apply Subtype.ext
    have h1 := cylinderMappingFiberOpIso_computation x y (𝟙 (cylinderMappingFiber x y))
    rw [SSet.opFunctor.map_id, Category.id_comp] at h1
    have h2 : (cylinderMappingFiberHomEquiv (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
        (LeanFormalizations.Quasicategories.oppositeCylinderHom x y)).val =
        (cylinderReverse (cylinderMappingFiber x y)).hom ≫
          SSet.opFunctor.map (cylinderMappingFiberHomEquiv x y (𝟙 _)).val := by
      rw [← Category.id_comp (LeanFormalizations.Quasicategories.oppositeCylinderHom x y),
        ← SSet.opFunctor.map_id, LeanFormalizations.Quasicategories.oppositeCylinderHom_comp,
        LeanFormalizations.Quasicategories.oppositeCylinderTests_computation]
    exact h1.trans h2.symm
  have hjoin_eq : LeanFormalizations.Quasicategories.oppositeJoinHom x y =
      (leftMappingSpaceOpIso x y).hom := by
    apply pullback.hom_ext
    · apply SSet.hom_ext
      rintro ⟨⟨d⟩⟩
      apply ConcreteCategory.hom_ext
      intro s
      apply Under.UnderMorphism.ext
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        LeanFormalizations.Quasicategories.leftMappingSpaceOpIso_hom_fst,
        NatTrans.comp_app, ConcreteCategory.comp_apply,
        LeanFormalizations.Quasicategories.oppositePointUndercategoryIso_app_right]
      let σ : (Δ[d] : SSet.{u}) ⟶ (leftMappingSpace x y).op := SSet.yonedaEquiv.symm s
      let o := SSet.opEquivalence.fullyFaithfulFunctor.homEquiv
        (X := (Δ[d] : SSet.{u})) (Y := leftMappingSpace x y)
      let f : (Δ[d] : SSet.{u}) ⟶ leftMappingSpace x y :=
        o.symm ((SSet.stdSimplex.opIso ⦋d⦌).hom ≫ σ)
      have hf : (SSet.stdSimplex.opIso ⦋d⦌).inv ≫ SSet.opFunctor.map f = σ := by
        change (SSet.stdSimplex.opIso ⦋d⦌).inv ≫ o f = σ
        rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
      have hL : ((LeanFormalizations.Quasicategories.oppositeJoinHom x y ≫
          pullback.fst _ _).app (op ⦋d⦌) s).right =
          (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv
            (Δ[d] : SSet.{u}) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
            (σ ≫ LeanFormalizations.Quasicategories.oppositeJoinHom x y)).val := by
        rw [rightMappingSpaceHomEquiv_standard_val]
        congr 1
        rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hL, ← hf, Category.assoc,
        LeanFormalizations.Quasicategories.oppositeJoinHom_comp,
        LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality,
        LeanFormalizations.Quasicategories.oppositeJoinTests_computation]
      have hrev : ((LeanFormalizations.Quasicategories.simplicialJoinUnderRight Δ[0]).map
            (SSet.stdSimplex.opIso ⦋d⦌).inv).right ≫
          (LeanFormalizations.Quasicategories.joinReverse (Δ[d] : SSet.{u})).hom =
          simplicialJoinBifunctor.map
            (𝟙 (Δ[d] : SSet.{u}) ×ₘ (SSet.stdSimplex.opIso ⦋0⦌).inv) ≫
          (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso Δ[0] ⦋d⦌).inv := by
        change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              ((SSet.stdSimplex.opIso ⦋d⦌).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (LeanFormalizations.Quasicategories.joinReverse (Δ[d] : SSet.{u})).hom = _
        unfold LeanFormalizations.Quasicategories.joinReverse
          LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso
        simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
          Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom]
        dsimp only [HigherToposTheory.simplicialJoinBifunctor]
        rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
        congr 2
      rw [← Category.assoc, hrev, Category.assoc]
      congr 2
      apply congrArg SSet.opFunctor.map
      have hf_eq : (LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv
          (Δ[d] : SSet.{u}) x y f).val =
          (SSet.opObjEquiv ((SSet.opFunctor.map (pullback.fst _ _)).app (op ⦋d⦌) s)).right := by
        have hfst : f ≫ pullback.fst _ _ =
            SSet.yonedaEquiv.symm (SSet.opObjEquiv
              ((SSet.opFunctor.map (pullback.fst _ _)).app (op ⦋d⦌) s)) := by
          apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
          change SSet.opFunctor.map (f ≫ pullback.fst _ _) = _
          apply (cancel_epi (SSet.stdSimplex.opIso ⦋d⦌).inv).1
          rw [Functor.map_comp, ← Category.assoc, hf]
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          have hop_yoneda : ∀ {Y : SSet.{u}} (z : Y.op.obj (op ⦋d⦌)),
              SSet.yonedaEquiv ((SSet.stdSimplex.opIso ⦋d⦌).inv ≫
                SSet.opFunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv z))) = z := by
            intro Y z
            apply SSet.opObjEquiv.injective
            rw [SSet.yonedaEquiv_comp]
            change (SSet.yonedaEquiv.symm (SSet.opObjEquiv z)).app (op ⦋d⦌)
                (SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋d⦌).inv.app (op ⦋d⦌)
                  (SSet.yonedaEquiv (𝟙 (Δ[d] : SSet.{u}))))) = SSet.opObjEquiv z
            have hid : SSet.opObjEquiv ((SSet.stdSimplex.opIso ⦋d⦌).inv.app (op ⦋d⦌)
                (SSet.yonedaEquiv (𝟙 (Δ[d] : SSet.{u})))) =
                SSet.yonedaEquiv (𝟙 (Δ[d] : SSet.{u})) := by
              apply SSet.stdSimplex.objEquiv.injective
              exact CategoryTheory.Functor.map_id SimplexCategory.rev ⦋d⦌
            rw [hid, SSet.yonedaEquiv_symm_app_id]
          exact (hop_yoneda _).symm
        rw [LeanFormalizations.Quasicategories.leftMappingSpaceHomEquiv_standard_val, hfst,
          Equiv.apply_symm_apply]
      exact hf_eq
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hop_eq, LeanFormalizations.Quasicategories.opposite_actual_mappingComparison x y,
    hjoin_eq]
  simp only [rightMappingSpaceCylinderInclusion, Iso.inv_hom_id_assoc]

private theorem reversedTestShape_joinRightMappingCylinder (K L T : SSet.{u}) :
    (reversedTestShape K L T).hom ≫ SSet.opFunctor.map (joinRightMappingCylinder K L T) =
      joinLeftMappingCylinder L.op K.op T.op ≫
        simplicialJoinBifunctor.map
          ((Functor.Monoidal.μIso SSet.opFunctor T L).hom ×ₘ 𝟙 K.op) ≫
        (joinOpIso K (T ⊗ L)).inv := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨t, ⟨l, k⟩, u⟩
  have hL : ((reversedTestShape K L T).hom ≫
      SSet.opFunctor.map (joinRightMappingCylinder K L T)).app (op ⦋n⦌) (t, ((l, k), u)) =
      SSet.opObjEquiv.symm ((joinRightMappingCylinder K L T).app (op ⦋n⦌)
        (SSet.stdSimplex.objEquiv.symm (cutRev (SSet.stdSimplex.objEquiv t)),
          ((SSet.opObjEquiv k, SSet.opObjEquiv l), SSet.opObjEquiv u))) := rfl
  rw [hL]
  have hJR : (joinRightMappingCylinder K L T).app (op ⦋n⦌)
      (SSet.stdSimplex.objEquiv.symm (cutRev (SSet.stdSimplex.objEquiv t)),
        ((SSet.opObjEquiv k, SSet.opObjEquiv l), SSet.opObjEquiv u)) =
      (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
        simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv k) ×ₘ
            lift (SSet.yonedaEquiv.symm (SSet.opObjEquiv u))
              (SSet.yonedaEquiv.symm (SSet.opObjEquiv l)))).app (op ⦋n⦌)
        (SSet.stdSimplex.objEquiv.symm (cutRev (SSet.stdSimplex.objEquiv t)),
          SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) := by
    unfold joinRightMappingCylinder
    rw [fatJoinCylinder_comparison_assoc]
    change ((rightProbeJoin K L T).inv).app (op ⦋n⦌)
      ((fatJoinCylinderComparison K (L ⊗ T)).app (op ⦋n⦌)
        ((SSet.opObjEquiv k, (SSet.opObjEquiv l, SSet.opObjEquiv u)),
          SSet.stdSimplex.objEquiv.symm (cutRev (SSet.stdSimplex.objEquiv t)))) = _
    rw [fatJoinCylinderComparison_app]
    change ((cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
        simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv k) ×ₘ
            lift (SSet.yonedaEquiv.symm (SSet.opObjEquiv l))
              (SSet.yonedaEquiv.symm (SSet.opObjEquiv u)))) ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ (β_ T L).inv)).app (op ⦋n⦌) _ = _
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
  rw [hJR]
  change _ = (simplicialJoinBifunctor.map
        ((Functor.Monoidal.μIso SSet.opFunctor T L).hom ×ₘ 𝟙 K.op) ≫
        (joinOpIso K (T ⊗ L)).inv).app (op ⦋n⦌)
      ((joinLeftMappingCylinder L.op K.op T.op).app (op ⦋n⦌) (t, ((l, k), u)))
  rw [joinLeftMappingCylinder_app L.op K.op T.op t l k u]
  have hcomm := cylinderToJoinBlocks_rev n
  apply (ConcreteCategory.bijective_of_isIso ((joinOpIso K (T ⊗ L)).hom.app (op ⦋n⦌))).1
  have hrev_pt : SSet.opObjEquiv.symm
        (SSet.stdSimplex.objEquiv.symm (cutRev (SSet.stdSimplex.objEquiv t)),
          SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) =
      (cylinderReverse (Δ[n] : SSet.{u})).hom.app (op ⦋n⦌)
        (t, (SSet.stdSimplex.opIso ⦋n⦌).inv.app (op ⦋n⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) := by
    apply SSet.opObjEquiv.injective
    refine Prod.ext rfl ?_
    apply SSet.stdSimplex.objEquiv.injective
    exact (CategoryTheory.Functor.map_id SimplexCategory.rev ⦋n⦌).symm
  change ((joinOpIso K (T ⊗ L)).hom.app (op ⦋n⦌))
      ((SSet.opFunctor.map (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
        simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm (SSet.opObjEquiv k) ×ₘ
            lift (SSet.yonedaEquiv.symm (SSet.opObjEquiv u))
              (SSet.yonedaEquiv.symm (SSet.opObjEquiv l))))).app (op ⦋n⦌)
        (SSet.opObjEquiv.symm
          (SSet.stdSimplex.objEquiv.symm (cutRev (SSet.stdSimplex.objEquiv t)),
            SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))))) = _
  rw [hrev_pt]
  change ((SSet.opFunctor.map (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
      simplicialJoinBifunctor.map
        (SSet.yonedaEquiv.symm (SSet.opObjEquiv k) ×ₘ
          lift (SSet.yonedaEquiv.symm (SSet.opObjEquiv u))
            (SSet.yonedaEquiv.symm (SSet.opObjEquiv l)))) ≫
      (joinOpIso K (T ⊗ L)).hom).app (op ⦋n⦌)
        ((cylinderReverse (Δ[n] : SSet.{u})).hom.app (op ⦋n⦌)
          (t, (SSet.stdSimplex.opIso ⦋n⦌).inv.app (op ⦋n⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))))) = _
  rw [Functor.map_comp, Category.assoc, joinOpIso_naturality]
  have hinv' : ∀ z, ((joinOpIso K (T ⊗ L)).hom.app (op ⦋n⦌))
      (((simplicialJoinBifunctor.map
          ((Functor.Monoidal.μIso SSet.opFunctor T L).hom ×ₘ 𝟙 K.op) ≫
          (joinOpIso K (T ⊗ L)).inv).app (op ⦋n⦌)) z) =
      ((simplicialJoinBifunctor.map
          ((Functor.Monoidal.μIso SSet.opFunctor T L).hom ×ₘ 𝟙 K.op)).app (op ⦋n⦌)) z := by
    intro z
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (joinOpIso K (T ⊗ L)).inv_hom_id (op ⦋n⦌)) _
  rw [hinv']
  change ((cylinderReverse (Δ[n] : SSet.{u})).hom ≫
      SSet.opFunctor.map (cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌)) ≫
      (joinOpIso (Δ[n] : SSet.{u}) Δ[n]).hom ≫
      simplicialJoinBifunctor.map
        (SSet.opFunctor.map (lift (SSet.yonedaEquiv.symm (SSet.opObjEquiv u))
            (SSet.yonedaEquiv.symm (SSet.opObjEquiv l))) ×ₘ
          SSet.opFunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv k)))).app (op ⦋n⦌)
      (t, (SSet.stdSimplex.opIso ⦋n⦌).inv.app (op ⦋n⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) =
    ((cylinderToJoinBlocks (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) ≫
      simplicialJoinBifunctor.map
        (lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm l) ×ₘ
          SSet.yonedaEquiv.symm k)) ≫
      simplicialJoinBifunctor.map
        ((Functor.Monoidal.μIso SSet.opFunctor T L).hom ×ₘ 𝟙 K.op)).app (op ⦋n⦌)
      (t, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  rw [← Category.assoc _ (joinOpIso _ _).hom, ← Category.assoc (cylinderReverse Δ[n]).hom,
    hcomm, Category.assoc, Category.assoc, Category.assoc]
  have hmaps :
      simplicialJoinBifunctor.map
          ((SSet.stdSimplex.opIso ⦋n⦌).inv ×ₘ (SSet.stdSimplex.opIso ⦋n⦌).inv) ≫
        simplicialJoinBifunctor.map
          (SSet.opFunctor.map (lift (SSet.yonedaEquiv.symm (SSet.opObjEquiv u))
              (SSet.yonedaEquiv.symm (SSet.opObjEquiv l))) ×ₘ
            SSet.opFunctor.map (SSet.yonedaEquiv.symm (SSet.opObjEquiv k))) =
      simplicialJoinBifunctor.map
          (lift (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm l) ×ₘ
            SSet.yonedaEquiv.symm k) ≫
        simplicialJoinBifunctor.map
          ((Functor.Monoidal.μIso SSet.opFunctor T L).hom ×ₘ 𝟙 K.op) := by
    rw [← simplicialJoinBifunctor.map_comp, ← simplicialJoinBifunctor.map_comp]
    congr 1
  have hpair : ((Δ[1] : SSet.{u}) ◁ (SSet.stdSimplex.opIso ⦋n⦌).hom).app (op ⦋n⦌)
      (t, (SSet.stdSimplex.opIso ⦋n⦌).inv.app (op ⦋n⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) =
      (t, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) := by
    refine Prod.ext rfl ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.stdSimplex.opIso ⦋n⦌).inv_hom_id (op ⦋n⦌)) _
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hpair, hmaps]

/-- The second compatibility triangle: `bridgeCylinderToTarget` intertwines `joinRightMappingToCommon`
with the left mapping space cylinder inclusion of the bridge `D`. -/
theorem joinRightMappingIsoBridgeLeftMapping_comp_cylinder_comp_target :
    (joinRightMappingIsoBridgeLeftMapping p q).hom ≫
        leftMappingSpaceToCylinderFiber
          (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) ≫
        bridgeCylinderToTarget p q =
      joinRightMappingToCommon p q := by
  let T := joinRightMapping p q
  let x := joinMappingBridgeLeftVertex p q
  let y := joinMappingBridgeRightVertex p q
  let x' := joinMappingBridgeLeftVertex (SSet.opFunctor.map q) (SSet.opFunctor.map p)
  let y' := joinMappingBridgeRightVertex (SSet.opFunctor.map q) (SSet.opFunctor.map p)
  apply (joinMappingComparisonTargetHomEquiv p q T).injective
  apply (cylinderTestsOpposite p q T).injective
  apply Subtype.ext
  rw [cylinderTestsOpposite_apply, cylinderTestsOpposite_apply,
    ← Category.assoc (joinRightMappingIsoBridgeLeftMapping p q).hom,
    bridgeCylinderToTarget_homEquiv, bridgeCylinderMap_op]
  -- Simplify the left-hand cylinder map using `opposite_actual_mappingComparison`
  have hleft_op :
      SSet.opFunctor.map ((joinRightMappingIsoBridgeLeftMapping p q).hom ≫
        leftMappingSpaceToCylinderFiber x y) ≫
        (cylinderMappingFiberOpIso x y).hom ≫
        cylinderMappingFiberMap (joinMappingBridgeOpIso p q).hom _ _ ≫
        eqToHom (by rw [joinMappingBridgeOpIso_hom_leftVertex, joinMappingBridgeOpIso_hom_rightVertex]) =
      (joinRightMappingOpIsoJoinLeftMappingOp p q).hom ≫
        (joinLeftMappingIsoBridgeRightMapping (SSet.opFunctor.map q) (SSet.opFunctor.map p)).hom ≫
        rightMappingSpaceCylinderInclusion x' y' := by
    rw [Functor.map_comp, Category.assoc]
    rw [← Category.assoc (SSet.opFunctor.map (leftMappingSpaceToCylinderFiber x y)),
      leftMappingSpaceToCylinderFiber_op x y]
    have hop_iso : SSet.opFunctor.map (joinRightMappingIsoBridgeLeftMapping p q).hom ≫
        (leftMappingSpaceOpIso x y).hom ≫ (rightMappingSpaceIso _ _).inv =
        (joinRightMappingOpIsoBridgeOpRightMapping p q).hom := by
      have h1 : SSet.opFunctor.map (leftMappingSpaceIsoOpRightMappingSpace x y).inv ≫
          (leftMappingSpaceOpIso x y).hom ≫ (rightMappingSpaceIso _ _).inv =
          SSet.opFunctorCompOpFunctorIso.hom.app
            (rightMappingSpace (C := (joinMappingBridge p q).op)
              (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)) := by
        apply (cancel_epi (SSet.opFunctor.map (leftMappingSpaceIsoOpRightMappingSpace x y).hom)).1
        rw [← Functor.map_comp_assoc, Iso.hom_inv_id, SSet.opFunctor.map_id, Category.id_comp]
        unfold leftMappingSpaceIsoOpRightMappingSpace
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
        change _ = SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app (leftMappingSpace x y)) ≫
          SSet.opFunctor.map (SSet.opFunctor.map ((leftMappingSpaceOpIso x y).hom ≫
            (rightMappingSpaceIso _ _).inv)) ≫
          SSet.opFunctorCompOpFunctorIso.hom.app _
        rw [opFunctorCompOpFunctorIso_hom_nat]
        have htri : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app (leftMappingSpace x y)) ≫
            SSet.opFunctorCompOpFunctorIso.hom.app (leftMappingSpace x y).op = 𝟙 _ := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
        rw [reassoc_of% htri]
      unfold joinRightMappingIsoBridgeLeftMapping
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
      rw [h1]
      change SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app (joinRightMapping p q)) ≫
        SSet.opFunctor.map (SSet.opFunctor.map (joinRightMappingOpIsoBridgeOpRightMapping p q).hom) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app _ = _
      rw [opFunctorCompOpFunctorIso_hom_nat]
      have htri : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app (joinRightMapping p q)) ≫
          SSet.opFunctorCompOpFunctorIso.hom.app (joinRightMapping p q).op = 𝟙 _ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
      rw [reassoc_of% htri]
    rw [← Category.assoc ((leftMappingSpaceOpIso x y).hom),
      ← Category.assoc (SSet.opFunctor.map _),
      ← Category.assoc (SSet.opFunctor.map _), hop_iso]
    unfold joinRightMappingOpIsoBridgeOpRightMapping
    simp only [Iso.trans_hom, Category.assoc]
    apply congrArg ((joinRightMappingOpIsoJoinLeftMappingOp p q).hom ≫ ·)
    apply congrArg ((joinLeftMappingIsoBridgeRightMapping (SSet.opFunctor.map q)
      (SSet.opFunctor.map p)).hom ≫ ·)
    have heq : rightMappingSpaceMap (joinMappingBridgeOpIso p q).inv x' y' ≫
        eqToHom (by rw [joinMappingBridgeOpIso_inv_leftVertex, joinMappingBridgeOpIso_inv_rightVertex]) ≫
        rightMappingSpaceMap (joinMappingBridgeOpIso p q).hom
          (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) ≫
        rightMappingSpaceCylinderInclusion
          ((joinMappingBridgeOpIso p q).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm y))
          ((joinMappingBridgeOpIso p q).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) ≫
        eqToHom (by rw [joinMappingBridgeOpIso_hom_leftVertex, joinMappingBridgeOpIso_hom_rightVertex]) =
        rightMappingSpaceCylinderInclusion x' y' := by
      have h1 : eqToHom (by
            dsimp only [x', y', x, y]
            rw [joinMappingBridgeOpIso_inv_leftVertex, joinMappingBridgeOpIso_inv_rightVertex]) ≫
          rightMappingSpaceMap (joinMappingBridgeOpIso p q).hom
            (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) =
          rightMappingSpaceMap (joinMappingBridgeOpIso p q).hom
            ((joinMappingBridgeOpIso p q).inv.app (op ⦋0⦌) x')
            ((joinMappingBridgeOpIso p q).inv.app (op ⦋0⦌) y') ≫
          eqToHom (by
            dsimp only [x', y', x, y]
            rw [joinMappingBridgeOpIso_inv_leftVertex, joinMappingBridgeOpIso_inv_rightVertex]) :=
        rightMappingSpaceMap_eqToHom (joinMappingBridgeOpIso p q).hom
          (joinMappingBridgeOpIso_inv_leftVertex p q)
          (joinMappingBridgeOpIso_inv_rightVertex p q)
      rw [← Category.assoc (eqToHom _), h1, Category.assoc,
        ← Category.assoc (rightMappingSpaceMap (joinMappingBridgeOpIso p q).inv x' y'),
        ← rightMappingSpaceMap_comp, rightMappingSpaceMap_congr (joinMappingBridgeOpIso p q).inv_hom_id,
        rightMappingSpaceMap_id, Category.id_comp]
      have hcyl_eq : ∀ {X : SSet.{u}} {a a' b b' : X _⦋0⦌} (ha : a = a') (hb : b = b'),
          (eqToHom (by rw [ha, hb]) : rightMappingSpace a b ⟶ rightMappingSpace a' b') ≫
            rightMappingSpaceCylinderInclusion a' b' =
          rightMappingSpaceCylinderInclusion a b ≫
            (eqToHom (by rw [ha, hb]) : cylinderMappingFiber a b ⟶ cylinderMappingFiber a' b') := by
        intro X a a' b b' ha hb; subst ha; subst hb; simp
      rw [← Category.assoc (eqToHom _), eqToHom_trans, ← Category.assoc (eqToHom _),
        hcyl_eq (joinMappingBridgeOpIso_hom_leftVertex p q).symm
          (joinMappingBridgeOpIso_hom_rightVertex p q).symm,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hcyl_nat := rightMappingSpaceCylinderInclusion_naturality
      (joinMappingBridgeOpIso p q).hom (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)
    dsimp only [rightMappingSpaceIsoOfIso, Iso.symm_hom]
    simp only [Category.assoc]
    rw [← Category.assoc (rightMappingSpaceCylinderInclusion _ _), hcyl_nat, Category.assoc]
    exact heq
  rw [hleft_op, ← bridgeCylinderToTarget_homEquiv, Category.assoc, Category.assoc,
    joinLeftMappingIsoBridgeRightMapping_comp_cylinder_comp_target]
  -- Now compare the RHS with `(joinRightMappingOpIsoJoinLeftMappingOp p q).hom ≫ joinLeftMappingComparison q^op p^op`!
  have hRHS : (joinMappingComparisonTargetHomEquiv (SSet.opFunctor.map q) (SSet.opFunctor.map p) T.op
      ((joinRightMappingOpIsoJoinLeftMappingOp p q).hom ≫
        joinLeftMappingComparison (SSet.opFunctor.map q) (SSet.opFunctor.map p))).val =
      (reversedTestShape K L T).hom ≫
        SSet.opFunctor.map (joinMappingComparisonTargetHomEquiv p q T
          (joinRightMappingToCommon p q)).val := by
    rw [joinLeftMappingComparison_homEquiv]
    -- Use `joinRightMappingToCommon_homEquiv` directly!
    have hr := joinRightMappingToCommon_homEquiv p q T (𝟙 T)
    rw [Category.id_comp] at hr
    rw [hr, Functor.map_comp, ← Category.assoc]
    rw [reversedTestShape_joinRightMappingCylinder K L T, Category.assoc]
    congr 1
    -- Identify the join extension of `(joinRightMappingOpIsoJoinLeftMappingOp p q).hom`!
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    change SSet.opFunctor.map _ = SSet.opFunctor.map _
    apply (cancel_epi (reverseProbeJoin L.op K.op T.op).hom).1
    rw [← leftProbeOpposite_apply]
    simp only [joinLeftMappingHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    have hp_op : SSet.opFunctorCompOpFunctorIso.hom.app K ≫ p ≫
        SSet.opFunctorCompOpFunctorIso.inv.app C = SSet.opFunctor.map (SSet.opFunctor.map p) := by
      rw [← Category.assoc, ← opFunctorCompOpFunctorIso_hom_nat p, Category.assoc,
        Iso.hom_inv_id_app]
      exact Category.comp_id _
    have hq_op : SSet.opFunctorCompOpFunctorIso.hom.app L ≫ q ≫
        SSet.opFunctorCompOpFunctorIso.inv.app C = SSet.opFunctor.map (SSet.opFunctor.map q) := by
      rw [← Category.assoc, ← opFunctorCompOpFunctorIso_hom_nat q, Category.assoc,
        Iso.hom_inv_id_app]
      exact Category.comp_id _
    have hprobe : probeOppositeEquiv T.op _ (joinRightMappingOpIsoJoinLeftMappingOp p q).hom =
        (SSet.opFunctorCompOpFunctorIso.app T).hom ≫
          joinRightMappingChange p q
            (SSet.opFunctorCompOpFunctorIso.hom.app K)
            (SSet.opFunctorCompOpFunctorIso.hom.app L)
            (SSet.opFunctorCompOpFunctorIso.inv.app C) hp_op hq_op := by
      unfold joinRightMappingOpIsoJoinLeftMappingOp
      simp only [Functor.mapIso_hom]
      exact (congrArg (probeOppositeEquiv T.op _) (Category.id_comp _).symm).trans
        ((probeOppositeEquiv_comp (𝟙 T.op) _).trans rfl)
    rw [hprobe]
    have hbraid : ∀ {A B D : SSet.{u}} (u : A ⟶ D) (v : B ⟶ D) {U : SSet.{u}}
        (w : U ⟶ joinRightMapping u v),
        (joinRightMappingHomEquiv u v U w).val =
          (rightProbeJoin A B U).hom ≫ (joinRightMappingHomEquiv_native u v U w).val := by
      intro A B D u v U w
      change ((rightProbeJoin A B U).hom ≫ (joinRightMappingHomEquiv_native u v U w).val) ≫
        𝟙 D = _
      exact Category.comp_id _
    have hcp := joinRightMappingChange_probe p q
      (SSet.opFunctorCompOpFunctorIso.hom.app K)
      (SSet.opFunctorCompOpFunctorIso.hom.app L)
      (SSet.opFunctorCompOpFunctorIso.inv.app C) hp_op hq_op
      (SSet.opFunctorCompOpFunctorIso.app T).hom
    rw [hbraid, hbraid] at hcp
    have heq_native : (joinRightMappingHomEquiv_native
        (SSet.opFunctor.map (SSet.opFunctor.map p))
        (SSet.opFunctor.map (SSet.opFunctor.map q)) T.op.op
        ((SSet.opFunctorCompOpFunctorIso.app T).hom ≫
          joinRightMappingChange p q
            (SSet.opFunctorCompOpFunctorIso.hom.app K)
            (SSet.opFunctorCompOpFunctorIso.hom.app L)
            (SSet.opFunctorCompOpFunctorIso.inv.app C) hp_op hq_op)).val =
        (rightProbeJoin _ _ T.op.op).inv ≫
          simplicialJoinBifunctor.map
            (SSet.opFunctorCompOpFunctorIso.hom.app K ×ₘ
              (SSet.opFunctorCompOpFunctorIso.hom.app T ⊗ₘ
                SSet.opFunctorCompOpFunctorIso.hom.app L)) ≫
          (joinRightMappingHomEquiv p q T (𝟙 T)).val ≫
          SSet.opFunctorCompOpFunctorIso.inv.app C := by
      apply (cancel_epi (rightProbeJoin _ _ T.op.op).hom).1
      dsimp only [Functor.comp_obj] at hcp ⊢
      have hnatT := joinRightMappingHomEquiv_naturality p q
        (SSet.opFunctorCompOpFunctorIso.app T).hom (𝟙 T)
      dsimp only [Functor.comp_obj, Functor.id_obj] at hnatT
      rw [Category.comp_id] at hnatT
      rw [Iso.hom_inv_id_assoc, hcp, ← hbraid, hnatT]
      simp only [Category.assoc]
      rw [← Functor.map_comp_assoc]
      congr 2
    rw [heq_native]
    simp only [Functor.map_comp, Category.assoc]
    have hC : SSet.opFunctor.map (SSet.opFunctor.map (joinRightMappingHomEquiv p q T (𝟙 T)).val) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app C =
        SSet.opFunctorCompOpFunctorIso.hom.app (simplicialJoin K (T ⊗ L)) ≫
        (joinRightMappingHomEquiv p q T (𝟙 T)).val :=
      opFunctorCompOpFunctorIso_hom_nat _
    have hC' : SSet.opFunctor.map (SSet.opFunctor.map (joinRightMappingHomEquiv p q T (𝟙 T)).val) =
        SSet.opFunctorCompOpFunctorIso.hom.app (simplicialJoin K (T ⊗ L)) ≫
        (joinRightMappingHomEquiv p q T (𝟙 T)).val ≫
        SSet.opFunctorCompOpFunctorIso.inv.app C := by
      apply (cancel_mono (SSet.opFunctorCompOpFunctorIso.hom.app C)).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
      dsimp only [Functor.id_obj]
      rw [Category.comp_id, hC]
    rw [hC']
    have hcancel : (reverseProbeJoin L.op K.op T.op).hom ≫
        SSet.opFunctor.map (simplicialJoinBifunctor.map
          ((Functor.Monoidal.μIso SSet.opFunctor T L).hom ×ₘ 𝟙 K.op)) ≫
        SSet.opFunctor.map (joinOpIso K (T ⊗ L)).inv ≫
        SSet.opFunctorCompOpFunctorIso.hom.app (simplicialJoin K (T ⊗ L)) =
        (rightProbeJoin K.op.op L.op.op T.op.op).inv ≫
        simplicialJoinBifunctor.map
          (SSet.opFunctorCompOpFunctorIso.hom.app K ×ₘ
            (SSet.opFunctorCompOpFunctorIso.hom.app T ⊗ₘ
              SSet.opFunctorCompOpFunctorIso.hom.app L)) := by
      have hdouble : (joinOpIso (T ⊗ L).op K.op).inv ≫
          SSet.opFunctor.map (joinOpIso K (T ⊗ L)).inv ≫
          SSet.opFunctorCompOpFunctorIso.hom.app (simplicialJoin K (T ⊗ L)) =
          simplicialJoinBifunctor.map
            (SSet.opFunctorCompOpFunctorIso.hom.app K ×ₘ
              SSet.opFunctorCompOpFunctorIso.hom.app (T ⊗ L)) := by
        apply (cancel_epi (joinOpIso (T ⊗ L).op K.op).hom).1
        apply (cancel_epi (SSet.opFunctor.map (joinOpIso K (T ⊗ L)).hom)).1
        rw [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc, joinOpIso_invol K (T ⊗ L),
          Category.assoc, ← Functor.map_comp]
        have hid : (SSet.opFunctorCompOpFunctorIso.inv.app K ×ₘ
            SSet.opFunctorCompOpFunctorIso.inv.app (T ⊗ L)) ≫
            (SSet.opFunctorCompOpFunctorIso.hom.app K ×ₘ
              SSet.opFunctorCompOpFunctorIso.hom.app (T ⊗ L)) = 𝟙 _ := by
          apply Prod.hom_ext <;> exact SSet.opFunctorCompOpFunctorIso.inv_hom_id_app _
        rw [hid]
        change _ = _ ≫ simplicialJoinBifunctor.map (𝟙 (K, T ⊗ L))
        rw [simplicialJoinBifunctor.map_id, Category.comp_id]
      have hnat_inv : (joinOppositeIso (T.op ⊗ L.op) K.op).inv ≫
          SSet.opFunctor.map (simplicialJoinBifunctor.map
            ((Functor.Monoidal.μIso SSet.opFunctor T L).hom ×ₘ 𝟙 K.op)) =
          simplicialJoinBifunctor.map
            (SSet.opFunctor.map (𝟙 K.op) ×ₘ
              SSet.opFunctor.map (Functor.Monoidal.μIso SSet.opFunctor T L).hom) ≫
          (joinOpIso (T ⊗ L).op K.op).inv := by
        apply (cancel_epi (joinOppositeIso (T.op ⊗ L.op) K.op).hom).1
        apply (cancel_mono (joinOpIso (T ⊗ L).op K.op).hom).1
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
        exact joinOpIso_naturality _ _
      rw [reverseProbeJoin_hom, Category.assoc, reassoc_of% hnat_inv, hdouble,
        ← Functor.map_comp, ← Functor.map_comp]
      change _ = simplicialJoinBifunctor.map (𝟙 K.op.op ×ₘ (β_ T.op.op L.op.op).inv) ≫ _
      rw [← Functor.map_comp]
      congr 1
    rw [reassoc_of% hcancel]
    rfl
  exact hRHS

end BridgeCylinder

section GeneralReduction

open KanHomotopyCategory

variable {D : SSet.{u}} [D.Quasicategory]

/-- The cylinder zigzag isomorphism `Hom^R_D(x, y) ≅ Hom^L_D(x, y)` in `KanHomotopyCategory`,
using the Book right mapping space `rightMappingSpace x y`. -/
def rightLeftMappingIsoBook (x y : D _⦋0⦌) :
    (⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩ : KanHomotopyCategory.{u}) ≅
      ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩ := by
  let R : KanHomotopyCategory.{u} := ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩
  let L : KanHomotopyCategory.{u} := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩
  let H : KanHomotopyCategory.{u} := ⟨cylinderMappingFiber x y, cylinderMappingFiber_kanComplex x y⟩
  have hRL := hasSimplicialHomotopyInverse_mappingSpaceCylinderInclusions x y
  have : IsIso (classOf (X := R) (Y := H) (rightMappingSpaceCylinderInclusion x y)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hRL.1
  have : IsIso (classOf (X := L) (Y := H) (leftMappingSpaceToCylinderFiber x y)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hRL.2
  exact asIso (classOf (X := R) (Y := H) (rightMappingSpaceCylinderInclusion x y)) ≪≫
    (asIso (classOf (X := L) (Y := H) (leftMappingSpaceToCylinderFiber x y))).symm

theorem rightLeftMappingIsoBook_hom (x y : D _⦋0⦌)
    [IsIso (classOf (X := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩)
      (Y := ⟨cylinderMappingFiber x y, cylinderMappingFiber_kanComplex x y⟩)
      (leftMappingSpaceToCylinderFiber x y))] :
    (rightLeftMappingIsoBook x y).hom =
      classOf (X := ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩)
        (Y := ⟨cylinderMappingFiber x y, cylinderMappingFiber_kanComplex x y⟩)
        (rightMappingSpaceCylinderInclusion x y) ≫
      inv (classOf (X := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩)
        (Y := ⟨cylinderMappingFiber x y, cylinderMappingFiber_kanComplex x y⟩)
        (leftMappingSpaceToCylinderFiber x y)) := by
  dsimp only [rightLeftMappingIsoBook, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]

/-- The canonical isomorphism `(leftMappingSpace x y).op ≅ rightMappingSpace (op y) (op x)`
for any simplicial set `D`. -/
@[expose]
def leftMappingSpaceOpRightIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    (leftMappingSpace x y).op ≅
      rightMappingSpace (C := X.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) :=
  leftMappingSpaceOpIso x y ≪≫ (rightMappingSpaceIso _ _).symm

/-- Arrow 3 for an arbitrary simplicial set `D`:
`Sd(Hom^L_D(x, y)) ⟶ Hom_{C[D]}(x, y)`. -/
@[expose]
def rightToLeftArrow3 {X : SSet.{u}} (x y : X _⦋0⦌) :
    SSet.sd.{u}.obj (leftMappingSpace x y) ⟶
      RightMappingComparison.realizedHom coherentRealization.{u} coherentRealizationObjectsIso.{u} x y :=
  sdOpNatIso.{u}.hom.app (leftMappingSpace x y) ≫
    sdToRightMappingRealization.{u}.app (leftMappingSpace x y).op ≫
    rightMappingRealization.{u}.map (leftMappingSpaceOpRightIso x y).hom ≫
    rightMappingComparison (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) ≫
    (coherentRealizationOpHomIso x y).hom

/-- The general four-arrow isomorphism `Hom^R_D(x, y) ≅ Hom^L_D(x, y)` in `KanHomotopyCategory`
for any quasicategory `D` and vertices `x y : D _⦋0⦌`. -/
def rightToLeftFourArrowIso (x y : D _⦋0⦌) :
    (⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩ : KanHomotopyCategory.{u}) ≅
      ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩ := by
  let R : KanHomotopyCategory.{u} := ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩
  let L : KanHomotopyCategory.{u} := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩
  have : D.op.Quasicategory := quasicategory_op
  have : IsIso (toKanHomotopyCategory.map
      (coherentRightMappingProjection.{u}.app (rightMappingSpace x y))) :=
    isIso_map_coherentRightMappingProjection _
  have : IsIso (toKanHomotopyCategory.map (rightMappingComparison x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (forall_simplicialGeometricWeakEquivalences_rightMappingComparison D x y)
  have : IsIso (toKanHomotopyCategory.map (rightToLeftArrow3 x y)) := by
    dsimp only [rightToLeftArrow3]
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    have : IsIso (toKanHomotopyCategory.map
        (sdToRightMappingRealization.{u}.app (leftMappingSpace x y).op)) :=
      isIso_toKanHomotopyCategory_map_sdToRightMappingRealization (leftMappingSpace x y).op
    have : IsIso (toKanHomotopyCategory.map
        (rightMappingComparison (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x))) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (forall_simplicialGeometricWeakEquivalences_rightMappingComparison D.op _ _)
    infer_instance
  have : IsIso (toKanHomotopyCategory.map (sdLastVertex.{u}.app (leftMappingSpace x y))) :=
    isIso_toKanHomotopyCategory_map_sdLastVertex _
  exact kanObjUnitIso R ≪≫
    (asIso (toKanHomotopyCategory.map
      (coherentRightMappingProjection.{u}.app (rightMappingSpace x y)))).symm ≪≫
    asIso (toKanHomotopyCategory.map (rightMappingComparison x y)) ≪≫
    (asIso (toKanHomotopyCategory.map (rightToLeftArrow3 x y))).symm ≪≫
    asIso (toKanHomotopyCategory.map (sdLastVertex.{u}.app (leftMappingSpace x y))) ≪≫
    (kanObjUnitIso L).symm

theorem rightToLeftFourArrowIso_hom (x y : D _⦋0⦌)
    [IsIso (toKanHomotopyCategory.map
      (coherentRightMappingProjection.{u}.app (rightMappingSpace x y)))]
    [IsIso (toKanHomotopyCategory.map (rightToLeftArrow3 x y))] :
    (rightToLeftFourArrowIso x y).hom =
      (kanObjUnitIso ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩).hom ≫
        inv (toKanHomotopyCategory.map
          (coherentRightMappingProjection.{u}.app (rightMappingSpace x y))) ≫
        toKanHomotopyCategory.map (rightMappingComparison x y) ≫
        inv (toKanHomotopyCategory.map (rightToLeftArrow3 x y)) ≫
        toKanHomotopyCategory.map (sdLastVertex.{u}.app (leftMappingSpace x y)) ≫
        (kanObjUnitIso ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩).inv := by
  dsimp only [rightToLeftFourArrowIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]

/-- Comparing `joinMappingFourArrowIso p q` with `joinMappingHomotopyIso p q` reduces to
comparing `rightToLeftFourArrowIso` with `rightLeftMappingIsoBook` on the bridge `D`. -/
theorem joinMappingFourArrowIso_eq_joinMappingHomotopyIso_of_rightToLeft
    {K L C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (q : L ⟶ C)
    (hD : letI : (joinMappingBridge p q).Quasicategory := quasicategory_joinMappingBridge p q
      rightToLeftFourArrowIso (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q) =
        rightLeftMappingIsoBook (joinMappingBridgeLeftVertex p q) (joinMappingBridgeRightVertex p q)) :
    joinMappingFourArrowIso p q = joinMappingHomotopyIso p q := by
  let : (joinMappingBridge p q).Quasicategory := quasicategory_joinMappingBridge p q
  let x := joinMappingBridgeLeftVertex p q
  let y := joinMappingBridgeRightVertex p q
  let R : KanHomotopyCategory.{u} := ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩
  let L : KanHomotopyCategory.{u} := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩
  let H : KanHomotopyCategory.{u} := ⟨cylinderMappingFiber x y, cylinderMappingFiber_kanComplex x y⟩
  let T : KanHomotopyCategory.{u} := kanJoinMappingTarget p q
  let iM : kanJoinLeftMapping p q ≅ R :=
    let : IsIso (classOf (X := kanJoinLeftMapping p q) (Y := R)
        (joinLeftMappingIsoBridgeRightMapping p q).hom) :=
      isIso_kanHomotopyClass_of_isIso _
    asIso (classOf (X := kanJoinLeftMapping p q) (Y := R)
      (joinLeftMappingIsoBridgeRightMapping p q).hom)
  let iN : kanJoinRightMapping p q ≅ L :=
    let : IsIso (classOf (X := kanJoinRightMapping p q) (Y := L)
        (joinRightMappingIsoBridgeLeftMapping p q).hom) :=
      isIso_kanHomotopyClass_of_isIso _
    asIso (classOf (X := kanJoinRightMapping p q) (Y := L)
      (joinRightMappingIsoBridgeLeftMapping p q).hom)
  -- Step 1: `joinMappingFourArrowIso p q = iM ≪≫ rightToLeftFourArrowIso x y ≪≫ iN.symm`
  have hfour : (joinMappingFourArrowIso p q).hom =
      (iM ≪≫ rightToLeftFourArrowIso x y ≪≫ iN.symm).hom := by
    have hop_eq : SSet.opFunctor.map (joinRightMappingIsoBridgeLeftMapping p q).hom ≫
        (leftMappingSpaceOpRightIso x y).hom =
        (joinRightMappingOpIsoBridgeOpRightMapping p q).hom := by
      apply (cancel_epi (SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app _).hom)).1
      unfold joinRightMappingIsoBridgeLeftMapping leftMappingSpaceOpRightIso
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
      have h1 : SSet.opFunctor.map (leftMappingSpaceIsoOpRightMappingSpace x y).inv ≫
          (leftMappingSpaceOpIso x y).hom ≫ (rightMappingSpaceIso _ _).inv =
          (SSet.opFunctorCompOpFunctorIso.app _).hom := by
        apply (cancel_epi (SSet.opFunctor.map (leftMappingSpaceIsoOpRightMappingSpace x y).hom)).1
        rw [← Functor.map_comp_assoc, Iso.hom_inv_id, SSet.opFunctor.map_id, Category.id_comp]
        unfold leftMappingSpaceIsoOpRightMappingSpace
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
        change _ = SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app (leftMappingSpace x y)) ≫
          SSet.opFunctor.map (SSet.opFunctor.map ((leftMappingSpaceOpIso x y).hom ≫
            (rightMappingSpaceIso _ _).inv)) ≫
          SSet.opFunctorCompOpFunctorIso.hom.app _
        rw [opFunctorCompOpFunctorIso_hom_nat]
        have htri : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app (leftMappingSpace x y)) ≫
            SSet.opFunctorCompOpFunctorIso.hom.app (leftMappingSpace x y).op = 𝟙 _ := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
        rw [reassoc_of% htri]
      rw [h1]
      change SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.hom.app (joinRightMapping p q)) ≫
        SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app (joinRightMapping p q)) ≫
        SSet.opFunctor.map (SSet.opFunctor.map (joinRightMappingOpIsoBridgeOpRightMapping p q).hom) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app _ = _
      rw [opFunctorCompOpFunctorIso_hom_nat (joinRightMappingOpIsoBridgeOpRightMapping p q).hom]
      have htri : SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app (joinRightMapping p q)) ≫
          SSet.opFunctorCompOpFunctorIso.hom.app (joinRightMapping p q).op = 𝟙 _ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
      rw [← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.hom.app (joinRightMapping p q).op),
        htri, Category.id_comp]
      rfl
    have ha3 : joinMappingChainArrow3 p q =
        SSet.sd.{u}.map (joinRightMappingIsoBridgeLeftMapping p q).hom ≫ rightToLeftArrow3 x y := by
      dsimp only [joinMappingChainArrow3, joinMappingChainRightOpArrow3, rightToLeftArrow3]
      rw [← Category.assoc (SSet.sd.{u}.map _),
        sdOpNatIso.{u}.hom.naturality (joinRightMappingIsoBridgeLeftMapping p q).hom,
        Category.assoc]
      dsimp only [Functor.comp_map]
      rw [← Category.assoc (SSet.sd.{u}.map _),
        sdToRightMappingRealization.{u}.naturality _,
        Category.assoc, ← hop_eq, Functor.map_comp, Category.assoc]
    -- Push `iM` and `iN` through `kanObjUnitIso` and the four arrows!
    have : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow1 p q)) :=
      isIso_map_coherentRightMappingProjection _
    have : IsIso (toKanHomotopyCategory.map (joinMappingChainArrow3 p q)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (joinMappingChainArrow3_geometricWeakEquivalence p q)
    have : IsIso (toKanHomotopyCategory.map
        (coherentRightMappingProjection.{u}.app (rightMappingSpace x y))) :=
      isIso_map_coherentRightMappingProjection _
    have : IsIso (toKanHomotopyCategory.map (rightToLeftArrow3 x y)) := by
      have : IsIso (toKanHomotopyCategory.map
          (SSet.sd.{u}.map (joinRightMappingIsoBridgeLeftMapping p q).hom)) := inferInstance
      have h := congrArg toKanHomotopyCategory.map ha3
      rw [Functor.map_comp] at h
      have : IsIso (toKanHomotopyCategory.map
          (SSet.sd.{u}.map (joinRightMappingIsoBridgeLeftMapping p q).hom) ≫
          toKanHomotopyCategory.map (rightToLeftArrow3 x y)) := by rw [← h]; infer_instance
      exact IsIso.of_isIso_comp_left
        (toKanHomotopyCategory.map (SSet.sd.{u}.map (joinRightMappingIsoBridgeLeftMapping p q).hom)) _
    apply (cancel_mono iN.hom).1
    apply (cancel_mono (kanObjUnitIso L).hom).1
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    rw [joinMappingFourArrowIso_hom, rightToLeftFourArrowIso_hom]
    dsimp only [iM, iN, asIso_hom]
    simp only [Category.assoc]
    rw [kanObjUnitIso_naturality (X := kanJoinRightMapping p q) (Y := L),
      Iso.inv_hom_id_assoc,
      reassoc_of% (kanObjUnitIso_naturality (X := kanJoinLeftMapping p q) (Y := R))]
    dsimp only [L]
    rw [Iso.inv_hom_id, Category.comp_id]
    congr 1
    -- Cancel `e1` and `e3` via naturality of `coherentRightMappingProjection` and `sdLastVertex`
    have h1 : toKanHomotopyCategory.map (joinLeftMappingIsoBridgeRightMapping p q).hom ≫
        inv (toKanHomotopyCategory.map (coherentRightMappingProjection.{u}.app (rightMappingSpace x y))) =
        inv (toKanHomotopyCategory.map (joinMappingChainArrow1 p q)) ≫
        toKanHomotopyCategory.map (rightMappingRealization.{u}.map
          (joinLeftMappingIsoBridgeRightMapping p q).hom) := by
      apply (cancel_epi (toKanHomotopyCategory.map (joinMappingChainArrow1 p q))).1
      apply (cancel_mono (toKanHomotopyCategory.map
        (coherentRightMappingProjection.{u}.app (rightMappingSpace x y)))).1
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id_assoc,
        ← Functor.map_comp]
      exact congrArg toKanHomotopyCategory.map
        (coherentRightMappingProjection.{u}.naturality
          (joinLeftMappingIsoBridgeRightMapping p q).hom).symm
    have h3 : inv (toKanHomotopyCategory.map (joinMappingChainArrow3 p q)) ≫
        toKanHomotopyCategory.map (SSet.sd.{u}.map (joinRightMappingIsoBridgeLeftMapping p q).hom) =
        inv (toKanHomotopyCategory.map (rightToLeftArrow3 x y)) := by
      apply (cancel_epi (toKanHomotopyCategory.map (joinMappingChainArrow3 p q))).1
      apply (cancel_mono (toKanHomotopyCategory.map (rightToLeftArrow3 x y))).1
      simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id, Category.comp_id,
        ← Functor.map_comp, ha3]
    have h4 : toKanHomotopyCategory.map (joinMappingChainArrow4 p q) ≫
        toKanHomotopyCategory.map (joinRightMappingIsoBridgeLeftMapping p q).hom =
        toKanHomotopyCategory.map (SSet.sd.{u}.map (joinRightMappingIsoBridgeLeftMapping p q).hom) ≫
        toKanHomotopyCategory.map (sdLastVertex.{u}.app (leftMappingSpace x y)) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg toKanHomotopyCategory.map
        (sdLastVertex.{u}.naturality (joinRightMappingIsoBridgeLeftMapping p q).hom).symm
    rw [h4, ← Category.assoc (inv (toKanHomotopyCategory.map (joinMappingChainArrow3 p q))), h3,
      reassoc_of% h1, ← Functor.map_comp_assoc]
    rfl
  -- Step 2: `joinMappingHomotopyIso p q = iM ≪≫ rightLeftMappingIsoBook x y ≪≫ iN.symm`
  have hhom : (joinMappingHomotopyIso p q).hom =
      (iM ≪≫ rightLeftMappingIsoBook x y ≪≫ iN.symm).hom := by
    apply (cancel_mono (joinRightIso p q).hom).1
    dsimp only [joinMappingHomotopyIso, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hL : (joinLeftIso p q).hom =
        iM.hom ≫ classOf (X := R) (Y := H) (rightMappingSpaceCylinderInclusion x y) ≫
          classOf (X := H) (Y := T) (bridgeCylinderToTarget p q) := by
      change classOf (X := kanJoinLeftMapping p q) (Y := T) (joinLeftMappingComparison p q) = _
      dsimp only [iM, asIso_hom]
      rw [← classOf_comp (Y := H), ← classOf_comp (Y := R),
        joinLeftMappingIsoBridgeRightMapping_comp_cylinder_comp_target p q]
    have hR : (joinRightIso p q).hom =
        iN.hom ≫ classOf (X := L) (Y := H) (leftMappingSpaceToCylinderFiber x y) ≫
          classOf (X := H) (Y := T) (bridgeCylinderToTarget p q) := by
      change classOf (X := kanJoinRightMapping p q) (Y := T) (joinRightMappingToCommon p q) = _
      dsimp only [iN, asIso_hom]
      rw [← classOf_comp (Y := H), ← classOf_comp (Y := L),
        joinRightMappingIsoBridgeLeftMapping_comp_cylinder_comp_target p q]
    rw [hL, hR]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    dsimp only [rightLeftMappingIsoBook, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
    rw [Category.assoc, IsIso.inv_hom_id_assoc]
  apply Iso.ext
  rw [hfour, hhom, hD]

end GeneralReduction

end

end HigherToposTheory
