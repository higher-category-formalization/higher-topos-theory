module

import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter2.NerveLeftFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.PostnikovTowerLimits
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter7.PostnikovTowerExtension
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic

/-!
# Examples for HTT Lemma 7.2.1.11 (`PostnikovTowerExtension`) and HTT Remark 5.5.6.25

1. **Non-constant Postnikov tower witness**: let `B2 = N(B(Sym(Bool)))` be the classifying Kan
   complex of `ℤ/2` (`Equiv.Perm Bool`) and let `XPos ⊆ spaces.{0}` be the two-object full
   subcategory spanned by the terminal space `Δ[0]` and `B2`. Then:
   * `Δ[0]` is `(-2)`-truncated (hence `n`-truncated for all `n : ℕ`),
   * `B2` is `1`-truncated (hence `n`-truncated for all `n ≥ 1`),
   * `B2` is **not** `0`-truncated (`π₁(B2) ≅ ℤ/2 ≠ 0`),
   * `τ≤0 XPos = {Δ[0]} ⊊ XPos = τ≤n XPos` (`n ≥ 1`), and every `τ≤n XPos ⊆ XPos` is reflective.
   Hence HTT Lemma 7.2.1.11 (`trivialKanFibrations_postnikovEvalTop`,
   `isCategoricalEquivalence_postnikovEvalTop`, `exists_postnikovTower_of_vertex`) applies to
   `XPos`, and **every** Postnikov tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ XPos` with `F(∞) = B2` is strictly
   non-constant: `F(∞) = B2`, `F(n) = B2` for all `n ≥ 1`, and `F(0) = Δ[0] ≠ B2`.

2. **Moving limit witness (HTT Remark 5.5.6.25)**: every object of `XPos` is `1`-truncated, so
   every Postnikov tower in `XPos` is a limit diagram
   (`isLimitDiagram_towerConeChart_of_isPostnikovTower_of_isTruncatedObject`). This applies to
   the non-constant tower of item 1: its limit `F(∞) = B2` differs from its stage `F(0) = Δ[0]`.

3. **Negative control (necessity of the reflection hypothesis)**: in the one-object full
   subcategory `XNeg ⊆ spaces.{0}` spanned by `B2` alone (without `Δ[0]`), `B2` is still not
   `0`-truncated (`rightMappingSpace B2 B2 ≃ Map(B2, B2)` retracts onto `B2`), so
   `τ≤0 XNeg = ∅`, `¬ IsReflectiveSubcategory (truncatedObjectProperty 0 XNeg)`, the simplicial
   set of Postnikov towers `postnikovTowers XNeg` is empty, and
   `¬ trivialKanFibrations (postnikovEvalTop XNeg)`.
-/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (kanComplex_standardPoint rightMappingSpace_kanComplex)
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace HigherToposTheory.Examples.PostnikovTowerExtension

private abbrev G : Type 0 := Equiv.Perm Bool
private abbrev BG : Type 0 := SingleObj G
private abbrev B2 : SSet.{0} := nerve BG
private abbrev gSwap : G := Equiv.swap false true

private theorem gSwap_ne_one : gSwap ≠ (1 : G) := by
  intro h
  have h1 := Equiv.congr_fun h false
  change true = false at h1
  exact absurd h1 (by decide)

private def starB2 : B2 _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)

private theorem B2_kanComplex : B2.KanComplex := by
  let F : BG ⥤ Discrete PUnit.{1} := Functor.star BG
  have hCofib : CofiberedInGroupoids F := by
    refine ⟨fun x y u ↦ ⟨x, 𝟙 x, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun {x y} f z ↦ ⟨fun a b hab ↦ ?_, fun p ↦ ?_⟩⟩
    · cases x; cases y; cases z
      let fg : G := f
      let ag : G := a
      let bg : G := b
      have h1 : f ≫ a = f ≫ b := congrArg (fun q ↦ q.1.1) hab
      have hmul : ag * fg = bg * fg := h1
      exact show ag = bg from mul_right_cancel hmul
    · cases x; cases y; cases z
      let fg : G := f
      let pg : G := p.1.1
      let fInv : SingleObj.star G ⟶ SingleObj.star G := show G from fg⁻¹
      refine ⟨fInv ≫ p.1.1, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change (pg * fg⁻¹) * fg = pg
        rw [mul_assoc, inv_mul_cancel, mul_one]
      · exact Subsingleton.elim _ _
  have hLeft : IsLeftFibration (nerveMap F) :=
    (cofiberedInGroupoids_iff_isLeftFibration_nerveMap F).1 hCofib
  have ePt : nerve (Discrete PUnit.{1}) ≅ (Δ[0] : SSet.{0}) :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := SSet.const (ComposableArrows.mk₀ (Discrete.mk PUnit.unit))
      hom_inv_id := by
        apply SSet.hom_ext; intro ⟨⟨k⟩⟩; apply ConcreteCategory.hom_ext; intro x
        apply nerve.ext_of_isThin; funext i; exact Subsingleton.elim _ _
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  have : (nerve (Discrete PUnit.{1})).KanComplex := by
    rw [kanComplex_iff_hornFilling]
    intro n i f
    obtain ⟨g, hg⟩ := (kanComplex_iff_hornFilling (Δ[0] : SSet.{0})).1 inferInstance n i (f ≫ ePt.hom)
    exact ⟨g ≫ ePt.inv, by rw [← Category.assoc, hg, Category.assoc, ePt.hom_inv_id, Category.comp_id]⟩
  have hFib : Fibration (nerveMap F) := fibration_of_isLeftFibration_of_kanComplex (nerveMap F) hLeft
  have hTerm : Fibration (stdSimplex.isTerminalObj₀.from B2) := by
    have hEq : stdSimplex.isTerminalObj₀.from B2 = nerveMap F ≫ ePt.hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEq]
    exact inferInstance
  rw [kanComplex_iff_hornFilling]
  intro n i f
  have hJ : SSet.modelCategoryQuillen.J (horn (n + 1) i).ι := by
    rw [SSet.modelCategoryQuillen.J]
    exact le_iSup (fun m : ℕ ↦ MorphismProperty.ofHoms (fun j : Fin (m + 2) ↦ (horn (m + 1) j).ι))
      n _ (MorphismProperty.ofHoms.mk i)
  have hLift : HasLiftingProperty (horn (n + 1) i).ι (stdSimplex.isTerminalObj₀.from B2) :=
    ((fibration_iff _).1 hTerm) _ hJ
  have sq : CommSq f (horn (n + 1) i).ι (stdSimplex.isTerminalObj₀.from B2)
      (stdSimplex.isTerminalObj₀.from Δ[n + 1]) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨⟨l⟩⟩ := hLift.sq_hasLift sq
  exact ⟨l.l, l.fac_left⟩

private lemma composableArrows_BG_ext {k : ℕ} {x y : B2 _⦋k⦌}
    (h : ∀ (i j : Fin (k + 1)) (hij : i ≤ j),
      x.map (homOfLE hij) = y.map (homOfLE hij)) : x = y := by
  apply CategoryTheory.Functor.ext
  · intro i j f
    have hij : i ≤ j := leOfHom f
    have hf : f = homOfLE hij := Subsingleton.elim _ _
    subst hf
    simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h i j hij
  · intro i
    exact Subsingleton.elim _ _

private theorem range_stdSimplex_map_le_boundary {k m : ℕ} (u : ⦋k⦌ ⟶ ⦋m⦌)
    (hmiss : ∃ r : Fin (m + 1), ∀ a : Fin (k + 1), u.toOrderHom a ≠ r) :
    Subcomplex.range (stdSimplex.map u : (Δ[k] : SSet.{0}) ⟶ Δ[m]) ≤ ∂Δ[m] := by
  rintro ⟨⟨n⟩⟩ x ⟨y, rfl⟩
  rw [SSet.mem_boundary_iff_notMem_range]
  obtain ⟨r, hr⟩ := hmiss
  refine ⟨r, ?_⟩
  rintro ⟨a, ha⟩
  exact hr (stdSimplex.asOrderHom y a) ha

private theorem yonedaEquiv_stdSimplex_map_comp_apply {k m : ℕ} (u : ⦋k⦌ ⟶ ⦋m⦌)
    (f : (Δ[m] : SSet.{0}) ⟶ B2) (a b : Fin (k + 1)) (hab : a ≤ b) :
    (SSet.yonedaEquiv (stdSimplex.map u ≫ f)).map (homOfLE hab) =
      (SSet.yonedaEquiv f).map (homOfLE (u.toOrderHom.monotone hab)) := by
  have h1 : SSet.yonedaEquiv (stdSimplex.map u ≫ f) = B2.map u.op (SSet.yonedaEquiv f) := by
    rw [SSet.yonedaEquiv_comp]
    have hnat := ConcreteCategory.congr_hom (f.naturality u.op) (stdSimplex.objEquiv.symm (𝟙 ⦋m⦌))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    exact hnat
  rw [h1]
  rfl

/-- `B2 = N(B(Sym(Bool)))` is `1`-truncated: every boundary `∂Δ[m] ⟶ B2` for `m ≥ 3` extends to
`Δ[m] ⟶ B2` because the 2-skeleton of `Δ[m]` lies inside `∂Δ[m]`. -/
private theorem isHomotopyTruncated_one_B2 :
    let : B2.KanComplex := B2_kanComplex
    IsHomotopyTruncated 1 B2 := by
  let : B2.KanComplex := B2_kanComplex
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm f
  have hm3 : 3 ≤ m := by omega
  let edgeMap {i j : Fin (m + 1)} (hij : i ≤ j) : (Δ[1] : SSet.{0}) ⟶ ∂Δ[m] :=
    Subcomplex.lift (stdSimplex.map (SimplexCategory.mkOfLe i j hij))
      (range_stdSimplex_map_le_boundary _ (by
        have hcard : ∃ k : Fin (m + 1), k ≠ i ∧ k ≠ j := by
          by_contra h
          push Not at h
          have hle : Fintype.card (Fin (m + 1)) ≤ 2 := by
            have hsub : (Finset.univ : Finset (Fin (m + 1))) ⊆ {i, j} := by
              intro k _
              by_cases h1 : k = i
              · simp [h1]
              · simp [h k h1]
            calc Fintype.card (Fin (m + 1)) = (Finset.univ : Finset (Fin (m + 1))).card := rfl
              _ ≤ ({i, j} : Finset (Fin (m + 1))).card := Finset.card_le_card hsub
              _ ≤ 2 := Finset.card_le_two
          simp only [Fintype.card_fin] at hle
          omega
        obtain ⟨k, hki, hkj⟩ := hcard
        exact ⟨k, fun a ha ↦ by fin_cases a <;> [exact hki ha.symm; exact hkj ha.symm]⟩))
  let triMap {i j l : Fin (m + 1)} (hij : i ≤ j) (hjl : j ≤ l) : (Δ[2] : SSet.{0}) ⟶ ∂Δ[m] :=
    Subcomplex.lift
      (stdSimplex.map (SimplexCategory.Hom.mk ⟨![i, j, l], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [le_trans hij hjl]⟩))
      (range_stdSimplex_map_le_boundary _ (by
        have hcard : ∃ k : Fin (m + 1), k ≠ i ∧ k ≠ j ∧ k ≠ l := by
          by_contra h
          push Not at h
          have hle : Fintype.card (Fin (m + 1)) ≤ 3 := by
            have hsub : (Finset.univ : Finset (Fin (m + 1))) ⊆ {i, j, l} := by
              intro k _
              by_cases h1 : k = i
              · simp [h1]
              · by_cases h2 : k = j
                · simp [h2]
                · simp [h k h1 h2]
            calc Fintype.card (Fin (m + 1)) = (Finset.univ : Finset (Fin (m + 1))).card := rfl
              _ ≤ ({i, j, l} : Finset (Fin (m + 1))).card := Finset.card_le_card hsub
              _ ≤ 3 := Finset.card_le_three
          simp only [Fintype.card_fin] at hle
          omega
        obtain ⟨k, hki, hkj, hkl⟩ := hcard
        exact ⟨k, fun a ha ↦ by
          fin_cases a
          · exact hki ha.symm
          · exact hkj ha.symm
          · exact hkl ha.symm⟩))
  let α {i j : Fin (m + 1)} (hij : i ≤ j) : SingleObj.star G ⟶ SingleObj.star G :=
    (SSet.yonedaEquiv (edgeMap hij ≫ f)).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hα_comp {i j l : Fin (m + 1)} (hij : i ≤ j) (hjl : j ≤ l) :
      α hij ≫ α hjl = α (le_trans hij hjl) := by
    let τ : B2 _⦋2⦌ := SSet.yonedaEquiv (triMap hij hjl ≫ f)
    have hface (u : ⦋1⦌ ⟶ ⦋2⦌) (a b : Fin (m + 1)) (hab : a ≤ b)
        (hu : stdSimplex.map u ≫ triMap hij hjl = edgeMap hab) :
        τ.map (homOfLE (u.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1))) = α hab := by
      have h1 : stdSimplex.map u ≫ triMap hij hjl ≫ f = edgeMap hab ≫ f := by
        rw [← Category.assoc, hu]
      have h2 := congrArg (fun q : (Δ[1] : SSet.{0}) ⟶ B2 ↦
        (SSet.yonedaEquiv q).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) h1
      exact (yonedaEquiv_stdSimplex_map_comp_apply u (triMap hij hjl ≫ f) 0 1 (by decide)).symm.trans h2
    have h01 : τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = α hij :=
      hface (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide)) i j hij (by
        apply (cancel_mono (boundary m).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, ← stdSimplex.map_comp]
        congr 1; ext a; fin_cases a <;> rfl)
    have h12 : τ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = α hjl :=
      hface (SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide)) j l hjl (by
        apply (cancel_mono (boundary m).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, ← stdSimplex.map_comp]
        congr 1; ext a; fin_cases a <;> rfl)
    have h02 : τ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = α (le_trans hij hjl) :=
      hface (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)) i l (le_trans hij hjl) (by
        apply (cancel_mono (boundary m).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι, ← stdSimplex.map_comp]
        congr 1; ext a; fin_cases a <;> rfl)
    rw [← h01, ← h12, ← h02, ← τ.map_comp]
    rfl
  have hα_id (i : Fin (m + 1)) : α (le_refl i) = 𝟙 (SingleObj.star G) := by
    have h := hα_comp (le_refl i) (le_refl i)
    let g : G := α (le_refl i)
    have hmul : g * g = g := h
    have hinv := congrArg (g⁻¹ * ·) hmul
    change g = 1
    simpa only [← mul_assoc, inv_mul_cancel, one_mul] using hinv
  let σ : B2 _⦋m⦌ :=
    { obj := fun _ ↦ SingleObj.star G
      map := fun {i j} u ↦ α (leOfHom u)
      map_id := fun i ↦ hα_id i
      map_comp := fun {i j l} u v ↦ (hα_comp (leOfHom u) (leOfHom v)).symm }
  refine ⟨SSet.yonedaEquiv.symm σ, ?_⟩
  apply SSet.hom_ext
  intro ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply composableArrows_BG_ext
  intro a b hab
  let u : ⦋1⦌ ⟶ ⦋k⦌ := SimplexCategory.mkOfLe a b hab
  have hsab : stdSimplex.asOrderHom s.val a ≤ stdSimplex.asOrderHom s.val b :=
    (stdSimplex.asOrderHom s.val).monotone hab
  have hEdge : stdSimplex.map u ≫ SSet.yonedaEquiv.symm s = edgeMap hsab := by
    apply (cancel_mono (boundary m).ι).1
    rw [Subcomplex.lift_ι, Category.assoc]
    have hι : SSet.yonedaEquiv.symm s ≫ (boundary m).ι =
        stdSimplex.map (stdSimplex.objEquiv s.val) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
      apply stdSimplex.objEquiv.injective
      exact (Equiv.apply_symm_apply _ _).symm
    rw [hι, ← stdSimplex.map_comp]
    congr 1; ext x; fin_cases x <;> rfl
  have hR : (f.app (op ⦋k⦌) s).map (homOfLE hab) = α hsab := by
    have h1 : stdSimplex.map u ≫ SSet.yonedaEquiv.symm s ≫ f = edgeMap hsab ≫ f := by
      rw [← Category.assoc, hEdge]
    have h2 := congrArg (fun q : (Δ[1] : SSet.{0}) ⟶ B2 ↦
      (SSet.yonedaEquiv q).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) h1
    have hL' := yonedaEquiv_stdSimplex_map_comp_apply u (SSet.yonedaEquiv.symm s ≫ f) 0 1 (by decide)
    have hs : SSet.yonedaEquiv (SSet.yonedaEquiv.symm s ≫ f) = f.app (op ⦋k⦌) s := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hL'' : (SSet.yonedaEquiv (stdSimplex.map u ≫ SSet.yonedaEquiv.symm s ≫ f)).map
        (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = (f.app (op ⦋k⦌) s).map (homOfLE hab) := by
      rw [hL']
      exact congrArg (fun y : B2 _⦋k⦌ ↦ y.map (homOfLE hab)) hs
    exact hL''.symm.trans h2
  have hL : (((boundary m).ι ≫ SSet.yonedaEquiv.symm σ).app (op ⦋k⦌) s).map (homOfLE hab) =
      α hsab := rfl
  exact hL.trans hR.symm

/-- A boundary map `∂Δ[2] ⟶ B2` with edges `(1, 1, gSwap)` that cannot extend to `Δ[2] ⟶ B2`. -/
private def loopBoundaryB2 : (∂Δ[2] : SSet.{0}) ⟶ B2 where
  app := fun ⟨⟨k⟩⟩ ↦ TypeCat.ofHom fun s ↦
    { obj := fun _ ↦ SingleObj.star G
      map := fun {i j} _ ↦
        if stdSimplex.asOrderHom s.val i = 0 ∧ stdSimplex.asOrderHom s.val j = 2 then gSwap else (1 : G)
      map_id := fun i ↦ by
        change (if stdSimplex.asOrderHom s.val i = 0 ∧ stdSimplex.asOrderHom s.val i = 2
          then gSwap else (1 : G)) = 1
        split_ifs with h
        · exfalso; exact absurd (h.1.symm.trans h.2) (by decide)
        · rfl
      map_comp := fun {i j l} u v ↦ by
        have hij : stdSimplex.asOrderHom s.val i ≤ stdSimplex.asOrderHom s.val j :=
          (stdSimplex.asOrderHom s.val).monotone (leOfHom u)
        have hjl : stdSimplex.asOrderHom s.val j ≤ stdSimplex.asOrderHom s.val l :=
          (stdSimplex.asOrderHom s.val).monotone (leOfHom v)
        change (if stdSimplex.asOrderHom s.val i = 0 ∧ stdSimplex.asOrderHom s.val l = 2
            then gSwap else (1 : G)) =
          (if stdSimplex.asOrderHom s.val j = 0 ∧ stdSimplex.asOrderHom s.val l = 2
            then gSwap else (1 : G)) *
          (if stdSimplex.asOrderHom s.val i = 0 ∧ stdSimplex.asOrderHom s.val j = 2
            then gSwap else (1 : G))
        obtain ⟨miss, hmiss⟩ := (SSet.mem_boundary_iff_notMem_range s.val).1 s.prop
        have hne (x : Fin (k + 1)) : stdSimplex.asOrderHom s.val x ≠ miss := fun hx ↦ hmiss ⟨x, hx⟩
        have hi := hne i
        have hj := hne j
        have hl := hne l
        generalize hs_i : stdSimplex.asOrderHom s.val i = vi at hij hi ⊢
        generalize hs_j : stdSimplex.asOrderHom s.val j = vj at hij hjl hj ⊢
        generalize hs_l : stdSimplex.asOrderHom s.val l = vl at hjl hl ⊢
        fin_cases vi <;> fin_cases vj <;> fin_cases vl <;> fin_cases miss <;> simp_all }
  naturality := fun ⟨⟨k⟩⟩ ⟨⟨n⟩⟩ f ↦ by
    apply ConcreteCategory.hom_ext
    intro s
    apply composableArrows_BG_ext
    intro i j hij
    rfl

/-- `loopBoundaryB2 : ∂Δ[2] ⟶ B2` admits no extension to `Δ[2] ⟶ B2`. -/
private theorem no_extension_loopBoundaryB2 (g : (Δ[2] : SSet.{0}) ⟶ B2)
    (hg : (boundary 2).ι ≫ g = loopBoundaryB2) : False := by
  let σ : B2 _⦋2⦌ := SSet.yonedaEquiv g
  have hface (a b : Fin 3) (hab : a ≤ b) (miss : Fin 3) (ha : a ≠ miss) (hb : b ≠ miss) :
      σ.map (homOfLE hab) = if a = 0 ∧ b = 2 then gSwap else (1 : G) := by
    let u : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.mkOfLe a b hab
    let e : (Δ[1] : SSet.{0}) ⟶ ∂Δ[2] :=
      Subcomplex.lift (stdSimplex.map u)
        (range_stdSimplex_map_le_boundary u ⟨miss, fun x ↦ by fin_cases x <;> assumption⟩)
    have h1 : stdSimplex.map u ≫ g = e ≫ loopBoundaryB2 := by
      rw [← hg, ← Category.assoc, Subcomplex.lift_ι]
    have h2 := congrArg (fun q : (Δ[1] : SSet.{0}) ⟶ B2 ↦
      (SSet.yonedaEquiv q).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) h1
    have hL := yonedaEquiv_stdSimplex_map_comp_apply u g 0 1 (by decide)
    exact hL.symm.trans h2
  have h01 : σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = (1 : G) := by
    simpa using hface 0 1 (by decide) 2 (by decide) (by decide)
  have h12 : σ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = (1 : G) := by
    simpa using hface 1 2 (by decide) 0 (by decide) (by decide)
  have h02 : σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = gSwap := by
    simpa using hface 0 2 (by decide) 1 (by decide) (by decide)
  have hcomp : σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
      σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        σ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) :=
    σ.map_comp _ _
  rw [h02, h01, h12] at hcomp
  have hmul : gSwap = (1 : G) * (1 : G) := hcomp
  exact gSwap_ne_one (hmul.trans (mul_one 1))

/-- If `B2` is a retract of a Kan complex `K`, then `K` is not `0`-truncated. -/
private theorem not_isHomotopyTruncated_zero_of_retract {K : SSet.{0}} [K.KanComplex]
    (s : B2 ⟶ K) (r : K ⟶ B2) (hsr : s ≫ r = 𝟙 B2) :
    ¬ IsHomotopyTruncated 0 K := by
  intro hK
  obtain ⟨g, hg⟩ := hK.exists_simplex_extension 2 (by omega) (loopBoundaryB2 ≫ s)
  exact no_extension_loopBoundaryB2 (g ≫ r)
    (by rw [← Category.assoc, hg, Category.assoc, hsr, Category.comp_id])

/-- For any nonempty Kan complex `A`, `B2` is a retract of `(ihom A).obj B2`, so `(ihom A).obj B2`
is not `0`-truncated. -/
private theorem not_isHomotopyTruncated_zero_ihom_B2 (A : SSet.{0}) (a₀ : A _⦋0⦌) :
    let : B2.KanComplex := B2_kanComplex
    ¬ IsHomotopyTruncated 0 ((ihom A).obj B2) := by
  let : B2.KanComplex := B2_kanComplex
  let constMap : B2 ⟶ (ihom A).obj B2 := MonoidalClosed.curry (snd A B2)
  let evalPt : (ihom A).obj B2 ⟶ B2 :=
    lift (SSet.const a₀) (𝟙 ((ihom A).obj B2)) ≫ (ihom.ev A).app B2
  refine not_isHomotopyTruncated_zero_of_retract constMap evalPt ?_
  dsimp only [constMap, evalPt]
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
  have h1 : lift (SSet.const a₀) (MonoidalClosed.curry (snd A B2)) =
      lift (SSet.const a₀) (𝟙 B2) ≫ (A ◁ MonoidalClosed.curry (snd A B2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_fst]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc,
        Category.id_comp]
  rw [h1, Category.assoc]
  change lift (SSet.const a₀) (𝟙 B2) ≫ MonoidalClosed.uncurry (MonoidalClosed.curry (snd A B2)) = 𝟙 B2
  rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]

private def ptKan : KanCat.{0} :=
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  KanCat.of (Δ[0] : SSet.{0})

private def B2Kan : KanCat.{0} :=
  let : B2.KanComplex := B2_kanComplex
  KanCat.of B2

private def sPt : spaces.{0} _⦋0⦌ := spaces.ofKan ptKan
private def sB2 : spaces.{0} _⦋0⦌ := spaces.ofKan B2Kan

private theorem isTruncatedObject_of_fullSubcategory {C : SSet.{1}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {k : ℤ} {x : (fullSubcategory C P : SSet.{1}) _⦋0⦌}
    (hx : IsTruncatedObject k x.val) : IsTruncatedObject k x := by
  intro y
  let i := (fullSubcategory C P).ι
  have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap i y x) :=
    isIso_rightMappingSpaceMap_fullSubcategory_ι P y x
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso y x).hom) k).2
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap i y x)) k).2
  apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso
      (rightMappingSpaceIso (i.app (op ⦋0⦌) y) (i.app (op ⦋0⦌) x)).hom) k).1
  exact hx (i.app (op ⦋0⦌) y)

private theorem not_isTruncatedObject_zero_B2_in_fullSubcategory
    (P : ObjectProperty spaces.{0}.HomotopyCategory)
    (A : KanCat.{0}) (a₀ : A.obj _⦋0⦌)
    (hA : P (SSet.HomotopyCategory.mk (spaces.ofKan A)))
    (hB2 : P (SSet.HomotopyCategory.mk sB2)) :
    ¬ IsTruncatedObject (C := (fullSubcategory spaces.{0} P : SSet.{1})) 0
      ⟨sB2, (mem_fullSubcategory_obj_zero P sB2).2 hB2⟩ := by
  intro h
  have : B2.KanComplex := B2_kanComplex
  let xA : (fullSubcategory spaces.{0} P : SSet.{1}) _⦋0⦌ :=
    ⟨spaces.ofKan A, (mem_fullSubcategory_obj_zero P _).2 hA⟩
  let xB : (fullSubcategory spaces.{0} P : SSet.{1}) _⦋0⦌ :=
    ⟨sB2, (mem_fullSubcategory_obj_zero P sB2).2 hB2⟩
  let i := (fullSubcategory spaces.{0} P).ι
  have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap i xA xB) :=
    isIso_rightMappingSpaceMap_fullSubcategory_ι P xA xB
  have hmapS : IsHomotopyTruncated 0 (rightMappingSpace (spaces.ofKan A) sB2) := by
    have h1 := (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso xA xB).hom) 0).1 (h xA)
    have h2 := (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap i xA xB)) 0).1 h1
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (rightMappingSpaceIso (i.app (op ⦋0⦌) xA) (i.app (op ⦋0⦌) xB)).hom) 0).2 h2
  have hcomp := spacesInternalHomToRightMapping_homotopyInverse A B2Kan
  have : B2Kan.obj.KanComplex := B2_kanComplex
  have : ((ihom A.obj).obj B2Kan.obj).KanComplex := inferInstance
  have : (rightMappingSpace (spaces.ofKan A) (spaces.ofKan B2Kan)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have : ((SSet.uliftFunctor.{1, 0}).obj ((ihom A.obj).obj B2Kan.obj)).KanComplex := by
    rw [kanComplex_iff_hornFilling]
    intro n i f
    let f0 : (Λ[n + 1, i] : SSet.{0}) ⟶ (ihom A.obj).obj B2Kan.obj :=
      { app := fun d ↦ TypeCat.ofHom fun x ↦ (f.app d ⟨ULift.up x.val.down, x.property⟩).down
        naturality := fun d₁ d₂ u ↦ by
          apply ConcreteCategory.hom_ext; intro x
          exact congrArg ULift.down
            (ConcreteCategory.congr_hom (f.naturality u) ⟨ULift.up x.val.down, x.property⟩) }
    obtain ⟨g0, hg0⟩ := (kanComplex_iff_hornFilling ((ihom A.obj).obj B2Kan.obj)).1 inferInstance n i f0
    refine ⟨{ app := fun d ↦ TypeCat.ofHom fun x ↦ ULift.up (g0.app d ⟨x.down⟩)
              naturality := fun d₁ d₂ u ↦ by
                apply ConcreteCategory.hom_ext; intro x
                exact congrArg ULift.up (ConcreteCategory.congr_hom (g0.naturality u) ⟨x.down⟩) }, ?_⟩
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hg0 d) ⟨⟨x.val.down⟩, x.property⟩
  have htrLift : IsHomotopyTruncated 0
      ((SSet.uliftFunctor.{1, 0}).obj ((ihom A.obj).obj B2Kan.obj)) :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hcomp 0).2 hmapS
  have htr : IsHomotopyTruncated 0 ((ihom A.obj).obj B2) :=
    (isHomotopyTruncated_ulift_iff _ 0).1 htrLift
  exact not_isHomotopyTruncated_zero_ihom_B2 A.obj a₀ htr

/-! ### Positive witness: two-object full subcategory `{Δ[0], B(ℤ/2)} ⊆ spaces.{0}` -/

private def twoObjProp : ObjectProperty spaces.{0}.HomotopyCategory :=
  fun y ↦ y = SSet.HomotopyCategory.mk sPt ∨ y = SSet.HomotopyCategory.mk sB2

private abbrev XPos : SSet.{1} := (fullSubcategory spaces.{0} twoObjProp : SSet.{1})

private def xPt : XPos _⦋0⦌ :=
  ⟨sPt, (mem_fullSubcategory_obj_zero twoObjProp sPt).2 (Or.inl rfl)⟩

private def xB2 : XPos _⦋0⦌ :=
  ⟨sB2, (mem_fullSubcategory_obj_zero twoObjProp sB2).2 (Or.inr rfl)⟩

private theorem XPos_vertex_cases (x : XPos _⦋0⦌) : x = xPt ∨ x = xB2 := by
  have hmem := (mem_fullSubcategory_obj_zero twoObjProp x.val).1 x.property
  rcases hmem with h | h
  · left; apply Subtype.ext; exact congrArg SSet.HomotopyCategory.objEquiv h
  · right; apply Subtype.ext; exact congrArg SSet.HomotopyCategory.objEquiv h

private theorem isTruncatedObject_neg_two_xPt : IsTruncatedObject (-2) xPt := by
  apply isTruncatedObject_of_fullSubcategory twoObjProp
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  exact (isTruncatedObject_spaces_iff (-2) (Δ[0] : SSet.{0})).2
    (isHomotopyTruncated_stdSimplex_zero (-2))

private theorem isTruncatedObject_one_xB2 : IsTruncatedObject 1 xB2 := by
  apply isTruncatedObject_of_fullSubcategory twoObjProp
  let : B2.KanComplex := B2_kanComplex
  exact (isTruncatedObject_spaces_iff 1 B2).2 isHomotopyTruncated_one_B2

private theorem not_isTruncatedObject_zero_xB2 : ¬ IsTruncatedObject 0 xB2 :=
  not_isTruncatedObject_zero_B2_in_fullSubcategory twoObjProp ptKan
    (stdSimplex.obj₀Equiv.symm 0) (Or.inl rfl) (Or.inr rfl)

private theorem xPt_ne_xB2 : xPt ≠ xB2 := by
  intro h
  have h0 : IsTruncatedObject 0 xPt := IsTruncatedObject.mono (by omega) isTruncatedObject_neg_two_xPt
  rw [h] at h0
  exact not_isTruncatedObject_zero_xB2 h0

private theorem XPos_truncation_reflective :
    ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) XPos) := by
  intro n
  cases n with
  | zero =>
    have hEq : truncatedObjectProperty ((0 : ℕ) : ℤ) XPos = hFinal XPos := by
      ext y
      let x : XPos _⦋0⦌ := SSet.HomotopyCategory.objEquiv y
      have hy : y = SSet.HomotopyCategory.mk x := rfl
      rw [hy]
      change IsTruncatedObject 0 x ↔ SimplicialMap.IsHFinal x
      rw [← isTruncatedObject_neg_two_iff_isHFinal]
      rcases XPos_vertex_cases x with h | h <;> rw [h]
      · exact ⟨fun _ ↦ isTruncatedObject_neg_two_xPt, fun h' ↦ IsTruncatedObject.mono (by omega) h'⟩
      · exact ⟨fun h' ↦ absurd h' not_isTruncatedObject_zero_xB2,
          fun h' ↦ absurd (IsTruncatedObject.mono (by omega) h') not_isTruncatedObject_zero_xB2⟩
    rw [hEq]
    exact isReflectiveSubcategory_hFinal_of_exists_isHFinal
      ⟨xPt, (isTruncatedObject_neg_two_iff_isHFinal xPt).1 isTruncatedObject_neg_two_xPt⟩
  | succ k =>
    rw [isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism]
    intro c
    have hc : IsTruncatedObject ((k + 1 : ℕ) : ℤ) c := by
      rcases XPos_vertex_cases c with rfl | rfl
      · exact IsTruncatedObject.mono (by omega) isTruncatedObject_neg_two_xPt
      · exact IsTruncatedObject.mono (by omega) isTruncatedObject_one_xB2
    -- Use `isCocartesianEdge_postnikovProj_of_nat_target_iff` on the degenerate edge at `(c, k+1)`.
    let p₀ : (XPos ⊗ postnikovIndex.{1}) _⦋0⦌ := (c, postnikovNatVertex.{1} (k + 1))
    let v : (postnikovTotal XPos : SSet.{1}) _⦋0⦌ :=
      ⟨p₀, by
        rw [mem_fullSubcategory_obj_zero (postnikovTotalProp XPos)]
        change match postnikovIndexVertex (postnikovNatVertex.{1} (k + 1)) with
          | none => True
          | some m => IsTruncatedObject (m.down : ℤ) c
        rw [postnikovIndexVertex_nat]
        exact hc⟩
    have hCocart : IsCocartesianEdge (postnikovProj XPos)
        (SSet.const v : (Δ[1] : SSet.{1}) ⟶ postnikovTotal XPos) := by
      have : InnerFibration (postnikovProj XPos) :=
        isCartesianFibration_postnikovProj.innerFibration
      have : InnerFibration (opFunctor.map (postnikovProj XPos)) :=
        (innerFibration_iff _).2
          ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).1
            ((innerFibration_iff _).1 inferInstance))
      have : ((𝟭 SSet.{1}).obj postnikovNerve.{1}).Quasicategory :=
        inferInstanceAs postnikovNerve.{1}.Quasicategory
      have : InnerFibration
          ((SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{1}).hom ≫
            stdSimplex.isTerminalObj₀.from postnikovNerve.{1}) :=
        (innerFibration_iff _).2 (innerFibrations.comp_mem _ _ (innerFibrations.of_isIso _)
          ((innerFibration_iff _).1 (MarkedSSet.isCartesianFibration_toPoint _).innerFibration))
      have : (opFunctor.obj postnikovIndex.{1}).Quasicategory :=
        SSet.quasicategory_of_innerFibration
          ((SSet.opFunctorCompOpFunctorIso.app postnikovNerve.{1}).hom ≫
            stdSimplex.isTerminalObj₀.from postnikovNerve.{1})
      have hConstOp : LeanFormalizations.Quasicategories.opEdgeMap
          (SSet.const v : (Δ[1] : SSet.{1}) ⟶ postnikovTotal XPos) =
          SSet.const (SSet.opObjEquiv.symm v) := by
        apply SSet.yonedaEquiv.injective; rfl
      unfold IsCocartesianEdge
      rw [hConstOp]
      exact HigherToposTheory.isPCartesianEdge_const
        (opFunctor.map (postnikovProj XPos)) (SSet.opObjEquiv.symm v)
    have hLoc := (isCocartesianEdge_postnikovProj_of_nat_target_iff
      (SSet.const v : (Δ[1] : SSet.{1}) ⟶ postnikovTotal XPos) (k + 1) (by
        rw [SSet.const_comp]
        have hvProj : (postnikovProj XPos).app (op ⦋0⦌) v = postnikovNatVertex.{1} (k + 1) := rfl
        rw [hvProj]
        have hconst : (SSet.const (postnikovNatVertex.{1} (k + 1)) : (Δ[1] : SSet.{1}) ⟶ postnikovIndex.{1}).app
            (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = postnikovNatVertex.{1} (k + 1) := by
          rw [SSet.const_app]
          have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
          change postnikovIndex.{1}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
          rw [h0, op_id, CategoryTheory.Functor.map_id]
          rfl
        rw [hconst]
        exact postnikovIndexVertex_nat (k + 1))).1 hCocart
    rw [SSet.const_comp] at hLoc
    exact ⟨SSet.const c, by simp [SSet.const_app], hLoc⟩

private theorem isIso_of_isIso_eHomWhiskerRight
    {V : Type*} [Category* V] [MonoidalCategory V]
    {D : Type*} [Category* D] [EnrichedOrdinaryCategory V D]
    {X Y : D} (f : X ⟶ Y)
    (hX : IsIso (eHomWhiskerRight V f X)) (hY : IsIso (eHomWhiskerRight V f Y)) :
    IsIso f := by
  have eHomEquiv_comp_whisker {A B E : D} (p : A ⟶ B) (q : B ⟶ E) :
      eHomEquiv V (p ≫ q) = eHomEquiv V q ≫ eHomWhiskerRight V p E := by
    unfold eHomWhiskerRight
    rw [eHomEquiv_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ eComp V A B E) ?_
    rw [MonoidalCategory.tensorHom_def', ← Category.assoc,
      ← MonoidalCategory.leftUnitor_inv_naturality]
  let g : Y ⟶ X := (eHomEquiv V).symm (eId V X ≫ @inv _ _ _ _ _ hX)
  have hfg : f ≫ g = 𝟙 X := by
    apply (eHomEquiv V).injective
    rw [eHomEquiv_comp_whisker, eHomEquiv_id]
    dsimp only [g]
    rw [Equiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hgf : g ≫ f = 𝟙 Y := by
    apply (eHomEquiv V).injective
    apply (cancel_mono (eHomWhiskerRight V f Y)).1
    rw [← eHomEquiv_comp_whisker, ← eHomEquiv_comp_whisker, ← Category.assoc, hfg,
      Category.id_comp, Category.comp_id]
  exact ⟨⟨g, hfg, hgf⟩⟩

/-- **Positive non-degenerate witness (HTT Lemma 7.2.1.11)**:
On the two-object full subcategory `XPos = {Δ[0], B(ℤ/2)} ⊆ spaces.{0}`:
1. Evaluation at `∞`, `postnikovEvalTop XPos : postnikovTowers XPos ⟶ XPos`, is a trivial Kan
   fibration and hence a categorical equivalence.
2. There exists a Postnikov tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ XPos` with `F(∞) = xB2`.
3. Every Postnikov tower `F` with `F(∞) = xB2` is **strictly non-constant**:
   `F(0) = xPt ≠ xB2`, while `F(n) = xB2` for all `n ≥ 1`. -/
theorem positive_nonconstant_postnikov_tower :
    trivialKanFibrations (postnikovEvalTop XPos) ∧
      SSet.categoricalEquivalences (postnikovEvalTop XPos) ∧
      (∃ F : postnikovIndex.{1} ⟶ XPos,
        IsPostnikovTower F ∧ F.app (op ⦋0⦌) postnikovTopVertex.{1} = xB2 ∧
        F.app (op ⦋0⦌) (postnikovNatVertex.{1} 0) = xPt ∧
        F.app (op ⦋0⦌) (postnikovNatVertex.{1} 0) ≠ F.app (op ⦋0⦌) postnikovTopVertex.{1} ∧
        ∀ n : ℕ, 1 ≤ n → F.app (op ⦋0⦌) (postnikovNatVertex.{1} n) = xB2) := by
  refine ⟨trivialKanFibrations_postnikovEvalTop XPos_truncation_reflective,
    isCategoricalEquivalence_postnikovEvalTop XPos_truncation_reflective, ?_⟩
  obtain ⟨F, hF, hTop⟩ := exists_postnikovTower_of_vertex XPos_truncation_reflective xB2
  have h0 : F.app (op ⦋0⦌) (postnikovNatVertex.{1} 0) = xPt := by
    have htr := hF.isTruncatedObject 0
    rcases XPos_vertex_cases (F.app (op ⦋0⦌) (postnikovNatVertex.{1} 0)) with h | h
    · exact h
    · rw [h] at htr
      exact absurd htr not_isTruncatedObject_zero_xB2
  refine ⟨F, hF, hTop, h0, by rw [h0, hTop]; exact xPt_ne_xB2, ?_⟩
  intro n hn
  rcases XPos_vertex_cases (F.app (op ⦋0⦌) (postnikovNatVertex.{1} n)) with h | h
  · exfalso
    let u : (Δ[1] : SSet.{1}) ⟶ XPos := postnikovTopToNatEdge.{1} n ≫ F
    have hsrc : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = xB2 := by
      dsimp only [u, postnikovTopToNatEdge]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, postnikovIndexEdge_zero]
      exact hTop
    have htgt : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = xPt := by
      dsimp only [u, postnikovTopToNatEdge]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, postnikovIndexEdge_one]
      exact h
    have hLoc := (isLocalizationMorphism_iff (truncatedObjectProperty (n : ℤ) XPos) u).1 (hF n)
    have hB2Trunc : IsTruncatedObject (n : ℤ) xB2 :=
      IsTruncatedObject.mono (by omega) isTruncatedObject_one_xB2
    have hPtTrunc : IsTruncatedObject (n : ℤ) xPt :=
      IsTruncatedObject.mono (by omega) isTruncatedObject_neg_two_xPt
    -- Precomposition by `u` in the geometric homotopy enrichment is an iso on every target `e`,
    -- hence `u` is an isomorphism in `ForgetEnrichment H (homotopyEnrichment XPos)`.
    let H := SimplicialGeometricHomotopyCategory.{1}
    let fE := ForgetEnrichment.homOf H (SimplicialMap.homotopyEnrichmentEdge u)
    have hpreAll (e : XPos _⦋0⦌) :
        IsIso (eHomWhiskerRight H fE
          (ForgetEnrichment.of H (SimplicialMap.homotopyEnrichmentVertex XPos e))) := by
      refine hLoc.2 e ?_
      rcases XPos_vertex_cases e with rfl | rfl
      · exact hPtTrunc
      · exact hB2Trunc
    have hIsoF : IsIso fE :=
      isIso_of_isIso_eHomWhiskerRight fE
        (hpreAll (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        (hpreAll (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    -- Therefore `xB2` is also `IsHFinal`, contradicting `¬ IsTruncatedObject 0 xB2`.
    have hxPtFinal : SimplicialMap.IsHFinal xPt :=
      (isTruncatedObject_neg_two_iff_isHFinal xPt).1 isTruncatedObject_neg_two_xPt
    have hxB2Final : SimplicialMap.IsHFinal xB2 := by
      intro z
      have hTerm : IsTerminal
          (z ⟶[H] SimplicialMap.homotopyEnrichmentVertex XPos xPt) := (hxPtFinal z).some
      have eHom :
          (z ⟶[H] SimplicialMap.homotopyEnrichmentVertex XPos xB2) ≅
            (z ⟶[H] SimplicialMap.homotopyEnrichmentVertex XPos xPt) := by
        rw [← hsrc, ← htgt]
        exact
          { hom := eHomWhiskerLeft H (ForgetEnrichment.of H z) fE
            inv := eHomWhiskerLeft H (ForgetEnrichment.of H z) (@inv _ _ _ _ _ hIsoF)
            hom_inv_id := by
              change eHomWhiskerLeft H (ForgetEnrichment.of H z) fE ≫
                eHomWhiskerLeft H (ForgetEnrichment.of H z) (@inv _ _ _ _ _ hIsoF) = 𝟙 _
              erw [← eHomWhiskerLeft_comp, @IsIso.hom_inv_id _ _ _ _ _ hIsoF, eHomWhiskerLeft_id]
            inv_hom_id := by
              change eHomWhiskerLeft H (ForgetEnrichment.of H z) (@inv _ _ _ _ _ hIsoF) ≫
                eHomWhiskerLeft H (ForgetEnrichment.of H z) fE = 𝟙 _
              erw [← eHomWhiskerLeft_comp, @IsIso.inv_hom_id _ _ _ _ _ hIsoF, eHomWhiskerLeft_id] }
      exact ⟨IsTerminal.ofIso hTerm eHom.symm⟩
    have h0B2 : IsTruncatedObject 0 xB2 :=
      IsTruncatedObject.mono (by omega) ((isTruncatedObject_neg_two_iff_isHFinal xB2).2 hxB2Final)
    exact not_isTruncatedObject_zero_xB2 h0B2
  · exact h

/-- **Moving limit witness (HTT Remark 5.5.6.25)**: `XPos` has a Postnikov tower `F` with
`F(0) ≠ F(∞)`, and every Postnikov tower in `XPos` is a limit diagram, because every object of
`XPos` is `1`-truncated. -/
theorem positive_postnikov_tower_isLimitDiagram :
    (∃ F : postnikovIndex.{1} ⟶ XPos, IsPostnikovTower F ∧
      F.app (op ⦋0⦌) (postnikovNatVertex.{1} 0) ≠ F.app (op ⦋0⦌) postnikovTopVertex.{1}) ∧
      ∀ F : postnikovIndex.{1} ⟶ XPos, IsPostnikovTower F →
        IsLimitDiagram (towerConeChart.{1} ≫ F) := by
  obtain ⟨-, -, F, hF, -, -, hne, -⟩ := positive_nonconstant_postnikov_tower
  refine ⟨⟨F, hF, hne⟩, fun F hF ↦ ?_⟩
  refine isLimitDiagram_towerConeChart_of_isPostnikovTower_of_isTruncatedObject 1 (fun x ↦ ?_) hF
  rcases XPos_vertex_cases x with rfl | rfl
  · exact IsTruncatedObject.mono (by omega) isTruncatedObject_neg_two_xPt
  · exact isTruncatedObject_one_xB2

/-! ### Negative control: one-object full subcategory `{B(ℤ/2)} ⊆ spaces.{0}` -/

private def oneObjProp : ObjectProperty spaces.{0}.HomotopyCategory :=
  fun y ↦ y = SSet.HomotopyCategory.mk sB2

private abbrev XNeg : SSet.{1} := (fullSubcategory spaces.{0} oneObjProp : SSet.{1})

private def xB2Neg : XNeg _⦋0⦌ :=
  ⟨sB2, (mem_fullSubcategory_obj_zero oneObjProp sB2).2 rfl⟩

private theorem XNeg_vertex_eq (x : XNeg _⦋0⦌) : x = xB2Neg := by
  have hmem := (mem_fullSubcategory_obj_zero oneObjProp x.val).1 x.property
  apply Subtype.ext
  exact congrArg SSet.HomotopyCategory.objEquiv hmem

private theorem not_isTruncatedObject_zero_xB2Neg : ¬ IsTruncatedObject 0 xB2Neg :=
  not_isTruncatedObject_zero_B2_in_fullSubcategory oneObjProp B2Kan starB2 rfl rfl

/-- **Negative control (HTT Lemma 7.2.1.11)**:
Without a `0`-truncation reflection, `XNeg = {B(ℤ/2)} ⊆ spaces.{0}` has no `0`-truncated objects,
so `truncatedObjectProperty 0 XNeg` is not reflective, `postnikovTowers XNeg` has no vertices, and
`postnikovEvalTop XNeg : postnikovTowers XNeg ⟶ XNeg` is **not** a trivial Kan fibration. -/
theorem negative_control_no_zero_truncation :
    ¬ IsReflectiveSubcategory (truncatedObjectProperty (0 : ℤ) XNeg) ∧
      IsEmpty ((postnikovTowers XNeg : SSet.{1}) _⦋0⦌) ∧
      ¬ trivialKanFibrations (postnikovEvalTop XNeg) := by
  have hNoZero (x : XNeg _⦋0⦌) : ¬ IsTruncatedObject 0 x := by
    rw [XNeg_vertex_eq x]
    exact not_isTruncatedObject_zero_xB2Neg
  have hNotRefl : ¬ IsReflectiveSubcategory (truncatedObjectProperty (0 : ℤ) XNeg) := by
    intro hRefl
    obtain ⟨f, _, hLoc⟩ :=
      (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism _).1 hRefl xB2Neg
    exact hNoZero _ hLoc.1
  have hEmpty : IsEmpty ((postnikovTowers XNeg : SSet.{1}) _⦋0⦌) :=
    ⟨fun v ↦ hNoZero _ (((mem_fullSubcategory_obj_zero (postnikovTowerProperty XNeg) v.val).1
      v.property).isTruncatedObject 0)⟩
  have hNotTriv : ¬ trivialKanFibrations (postnikovEvalTop XNeg) := by
    intro hTriv
    have hlift := (trivialKanFibrations_iff _).1 hTriv 0
    have hBdyEmpty : IsEmpty ((SSet.boundary (0 : ℕ) : SSet.{1}) _⦋0⦌) :=
      ⟨fun ⟨val, h⟩ ↦ h (fun y ↦ ⟨0, (Fin.eq_zero ((stdSimplex.asOrderHom val) 0)).trans (Fin.eq_zero y).symm⟩)⟩
    let topMap : (SSet.boundary (0 : ℕ) : SSet.{1}) ⟶ (postnikovTowers XNeg : SSet.{1}) :=
      { app := fun n ↦ TypeCat.ofHom fun y ↦ False.elim (hBdyEmpty.false
          ((SSet.boundary (0 : ℕ) : SSet.{1}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op y))
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro y
          exact False.elim (hBdyEmpty.false ((SSet.boundary (0 : ℕ) : SSet.{1}).map
            (SimplexCategory.const ⦋0⦌ _ 0).op y)) }
    have sq : CommSq topMap (SSet.boundary 0).ι (postnikovEvalTop XNeg) (SSet.const xB2Neg) :=
      ⟨by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro y
        exact False.elim (hBdyEmpty.false ((SSet.boundary (0 : ℕ) : SSet.{1}).map
          (SimplexCategory.const ⦋0⦌ _ 0).op y))⟩
    obtain ⟨⟨l⟩⟩ := hlift.sq_hasLift sq
    exact hEmpty.false (SSet.yonedaEquiv l.l)
  exact ⟨hNotRefl, hEmpty, hNotTriv⟩

end HigherToposTheory.Examples.PostnikovTowerExtension
