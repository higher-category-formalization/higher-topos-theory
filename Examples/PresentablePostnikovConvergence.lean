module

import HigherToposTheory.Chapter5.PresentablePostnikovConvergence
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.SpacesVsSetSheaves
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.PostnikovTowers
import all HigherToposTheory.Chapter7.PostnikovTowerConvergence
import HigherToposTheory.Chapter7.PostnikovTowerExtension

/-!
# Examples for HTT Remark 5.5.6.25, Proposition 5.5.6.26, and Lemma 7.2.1.11

This file exercises `HigherToposTheory.Chapter5.PresentablePostnikovConvergence` on three
concrete presentable ∞-categories:

1. `nerve (ULift.{1} Bool)`, a non-contractible presentable ∞-category with two non-isomorphic
   objects `false < true`. Here `PostnikovCriterion (nerve (ULift.{1} Bool))` holds
   unconditionally, so HTT Proposition 5.5.6.26 yields unconditional convergence of Postnikov
   towers and HTT Remark 5.5.6.25 makes every Postnikov tower a limit diagram. We also construct
   the strictly non-constant tower `nonconstantBoolTower` (`∞ ↦ false`, `n ↦ true`), whose
   underlying pretower is a Postnikov pretower yet which is neither a limit tower nor a Postnikov
   tower.
2. `spaces.{0}`, the ∞-topos (and presentable ∞-category) of spaces.
3. `presheaves (Δ[1] : SSet.{0})`, the presheaf ∞-topos (and presentable ∞-category) of arrows in
   spaces.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial
open HigherToposTheory.PostnikovTowers (pretowerIndex pretowerIndexIncl IsPostnikovPretower
  HasConvergentPostnikovTowers)

namespace HigherToposTheoryExamples.PresentablePostnikovConvergence

noncomputable section

/-! ### 1. Unconditional convergence and a moving non-constant tower in `nerve (ULift.{1} Bool)` -/

private abbrev BoolNerve : SSet.{1} := nerve (ULift.{1} Bool)

private theorem isPresentableQuasicategory_boolNerve :
    IsPresentableQuasicategory.{0, 1} BoolNerve :=
  isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

private theorem isTruncatedObject_boolNerve (n : ℕ) (x : BoolNerve _⦋0⦌) :
    IsTruncatedObject (n : ℤ) x :=
  IsTruncatedObject.mono (by omega)
    (HigherToposTheory.SpacesVsSetSheaves.isDiscreteObject_nerve (ULift.{1} Bool) x)

/-- In `nerve (ULift.{1} Bool)`, any `τ≤n`-localization morphism has equal endpoints. -/
private theorem eq_of_isLocalizationMorphism_boolNerve {n : ℕ}
    {f : (Δ[1] : SSet.{1}) ⟶ BoolNerve}
    (hf : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) BoolNerve) f) :
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  let a := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let b := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have ha : IsTruncatedObject (n : ℤ) a := isTruncatedObject_boolNerve n a
  have h1 : BoolNerve.δ 1 (SSet.yonedaEquiv f) = a := by
    have h := stdSimplex.δ_comp_yonedaEquiv_symm (SSet.yonedaEquiv f) (1 : Fin 2)
    rw [Equiv.symm_apply_apply, stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    exact h'.symm
  have h0 : BoolNerve.δ 0 (SSet.yonedaEquiv f) = b := by
    have h := stdSimplex.δ_comp_yonedaEquiv_symm (SSet.yonedaEquiv f) (0 : Fin 2)
    rw [Equiv.symm_apply_apply, stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    exact h'.symm
  let e : Edge a b := Edge.mk (SSet.yonedaEquiv f) h1 h0
  have hf' : IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) BoolNerve)
      (SSet.yonedaEquiv.symm e.edge) := by
    change IsLocalizationMorphism _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f))
    rwa [Equiv.symm_apply_apply]
  obtain ⟨g, -⟩ := (hf'.bijective_homMk_comp ha).2 (𝟙 (HomotopyCategory.mk a))
  have hab : a.obj 0 ≤ b.obj 0 :=
    leOfHom ((SSet.Truncated.HomotopyCategory.descOfTruncation
      (𝟙 ((SSet.truncation 2).obj BoolNerve))).map (HomotopyCategory.homMk e))
  have hba : b.obj 0 ≤ a.obj 0 :=
    leOfHom ((SSet.Truncated.HomotopyCategory.descOfTruncation
      (𝟙 ((SSet.truncation 2).obj BoolNerve))).map g)
  exact ComposableArrows.ext₀ (le_antisymm hab hba)

/-- In `nerve (ULift.{1} Bool)`, an edge with equal endpoints is a `τ≤n`-localization morphism. -/
private theorem isLocalizationMorphism_of_eq_boolNerve (n : ℕ)
    {f : (Δ[1] : SSet.{1}) ⟶ BoolNerve}
    (heq : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :
    IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) BoolNerve) f := by
  have hconst : f = SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    apply SSet.yonedaEquiv.injective
    apply nerve.ext_of_isThin
    funext i
    fin_cases i
    · change (BoolNerve.δ 1 (SSet.yonedaEquiv f)).obj 0 = _
      have h := stdSimplex.δ_comp_yonedaEquiv_symm (SSet.yonedaEquiv f) (1 : Fin 2)
      rw [Equiv.symm_apply_apply, stdSimplex.δ_one_eq_const, SSet.const_comp] at h
      have h' := congrArg SSet.yonedaEquiv h
      rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
      rw [← h']
      rfl
    · change (BoolNerve.δ 0 (SSet.yonedaEquiv f)).obj 0 = _
      have h := stdSimplex.δ_comp_yonedaEquiv_symm (SSet.yonedaEquiv f) (0 : Fin 2)
      rw [Equiv.symm_apply_apply, stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
      have h' := congrArg SSet.yonedaEquiv h
      rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
      rw [← h', heq]
      rfl
  rw [hconst]
  exact (PostnikovTowers.isLocalizationMorphism_const_iff _ _).2 (isTruncatedObject_boolNerve n _)

private theorem pretowerSuccEdge_app_zero (n : ℕ) :
    (PostnikovTowers.pretowerSuccEdge.{1} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      PostnikovTowers.pretowerIndexVertex.{1} (n + 1) := by
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  rfl

private theorem pretowerSuccEdge_app_one (n : ℕ) :
    (PostnikovTowers.pretowerSuccEdge.{1} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      PostnikovTowers.pretowerIndexVertex.{1} n := by
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  rfl

/-- Unconditional verification of `PostnikovCriterion (nerve (ULift.{1} Bool))`. -/
private theorem postnikovCriterion_boolNerve : PostnikovCriterion BoolNerve := by
  intro F
  constructor
  · intro hF
    exact ⟨isLimitDiagram_towerConeChart_of_isPostnikovTower_of_isTruncatedObject 0
        (isTruncatedObject_boolNerve 0) hF,
      PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict hF⟩
  · rintro ⟨hLimF, hPreF⟩
    have hstep : ∀ n : ℕ,
        F.app (op ⦋0⦌) (postnikovNatVertex.{1} (n + 1)) =
          F.app (op ⦋0⦌) (postnikovNatVertex.{1} n) := by
      intro n
      have h := eq_of_isLocalizationMorphism_boolNerve (hPreF n)
      change F.app (op ⦋0⦌) (pretowerIndexIncl.{1}.app (op ⦋0⦌)
          ((PostnikovTowers.pretowerSuccEdge.{1} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
        F.app (op ⦋0⦌) (pretowerIndexIncl.{1}.app (op ⦋0⦌)
          ((PostnikovTowers.pretowerSuccEdge.{1} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) at h
      rw [pretowerSuccEdge_app_zero, pretowerSuccEdge_app_one,
        PostnikovTowers.pretowerIndexIncl_app_vertex,
        PostnikovTowers.pretowerIndexIncl_app_vertex] at h
      exact h
    have hnat : ∀ n : ℕ,
        F.app (op ⦋0⦌) (postnikovNatVertex.{1} n) =
          F.app (op ⦋0⦌) (postnikovNatVertex.{1} 0) := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih => exact (hstep k).trans ih
    have hglb : IsGLB (Set.range (posetNerveEval
        (simplicialLeftConeDiagram.app pretowerIndex.{1} ≫ towerCone F)))
        (leftConeApex (towerCone F)) :=
      (isLimitDiagram_nerve_iff (towerCone F)).1 hLimF
    have hRange : Set.range (posetNerveEval
        (simplicialLeftConeDiagram.app pretowerIndex.{1} ≫ towerCone F)) =
        {nerveEquiv (F.app (op ⦋0⦌) (postnikovNatVertex.{1} 0))} := by
      ext b
      constructor
      · rintro ⟨v, rfl⟩
        rw [Set.mem_singleton_iff]
        change nerveEquiv ((simplicialLeftConeDiagram.app pretowerIndex.{1} ≫ towerCone F).app
          (op ⦋0⦌) v) = _
        rw [simplicialLeftConeDiagram_towerCone]
        have hv : pretowerIndexIncl.{1}.app (op ⦋0⦌) v =
            postnikovNatVertex.{1} ((SSet.opObjEquiv v).obj 0).down := by
          rw [← PostnikovTowers.pretowerIndexIncl_app_vertex]
          congr 1
          apply SSet.opObjEquiv.injective
          apply ComposableArrows.ext₀
          rfl
        change nerveEquiv (F.app (op ⦋0⦌) (pretowerIndexIncl.{1}.app (op ⦋0⦌) v)) = _
        rw [hv, hnat]
      · intro hb
        rw [Set.mem_singleton_iff] at hb
        refine ⟨PostnikovTowers.pretowerIndexVertex.{1} 0, ?_⟩
        rw [hb]
        change nerveEquiv ((simplicialLeftConeDiagram.app pretowerIndex.{1} ≫ towerCone F).app
          (op ⦋0⦌) (PostnikovTowers.pretowerIndexVertex.{1} 0)) = _
        rw [simplicialLeftConeDiagram_towerCone]
        change nerveEquiv (F.app (op ⦋0⦌)
          (pretowerIndexIncl.{1}.app (op ⦋0⦌) (PostnikovTowers.pretowerIndexVertex.{1} 0))) = _
        rw [PostnikovTowers.pretowerIndexIncl_app_vertex]
    rw [hRange] at hglb
    have hApexEq : leftConeApex (towerCone F) =
        nerveEquiv (F.app (op ⦋0⦌) (postnikovNatVertex.{1} 0)) :=
      hglb.unique isGLB_singleton
    have hApex : leftConeApex (towerCone F) =
        nerveEquiv (F.app (op ⦋0⦌) postnikovTopVertex.{1}) := by
      change nerveEquiv ((simplicialLeftConePoint.app pretowerIndex.{1} ≫ towerCone F).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [simplicialLeftConePoint_towerCone]
      rfl
    have htopEq : F.app (op ⦋0⦌) postnikovTopVertex.{1} =
        F.app (op ⦋0⦌) (postnikovNatVertex.{1} 0) :=
      nerveEquiv.injective (hApex.symm.trans hApexEq)
    intro n
    apply isLocalizationMorphism_of_eq_boolNerve n
    change F.app (op ⦋0⦌) ((postnikovTopToNatEdge.{1} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      F.app (op ⦋0⦌) ((postnikovTopToNatEdge.{1} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    rw [postnikovTopToNatEdge, postnikovIndexEdge_zero, postnikovIndexEdge_one]
    exact htopEq.trans (hnat n).symm

/-- **Unconditional convergence of Postnikov towers in `nerve (ULift.{1} Bool)`** via our
HTT Proposition 5.5.6.26 for presentable ∞-categories. -/
private theorem hasConvergentPostnikovTowers_boolNerve :
    HasConvergentPostnikovTowers BoolNerve :=
  (IsPresentableQuasicategory.hasConvergentPostnikovTowers_iff_postnikovCriterion.{0, 0}
    isPresentableQuasicategory_boolNerve).2 postnikovCriterion_boolNerve

/-- The order-reversing map `(WithTop (ULift.{1} ℕ))ᵒᵖ ⥤ ULift.{1} Bool` sending `∞ ↦ false` and
every finite stage `n ↦ true`. -/
private def nonconstantBoolFunctor : (postnikovPoset.{1})ᵒᵖ ⥤ ULift.{1} Bool where
  obj x := match x.unop with
    | none => ULift.up false
    | some _ => ULift.up true
  map {x y} f := by
    have h : y.unop ≤ x.unop := leOfHom f.unop
    cases hx : x.unop with
    | none =>
      cases hy : y.unop with
      | none => exact homOfLE le_rfl
      | some n => exact homOfLE (show (false : Bool) ≤ true by decide)
    | some m =>
      cases hy : y.unop with
      | none =>
        rw [hx, hy] at h
        exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
      | some n => exact homOfLE le_rfl

/-- The strictly non-constant tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ nerve (ULift.{1} Bool)` with
`F(∞) = false` and `F(n) = true` for all `n : ℕ`. -/
private def nonconstantBoolTower : postnikovIndex.{1} ⟶ BoolNerve :=
  (nerveOpIso postnikovPoset.{1}).inv ≫ nerveMap nonconstantBoolFunctor

private theorem nonconstantBoolTower_top :
    nonconstantBoolTower.app (op ⦋0⦌) postnikovTopVertex.{1} =
      ComposableArrows.mk₀ (ULift.up false) := by
  change (nerveMap nonconstantBoolFunctor).app (op ⦋0⦌)
    ((nerveOpIso postnikovPoset.{1}).inv.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (ComposableArrows.mk₀ (⊤ : postnikovPoset.{1})))) = _
  rw [nerveOpIso_inv_app]
  apply ComposableArrows.ext₀
  rfl

private theorem nonconstantBoolTower_nat (n : ℕ) :
    nonconstantBoolTower.app (op ⦋0⦌) (postnikovNatVertex.{1} n) =
      ComposableArrows.mk₀ (ULift.up true) := by
  change (nerveMap nonconstantBoolFunctor).app (op ⦋0⦌)
    ((nerveOpIso postnikovPoset.{1}).inv.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (ComposableArrows.mk₀ ((ULift.up n : ULift.{1} ℕ) : postnikovPoset.{1})))) = _
  rw [nerveOpIso_inv_app]
  apply ComposableArrows.ext₀
  rfl

/-- **Concrete moving witness in `nerve (ULift.{1} Bool)`**:
1. `nerve (ULift.{1} Bool)` is presentable and has convergent Postnikov towers (unconditionally
   via HTT Proposition 5.5.6.26).
2. Every Postnikov tower in `nerve (ULift.{1} Bool)` is a limit diagram (via HTT Remark 5.5.6.25).
3. The constant tower at `true` is both a Postnikov tower and a limit tower.
4. The strictly non-constant tower `nonconstantBoolTower` (`∞ ↦ false`, `n ↦ true`) has a
   Postnikov underlying pretower, yet fails both `IsLimitTower` and `IsPostnikovTower`. -/
example :
    HasConvergentPostnikovTowers BoolNerve ∧
    (∀ F : postnikovIndex.{1} ⟶ BoolNerve, IsPostnikovTower F → IsLimitTower F) ∧
    (IsPostnikovTower (SSet.const (ComposableArrows.mk₀ (ULift.up true)) :
        postnikovIndex.{1} ⟶ BoolNerve) ∧
      IsLimitTower (SSet.const (ComposableArrows.mk₀ (ULift.up true)) :
        postnikovIndex.{1} ⟶ BoolNerve)) ∧
    (nonconstantBoolTower.app (op ⦋0⦌) postnikovTopVertex.{1} ≠
      nonconstantBoolTower.app (op ⦋0⦌) (postnikovNatVertex.{1} 0)) ∧
    IsPostnikovPretower (pretowerIndexIncl.{1} ≫ nonconstantBoolTower) ∧
    ¬ IsLimitTower nonconstantBoolTower ∧
    ¬ IsPostnikovTower nonconstantBoolTower := by
  have hConv := hasConvergentPostnikovTowers_boolNerve
  have hRem : ∀ F : postnikovIndex.{1} ⟶ BoolNerve, IsPostnikovTower F → IsLimitTower F :=
    fun _ hF ↦ IsPresentableQuasicategory.isLimitTower_of_hasConvergentPostnikovTowers.{0, 0}
      isPresentableQuasicategory_boolNerve hConv hF
  have hConstPost : IsPostnikovTower (SSet.const (ComposableArrows.mk₀ (ULift.up true)) :
      postnikovIndex.{1} ⟶ BoolNerve) :=
    (PostnikovTowers.isPostnikovTower_const_iff _).2 (isTruncatedObject_boolNerve 0 _)
  have hNe : nonconstantBoolTower.app (op ⦋0⦌) postnikovTopVertex.{1} ≠
      nonconstantBoolTower.app (op ⦋0⦌) (postnikovNatVertex.{1} 0) := by
    rw [nonconstantBoolTower_top, nonconstantBoolTower_nat]
    intro h
    have h' := congrArg (fun x : BoolNerve _⦋0⦌ ↦ (x.obj 0).down) h
    exact Bool.false_ne_true h'
  have hPre : IsPostnikovPretower (pretowerIndexIncl.{1} ≫ nonconstantBoolTower) := by
    intro n
    apply isLocalizationMorphism_of_eq_boolNerve n
    change nonconstantBoolTower.app (op ⦋0⦌) (pretowerIndexIncl.{1}.app (op ⦋0⦌)
        ((PostnikovTowers.pretowerSuccEdge.{1} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
      nonconstantBoolTower.app (op ⦋0⦌) (pretowerIndexIncl.{1}.app (op ⦋0⦌)
        ((PostnikovTowers.pretowerSuccEdge.{1} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    rw [pretowerSuccEdge_app_zero, pretowerSuccEdge_app_one,
      PostnikovTowers.pretowerIndexIncl_app_vertex,
      PostnikovTowers.pretowerIndexIncl_app_vertex,
      nonconstantBoolTower_nat, nonconstantBoolTower_nat]
  have hNotPost : ¬ IsPostnikovTower nonconstantBoolTower := by
    intro hPost
    have hEq := eq_of_isLocalizationMorphism_boolNerve (hPost 0)
    change nonconstantBoolTower.app (op ⦋0⦌)
        ((postnikovTopToNatEdge.{1} 0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      nonconstantBoolTower.app (op ⦋0⦌)
        ((postnikovTopToNatEdge.{1} 0).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) at hEq
    rw [postnikovTopToNatEdge, postnikovIndexEdge_zero, postnikovIndexEdge_one] at hEq
    exact hNe hEq
  have hNotLim : ¬ IsLimitTower nonconstantBoolTower := by
    intro hLim
    exact hNotPost (((IsPresentableQuasicategory.hasConvergentPostnikovTowers_iff_postnikovCriterion.{0, 0}
      isPresentableQuasicategory_boolNerve).1 hConv nonconstantBoolTower).2 ⟨hLim, hPre⟩)
  exact ⟨hConv, hRem, ⟨hConstPost, hRem _ hConstPost⟩, hNe, hPre, hNotLim, hNotPost⟩

/-! ### 2. `spaces.{0}`: Remark 5.5.6.25 and Proposition 5.5.6.26 -/

/-- For the presentable ∞-category / ∞-topos `spaces.{0}`, every `τ≤k spaces.{0}` (`k ≥ -2`) is
reflective, every pretower admits a limit, Remark 5.5.6.25 holds unconditionally, and
Proposition 5.5.6.26 gives the full equivalence `HasConvergentPostnikovTowers ↔ PostnikovCriterion`
in both the presentable and ∞-topos forms. -/
example :
    (∀ k : ℤ, -2 ≤ k → IsReflectiveSubcategory (truncatedObjectProperty k spaces.{0})) ∧
    (∀ G : pretowerIndex.{1} ⟶ spaces.{0},
      ∃ c : simplicialLeftCone pretowerIndex.{1} ⟶ spaces.{0},
        simplicialLeftConeDiagram.app pretowerIndex.{1} ≫ c = G ∧ IsLimitDiagram c) ∧
    (HasConvergentPostnikovTowers spaces.{0} →
      ∀ F : postnikovIndex.{1} ⟶ spaces.{0}, IsPostnikovTower F → IsLimitTower F) ∧
    (HasConvergentPostnikovTowers spaces.{0} ↔ PostnikovCriterion spaces.{0}) :=
  ⟨fun _ hk ↦ IsPresentableQuasicategory.isReflectiveSubcategory_truncated.{0, 0}
      isPresentableQuasicategory_spaces.{0} hk,
   IsPresentableQuasicategory.exists_isLimitDiagram_pretower.{0, 0}
      isPresentableQuasicategory_spaces.{0},
   fun hConv _ hF ↦
     IsPresentableQuasicategory.isLimitTower_of_hasConvergentPostnikovTowers.{0, 0}
      isPresentableQuasicategory_spaces.{0} hConv hF,
   IsPresentableQuasicategory.hasConvergentPostnikovTowers_iff_postnikovCriterion.{0, 0}
      isPresentableQuasicategory_spaces.{0}⟩

/-- In `spaces.{0}`, HTT Lemma 7.2.1.11 gives a trivial Kan fibration and categorical
equivalence at `∞`, and every vertex extends to a Postnikov tower. -/
example :
    trivialKanFibrations (postnikovEvalTop spaces.{0}) ∧
    SSet.categoricalEquivalences (postnikovEvalTop spaces.{0}) ∧
    (∀ x : spaces.{0} _⦋0⦌,
      ∃ F : postnikovIndex.{1} ⟶ spaces.{0},
        IsPostnikovTower F ∧ F.app (op ⦋0⦌) postnikovTopVertex.{1} = x) :=
  ⟨IsPresentableQuasicategory.trivialKanFibrations_postnikovEvalTop.{0, 0}
      isPresentableQuasicategory_spaces.{0},
   IsPresentableQuasicategory.isCategoricalEquivalence_postnikovEvalTop.{0, 0}
      isPresentableQuasicategory_spaces.{0},
   IsPresentableQuasicategory.exists_postnikovTower_of_vertex.{0, 0}
      isPresentableQuasicategory_spaces.{0}⟩

/-! ### 3. `presheaves (Δ[1] : SSet.{0})`: Remark 5.5.6.25 and Proposition 5.5.6.26 -/

private theorem isInfinityTopos_arrowSpaces :
    IsInfinityTopos.{0, 1} (presheaves (Δ[1] : SSet.{0})) :=
  let : (presheaves (Δ[1] : SSet.{0})).Quasicategory := functorSimplicialSet_quasicategory _ _
  isInfinityTopos_of_iso_presheaves (Iso.refl _)

/-- For the non-trivial presheaf ∞-topos / presentable ∞-category `Fun(Δ[1]^op, spaces.{0})`,
both HTT Remark 5.5.6.25 and the full equivalence of HTT Proposition 5.5.6.26 hold
unconditionally. -/
example :
    letI := isInfinityTopos_arrowSpaces.connectivityAmbient.quasicategory
    (HasConvergentPostnikovTowers (presheaves (Δ[1] : SSet.{0})) →
      ∀ F : postnikovIndex.{1} ⟶ presheaves (Δ[1] : SSet.{0}),
        IsPostnikovTower F → IsLimitTower F) ∧
    (HasConvergentPostnikovTowers (presheaves (Δ[1] : SSet.{0})) ↔
      PostnikovCriterion (presheaves (Δ[1] : SSet.{0}))) := by
  let := isInfinityTopos_arrowSpaces.connectivityAmbient.quasicategory
  have hPres : IsPresentableQuasicategory.{0, 1} (presheaves (Δ[1] : SSet.{0})) :=
    isInfinityTopos_arrowSpaces.isPresentableQuasicategory
  exact ⟨fun hConv _ hF ↦
      IsPresentableQuasicategory.isLimitTower_of_hasConvergentPostnikovTowers.{0, 0} hPres hConv hF,
    isInfinityTopos_arrowSpaces.hasConvergentPostnikovTowers_iff_postnikovCriterion⟩

end

end HigherToposTheoryExamples.PresentablePostnikovConvergence
