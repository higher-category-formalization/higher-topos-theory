module

public import HigherToposTheory.Chapter5.LeftExactLimits
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Concrete positive and negative witnesses for HTT Remark 5.3.2.10

On the complete 4-element power-set Boolean lattice `Set (Fin 2)` and the 2-element chain `Bool`,
the nerve `nerve (Set (Fin 2))` is a quasicategory admitting `κ`-small limits for every cardinal
`κ`.

1. **Positive witness (`evalZeroFunctor`)**: Membership at `0 : Fin 2`,
   `s ↦ decide (0 ∈ s) : nerve (Set (Fin 2)) ⟶ nerve Bool`, is a genuine non-identity,
   non-isomorphic functor certified `IsKappaLeftExact` (and `IsLeftExact`) via
   `isKappaLeftExact_iff_preservesKappaSmallLimitDiagrams` and
   `isLeftExact_iff_isLimitDiagram_postcomp`. On the non-trivial pullback cospan
   `{0} ⟶ Set.univ ⟵ {1}` indexed by `Λ[2, 2]` with pullback apex `∅`, we verify preservation of
   both the cone `IsLimitDiagram` and the slice vertex `IsInfinityLimit`, together with
   preservation of H-final objects and `ℵ₀`-cofilteredness of point-undercategory pullbacks.
2. **Negative witness (`nonemptyFunctor`)**: The monotone disjunction functor
   `s ↦ decide (0 ∈ s) || decide (1 ∈ s) : nerve (Set (Fin 2)) ⟶ nerve Bool` preserves the final
   object `Set.univ` yet maps the pullback cone of `{0} ⟶ Set.univ ⟵ {1}` to a cone with apex
   `false` over `true ⟶ true ⟵ true` (whose meet in `Bool` is `true`). By
   `isLeftExact_iff_isLimitDiagram_postcomp`, `¬ IsLeftExact nonemptyFunctor`.
3. **Second negative witness (`constFalseFunctor`)**: The constant-`false` functor
   `nerve (Set (Fin 2)) ⟶ nerve Bool` fails to preserve the H-final top object `Set.univ`, so
   `¬ IsLeftExact constFalseFunctor`.
-/

public section

namespace HigherToposTheory.LeftExactLimitsExamples

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

noncomputable section

abbrev Lattice4 : Type := Set (Fin 2)
abbrev Source : SSet.{0} := nerve Lattice4
abbrev Target : SSet.{0} := nerve Bool

private def mkPosetCone {U : Type} [PartialOrder U] {K : SSet.{0}}
    (p : K ⟶ nerve U) (a : U) (ha : ∀ x : K _⦋0⦌, a ≤ posetNerveEval p x) :
    simplicialJoin (Δ[0] : SSet.{0}) K ⟶ nerve U :=
  (nervePosetJoinHomEquiv Δ[0] K U).symm ⟨(SSet.const (nerveEquiv.symm a), p), fun _ x ↦ by
    change nerveEquiv (nerveEquiv.symm a) ≤ posetNerveEval p x
    simpa only [Equiv.apply_symm_apply] using ha x⟩

private theorem mkPosetCone_base {U : Type} [PartialOrder U] {K : SSet.{0}}
    (p : K ⟶ nerve U) (a : U) (ha : ∀ x : K _⦋0⦌, a ≤ posetNerveEval p x) :
    simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ mkPosetCone p a ha = p :=
  nervePosetJoinHomEquiv_symm_inr _

private theorem mkPosetCone_apex {U : Type} [PartialOrder U] {K : SSet.{0}}
    (p : K ⟶ nerve U) (a : U) (ha : ∀ x : K _⦋0⦌, a ≤ posetNerveEval p x) :
    leftConeApex (mkPosetCone p a ha) = a := by
  change posetNerveEval (simplicialJoinInl (Δ[0] : SSet.{0}) K ≫ mkPosetCone p a ha)
    (stdSimplex.obj₀Equiv.symm 0) = a
  rw [mkPosetCone, nervePosetJoinHomEquiv_symm_inl]
  exact Equiv.apply_symm_apply _ _

/-- `nerve (Set (Fin 2))` admits all `κ`-small limits for every cardinal `κ`. -/
theorem hasKappaSmallLimits_source (κ : Cardinal.{0}) : HasKappaSmallLimits Source κ := by
  apply (hasKappaSmallLimits_iff_exists_isLimitDiagram Source κ).2
  intro K _ p
  let a : Lattice4 := sInf (Set.range (posetNerveEval (U := Lattice4) p))
  have ha : ∀ x : K _⦋0⦌, a ≤ posetNerveEval (U := Lattice4) p x := fun x ↦ sInf_le ⟨x, rfl⟩
  refine ⟨mkPosetCone p a ha, mkPosetCone_base p a ha,
    (isLimitDiagram_nerve_iff (U := Lattice4) _).2 ?_⟩
  rw [mkPosetCone_base, mkPosetCone_apex]
  exact isGLB_sInf _

/-! ### Positive witness: evaluation at `0 : Fin 2` on `nerve (Set (Fin 2)) ⟶ nerve Bool` -/

private def evalZero (s : Lattice4) : Bool :=
  by classical exact decide ((0 : Fin 2) ∈ s)

private theorem monotone_evalZero : Monotone evalZero := by
  intro s t hst
  classical
  unfold evalZero
  by_cases h0 : (0 : Fin 2) ∈ s
  · simp [h0, hst h0]
  · simp [h0]

/-- Evaluation at `0 : Fin 2` on nerves, a genuine non-identity and non-isomorphic functor. -/
def evalZeroFunctor : Source ⟶ Target :=
  nerveMap monotone_evalZero.functor

private theorem evalZeroFunctor_vertex (s : Lattice4) :
    evalZeroFunctor.app (op ⦋0⦌) (nerveEquiv.symm s) = nerveEquiv.symm (evalZero s) := by
  apply nerveEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- `evalZeroFunctor` is not an isomorphism (`∅` and `{1}` both map to `false`). -/
theorem not_isIso_evalZeroFunctor : ¬ IsIso evalZeroFunctor := by
  intro hIso
  have hBij : Function.Bijective (evalZeroFunctor.app (op ⦋0⦌)) :=
    (ConcreteCategory.isIso_iff_bijective (evalZeroFunctor.app (op ⦋0⦌))).1 inferInstance
  have hVal : evalZero (∅ : Lattice4) = evalZero ({1} : Lattice4) := by
    classical simp [evalZero]
  have hEq : evalZeroFunctor.app (op ⦋0⦌) (nerveEquiv.symm (∅ : Lattice4)) =
      evalZeroFunctor.app (op ⦋0⦌) (nerveEquiv.symm ({1} : Lattice4)) := by
    rw [evalZeroFunctor_vertex, evalZeroFunctor_vertex, hVal]
  have hSets : (∅ : Lattice4) = ({1} : Lattice4) :=
    nerveEquiv.symm.injective (hBij.1 hEq)
  have hMem : (1 : Fin 2) ∈ (∅ : Lattice4) := hSets ▸ Set.mem_singleton (1 : Fin 2)
  exact Set.notMem_empty _ hMem

private theorem isGLB_image_evalZero {S : Set Lattice4} {a : Lattice4} (ha : IsGLB S a) :
    IsGLB (evalZero '' S) (evalZero a) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact monotone_evalZero (ha.1 hs)
  · intro b hb
    cases b with
    | false => exact Bool.false_le _
    | true =>
      have h0s : ∀ s ∈ S, (0 : Fin 2) ∈ s := by
        intro s hs
        have hTrue : true ≤ evalZero s := hb ⟨s, hs, rfl⟩
        classical
        by_contra hNot
        have hFalse : evalZero s = false := by simp [evalZero, hNot]
        rw [hFalse] at hTrue
        exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hTrue)
      have hLow : ({0} : Lattice4) ∈ lowerBounds S := by
        intro s hs x hx
        rw [Set.mem_singleton_iff.1 hx]
        exact h0s s hs
      have h0a : (0 : Fin 2) ∈ a := ha.2 hLow (Set.mem_singleton _)
      classical
      simp [evalZero, h0a]

/-- Certified via `isKappaLeftExact_iff_preservesKappaSmallLimitDiagrams`: `evalZeroFunctor` is
`κ`-left exact for every regular cardinal `κ`. -/
theorem isKappaLeftExact_evalZeroFunctor {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    IsKappaLeftExact evalZeroFunctor κ := by
  apply (isKappaLeftExact_iff_preservesKappaSmallLimitDiagrams hκ
    (hasKappaSmallLimits_source κ) evalZeroFunctor).2
  intro K _ c hc
  have hGLB := (isLimitDiagram_nerve_iff (U := Lattice4) c).1 hc
  apply (isLimitDiagram_nerve_iff (U := Bool) (c ≫ evalZeroFunctor)).2
  have hApex : leftConeApex (U := Bool) (c ≫ evalZeroFunctor) =
      evalZero (leftConeApex (U := Lattice4) c) := rfl
  have hRange : Set.range (posetNerveEval (U := Bool)
      (simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ (c ≫ evalZeroFunctor))) =
      evalZero '' Set.range (posetNerveEval (U := Lattice4)
        (simplicialJoinInr (Δ[0] : SSet.{0}) K ≫ c)) := by
    ext b
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
  rw [hApex, hRange]
  exact isGLB_image_evalZero hGLB

/-- Certified via `isLeftExact_iff_isLimitDiagram_postcomp`: `evalZeroFunctor` is left exact. -/
theorem isLeftExact_evalZeroFunctor : IsLeftExact evalZeroFunctor := by
  apply (isLeftExact_iff_isLimitDiagram_postcomp
    (hasKappaSmallLimits_source Cardinal.aleph0.{0}) evalZeroFunctor).2
  intro K _ c hc
  exact (isKappaLeftExact_evalZeroFunctor Cardinal.isRegular_aleph0).isLimitDiagram_postcomp
    ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 ‹_›) hc

/-! ### Explicit non-trivial pullback cospan `{0} ⟶ Set.univ ⟵ {1}` -/

private def legOne : (Δ[1] : SSet.{0}) ⟶ Source :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (homOfLE (Set.subset_univ ({1} : Lattice4))))

private def legZero : (Δ[1] : SSet.{0}) ⟶ Source :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (homOfLE (Set.subset_univ ({0} : Lattice4))))

private theorem leg_target_eq :
    stdSimplex.δ (0 : Fin 2) ≫ legZero = stdSimplex.δ (0 : Fin 2) ≫ legOne := by
  apply SSet.yonedaEquiv.injective
  exact ComposableArrows.ext₀ rfl

/-- The cospan `{0} ⟶ Set.univ ⟵ {1}` indexed by `Λ[2, 2]`. -/
def cospanDiagram : (Λ[2, 2] : SSet.{0}) ⟶ Source :=
  SSet.horn₂₂.isPushout.desc legZero legOne leg_target_eq

private def hornVertex (j : Fin 3) : (Λ[2, 2] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm j, by simp [SSet.horn_obj_zero]⟩

private theorem cospanDiagram_eval_zero :
    posetNerveEval (U := Lattice4) cospanDiagram (hornVertex 0) = {0} := by
  have h := SSet.horn₂₂.isPushout.inl_desc legZero legOne leg_target_eq
  exact congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Source ↦
    posetNerveEval (U := Lattice4) f (stdSimplex.obj₀Equiv.symm 0)) h

private theorem cospanDiagram_eval_one :
    posetNerveEval (U := Lattice4) cospanDiagram (hornVertex 1) = {1} := by
  have h := SSet.horn₂₂.isPushout.inr_desc legZero legOne leg_target_eq
  exact congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Source ↦
    posetNerveEval (U := Lattice4) f (stdSimplex.obj₀Equiv.symm 0)) h

private theorem cospanDiagram_eval_two :
    posetNerveEval (U := Lattice4) cospanDiagram (hornVertex 2) = Set.univ := by
  have h := SSet.horn₂₂.isPushout.inl_desc legZero legOne leg_target_eq
  exact congrArg (fun f : (Δ[1] : SSet.{0}) ⟶ Source ↦
    posetNerveEval (U := Lattice4) f (stdSimplex.obj₀Equiv.symm 1)) h

/-- The pullback cone on `cospanDiagram` with apex `∅`. -/
def pullbackCone : simplicialJoin (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ⟶ Source :=
  mkPosetCone (U := Lattice4) cospanDiagram ∅ fun _ ↦ Set.empty_subset _

/-- The corresponding vertex of the Book overcategory `Source_{/cospanDiagram}`. -/
def pullbackVertex : (simplicialOvercategory cospanDiagram) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv cospanDiagram).symm
    ⟨pullbackCone, mkPosetCone_base (U := Lattice4) _ _ _⟩

/-- `pullbackCone` is a genuine limit diagram in `nerve (Set (Fin 2))`. -/
theorem isLimitDiagram_pullbackCone : IsLimitDiagram pullbackCone := by
  apply (isLimitDiagram_nerve_iff (U := Lattice4) pullbackCone).2
  rw [show simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ≫ pullbackCone = cospanDiagram
      from mkPosetCone_base (U := Lattice4) _ _ _,
    show leftConeApex (U := Lattice4) pullbackCone = ∅
      from mkPosetCone_apex (U := Lattice4) _ _ _]
  refine ⟨fun _ _ ↦ Set.empty_subset _, ?_⟩
  intro b hb x hx
  have h0 : b ⊆ {0} := cospanDiagram_eval_zero ▸ hb ⟨hornVertex 0, rfl⟩
  have h1 : b ⊆ {1} := cospanDiagram_eval_one ▸ hb ⟨hornVertex 1, rfl⟩
  have hx0 : x = 0 := Set.mem_singleton_iff.1 (h0 hx)
  have hx1 : x = 1 := Set.mem_singleton_iff.1 (h1 hx)
  exact absurd (hx0.symm.trans hx1) (by decide)

/-- `pullbackVertex` is a slice `IsInfinityLimit` of `cospanDiagram`. -/
theorem isInfinityLimit_pullbackVertex : IsInfinityLimit cospanDiagram pullbackVertex := by
  rw [isInfinityLimit_iff_isLimitDiagram, pullbackVertex, Equiv.apply_symm_apply]
  exact isLimitDiagram_pullbackCone

/-- `evalZeroFunctor` preserves the pullback cone `IsLimitDiagram`, the slice `IsInfinityLimit`,
the H-final top object `Set.univ`, and `ℵ₀`-cofilteredness of point-undercategory pullbacks. -/
theorem evalZeroFunctor_preserves_pullback_and_final :
    IsLimitDiagram (pullbackCone ≫ evalZeroFunctor) ∧
      IsInfinityLimit (cospanDiagram ≫ evalZeroFunctor)
        ((simplicialOvercategoryPostcomp cospanDiagram evalZeroFunctor).app (op ⦋0⦌)
          pullbackVertex) ∧
      SimplicialMap.IsHFinal
        (evalZeroFunctor.app (op ⦋0⦌) (nerveEquiv.symm (Set.univ : Lattice4))) ∧
      IsKappaCofiltered
        (pullback evalZeroFunctor
          (simplicialUndercategoryProjection
            (SSet.const (nerveEquiv.symm false) : (Δ[0] : SSet.{0}) ⟶ Target)))
        Cardinal.aleph0.{0} := by
  have hFinite : HasCardinalLT (Λ[2, 2] : SSet.{0}).N Cardinal.aleph0.{0} :=
    (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff (Λ[2, 2] : SSet.{0})).2
      inferInstance
  have hTop : SimplicialMap.IsHFinal (X := Source) (nerveEquiv.symm (Set.univ : Lattice4)) :=
    SimplicialMap.isHFinal_nerve_of_forall_le (A := Lattice4) Set.subset_univ
  exact ⟨isLeftExact_evalZeroFunctor.isLimitDiagram_postcomp hFinite isLimitDiagram_pullbackCone,
    isLeftExact_evalZeroFunctor.isInfinityLimit_postcomp hFinite isInfinityLimit_pullbackVertex,
    isLeftExact_evalZeroFunctor.isHFinal_image hTop,
    isLeftExact_evalZeroFunctor.isKappaCofiltered_pullback_simplicialUndercategoryProjection _⟩

/-! ### Negative witness 1: monotone disjunction `nonemptyFunctor` fails binary pullbacks -/

private def isNonemptySet (s : Lattice4) : Bool :=
  by classical exact decide ((0 : Fin 2) ∈ s) || decide ((1 : Fin 2) ∈ s)

private theorem monotone_isNonemptySet : Monotone isNonemptySet := by
  intro s t hst
  classical
  unfold isNonemptySet
  cases h0 : decide ((0 : Fin 2) ∈ s) <;> cases h1 : decide ((1 : Fin 2) ∈ s)
  · exact Bool.false_le _
  · have hm : (1 : Fin 2) ∈ t := hst (of_decide_eq_true h1)
    simp [hm]
  · have hm : (0 : Fin 2) ∈ t := hst (of_decide_eq_true h0)
    simp [hm]
  · have hm : (0 : Fin 2) ∈ t := hst (of_decide_eq_true h0)
    simp [hm]

/-- The monotone non-emptiness functor `nerve (Set (Fin 2)) ⟶ nerve Bool`. -/
def nonemptyFunctor : Source ⟶ Target :=
  nerveMap monotone_isNonemptySet.functor

/-- `nonemptyFunctor` preserves the H-final top object `Set.univ ↦ true`. -/
theorem isHFinal_nonemptyFunctor_top :
    SimplicialMap.IsHFinal
      (nonemptyFunctor.app (op ⦋0⦌) (nerveEquiv.symm (Set.univ : Lattice4))) := by
  have hVal : isNonemptySet (Set.univ : Lattice4) = true := by
    classical simp [isNonemptySet]
  have hEq : nonemptyFunctor.app (op ⦋0⦌) (nerveEquiv.symm (Set.univ : Lattice4)) =
      nerveEquiv.symm true := by
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply, ← hVal]
    rfl
  rw [hEq]
  exact SimplicialMap.isHFinal_nerve_of_forall_le Bool.le_true

/-- `nonemptyFunctor` does not preserve `pullbackCone`. -/
theorem not_isLimitDiagram_pullbackCone_nonemptyFunctor :
    ¬ IsLimitDiagram (pullbackCone ≫ nonemptyFunctor) := by
  intro hLim
  have hGLB := (isLimitDiagram_nerve_iff (U := Bool) (pullbackCone ≫ nonemptyFunctor)).1 hLim
  have hApex : leftConeApex (U := Bool) (pullbackCone ≫ nonemptyFunctor) = false := by
    change isNonemptySet (leftConeApex (U := Lattice4) pullbackCone) = false
    rw [show leftConeApex (U := Lattice4) pullbackCone = ∅
      from mkPosetCone_apex (U := Lattice4) _ _ _]
    classical simp [isNonemptySet]
  rw [hApex] at hGLB
  have hTrueLower : true ∈ lowerBounds
      (Set.range (posetNerveEval (U := Bool)
        (simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ≫
          (pullbackCone ≫ nonemptyFunctor)))) := by
    rintro b ⟨v, rfl⟩
    rw [← Category.assoc,
      show simplicialJoinInr (Δ[0] : SSet.{0}) (Λ[2, 2] : SSet.{0}) ≫ pullbackCone = cospanDiagram
        from mkPosetCone_base (U := Lattice4) _ _ _]
    obtain ⟨j, hj⟩ := (stdSimplex.obj₀Equiv (n := 2)).symm.surjective v.val
    have hv : v = hornVertex j := Subtype.ext hj.symm
    subst hv
    fin_cases j
    · change true ≤ isNonemptySet (posetNerveEval (U := Lattice4) cospanDiagram (hornVertex 0))
      rw [cospanDiagram_eval_zero]; classical simp [isNonemptySet]
    · change true ≤ isNonemptySet (posetNerveEval (U := Lattice4) cospanDiagram (hornVertex 1))
      rw [cospanDiagram_eval_one]; classical simp [isNonemptySet]
    · change true ≤ isNonemptySet (posetNerveEval (U := Lattice4) cospanDiagram (hornVertex 2))
      rw [cospanDiagram_eval_two]; classical simp [isNonemptySet]
  have hBad : true ≤ false := hGLB.2 hTrueLower
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hBad)

/-- Certified via `isLeftExact_iff_isLimitDiagram_postcomp`: `nonemptyFunctor` is not left exact,
even though it preserves the final object. -/
theorem not_isLeftExact_nonemptyFunctor : ¬ IsLeftExact nonemptyFunctor := by
  rw [isLeftExact_iff_isLimitDiagram_postcomp (hasKappaSmallLimits_source Cardinal.aleph0.{0})]
  intro hPres
  exact not_isLimitDiagram_pullbackCone_nonemptyFunctor
    (hPres (K := (Λ[2, 2] : SSet.{0})) inferInstance isLimitDiagram_pullbackCone)

/-! ### Negative witness 2: constant-bottom `constFalseFunctor` fails the final object -/

/-- The constant-`false` functor `nerve (Set (Fin 2)) ⟶ nerve Bool`. -/
def constFalseFunctor : Source ⟶ Target :=
  nerveMap (Monotone.functor (f := fun _ : Lattice4 ↦ false) fun _ _ _ ↦ le_rfl)

/-- Certified via `IsKappaLeftExact.isHFinal_image`: `constFalseFunctor` is not left exact because
it maps the H-final vertex `Set.univ` to `false`, which is not H-final in `nerve Bool`. -/
theorem not_isLeftExact_constFalseFunctor : ¬ IsLeftExact constFalseFunctor := by
  intro hLex
  have hTop : SimplicialMap.IsHFinal (X := Source) (nerveEquiv.symm (Set.univ : Lattice4)) :=
    SimplicialMap.isHFinal_nerve_of_forall_le (A := Lattice4) Set.subset_univ
  have hImg : SimplicialMap.IsHFinal
      (constFalseFunctor.app (op ⦋0⦌) (nerveEquiv.symm (Set.univ : Lattice4))) :=
    hLex.isHFinal_image hTop
  have hEq : constFalseFunctor.app (op ⦋0⦌) (nerveEquiv.symm (Set.univ : Lattice4)) =
      nerveEquiv.symm false := by
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hEq, SimplicialMap.isHFinal_nerve_iff_nonempty_isTerminal] at hImg
  obtain ⟨hTerm⟩ := hImg
  have hBad : true ≤ false := leOfHom (hTerm.from true)
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hBad)

end

end HigherToposTheory.LeftExactLimitsExamples
