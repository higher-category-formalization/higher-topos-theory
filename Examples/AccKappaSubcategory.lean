module

public import HigherToposTheory.Chapter5.AccKappaSubcategory
public import Mathlib.Data.ENat.Lattice
import HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import HigherToposTheory.Chapter6.ZeroToposClassification
import Mathlib.Order.CompleteLattice.Basic

/-!
# Discriminating examples for `Acc_κ` and `Acc` (HTT Definition 5.4.2.14)

We instantiate `accKappa.{0} Cardinal.aleph0` and `acc.{0}` inside `largeCatInfinity.{0}` on two
distinct non-discrete `ℵ₀`-accessible ∞-categories:

1. **Positive objects & morphism (`accKappa ℵ₀` and `acc`)**:
   - `nerve (ULift.{1} Bool)` (the walking arrow) and `nerve (ULift.{1} ℕ∞)` (the infinite
     complete linear order `WithTop ℕ`) are distinct `ℵ₀`-accessible ∞-categories, hence distinct
     vertices of `accKappa.{0} Cardinal.aleph0` and `acc.{0}`.
   - The inclusion `inclFun : nerve (ULift.{1} Bool) ⟶ nerve (ULift.{1} ℕ∞)` (`false ↦ 0, true ↦ 1`)
     is `ℵ₀`-continuous and preserves `ℵ₀`-compact objects, hence yields an edge of
     `accKappa.{0} Cardinal.aleph0` (and of `acc.{0}`).
2. **Negative Control A — fails compact preservation while `ℵ₀`-continuous (`accKappa ℵ₀ < acc`)**:
   - `constTopFun : nerve (ULift.{1} Bool) ⟶ nerve (ULift.{1} ℕ∞)` (constant at `⊤`) is
     `ℵ₀`-continuous, hence lies in `acc.{0}`.
   - However, `false` is `ℵ₀`-compact in `nerve (ULift.{1} Bool)` while `⊤` is not `ℵ₀`-compact
     in `nerve (ULift.{1} ℕ∞)`, so `constTopFun` does not lie in `accKappa.{0} Cardinal.aleph0`.
   - In particular, `accKappa.{0} Cardinal.aleph0 < acc.{0}` is a strict inclusion.
3. **Negative Control B — fails `ℵ₀`-continuity while preserving `ℵ₀`-compact objects**:
   - `stepTopFun : nerve (ULift.{1} ℕ∞) ⟶ nerve (ULift.{1} Bool)` (`n ↦ false`, `⊤ ↦ true`)
     preserves all `ℵ₀`-compact objects (every object of `nerve (ULift.{1} Bool)` is `ℵ₀`-compact),
     but fails to preserve the `ℵ₀`-filtered colimit `⨆ n : ℕ, (n : ℕ∞) = ⊤`, so it does not lie
     in `accKappa.{0} Cardinal.aleph0`.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.AccKappaSubcategory

noncomputable section

abbrev BoolPoset : Type 1 := ULift.{1, 0} Bool
private abbrev NatPoset : Type 1 := ULift.{1, 0} ℕ
abbrev ENatPoset : Type 1 := ULift.{1, 0} ℕ∞

abbrev cBool : SmallQuasicategory.{1} := ⟨nerve BoolPoset, inferInstance⟩
abbrev cENat : SmallQuasicategory.{1} := ⟨nerve ENatPoset, inferInstance⟩

abbrev vBool : largeCatInfinity.{0} _⦋0⦌ := catInfinity.vertexEquiv.symm cBool
abbrev vENat : largeCatInfinity.{0} _⦋0⦌ := catInfinity.vertexEquiv.symm cENat

/-! ### Elementary poset-nerve helpers -/

private theorem nonempty_of_isKappaFiltered {K : SSet.{1}} {κ : Cardinal.{0}}
    (hK : IsKappaFiltered K κ) : Nonempty (K _⦋0⦌) := by
  let E : SSet.{1} := (⊥ : SSet.Subcomplex K).toSSet
  have hEmpty : IsEmpty E.N :=
    ⟨fun s ↦ (show s.simplex.1 ∈ (∅ : Set _) from s.simplex.2)⟩
  have hCard : HasCardinalLT E.N κ := by
    rw [HasCardinalLT]
    have h0 : Cardinal.mk E.N = 0 := Cardinal.mk_eq_zero E.N
    rw [h0, Cardinal.lift_zero]
    have hPos : (0 : Cardinal.{0}) < κ := lt_of_lt_of_le Cardinal.aleph0_pos hK.2.1.aleph0_le
    have h2 : Cardinal.lift.{1, 0} (0 : Cardinal.{0}) < Cardinal.lift.{1, 0} κ :=
      Cardinal.lift_lt.2 hPos
    rwa [Cardinal.lift_zero] at h2
  obtain ⟨g, _⟩ := hK.2.2 hCard (⊥ : SSet.Subcomplex K).ι
  exact ⟨g.app (op ⦋0⦌) (simplicialRightConeVertex E)⟩

private theorem nerveMap_orderHom_app_zero {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (x : P) :
    (nerveMap (f.monotone.functor : P ⥤ Q)).app (op ⦋0⦌) (ComposableArrows.mk₀ x) =
      ComposableArrows.mk₀ (f x) :=
  nerveMap_app_mk₀ (f.monotone.functor : P ⥤ Q) x

private theorem posetNerveEval_comp_nerveMap {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    {K : SSet.{1}} (p : K ⟶ nerve P) (f : P →o Q) (k : K _⦋0⦌) :
    posetNerveEval (p ≫ nerveMap (f.monotone.functor : P ⥤ Q)) k = f (posetNerveEval p k) := by
  change nerveEquiv ((nerveMap (f.monotone.functor : P ⥤ Q)).app (op ⦋0⦌) (p.app (op ⦋0⦌) k)) = _
  have hp : p.app (op ⦋0⦌) k = ComposableArrows.mk₀ (posetNerveEval p k) :=
    (Equiv.symm_apply_apply nerveEquiv _).symm
  rw [hp, nerveMap_orderHom_app_zero]
  exact Equiv.apply_symm_apply nerveEquiv _

private theorem posetNerveEval_comp_comp_nerveMap {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    {K L : SSet.{1}} (i : K ⟶ L) (c : L ⟶ nerve P) (f : P →o Q) (k : K _⦋0⦌) :
    posetNerveEval (i ≫ c ≫ nerveMap (f.monotone.functor : P ⥤ Q)) k =
      f (posetNerveEval (i ≫ c) k) := by
  rw [← Category.assoc]
  exact posetNerveEval_comp_nerveMap (i ≫ c) f k

private theorem rightConeApex_comp_nerveMap {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    {K : SSet.{1}} (c : simplicialRightCone K ⟶ nerve P) (f : P →o Q) :
    rightConeApex (c ≫ nerveMap (f.monotone.functor : P ⥤ Q)) = f (rightConeApex c) := by
  change posetNerveEval (simplicialRightConePoint.app K ≫ c ≫
      nerveMap (f.monotone.functor : P ⥤ Q)) _ = _
  rw [← Category.assoc]
  exact posetNerveEval_comp_nerveMap (simplicialRightConePoint.app K ≫ c) f _

private theorem hasSmallKappaFilteredColimits_uliftCompleteLattice (P : Type 0) [CompleteLattice P] :
    HasSmallKappaFilteredColimits.{1, 0, 0} (nerve (ULift.{1, 0} P)) Cardinal.aleph0.{0} where
  quasicategory := inferInstance
  isRegular := Cardinal.isRegular_aleph0
  exists_colimit {K} _ _ p := by
    let s : ULift.{1, 0} P := ULift.up (sSup (ULift.down '' Set.range (posetNerveEval p)))
    let pt : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1, 0} P) := SSet.const (ComposableArrows.mk₀ s)
    have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦
      le_sSup ⟨posetNerveEval p y, ⟨y, rfl⟩, rfl⟩
    let c : simplicialRightCone K ⟶ nerve (ULift.{1, 0} P) :=
      (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) (ULift.{1, 0} P)).symm ⟨(p, pt), hLe⟩
    have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
      nervePosetJoinHomEquiv_symm_inl _
    have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
      nervePosetJoinHomEquiv_symm_inr _
    refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
      (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
    rw [hBase, hPoint]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact le_sSup ⟨posetNerveEval p y, ⟨y, rfl⟩, rfl⟩
    · intro b hb
      change sSup (ULift.down '' Set.range (posetNerveEval p)) ≤ b.down
      refine sSup_le ?_
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact hb ⟨y, rfl⟩

/-! ### Accessibility and compactness of `nerve (ULift Bool)` and `nerve (ULift ℕ∞)` -/

private theorem hasCardinalLT_bool : HasCardinalLT Bool Cardinal.aleph0.{0} := by
  rw [HasCardinalLT]
  exact Cardinal.lift_lt.2 (Cardinal.lt_aleph0_of_finite Bool)

private theorem isKappaAccessible_cBool :
    IsKappaAccessibleQuasicategory.{1, 0, 0} cBool.1 Cardinal.aleph0.{0} :=
  isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hasCardinalLT_bool
    (SSet.categoricalEquivalences.id_mem _)

private theorem isKappaCompactObject_cBool (x : (nerve BoolPoset) _⦋0⦌) :
    IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} x := by
  have hCard : HasCardinalLT BoolPoset Cardinal.aleph0.{0} :=
    hasCardinalLT_bool.of_injective ULift.down ULift.down_injective
  have hCol : HasKappaFilteredColimits (nerve BoolPoset) Cardinal.aleph0.{0} :=
    hasKappaFilteredColimits_nerve Cardinal.isRegular_aleph0 hCard
  exact isKappaCompactObject_of_smallPoset hCard hCol (SSet.categoricalEquivalences.id_mem _) x

private def leftAdjointNat (n : ℕ) : BoolPoset →o ENatPoset where
  toFun b := ULift.up (if b.down then (n : ℕ∞) else 0)
  monotone' a b hab := by
    change a.down ≤ b.down at hab
    change (if a.down then (n : ℕ∞) else 0) ≤ (if b.down then (n : ℕ∞) else 0)
    cases ha : a.down <;> cases hb : b.down
    · exact le_rfl
    · exact zero_le
    · rw [ha, hb] at hab; exact absurd hab (by decide)
    · exact le_rfl

private def rightAdjointNat (n : ℕ) : ENatPoset →o BoolPoset where
  toFun x := ULift.up (decide ((n : ℕ∞) ≤ x.down))
  monotone' x y hxy := by
    change decide ((n : ℕ∞) ≤ x.down) ≤ decide ((n : ℕ∞) ≤ y.down)
    by_cases h : (n : ℕ∞) ≤ x.down
    · have hy : (n : ℕ∞) ≤ y.down := le_trans h hxy
      simp [h, hy]
    · simp [h]

private theorem galoisConnection_nat (n : ℕ) :
    GaloisConnection (leftAdjointNat n) (rightAdjointNat n) := by
  intro b x
  change (if b.down then (n : ℕ∞) else 0) ≤ x.down ↔ b.down ≤ decide ((n : ℕ∞) ≤ x.down)
  cases b.down
  · simp
  · by_cases h : (n : ℕ∞) ≤ x.down <;> simp [h]

set_option backward.isDefEq.respectTransparency false in
private theorem isSmallKappaContinuous_rightAdjointNat (n : ℕ) :
    IsSmallKappaContinuous.{1, 0, 0} (nerveMap ((rightAdjointNat n).monotone.functor : ENatPoset ⥤ BoolPoset))
      Cardinal.aleph0.{0} where
  domain := hasSmallKappaFilteredColimits_uliftCompleteLattice ℕ∞
  codomain := inferInstance
  preserves_colimit {K} _ hK c hc := by
    have hLUB := (isColimitDiagram_nerve_iff c).1 hc
    refine (isColimitDiagram_nerve_iff
      (c ≫ nerveMap ((rightAdjointNat n).monotone.functor : ENatPoset ⥤ BoolPoset))).2 ?_
    rw [rightConeApex_comp_nerveMap]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      rw [posetNerveEval_comp_comp_nerveMap _ c (rightAdjointNat n) k]
      exact (rightAdjointNat n).monotone (hLUB.1 ⟨k, rfl⟩)
    · intro b hb
      change decide ((n : ℕ∞) ≤ (rightConeApex c).down) ≤ b.down
      cases hbVal : b.down
      · by_contra hNot
        have hGe : (n : ℕ∞) ≤ (rightConeApex c).down := by
          by_contra hLt
          exact hNot (by simp [hLt])
        cases n with
        | zero =>
          obtain ⟨k₀⟩ := nonempty_of_isKappaFiltered hK
          have hk₀ := hb ⟨k₀, rfl⟩
          rw [posetNerveEval_comp_comp_nerveMap _ c (rightAdjointNat 0) k₀] at hk₀
          change decide ((0 : ℕ∞) ≤ _) ≤ b.down at hk₀
          rw [hbVal, decide_eq_true (zero_le)] at hk₀
          exact absurd hk₀ (by decide)
        | succ m =>
          have hUp : ULift.up (m : ℕ∞) ∈ upperBounds
              (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c))) := by
            rintro _ ⟨k, rfl⟩
            have hk := hb ⟨k, rfl⟩
            rw [posetNerveEval_comp_comp_nerveMap _ c (rightAdjointNat (m + 1)) k] at hk
            change decide (((m + 1 : ℕ) : ℕ∞) ≤
              (posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k).down) ≤ b.down at hk
            rw [hbVal] at hk
            have hNotGe : ¬ (((m + 1 : ℕ) : ℕ∞) ≤
                (posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k).down) := by
              intro h
              rw [decide_eq_true h] at hk
              exact absurd hk (by decide)
            have hLt : (posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k).down <
                ((m + 1 : ℕ) : ℕ∞) := not_le.1 hNotGe
            obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hLt)
            change (posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k).down ≤ (m : ℕ∞)
            rw [← hr] at hLt ⊢
            exact Nat.cast_le.2 (Nat.lt_succ_iff.1 (Nat.cast_lt.1 hLt))
          have hLe : (rightConeApex c).down ≤ (m : ℕ∞) := hLUB.2 hUp
          have hBad : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans hGe hLe
          exact Nat.not_succ_le_self m (Nat.cast_le.1 hBad)
      · exact Bool.le_true _

private theorem isKappaCompactObject_cENat_nat (n : ℕ) :
    IsKappaCompactObject.{1, 0, 0} (C := nerve ENatPoset) Cardinal.aleph0.{0}
      (ComposableArrows.mk₀ (ULift.up (n : ℕ∞))) := by
  have hAdj : IsQuasicategoryLeftAdjoint
      (nerveMap ((leftAdjointNat n).monotone.functor : BoolPoset ⥤ ENatPoset))
      (nerveMap ((rightAdjointNat n).monotone.functor : ENatPoset ⥤ BoolPoset)) :=
    isQuasicategoryLeftAdjoint_nerveMap (galoisConnection_nat n).adjunction
  have hImg := hAdj.isKappaCompactObject_image (isSmallKappaContinuous_rightAdjointNat n)
    (isKappaCompactObject_cBool (ComposableArrows.mk₀ (ULift.up true)))
  have hEq : (nerveMap ((leftAdjointNat n).monotone.functor : BoolPoset ⥤ ENatPoset)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (ULift.up true)) = ComposableArrows.mk₀ (ULift.up (n : ℕ∞)) :=
    nerveMap_orderHom_app_zero (leftAdjointNat n) (ULift.up true)
  rwa [hEq] at hImg

private def natToENat : NatPoset →o ENatPoset where
  toFun n := ULift.up (n.down : ℕ∞)
  monotone' _ _ h := by
    change (_ : ℕ∞) ≤ _
    exact Nat.cast_le.2 h

private def natToENatFunctor : NatPoset ⥤ ENatPoset := natToENat.monotone.functor

private abbrev natToENatMap : nerve NatPoset ⟶ nerve ENatPoset := nerveMap natToENatFunctor

private theorem isKappaFiltered_natPoset :
    IsKappaFiltered (nerve NatPoset) Cardinal.aleph0.{0} := by
  refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun B hB ↦ ?_
  have hFin : B.Finite := by
    rw [HasCardinalLT] at hB
    have hLt : Cardinal.mk B < Cardinal.aleph0.{1} := by
      simpa only [Cardinal.lift_id', Cardinal.lift_aleph0] using hB
    exact Cardinal.lt_aleph0_iff_set_finite.1 hLt
  let s : Finset ℕ := hFin.toFinset.image ULift.down
  refine ⟨ULift.up (s.sup id), fun b hb ↦ ?_⟩
  change b.down ≤ s.sup id
  exact Finset.le_sup (f := id) (Finset.mem_image.2 ⟨b, hFin.mem_toFinset.2 hb, rfl⟩)

private def natColimitCone : simplicialRightCone (nerve NatPoset) ⟶ nerve ENatPoset :=
  (nervePosetJoinHomEquiv (nerve NatPoset) (Δ[0] : SSet.{1}) ENatPoset).symm
    ⟨(nerveMap natToENatFunctor, SSet.const (ComposableArrows.mk₀ (ULift.up (⊤ : ℕ∞)))),
      fun _ _ ↦ le_top⟩

private theorem natColimitCone_base :
    simplicialRightConeDiagram.app (nerve NatPoset) ≫ natColimitCone =
      nerveMap natToENatFunctor :=
  nervePosetJoinHomEquiv_symm_inl _

private theorem natColimitCone_point :
    simplicialRightConePoint.app (nerve NatPoset) ≫ natColimitCone =
      SSet.const (ComposableArrows.mk₀ (ULift.up (⊤ : ℕ∞))) :=
  nervePosetJoinHomEquiv_symm_inr _

private theorem isColimitDiagram_natColimitCone : IsColimitDiagram natColimitCone := by
  refine (isColimitDiagram_nerve_iff natColimitCone).2 ?_
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app (nerve NatPoset) ≫
      natColimitCone)))
    (posetNerveEval (simplicialRightConePoint.app (nerve NatPoset) ≫ natColimitCone)
      (stdSimplex.obj₀Equiv.symm 0))
  rw [natColimitCone_base, natColimitCone_point]
  refine ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
  change (⊤ : ℕ∞) ≤ b.down
  by_contra hNot
  have hNeTop : b.down ≠ ⊤ := fun hEq ↦ hNot (by rw [hEq])
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hNeTop
  have hStep : posetNerveEval natToENatMap
      (ComposableArrows.mk₀ (ULift.up (m + 1))) ≤ b :=
    hb ⟨ComposableArrows.mk₀ (ULift.up (m + 1)), rfl⟩
  have hVal : posetNerveEval natToENatMap
      (ComposableArrows.mk₀ (ULift.up (m + 1))) = ULift.up ((m + 1 : ℕ) : ℕ∞) := rfl
  rw [hVal] at hStep
  change ((m + 1 : ℕ) : ℕ∞) ≤ b.down at hStep
  rw [← hm] at hStep
  exact Nat.not_succ_le_self m (Nat.cast_le.1 hStep)

private theorem isKappaAccessible_cENat :
    IsKappaAccessibleQuasicategory.{1, 0, 0} cENat.1 Cardinal.aleph0.{0} := by
  have hFF : natToENatFunctor.FullyFaithful :=
    { preimage := fun {a b} f ↦ by
        have h : natToENatFunctor.obj a ≤ natToENatFunctor.obj b := leOfHom f
        exact homOfLE (Nat.cast_le.1 (show (a.down : ℕ∞) ≤ (b.down : ℕ∞) from h))
      map_preimage := fun _ ↦ Subsingleton.elim _ _
      preimage_map := fun _ ↦ Subsingleton.elim _ _ }
  refine ⟨hasSmallKappaFilteredColimits_uliftCompleteLattice ℕ∞,
    nerve NatPoset, inferInstance, small_nerve_liftedPoset ℕ,
    nerveMap natToENatFunctor, isFullyFaithful_nerveMap hFF, ?_, ?_⟩
  · intro b
    obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective b
    change IsKappaCompactObject.{1, 0, 0} (C := nerve ENatPoset) Cardinal.aleph0.{0}
      ((nerveMap natToENatFunctor).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up n)))
    rw [nerveMap_app_mk₀ natToENatFunctor (ULift.up n)]
    exact isKappaCompactObject_cENat_nat n
  · intro x
    obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective x
    cases v with
    | top =>
      refine ⟨nerve NatPoset, small_nerve_liftedPoset ℕ, isKappaFiltered_natPoset,
        𝟙 (nerve NatPoset), natColimitCone, ?_, isColimitDiagram_natColimitCone, ?_⟩
      · rw [Category.id_comp, natColimitCone_base]
      · have hApex : natColimitCone.app (op ⦋0⦌) (simplicialRightConeVertex (nerve NatPoset)) =
            ComposableArrows.mk₀ (ULift.up (⊤ : ℕ∞)) :=
          (SSet.yonedaEquiv_comp (simplicialRightConePoint.app (nerve NatPoset))
            natColimitCone).symm.trans
            ((congrArg SSet.yonedaEquiv natColimitCone_point).trans (SSet.yonedaEquiv_const _))
        rw [hApex]
        exact ⟨Iso.refl _⟩
    | coe n =>
      let K : SSet.{1} := nerve (ULift.{1, 0} PUnit)
      have hK : IsKappaFiltered K Cardinal.aleph0.{0} :=
        (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2
          fun _ _ ↦ ⟨ULift.up PUnit.unit, fun _ _ ↦ le_rfl⟩
      let b : (nerve NatPoset) _⦋0⦌ := ComposableArrows.mk₀ (ULift.up n)
      let y : (nerve ENatPoset) _⦋0⦌ := ComposableArrows.mk₀ (ULift.up (n : ℕ∞))
      let c : simplicialRightCone K ⟶ nerve ENatPoset := SSet.const y
      have hCol : IsColimitDiagram c := by
        refine (isColimitDiagram_nerve_iff c).2 ?_
        refine ⟨?_, ?_⟩
        · rintro _ ⟨_, rfl⟩
          exact le_rfl
        · intro u hu
          exact hu ⟨ComposableArrows.mk₀ (ULift.up PUnit.unit), rfl⟩
      refine ⟨K, small_nerve_liftedPoset PUnit, hK, SSet.const b, c, ?_, hCol, ?_⟩
      · exact (SSet.comp_const _ _).trans
          ((congrArg (SSet.const (X := K)) (nerveMap_app_mk₀ natToENatFunctor (ULift.up n))).symm.trans
            (SSet.const_comp _ _).symm)
      · exact ⟨Iso.refl _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem not_isKappaCompactObject_top :
    ¬ IsKappaCompactObject.{1, 0, 0} (C := nerve ENatPoset) Cardinal.aleph0.{0}
      (ComposableArrows.mk₀ (ULift.up (⊤ : ℕ∞))) := by
  intro hTop
  let vTop : (nerve ENatPoset) _⦋0⦌ := ComposableArrows.mk₀ (ULift.up (⊤ : ℕ∞))
  let : FunctorToTypes.Small.{0} (nerve NatPoset) := small_nerve_liftedPoset ℕ
  obtain ⟨k, T, h₀, h₁⟩ := hTop.exists_triangle_along_filteredConeLeg isKappaFiltered_natPoset
    natColimitCone isColimitDiagram_natColimitCone natColimitCone_point (Edge.id vTop)
  have hd12 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
    congr 1; ext i; fin_cases i; rfl
  have hd02 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
    congr 1; ext i; fin_cases i; rfl
  have hLeg0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (SSet.const k) ≫ natColimitCone =
      SSet.const ((nerveMap natToENatFunctor).app (op ⦋0⦌) k) := by
    have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialRightConeDiagram.app (Δ[0] : SSet.{1}) := by
      apply (Iso.comp_inv_eq _).2
      have hδ : stdSimplex.δ (1 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
        congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
      exact hδ.trans (simplicialJoinStdIso_inl 0 0).symm
    rw [← Category.assoc, hInl, ← Category.assoc, ← simplicialRightConeDiagram.naturality,
      Category.assoc, natColimitCone_base]
    exact SSet.const_comp _ _
  let e : (nerve ENatPoset).Edge vTop ((nerveMap natToENatFunctor).app (op ⦋0⦌) k) :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hd12, Category.assoc, h₁,
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact (Edge.id vTop).src_eq)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hd02, Category.assoc, h₀,
          hLeg0, SSet.yonedaEquiv_const])
  have hLe : ULift.up (⊤ : ℕ∞) ≤
      nerveEquiv ((nerveMap natToENatFunctor).app (op ⦋0⦌) k) :=
    leOfHom (nerve.homEquiv e)
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective k
  change ULift.up (⊤ : ℕ∞) ≤
      nerveEquiv ((nerveMap natToENatFunctor).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up n))) at hLe
  rw [nerveMap_app_mk₀.{1, 1} natToENatFunctor (ULift.up n)] at hLe
  exact ENat.natCast_ne_top n (top_unique (show (⊤ : ℕ∞) ≤ (n : ℕ∞) from hLe))

/-! ### Three discriminating functors -/

def inclOrderHom : BoolPoset →o ENatPoset where
  toFun b := ULift.up (if b.down then (1 : ℕ∞) else 0)
  monotone' a b hab := by
    change a.down ≤ b.down at hab
    change (if a.down then (1 : ℕ∞) else 0) ≤ (if b.down then (1 : ℕ∞) else 0)
    cases ha : a.down <;> cases hb : b.down
    · exact le_rfl
    · exact zero_le
    · rw [ha, hb] at hab; exact absurd hab (by decide)
    · exact le_rfl

abbrev inclFun : cBool.1 ⟶ cENat.1 :=
  nerveMap (inclOrderHom.monotone.functor : BoolPoset ⥤ ENatPoset)

def constTopOrderHom : BoolPoset →o ENatPoset where
  toFun _ := ULift.up (⊤ : ℕ∞)
  monotone' _ _ _ := le_rfl

abbrev constTopFun : cBool.1 ⟶ cENat.1 :=
  nerveMap (constTopOrderHom.monotone.functor : BoolPoset ⥤ ENatPoset)

def stepTopOrderHom : ENatPoset →o BoolPoset where
  toFun x := ULift.up (decide (x.down = ⊤))
  monotone' x y hxy := by
    change decide (x.down = ⊤) ≤ decide (y.down = ⊤)
    by_cases hx : x.down = ⊤
    · have hy : y.down = ⊤ := top_unique (hx ▸ hxy)
      simp [hx, hy]
    · simp [hx]

abbrev stepTopFun : cENat.1 ⟶ cBool.1 :=
  nerveMap (stepTopOrderHom.monotone.functor : ENatPoset ⥤ BoolPoset)

/-! ### Main example theorems -/

set_option backward.isDefEq.respectTransparency false in
/-- **Positive witness**: `nerve (ULift Bool)` and `nerve (ULift ℕ∞)` are distinct `ℵ₀`-accessible
∞-categories, and `inclFun` (`false ↦ 0, true ↦ 1`) defines an edge in `accKappa ℵ₀` and `acc`. -/
theorem positive_accKappa_witness :
    vBool ∈ (accKappa.{0} Cardinal.aleph0.{0}).obj (op ⦋0⦌) ∧
    vENat ∈ (accKappa.{0} Cardinal.aleph0.{0}).obj (op ⦋0⦌) ∧
    vBool ≠ vENat ∧
    (catInfinity.edgeOfFunctor inclFun).edge ∈ (accKappa.{0} Cardinal.aleph0.{0}).obj (op ⦋1⦌) ∧
    (catInfinity.edgeOfFunctor inclFun).edge ∈ acc.{0}.obj (op ⦋1⦌) := by
  have hBoolV : vBool ∈ (accKappa.{0} Cardinal.aleph0.{0}).obj (op ⦋0⦌) := by
    rw [mem_accKappa_vertex_iff, Equiv.apply_symm_apply]
    exact isKappaAccessible_cBool
  have hENatV : vENat ∈ (accKappa.{0} Cardinal.aleph0.{0}).obj (op ⦋0⦌) := by
    rw [mem_accKappa_vertex_iff, Equiv.apply_symm_apply]
    exact isKappaAccessible_cENat
  have hNe : vBool ≠ vENat := by
    intro h
    have hEq : cBool.1 = cENat.1 := congrArg Subtype.val (catInfinity.vertexEquiv.symm.injective h)
    have hFin : Finite (cENat.1 _⦋0⦌) := by
      rw [← hEq]
      exact Finite.of_equiv Bool (nerveEquiv.trans Equiv.ulift).symm
    have hInj : Function.Injective (fun n : ℕ ↦
        (ComposableArrows.mk₀ (ULift.up (n : ℕ∞)) : cENat.1 _⦋0⦌)) :=
      fun a b hab ↦ Nat.cast_injective (congrArg ULift.down (nerveEquiv.symm.injective hab))
    exact not_finite_iff_infinite.2 (Infinite.of_injective _ hInj) hFin
  have hInclCont : IsSmallKappaContinuous.{1, 0, 0} inclFun Cardinal.aleph0.{0} :=
    { domain := hasSmallKappaFilteredColimits_uliftCompleteLattice Bool
      codomain := inferInstance
      preserves_colimit := fun {K} _ _ c hc ↦ by
        have hLUB := (isColimitDiagram_nerve_iff c).1 hc
        refine (isColimitDiagram_nerve_iff (c ≫ inclFun)).2 ?_
        rw [rightConeApex_comp_nerveMap]
        refine ⟨?_, ?_⟩
        · rintro _ ⟨k, rfl⟩
          rw [posetNerveEval_comp_comp_nerveMap _ c inclOrderHom k]
          exact inclOrderHom.monotone (hLUB.1 ⟨k, rfl⟩)
        · intro b hb
          cases hApex : (rightConeApex c).down
          · change (if (rightConeApex c).down then (1 : ℕ∞) else 0) ≤ b.down
            rw [hApex]
            exact zero_le
          · have hEx : ∃ k : K _⦋0⦌,
                (posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k).down = true := by
              by_contra hNone
              have hUp : ULift.up false ∈ upperBounds
                  (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c))) := by
                rintro _ ⟨k, rfl⟩
                change (posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k).down ≤ false
                cases hk : (posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k).down
                · exact le_rfl
                · exact False.elim (hNone ⟨k, hk⟩)
              have hLe := hLUB.2 hUp
              change (rightConeApex c).down ≤ false at hLe
              rw [hApex] at hLe
              exact absurd hLe (by decide)
            obtain ⟨k, hk⟩ := hEx
            have hbk := hb ⟨k, rfl⟩
            rw [posetNerveEval_comp_comp_nerveMap _ c inclOrderHom k] at hbk
            change (if (rightConeApex c).down then (1 : ℕ∞) else 0) ≤ b.down
            rw [hApex]
            change (if (posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k).down then
              (1 : ℕ∞) else 0) ≤ b.down at hbk
            rwa [hk] at hbk }
  have hInclComp : ∀ x : cBool.1 _⦋0⦌,
      IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} x →
      IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} (inclFun.app (op ⦋0⦌) x) := by
    intro x _
    obtain ⟨⟨b⟩, rfl⟩ := nerveEquiv.symm.surjective x
    change IsKappaCompactObject.{1, 0, 0} (C := nerve ENatPoset) Cardinal.aleph0.{0}
      (inclFun.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up b)))
    rw [nerveMap_orderHom_app_zero]
    cases b
    · exact isKappaCompactObject_cENat_nat 0
    · exact isKappaCompactObject_cENat_nat 1
  have hEdgeKappa : (catInfinity.edgeOfFunctor inclFun).edge ∈
      (accKappa.{0} Cardinal.aleph0.{0}).obj (op ⦋1⦌) :=
    (mem_accKappa_edgeOfFunctor_iff Cardinal.aleph0.{0} inclFun).2
      ⟨isKappaAccessible_cBool, isKappaAccessible_cENat, ⟨hInclCont, hInclComp⟩⟩
  have hEdgeAcc : (catInfinity.edgeOfFunctor inclFun).edge ∈ acc.{0}.obj (op ⦋1⦌) :=
    accKappa_le_acc Cardinal.aleph0.{0} (op ⦋1⦌) hEdgeKappa
  exact ⟨hBoolV, hENatV, hNe, hEdgeKappa, hEdgeAcc⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Negative Control A**: `constTopFun` is `ℵ₀`-continuous (hence lies in `Acc`), yet fails to
preserve `ℵ₀`-compact objects (hence is excluded from `Acc_{ℵ₀}`). Consequently,
`accKappa.{0} Cardinal.aleph0 < acc.{0}` is a strict inclusion. -/
theorem negative_control_constTop_and_strict_inclusion :
    (catInfinity.edgeOfFunctor constTopFun).edge ∈ acc.{0}.obj (op ⦋1⦌) ∧
    (catInfinity.edgeOfFunctor constTopFun).edge ∉ (accKappa.{0} Cardinal.aleph0.{0}).obj (op ⦋1⦌) ∧
    accKappa.{0} Cardinal.aleph0.{0} < acc.{0} := by
  have hCont : IsSmallKappaContinuous.{1, 0, 0} constTopFun Cardinal.aleph0.{0} :=
    { domain := hasSmallKappaFilteredColimits_uliftCompleteLattice Bool
      codomain := inferInstance
      preserves_colimit := fun {K} _ hK c _ ↦ by
        refine (isColimitDiagram_nerve_iff (c ≫ constTopFun)).2 ?_
        rw [rightConeApex_comp_nerveMap]
        refine ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
        obtain ⟨k₀⟩ := nonempty_of_isKappaFiltered hK
        have hk := hb ⟨k₀, rfl⟩
        rw [posetNerveEval_comp_comp_nerveMap _ c constTopOrderHom k₀] at hk
        exact hk }
  have hInAcc : (catInfinity.edgeOfFunctor constTopFun).edge ∈ acc.{0}.obj (op ⦋1⦌) :=
    (mem_acc_edgeOfFunctor_iff constTopFun).2
      ⟨isKappaAccessible_cBool.isAccessible, isKappaAccessible_cENat.isAccessible,
        ⟨Cardinal.aleph0.{0}, hCont⟩⟩
  have hNotInKappa : (catInfinity.edgeOfFunctor constTopFun).edge ∉
      (accKappa.{0} Cardinal.aleph0.{0}).obj (op ⦋1⦌) := by
    intro hMem
    have hComp := ((mem_accKappa_edgeOfFunctor_iff Cardinal.aleph0.{0} constTopFun).1 hMem).2.2.2
    have hTop := hComp (ComposableArrows.mk₀ (ULift.up false))
      (isKappaCompactObject_cBool (ComposableArrows.mk₀ (ULift.up false)))
    rw [nerveMap_orderHom_app_zero] at hTop
    exact not_isKappaCompactObject_top hTop
  have hStrict : accKappa.{0} Cardinal.aleph0.{0} < acc.{0} :=
    lt_of_le_of_ne (accKappa_le_acc Cardinal.aleph0.{0}) fun hEq ↦
      hNotInKappa (hEq ▸ hInAcc)
  exact ⟨hInAcc, hNotInKappa, hStrict⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Negative Control B**: `stepTopFun` preserves all `ℵ₀`-compact objects, yet fails
`ℵ₀`-continuity on `⨆ n : ℕ, (n : ℕ∞) = ⊤`, hence is excluded from `Acc_{ℵ₀}`. -/
theorem negative_control_stepTop :
    (∀ x : cENat.1 _⦋0⦌, IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} x →
      IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} (stepTopFun.app (op ⦋0⦌) x)) ∧
    ¬ IsSmallKappaContinuous.{1, 0, 0} stepTopFun Cardinal.aleph0.{0} ∧
    (catInfinity.edgeOfFunctor stepTopFun).edge ∉ (accKappa.{0} Cardinal.aleph0.{0}).obj (op ⦋1⦌) := by
  have hPresComp : ∀ x : cENat.1 _⦋0⦌, IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} x →
      IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} (stepTopFun.app (op ⦋0⦌) x) :=
    fun _ _ ↦ isKappaCompactObject_cBool _
  have hNotCont : ¬ IsSmallKappaContinuous.{1, 0, 0} stepTopFun Cardinal.aleph0.{0} := by
    intro hCont
    let : FunctorToTypes.Small.{0} (nerve NatPoset) := small_nerve_liftedPoset ℕ
    have hCol := hCont.preserves_colimit isKappaFiltered_natPoset natColimitCone
      isColimitDiagram_natColimitCone
    have hLUB := (isColimitDiagram_nerve_iff (natColimitCone ≫ stepTopFun)).1 hCol
    have hApex : rightConeApex (natColimitCone ≫ stepTopFun) = ULift.up true := by
      rw [rightConeApex_comp_nerveMap]
      have hTop : rightConeApex natColimitCone = ULift.up (⊤ : ℕ∞) := by
        change posetNerveEval (simplicialRightConePoint.app (nerve NatPoset) ≫ natColimitCone) _ = _
        rw [natColimitCone_point]
        exact Equiv.apply_symm_apply nerveEquiv _
      rw [hTop]
      rfl
    have hUp : ULift.up false ∈ upperBounds (Set.range (posetNerveEval
        (simplicialJoinInl (nerve NatPoset) (Δ[0] : SSet.{1}) ≫ natColimitCone ≫ stepTopFun))) := by
      rintro _ ⟨k, rfl⟩
      rw [posetNerveEval_comp_comp_nerveMap _ natColimitCone stepTopOrderHom k]
      change stepTopOrderHom (posetNerveEval (simplicialRightConeDiagram.app (nerve NatPoset) ≫
        natColimitCone) k) ≤ ULift.up false
      rw [natColimitCone_base]
      obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective k
      have hVal : posetNerveEval natToENatMap
          (ComposableArrows.mk₀ (ULift.up n)) = ULift.up (n : ℕ∞) := rfl
      change stepTopOrderHom (posetNerveEval natToENatMap
        (ComposableArrows.mk₀ (ULift.up n))) ≤ ULift.up false
      rw [hVal]
      change decide ((n : ℕ∞) = ⊤) ≤ false
      simp [ENat.natCast_ne_top n]
    have hBad := hLUB.2 hUp
    rw [hApex] at hBad
    exact absurd hBad (by decide)
  have hNotInKappa : (catInfinity.edgeOfFunctor stepTopFun).edge ∉
      (accKappa.{0} Cardinal.aleph0.{0}).obj (op ⦋1⦌) := fun hMem ↦
    hNotCont ((mem_accKappa_edgeOfFunctor_iff Cardinal.aleph0.{0} stepTopFun).1 hMem).2.2.1
  exact ⟨hPresComp, hNotCont, hNotInKappa⟩

end

end HigherToposTheory.Examples.AccKappaSubcategory
