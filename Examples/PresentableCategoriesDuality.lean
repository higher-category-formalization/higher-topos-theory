module

import HigherToposTheory.Chapter5.PresentableCategoriesDuality
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.Order.CompleteLattice.Basic

/-!
# Concrete witnesses for HTT Corollary 5.5.3.4 (`[S, Pr^L] ≃ [Sᵒᵖ, Pr^R]` and `Pr^L ≃ (Pr^R)ᵒᵖ`)

1. **Positive nonconstant presentable fibration (`adjFibration : N(Fin 3) ⟶ N(Fin 2)`)**:
   - The monotone projection `adjProj : ULift (Fin 3) →o ULift (Fin 2)` sending `0 ↦ 0` and
     `1, 2 ↦ 1` induces a genuinely nonconstant presentable fibration whose strict fiber over `0`
     is `[0]` (subsingleton on vertices) and over `1` is `{1 < 2}` (two distinct vertices).
   - It yields explicit paired classifiers `χL : ulift N(Fin 2) ⟶ Pr^L` and
     `χR : (ulift N(Fin 2))ᵒᵖ ⟶ Pr^R` that both map to `⟦adjPresentable⟧` under
     `prLBijectionPresentableFibrations` and `prRBijectionPresentableFibrations`, and correspond
     under `prLToPrRBijection`.
2. **Realizing a concrete nonconstant `Pr^R` diagram as a same-universe presentable fibration**:
   - The accessible right adjoint `topIncFun : [0] → {false < true}` (`() ↦ true`) defines a
     nonconstant diagram `topDiagramOp : (ulift Δ[1])ᵒᵖ ⟶ Pr^R`.
   - `exists_presentableFibration_of_prR` realizes it as an actual same-universe presentable
     fibration `p : X ⟶ Δ[1]` in `SSet.{1}`, and `(prLToPrRBijection _).symm` pairs it with a
     functor `χL : ulift Δ[1] ⟶ Pr^L` whose postcomposition with `prLToPrROp` recovers
     `topDiagramOp` up to homotopy.
3. **Adjoint action of `prLToPrROp` on a concrete nonconstant `Pr^L` morphism & negative control**:
   - Applying `prLToPrROp` to the concrete left adjoint `toUnitFun : {false < true} ⟶ [0]`
     produces a `Pr^R` morphism `G` admitting a genuine quasicategory left adjoint `F'`
     equivalent to `toUnitFun` (`prLToPrROp_on_toUnitFun`).
   - Negative control: `topIncFun` belongs to `Pr^R` (`topEdge_mem_prR`) yet fails to preserve
     small colimits (the empty colimit / initial object `false`), so it is NOT a morphism of
     `Pr^L` (`topIncFun_not_preservesSmallColimits`), witnessing that `prLToPrROp` genuinely
     passes to right adjoints rather than acting as the identity on `Ĉat∞`.
4. **Negative control for `Pr^R` classification (`forkFibration`)**:
   - The 4-element fork poset projection `forkFibration : N(ForkPoset) ⟶ N(Fin 2)` is a
     Cartesian fibration whose fibers are both presentable (`≅ N(Bool)`), yet fails to be
     coCartesian; consequently its Cartesian classifier exists, yet does NOT factor through
     `Pr^R` (`forkFibration_classifier_not_factorsThrough_prR`).
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.PresentableFibrations
open scoped Simplicial

namespace HigherToposTheory.Examples.PresentableCategoriesDuality

noncomputable section

/-! ### Reusable finite-lattice & poset-nerve helpers -/

private theorem admitsSmallColimits_nerve_completeLattice (P : Type 1) [CompleteLattice P] :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P) := by
  intro K _ p
  let s : P := sSup (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve P := SSet.const (nerveEquiv.symm s)
  have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦ by
    change posetNerveEval p y ≤ s
    exact le_sSup (Set.mem_range_self y)
  let c : simplicialRightCone K ⟶ nerve P :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) P).symm ⟨(p, pt), hLe⟩
  have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  exact isLUB_sSup _

private theorem isPresentable_nerve_finiteCompleteLattice (P : Type 0) [CompleteLattice P]
    [Finite P] :
    IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} P)) := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    ⟨nerve (ULift.{1} P), small_nerve_liftedPoset P, inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT P Cardinal.aleph0.{0} := by
    unfold HasCardinalLT; simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} (nerve (ULift.{1} P)) Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩,
    admitsSmallColimits_nerve_completeLattice (ULift.{1} P)⟩

private theorem isAccessibleFunctor_nerve_finitePoset {P Q : Type 0}
    [PartialOrder P] [Finite P] [PartialOrder Q] (f : ULift.{1} P →o ULift.{1} Q) :
    IsAccessibleFunctor.{0, 1} (nerveMap f.monotone.functor) := by
  have hCard : HasCardinalLT (ULift.{1} P) Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    rw [Cardinal.mk_uLift]
    simp
  exact ⟨Cardinal.aleph0.{0},
    (isKappaContinuous_nerveMap Cardinal.isRegular_aleph0 hCard f).of_indexSize⟩

private def nerveIsoOfOrderIso {P Q : Type 1} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    nerve P ≅ nerve Q where
  hom := nerveMap e.monotone.functor
  inv := nerveMap e.symm.monotone.functor
  hom_inv_id := by
    apply SSet.hom_ext; intro d; ext x i
    exact e.symm_apply_apply (x.obj i)
  inv_hom_id := by
    apply SSet.hom_ext; intro d; ext x i
    exact e.apply_symm_apply (x.obj i)

private def nervePosetOpIso (P : Type 1) [PartialOrder P] :
    (nerve P).op ≅ nerve Pᵒᵈ :=
  NatIso.ofComponents
    (fun _ ↦ Equiv.toIso
      { toFun := fun x ↦
          { obj := fun i ↦ OrderDual.toDual (x.obj i.rev)
            map := fun h ↦ homOfLE (leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun x ↦
          { obj := fun i ↦ OrderDual.ofDual (x.obj i.rev)
            map := fun h ↦ homOfLE (leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        left_inv := fun x ↦
          ComposableArrows.ext (fun i ↦ by simp [Fin.rev_rev]) (fun _ _ ↦ Subsingleton.elim _ _)
        right_inv := fun x ↦
          ComposableArrows.ext (fun i ↦ by simp [Fin.rev_rev]) (fun _ _ ↦ Subsingleton.elim _ _) })
    (fun {d e} f ↦ by
      ext x i
      change OrderDual.toDual (x.obj ((f.unop.toOrderHom i.rev.rev).rev)) =
        OrderDual.toDual (x.obj (f.unop.toOrderHom i).rev)
      rw [Fin.rev_rev])

private theorem isCocartesianFibration_nerveMap_poset {P Q : Type 1}
    [PartialOrder P] [PartialOrder Q] (f : P →o Q) [f.dual.monotone.functor.IsFibered] :
    IsCocartesianFibration (nerveMap f.monotone.functor) := by
  change IsCartesianFibration (opFunctor.map (nerveMap f.monotone.functor))
  have hcomm : opFunctor.map (nerveMap f.monotone.functor) ≫ (nervePosetOpIso Q).hom =
      (nervePosetOpIso P).hom ≫ nerveMap f.dual.monotone.functor := by
    apply SSet.hom_ext; intro d; ext x i; rfl
  have hcomp : IsCartesianFibration ((nervePosetOpIso P).hom ≫ nerveMap f.dual.monotone.functor ≫
      (nervePosetOpIso Q).inv) :=
    isCartesianFibration_comp (isCartesianFibration_of_isIso _)
      (isCartesianFibration_comp (isCartesianFibration_nerveMap f.dual.monotone.functor)
        (isCartesianFibration_of_isIso _))
  have heq : (nervePosetOpIso P).hom ≫ nerveMap f.dual.monotone.functor ≫ (nervePosetOpIso Q).inv =
      opFunctor.map (nerveMap f.monotone.functor) := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rwa [heq] at hcomp

private def strictFiberNervePosetIso {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (q : Q) :
    strictFiber (nerveMap f.monotone.functor) (nerveEquiv.symm q) ≅ nerve { p : P // f p = q } := by
  let incl : { p : P // f p = q } →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩
  have hpb : IsPullback (nerveMap incl.monotone.functor)
      (stdSimplex.isTerminalObj₀.from (nerve { p : P // f p = q }))
      (nerveMap f.monotone.functor) (SSet.const (nerveEquiv.symm q)) := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by
      apply SSet.hom_ext; intro d; ext x i
      exact (x.obj i).property) (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
    · exact
        { app := fun d ↦ TypeCat.ofHom fun x ↦
            { obj := fun i ↦ ⟨(s.fst.app d x).obj i, by
                have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d) x
                exact congrArg (fun z : ComposableArrows Q d.unop.len ↦ z.obj i) h⟩
              map := fun h ↦ homOfLE (leOfHom ((s.fst.app d x).map h))
              map_id := fun _ ↦ rfl
              map_comp := fun _ _ ↦ rfl }
          naturality := fun d e α ↦ by
            ext x i
            exact congrArg (fun z : ComposableArrows P e.unop.len ↦ z.obj i)
              (ConcreteCategory.congr_hom (s.fst.naturality α) x) }
    · apply SSet.hom_ext; intro d; ext x i; rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply SSet.hom_ext; intro d; ext x i
      exact congrArg (fun z : ComposableArrows P d.unop.len ↦ z.obj i)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ d) x)
  exact hpb.isoPullback.symm

private theorem isStronglyCartesian_of_poset {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) {a b : P} (h : a ≤ b) {R : Q} (hR : R = f a)
    (g : R ⟶ f.monotone.functor.obj b)
    (huniv : ∀ (c : P), f c ≤ f a → c ≤ b → c ≤ a) :
    f.monotone.functor.IsStronglyCartesian g (homOfLE h) := by
  subst hR
  have hg : g = f.monotone.functor.map (homOfLE h) := Subsingleton.elim _ _
  rw [hg]
  refine ⟨fun {c} k φ' _ ↦ ?_⟩
  have hk : k = f.monotone.functor.map (homOfLE (huniv c (leOfHom k) (leOfHom φ'))) :=
    Subsingleton.elim _ _
  refine ⟨homOfLE (huniv c (leOfHom k) (leOfHom φ')),
    ⟨hk ▸ Functor.IsHomLift.map (p := f.monotone.functor) _, Subsingleton.elim _ _⟩,
    fun _ _ ↦ Subsingleton.elim _ _⟩

/-! ### Witness 1: Nonconstant presentable fibration `adjFibration` and its paired classifiers -/

private def adjProj : ULift.{1} (Fin 3) →o ULift.{1} (Fin 2) where
  toFun x := ULift.up (if x.down = 0 then 0 else 1)
  monotone' := by
    rintro ⟨a⟩ ⟨b⟩ hab
    change (if a = 0 then (0 : Fin 2) else 1) ≤ (if b = 0 then 0 else 1)
    fin_cases a <;> fin_cases b <;> simp_all

private instance : adjProj.monotone.functor.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R g ↦ ?_
  rcases a with ⟨a⟩; rcases R with ⟨r⟩
  have hle : (ULift.up r : ULift.{1} (Fin 2)) ≤ adjProj (ULift.up a) := leOfHom g
  have hle' : r ≤ (if a = 0 then (0 : Fin 2) else 1) := hle
  fin_cases r
  · refine ⟨ULift.up 0, homOfLE (by change (0 : Fin 3) ≤ a; exact Fin.zero_le a),
      isStronglyCartesian_of_poset adjProj (Fin.zero_le a) rfl g (fun ⟨c⟩ hfc _ ↦ ?_)⟩
    change (if c = 0 then (0 : Fin 2) else 1) ≤ 0 at hfc
    change c ≤ 0
    fin_cases c <;> simp_all
  · have ha : a ≠ 0 := by intro h0; subst h0; exact absurd hle' (by decide)
    have hR : ULift.up (1 : Fin 2) = adjProj (ULift.up a) :=
      ULift.ext (show (1 : Fin 2) = if a = 0 then 0 else 1 by simp [ha])
    exact ⟨ULift.up a, homOfLE le_rfl,
      isStronglyCartesian_of_poset adjProj le_rfl hR g (fun _ _ hcb ↦ hcb)⟩

private instance : adjProj.dual.monotone.functor.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R g ↦ ?_
  induction a using OrderDual.rec with
  | toDual a =>
  induction R using OrderDual.rec with
  | toDual R =>
  rcases a with ⟨a'⟩; rcases R with ⟨r'⟩
  have hle : OrderDual.toDual (ULift.up r') ≤ adjProj.dual (OrderDual.toDual (ULift.up a')) :=
    leOfHom g
  have hle' : (if a' = 0 then (0 : Fin 2) else 1) ≤ r' := hle
  fin_cases a'
  · fin_cases r'
    · exact ⟨OrderDual.toDual (ULift.up 0), homOfLE le_rfl,
        isStronglyCartesian_of_poset adjProj.dual le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩
    · refine ⟨OrderDual.toDual (ULift.up 1), homOfLE (by change (0 : Fin 3) ≤ 1; decide),
        isStronglyCartesian_of_poset adjProj.dual (by change (0 : Fin 3) ≤ 1; decide) rfl g
          (fun c hfc _ ↦ ?_)⟩
      induction c using OrderDual.rec with
      | toDual c =>
      rcases c with ⟨c'⟩
      have hfc' : (1 : Fin 2) ≤ (if c' = 0 then 0 else 1) := hfc
      change (1 : Fin 3) ≤ c'
      fin_cases c' <;> simp_all
  · have hr1 : r' = 1 := by fin_cases r' <;> simp_all
    subst hr1
    exact ⟨OrderDual.toDual (ULift.up 1), homOfLE le_rfl,
      isStronglyCartesian_of_poset adjProj.dual le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩
  · have hr1 : r' = 1 := by fin_cases r' <;> simp_all
    subst hr1
    exact ⟨OrderDual.toDual (ULift.up 2), homOfLE le_rfl,
      isStronglyCartesian_of_poset adjProj.dual le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩

/-- Concrete nonconstant presentable fibration `N(Fin 3) ⟶ N(Fin 2)` classifying the adjunction
`{0} ⇄ {1 < 2}`. -/
def adjFibration : nerve (ULift.{1} (Fin 3)) ⟶ nerve (ULift.{1} (Fin 2)) :=
  nerveMap adjProj.monotone.functor

private def adjFiberZeroIso :
    { p : ULift.{1} (Fin 3) // adjProj p = ULift.up 0 } ≃o ULift.{1} PUnit.{1} where
  toFun _ := ULift.up PUnit.unit
  invFun _ := ⟨ULift.up 0, rfl⟩
  left_inv := by
    rintro ⟨⟨x⟩, hx⟩
    apply Subtype.ext; apply ULift.ext
    have hx' : (if x = 0 then (0 : Fin 2) else 1) = 0 := congrArg ULift.down hx
    fin_cases x <;> simp_all
  right_inv _ := Subsingleton.elim _ _
  map_rel_iff' := by
    rintro ⟨⟨x⟩, hx⟩ ⟨⟨y⟩, hy⟩
    have hx' : (if x = 0 then (0 : Fin 2) else 1) = 0 := congrArg ULift.down hx
    have hy' : (if y = 0 then (0 : Fin 2) else 1) = 0 := congrArg ULift.down hy
    fin_cases x <;> fin_cases y <;> simp_all

private def adjFiberOneIso :
    { p : ULift.{1} (Fin 3) // adjProj p = ULift.up 1 } ≃o ULift.{1} Bool where
  toFun x := ULift.up (decide (x.1.down = 2))
  invFun b := if b.down then ⟨ULift.up 2, rfl⟩ else ⟨ULift.up 1, rfl⟩
  left_inv := by
    rintro ⟨⟨x⟩, hx⟩
    apply Subtype.ext; apply ULift.ext
    have hx' : (if x = 0 then (0 : Fin 2) else 1) = 1 := congrArg ULift.down hx
    fin_cases x <;> simp_all
  right_inv := by rintro ⟨b⟩; cases b <;> rfl
  map_rel_iff' := by
    rintro ⟨⟨x⟩, hx⟩ ⟨⟨y⟩, hy⟩
    have hx' : (if x = 0 then (0 : Fin 2) else 1) = 1 := congrArg ULift.down hx
    have hy' : (if y = 0 then (0 : Fin 2) else 1) = 1 := congrArg ULift.down hy
    fin_cases x <;> fin_cases y <;> simp_all

theorem isPresentableFibration_adjFibration :
    IsPresentableFibration.{0, 1} adjFibration := by
  refine ⟨isCartesianFibration_nerveMap adjProj.monotone.functor,
    isCocartesianFibration_nerveMap_poset adjProj, fun s ↦ ?_⟩
  let q : ULift.{1} (Fin 2) := nerveEquiv s
  have hs : s = nerveEquiv.symm q := (Equiv.symm_apply_apply nerveEquiv s).symm
  rw [hs]
  have : InnerFibration adjFibration := innerFibration_nerveMap _
  have : (strictFiber adjFibration (nerveEquiv.symm q)).Quasicategory :=
    quasicategory_of_innerFibration (Limits.pullback.snd _ _)
  let eFib := strictFiberNervePosetIso adjProj q
  rcases q with ⟨k⟩
  fin_cases k
  · exact (isPresentable_nerve_finiteCompleteLattice PUnit.{1}).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (eFib ≪≫ nerveIsoOfOrderIso adjFiberZeroIso).inv)
  · exact (isPresentable_nerve_finiteCompleteLattice Bool).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (eFib ≪≫ nerveIsoOfOrderIso adjFiberOneIso).inv)

/-- Non-constancy witness: the strict fiber of `adjFibration` over `0` is a subsingleton on
vertices while the strict fiber over `1` has two distinct vertices. -/
theorem adjFibration_nonconstant :
    Subsingleton ((strictFiber adjFibration (nerveEquiv.symm (ULift.up 0))) _⦋0⦌) ∧
      ∃ x y : (strictFiber adjFibration (nerveEquiv.symm (ULift.up 1))) _⦋0⦌, x ≠ y := by
  constructor
  · refine ⟨fun x y ↦ ?_⟩
    apply (((strictFiberNervePosetIso adjProj (ULift.up 0)) ≪≫
      nerveIsoOfOrderIso adjFiberZeroIso).app (op ⦋0⦌)).toEquiv.injective
    exact ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)
  · let e1 := (strictFiberNervePosetIso adjProj (ULift.up 1)).app (op ⦋0⦌)
    refine ⟨e1.inv (nerveEquiv.symm ⟨ULift.up 1, rfl⟩),
      e1.inv (nerveEquiv.symm ⟨ULift.up 2, rfl⟩), fun h ↦ ?_⟩
    have h' := congrArg (fun z ↦ (nerveEquiv (e1.hom z)).1.down) h
    have h1 : e1.hom (e1.inv (nerveEquiv.symm ⟨ULift.up 1, rfl⟩)) =
        nerveEquiv.symm ⟨ULift.up 1, rfl⟩ := ConcreteCategory.congr_hom e1.inv_hom_id _
    have h2 : e1.hom (e1.inv (nerveEquiv.symm ⟨ULift.up 2, rfl⟩)) =
        nerveEquiv.symm ⟨ULift.up 2, rfl⟩ := ConcreteCategory.congr_hom e1.inv_hom_id _
    rw [h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    exact absurd h' (by decide)

/-- `adjFibration` packaged as a concrete nonconstant presentable fibration over `N(Fin 2)`. -/
def adjPresentable : PresentableFibrationOver.{0} (nerve (ULift.{1} (Fin 2))) :=
  ⟨nerve (ULift.{1} (Fin 3)), adjFibration, isPresentableFibration_adjFibration⟩

/-- The `Pr^L` and `Pr^R` classifiers of `adjFibration` match under both the same-universe
presentable-fibration bijections and the universal bijection `prLToPrRBijection`. -/
theorem adjFibration_paired_classifiers :
    let S : SSet.{1} := nerve (ULift.{1} (Fin 2))
    ∃ (χL : SSet.uliftFunctor.{2, 1}.obj S ⟶ (prL.{0} : SSet.{2}))
      (χR : (SSet.uliftFunctor.{2, 1}.obj S).op ⟶ (prR.{0} : SSet.{2})),
      ClassifiesCocartesianFibration adjFibration (χL ≫ prL.{0}.ι) ∧
      ClassifiesCartesianFibration adjFibration (oppositeOfClassifier (χR ≫ prR.{0}.ι)) ∧
      prLBijectionPresentableFibrations S (SSet.functionSpaceIsoClass χL) =
        Quotient.mk _ adjPresentable ∧
      prRBijectionPresentableFibrations S (SSet.functionSpaceIsoClass χR) =
        Quotient.mk _ adjPresentable ∧
      prLToPrRBijection (SSet.uliftFunctor.{2, 1}.obj S) (SSet.functionSpaceIsoClass χL) =
        SSet.functionSpaceIsoClass χR := by
  intro S
  obtain ⟨χL, hχL, -⟩ := adjPresentable.isPresentable.exists_classifier_prL
  obtain ⟨χR, hχR, -⟩ := adjPresentable.isPresentable.exists_classifier_prR
  have hL_eq : prLBijectionPresentableFibrations S (SSet.functionSpaceIsoClass χL) =
      Quotient.mk _ adjPresentable :=
    prLBijectionPresentableFibrations_apply_eq adjPresentable hχL
  have hR_eq : prRBijectionPresentableFibrations S (SSet.functionSpaceIsoClass χR) =
      Quotient.mk _ adjPresentable :=
    prRBijectionPresentableFibrations_apply_eq adjPresentable hχR
  have hBij : prLToPrRBijection (SSet.uliftFunctor.{2, 1}.obj S) (SSet.functionSpaceIsoClass χL) =
      SSet.functionSpaceIsoClass χR := by
    refine (prLToPrRBijection_ulift_eq S (SSet.functionSpaceIsoClass χL)).trans ?_
    refine (congrArg (prRBijectionPresentableFibrations S).symm hL_eq).trans ?_
    exact ((Equiv.symm_apply_eq (prRBijectionPresentableFibrations S)).2 hR_eq.symm)
  exact ⟨χL, χR, hχL, hχR, hL_eq, hR_eq, hBij⟩

/-! ### Witness 2 & 3: Concrete adjunction `toUnitFun ⊣ topIncFun`, realizing a `Pr^R` diagram,
    adjoint action of `prLToPrROp`, and negative control `topIncFun ∉ Pr^L` -/

/-- The 1-object presentable ∞-category `N(ULift PUnit)`. -/
abbrev unitPresentable : SmallQuasicategory.{1} :=
  ⟨nerve (ULift.{1} PUnit.{1}), inferInstance⟩

/-- The 2-object presentable ∞-category `N(ULift Bool)`. -/
abbrev boolPresentable : SmallQuasicategory.{1} :=
  ⟨nerve (ULift.{1} Bool), inferInstance⟩

private def toUnitOrderHom : ULift.{1} Bool →o ULift.{1} PUnit.{1} :=
  ⟨fun _ ↦ ULift.up PUnit.unit, fun _ _ _ ↦ le_rfl⟩

private def topOrderHom : ULift.{1} PUnit.{1} →o ULift.{1} Bool :=
  ⟨fun _ ↦ ULift.up true, fun _ _ _ ↦ le_rfl⟩

/-- The concrete left adjoint `{false < true} ⟶ [0]`. -/
def toUnitFun : boolPresentable.1 ⟶ unitPresentable.1 :=
  nerveMap toUnitOrderHom.monotone.functor

/-- The concrete right adjoint `[0] ⟶ {false < true}` sending `() ↦ true`. -/
def topIncFun : unitPresentable.1 ⟶ boolPresentable.1 :=
  nerveMap topOrderHom.monotone.functor

theorem toUnitFun_adj_topIncFun : IsQuasicategoryLeftAdjoint toUnitFun topIncFun :=
  isQuasicategoryLeftAdjoint_nerveMap
    (GaloisConnection.adjunction (l := toUnitOrderHom) (u := topOrderHom) fun b _ ↦ by
      change PUnit.unit.{1} ≤ PUnit.unit.{1} ↔ b.down ≤ true
      simp)

theorem preservesSmallColimits_toUnitFun :
    PresheafAmbient.PreservesSmallColimits.{0, 1} toUnitFun :=
  fun {_} _ c hc ↦
    ((PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient.{0, 1}
      toUnitFun (isPresentable_nerve_finiteCompleteLattice Bool)
      (isPresentable_nerve_finiteCompleteLattice PUnit.{1})).1
      ⟨topIncFun, toUnitFun_adj_topIncFun⟩) c hc

/-- The edge of `Ĉat∞` represented by `topIncFun`. -/
def topEdge : (Δ[1] : SSet.{2}) ⟶ largeCatInfinity.{0} :=
  ((catInfinity.edgeEquiv unitPresentable boolPresentable).symm topIncFun).val

theorem topEdge_mem_prR : SSet.yonedaEquiv topEdge ∈ prR.{0}.obj (op ⦋1⦌) :=
  mem_prR_of_isQuasicategoryLeftAdjoint
    (isPresentable_nerve_finiteCompleteLattice Bool)
    (isPresentable_nerve_finiteCompleteLattice PUnit.{1})
    toUnitFun_adj_topIncFun
    (isAccessibleFunctor_nerve_finitePoset topOrderHom)

private def uliftDeltaOneHom :
    SSet.uliftFunctor.{2, 1}.obj (Δ[1] : SSet.{1}) ⟶ (Δ[1] : SSet.{2}) :=
  { app := fun _ ↦ TypeCat.ofHom fun x ↦ stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.down)
    naturality := fun _ _ _ ↦ by ext x; rfl }

/-- The concrete nonconstant diagram `(ulift Δ[1])ᵒᵖ ⟶ Pr^R` represented by `topIncFun`. -/
def topDiagramOp :
    (SSet.uliftFunctor.{2, 1}.obj (Δ[1] : SSet.{1})).op ⟶ (prR.{0} : SSet.{2}) :=
  opFunctor.map uliftDeltaOneHom ≫ (stdSimplex.opIso ⦋1⦌).hom ≫
    SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv topEdge, topEdge_mem_prR⟩

/-- `topDiagramOp` classifies an actual same-universe presentable fibration over `Δ[1]` in
`SSet.{1}`, and corresponds under `prLToPrRBijection` to a `Pr^L` diagram whose postcomposition
with `prLToPrROp` recovers `topDiagramOp`. -/
theorem topDiagram_realizes_presentableFibration_and_prL_dual :
    (∃ (X : SSet.{1}) (p : X ⟶ (Δ[1] : SSet.{1})),
      IsPresentableFibration.{0, 1} p ∧
        ClassifiesCartesianFibration p (oppositeOfClassifier (topDiagramOp ≫ prR.{0}.ι))) ∧
    ∃ χL : SSet.uliftFunctor.{2, 1}.obj (Δ[1] : SSet.{1}) ⟶ (prL.{0} : SSet.{2}),
      prLToPrRBijection _ (SSet.functionSpaceIsoClass χL) =
        SSet.functionSpaceIsoClass topDiagramOp ∧
      AreHomotopic (χL ≫ prLToPrROp.{0})
        (opFunctorCompOpFunctorIso.inv.app _ ≫ opFunctor.map topDiagramOp) := by
  refine ⟨exists_presentableFibration_of_prR topDiagramOp, ?_⟩
  obtain ⟨χL, hχL⟩ := SSet.functionSpaceIsoClass_surjective
    (SSet.uliftFunctor.{2, 1}.obj (Δ[1] : SSet.{1})) (prL.{0} : SSet.{2})
    ((prLToPrRBijection _).symm (SSet.functionSpaceIsoClass topDiagramOp))
  have hBij : prLToPrRBijection _ (SSet.functionSpaceIsoClass χL) =
      SSet.functionSpaceIsoClass topDiagramOp :=
    (congrArg (prLToPrRBijection _) hχL).trans (Equiv.apply_symm_apply _ _)
  have hOp : AreHomotopic (χL ≫ prLToPrROp.{0})
      (opFunctorCompOpFunctorIso.inv.app _ ≫ opFunctor.map topDiagramOp) := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    have h1 := prLToPrROpBijection_eq_postcomp χL
    have h2 : prLToPrROpBijection _ (SSet.functionSpaceIsoClass χL) =
        opFunctorIsoClassesEquiv _ _ (prLToPrRBijection _ (SSet.functionSpaceIsoClass χL)) :=
      prLToPrROpBijection_apply _
    have h3 : opFunctorIsoClassesEquiv _ _ (SSet.functionSpaceIsoClass topDiagramOp) =
        SSet.functionSpaceIsoClass
          (opFunctorCompOpFunctorIso.inv.app _ ≫ opFunctor.map topDiagramOp) :=
      opFunctorIsoClassesEquiv_apply topDiagramOp
    exact h1.symm.trans (h2.trans ((congrArg (opFunctorIsoClassesEquiv _ _) hBij).trans h3))
  exact ⟨χL, hBij, hOp⟩

private inductive EmptyPoset : Type 0 where

private instance : PartialOrder EmptyPoset where
  le a _ := nomatch a
  lt a _ := nomatch a
  le_refl a := nomatch a
  le_trans a _ _ := nomatch a
  lt_iff_le_not_ge a _ := nomatch a
  le_antisymm a _ := nomatch a

/-- Negative control: `topIncFun` belongs to `Pr^R` (`topEdge_mem_prR`) yet does NOT preserve
small colimits (it fails to preserve the empty colimit / initial object `false`), hence is NOT a
morphism of `Pr^L`. -/
theorem topIncFun_not_preservesSmallColimits :
    ¬ PresheafAmbient.PreservesSmallColimits.{0, 1} topIncFun := by
  intro hPres
  let K : SSet.{1} := nerve (ULift.{1} EmptyPoset)
  have hK : FunctorToTypes.Small.{0} K := small_nerve_liftedPoset EmptyPoset
  let emptyHom : ULift.{1} EmptyPoset →o ULift.{1} PUnit.{1} :=
    ⟨(fun a ↦ nomatch a.down), (fun a _ _ ↦ nomatch a.down)⟩
  let p : K ⟶ nerve (ULift.{1} PUnit.{1}) := nerveMap emptyHom.monotone.functor
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} PUnit.{1}) :=
    SSet.const (nerveEquiv.symm (ULift.up PUnit.unit))
  let c : simplicialRightCone K ⟶ nerve (ULift.{1} PUnit.{1}) :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) (ULift.{1} PUnit.{1})).symm
      ⟨(p, pt), fun _ _ ↦ le_rfl⟩
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_nerve_iff c).2
      ⟨fun _ _ ↦ le_of_eq (Subsingleton.elim _ _), fun _ _ ↦ le_of_eq (Subsingleton.elim _ _)⟩
  have hColim : IsColimitDiagram (c ≫ topIncFun) := hPres (K := K) c hc
  have hLUB := (isColimitDiagram_nerve_iff (c ≫ topIncFun)).1 hColim
  have hFalseUB : ULift.up false ∈
      upperBounds (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ (c ≫ topIncFun)))) := by
    rintro _ ⟨x, rfl⟩
    exact nomatch (x.obj 0).down
  have hLe : rightConeApex (c ≫ topIncFun) ≤ ULift.up false :=
    hLUB.2 hFalseUB
  have hPtVal : rightConeApex (c ≫ topIncFun) = ULift.up true := by
    have hPoint : simplicialRightConePoint.app K ≫ c = pt := nervePosetJoinHomEquiv_symm_inr _
    change posetNerveEval (simplicialRightConePoint.app K ≫ (c ≫ topIncFun))
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up true
    rw [← Category.assoc, hPoint]
    rfl
  rw [hPtVal] at hLe
  exact Bool.noConfusion (le_antisymm (show true ≤ false from hLe) (Bool.false_le true))

/-- Applying `prLToPrROp` to the nonconstant `Pr^L` edge `toUnitFun : {false < true} ⟶ [0]`
produces a `Pr^R` morphism `G` admitting a genuine quasicategory left adjoint `F'` equivalent
to `toUnitFun`. -/
theorem prLToPrROp_on_toUnitFun :
    let eL : (Δ[1] : SSet.{2}) ⟶ (prL.{0} : SSet.{2}) :=
      Subcomplex.lift (catInfinityEdgeOf toUnitFun) (by
        rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
        exact (mem_prLAt_edgeEquiv_symm_iff.{0, 1} toUnitFun).2
          ⟨isPresentable_nerve_finiteCompleteLattice Bool,
           isPresentable_nerve_finiteCompleteLattice PUnit.{1},
           preservesSmallColimits_toUnitFun⟩)
    let eR : (Δ[1] : SSet.{2}) ⟶ (prR.{0} : SSet.{2}) :=
      (stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (eL ≫ prLToPrROp.{0}) ≫ opFunctorCompOpFunctorIso.hom.app _
    ∃ (D' C' : SmallQuasicategory.{1}) (G : D'.1 ⟶ C'.1)
      (a : boolPresentable.1 ⟶ C'.1) (b : unitPresentable.1 ⟶ D'.1)
      (F' : C'.1 ⟶ D'.1),
      eR ≫ prR.{0}.ι = catInfinityEdgeOf G ∧
      SSet.categoricalEquivalences a ∧ SSet.categoricalEquivalences b ∧
      AreHomotopic (a ≫ F') (toUnitFun ≫ b) ∧ IsQuasicategoryLeftAdjoint F' G := by
  intro eL eR
  obtain ⟨G, hG⟩ := exists_eq_catInfinityEdgeOf (eR ≫ prR.{0}.ι) rfl rfl
  obtain ⟨a, b, F', ha, hb, hSq, hAdj⟩ :=
    prLToPrROp_edge_isQuasicategoryLeftAdjoint
      (isPresentable_nerve_finiteCompleteLattice Bool)
      (isPresentable_nerve_finiteCompleteLattice PUnit.{1})
      preservesSmallColimits_toUnitFun hG
  exact ⟨_, _, G, a, b, F', hG, ha, hb, hSq, hAdj⟩

/-! ### Witness 4: Negative control — `forkFibration` classifier does NOT factor through `Pr^R` -/

private inductive ForkPoset : Type 0 where
  | a0 | a1 | b0 | b1
  deriving DecidableEq

private def forkLe (x y : ForkPoset) : Bool :=
  match x, y with
  | .a0, _ => true
  | .a1, .a1 => true
  | .b0, .b0 => true
  | .b0, .b1 => true
  | .b1, .b1 => true
  | _, _ => false

private def forkProjFun (x : ForkPoset) : Fin 2 :=
  match x with
  | .a0 => 0
  | .a1 => 0
  | .b0 => 1
  | .b1 => 1

private instance : PartialOrder ForkPoset where
  le x y := forkLe x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

private def forkProj : ULift.{1} ForkPoset →o ULift.{1} (Fin 2) where
  toFun x := ULift.up (forkProjFun x.down)
  monotone' := by
    rintro ⟨x⟩ ⟨y⟩ h
    have h' : forkLe x y = true := h
    cases x <;> cases y <;> simp_all [forkProjFun, forkLe]

private instance : forkProj.monotone.functor.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R g ↦ ?_
  rcases a with ⟨a⟩; rcases R with ⟨r⟩
  cases a
  · have hr : r = 0 := by
      have hle : r ≤ (0 : Fin 2) := (leOfHom g : ULift.up r ≤ ULift.up (0 : Fin 2))
      fin_cases r <;> simp_all
    subst hr
    exact ⟨ULift.up .a0, homOfLE le_rfl,
      isStronglyCartesian_of_poset forkProj (a := ULift.up .a0) (b := ULift.up .a0)
        le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩
  · have hr : r = 0 := by
      have hle : r ≤ (0 : Fin 2) := (leOfHom g : ULift.up r ≤ ULift.up (0 : Fin 2))
      fin_cases r <;> simp_all
    subst hr
    exact ⟨ULift.up .a1, homOfLE le_rfl,
      isStronglyCartesian_of_poset forkProj (a := ULift.up .a1) (b := ULift.up .a1)
        le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩
  · fin_cases r
    · exact ⟨ULift.up .a0, homOfLE (show forkLe .a0 .b0 = true from rfl),
        isStronglyCartesian_of_poset forkProj (a := ULift.up .a0) (b := ULift.up .b0)
          (show forkLe .a0 .b0 = true from rfl) rfl g
          (fun ⟨c⟩ hfc hcb ↦ by
            have hfc' : forkProjFun c ≤ 0 := hfc
            have hcb' : forkLe c .b0 = true := hcb
            change forkLe c .a0 = true
            cases c <;> simp_all [forkProjFun, forkLe])⟩
    · exact ⟨ULift.up .b0, homOfLE le_rfl,
        isStronglyCartesian_of_poset forkProj (a := ULift.up .b0) (b := ULift.up .b0)
          le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩
  · fin_cases r
    · exact ⟨ULift.up .a0, homOfLE (show forkLe .a0 .b1 = true from rfl),
        isStronglyCartesian_of_poset forkProj (a := ULift.up .a0) (b := ULift.up .b1)
          (show forkLe .a0 .b1 = true from rfl) rfl g
          (fun ⟨c⟩ hfc hcb ↦ by
            have hfc' : forkProjFun c ≤ 0 := hfc
            have hcb' : forkLe c .b1 = true := hcb
            change forkLe c .a0 = true
            cases c <;> simp_all [forkProjFun, forkLe])⟩
    · exact ⟨ULift.up .b1, homOfLE le_rfl,
        isStronglyCartesian_of_poset forkProj (a := ULift.up .b1) (b := ULift.up .b1)
          le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩

/-- Concrete Cartesian fibration `N(ForkPoset) ⟶ N(Fin 2)` with presentable fibers that is NOT
coCartesian. -/
def forkFibration : nerve (ULift.{1} ForkPoset) ⟶ nerve (ULift.{1} (Fin 2)) :=
  nerveMap forkProj.monotone.functor

/-- Negative control: `forkFibration` is a Cartesian fibration whose Cartesian classifier
`(ulift N(Fin 2))ᵒᵖ ⟶ Ĉat∞` exists, yet CANNOT factor through `Pr^R`. -/
theorem forkFibration_classifier_not_factorsThrough_prR :
    let S : SSet.{1} := nerve (ULift.{1} (Fin 2))
    ∃ χ : (SSet.uliftFunctor.{2, 1}.obj S).op ⟶ largeCatInfinity.{0},
      ClassifiesCartesianFibration forkFibration (oppositeOfClassifier χ) ∧
      ¬ ∃ χR : (SSet.uliftFunctor.{2, 1}.obj S).op ⟶ (prR.{0} : SSet.{2}),
        χR ≫ prR.{0}.ι = χ := by
  intro S
  have hCart : IsCartesianFibration forkFibration :=
    isCartesianFibration_nerveMap forkProj.monotone.functor
  have hNotCocart : ¬ IsCocartesianFibration forkFibration := by
    rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
    rintro ⟨-, h⟩
    let edge01Arr : S _⦋1⦌ :=
      { obj := fun i ↦ ULift.up (if i = 0 then (0 : Fin 2) else 1)
        map := fun {i j} hij ↦ homOfLE (by
          have hle : i ≤ j := leOfHom hij
          change (if i = 0 then (0 : Fin 2) else 1) ≤ (if j = 0 then 0 else 1)
          fin_cases i <;> fin_cases j <;> simp_all)
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    let edge01 : (Δ[1] : SSet.{1}) ⟶ S := SSet.yonedaEquiv.symm edge01Arr
    let vA1 : (nerve (ULift.{1} ForkPoset)) _⦋0⦌ := nerveEquiv.symm (ULift.up .a1)
    let x : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} ForkPoset) := SSet.const vA1
    have hx : x ≫ forkFibration = stdSimplex.δ (1 : Fin 2) ≫ edge01 := by
      apply SSet.yonedaEquiv.injective
      dsimp only [x]
      rw [SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const]
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      fin_cases i
      change ULift.up (0 : Fin 2) = (SSet.yonedaEquiv edge01).obj 0
      rw [show SSet.yonedaEquiv edge01 = edge01Arr from Equiv.apply_symm_apply _ _]
      rfl
    obtain ⟨e, he0, heOver, -⟩ := h edge01 x hx
    let arr : ComposableArrows (ULift.{1} ForkPoset) 1 := SSet.yonedaEquiv e
    have hsrc : arr.obj 0 = ULift.up .a1 := by
      have h0 := congrArg SSet.yonedaEquiv he0
      dsimp only [x] at h0
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h0
      exact congrArg (fun z : ComposableArrows (ULift.{1} ForkPoset) 0 ↦ z.obj 0) h0
    have htgt : forkProj (arr.obj 1) = ULift.up 1 := by
      have h1 : (forkFibration.app (op ⦋1⦌) (SSet.yonedaEquiv e)) = edge01Arr :=
        (SSet.yonedaEquiv_comp e forkFibration).symm.trans
          ((congrArg SSet.yonedaEquiv heOver).trans (Equiv.apply_symm_apply _ _))
      exact congrArg (fun z : ComposableArrows (ULift.{1} (Fin 2)) 1 ↦ z.obj 1) h1
    have hle : arr.obj 0 ≤ arr.obj 1 := leOfHom (arr.map (homOfLE (by decide)))
    rw [hsrc] at hle
    rcases hy : arr.obj 1 with ⟨y⟩
    rw [hy] at htgt hle
    have hle' : forkLe .a1 y = true := hle
    have htgt' : forkProjFun y = 1 := congrArg ULift.down htgt
    cases y <;> simp_all [forkProjFun, forkLe]
  obtain ⟨ψ, hψ⟩ := exists_classifiesCartesianFibration hCart
  let χ : (SSet.uliftFunctor.{2, 1}.obj S).op ⟶ largeCatInfinity.{0} :=
    opFunctor.map (ψ ≫ catInfinity.oppositeIso.inv) ≫ opFunctorCompOpFunctorIso.hom.app _
  have hOpp : oppositeOfClassifier χ = ψ := by
    apply SSet.hom_ext; intro d; ext x
    change (catInfinity.oppositeIso.inv ≫ catInfinity.oppositeIso.hom).app d (ψ.app d x) =
      ψ.app d x
    rw [Iso.inv_hom_id]; rfl
  refine ⟨χ, hOpp.symm ▸ hψ, fun ⟨χR, hχR⟩ ↦ hNotCocart ?_⟩
  exact (((hOpp.symm ▸ hψ).isPresentableFibration_iff_factorsThrough_prR).2 ⟨χR, hχR⟩).isCocartesian

end

end HigherToposTheory.Examples.PresentableCategoriesDuality
