module

import HigherToposTheory.Chapter5.PresentableFibrations
import HigherToposTheory.Chapter2.NerveCartesianFibrations
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import Mathlib.Order.CompleteLattice.Basic

/-!
# Positive and negative witnesses for HTT Definition 5.5.3.2 (presentable fibrations)

1. **Positive non-constant witness over `Δ[1]` (`adjFibration`)**:
   - The monotone projection `adjProj : ULift.{1} (Fin 3) →o ULift.{1} (Fin 2)` sending `0 ↦ 0`
     and `1, 2 ↦ 1`, composed with `nerve (ULift.{1} (Fin 2)) ≅ Δ[1]`.
   - It is both a Cartesian fibration and a coCartesian fibration, representing the genuine
     adjunction `e_! ⊣ e^*` between the 1-object presentable ∞-category `Δ[0]` (fiber over `0`)
     and the 2-object presentable ∞-category `Δ[1]` (fiber over `1`, with `e_!(0) = 1` and
     `e^*(1) = e^*(2) = 0`).
   - The fibration is genuinely non-constant: the strict fiber over `0` is a subsingleton on
     vertices whereas the strict fiber over `1` has two distinct vertices.
   - We also verify `IsPresentableFibration.exists_edge_adjointPair` on the nondegenerate edge
     `𝟙 Δ[1]` and pullback stability along `stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]`.
2. **Positive constant witness over `Δ[1]` (`fst Δ[1] Δ[1]`)**:
   - Direct application of `isPresentableFibration_fst_of_presentable` to `C = Δ[1] : SSet.{1}`.
3. **Negative witness A — Cartesian & coCartesian fibrations with non-presentable fibers**:
   - **(A1) Empty fiber (`emptyFibration`)**: `nerve (ULift.{1} EmptyPoset) ⟶ Δ[1]` is both
     Cartesian and coCartesian, yet fails `IsPresentableFibration.{0, 1}` because its empty fiber
     has no colimit of the empty diagram.
   - **(A2) Non-empty finite non-cocomplete fiber**: `fst Δ[1] (nerve (Discrete (ULift.{1} Bool)))`
     is both Cartesian and coCartesian, yet fails `IsPresentableFibration.{0, 1}` because the
     discrete 2-object category admits no cocone under `𝟙` (no binary coproduct of its two
     distinct objects).
4. **Negative witness B — Cartesian fibration with all fibers presentable that is NOT coCartesian**:
   - The 4-element fork poset `ForkPoset = {a₀, a₁, b₀, b₁}` with `a₀ ≤ a₁`, `a₀ ≤ b₀ ≤ b₁` (and
     `a₁ ≰ b₀, b₁`), projecting `a_i ↦ 0` and `b_j ↦ 1` onto `Δ[1]`.
   - It is a Cartesian fibration whose fibers over BOTH `0` and `1` are isomorphic to `Δ[1]`
     (hence presentable), yet it fails `IsCocartesianFibration` (and hence fails
     `IsPresentableFibration.{0, 1}`), because no edge starting at `a₁` lifts `0 ⟶ 1` (the
     pullback functor `b₀, b₁ ↦ a₀` fails to preserve the terminal object `a₁` and has no left
     adjoint).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PresentableFibrations

namespace HigherToposTheory.Examples.PresentableFibrations

/-- An empty poset type for the empty-fiber negative witness. -/
inductive EmptyPoset : Type 0 where

private instance : PartialOrder EmptyPoset where
  le a _ := nomatch a
  lt a _ := nomatch a
  le_refl a := nomatch a
  le_trans a _ _ := nomatch a
  lt_iff_le_not_ge a _ := nomatch a
  le_antisymm a _ := nomatch a

/-- The 4-element fork poset `{a₀, a₁, b₀, b₁}` with `a₀ ≤ a₁` and `a₀ ≤ b₀ ≤ b₁`
(and `a₁ ≰ b₀, b₁`). -/
inductive ForkPoset : Type 0 where
  | a0
  | a1
  | b0
  | b1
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

open scoped Simplicial CategoryTheory.Prod

noncomputable section

/-! ### Reusable helpers for finite complete lattices and poset nerve fibrations -/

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
    unfold HasCardinalLT
    simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} (nerve (ULift.{1} P)) Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩,
    admitsSmallColimits_nerve_completeLattice (ULift.{1} P)⟩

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

private def deltaOneIsoNerveFin2 : (Δ[1] : SSet.{1}) ≅ nerve (ULift.{1} (Fin 2)) :=
  NatIso.ofComponents
    (fun _ ↦ Equiv.toIso
      { toFun := fun f ↦
          { obj := fun i ↦ ULift.up ((stdSimplex.objEquiv f).toOrderHom i)
            map := fun h ↦ homOfLE ((stdSimplex.objEquiv f).toOrderHom.monotone (leOfHom h))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun g ↦
          stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk
              ⟨fun i ↦ (g.obj i).down, fun i j h ↦ by
                have hle : g.obj i ≤ g.obj j := leOfHom (g.map (homOfLE h))
                exact hle⟩)
        left_inv := fun f ↦ by
          apply stdSimplex.objEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl
        right_inv := fun g ↦ ComposableArrows.ext (fun _ ↦ rfl)
          (fun _ _ ↦ Subsingleton.elim _ _) })
    (fun _ ↦ by
      ext f i
      rfl)

private def fin2OrderIsoBool : ULift.{1} (Fin 2) ≃o ULift.{1} Bool where
  toFun x := ULift.up (decide (x.down = 1))
  invFun b := ULift.up (if b.down then 1 else 0)
  left_inv x := by
    apply ULift.ext
    rcases x with ⟨k⟩
    fin_cases k <;> rfl
  right_inv b := by
    apply ULift.ext
    rcases b with ⟨k⟩
    cases k <;> rfl
  map_rel_iff' := by
    rintro ⟨a⟩ ⟨b⟩
    fin_cases a <;> fin_cases b <;> decide

private theorem isPresentable_deltaOne :
    IsPresentableQuasicategory.{0, 1} (Δ[1] : SSet.{1}) :=
  (isPresentable_nerve_finiteCompleteLattice Bool).of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso
      (deltaOneIsoNerveFin2 ≪≫ nerveIsoOfOrderIso fin2OrderIsoBool).inv)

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
    apply SSet.hom_ext
    intro d
    ext x i
    rfl
  have hcomp : IsCartesianFibration ((nervePosetOpIso P).hom ≫ nerveMap f.dual.monotone.functor ≫
      (nervePosetOpIso Q).inv) :=
    isCartesianFibration_comp (isCartesianFibration_of_isIso _)
      (isCartesianFibration_comp (isCartesianFibration_nerveMap f.dual.monotone.functor)
        (isCartesianFibration_of_isIso _))
  have heq : (nervePosetOpIso P).hom ≫ nerveMap f.dual.monotone.functor ≫ (nervePosetOpIso Q).inv =
      opFunctor.map (nerveMap f.monotone.functor) := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rwa [heq] at hcomp

/-- The strict fiber of `nerveMap f.monotone.functor` over a vertex `q` is isomorphic to the nerve
of the fiber subposet `{ p : P // f p = q }`. -/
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

/-- Strongly Cartesian criterion for poset functors. -/
private theorem isStronglyCartesian_of_poset {P Q : Type 1} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) {a b : P} (h : a ≤ b) {R : Q} (hR : R = f a)
    (g : R ⟶ f.monotone.functor.obj b)
    (huniv : ∀ (c : P), f c ≤ f a → c ≤ b → c ≤ a) :
    f.monotone.functor.IsStronglyCartesian g (homOfLE h) := by
  subst hR
  have hg : g = f.monotone.functor.map (homOfLE h) := Subsingleton.elim _ _
  rw [hg]
  refine ⟨fun {c} k φ' _ ↦ ?_⟩
  have hfc : f c ≤ f a := leOfHom k
  have hcb : c ≤ b := leOfHom φ'
  have hk : k = f.monotone.functor.map (homOfLE (huniv c hfc hcb)) := Subsingleton.elim _ _
  refine ⟨homOfLE (huniv c hfc hcb), ⟨hk ▸ Functor.IsHomLift.map (p := f.monotone.functor) _,
    Subsingleton.elim _ _⟩, fun _ _ ↦ Subsingleton.elim _ _⟩

/-! ### Witness 1: Non-constant presentable fibration over `Δ[1]` (adjunction `{0} ⇄ {1 < 2}`) -/

private def adjProj : ULift.{1} (Fin 3) →o ULift.{1} (Fin 2) where
  toFun x := ULift.up (if x.down = 0 then 0 else 1)
  monotone' := by
    rintro ⟨a⟩ ⟨b⟩ hab
    change (if a = 0 then (0 : Fin 2) else 1) ≤ (if b = 0 then 0 else 1)
    fin_cases a <;> fin_cases b <;> simp_all

private instance : adjProj.monotone.functor.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R g ↦ ?_
  rcases a with ⟨a⟩
  rcases R with ⟨r⟩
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
  rcases a with ⟨a'⟩
  rcases R with ⟨r'⟩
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

/-- The genuine non-constant presentable fibration `N(Fin 3) ⟶ Δ[1]` classifying the adjunction
`{0} ⇄ {1 < 2}`. -/
def adjFibration : nerve (ULift.{1} (Fin 3)) ⟶ (Δ[1] : SSet.{1}) :=
  nerveMap adjProj.monotone.functor ≫ deltaOneIsoNerveFin2.inv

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
  right_inv := by
    rintro ⟨b⟩
    cases b <;> rfl
  map_rel_iff' := by
    rintro ⟨⟨x⟩, hx⟩ ⟨⟨y⟩, hy⟩
    have hx' : (if x = 0 then (0 : Fin 2) else 1) = 1 := congrArg ULift.down hx
    have hy' : (if y = 0 then (0 : Fin 2) else 1) = 1 := congrArg ULift.down hy
    fin_cases x <;> fin_cases y <;> simp_all

/-- `adjFibration` is a presentable fibration over `Δ[1]`. -/
theorem isPresentableFibration_adjFibration :
    IsPresentableFibration.{0, 1} adjFibration := by
  have hBase : IsPresentableFibration.{0, 1} (nerveMap adjProj.monotone.functor) := by
    refine ⟨isCartesianFibration_nerveMap adjProj.monotone.functor,
      isCocartesianFibration_nerveMap_poset adjProj, fun s ↦ ?_⟩
    let q : ULift.{1} (Fin 2) := nerveEquiv s
    have hs : s = nerveEquiv.symm q := (Equiv.symm_apply_apply nerveEquiv s).symm
    rw [hs]
    let : InnerFibration (nerveMap adjProj.monotone.functor) := innerFibration_nerveMap _
    let : (strictFiber (nerveMap adjProj.monotone.functor) (nerveEquiv.symm q)).Quasicategory :=
      quasicategory_of_innerFibration (Limits.pullback.snd _ _)
    let eFib := strictFiberNervePosetIso adjProj q
    rcases q with ⟨k⟩
    fin_cases k
    · exact (isPresentable_nerve_finiteCompleteLattice PUnit.{1}).of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso (eFib ≪≫ nerveIsoOfOrderIso adjFiberZeroIso).inv)
    · exact (isPresentable_nerve_finiteCompleteLattice Bool).of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso (eFib ≪≫ nerveIsoOfOrderIso adjFiberOneIso).inv)
  exact (isPresentableFibration_iff_of_arrowIso
    (Arrow.isoMk (f := Arrow.mk (nerveMap adjProj.monotone.functor)) (g := Arrow.mk adjFibration)
      (Iso.refl _) deltaOneIsoNerveFin2.symm (by simp [adjFibration]))).1 hBase

/-- Non-constancy witness: the strict fiber of `adjFibration` over `0` is a subsingleton on
vertices while the strict fiber over `1` has two distinct vertices. -/
theorem adjFibration_nonconstant :
    Subsingleton ((strictFiber adjFibration (stdSimplex.obj₀Equiv.symm 0)) _⦋0⦌) ∧
      ∃ x y : (strictFiber adjFibration (stdSimplex.obj₀Equiv.symm 1)) _⦋0⦌, x ≠ y := by
  have hIso (i : Fin 2) :
      strictFiber adjFibration (stdSimplex.obj₀Equiv.symm i) ≅
        nerve { p : ULift.{1} (Fin 3) // adjProj p = ULift.up i } := by
    let si : (Δ[0] : SSet.{1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
    have hpb : IsPullback (𝟙 _) adjFibration (nerveMap adjProj.monotone.functor)
        deltaOneIsoNerveFin2.hom :=
      IsPullback.of_horiz_isIso ⟨by simp [adjFibration]⟩
    have hpt : deltaOneIsoNerveFin2.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
        nerveEquiv.symm (ULift.up i) := by
      apply ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    let pbPaste : IsPullback (Limits.pullback.fst adjFibration si ≫ 𝟙 _)
        (Limits.pullback.snd adjFibration si)
        (nerveMap adjProj.monotone.functor) (si ≫ deltaOneIsoNerveFin2.hom) :=
      (IsPullback.of_hasPullback adjFibration si).paste_horiz hpb
    refine pbPaste.isoPullback ≪≫
      eqToIso (congrArg (fun g : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} (Fin 2)) ↦
        Limits.pullback (nerveMap adjProj.monotone.functor) g)
        ((SSet.const_comp (stdSimplex.obj₀Equiv.symm i) deltaOneIsoNerveFin2.hom).trans
          (congrArg (SSet.const (X := (Δ[0] : SSet.{1}))) hpt))) ≪≫
      strictFiberNervePosetIso adjProj (ULift.up i)
  constructor
  · refine ⟨fun x y ↦ ?_⟩
    apply ((hIso 0).app (op ⦋0⦌)).toEquiv.injective
    have e0 := (nerveIsoOfOrderIso adjFiberZeroIso).app (op ⦋0⦌)
    apply e0.toEquiv.injective
    exact ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)
  · let e1 := (hIso 1).app (op ⦋0⦌)
    refine ⟨e1.inv (nerveEquiv.symm ⟨ULift.up 1, rfl⟩),
      e1.inv (nerveEquiv.symm ⟨ULift.up 2, rfl⟩), ?_⟩
    intro h
    have h' := congrArg (fun z ↦ (nerveEquiv (e1.hom z)).1.down) h
    have h1 : e1.hom (e1.inv (nerveEquiv.symm ⟨ULift.up 1, rfl⟩)) =
        nerveEquiv.symm ⟨ULift.up 1, rfl⟩ :=
      ConcreteCategory.congr_hom e1.inv_hom_id _
    have h2 : e1.hom (e1.inv (nerveEquiv.symm ⟨ULift.up 2, rfl⟩)) =
        nerveEquiv.symm ⟨ULift.up 2, rfl⟩ :=
      ConcreteCategory.congr_hom e1.inv_hom_id _
    rw [h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    exact absurd h' (by decide)

/-- The nondegenerate edge `𝟙 Δ[1]` of `adjFibration` yields an adjoint pair `e_! ⊣ e^*` between
the strict fibers over `0` and `1`. -/
example :
    ∃ (f : strictFiber adjFibration (stdSimplex.obj₀Equiv.symm 0) ⟶
          strictFiber adjFibration (stdSimplex.obj₀Equiv.symm 1))
      (g : strictFiber adjFibration (stdSimplex.obj₀Equiv.symm 1) ⟶
          strictFiber adjFibration (stdSimplex.obj₀Equiv.symm 0)),
      (IntervalCorrespondence.ofEdge adjFibration (𝟙 Δ[1])).IsAssociatedLeft f ∧
      (IntervalCorrespondence.ofEdge adjFibration (𝟙 Δ[1])).IsAssociatedRight g ∧
      IsQuasicategoryLeftAdjoint f g :=
  isPresentableFibration_adjFibration.exists_edge_adjointPair (𝟙 Δ[1])

/-- Pullback stability of `adjFibration` along the inclusion `{0} ↪ Δ[1]`. -/
example :
    IsPresentableFibration.{0, 1} (Limits.pullback.snd adjFibration (stdSimplex.δ (1 : Fin 2))) :=
  isPresentableFibration_adjFibration.pullback (stdSimplex.δ (1 : Fin 2))

/-! ### Witness 2: Constant product projection `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` -/

/-- Constant product projection `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` is a presentable fibration. -/
theorem isPresentableFibration_fst_deltaOne :
    IsPresentableFibration.{0, 1} (fst (Δ[1] : SSet.{1}) (Δ[1] : SSet.{1})) :=
  isPresentableFibration_fst_of_presentable (Δ[1] : SSet.{1}) (Δ[1] : SSet.{1})
    isPresentable_deltaOne

/-! ### Witness 3A: Cartesian & coCartesian fibrations whose fibers are NOT presentable -/

private def emptyProj : ULift.{1} EmptyPoset →o ULift.{1} (Fin 2) where
  toFun a := nomatch a.down
  monotone' a _ := nomatch a.down

private instance : emptyProj.monotone.functor.IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun a _ _ ↦ nomatch a.down

private instance : emptyProj.dual.monotone.functor.IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun a _ _ ↦ nomatch (OrderDual.ofDual a).down

/-- The empty fibration `N(∅) ⟶ Δ[1]`. -/
def emptyFibration : nerve (ULift.{1} EmptyPoset) ⟶ (Δ[1] : SSet.{1}) :=
  nerveMap emptyProj.monotone.functor ≫ deltaOneIsoNerveFin2.inv

/-- Negative witness (A1): `emptyFibration : N(∅) ⟶ Δ[1]` is both Cartesian and coCartesian, yet
NOT a presentable fibration because its empty fiber fails to admit the empty colimit. -/
theorem negative_emptyFiber :
    IsCartesianFibration emptyFibration ∧
    IsCocartesianFibration emptyFibration ∧
    ¬ IsPresentableFibration.{0, 1} emptyFibration := by
  have hCart : IsCartesianFibration emptyFibration :=
    isCartesianFibration_comp (isCartesianFibration_nerveMap emptyProj.monotone.functor)
      (isCartesianFibration_of_isIso deltaOneIsoNerveFin2.inv)
  have hCocart : IsCocartesianFibration emptyFibration := by
    have hBase : IsCocartesianFibration (nerveMap emptyProj.monotone.functor) :=
      isCocartesianFibration_nerveMap_poset emptyProj
    exact (isCocartesianFibration_iff_shared emptyFibration).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_comp
        (nerveMap emptyProj.monotone.functor) deltaOneIsoNerveFin2.inv
        ((isCocartesianFibration_iff_shared _).1 hBase)
        (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isIso _))
  refine ⟨hCart, hCocart, fun hp ↦ ?_⟩
  let s₀ : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hCol : PresheafAmbient.AdmitsSmallColimits.{0, 1} (strictFiber emptyFibration s₀) :=
    (hp.fiberPresentable s₀).2
  have hEmpty (d : SimplexCategoryᵒᵖ) : IsEmpty ((strictFiber emptyFibration s₀).obj d) :=
    ⟨fun x ↦ nomatch (((Limits.pullback.fst emptyFibration _).app d x).obj 0).down⟩
  let : FunctorToTypes.Small.{0} (strictFiber emptyFibration s₀) := fun d ↦
    let : IsEmpty ((strictFiber emptyFibration s₀).obj d) := hEmpty d
    inferInstance
  obtain ⟨c, -, -⟩ := hCol (K := strictFiber emptyFibration s₀)
    (𝟙 (strictFiber emptyFibration s₀))
  exact (hEmpty (op ⦋0⦌)).false (c.app (op ⦋0⦌) (simplicialRightConeVertex _))

private abbrev DiscreteBool : SSet.{1} := nerve (Discrete (ULift.{1} Bool))

set_option backward.isDefEq.respectTransparency false in
/-- Negative witness (A2): `Δ[1] ⊗ nerve (Discrete (ULift Bool)) ⟶ Δ[1]` is both Cartesian and
coCartesian with non-empty fibers, yet NOT a presentable fibration because its fiber admits no
cocone under `𝟙` (hence no binary coproduct of `false` and `true`). -/
theorem negative_nonempty_noncocompleteFiber :
    IsCartesianFibration (fst (Δ[1] : SSet.{1}) DiscreteBool) ∧
    IsCocartesianFibration (fst (Δ[1] : SSet.{1}) DiscreteBool) ∧
    ¬ IsPresentableFibration.{0, 1} (fst (Δ[1] : SSet.{1}) DiscreteBool) := by
  have pb : IsPullback (snd (Δ[1] : SSet.{1}) DiscreteBool) (fst (Δ[1] : SSet.{1}) DiscreteBool)
      (stdSimplex.isTerminalObj₀.from DiscreteBool)
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1})) :=
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _) stdSimplex.isTerminalObj₀).flip
  have hCart : IsCartesianFibration (fst (Δ[1] : SSet.{1}) DiscreteBool) :=
    isCartesianFibration_of_isPullback pb (MarkedSSet.isCartesianFibration_toPoint DiscreteBool)
  have hCocart : IsCocartesianFibration (fst (Δ[1] : SSet.{1}) DiscreteBool) :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback pb
        (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal _
          stdSimplex.isTerminalObj₀))
  refine ⟨hCart, hCocart, fun hp ↦ ?_⟩
  let s₀ : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hCol : PresheafAmbient.AdmitsSmallColimits.{0, 1}
      (strictFiber (fst (Δ[1] : SSet.{1}) DiscreteBool) s₀) :=
    (hp.fiberPresentable s₀).2
  let p := fst (Δ[1] : SSet.{1}) DiscreteBool
  let eFib : DiscreteBool ≅ strictFiber p s₀ :=
    (IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (fst := lift (SSet.const s₀) (𝟙 DiscreteBool))
      (snd := stdSimplex.isTerminalObj₀.from DiscreteBool)
      (by simp [p])
      (fun s ↦ s.fst ≫ snd _ _)
      (fun s ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, SSet.comp_const]
          have h := s.condition
          dsimp only [p] at h
          rw [h, SSet.comp_const]
        · rw [Category.assoc, lift_snd, Category.comp_id])
      (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun s m hm₁ _ ↦ by
        rw [← hm₁, Category.assoc, lift_snd, Category.comp_id]))).isoPullback
  let : FunctorToTypes.Small.{0} DiscreteBool := by
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      change Small.{0} (ComposableArrows (Discrete (ULift.{1} Bool)) n)
      refine small_of_injective (f := fun (x : ComposableArrows (Discrete (ULift.{1} Bool)) n)
        (i : Fin (n + 1)) ↦ (x.obj i).as.down) ?_
      intro x y h
      exact ComposableArrows.ext
        (fun i ↦ Discrete.ext (ULift.ext (congrFun h i)))
        (fun _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨c, hcBase, -⟩ := hCol (K := DiscreteBool) eFib.hom
  let cD : simplicialRightCone DiscreteBool ⟶ DiscreteBool := c ≫ eFib.inv
  have hcDBase : simplicialRightConeDiagram.app DiscreteBool ≫ cD = 𝟙 DiscreteBool := by
    rw [← Category.assoc, hcBase, Iso.hom_inv_id]
    rfl
  let apex : Bool := (nerveEquiv (cD.app (op ⦋0⦌) (simplicialRightConeVertex DiscreteBool))).as.down
  have hEq (b : Bool) : b = apex := by
    let v : DiscreteBool _⦋0⦌ := nerveEquiv.symm (Discrete.mk (ULift.up b))
    let edge : (Δ[1] : SSet.{1}) ⟶ DiscreteBool :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const v ×ₘ 𝟙 (Δ[0] : SSet.{1})) ≫ cD
    let arr : ComposableArrows (Discrete (ULift.{1} Bool)) 1 := SSet.yonedaEquiv edge
    have hEqObj : (arr.obj 0).as.down = (arr.obj 1).as.down :=
      congrArg ULift.down (Discrete.eq_of_hom (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))))
    have hSrc : arr.obj 0 = Discrete.mk (ULift.up b) := by
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ edge = SSet.const v := by
        dsimp only [edge]
        rw [← Category.assoc, ← Category.assoc]
        have hδ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
          apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
          apply congrArg stdSimplex.map
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext i
          fin_cases i
          rfl
        rw [hδ, simplicialJoinInl_naturality]
        change (SSet.const v ≫ simplicialRightConeDiagram.app DiscreteBool) ≫ cD = SSet.const v
        rw [Category.assoc, hcDBase, Category.comp_id]
      have h0' := congrArg (fun f : (Δ[0] : SSet.{1}) ⟶ DiscreteBool ↦
        (SSet.yonedaEquiv f).obj 0) h0
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h0'
      exact h0'
    have hTgt : arr.obj 1 = nerveEquiv (cD.app (op ⦋0⦌) (simplicialRightConeVertex DiscreteBool)) := by
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ edge =
          simplicialRightConePoint.app DiscreteBool ≫ cD := by
        dsimp only [edge]
        rw [← Category.assoc, ← Category.assoc]
        have hδ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] := by
          apply (cancel_mono (simplicialJoinStdIso 0 0).hom).1
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
          apply congrArg stdSimplex.map
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext i
          fin_cases i
          rfl
        rw [hδ, simplicialJoinInr_naturality, Category.id_comp]
        rfl
      have h1' := congrArg (fun f : (Δ[0] : SSet.{1}) ⟶ DiscreteBool ↦
        (SSet.yonedaEquiv f).obj 0) h1
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h1'
      exact h1'
    rw [hSrc, hTgt] at hEqObj
    exact hEqObj
  exact Bool.false_ne_true ((hEq false).trans (hEq true).symm)

/-! ### Witness 3B: Cartesian fibration with presentable fibers failing `IsCocartesianFibration` -/

private def forkProj : ULift.{1} ForkPoset →o ULift.{1} (Fin 2) where
  toFun x := ULift.up (forkProjFun x.down)
  monotone' := by
    rintro ⟨x⟩ ⟨y⟩ h
    have h' : forkLe x y = true := h
    cases x <;> cases y <;> simp_all [forkProjFun, forkLe]

private instance : forkProj.monotone.functor.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun a R g ↦ ?_
  rcases a with ⟨a⟩
  rcases R with ⟨r⟩
  cases a
  · have hle : r ≤ (0 : Fin 2) := (leOfHom g : ULift.up r ≤ ULift.up (0 : Fin 2))
    have hr : r = 0 := by fin_cases r <;> simp_all
    subst hr
    exact ⟨ULift.up .a0, homOfLE le_rfl,
      isStronglyCartesian_of_poset forkProj (a := ULift.up .a0) (b := ULift.up .a0)
        le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩
  · have hle : r ≤ (0 : Fin 2) := (leOfHom g : ULift.up r ≤ ULift.up (0 : Fin 2))
    have hr : r = 0 := by fin_cases r <;> simp_all
    subst hr
    exact ⟨ULift.up .a1, homOfLE le_rfl,
      isStronglyCartesian_of_poset forkProj (a := ULift.up .a1) (b := ULift.up .a1)
        le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩
  · fin_cases r
    · exact ⟨ULift.up .a0, homOfLE (show forkLe .a0 .b0 = true from rfl),
        isStronglyCartesian_of_poset forkProj (a := ULift.up .a0) (b := ULift.up .b0)
          (show forkLe .a0 .b0 = true from rfl) rfl g (fun ⟨c⟩ hfc hcb ↦ by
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
          (show forkLe .a0 .b1 = true from rfl) rfl g (fun ⟨c⟩ hfc hcb ↦ by
            have hfc' : forkProjFun c ≤ 0 := hfc
            have hcb' : forkLe c .b1 = true := hcb
            change forkLe c .a0 = true
            cases c <;> simp_all [forkProjFun, forkLe])⟩
    · exact ⟨ULift.up .b1, homOfLE le_rfl,
        isStronglyCartesian_of_poset forkProj (a := ULift.up .b1) (b := ULift.up .b1)
          le_rfl rfl g (fun _ _ hcb ↦ hcb)⟩

/-- The Cartesian fibration `N(ForkPoset) ⟶ Δ[1]` with both fibers isomorphic to `Δ[1]`
(presentable), which fails to be coCartesian because `a₁` admits no lift of `0 ⟶ 1`. -/
def forkFibration : nerve (ULift.{1} ForkPoset) ⟶ (Δ[1] : SSet.{1}) :=
  nerveMap forkProj.monotone.functor ≫ deltaOneIsoNerveFin2.inv

private def forkFiberZeroIso :
    { p : ULift.{1} ForkPoset // forkProj p = ULift.up 0 } ≃o ULift.{1} Bool where
  toFun x := ULift.up (match x.1.down with
    | .a0 => false
    | .a1 => true
    | .b0 => true
    | .b1 => true)
  invFun b := if b.down then ⟨ULift.up .a1, rfl⟩ else ⟨ULift.up .a0, rfl⟩
  left_inv := by
    rintro ⟨⟨x⟩, hx⟩
    have hx' : (match x with
      | .a0 => (0 : Fin 2)
      | .a1 => 0
      | .b0 => 1
      | .b1 => 1) = 0 := congrArg ULift.down hx
    cases x <;> simp_all
  right_inv := by rintro ⟨b⟩; cases b <;> rfl
  map_rel_iff' := by
    rintro ⟨⟨x⟩, hx⟩ ⟨⟨y⟩, hy⟩
    have hx' : (match x with
      | .a0 => (0 : Fin 2)
      | .a1 => 0
      | .b0 => 1
      | .b1 => 1) = 0 := congrArg ULift.down hx
    have hy' : (match y with
      | .a0 => (0 : Fin 2)
      | .a1 => 0
      | .b0 => 1
      | .b1 => 1) = 0 := congrArg ULift.down hy
    cases x <;> cases y <;> simp_all [LE.le, forkLe]

private def forkFiberOneIso :
    { p : ULift.{1} ForkPoset // forkProj p = ULift.up 1 } ≃o ULift.{1} Bool where
  toFun x := ULift.up (match x.1.down with
    | .a0 => true
    | .a1 => true
    | .b0 => false
    | .b1 => true)
  invFun b := if b.down then ⟨ULift.up .b1, rfl⟩ else ⟨ULift.up .b0, rfl⟩
  left_inv := by
    rintro ⟨⟨x⟩, hx⟩
    have hx' : (match x with
      | .a0 => (0 : Fin 2)
      | .a1 => 0
      | .b0 => 1
      | .b1 => 1) = 1 := congrArg ULift.down hx
    cases x <;> simp_all
  right_inv := by rintro ⟨b⟩; cases b <;> rfl
  map_rel_iff' := by
    rintro ⟨⟨x⟩, hx⟩ ⟨⟨y⟩, hy⟩
    have hx' : (match x with
      | .a0 => (0 : Fin 2)
      | .a1 => 0
      | .b0 => 1
      | .b1 => 1) = 1 := congrArg ULift.down hx
    have hy' : (match y with
      | .a0 => (0 : Fin 2)
      | .a1 => 0
      | .b0 => 1
      | .b1 => 1) = 1 := congrArg ULift.down hy
    cases x <;> cases y <;> simp_all [LE.le, forkLe]

set_option backward.isDefEq.respectTransparency false in
/-- Negative witness (B): `forkFibration` is a Cartesian fibration whose every strict fiber is a
presentable ∞-category (`≅ Δ[1]`), yet it is NOT coCartesian and therefore NOT a presentable
fibration. -/
theorem negative_cartesian_presentableFibers_not_cocartesian :
    IsCartesianFibration forkFibration ∧
    (∀ s : (Δ[1] : SSet.{1}) _⦋0⦌, IsPresentableQuasicategory.{0, 1} (strictFiber forkFibration s)) ∧
    ¬ IsCocartesianFibration forkFibration ∧
    ¬ IsPresentableFibration.{0, 1} forkFibration := by
  have hCart : IsCartesianFibration forkFibration :=
    isCartesianFibration_comp (isCartesianFibration_nerveMap forkProj.monotone.functor)
      (isCartesianFibration_of_isIso deltaOneIsoNerveFin2.inv)
  have hFib : ∀ s : (Δ[1] : SSet.{1}) _⦋0⦌,
      IsPresentableQuasicategory.{0, 1} (strictFiber forkFibration s) := by
    intro s
    let sc : (Δ[0] : SSet.{1}) ⟶ Δ[1] := SSet.const s
    have hpb : IsPullback (𝟙 _) forkFibration (nerveMap forkProj.monotone.functor)
        deltaOneIsoNerveFin2.hom :=
      IsPullback.of_horiz_isIso ⟨by simp [forkFibration]⟩
    let q : ULift.{1} (Fin 2) := nerveEquiv (deltaOneIsoNerveFin2.hom.app (op ⦋0⦌) s)
    have hs : deltaOneIsoNerveFin2.hom.app (op ⦋0⦌) s = nerveEquiv.symm q :=
      (Equiv.symm_apply_apply nerveEquiv _).symm
    let pbPaste : IsPullback (Limits.pullback.fst forkFibration sc ≫ 𝟙 _)
        (Limits.pullback.snd forkFibration sc)
        (nerveMap forkProj.monotone.functor) (sc ≫ deltaOneIsoNerveFin2.hom) :=
      (IsPullback.of_hasPullback forkFibration sc).paste_horiz hpb
    let eFib : strictFiber forkFibration s ≅ nerve { p : ULift.{1} ForkPoset // forkProj p = q } :=
      pbPaste.isoPullback ≪≫
        eqToIso (congrArg (fun g : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} (Fin 2)) ↦
          Limits.pullback (nerveMap forkProj.monotone.functor) g)
          ((SSet.const_comp s deltaOneIsoNerveFin2.hom).trans
            (congrArg (SSet.const (X := (Δ[0] : SSet.{1}))) hs))) ≪≫
        strictFiberNervePosetIso forkProj q
    let : InnerFibration forkFibration := hCart.innerFibration
    let : (strictFiber forkFibration s).Quasicategory :=
      quasicategory_of_innerFibration (Limits.pullback.snd _ _)
    rcases q with ⟨k⟩
    fin_cases k
    · exact (isPresentable_nerve_finiteCompleteLattice Bool).of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso (eFib ≪≫ nerveIsoOfOrderIso forkFiberZeroIso).inv)
    · exact (isPresentable_nerve_finiteCompleteLattice Bool).of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso (eFib ≪≫ nerveIsoOfOrderIso forkFiberOneIso).inv)
  have hNotCocart : ¬ IsCocartesianFibration forkFibration := by
    rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
    rintro ⟨-, h⟩
    let x : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} ForkPoset) :=
      SSet.const (nerveEquiv.symm (ULift.up .a1))
    have hx : x ≫ forkFibration = stdSimplex.δ (1 : Fin 2) ≫ 𝟙 Δ[1] := by
      apply (cancel_mono deltaOneIsoNerveFin2.hom).1
      rw [Category.assoc, show forkFibration ≫ deltaOneIsoNerveFin2.hom =
        nerveMap forkProj.monotone.functor by simp [forkFibration], Category.comp_id]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      dsimp only [x]
      rw [SSet.yonedaEquiv_const]
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      fin_cases i
      change ULift.up (0 : Fin 2) =
        ULift.up ((stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)))).toOrderHom 0)
      have hδ1 : stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1])) =
          SimplexCategory.δ (1 : Fin 2) :=
        (congrArg stdSimplex.objEquiv (SSet.yonedaEquiv_map.{1} (SimplexCategory.δ (1 : Fin 2)))).trans
          (Equiv.apply_symm_apply _ _)
      rw [hδ1]
      rfl
    obtain ⟨e, he0, heOver, -⟩ := h (𝟙 Δ[1]) x hx
    let arr : ComposableArrows (ULift.{1} ForkPoset) 1 := SSet.yonedaEquiv e
    have hsrc : arr.obj 0 = ULift.up .a1 := by
      have h0 := congrArg (fun f : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} ForkPoset) ↦
        (SSet.yonedaEquiv f).obj 0) he0
      dsimp only [x] at h0
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h0
      exact h0
    have htgt : forkProj (arr.obj 1) = ULift.up 1 := by
      have h1 : (stdSimplex.δ (0 : Fin 2) ≫ e) ≫ nerveMap forkProj.monotone.functor =
          stdSimplex.δ (0 : Fin 2) ≫ deltaOneIsoNerveFin2.hom := by
        have hcomp : e ≫ nerveMap forkProj.monotone.functor =
            (e ≫ forkFibration) ≫ deltaOneIsoNerveFin2.hom := by
          simp [forkFibration]
        rw [Category.assoc, hcomp, heOver, Category.id_comp]
      have h1' := congrArg (fun f : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} (Fin 2)) ↦
        (SSet.yonedaEquiv f).obj 0) h1
      rw [SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h1'
      have hδ0 : stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1])) =
          SimplexCategory.δ (0 : Fin 2) :=
        (congrArg stdSimplex.objEquiv (SSet.yonedaEquiv_map.{1} (SimplexCategory.δ (0 : Fin 2)))).trans
          (Equiv.apply_symm_apply _ _)
      have hrhs : (deltaOneIsoNerveFin2.hom.app (op ⦋0⦌)
          (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]))).obj 0 =
          ULift.up (1 : Fin 2) := by
        change ULift.up ((stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)))).toOrderHom 0) = _
        rw [hδ0]
        rfl
      exact h1'.trans hrhs
    have hle : arr.obj 0 ≤ arr.obj 1 := leOfHom (arr.map (homOfLE (by decide)))
    rw [hsrc] at hle
    rcases hy : arr.obj 1 with ⟨y⟩
    rw [hy] at htgt hle
    have hle' : forkLe .a1 y = true := hle
    have htgt' : forkProjFun y = 1 := congrArg ULift.down htgt
    cases y <;> simp_all [forkProjFun, forkLe]
  exact ⟨hCart, hFib, hNotCocart, fun hp ↦ hNotCocart hp.isCocartesian⟩

end

end HigherToposTheory.Examples.PresentableFibrations
