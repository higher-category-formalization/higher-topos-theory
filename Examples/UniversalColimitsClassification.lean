module

import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.InitialFinalObjects
import Mathlib.Order.CompleteLattice.Basic

/-!
# Moving witness and negative control for HTT Proposition 6.1.1.4

1. **Positive moving witness (`X = Δ[1] : SSet.{1}`)**:
   - `Δ[1]` is a presentable ∞-category at smallness universe `0` (via `Δ[1] ≅ nerve (ULift Bool)`)
     admitting all finite limits (`AdmitsFiniteColimits Δ[1].op`) and universal `0`-small colimits.
   - We construct an explicit classifying functor
     `arrowClassifierDeltaOne : (SSet.uliftFunctor.{2, 1}).obj (Δ[1] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{1}`
     and prove **unconditionally** that it classifies `arrowEndpoint (Δ[1] : SSet.{1}) 1` and
     factors through `largePrLOp.{0}`.
   - The family is genuinely non-constant / moving: the fiber over `0` is `Δ[0]` (unique object),
     the fiber over `1` is `Δ[1]` (two distinct objects `0 ≠ 1`), and the pullback functor along
     the non-degenerate edge `0 → 1` is the non-equivalence `Δ[1] ⟶ Δ[0]`.
2. **Negative control (`Y = nerve (ULift.{1} DiamondLattice)`)**:
   - The 5-element non-distributive diamond lattice `M₃ = {⊥, a, b, c, ⊤}` gives a presentable
     ∞-category admitting all finite limits (`AdmitsFiniteColimits Y.op`), yet pullback along
     `c → ⊤` fails to preserve the binary coproduct `a ∨ b = ⊤` (`(c ∧ a) ∨ (c ∧ b) = ⊥ ≠ c`).
   - By HTT Proposition 6.1.1.4 (`presentable_and_universalColimits_of_exists_classifying_prLOp`),
     no classifying functor of `arrowEndpoint Y 1` can factor through `largePrLOp.{0}`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-! ### Reusable helpers for nerves of small complete lattices in `SSet.{1}` -/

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

private def nervePosetOpIso (P : Type 1) [PartialOrder P] :
    (nerve P).op ≅ nerve Pᵒᵈ :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso
      { toFun := fun x ↦
          { obj := fun i ↦ OrderDual.toDual (x.obj i.rev)
            map := fun {i j} h ↦ homOfLE (leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun x ↦
          { obj := fun i ↦ OrderDual.ofDual (x.obj i.rev)
            map := fun {i j} h ↦ homOfLE (leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))))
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

private theorem admitsFiniteColimits_op_nerve_completeLattice (P : Type 1) [CompleteLattice P] :
    AdmitsFiniteColimits (nerve P).op := by
  let : (nerve P).op.Quasicategory := quasicategory_op
  have hCol : PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve Pᵒᵈ) :=
    admitsSmallColimits_nerve_completeLattice Pᵒᵈ
  have hColOp : PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P).op :=
    admitsSmallColimits_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (nervePosetOpIso P).inv) hCol
  intro K hKf d
  have : FunctorToTypes.Small.{0} K := fun _ ↦ inferInstance
  exact hColOp d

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

/-! ### Part 1: Positive moving witness `X = Δ[1] : SSet.{1}` -/

private def deltaOneIsoNerveBool : (Δ[1] : SSet.{1}) ≅ nerve (ULift.{1} Bool) :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso
      { toFun := fun f ↦
          { obj := fun i ↦ ULift.up (decide ((stdSimplex.objEquiv f).toOrderHom i = 1))
            map := fun {i j} h ↦ homOfLE (by
              have hle : (stdSimplex.objEquiv f).toOrderHom i ≤
                  (stdSimplex.objEquiv f).toOrderHom j :=
                (stdSimplex.objEquiv f).toOrderHom.monotone (leOfHom h)
              change decide ((stdSimplex.objEquiv f).toOrderHom i = 1) ≤
                decide ((stdSimplex.objEquiv f).toOrderHom j = 1)
              generalize (stdSimplex.objEquiv f).toOrderHom i = hi at hle ⊢
              generalize (stdSimplex.objEquiv f).toOrderHom j = hj at hle ⊢
              fin_cases hi <;> fin_cases hj <;> simp_all)
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun g ↦
          stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk
              ⟨fun i ↦ if (g.obj i).down then 1 else 0,
               fun {i j} h ↦ by
                 have hle : g.obj i ≤ g.obj j := leOfHom (g.map (homOfLE h))
                 have hle' : (g.obj i).down ≤ (g.obj j).down := hle
                 cases h1 : (g.obj i).down <;> cases h2 : (g.obj j).down <;> simp_all
                 exact absurd hle' (by decide)⟩)
        left_inv := fun f ↦ by
          apply stdSimplex.objEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          change (if decide ((stdSimplex.objEquiv f).toOrderHom i = 1) then (1 : Fin 2) else 0) = _
          generalize (stdSimplex.objEquiv f).toOrderHom i = k
          fin_cases k <;> rfl
        right_inv := fun g ↦ ComposableArrows.ext (fun i ↦ by
          apply ULift.ext
          change decide ((if (g.obj i).down then (1 : Fin 2) else 0) = 1) = (g.obj i).down
          cases (g.obj i).down <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _) })
    (fun {d e} α ↦ by
      ext f i
      rfl)

private theorem isPresentable_deltaOne :
    IsPresentableQuasicategory.{0, 1} (Δ[1] : SSet.{1}) :=
  (isPresentable_nerve_finiteCompleteLattice Bool).of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso deltaOneIsoNerveBool.inv)

private theorem isPresentable_deltaZero :
    IsPresentableQuasicategory.{0, 1} (Δ[0] : SSet.{1}) := by
  let e : (Δ[0] : SSet.{1}) ≅ nerve (ULift.{1, 0} PUnit.{1}) :=
    NatIso.ofComponents
      (fun d ↦ Equiv.toIso
        { toFun := fun _ ↦
            { obj := fun _ ↦ ULift.up PUnit.unit
              map := fun _ ↦ homOfLE le_rfl
              map_id := fun _ ↦ rfl
              map_comp := fun _ _ ↦ rfl }
          invFun := fun _ ↦ stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
          left_inv := fun f ↦ by
            apply stdSimplex.objEquiv.injective
            rw [Equiv.apply_symm_apply]
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
            exact Subsingleton.elim (α := Fin 1) _ _
          right_inv := fun g ↦
            ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _) })
      (fun _ ↦ by ext f)
  exact (isPresentable_nerve_finiteCompleteLattice PUnit.{1}).of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.inv)

private theorem admitsFiniteColimits_op_deltaOne :
    AdmitsFiniteColimits (Δ[1] : SSet.{1}).op := by
  let : (Δ[1] : SSet.{1}).op.Quasicategory := quasicategory_op
  let : (nerve (ULift.{1} Bool)).op.Quasicategory := quasicategory_op
  let e : (Δ[1] : SSet.{1}).op ≅ (nerve (ULift.{1} Bool)).op :=
    SSet.opFunctor.mapIso deltaOneIsoNerveBool
  have hCol := admitsFiniteColimits_op_nerve_completeLattice (ULift.{1} Bool)
  intro K _ d
  obtain ⟨q, hqBase, hqCol⟩ := hCol K (d ≫ e.hom)
  refine ⟨q ≫ e.inv, ?_,
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.inv) q).2 hqCol⟩
  rw [← Category.assoc, hqBase, Category.assoc, e.hom_inv_id, Category.comp_id]

private def fin2OrderToFin3 (g : Fin 2 →o Fin 2) : Fin 3 :=
  if g 1 = 0 then 0 else if g 0 = 0 then 1 else 2

private def fin3ToFin2Order (k : Fin 3) : Fin 2 →o Fin 2 :=
  match k with
  | ⟨0, _⟩ => ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
  | ⟨1, _⟩ => ⟨fun i ↦ i, fun _ _ h ↦ h⟩
  | ⟨2, _⟩ => ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩

private theorem fin2OrderToFin3_mono {g₁ g₂ : Fin 2 →o Fin 2} (h : ∀ i, g₁ i ≤ g₂ i) :
    fin2OrderToFin3 g₁ ≤ fin2OrderToFin3 g₂ := by
  dsimp only [fin2OrderToFin3]
  have h0 := h 0; have h1 := h 1
  have hm1 := g₁.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have hm2 := g₂.monotone (show (0 : Fin 2) ≤ 1 by decide)
  generalize g₁ 0 = a0 at h0 hm1 ⊢
  generalize g₁ 1 = a1 at h1 hm1 ⊢
  generalize g₂ 0 = b0 at h0 hm2 ⊢
  generalize g₂ 1 = b1 at h1 hm2 ⊢
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> simp_all

private theorem fin3ToFin2Order_fin2OrderToFin3 (g : Fin 2 →o Fin 2) (i : Fin 2) :
    fin3ToFin2Order (fin2OrderToFin3 g) i = g i := by
  have hm := g.monotone (show (0 : Fin 2) ≤ 1 by decide)
  dsimp only [fin2OrderToFin3, fin3ToFin2Order]
  generalize h0 : g 0 = a0 at hm
  generalize h1 : g 1 = a1 at hm
  fin_cases a0 <;> fin_cases a1 <;> fin_cases i <;> simp_all <;> rfl

private theorem fin2OrderToFin3_fin3ToFin2Order (k : Fin 3) :
    fin2OrderToFin3 (fin3ToFin2Order k) = k := by
  fin_cases k <;> rfl

private def arrowDeltaOneEval {n : SimplexCategory}
    (f : ((ihom (Δ[1] : SSet.{1})).obj Δ[1]).obj (op n))
    (i : Fin (n.len + 1)) (j : Fin 2) : Fin 2 :=
  (stdSimplex.objEquiv ((uncurry (SSet.yonedaEquiv.symm f)).app (op ⦋0⦌)
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ j),
     stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n i)⟩)).toOrderHom 0

private theorem arrowDeltaOneEval_mono {n : SimplexCategory}
    (f : ((ihom (Δ[1] : SSet.{1})).obj Δ[1]).obj (op n))
    {i₁ i₂ : Fin (n.len + 1)} {j₁ j₂ : Fin 2} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    arrowDeltaOneEval f i₁ j₁ ≤ arrowDeltaOneEval f i₂ j₂ := by
  let u : (Δ[1] : SSet.{1}) ⊗ stdSimplex.obj n ⟶ Δ[1] := uncurry (SSet.yonedaEquiv.symm f)
  let α : ⦋1⦌ ⟶ n := SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then i₁ else i₂, by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  let β : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then j₁ else j₂, by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  let e := u.app (op ⦋1⦌) ⟨stdSimplex.objEquiv.symm β, stdSimplex.objEquiv.symm α⟩
  have h0 := ConcreteCategory.congr_hom (u.naturality (SimplexCategory.δ (1 : Fin 2)).op)
    ⟨stdSimplex.objEquiv.symm β, stdSimplex.objEquiv.symm α⟩
  have h1 := ConcreteCategory.congr_hom (u.naturality (SimplexCategory.δ (0 : Fin 2)).op)
    ⟨stdSimplex.objEquiv.symm β, stdSimplex.objEquiv.symm α⟩
  have hSrc : arrowDeltaOneEval f i₁ j₁ = (stdSimplex.objEquiv e).toOrderHom 0 := by
    have hEq0 : ((Δ[1] : SSet.{1}) ⊗ stdSimplex.obj n).map (SimplexCategory.δ (1 : Fin 2)).op
        ⟨stdSimplex.objEquiv.symm β, stdSimplex.objEquiv.symm α⟩ =
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ j₁),
         stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n i₁)⟩ := by
      apply Prod.ext
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext t; fin_cases t; rfl
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext t; fin_cases t; rfl
    have := congrArg (fun x ↦ (stdSimplex.objEquiv x).toOrderHom 0) h0
    change (stdSimplex.objEquiv (u.app (op ⦋0⦌)
      (((Δ[1] : SSet.{1}) ⊗ stdSimplex.obj n).map (SimplexCategory.δ (1 : Fin 2)).op
        ⟨stdSimplex.objEquiv.symm β, stdSimplex.objEquiv.symm α⟩))).toOrderHom 0 =
      (stdSimplex.objEquiv e).toOrderHom 0 at this
    rwa [hEq0] at this
  have hTgt : arrowDeltaOneEval f i₂ j₂ = (stdSimplex.objEquiv e).toOrderHom 1 := by
    have hEq1 : ((Δ[1] : SSet.{1}) ⊗ stdSimplex.obj n).map (SimplexCategory.δ (0 : Fin 2)).op
        ⟨stdSimplex.objEquiv.symm β, stdSimplex.objEquiv.symm α⟩ =
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ j₂),
         stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n i₂)⟩ := by
      apply Prod.ext
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext t; fin_cases t; rfl
      · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext t; fin_cases t; rfl
    have := congrArg (fun x ↦ (stdSimplex.objEquiv x).toOrderHom 0) h1
    change (stdSimplex.objEquiv (u.app (op ⦋0⦌)
      (((Δ[1] : SSet.{1}) ⊗ stdSimplex.obj n).map (SimplexCategory.δ (0 : Fin 2)).op
        ⟨stdSimplex.objEquiv.symm β, stdSimplex.objEquiv.symm α⟩))).toOrderHom 0 =
      (stdSimplex.objEquiv e).toOrderHom 1 at this
    rwa [hEq1] at this
  rw [hSrc, hTgt]
  exact (stdSimplex.objEquiv e).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)

private def arrowDeltaOneToDeltaTwoFun (n : SimplexCategory)
    (f : ((ihom (Δ[1] : SSet.{1})).obj Δ[1]).obj (op n)) : (Δ[2] : SSet.{1}).obj (op n) :=
  stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦ fin2OrderToFin3 ⟨fun j ↦ arrowDeltaOneEval f i j,
          fun _ _ hj ↦ arrowDeltaOneEval_mono f le_rfl hj⟩,
       fun _ _ hi ↦ fin2OrderToFin3_mono (fun _ ↦ arrowDeltaOneEval_mono f hi le_rfl)⟩)

private theorem fin3ToFin2Order_mono {k₁ k₂ : Fin 3} {j₁ j₂ : Fin 2}
    (hk : k₁ ≤ k₂) (hj : j₁ ≤ j₂) : fin3ToFin2Order k₁ j₁ ≤ fin3ToFin2Order k₂ j₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp_all [fin3ToFin2Order] <;> decide

private def deltaTwoToArrowUncurry (n : SimplexCategory) (g : (Δ[2] : SSet.{1}).obj (op n)) :
    (Δ[1] : SSet.{1}) ⊗ stdSimplex.obj n ⟶ Δ[1] where
  app m := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        ⟨fun t ↦ fin3ToFin2Order ((stdSimplex.objEquiv g).toOrderHom
            ((stdSimplex.objEquiv p.2).toOrderHom t))
            ((stdSimplex.objEquiv p.1).toOrderHom t),
         fun {a b} hab ↦
           fin3ToFin2Order_mono
             ((stdSimplex.objEquiv g).toOrderHom.monotone
               ((stdSimplex.objEquiv p.2).toOrderHom.monotone hab))
             ((stdSimplex.objEquiv p.1).toOrderHom.monotone hab)⟩)
  naturality {m m'} α := by
    ext ⟨p1, p2⟩
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
    rfl

private def deltaTwoToArrowDeltaOneFun (n : SimplexCategory)
    (g : (Δ[2] : SSet.{1}).obj (op n)) : ((ihom (Δ[1] : SSet.{1})).obj Δ[1]).obj (op n) :=
  SSet.yonedaEquiv (curry (deltaTwoToArrowUncurry n g))

/-- Isomorphism identifying the arrow quasicategory `O_{Δ[1]} = Fun(Δ[1], Δ[1])` with `Δ[2]`,
sending `0 ↦ (0 → 0)`, `1 ↦ (0 → 1)`, `2 ↦ (1 → 1)`. -/
private def arrowDeltaOneIsoDeltaTwo :
    (ihom (Δ[1] : SSet.{1})).obj Δ[1] ≅ (Δ[2] : SSet.{1}) := by
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := arrowDeltaOneToDeltaTwoFun d.unop
      invFun := deltaTwoToArrowDeltaOneFun d.unop
      left_inv := fun f ↦ by
        apply SSet.yonedaEquiv.symm.injective
        apply uncurry_injective
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; rintro ⟨p1, p2⟩
        have hEq : uncurry (SSet.yonedaEquiv.symm (deltaTwoToArrowDeltaOneFun d.unop
            (arrowDeltaOneToDeltaTwoFun d.unop f))) =
            deltaTwoToArrowUncurry d.unop (arrowDeltaOneToDeltaTwoFun d.unop f) := by
          dsimp only [deltaTwoToArrowDeltaOneFun]
          rw [Equiv.symm_apply_apply, uncurry_curry]
        rw [hEq]
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
        change fin3ToFin2Order (fin2OrderToFin3 _) _ = _
        rw [fin3ToFin2Order_fin2OrderToFin3]
        dsimp only [arrowDeltaOneEval]
        have hNat := ConcreteCategory.congr_hom
          ((uncurry (SSet.yonedaEquiv.symm f)).naturality (SimplexCategory.const ⦋0⦌ m.unop t).op)
          ⟨p1, p2⟩
        have h0 := congrArg (fun x ↦ (stdSimplex.objEquiv x).toOrderHom 0) hNat
        have hPair : ((Δ[1] : SSet.{1}) ⊗ stdSimplex.obj d.unop).map
            (SimplexCategory.const ⦋0⦌ m.unop t).op ⟨p1, p2⟩ =
            ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌
              ((stdSimplex.objEquiv p1).toOrderHom t)),
             stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ d.unop
              ((stdSimplex.objEquiv p2).toOrderHom t))⟩ := by
          apply Prod.ext
          · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
            apply OrderHom.ext; funext s; fin_cases s; rfl
          · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
            apply OrderHom.ext; funext s; fin_cases s; rfl
        change (stdSimplex.objEquiv ((uncurry (SSet.yonedaEquiv.symm f)).app (op ⦋0⦌)
          (((Δ[1] : SSet.{1}) ⊗ stdSimplex.obj d.unop).map
            (SimplexCategory.const ⦋0⦌ m.unop t).op ⟨p1, p2⟩))).toOrderHom 0 = _ at h0
        rwa [hPair] at h0
      right_inv := fun g ↦ by
        apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        have hEq : uncurry (SSet.yonedaEquiv.symm (deltaTwoToArrowDeltaOneFun d.unop g)) =
            deltaTwoToArrowUncurry d.unop g := by
          dsimp only [deltaTwoToArrowDeltaOneFun]
          rw [Equiv.symm_apply_apply, uncurry_curry]
        have hPt (j : Fin 2) :
            arrowDeltaOneEval (deltaTwoToArrowDeltaOneFun d.unop g) i j =
            fin3ToFin2Order ((stdSimplex.objEquiv g).toOrderHom i) j := by
          dsimp only [arrowDeltaOneEval]
          rw [hEq]
          rfl
        have hFun : (⟨fun j ↦ arrowDeltaOneEval (deltaTwoToArrowDeltaOneFun d.unop g) i j,
            fun _ _ hj ↦ arrowDeltaOneEval_mono _ le_rfl hj⟩ : Fin 2 →o Fin 2) =
            fin3ToFin2Order ((stdSimplex.objEquiv g).toOrderHom i) := by
          apply OrderHom.ext; funext j; exact hPt j
        change fin2OrderToFin3 _ = _
        exact (congrArg fin2OrderToFin3 hFun).trans (fin2OrderToFin3_fin3ToFin2Order _) }) ?_
  intro d e α
  ext f
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change fin2OrderToFin3 ⟨fun j ↦ arrowDeltaOneEval (((ihom (Δ[1] : SSet.{1})).obj Δ[1]).map α f) i j, _⟩ =
    fin2OrderToFin3 ⟨fun j ↦ arrowDeltaOneEval f (α.unop.toOrderHom i) j, _⟩
  congr 1

private theorem arrowDeltaOneIsoDeltaTwo_hom_proj :
    arrowDeltaOneIsoDeltaTwo.hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      arrowEndpoint (Δ[1] : SSet.{1}) 1 := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro f
  apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  have hL : (stdSimplex.objEquiv ((arrowDeltaOneIsoDeltaTwo.hom ≫
      stdSimplex.map (SimplexCategory.σ (1 : Fin 2))).app d f)).toOrderHom i =
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        (fin2OrderToFin3 ⟨fun j ↦ arrowDeltaOneEval f i j,
          fun _ _ hj ↦ arrowDeltaOneEval_mono f le_rfl hj⟩) := rfl
  have hR : (stdSimplex.objEquiv ((arrowEndpoint (Δ[1] : SSet.{1}) 1).app d f)).toOrderHom i =
      arrowDeltaOneEval f i 1 := by
    have hNat := ConcreteCategory.congr_hom
      ((arrowEndpoint (Δ[1] : SSet.{1}) 1).naturality (SimplexCategory.const ⦋0⦌ d.unop i).op) f
    have h0 := congrArg (fun x ↦ (stdSimplex.objEquiv x).toOrderHom 0) hNat
    refine h0.symm.trans ?_
    have hMap : SSet.yonedaEquiv.symm ((((ihom (Δ[1] : SSet.{1})).obj Δ[1]).map
        (SimplexCategory.const ⦋0⦌ d.unop i).op) f) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop i) ≫ SSet.yonedaEquiv.symm f := by
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x
      change ((ihom (Δ[1] : SSet.{1})).obj Δ[1]).map (stdSimplex.objEquiv x).op
          (((ihom (Δ[1] : SSet.{1})).obj Δ[1]).map (SimplexCategory.const ⦋0⦌ d.unop i).op f) =
        ((ihom (Δ[1] : SSet.{1})).obj Δ[1]).map
          (stdSimplex.objEquiv x ≫ SimplexCategory.const ⦋0⦌ d.unop i).op f
      rw [op_comp, Functor.map_comp]; rfl
    have hPt : ((arrowEndpoint (Δ[1] : SSet.{1}) 1).app (op ⦋0⦌)
        ((((ihom (Δ[1] : SSet.{1})).obj Δ[1]).map (SimplexCategory.const ⦋0⦌ d.unop i).op) f)) =
        SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop i) ≫
          SSet.yonedaEquiv.symm f ≫ arrowEndpoint (Δ[1] : SSet.{1}) 1) := by
      rw [← Category.assoc, ← hMap, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (stdSimplex.objEquiv ((arrowEndpoint (Δ[1] : SSet.{1}) 1).app (op ⦋0⦌)
      ((((ihom (Δ[1] : SSet.{1})).obj Δ[1]).map (SimplexCategory.const ⦋0⦌ d.unop i).op) f))).toOrderHom 0 = _
    rw [hPt]
    have hEv : SSet.yonedaEquiv.symm f ≫ arrowEndpoint (Δ[1] : SSet.{1}) 1 =
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
          uncurry (SSet.yonedaEquiv.symm f) := by
      unfold arrowEndpoint
      apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x
      rfl
    rw [hEv, ← Category.assoc]
    dsimp only [arrowDeltaOneEval]
    congr 2
  rw [hL, hR]
  change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
    (if arrowDeltaOneEval f i 1 = 0 then 0 else if arrowDeltaOneEval f i 0 = 0 then 1 else 2) =
    arrowDeltaOneEval f i 1
  generalize arrowDeltaOneEval f i 1 = a1
  generalize arrowDeltaOneEval f i 0 = a0
  fin_cases a1 <;> fin_cases a0 <;> rfl

/-- The explicit moving edge `Δ[1] ⟶ ambientOppositeCatInfinity.{1}` classifying `Δ[1] ⟶ Δ[0]`. -/
private def arrowClassifierEdge :
    (Δ[1] : SSet.{2}) ⟶ ambientOppositeCatInfinity.{1} :=
  let C₀ : SmallQuasicategory.{1} := ⟨(Δ[0] : SSet.{1}), inferInstance⟩
  let C₁ : SmallQuasicategory.{1} := ⟨(Δ[1] : SSet.{1}), inferInstance⟩
  let F : C₁.1 ⟶ C₀.1 := stdSimplex.isTerminalObj₀.from _
  ((coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{1}) (op C₀) (op C₁)).symm
    ((catInfinity.homVertexEquiv C₁ C₀).symm F)).val

/-- The explicit classifying functor for `arrowEndpoint (Δ[1] : SSet.{1}) 1`. -/
private def arrowClassifierDeltaOne :
    (SSet.uliftFunctor.{2, 1}).obj (Δ[1] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{1} :=
  (uliftStdIso.{1, 2} ⦋1⦌).hom ≫ arrowClassifierEdge

private theorem arrowClassifierEdge_source :
    ambientOppositeEdgeSource arrowClassifierEdge = ⟨(Δ[0] : SSet.{1}), inferInstance⟩ := by
  let C₀ : SmallQuasicategory.{1} := ⟨(Δ[0] : SSet.{1}), inferInstance⟩
  let C₁ : SmallQuasicategory.{1} := ⟨(Δ[1] : SSet.{1}), inferInstance⟩
  let e := (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{1}) (op C₀) (op C₁)).symm
    ((catInfinity.homVertexEquiv C₁ C₀).symm (stdSimplex.isTerminalObj₀.from _))
  have h := e.property.1
  change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{1}
    (SSet.yonedaEquiv (edgeEndpointPoint e.val 0))).unop = C₀
  rw [edgeEndpointPoint_zero]
  exact congrArg Opposite.unop h

private theorem arrowClassifierEdge_target :
    ambientOppositeEdgeTarget arrowClassifierEdge = ⟨(Δ[1] : SSet.{1}), inferInstance⟩ := by
  let C₀ : SmallQuasicategory.{1} := ⟨(Δ[0] : SSet.{1}), inferInstance⟩
  let C₁ : SmallQuasicategory.{1} := ⟨(Δ[1] : SSet.{1}), inferInstance⟩
  let e := (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{1}) (op C₀) (op C₁)).symm
    ((catInfinity.homVertexEquiv C₁ C₀).symm (stdSimplex.isTerminalObj₀.from _))
  have h := e.property.2
  change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{1}
    (SSet.yonedaEquiv (edgeEndpointPoint e.val 1))).unop = C₁
  rw [edgeEndpointPoint_one]
  exact congrArg Opposite.unop h

private theorem arrowClassifierEdge_preservesSmallColimits_of_terminal_source
    (e : (Δ[1] : SSet.{2}) ⟶ ambientOppositeCatInfinity.{1})
    (hSrc : (ambientOppositeEdgeSource e).1 = (Δ[0] : SSet.{1})) :
    PresheafAmbient.PreservesSmallColimits.{0, 1}
      (ambientOppositeEdgeFunctor e) := by
  intro K _ q _
  have hTerm : IsTerminal (ambientOppositeEdgeSource e).1 := by
    rw [hSrc]; exact stdSimplex.isTerminalObj₀
  have hUnder : IsTerminal
      (simplicialUndercategory (simplicialJoinInl ((𝟭 SSet).obj K) Δ[0] ≫
        (q ≫ ambientOppositeEdgeFunctor e))) := by
    refine IsTerminal.ofUniqueHom
      (fun Y ↦ (simplicialUndercategoryHomEquiv _ Y).symm ⟨hTerm.from _, hTerm.hom_ext _ _⟩)
      fun Y z ↦ ?_
    apply (simplicialUndercategoryHomEquiv _ Y).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact hTerm.hom_ext _ _
  dsimp only [IsColimitDiagram, IsInfinityColimit]
  rw [isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection]
  have hUnder2 : IsTerminal
      (simplicialUndercategory (SSet.const
        ((simplicialUndercategoryVertexEquiv
          (simplicialJoinInl ((𝟭 SSet).obj K) Δ[0] ≫
            (q ≫ ambientOppositeEdgeFunctor e))).symm
          ⟨q ≫ ambientOppositeEdgeFunctor e, rfl⟩) : (Δ[0] : SSet.{1}) ⟶ _)) := by
    refine IsTerminal.ofUniqueHom
      (fun Y ↦ (simplicialUndercategoryHomEquiv _ Y).symm ⟨hUnder.from _, hUnder.hom_ext _ _⟩)
      fun Y z ↦ ?_
    apply (simplicialUndercategoryHomEquiv _ Y).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact hUnder.hom_ext _ _
  have : IsIso (simplicialUndercategoryProjection (SSet.const
      ((simplicialUndercategoryVertexEquiv
        (simplicialJoinInl ((𝟭 SSet).obj K) Δ[0] ≫
          (q ≫ ambientOppositeEdgeFunctor e))).symm
        ⟨q ≫ ambientOppositeEdgeFunctor e, rfl⟩) : (Δ[0] : SSet.{1}) ⟶ _)) :=
    isIso_of_isTerminal hUnder2 hUnder _
  exact trivialKanFibrations.of_isIso _

/-- Any edge `e : Δ[1] ⟶ Δ[1]` is either constant at `0`, constant at `1`, or the identity. -/
private theorem deltaOne_edge_cases (e : (Δ[1] : SSet.{2}) ⟶ (Δ[1] : SSet.{2})) :
    e = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ∨
    e = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ∨
    e = 𝟙 (Δ[1] : SSet.{2}) := by
  let f := stdSimplex.objEquiv (SSet.yonedaEquiv e)
  have hm := f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have h01 : (f.toOrderHom 0 = 0 ∧ f.toOrderHom 1 = 0) ∨
      (f.toOrderHom 0 = 1 ∧ f.toOrderHom 1 = 1) ∨
      (f.toOrderHom 0 = 0 ∧ f.toOrderHom 1 = 1) := by
    generalize f.toOrderHom 0 = a, f.toOrderHom 1 = b at hm
    fin_cases a <;> fin_cases b <;> simp_all
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i
    · exact h0
    · exact h1
  · right; left
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i
    · exact h0
    · exact h1
  · right; right
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i
    · exact h0
    · exact h1

/-- Any degenerate edge `stdSimplex.σ 0 ≫ x` of a Cartesian fibration `p` has the identity as an
associated pullback functor, which preserves all small colimits. -/
private theorem exists_isAssociatedRight_preservesSmallColimits_of_degenerate
    {E X : SSet.{1}} [X.Quasicategory] {p : E ⟶ X} (hp : IsCartesianFibration p)
    (x : (Δ[0] : SSet.{1}) ⟶ X) :
    ∃ g : pullback p (edgeEndpointPoint (stdSimplex.σ (0 : Fin 1) ≫ x) 1) ⟶
        pullback p (edgeEndpointPoint (stdSimplex.σ (0 : Fin 1) ≫ x) 0),
      (IntervalCorrespondence.ofEdge p (stdSimplex.σ (0 : Fin 1) ≫ x)).IsAssociatedRight g ∧
      PresheafAmbient.PreservesSmallColimits.{0, 1} g := by
  let e : (Δ[1] : SSet.{1}) ⟶ X := stdSimplex.σ (0 : Fin 1) ≫ x
  let : InnerFibration p := hp.innerFibration
  have hPt0 : edgeEndpointPoint e 0 = x := by
    rw [edgeEndpointPoint_zero]; dsimp only [e]; rw [← Category.assoc]
    have h : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{1}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
    rw [h, Category.id_comp]
  have hPt1 : edgeEndpointPoint e 1 = x := by
    rw [edgeEndpointPoint_one]; dsimp only [e]; rw [← Category.assoc]
    have h : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{1}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
    rw [h, Category.id_comp]
  have hEqPt : edgeEndpointPoint e 1 = edgeEndpointPoint e 0 := hPt1.trans hPt0.symm
  let gId : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0) :=
    eqToHom (congrArg (fun t ↦ pullback p t) hEqPt)
  refine ⟨gId, ?_, ?_⟩
  · let H : pullback p (edgeEndpointPoint e 1) ⊗ (Δ[1] : SSet.{1}) ⟶ pullback p e :=
      pullback.lift (fst _ _ ≫ pullback.fst p (edgeEndpointPoint e 1)) (snd _ _) (by
        rw [Category.assoc, pullback.condition, hPt1]
        dsimp only [e]
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ x) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    refine ⟨⟨H, pullback.lift_snd _ _ _, ?_, ?_⟩, fun y ↦ ?_⟩
    · apply pullback.hom_ext
      · change (IntervalCorrespondence.intervalFace _ 0 ≫ H) ≫ pullback.fst p e =
          (gId ≫ (IntervalCorrespondence.ofEdge p e).sourceInclusion) ≫ pullback.fst p e
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
        change (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ fst _ _) ≫
            pullback.fst p (edgeEndpointPoint e 1) = _
        rw [lift_fst, Category.id_comp]
        have hInc : (IntervalCorrespondence.ofEdge p e).sourceInclusion ≫ pullback.fst p e =
            pullback.fst p (edgeEndpointPoint e 0) := by
          let e0 := SimplicialCorrespondence.edgeEndpointFiberIso p e 0
          exact (Category.assoc e0.inv _ _).trans
            ((congrArg (e0.inv ≫ ·)
              (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst p e 0).symm).trans
              (e0.inv_hom_id_assoc _))
        have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{1}) ⟶ X} (h : t₁ = t₂),
            eqToHom (congrArg (fun t ↦ pullback p t) h) ≫ pullback.fst p t₂ = pullback.fst p t₁ := by
          rintro _ _ rfl; exact Category.id_comp _
        exact ((Category.assoc gId _ _).trans
          ((congrArg (gId ≫ ·) hInc).trans (hEq hEqPt))).symm
      · change (IntervalCorrespondence.intervalFace _ 0 ≫ H) ≫ pullback.snd p e =
          (gId ≫ (IntervalCorrespondence.ofEdge p e).sourceInclusion) ≫ pullback.snd p e
        rw [Category.assoc, pullback.lift_snd]
        change lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ snd _ _ = _
        rw [lift_snd]
        have hInc : (IntervalCorrespondence.ofEdge p e).sourceInclusion ≫ pullback.snd p e =
            SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
          (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd p e)
              (g := SSet.const (stdSimplex.obj₀Equiv.symm 0)))).trans
              ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)))
        exact ((Category.assoc gId _ _).trans
          ((congrArg (gId ≫ ·) hInc).trans (SSet.comp_const _ _))).symm
    · apply pullback.hom_ext
      · change (IntervalCorrespondence.intervalFace _ 1 ≫ H) ≫ pullback.fst p e =
          (IntervalCorrespondence.ofEdge p e).targetInclusion ≫ pullback.fst p e
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
        change (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ fst _ _) ≫
            pullback.fst p (edgeEndpointPoint e 1) = _
        rw [lift_fst, Category.id_comp]
        have hInc : (IntervalCorrespondence.ofEdge p e).targetInclusion ≫ pullback.fst p e =
            pullback.fst p (edgeEndpointPoint e 1) := by
          let e1 := SimplicialCorrespondence.edgeEndpointFiberIso p e 1
          exact (Category.assoc e1.inv _ _).trans
            ((congrArg (e1.inv ≫ ·)
              (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst p e 1).symm).trans
              (e1.inv_hom_id_assoc _))
        exact hInc.symm
      · change (IntervalCorrespondence.intervalFace _ 1 ≫ H) ≫ pullback.snd p e =
          (IntervalCorrespondence.ofEdge p e).targetInclusion ≫ pullback.snd p e
        rw [Category.assoc, pullback.lift_snd]
        change lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ snd _ _ = _
        rw [lift_snd]
        have hInc : (IntervalCorrespondence.ofEdge p e).targetInclusion ≫ pullback.snd p e =
            SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
          (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd p e)
              (g := SSet.const (stdSimplex.obj₀Equiv.symm 1)))).trans
              ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)))
        exact hInc.symm
    · apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p e)
      have hConst : (IntervalCorrespondence.intervalEdge y ≫ H) ≫ pullback.fst p e =
          SSet.const ((pullback.fst p (edgeEndpointPoint e 1)).app (op ⦋0⦌) y) := by
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
        change (lift (SSet.const y) (𝟙 _) ≫ fst _ _) ≫
            pullback.fst p (edgeEndpointPoint e 1) = _
        rw [lift_fst, SSet.const_comp]
      change IsCartesianEdge p ((IntervalCorrespondence.intervalEdge y ≫ H) ≫ pullback.fst p e)
      rw [hConst]
      exact isPCartesianEdge_const p _
  · let : (pullback p (edgeEndpointPoint e 0)).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd p _)
    let : (pullback p (edgeEndpointPoint e 1)).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd p _)
    intro K _ r hr
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso gId) r).2 hr

set_option maxHeartbeats 800000 in
/-- Unconditional proof that `arrowClassifierDeltaOne` classifies `arrowEndpoint (Δ[1] : SSet.{1}) 1`
(HTT Definition 3.3.2.2) without using straightening. -/
private theorem classifies_arrowClassifierDeltaOne :
    ClassifiesCartesianFibration (arrowEndpoint (Δ[1] : SSet.{1}) 1) arrowClassifierDeltaOne := by
  have hp : IsCartesianFibration (arrowEndpoint (Δ[1] : SSet.{1}) 1) :=
    isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op admitsFiniteColimits_op_deltaOne
  refine ⟨hp, ?_⟩
  let L := SSet.uliftFunctor.{2, 1}
  let qAmb := ambientUniversalProjection.{1}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{1}
  have hqE : IsCartesianFibration (pullback.snd qAmb arrowClassifierEdge) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb arrowClassifierEdge) hqAmb
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : InnerFibration (pullback.snd qAmb arrowClassifierEdge) := hqE.innerFibration
  let E := pullback qAmb arrowClassifierEdge
  let q : E ⟶ (Δ[1] : SSet.{2}) := pullback.snd qAmb arrowClassifierEdge
  let : E.Quasicategory := SSet.quasicategory_of_innerFibration q
  -- Fibers of `q` over `0` and `1`, equipped with categorical equivalences from `Δ[0]` and `Δ[1]`.
  let E0 := pullback qAmb (edgeEndpointPoint arrowClassifierEdge 0)
  let E1 := pullback qAmb (edgeEndpointPoint arrowClassifierEdge 1)
  let : E0.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : E1.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let u0Raw := ambientUniversalFiberComparison (edgeEndpointPoint arrowClassifierEdge 0)
  have hu0Raw : SSet.categoricalEquivalences u0Raw :=
    categoricalEquivalences_ambientUniversalFiberComparison (edgeEndpointPoint arrowClassifierEdge 0)
  have hE0Term : SSet.categoricalEquivalences (stdSimplex.isTerminalObj₀.from E0) := by
    have hSrc := arrowClassifierEdge_source
    have hIso0 : (ambientMarkedValue (op (ambientOppositeEdgeSource arrowClassifierEdge))).obj ≅
        (Δ[0] : SSet.{2}) :=
      eqToIso (congrArg (fun C : SmallQuasicategory.{1} ↦ (ambientMarkedValue (op C)).obj) hSrc) ≪≫
        uliftStdIso.{1, 2} ⦋0⦌
    have hComp : u0Raw ≫ stdSimplex.isTerminalObj₀.from E0 = hIso0.hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact SSet.categoricalEquivalences.of_precomp u0Raw (stdSimplex.isTerminalObj₀.from E0) hu0Raw
      (hComp ▸ SSet.categoricalEquivalences.of_isIso hIso0.hom)
  let u1 : (Δ[1] : SSet.{2}) ⟶ E1 :=
    (uliftStdIso.{1, 2} ⦋1⦌).inv ≫
      eqToHom (congrArg (fun C : SmallQuasicategory.{1} ↦ (ambientMarkedValue (op C)).obj)
        arrowClassifierEdge_target.symm) ≫
      ambientUniversalFiberComparison (edgeEndpointPoint arrowClassifierEdge 1)
  have hu1 : SSet.categoricalEquivalences u1 :=
    SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso (uliftStdIso.{1, 2} ⦋1⦌).inv)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso
          (eqToHom (congrArg (fun C : SmallQuasicategory.{1} ↦ (ambientMarkedValue (op C)).obj)
            arrowClassifierEdge_target.symm)))
        (categoricalEquivalences_ambientUniversalFiberComparison
          (edgeEndpointPoint arrowClassifierEdge 1)))
  -- Pick a Cartesian cylinder `G : E1 ⊗ Δ[1] ⟶ E` for `q`.
  obtain ⟨gE, ⟨G, hG⟩⟩ :=
    (IntervalCorrespondence.ofEdge qAmb arrowClassifierEdge).exists_isAssociatedRight hqE
  let K : (Δ[1] : SSet.{2}) ⊗ (Δ[1] : SSet.{2}) ⟶ E := (u1 ▷ (Δ[1] : SSet.{2})) ≫ G.hom
  have hKover : K ≫ q = snd (Δ[1] : SSet.{2}) Δ[1] := by
    dsimp only [K, q]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) G.over).trans (whiskerRight_snd _ _))
  -- Embed `Δ[2]` into `Δ[1] ⊗ Δ[1]` via `0 ↦ (0,0), 1 ↦ (0,1), 2 ↦ (1,1)`.
  let σ : (Δ[2] : SSet.{2}) ⟶ (Δ[1] : SSet.{2}) ⊗ (Δ[1] : SSet.{2}) :=
    lift (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
         (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
  let h : (Δ[2] : SSet.{2}) ⟶ E := σ ≫ K
  have hhOver : h ≫ q = stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) := by
    dsimp only [h, σ]; rw [Category.assoc, hKover, lift_snd]
  -- Verify `h` preserves Cartesian edges of `stdSimplex.map (σ 1) : Δ[2] ⟶ Δ[1]`.
  have hCart2 : IsCartesianEdge q (stdSimplex.δ (2 : Fin 3) ≫ h) := by
    have hEq : stdSimplex.δ (2 : Fin 3) ≫ σ =
        IntervalCorrespondence.intervalEdge (stdSimplex.obj₀Equiv.symm 0) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      · rw [Category.assoc, lift_snd, lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
    have hEdge : IntervalCorrespondence.intervalEdge (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
        (u1 ▷ (Δ[1] : SSet.{2})) =
        IntervalCorrespondence.intervalEdge (u1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    have hPath : stdSimplex.δ (2 : Fin 3) ≫ h =
        IntervalCorrespondence.intervalEdge (u1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≫ G.hom := by
      dsimp only [h, K]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (u1 ▷ (Δ[1] : SSet.{2})) ≫ G.hom) hEq).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.hom) hEdge)))
    rw [hPath]
    exact hG (u1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  have hCart1 : IsCartesianEdge q (stdSimplex.δ (1 : Fin 3) ≫ h) := by
    let τ : (Δ[2] : SSet.{2}) ⟶ (Δ[1] : SSet.{2}) ⊗ (Δ[1] : SSet.{2}) :=
      lift (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
           (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
    have hDiag : stdSimplex.δ (1 : Fin 3) ≫ σ = stdSimplex.δ (1 : Fin 3) ≫ τ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, lift_fst]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      · rw [Category.assoc, lift_snd, Category.assoc, lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
    have hτ0 : IsCartesianEdge q (stdSimplex.δ (0 : Fin 3) ≫ (τ ≫ K)) := by
      have hEq : stdSimplex.δ (0 : Fin 3) ≫ τ =
          IntervalCorrespondence.intervalEdge (stdSimplex.obj₀Equiv.symm 1) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, lift_fst]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
        · rw [Category.assoc, lift_snd, lift_snd]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      have hEdge : IntervalCorrespondence.intervalEdge (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
          (u1 ▷ (Δ[1] : SSet.{2})) =
          IntervalCorrespondence.intervalEdge (u1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
      have hPath : stdSimplex.δ (0 : Fin 3) ≫ (τ ≫ K) =
          IntervalCorrespondence.intervalEdge (u1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ≫ G.hom := by
        dsimp only [K]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (u1 ▷ (Δ[1] : SSet.{2})) ≫ G.hom) hEq).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.hom) hEdge)))
      rw [hPath]
      exact hG (u1.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
    have hτ2 : IsCartesianEdge q (stdSimplex.δ (2 : Fin 3) ≫ (τ ≫ K)) := by
      have hOver0 : (stdSimplex.δ (2 : Fin 3) ≫ (τ ≫ K)) ≫ q =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        rw [Category.assoc, Category.assoc, hKover]
        dsimp only [τ]
        rw [lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      let e0 := SimplicialCorrespondence.edgeEndpointFiberIso qAmb arrowClassifierEdge 0
      let lift0 : (Δ[1] : SSet.{2}) ⟶ E0 :=
        pullback.lift (stdSimplex.δ (2 : Fin 3) ≫ (τ ≫ K)) (stdSimplex.isTerminalObj₀.from _)
          (by rw [hOver0]; exact (SSet.comp_const _ _).symm) ≫ e0.hom
      have hIso0 : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv lift0))) := by
        let t := stdSimplex.isTerminalObj₀.from E0
        have : (SSet.mapHomotopyCategory t).IsEquivalence :=
          SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hE0Term
        have hMapIso : IsIso ((SSet.mapHomotopyCategory t).map
            (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv lift0)))) := by
          let ed := (Edge.mk' (SSet.yonedaEquiv lift0)).map t
          have hInv : Nonempty ed.InvStruct := by
            let s2 : (Δ[0] : SSet.{2}) _⦋2⦌ :=
              stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
            have hEq1 (x y : (Δ[0] : SSet.{2}) _⦋1⦌) : x = y := by
              apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
              apply OrderHom.ext; funext i; exact Subsingleton.elim (α := Fin 1) _ _
            have hEq0 (x y : (Δ[0] : SSet.{2}) _⦋0⦌) : x = y := by
              apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
              apply OrderHom.ext; funext i; exact Subsingleton.elim (α := Fin 1) _ _
            exact ⟨⟨Edge.mk ed.edge (hEq0 _ _) (hEq0 _ _),
              ⟨s2, hEq1 _ _, hEq1 _ _, hEq1 _ _⟩,
              ⟨s2, hEq1 _ _, hEq1 _ _, hEq1 _ _⟩⟩⟩
          exact (isIso_homMk_iff_nonempty_invStruct ed).2 hInv
        exact isIso_of_reflects_iso _ (SSet.mapHomotopyCategory t)
      have hCartFib : IsCartesianEdge (stdSimplex.isTerminalObj₀.from E0) lift0 := by
        have h' := (isCartesianEdge_iff_isIso_homMk_of_isTerminal (stdSimplex.isTerminalObj₀.from E0)
          stdSimplex.isTerminalObj₀ (Edge.mk' (SSet.yonedaEquiv lift0))).2 hIso0
        change IsCartesianEdge _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv lift0)) at h'
        rwa [Equiv.symm_apply_apply] at h'
      have hEqLift : stdSimplex.δ (2 : Fin 3) ≫ (τ ≫ K) =
          lift0 ≫ (IntervalCorrespondence.ofEdge qAmb arrowClassifierEdge).sourceInclusion := by
        dsimp only [lift0]
        change _ = (pullback.lift _ _ _ ≫ e0.hom) ≫ e0.inv ≫ pullback.fst q _
        rw [Category.assoc, e0.hom_inv_id_assoc, pullback.lift_fst]
      rw [hEqLift]
      have hCartFib' : IsCartesianEdge (pullback.snd q (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
          (lift0 ≫ e0.inv) := by
        have hPb : IsPullback e0.hom (pullback.snd q (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
            (stdSimplex.isTerminalObj₀.from E0) (𝟙 (Δ[0] : SSet.{2})) :=
          IsPullback.of_horiz_isIso ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
        exact isCartesianEdge_of_isPullback hPb _
          (by rw [Category.assoc, e0.inv_hom_id, Category.comp_id]; exact hCartFib)
      exact (IsCartesianFibration.isCartesianEdge_iff_of_isPullback hqE
        (IsPullback.of_hasPullback q (SSet.const (stdSimplex.obj₀Equiv.symm 0))) _).1 hCartFib'
    have hLong := (hqE.isCartesianEdge_first_iff_long (τ ≫ K) hτ0).1 hτ2
    dsimp only [h]
    rw [← Category.assoc, hDiag, Category.assoc]
    exact hLong
  -- Assemble the classifying equivalence `f : L.obj O_{Δ[1]} ⟶ pullback qAmb arrowClassifierDeltaOne`.
  let ePb : E ≅ pullback qAmb arrowClassifierDeltaOne := by
    let pb : IsPullback (pullback.fst qAmb arrowClassifierEdge)
        (pullback.snd qAmb arrowClassifierEdge ≫ (uliftStdIso.{1, 2} ⦋1⦌).inv)
        qAmb arrowClassifierDeltaOne :=
      (IsPullback.of_hasPullback qAmb arrowClassifierEdge).of_iso
        (Iso.refl _) (Iso.refl _) (uliftStdIso.{1, 2} ⦋1⦌).symm (Iso.refl _)
        (by simp) (by simp) (by simp)
        (by simp [arrowClassifierDeltaOne])
    exact pb.isoPullback
  let f : L.obj ((ihom (Δ[1] : SSet.{1})).obj Δ[1]) ⟶
      pullback qAmb arrowClassifierDeltaOne :=
    L.map arrowDeltaOneIsoDeltaTwo.hom ≫ (uliftStdIso.{1, 2} ⦋2⦌).hom ≫ h ≫ ePb.hom
  have hUliftSigma : (uliftStdIso.{1, 2} ⦋2⦌).hom ≫
      stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      L.map (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) ≫
        (uliftStdIso.{1, 2} ⦋1⦌).hom := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hw : f ≫ pullback.snd qAmb arrowClassifierDeltaOne =
      L.map (arrowEndpoint (Δ[1] : SSet.{1}) 1) := by
    dsimp only [f]
    have hePb : ePb.hom ≫ pullback.snd qAmb arrowClassifierDeltaOne =
        q ≫ (uliftStdIso.{1, 2} ⦋1⦌).inv :=
      IsPullback.isoPullback_hom_snd _
    rw [Category.assoc, Category.assoc, Category.assoc, hePb, ← Category.assoc h, hhOver,
      ← Category.assoc (uliftStdIso.{1, 2} ⦋2⦌).hom, hUliftSigma, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← L.map_comp, arrowDeltaOneIsoDeltaTwo_hom_proj]
  have hpL : IsCartesianFibration (L.map (arrowEndpoint (Δ[1] : SSet.{1}) 1)) :=
    isCartesianFibration_uliftFunctor_map hp
  have hqPb : IsCartesianFibration (pullback.snd qAmb arrowClassifierDeltaOne) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb arrowClassifierDeltaOne) hqAmb
  let isoTot : L.obj ((ihom (Δ[1] : SSet.{1})).obj Δ[1]) ≅ (Δ[2] : SSet.{2}) :=
    L.mapIso arrowDeltaOneIsoDeltaTwo ≪≫ uliftStdIso.{1, 2} ⦋2⦌
  have hPbIso : IsPullback isoTot.inv (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
      (L.map (arrowEndpoint (Δ[1] : SSet.{1}) 1)) (uliftStdIso.{1, 2} ⦋1⦌).inv := by
    have hSq : isoTot.inv ≫ L.map (arrowEndpoint (Δ[1] : SSet.{1}) 1) =
        stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ (uliftStdIso.{1, 2} ⦋1⦌).inv := by
      rw [Iso.inv_comp_eq]
      dsimp only [isoTot]
      rw [Iso.trans_hom, Category.assoc, ← Category.assoc (uliftStdIso.{1, 2} ⦋2⦌).hom,
        hUliftSigma, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      change _ = L.map arrowDeltaOneIsoDeltaTwo.hom ≫
        L.map (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
      rw [← L.map_comp, arrowDeltaOneIsoDeltaTwo_hom_proj]
    exact IsPullback.of_horiz_isIso ⟨hSq⟩
  have hSigmaCart : IsCartesianFibration (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) :
      (Δ[2] : SSet.{2}) ⟶ Δ[1]) :=
    isCartesianFibration_of_isPullback hPbIso hpL
  let : InnerFibration (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) :
      (Δ[2] : SSet.{2}) ⟶ Δ[1]) := hSigmaCart.innerFibration
  -- `f` preserves Cartesian edges!
  have hfCart : ∀ e : (Δ[1] : SSet.{2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{1})).obj Δ[1]),
      IsCartesianEdge (L.map (arrowEndpoint (Δ[1] : SSet.{1}) 1)) e →
        IsCartesianEdge (pullback.snd qAmb arrowClassifierDeltaOne) (e ≫ f) := by
    intro e he
    let e₂ : (Δ[1] : SSet.{2}) ⟶ (Δ[2] : SSet.{2}) :=
      e ≫ L.map arrowDeltaOneIsoDeltaTwo.hom ≫ (uliftStdIso.{1, 2} ⦋2⦌).hom
    have he₂Cart : IsCartesianEdge (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) e₂ :=
      isCartesianEdge_of_isPullback hPbIso e₂ (by
        change IsCartesianEdge _ ((e ≫ isoTot.hom) ≫ isoTot.inv)
        rw [Category.assoc, isoTot.hom_inv_id, Category.comp_id]
        exact he)
    have hTargetPb : IsPullback ePb.inv (pullback.snd qAmb arrowClassifierDeltaOne) q
        (uliftStdIso.{1, 2} ⦋1⦌).hom := by
      have hSq : ePb.inv ≫ q =
          pullback.snd qAmb arrowClassifierDeltaOne ≫ (uliftStdIso.{1, 2} ⦋1⦌).hom := by
        rw [Iso.inv_comp_eq]
        have hePb : ePb.hom ≫ pullback.snd qAmb arrowClassifierDeltaOne =
            q ≫ (uliftStdIso.{1, 2} ⦋1⦌).inv := IsPullback.isoPullback_hom_snd _
        rw [← Category.assoc, hePb, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact IsPullback.of_horiz_isIso ⟨hSq⟩
    apply isCartesianEdge_of_isPullback hTargetPb
    have hEq : (e ≫ f) ≫ ePb.inv = e₂ ≫ h := by
      dsimp only [f, e₂]; simp only [Category.assoc, ePb.hom_inv_id, Category.comp_id]
    rw [hEq]
    have hab : (stdSimplex.objEquiv (SSet.yonedaEquiv e₂)).toOrderHom 0 ≤
        (stdSimplex.objEquiv (SSet.yonedaEquiv e₂)).toOrderHom 1 :=
      (stdSimplex.objEquiv (SSet.yonedaEquiv e₂)).toOrderHom.monotone (by decide)
    generalize ha : (stdSimplex.objEquiv (SSet.yonedaEquiv e₂)).toOrderHom 0 = a at hab
    generalize hb : (stdSimplex.objEquiv (SSet.yonedaEquiv e₂)).toOrderHom 1 = b at hab
    fin_cases a <;> fin_cases b
    · have hConst : e₂ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i
        · exact ha
        · exact hb
      rw [hConst, SSet.const_comp]
      exact isPCartesianEdge_const q _
    · have hEq2 : e₂ = stdSimplex.δ (2 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i
        · exact ha
        · exact hb
      rw [hEq2]; exact hCart2
    · have hEq1 : e₂ = stdSimplex.δ (1 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i
        · exact ha
        · exact hb
      rw [hEq1]; exact hCart1
    · exact absurd hab (by decide)
    · have hConst : e₂ = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i
        · exact ha
        · exact hb
      rw [hConst, SSet.const_comp]
      exact isPCartesianEdge_const q _
    · exfalso
      have hEq0 : e₂ = stdSimplex.δ (0 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i
        · exact ha
        · exact hb
      have hOver1 : e₂ ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        rw [hEq0]; apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      let σ₁ : (Δ[2] : SSet.{2}) ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ (1 : Fin 2))
      let pt₁ : (Δ[0] : SSet.{2}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
      let : InnerFibration (pullback.snd σ₁ pt₁) :=
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback σ₁ pt₁) hSigmaCart).innerFibration
      let : (pullback σ₁ pt₁).Quasicategory :=
        SSet.quasicategory_of_innerFibration (pullback.snd σ₁ pt₁)
      let lift12 : (Δ[1] : SSet.{2}) ⟶ pullback σ₁ pt₁ :=
        pullback.lift e₂ (stdSimplex.isTerminalObj₀.from _)
          (by rw [hOver1]; exact (SSet.comp_const _ _).symm)
      have hPb1 : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv lift12))) :=
        (isCartesianEdge_iff_isIso_homMk_of_isTerminal (stdSimplex.isTerminalObj₀.from _)
          stdSimplex.isTerminalObj₀ (Edge.mk' (SSet.yonedaEquiv lift12))).1 (by
          change IsCartesianEdge _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv lift12))
          rw [Equiv.symm_apply_apply]
          have hSnd : pullback.snd σ₁ pt₁ = stdSimplex.isTerminalObj₀.from (pullback σ₁ pt₁) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [← hSnd]
          exact isCartesianEdge_of_isPullback (IsPullback.of_hasPullback σ₁ pt₁) lift12
            (by rw [pullback.lift_fst]; exact he₂Cart))
      obtain ⟨I0⟩ := (isIso_homMk_iff_nonempty_invStruct (Edge.mk' (SSet.yonedaEquiv lift12))).1 hPb1
      have hFstEdge : (pullback.fst σ₁ pt₁).app (op ⦋1⦌) (SSet.yonedaEquiv lift12) =
          SSet.yonedaEquiv e₂ := by
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
      let I := I0.map (pullback.fst σ₁ pt₁)
      have hInvMono := (stdSimplex.objEquiv I.inv.edge).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
      have hSrc : (stdSimplex.objEquiv I.inv.edge).toOrderHom 0 = 2 := by
        have h1 : (Δ[2] : SSet.{2}).δ (1 : Fin 2) I.inv.edge =
            (Δ[2] : SSet.{2}).δ (0 : Fin 2) (SSet.yonedaEquiv e₂) := by
          have hNat := ConcreteCategory.congr_hom
            ((pullback.fst σ₁ pt₁).naturality (SimplexCategory.δ (0 : Fin 2)).op)
            (SSet.yonedaEquiv lift12)
          exact I.inv.src_eq.trans (hNat.trans (congrArg ((Δ[2] : SSet.{2}).δ (0 : Fin 2)) hFstEdge))
        have h0 := congrArg (fun x ↦ (stdSimplex.objEquiv x).toOrderHom 0) h1
        exact h0.trans (by rw [hEq0]; rfl)
      have hTgt : (stdSimplex.objEquiv I.inv.edge).toOrderHom 1 = 1 := by
        have h1 : (Δ[2] : SSet.{2}).δ (0 : Fin 2) I.inv.edge =
            (Δ[2] : SSet.{2}).δ (1 : Fin 2) (SSet.yonedaEquiv e₂) := by
          have hNat := ConcreteCategory.congr_hom
            ((pullback.fst σ₁ pt₁).naturality (SimplexCategory.δ (1 : Fin 2)).op)
            (SSet.yonedaEquiv lift12)
          exact I.inv.tgt_eq.trans (hNat.trans (congrArg ((Δ[2] : SSet.{2}).δ (1 : Fin 2)) hFstEdge))
        have h0 := congrArg (fun x ↦ (stdSimplex.objEquiv x).toOrderHom 0) h1
        exact h0.trans (by rw [hEq0]; rfl)
      rw [hSrc, hTgt] at hInvMono
      exact absurd hInvMono (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · have hConst : e₂ = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i
        · exact ha
        · exact hb
      rw [hConst, SSet.const_comp]
      exact isPCartesianEdge_const q _
  -- Prove `SimplicialMap.IsCategoricalEquivalence f` via `cartesianFibrationEquivalence_tfae` (`2 → 1`)!
  refine ⟨f, hw, hfCart, ((cartesianFibrationEquivalence_tfae hpL hqPb f hw hfCart).out 2 1).1 ?_⟩
  intro s
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  let s' : (Δ[0] : SSet.{2}) ⟶ (Δ[1] : SSet.{2}) := s ≫ (uliftStdIso.{1, 2} ⦋1⦌).hom
  -- Compare `baseChangeMap hw s` with the fiber map of `h : Δ[2] ⟶ E` over `s' : Δ[0] ⟶ Δ[1]`.
  let pbDom : IsPullback
      (pullback.fst (L.map (arrowEndpoint (Δ[1] : SSet.{1}) 1)) s ≫ isoTot.hom)
      (pullback.snd (L.map (arrowEndpoint (Δ[1] : SSet.{1}) 1)) s)
      (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) s' := by
    have hSq : L.map (arrowEndpoint (Δ[1] : SSet.{1}) 1) ≫ (uliftStdIso.{1, 2} ⦋1⦌).hom =
        isoTot.hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) := by
      dsimp only [isoTot]
      rw [Iso.trans_hom, Category.assoc, hUliftSigma, ← Category.assoc]
      change _ = (L.map arrowDeltaOneIsoDeltaTwo.hom ≫
        L.map (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))) ≫ _
      rw [← L.map_comp, arrowDeltaOneIsoDeltaTwo_hom_proj]
    exact (IsPullback.of_hasPullback (L.map (arrowEndpoint (Δ[1] : SSet.{1}) 1)) s).of_iso
      (Iso.refl _) isoTot (Iso.refl _) (uliftStdIso.{1, 2} ⦋1⦌)
      (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
      hSq (Category.id_comp _).symm
  let eDom : pullback (L.map (arrowEndpoint (Δ[1] : SSet.{1}) 1)) s ≅
      pullback (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) s' :=
    pbDom.isoPullback
  let pbCod : IsPullback
      (pullback.fst (pullback.snd qAmb arrowClassifierDeltaOne) s ≫ ePb.inv)
      (pullback.snd (pullback.snd qAmb arrowClassifierDeltaOne) s)
      q s' := by
    have hSq : pullback.snd qAmb arrowClassifierDeltaOne ≫ (uliftStdIso.{1, 2} ⦋1⦌).hom =
        ePb.inv ≫ q := by
      rw [Iso.eq_inv_comp]
      have hePb : ePb.hom ≫ pullback.snd qAmb arrowClassifierDeltaOne =
          q ≫ (uliftStdIso.{1, 2} ⦋1⦌).inv := IsPullback.isoPullback_hom_snd _
      rw [← Category.assoc, hePb, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (IsPullback.of_hasPullback (pullback.snd qAmb arrowClassifierDeltaOne) s).of_iso
      (Iso.refl _) ePb.symm (Iso.refl _) (uliftStdIso.{1, 2} ⦋1⦌)
      (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
      hSq (Category.id_comp _).symm
  let eCod : pullback (pullback.snd qAmb arrowClassifierDeltaOne) s ≅ pullback q s' :=
    pbCod.isoPullback
  have hBaseEq : baseChangeMap hw s ≫ eCod.hom = eDom.hom ≫ baseChangeMap hhOver s' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pbCod.isoPullback_hom_fst, Category.assoc, baseChangeMap_fst,
        ← Category.assoc, baseChangeMap_fst, Category.assoc, ← Category.assoc eDom.hom,
        pbDom.isoPullback_hom_fst]
      dsimp only [f, isoTot]
      simp only [Iso.trans_hom, Category.assoc, ePb.hom_inv_id, Category.comp_id]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  suffices hF : SSet.categoricalEquivalences (baseChangeMap hhOver s') by
    have hComp : SSet.categoricalEquivalences (baseChangeMap hw s ≫ eCod.hom) := by
      rw [hBaseEq]
      exact SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso eDom.hom) hF
    exact SSet.categoricalEquivalences.of_postcomp _ _
      (SSet.categoricalEquivalences.of_isIso eCod.hom) hComp
  generalize hv : (stdSimplex.objEquiv (SSet.yonedaEquiv s')).toOrderHom 0 = v
  fin_cases v
  · -- Fiber over `0`: domain is `Δ[0]`, codomain is `E0 ≃ Δ[0]`!
    have hs' : s' = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      fin_cases i; exact hv
    have hDomTerm : IsTerminal (pullback (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) s') := by
      refine IsTerminal.ofUniqueHom
        (fun Y ↦ pullback.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          (stdSimplex.isTerminalObj₀.from Y) (by
            rw [hs', SSet.comp_const]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
            apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
            apply OrderHom.ext; funext j; rfl))
        fun Y m ↦ pullback.hom_ext (by
          rw [pullback.lift_fst]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
          apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
          apply OrderHom.ext; funext j
          have hCondEq : m ≫ pullback.fst (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) s' ≫
              stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
              m ≫ pullback.snd (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) s' ≫
                SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
            congrArg (m ≫ ·) (pullback.condition.trans (congrArg (pullback.snd _ _ ≫ ·) hs'))
          have hCond := congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom j)
            (ConcreteCategory.congr_hom (NatTrans.congr_app hCondEq d) y)
          change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
            ((stdSimplex.objEquiv ((m ≫ pullback.fst _ _).app d y)).toOrderHom j) = 0 at hCond
          generalize (stdSimplex.objEquiv ((m ≫ pullback.fst _ _).app d y)).toOrderHom j = k at hCond ⊢
          fin_cases k
          · rfl
          · exact absurd hCond (by decide)
          · exact absurd hCond (by decide))
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
    let e0 := SimplicialCorrespondence.edgeEndpointFiberIso qAmb arrowClassifierEdge 0
    let eCod0 : pullback q s' ≅ E0 := eqToIso (congrArg (fun t ↦ pullback q t) hs') ≪≫ e0
    have hCodTerm : SSet.categoricalEquivalences (stdSimplex.isTerminalObj₀.from (pullback q s')) := by
      have hEq : stdSimplex.isTerminalObj₀.from (pullback q s') =
          eCod0.hom ≫ stdSimplex.isTerminalObj₀.from E0 := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hEq]
      exact SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso eCod0.hom) hE0Term
    have hComp : baseChangeMap hhOver s' ≫ stdSimplex.isTerminalObj₀.from (pullback q s') =
        (hDomTerm.uniqueUpToIso stdSimplex.isTerminalObj₀).hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact SSet.categoricalEquivalences.of_postcomp _ _ hCodTerm
      (hComp ▸ SSet.categoricalEquivalences.of_isIso _)
  · -- Fiber over `1`: `baseChangeMap hhOver s'` corresponds to `u1 : Δ[1] ⟶ E1`, a categorical equivalence!
    have hs' : s' = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      fin_cases i; exact hv
    let d1ToFib : (Δ[1] : SSet.{2}) ⟶ pullback (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) s' :=
      pullback.lift (stdSimplex.δ (0 : Fin 3)) (stdSimplex.isTerminalObj₀.from _) (by
        rw [hs', SSet.comp_const]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl)
    have hIso1 : IsIso d1ToFib := by
      apply (NatTrans.isIso_iff_isIso_app _).2; intro d
      apply (CategoryTheory.isIso_iff_bijective _).2
      refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
      · have hFst := congrArg (fun w ↦
            (pullback.fst (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) s').app d w) hxy
        change (d1ToFib ≫ pullback.fst _ _).app d x = (d1ToFib ≫ pullback.fst _ _).app d y at hFst
        rw [pullback.lift_fst] at hFst
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext j
        have h0 := congrArg (fun w ↦ (stdSimplex.objEquiv w).toOrderHom j) hFst
        exact Fin.succ_injective _ h0
      · let fz := stdSimplex.objEquiv
            ((pullback.fst (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) s').app d z)
        have hPos : ∀ j, fz.toOrderHom j ≠ 0 := fun j hj ↦ by
          have hCondEq : pullback.fst (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) s' ≫
              stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
              pullback.snd (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) s' ≫
                SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
            pullback.condition.trans (congrArg (pullback.snd _ _ ≫ ·) hs')
          have hCond := congrArg (fun w ↦ (stdSimplex.objEquiv w).toOrderHom j)
            (ConcreteCategory.congr_hom (NatTrans.congr_app hCondEq d) z)
          change (SimplexCategory.σ (1 : Fin 2)).toOrderHom (fz.toOrderHom j) = 1 at hCond
          rw [hj] at hCond
          exact absurd hCond (by decide)
        have hMonoFin : ∀ {ka kb : Fin 3}, ka ≠ 0 → kb ≠ 0 → ka ≤ kb →
            (if ka = 1 then (0 : Fin 2) else 1) ≤ (if kb = 1 then 0 else 1) := by
          intro ka kb ha hb hm
          fin_cases ka <;> fin_cases kb <;> simp_all
        let x : (Δ[1] : SSet.{2}).obj d :=
          stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
            ⟨fun j ↦ if fz.toOrderHom j = 1 then 0 else 1,
             fun {a b} hab ↦ hMonoFin (hPos a) (hPos b) (fz.toOrderHom.monotone hab)⟩)
        refine ⟨x, ?_⟩
        apply SSet.yonedaEquiv.symm.injective
        apply pullback.hom_ext
        · apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
          have h1 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (d1ToFib.app d x) ≫ pullback.fst _ _) =
              (stdSimplex.δ (0 : Fin 3)).app d x := by
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            change (d1ToFib ≫ pullback.fst _ _).app d x = _
            rw [pullback.lift_fst]
          have h2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ pullback.fst _ _) =
              (pullback.fst (stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) s').app d z := by
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rw [h1, h2]
          have hj := hPos j
          change Fin.succ (if fz.toOrderHom j = 1 then 0 else 1) = fz.toOrderHom j
          generalize fz.toOrderHom j = k at hj ⊢
          fin_cases k <;> simp_all
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let e1 := SimplicialCorrespondence.edgeEndpointFiberIso qAmb arrowClassifierEdge 1
    let eCod1 : pullback q s' ≅ E1 := eqToIso (congrArg (fun t ↦ pullback q t) hs') ≪≫ e1
    have hComp : d1ToFib ≫ baseChangeMap hhOver s' ≫ eCod1.hom = u1 := by
      apply pullback.hom_ext
      · have hTgt : eCod1.hom ≫ pullback.fst qAmb (edgeEndpointPoint arrowClassifierEdge 1) =
            pullback.fst q s' ≫ pullback.fst qAmb arrowClassifierEdge := by
          dsimp only [eCod1]
          rw [Iso.trans_hom, Category.assoc,
            SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst qAmb arrowClassifierEdge 1,
            ← Category.assoc]
          have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{2}) ⟶ (Δ[1] : SSet.{2})} (h : t₁ = t₂),
              eqToHom (congrArg (fun t ↦ pullback q t) h) ≫ pullback.fst q t₂ = pullback.fst q t₁ := by
            rintro _ _ rfl; exact Category.id_comp _
          exact congrArg (· ≫ pullback.fst qAmb arrowClassifierEdge) (hEq hs')
        rw [Category.assoc, Category.assoc, hTgt, ← Category.assoc (baseChangeMap hhOver s'),
          baseChangeMap_fst, ← Category.assoc, ← Category.assoc, pullback.lift_fst]
        have hFace : stdSimplex.δ (0 : Fin 3) ≫ σ =
            IntervalCorrespondence.intervalFace (Δ[1] : SSet.{2}) 1 := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, lift_fst]
            apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
          · rw [Category.assoc, lift_snd, lift_snd]
            apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
        have hPush : IntervalCorrespondence.intervalFace (Δ[1] : SSet.{2}) 1 ≫
            (u1 ▷ (Δ[1] : SSet.{2})) =
            u1 ≫ IntervalCorrespondence.intervalFace E1 1 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        have hG1 : IntervalCorrespondence.intervalFace E1 1 ≫ G.hom ≫
            pullback.fst qAmb arrowClassifierEdge =
            pullback.fst qAmb (edgeEndpointPoint arrowClassifierEdge 1) := by
          have hInc : (IntervalCorrespondence.ofEdge qAmb arrowClassifierEdge).targetInclusion ≫
              pullback.fst qAmb arrowClassifierEdge =
              pullback.fst qAmb (edgeEndpointPoint arrowClassifierEdge 1) :=
            (Category.assoc e1.inv _ _).trans
              ((congrArg (e1.inv ≫ ·)
                (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst qAmb arrowClassifierEdge 1).symm).trans
                (e1.inv_hom_id_assoc _))
          exact (Category.assoc _ G.hom _).symm.trans
            ((congrArg (· ≫ pullback.fst qAmb arrowClassifierEdge) G.atTarget).trans hInc)
        dsimp only [h, K]
        exact (congrArg (· ≫ pullback.fst qAmb arrowClassifierEdge)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (u1 ▷ (Δ[1] : SSet.{2})) ≫ G.hom) hFace).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ G.hom) hPush).trans (Category.assoc u1 _ G.hom)))))).trans
          ((Category.assoc u1 _ _).trans
            ((congrArg (u1 ≫ ·) (Category.assoc _ G.hom _)).trans
              (congrArg (u1 ≫ ·) hG1)))
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hStep : SSet.categoricalEquivalences (baseChangeMap hhOver s' ≫ eCod1.hom) :=
      SSet.categoricalEquivalences.of_precomp d1ToFib _ (SSet.categoricalEquivalences.of_isIso d1ToFib)
        (hComp ▸ hu1)
    exact SSet.categoricalEquivalences.of_postcomp _ eCod1.hom
      (SSet.categoricalEquivalences.of_isIso eCod1.hom) hStep

private theorem factorsThroughPrLOp_arrowClassifierDeltaOne :
    FactorsThroughPrLOp.{0, 1} arrowClassifierDeltaOne := by
  rw [factorsThroughPrLOp_iff]
  refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
  · generalize hv : (stdSimplex.objEquiv (SSet.yonedaEquiv
      (x ≫ (uliftStdIso.{1, 2} ⦋1⦌).hom))).toOrderHom 0 = v
    fin_cases v
    · have hx : x ≫ arrowClassifierDeltaOne = edgeEndpointPoint arrowClassifierEdge 0 := by
        dsimp only [arrowClassifierDeltaOne]
        rw [← Category.assoc, edgeEndpointPoint_zero]
        congr 1
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i; exact hv
      rw [hx]
      change IsPresentableQuasicategory.{0, 1} (ambientOppositeEdgeSource arrowClassifierEdge).1
      rw [arrowClassifierEdge_source]
      exact isPresentable_deltaZero
    · have hx : x ≫ arrowClassifierDeltaOne = edgeEndpointPoint arrowClassifierEdge 1 := by
        dsimp only [arrowClassifierDeltaOne]
        rw [← Category.assoc, edgeEndpointPoint_one]
        congr 1
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        fin_cases i; exact hv
      rw [hx]
      change IsPresentableQuasicategory.{0, 1} (ambientOppositeEdgeTarget arrowClassifierEdge).1
      rw [arrowClassifierEdge_target]
      exact isPresentable_deltaOne
  · rcases deltaOne_edge_cases (e ≫ (uliftStdIso.{1, 2} ⦋1⦌).hom) with h0 | h1 | hid
    · apply arrowClassifierEdge_preservesSmallColimits_of_terminal_source
      have hSrcEq : edgeEndpointPoint (e ≫ arrowClassifierDeltaOne) 0 =
          edgeEndpointPoint arrowClassifierEdge 0 := by
        rw [edgeEndpointPoint_zero, edgeEndpointPoint_zero]
        dsimp only [arrowClassifierDeltaOne]
        rw [← Category.assoc e, h0, Category.assoc, ← Category.assoc (stdSimplex.δ 1)]
        have hδσ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{2}) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j; rfl
        rw [hδσ, Category.id_comp]
      change (ambientOppositeEdgeSource (e ≫ arrowClassifierDeltaOne)).1 = _
      have hObj : ambientOppositeEdgeSource (e ≫ arrowClassifierDeltaOne) =
          ambientOppositeEdgeSource arrowClassifierEdge := by
        dsimp only [ambientOppositeEdgeSource]; rw [hSrcEq]
      rw [hObj, arrowClassifierEdge_source]
    · have hp : IsCartesianFibration (arrowEndpoint (Δ[1] : SSet.{1}) 1) :=
        isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op admitsFiniteColimits_op_deltaOne
      obtain ⟨g, hg, hgPres⟩ := exists_isAssociatedRight_preservesSmallColimits_of_degenerate
        hp (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1])
      have hTransport : PresheafAmbient.PreservesSmallColimits.{0, 1}
          (ambientOppositeEdgeFunctor ((uliftStdIso.{1, 2} ⦋1⦌).inv ≫
            (SSet.uliftFunctor.{2, 1}).map (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2)) ≫
            arrowClassifierDeltaOne)) :=
        (classifies_arrowClassifierDeltaOne.edgePullback_preservesSmallColimits_iff
          (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2)) g hg).1 hgPres
      have heEq : (uliftStdIso.{1, 2} ⦋1⦌).inv ≫
          (SSet.uliftFunctor.{2, 1}).map (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2)) ≫
          arrowClassifierDeltaOne = e ≫ arrowClassifierDeltaOne := by
        dsimp only [arrowClassifierDeltaOne]
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h1]
        congr 1
      have hSub : ∀ {a b : (Δ[1] : SSet.{2}) ⟶ ambientOppositeCatInfinity.{1}} (_ : a = b)
          (K : SSet.{1}) [FunctorToTypes.Small.{0} K],
          (∀ q : simplicialRightCone K ⟶ (ambientOppositeEdgeTarget a).1,
            IsColimitDiagram q → IsColimitDiagram (q ≫ ambientOppositeEdgeFunctor a)) →
          (∀ q : simplicialRightCone K ⟶ (ambientOppositeEdgeTarget b).1,
            IsColimitDiagram q → IsColimitDiagram (q ≫ ambientOppositeEdgeFunctor b)) := by
        rintro a _ rfl K _ h; exact h
      intro K hKs q hq
      let : FunctorToTypes.Small.{0} K := hKs
      exact hSub heEq K (fun r hr ↦ hTransport r hr) q hq
    · apply arrowClassifierEdge_preservesSmallColimits_of_terminal_source
      have he : e ≫ arrowClassifierDeltaOne = arrowClassifierEdge := by
        dsimp only [arrowClassifierDeltaOne]; rw [← Category.assoc, hid, Category.id_comp]
      rw [he, arrowClassifierEdge_source]

/-- **Positive moving witness for HTT Proposition 6.1.1.4.**
On `X = Δ[1] : SSet.{1}` (which admits finite limits):
1. `arrowClassifierDeltaOne` explicitly classifies `arrowEndpoint X 1` and factors through
   `largePrLOp.{0}`.
2. By `presentable_and_universalColimits_iff_exists_classifying_largePrLOp`, `X` is presentable
   and has universal `0`-small colimits.
3. The family is genuinely moving (non-constant): the fiber over `0` is `Δ[0]` (subsingleton
   objects) whereas the fiber over `1` is `Δ[1]` (two distinct objects `0 ≠ 1`), and the pullback
   functor `Δ[1] ⟶ Δ[0]` is not an equivalence. -/
example :
    (IsPresentableQuasicategory.{0, 1} (Δ[1] : SSet.{1}) ∧
      HasSmallUniversalColimits.{1, 0} (Δ[1] : SSet.{1})) ∧
    (∃ χ : (SSet.uliftFunctor.{2, 1}).obj (Δ[1] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{1},
      ClassifiesCartesianFibration (arrowEndpoint (Δ[1] : SSet.{1}) 1) χ ∧
      FactorsThroughPrLOp.{0, 1} χ) ∧
    (Subsingleton ((ambientOppositeEdgeSource arrowClassifierEdge).1 _⦋0⦌) ∧
      ∃ x y : (ambientOppositeEdgeTarget arrowClassifierEdge).1 _⦋0⦌, x ≠ y) := by
  have hClass : ∃ χ : (SSet.uliftFunctor.{2, 1}).obj (Δ[1] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{1},
      ClassifiesCartesianFibration (arrowEndpoint (Δ[1] : SSet.{1}) 1) χ :=
    ⟨arrowClassifierDeltaOne, classifies_arrowClassifierDeltaOne⟩
  have h2 : ∃ χ : (SSet.uliftFunctor.{2, 1}).obj (Δ[1] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{1},
      ClassifiesCartesianFibration (arrowEndpoint (Δ[1] : SSet.{1}) 1) χ ∧
      FactorsThroughPrLOp.{0, 1} χ :=
    ⟨arrowClassifierDeltaOne, classifies_arrowClassifierDeltaOne,
      factorsThroughPrLOp_arrowClassifierDeltaOne⟩
  have h1 := (presentable_and_universalColimits_iff_exists_classifying_largePrLOp.{0}
    admitsFiniteColimits_op_deltaOne hClass).2 h2
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [arrowClassifierEdge_source]
    constructor; intro a b
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
    apply OrderHom.ext; funext i; exact Subsingleton.elim (α := Fin 1) _ _
  · rw [arrowClassifierEdge_target]
    refine ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1, fun h ↦ ?_⟩
    have := stdSimplex.obj₀Equiv.symm.injective h
    exact absurd this (by decide)

/-! ### Part 2: Negative control — the 5-element diamond lattice `M₃` -/

/-- The 5-element non-distributive diamond lattice `M₃ = {⊥, a, b, c, ⊤}`. -/
private inductive DiamondLattice : Type 0 where
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq

private instance : Finite DiamondLattice :=
  Finite.of_equiv (Fin 5)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .bot
        | ⟨1, _⟩ => .a
        | ⟨2, _⟩ => .b
        | ⟨3, _⟩ => .c
        | ⟨4, _⟩ => .top
      invFun := fun x ↦ match x with
        | .bot => 0
        | .a => 1
        | .b => 2
        | .c => 3
        | .top => 4
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

private def DiamondLattice.le (x y : DiamondLattice) : Prop :=
  x = .bot ∨ y = .top ∨ x = y

private instance : PartialOrder DiamondLattice where
  le := DiamondLattice.le
  le_refl _ := Or.inr (Or.inr rfl)
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hyz with h | rfl | rfl
      · cases h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · exact hyz
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl | rfl
    · rcases hyx with rfl | h | rfl <;> [rfl; cases h; rfl]
    · rcases hyx with h | rfl | rfl <;> [cases h; rfl; rfl]
    · rfl

open Classical in
private instance : CompleteLattice DiamondLattice where
  sup x y :=
    match x, y with
    | .bot, y => y
    | x, .bot => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .top
  le_sup_left x y := by cases x <;> cases y <;> simp [LE.le, DiamondLattice.le]
  le_sup_right x y := by cases x <;> cases y <;> simp [LE.le, DiamondLattice.le]
  sup_le x y z hxz hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [LE.le, DiamondLattice.le]
  inf x y :=
    match x, y with
    | .top, y => y
    | x, .top => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .bot
  inf_le_left x y := by cases x <;> cases y <;> simp [LE.le, DiamondLattice.le]
  inf_le_right x y := by cases x <;> cases y <;> simp [LE.le, DiamondLattice.le]
  le_inf x y z hxy hxz := by
    cases x <;> cases y <;> cases z <;> simp_all [LE.le, DiamondLattice.le]
  top := .top
  le_top _ := Or.inr (Or.inl rfl)
  bot := .bot
  bot_le _ := Or.inl rfl
  sSup s :=
    if .top ∈ s then .top
    else if (.a ∈ s ∧ .b ∈ s) ∨ (.a ∈ s ∧ .c ∈ s) ∨ (.b ∈ s ∧ .c ∈ s) then .top
    else if .a ∈ s then .a
    else if .b ∈ s then .b
    else if .c ∈ s then .c
    else .bot
  isLUB_sSup s := by
    constructor
    · intro x hx
      cases x <;> split_ifs <;> simp_all [LE.le, DiamondLattice.le]
    · intro z hz
      split_ifs with h1 h2 h3 h4 h5
      · exact hz h1
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · have hza := hz ha; have hzb := hz hb
          cases z <;> simp_all [LE.le, DiamondLattice.le]
        · have hza := hz ha; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLattice.le]
        · have hzb := hz hb; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLattice.le]
      · exact hz h3
      · exact hz h4
      · exact hz h5
      · exact Or.inl rfl
  sInf s :=
    if .bot ∈ s then .bot
    else if (.a ∈ s ∧ .b ∈ s) ∨ (.a ∈ s ∧ .c ∈ s) ∨ (.b ∈ s ∧ .c ∈ s) then .bot
    else if .a ∈ s then .a
    else if .b ∈ s then .b
    else if .c ∈ s then .c
    else .top
  isGLB_sInf s := by
    constructor
    · intro x hx
      cases x <;> split_ifs <;> simp_all [LE.le, DiamondLattice.le]
    · intro z hz
      split_ifs with h1 h2 h3 h4 h5
      · exact hz h1
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · have hza := hz ha; have hzb := hz hb
          cases z <;> simp_all [LE.le, DiamondLattice.le]
        · have hza := hz ha; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLattice.le]
        · have hzb := hz hb; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLattice.le]
      · exact hz h3
      · exact hz h4
      · exact hz h5
      · exact Or.inr (Or.inl rfl)

/-- **Negative control for HTT Proposition 6.1.1.4.**
The diamond lattice `M₃` gives a presentable ∞-category `Y = nerve (ULift.{1} DiamondLattice)`
admitting all finite limits, yet colimits in `Y` are NOT universal (`c ∧ (a ∨ b) = c ≠ ⊥ =
(c ∧ a) ∨ (c ∧ b)`). Hence by `presentable_and_universalColimits_of_exists_classifying_prLOp`,
no classifying functor of `arrowEndpoint Y 1` can factor through `largePrLOp.{0}`. -/
example :
    let Y : SSet.{1} := nerve (ULift.{1} DiamondLattice)
    IsPresentableQuasicategory.{0, 1} Y ∧
    AdmitsFiniteColimits Y.op ∧
    ¬ HasSmallUniversalColimits.{1, 0} Y ∧
    ¬ ∃ χ : (SSet.uliftFunctor.{2, 1}).obj Y ⟶ ambientOppositeCatInfinity.{1},
        ClassifiesCartesianFibration (arrowEndpoint Y 1) χ ∧ FactorsThroughPrLOp.{0, 1} χ := by
  intro Y
  have hPres : IsPresentableQuasicategory.{0, 1} Y :=
    isPresentable_nerve_finiteCompleteLattice DiamondLattice
  have hFinLim : AdmitsFiniteColimits Y.op :=
    admitsFiniteColimits_op_nerve_completeLattice (ULift.{1} DiamondLattice)
  have hNotUniv : ¬ HasSmallUniversalColimits.{1, 0} Y := by
    intro hUniv
    -- Apply HTT Lemma 6.1.3.3 `(1) → (5)` on the 2-point discrete diagram `K = nerve (Discrete (ULift Bool))`!
    let K : SSet.{1} := nerve (Discrete (ULift.{1} Bool))
    have : FunctorToTypes.Small.{0} K := fun _ ↦ by
      apply small_of_injective (f := fun x : K.obj _ ↦ fun i ↦ (x.obj i).as.down)
      intro x y h
      exact ComposableArrows.ext (fun i ↦ Discrete.ext (ULift.ext (congrFun h i)))
        (fun _ _ ↦ Subsingleton.elim _ _)
    have hp : IsCartesianFibration (arrowEndpoint Y 1) :=
      isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op hFinLim
    have hColim : ∀ (J : SSet.{1}) [FunctorToTypes.Small.{0} J] (d : J ⟶ Y),
        ∃ c, IsInfinityColimit d c := fun J _ d ↦ by
      obtain ⟨q, hqBase, hqCol⟩ := hPres.2 d
      refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hqBase⟩, ?_⟩
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hqCol
    have hCrit5 := ((hasSmallUniversalColimits_tfae hp hColim).out 1 5).1 hUniv
    -- Top cone `qTop : K ⋆ Δ⁰ ⟶ Y` (`false ↦ a, true ↦ b, apex ↦ ⊤`).
    let dTop : K ⟶ Y := nerveMap
      { obj := fun x ↦ ULift.up (if x.as.down then DiamondLattice.b else DiamondLattice.a)
        map := fun {x y} h ↦ by
          have : x = y := Discrete.ext (Discrete.eq_of_hom h)
          subst this; exact 𝟙 _ }
    let qTop : simplicialRightCone K ⟶ Y :=
      (nervePosetJoinHomEquiv K Δ[0] (ULift.{1} DiamondLattice)).symm
        ⟨(dTop, SSet.const (nerveEquiv.symm (ULift.up DiamondLattice.top))),
          fun _ _ ↦ Or.inr (Or.inl rfl)⟩
    let cElem : ULift.{1} DiamondLattice := ULift.up DiamondLattice.c
    -- Build `H : Δ[1] ⊗ (K ⋆ Δ⁰) ⟶ Y` sending `(0, w) ↦ qTop(w) ⊓ c` and `(1, w) ↦ qTop(w)`!
    let Hval : ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K) _⦋0⦌ → ULift.{1} DiamondLattice :=
      fun p ↦ if stdSimplex.obj₀Equiv p.1 = 0 then posetNerveEval qTop p.2 ⊓ cElem
        else posetNerveEval qTop p.2
    have hδ1 : (Δ[1] : SSet.{1}).map (SimplexCategory.δ (1 : Fin 2)).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext t; fin_cases t; rfl
    have hδ0 : (Δ[1] : SSet.{1}).map (SimplexCategory.δ (0 : Fin 2)).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext t; fin_cases t; rfl
    have hMap0 {Z : SSet.{1}} (f : (Δ[1] : SSet.{1}) ⟶ Z) :
        Z.δ (1 : Fin 2) (SSet.yonedaEquiv f) =
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans (congrArg (f.app (op ⦋0⦌)) hδ1)
    have hMap1 {Z : SSet.{1}} (f : (Δ[1] : SSet.{1}) ⟶ Z) :
        Z.δ (0 : Fin 2) (SSet.yonedaEquiv f) =
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans (congrArg (f.app (op ⦋0⦌)) hδ0)
    let H : (Δ[1] : SSet.{1}) ⊗ simplicialRightCone K ⟶ Y :=
      (nervePosetHomEquiv ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K) (ULift.{1} DiamondLattice)).symm
        ⟨Hval, fun e ↦ by
          let eM : (Δ[1] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) ⊗ simplicialRightCone K :=
            SSet.yonedaEquiv.symm e
          let e₁ : (Δ[1] : SSet.{1}) ⟶ Δ[1] := eM ≫ fst (Δ[1] : SSet.{1}) (simplicialRightCone K)
          let e₂ : (Δ[1] : SSet.{1}) ⟶ simplicialRightCone K :=
            eM ≫ snd (Δ[1] : SSet.{1}) (simplicialRightCone K)
          have h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 0 ≤
              (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 1 :=
            (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom.monotone (by decide)
          have h2 : posetNerveEval qTop (e₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≤
              posetNerveEval qTop (e₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
            have h := (nervePosetHomEquiv (simplicialRightCone K) (ULift.{1} DiamondLattice) qTop).2
              (SSet.yonedaEquiv e₂)
            rwa [hMap0 e₂, hMap1 e₂] at h
          have he0 : ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K).δ (1 : Fin 2) e =
              eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
            have := hMap0 eM
            rwa [SSet.yonedaEquiv.apply_symm_apply] at this
          have he1 : ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K).δ (0 : Fin 2) e =
              eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
            have := hMap1 eM
            rwa [SSet.yonedaEquiv.apply_symm_apply] at this
          have hf0 : stdSimplex.obj₀Equiv ((eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1) =
              (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 0 := by
            have h := congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 0) (hMap0 e₁)
            exact h.symm
          have hf1 : stdSimplex.obj₀Equiv ((eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).1) =
              (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 1 := by
            have h := congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 0) (hMap1 e₁)
            exact h.symm
          rw [he0, he1]
          dsimp only [Hval]
          rw [hf0, hf1]
          generalize (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 0 = i0 at h1 ⊢
          generalize (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 1 = i1 at h1 ⊢
          fin_cases i0 <;> fin_cases i1
          · exact inf_le_inf_right cElem h2
          · exact inf_le_left.trans h2
          · exact absurd h1 (by decide)
          · exact h2⟩
    have hHeval (i : Fin 2) (w : (simplicialRightCone K) _⦋0⦌) :
        posetNerveEval H (stdSimplex.obj₀Equiv.symm i, w) =
          if i = 0 then posetNerveEval qTop w ⊓ cElem else posetNerveEval qTop w := by
      change (nervePosetHomEquiv _ _ H).1 (stdSimplex.obj₀Equiv.symm i, w) = _
      rw [Equiv.apply_symm_apply]
      dsimp only [Hval]
      rw [Equiv.apply_symm_apply]
    let α : simplicialRightCone K ⟶ (ihom Δ[1]).obj Y := curry H
    have hαEval (i : Fin 2) (w : (simplicialRightCone K) _⦋0⦌) :
        posetNerveEval (α ≫ arrowEndpoint Y i) w =
          if i = 0 then posetNerveEval qTop w ⊓ cElem else posetNerveEval qTop w := by
      have hEv : α ≫ arrowEndpoint Y i =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ H := by
        have h1 : α ≫ leftCylinderEndpoint i ((ihom (Δ[1] : SSet.{1})).obj Y) =
            lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
              ((Δ[1] : SSet.{1}) ◁ α) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [leftCylinderEndpoint, SSet.comp_const]
          · simp [leftCylinderEndpoint]
        calc α ≫ arrowEndpoint Y i
            = (α ≫ leftCylinderEndpoint i _) ≫ (ihom.ev (Δ[1] : SSet.{1})).app Y :=
              (Category.assoc _ _ _).symm
          _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
                (((Δ[1] : SSet.{1}) ◁ α) ≫ (ihom.ev (Δ[1] : SSet.{1})).app Y) := by
              rw [h1, Category.assoc]
          _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ H := by
              rw [← uncurry_eq, uncurry_curry]
      rw [hEv]
      exact hHeval i w
    have hα1 : α ≫ arrowEndpoint Y 1 = qTop := by
      apply nerve_poset_hom_ext; intro w
      apply nerveEquiv.injective
      exact hαEval 1 w
    -- `α` is unconditionally a Cartesian transformation because `x₀ ⊓ (x₁ ⊓ c) = x₀ ⊓ c` whenever `x₀ ≤ x₁`!
    have hCartα : IsCartesianTransformation α := by
      intro e
      rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
      change IsPullbackSquare (uncurry (e ≫ α))
      rw [isPullbackSquare_nerve_iff]
      have hUnc : uncurry (e ≫ α) = (𝟙 (Δ[1] : SSet.{1}) ⊗ₘ e) ≫ H := by
        rw [uncurry_eq, ← uncurry_curry H, uncurry_eq, ← Category.assoc]
        congr 1
      have hCorner (i j : Fin 2) :
          squareCorner (uncurry (e ≫ α)) i j =
            if i = 0 then posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) ⊓ cElem
            else posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
        rw [hUnc]
        exact hHeval i (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
      have hLe : posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≤
          posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
        have h := (nervePosetHomEquiv (simplicialRightCone K) (ULift.{1} DiamondLattice) qTop).2
          (SSet.yonedaEquiv e)
        rwa [hMap0 e, hMap1 e] at h
      rw [hCorner 0 0, hCorner 1 0, hCorner 0 1]
      dsimp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat]
      refine ⟨?_, fun z hz ↦ ?_⟩
      · rintro x (rfl | rfl)
        · exact inf_le_left
        · exact inf_le_inf_right cElem hLe
      · exact le_inf (hz (Set.mem_insert _ _)) ((hz (Set.mem_insert_of_mem _ rfl)).trans inf_le_right)
    have hBaseTop : simplicialRightConeDiagram.app K ≫ qTop = dTop :=
      nervePosetJoinHomEquiv_symm_inl _
    have hPtTop : simplicialRightConePoint.app K ≫ qTop =
        SSet.const (nerveEquiv.symm (ULift.up DiamondLattice.top)) :=
      nervePosetJoinHomEquiv_symm_inr _
    have hTopCol : IsColimitDiagram (α ≫ arrowEndpoint Y 1) := by
      have hColTop : IsColimitDiagram qTop := by
        rw [isColimitDiagram_nerve_iff]
        change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ qTop)))
          (posetNerveEval (simplicialRightConePoint.app K ≫ qTop) (stdSimplex.obj₀Equiv.symm 0))
        rw [hBaseTop, hPtTop]
        constructor
        · intro _ _; exact Or.inr (Or.inl rfl)
        · intro z hz
          have ha : ULift.up DiamondLattice.a ≤ z :=
            hz ⟨nerveEquiv.symm (Discrete.mk (ULift.up false)), rfl⟩
          have hb : ULift.up DiamondLattice.b ≤ z :=
            hz ⟨nerveEquiv.symm (Discrete.mk (ULift.up true)), rfl⟩
          rcases z with ⟨z⟩
          cases z <;> simp_all [LE.le, DiamondLattice.le]
      exact hα1.symm ▸ hColTop
    have hBotCol : IsColimitDiagram (α ≫ arrowEndpoint Y 0) := hCrit5 K α hCartα hTopCol
    rw [isColimitDiagram_nerve_iff] at hBotCol
    have hBotBase (k : K _⦋0⦌) :
        posetNerveEval (simplicialRightConeDiagram.app K ≫ (α ≫ arrowEndpoint Y 0)) k =
          ULift.up DiamondLattice.bot := by
      change posetNerveEval (α ≫ arrowEndpoint Y 0)
        ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) = _
      rw [hαEval 0]
      dsimp only [↓reduceIte]
      have hq : posetNerveEval qTop ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) =
          posetNerveEval dTop k := by
        change posetNerveEval (simplicialRightConeDiagram.app K ≫ qTop) k = _
        rw [hBaseTop]
      rw [hq]
      apply ULift.ext
      change (if (k.obj 0).as.down then DiamondLattice.b else DiamondLattice.a) ⊓
        DiamondLattice.c = DiamondLattice.bot
      cases (k.obj 0).as.down <;> rfl
    have hBotApex : rightConeApex (α ≫ arrowEndpoint Y 0) = ULift.up DiamondLattice.c := by
      change posetNerveEval (α ≫ arrowEndpoint Y 0)
        ((simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [hαEval 0]
      dsimp only [↓reduceIte]
      have hq : posetNerveEval qTop
          ((simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          ULift.up DiamondLattice.top := by
        change posetNerveEval (simplicialRightConePoint.app K ≫ qTop) (stdSimplex.obj₀Equiv.symm 0) = _
        rw [hPtTop]; rfl
      rw [hq]
      apply ULift.ext; rfl
    rw [hBotApex] at hBotCol
    have hLeBot : ULift.up DiamondLattice.c ≤ ULift.up DiamondLattice.bot :=
      hBotCol.2 (by
        rintro _ ⟨k, rfl⟩
        exact le_of_eq (hBotBase k))
    rcases hLeBot with h | h | h <;> cases h
  exact ⟨hPres, hFinLim, hNotUniv, fun h ↦
    hNotUniv (presentable_and_universalColimits_of_exists_classifying_prLOp.{0, 1} hFinLim h).2⟩

end

end HigherToposTheory.Examples
