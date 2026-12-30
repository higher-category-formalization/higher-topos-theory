module

public import HigherToposTheory.Chapter5.AccessibleSectionsUnconditional
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Moving examples for HTT Corollary 5.4.7.17

Two non-constant fibrations over `Δ¹` whose fibers over `0` and `1` are the distinct accessible
∞-categories `Ind_{ℵ₀}(Δ⁰)` and `Ind_{ℵ₀}(Δ¹)`:

1. **Moving Cartesian fibration** `movingCartesianProj : M_cart ⟶ Δ¹`
   (`CartesianIntervalCorrespondence` of `constOneToZero : Ind_{ℵ₀}(Δ¹) ⟶ Ind_{ℵ₀}(Δ⁰)`):
   its section category `Map_{Δ¹}(Δ¹, M_cart)` is unconditionally accessible, and a functor
   into it from any accessible ∞-category is accessible iff its evaluations at `0` and `1` are
   (`movingCartesian_sections_accessible`).
2. **Moving coCartesian fibration** `movingCocartesianProj : M_cocart ⟶ Δ¹`
   (`cocartesianIntervalCorrespondence` of `constZeroToOne : Ind_{ℵ₀}(Δ⁰) ⟶ Ind_{ℵ₀}(Δ¹)`):
   its section category `Map_{Δ¹}(Δ¹, M_cocart)` is unconditionally accessible, and a functor
   into it from any accessible ∞-category is accessible iff its evaluations at `0` and `1` are
   (`movingCocartesian_sections_accessible`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.AccessibleFunctorsDefinition
open scoped Simplicial

namespace HigherToposTheory.Examples.AccessibleSectionsUnconditional

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

/-- `Ind_{ℵ₀}(Δ⁰)` in `SSet.{u + 1}`. -/
abbrev indZero : SSet.{u + 1} :=
  (indObjects (Δ[0] : SSet.{u}) Cardinal.aleph0.{u} : SSet.{u + 1})

/-- `Ind_{ℵ₀}(Δ¹)` in `SSet.{u + 1}`. -/
abbrev indOne : SSet.{u + 1} :=
  (indObjects (Δ[1] : SSet.{u}) Cardinal.aleph0.{u} : SSet.{u + 1})

theorem isAccessible_indZero : AccessibleFunctorsDefinition.IsAccessible.{u} indZero.{u} :=
  IsAccessible.indObjects _ Cardinal.isRegular_aleph0

theorem isAccessible_indOne : AccessibleFunctorsDefinition.IsAccessible.{u} indOne.{u} :=
  IsAccessible.indObjects _ Cardinal.isRegular_aleph0

/-- A distinguished vertex of `Ind_{ℵ₀}(Δ⁰)`. -/
def indZeroPt : indZero.{u} _⦋0⦌ :=
  (indYonedaEmbedding (Δ[0] : SSet.{u}) Cardinal.aleph0.{u} Cardinal.isRegular_aleph0).app
    (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0))

/-- A distinguished vertex of `Ind_{ℵ₀}(Δ¹)`. -/
def indOnePt : indOne.{u} _⦋0⦌ :=
  (indYonedaEmbedding (Δ[1] : SSet.{u}) Cardinal.aleph0.{u} Cardinal.isRegular_aleph0).app
    (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0))

/-- The constant accessible functor `Ind_{ℵ₀}(Δ¹) ⟶ Ind_{ℵ₀}(Δ⁰)`. -/
def constOneToZero : indOne.{u} ⟶ indZero.{u} := SSet.const indZeroPt.{u}

/-- The constant accessible functor `Ind_{ℵ₀}(Δ⁰) ⟶ Ind_{ℵ₀}(Δ¹)`. -/
def constZeroToOne : indZero.{u} ⟶ indOne.{u} := SSet.const indOnePt.{u}

theorem isAccessibleFunctor_constOneToZero :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} constOneToZero.{u} := by
  let : indZero.{u}.Quasicategory := isAccessible_indZero.quasicategory
  obtain ⟨κ, hκ⟩ := isAccessible_indOne.{u}.exists_hasSmallKappaFilteredColimits
  exact ⟨isAccessible_indOne, IsEventuallySmallKappaContinuous.const hκ indZeroPt⟩

theorem isAccessibleFunctor_constZeroToOne :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} constZeroToOne.{u} := by
  let : indOne.{u}.Quasicategory := isAccessible_indOne.quasicategory
  obtain ⟨κ, hκ⟩ := isAccessible_indZero.{u}.exists_hasSmallKappaFilteredColimits
  exact ⟨isAccessible_indZero, IsEventuallySmallKappaContinuous.const hκ indOnePt⟩

/-- Every 1-simplex `e : Δ¹ ⟶ Δ¹` is either constant at `0`, constant at `1`, or `𝟙 Δ¹`. -/
private theorem stdSimplex_one_endomorphism_cases (e : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) :
    e = SSet.const (stdSimplex.obj₀Equiv.symm 0) ∨
      e = SSet.const (stdSimplex.obj₀Equiv.symm 1) ∨
      e = 𝟙 (Δ[1] : SSet.{u + 1}) := by
  let φ : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv e)
  have h01 : φ.toOrderHom 0 ≤ φ.toOrderHom 1 := φ.toOrderHom.monotone (by decide)
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) (φ.toOrderHom 0) with h0 | h0 <;>
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) (φ.toOrderHom 1) with h1 | h1
  · left
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    ext i; fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
  · right; right
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    ext i; fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
  · exfalso; rw [h0, h1] at h01; exact absurd h01 (by decide)
  · right; left
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    ext i; fin_cases i
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1

/-- Smallness of `Δ¹` in `SSet.{u + 1}`. -/
private theorem small_interval :
    ∀ n : SimplexCategoryᵒᵖ, Small.{u} ((Δ[1] : SSet.{u + 1}).obj n) := by
  intro ⟨n⟩
  refine small_of_injective (f := fun x : (Δ[1] : SSet.{u + 1}).obj (op n) ↦
    fun i : Fin (n.len + 1) ↦ (stdSimplex.objEquiv x).toOrderHom i) ?_
  intro x y h
  apply stdSimplex.objEquiv.injective
  ext i
  exact congrArg Fin.val (congrFun h i)

/-- An edge in a pullback `pullback p c` whose image in `X` is `p`-Cartesian is
`pullback.snd p c`-Cartesian. -/
private theorem isCartesianEdge_pullback_of_fst {X S T : SSet.{u + 1}} {p : X ⟶ S} (c : T ⟶ S)
    {e : (Δ[1] : SSet.{u + 1}) ⟶ pullback p c}
    (he : IsCartesianEdge p (e ≫ pullback.fst p c)) :
    IsCartesianEdge (pullback.snd p c) e := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn] at he ⊢
  intro n d c' sq hlast
  have sq' : CommSq (d ≫ pullback.fst p c) (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p (c' ≫ c) :=
    ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w, Category.assoc]⟩
  have hlast' : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
      (d ≫ pullback.fst p c) = e ≫ pullback.fst p c := by
    rw [← Category.assoc, hlast]
  obtain ⟨⟨l⟩⟩ := he n sq' hlast'
  refine ⟨⟨{ l := pullback.lift l.l c' l.fac_right, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, l.fac_left]
    · rw [Category.assoc, pullback.lift_snd, sq.w]
  · exact pullback.lift_snd _ _ _

/-- An edge in a pullback `pullback p c` whose image in `X` is `p`-coCartesian is
`pullback.snd p c`-coCartesian. -/
private theorem isCocartesianEdge_pullback_of_fst {X S T : SSet.{u + 1}} {p : X ⟶ S} (c : T ⟶ S)
    {e : (Δ[1] : SSet.{u + 1}) ⟶ pullback p c}
    (he : IsCocartesianEdge p (e ≫ pullback.fst p c)) :
    IsCocartesianEdge (pullback.snd p c) e := by
  rw [isCocartesianEdge_iff_hasLift_firstOuterHorn] at he ⊢
  intro n d c' sq hinit
  have sq' : CommSq (d ≫ pullback.fst p c) (horn (0 + n + 2) 0).ι p (c' ≫ c) :=
    ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w, Category.assoc]⟩
  have hinit' : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫
      (d ≫ pullback.fst p c) = e ≫ pullback.fst p c := by
    rw [← Category.assoc, hinit]
  obtain ⟨⟨l⟩⟩ := he n sq' hinit'
  refine ⟨⟨{ l := pullback.lift l.l c' l.fac_right, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, l.fac_left]
    · rw [Category.assoc, pullback.lift_snd, sq.w]
  · exact pullback.lift_snd _ _ _

/-- Over a constant edge `c = const i : Δ¹ ⟶ Δ¹`, `pullback p c ≅ correspondenceFiber p i ⊗ Δ¹`
over `Δ¹`, and the identity cylinder has constant `X`-edges. -/
private def constEdgePullbackIso {X : SSet.{u + 1}} (p : X ⟶ Δ[1]) (i : Fin 2) :
    correspondenceFiber p i ⊗ (Δ[1] : SSet.{u + 1}) ≅
      pullback p (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) := by
  let c : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  let c₀ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  let F_i := correspondenceFiber p i
  have hpb : IsPullback (fst F_i Δ[1] ≫ pullback.fst p c₀) (snd F_i Δ[1]) p c :=
    { w := by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        dsimp only [c, c₀]
        rw [SSet.comp_const, SSet.comp_const]
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ lift (pullback.lift s.fst (stdSimplex.isTerminalObj₀.from s.pt) (by
            rw [s.condition]; dsimp only [c, c₀]; rw [SSet.comp_const, SSet.comp_const])) s.snd)
        (fun s ↦ by rw [lift_fst_assoc, pullback.lift_fst])
        (fun s ↦ lift_snd _ _)
        (fun s m h1 h2 ↦ by
          apply CartesianMonoidalCategory.hom_ext
          · rw [lift_fst]
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst]; exact h1
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · rw [lift_snd]; exact h2)⟩ }
  exact hpb.isoPullback

private theorem constEdgePullbackIso_hom_fst {X : SSet.{u + 1}} (p : X ⟶ Δ[1]) (i : Fin 2) :
    (constEdgePullbackIso p i).hom ≫
      pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) =
    fst (correspondenceFiber p i) Δ[1] ≫
      pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
  unfold constEdgePullbackIso
  exact IsPullback.isoPullback_hom_fst _

private theorem constEdgePullbackIso_hom_snd {X : SSet.{u + 1}} (p : X ⟶ Δ[1]) (i : Fin 2) :
    (constEdgePullbackIso p i).hom ≫
      pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) =
    snd (correspondenceFiber p i) Δ[1] := by
  unfold constEdgePullbackIso
  exact IsPullback.isoPullback_hom_snd _

private def constEdgeFiberIso {X : SSet.{u + 1}} (p : X ⟶ Δ[1]) (i j : Fin 2) :
    correspondenceFiber p i ≅
      correspondenceFiber
        (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1])) j := by
  let c : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  let pe := pullback.snd p c
  let F_i := correspondenceFiber p i
  let Φ := constEdgePullbackIso p i
  have hΦ_snd : Φ.hom ≫ pe = snd F_i Δ[1] := constEdgePullbackIso_hom_snd p i
  let pb : IsPullback (lift (𝟙 F_i) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Φ.hom)
      (stdSimplex.isTerminalObj₀.from F_i) pe (SSet.const (stdSimplex.obj₀Equiv.symm j)) :=
    { w := by rw [Category.assoc, hΦ_snd, lift_snd, SSet.comp_const]
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ s.fst ≫ Φ.inv ≫ fst F_i Δ[1])
        (fun s ↦ by
          apply (cancel_mono Φ.inv).1
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          apply CartesianMonoidalCategory.hom_ext
          · simp; rfl
          · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd]
            have hsnd : s.fst ≫ Φ.inv ≫ snd F_i Δ[1] =
                s.snd ≫ SSet.const (stdSimplex.obj₀Equiv.symm j) := by
              rw [← hΦ_snd, Iso.inv_hom_id_assoc, s.condition]
            change s.fst ≫ Φ.inv ≫ fst F_i Δ[1] ≫ SSet.const (stdSimplex.obj₀Equiv.symm j) =
              s.fst ≫ Φ.inv ≫ snd F_i Δ[1]
            rw [hsnd, SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const])
        (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
        (fun s m h1 _ ↦ by
          have := congrArg (· ≫ Φ.inv ≫ fst F_i Δ[1]) h1
          simpa only [Category.assoc, Iso.hom_inv_id_assoc, lift_fst, Category.comp_id] using this)⟩ }
  exact pb.isoPullback

private theorem constEdgeFiberIso_hom_fst {X : SSet.{u + 1}} (p : X ⟶ Δ[1]) (i j : Fin 2) :
    (constEdgeFiberIso p i j).hom ≫
      pullback.fst (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]))
        (SSet.const (stdSimplex.obj₀Equiv.symm j)) =
    lift (𝟙 (correspondenceFiber p i)) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      (constEdgePullbackIso p i).hom := by
  unfold constEdgeFiberIso
  exact IsPullback.isoPullback_hom_fst _

/-- Over a constant edge `const i : Δ¹ ⟶ Δ¹` of a Cartesian fibration over `Δ¹`, every
right-associated functor is a categorical equivalence, hence accessible when the fiber is. -/
private theorem isAccessibleFunctor_of_constEdge_right {X : SSet.{u + 1}} {p : X ⟶ Δ[1]}
    (hp : IsCartesianFibration p) (i : Fin 2)
    (hFib : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber p i))
    {F : correspondenceFiber (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i))) 1 ⟶
      correspondenceFiber (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i))) 0}
    (hF : (strictSectionIntervalCorrespondence
      (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i)))).IsAssociatedRight F) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F := by
  let c : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  let pe := pullback.snd p c
  have hpe : IsCartesianFibration pe :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p c) hp
  let Φ := constEdgePullbackIso p i
  let ψ (j : Fin 2) := constEdgeFiberIso p i j
  let G : correspondenceFiber pe 1 ⟶ correspondenceFiber pe 0 := (ψ 1).inv ≫ (ψ 0).hom
  have hG_right : (strictSectionIntervalCorrespondence pe).IsAssociatedRight G := by
    let H : (strictSectionIntervalCorrespondence pe).Cylinder
        (G ≫ (strictSectionIntervalCorrespondence pe).sourceInclusion)
        (strictSectionIntervalCorrespondence pe).targetInclusion :=
      { hom := ((ψ 1).inv ▷ Δ[1]) ≫ Φ.hom
        over := by
          change (((ψ 1).inv ▷ Δ[1]) ≫ Φ.hom) ≫ pe = snd (correspondenceFiber pe 1) Δ[1]
          rw [Category.assoc, constEdgePullbackIso_hom_snd, whiskerRight_snd]
        atSource := by
          have h0 : IntervalCorrespondence.intervalFace (correspondenceFiber pe 1) 0 ≫
              ((ψ 1).inv ▷ Δ[1]) ≫ Φ.hom =
              (ψ 1).inv ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ Φ.hom := by
            rw [← Category.assoc, ← Category.assoc]
            refine congrArg (· ≫ Φ.hom) ?_
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
          rw [h0]
          change (ψ 1).inv ≫ _ = ((ψ 1).inv ≫ (ψ 0).hom) ≫ (𝟙 _ ≫ pullback.fst _ _)
          rw [Category.id_comp, Category.assoc]
          congr 1
          exact (constEdgeFiberIso_hom_fst p i 0).symm
        atTarget := by
          have h1 : IntervalCorrespondence.intervalFace (correspondenceFiber pe 1) 1 ≫
              ((ψ 1).inv ▷ Δ[1]) ≫ Φ.hom =
              (ψ 1).inv ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ Φ.hom := by
            rw [← Category.assoc, ← Category.assoc]
            refine congrArg (· ≫ Φ.hom) ?_
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
          rw [h1]
          change (ψ 1).inv ≫ _ = 𝟙 _ ≫ pullback.fst _ _
          rw [Category.id_comp, ← constEdgeFiberIso_hom_fst p i 1, Iso.inv_hom_id_assoc] }
    refine ⟨H, fun y ↦ ?_⟩
    apply isCartesianEdge_pullback_of_fst c
    have hFst : (IntervalCorrespondence.intervalEdge y ≫ H.hom) ≫ pullback.fst p c =
        SSet.const ((pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i))).app (op ⦋0⦌)
          ((ψ 1).inv.app (op ⦋0⦌) y)) := by
      dsimp only [H]
      rw [Category.assoc, Category.assoc, constEdgePullbackIso_hom_fst]
      have h1 : IntervalCorrespondence.intervalEdge y ≫ ((ψ 1).inv ▷ Δ[1]) ≫ fst _ Δ[1] =
          SSet.const ((ψ 1).inv.app (op ⦋0⦌) y) := by
        rw [whiskerRight_fst, ← Category.assoc, IntervalCorrespondence.intervalEdge, lift_fst,
          SSet.const_comp]
      rw [← Category.assoc ((ψ 1).inv ▷ Δ[1]), ← Category.assoc (IntervalCorrespondence.intervalEdge y),
        h1, SSet.const_comp]
    rw [hFst]
    exact hp.isCartesianEdge_const _
  have hFib0Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber pe 0) :=
    accessibleCatSubcategoryUnconditional.obj_of_iso (ψ 0) hFib
  have hFib1Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber pe 1) :=
    accessibleCatSubcategoryUnconditional.obj_of_iso (ψ 1) hFib
  let : (correspondenceFiber pe 0).Quasicategory := hFib0Acc.quasicategory
  have hHom : AreHomotopic F G :=
    ((strictSectionIntervalCorrespondence pe).isAssociatedRight_iff_areHomotopic hpe hG_right).1 hF
  have hG_acc : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} G :=
    AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso _) hFib1Acc
  exact hG_acc.of_areHomotopic hHom.symm

/-- Over a constant edge `const i : Δ¹ ⟶ Δ¹` of a coCartesian fibration over `Δ¹`, every
left-associated functor is a categorical equivalence, hence accessible when the fiber is. -/
private theorem isAccessibleFunctor_of_constEdge_left {X : SSet.{u + 1}} {p : X ⟶ Δ[1]}
    (hp : IsCocartesianFibration p) (i : Fin 2)
    (hFib : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber p i))
    {F : correspondenceFiber (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i))) 0 ⟶
      correspondenceFiber (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i))) 1}
    (hF : (strictSectionIntervalCorrespondence
      (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i)))).IsAssociatedLeft F) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F := by
  let c : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  let pe := pullback.snd p c
  have hpe : IsCocartesianFibration pe :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback p c) ((isCocartesianFibration_iff_shared p).1 hp))
  let Φ := constEdgePullbackIso p i
  let ψ (j : Fin 2) := constEdgeFiberIso p i j
  let G : correspondenceFiber pe 0 ⟶ correspondenceFiber pe 1 := (ψ 0).inv ≫ (ψ 1).hom
  have hG_left : (strictSectionIntervalCorrespondence pe).IsAssociatedLeft G := by
    let H : (strictSectionIntervalCorrespondence pe).Cylinder
        (strictSectionIntervalCorrespondence pe).sourceInclusion
        (G ≫ (strictSectionIntervalCorrespondence pe).targetInclusion) :=
      { hom := ((ψ 0).inv ▷ Δ[1]) ≫ Φ.hom
        over := by
          change (((ψ 0).inv ▷ Δ[1]) ≫ Φ.hom) ≫ pe = snd (correspondenceFiber pe 0) Δ[1]
          rw [Category.assoc, constEdgePullbackIso_hom_snd, whiskerRight_snd]
        atSource := by
          have h0 : IntervalCorrespondence.intervalFace (correspondenceFiber pe 0) 0 ≫
              ((ψ 0).inv ▷ Δ[1]) ≫ Φ.hom =
              (ψ 0).inv ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ Φ.hom := by
            rw [← Category.assoc, ← Category.assoc]
            refine congrArg (· ≫ Φ.hom) ?_
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
          rw [h0]
          change (ψ 0).inv ≫ _ = 𝟙 _ ≫ pullback.fst _ _
          rw [Category.id_comp, ← constEdgeFiberIso_hom_fst p i 0, Iso.inv_hom_id_assoc]
        atTarget := by
          have h1 : IntervalCorrespondence.intervalFace (correspondenceFiber pe 0) 1 ≫
              ((ψ 0).inv ▷ Δ[1]) ≫ Φ.hom =
              (ψ 0).inv ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ Φ.hom := by
            rw [← Category.assoc, ← Category.assoc]
            refine congrArg (· ≫ Φ.hom) ?_
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
          rw [h1]
          change (ψ 0).inv ≫ _ = ((ψ 0).inv ≫ (ψ 1).hom) ≫ (𝟙 _ ≫ pullback.fst _ _)
          rw [Category.id_comp, Category.assoc]
          congr 1
          exact (constEdgeFiberIso_hom_fst p i 1).symm }
    refine ⟨H, fun y ↦ ?_⟩
    apply isCocartesianEdge_pullback_of_fst c
    let x₀ : X _⦋0⦌ := (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i))).app (op ⦋0⦌)
      ((ψ 0).inv.app (op ⦋0⦌) y)
    have hFst : (IntervalCorrespondence.intervalEdge y ≫ H.hom) ≫ pullback.fst p c =
        SSet.const x₀ := by
      dsimp only [H, x₀]
      rw [Category.assoc, Category.assoc, constEdgePullbackIso_hom_fst]
      have h1 : IntervalCorrespondence.intervalEdge y ≫ ((ψ 0).inv ▷ Δ[1]) ≫ fst _ Δ[1] =
          SSet.const ((ψ 0).inv.app (op ⦋0⦌) y) := by
        rw [whiskerRight_fst, ← Category.assoc, IntervalCorrespondence.intervalEdge, lift_fst,
          SSet.const_comp]
      rw [← Category.assoc ((ψ 0).inv ▷ Δ[1]), ← Category.assoc (IntervalCorrespondence.intervalEdge y),
        h1, SSet.const_comp]
    rw [hFst]
    -- Constant edge in `X` is `p`-coCartesian because its opposite is `p.op`-Cartesian!
    have hpOp : IsCartesianFibration (opFunctor.map p) := hp
    have hCartOp := hpOp.isCartesianEdge_const (opObjEquiv.symm x₀)
    have hEdgeOp : opEdgeMap (SSet.const (X := (Δ[1] : SSet.{u + 1})) x₀) =
        SSet.const (X := (Δ[1] : SSet.{u + 1})) (opObjEquiv.symm x₀) := by
      dsimp only [opEdgeMap]
      rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), opFunctor.map_comp,
        LeanFormalizations.Quasicategories.opFunctor_map_const_vertex, ← Category.assoc,
        ← Category.assoc, SSet.comp_const]
    change IsCartesianEdge (opFunctor.map p) (opEdgeMap (SSet.const x₀))
    rw [hEdgeOp]
    exact hCartOp
  have hFib0Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber pe 0) :=
    accessibleCatSubcategoryUnconditional.obj_of_iso (ψ 0) hFib
  have hFib1Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber pe 1) :=
    accessibleCatSubcategoryUnconditional.obj_of_iso (ψ 1) hFib
  let : (correspondenceFiber pe 1).Quasicategory := hFib1Acc.quasicategory
  have hHom : AreHomotopic F G :=
    ColimitPreservingSubcategoryCriteria.areHomotopic_of_isAssociatedLeft
      (strictSectionIntervalCorrespondence pe) hpe hF hG_left
  have hG_acc : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} G :=
    AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso _) hFib0Acc
  exact hG_acc.of_areHomotopic hHom.symm

/-- Pulling back `p : X ⟶ Δ¹` along `𝟙 Δ¹` yields an isomorphic fibration over `Δ¹`, preserving
and reflecting accessibility of associated right functors. -/
private theorem isAccessibleFunctor_of_idEdge_right {C D : SSet.{u + 1}}
    (M : IntervalCorrespondence C D) (hp : IsCartesianFibration M.projection)
    (hC : AccessibleFunctorsDefinition.IsAccessible.{u} C)
    (hD : AccessibleFunctorsDefinition.IsAccessible.{u} D)
    {g : D ⟶ C} (hg : M.IsAssociatedRight g)
    (hgAcc : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} g)
    {F : correspondenceFiber (pullback.snd M.projection (𝟙 Δ[1])) 1 ⟶
      correspondenceFiber (pullback.snd M.projection (𝟙 Δ[1])) 0}
    (hF : (strictSectionIntervalCorrespondence
      (pullback.snd M.projection (𝟙 Δ[1]))).IsAssociatedRight F) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F := by
  let p := M.projection
  let pid := pullback.snd p (𝟙 Δ[1])
  have hpid : IsCartesianFibration pid :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p (𝟙 Δ[1])) hp
  let Φ : M.total ≅ pullback p (𝟙 Δ[1]) :=
    (IsPullback.of_horiz_isIso (⟨Category.id_comp p |>.trans (Category.comp_id p).symm⟩ :
      CommSq (𝟙 M.total) p p (𝟙 Δ[1]))).isoPullback
  have hΦ_snd : Φ.hom ≫ pid = p := IsPullback.isoPullback_hom_snd _
  let fibIso (i : Fin 2) : correspondenceFiber p i ≅ correspondenceFiber pid i :=
    let pb : IsPullback (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Φ.hom)
        (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i)))
        pid (SSet.const (stdSimplex.obj₀Equiv.symm i)) :=
      (IsPullback.of_hasPullback p _).of_iso (Iso.refl _) Φ (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp [hΦ_snd]) (by simp)
    pb.isoPullback
  let : C.Quasicategory := hC.quasicategory
  let : D.Quasicategory := hD.quasicategory
  have hFibQ (i : Fin 2) : (correspondenceFiber p i).Quasicategory := by
    have hpb : categoricalFibrations
        (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) :=
      categoricalFibrations.of_isPullback (IsPullback.of_hasPullback p _)
        hp.categoricalFibrations_of_arbitrary_base
    refine (quasicategory_iff_categoricalFibrations_terminal_from _).2 ?_
    rw [show terminal.from _ = pullback.snd p _ ≫ terminal.from _ from Subsingleton.elim _ _]
    exact categoricalFibrations.comp_mem _ _ hpb
      ((quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance)
  let : (correspondenceFiber p 0).Quasicategory := hFibQ 0
  let : (correspondenceFiber p 1).Quasicategory := hFibQ 1
  have hFib0Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber p 0) :=
    hC.of_categoricalEquivalences M.sourceEquivalence
  have hFib1Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber p 1) :=
    hD.of_categoricalEquivalences M.targetEquivalence
  have hPid0Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber pid 0) :=
    accessibleCatSubcategoryUnconditional.obj_of_iso (fibIso 0) hFib0Acc
  have hPid1Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber pid 1) :=
    accessibleCatSubcategoryUnconditional.obj_of_iso (fibIso 1) hFib1Acc
  let : (correspondenceFiber pid 0).Quasicategory := hPid0Acc.quasicategory
  let : (correspondenceFiber pid 1).Quasicategory := hPid1Acc.quasicategory
  obtain ⟨r₁, hr₁₁, hr₁₂⟩ := (categoricalEquivalences_iff_exists_inverse M.target).1 M.targetEquivalence
  have hr₁Cat : categoricalEquivalences r₁ :=
    (categoricalEquivalences_iff_exists_inverse r₁).2 ⟨M.target, hr₁₂, hr₁₁⟩
  -- Compare `M.target ≫ (fibIso 1).hom ≫ F` with `g ≫ M.source ≫ (fibIso 0).hom`
  -- inside `M'' : IntervalCorrespondence (correspondenceFiber pid 0) D`.
  let M'' : IntervalCorrespondence (correspondenceFiber pid 0) D :=
    { total := pullback p (𝟙 Δ[1])
      projection := pid
      source := 𝟙 _
      target := M.target ≫ (fibIso 1).hom
      sourceEquivalence := categoricalEquivalences.id_mem _
      targetEquivalence := categoricalEquivalences.comp_mem _ _ M.targetEquivalence
        (categoricalEquivalences.of_isIso _) }
  have hΦ_inv : Φ.inv ≫ p = pid := (Iso.inv_comp_eq Φ).2 hΦ_snd.symm
  have h1 : M''.IsAssociatedRight (g ≫ M.source ≫ (fibIso 0).hom) := by
    obtain ⟨Hg, hHg⟩ := hg
    let H1 : M''.Cylinder ((g ≫ M.source ≫ (fibIso 0).hom) ≫ M''.sourceInclusion) M''.targetInclusion :=
      { hom := Hg.hom ≫ Φ.hom
        over := by
          change (Hg.hom ≫ Φ.hom) ≫ pid = snd D Δ[1]
          rw [Category.assoc, hΦ_snd, Hg.over]
        atSource := by
          rw [← Category.assoc, Hg.atSource]
          change g ≫ M.source ≫ pullback.fst p _ ≫ Φ.hom =
            (g ≫ M.source ≫ (fibIso 0).hom) ≫ (𝟙 _ ≫ pullback.fst pid _)
          rw [Category.id_comp, Category.assoc, Category.assoc]
          congr 2
          exact (IsPullback.isoPullback_hom_fst _).symm
        atTarget := by
          rw [← Category.assoc, Hg.atTarget]
          change M.target ≫ pullback.fst p _ ≫ Φ.hom =
            (M.target ≫ (fibIso 1).hom) ≫ pullback.fst pid _
          rw [Category.assoc]; congr 1
          exact (IsPullback.isoPullback_hom_fst _).symm }
    refine ⟨H1, fun y ↦ ?_⟩
    have hCart := hHg y
    rw [isCartesianEdge_iff_hasLift_lastOuterHorn] at hCart ⊢
    intro n d c sq hlast
    have sq' : CommSq (d ≫ Φ.inv) (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p c :=
      ⟨by rw [Category.assoc, hΦ_inv]; exact sq.w⟩
    have hlast' : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ (d ≫ Φ.inv) =
        IntervalCorrespondence.intervalEdge y ≫ Hg.hom := by
      rw [← Category.assoc, hlast]
      change (IntervalCorrespondence.intervalEdge y ≫ Hg.hom ≫ Φ.hom) ≫ Φ.inv = _
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨⟨l⟩⟩ := hCart n sq' hlast'
    refine ⟨⟨{ l := l.l ≫ Φ.hom, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← Category.assoc, l.fac_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · change (l.l ≫ Φ.hom) ≫ pid = c
      rw [Category.assoc, hΦ_snd, l.fac_right]
  have h2 : M''.IsAssociatedRight (M.target ≫ (fibIso 1).hom ≫ F) := by
    obtain ⟨HF, hHF⟩ := hF
    have hHF_over : HF.hom ≫ pid = snd (correspondenceFiber pid 1) Δ[1] := HF.over
    let H2 : M''.Cylinder ((M.target ≫ (fibIso 1).hom ≫ F) ≫ M''.sourceInclusion) M''.targetInclusion :=
      { hom := ((M.target ≫ (fibIso 1).hom) ▷ Δ[1]) ≫ HF.hom
        over := by
          change (((M.target ≫ (fibIso 1).hom) ▷ Δ[1]) ≫ HF.hom) ≫ pid = snd D Δ[1]
          rw [Category.assoc, hHF_over, whiskerRight_snd]
        atSource := by
          have hface : IntervalCorrespondence.intervalFace D 0 ≫
              ((M.target ≫ (fibIso 1).hom) ▷ Δ[1]) =
              (M.target ≫ (fibIso 1).hom) ≫
                IntervalCorrespondence.intervalFace (correspondenceFiber pid 1) 0 := by
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
          rw [← Category.assoc, hface, Category.assoc, HF.atSource]
          change (M.target ≫ (fibIso 1).hom) ≫ F ≫ (𝟙 _ ≫ pullback.fst pid _) = _
          simp only [M'', IntervalCorrespondence.sourceInclusion, Category.id_comp, Category.assoc]
        atTarget := by
          have hface : IntervalCorrespondence.intervalFace D 1 ≫
              ((M.target ≫ (fibIso 1).hom) ▷ Δ[1]) =
              (M.target ≫ (fibIso 1).hom) ≫
                IntervalCorrespondence.intervalFace (correspondenceFiber pid 1) 1 := by
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
          rw [← Category.assoc, hface, Category.assoc, HF.atTarget]
          change (M.target ≫ (fibIso 1).hom) ≫ (𝟙 _ ≫ pullback.fst _ _) = _
          rw [Category.id_comp] }
    refine ⟨H2, fun y ↦ ?_⟩
    have he : IntervalCorrespondence.intervalEdge y ≫ H2.hom =
        IntervalCorrespondence.intervalEdge ((M.target ≫ (fibIso 1).hom).app (op ⦋0⦌) y) ≫ HF.hom := by
      dsimp only [H2]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [he]
    exact hHF _
  have hHom : AreHomotopic (M.target ≫ (fibIso 1).hom ≫ F) (g ≫ M.source ≫ (fibIso 0).hom) :=
    (M''.isAssociatedRight_iff_areHomotopic hpid h1).1 h2
  have hHomF : AreHomotopic ((fibIso 1).inv ≫ r₁ ≫ g ≫ M.source ≫ (fibIso 0).hom) F := by
    have hL : AreHomotopic (r₁ ≫ M.target) (𝟙 _) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr₁₂
    have h1' := hHom.symm.comp_left ((fibIso 1).inv ≫ r₁)
    have h2' := (hL.comp_right ((fibIso 1).hom ≫ F)).comp_left (fibIso 1).inv
    have h3 := h1'.trans (by simpa only [Category.assoc] using h2')
    simpa only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc] using h3
  have hComp : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
      ((fibIso 1).inv ≫ r₁ ≫ g ≫ M.source ≫ (fibIso 0).hom) :=
    ((((AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
          (categoricalEquivalences.of_isIso _) hPid1Acc).comp
        (AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
          hr₁Cat hFib1Acc)).comp hgAcc).comp
      (AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
        M.sourceEquivalence hC)).comp
    (AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso _) hFib0Acc)
  exact hComp.of_areHomotopic hHomF

/-! ### Example 1: Moving Cartesian fibration `M_cart ⟶ Δ¹` -/

/-- The moving Cartesian interval correspondence classifying `constOneToZero : Ind_{ℵ₀}(Δ¹) ⟶ Ind_{ℵ₀}(Δ⁰)`.
Its fiber over `0` is `Ind_{ℵ₀}(Δ⁰)` and its fiber over `1` is `Ind_{ℵ₀}(Δ¹)`. -/
def movingCartesianCorr : IntervalCorrespondence indZero.{u} indOne.{u} :=
  CartesianIntervalCorrespondence.correspondence constOneToZero.{u}

/-- The moving Cartesian fibration `M_cart ⟶ Δ¹`. -/
abbrev movingCartesianProj : movingCartesianCorr.{u}.total ⟶ Δ[1] :=
  movingCartesianCorr.{u}.projection

theorem isCartesianFibration_movingCartesianProj :
    IsCartesianFibration movingCartesianProj.{u} := by
  let : indZero.{u}.Quasicategory := isAccessible_indZero.quasicategory
  let : indOne.{u}.Quasicategory := isAccessible_indOne.quasicategory
  exact CartesianIntervalCorrespondence.isCartesianFibration_correspondence constOneToZero.{u}

/-- **Moving Cartesian instance of HTT Corollary 5.4.7.17**:
the section category `Map_{Δ¹}(Δ¹, M_cart)` of the non-constant Cartesian fibration with
fibers `Ind_{ℵ₀}(Δ⁰)` and `Ind_{ℵ₀}(Δ¹)` is unconditionally accessible, and functors into it
from any accessible ∞-category `Z` are accessible iff their evaluations at `0` and `1` are. -/
theorem movingCartesian_sections_accessible :
    AccessibleFunctorsDefinition.IsAccessible.{u} (sectionSpace movingCartesianProj.{u} (𝟙 Δ[1])) ∧
      ∀ {Z : SSet.{u + 1}}, AccessibleFunctorsDefinition.IsAccessible.{u} Z →
        ∀ f : Z ⟶ sectionSpace movingCartesianProj.{u} (𝟙 Δ[1]),
          AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} f ↔
            ∀ s : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
              AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
                (f ≫ sectionVertexEvaluation movingCartesianProj.{u} (𝟙 Δ[1]) s) := by
  have hp := isCartesianFibration_movingCartesianProj.{u}
  let : indZero.{u}.Quasicategory := isAccessible_indZero.quasicategory
  let : indOne.{u}.Quasicategory := isAccessible_indOne.quasicategory
  have hFibQ (i : Fin 2) : (correspondenceFiber movingCartesianProj.{u} i).Quasicategory := by
    have hpb : categoricalFibrations
        (pullback.snd movingCartesianProj.{u}
          (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) :=
      categoricalFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        hp.categoricalFibrations_of_arbitrary_base
    refine (quasicategory_iff_categoricalFibrations_terminal_from _).2 ?_
    rw [show terminal.from _ = pullback.snd _ _ ≫ terminal.from _ from Subsingleton.elim _ _]
    exact categoricalFibrations.comp_mem _ _ hpb
      ((quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance)
  let : (correspondenceFiber movingCartesianProj.{u} 0).Quasicategory := hFibQ 0
  let : (correspondenceFiber movingCartesianProj.{u} 1).Quasicategory := hFibQ 1
  have hFib0 : AccessibleFunctorsDefinition.IsAccessible.{u}
      (correspondenceFiber movingCartesianProj.{u} 0) :=
    isAccessible_indZero.of_categoricalEquivalences movingCartesianCorr.sourceEquivalence
  have hFib1 : AccessibleFunctorsDefinition.IsAccessible.{u}
      (correspondenceFiber movingCartesianProj.{u} 1) :=
    isAccessible_indOne.of_categoricalEquivalences movingCartesianCorr.targetEquivalence
  have hfib : ∀ s : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
      AccessibleFunctorsDefinition.IsAccessible.{u} (vertexSections movingCartesianProj.{u} s) := by
    intro s
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    let eIso : vertexSections movingCartesianProj.{u} (stdSimplex.obj₀Equiv.symm i) ≅
        correspondenceFiber movingCartesianProj.{u} i :=
      pointSectionSpaceIso movingCartesianProj.{u} _ ≪≫
        eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] ↦
          pullback movingCartesianProj.{u} g) (SSet.yonedaEquiv_symm_zero _))
    fin_cases i
    · exact accessibleCatSubcategoryUnconditional.obj_of_iso eIso.symm hFib0
    · exact accessibleCatSubcategoryUnconditional.obj_of_iso eIso.symm hFib1
  refine cartesianAccessibleSectionsStatement movingCartesianProj.{u} small_interval hp hfib ?_
  intro e F hF
  rcases stdSimplex_one_endomorphism_cases e with rfl | rfl | rfl
  · exact isAccessibleFunctor_of_constEdge_right hp 0 hFib0 hF
  · exact isAccessibleFunctor_of_constEdge_right hp 1 hFib1 hF
  · exact isAccessibleFunctor_of_idEdge_right movingCartesianCorr hp
      isAccessible_indZero isAccessible_indOne
      (CartesianIntervalCorrespondence.isAssociatedRight constOneToZero.{u})
      isAccessibleFunctor_constOneToZero hF

/-! ### Example 2: Moving coCartesian fibration `M_cocart ⟶ Δ¹` -/

/-- The moving coCartesian interval correspondence classifying
`constZeroToOne : Ind_{ℵ₀}(Δ⁰) ⟶ Ind_{ℵ₀}(Δ¹)`.
Its fiber over `0` is `Ind_{ℵ₀}(Δ⁰)` and its fiber over `1` is `Ind_{ℵ₀}(Δ¹)`. -/
def movingCocartesianCorr : IntervalCorrespondence indZero.{u} indOne.{u} :=
  cocartesianIntervalCorrespondence constZeroToOne.{u}

/-- The moving coCartesian fibration `M_cocart ⟶ Δ¹`. -/
abbrev movingCocartesianProj : movingCocartesianCorr.{u}.total ⟶ Δ[1] :=
  movingCocartesianCorr.{u}.projection

theorem isCocartesianFibration_movingCocartesianProj :
    IsCocartesianFibration movingCocartesianProj.{u} := by
  let : indZero.{u}.Quasicategory := isAccessible_indZero.quasicategory
  let : indOne.{u}.Quasicategory := isAccessible_indOne.quasicategory
  exact isCocartesianFibration_cocartesianIntervalCorrespondence constZeroToOne.{u}

/-- Pulling back a coCartesian `M.projection` along `𝟙 Δ¹` reflects accessibility of
left-associated functors. -/
private theorem isAccessibleFunctor_of_idEdge_left {C D : SSet.{u + 1}}
    (M : IntervalCorrespondence C D) (hp : IsCocartesianFibration M.projection)
    (hC : AccessibleFunctorsDefinition.IsAccessible.{u} C)
    (hD : AccessibleFunctorsDefinition.IsAccessible.{u} D)
    {f : C ⟶ D} (hf : M.IsAssociatedLeft f)
    (hfAcc : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} f)
    {F : correspondenceFiber (pullback.snd M.projection (𝟙 Δ[1])) 0 ⟶
      correspondenceFiber (pullback.snd M.projection (𝟙 Δ[1])) 1}
    (hF : (strictSectionIntervalCorrespondence
      (pullback.snd M.projection (𝟙 Δ[1]))).IsAssociatedLeft F) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F := by
  let p := M.projection
  let pid := pullback.snd p (𝟙 Δ[1])
  have hpid : IsCocartesianFibration pid :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback p (𝟙 Δ[1])) ((isCocartesianFibration_iff_shared p).1 hp))
  let Φ : M.total ≅ pullback p (𝟙 Δ[1]) :=
    (IsPullback.of_horiz_isIso (⟨Category.id_comp p |>.trans (Category.comp_id p).symm⟩ :
      CommSq (𝟙 M.total) p p (𝟙 Δ[1]))).isoPullback
  have hΦ_snd : Φ.hom ≫ pid = p := IsPullback.isoPullback_hom_snd _
  let fibIso (i : Fin 2) : correspondenceFiber p i ≅ correspondenceFiber pid i :=
    let pb : IsPullback (pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ Φ.hom)
        (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i)))
        pid (SSet.const (stdSimplex.obj₀Equiv.symm i)) :=
      (IsPullback.of_hasPullback p _).of_iso (Iso.refl _) Φ (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp [hΦ_snd]) (by simp)
    pb.isoPullback
  let : C.Quasicategory := hC.quasicategory
  let : D.Quasicategory := hD.quasicategory
  have hFibQ (i : Fin 2) : (correspondenceFiber p i).Quasicategory := by
    have hpb : categoricalFibrations
        (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) :=
      categoricalFibrations.of_isPullback (IsPullback.of_hasPullback p _)
        (IsCocartesianFibration.categoricalFibrations_of_arbitrary_base hp)
    refine (quasicategory_iff_categoricalFibrations_terminal_from _).2 ?_
    rw [show terminal.from _ = pullback.snd p _ ≫ terminal.from _ from Subsingleton.elim _ _]
    exact categoricalFibrations.comp_mem _ _ hpb
      ((quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance)
  let : (correspondenceFiber p 0).Quasicategory := hFibQ 0
  let : (correspondenceFiber p 1).Quasicategory := hFibQ 1
  have hFib0Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber p 0) :=
    hC.of_categoricalEquivalences M.sourceEquivalence
  have hFib1Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber p 1) :=
    hD.of_categoricalEquivalences M.targetEquivalence
  have hPid0Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber pid 0) :=
    accessibleCatSubcategoryUnconditional.obj_of_iso (fibIso 0) hFib0Acc
  have hPid1Acc : AccessibleFunctorsDefinition.IsAccessible.{u} (correspondenceFiber pid 1) :=
    accessibleCatSubcategoryUnconditional.obj_of_iso (fibIso 1) hFib1Acc
  let : (correspondenceFiber pid 0).Quasicategory := hPid0Acc.quasicategory
  let : (correspondenceFiber pid 1).Quasicategory := hPid1Acc.quasicategory
  -- Build a `strictSectionIntervalCorrespondence pid`-left-associated functor from `f`.
  obtain ⟨r₀, hr₀₁, hr₀₂⟩ := (categoricalEquivalences_iff_exists_inverse M.source).1 M.sourceEquivalence
  have hr₀Cat : categoricalEquivalences r₀ :=
    (categoricalEquivalences_iff_exists_inverse r₀).2 ⟨M.source, hr₀₂, hr₀₁⟩
  -- Transport `hf` along `Φ` directly via an `IntervalCorrespondence` over `pid`!
  let M' : IntervalCorrespondence C D :=
    { total := pullback p (𝟙 Δ[1])
      projection := pid
      source := M.source ≫ (fibIso 0).hom
      target := M.target ≫ (fibIso 1).hom
      sourceEquivalence := categoricalEquivalences.comp_mem _ _ M.sourceEquivalence
        (categoricalEquivalences.of_isIso _)
      targetEquivalence := categoricalEquivalences.comp_mem _ _ M.targetEquivalence
        (categoricalEquivalences.of_isIso _) }
  have hΦ_inv : Φ.inv ≫ p = pid := (Iso.inv_comp_eq Φ).2 hΦ_snd.symm
  have hM'_left : M'.IsAssociatedLeft f := by
    obtain ⟨Hf, hHf⟩ := hf
    let H' : M'.Cylinder M'.sourceInclusion (f ≫ M'.targetInclusion) :=
      { hom := Hf.hom ≫ Φ.hom
        over := by
          change (Hf.hom ≫ Φ.hom) ≫ pid = snd C Δ[1]
          rw [Category.assoc, hΦ_snd]
          exact Hf.over
        atSource := by
          rw [← Category.assoc, Hf.atSource]
          change M.source ≫ pullback.fst p _ ≫ Φ.hom = (M.source ≫ (fibIso 0).hom) ≫ pullback.fst pid _
          rw [Category.assoc]; congr 1
          exact (IsPullback.isoPullback_hom_fst _).symm
        atTarget := by
          rw [← Category.assoc, Hf.atTarget]
          change f ≫ M.target ≫ pullback.fst p _ ≫ Φ.hom =
            f ≫ (M.target ≫ (fibIso 1).hom) ≫ pullback.fst pid _
          rw [Category.assoc]; congr 2
          exact (IsPullback.isoPullback_hom_fst _).symm }
    refine ⟨H', fun x ↦ ?_⟩
    have hCoc := hHf x
    rw [isCocartesianEdge_iff_hasLift_firstOuterHorn] at hCoc ⊢
    intro n d c sq hinit
    have sq' : CommSq (d ≫ Φ.inv) (horn (0 + n + 2) 0).ι p c :=
      ⟨by rw [Category.assoc, hΦ_inv]; exact sq.w⟩
    have hinit' : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ (d ≫ Φ.inv) =
        IntervalCorrespondence.intervalEdge x ≫ Hf.hom := by
      rw [← Category.assoc, hinit]
      change (IntervalCorrespondence.intervalEdge x ≫ Hf.hom ≫ Φ.hom) ≫ Φ.inv = _
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨⟨l⟩⟩ := hCoc n sq' hinit'
    refine ⟨⟨{ l := l.l ≫ Φ.hom, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rw [← Category.assoc, l.fac_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · change (l.l ≫ Φ.hom) ≫ pid = c
      rw [Category.assoc, hΦ_snd, l.fac_right]
  -- Also build `M'.IsAssociatedLeft (M.source ≫ (fibIso 0).hom ≫ F ≫ (fibIso 1).inv ≫ r₁)`!
  obtain ⟨r₁, hr₁₁, hr₁₂⟩ := (categoricalEquivalences_iff_exists_inverse M.target).1 M.targetEquivalence
  have hr₁Cat : categoricalEquivalences r₁ :=
    (categoricalEquivalences_iff_exists_inverse r₁).2 ⟨M.target, hr₁₂, hr₁₁⟩
  -- Even simpler: compare `M.source ≫ (fibIso 0).hom ≫ F` with `f ≫ M.target ≫ (fibIso 1).hom`
  -- inside `M'' := IntervalCorrespondence C (correspondenceFiber pid 1)`!
  let M'' : IntervalCorrespondence C (correspondenceFiber pid 1) :=
    { total := pullback p (𝟙 Δ[1])
      projection := pid
      source := M.source ≫ (fibIso 0).hom
      target := 𝟙 _
      sourceEquivalence := categoricalEquivalences.comp_mem _ _ M.sourceEquivalence
        (categoricalEquivalences.of_isIso _)
      targetEquivalence := categoricalEquivalences.id_mem _ }
  have h1 : M''.IsAssociatedLeft (f ≫ M.target ≫ (fibIso 1).hom) := by
    obtain ⟨H', hH'⟩ := hM'_left
    refine ⟨⟨H'.hom, H'.over, H'.atSource, ?_⟩, hH'⟩
    simpa only [M', M'', IntervalCorrespondence.targetInclusion, Category.id_comp, Category.assoc]
      using H'.atTarget
  have h2 : M''.IsAssociatedLeft (M.source ≫ (fibIso 0).hom ≫ F) := by
    obtain ⟨HF, hHF⟩ := hF
    have hHF_over : HF.hom ≫ pid = snd (correspondenceFiber pid 0) Δ[1] := HF.over
    let H2 : M''.Cylinder M''.sourceInclusion ((M.source ≫ (fibIso 0).hom ≫ F) ≫ M''.targetInclusion) :=
      { hom := ((M.source ≫ (fibIso 0).hom) ▷ Δ[1]) ≫ HF.hom
        over := by
          change (((M.source ≫ (fibIso 0).hom) ▷ Δ[1]) ≫ HF.hom) ≫ pid = snd C Δ[1]
          rw [Category.assoc, hHF_over, whiskerRight_snd]
        atSource := by
          have hface : IntervalCorrespondence.intervalFace C 0 ≫
              ((M.source ≫ (fibIso 0).hom) ▷ Δ[1]) =
              (M.source ≫ (fibIso 0).hom) ≫
                IntervalCorrespondence.intervalFace (correspondenceFiber pid 0) 0 := by
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
          rw [← Category.assoc, hface, Category.assoc, HF.atSource]
          change (M.source ≫ (fibIso 0).hom) ≫ (𝟙 _ ≫ pullback.fst _ _) = _
          rw [Category.id_comp]
        atTarget := by
          have hface : IntervalCorrespondence.intervalFace C 1 ≫
              ((M.source ≫ (fibIso 0).hom) ▷ Δ[1]) =
              (M.source ≫ (fibIso 0).hom) ≫
                IntervalCorrespondence.intervalFace (correspondenceFiber pid 0) 1 := by
            apply CartesianMonoidalCategory.hom_ext <;>
              simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
          rw [← Category.assoc, hface, Category.assoc, HF.atTarget]
          change (M.source ≫ (fibIso 0).hom) ≫ F ≫ (𝟙 _ ≫ pullback.fst pid _) = _
          simp only [M'', IntervalCorrespondence.targetInclusion, Category.id_comp, Category.assoc] }
    refine ⟨H2, fun x ↦ ?_⟩
    have he : IntervalCorrespondence.intervalEdge x ≫ H2.hom =
        IntervalCorrespondence.intervalEdge ((M.source ≫ (fibIso 0).hom).app (op ⦋0⦌) x) ≫ HF.hom := by
      dsimp only [H2]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [he]
    exact hHF _
  have hHom : AreHomotopic (M.source ≫ (fibIso 0).hom ≫ F) (f ≫ M.target ≫ (fibIso 1).hom) :=
    ColimitPreservingSubcategoryCriteria.areHomotopic_of_isAssociatedLeft M'' hpid h2 h1
  have hHomF : AreHomotopic ((fibIso 0).inv ≫ r₀ ≫ f ≫ M.target ≫ (fibIso 1).hom) F := by
    have hL : AreHomotopic (r₀ ≫ M.source) (𝟙 _) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr₀₂
    have h1' := (hHom.symm.comp_left ((fibIso 0).inv ≫ r₀))
    have h2' := ((hL.comp_right ((fibIso 0).hom ≫ F)).comp_left (fibIso 0).inv)
    have h3 := h1'.trans (by simpa only [Category.assoc] using h2')
    simpa only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc] using h3
  have hComp : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
      ((fibIso 0).inv ≫ r₀ ≫ f ≫ M.target ≫ (fibIso 1).hom) :=
    ((((AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
          (categoricalEquivalences.of_isIso _) hPid0Acc).comp
        (AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
          hr₀Cat hFib0Acc)).comp hfAcc).comp
      (AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
        M.targetEquivalence hD)).comp
    (AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso _) hFib1Acc)
  exact hComp.of_areHomotopic hHomF

/-- **Moving coCartesian instance of HTT Corollary 5.4.7.17**:
the section category `Map_{Δ¹}(Δ¹, M_cocart)` of the non-constant coCartesian fibration with
fibers `Ind_{ℵ₀}(Δ⁰)` and `Ind_{ℵ₀}(Δ¹)` is unconditionally accessible, and functors into it
from any accessible ∞-category `Z` are accessible iff their evaluations at `0` and `1` are. -/
theorem movingCocartesian_sections_accessible :
    AccessibleFunctorsDefinition.IsAccessible.{u} (sectionSpace movingCocartesianProj.{u} (𝟙 Δ[1])) ∧
      ∀ {Z : SSet.{u + 1}}, AccessibleFunctorsDefinition.IsAccessible.{u} Z →
        ∀ f : Z ⟶ sectionSpace movingCocartesianProj.{u} (𝟙 Δ[1]),
          AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} f ↔
            ∀ s : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
              AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
                (f ≫ sectionVertexEvaluation movingCocartesianProj.{u} (𝟙 Δ[1]) s) := by
  have hp := isCocartesianFibration_movingCocartesianProj.{u}
  let : indZero.{u}.Quasicategory := isAccessible_indZero.quasicategory
  let : indOne.{u}.Quasicategory := isAccessible_indOne.quasicategory
  have hFibQ (i : Fin 2) : (correspondenceFiber movingCocartesianProj.{u} i).Quasicategory := by
    have hpb : categoricalFibrations
        (pullback.snd movingCocartesianProj.{u}
          (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) :=
      categoricalFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        (IsCocartesianFibration.categoricalFibrations_of_arbitrary_base hp)
    refine (quasicategory_iff_categoricalFibrations_terminal_from _).2 ?_
    rw [show terminal.from _ = pullback.snd _ _ ≫ terminal.from _ from Subsingleton.elim _ _]
    exact categoricalFibrations.comp_mem _ _ hpb
      ((quasicategory_iff_categoricalFibrations_terminal_from _).1 inferInstance)
  let : (correspondenceFiber movingCocartesianProj.{u} 0).Quasicategory := hFibQ 0
  let : (correspondenceFiber movingCocartesianProj.{u} 1).Quasicategory := hFibQ 1
  have hFib0 : AccessibleFunctorsDefinition.IsAccessible.{u}
      (correspondenceFiber movingCocartesianProj.{u} 0) :=
    isAccessible_indZero.of_categoricalEquivalences movingCocartesianCorr.sourceEquivalence
  have hFib1 : AccessibleFunctorsDefinition.IsAccessible.{u}
      (correspondenceFiber movingCocartesianProj.{u} 1) :=
    isAccessible_indOne.of_categoricalEquivalences movingCocartesianCorr.targetEquivalence
  have hfib : ∀ s : (Δ[1] : SSet.{u + 1}) _⦋0⦌,
      AccessibleFunctorsDefinition.IsAccessible.{u} (vertexSections movingCocartesianProj.{u} s) := by
    intro s
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    let eIso : vertexSections movingCocartesianProj.{u} (stdSimplex.obj₀Equiv.symm i) ≅
        correspondenceFiber movingCocartesianProj.{u} i :=
      pointSectionSpaceIso movingCocartesianProj.{u} _ ≪≫
        eqToIso (congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] ↦
          pullback movingCocartesianProj.{u} g) (SSet.yonedaEquiv_symm_zero _))
    fin_cases i
    · exact accessibleCatSubcategoryUnconditional.obj_of_iso eIso.symm hFib0
    · exact accessibleCatSubcategoryUnconditional.obj_of_iso eIso.symm hFib1
  refine accessibleSectionsStatement movingCocartesianProj.{u} small_interval hp hfib ?_
  intro e F hF
  rcases stdSimplex_one_endomorphism_cases e with rfl | rfl | rfl
  · exact isAccessibleFunctor_of_constEdge_left hp 0 hFib0 hF
  · exact isAccessibleFunctor_of_constEdge_left hp 1 hFib1 hF
  · exact isAccessibleFunctor_of_idEdge_left movingCocartesianCorr hp
      isAccessible_indZero isAccessible_indOne
      (cocartesianIntervalCorrespondence_isAssociatedLeft constZeroToOne.{u})
      isAccessibleFunctor_constZeroToOne hF

/-- Concrete accessibility of the section category of the moving Cartesian fibration. -/
example : AccessibleFunctorsDefinition.IsAccessible.{u}
    (sectionSpace movingCartesianProj.{u} (𝟙 Δ[1])) :=
  movingCartesian_sections_accessible.1

/-- Concrete accessibility of the section category of the moving coCartesian fibration. -/
example : AccessibleFunctorsDefinition.IsAccessible.{u}
    (sectionSpace movingCocartesianProj.{u} (𝟙 Δ[1])) :=
  movingCocartesian_sections_accessible.1

end

end HigherToposTheory.Examples.AccessibleSectionsUnconditional
