module

public import HigherToposTheory.Chapter6.SemitoposSlices
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter6.ZeroToposClassification
import Mathlib.Order.CompleteLattice.Basic

/-!
# Examples and negative control for semitopoi and slicing (HTT 6.2.3.1, 6.2.3.3)

1. **Positive non-trivial witness (`X = nerve (ULift.{1, 0} (Set (Fin 2)))`)**:
   - The four-element Boolean locale `{∅, {0}, {1}, {0, 1}}` yields a genuinely non-trivial
     semitopos `IsSemitopos.{0, 1} X` (presentable, universal `0`-small colimits, every Čech
     nerve's underlying groupoid is effective).
   - Applying HTT Remark 6.2.3.3 (`IsSemitopos.simplicialOvercategory`) to the non-initial,
     non-terminal object `vZero = {0}` yields a non-trivial proper slice
     `IsSemitopos.{0, 1} (simplicialOvercategory (SSet.const vZero))` having two distinct objects
     (`∅ → {0}` and `{0} → {0}`) while excluding `{1}` and `{0, 1}`.
2. **Negative control (`Y = nerve (ULift.{1, 0} DiamondLattice)`)**:
   - The 5-element non-distributive diamond lattice `M₃ = {⊥, a, b, c, ⊤}` satisfies Clause (1)
     (`IsPresentableQuasicategory.{0, 1} Y`) and Clause (3) (every Čech nerve has an effective
     underlying groupoid), yet fails Clause (2) (`¬ HasSmallUniversalColimits.{1, 0} Y`), so
     `¬ IsSemitopos.{0, 1} Y`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint)
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.SemitoposSlices

noncomputable section

/-! ### Reusable helpers for nerves of finite complete lattices in `SSet.{1}` -/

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

private theorem isCartesianFibration_arrowEndpoint_nerve_completeLattice (P : Type 1)
    [CompleteLattice P] :
    IsCartesianFibration (arrowEndpoint (nerve P) 1) := by
  refine isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦ ?_
  let u : P := sInf (Set.range (posetNerveEval p))
  let q : (Δ[0] : SSet.{1}) ⟶ nerve P := SSet.const (nerveEquiv.symm u)
  let c := (nervePosetJoinHomEquiv Δ[0] _ P).symm ⟨(q, p), fun _ k ↦ sInf_le ⟨k, rfl⟩⟩
  have hcR : simplicialJoinInr (Δ[0] : SSet.{1}) _ ≫ c = p := nervePosetJoinHomEquiv_symm_inr _
  have hcL : simplicialJoinInl (Δ[0] : SSet.{1}) _ ≫ c = q := nervePosetJoinHomEquiv_symm_inl _
  have hcLim : IsLimitDiagram c := by
    rw [isLimitDiagram_nerve_iff, hcR]
    have hApex : leftConeApex c = u := by
      dsimp only [leftConeApex]
      change nerveEquiv ((simplicialJoinInl (Δ[0] : SSet.{1}) _ ≫ c).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = u
      rw [hcL]; rfl
    rw [hApex]
    exact isGLB_sInf _
  exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hcR⟩,
    by rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]⟩

private theorem small_nerve_liftedPoset (P : Type 0) [PartialOrder P] :
    FunctorToTypes.Small.{0} (nerve (ULift.{1} P)) := by
  intro d
  obtain ⟨⟨n⟩⟩ := d
  refine small_of_injective (β := Fin (n + 1) → P)
    (f := fun x i ↦ (x.obj i).down) fun x y h ↦ ?_
  exact ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (fun _ _ ↦ Subsingleton.elim _ _)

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

/-- Every simplicial object in the nerve of a partial order is constant, because in `Δ` every
nonempty finite ordinal `[n]` admits morphisms in both directions `[0] ⟶ [n]` and `[n] ⟶ [0]`. -/
private theorem simplicialObjectIn_nerve_eq_const {P : Type 1} [PartialOrder P]
    (U : SimplicialObjectIn (nerve P)) :
    U = SSet.const (U.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌)))) := by
  let v₀ : ((simplexCategoryNerve.{1}).op) _⦋0⦌ :=
    SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))
  apply nerve_poset_hom_ext
  intro k
  apply nerveEquiv.injective
  let m : SimplexCategory := AsSmall.down.obj ((SSet.opObjEquiv k).obj 0)
  have hk : k = SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj m)) := by
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  let e₁ : ((simplexCategoryNerve.{1}).op) _⦋1⦌ :=
    SSet.opObjEquiv.symm (ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.const ⦋0⦌ m 0)))
  let e₂ : ((simplexCategoryNerve.{1}).op) _⦋1⦌ :=
    SSet.opObjEquiv.symm (ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.const m ⦋0⦌ 0)))
  have hLe₁ : posetNerveEval U (((simplexCategoryNerve.{1}).op).δ 1 e₁) ≤
      posetNerveEval U (((simplexCategoryNerve.{1}).op).δ 0 e₁) :=
    (nervePosetHomEquiv _ P U).2 e₁
  have hLe₂ : posetNerveEval U (((simplexCategoryNerve.{1}).op).δ 1 e₂) ≤
      posetNerveEval U (((simplexCategoryNerve.{1}).op).δ 0 e₂) :=
    (nervePosetHomEquiv _ P U).2 e₂
  have he₁_src : ((simplexCategoryNerve.{1}).op).δ 1 e₁ = k := by
    rw [hk]
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  have he₁_tgt : ((simplexCategoryNerve.{1}).op).δ 0 e₁ = v₀ := by
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  have he₂_src : ((simplexCategoryNerve.{1}).op).δ 1 e₂ = v₀ := by
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  have he₂_tgt : ((simplexCategoryNerve.{1}).op).δ 0 e₂ = k := by
    rw [hk]
    apply SSet.opObjEquiv.injective
    exact ComposableArrows.ext₀ rfl
  rw [he₁_src, he₁_tgt] at hLe₁
  rw [he₂_src, he₂_tgt] at hLe₂
  exact le_antisymm hLe₁ hLe₂

/-- In the nerve of any partial order, every Čech nerve has an effective underlying groupoid. -/
private theorem effectiveCechNerves_nerve_partialOrder {P : Type 1} [PartialOrder P]
    {a b : (nerve P) _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn (nerve P))
    (_ : IsCechNerveOf V f) :
    IsEffectiveGroupoid V.forget := by
  rw [simplicialObjectIn_nerve_eq_const V.forget]
  exact isEffectiveGroupoid_const _

/-! ### Part 1: Positive non-trivial witness — 4-element Boolean locale and its slice over `{0}` -/

/-- The four-element Boolean locale `Set (Fin 2)` lifted to `Type 1`. -/
public abbrev BoolLocale : Type 1 := ULift.{1, 0} (Set (Fin 2))

private instance : CompleteDistribLattice BoolLocale :=
  Equiv.ulift.completeDistribLattice

/-- The nerve of the four-element Boolean locale `{∅, {0}, {1}, {0, 1}}`. -/
public abbrev X : SSet.{1} := nerve BoolLocale

public abbrev vEmpty : X _⦋0⦌ := ComposableArrows.mk₀ (ULift.up (∅ : Set (Fin 2)))
public abbrev vZero : X _⦋0⦌ := ComposableArrows.mk₀ (ULift.up ({0} : Set (Fin 2)))
private abbrev vOne : X _⦋0⦌ := ComposableArrows.mk₀ (ULift.up ({1} : Set (Fin 2)))
public abbrev vUniv : X _⦋0⦌ := ComposableArrows.mk₀ (ULift.up (Set.univ : Set (Fin 2)))

/-- Small colimits in `X` are universal (`HasSmallUniversalColimits.{1, 0} X`). -/
public theorem hasSmallUniversalColimits_X : HasSmallUniversalColimits.{1, 0} X := by
  have hp : IsCartesianFibration (arrowEndpoint X 1) :=
    isCartesianFibration_arrowEndpoint_nerve_completeLattice BoolLocale
  have hCol : ∀ (K : SSet.{1}) [FunctorToTypes.Small.{0} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c := fun K _ d ↦ by
    obtain ⟨q, hqbase, hqcol⟩ := admitsSmallColimits_nerve_completeLattice BoolLocale d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hqbase⟩,
      by rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩
  refine ((hasSmallUniversalColimits_tfae hp hCol).out 1 5).2 fun K _ α hα hCol1 ↦ ?_
  let α' : simplicialJoin K (Δ[0] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj X := α
  rw [isColimitDiagram_nerve_iff] at hCol1 ⊢
  let u : BoolLocale := rightConeApex (α' ≫ arrowEndpoint X 0)
  have hMeet (k : K _⦋0⦌) :
      posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 0) k =
        posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 1) k ⊓ u := by
    let leg : (Δ[1] : SSet.{1}) ⟶ simplicialJoin K (Δ[0] : SSet.{1}) := rightConeLeg k
    have hCart : IsCartesianEdge (arrowEndpoint X 1) (leg ≫ α') :=
      (isCartesianTransformation_iff_cartesianEdges α).1 hα leg
    have hPb : IsPullbackSquare (uncurry (leg ≫ α')) :=
      (isCartesianEdge_arrowTarget_iff_isPullbackSquare (leg ≫ α')).1 hCart
    have hGLB := (isPullbackSquare_nerve_iff (uncurry (leg ≫ α'))).1 hPb
    have hLeg0 : stdSimplex.δ (1 : Fin 2) ≫ leg =
        SSet.const k ≫ simplicialJoinInl K (Δ[0] : SSet.{1}) := by
      dsimp only [leg, rightConeLeg]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        have hδ : stdSimplex.δ (1 : Fin 2) =
            stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
          congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        exact hδ.trans (simplicialJoinStdIso_inl 0 0).symm
      rw [h1, simplicialJoinInl_naturality]
    have hLeg1 : stdSimplex.δ (0 : Fin 2) ≫ leg = simplicialJoinInr K (Δ[0] : SSet.{1}) := by
      dsimp only [leg, rightConeLeg]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        have hδ : stdSimplex.δ (0 : Fin 2) =
            stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
          congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        exact hδ.trans (simplicialJoinStdIso_inr 0 0).symm
      rw [h1, simplicialJoinInr_naturality, Category.id_comp]
    have hCorner (i j : Fin 2) :
        squareCorner (uncurry (leg ≫ α')) i j =
          nerveEquiv (((leg ≫ α') ≫ arrowEndpoint X i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) :=
      rfl
    have hc00 : squareCorner (uncurry (leg ≫ α')) 0 0 =
        posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 0) k := by
      rw [hCorner 0 0]
      dsimp only [posetNerveEval]
      congr 1
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
        SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_one_eq_const,
        ← Category.assoc, ← Category.assoc, hLeg0, Category.assoc, Category.assoc]
    have hc10 : squareCorner (uncurry (leg ≫ α')) 1 0 =
        posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 1) k := by
      rw [hCorner 1 0]
      dsimp only [posetNerveEval]
      congr 1
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
        SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_one_eq_const,
        ← Category.assoc, ← Category.assoc, hLeg0, Category.assoc, Category.assoc]
    have hc01 : squareCorner (uncurry (leg ≫ α')) 0 1 = u := by
      rw [hCorner 0 1]
      dsimp only [u, rightConeApex]
      congr 1
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
        ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
        ← stdSimplex.δ_zero_eq_const]
      have hId : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ Δ[0]) = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hId, Category.id_comp, ← Category.assoc, ← Category.assoc, hLeg1, Category.assoc]
    rw [hc00, hc10, hc01] at hGLB
    exact hGLB.unique isGLB_pair
  have huLe : u ≤ rightConeApex (α' ≫ arrowEndpoint X 1) := by
    let eApex := arrowVertexEdge ((simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ α').app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))
    have hSrc : eApex.edge.obj 0 = u := congrArg nerveEquiv eApex.src_eq
    have hTgt : eApex.edge.obj 1 = rightConeApex (α' ≫ arrowEndpoint X 1) :=
      congrArg nerveEquiv eApex.tgt_eq
    rw [← hSrc, ← hTgt]
    exact leOfHom (eApex.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  let S : Set BoolLocale :=
    Set.range (posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 1))
  have hCol1' : IsLUB S (rightConeApex (α' ≫ arrowEndpoint X 1)) := hCol1
  have hRng : Set.range (posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ α' ≫ arrowEndpoint X 0)) =
      (· ⊓ u) '' S := by
    ext w
    simp only [S, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, (hMeet k).symm⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, hMeet k⟩
  change IsLUB (Set.range (posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫
    α' ≫ arrowEndpoint X 0))) u
  rw [hRng]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, _, rfl⟩; exact inf_le_right
  · intro b hb i hi
    have hi1 : i ∈ (rightConeApex (α' ≫ arrowEndpoint X 1)).down := huLe hi
    by_contra hNotB
    have hSubCompl : ∀ a ∈ S, a ≤ ULift.up ({i}ᶜ : Set (Fin 2)) := fun a ha j hj ↦ by
      intro hEq
      subst hEq
      exact hNotB (hb ⟨a, ha, rfl⟩ ⟨hj, hi⟩)
    exact (hCol1'.2 hSubCompl hi1) rfl

/-- The four-element Boolean locale nerve `X` is a semitopos (HTT Definition 6.2.3.1). -/
public theorem isSemitopos_boolLocale : IsSemitopos.{0, 1} X where
  isPresentable := isPresentable_nerve_finiteCompleteLattice (Set (Fin 2))
  hasSmallUniversalColimits := hasSmallUniversalColimits_X
  effectiveCechNerves := effectiveCechNerves_nerve_partialOrder

/-- **Non-trivial slice witness for HTT Remark 6.2.3.3.**
The slice `X_{/{0}}` over the non-initial, non-terminal object `{0}` of `X` is a semitopos,
and has two distinct objects (`∅ → {0}` and `{0} → {0}`). -/
public theorem isSemitopos_boolLocale_slice :
    IsSemitopos.{0, 1} (simplicialOvercategory (SSet.const vZero : (Δ[0] : SSet.{1}) ⟶ X)) ∧
    vEmpty ≠ vZero ∧ vZero ≠ vUniv ∧
    ∃ (a b : (simplicialOvercategory (SSet.const vZero : (Δ[0] : SSet.{1}) ⟶ X)) _⦋0⦌),
      a ≠ b := by
  refine ⟨isSemitopos_boolLocale.simplicialOvercategory vZero, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun z ↦ (nerveEquiv z).down) h
    exact Set.singleton_ne_empty (0 : Fin 2) this.symm
  · intro h
    have := congrArg (fun z ↦ (1 : Fin 2) ∈ (nerveEquiv z).down) h
    simp [vZero, vUniv, nerveEquiv] at this
  · let eEmpty : SSet.Edge vEmpty vZero :=
      ⟨ComposableArrows.mk₁ (homOfLE (Set.empty_subset {0})),
        ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩
    let eId : SSet.Edge vZero vZero := SSet.Edge.id vZero
    refine ⟨overcategoryVertex eEmpty, overcategoryVertex eId, fun h ↦ ?_⟩
    have hEdge := congrArg (fun z ↦ (overVertexEdgeStruct vZero z).edge) h
    rw [overVertexEdgeStruct_overcategoryVertex eEmpty,
      overVertexEdgeStruct_overcategoryVertex eId] at hEdge
    have hSrc := congrArg (fun a ↦ (nerveEquiv (X.δ 1 a)).down) hEdge
    rw [eEmpty.src_eq, eId.src_eq] at hSrc
    exact Set.singleton_ne_empty (0 : Fin 2) hSrc.symm

/-! ### Part 2: Negative control — the 5-element non-distributive diamond lattice `M₃` -/

/-- The 5-element non-distributive diamond lattice `M₃ = {⊥, a, b, c, ⊤}`. -/
private inductive DiamondLattice : Type 0 where
  | bot | a | b | c | top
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
    · rcases hyz with h | rfl | rfl <;> [cases h; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inl rfl)]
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
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, DiamondLattice.le]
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
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, DiamondLattice.le]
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
    · intro x hx; cases x <;> split_ifs <;> simp_all [LE.le, DiamondLattice.le]
    · intro z hz
      split_ifs with h1 h2 h3 h4 h5
      · exact hz h1
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · have := hz ha; have := hz hb; cases z <;> simp_all [LE.le, DiamondLattice.le]
        · have := hz ha; have := hz hc; cases z <;> simp_all [LE.le, DiamondLattice.le]
        · have := hz hb; have := hz hc; cases z <;> simp_all [LE.le, DiamondLattice.le]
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
    · intro x hx; cases x <;> split_ifs <;> simp_all [LE.le, DiamondLattice.le]
    · intro z hz
      split_ifs with h1 h2 h3 h4 h5
      · exact hz h1
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · have := hz ha; have := hz hb; cases z <;> simp_all [LE.le, DiamondLattice.le]
        · have := hz ha; have := hz hc; cases z <;> simp_all [LE.le, DiamondLattice.le]
        · have := hz hb; have := hz hc; cases z <;> simp_all [LE.le, DiamondLattice.le]
      · exact hz h3
      · exact hz h4
      · exact hz h5
      · exact Or.inr (Or.inl rfl)

/-- **Negative control for HTT Definition 6.2.3.1.**
The non-distributive diamond lattice `M₃` gives a presentable ∞-category `Y` in which every Čech
nerve has an effective underlying groupoid, yet colimits are not universal (`c ∧ (a ∨ b) = c ≠ ⊥ =
(c ∧ a) ∨ (c ∧ b)`), so `Y` is NOT a semitopos. -/
public theorem not_isSemitopos_diamondLattice :
    ∃ (Y : SSet.{1}),
      IsPresentableQuasicategory.{0, 1} Y ∧
      (∀ {a b : Y _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn Y),
        IsCechNerveOf V f → IsEffectiveGroupoid V.forget) ∧
      ¬ HasSmallUniversalColimits.{1, 0} Y ∧
      ¬ IsSemitopos.{0, 1} Y := by
  let Y : SSet.{1} := nerve (ULift.{1} DiamondLattice)
  refine ⟨Y, ?_⟩
  have hPres : IsPresentableQuasicategory.{0, 1} Y :=
    isPresentable_nerve_finiteCompleteLattice DiamondLattice
  have hEff : ∀ {a b : Y _⦋0⦌} (f : SSet.Edge a b) (V : AugmentedSimplicialObjectIn Y),
      IsCechNerveOf V f → IsEffectiveGroupoid V.forget :=
    effectiveCechNerves_nerve_partialOrder
  have hNotUniv : ¬ HasSmallUniversalColimits.{1, 0} Y := by
    intro hUniv
    let K : SSet.{1} := nerve (Discrete (ULift.{1} Bool))
    have : FunctorToTypes.Small.{0} K := fun _ ↦ by
      apply small_of_injective (f := fun x : K.obj _ ↦ fun i ↦ (x.obj i).as.down)
      intro x y h
      exact ComposableArrows.ext (fun i ↦ Discrete.ext (ULift.ext (congrFun h i)))
        (fun _ _ ↦ Subsingleton.elim _ _)
    have hp : IsCartesianFibration (arrowEndpoint Y 1) :=
      isCartesianFibration_arrowEndpoint_nerve_completeLattice (ULift.{1} DiamondLattice)
    have hColim : ∀ (J : SSet.{1}) [FunctorToTypes.Small.{0} J] (d : J ⟶ Y),
        ∃ c, IsInfinityColimit d c := fun J _ d ↦ by
      obtain ⟨q, hqBase, hqCol⟩ := hPres.2 d
      refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hqBase⟩, ?_⟩
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hqCol
    have hCrit5 := ((hasSmallUniversalColimits_tfae hp hColim).out 1 5).1 hUniv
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
            have := hMap0 eM; rwa [SSet.yonedaEquiv.apply_symm_apply] at this
          have he1 : ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K).δ (0 : Fin 2) e =
              eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
            have := hMap1 eM; rwa [SSet.yonedaEquiv.apply_symm_apply] at this
          have hf0 : stdSimplex.obj₀Equiv ((eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1) =
              (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 0 :=
            (congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 0) (hMap0 e₁)).symm
          have hf1 : stdSimplex.obj₀Equiv ((eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).1) =
              (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 1 :=
            (congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 0) (hMap1 e₁)).symm
          rw [he0, he1]; dsimp only [Hval]; rw [hf0, hf1]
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
      rw [Equiv.apply_symm_apply]; dsimp only [Hval]; rw [Equiv.apply_symm_apply]
    let α : simplicialRightCone K ⟶ (ihom Δ[1]).obj Y := curry H
    have hαEval (i : Fin 2) (w : (simplicialRightCone K) _⦋0⦌) :
        posetNerveEval (α ≫ arrowEndpoint Y i) w =
          if i = 0 then posetNerveEval qTop w ⊓ cElem else posetNerveEval qTop w := by
      have hEv : α ≫ arrowEndpoint Y i =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ H := by
        have h1 : α ≫ leftCylinderEndpoint i ((ihom (Δ[1] : SSet.{1})).obj Y) =
            lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ ((Δ[1] : SSet.{1}) ◁ α) := by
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
      rw [hEv]; exact hHeval i w
    have hα1 : α ≫ arrowEndpoint Y 1 = qTop := by
      apply nerve_poset_hom_ext; intro w; apply nerveEquiv.injective; exact hαEval 1 w
    have hCartα : IsCartesianTransformation α := by
      intro e
      rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
      change IsPullbackSquare (uncurry (e ≫ α))
      rw [isPullbackSquare_nerve_iff]
      have hUnc : uncurry (e ≫ α) = (𝟙 (Δ[1] : SSet.{1}) ⊗ₘ e) ≫ H := by
        rw [uncurry_eq, ← uncurry_curry H, uncurry_eq, ← Category.assoc]; congr 1
      have hCorner (i j : Fin 2) :
          squareCorner (uncurry (e ≫ α)) i j =
            if i = 0 then posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) ⊓ cElem
            else posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
        rw [hUnc]; exact hHeval i (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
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
          rcases z with ⟨z⟩; cases z <;> simp_all [LE.le, DiamondLattice.le]
      exact hα1.symm ▸ hColTop
    have hBotCol : IsColimitDiagram (α ≫ arrowEndpoint Y 0) := hCrit5 K α hCartα hTopCol
    rw [isColimitDiagram_nerve_iff] at hBotCol
    have hBotBase (k : K _⦋0⦌) :
        posetNerveEval (simplicialRightConeDiagram.app K ≫ (α ≫ arrowEndpoint Y 0)) k =
          ULift.up DiamondLattice.bot := by
      change posetNerveEval (α ≫ arrowEndpoint Y 0)
        ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) = _
      rw [hαEval 0]; dsimp only [↓reduceIte]
      have hq : posetNerveEval qTop ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) =
          posetNerveEval dTop k := by
        change posetNerveEval (simplicialRightConeDiagram.app K ≫ qTop) k = _; rw [hBaseTop]
      rw [hq]; apply ULift.ext
      change (if (k.obj 0).as.down then DiamondLattice.b else DiamondLattice.a) ⊓
        DiamondLattice.c = DiamondLattice.bot
      cases (k.obj 0).as.down
      · change DiamondLattice.a ⊓ DiamondLattice.c = DiamondLattice.bot; rfl
      · change DiamondLattice.b ⊓ DiamondLattice.c = DiamondLattice.bot; rfl
    have hBotApex : rightConeApex (α ≫ arrowEndpoint Y 0) = ULift.up DiamondLattice.c := by
      change posetNerveEval (α ≫ arrowEndpoint Y 0)
        ((simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [hαEval 0]; dsimp only [↓reduceIte]
      have hq : posetNerveEval qTop
          ((simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          ULift.up DiamondLattice.top := by
        change posetNerveEval (simplicialRightConePoint.app K ≫ qTop) (stdSimplex.obj₀Equiv.symm 0) = _
        rw [hPtTop]; rfl
      rw [hq]; apply ULift.ext
      change DiamondLattice.top ⊓ DiamondLattice.c = DiamondLattice.c; rfl
    rw [hBotApex] at hBotCol
    have hLeBot : ULift.up DiamondLattice.c ≤ ULift.up DiamondLattice.bot :=
      hBotCol.2 (by rintro _ ⟨k, rfl⟩; exact le_of_eq (hBotBase k))
    rcases hLeBot with h | h | h <;> cases h
  exact ⟨hPres, hEff, hNotUniv, fun h ↦ hNotUniv h.hasSmallUniversalColimits⟩

end

end HigherToposTheory.Examples.SemitoposSlices
