module

import all Examples.CompactSubobjectStability
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import HigherToposTheory.Chapter6.RelativelyCompactMonomorphisms
import Mathlib.Data.ENat.Lattice

/-!
# Relatively compact monomorphisms in nerves of frames

Two examples for HTT Remark 6.4.1.8. In the nerve of a partial order every morphism is a
monomorphism, and the nerve of a frame is a presentable `1`-category with universal colimits.

* Let `Y` be the nerve of the chain `0 < 1 < ⋯ < ω < ω + 1`. The object `ω + 1` is `ℵ₀`-compact
  and `ω` is not, so the monomorphism `ω ⟶ ω + 1` is not relatively `ℵ₀`-compact. The cardinal in
  the remark can therefore not always be `ℵ₀`. By the remark, the same monomorphism is relatively
  `κ`-compact for a larger `κ` (`omegaLeTop_isRelativelyKappaCompact_contrast`).
* The nerve of a frame `P` satisfies condition (5) of Theorem 6.4.1.5 for `n = 1` if and only if
  `P` has one element (`satisfiesTruncatedClassifierCriterion_one_nerve_iff`). Indeed `t ≤ Ω`
  classifies all inequalities only if each of them is an equality. In particular `Y` does not
  satisfy the condition, although it has universal colimits.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.RelativelyCompactMonomorphisms

open CompactSubobjectStability

noncomputable section

/-! ### Subobject classifiers in nerves of partial orders -/

/-- The endpoints of an edge, read off from the corresponding map `Δ[1] ⟶ X`. -/
private theorem app_vertex {X : SSet.{1}} {a b : X _⦋0⦌} (e : Edge a b) (i : Fin 2) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      if i = 0 then a else b := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
  fin_cases i
  · exact (congrArg (· ≫ _) stdSimplex.δ_one_eq_const.symm).trans e.δ_one_yonedaEquiv_symm
  · exact (congrArg (· ≫ _) stdSimplex.δ_zero_eq_const.symm).trans e.δ_zero_yonedaEquiv_symm

/-- An arrow of `nerve U` goes from a smaller to a larger element. -/
private theorem app_zero_le_app_one {U : Type 1} [PartialOrder U]
    (f : (Δ[1] : SSet.{1}) ⟶ nerve U) :
    nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≤
      nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  have h (i : Fin 2) := app_vertex (Edge.mk' (SSet.yonedaEquiv f)) i
  simp only [Edge.mk'_edge, Equiv.symm_apply_apply] at h
  rw [h 0, h 1]
  exact leOfHom ((SSet.yonedaEquiv f).map (homOfLE (Fin.zero_le 1)))

/-- The arrow of `nerve U` given by an inequality. -/
abbrev arrowOfLE {U : Type 1} [PartialOrder U] {a b : U} (h : a ≤ b) :
    (Δ[1] : SSet.{1}) ⟶ nerve U :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE h))

/-- The arrow of an inequality is a monomorphism. -/
theorem arrowOfLE_mem {U : Type 1} [PartialOrder U] {a b : U} (h : a ≤ b) :
    arrowOfLE h ∈ monomorphismArrows (nerve U) :=
  isMonomorphism_of_edge _

/-- If `t ≤ Ω` classifies the monomorphisms of `nerve U` and `a ≤ b`, then `b ≤ Ω` and `a` is the
greatest lower bound of `b` and `t`. -/
theorem isGLB_of_classifies {U : Type 1} [CompleteLattice U] {f : (Δ[1] : SSet.{1}) ⟶ nerve U}
    (hf : ClassifiesArrowClass (monomorphismArrows (nerve U)) f) {a b : U} (h : a ≤ b) :
    b ≤ nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∧
      IsGLB {b, nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))} a := by
  let S := monomorphismArrows (nerve U)
  obtain ⟨v, rfl, hfin⟩ := hf
  have hS := isPullbackStableArrowClass_monomorphismArrows (nerve U)
  have hX := isCartesianFibration_arrowTarget_iff_cospanLimits.1
    (isCartesianFibration_arrowEndpoint_nerve (U := U))
  have hO : (arrowClassPullbackSubcategory S : SSet.{1}).Quasicategory := by
    have : InnerFibration (arrowClassPullbackTarget S) :=
      IsRightFibration.innerFibration (isRightFibration_arrowClassPullbackTarget hS hX)
    exact quasicategory_of_innerFibration (arrowClassPullbackTarget S)
  -- The final object receives an edge from the arrow `a ≤ b`, and this edge is a pullback square.
  obtain ⟨ht⟩ := hfin.isTerminal_homotopyCategory
  let w := arrowClassPullbackVertex (arrowOfLE_mem h)
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (ht.from (HomotopyCategory.mk w))
  let F : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj (nerve U) :=
    SSet.yonedaEquiv.symm e.edge ≫ (arrowClassPullbackSubcategory S).ι ≫
      (arrowClassFullSubcategory S).ι
  have hF : IsPullbackSquare (uncurry F) := by
    rw [← isCartesianEdge_arrowTarget_iff_isPullbackSquare,
      isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    have hs := (mem_arrowClassPullbackSubcategory_iff hS hX e.edge.1).1 e.edge.2 (𝟙 _)
    rw [Category.id_comp] at hs
    exact hs
  have hGLB := (isPullbackSquare_nerve_iff (uncurry F)).1 hF
  have hF₀ : F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = w.1.1 :=
    congrArg (fun z ↦ z.1.1) (app_vertex e 0)
  have hF₁ : F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v.1.1 :=
    congrArg (fun z ↦ z.1.1) (app_vertex e 1)
  have hc (i j : Fin 2) : squareCorner (uncurry F) i j = nerveEquiv ((arrowVertexEquiv _
      (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) :=
    rfl
  have hw (i : Fin 2) : squareCorner (uncurry F) i 0 = if i = 0 then a else b := by
    rw [hc, hF₀, arrowVertexEquiv_arrowClassPullbackVertex]
    fin_cases i <;> rfl
  have hle : squareCorner (uncurry F) 1 0 ≤ squareCorner (uncurry F) 1 1 :=
    app_zero_le_app_one (F ≫ arrowEndpoint _ 1)
  rw [hw 1, hc, hF₁] at hle
  rw [hw 1, hw 0, hc, hF₁] at hGLB
  exact ⟨hle, hGLB⟩

/-- The nerve of a complete lattice has a subobject classifier if and only if the lattice has only
one element. -/
theorem exists_isSubobjectClassifier_nerve_iff (U : Type 1) [CompleteLattice U] :
    (∃ y : (nerve U) _⦋0⦌, IsSubobjectClassifier y) ↔ Subsingleton U := by
  constructor
  · rintro ⟨y, f, -, hf⟩
    -- `t ≤ Ω` is the identity of the greatest element, and then every inequality is an equality.
    set t := nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have ht : t = ⊤ := top_le_iff.1 ((isGLB_of_classifies hf (le_refl ⊤)).2.1 (Or.inr rfl))
    refine subsingleton_of_bot_eq_top ?_
    have h := (isGLB_of_classifies hf (bot_le (a := (⊤ : U)))).2
    change IsGLB {⊤, t} ⊥ at h
    rw [ht, Set.pair_eq_singleton] at h
    exact h.unique isGLB_singleton
  · intro hU
    refine ⟨ComposableArrows.mk₀ ⊤, arrowOfLE (le_refl ⊤),
      nerveEquiv.injective (Subsingleton.elim _ _), ?_⟩
    rw [classifiesArrowClass_iff (arrowOfLE_mem _)]
    apply SimplicialMap.isHFinal_of_isFinal
    intro n f _
    refine ⟨SSet.const (arrowClassPullbackVertex (arrowOfLE_mem (le_refl ⊤))), ?_⟩
    have hsub (T : SSet.{1}) : Subsingleton (T ⟶ nerve U) :=
      ⟨fun p q ↦ nerve_poset_hom_ext fun _ ↦ nerveEquiv.injective (Subsingleton.elim _ _)⟩
    apply (cancel_mono (arrowClassPullbackSubcategory _).ι).1
    apply (cancel_mono (arrowClassFullSubcategory _).ι).1
    exact uncurry_injective (Subsingleton.elim _ _)

private instance frameULift (P : Type) [Order.Frame P] : Order.Frame (ULift.{1} P) :=
  Equiv.ulift.frame

/-- For a frame `P`, the nerve of `P` satisfies condition (5) of HTT Theorem 6.4.1.5 at `n = 1`
if and only if `P` has only one element. -/
theorem satisfiesTruncatedClassifierCriterion_one_nerve_iff (P : Type) [Order.Frame P] :
    SatisfiesTruncatedClassifierCriterion 1 (nerve (ULift.{1} P)) ↔ Subsingleton P := by
  rw [satisfiesTruncatedClassifierCriterion_one_iff (isPresentable_nerve P),
    exists_isSubobjectClassifier_nerve_iff, Equiv.ulift.subsingleton_congr]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨hasSmallUniversalColimits_nerve _,
    ⟨_, 𝟙 _, isNCategory_one_nerve _, ?_⟩, h⟩⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (categoricalEquivalences.of_isIso _)

/-! ### A monomorphism that is not relatively `ℵ₀`-compact -/

/-- The chain `0 < 1 < ⋯ < ω < ω + 1`. -/
abbrev Chain : Type := WithTop ℕ∞

/-- The nerve of the chain. -/
abbrev Y : SSet.{1} := nerve (ULift.{1} Chain)

/-- The element `ω` of the chain. The element `ω + 1` is `⊤`. -/
abbrev omega : Chain := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- An element of the chain as an object of its nerve. -/
abbrev vertex (a : Chain) : Y _⦋0⦌ := ComposableArrows.mk₀ (ULift.up a)

/-- The object `ω + 1` is `ℵ₀`-compact. It is the value at `True` of the left adjoint
`Prop ⟶ Chain` of the map `c ↦ (c = ω + 1)`, which preserves suprema. -/
theorem isKappaCompactObject_top : IsKappaCompactObject.{1, 0, 0} ℵ₀ (vertex ⊤) := by
  classical
  let A : Type 1 := ULift.{1} Prop
  let l (p : A) : ULift.{1} Chain := if p.down then ⊤ else ⊥
  let r (c : ULift.{1} Chain) : A := ULift.up (c = ⊤)
  have gc : GaloisConnection l r := fun p c ↦ by
    change l p ≤ c ↔ (p.down → c = ⊤)
    by_cases hp : p.down <;> simp [l, hp]
  have hA : HasCardinalLT A ℵ₀ := hasCardinalLT_of_finite _ _ le_rfl
  have hr : IsSmallKappaContinuous.{1, 0, 0} (nerveMap gc.monotone_u.functor) ℵ₀ := by
    refine ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ (isPresentable_nerve Chain).1 p⟩,
      inferInstance, fun {K} _ _ c hc ↦ ?_⟩
    replace hc := (isColimitDiagram_nerve_iff _).1 hc
    apply (isColimitDiagram_nerve_iff _).2
    change IsLUB (Set.range (r ∘ posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
      (r (rightConeApex c))
    refine ⟨?_, fun q hq (h : rightConeApex c = ⊤) ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact gc.monotone_u (hc.1 ⟨k, rfl⟩)
    · -- A family with supremum `ω + 1` contains `ω + 1`.
      by_contra hne
      have hle : rightConeApex c ≤ ULift.up omega := hc.2 (by
        rintro _ ⟨k, rfl⟩
        have hk : (posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k).down ≠ ⊤ :=
          fun hk ↦ hne (hq ⟨k, rfl⟩ (congrArg ULift.up hk))
        obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hk
        change (posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k).down ≤ omega
        rw [← hz]
        exact WithTop.coe_le_coe.2 le_top)
      rw [h] at hle
      exact WithTop.coe_ne_top (top_le_iff.1 (show (⊤ : Chain) ≤ omega from hle))
  have h := (isQuasicategoryLeftAdjoint_nerveMap gc.adjunction).isKappaCompactObject_image hr
    (isKappaCompactObject_of_smallPoset.{1, 0, 0} hA
      (hasKappaFilteredColimits_nerve Cardinal.isRegular_aleph0 hA)
      (categoricalEquivalences.of_isIso (𝟙 _)) (ComposableArrows.mk₀ (ULift.up True)))
  convert h
  exact nerveEquiv.injective (ite_eq_left trivial).symm

/-- The object `ω` is not `ℵ₀`-compact: it is the filtered colimit of the natural numbers, and it
is not below any of them. -/
theorem not_isKappaCompactObject_omega : ¬ IsKappaCompactObject.{1, 0, 0} ℵ₀ (vertex omega) := by
  intro h
  let K : SSet.{1} := nerve (ULift.{1} ℕ)
  have hSmall : FunctorToTypes.Small.{0} K := small_nerve_liftedPoset ℕ
  have hK : IsKappaFiltered K ℵ₀ := by
    refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦ ?_
    have hfin : S.Finite := Set.finite_coe_iff.1 ((hasCardinalLT_aleph0_iff _).1 hS)
    exact hfin.bddAbove
  let d : ULift.{1} ℕ →o ULift.{1} Chain :=
    ⟨fun n ↦ ULift.up ((n.down : ℕ∞) : Chain), fun _ _ hn ↦
      WithTop.coe_le_coe.2 (Nat.cast_le.2 hn)⟩
  let p : K ⟶ Y := nerveMap d.monotone.functor
  let c : simplicialRightCone K ⟶ Y := (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) _).symm
    ⟨(p, SSet.const (vertex omega)), fun k _ ↦ WithTop.coe_le_coe.2 le_top⟩
  have hbase : simplicialRightConeDiagram.app K ≫ c = p := nervePosetJoinHomEquiv_symm_inl _
  have hpoint : simplicialRightConePoint.app K ≫ c = SSet.const (vertex omega) :=
    nervePosetJoinHomEquiv_symm_inr _
  have hc : IsColimitDiagram c := by
    rw [isColimitDiagram_nerve_iff]
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
      (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
    rw [hbase, hpoint]
    change IsLUB (Set.range fun k ↦ d (nerveEquiv k)) (ULift.up omega)
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact WithTop.coe_le_coe.2 le_top
    · have hb' (n : ℕ) : ((n : ℕ∞) : Chain) ≤ b.down := hb ⟨nerveEquiv.symm (ULift.up n), rfl⟩
      change omega ≤ b.down
      induction hbd : b.down using WithTop.recTopCoe with
      | top => exact le_top
      | coe z =>
        refine WithTop.coe_le_coe.2 (top_le_iff.2 (ENat.eq_top_iff_forall_ge.2 fun n ↦ ?_))
        exact WithTop.coe_le_coe.1 (hbd ▸ hb' n)
  obtain ⟨k, T, h₀, h₁⟩ := h.exists_triangle_along_filteredConeLeg hK c hc hpoint (Edge.id _)
  -- The first edge of the triangle shows that `ω` is at most some natural number.
  have hle := app_zero_le_app_one (stdSimplex.δ (2 : Fin 3) ≫ T)
  have hv₀ : (stdSimplex.δ (2 : Fin 3) ≫ T).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      vertex omega := by
    refine Eq.trans ?_ (app_vertex (Edge.id (vertex omega)) 0)
    rw [← h₁]
    exact congrArg (T.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective rfl)
  have hv₁ : (stdSimplex.δ (2 : Fin 3) ≫ T).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      p.app (op ⦋0⦌) k := by
    have h₂ : (stdSimplex.δ (2 : Fin 3) ≫ T).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (stdSimplex.δ (0 : Fin 3) ≫ T).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
      congrArg (T.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective rfl)
    have h₃ : stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg k =
        SSet.const k ≫ simplicialJoinInl K (Δ[0] : SSet.{1}) := by
      have h₄ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] :=
        (Iso.comp_inv_eq _).2 ((congrArg stdSimplex.map (by ext i; fin_cases i; rfl)).trans
          (simplicialJoinStdIso_inl 0 0).symm)
      rw [rightConeLeg, ← Category.assoc, h₄, simplicialJoinInl_naturality]
    rw [h₂, h₀, ← hbase]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_one_eq_const]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) h₃).trans (Category.assoc _ _ _))
  rw [hv₀, hv₁] at hle
  exact WithTop.top_ne_coe (top_le_iff.1 (WithTop.coe_le_coe.1 hle)).symm

/-- The monomorphism `ω ⟶ ω + 1`. -/
def omegaLeTop : (Δ[1] : SSet.{1}) ⟶ Y :=
  arrowOfLE (show ULift.up omega ≤ (ULift.up ⊤ : ULift.{1} Chain) from le_top (a := omega))

/-- The arrow `ω ⟶ ω + 1` is a monomorphism. -/
theorem omegaLeTop_mem : omegaLeTop ∈ monomorphismArrows Y := arrowOfLE_mem _

/-- The monomorphism `ω ⟶ ω + 1` is not relatively `ℵ₀`-compact. -/
theorem not_isRelativelyKappaCompact_omegaLeTop :
    ¬ IsRelativelyKappaCompact.{1, 0, 0} ℵ₀ omegaLeTop := fun h ↦ by
  let e : Edge (vertex omega) (vertex ⊤) :=
    Edge.mk (SSet.yonedaEquiv omegaLeTop) (nerveEquiv.injective rfl) (nerveEquiv.injective rfl)
  exact not_isKappaCompactObject_omega (IsRelativelyKappaCompact.isKappaCompactObject_source
    (f := e) ((SSet.yonedaEquiv.symm_apply_apply omegaLeTop).symm ▸ h) isKappaCompactObject_top)

/-- The monomorphism `ω ⟶ ω + 1` is not relatively `ℵ₀`-compact, but it is relatively
`κ`-compact, like every other monomorphism of `Y`, for some regular `κ > ℵ₀`. -/
theorem omegaLeTop_isRelativelyKappaCompact_contrast :
    ¬ IsRelativelyKappaCompact.{1, 0, 0} ℵ₀ omegaLeTop ∧
      ∃ κ : Cardinal.{0}, κ.IsRegular ∧ ℵ₀ < κ ∧
        (∀ f ∈ monomorphismArrows Y, IsRelativelyKappaCompact.{1, 0, 0} κ f) ∧
        IsRelativelyKappaCompact.{1, 0, 0} κ omegaLeTop := by
  obtain ⟨κ, hκ, hlt, h⟩ := exists_regularCardinal_gt_monomorphism_isRelativelyKappaCompact
    (isPresentable_nerve Chain) (hasSmallUniversalColimits_nerve _) ℵ₀
  exact ⟨not_isRelativelyKappaCompact_omegaLeTop, κ, hκ, hlt, h, h _ omegaLeTop_mem⟩

/-- The nerve of the chain does not satisfy condition (5) of HTT Theorem 6.4.1.5 at `n = 1`. -/
example : ¬ SatisfiesTruncatedClassifierCriterion 1 Y := fun h ↦
  WithTop.coe_ne_top (((satisfiesTruncatedClassifierCriterion_one_nerve_iff Chain).1 h).elim
    omega ⊤)

/-- The nerve of the one-element frame does. -/
example : SatisfiesTruncatedClassifierCriterion 1 (nerve (ULift.{1} PUnit.{1})) :=
  (satisfiesTruncatedClassifierCriterion_one_nerve_iff PUnit).2 inferInstance

end

end HigherToposTheory.Examples.RelativelyCompactMonomorphisms
