import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter5.CompactObjectsInProducts
import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Examples and boundary witnesses for HTT Lemma 5.4.7.2

Positive and negative witnesses for `HigherToposTheory.AccessibleProducts`:

1. **Empty product (`PEmpty`)**: the empty product of accessible ∞-categories is accessible,
   and every functor out of an accessible ∞-category into it is accessible.
2. **Finite product in `SSet.{0}`**: binary product of `nerve PUnit` and `nerve Bool` in the
   small ambient universe (`isAccessibleQuasicategory_pi_small`).
3. **Countably infinite product with strictly growing factors**:
   `∏_{n : ℕ} nerve (ULift (Fin (n + 1)))` is accessible (both via `ULift ℕ` and literal `ℕ`),
   each projection is accessible (`isAccessibleFunctor_piProjection`), and a non-constant
   diagonal-like functor `nerve (ULift Bool) ⟶ ∏_{n : ℕ} nerve (ULift (Fin (n + 1)))` with
   distinct vertex images is accessible (`isAccessibleFunctor_pi_iff`).
4. **Negative witness (non-accessible factor breaks product accessibility)**:
   `nerve (Discrete (Type 0))` is not accessible, and its binary product with the accessible
   quasicategory `nerve (ULift PUnit)` is not accessible.
5. **Negative / boundary witness (non-accessible domain breaks empty-product converse)**:
   on `UnboundedPoset := Σ κ : Cardinal.{0}, κ.ord.ToType`, `nerve UnboundedPoset` admits no
   small `κ`-filtered colimits for any `κ : Cardinal.{0}`. For the map into the empty product,
   all (vacuously many) projection composites are accessible, yet the functor itself is not
   accessible.
6. **Negative witness (one non-`ℵ₀`-continuous component breaks `ℵ₀`-continuity)**:
   on `D = nerve (ULift (WithTop ℕ))`, the product functor into
   `nerve (ULift PUnit) × nerve (ULift Bool)` whose first coordinate is constant (`ℵ₀`-continuous)
   and second coordinate sends `↑n ↦ false`, `⊤ ↦ true` (not `ℵ₀`-continuous) fails
   `IsSmallKappaContinuous _ Cardinal.aleph0`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.AccessibleProducts
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.AccessibleProducts

noncomputable section

/-! ### Helper: Accessibility of nerves of small posets -/

private theorem isAccessible_nerve_smallPoset (P : Type 0) [PartialOrder P] :
    IsAccessibleQuasicategory.{0, 1} (nerve (ULift.{1, 0} P)) := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} (nerve (ULift.{1, 0} P)) :=
    ⟨nerve (ULift.{1, 0} P), small_nerve_liftedPoset P, inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1, 0} P)) :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  let κ : Cardinal.{0} := Order.succ (max Cardinal.aleph0 (Cardinal.mk P))
  have hκ : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hCard : HasCardinalLT P κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
  exact ⟨hLoc, ⟨κ, isKappaAccessibleQuasicategory_of_smallPoset hκ hCard
    (SSet.categoricalEquivalences.id_mem _)⟩⟩

private theorem isAccessible_nerve_smallPoset_zero (P : Type 0) [PartialOrder P] :
    IsAccessibleQuasicategory.{0, 0} (nerve P) := by
  let L := SSet.uliftFunctor.{1, 0}
  let e : nerve (ULift.{1, 0} P) ≅ L.obj (nerve P) :=
    NatIso.ofComponents (fun ⟨d⟩ ↦ d.rec fun n ↦ Equiv.toIso
      { toFun c := ULift.up (ComposableArrows.mkOfObjOfMapSucc (fun i ↦ (c.obj i).down)
          (fun i ↦
            let h : c.obj i.castSucc ≤ c.obj i.succ :=
              leOfHom (c.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)
            homOfLE (show (c.obj i.castSucc).down ≤ (c.obj i.succ).down from h)))
        invFun c := ComposableArrows.mkOfObjOfMapSucc (fun i ↦ ULift.up (c.down.obj i))
          (fun i ↦
            let h : c.down.obj i.castSucc ≤ c.down.obj i.succ :=
              leOfHom (c.down.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)
            homOfLE (show ULift.up.{1, 0} (c.down.obj i.castSucc) ≤
              ULift.up.{1, 0} (c.down.obj i.succ) from h))
        left_inv c := ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
        right_inv c := ULift.ext (ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)) })
      (by
        rintro ⟨d₁⟩ ⟨d₂⟩ f
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext; intro c
        exact ULift.ext (ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)))
  let : (L.obj (nerve P)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff (nerve P)).2 inferInstance
  have hLift : IsAccessibleQuasicategory.{0, 1} (L.obj (nerve P)) :=
    (isAccessible_nerve_smallPoset P).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.hom)
  exact (IsAccessibleQuasicategory.ulift_iff.{0, 0} (nerve P)).1 hLift

/-! ### Positive Example 1: Empty product -/

/-- The empty product in `SSet.{1}` is accessible, and every functor from an accessible
∞-category into it is accessible. -/
example (D : SSet.{1}) (hD : IsAccessibleQuasicategory.{0, 1} D)
    (F : D ⟶ ∏ᶜ (fun _ : PEmpty.{2} ↦ nerve (ULift.{1, 0} PUnit.{1}))) :
    IsAccessibleQuasicategory.{0, 1}
        (∏ᶜ (fun _ : PEmpty.{2} ↦ nerve (ULift.{1, 0} PUnit.{1}))) ∧
      IsAccessibleFunctor.{0, 1} F := by
  have hAcc : ∀ i : PEmpty.{2}, IsAccessibleQuasicategory.{0, 1} (nerve (ULift.{1, 0} PUnit.{1})) :=
    fun i ↦ PEmpty.elim i
  have hMain := accessibleProducts_lemma hAcc
  exact ⟨hMain.1, (hMain.2 hD F).2 fun i ↦ PEmpty.elim i⟩

/-! ### Positive Example 2: Binary product in `SSet.{0}` -/

private def binarySmall : Bool → SSet.{0} := fun b ↦
  match b with
  | false => nerve PUnit.{1}
  | true => nerve Bool

/-- A binary product of small accessible poset nerves is accessible in `SSet.{0}`. -/
example : IsAccessibleQuasicategory.{0, 0} (∏ᶜ binarySmall) := by
  refine isAccessibleQuasicategory_pi_small fun b ↦ ?_
  cases b
  · exact isAccessible_nerve_smallPoset_zero PUnit.{1}
  · exact isAccessible_nerve_smallPoset_zero Bool

/-! ### Positive Example 3: Countably infinite product with growing finite chains -/

private def growingChains : ULift.{1, 0} ℕ → SSet.{1} :=
  fun n ↦ nerve (ULift.{1, 0} (Fin (n.down + 1)))

private def growingChainsSmallIdx : ℕ → SSet.{1} :=
  fun n ↦ nerve (ULift.{1, 0} (Fin (n + 1)))

private def endpointFun (n : ℕ) : ULift.{1, 0} Bool → ULift.{1, 0} (Fin (n + 1)) :=
  fun b ↦ ULift.up (if b.down then Fin.last n else 0)

private theorem endpointFun_monotone (n : ℕ) : Monotone (endpointFun n) := by
  intro a b h
  change (if a.down then Fin.last n else 0) ≤ (if b.down then Fin.last n else 0)
  have h' : a.down ≤ b.down := h
  cases ha : a.down <;> cases hb : b.down
  · simp
  · simp
  · rw [ha, hb] at h'; exact absurd h' (by decide)
  · simp

private def boolToChains : nerve (ULift.{1, 0} Bool) ⟶ ∏ᶜ growingChains :=
  Pi.lift fun n ↦ nerveMap (endpointFun_monotone n.down).functor

private theorem isSmallKappaContinuous_nerveMap_bool {P : Type 0} [PartialOrder P]
    {f : ULift.{1, 0} Bool → ULift.{1, 0} P} (hf : Monotone f) :
    IsSmallKappaContinuous.{1, 0, 0} (nerveMap hf.functor) Cardinal.aleph0.{0} := by
  have hBoolCard : HasCardinalLT (ULift.{1, 0} Bool) Cardinal.aleph0.{0} :=
    hasCardinalLT_of_finite _ _ le_rfl
  have hBoolAcc := isKappaAccessibleQuasicategory_of_smallPoset (P := Bool)
    Cardinal.isRegular_aleph0 (hasCardinalLT_of_finite _ _ le_rfl)
    (SSet.categoricalEquivalences.id_mem _)
  exact ⟨hBoolAcc.1, inferInstance, fun hK c hc ↦
    isColimitDiagram_comp_of_smallPoset hK hBoolCard (SSet.categoricalEquivalences.id_mem _) c hc _⟩

/-- Countably infinite product of growing finite chains: accessible (both on `ULift ℕ` and `ℕ`),
with accessible projections and a genuinely non-constant accessible functor from `nerve Bool`. -/
example :
    IsAccessibleQuasicategory.{0, 1} (∏ᶜ growingChains) ∧
    IsAccessibleQuasicategory.{0, 1} (∏ᶜ growingChainsSmallIdx) ∧
    (∀ n, IsAccessibleFunctor.{0, 1} (Pi.π growingChains n)) ∧
    IsAccessibleFunctor.{0, 1} boolToChains ∧
    boolToChains.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up false)) ≠
      boolToChains.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up true)) := by
  have hAcc : ∀ n, IsAccessibleQuasicategory.{0, 1} (growingChains n) :=
    fun n ↦ isAccessible_nerve_smallPoset (Fin (n.down + 1))
  have hAccSmall : ∀ n, IsAccessibleQuasicategory.{0, 1} (growingChainsSmallIdx n) :=
    fun n ↦ isAccessible_nerve_smallPoset (Fin (n + 1))
  have hQ : ∀ n, (growingChains n).Quasicategory := fun n ↦ inferInstanceAs (nerve _).Quasicategory
  refine ⟨isAccessibleQuasicategory_pi hAcc,
    isAccessibleQuasicategory_pi_of_smallIndex growingChainsSmallIdx hAccSmall,
    fun n ↦ isAccessibleFunctor_piProjection hAcc n, ?_, ?_⟩
  · refine (isAccessibleFunctor_pi_iff (isAccessible_nerve_smallPoset Bool) hQ boolToChains).2
      fun n ↦ ?_
    have hEq : boolToChains ≫ Pi.π growingChains n = nerveMap (endpointFun_monotone n.down).functor :=
      Pi.lift_comp_π _ n
    rw [hEq]
    exact ⟨Cardinal.aleph0.{0}, isSmallKappaContinuous_nerveMap_bool (endpointFun_monotone n.down)⟩
  · intro hEq
    have h1 := congrArg (fun v ↦ (Pi.π growingChains (ULift.up 1)).app (op ⦋0⦌) v) hEq
    have hEval (b : Bool) :
        (Pi.π growingChains (ULift.up 1)).app (op ⦋0⦌)
          (boolToChains.app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up b))) =
        ComposableArrows.mk₀ (endpointFun 1 (ULift.up b)) := by
      change (boolToChains ≫ Pi.π growingChains (ULift.up 1)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (ULift.up b)) = _
      rw [show boolToChains ≫ Pi.π growingChains (ULift.up 1) =
        nerveMap (endpointFun_monotone 1).functor from Pi.lift_comp_π _ _]
      rfl
    rw [hEval false, hEval true] at h1
    have h2 : (0 : Fin 2) = Fin.last 1 :=
      congrArg (fun x : ComposableArrows (ULift.{1, 0} (Fin 2)) 0 ↦ (x.obj 0).down) h1
    exact absurd h2 (by decide)

/-! ### Negative Example 1: Non-accessible factor breaks product accessibility -/

private def largeDiscrete : SSet.{1} := nerve (Discrete (Type 0))

private def binaryWithBad : ULift.{1, 0} Bool → SSet.{1} := fun b ↦
  match b with
  | ⟨true⟩ => nerve (ULift.{1, 0} PUnit.{1})
  | ⟨false⟩ => largeDiscrete

set_option backward.isDefEq.respectTransparency false in
/-- Helper: extract the `0` → `1` edge of a right cone leg into the nerve of a category. -/
private theorem coneLeg_hom {C : Type 1} [SmallCategory C] {K : SSet.{1}}
    (c : simplicialRightCone K ⟶ nerve C) (k : K _⦋0⦌) :
    Nonempty (((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k).obj 0 ⟶
      (c.app (op ⦋0⦌) (simplicialRightConeVertex K)).obj 0) := by
  let pt : (Δ[0] : SSet.{1}) ⟶ K := SSet.const k
  let leg : (Δ[1] : SSet.{1}) ⟶ nerve C :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map pt ≫ c
  let arr : ComposableArrows C 1 := SSet.yonedaEquiv leg
  have hSrc : arr.obj 0 = ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k).obj 0 := by
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso 0 0).inv = simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
      apply (Iso.comp_inv_eq _).2; rw [simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    have h2 : stdSimplex.δ (1 : Fin 2) ≫ leg =
        pt ≫ (simplicialRightConeDiagram.app K ≫ c) := by
      rw [stdSimplex.δ_one_eq_const]
      dsimp only [leg]
      rw [← Category.assoc, ← Category.assoc, h1]
      have hnat := (simplicialRightConeDiagram.naturality pt).symm
      change (simplicialRightConeDiagram.app (Δ[0] : SSet.{1}) ≫
        simplicialRightConeFunctor.map pt) ≫ c = _
      rw [hnat, Category.assoc]
      rfl
    have h3 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ leg) =
        SSet.yonedaEquiv (pt ≫ (simplicialRightConeDiagram.app K ≫ c)) :=
      congrArg SSet.yonedaEquiv h2
    have hL : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ leg) = (nerve C).δ 1 arr :=
      stdSimplex.yonedaEquiv_δ_comp leg 1
    have hR : SSet.yonedaEquiv (pt ≫ (simplicialRightConeDiagram.app K ≫ c)) =
        (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k := by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rfl
    exact congrArg (fun a : ComposableArrows C 0 ↦ a.obj 0) (hL.symm.trans (h3.trans hR))
  have hTgt : arr.obj 1 = (c.app (op ⦋0⦌) (simplicialRightConeVertex K)).obj 0 := by
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso 0 0).inv = simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] := by
      apply (Iso.comp_inv_eq _).2; rw [simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ leg = simplicialRightConePoint.app K ≫ c := by
      rw [stdSimplex.δ_zero_eq_const]
      dsimp only [leg]
      rw [← Category.assoc, ← Category.assoc, h1]
      have hp : simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] ≫
          simplicialRightConeFunctor.map pt = simplicialRightConePoint.app K :=
        (simplicialJoinInr_naturality pt (𝟙 (Δ[0] : SSet.{1}))).trans (Category.id_comp _)
      rw [hp]
    have h3 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ leg) =
        SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) :=
      congrArg SSet.yonedaEquiv h2
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h3
    exact congrArg (fun a : ComposableArrows C 0 ↦ a.obj 0) h3
  rw [← hSrc, ← hTgt]
  exact ⟨arr.map' 0 1 (Nat.zero_le 1)⟩

/-- A product with a non-accessible factor (`nerve (Discrete (Type 0))`) is not accessible. -/
theorem not_isAccessible_binaryWithBad :
    ¬ IsAccessibleQuasicategory.{0, 1} (∏ᶜ binaryWithBad) := by
  rintro ⟨_, κ, hCol, B, _, hBs, f, _, _, hGen⟩
  let mkPt (X : Type 0) : (∏ᶜ binaryWithBad) _⦋0⦌ :=
    SSet.yonedaEquiv (Pi.lift fun b : ULift.{1, 0} Bool ↦
      match b with
      | ⟨true⟩ => SSet.const (ComposableArrows.mk₀ (ULift.up PUnit.unit))
      | ⟨false⟩ => SSet.const (ComposableArrows.mk₀ (Discrete.mk X)))
  have hCoord (X : Type 0) :
      ((Pi.π binaryWithBad (ULift.up false)).app (op ⦋0⦌) (mkPt X)).obj 0 = Discrete.mk X := by
    have h1 : (Pi.π binaryWithBad (ULift.up false)).app (op ⦋0⦌) (mkPt X) =
        ComposableArrows.mk₀ (Discrete.mk X) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp]
      change (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)) ≫ _ = _
      rw [Equiv.symm_apply_apply, Pi.lift_comp_π]
      rfl
    rw [h1]
    rfl
  let projB (b : B _⦋0⦌) : Type 0 :=
    (((Pi.π binaryWithBad (ULift.up false)).app (op ⦋0⦌) (f.app (op ⦋0⦌) b)).obj 0).as
  have hSurj : Function.Surjective projB := by
    intro X
    obtain ⟨K, _, hKf, d, c, hcd, _, ⟨eIso⟩⟩ := hGen (mkPt X)
    have hNonempty : Nonempty (K _⦋0⦌) := by
      let emptyN : SSet.{1} := nerve (Discrete PEmpty.{2})
      have hEmpty : HasCardinalLT emptyN.N κ := by
        have : IsEmpty emptyN.N := ⟨fun s ↦ PEmpty.elim (s.simplex.obj 0).as⟩
        exact hasCardinalLT_of_finite _ _ hKf.2.1.aleph0_le
      let toK : emptyN ⟶ K :=
        { app := fun _ ↦ TypeCat.ofHom fun x ↦ PEmpty.elim (x.obj 0).as
          naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ PEmpty.elim (x.obj 0).as }
      obtain ⟨g, _⟩ := hKf.2.2 hEmpty toK
      exact ⟨g.app (op ⦋0⦌) (simplicialRightConeVertex emptyN)⟩
    obtain ⟨k⟩ := hNonempty
    let π := Pi.π binaryWithBad (ULift.up false)
    obtain ⟨hLeg⟩ := coneLeg_hom (c ≫ π) k
    have hEq1 : (((simplicialRightConeDiagram.app K ≫ c ≫ π).app (op ⦋0⦌) k).obj 0) =
        ((c ≫ π).app (op ⦋0⦌) (simplicialRightConeVertex K)).obj 0 := by
      rcases hLeg with ⟨hEq⟩
      exact Discrete.ext hEq
    have hBaseEq : simplicialRightConeDiagram.app K ≫ c ≫ π = d ≫ f ≫ π := by
      rw [← Category.assoc, hcd, Category.assoc]
    rw [hBaseEq] at hEq1
    have hHomDiscrete : ∀ {a b : largeDiscrete.HomotopyCategory}, (a ⟶ b) →
        (HomotopyCategory.objEquiv a).obj 0 = (HomotopyCategory.objEquiv b).obj 0 := by
      intro a b m
      induction m using SSet.HomotopyCategory.hom_rec with
      | homMk e =>
        rcases e.edge.map' 0 1 (Nat.zero_le 1) with ⟨h1⟩
        exact (congrArg (fun v : ComposableArrows (Discrete (Type 0)) 0 ↦ v.obj 0) e.src_eq).symm.trans
          ((Discrete.ext h1).trans
            (congrArg (fun v : ComposableArrows (Discrete (Type 0)) 0 ↦ v.obj 0) e.tgt_eq))
      | comp _ _ h1 h2 => exact h1.trans h2
    have hEq2 : (π.app (op ⦋0⦌) (c.app (op ⦋0⦌) (simplicialRightConeVertex K))).obj 0 =
        (π.app (op ⦋0⦌) (mkPt X)).obj 0 :=
      hHomDiscrete ((SSet.mapHomotopyCategory π).map eIso.hom)
    refine ⟨d.app (op ⦋0⦌) k, ?_⟩
    have hAll : ((d ≫ f ≫ π).app (op ⦋0⦌) k).obj 0 = Discrete.mk X :=
      hEq1.trans (hEq2.trans (hCoord X))
    exact congrArg Discrete.as hAll
  let : Small.{0} (B _⦋0⦌) := hBs (op ⦋0⦌)
  exact not_small_type.{0, 0} (small_of_surjective hSurj)

/-! ### Negative / Boundary Example 2: Non-accessible domain breaks empty-product converse -/

/-- Disjoint union of `κ.ord.ToType` over all `κ : Cardinal.{0}`, ordered within each summand. -/
private structure UnboundedPoset : Type 1 where
  rank : Cardinal.{0}
  val : rank.ord.ToType

private instance : PartialOrder UnboundedPoset where
  le a b := ∃ h : a.rank = b.rank, h ▸ a.val ≤ b.val
  le_refl a := ⟨rfl, le_rfl⟩
  le_trans a b c := by
    cases a; cases b; cases c
    rintro ⟨h1, h2⟩ ⟨h3, h4⟩
    dsimp at h1 h3; subst h1 h3
    exact ⟨rfl, le_trans h2 h4⟩
  le_antisymm a b := by
    cases a; cases b
    rintro ⟨h1, h2⟩ ⟨_, h3⟩
    dsimp at h1; subst h1
    congr; exact le_antisymm h2 h3

/-- `nerve UnboundedPoset` admits no `0`-small `κ`-filtered colimits for any `κ : Cardinal.{0}`,
so the map to the empty product fails `IsAccessibleFunctor` even though all (vacuously many)
projection composites are accessible. -/
theorem not_isAccessibleFunctor_emptyProduct_of_unboundedDomain :
    let F : nerve UnboundedPoset ⟶ ∏ᶜ (fun _ : PEmpty.{2} ↦ (Δ[0] : SSet.{1})) :=
      Pi.lift fun i ↦ PEmpty.elim i
    (∀ i : PEmpty.{2}, IsAccessibleFunctor.{0, 1} (F ≫ Pi.π _ i)) ∧
      ¬ IsAccessibleFunctor.{0, 1} F := by
  intro F
  refine ⟨fun i ↦ PEmpty.elim i, ?_⟩
  rintro ⟨κ, hCont⟩
  have hκ : κ.IsRegular := hCont.domain.isRegular
  let : Fact κ.IsRegular := ⟨hκ⟩
  let J := ULift.{1, 0} κ.ord.ToType
  have hSmallJ : FunctorToTypes.Small.{0} (nerve J) := small_nerve_liftedPoset κ.ord.ToType
  have hFiltJ : IsKappaFiltered (nerve J) κ := by
    refine (isKappaFiltered_nerve_iff hκ).2 fun U hU ↦ ?_
    have hU' : HasCardinalLT (ULift.down '' U) κ :=
      hU.of_surjective (fun u ↦ ⟨u.1.down, u.1, u.2, rfl⟩)
        (by rintro ⟨y, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩)
    let b : κ.ord.ToType := IsCardinalFiltered.max (Subtype.val : (ULift.down '' U) → κ.ord.ToType) hU'
    refine ⟨ULift.up b, fun a ha ↦ ?_⟩
    change a.down ≤ b
    exact leOfHom (IsCardinalFiltered.toMax (Subtype.val : (ULift.down '' U) → κ.ord.ToType) hU'
      ⟨a.down, a, ha, rfl⟩)
  let incl : J → UnboundedPoset := fun x ↦ ⟨κ, x.down⟩
  have hMono : Monotone incl := fun _ _ h ↦ ⟨rfl, h⟩
  obtain ⟨c, hcBase, _⟩ := hCont.domain.exists_colimit hFiltJ (nerveMap hMono.functor)
  have hBound (x : κ.ord.ToType) :
      incl (ULift.up x) ≤ (c.app (op ⦋0⦌) (simplicialRightConeVertex (nerve J))).obj 0 := by
    let k : (nerve J) _⦋0⦌ := ComposableArrows.mk₀ (ULift.up x)
    obtain ⟨hLeg⟩ := coneLeg_hom c k
    rw [hcBase] at hLeg
    exact leOfHom hLeg
  have hNonempty : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType hκ.ne_zero
  obtain ⟨x₀⟩ := hNonempty
  rcases hApex : (c.app (op ⦋0⦌) (simplicialRightConeVertex (nerve J))).obj 0 with ⟨r, y⟩
  have hB0 := hBound x₀
  rw [hApex] at hB0
  obtain ⟨hRank, _⟩ := hB0
  dsimp [incl] at hRank
  subst hRank
  let : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  obtain ⟨y', hy'⟩ := exists_gt y
  have hBy' := hBound y'
  rw [hApex] at hBy'
  obtain ⟨_, hle⟩ := hBy'
  exact not_lt_of_ge hle hy'

/-! ### Negative Example 3: One non-`ℵ₀`-continuous component breaks product `ℵ₀`-continuity -/

private def withTopToBool : ULift.{1, 0} (WithTop ℕ) → ULift.{1, 0} Bool := fun x ↦
  match x with
  | ⟨none⟩ => ULift.up true
  | ⟨some _⟩ => ULift.up false

private theorem withTopToBool_monotone : Monotone withTopToBool := by
  rintro ⟨a⟩ ⟨b⟩ h
  have h' : a ≤ b := h
  cases a <;> cases b
  · exact le_rfl
  · exact absurd h' (by simp)
  · change false ≤ true; decide
  · exact le_rfl

private def binaryTargets : ULift.{1, 0} Bool → SSet.{1} := fun b ↦
  match b with
  | ⟨true⟩ => nerve (ULift.{1, 0} PUnit.{1})
  | ⟨false⟩ => nerve (ULift.{1, 0} Bool)

private def withTopToBinary : nerve (ULift.{1, 0} (WithTop ℕ)) ⟶ ∏ᶜ binaryTargets :=
  Pi.lift fun b ↦
    match b with
    | ⟨true⟩ => SSet.const (ComposableArrows.mk₀ (ULift.up PUnit.unit))
    | ⟨false⟩ => nerveMap withTopToBool_monotone.functor

set_option backward.isDefEq.respectTransparency false in
/-- On `D = nerve (ULift (WithTop ℕ))`, the `false`-coordinate map `↑n ↦ false, ⊤ ↦ true`
fails `ℵ₀`-continuity on the `ℵ₀`-filtered chain `ℕ ↪ WithTop ℕ`, so neither the `false`
component nor the assembled product functor is `ℵ₀`-continuous. -/
theorem not_isSmallKappaContinuous_aleph0_withTopToBinary :
    ¬ IsSmallKappaContinuous.{1, 0, 0}
        (withTopToBinary ≫ Pi.π binaryTargets (ULift.up false)) Cardinal.aleph0.{0} ∧
      ¬ IsSmallKappaContinuous.{1, 0, 0} withTopToBinary Cardinal.aleph0.{0} := by
  let natIncl : ULift.{1, 0} ℕ → ULift.{1, 0} (WithTop ℕ) := fun n ↦ ULift.up (n.down : WithTop ℕ)
  have hNatMono : Monotone natIncl := fun _ _ h ↦ WithTop.coe_le_coe.mpr h
  let cNat : Cocone hNatMono.functor :=
    { pt := ULift.up (⊤ : WithTop ℕ)
      ι := { app := fun _ ↦ homOfLE le_top, naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } }
  have hcNatCol : IsColimit cNat :=
    { desc := fun s ↦ homOfLE (by
        change (⊤ : WithTop ℕ) ≤ s.pt.down
        cases hs : s.pt.down with
        | top => exact le_rfl
        | coe m =>
          have hle : hNatMono.functor.obj (ULift.up (m + 1)) ≤ s.pt :=
            leOfHom (s.ι.app (ULift.up (m + 1)))
          change ((m + 1 : ℕ) : WithTop ℕ) ≤ s.pt.down at hle
          rw [hs] at hle
          exact absurd (WithTop.coe_le_coe.mp hle) (Nat.not_succ_le_self m))
      fac := fun _ _ ↦ Subsingleton.elim _ _
      uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }
  have hNatSmall : FunctorToTypes.Small.{0} (nerve (ULift.{1, 0} ℕ)) := small_nerve_liftedPoset ℕ
  have hNatFilt : IsKappaFiltered (nerve (ULift.{1, 0} ℕ)) Cardinal.aleph0.{0} := by
    refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun U hU ↦ ?_
    have hFin : U.Finite := (hasCardinalLT_aleph0_iff U).1 hU
    obtain ⟨m, hm⟩ := hFin.bddAbove
    exact ⟨m, hm⟩
  have hcDiag : IsColimitDiagram (nerveCoconeDiagram cNat) :=
    (isColimitDiagram_nerveCoconeDiagram_iff cNat).2 ⟨hcNatCol⟩
  have hBadFalse :
      ¬ IsSmallKappaContinuous.{1, 0, 0}
        (nerveMap withTopToBool_monotone.functor) Cardinal.aleph0.{0} := by
    intro hCont
    have hPres : IsColimitDiagram
        (nerveCoconeDiagram cNat ≫ nerveMap withTopToBool_monotone.functor) :=
      hCont.preserves_colimit hNatFilt (nerveCoconeDiagram cNat) hcDiag
    have hEq : nerveCoconeDiagram cNat ≫ nerveMap withTopToBool_monotone.functor =
        nerveCoconeDiagram (withTopToBool_monotone.functor.mapCocone cNat) := by
      let e := OrdinaryRightCone.nerveIso (ULift.{1, 0} ℕ)
      apply (cancel_epi e.hom).1
      -- Two maps into the nerve of a poset are equal iff they agree on 0-simplices.
      have hV (v : (nerve (OrdinaryRightCone (ULift.{1, 0} ℕ))) _⦋0⦌) :
          (e.hom ≫ nerveCoconeDiagram cNat ≫ nerveMap withTopToBool_monotone.functor).app (op ⦋0⦌) v =
            (e.hom ≫ nerveCoconeDiagram (withTopToBool_monotone.functor.mapCocone cNat)).app (op ⦋0⦌) v := by
        let x : OrdinaryRightCone (ULift.{1, 0} ℕ) := v.obj 0
        have hv : v = ComposableArrows.mk₀ x :=
          ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun i hi ↦ by change i < 0 at hi; omega)
        rw [hv]
        cases x with
        | left n =>
          have hBase : nerveMap (OrdinaryRightCone.incl (ULift.{1, 0} ℕ)) ≫ e.hom =
              simplicialRightConeDiagram.app (nerve (ULift.{1, 0} ℕ)) :=
            OrdinaryRightCone.nerveIso_hom_base (ULift.{1, 0} ℕ)
          have h1m : nerveMap (OrdinaryRightCone.incl (ULift.{1, 0} ℕ)) ≫
              (e.hom ≫ nerveCoconeDiagram cNat) = nerveMap hNatMono.functor := by
            rw [← Category.assoc, hBase]
            exact nerveCoconeDiagram_inl cNat
          have h2m : nerveMap (OrdinaryRightCone.incl (ULift.{1, 0} ℕ)) ≫
              (e.hom ≫ nerveCoconeDiagram (withTopToBool_monotone.functor.mapCocone cNat)) =
              nerveMap (hNatMono.functor ⋙ withTopToBool_monotone.functor) := by
            rw [← Category.assoc, hBase]
            exact nerveCoconeDiagram_inl (withTopToBool_monotone.functor.mapCocone cNat)
          have h1 := ConcreteCategory.congr_hom (congr_app h1m (op ⦋0⦌)) (ComposableArrows.mk₀ n)
          have h2 := ConcreteCategory.congr_hom (congr_app h2m (op ⦋0⦌)) (ComposableArrows.mk₀ n)
          change (nerveMap withTopToBool_monotone.functor).app (op ⦋0⦌)
            ((nerveMap (OrdinaryRightCone.incl (ULift.{1, 0} ℕ)) ≫ e.hom ≫
              nerveCoconeDiagram cNat).app (op ⦋0⦌) (ComposableArrows.mk₀ n)) =
            (nerveMap (OrdinaryRightCone.incl (ULift.{1, 0} ℕ)) ≫ e.hom ≫
              nerveCoconeDiagram (withTopToBool_monotone.functor.mapCocone cNat)).app (op ⦋0⦌)
              (ComposableArrows.mk₀ n)
          rw [h1, h2]
          rfl
        | right u =>
          rcases u with ⟨u⟩
          fin_cases u
          let apexPt : (Δ[0] : SSet.{1}) ⟶ nerve (OrdinaryRightCone (ULift.{1, 0} ℕ)) :=
            SSet.const (ComposableArrows.mk₀ (OrdinaryRightCone.apex (ULift.{1, 0} ℕ)))
          have hPt : apexPt ≫ e.hom = simplicialRightConePoint.app (nerve (ULift.{1, 0} ℕ)) :=
            OrdinaryRightCone.nerveIso_hom_apex (ULift.{1, 0} ℕ)
          have h1m : apexPt ≫ (e.hom ≫ nerveCoconeDiagram cNat) =
              SSet.yonedaEquiv.symm (nerveEquiv.symm cNat.pt) := by
            rw [← Category.assoc, hPt]
            exact nerveCoconeDiagram_inr cNat
          have h2m : apexPt ≫
              (e.hom ≫ nerveCoconeDiagram (withTopToBool_monotone.functor.mapCocone cNat)) =
              SSet.yonedaEquiv.symm (nerveEquiv.symm (withTopToBool_monotone.functor.mapCocone cNat).pt) := by
            rw [← Category.assoc, hPt]
            exact nerveCoconeDiagram_inr (withTopToBool_monotone.functor.mapCocone cNat)
          have h1 := ConcreteCategory.congr_hom (congr_app h1m (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
          have h2 := ConcreteCategory.congr_hom (congr_app h2m (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
          change (nerveMap withTopToBool_monotone.functor).app (op ⦋0⦌)
            ((apexPt ≫ e.hom ≫ nerveCoconeDiagram cNat).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
            (apexPt ≫ e.hom ≫
              nerveCoconeDiagram (withTopToBool_monotone.functor.mapCocone cNat)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
          rw [h1, h2]
          rfl
      apply SSet.hom_ext
      rintro ⟨d⟩
      induction d using SimplexCategory.rec with
      | _ n =>
        apply ConcreteCategory.hom_ext
        intro x
        apply ComposableArrows.ext (fun i ↦ ?_) (by subsingleton)
        have hNat1 := ConcreteCategory.congr_hom
          ((e.hom ≫ nerveCoconeDiagram cNat ≫ nerveMap withTopToBool_monotone.functor).naturality
            (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
        have hNat2 := ConcreteCategory.congr_hom
          ((e.hom ≫ nerveCoconeDiagram (withTopToBool_monotone.functor.mapCocone cNat)).naturality
            (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) x
        exact congrArg (fun a : ComposableArrows (ULift.{1, 0} Bool) 0 ↦ a.obj 0)
          (hNat1.symm.trans ((hV _).trans hNat2))
    rw [hEq] at hPres
    obtain ⟨hColBool⟩ := (isColimitDiagram_nerveCoconeDiagram_iff _).1 hPres
    let cFalse : Cocone (hNatMono.functor ⋙ withTopToBool_monotone.functor) :=
      { pt := ULift.up false
        ι := { app := fun _ ↦ homOfLE le_rfl, naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } }
    have hTrueLeFalse : ULift.up.{1, 0} true ≤ ULift.up.{1, 0} false :=
      leOfHom (hColBool.desc cFalse)
    exact absurd (show true ≤ false from hTrueLeFalse) (by decide)
  have hCompEq : withTopToBinary ≫ Pi.π binaryTargets (ULift.up false) =
      nerveMap withTopToBool_monotone.functor := Pi.lift_comp_π _ (ULift.up false)
  refine ⟨by rwa [hCompEq], fun hF ↦ hBadFalse ?_⟩
  refine ⟨hF.domain, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
  have h1 := (isColimitDiagram_pi_iff (c ≫ withTopToBinary)).1
    (hF.preserves_colimit hK c hc) (ULift.up false)
  have h2 : (c ≫ withTopToBinary) ≫ Pi.π binaryTargets (ULift.up false) =
      c ≫ nerveMap withTopToBool_monotone.functor := by
    rw [Category.assoc, hCompEq]
  exact (congrArg (IsColimitDiagram (K := K)) h2).mp h1

end

end HigherToposTheory.Examples.AccessibleProducts
