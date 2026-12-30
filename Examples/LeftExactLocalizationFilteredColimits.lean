module

import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter7.LeftExactLocalizationFilteredColimits

/-!
# Examples for HTT Definition 7.3.4.2, Example 7.3.4.6, and Example 7.3.4.7

Positive witnesses:
1. The ∞-category `τ≤0 𝒮` of discrete spaces is a `1`-topos, so filtered colimits in `τ≤0 𝒮` are
   left exact (`IsNTopos.hasLeftExactFilteredColimits` and
   `IsNTopos.filteredColimitsAreLeftExact`).
2. For the non-distributive complete lattice `BadLattice`, the locale `LowerSet BadLattice` of
   downward-closed subsets yields a `0`-topos `nerve (ULift (LowerSet BadLattice))`, so filtered
   colimits in it are left exact.

Negative control and sharpness of HTT Example 7.3.4.6:
3. The complete lattice `BadLattice` (consisting of `bot`, an isolated atom `c`, an ascending
   chain `lvl 0 < lvl 1 < ...`, and `top`) has all small colimits and all finite limits, yet
   filtered colimits in `nerve (ULift BadLattice)` are not left exact: the pointwise pullback
   squares `bot = c ⊓ lvl n` have colimit square `((bot, c), (top, top))`, which is not a pullback
   since `c ⊓ top = c ≠ bot`.
4. The Galois insertion `sup ⊣ principal` induces a localization functor
   `L : nerve (ULift (LowerSet BadLattice)) ⟶ nerve (ULift BadLattice)` from a `0`-topos (which has
   finite limits and left exact filtered colimits) to a target whose filtered colimits fail to be
   left exact. Consequently `L` is not left exact, showing that the left exactness hypothesis on
   `L` in HTT Example 7.3.4.6 cannot be omitted.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.FunctorFilteredColimits HigherToposTheory.EndpointChain
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheoryExamples.LeftExactLocalizationFilteredColimits

/-- A complete lattice with an ascending chain `lvl 0 < lvl 1 < ... < top` and an isolated element
`c` satisfying `c ⊓ lvl n = bot` for every `n`, while `c ⊓ (⨆ n, lvl n) = c ⊓ top = c ≠ bot`. -/
inductive BadLattice : Type where
  | bot
  | c
  | lvl (n : ℕ)
  | top
deriving DecidableEq

/-- The partial order on `BadLattice`. -/
def BadLattice.le (x y : BadLattice) : Prop :=
  match x, y with
  | .bot, _ => True
  | _, .top => True
  | .c, .c => True
  | .lvl m, .lvl n => m ≤ n
  | _, _ => False

noncomputable section

/-! ### Positive witnesses: `1`-topoi and `0`-topoi -/

private local instance : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0

/-- The ∞-category `τ≤0 𝒮` of discrete spaces is a `1`-topos, so it is presentable and filtered
colimits in it are left exact (HTT Example 7.3.4.7, `n = 1`). -/
theorem filteredColimitsAreLeftExact_discreteSpaces :
    IsPresentableWithLeftExactFilteredColimits.{0, 1} (truncatedObjects 0 spaces.{0}).toSSet ∧
      HasLeftExactFilteredColimits.{1, 0} (truncatedObjects 0 spaces.{0}).toSSet ∧
      FilteredColimitsAreLeftExact.{1, 0} (truncatedObjects 0 spaces.{0}).toSSet := by
  let e : PresheafAmbient.presheaves.{0, 1} (Δ[0] : SSet.{0}) ≅ spaces.{0} :=
    (uliftFunctorSelfIso.{1} (printedPresheaves _) : _ ≅ printedPresheaves _) ≪≫
      presheaves.pointIso
  let : (truncatedObjects 0 spaces.{0}).toSSet.Quasicategory := fullSubcategory_quasicategory _
  have h1 : IsNTopos.{0, 1} 1 (truncatedObjects 0 spaces.{0}).toSSet :=
    (isNTopos_truncatedPresheaves.{0, 1} (Δ[0] : SSet.{0}) 1).of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (truncatedObjectsIsoOfIso e 0).hom)
  exact ⟨h1.isPresentableWithLeftExactFilteredColimits,
    h1.hasLeftExactFilteredColimits, h1.filteredColimitsAreLeftExact⟩

/-! ### Complete lattice counterexample and sharpness of HTT Example 7.3.4.6 -/

namespace BadLattice

private local instance instPartialOrder : PartialOrder BadLattice where
  le := BadLattice.le
  le_refl x := by cases x <;> simp [BadLattice.le]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp [BadLattice.le] at hxy hyz ⊢
    exact Nat.le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp [BadLattice.le] at hxy hyx ⊢
    exact Nat.le_antisymm hxy hyx

/-- Least upper bound of a subset of `BadLattice`. -/
def sSup (S : Set BadLattice) : BadLattice := by
  classical
  exact
    if BadLattice.top ∈ S then BadLattice.top
    else if BadLattice.c ∈ S then
      if ∃ n, BadLattice.lvl n ∈ S then BadLattice.top else BadLattice.c
    else if h : ∃ n, BadLattice.lvl n ∈ S then
      if hb : ∃ m, ∀ k, BadLattice.lvl k ∈ S → k ≤ m then
        BadLattice.lvl (Nat.find hb)
      else BadLattice.top
    else BadLattice.bot

private theorem le_sSup {S : Set BadLattice} {x : BadLattice} (hx : x ∈ S) : x ≤ sSup S := by
  classical
  unfold sSup
  split_ifs with htop hc hcl hlvl hbd
  · cases x <;> trivial
  · cases x <;> trivial
  · cases x with
    | bot => trivial
    | c => trivial
    | lvl n => exact (hcl ⟨n, hx⟩).elim
    | top => exact (htop hx).elim
  · cases x with
    | bot => trivial
    | c => exact (hc hx).elim
    | lvl n => exact Nat.find_spec hbd n hx
    | top => exact (htop hx).elim
  · cases x <;> trivial
  · cases x with
    | bot => trivial
    | c => exact (hc hx).elim
    | lvl n => exact (hlvl ⟨n, hx⟩).elim
    | top => exact (htop hx).elim

private theorem sSup_le {S : Set BadLattice} {y : BadLattice} (hy : ∀ x ∈ S, x ≤ y) :
    sSup S ≤ y := by
  classical
  unfold sSup
  split_ifs with htop hc hcl hlvl hbd
  · exact hy BadLattice.top htop
  · rcases hcl with ⟨n, hn⟩
    have h1 : BadLattice.c ≤ y := hy BadLattice.c hc
    have h2 : BadLattice.lvl n ≤ y := hy (BadLattice.lvl n) hn
    cases y <;> simp [LE.le, BadLattice.le] at h1 h2 ⊢
  · exact hy BadLattice.c hc
  · cases y with
    | bot =>
      rcases hlvl with ⟨n, hn⟩
      exact hy (BadLattice.lvl n) hn
    | c =>
      rcases hlvl with ⟨n, hn⟩
      exact hy (BadLattice.lvl n) hn
    | lvl k =>
      have hk : ∀ j, BadLattice.lvl j ∈ S → j ≤ k := fun j hj ↦ hy (BadLattice.lvl j) hj
      exact Nat.find_min' hbd hk
    | top => trivial
  · cases y with
    | bot =>
      rcases hlvl with ⟨n, hn⟩
      exact hy (BadLattice.lvl n) hn
    | c =>
      rcases hlvl with ⟨n, hn⟩
      exact hy (BadLattice.lvl n) hn
    | lvl k =>
      exact (hbd ⟨k, fun j hj ↦ hy (BadLattice.lvl j) hj⟩).elim
    | top => trivial
  · trivial

/-- The `0`-topos of downward-closed subsets of `BadLattice`, lifted to `Type 1`. -/
abbrev Downsets : Type 1 := ULift.{1} (LowerSet BadLattice)

/-- `BadLattice` lifted to `Type 1`. -/
abbrev Lifted : Type 1 := ULift.{1} BadLattice

private local instance instPartialOrderDownsets : PartialOrder Downsets :=
  inferInstanceAs (PartialOrder (ULift.{1} (LowerSet BadLattice)))

private local instance instPartialOrderLifted : PartialOrder Lifted :=
  inferInstanceAs (PartialOrder (ULift.{1} BadLattice))

/-- The nerve of `Downsets` is a `0`-topos (HTT Corollary 6.4.2.6 / Definition 6.4.1.1). -/
theorem isNTopos_zero_downsets : IsNTopos.{0, 1} 0 (nerve Downsets) := by
  refine isNTopos_zero_iff_isLiteralZeroTopos.2 (isLiteralZeroTopos_iff_exists_locale.2 ?_)
  exact ⟨LowerSet BadLattice, inferInstance, Order.Frame.isLocale _,
    (posetNerveULiftIso (LowerSet BadLattice)).inv,
    categoricalEquivalences.of_isIso _⟩

/-- The `0`-topos `nerve Downsets` is presentable and filtered colimits in it are left exact
(HTT Example 7.3.4.7, `n = 0`). -/
theorem filteredColimitsAreLeftExact_downsets :
    IsPresentableWithLeftExactFilteredColimits.{0, 1} (nerve Downsets) ∧
      HasLeftExactFilteredColimits.{1, 0} (nerve Downsets) ∧
      FilteredColimitsAreLeftExact.{1, 0} (nerve Downsets) :=
  ⟨isNTopos_zero_downsets.isPresentableWithLeftExactFilteredColimits,
    isNTopos_zero_downsets.hasLeftExactFilteredColimits,
    isNTopos_zero_downsets.filteredColimitsAreLeftExact⟩

/-- The supremum monotone map `Downsets →o Lifted`. -/
def supOrderHom : Downsets →o Lifted where
  toFun S := ULift.up (sSup (S.down : Set BadLattice))
  monotone' _ _ h := sSup_le fun _ hx ↦ le_sSup (h hx)

/-- The principal-downset monotone embedding `Lifted →o Downsets`. -/
def principalOrderHom : Lifted →o Downsets where
  toFun x := ULift.up (LowerSet.Iic x.down)
  monotone' _ _ h _ hz := le_trans hz h

private def galoisInsertion_sup_principal :
    GaloisInsertion supOrderHom principalOrderHom :=
  GaloisInsertion.monotoneIntro principalOrderHom.monotone supOrderHom.monotone
    (fun _ _ hx ↦ le_sSup hx)
    (fun x ↦ ULift.ext (le_antisymm (sSup_le fun _ hz ↦ hz) (le_sSup (le_refl x.down))))

/-- The localization functor `nerve Downsets ⟶ nerve Lifted` induced by `sup`. -/
def localizationMap : nerve Downsets ⟶ nerve Lifted :=
  nerveMap supOrderHom.monotone.functor

/-- The fully faithful right adjoint `nerve Lifted ⟶ nerve Downsets` induced by `principal`. -/
def inclusionMap : nerve Lifted ⟶ nerve Downsets :=
  nerveMap principalOrderHom.monotone.functor

/-- `localizationMap` is a localization functor (left adjoint to the fully faithful
`inclusionMap`). -/
theorem isLocalizationFunctor_localizationMap : IsLocalizationFunctor localizationMap := by
  have hAdj : IsQuasicategoryLeftAdjoint localizationMap inclusionMap :=
    isQuasicategoryLeftAdjoint_nerveMap galoisInsertion_sup_principal.gc.adjunction
  have hFF : principalOrderHom.monotone.functor.FullyFaithful :=
    { map_preimage := fun _ ↦ Subsingleton.elim _ _
      preimage := fun {x y} h ↦ homOfLE (by
        have hle : principalOrderHom x ≤ principalOrderHom y := leOfHom h
        exact hle (le_refl x.down))
      preimage_map := fun _ ↦ Subsingleton.elim _ _ }
  exact ⟨inclusionMap, hAdj, isFullyFaithful_nerveMap hFF⟩

/-- Pointwise value of the family of squares in `Lifted`. -/
private def badSquareVal (i j : Fin 2) (a : WithTop (ULift.{1} ℕ)) : Lifted :=
  match i.val, j.val, a with
  | 0, 0, _ => ULift.up BadLattice.bot
  | 1, 0, _ => ULift.up BadLattice.c
  | 0, 1, (n : ULift.{1} ℕ) => ULift.up (BadLattice.lvl n.down)
  | 0, 1, ⊤ => ULift.up BadLattice.top
  | _, _, _ => ULift.up BadLattice.top

private theorem badSquareVal_mono {i i' j j' : Fin 2} {a b : WithTop (ULift.{1} ℕ)}
    (hi : i ≤ i') (hj : j ≤ j') (hab : a ≤ b) :
    badSquareVal i j a ≤ badSquareVal i' j' b := by
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j'
  · trivial
  · trivial
  · trivial
  · trivial
  · exact absurd hj (by decide)
  · cases a with
    | top =>
      cases b with
      | top => trivial
      | coe n => exact absurd hab (not_le_of_gt (WithTop.coe_lt_top n))
    | coe m =>
      cases b with
      | top => trivial
      | coe n =>
        have hmn : m ≤ n := WithTop.coe_le_coe.1 hab
        exact hmn
  · exact absurd hj (by decide)
  · cases a <;> trivial
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · trivial
  · trivial
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hj (by decide)
  · trivial

private theorem stdSimplex_one_edge_le (e : (Δ[1] : SSet.{1}) _⦋1⦌) :
    stdSimplex.obj₀Equiv ((Δ[1] : SSet.{1}).δ 1 e) ≤
      stdSimplex.obj₀Equiv ((Δ[1] : SSet.{1}).δ 0 e) := by
  change (stdSimplex.objEquiv e).toOrderHom 0 ≤ (stdSimplex.objEquiv e).toOrderHom 1
  exact (stdSimplex.objEquiv e).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)

/-- The uncurried map `(Δ[1] ⊗ Δ[1]) ⊗ (nerve (ULift ℕ))▹ ⟶ nerve Lifted`. -/
private def badSquareUncurry :
    ((Δ[1] : SSet.{1}) ⊗ Δ[1]) ⊗ simplicialRightCone (nerve (ULift.{1} ℕ)) ⟶ nerve Lifted :=
  (𝟙 ((Δ[1] : SSet.{1}) ⊗ Δ[1]) ⊗ₘ (topFlagRightConeChart (ULift.{1} ℕ)).hom) ≫
    (nervePosetHomEquiv (((Δ[1] : SSet.{1}) ⊗ Δ[1]) ⊗ nerve (WithTop (ULift.{1} ℕ))) Lifted).symm
      ⟨fun v ↦ badSquareVal (stdSimplex.obj₀Equiv v.1.1) (stdSimplex.obj₀Equiv v.1.2)
          (nerveEquiv v.2),
        fun e ↦ badSquareVal_mono (stdSimplex_one_edge_le e.1.1) (stdSimplex_one_edge_le e.1.2)
          ((nervePosetHomEquiv (nerve (WithTop (ULift.{1} ℕ))) (WithTop (ULift.{1} ℕ))
            (𝟙 _)).2 e.2)⟩

/-- The square-valued filtered cone `q : (nerve (ULift ℕ))▹ ⟶ Fun(Δ[1] ⊗ Δ[1], nerve Lifted)`. -/
private def badCone :
    simplicialRightCone (nerve (ULift.{1} ℕ)) ⟶
      (ihom ((Δ[1] : SSet.{1}) ⊗ Δ[1])).obj (nerve Lifted) :=
  curry badSquareUncurry

set_option backward.isDefEq.respectTransparency false in
private theorem posetNerveEval_badCone_eval (i j : Fin 2)
    (v : (simplicialRightCone (nerve (ULift.{1} ℕ))) _⦋0⦌) :
    posetNerveEval (badCone ≫ evalAtVertex
        (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) (nerve Lifted)) v =
      badSquareVal i j (nerveEquiv ((topFlagRightConeChart (ULift.{1} ℕ)).hom.app (op ⦋0⦌) v)) := by
  have h1 : badCone ≫ evalAtVertex
      (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) (nerve Lifted) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫
        badSquareUncurry := by
    rw [HigherToposTheory.comp_evalAtVertex, badCone, uncurry_curry]
  rw [h1]
  let X : SSet.{1} := ((Δ[1] : SSet.{1}) ⊗ Δ[1]) ⊗ nerve (WithTop (ULift.{1} ℕ))
  let f : { g : X _⦋0⦌ → Lifted // ∀ e : X _⦋1⦌, g (X.δ 1 e) ≤ g (X.δ 0 e) } :=
    ⟨fun w ↦ badSquareVal (stdSimplex.obj₀Equiv w.1.1) (stdSimplex.obj₀Equiv w.1.2)
        (nerveEquiv w.2),
      fun e ↦ badSquareVal_mono (stdSimplex_one_edge_le e.1.1) (stdSimplex_one_edge_le e.1.2)
        ((nervePosetHomEquiv (nerve (WithTop (ULift.{1} ℕ))) (WithTop (ULift.{1} ℕ))
          (𝟙 _)).2 e.2)⟩
  let pt : X _⦋0⦌ :=
    ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j),
      (topFlagRightConeChart (ULift.{1} ℕ)).hom.app (op ⦋0⦌) v)
  have hInv := congrArg (fun g ↦ g.1 pt) ((nervePosetHomEquiv X Lifted).apply_symm_apply f)
  change nerveEquiv (((nervePosetHomEquiv X Lifted).symm f).app (op ⦋0⦌) pt) = f.1 pt at hInv
  refine hInv.trans ?_
  simp only [f, pt, Equiv.apply_symm_apply]

private theorem chart_base (n : ULift.{1} ℕ) :
    nerveEquiv ((topFlagRightConeChart (ULift.{1} ℕ)).hom.app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app (nerve (ULift.{1} ℕ))).app (op ⦋0⦌)
        (nerveEquiv.symm n))) = (n : WithTop (ULift.{1} ℕ)) := by
  have h := congrArg (fun f : nerve (ULift.{1} ℕ) ⟶ nerve (WithTop (ULift.{1} ℕ)) ↦
    nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm n)))
    (topFlagRightConeChart_base (ULift.{1} ℕ))
  exact h

private theorem chart_apex :
    nerveEquiv ((topFlagRightConeChart (ULift.{1} ℕ)).hom.app (op ⦋0⦌)
      (coneApex (nerve (ULift.{1} ℕ)))) = (⊤ : WithTop (ULift.{1} ℕ)) := by
  have h := congrArg (fun f : (Δ[0] : SSet.{1}) ⟶ nerve (WithTop (ULift.{1} ℕ)) ↦
    nerveEquiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (topFlagRightConeChart_apex (ULift.{1} ℕ))
  exact h

private theorem squareCorner_badCone_vertex (v : (simplicialRightCone (nerve (ULift.{1} ℕ))) _⦋0⦌)
    (i j : Fin 2) :
    squareCorner ((functionSpaceVertexEquiv ((Δ[1] : SSet.{1}) ⊗ Δ[1]) (nerve Lifted)).symm
        (badCone.app (op ⦋0⦌) v)) i j =
      badSquareVal i j (nerveEquiv ((topFlagRightConeChart (ULift.{1} ℕ)).hom.app (op ⦋0⦌) v)) := by
  have hEval := congrArg nerveEquiv
    (evalAtVertex_app_functionSpaceVertexEquiv
      ((functionSpaceVertexEquiv ((Δ[1] : SSet.{1}) ⊗ Δ[1]) (nerve Lifted)).symm
        (badCone.app (op ⦋0⦌) v))
      (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j))
  rw [Equiv.apply_symm_apply] at hEval
  have h2 := posetNerveEval_badCone_eval i j v
  rw [← h2]
  exact hEval.symm

private theorem isFiltered_nerve_uliftNat : HigherToposTheory.IsFiltered (nerve (ULift.{1} ℕ)) :=
  (isFiltered_nerve_iff_ordinary (C := ULift.{1} ℕ)).2 inferInstance

private theorem small_nerve_uliftNat : FunctorToTypes.Small.{0} (nerve (ULift.{1} ℕ)) := by
  intro d
  have e : (nerve (ULift.{1} ℕ)).obj d ≃ (Fin (d.unop.len + 1) →o ℕ) :=
    { toFun := fun f ↦
        { toFun := fun i ↦ (f.obj i).down
          monotone' := fun _ _ h ↦
            have hle : f.obj _ ≤ f.obj _ := leOfHom (f.map (homOfLE h))
            hle }
      invFun := fun g ↦
        { obj := fun i ↦ ULift.up (g i)
          map := fun h ↦ homOfLE (g.monotone (leOfHom h)) }
      left_inv := fun f ↦ by
        apply CategoryTheory.Functor.ext
        · intro _ _ _; exact Subsingleton.elim _ _
        · intro _; rfl
      right_inv := fun g ↦ by ext _; rfl }
  exact Small.mk' e

/-- Filtered colimits in `nerve Lifted` are not left exact (`¬ HasLeftExactFilteredColimits`). -/
theorem not_hasLeftExactFilteredColimits_lifted :
    ¬ HasLeftExactFilteredColimits.{1, 0} (nerve Lifted) := by
  intro h
  let : FunctorToTypes.Small.{0} (nerve (ULift.{1} ℕ)) := small_nerve_uliftNat
  obtain ⟨L⟩ := h (nerve (ULift.{1} ℕ)) isFiltered_nerve_uliftNat
  have hq : ∀ x : ((Δ[1] : SSet.{1}) ⊗ Δ[1]) _⦋0⦌,
      IsColimitDiagram (badCone ≫ evalAtVertex x (nerve Lifted)) := by
    intro x
    rcases x with ⟨x₀, x₁⟩
    obtain ⟨i, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective x₀
    obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective x₁
    rw [isColimitDiagram_nerve_iff]
    have hApexVal : rightConeApex (badCone ≫ evalAtVertex
        (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) (nerve Lifted)) =
        badSquareVal i j ⊤ := by
      change posetNerveEval (badCone ≫ evalAtVertex _ (nerve Lifted)) (coneApex _) = _
      rw [posetNerveEval_badCone_eval, chart_apex]
    have hBaseVal (n : ULift.{1} ℕ) : posetNerveEval
        (simplicialJoinInl (nerve (ULift.{1} ℕ)) Δ[0] ≫ badCone ≫ evalAtVertex
          (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) (nerve Lifted))
        (nerveEquiv.symm n) = badSquareVal i j (n : WithTop (ULift.{1} ℕ)) := by
      change posetNerveEval (badCone ≫ evalAtVertex _ (nerve Lifted))
        ((simplicialRightConeDiagram.app (nerve (ULift.{1} ℕ))).app (op ⦋0⦌) (nerveEquiv.symm n)) = _
      rw [posetNerveEval_badCone_eval, chart_base]
    rw [hApexVal]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective v
      change posetNerveEval (simplicialJoinInl (nerve (ULift.{1} ℕ)) Δ[0] ≫ badCone ≫
        evalAtVertex _ (nerve Lifted)) (nerveEquiv.symm n) ≤ _
      rw [hBaseVal]
      exact badSquareVal_mono (le_refl i) (le_refl j) le_top
    · intro b hb
      have hMem (n : ULift.{1} ℕ) :
          badSquareVal i j (n : WithTop (ULift.{1} ℕ)) ≤ b := by
        rw [← hBaseVal n]
        exact hb ⟨nerveEquiv.symm n, rfl⟩
      have h0 : badSquareVal i j ((ULift.up 0 : ULift.{1} ℕ) : WithTop (ULift.{1} ℕ)) ≤ b :=
        hMem (ULift.up 0)
      fin_cases i <;> fin_cases j
      · exact h0
      · cases b with
        | up b =>
          cases b with
          | bot => exact h0
          | c => exact h0
          | lvl k =>
            have hlt : k + 1 ≤ k := hMem (ULift.up (k + 1))
            omega
          | top => trivial
      · exact h0
      · exact h0
  have hs : ∀ n : (nerve (ULift.{1} ℕ)) _⦋0⦌,
      IsPullbackSquare ((functionSpaceVertexEquiv _ (nerve Lifted)).symm
        ((simplicialRightConeDiagram.app (nerve (ULift.{1} ℕ)) ≫ badCone).app (op ⦋0⦌) n)) := by
    intro n
    obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective n
    rw [isPullbackSquare_nerve_iff]
    have hCorner (i j : Fin 2) :
        squareCorner ((functionSpaceVertexEquiv ((Δ[1] : SSet.{1}) ⊗ Δ[1]) (nerve Lifted)).symm
          ((simplicialRightConeDiagram.app (nerve (ULift.{1} ℕ)) ≫ badCone).app (op ⦋0⦌)
            (nerveEquiv.symm m))) i j = badSquareVal i j (m : WithTop (ULift.{1} ℕ)) :=
      (squareCorner_badCone_vertex
          ((simplicialRightConeDiagram.app (nerve (ULift.{1} ℕ))).app (op ⦋0⦌) (nerveEquiv.symm m))
          i j).trans (by rw [chart_base])
    rw [hCorner 1 0, hCorner 0 1, hCorner 0 0]
    refine ⟨?_, ?_⟩
    · rintro _ (rfl | rfl) <;> trivial
    · intro b hb
      have h1 : b ≤ ULift.up BadLattice.c := hb (Or.inl rfl)
      have h2 : b ≤ ULift.up (BadLattice.lvl m.down) := hb (Or.inr rfl)
      cases b with
      | up b =>
        cases b <;> simp [LE.le, BadLattice.le] at h1 h2 ⊢
  have hApex : IsPullbackSquare ((functionSpaceVertexEquiv _ (nerve Lifted)).symm
      (colimitConeApex badCone)) :=
    L.isPullbackSquare_colimitConeApex badCone hq hs
  rw [isPullbackSquare_nerve_iff] at hApex
  have hCornerApex (i j : Fin 2) :
      squareCorner ((functionSpaceVertexEquiv ((Δ[1] : SSet.{1}) ⊗ Δ[1]) (nerve Lifted)).symm
        (colimitConeApex badCone)) i j = badSquareVal i j ⊤ := by
    rw [colimitConeApex_eq_app_coneApex]
    simpa only [chart_apex] using
      squareCorner_badCone_vertex (coneApex (nerve (ULift.{1} ℕ))) i j
  rw [hCornerApex 1 0, hCornerApex 0 1, hCornerApex 0 0] at hApex
  have hc : ULift.up BadLattice.c ≤ ULift.up BadLattice.bot :=
    hApex.2 (by rintro _ (rfl | rfl) <;> dsimp only [badSquareVal] <;> trivial)
  exact hc

/-- `nerve Lifted` also fails `FilteredColimitsAreLeftExact`. -/
theorem not_filteredColimitsAreLeftExact_lifted :
    ¬ FilteredColimitsAreLeftExact.{1, 0} (nerve Lifted) := by
  intro h
  apply not_hasLeftExactFilteredColimits_lifted
  refine hasLeftExactFilteredColimits_of_admitsSmallColimits (fun {K} _ d ↦ ?_) h
  let s : Lifted := ULift.up (sSup (Set.range (fun v : K _⦋0⦌ ↦ (posetNerveEval d v).down)))
  have hle : ∀ (k : K _⦋0⦌) (t : (Δ[0] : SSet.{1}) _⦋0⦌),
      posetNerveEval d k ≤ posetNerveEval (SSet.const (X := (Δ[0] : SSet.{1})) (nerveEquiv.symm s)) t :=
    fun k t ↦ by
      have hconst : posetNerveEval (SSet.const (X := (Δ[0] : SSet.{1})) (nerveEquiv.symm s)) t = s := by
        change nerveEquiv (nerveEquiv.symm s) = s
        exact Equiv.apply_symm_apply nerveEquiv s
      rw [hconst]
      exact le_sSup ⟨k, rfl⟩
  let q : simplicialRightCone K ⟶ nerve Lifted :=
    (nervePosetJoinHomEquiv K Δ[0] Lifted).symm ⟨(d, SSet.const (nerveEquiv.symm s)), hle⟩
  have hqPair := (nervePosetJoinHomEquiv K Δ[0] Lifted).apply_symm_apply
    ⟨(d, SSet.const (nerveEquiv.symm s)), hle⟩
  have hqBase : simplicialRightConeDiagram.app K ≫ q = d :=
    congrArg (fun z ↦ z.1.1) hqPair
  have hqApex : rightConeApex q = s := by
    have hR : simplicialJoinInr K Δ[0] ≫ q = SSet.const (nerveEquiv.symm s) :=
      congrArg (fun z ↦ z.1.2) hqPair
    change nerveEquiv ((simplicialJoinInr K Δ[0] ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = s
    rw [hR]
    exact Equiv.apply_symm_apply nerveEquiv s
  refine ⟨q, hqBase, ?_⟩
  rw [isColimitDiagram_nerve_iff]
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q))) (rightConeApex q)
  rw [hqBase, hqApex]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact le_sSup ⟨v, rfl⟩
  · intro b hb
    exact sSup_le fun _ ⟨v, hv⟩ ↦ hv ▸ hb ⟨v, rfl⟩

/-- **Sharpness of HTT Example 7.3.4.6.** The localization functor `localizationMap` from the
`0`-topos `nerve Downsets` to `nerve Lifted` is not left exact, showing that left exactness of the
localization cannot be omitted from HTT Example 7.3.4.6. -/
theorem not_isLeftExact_localizationMap : ¬ HigherToposTheory.IsLeftExact localizationMap :=
  fun hLeft ↦ not_hasLeftExactFilteredColimits_lifted
    (IsLocalizationFunctor.hasLeftExactFilteredColimits isLocalizationFunctor_localizationMap hLeft
      isNTopos_zero_downsets.admitsFiniteColimits_op
      isNTopos_zero_downsets.hasLeftExactFilteredColimits)

end BadLattice

end

end HigherToposTheoryExamples.LeftExactLocalizationFilteredColimits
