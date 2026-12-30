module

import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback
import Mathlib.Topology.Instances.Rat

/-!
# Examples for Locally Compact Product Pullback Squares in `RTop` (HTT Proposition 7.3.1.11)

1. **Positive pullback witnesses (HTT Proposition 7.3.1.11)**:
   - Applies `exists_isPullbackSquare_locallyCompactProduct_ulift` and
     `exists_isPullbackSquare_locallyCompactProduct_spaces` to the **non-Hausdorff** locally
     compact space `X = ULift.{1} SierpinskiSpace.{0}` (`¬ T2Space SierpinskiSpace.{0}`) and the
     **non-locally-compact** second factor `Y = ULift.{1} ℚ`, producing genuine pullback squares in
     `ProperGeometricMorphisms.rTop.{0}` over both `Shv(*)` and `spaces.{0}`.
   - Also exercises `exists_isPullbackSquare_locallyCompactProduct` directly on `ULift.{1} Bool`
     and `ULift.{1} ℚ`.
2. **Non-constant / moving geometric-morphism witness (`homotopyHomEquivFrameHom`)**:
   - Constructs two **distinct** morphisms
     `g₁ ≠ g₂ : Shv(ULift.{1} Bool) ⟶ Shv(ULift.{1} SierpinskiSpace.{0} × ULift.{1} ℚ)` in
     `Ho(rTop.{0})` via `geometricMorphismToEdge (sheafGeometricMorphism ...)` and separates them
     using `homotopyHomEquivFrameHom` and `homotopyHomEquivFrameHom_comp_sheafGeometricMorphism`
     together with `opensOrderIsoSubterminalClass`.
3. **Satisfiability witness & negative control**:
   - Witnesses `IsLocallyCompactHTT (ULift.{1} SierpinskiSpace.{0})` alongside
     `¬ T2Space SierpinskiSpace.{0}`.
   - Negative control: proves `¬ IsLocallyCompactHTT ℚ` and `¬ IsLocallyCompactHTT (ULift.{1} ℚ)`,
     showing the local compactness hypothesis on the first factor is non-vacuous even among
     Hausdorff spaces.
-/

open CategoryTheory MonoidalCategory Set SSet TopologicalSpace Topology
open HigherToposTheory
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.LocallyCompactProductToposPullback
open HigherToposTheory.CellLikeShapeEquivalence
open SSet.HomotopyCategory (homMk)

namespace LocallyCompactProductToposPullbackExamples

noncomputable section

/-! ### 1. Satisfiability Witness: Non-Hausdorff `SierpinskiSpace.{0}` -/

private theorem sierpinski_not_t2 : ¬ T2Space SierpinskiSpace.{0} := by
  intro hT2
  have hne : SierpinskiSpace.closedPoint ≠ (SierpinskiSpace.openPoint : SierpinskiSpace.{0}) := by
    intro h
    have := congrArg (fun p : SierpinskiSpace.{0} ↦ p.val.down) h
    cases this
  obtain ⟨U, V, hUo, hVo, hClosedU, hOpenV, hDisj⟩ := hT2.t2 hne
  rcases (isOpen_sierpinski_iff U).1 hUo with rfl | rfl | rfl
  · exact hClosedU
  · exact hne (mem_singleton_iff.1 hClosedU)
  · exact Set.disjoint_left.1 hDisj (mem_univ SierpinskiSpace.openPoint) hOpenV

private theorem sierpinski_isLocallyCompactHTT : IsLocallyCompactHTT SierpinskiSpace.{0} := by
  have : Finite SierpinskiSpace.{0} :=
    Finite.of_equiv (ULift.{0} Bool)
      ⟨fun b ↦ ⟨b⟩, fun p ↦ p.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  intro U hUo x hxU
  exact ⟨U, (Set.toFinite U).isCompact, Subset.rfl, U, hUo, hxU, Subset.rfl⟩

private theorem ulift_isLocallyCompactHTT {X : Type} [TopologicalSpace X]
    (hX : IsLocallyCompactHTT X) : IsLocallyCompactHTT (ULift.{1} X) := by
  intro U hUo x hxU
  obtain ⟨K, hK, hKsub, V, hVo, hxV, hVK⟩ :=
    hX (ULift.up ⁻¹' U) (hUo.preimage continuous_uliftUp) x.down hxU
  refine ⟨ULift.up '' K, hK.image continuous_uliftUp, ?_, ULift.down ⁻¹' V,
    hVo.preimage continuous_uliftDown, hxV, ?_⟩
  · rintro _ ⟨y, hyK, rfl⟩; exact hKsub hyK
  · intro z hzV; exact ⟨z.down, hVK hzV, rfl⟩

/-! ### 2. Positive Pullback Witnesses in `RTop` (HTT Proposition 7.3.1.11) -/

/-- Pullback square in `RTop` for `Shv(ULift Sierpinski × ULift ℚ)` over `Shv(*)`, where the first
factor is non-Hausdorff locally compact and the second factor `ℚ` is not locally compact. -/
example :
    ¬ T2Space SierpinskiSpace.{0} ∧
      IsLocallyCompactHTT (ULift.{1} SierpinskiSpace.{0}) ∧
      ∃ σ : (SSet.stdSimplex.obj (SimplexCategory.mk 1) : SSet.{2}) ⊗
          SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶ rTop.{0},
        squareTopEdge σ =
          geometricMorphismEdge (sheafGeometricMorphism
            (ContinuousMap.fst : C(ULift.{1} SierpinskiSpace.{0} × ULift.{1} ℚ,
              ULift.{1} SierpinskiSpace.{0}))) ∧
        squareLeftEdge σ =
          geometricMorphismEdge (sheafGeometricMorphism
            (ContinuousMap.snd : C(ULift.{1} SierpinskiSpace.{0} × ULift.{1} ℚ,
              ULift.{1} ℚ))) ∧
        squareRightEdge σ =
          geometricMorphismEdge (sheafGeometricMorphism
            (ContinuousMap.const (ULift.{1} SierpinskiSpace.{0}) (PUnit.unit : PUnit.{2}))) ∧
        squareBottomEdge σ =
          geometricMorphismEdge (sheafGeometricMorphism
            (ContinuousMap.const (ULift.{1} ℚ) (PUnit.unit : PUnit.{2}))) ∧
        IsPullbackSquare σ :=
  ⟨sierpinski_not_t2, ulift_isLocallyCompactHTT sierpinski_isLocallyCompactHTT,
    exists_isPullbackSquare_locallyCompactProduct_ulift (Y := ℚ) sierpinski_isLocallyCompactHTT⟩

/-- Spaces-corner pullback square in `RTop` for `Shv(ULift Sierpinski × ULift ℚ)` over
`spaces.{0}` via `exists_isPullbackSquare_locallyCompactProduct_spaces`. -/
example :
    ∃ σ : (SSet.stdSimplex.obj (SimplexCategory.mk 1) : SSet.{2}) ⊗
        SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶ rTop.{0},
      squareTopEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism
          (ContinuousMap.fst : C(ULift.{1} SierpinskiSpace.{0} × ULift.{1} ℚ,
            ULift.{1} SierpinskiSpace.{0}))) ∧
      squareLeftEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism
          (ContinuousMap.snd : C(ULift.{1} SierpinskiSpace.{0} × ULift.{1} ℚ,
            ULift.{1} ℚ))) ∧
      squareRightEdge σ =
        geometricMorphismEdge (sheafGlobalSectionsGeometricMorphism (ULift.{1} SierpinskiSpace.{0})) ∧
      squareBottomEdge σ =
        geometricMorphismEdge (sheafGlobalSectionsGeometricMorphism (ULift.{1} ℚ)) ∧
      IsPullbackSquare σ :=
  exists_isPullbackSquare_locallyCompactProduct_spaces (Y := ULift.{1} ℚ)
    (ulift_isLocallyCompactHTT sierpinski_isLocallyCompactHTT)

/-- Direct pullback square in `RTop` for `ULift.{1} Bool × ULift.{1} ℚ`. -/
example :
    ∃ σ : (SSet.stdSimplex.obj (SimplexCategory.mk 1) : SSet.{2}) ⊗
        SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶ rTop.{0},
      squareTopEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism
          (ContinuousMap.fst : C(ULift.{1} Bool × ULift.{1} ℚ, ULift.{1} Bool))) ∧
      squareLeftEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism
          (ContinuousMap.snd : C(ULift.{1} Bool × ULift.{1} ℚ, ULift.{1} ℚ))) ∧
      squareRightEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism
          (ContinuousMap.const (ULift.{1} Bool) (PUnit.unit : PUnit.{2}))) ∧
      squareBottomEdge σ =
        geometricMorphismEdge (sheafGeometricMorphism
          (ContinuousMap.const (ULift.{1} ℚ) (PUnit.unit : PUnit.{2}))) ∧
      IsPullbackSquare σ :=
  exists_isPullbackSquare_locallyCompactProduct (Y := ULift.{1} ℚ)
    (ulift_isLocallyCompactHTT (isLocallyCompactHTT_of_prespectralSpace Bool))

/-! ### 3. Moving Witness: Two Distinct Morphisms into `Shv(ULift Sierpinski × ULift ℚ)` in `Ho(RTop)` -/

/-- Two genuinely distinct morphisms `Shv(ULift Bool) ⟶ Shv(ULift Sierpinski × ULift ℚ)` in
`Ho(RTop)` whose first projections into `Shv(ULift Sierpinski)` are also distinct, separated via
`homotopyHomEquivFrameHom` and `homotopyHomEquivFrameHom_comp_sheafGeometricMorphism`. -/
example :
    let Z := toposVertex (isInfinityTopos_sheavesOfSpace (ULift.{1} Bool))
    let X := ULift.{1} SierpinskiSpace.{0}
    let Y := ULift.{1} ℚ
    ∃ g₁ g₂ : SSet.HomotopyCategory.mk Z ⟶
        SSet.HomotopyCategory.mk (toposVertex (isInfinityTopos_sheavesOfSpace (X × Y))),
      g₁ ≠ g₂ ∧
      g₁ ≫ homMk (geometricMorphismToEdge (sheafGeometricMorphism (ContinuousMap.fst : C(X × Y, X)))) ≠
        g₂ ≫ homMk (geometricMorphismToEdge (sheafGeometricMorphism (ContinuousMap.fst : C(X × Y, X)))) := by
  intro Z X Y
  let f₁ : C(ULift.{1} Bool, X × Y) :=
    ContinuousMap.const (ULift.{1} Bool) (ULift.up SierpinskiSpace.openPoint, ULift.up (0 : ℚ))
  let f₂ : C(ULift.{1} Bool, X × Y) :=
    ContinuousMap.const (ULift.{1} Bool) (ULift.up SierpinskiSpace.closedPoint, ULift.up (0 : ℚ))
  let g₁ : SSet.HomotopyCategory.mk Z ⟶
      SSet.HomotopyCategory.mk (toposVertex (isInfinityTopos_sheavesOfSpace (X × Y))) :=
    homMk (geometricMorphismToEdge (sheafGeometricMorphism f₁))
  let g₂ : SSet.HomotopyCategory.mk Z ⟶
      SSet.HomotopyCategory.mk (toposVertex (isInfinityTopos_sheavesOfSpace (X × Y))) :=
    homMk (geometricMorphismToEdge (sheafGeometricMorphism f₂))
  let pFst := homMk (geometricMorphismToEdge (sheafGeometricMorphism (ContinuousMap.fst : C(X × Y, X))))
  let _ : (vertexCarrier Z.1).Quasicategory :=
    quasicategory_of_isInfinityTopos (isInfinityTopos_of_mem_rTop Z)
  let _ : Order.Frame (SubterminalClass (vertexCarrier Z.1)) :=
    subterminalClassFrame (isInfinityTopos_of_mem_rTop Z)
  have hProjNe : g₁ ≫ pFst ≠ g₂ ≫ pFst := by
    intro hEq
    have hFrm := congrArg (homotopyHomEquivFrameHom Z X) hEq
    -- Evaluate both frame homomorphisms on the open singleton `{ULift.up openPoint}` in `X`!
    let Uopen : Opens X := ⟨ULift.down ⁻¹' ({SierpinskiSpace.openPoint} : Set SierpinskiSpace.{0}),
      ((isOpen_sierpinski_iff _).2 (Or.inr (Or.inl rfl))).preimage continuous_uliftDown⟩
    have hEval : (homotopyHomEquivFrameHom Z X (g₁ ≫ pFst)) Uopen =
        (homotopyHomEquivFrameHom Z X (g₂ ≫ pFst)) Uopen :=
      congrArg (fun φ ↦ φ Uopen) hFrm
    -- Compute each side via `homotopyHomEquivFrameHom_comp_sheafGeometricMorphism` applied to
    -- `𝟙 Z ≫ gᵢ ≫ pFst`!
    have hVal (f : C(ULift.{1} Bool, X × Y)) :
        homotopyHomEquivFrameHom Z X
            (homMk (geometricMorphismToEdge (sheafGeometricMorphism f)) ≫ pFst) =
          (homotopyHomEquivFrameHom Z (ULift.{1} Bool) (𝟙 _)).comp
            ((Opens.comap f).comp (Opens.comap (ContinuousMap.fst : C(X × Y, X)))) := by
      rw [homotopyHomEquivFrameHom_comp_sheafGeometricMorphism]
      have hId : homMk (geometricMorphismToEdge (sheafGeometricMorphism f)) =
          𝟙 (SSet.HomotopyCategory.mk Z) ≫
            homMk (geometricMorphismToEdge (sheafGeometricMorphism f)) := (Category.id_comp _).symm
      rw [hId, homotopyHomEquivFrameHom_comp_sheafGeometricMorphism]
      exact DFunLike.ext _ _ fun _ ↦ rfl
    rw [hVal f₁, hVal f₂] at hEval
    have hTop : ((Opens.comap f₁).comp (Opens.comap (ContinuousMap.fst : C(X × Y, X)))) Uopen = ⊤ := by
      ext b; simp [f₁, Uopen]
    have hBot : ((Opens.comap f₂).comp (Opens.comap (ContinuousMap.fst : C(X × Y, X)))) Uopen = ⊥ := by
      ext b
      change SierpinskiSpace.closedPoint ∈ ({SierpinskiSpace.openPoint} : Set SierpinskiSpace.{0}) ↔ False
      simp only [mem_singleton_iff, iff_false]
      intro h
      have := congrArg (fun p : SierpinskiSpace.{0} ↦ p.val.down) h
      cases this
    change (homotopyHomEquivFrameHom Z (ULift.{1} Bool) (𝟙 _))
        (((Opens.comap f₁).comp (Opens.comap ContinuousMap.fst)) Uopen) =
      (homotopyHomEquivFrameHom Z (ULift.{1} Bool) (𝟙 _))
        (((Opens.comap f₂).comp (Opens.comap ContinuousMap.fst)) Uopen) at hEval
    rw [hTop, hBot, map_top, map_bot] at hEval
    -- `⊤ ≠ ⊥` in `SubterminalClass (vertexCarrier Z.1) ≃ Opens (ULift Bool)`!
    have hCarry : vertexCarrier Z.1 = (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1}) := by
      dsimp only [Z, vertexCarrier, toposVertex]
      rw [Equiv.apply_symm_apply]; rfl
    have hNe : (⊤ : Opens (ULift.{1} Bool)) ≠ ⊥ := by
      intro h
      have hmem : ULift.up true ∈ (⊥ : Opens (ULift.{1} Bool)) := h ▸ trivial
      exact hmem
    have hSubZ : Subsingleton (SubterminalClass (vertexCarrier Z.1)) :=
      @subsingleton_of_bot_eq_top _
        (subterminalClassFrame (isInfinityTopos_of_mem_rTop Z)).toPartialOrder
        (subterminalClassFrame (isInfinityTopos_of_mem_rTop Z)).toBoundedOrder
        hEval.symm
    have hSubShv : Subsingleton (SubterminalClass (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1})) := by
      have hTrans : ∀ (A : SSet.{1}) (_ : A = (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1})),
          Subsingleton (SubterminalClass A) →
          Subsingleton (SubterminalClass (sheavesOfSpace (ULift.{1} Bool) spaces.{0} : SSet.{1})) := by
        rintro _ rfl h; exact h
      exact hTrans (vertexCarrier Z.1) hCarry hSubZ
    have hIso := opensOrderIsoSubterminalClass (ULift.{1} Bool)
    exact hNe (hIso.injective (hSubShv.elim (hIso ⊤) (hIso ⊥)))
  exact ⟨g₁, g₂, fun h ↦ hProjNe (congrArg (· ≫ pFst) h), hProjNe⟩

/-! ### 4. Negative Control: `ℚ` and `ULift ℚ` Are Hausdorff Yet Not Locally Compact -/

private theorem dvd_two_of_dvd_sq {m : ℕ} (h : 2 ∣ m ^ 2) : 2 ∣ m := by
  obtain ⟨k, hk⟩ := h
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t, by omega⟩
  · exfalso
    have h1 : (2 * t + 1) ^ 2 = 2 * (2 * t * t + 2 * t) + 1 := by ring
    omega

private theorem rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro hr
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  have hRat : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    have hr' : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 2 := by
      simpa [Rat.num_div_den] using hr
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden0)] at hr'
    exact hr'
  have hInt : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hRat
  have hNat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have := congrArg Int.natAbs hInt
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have hEvenA : 2 ∣ r.num.natAbs := dvd_two_of_dvd_sq ⟨r.den ^ 2, hNat⟩
  obtain ⟨c, hc⟩ := hEvenA
  have hNatB : r.den ^ 2 = 2 * c ^ 2 := by
    have h4 : 4 * c ^ 2 = 2 * r.den ^ 2 := by
      calc 4 * c ^ 2 = (2 * c) ^ 2 := by ring
        _ = r.num.natAbs ^ 2 := by rw [← hc]
        _ = 2 * r.den ^ 2 := hNat
    omega
  have hEvenB : 2 ∣ r.den := dvd_two_of_dvd_sq ⟨c ^ 2, hNatB⟩
  have hGcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨c, hc⟩ hEvenB
  rw [r.reduced] at hGcd
  omega

/-- Negative control: `ℚ` and `ULift.{1} ℚ` are Hausdorff yet fail `IsLocallyCompactHTT`,
confirming that the local compactness hypothesis on the first factor `X` in HTT Proposition
7.3.1.11 is non-vacuous. -/
example : T2Space ℚ ∧ ¬ IsLocallyCompactHTT ℚ ∧ ¬ IsLocallyCompactHTT (ULift.{1} ℚ) := by
  have hNotRat : ¬ IsLocallyCompactHTT ℚ := by
    intro hLC
    obtain ⟨K, hKc, _, V, hVo, h0V, hVK⟩ := hLC Set.univ isOpen_univ (0 : ℚ) trivial
    obtain ⟨a, b, ⟨ha0, h0b⟩, hIooV⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hVo.mem_nhds h0V)
    obtain ⟨N, hNb⟩ := exists_nat_gt (2 / b)
    have hNpos : (0 : ℚ) < N := lt_trans (div_pos (by norm_num) h0b) hNb
    have h2N : (2 : ℚ) / N < b := (div_lt_iff₀ hNpos).2 <| by
      have := (div_lt_iff₀ h0b).1 hNb
      linarith
    let U : ℕ → Set ℚ := fun m ↦
      {q : ℚ | ((N : ℚ) * q) ^ 2 < 2 - 1 / ((m : ℚ) + 1) ∨
        2 + 1 / ((m : ℚ) + 1) < ((N : ℚ) * q) ^ 2}
    have hUo : ∀ m, IsOpen (U m) := fun m ↦ by
      have hCont : Continuous (fun q : ℚ ↦ ((N : ℚ) * q) ^ 2) :=
        (continuous_const.mul continuous_id).pow 2
      exact (isOpen_Iio.preimage hCont).union (isOpen_Ioi.preimage hCont)
    have hCover : K ⊆ ⋃ m, U m := by
      intro q _
      have hne : ((N : ℚ) * q) ^ 2 ≠ 2 := rat_sq_ne_two ((N : ℚ) * q)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 - ((N : ℚ) * q) ^ 2))
        refine mem_iUnion.2 ⟨m, Or.inl ?_⟩
        have hpos : (0 : ℚ) < 2 - ((N : ℚ) * q) ^ 2 := sub_pos.2 hlt
        have hm' : 1 / (2 - ((N : ℚ) * q) ^ 2) < (m : ℚ) + 1 := lt_trans hm (by linarith)
        have h1 : 1 / ((m : ℚ) + 1) < 2 - ((N : ℚ) * q) ^ 2 :=
          (div_lt_iff₀ (by positivity)).2 <| by
            have := (div_lt_iff₀ hpos).1 hm'
            linarith
        linarith
      · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (((N : ℚ) * q) ^ 2 - 2))
        refine mem_iUnion.2 ⟨m, Or.inr ?_⟩
        have hpos : (0 : ℚ) < ((N : ℚ) * q) ^ 2 - 2 := sub_pos.2 hgt
        have hm' : 1 / (((N : ℚ) * q) ^ 2 - 2) < (m : ℚ) + 1 := lt_trans hm (by linarith)
        have h1 : 1 / ((m : ℚ) + 1) < ((N : ℚ) * q) ^ 2 - 2 :=
          (div_lt_iff₀ (by positivity)).2 <| by
            have := (div_lt_iff₀ hpos).1 hm'
            linarith
        linarith
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hUo hCover
    let M : ℕ := t.sup id
    let k : ℕ := 8 * (M + 1)
    let p : ℕ := Nat.sqrt (2 * k ^ 2)
    have hp_le : p ^ 2 ≤ 2 * k ^ 2 := by rw [sq]; exact Nat.sqrt_le (2 * k ^ 2)
    have h2_lt : 2 * k ^ 2 < (p + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt (2 * k ^ 2); nlinarith
    have hq_pos : (0 : ℚ) < (p : ℚ) / (k * N) := by
      have hkpos : 0 < k := by positivity
      have hppos : 0 < p := Nat.sqrt_pos.2 (by nlinarith)
      positivity
    have hq_lt : (p : ℚ) / (k * N) < b := by
      have hkpos : (0 : ℚ) < k := by positivity
      have hp_lt_2k : (p : ℚ) < 2 * k := by
        have h1 : (p : ℚ) ^ 2 ≤ 2 * (k : ℚ) ^ 2 := by exact_mod_cast hp_le
        nlinarith
      have hdiv : (p : ℚ) / (k * N) < 2 / N := by
        rw [div_lt_div_iff₀ (by positivity) hNpos]
        nlinarith
      exact lt_trans hdiv h2N
    let q₀ : ℚ := (p : ℚ) / (k * N)
    have hq₀K : q₀ ∈ K := hVK (hIooV ⟨lt_trans ha0 hq_pos, hq_lt⟩)
    obtain ⟨m, hm, hq₀Um⟩ := mem_iUnion₂.1 (ht hq₀K)
    have hmM : m ≤ M := Finset.le_sup (f := id) hm
    have hNq₀ : (N : ℚ) * q₀ = (p : ℚ) / k := by
      dsimp only [q₀]; field_simp [hNpos.ne']
    have hSq_le : ((N : ℚ) * q₀) ^ 2 ≤ 2 := by
      rw [hNq₀, div_pow]
      have hkpos : (0 : ℚ) < (k : ℚ) ^ 2 := by positivity
      rw [div_le_iff₀ hkpos]
      exact_mod_cast hp_le
    have hSq_gt : 2 - 1 / ((m : ℚ) + 1) < ((N : ℚ) * q₀) ^ 2 := by
      rw [hNq₀, div_pow]
      have hkpos : (0 : ℚ) < k := by positivity
      have h2k : 2 * (k : ℚ) ^ 2 < ((p : ℚ) + 1) ^ 2 := by exact_mod_cast h2_lt
      have hp_le_2k : (p : ℚ) ≤ 2 * k := by
        have h1 : (p : ℚ) ^ 2 ≤ 2 * (k : ℚ) ^ 2 := by exact_mod_cast hp_le
        nlinarith
      have hGap : 2 - ((p : ℚ) ^ 2 / (k : ℚ) ^ 2) < 5 / (k : ℚ) := by
        have hk2 : (0 : ℚ) < (k : ℚ) ^ 2 := by positivity
        have hmul : (2 - (p : ℚ) ^ 2 / (k : ℚ) ^ 2) * (k : ℚ) ^ 2 < (5 / (k : ℚ)) * (k : ℚ) ^ 2 := by
          have hlhs : (2 - (p : ℚ) ^ 2 / (k : ℚ) ^ 2) * (k : ℚ) ^ 2 = 2 * (k : ℚ) ^ 2 - (p : ℚ) ^ 2 := by
            field_simp [hkpos.ne']
          have hrhs : (5 / (k : ℚ)) * (k : ℚ) ^ 2 = 5 * (k : ℚ) := by
            field_simp [hkpos.ne']
          rw [hlhs, hrhs]
          nlinarith
        exact lt_of_mul_lt_mul_right hmul hk2.le
      have h5k : (5 : ℚ) / k ≤ 1 / ((m : ℚ) + 1) := by
        rw [div_le_div_iff₀ hkpos (by positivity)]
        have hmM' : (m : ℚ) ≤ M := by exact_mod_cast hmM
        have hk_eq : (k : ℚ) = 8 * ((M : ℚ) + 1) := by push_cast [k]; ring
        linarith
      linarith
    rcases hq₀Um with hlt | hgt
    · linarith
    · have : (0 : ℚ) < 1 / ((m : ℚ) + 1) := by positivity
      linarith
  refine ⟨inferInstance, hNotRat, fun hUL ↦ hNotRat ?_⟩
  intro U hUo x hxU
  obtain ⟨K, hK, hKsub, V, hVo, hxV, hVK⟩ :=
    hUL (ULift.down ⁻¹' U) (hUo.preimage continuous_uliftDown) (ULift.up x) hxU
  refine ⟨ULift.down '' K, hK.image continuous_uliftDown, ?_, ULift.up ⁻¹' V,
    hVo.preimage continuous_uliftUp, hxV, ?_⟩
  · rintro _ ⟨y, hyK, rfl⟩; exact hKsub hyK
  · intro z hzV; exact ⟨ULift.up z, hVK hzV, rfl⟩

end

end LocallyCompactProductToposPullbackExamples
