import HigherToposTheory.Chapter4.RightAnodynePushoutGluing
import HigherToposTheory.Chapter2.UndercategoryFibers

/-!
# Moving Examples and Negative Controls for HTT Corollary 4.1.2.3

Concrete non-constant, non-isomorphism witnesses for
`HigherToposTheory.Chapter4.RightAnodynePushoutGluing`:

1. **Moving positive example 1 (2-simplex spine gluing, pullback-square criterion):**
   - `A = Δ[0]`, `A' = A'' = Δ[1]`, `u = d⁰`, `a = d¹` (so `P_A = Δ[1] ⨿_{Δ[0]} Δ[1]` is the spine
     `0 → 1 → 2`).
   - `B = Δ[1]`, `B' = B'' = Δ[2]`, `v = d¹`, `b = d²` (so `P_B = Δ[2] ⨿_{Δ[1]} Δ[2]`).
   - `f = d⁰ : Δ[0] ↪ Δ[1]`, `f' = f'' = d⁰ : Δ[1] ↪ Δ[2]`: all three vertical maps are strict
     non-isomorphism right anodyne inclusions, and all four span legs are non-isomorphism
     monomorphisms.
   - The left square is a pullback (`IsPullback u f f' v`), so `mono_of_isPushout_of_isPullback`
     yields `Mono φ`, `isRightAnodyne_of_isPushout_of_isRightAnodyne_of_isPullback` yields
     `IsRightAnodyne φ`, `contravariantTrivialCofibration_of_isPushout_of_isRightAnodyne_of_isPullback`
     yields a contravariant trivial cofibration in `Over P_B`, and `¬ IsIso φ` holds.
2. **Moving positive example 2 (non-monic right span leg `b`):**
   - Keeps the same left pullback square and replaces the right span by `a = 𝟙 Δ[0]`,
     `b = const_1 : Δ[1] ⟶ Δ[1]` (`¬ Mono b`), and `f'' = d⁰ : Δ[0] ↪ Δ[1]` (non-iso right anodyne),
     confirming that `Mono a` and `Mono b` are not needed.
3. **Moving positive example 3 (dual left-anodyne pullback-square gluing):**
   - Applies `isLeftAnodyne_of_isPushout_of_isLeftAnodyne_of_isPullback` to the opposite diagram of
     Example 1 via `SSet.opFunctor`, yielding a non-isomorphism left anodyne pushout comparison map.
4. **Strengthened source erratum control (all four span legs monomorphisms):**
   - Exercises `HigherToposTheory.exists_isPushout_mono_allLegs_isRightAnodyne_not_isRightAnodyne`,
     exhibiting a diagram where `u, a, v, b` are all monomorphisms and `f, f', f''` are right
     anodyne, so `φ` is a contravariant equivalence in `Over P_B`, yet the left square is not a
     pullback and `φ` is neither a monomorphism nor right anodyne.
-/

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

namespace RightAnodynePushoutGluingExamples

private lemma isRightAnodyne_d0_one :
    HigherToposTheory.IsRightAnodyne (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :=
  (HigherToposTheory.isCofinal_iff_isRightAnodyne_of_mono _).1
    HigherToposTheory.isCofinal_terminalEndpoint

private lemma isRightAnodyne_d0_two :
    HigherToposTheory.IsRightAnodyne (SSet.stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) := by
  let d0₁ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  let d0₂ : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (0 : Fin 3)
  have hcomp : d0₁ ≫ d0₂ =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 2)) := by
    apply SSet.yonedaEquiv.injective
    ext i
    fin_cases i
    rfl
  have hlast : HigherToposTheory.IsRightAnodyne (d0₁ ≫ d0₂) := by
    rw [hcomp]
    exact HigherToposTheory.isRightAnodyne_const_stdSimplex_last 2
  exact HigherToposTheory.isRightAnodyne_of_comp isRightAnodyne_d0_one hlast

/-- The left square `(u = d⁰ : Δ[0] ↪ Δ[1], f = d⁰ : Δ[0] ↪ Δ[1], f' = d⁰ : Δ[1] ↪ Δ[2],
v = d¹ : Δ[1] ↪ Δ[2])` is a pullback square in `SSet.{0}`: the edges `{1, 2}` and `{0, 2}` of
`Δ[2]` intersect precisely at the terminal vertex `{2}`. -/
private lemma isPullback_d0_d0_d0_d1 :
    IsPullback
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1])
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1])
      (SSet.stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2])
      (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]) := by
  let d0₁ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  let d0₂ : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (0 : Fin 3)
  let d1₂ : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (1 : Fin 3)
  have hw : d0₁ ≫ d0₂ = d0₁ ≫ d1₂ := by
    apply SSet.yonedaEquiv.injective
    ext i
    fin_cases i
    rfl
  have hcheck : ∀ {W : SSet.{0}} (g₁ g₂ : W ⟶ Δ[1]), g₁ ≫ d0₂ = g₂ ≫ d1₂ →
      SSet.stdSimplex.isTerminalObj₀.from W ≫ d0₁ = g₁ ∧
      SSet.stdSimplex.isTerminalObj₀.from W ≫ d0₁ = g₂ := by
    intro W g₁ g₂ hg
    have hpt : ∀ (n : ℕ) (w : W _⦋n⦌) (i : Fin (n + 1)),
        (g₁.app (Opposite.op ⦋n⦌) w).down.toOrderHom i = 1 ∧
        (g₂.app (Opposite.op ⦋n⦌) w).down.toOrderHom i = 1 := by
      intro n w i
      have heq := congrArg (fun x : (Δ[2] : SSet.{0}) _⦋n⦌ ↦ x.down.toOrderHom i)
        (ConcreteCategory.congr_hom (congrArg (fun (m : W ⟶ Δ[2]) ↦ m.app (Opposite.op ⦋n⦌)) hg) w)
      change (SimplexCategory.δ (0 : Fin 3)).toOrderHom
          ((g₁.app (Opposite.op ⦋n⦌) w).down.toOrderHom i) =
        (SimplexCategory.δ (1 : Fin 3)).toOrderHom
          ((g₂.app (Opposite.op ⦋n⦌) w).down.toOrderHom i) at heq
      generalize (g₁.app (Opposite.op ⦋n⦌) w).down.toOrderHom i = a at heq ⊢
      generalize (g₂.app (Opposite.op ⦋n⦌) w).down.toOrderHom i = b at heq ⊢
      fin_cases a <;> fin_cases b <;> simp_all [SimplexCategory.δ]
    constructor
    · apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro w
      apply SSet.stdSimplex.ext
      intro i
      exact (hpt n w i).1.symm
    · apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro w
      apply SSet.stdSimplex.ext
      intro i
      exact (hpt n w i).2.symm
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ SSet.stdSimplex.isTerminalObj₀.from s.pt)
    (fun s ↦ (hcheck s.fst s.snd s.condition).1)
    (fun s ↦ (hcheck s.fst s.snd s.condition).2)
    (fun s m _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩

/-! ### Moving positive example 1: 2-simplex spine gluing -/

example :
    ∃ (PA PB : SSet.{0}) (φ : PA ⟶ PB),
      Mono φ ∧ HigherToposTheory.IsRightAnodyne φ ∧
      (HigherToposTheory.contravariantCofibrations PB ⊓
        HigherToposTheory.contravariantHEquivalences PB)
          (Over.homMk φ (Category.comp_id φ) : Over.mk φ ⟶ Over.mk (𝟙 PB)) ∧
      ¬ IsIso φ := by
  let u : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  let a : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)
  let v : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (1 : Fin 3)
  let b : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (2 : Fin 3)
  let f : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  let f' : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (0 : Fin 3)
  let f'' : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (0 : Fin 3)
  let PA : SSet.{0} := pushout u a
  let PB : SSet.{0} := pushout v b
  have ha : a ≫ f'' = f ≫ b := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  have hpb : IsPullback u f f' v := isPullback_d0_d0_d0_d1
  let φ : PA ⟶ PB := pushout.desc (f' ≫ pushout.inl v b) (f'' ≫ pushout.inr v b) (by
    rw [← Category.assoc, hpb.w, Category.assoc, pushout.condition, ← Category.assoc, ← ha,
      Category.assoc])
  have hPO_A : IsPushout u a (pushout.inl u a) (pushout.inr u a) := IsPushout.of_hasPushout u a
  have hPO_B : IsPushout v b (pushout.inl v b) (pushout.inr v b) := IsPushout.of_hasPushout v b
  have hl : pushout.inl u a ≫ φ = f' ≫ pushout.inl v b := pushout.inl_desc _ _ _
  have hr : pushout.inr u a ≫ φ = f'' ≫ pushout.inr v b := pushout.inr_desc _ _ _
  have hMono : Mono φ :=
    HigherToposTheory.mono_of_isPushout_of_isPullback hPO_A hPO_B φ hpb ha hl hr
  have hRA : HigherToposTheory.IsRightAnodyne φ :=
    HigherToposTheory.isRightAnodyne_of_isPushout_of_isRightAnodyne_of_isPullback
      hPO_A hPO_B φ hpb ha hl hr isRightAnodyne_d0_one isRightAnodyne_d0_two isRightAnodyne_d0_two
  have hTC :
      (HigherToposTheory.contravariantCofibrations PB ⊓
        HigherToposTheory.contravariantHEquivalences PB)
          (Over.homMk φ (Category.comp_id φ) : Over.mk φ ⟶ Over.mk (𝟙 PB)) :=
    ⟨(HigherToposTheory.contravariantCofibrations_iff _).2 hMono,
      HigherToposTheory.contravariantHEquivalences_of_isPushout_of_isRightAnodyne
        hPO_A hPO_B φ hpb.w ha hl hr
        isRightAnodyne_d0_one isRightAnodyne_d0_two isRightAnodyne_d0_two⟩
  have _hTC_over :=
    HigherToposTheory.contravariantTrivialCofibration_of_isPushout_of_isRightAnodyne_of_isPullback
      hPO_A hPO_B φ (SSet.stdSimplex.isTerminalObj₀.from PB) hpb ha hl hr
      isRightAnodyne_d0_one isRightAnodyne_d0_two isRightAnodyne_d0_two
  -- Prove `¬ IsIso φ` by separating vertex `0` of `B'` from the entire image of `φ`.
  have hNotIso : ¬ IsIso φ := by
    intro hIso
    let s : (Δ[2] : SSet.{0}) ⟶ Δ[1] :=
      SSet.stdSimplex.map (SimplexCategory.mkHom ⟨fun i ↦ if i.val = 0 then 0 else 1, by decide⟩)
    have hvs : v ≫ s = b ≫ s := by
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
    let sep : PB ⟶ (Δ[1] : SSet.{0}) := pushout.desc s s hvs
    let const1 : PB ⟶ (Δ[1] : SSet.{0}) :=
      SSet.stdSimplex.isTerminalObj₀.from PB ≫ SSet.stdSimplex.δ (0 : Fin 2)
    have hφ_sep : φ ≫ sep = φ ≫ const1 := by
      apply pushout.hom_ext
      · rw [← Category.assoc, hl, Category.assoc, pushout.inl_desc]
        rw [← Category.assoc, hl, Category.assoc]
        apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
      · rw [← Category.assoc, hr, Category.assoc, pushout.inr_desc]
        rw [← Category.assoc, hr, Category.assoc]
        apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
    have hsep_eq : sep = const1 := (cancel_epi φ).1 hφ_sep
    let v0 : (Δ[0] : SSet.{0}) ⟶ Δ[2] :=
      SSet.stdSimplex.map (SimplexCategory.mkHom ⟨fun _ ↦ 0, by decide⟩)
    have hv0 := congrArg (fun m : PB ⟶ Δ[1] ↦
      (SSet.yonedaEquiv (v0 ≫ pushout.inl v b ≫ m)).down.toOrderHom 0) hsep_eq
    have hL : (SSet.yonedaEquiv (v0 ≫ pushout.inl v b ≫ sep)).down.toOrderHom 0 = (0 : Fin 2) := by
      rw [pushout.inl_desc]; rfl
    have hR : (SSet.yonedaEquiv (v0 ≫ pushout.inl v b ≫ const1)).down.toOrderHom 0 = (1 : Fin 2) := by
      have hconst : v0 ≫ pushout.inl v b ≫ const1 = SSet.stdSimplex.δ (0 : Fin 2) := by
        dsimp only [const1]
        rw [← Category.assoc, ← Category.assoc,
          SSet.stdSimplex.isTerminalObj₀.hom_ext
            ((v0 ≫ pushout.inl v b) ≫ SSet.stdSimplex.isTerminalObj₀.from PB) (𝟙 Δ[0]),
          Category.id_comp]
      rw [hconst]; rfl
    rw [hL, hR] at hv0
    exact absurd hv0 (by decide)
  exact ⟨PA, PB, φ, hMono, hRA, hTC, hNotIso⟩

/-! ### Moving positive example 2: non-monic right span leg `b` -/

example :
    ∃ (A A' A'' PA B B' B'' PB : SSet.{0})
      (u : A ⟶ A') (a : A ⟶ A'') (lA : A' ⟶ PA) (rA : A'' ⟶ PA)
      (v : B ⟶ B') (b : B ⟶ B'') (lB : B' ⟶ PB) (rB : B'' ⟶ PB)
      (f : A ⟶ B) (f' : A' ⟶ B') (f'' : A'' ⟶ B'') (φ : PA ⟶ PB),
      IsPushout u a lA rA ∧ IsPushout v b lB rB ∧
      Mono u ∧ Mono v ∧ ¬ Mono b ∧
      IsPullback u f f' v ∧ a ≫ f'' = f ≫ b ∧
      lA ≫ φ = f' ≫ lB ∧ rA ≫ φ = f'' ≫ rB ∧
      HigherToposTheory.IsRightAnodyne f ∧ HigherToposTheory.IsRightAnodyne f' ∧
      HigherToposTheory.IsRightAnodyne f'' ∧
      Mono φ ∧ HigherToposTheory.IsRightAnodyne φ := by
  let u : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  let a : (Δ[0] : SSet.{0}) ⟶ Δ[0] := 𝟙 Δ[0]
  let v : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (1 : Fin 3)
  let b : (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
    SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.stdSimplex.δ (0 : Fin 2)
  let f : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  let f' : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (0 : Fin 3)
  let f'' : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  let PA : SSet.{0} := pushout u a
  let PB : SSet.{0} := pushout v b
  have ha : a ≫ f'' = f ≫ b := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  have hpb : IsPullback u f f' v := isPullback_d0_d0_d0_d1
  have hNotMono_b : ¬ Mono b := by
    intro hMb
    have heq : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ b =
        SSet.stdSimplex.δ (0 : Fin 2) ≫ b := by
      dsimp only [b]
      rw [← Category.assoc, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext
          (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[1])
          (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.isTerminalObj₀.from Δ[1])]
    have h01 := (cancel_mono b).1 heq
    have hval := congrArg (fun m : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
      (SSet.yonedaEquiv m).down.toOrderHom 0) h01
    change (0 : Fin 2) = (1 : Fin 2) at hval
    exact absurd hval (by decide)
  let φ : PA ⟶ PB := pushout.desc (f' ≫ pushout.inl v b) (f'' ≫ pushout.inr v b) (by
    rw [← Category.assoc, hpb.w, Category.assoc, pushout.condition, ← Category.assoc, ← ha,
      Category.assoc])
  have hPO_A : IsPushout u a (pushout.inl u a) (pushout.inr u a) := IsPushout.of_hasPushout u a
  have hPO_B : IsPushout v b (pushout.inl v b) (pushout.inr v b) := IsPushout.of_hasPushout v b
  have hl : pushout.inl u a ≫ φ = f' ≫ pushout.inl v b := pushout.inl_desc _ _ _
  have hr : pushout.inr u a ≫ φ = f'' ≫ pushout.inr v b := pushout.inr_desc _ _ _
  exact ⟨Δ[0], Δ[1], Δ[0], PA, Δ[1], Δ[2], Δ[1], PB,
    u, a, pushout.inl u a, pushout.inr u a,
    v, b, pushout.inl v b, pushout.inr v b,
    f, f', f'', φ,
    hPO_A, hPO_B, inferInstance, inferInstance, hNotMono_b,
    hpb, ha, hl, hr,
    isRightAnodyne_d0_one, isRightAnodyne_d0_two, isRightAnodyne_d0_one,
    HigherToposTheory.mono_of_isPushout_of_isPullback hPO_A hPO_B φ hpb ha hl hr,
    HigherToposTheory.isRightAnodyne_of_isPushout_of_isRightAnodyne_of_isPullback
      hPO_A hPO_B φ hpb ha hl hr
      isRightAnodyne_d0_one isRightAnodyne_d0_two isRightAnodyne_d0_one⟩

/-! ### Moving positive example 3: dual left-anodyne pullback-square gluing -/

example :
    ∃ (PA PB : SSet.{0}) (φ : PA ⟶ PB),
      Mono φ ∧ HigherToposTheory.IsLeftAnodyne φ ∧ ¬ IsIso φ := by
  have : SSet.opFunctor.{0}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let u0 : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  let a0 : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)
  let v0 : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (1 : Fin 3)
  let b0 : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (2 : Fin 3)
  let f0 : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)
  let f0' : (Δ[1] : SSet.{0}) ⟶ Δ[2] := SSet.stdSimplex.δ (0 : Fin 3)
  have ha0 : a0 ≫ f0' = f0 ≫ b0 := by
    apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl
  have hpb0 : IsPullback u0 f0 f0' v0 := isPullback_d0_d0_d0_d1
  let PA0 : SSet.{0} := pushout u0 a0
  let PB0 : SSet.{0} := pushout v0 b0
  let φ0 : PA0 ⟶ PB0 := pushout.desc (f0' ≫ pushout.inl v0 b0) (f0' ≫ pushout.inr v0 b0) (by
    rw [← Category.assoc, hpb0.w, Category.assoc, pushout.condition, ← Category.assoc, ← ha0,
      Category.assoc])
  have hPO_A : IsPushout (SSet.opFunctor.map u0) (SSet.opFunctor.map a0)
      (SSet.opFunctor.map (pushout.inl u0 a0)) (SSet.opFunctor.map (pushout.inr u0 a0)) :=
    (IsPushout.of_hasPushout u0 a0).map SSet.opFunctor
  have hPO_B : IsPushout (SSet.opFunctor.map v0) (SSet.opFunctor.map b0)
      (SSet.opFunctor.map (pushout.inl v0 b0)) (SSet.opFunctor.map (pushout.inr v0 b0)) :=
    (IsPushout.of_hasPushout v0 b0).map SSet.opFunctor
  have hpb : IsPullback (SSet.opFunctor.map u0) (SSet.opFunctor.map f0)
      (SSet.opFunctor.map f0') (SSet.opFunctor.map v0) := hpb0.map SSet.opFunctor
  have op_ra_to_la : ∀ {X Y : SSet.{0}} (g : X ⟶ Y),
      HigherToposTheory.IsRightAnodyne g →
      HigherToposTheory.IsLeftAnodyne (SSet.opFunctor.map g) := by
    intro X Y g hg
    rw [HigherToposTheory.isLeftAnodyne_iff_op_isRightAnodyne,
      HigherToposTheory.isRightAnodyne_iff_rightAnodyneExtensions]
    let iso : Arrow.mk g ≅ Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map g)) :=
      Arrow.isoMk (SSet.opEquivalence.unitIso.app X) (SSet.opEquivalence.unitIso.app Y)
        (SSet.opEquivalence.unitIso.hom.naturality g)
    exact (LeanFormalizations.Quasicategories.rightFibrations.llp.arrow_mk_iso_iff iso).1
      ((HigherToposTheory.isRightAnodyne_iff_rightAnodyneExtensions g).1 hg)
  have hf_la : HigherToposTheory.IsLeftAnodyne (SSet.opFunctor.map f0) :=
    op_ra_to_la f0 isRightAnodyne_d0_one
  have hf'_la : HigherToposTheory.IsLeftAnodyne (SSet.opFunctor.map f0') :=
    op_ra_to_la f0' isRightAnodyne_d0_two
  have hLA : HigherToposTheory.IsLeftAnodyne (SSet.opFunctor.map φ0) :=
    HigherToposTheory.isLeftAnodyne_of_isPushout_of_isLeftAnodyne_of_isPullback
      hPO_A hPO_B (SSet.opFunctor.map φ0) hpb
      (by rw [← Functor.map_comp, ← Functor.map_comp, ha0])
      (by rw [← Functor.map_comp, ← Functor.map_comp, pushout.inl_desc])
      (by rw [← Functor.map_comp, ← Functor.map_comp, pushout.inr_desc])
      hf_la hf'_la hf'_la
  have hNotIso : ¬ IsIso (SSet.opFunctor.map φ0) := by
    intro hIso
    have hIso0 : IsIso φ0 := isIso_of_reflects_iso φ0 SSet.opFunctor
    let s : (Δ[2] : SSet.{0}) ⟶ Δ[1] :=
      SSet.stdSimplex.map (SimplexCategory.mkHom ⟨fun i ↦ if i.val = 0 then 0 else 1, by decide⟩)
    have hvs : v0 ≫ s = b0 ≫ s := by
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
    let sep : PB0 ⟶ (Δ[1] : SSet.{0}) := pushout.desc s s hvs
    let const1 : PB0 ⟶ (Δ[1] : SSet.{0}) :=
      SSet.stdSimplex.isTerminalObj₀.from PB0 ≫ SSet.stdSimplex.δ (0 : Fin 2)
    have hφ_sep : φ0 ≫ sep = φ0 ≫ const1 := by
      apply pushout.hom_ext
      · rw [← Category.assoc, pushout.inl_desc, Category.assoc, pushout.inl_desc]
        rw [← Category.assoc, pushout.inl_desc, Category.assoc]
        apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
      · rw [← Category.assoc, pushout.inr_desc, Category.assoc, pushout.inr_desc]
        rw [← Category.assoc, pushout.inr_desc, Category.assoc]
        apply SSet.yonedaEquiv.injective; ext i; fin_cases i <;> rfl
    have hsep_eq : sep = const1 := (cancel_epi φ0).1 hφ_sep
    let v_zero : (Δ[0] : SSet.{0}) ⟶ Δ[2] :=
      SSet.stdSimplex.map (SimplexCategory.mkHom ⟨fun _ ↦ 0, by decide⟩)
    have hv0 := congrArg (fun m : PB0 ⟶ Δ[1] ↦
      (SSet.yonedaEquiv (v_zero ≫ pushout.inl v0 b0 ≫ m)).down.toOrderHom 0) hsep_eq
    have hL : (SSet.yonedaEquiv (v_zero ≫ pushout.inl v0 b0 ≫ sep)).down.toOrderHom 0 = (0 : Fin 2) := by
      rw [pushout.inl_desc]; rfl
    have hR : (SSet.yonedaEquiv (v_zero ≫ pushout.inl v0 b0 ≫ const1)).down.toOrderHom 0 = (1 : Fin 2) := by
      have hconst : v_zero ≫ pushout.inl v0 b0 ≫ const1 = SSet.stdSimplex.δ (0 : Fin 2) := by
        dsimp only [const1]
        rw [← Category.assoc, ← Category.assoc,
          SSet.stdSimplex.isTerminalObj₀.hom_ext
            ((v_zero ≫ pushout.inl v0 b0) ≫ SSet.stdSimplex.isTerminalObj₀.from PB0) (𝟙 Δ[0]),
          Category.id_comp]
      rw [hconst]; rfl
    rw [hL, hR] at hv0
    exact absurd hv0 (by decide)
  exact ⟨SSet.opFunctor.obj PA0, SSet.opFunctor.obj PB0, SSet.opFunctor.map φ0,
    HigherToposTheory.mono_of_isLeftAnodyne hLA, hLA, hNotIso⟩

/-! ### Strengthened source erratum witness (all four span legs monomorphisms) -/

example :
    ∃ (A A' A'' PA B B' B'' PB : SSet.{0})
      (u : A ⟶ A') (a : A ⟶ A'') (lA : A' ⟶ PA) (rA : A'' ⟶ PA)
      (v : B ⟶ B') (b : B ⟶ B'') (lB : B' ⟶ PB) (rB : B'' ⟶ PB)
      (f : A ⟶ B) (f' : A' ⟶ B') (f'' : A'' ⟶ B'') (φ : PA ⟶ PB),
      IsPushout u a lA rA ∧ IsPushout v b lB rB ∧
      Mono u ∧ Mono a ∧ Mono v ∧ Mono b ∧
      u ≫ f' = f ≫ v ∧ a ≫ f'' = f ≫ b ∧
      lA ≫ φ = f' ≫ lB ∧ rA ≫ φ = f'' ≫ rB ∧
      HigherToposTheory.IsRightAnodyne f ∧ HigherToposTheory.IsRightAnodyne f' ∧
      HigherToposTheory.IsRightAnodyne f'' ∧
      HigherToposTheory.contravariantHEquivalences PB
        (Over.homMk φ (Category.comp_id φ) : Over.mk φ ⟶ Over.mk (𝟙 PB)) ∧
      ¬ IsPullback u f f' v ∧ ¬ Mono φ ∧ ¬ HigherToposTheory.IsRightAnodyne φ :=
  HigherToposTheory.exists_isPushout_mono_allLegs_isRightAnodyne_not_isRightAnodyne.{0}

end RightAnodynePushoutGluingExamples
