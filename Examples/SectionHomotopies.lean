import HigherToposTheory.Chapter2.SectionHomotopies

/-!
# Moving Examples and Negative Controls for HTT Proposition 2.1.2.11

Concrete witnesses exercising `HigherToposTheory.Chapter2.SectionHomotopies`:

1. **Moving left-anodyne witness (non-constant base `nerve (ULift (Fin 2))`, varying fibers):**
   The monotone projection `Fin 3 → Fin 2` sending `0 ↦ 0, 1 ↦ 1, 2 ↦ 1` has
   fiber `{0}` over `0` and fiber `{1, 2}` over `1`. The section `sL : 0 ↦ 0, 1 ↦ 1`
   admits a fiberwise simplicial homotopy from `pL ≫ sL` to `𝟙` fixing `sL`, so
   `isLeftAnodyne_of_section_fixedHomotopy` gives `IsLeftAnodyne sL`.
   A negative control proves `¬ IsRightAnodyne sL`.
2. **Moving right-anodyne witness (non-constant base `nerve (ULift (Fin 2))`, varying fibers):**
   The monotone projection `0 ↦ 0, 1 ↦ 0, 2 ↦ 1` has fiber `{0, 1}` over `0` and
   fiber `{2}` over `1`. The section `sR : 0 ↦ 1, 1 ↦ 2` admits a fiberwise
   simplicial homotopy from `𝟙` to `pR ≫ sR` fixing `sR`, so
   `isRightAnodyne_of_section_fixedHomotopy` gives `IsRightAnodyne sR`.
   A negative control proves `¬ IsLeftAnodyne sR` using that `sR` is itself a
   non-surjective left fibration.
3. **Non-constant base counterexamples to the literal printed statement:**
   Crossing `exists_fiberwiseHomotopy_section_not_leftAnodyne` and
   `exists_fiberwiseHomotopy_section_not_rightAnodyne` with `Δ[1]` produces
   fiberwise homotopies over the non-constant base `Δ[1]` whose sections are
   neither left anodyne nor right anodyne.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace SectionHomotopiesExamples

noncomputable section

private abbrev Base := ULift.{0} (Fin 2)
private abbrev Total := ULift.{0} (Fin 3)

private def pLFunctor : Total ⥤ Base where
  obj x := ULift.up (if x.down = 0 then 0 else 1)
  map {x y} f := homOfLE (by
    have h : x.down ≤ y.down := leOfHom f
    fin_cases x <;> fin_cases y <;> simp at h ⊢)

private def sLFunctor : Base ⥤ Total where
  obj b := ULift.up (if b.down = 0 then 0 else 1)
  map {a b} f := homOfLE (by
    have h : a.down ≤ b.down := leOfHom f
    fin_cases a <;> fin_cases b <;> simp at h ⊢)

private def hLFunctor : Total × Base ⥤ Total where
  obj xt := ULift.up (if xt.2.down = 0 then (if xt.1.down = 0 then 0 else 1) else xt.1.down)
  map {a b} f := homOfLE (by
    have h1 : a.1.down ≤ b.1.down := leOfHom f.1
    have h2 : a.2.down ≤ b.2.down := leOfHom f.2
    rcases a with ⟨⟨a1⟩, ⟨a2⟩⟩
    rcases b with ⟨⟨b1⟩, ⟨b2⟩⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> simp at h1 h2 ⊢)

private def pRFunctor : Total ⥤ Base where
  obj x := ULift.up (if x.down = 2 then 1 else 0)
  map {x y} f := homOfLE (by
    have h : x.down ≤ y.down := leOfHom f
    fin_cases x <;> fin_cases y <;> simp at h ⊢)

private def sRFunctor : Base ⥤ Total where
  obj b := ULift.up (if b.down = 0 then 1 else 2)
  map {a b} f := homOfLE (by
    have h : a.down ≤ b.down := leOfHom f
    fin_cases a <;> fin_cases b <;> simp at h ⊢)

private def hRFunctor : Total × Base ⥤ Total where
  obj xt := ULift.up (if xt.2.down = 0 then xt.1.down else (if xt.1.down = 2 then 2 else 1))
  map {a b} f := homOfLE (by
    have h1 : a.1.down ≤ b.1.down := leOfHom f.1
    have h2 : a.2.down ≤ b.2.down := leOfHom f.2
    rcases a with ⟨⟨a1⟩, ⟨a2⟩⟩
    rcases b with ⟨⟨b1⟩, ⟨b2⟩⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> simp at h1 h2 ⊢)

private def nerveProd (C D : Type) [SmallCategory C] [SmallCategory D] :
    nerve C ⊗ nerve D ⟶ nerve (C × D) where
  app _ := ↾fun z => z.1.prod' z.2
  naturality _ _ _ := rfl

private abbrev pL : nerve Total ⟶ nerve Base := nerveMap pLFunctor
private abbrev sL : nerve Base ⟶ nerve Total := nerveMap sLFunctor
private def hL : nerve Total ⊗ (Δ[1] : SSet.{0}) ⟶ nerve Total :=
  (nerve Total ◁ (SSet.stdSimplex.isoNerve 1).hom) ≫ nerveProd Total Base ≫ nerveMap hLFunctor

private abbrev pR : nerve Total ⟶ nerve Base := nerveMap pRFunctor
private abbrev sR : nerve Base ⟶ nerve Total := nerveMap sRFunctor
private def hR : nerve Total ⊗ (Δ[1] : SSet.{0}) ⟶ nerve Total :=
  (nerve Total ◁ (SSet.stdSimplex.isoNerve 1).hom) ≫ nerveProd Total Base ≫ nerveMap hRFunctor

private theorem composableArrows_ext_poset {C : Type} [Preorder C] {n : ℕ}
    {x y : ComposableArrows C n} (hobj : ∀ i, x.obj i = y.obj i) : x = y :=
  ComposableArrows.ext hobj (fun _ _ => Subsingleton.elim _ _)

private theorem sL_comp_pL : sL ≫ pL = 𝟙 (nerve Base) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply composableArrows_ext_poset
  intro i
  change pLFunctor.obj (sLFunctor.obj (x.obj i)) = x.obj i
  generalize x.obj i = u
  rcases u with ⟨v⟩
  fin_cases v <;> rfl

private theorem hL_fiberwise : hL ≫ pL = fst (nerve Total) Δ[1] ≫ pL := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply composableArrows_ext_poset
  intro i
  change pLFunctor.obj (hLFunctor.obj (z.1.obj i, ULift.up (z.2 i))) = pLFunctor.obj (z.1.obj i)
  generalize z.1.obj i = u
  generalize z.2 i = t
  rcases u with ⟨v⟩
  fin_cases v <;> fin_cases t <;> rfl

private theorem ι₀_hL : SSet.ι₀ ≫ hL = pL ≫ sL := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply composableArrows_ext_poset
  intro i
  change hLFunctor.obj (x.obj i, ULift.up 0) = sLFunctor.obj (pLFunctor.obj (x.obj i))
  generalize x.obj i = u
  rcases u with ⟨v⟩
  fin_cases v <;> rfl

private theorem ι₁_hL : SSet.ι₁ ≫ hL = 𝟙 (nerve Total) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply composableArrows_ext_poset
  intro i
  change hLFunctor.obj (x.obj i, ULift.up 1) = x.obj i
  generalize x.obj i = u
  rcases u with ⟨v⟩
  fin_cases v <;> rfl

private theorem hL_fixes_sL :
    (sL ▷ (Δ[1] : SSet.{0})) ≫ hL = fst (nerve Base) Δ[1] ≫ sL := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply composableArrows_ext_poset
  intro i
  change hLFunctor.obj (sLFunctor.obj (z.1.obj i), ULift.up (z.2 i)) = sLFunctor.obj (z.1.obj i)
  generalize z.1.obj i = u
  generalize z.2 i = t
  rcases u with ⟨v⟩
  fin_cases v <;> fin_cases t <;> rfl

private theorem sR_comp_pR : sR ≫ pR = 𝟙 (nerve Base) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply composableArrows_ext_poset
  intro i
  change pRFunctor.obj (sRFunctor.obj (x.obj i)) = x.obj i
  generalize x.obj i = u
  rcases u with ⟨v⟩
  fin_cases v <;> rfl

private theorem hR_fiberwise : hR ≫ pR = fst (nerve Total) Δ[1] ≫ pR := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply composableArrows_ext_poset
  intro i
  change pRFunctor.obj (hRFunctor.obj (z.1.obj i, ULift.up (z.2 i))) = pRFunctor.obj (z.1.obj i)
  generalize z.1.obj i = u
  generalize z.2 i = t
  rcases u with ⟨v⟩
  fin_cases v <;> fin_cases t <;> rfl

private theorem ι₀_hR : SSet.ι₀ ≫ hR = 𝟙 (nerve Total) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply composableArrows_ext_poset
  intro i
  change hRFunctor.obj (x.obj i, ULift.up 0) = x.obj i
  generalize x.obj i = u
  rcases u with ⟨v⟩
  fin_cases v <;> rfl

private theorem ι₁_hR : SSet.ι₁ ≫ hR = pR ≫ sR := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply composableArrows_ext_poset
  intro i
  change hRFunctor.obj (x.obj i, ULift.up 1) = sRFunctor.obj (pRFunctor.obj (x.obj i))
  generalize x.obj i = u
  rcases u with ⟨v⟩
  fin_cases v <;> rfl

private theorem hR_fixes_sR :
    (sR ▷ (Δ[1] : SSet.{0})) ≫ hR = fst (nerve Base) Δ[1] ≫ sR := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply composableArrows_ext_poset
  intro i
  change hRFunctor.obj (sRFunctor.obj (z.1.obj i), ULift.up (z.2 i)) = sRFunctor.obj (z.1.obj i)
  generalize z.1.obj i = u
  generalize z.2 i = t
  rcases u with ⟨v⟩
  fin_cases v <;> fin_cases t <;> rfl

/-- Positive moving left-anodyne witness over `nerve (ULift (Fin 2))` with
varying fibers (`{0}` over `0` and `{1, 2}` over `1`). -/
theorem moving_leftAnodyne_witness :
    HigherToposTheory.IsLeftAnodyne sL ∧ hL ≫ pL = fst (nerve Total) Δ[1] ≫ pL :=
  ⟨HigherToposTheory.isLeftAnodyne_of_section_fixedHomotopy
      pL sL sL_comp_pL hL ι₀_hL ι₁_hL hL_fixes_sL,
    hL_fiberwise⟩

/-- Positive moving right-anodyne witness over `nerve (ULift (Fin 2))` with
varying fibers (`{0, 1}` over `0` and `{2}` over `1`). -/
theorem moving_rightAnodyne_witness :
    HigherToposTheory.IsRightAnodyne sR ∧ hR ≫ pR = fst (nerve Total) Δ[1] ≫ pR :=
  ⟨HigherToposTheory.isRightAnodyne_of_section_fixedHomotopy
      pR sR sR_comp_pR hR ι₀_hR ι₁_hR hR_fixes_sR,
    hR_fiberwise⟩

private theorem sR_cofibered : HigherToposTheory.CofiberedInGroupoids sRFunctor := by
  constructor
  · rintro ⟨x⟩ ⟨y⟩ f
    have h : (if x = 0 then (1 : Fin 3) else 2) ≤ y := leOfHom f
    refine ⟨ULift.up (if y = 2 then 1 else 0), homOfLE ?_, ?_, Subsingleton.elim _ _⟩
    · fin_cases x <;> fin_cases y <;> simp at h ⊢
    · fin_cases x <;> fin_cases y <;> simp [sRFunctor] at h ⊢
  · intro u v f w
    constructor
    · intro g h _
      exact Subsingleton.elim g h
    · rintro ⟨⟨g, k⟩, _⟩
      have hk : sRFunctor.obj v ≤ sRFunctor.obj w := leOfHom k
      refine ⟨homOfLE ?_, Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
      rcases v with ⟨v⟩
      rcases w with ⟨w⟩
      fin_cases v <;> fin_cases w <;> simp [sRFunctor] at hk ⊢

private theorem sR_isLeftFibration : HigherToposTheory.IsLeftFibration sR :=
  (HigherToposTheory.cofiberedInGroupoids_iff_isLeftFibration_nerveMap sRFunctor).1 sR_cofibered

/-- Negative control: `sR` is right anodyne, yet not left anodyne (it is itself
a left fibration missing vertex `0`). -/
theorem moving_rightAnodyne_not_leftAnodyne : ¬ HigherToposTheory.IsLeftAnodyne sR := by
  intro hs
  let : HasLiftingProperty sR sR := hs sR sR_isLeftFibration
  let sq : CommSq (𝟙 (nerve Base)) sR sR (𝟙 (nerve Total)) := ⟨by simp⟩
  let l := sq.lift
  have hl : l ≫ sR = 𝟙 (nerve Total) := sq.fac_right
  let v0 : (nerve Total) _⦋0⦌ := nerveEquiv.symm (ULift.up (0 : Fin 3))
  have h0 : sR.app (Opposite.op ⦋0⦌) (l.app (Opposite.op ⦋0⦌) v0) = v0 :=
    congrArg (fun m : nerve Total ⟶ nerve Total => m.app (Opposite.op ⦋0⦌) v0) hl
  let b := nerveEquiv (l.app (Opposite.op ⦋0⦌) v0)
  have hb : sRFunctor.obj b = ULift.up (0 : Fin 3) :=
    congrArg (fun z : (nerve Total) _⦋0⦌ => z.obj 0) h0
  rcases b with ⟨b⟩
  fin_cases b <;> simp [sRFunctor] at hb

private def revArrows {k n : ℕ} (x : ComposableArrows (ULift.{0} (Fin (k + 1))) n) :
    ComposableArrows (ULift.{0} (Fin (k + 1))) n where
  obj i := ULift.up (x.obj i.rev).down.rev
  map {i j} f := homOfLE (by
    have hij : j.rev ≤ i.rev := Fin.rev_le_rev.2 (leOfHom f)
    have hmon : (x.obj j.rev).down ≤ (x.obj i.rev).down := leOfHom (x.map (homOfLE hij))
    exact Fin.rev_le_rev.2 hmon)

private theorem revArrows_revArrows {k n : ℕ}
    (x : ComposableArrows (ULift.{0} (Fin (k + 1))) n) :
    revArrows (revArrows x) = x :=
  composableArrows_ext_poset (fun i => by simp [revArrows])

private def revFinIso (k : ℕ) :
    (nerve (ULift.{0} (Fin (k + 1)))).op ≅ nerve (ULift.{0} (Fin (k + 1))) :=
  NatIso.ofComponents
    (fun d => Equiv.toIso
      { toFun := fun x => revArrows (SSet.opObjEquiv x)
        invFun := fun y => SSet.opObjEquiv.symm (revArrows y)
        left_inv := fun x => by
          apply SSet.opObjEquiv.injective
          exact (Equiv.apply_symm_apply
              (SSet.opObjEquiv (X := nerve (ULift.{0} (Fin (k + 1)))) (n := d))
              (revArrows (revArrows (SSet.opObjEquiv x)))).trans
            (revArrows_revArrows (SSet.opObjEquiv x))
        right_inv := fun y => by
          exact (congrArg revArrows
              (Equiv.apply_symm_apply
                (SSet.opObjEquiv (X := nerve (ULift.{0} (Fin (k + 1)))) (n := d))
                (revArrows y))).trans
            (revArrows_revArrows y) })
    (fun {d d'} f => by
      apply ConcreteCategory.hom_ext
      intro x
      apply composableArrows_ext_poset
      intro i
      change ULift.up ((SSet.opObjEquiv ((nerve (ULift.{0} (Fin (k + 1)))).op.map f x)).obj i.rev).down.rev =
        ULift.up ((SSet.opObjEquiv x).obj (f.unop.toOrderHom i).rev).down.rev
      rw [SSet.op_map, Equiv.apply_symm_apply]
      change ULift.up ((SSet.opObjEquiv x).obj ((SimplexCategory.rev.map f.unop).toOrderHom i.rev)).down.rev = _
      congr 2
      exact congrArg (fun j => ((SSet.opObjEquiv x).obj j).down)
        (by change (f.unop.toOrderHom i.rev.rev).rev = (f.unop.toOrderHom i).rev; rw [Fin.rev_rev]))

/-- Negative control: `sL` is left anodyne, yet not right anodyne (dually,
its simplicial opposite is isomorphic to `sR`). -/
theorem moving_leftAnodyne_not_rightAnodyne : ¬ HigherToposTheory.IsRightAnodyne sL := by
  intro hs
  apply moving_rightAnodyne_not_leftAnodyne
  have hOp : HigherToposTheory.IsLeftAnodyne (SSet.opFunctor.map sL) := by
    rw [HigherToposTheory.isLeftAnodyne_iff_op_isRightAnodyne]
    let e : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map sL)) ≅ Arrow.mk sL :=
      Arrow.isoMk (SSet.opFunctorCompOpFunctorIso.app _) (SSet.opFunctorCompOpFunctorIso.app _)
        (SSet.opFunctorCompOpFunctorIso.hom.naturality sL).symm
    intro A B q hq
    exact (HasLiftingProperty.iff_of_arrow_iso_left e q).2 (hs q hq)
  let eB : (nerve Base).op ≅ nerve Base := revFinIso 1
  let eT : (nerve Total).op ≅ nerve Total := revFinIso 2
  have hSq : eB.hom ≫ sR = SSet.opFunctor.map sL ≫ eT.hom := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply composableArrows_ext_poset
    intro i
    change sRFunctor.obj (ULift.up ((SSet.opObjEquiv x).obj i.rev).down.rev) =
      ULift.up (sLFunctor.obj ((SSet.opObjEquiv x).obj i.rev)).down.rev
    generalize (SSet.opObjEquiv x).obj i.rev = u
    rcases u with ⟨v⟩
    fin_cases v <;> rfl
  let arrIso : Arrow.mk (SSet.opFunctor.map sL) ≅ Arrow.mk sR := Arrow.isoMk eB eT hSq
  intro A B q hq
  exact (HasLiftingProperty.iff_of_arrow_iso_left arrIso q).1 (hOp q hq)

/-- Moving counterexample over the non-constant base `Δ[1]`: a section with a
fiberwise homotopy from `p ≫ s` to `𝟙` over `Δ[1]` that is not left anodyne. -/
theorem exists_fiberwiseHomotopy_over_interval_not_leftAnodyne :
    ∃ (X : SSet.{0}) (p : X ⟶ Δ[1]) (s : Δ[1] ⟶ X)
      (h : X ⊗ (Δ[1] : SSet.{0}) ⟶ X),
      s ≫ p = 𝟙 (Δ[1] : SSet.{0}) ∧ h ≫ p = fst X Δ[1] ≫ p ∧
        SSet.ι₀ ≫ h = p ≫ s ∧ SSet.ι₁ ≫ h = 𝟙 X ∧ ¬ HigherToposTheory.IsLeftAnodyne s := by
  obtain ⟨X₀, p₀, s₀, h₀, hs₀, _, h₀_0, h₀_1, hnot⟩ :=
    HigherToposTheory.exists_fiberwiseHomotopy_section_not_leftAnodyne
  let I : SSet.{0} := Δ[1]
  let X : SSet.{0} := I ⊗ X₀
  let p : X ⟶ I := fst I X₀
  let s : I ⟶ X := lift (𝟙 I) (SSet.stdSimplex.isTerminalObj₀.from I ≫ s₀)
  let h : X ⊗ I ⟶ X :=
    lift (fst X I ≫ fst I X₀)
      (lift (fst X I ≫ snd I X₀) (snd X I) ≫ h₀)
  refine ⟨X, p, s, h, lift_fst _ _, lift_fst _ _, ?_, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, SSet.ι₀_fst, Category.id_comp,
        Category.assoc, lift_fst, Category.comp_id]
    · apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro z
      have hz0 := congrArg (fun m : X₀ ⟶ X₀ => m.app (Opposite.op ⦋n⦌) z.2) h₀_0
      have hp0 : (p₀ ≫ s₀).app (Opposite.op ⦋n⦌) z.2 =
          (SSet.stdSimplex.isTerminalObj₀.from I ≫ s₀).app (Opposite.op ⦋n⦌) z.1 := by
        have hterm : p₀.app (Opposite.op ⦋n⦌) z.2 =
            (SSet.stdSimplex.isTerminalObj₀.from I).app (Opposite.op ⦋n⦌) z.1 :=
          SSet.stdSimplex.ext _ _ (fun _ => Fin.ext (by omega))
        exact congrArg (s₀.app (Opposite.op ⦋n⦌)) hterm
      exact hz0.trans hp0
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, SSet.ι₁_fst, Category.id_comp]
    · apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro z
      exact congrArg (fun m : X₀ ⟶ X₀ => m.app (Opposite.op ⦋n⦌) z.2) h₀_1
  · intro hs
    apply hnot
    intro A B q hq
    let : HasLiftingProperty s q := hs q hq
    let i0 : (Δ[0] : SSet.{0}) ⟶ I := SSet.stdSimplex.δ (1 : Fin 2)
    let r0 : I ⟶ (Δ[0] : SSet.{0}) := SSet.stdSimplex.isTerminalObj₀.from I
    let iX : X₀ ⟶ X := lift (p₀ ≫ i0) (𝟙 X₀)
    let rX : X ⟶ X₀ := snd I X₀
    constructor
    intro top bot sq
    let sq' : CommSq (r0 ≫ top) s q (rX ≫ bot) := ⟨by
      rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc]
      congr 1⟩
    let l := sq'.lift
    refine CommSq.HasLift.mk' ⟨iX ≫ l, ?_, ?_⟩
    · have hi : s₀ ≫ iX = i0 ≫ s := by
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [iX, s]
          rw [Category.assoc, lift_fst, Category.assoc, lift_fst, Category.comp_id,
            ← Category.assoc, hs₀, Category.id_comp]
        · dsimp only [iX, s]
          rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, lift_snd,
            ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (i0 ≫ _) (𝟙 Δ[0]),
            Category.id_comp]
      rw [← Category.assoc, hi, Category.assoc, sq'.fac_left, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (i0 ≫ r0) (𝟙 Δ[0]), Category.id_comp]
    · rw [Category.assoc, sq'.fac_right, ← Category.assoc]
      dsimp only [iX, rX]
      rw [lift_snd, Category.id_comp]

/-- Moving dual counterexample over the non-constant base `Δ[1]`: a section with
a fiberwise homotopy from `𝟙` to `p ≫ s` over `Δ[1]` that is not right anodyne. -/
theorem exists_fiberwiseHomotopy_over_interval_not_rightAnodyne :
    ∃ (X : SSet.{0}) (p : X ⟶ Δ[1]) (s : Δ[1] ⟶ X)
      (h : X ⊗ (Δ[1] : SSet.{0}) ⟶ X),
      s ≫ p = 𝟙 (Δ[1] : SSet.{0}) ∧ h ≫ p = fst X Δ[1] ≫ p ∧
        SSet.ι₀ ≫ h = 𝟙 X ∧ SSet.ι₁ ≫ h = p ≫ s ∧ ¬ HigherToposTheory.IsRightAnodyne s := by
  obtain ⟨X₀, p₀, s₀, h₀, hs₀, _, h₀_0, h₀_1, hnot⟩ :=
    HigherToposTheory.exists_fiberwiseHomotopy_section_not_rightAnodyne
  let I : SSet.{0} := Δ[1]
  let X : SSet.{0} := I ⊗ X₀
  let p : X ⟶ I := fst I X₀
  let s : I ⟶ X := lift (𝟙 I) (SSet.stdSimplex.isTerminalObj₀.from I ≫ s₀)
  let h : X ⊗ I ⟶ X :=
    lift (fst X I ≫ fst I X₀)
      (lift (fst X I ≫ snd I X₀) (snd X I) ≫ h₀)
  refine ⟨X, p, s, h, lift_fst _ _, lift_fst _ _, ?_, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, SSet.ι₀_fst, Category.id_comp]
    · apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro z
      exact congrArg (fun m : X₀ ⟶ X₀ => m.app (Opposite.op ⦋n⦌) z.2) h₀_0
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, SSet.ι₁_fst, Category.id_comp,
        Category.assoc, lift_fst, Category.comp_id]
    · apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro z
      have hz1 := congrArg (fun m : X₀ ⟶ X₀ => m.app (Opposite.op ⦋n⦌) z.2) h₀_1
      have hp0 : (p₀ ≫ s₀).app (Opposite.op ⦋n⦌) z.2 =
          (SSet.stdSimplex.isTerminalObj₀.from I ≫ s₀).app (Opposite.op ⦋n⦌) z.1 := by
        have hterm : p₀.app (Opposite.op ⦋n⦌) z.2 =
            (SSet.stdSimplex.isTerminalObj₀.from I).app (Opposite.op ⦋n⦌) z.1 :=
          SSet.stdSimplex.ext _ _ (fun _ => Fin.ext (by omega))
        exact congrArg (s₀.app (Opposite.op ⦋n⦌)) hterm
      exact hz1.trans hp0
  · intro hs
    apply hnot
    intro A B q hq
    let : HasLiftingProperty s q := hs q hq
    let i0 : (Δ[0] : SSet.{0}) ⟶ I := SSet.stdSimplex.δ (1 : Fin 2)
    let r0 : I ⟶ (Δ[0] : SSet.{0}) := SSet.stdSimplex.isTerminalObj₀.from I
    let iX : X₀ ⟶ X := lift (p₀ ≫ i0) (𝟙 X₀)
    let rX : X ⟶ X₀ := snd I X₀
    constructor
    intro top bot sq
    let sq' : CommSq (r0 ≫ top) s q (rX ≫ bot) := ⟨by
      rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc]
      congr 1⟩
    let l := sq'.lift
    refine CommSq.HasLift.mk' ⟨iX ≫ l, ?_, ?_⟩
    · have hi : s₀ ≫ iX = i0 ≫ s := by
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [iX, s]
          rw [Category.assoc, lift_fst, Category.assoc, lift_fst, Category.comp_id,
            ← Category.assoc, hs₀, Category.id_comp]
        · dsimp only [iX, s]
          rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, lift_snd,
            ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (i0 ≫ _) (𝟙 Δ[0]),
            Category.id_comp]
      rw [← Category.assoc, hi, Category.assoc, sq'.fac_left, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (i0 ≫ r0) (𝟙 Δ[0]), Category.id_comp]
    · rw [Category.assoc, sq'.fac_right, ← Category.assoc]
      dsimp only [iX, rX]
      rw [lift_snd, Category.id_comp]

end

end SectionHomotopiesExamples
