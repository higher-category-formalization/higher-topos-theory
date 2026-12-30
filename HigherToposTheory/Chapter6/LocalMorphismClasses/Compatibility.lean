module

public import HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms
public import HigherToposTheory.Chapter6.LocalMorphismClasses

import HigherToposTheory.Chapter6.SliceTopoi

/-!
# Compatibility bridge between the two local-morphism-class APIs

Connects the mounted root local-class interface in
`HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms`
(`HigherToposTheory.IsLocalMorphismClass`, `IsCoproductStableArrowClass`,
`IsCartesianPushoutStableArrowClass`, `IsCartesianColimitStableArrowClass`, and
`DescendsAlongEffectiveEpimorphisms`) with the colimit-descent local-class interface in
`HigherToposTheory.Chapter6.LocalMorphismClasses`
(`LocalMorphismClasses.IsLocalMorphismClass`, `IsColimitDescentArrowClass`,
`IsStableUnderSmallCoproducts`, and `IsStableUnderCartesianArrowPushouts`).

## Main results

* `LocalMorphismClasses.isCartesianColimitStableArrowClass_iff_isColimitDescentArrowClass`:
  unconditional equivalence of the two all-small-shapes descent predicates on any simplicial set `X`
  (they differ only in how the cone apex is evaluated).
* `LocalMorphismClasses.isCoproductStableArrowClass_iff_isStableUnderSmallCoproducts`:
  equivalence of the two `w`-small coproduct stability predicates for any quasicategory admitting
  `w`-small colimits.
* `LocalMorphismClasses.isCartesianPushoutStableArrowClass_iff_isStableUnderCartesianArrowPushouts`:
  unconditional equivalence of the two Cartesian arrow-pushout stability predicates on any
  simplicial set `X`.
* `LocalMorphismClasses.rootIsLocalMorphismClass_iff_coproductAndPushoutDescent`:
  equivalence between `HigherToposTheory.IsLocalMorphismClass` and
  `IsPullbackStableArrowClass ∧ IsCoproductAndPushoutDescentArrowClass` when `X` admits `w`-small
  colimits.
* `LocalMorphismClasses.rootIsLocalMorphismClass_iff_isLocalMorphismClass`:
  general equivalence `HigherToposTheory.IsLocalMorphismClass.{u, w} S ↔
  LocalMorphismClasses.IsLocalMorphismClass.{u, w} S` for any quasicategory `X` admitting pullbacks
  and `w`-small universal colimits.
* `LocalMorphismClasses.rootIsLocalMorphismClass_iff_isCartesianColimitStable`:
  general equivalence of `HigherToposTheory.IsLocalMorphismClass` with pullback stability plus
  `HigherToposTheory.IsCartesianColimitStableArrowClass` under the same general hypotheses.
* `IsInfinityTopos.rootIsLocalMorphismClass_iff_localMorphismClasses`:
  direct ∞-topos equivalence via `IsInfinityTopos.isLocalMorphismClass_iff_isCartesianColimitStable`.
* `IsInfinityTopos.localMorphismClasses_isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms`:
  HTT Proposition 6.2.3.14 effective-epimorphism characterization applied directly to
  `LocalMorphismClasses.IsLocalMorphismClass`.

## Attribution

The compatibility bridge structure (Sections 1–3 below: literal apex equality for the descent
predicates, discrete-nerve/arrow-colimit and square-corner coordinate comparisons for coproduct and
Cartesian-pushout stability, and the direct ∞-topos effective-epimorphism wrapper) follows the
compatibility resolution sketch by `Yonoha` at
<https://github.com/higher-category-formalization/higher-topos-theory/pull/1713#issuecomment-8029063523>
(addressing the placement/compatibility note by `ochachacha` at
<https://github.com/higher-category-formalization/higher-topos-theory/pull/1713#issuecomment-8028933023>),
building directly on `HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms` (mounted by
`windshower` from PR #1688 and renamed in commit `17ef57939788b7519f7226335b5f60bb0c3ac857`) and
`HigherToposTheory.Chapter6.LocalMorphismClasses`. All Lean proofs below are freshly formalized
here.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

namespace LocalMorphismClasses

/-! ### Section 1: Exact apex comparison and descent predicates -/

private theorem yonedaEquiv_simplicialRightConePoint_comp {K O : SSet.{u}}
    (α : simplicialRightCone K ⟶ O) :
    SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α) =
      α.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- The mounted root descent predicate `HigherToposTheory.IsCartesianColimitStableArrowClass` and
`LocalMorphismClasses.IsColimitDescentArrowClass` are unconditionally equivalent for every
simplicial set `X` and arrow class `S` (they differ only in the apex evaluation formula). -/
theorem isCartesianColimitStableArrowClass_iff_isColimitDescentArrowClass {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    HigherToposTheory.IsCartesianColimitStableArrowClass.{u, w} S ↔
      IsColimitDescentArrowClass.{u, w} S := by
  constructor
  · intro h K _ α h₀ h₁ hCart hMem
    simpa only [yonedaEquiv_simplicialRightConePoint_comp] using h K α h₀ h₁ hCart hMem
  · intro h K _ α h₀ h₁ hCart hMem
    simpa only [yonedaEquiv_simplicialRightConePoint_comp] using h K α h₀ h₁ hCart hMem

/-! ### Section 2: Coproduct and Cartesian-pushout predicates -/

private theorem yonedaEquiv_discreteNerveVertex_eq_nerveVertex (I : Type u) (i : I) :
    SSet.yonedaEquiv (discreteNerveVertex I i) = nerveVertex (Discrete.mk i) := by
  have h : SSet.yonedaEquiv (discreteNerveVertex I i) =
      ((Functor.const _).obj ⟨i⟩ : ComposableArrows (Discrete I) 0) :=
    Equiv.apply_symm_apply _ _
  exact h.trans (ComposableArrows.ext₀ rfl)

private theorem yonedaEquiv_discreteNerveVertex_comp {I : Type u} {O : SSet.{u}}
    (f : nerve (Discrete I) ⟶ O) (i : I) :
    SSet.yonedaEquiv (discreteNerveVertex I i ≫ f) =
      f.app (op ⦋0⦌) (nerveVertex (Discrete.mk i)) := by
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_discreteNerveVertex_eq_nerveVertex]

/-- For a quasicategory `X` admitting `w`-small colimits, the mounted coproduct stability predicate
`HigherToposTheory.IsCoproductStableArrowClass` is equivalent to
`LocalMorphismClasses.IsStableUnderSmallCoproducts`. -/
theorem isCoproductStableArrowClass_iff_isStableUnderSmallCoproducts {X : SSet.{u}}
    [X.Quasicategory] (hColim : AdmitsSmallColimits.{w} X)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    HigherToposTheory.IsCoproductStableArrowClass.{u, w} S ↔
      IsStableUnderSmallCoproducts.{u, w} S := by
  constructor
  · intro h I _ α h₀ h₁ hMem
    have : FunctorToTypes.Small.{w} (nerve (Discrete I)) := small_nerve_discrete I
    have hα : IsColimitDiagram α := (isColimitDiagram_arrow_iff hColim α).2 ⟨h₀, h₁⟩
    simpa only [yonedaEquiv_simplicialRightConePoint_comp] using
      h I α hα fun i ↦ by
        rw [yonedaEquiv_discreteNerveVertex_comp]
        exact hMem i
  · intro h I _ α hα hMem
    have : FunctorToTypes.Small.{w} (nerve (Discrete I)) := small_nerve_discrete I
    obtain ⟨h₀, h₁⟩ := (isColimitDiagram_arrow_iff hColim α).1 hα
    simpa only [yonedaEquiv_simplicialRightConePoint_comp] using
      h I α h₀ h₁ fun i ↦ by
        rw [← yonedaEquiv_discreteNerveVertex_comp]
        exact hMem i

private theorem yonedaEquiv_δ_comp_arrowSquareHorizontal (k j : Fin 2) :
    SSet.yonedaEquiv
        (stdSimplex.δ k ≫ (arrowSquareHorizontal j : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) =
      squareShapeVertex k.rev j := by
  apply Prod.ext
  · have h1 : (stdSimplex.δ k ≫ (arrowSquareHorizontal j : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) ≫
        fst (Δ[1] : SSet.{u}) Δ[1] = stdSimplex.δ k := by
      rw [Category.assoc, arrowSquareHorizontal, lift_fst, Category.comp_id]
    have h1' := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp] at h1'
    refine h1'.trans ?_
    apply stdSimplex.obj₀Equiv.injective
    fin_cases k <;> rfl
  · have h2 : (stdSimplex.δ k ≫ (arrowSquareHorizontal j : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) ≫
        snd (Δ[1] : SSet.{u}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm j) := by
      rw [Category.assoc, arrowSquareHorizontal, lift_snd, SSet.comp_const]
    have h2' := congrArg SSet.yonedaEquiv h2
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2'
    exact h2'

private theorem yonedaEquiv_δ_comp_arrowSquareVertical (k i : Fin 2) :
    SSet.yonedaEquiv
        (stdSimplex.δ k ≫ (arrowSquareVertical i : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) =
      squareShapeVertex i k.rev := by
  apply Prod.ext
  · have h1 : (stdSimplex.δ k ≫ (arrowSquareVertical i : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) ≫
        fst (Δ[1] : SSet.{u}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      rw [Category.assoc, arrowSquareVertical, lift_fst, SSet.comp_const]
    have h1' := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h1'
    exact h1'
  · have h2 : (stdSimplex.δ k ≫ (arrowSquareVertical i : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1])) ≫
        snd (Δ[1] : SSet.{u}) Δ[1] = stdSimplex.δ k := by
      rw [Category.assoc, arrowSquareVertical, lift_snd, Category.comp_id]
    have h2' := congrArg SSet.yonedaEquiv h2
    rw [SSet.yonedaEquiv_comp] at h2'
    refine h2'.trans ?_
    apply stdSimplex.obj₀Equiv.injective
    fin_cases k <;> rfl

private theorem yonedaEquiv_δ_comp_arrowSquareHorizontal_comp {O : SSet.{u}}
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O) (k j : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ k ≫ arrowSquareHorizontal j ≫ s) =
      s.app (op ⦋0⦌) (squareShapeVertex k.rev j) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_δ_comp_arrowSquareHorizontal]

private theorem yonedaEquiv_δ_comp_arrowSquareVertical_comp {O : SSet.{u}}
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ O) (k i : Fin 2) :
    SSet.yonedaEquiv (stdSimplex.δ k ≫ arrowSquareVertical i ≫ s) =
      s.app (op ⦋0⦌) (squareShapeVertex i k.rev) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_δ_comp_arrowSquareVertical]

/-- The mounted Cartesian arrow-pushout predicate
`HigherToposTheory.IsCartesianPushoutStableArrowClass` and
`LocalMorphismClasses.IsStableUnderCartesianArrowPushouts` are unconditionally equivalent for every
simplicial set `X` and arrow class `S`. -/
theorem isCartesianPushoutStableArrowClass_iff_isStableUnderCartesianArrowPushouts {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    HigherToposTheory.IsCartesianPushoutStableArrowClass S ↔
      IsStableUnderCartesianArrowPushouts S := by
  have hrev0 : (0 : Fin 2).rev = 1 := rfl
  have hrev1 : (1 : Fin 2).rev = 0 := rfl
  constructor
  · intro h s hs hh hv h00 h10 h01
    have hres := h s hs hh hv
      (by simpa only [yonedaEquiv_δ_comp_arrowSquareHorizontal_comp, hrev1] using h00)
      (by simpa only [yonedaEquiv_δ_comp_arrowSquareHorizontal_comp, hrev0] using h10)
      (by simpa only [yonedaEquiv_δ_comp_arrowSquareVertical_comp, hrev0] using h01)
    exact ⟨hres.2.1, hres.1,
      by simpa only [yonedaEquiv_δ_comp_arrowSquareVertical_comp, hrev0] using hres.2.2⟩
  · intro h s hs hh hv h00 h10 h01
    have hres := h s hs hh hv
      (by simpa only [yonedaEquiv_δ_comp_arrowSquareHorizontal_comp, hrev1] using h00)
      (by simpa only [yonedaEquiv_δ_comp_arrowSquareHorizontal_comp, hrev0] using h10)
      (by simpa only [yonedaEquiv_δ_comp_arrowSquareVertical_comp, hrev0] using h01)
    exact ⟨hres.2.1, hres.1,
      by simpa only [yonedaEquiv_δ_comp_arrowSquareVertical_comp, hrev0] using hres.2.2⟩

/-- In a quasicategory `X` admitting `w`-small colimits, the mounted root predicate
`HigherToposTheory.IsLocalMorphismClass.{u, w} S` is equivalent to pullback stability together with
`LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass.{u, w} S`. -/
theorem rootIsLocalMorphismClass_iff_coproductAndPushoutDescent {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X) (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    HigherToposTheory.IsLocalMorphismClass.{u, w} S ↔
      IsPullbackStableArrowClass S ∧ IsCoproductAndPushoutDescentArrowClass.{u, w} S :=
  and_congr_right fun _ ↦
    and_congr (isCoproductStableArrowClass_iff_isStableUnderSmallCoproducts hColim S)
      (isCartesianPushoutStableArrowClass_iff_isStableUnderCartesianArrowPushouts S)

/-! ### Section 3: General equivalence of local-morphism-class predicates -/

/-- **General API compatibility bridge (HTT Definition 6.1.3.8 / Lemma 6.1.3.7(3)).**
In any quasicategory `X` admitting pullbacks and `w`-small universal colimits, the mounted root
predicate `HigherToposTheory.IsLocalMorphismClass.{u, w} S` (defined via HTT Lemma 6.1.3.7(3)) is
equivalent to `LocalMorphismClasses.IsLocalMorphismClass.{u, w} S` (defined via pullback stability
and HTT Lemma 6.1.3.5(3) colimit descent). -/
theorem rootIsLocalMorphismClass_iff_isLocalMorphismClass {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    HigherToposTheory.IsLocalMorphismClass.{u, w} S ↔ IsLocalMorphismClass.{u, w} S :=
  (rootIsLocalMorphismClass_iff_coproductAndPushoutDescent hColim S).trans
    (isLocalMorphismClass_iff_coproductAndPushoutDescent hPb hColim hUniv S).symm

/-- Generalization of `IsInfinityTopos.isLocalMorphismClass_iff_isCartesianColimitStable` to any
quasicategory `X` admitting pullbacks and `w`-small universal colimits. -/
theorem rootIsLocalMorphismClass_iff_isCartesianColimitStable {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    HigherToposTheory.IsLocalMorphismClass.{u, w} S ↔
      IsPullbackStableArrowClass S ∧ HigherToposTheory.IsCartesianColimitStableArrowClass.{u, w} S :=
  (rootIsLocalMorphismClass_iff_isLocalMorphismClass hPb hColim hUniv S).trans
    (and_congr_right fun _ ↦
      (isCartesianColimitStableArrowClass_iff_isColimitDescentArrowClass S).symm)

end LocalMorphismClasses

/-! ### Section 4: Direct ∞-topos compatibility and effective-epimorphism receiver -/

/-- Direct ∞-topos compatibility bridge between `HigherToposTheory.IsLocalMorphismClass` and
`LocalMorphismClasses.IsLocalMorphismClass`, proved via the mounted
`IsInfinityTopos.isLocalMorphismClass_iff_isCartesianColimitStable` and the literal apex
equivalence. -/
theorem IsInfinityTopos.rootIsLocalMorphismClass_iff_localMorphismClasses
    {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X)
    (S : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ X)) :
    HigherToposTheory.IsLocalMorphismClass.{max (u + 1) v, u} S ↔
      LocalMorphismClasses.IsLocalMorphismClass.{max (u + 1) v, u} S := by
  constructor
  · intro h
    have hDesc := (hX.isLocalMorphismClass_iff_isCartesianColimitStable h.1).1 h
    exact ⟨h.1, (LocalMorphismClasses.isCartesianColimitStableArrowClass_iff_isColimitDescentArrowClass S).1 hDesc⟩
  · intro h
    have hDesc := (LocalMorphismClasses.isCartesianColimitStableArrowClass_iff_isColimitDescentArrowClass S).2 h.2
    exact (hX.isLocalMorphismClass_iff_isCartesianColimitStable h.1).2 hDesc

/-- **HTT Proposition 6.2.3.14 for `LocalMorphismClasses.IsLocalMorphismClass`.**
In an ∞-topos, a pullback-stable and small-coproduct-stable class `S` is local in the
`LocalMorphismClasses` sense if and only if it descends along effective epimorphisms. -/
theorem IsInfinityTopos.localMorphismClasses_isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms
    {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X)
    {S : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ X)}
    (hpb : IsPullbackStableArrowClass S)
    (hcop : LocalMorphismClasses.IsStableUnderSmallCoproducts.{max (u + 1) v, u} S) :
    LocalMorphismClasses.IsLocalMorphismClass.{max (u + 1) v, u} S ↔
      DescendsAlongEffectiveEpimorphisms S := by
  let : X.Quasicategory := hX.quasicategory_ambient
  have hcopRoot : IsCoproductStableArrowClass.{max (u + 1) v, u} S :=
    (LocalMorphismClasses.isCoproductStableArrowClass_iff_isStableUnderSmallCoproducts
      hX.admitsSmallColimits S).2 hcop
  exact (hX.rootIsLocalMorphismClass_iff_localMorphismClasses S).symm.trans
    (hX.isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms hpb hcopRoot)

end

end HigherToposTheory
