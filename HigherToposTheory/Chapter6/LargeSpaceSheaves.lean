module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter7.SheafLimits

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection

/-!
# Large space-valued sheaves on an ∞-category (HTT Notation 6.3.5.16)

This module formalizes [HTT Notation 6.3.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=644)
(April 9, 2017, printed p. 626): for an ∞-category `X` and an arbitrary ∞-category `C`, `Shv_C(X)`
(`sheavesOn`) is the full subcategory of `Fun(Xᵒᵖ, C)` spanned by functors preserving small limits.

## Main results

- `PreservesSmallLimits`: preservation of `u`-small limit cones in an ambient universe `v`, dual to
  `PresheafAmbient.PreservesSmallColimits` (`preservesSmallLimits_iff_op`).
- `sheavesOn`, `smallSpaceSheaves`, `largeSpaceSheaves`: `Shv_C(X)`, `Shv_S(X)`, and `Shv_{Ŝ}(X)`.
- `exists_limitDiagram_sheavesOn`, `isLimitDiagram_sheavesOn_iff`, `isLimitDiagram_sheavesOn_ι_iff`:
  limits in `Shv_C(X)` exist and are computed pointwise whenever the value diagrams have limits.
- `admitsFiniteColimits_op_sheavesOn`, `isLeftExact_sheavesOnEvaluation`, `isLeftExact_sheavesOn_ι`,
  `isPullbackSquare_sheavesOn_iff`, `exists_isPullbackSquare_sheavesOn`, `isFinal_sheavesOn_iff`,
  `exists_isFinal_sheavesOn`: finite limits, pullback squares, and final objects in `Shv_C(X)` and
  in `Shv_{Ŝ}(X)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Preservation of small limits -/

/-- Preservation of limit cones whose shapes are degreewise `u`-small in the ambient universe `v`. -/
@[expose] def PreservesSmallLimits {B C : SSet.{v}} (f : B ⟶ C) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (q : simplicialLeftCone K ⟶ B),
    IsLimitDiagram q → IsLimitDiagram (q ≫ f)

set_option backward.isDefEq.respectTransparency false in
theorem preservesSmallLimits_id (C : SSet.{v}) : PreservesSmallLimits.{u} (𝟙 C) := by
  intro K _ q hq
  rwa [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem PreservesSmallLimits.comp {A B C : SSet.{v}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : PreservesSmallLimits.{u} f) (hg : PreservesSmallLimits.{u} g) :
    PreservesSmallLimits.{u} (f ≫ g) := by
  intro K _ q hq
  rw [← Category.assoc]
  exact hg (q ≫ f) (hf q hq)

theorem preservesSmallLimits_iff_of_areHomotopic {B C : SSet.{v}} [C.Quasicategory]
    {f g : B ⟶ C} (h : AreHomotopic f g) :
    PreservesSmallLimits.{u} f ↔ PreservesSmallLimits.{u} g := by
  constructor <;> intro hf K _ q hq
  · exact (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hf q hq)
  · exact (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).2 (hf q hq)

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_rightCone_iso_iff {K K' C : SSet.{v}} [C.Quasicategory]
    (e : K' ≅ K) (q : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (simplicialRightConeFunctor.map e.hom ≫ q) ↔ IsColimitDiagram q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv)
      (simplicialRightConeFunctor.map e.hom ≫ q)).1 h
    have hcomp : simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 Δ[0]) ≫
        simplicialRightConeFunctor.map e.hom ≫ q = q := by
      change simplicialRightConeFunctor.map e.inv ≫ simplicialRightConeFunctor.map e.hom ≫ q = q
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rwa [hcomp] at h'
  · exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) q).1 h

set_option backward.isDefEq.respectTransparency false in
/-- Preservation of `u`-small limits is dual to preservation of `u`-small colimits on the
opposite quasicategories. -/
theorem preservesSmallLimits_iff_op {B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory]
    (f : B ⟶ C) :
    PreservesSmallLimits.{u} f ↔
      PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map f) := by
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  constructor
  · intro hf K hK q hq
    let : FunctorToTypes.Small.{u} K.op := fun d ↦ hK (op (SimplexCategory.rev.obj d.unop))
    let : SSet.opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    let eK : K.op.op ≅ K := SSet.opFunctorCompOpFunctorIso.app K
    let q' : simplicialLeftCone K.op ⟶ B :=
      SSet.opFunctor.preimage ((simplicialLeftConeOpIso K.op).hom ≫
        simplicialRightConeFunctor.map eK.hom ≫ q)
    have hq' : oppositeLimitConeDiagram q' = simplicialRightConeFunctor.map eK.hom ≫ q := by
      rw [oppositeLimitConeDiagram, Functor.map_preimage, Iso.inv_hom_id_assoc]
    have hLim : IsLimitDiagram q' := by
      rw [isLimitDiagram_iff_isColimitDiagram_opposite, hq']
      exact (isColimitDiagram_rightCone_iso_iff eK q).2 hq
    have hLim' : IsColimitDiagram (oppositeLimitConeDiagram (q' ≫ f)) :=
      (isLimitDiagram_iff_isColimitDiagram_opposite (q' ≫ f)).1 (hf q' hLim)
    have hcomp : oppositeLimitConeDiagram (q' ≫ f) =
        simplicialRightConeFunctor.map eK.hom ≫ (q ≫ SSet.opFunctor.map f) := by
      rw [oppositeLimitConeDiagram, Functor.map_comp, ← Category.assoc]
      change oppositeLimitConeDiagram q' ≫ SSet.opFunctor.map f = _
      rw [hq', Category.assoc]
    rw [hcomp] at hLim'
    exact (isColimitDiagram_rightCone_iso_iff eK (q ≫ SSet.opFunctor.map f)).1 hLim'
  · intro hf K hK q hq
    let : FunctorToTypes.Small.{u} K.op := fun d ↦ hK (op (SimplexCategory.rev.obj d.unop))
    have hq' : IsColimitDiagram (oppositeLimitConeDiagram q) :=
      (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq
    have hcomp : oppositeLimitConeDiagram (q ≫ f) =
        oppositeLimitConeDiagram q ≫ SSet.opFunctor.map f := by
      simp [oppositeLimitConeDiagram, Functor.map_comp, Category.assoc]
    exact (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ f)).2
      (hcomp.symm ▸ hf (oppositeLimitConeDiagram q) hq')

/-! ### HTT Notation 6.3.5.16: `Shv_C(X)` and pointwise limits -/

/-- **HTT Notation 6.3.5.16.** The full subcategory `Shv_C(X) ⊆ Fun(Xᵒᵖ, C)` spanned by functors
`Xᵒᵖ ⟶ C` that preserve all `u`-small limits. -/
@[expose] def sheavesOn (X C : SSet.{v}) : ((ihom X.op).obj C).Subcomplex :=
  fullSubcategory ((ihom X.op).obj C) fun F ↦
    PreservesSmallLimits.{u} ((functionSpaceVertexEquiv X.op C).symm
      (SSet.HomotopyCategory.objEquiv F))

/-- Membership of a vertex in `Shv_C(X)`. -/
theorem mem_sheavesOn_vertex (X C : SSet.{v}) (F : ((ihom X.op).obj C) _⦋0⦌) :
    F ∈ (sheavesOn.{u} X C).obj (op ⦋0⦌) ↔
      PreservesSmallLimits.{u} ((functionSpaceVertexEquiv X.op C).symm F) :=
  mem_fullSubcategory_obj_zero _ _

/-- `Shv_C(X)` is a quasicategory whenever `C` is. -/
instance quasicategory_sheavesOn (X C : SSet.{v}) [C.Quasicategory] :
    (sheavesOn.{u} X C : SSet.{v}).Quasicategory := by
  let : ((ihom X.op).obj C).Quasicategory := functorSimplicialSet_quasicategory X.op C
  exact fullSubcategory_quasicategory _

/-- Evaluation of `Shv_C(X)` at a vertex `x` of `X`. -/
@[expose] def sheavesOnEvaluation (X C : SSet.{v}) (x : X _⦋0⦌) :
    (sheavesOn.{u} X C : SSet.{v}) ⟶ C :=
  (sheavesOn.{u} X C).ι ≫ evalAtVertex (opObjEquiv.symm x) C

/-- The value at `x` of a sheaf in `Shv_C(X)` is the value at `xᵒᵖ` of its underlying functor. -/
theorem sheavesOnEvaluation_app_vertex (X C : SSet.{v})
    (F : (sheavesOn.{u} X C : SSet.{v}) _⦋0⦌) (x : X _⦋0⦌) :
    (sheavesOnEvaluation.{u} X C x).app (op ⦋0⦌) F =
      ((functionSpaceVertexEquiv X.op C).symm F.val).app (op ⦋0⦌) (opObjEquiv.symm x) := by
  have h := evalAtVertex_app_functionSpaceVertexEquiv
    ((functionSpaceVertexEquiv X.op C).symm F.val) (opObjEquiv.symm x)
  rwa [Equiv.apply_symm_apply] at h

/-- A pointwise limit of `u`-small-limit-preserving functors again preserves `u`-small limits. -/
theorem preservesSmallLimits_of_pointwise_limitDiagram {X C K : SSet.{v}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ (ihom X.op).obj C)
    (hq : ∀ x : X _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex (opObjEquiv.symm x) C))
    (hs : ∀ k : K _⦋0⦌, PreservesSmallLimits.{u} ((functionSpaceVertexEquiv X.op C).symm
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    PreservesSmallLimits.{u} ((functionSpaceVertexEquiv X.op C).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  intro L _ c hc
  refine isLimitDiagram_comp_of_pointwise c q (fun y ↦ ?_) (fun k ↦ hs k c hc)
  have hy := hq (opObjEquiv (c.app (op ⦋0⦌) y))
  rwa [Equiv.symm_apply_apply] at hy

set_option backward.isDefEq.respectTransparency false in
/-- A cone in `Shv_C(X)` is a limit cone if its evaluations at all vertices of `X` are limit
cones. -/
theorem isLimitDiagram_sheavesOn_of_evaluation {X C K : SSet.{v}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ (sheavesOn.{u} X C : SSet.{v}))
    (h : ∀ x : X _⦋0⦌, IsLimitDiagram (q ≫ sheavesOnEvaluation.{u} X C x)) :
    IsLimitDiagram q := by
  let : ((ihom X.op).obj C).Quasicategory := functorSimplicialSet_quasicategory X.op C
  refine isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) q
    (isLimitDiagram_functor_of_pointwise _ fun y ↦ ?_)
  have hy := h (opObjEquiv y)
  simpa only [sheavesOn, sheavesOnEvaluation, Equiv.symm_apply_apply, Category.assoc] using hy

/-- Limits in `Shv_C(X)` exist and are computed pointwise whenever the diagrams of values in `C`
have limits. -/
theorem exists_limitDiagram_sheavesOn {X C K : SSet.{v}} [C.Quasicategory]
    (p : K ⟶ (sheavesOn.{u} X C : SSet.{v}))
    (h : ∀ x : X _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = p ≫ sheavesOnEvaluation.{u} X C x ∧
        IsLimitDiagram c) :
    ∃ q : simplicialLeftCone K ⟶ (sheavesOn.{u} X C : SSet.{v}),
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q ∧
        ∀ x : X _⦋0⦌, IsLimitDiagram (q ≫ sheavesOnEvaluation.{u} X C x) := by
  obtain ⟨c, hc, -, hval⟩ := exists_pointwiseLimitDiagram (p ≫ (sheavesOn.{u} X C).ι) (fun y ↦ by
    obtain ⟨d, hd, hlim⟩ := h (opObjEquiv y)
    refine ⟨d, ?_, hlim⟩
    simpa only [sheavesOnEvaluation, Equiv.symm_apply_apply, Category.assoc] using hd)
  have hbase (k : K _⦋0⦌) : PreservesSmallLimits.{u} ((functionSpaceVertexEquiv X.op C).symm
      ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
    rw [hc]
    exact (mem_sheavesOn_vertex.{u} X C _).1 (p.app (op ⦋0⦌) k).property
  have hrange : Subcomplex.range c ≤ sheavesOn.{u} X C := by
    apply simplicialJoin_range_le_fullSubcategory
    · apply range_le_fullSubcategory_of_vertices
      intro z
      obtain rfl : z = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact preservesSmallLimits_of_pointwise_limitDiagram.{u} c (fun x ↦ hval _) hbase
    · exact range_le_fullSubcategory_of_vertices _ _ hbase
  have hq (x : X _⦋0⦌) : Subcomplex.lift c hrange ≫ sheavesOnEvaluation.{u} X C x =
      c ≫ evalAtVertex (opObjEquiv.symm x) C := by
    rw [sheavesOnEvaluation, ← Category.assoc, Subcomplex.lift_ι]
  have hval' (x : X _⦋0⦌) :
      IsLimitDiagram (Subcomplex.lift c hrange ≫ sheavesOnEvaluation.{u} X C x) :=
    (hq x).symm ▸ hval _
  refine ⟨Subcomplex.lift c hrange, ?_, isLimitDiagram_sheavesOn_of_evaluation _ hval', hval'⟩
  apply (cancel_mono (sheavesOn.{u} X C).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hc]

/-- A cone in `Shv_C(X)` whose diagrams of values have limits is a limit cone iff all of its
evaluations at vertices of `X` are limit cones. -/
theorem isLimitDiagram_sheavesOn_iff {X C K : SSet.{v}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ (sheavesOn.{u} X C : SSet.{v}))
    (h : ∀ x : X _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c =
      (simplicialLeftConeDiagram.app K ≫ q) ≫ sheavesOnEvaluation.{u} X C x ∧
        IsLimitDiagram c) :
    IsLimitDiagram q ↔ ∀ x : X _⦋0⦌, IsLimitDiagram (q ≫ sheavesOnEvaluation.{u} X C x) := by
  refine ⟨fun hq x ↦ ?_, isLimitDiagram_sheavesOn_of_evaluation q⟩
  obtain ⟨r, hr, hlim, hval⟩ := exists_limitDiagram_sheavesOn _ h
  exact isLimitDiagram_comp_of_base_eq _ hr.symm hq hlim (hval x)

set_option backward.isDefEq.respectTransparency false in
/-- If the diagrams of values have limits, then the inclusion `Shv_C(X) ↪ Fun(Xᵒᵖ, C)` preserves
and reflects limits. -/
theorem isLimitDiagram_sheavesOn_ι_iff {X C K : SSet.{v}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ (sheavesOn.{u} X C : SSet.{v}))
    (h : ∀ x : X _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c =
      (simplicialLeftConeDiagram.app K ≫ q) ≫ sheavesOnEvaluation.{u} X C x ∧
        IsLimitDiagram c) :
    IsLimitDiagram (q ≫ (sheavesOn.{u} X C).ι) ↔ IsLimitDiagram q := by
  let : ((ihom X.op).obj C).Quasicategory := functorSimplicialSet_quasicategory X.op C
  refine ⟨isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) q, fun hq ↦ ?_⟩
  refine isLimitDiagram_functor_of_pointwise _ fun y ↦ ?_
  have hy := (isLimitDiagram_sheavesOn_iff q h).1 hq (opObjEquiv y)
  simpa only [sheavesOnEvaluation, Equiv.symm_apply_apply, Category.assoc] using hy

section FiniteLimits

variable {X C K : SSet.{v}} (hC : AdmitsFiniteColimits C.op)
include hC

private theorem exists_limitDiagram_of_finite_sheavesOn [K.Finite] (p : K ⟶ C) :
    ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c := by
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K p
  exact ⟨_, (simplicialOvercategoryVertexEquiv p c).property,
    (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩

variable [C.Quasicategory]

/-- If `C` has finite limits, a finite cone in `Shv_C(X)` is a limit cone iff its evaluations at
all vertices of `X` are limit cones. -/
theorem isLimitDiagram_sheavesOn_iff_of_finite [K.Finite]
    (q : simplicialLeftCone K ⟶ (sheavesOn.{u} X C : SSet.{v})) :
    IsLimitDiagram q ↔ ∀ x : X _⦋0⦌, IsLimitDiagram (q ≫ sheavesOnEvaluation.{u} X C x) :=
  isLimitDiagram_sheavesOn_iff q fun _ ↦ exists_limitDiagram_of_finite_sheavesOn hC _

variable (X) in
/-- `Shv_C(X)` has finite limits whenever `C` does. -/
theorem admitsFiniteColimits_op_sheavesOn :
    AdmitsFiniteColimits (sheavesOn.{u} X C : SSet.{v}).op := by
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim, -⟩ :=
    exists_limitDiagram_sheavesOn p fun _ ↦ exists_limitDiagram_of_finite_sheavesOn hC _
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

/-- Evaluation at a vertex of `X` is left exact on `Shv_C(X)`. -/
theorem isLeftExact_sheavesOnEvaluation (x : X _⦋0⦌) :
    IsLeftExact (sheavesOnEvaluation.{u} X C x) :=
  (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_sheavesOn.{u} X hC) _).2 fun _ _ q hq ↦
      (isLimitDiagram_sheavesOn_iff_of_finite hC q).1 hq x

variable (X) in
/-- The inclusion `Shv_C(X) ↪ Fun(Xᵒᵖ, C)` is left exact. -/
theorem isLeftExact_sheavesOn_ι : IsLeftExact (sheavesOn.{u} X C).ι := by
  let : ((ihom X.op).obj C).Quasicategory := functorSimplicialSet_quasicategory X.op C
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_sheavesOn.{u} X hC) _).2 fun _ _ q hq ↦
      (isLimitDiagram_sheavesOn_ι_iff q fun _ ↦
        exists_limitDiagram_of_finite_sheavesOn hC _).2 hq

/-- A square in `Shv_C(X)` is a pullback square iff its evaluations at all vertices of `X` are
pullback squares in `C`. -/
theorem isPullbackSquare_sheavesOn_iff
    (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ (sheavesOn.{u} X C : SSet.{v})) :
    IsPullbackSquare s ↔ ∀ x : X _⦋0⦌, IsPullbackSquare (s ≫ sheavesOnEvaluation.{u} X C x) :=
  isLimitDiagram_sheavesOn_iff_of_finite hC (K := (horn 2 (2 : Fin 3) : SSet.{v})) _

/-- Every cospan in `Shv_C(X)` extends to a pullback square. -/
theorem exists_isPullbackSquare_sheavesOn
    (p : (horn 2 (2 : Fin 3) : SSet.{v}) ⟶ (sheavesOn.{u} X C : SSet.{v})) :
    ∃ s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ (sheavesOn.{u} X C : SSet.{v}),
      simplicialJoinInr (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v}) ≫
        horn22LeftConeIsoSquare.hom ≫ s = p ∧ IsPullbackSquare s := by
  obtain ⟨q, hq, hlim, -⟩ :=
    exists_limitDiagram_sheavesOn p fun _ ↦ exists_limitDiagram_of_finite_sheavesOn hC _
  let r : simplicialJoin (Δ[0] : SSet.{v}) (horn 2 (2 : Fin 3) : SSet.{v}) ⟶
    (sheavesOn.{u} X C : SSet.{v}) := q
  have hr : horn22LeftConeIsoSquare.hom ≫ horn22LeftConeIsoSquare.inv ≫ r = r :=
    Iso.hom_inv_id_assoc _ _
  refine ⟨horn22LeftConeIsoSquare.inv ≫ r, ?_, ?_⟩
  · rw [hr]; exact hq
  · rw [IsPullbackSquare, hr]; exact hlim

end FiniteLimits

section FinalSheaf

private abbrev emptyLimitShape : SSet.{v} :=
  nerve (posetSubBelow (fun _ : PUnit.{v + 1} ↦ False) PUnit.unit)ᵒᵖ

private instance (n : SimplexCategoryᵒᵖ) : IsEmpty (emptyLimitShape.{v}.obj n) :=
  ⟨fun x ↦ (x.obj 0).unop.2.2⟩

private theorem const_app_zero_sheavesOn {A D : SSet.{v}} (d : D _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const d : A ⟶ D).app (op ⦋0⦌) a = d :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ D.map f.op d) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
    (by rw [op_id, D.map_id]; rfl)

private theorem isFinal_iff_constCone_sheavesOn {D : SSet.{v}} [D.Quasicategory] (d : D _⦋0⦌) :
    IsFinal D d ↔ IsLimitDiagram (K := emptyLimitShape) (SSet.const d) := by
  have : IsEmpty (posetSubBelow (fun _ : PUnit.{v + 1} ↦ False) PUnit.unit) := ⟨fun x ↦ x.2.2⟩
  have h := isFinal_iff_isLimitDiagram_posetCone_empty
    (fun _ : PUnit.{v + 1} ↦ False) (SSet.const d) PUnit.unit
  rwa [SSet.comp_const, const_app_zero_sheavesOn] at h

private theorem isFinal_app_iff_sheavesOn {A D : SSet.{v}} [D.Quasicategory] (f : A ⟶ D)
    (a : A _⦋0⦌) :
    IsFinal D (f.app (op ⦋0⦌) a) ↔
      IsLimitDiagram (K := emptyLimitShape) ((SSet.const a : simplicialLeftCone _ ⟶ A) ≫ f) :=
  (isFinal_iff_constCone_sheavesOn _).trans (Iff.of_eq (congrArg
    (fun d : simplicialLeftCone emptyLimitShape ⟶ D ↦ IsLimitDiagram d)
    (SSet.const_comp a f).symm))

private theorem emptyLimitShape_hom_ext {D : SSet.{v}} (f g : emptyLimitShape ⟶ D) : f = g := by
  ext n x
  exact isEmptyElim x

/-- If `C` has a final object, a sheaf in `Shv_C(X)` is final iff its value at every vertex of `X`
is final in `C`. -/
theorem isFinal_sheavesOn_iff {X C : SSet.{v}} [C.Quasicategory] (hC : ∃ c, IsFinal C c)
    (F : (sheavesOn.{u} X C : SSet.{v}) _⦋0⦌) :
    IsFinal (sheavesOn.{u} X C : SSet.{v}) F ↔
      ∀ x : X _⦋0⦌, IsFinal C ((sheavesOnEvaluation.{u} X C x).app (op ⦋0⦌) F) := by
  obtain ⟨c, hc⟩ := hC
  exact (isFinal_iff_constCone_sheavesOn F).trans ((isLimitDiagram_sheavesOn_iff _ fun _ ↦
    ⟨SSet.const c, emptyLimitShape_hom_ext _ _, (isFinal_iff_constCone_sheavesOn c).1 hc⟩).trans
      (forall_congr' fun _ ↦ (isFinal_app_iff_sheavesOn _ F).symm))

/-- The constant functor at a final object of `C` preserves all `u`-small limits. -/
theorem preservesSmallLimits_const_of_isFinal {X C : SSet.{v}} [C.Quasicategory]
    {c : C _⦋0⦌} (hc : IsFinal C c) :
    PreservesSmallLimits.{u} (SSet.const c : X.op ⟶ C) := by
  have h : PreservesSmallLimits.{u} ((functionSpaceVertexEquiv X.op C).symm
      ((SSet.const (functionSpaceVertexEquiv X.op C (SSet.const c)) :
        simplicialLeftCone emptyLimitShape ⟶ (ihom X.op).obj C).app (op ⦋0⦌)
        (simplicialLeftConeVertex emptyLimitShape))) :=
    preservesSmallLimits_of_pointwise_limitDiagram.{u} (K := emptyLimitShape)
      (SSet.const (functionSpaceVertexEquiv X.op C (SSet.const c)))
      (fun x ↦ (isFinal_app_iff_sheavesOn _ _).1 (by
        rwa [evalAtVertex_app_functionSpaceVertexEquiv, const_app_zero_sheavesOn]))
      (fun k ↦ (k.obj 0).unop.2.2.elim)
  intro K _ q hq
  have h' : IsLimitDiagram (q ≫ (functionSpaceVertexEquiv X.op C).symm
      ((SSet.const (functionSpaceVertexEquiv X.op C (SSet.const c)) :
        simplicialLeftCone emptyLimitShape ⟶ (ihom X.op).obj C).app (op ⦋0⦌)
        (simplicialLeftConeVertex emptyLimitShape))) := h q hq
  rwa [const_app_zero_sheavesOn, Equiv.symm_apply_apply] at h'

/-- `Shv_C(X)` has a final object whenever `C` does. -/
theorem exists_isFinal_sheavesOn (X : SSet.{v}) {C : SSet.{v}} [C.Quasicategory]
    (hC : ∃ c, IsFinal C c) :
    ∃ F, IsFinal (sheavesOn.{u} X C : SSet.{v}) F := by
  obtain ⟨c, hc⟩ := hC
  refine ⟨⟨functionSpaceVertexEquiv X.op C (SSet.const c),
    (mem_sheavesOn_vertex.{u} X C _).2 (preservesSmallLimits_const_of_isFinal.{u} hc)⟩,
      (isFinal_sheavesOn_iff.{u} ⟨c, hc⟩ _).2 fun x ↦ ?_⟩
  rwa [sheavesOnEvaluation_app_vertex, Equiv.symm_apply_apply, const_app_zero_sheavesOn]

end FinalSheaf

/-! ### Small and large space-valued sheaves (HTT Notation 6.3.5.16 & Remark 6.3.5.17) -/

/-- The ∞-category `Shv_S(X)` of small-space-valued sheaves on `X : SSet.{u + 1}`. -/
abbrev smallSpaceSheaves (X : SSet.{u + 1}) :
    ((ihom X.op).obj spaces.{u}).Subcomplex :=
  sheavesOn.{u, u + 1} X spaces.{u}

/-- The ∞-category `Shv_{Ŝ}(X)` of large-space-valued sheaves on `X : SSet.{u + 1}`, where
`Ŝ = spaces.{u + 1}` is the ∞-category of `(u + 1)`-small spaces. -/
abbrev largeSpaceSheaves (X : SSet.{u + 1}) :
    ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op).obj spaces.{u + 1}).Subcomplex :=
  sheavesOn.{u, u + 2} ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) spaces.{u + 1}

/-- Evaluation of `Shv_{Ŝ}(X)` at a vertex `x` of `X`. -/
abbrev largeSpaceSheavesEvaluation (X : SSet.{u + 1}) (x : X _⦋0⦌) :
    (largeSpaceSheaves.{u} X : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  sheavesOnEvaluation.{u, u + 2} ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) spaces.{u + 1}
    (ULift.up x)

/-- Every `(u + 1)`-small diagram in `Shv_{Ŝ}(X)` has a limit cone computed pointwise. -/
theorem exists_limitDiagram_largeSpaceSheaves (X : SSet.{u + 1}) {K : SSet.{u + 2}}
    [FunctorToTypes.Small.{u + 1} K] (p : K ⟶ (largeSpaceSheaves.{u} X : SSet.{u + 2})) :
    ∃ q : simplicialLeftCone K ⟶ (largeSpaceSheaves.{u} X : SSet.{u + 2}),
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q ∧
        ∀ x : X _⦋0⦌, IsLimitDiagram (q ≫ largeSpaceSheavesEvaluation X x) := by
  obtain ⟨q, hq, hlim, hval⟩ := exists_limitDiagram_sheavesOn p fun _ ↦
    let ⟨c, hc, _, hcl⟩ := exists_limitDiagram_spaces.{u + 1} _
    ⟨c, hc, hcl⟩
  exact ⟨q, hq, hlim, fun x ↦ hval (ULift.up x)⟩

/-- A square in `Shv_{Ŝ}(X)` is a pullback square iff it evaluates to a pullback square in
`spaces.{u + 1}` at every vertex of `X`. -/
theorem isPullbackSquare_largeSpaceSheaves_iff (X : SSet.{u + 1})
    (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSpaceSheaves.{u} X : SSet.{u + 2})) :
    IsPullbackSquare s ↔
      ∀ x : X _⦋0⦌, IsPullbackSquare (s ≫ largeSpaceSheavesEvaluation X x) := by
  rw [isPullbackSquare_sheavesOn_iff admitsFiniteColimits_op_spaces.{u + 1}]
  exact ⟨fun h x ↦ h (ULift.up x), fun h ⟨x⟩ ↦ h x⟩

/-- Every cospan in `Shv_{Ŝ}(X)` extends to a pullback square. -/
theorem exists_isPullbackSquare_largeSpaceSheaves (X : SSet.{u + 1})
    (p : (horn 2 (2 : Fin 3) : SSet.{u + 2}) ⟶ (largeSpaceSheaves.{u} X : SSet.{u + 2})) :
    ∃ s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSpaceSheaves.{u} X : SSet.{u + 2}),
      simplicialJoinInr (Δ[0] : SSet.{u + 2}) (horn 2 (2 : Fin 3) : SSet.{u + 2}) ≫
        horn22LeftConeIsoSquare.hom ≫ s = p ∧ IsPullbackSquare s :=
  exists_isPullbackSquare_sheavesOn admitsFiniteColimits_op_spaces.{u + 1} p

/-- A sheaf in `Shv_{Ŝ}(X)` is final iff its value at every vertex of `X` is final in
`spaces.{u + 1}`. -/
theorem isFinal_largeSpaceSheaves_iff (X : SSet.{u + 1})
    (F : (largeSpaceSheaves.{u} X : SSet.{u + 2}) _⦋0⦌) :
    IsFinal (largeSpaceSheaves.{u} X : SSet.{u + 2}) F ↔
      ∀ x : X _⦋0⦌, IsFinal spaces.{u + 1} ((largeSpaceSheavesEvaluation X x).app (op ⦋0⦌) F) := by
  rw [isFinal_sheavesOn_iff ⟨_, isFinal_onePointSpace.{u + 1}⟩]
  exact ⟨fun h x ↦ h (ULift.up x), fun h ⟨x⟩ ↦ h x⟩

/-- `Shv_{Ŝ}(X)` admits a final object. -/
theorem exists_isFinal_largeSpaceSheaves (X : SSet.{u + 1}) :
    ∃ F, IsFinal (largeSpaceSheaves.{u} X : SSet.{u + 2}) F :=
  exists_isFinal_sheavesOn _ ⟨_, isFinal_onePointSpace.{u + 1}⟩

end

end HigherToposTheory
