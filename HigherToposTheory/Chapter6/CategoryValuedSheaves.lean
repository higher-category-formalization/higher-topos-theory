module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.LargeUniverseToposSheaves
public import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection

/-!
# Complements on `Shv_C(X)` (HTT Notation 6.3.5.16)

[HTT Notation 6.3.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=644)
(April 9, 2017, printed p. 626) lets `Shv_C(X)` be the full subcategory of `Fun(Xᵒᵖ, C)` spanned by
the functors preserving small limits. For an arbitrary `C` this is
`UniversalToposSheafMorphisms.limitPreservingFunctors X C`, with pointwise limits, finite limits
and pullback squares; for `C = Ŝ` it is `LargeUniverseToposSheaves.largeSheaves X`. This module
adds what those two modules do not provide:

- `universalToposSheafMorphisms_preservesSmallLimits_iff`: the two copies of
  `PreservesSmallLimits` agree.
- `isLeftExact_limitPreservingFunctors_evaluation`, `isLeftExact_limitPreservingFunctors_ι`:
  evaluation at a vertex and the inclusion into `Fun(Xᵒᵖ, C)` are left exact when `C` has finite
  limits.
- `isFinal_limitPreservingFunctors_iff`, `preservesSmallLimits_const_of_isFinal`,
  `exists_isFinal_limitPreservingFunctors`: final objects of `Shv_C(X)` are computed pointwise and
  exist when `C` has a final object.
- `smallSpaceSheaves`: `Shv_S(X)`.
- `largeSheaves_eq_limitPreservingFunctors`: `Shv_{Ŝ}(X) = largeSheaves X` is
  `limitPreservingFunctors (U X) Ŝ`; `isFinal_largeSheaves_iff`, `exists_isFinal_largeSheaves`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

open LargeUniverseToposSheaves (PreservesSmallLimits largeSheaves)
open UniversalToposSheafMorphisms (limitPreservingFunctors mem_limitPreservingFunctors_obj_zero
  isLimitDiagram_limitPreservingFunctors_iff admitsFiniteColimits_op_limitPreservingFunctors)

noncomputable section

/-- **Comparison.** `UniversalToposSheafMorphisms.PreservesSmallLimits` (used by
`limitPreservingFunctors`) and `LargeUniverseToposSheaves.PreservesSmallLimits` (used by
`largeSheaves`) are the same predicate. -/
theorem universalToposSheafMorphisms_preservesSmallLimits_iff {B C : SSet.{v}} (f : B ⟶ C) :
    UniversalToposSheafMorphisms.PreservesSmallLimits.{u} f ↔ PreservesSmallLimits.{u} f :=
  Iff.rfl

/-! ### Left exactness of evaluation and of the inclusion -/

section FiniteLimits

variable {X C : SSet.{v}} (hC : AdmitsFiniteColimits C.op)
include hC

private theorem exists_limitDiagram_of_finite' {K : SSet.{v}} [K.Finite] (p : K ⟶ C) :
    ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = p ∧ IsLimitDiagram c := by
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K p
  exact ⟨_, (simplicialOvercategoryVertexEquiv p c).property,
    (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩

variable [C.Quasicategory]

/-- If `C` has finite limits, evaluation `Shv_C(X) ⟶ C` at a vertex `a` of `Xᵒᵖ` is left exact. -/
theorem isLeftExact_limitPreservingFunctors_evaluation (a : X.op _⦋0⦌) :
    IsLeftExact ((limitPreservingFunctors.{u} X C).ι ≫ evalAtVertex a C) :=
  (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_limitPreservingFunctors.{u} (X := X) hC) _).2 fun _ _ q hq ↦
      (isLimitDiagram_limitPreservingFunctors_iff.{u} q
        fun _ ↦ exists_limitDiagram_of_finite' hC _).1 hq a

variable (X) in
/-- If `C` has finite limits, the inclusion `Shv_C(X) ↪ Fun(Xᵒᵖ, C)` is left exact. -/
theorem isLeftExact_limitPreservingFunctors_ι :
    IsLeftExact (limitPreservingFunctors.{u} X C).ι := by
  let : ((ihom X.op).obj C).Quasicategory := functorSimplicialSet_quasicategory X.op C
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_limitPreservingFunctors.{u} (X := X) hC) _).2 fun _ _ q hq ↦
      isLimitDiagram_functor_of_pointwise _ fun a ↦ by
        simpa only [Category.assoc] using (isLimitDiagram_limitPreservingFunctors_iff.{u} q
          fun _ ↦ exists_limitDiagram_of_finite' hC _).1 hq a

end FiniteLimits

/-! ### Final objects -/

section FinalSheaf

private abbrev emptyLimitShape : SSet.{v} :=
  nerve (posetSubBelow (fun _ : PUnit.{v + 1} ↦ False) PUnit.unit)ᵒᵖ

private instance (n : SimplexCategoryᵒᵖ) : IsEmpty (emptyLimitShape.{v}.obj n) :=
  ⟨fun x ↦ (x.obj 0).unop.2.2⟩

private theorem const_app_zero_final {A D : SSet.{v}} (d : D _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const d : A ⟶ D).app (op ⦋0⦌) a = d :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ D.map f.op d) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
    (by rw [op_id, D.map_id]; rfl)

private theorem isFinal_iff_constCone_final {D : SSet.{v}} [D.Quasicategory] (d : D _⦋0⦌) :
    IsFinal D d ↔ IsLimitDiagram (K := emptyLimitShape) (SSet.const d) := by
  have : IsEmpty (posetSubBelow (fun _ : PUnit.{v + 1} ↦ False) PUnit.unit) := ⟨fun x ↦ x.2.2⟩
  have h := isFinal_iff_isLimitDiagram_posetCone_empty
    (fun _ : PUnit.{v + 1} ↦ False) (SSet.const d) PUnit.unit
  rwa [SSet.comp_const, const_app_zero_final] at h

private theorem isFinal_app_iff_final {A D : SSet.{v}} [D.Quasicategory] (f : A ⟶ D)
    (a : A _⦋0⦌) :
    IsFinal D (f.app (op ⦋0⦌) a) ↔
      IsLimitDiagram (K := emptyLimitShape) ((SSet.const a : simplicialLeftCone _ ⟶ A) ≫ f) :=
  (isFinal_iff_constCone_final _).trans (Iff.of_eq (congrArg
    (fun d : simplicialLeftCone emptyLimitShape ⟶ D ↦ IsLimitDiagram d)
    (SSet.const_comp a f).symm))

private theorem emptyLimitShape_hom_ext {D : SSet.{v}} (f g : emptyLimitShape ⟶ D) : f = g := by
  ext n x
  exact isEmptyElim x

/-- If `C` has a final object, a sheaf in `Shv_C(X)` is final iff its value at every vertex of
`Xᵒᵖ` is final in `C`. -/
theorem isFinal_limitPreservingFunctors_iff {X C : SSet.{v}} [C.Quasicategory]
    (hC : ∃ c, IsFinal C c) (F : (limitPreservingFunctors.{u} X C : SSet.{v}) _⦋0⦌) :
    IsFinal (limitPreservingFunctors.{u} X C : SSet.{v}) F ↔
      ∀ a : X.op _⦋0⦌,
        IsFinal C (((limitPreservingFunctors.{u} X C).ι ≫ evalAtVertex a C).app (op ⦋0⦌) F) := by
  obtain ⟨c, hc⟩ := hC
  exact (isFinal_iff_constCone_final F).trans
    ((isLimitDiagram_limitPreservingFunctors_iff.{u} _ fun _ ↦
      ⟨SSet.const c, emptyLimitShape_hom_ext _ _, (isFinal_iff_constCone_final c).1 hc⟩).trans
      (forall_congr' fun _ ↦ (isFinal_app_iff_final _ F).symm))

/-- The constant functor at a final object of `C` preserves all `u`-small limits. -/
theorem preservesSmallLimits_const_of_isFinal {X C : SSet.{v}} [C.Quasicategory]
    {c : C _⦋0⦌} (hc : IsFinal C c) :
    PreservesSmallLimits.{u} (SSet.const c : X.op ⟶ C) := by
  have h : UniversalToposSheafMorphisms.PreservesSmallLimits.{u}
      ((functionSpaceVertexEquiv X.op C).symm
      ((SSet.const (functionSpaceVertexEquiv X.op C (SSet.const c)) :
        simplicialLeftCone emptyLimitShape ⟶ (ihom X.op).obj C).app (op ⦋0⦌)
        (simplicialLeftConeVertex emptyLimitShape))) :=
    UniversalToposSheafMorphisms.preservesSmallLimits_of_pointwise_limitDiagram.{u}
      (K := emptyLimitShape)
      (SSet.const (functionSpaceVertexEquiv X.op C (SSet.const c)))
      (fun a ↦ (isFinal_app_iff_final _ _).1 (by
        rwa [evalAtVertex_app_functionSpaceVertexEquiv, const_app_zero_final]))
      (fun k ↦ (k.obj 0).unop.2.2.elim)
  intro K _ q hq
  have h' : IsLimitDiagram (q ≫ (functionSpaceVertexEquiv X.op C).symm
      ((SSet.const (functionSpaceVertexEquiv X.op C (SSet.const c)) :
        simplicialLeftCone emptyLimitShape ⟶ (ihom X.op).obj C).app (op ⦋0⦌)
        (simplicialLeftConeVertex emptyLimitShape))) := h q hq
  rwa [const_app_zero_final, Equiv.symm_apply_apply] at h'

/-- `Shv_C(X)` has a final object whenever `C` does. -/
theorem exists_isFinal_limitPreservingFunctors (X : SSet.{v}) {C : SSet.{v}} [C.Quasicategory]
    (hC : ∃ c, IsFinal C c) :
    ∃ F, IsFinal (limitPreservingFunctors.{u} X C : SSet.{v}) F := by
  obtain ⟨c, hc⟩ := hC
  refine ⟨⟨functionSpaceVertexEquiv X.op C (SSet.const c),
    (mem_limitPreservingFunctors_obj_zero.{u} X C _).2
      ((universalToposSheafMorphisms_preservesSmallLimits_iff _).2
        (preservesSmallLimits_const_of_isFinal.{u} hc))⟩,
      (isFinal_limitPreservingFunctors_iff.{u} ⟨c, hc⟩ _).2 fun a ↦ ?_⟩
  change IsFinal C
    ((evalAtVertex a C).app (op ⦋0⦌) (functionSpaceVertexEquiv X.op C (SSet.const c)))
  rwa [evalAtVertex_app_functionSpaceVertexEquiv, const_app_zero_final]

end FinalSheaf

/-! ### Small and large space-valued sheaves (HTT Notation 6.3.5.16 & Remark 6.3.5.17) -/

/-- The ∞-category `Shv_S(X)` of small-space-valued sheaves on `X : SSet.{u + 1}`. -/
abbrev smallSpaceSheaves (X : SSet.{u + 1}) :
    ((ihom X.op).obj spaces.{u}).Subcomplex :=
  limitPreservingFunctors.{u, u + 1} X spaces.{u}

/-- **Bridge between #1711 and #1700.** `Shv_{Ŝ}(X) = largeSheaves X`, the ∞-category of
large-space-valued sheaves on `X : SSet.{u + 1}` with `Ŝ = spaces.{u + 1}`, is
`limitPreservingFunctors (U X) Ŝ` for the universe lift `U X` of `X`. -/
theorem largeSheaves_eq_limitPreservingFunctors (X : SSet.{u + 1}) :
    largeSheaves.{u} X =
      limitPreservingFunctors.{u, u + 2} ((SSet.uliftFunctor.{u + 2, u + 1}).obj X)
        spaces.{u + 1} :=
  rfl

/-- A sheaf in `Shv_{Ŝ}(X)` is final iff its value at every vertex of `U(Xᵒᵖ)` is final in
`spaces.{u + 1}`. -/
theorem isFinal_largeSheaves_iff (X : SSet.{u + 1})
    (F : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌) :
    IsFinal (largeSheaves.{u} X : SSet.{u + 2}) F ↔
      ∀ x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌,
        IsFinal spaces.{u + 1} (((largeSheaves.{u} X).ι ≫ evalAtVertex x spaces.{u + 1}).app
          (op ⦋0⦌) F) :=
  isFinal_limitPreservingFunctors_iff (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj X)
    ⟨_, isFinal_onePointSpace.{u + 1}⟩ F

/-- `Shv_{Ŝ}(X)` admits a final object. -/
theorem exists_isFinal_largeSheaves (X : SSet.{u + 1}) :
    ∃ F, IsFinal (largeSheaves.{u} X : SSet.{u + 2}) F :=
  exists_isFinal_limitPreservingFunctors ((SSet.uliftFunctor.{u + 2, u + 1}).obj X)
    ⟨_, isFinal_onePointSpace.{u + 1}⟩

end

end HigherToposTheory
