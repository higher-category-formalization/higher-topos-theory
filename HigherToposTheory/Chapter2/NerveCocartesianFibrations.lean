module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.NerveCartesianFibrations
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# CoCartesian fibrations of ordinary nerves

HTT Remark 2.4.2.2 (April 9, 2017, printed p. 121,
[PDF p. 139](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=139)) says that the nerve of a
functor `F : C ⥤ D` of ordinary categories is a Cartesian fibration exactly when `F` is a
Grothendieck fibration. `NerveCartesianFibrations` proves this, together with the description of
the Cartesian edges. Definition 2.4.2.1 on the same page defines coCartesian fibrations through
opposites. This file gives the dual statements, which the remark does not print.

* `isCocartesianEdge_nerveMap_iff_isStronglyCocartesian`: the edge of `N(C)` given by
  `φ : a ⟶ b` is coCartesian for `N(F)` exactly when `φ` is strongly coCartesian over `F φ` in
  the sense of Mathlib's `Functor.IsStronglyCocartesian`.
* `isCocartesianFibration_nerveMap_iff`: `N(F)` is a coCartesian fibration exactly when every
  arrow `F a ⟶ S` of `D` has a strongly coCartesian lift with source `a`. This is the usual
  definition of a Grothendieck opfibration. The pinned Mathlib has no class for it, so the
  condition is written out. `isCocartesianFibration_nerveMap_iff_isFibered_op` states it as
  `F.op.IsFibered`.

Nothing is proved by a new horn analysis. The Book coCartesian notions for `N(F)` are the
Cartesian notions for `N(F)ᵒᵖ`, the natural isomorphism `nerveOpIso` identifies `N(F)ᵒᵖ` with
`N(Fᵒᵖ)`, and the Cartesian case applies to `Fᵒᵖ`. The comparison of Mathlib's two predicates is
`isStronglyCartesian_op_iff`: `φ.op` is strongly Cartesian over `f.op` for `F.op` exactly when
`φ` is strongly coCartesian over `f` for `F`.

As for the Cartesian case, the factorization is required over every arrow of the base. Mathlib's
weaker `Functor.IsCocartesian` asks for it over identities only and does not suffice.

The statements are for `C D : Type u` with `[Category.{v} C] [Category.{v} D]`, the universes
of Mathlib's `nerveMap`.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

open NerveSimplices

/-! ### Opposites of lifts and of strongly Cartesian arrows -/

/-- An arrow `φ` of `C` lies over `f` for `F` exactly when `φ.op` lies over `f.op` for
`F.op`. -/
theorem isHomLift_op_iff (F : C ⥤ D) {R S : D} {a b : C} (f : R ⟶ S) (φ : a ⟶ b) :
    F.op.IsHomLift f.op φ.op ↔ F.IsHomLift f φ := by
  constructor
  · intro h
    have key : ∀ {R' S' : Dᵒᵖ} {a' b' : Cᵒᵖ} (g : R' ⟶ S') (ψ : a' ⟶ b'),
        F.op.IsHomLift g ψ → F.IsHomLift g.unop ψ.unop := by
      intro R' S' a' b' g ψ hg
      subst_hom_lift F.op g ψ
      exact (inferInstance : F.IsHomLift (F.map ψ.unop) ψ.unop)
    exact key f.op φ.op h
  · intro h
    subst_hom_lift F f φ
    exact (inferInstance : F.op.IsHomLift (F.op.map φ.op) φ.op)

/-- The comparison of Mathlib's two universal properties under passage to opposite categories.
For `F : C ⥤ D`, the arrow `φ.op` is strongly Cartesian over `f.op` for `F.op` exactly when `φ`
is strongly coCartesian over `f` for `F`. -/
theorem isStronglyCartesian_op_iff (F : C ⥤ D) {R S : D} {a b : C} (f : R ⟶ S) (φ : a ⟶ b) :
    F.op.IsStronglyCartesian f.op φ.op ↔ F.IsStronglyCocartesian f φ := by
  constructor
  · intro h
    have hφ : F.IsHomLift f φ := (isHomLift_op_iff F f φ).1 h.toIsHomLift
    refine ⟨fun {b'} g φ' hφ' => ?_⟩
    have hlift : F.op.IsHomLift (g.op ≫ f.op) φ'.op := (isHomLift_op_iff F (f ≫ g) φ').2 hφ'
    obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ :=
      h.universal_property' (a' := op b') g.op φ'.op
    refine ⟨χ.unop, ⟨(isHomLift_op_iff F g χ.unop).1 hχ, Quiver.Hom.op_inj hfac⟩,
      fun χ' hχ' => ?_⟩
    exact congrArg Quiver.Hom.unop
      (huniq χ'.op ⟨(isHomLift_op_iff F g χ').2 hχ'.1, congrArg Quiver.Hom.op hχ'.2⟩)
  · intro h
    have hφ : F.op.IsHomLift f.op φ.op := (isHomLift_op_iff F f φ).2 h.toIsHomLift
    refine ⟨fun {a'} g φ' hφ' => ?_⟩
    have hlift : F.IsHomLift (f ≫ g.unop) φ'.unop :=
      (isHomLift_op_iff F (f ≫ g.unop) φ'.unop).1 hφ'
    obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ :=
      h.universal_property' (b' := a'.unop) g.unop φ'.unop
    refine ⟨χ.op, ⟨(isHomLift_op_iff F g.unop χ).2 hχ, congrArg Quiver.Hom.op hfac⟩,
      fun χ' hχ' => ?_⟩
    exact congrArg Quiver.Hom.op
      (huniq χ'.unop ⟨(isHomLift_op_iff F g.unop χ'.unop).1 hχ'.1,
        congrArg Quiver.Hom.unop hχ'.2⟩)

/-! ### Transport along the opposite of the nerve -/

/-- Under `nerveOpIso`, the edge of `N(Cᵒᵖ)` given by `φ.op` is the reversed edge of `N(C)ᵒᵖ`
given by `φ`. -/
private theorem edge_op_comp_nerveOpIso_hom {a b : C} (φ : a ⟶ b) :
    edge φ.op ≫ (nerveOpIso C).hom =
      LeanFormalizations.Quasicategories.opEdgeMap (edge φ) := by
  let s : (nerve Cᵒᵖ) _⦋1⦌ := ComposableArrows.mk₁ φ.op
  change SSet.yonedaEquiv.symm s ≫ (nerveOpIso C).hom = _
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  apply SSet.opObjEquiv.injective
  refine ComposableArrows.ext₁ (nerveOpIso_hom_app_obj C s 0) (nerveOpIso_hom_app_obj C s 1) ?_
  exact (nerveOpIso_hom_app_map C s (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans rfl

/-- Cartesian edges correspond under an isomorphism of maps. -/
private theorem isCartesianEdge_iff_of_iso {X X' S S' : SSet.{u}} (eX : X ≅ X')
    (eS : S ≅ S') {p : X ⟶ S} {p' : X' ⟶ S'} (hp : p ≫ eS.hom = eX.hom ≫ p')
    {f : (Δ[1] : SSet.{u}) ⟶ X} {f' : (Δ[1] : SSet.{u}) ⟶ X'}
    (hf : f ≫ eX.hom = f') : IsCartesianEdge p f ↔ IsCartesianEdge p' f' := by
  have pb₁ : IsPullback eX.hom p p' eS.hom := IsPullback.of_horiz_isIso ⟨hp.symm⟩
  have pb₂ : IsPullback eX.inv p' p eS.inv :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hp, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]⟩
  refine ⟨fun h ↦ isCartesianEdge_of_isPullback pb₂ f' ?_,
    fun h ↦ isCartesianEdge_of_isPullback pb₁ f ?_⟩
  · rw [← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]; exact h
  · rw [hf]; exact h

/-! ### CoCartesian edges and coCartesian fibrations -/

/-- The dual of the description of Cartesian edges in HTT Remark 2.4.2.2. For the nerve of a
functor `F : C ⥤ D`, the edge of `N(C)` given by `φ : a ⟶ b` is coCartesian for `N(F)` (the
definition before HTT Proposition 2.4.1.8) exactly when `φ` is a strongly coCartesian morphism
over `F φ` in Mathlib's sense. -/
theorem isCocartesianEdge_nerveMap_iff_isStronglyCocartesian (F : C ⥤ D) {a b : C}
    (φ : a ⟶ b) :
    IsCocartesianEdge (nerveMap F) (yonedaEquiv.symm (ComposableArrows.mk₁ φ)) ↔
      F.IsStronglyCocartesian (F.map φ) φ := by
  change IsCartesianEdge (opFunctor.map (nerveMap F))
    (LeanFormalizations.Quasicategories.opEdgeMap (edge φ)) ↔ _
  rw [← isCartesianEdge_iff_of_iso (nerveOpIso C) (nerveOpIso D)
      (nerveMap_op_comp_nerveOpIso_hom F) (edge_op_comp_nerveOpIso_hom φ)]
  exact (isCartesianEdge_nerveMap_iff_isStronglyCartesian F.op φ.op).trans
    (isStronglyCartesian_op_iff F (F.map φ) φ)

/-- The same characterization for an arbitrary edge `e` of `N(C)`, written through the
morphism of `C` that it classifies. -/
theorem isCocartesianEdge_nerveMap_iff_isStronglyCocartesian_hom (F : C ⥤ D)
    (e : (Δ[1] : SSet.{max u v}) ⟶ nerve C) :
    IsCocartesianEdge (nerveMap F) e ↔
      F.IsStronglyCocartesian (F.map (yonedaEquiv e).hom) (yonedaEquiv e).hom := by
  have he : yonedaEquiv.symm (ComposableArrows.mk₁ (yonedaEquiv e).hom) = e :=
    (congrArg yonedaEquiv.symm
      (ComposableArrows.arrowEquiv.symm_apply_apply (yonedaEquiv e))).trans
      (yonedaEquiv.symm_apply_apply e)
  rw [← isCocartesianEdge_nerveMap_iff_isStronglyCocartesian, he]

/-- For a functor `F : C ⥤ D` of ordinary categories, the nerve `N(F)` is a coCartesian
fibration (HTT Definition 2.4.2.1) if and only if `F.op` is a Grothendieck fibration. The
opposite of `N(F)` is isomorphic to `N(F.op)`, and HTT Remark 2.4.2.2 applies to `F.op`. -/
theorem isCocartesianFibration_nerveMap_iff_isFibered_op (F : C ⥤ D) :
    IsCocartesianFibration (nerveMap F) ↔ F.op.IsFibered := by
  rw [← isCartesianFibration_nerveMap_iff_isFibered]
  change IsCartesianFibration (opFunctor.map (nerveMap F)) ↔ _
  have hp := nerveMap_op_comp_nerveOpIso_hom F
  have pb₁ : IsPullback (nerveOpIso C).hom (nerveMap F.op) (opFunctor.map (nerveMap F))
      (nerveOpIso D).hom := IsPullback.of_horiz_isIso ⟨hp.symm⟩
  have pb₂ : IsPullback (nerveOpIso C).inv (opFunctor.map (nerveMap F)) (nerveMap F.op)
      (nerveOpIso D).inv :=
    IsPullback.of_horiz_isIso ⟨by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hp, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]⟩
  exact ⟨isCartesianFibration_of_isPullback pb₁, isCartesianFibration_of_isPullback pb₂⟩

/-- A functor `F.op` is a Grothendieck fibration exactly when `F` is a Grothendieck
opfibration: every arrow `F a ⟶ S` of the base has a strongly coCartesian lift with source
`a`. -/
theorem isFibered_op_iff (F : C ⥤ D) :
    F.op.IsFibered ↔
      ∀ (a : C) (S : D) (f : F.obj a ⟶ S),
        ∃ (b : C) (φ : a ⟶ b), F.IsStronglyCocartesian f φ := by
  constructor
  · intro _ a S f
    obtain ⟨b, φ, _⟩ :=
      Functor.IsPreFibered.exists_isCartesian' (p := F.op) (a := op a) (R := op S) f.op
    have hφ : F.op.IsStronglyCartesian f.op φ := inferInstance
    exact ⟨b.unop, φ.unop, (isStronglyCartesian_op_iff F f φ.unop).1 hφ⟩
  · intro h
    refine Functor.IsFibered.of_exists_isStronglyCartesian (fun a R f => ?_)
    obtain ⟨b, φ, hφ⟩ := h a.unop R.unop f.unop
    exact ⟨op b, φ.op, (isStronglyCartesian_op_iff F f.unop φ).2 hφ⟩

/-- The dual of HTT Remark 2.4.2.2. For a functor `F : C ⥤ D` of ordinary categories, the
nerve `N(F)` is a coCartesian fibration (Definition 2.4.2.1) if and only if `F` is a
Grothendieck opfibration: every arrow `f : F a ⟶ S` of `D` has a strongly coCartesian lift
`φ : a ⟶ b`. That `N(F)` is an inner fibration is `innerFibration_nerveMap`. -/
theorem isCocartesianFibration_nerveMap_iff (F : C ⥤ D) :
    IsCocartesianFibration (nerveMap F) ↔
      ∀ (a : C) (S : D) (f : F.obj a ⟶ S),
        ∃ (b : C) (φ : a ⟶ b), F.IsStronglyCocartesian f φ :=
  (isCocartesianFibration_nerveMap_iff_isFibered_op F).trans (isFibered_op_iff F)

end Nerve

end HigherToposTheory
