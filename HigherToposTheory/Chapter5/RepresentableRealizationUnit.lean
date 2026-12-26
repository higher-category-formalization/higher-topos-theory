module

public import HigherToposTheory.Chapter5.EnrichedPresheafRealizationQuillen

/-!
# The weighted-realization unit on representable generators

In the comparison of simplicial presentations for
[HTT Remark A.3.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930)
(April 2017, printed p. 912), a first test is the unit of the weighted-realization adjunction
on representables. At a pair of generators its component is the original enriched Hom map
of the presenting functor, after the canonical identification of the realized representable.
If the tensor unit is cofibrant and the coefficient object at the generator is fibrant,
this also tests invertibility of the unit of the derived adjunction at that representable.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Category Limits MonoidalCategory Opposite HomotopicalAlgebra

open scoped MonoidalClosed

universe u v w a h

namespace HigherToposTheory.EnrichedPresheafWeightedRealization

open EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {C : Type w} [EnrichedCategory V C]

/-- The enriched Yoneda bijection transfers the lifting property of the tensor unit to
each representable in a projective model structure. -/
theorem isCofibrant_representable_of_projective [ModelCategory V] [IsCofibrant (𝟙_ V)]
    [ModelCategory (EnrichedPresheaf V C)]
    (hC : cofibrations (EnrichedPresheaf V C) = EnrichedFunctorCategory.projectiveCofibrations)
    (c : C) : IsCofibrant (representable (V := V) c) := by
  rw [isCofibrant_iff, cofibration_iff, hC]
  intro E F p hp
  refine ⟨fun {f b} _ ↦ ?_⟩
  let j := initial.to (𝟙_ V)
  let v := component p (op c)
  have h : HasLiftingProperty j v :=
    MorphismProperty.hasLiftingProperty_of_wfs (W₁ := cofibrations V) (W₂ := trivialFibrations V)
      j v (mem_cofibrations _) ⟨hp.1 (op c), hp.2 (op c)⟩
  let sq : CommSq (initial.to _) j v (yonedaEquiv c F b) := ⟨initial.hom_ext _ _⟩
  refine CommSq.HasLift.mk' ⟨(yonedaEquiv c E).symm sq.lift, initial.hom_ext _ _, ?_⟩
  apply (yonedaEquiv c F).injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact sq.fac_right

section Unit

variable {M : Type a} [Category.{h} M] [EnrichedOrdinaryCategory V M]
  (T : EnrichedTensors V M) (g : EnrichedFunctor V C M)
  [HasColimitsOfShape (Discrete C) M] [HasColimitsOfShape (Discrete (C × C)) M]
  [HasCoequalizers M]

/-- Compare the actual unit at the representable at `c` with the `x,c` action of `g`. -/
theorem component_unit_comp_realizationRepresentableIso (c x : C) :
    component (V := V) (C := Cᵒᵖ) (A := V) ((realizationAdjunction T g).unit.app (representable c) ≫
      (coefficientFunctor g).map (realizationRepresentableIso T g c).hom) (op x) = g.map x c := by
  rw [component_comp, component_realizationAdjunction_unit]
  erw [component_coefficientMap, ← T.homEquiv_naturality, summand_realizationRepresentableIso_hom,
    Equiv.apply_symm_apply]

/-- The component also computes the map obtained using any prescribed comparison `g(c) ⟶ Z`. -/
theorem component_unit_comp_comparison (c x : C) {Z : M} (q : g.obj c ⟶ Z) :
    component (V := V) (C := Cᵒᵖ) (A := V) ((realizationAdjunction T g).unit.app (representable c) ≫
      (coefficientFunctor g).map ((realizationRepresentableIso T g c).hom ≫ q)) (op x) =
      g.map x c ≫ eHomWhiskerLeft V (g.obj x) q := by
  rw [Functor.map_comp, ← assoc, component_comp, component_unit_comp_realizationRepresentableIso]
  erw [component_coefficientMap]

/-- A componentwise morphism property invariant under isomorphism tests the original unit
at a representable exactly on the corresponding enriched Hom maps. -/
theorem componentwise_unit_representable_iff (P : MorphismProperty V) [P.RespectsIso] (c : C) :
    componentwise (V := V) (C := Cᵒᵖ) (A := V) P ((realizationAdjunction T g).unit.app (representable c)) ↔
      ∀ x : C, P (g.map x c) := by
  have test (x : C) :
      P (component (V := V) (C := Cᵒᵖ) (A := V)
        ((realizationAdjunction T g).unit.app (representable c)) (op x)) ↔ P (g.map x c) := by
    rw [← component_unit_comp_realizationRepresentableIso T g c x, component_comp]
    let e := (realizationRepresentableIso T g c)
    let a := (coefficientFunctor g).mapIso e
    let b := (evaluation (V := V) (A := V) (op x)).mapIso a
    exact (P.cancel_right_of_respectsIso _ b.hom).symm
  exact ⟨fun h x ↦ (test x).1 (h (op x)), fun h x ↦ (test x.unop).2 (h x.unop)⟩

/-- With the projective weak equivalences, the units at all representables are weak
equivalences exactly when the presenting functor induces weak equivalences on all Homs. -/
theorem weakEquivalence_unit_representables_iff [ModelCategory V]
    [ModelCategory (EnrichedPresheaf V C)]
    (hW : weakEquivalences (EnrichedPresheaf V C) = EnrichedFunctorCategory.diagramWeakEquivalences) :
    (∀ c : C, WeakEquivalence ((realizationAdjunction T g).unit.app (representable c))) ↔
      ∀ c x : C, WeakEquivalence (g.map x c) := by
  simp only [weakEquivalence_iff, hW, EnrichedFunctorCategory.diagramWeakEquivalences,
    componentwise_unit_representable_iff]

/-- At a cofibrant input, any weak equivalence from the left-adjoint value to a fibrant
object computes invertibility of the derived unit using its ordinary adjunct. -/
private theorem isIso_derivedUnit_iff_weakEquivalence_adjunct {A B : Type*} [Category* A]
    [Category* B] [ModelCategory A] [ModelCategory B] {L : A ⥤ B} {R : B ⥤ A}
    {adj : L ⊣ R} (h : IsQuillenAdjunction adj) (X : A) [IsCofibrant X]
    {Y : B} [IsFibrant Y] (f : L.obj X ⟶ Y) [WeakEquivalence f] :
    IsIso (h.derivedAdjunction.unit.app ((weakEquivalences A).Q.obj X)) ↔
      WeakEquivalence (adj.homEquiv X Y f) := by
  have : IsIso ((weakEquivalences B).Q.map f) := (weakEquivalence_iff_localization_isIso f).1 inferInstance
  have eq := h.derived_homEquiv f
  rw [Adjunction.homEquiv_unit] at eq
  rw [weakEquivalence_iff_localization_isIso,
    ← isIso_comp_right_iff _ (h.rightComparison.app Y), ← eq, isIso_comp_right_iff]

/-- If `g(c)` is fibrant, the derived unit at the projectively cofibrant representable
at `c` is invertible exactly when every original map on Homs into `c` is a weak equivalence. -/
theorem isIso_derivedUnit_representable_iff [ModelCategory V] [ModelCategory M]
    [ModelCategory (EnrichedPresheaf V C)] [IsCofibrant (𝟙_ V)]
    (hC : cofibrations (EnrichedPresheaf V C) = EnrichedFunctorCategory.projectiveCofibrations)
    (hW : weakEquivalences (EnrichedPresheaf V C) = EnrichedFunctorCategory.diagramWeakEquivalences)
    (h : IsQuillenAdjunction (realizationAdjunction T g)) (c : C) [IsFibrant (g.obj c)] :
    IsIso (h.derivedAdjunction.unit.app ((weakEquivalences (EnrichedPresheaf V C)).Q.obj
      (representable c))) ↔ ∀ x : C, WeakEquivalence (g.map x c) := by
  let e := realizationRepresentableIso T g c
  have := isCofibrant_representable_of_projective hC c
  rw [isIso_derivedUnit_iff_weakEquivalence_adjunct h _ e.hom, Adjunction.homEquiv_unit,
    weakEquivalence_iff, hW]
  change (∀ x : Cᵒᵖ, weakEquivalences V (component _ x)) ↔ _
  constructor
  · intro hw x
    apply (weakEquivalence_iff _).2
    simpa only [e, component_unit_comp_realizationRepresentableIso] using hw (op x)
  · intro hg x
    change weakEquivalences V (component _ (op x.unop))
    rw [component_unit_comp_realizationRepresentableIso]
    exact (weakEquivalence_iff _).1 (hg x.unop)

end Unit

end HigherToposTheory.EnrichedPresheafWeightedRealization
