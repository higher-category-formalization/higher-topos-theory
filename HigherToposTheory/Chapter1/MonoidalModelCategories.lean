module

public import HigherToposTheory.Chapter1.LeftQuillenBifunctors
public import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
public import HigherToposTheory.Chapter1.ClosedSelfEnrichment

/-!
# Monoidal model categories

[HTT Definition A.3.1.2 and Remark A.3.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=869)
(April 9, 2017, printed p. 851).

`IsMonoidalModelCategory` has the three source conditions. In particular the tensor unit
is cofibrant and both one-variable tensor functors have right adjoints. The conditions do
not depend on the order of the two tensor factors.

Remark A.3.1.3 mentions a weaker unit condition without naming one. We use the unit axiom of
Hovey, *Model Categories*, Definition 4.2.6: replacing the unit by a cofibrant object does not
change its tensor with a cofibrant object, up to weak equivalence. It follows from the source
condition, by Ken Brown's lemma. The tensor factor has to be cofibrant: a cofibrant unit does
not make the tensor with an arbitrary object preserve weak equivalences.
`Examples/MonoidalModelCategories.lean` has a model structure with the weak condition whose
unit is not cofibrant.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

universe w v u

variable (S : Type u) [Category.{v} S] [MonoidalCategory S] [ModelCategory S]

/-- **HTT Definition A.3.1.2.** A monoidal category with a model structure is a monoidal model
category if the tensor product is a left Quillen bifunctor, the unit is cofibrant and
the monoidal structure is closed. As in HTT A.1.3.4, closed means that both functors
`a ⊗ -` and `- ⊗ a` have right adjoints. -/
class IsMonoidalModelCategory : Prop where
  /-- (i) The tensor product is a left Quillen bifunctor. -/
  tensor : IsLeftQuillenBifunctor (curriedTensor S)
  /-- (ii) The unit object is cofibrant. -/
  isCofibrant_unit : IsCofibrant (𝟙_ S)
  /-- (iii) The functors `a ⊗ -` have right adjoints. -/
  tensorLeft_isLeftAdjoint (a : S) : (tensorLeft a).IsLeftAdjoint
  /-- (iii) The functors `- ⊗ a` have right adjoints. -/
  tensorRight_isLeftAdjoint (a : S) : (tensorRight a).IsLeftAdjoint

variable {S}

/-- For a closed monoidal structure the tensor product preserves colimits in each variable, so
that condition (i) reduces to the pushout-product axiom. -/
theorem isMonoidalModelCategory_iff :
    IsMonoidalModelCategory S ↔
      PushoutProductModelAxiom (curriedTensor S) ∧ IsCofibrant (𝟙_ S) ∧
        Nonempty (MonoidalClosed S) ∧ Nonempty (MonoidalClosed Sᴹᵒᵖ) := by
  rw [monoidalClosed_iff_tensorLeft_isLeftAdjoint,
    monoidalClosed_mop_iff_tensorRight_isLeftAdjoint]
  constructor
  · intro h
    exact ⟨h.tensor.2.2, h.isCofibrant_unit, h.tensorLeft_isLeftAdjoint,
      h.tensorRight_isLeftAdjoint⟩
  · rintro ⟨hp, hu, hl, hr⟩
    refine ⟨⟨fun X ↦ ?_, fun X ↦ ?_, hp⟩, hu, hl, hr⟩
    · have := hl X
      exact (Adjunction.ofIsLeftAdjoint (tensorLeft X)).leftAdjoint_preservesColimits
    · have := hr X
      exact (Adjunction.ofIsLeftAdjoint (tensorRight X)).leftAdjoint_preservesColimits

/-- The definition does not depend on the order of the tensor factors. The source and Mathlib
compose enriched homs in opposite orders, which reverses the tensor product. -/
theorem isMonoidalModelCategory_iff_reversed :
    IsMonoidalModelCategory S ↔
      IsLeftQuillenBifunctor (curriedTensor S).flip ∧ IsCofibrant (𝟙_ S) ∧
        (∀ a : S, (tensorRight a).IsLeftAdjoint) ∧ ∀ a : S, (tensorLeft a).IsLeftAdjoint := by
  rw [isLeftQuillenBifunctor_flip]
  exact ⟨fun h ↦ ⟨h.tensor, h.isCofibrant_unit, h.tensorRight_isLeftAdjoint,
    h.tensorLeft_isLeftAdjoint⟩, fun ⟨ht, hu, hr, hl⟩ ↦ ⟨ht, hu, hl, hr⟩⟩

variable (S) in
/-- The weak form of the unit condition. For each cofibrant object `Q` weakly equivalent to the
unit, tensoring with a cofibrant object on either side does not distinguish `Q` from the
unit, up to weak equivalence. -/
def MonoidalUnitAxiom : Prop :=
  ∀ ⦃Q : S⦄ (q : Q ⟶ 𝟙_ S), IsCofibrant Q → WeakEquivalence q →
    ∀ X : S, IsCofibrant X → WeakEquivalence (q ▷ X) ∧ WeakEquivalence (X ◁ q)

/-- For a tensor product that is a left Quillen bifunctor, the weak unit condition can be tested
on a single cofibrant replacement of the unit by a trivial fibration. -/
theorem monoidalUnitAxiom_iff_of_trivialFibration (h : IsLeftQuillenBifunctor (curriedTensor S))
    {R : S} [IsCofibrant R] (r : R ⟶ 𝟙_ S) [Fibration r] [WeakEquivalence r] :
    MonoidalUnitAxiom S ↔
      ∀ X : S, IsCofibrant X → WeakEquivalence (r ▷ X) ∧ WeakEquivalence (X ◁ r) := by
  refine ⟨fun hS ↦ hS r inferInstance inferInstance, fun hr Q q hQ hq X hX ↦ ?_⟩
  have sq : CommSq (initial.to R) (initial.to Q) r q := ⟨initialIsInitial.hom_ext _ _⟩
  have hl : sq.lift ≫ r = q := sq.fac_right
  have : WeakEquivalence sq.lift := weakEquivalence_of_postcomp_of_fac hl
  obtain ⟨hr₁, hr₂⟩ := hr X hX
  have h₁ : WeakEquivalence (sq.lift ▷ X) :=
    (isLeftQuillenBifunctor_flip.2 h).map_weakEquivalence X sq.lift
  have h₂ : WeakEquivalence (X ◁ sq.lift) := h.map_weakEquivalence X sq.lift
  rw [← hl, comp_whiskerRight, whiskerLeft_comp]
  exact ⟨inferInstance, inferInstance⟩

/-- **HTT Remark A.3.1.3.** A cofibrant unit satisfies the weak unit condition. -/
theorem MonoidalUnitAxiom.of_isCofibrant (h : IsLeftQuillenBifunctor (curriedTensor S))
    [IsCofibrant (𝟙_ S)] : MonoidalUnitAxiom S := fun _ q _ _ X _ ↦
  ⟨(isLeftQuillenBifunctor_flip.2 h).map_weakEquivalence X q, h.map_weakEquivalence X q⟩

/-- A monoidal model category satisfies the weak unit condition. -/
theorem IsMonoidalModelCategory.monoidalUnitAxiom [h : IsMonoidalModelCategory S] :
    MonoidalUnitAxiom S :=
  have := h.isCofibrant_unit
  .of_isCofibrant h.tensor

/-- **HTT Example A.3.1.4.** Simplicial sets with the Cartesian product and the Kan–Quillen model
structure are a monoidal model category. -/
theorem kanQuillen_isMonoidalModelCategory :
    letI := kanQuillenModelCategory.{w}
    IsMonoidalModelCategory SSet.{w} := by
  let := kanQuillenModelCategory.{w}
  obtain ⟨hp, hl, hr, hu, _⟩ := kanQuillen_cartesian_monoidal_model.{w, w, w}
  refine ⟨⟨hl, hr, fun _ _ _ _ _ _ P hi hj ↦ hp P hi hj⟩, hu,
    fun a ↦ (ihom.adjunction a).isLeftAdjoint, fun a ↦ ?_⟩
  exact ((ihom.adjunction a).ofNatIsoLeft
    (BraidedCategory.tensorLeftIsoTensorRight a)).isLeftAdjoint

end HigherToposTheory
