module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

/-!
# The model category axioms

[HTT Definition A.2.1.1, pp. 810–811](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=828).
The three classes of arrows are the existing Mathlib classes. Lurie's first axiom asks
for small limits and colimits, with the size of the indexing categories made explicit here.
The other axioms transfer to and from Mathlib's model category structure on the same classes.
The source's trivial classes are `trivialCofibrations` and `trivialFibrations`, with membership
equivalences `mem_trivialCofibrations_iff` and `mem_trivialFibrations_iff`.
The source's cofibrant and fibrant objects are `IsCofibrant` and `IsFibrant`, defined using the
initial and terminal maps by `isCofibrant_iff` and `isFibrant_iff`.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra

namespace HigherToposTheory

universe v u w w'

variable (C : Type u) [Category.{v} C]
section GivenClasses

variable [CategoryWithCofibrations C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]

/-- The five axioms of HTT A.2.1.1 on the given three morphism classes. -/
structure ModelCategoryAxioms : Prop where
  hasLimits : HasLimitsOfSize.{w, w'} C
  hasColimits : HasColimitsOfSize.{w, w'} C
  twoOutOfThree : (weakEquivalences C).HasTwoOutOfThreeProperty
  cofibrationsRetracts : (cofibrations C).IsStableUnderRetracts
  fibrationsRetracts : (fibrations C).IsStableUnderRetracts
  weakEquivalencesRetracts : (weakEquivalences C).IsStableUnderRetracts
  liftCofibration {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    cofibrations C i → trivialFibrations C p → HasLiftingProperty i p
  liftTrivialCofibration {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    trivialCofibrations C i → fibrations C p → HasLiftingProperty i p
  factorCofibration : (cofibrations C).HasFactorization (trivialFibrations C)
  factorTrivialCofibration : (trivialCofibrations C).HasFactorization (fibrations C)

namespace ModelCategoryAxioms

variable {C}

/-- The printed axioms give the pinned model category structure without changing any class
of arrows. The small limits and colimits supply the finite ones used by Mathlib. -/
@[instance_reducible]
def toModelCategory (h : ModelCategoryAxioms.{v, u, w, w'} C) : ModelCategory C where
  cm1a := letI := h.hasLimits; hasFiniteLimits_of_hasLimitsOfSize C
  cm1b := letI := h.hasColimits; hasFiniteColimits_of_hasColimitsOfSize C
  cm2 := h.twoOutOfThree
  cm3a := h.weakEquivalencesRetracts
  cm3b := h.fibrationsRetracts
  cm3c := h.cofibrationsRetracts
  cm4a i p _ _ _ := h.liftTrivialCofibration i p (mem_trivialCofibrations i) (mem_fibrations p)
  cm4b i p _ _ _ := h.liftCofibration i p (mem_cofibrations i) (mem_trivialFibrations p)
  cm5a := h.factorTrivialCofibration
  cm5b := h.factorCofibration

end ModelCategoryAxioms

end GivenClasses

section

variable [ModelCategory C]

/-- Mathlib's model category axioms together with the required small limits and colimits
give all five printed axioms for the classes carried by the model structure. -/
theorem modelCategoryAxioms_of_modelCategory
    [HasLimitsOfSize.{w, w'} C] [HasColimitsOfSize.{w, w'} C] :
    ModelCategoryAxioms.{v, u, w, w'} C where
  hasLimits := inferInstance
  hasColimits := inferInstance
  twoOutOfThree := inferInstance
  cofibrationsRetracts := inferInstance
  fibrationsRetracts := inferInstance
  weakEquivalencesRetracts := inferInstance
  liftCofibration i p hi hp :=
    MorphismProperty.hasLiftingProperty_of_wfs i p hi hp
  liftTrivialCofibration i p hi hp :=
    MorphismProperty.hasLiftingProperty_of_wfs i p hi hp
  factorCofibration := inferInstance
  factorTrivialCofibration := inferInstance

end

end HigherToposTheory
