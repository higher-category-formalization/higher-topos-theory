module

import HigherToposTheory

/-! A root-only client solving lifting squares for the original diagram maps. -/

open CategoryTheory HigherToposTheory HigherToposTheory.RelativeNerve

universe u

variable {C : Type u} [SmallCategory C]

section Unmarked

local instance : HomotopicalAlgebra.ModelCategory SSet.{u} := kanQuillenModelCategory.{u}

example {X Y : Over (nerve C)} (f : X ⟶ Y) [Mono f.left]
    {P Q : C ⥤ SSet.{u}} (p : P ⟶ Q) [∀ c, HomotopicalAlgebra.Fibration (p.app c)]
    [∀ c, HomotopicalAlgebra.WeakEquivalence (p.app c)]
    {a : leftAdjointFunctor.obj X ⟶ P} {b : leftAdjointFunctor.obj Y ⟶ Q}
    (square : CommSq a (leftAdjointFunctor.map f) p b) : square.HasLift := by
  have hf := projectiveCofibrations_leftAdjoint_map f ((covariantCofibrations_iff f).2 inferInstance)
  let := (projectiveCofibrations_iff _).1 hf p
    ((projectiveFibrations_iff p).2 fun _ ↦ inferInstance)
    ((diagramWeakEquivalences_iff p).2 fun _ ↦ inferInstance)
  exact HasLiftingProperty.sq_hasLift square

end Unmarked

example {X Y : MarkedSSetOver (nerve C)} (f : X ⟶ Y) [Mono f.left.hom]
    {P Q : C ⥤ MarkedSSet.{u}} (p : P ⟶ Q)
    (hp : ∀ c, MarkedSSet.cofibrations.rlp (p.app c))
    {a : markedLeftAdjointFunctor.obj X ⟶ P} {b : markedLeftAdjointFunctor.obj Y ⟶ Q}
    (square : CommSq a (markedLeftAdjointFunctor.map f) p b) : square.HasLift := by
  let := projectiveCofibrations_markedLeftAdjoint_map f
    ((MarkedSSet.cofibrations_iff f.left).2 inferInstance) p hp
  exact HasLiftingProperty.sq_hasLift square
