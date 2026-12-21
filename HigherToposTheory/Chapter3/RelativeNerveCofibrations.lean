module

public import HigherToposTheory.Chapter3.MarkedProjectiveRelativeNerve
public import HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction

/-!
# Cofibrations for the original relative-nerve adjunctions

[HTT Lemma 3.2.5.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=218)
(April 9, 2017, printed pp. 200–201). The unmarked and marked left adjoints
of the relative nerve preserve cofibrations. Their source cofibrations are
monomorphisms of the underlying simplicial sets. The marked target
cofibrations lift against maps which are trivial fibrations at every index.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty

universe u

namespace HigherToposTheory.RelativeNerve

variable {C : Type u} [SmallCategory C]

/-- HTT Lemma 3.2.5.15(1). The actual unmarked left adjoint sends a slice
cofibration to a cofibration in the projective Kan–Quillen model. -/
theorem projectiveCofibrations_leftAdjoint_map {X Y : Over (nerve C)}
    (f : X ⟶ Y) (hf : covariantCofibrations (nerve C) f) :
    letI := kanQuillenModelCategory.{u}
    projectiveCofibrations C SSet.{u} (leftAdjointFunctor.map f) := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory C
  obtain ⟨M, _, _, hC, hW, _, _, _⟩ := exists_covariantModelCategory (nerve C)
  let := M
  rw [← projectiveKanQuillenModelCategory_cofibrations]
  exact (isQuillenAdjunction_relativeNerve hC hW).map_cofibration f (hC.symm ▸ hf)

/-- HTT Lemma 3.2.5.15(2). The actual marked left adjoint sends a coCartesian
slice cofibration to a projective cofibration. The source class is the
cofibration class of `MarkedSSet.exists_cocartesianModelCategory`. The target
class is the one in `exists_markedProjectiveDiagramModel`. -/
theorem projectiveCofibrations_markedLeftAdjoint_map
    {X Y : MarkedSSetOver (nerve C)} (f : X ⟶ Y)
    (hf : MarkedSSet.cofibrationsOver (nerve C) f) :
    ((MarkedSSet.cofibrations.rlp).functorCategory C).llp (markedLeftAdjointFunctor.map f) := by
  intro P Q p hp
  exact hasLiftingProperty_markedLeftAdjoint_map f hf p hp

end HigherToposTheory.RelativeNerve
