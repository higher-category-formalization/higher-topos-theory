module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndCotensorLift
public import HigherToposTheory.Chapter3.MarkedPresheafScalarCotensorLifting
public import HigherToposTheory.Chapter3.SharpGeometricEquivalences
public import HigherToposTheory.Chapter1.GeometricKanLifting
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty SSet
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {D : SmallSimplicialCategory.{u}}

local notation "C" => MarkedSimplicialPresheafDiagram D

/-- Precomposing the actual sharp end by a projective cofibration is
a Kan fibration when the target diagram is projectively fibrant. -/
theorem fibration_markedSharpEndPrecomp [HasTerminal C] {A B : C} (i : A ⟶ B)
    (hi : projectiveCofibrations D i) (Z : C) (hZ : projectiveFibrations D (terminal.from Z)) :
    Fibration (markedSharpEndPrecomp i Z) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro U V j hj
  have ha : SSet.anodyneExtensions j := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    exact le_llp_rlp _ _ hj
  have h := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 ha
  have hc : MarkedSSet.cofibrations (sharp.map j) := (MarkedSSet.cofibrations_iff _).2 h.1
  have hw := absoluteCartesianEquivalences_sharpMap_of_geometricWeakEquivalence h.2
  exact hasLiftingProperty_markedSharpEndPrecomp_of_cotensor j i Z
    (hi _ (projectiveTrivialFibrations_markedScalarCotensorParameter (sharp.map j) hc hw Z hZ))

/-- Precomposition by a projective trivial cofibration lifts against
every simplicial monomorphism on the actual sharp end. -/
theorem rlp_monomorphisms_markedSharpEndPrecomp [HasTerminal C] {A B : C} (i : A ⟶ B)
    (hi : projectiveTrivialCofibrations D i) (Z : C) (hZ : projectiveFibrations D (terminal.from Z)) :
    (monomorphisms SSet.{u}).rlp (markedSharpEndPrecomp i Z) := by
  intro U V j hj
  have h : MarkedSSet.cofibrations (sharp.map j) := (MarkedSSet.cofibrations_iff _).2 hj
  exact hasLiftingProperty_markedSharpEndPrecomp_of_cotensor j i Z
    (hi _ (projectiveFibrations_markedScalarCotensorParameter (sharp.map j) h Z hZ))

/-- The actual marked sharp end from an initial diagram is terminal. -/
def markedSharpDiagramEnd_isTerminal {A : C} (hA : IsInitial A) (Z : C) :
    IsTerminal (markedSharpDiagramEnd A Z) := by
  let h (K : SSet.{u}) :
      IsInitial ((markedScalarFunctor (sharp.obj K)).obj A) := by
    let S : C ⥤ C := markedScalarFunctor (sharp.obj K)
    let : S.IsLeftAdjoint := (markedScalarCotensorAdjunction (sharp.obj K) (B := D)).isLeftAdjoint
    exact hA.isInitialObj S
  refine IsTerminal.ofUniqueHom (fun K ↦ (markedSharpEndFamilies A Z K).symm ((h K).to Z)) ?_
  intro K f
  exact (markedSharpEndFamilies A Z K).injective ((h K).hom_ext _ _)

/-- The actual marked sharp end out of a projectively cofibrant source
and into a projectively fibrant target is a Kan complex. -/
theorem kanComplex_markedSharpDiagramEnd [HasInitial C] [HasTerminal C]
    {A : C} (hA : projectiveCofibrations D (initial.to A)) (Z : C)
    (hZ : projectiveFibrations D (terminal.from Z)) :
    (markedSharpDiagramEnd A Z).KanComplex := by
  let f := markedSharpEndPrecomp (initial.to A) Z
  let : Fibration f := fibration_markedSharpEndPrecomp (initial.to A) hA Z hZ
  exact (isFibrant_iff_of_isTerminal f (markedSharpDiagramEnd_isTerminal initialIsInitial Z)).2 inferInstance

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
