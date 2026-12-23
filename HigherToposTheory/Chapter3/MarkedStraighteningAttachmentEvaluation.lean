module

public import HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences

/-!
# Evaluating the lifting classes in the marked attachment proof

A right adjoint to actual evaluation with the marked cotensor formula
would supply the objectwise tests for the two sharp comparison squares.
The implication uses the absolute test maps directly.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MorphismProperty SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open LeanFormalizations.Quasicategories (hasSimplicialHomotopyInverse_of_rlp_monomorphisms)

noncomputable section

private theorem absoluteCartesianEquivalences_of_absoluteTestMaps_llp
    {A C : MarkedSSet.{u}} (f : A ⟶ C) (hf : absoluteTestMaps.llp f) :
    absoluteCartesianEquivalences f := by
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp (overPointFunctor.map f)).2
  intro Z p hp
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [rlp_monomorphisms]
  exact fun _ _ _ ⟨n⟩ ↦
    (trivialKanFibrations_iff _).1 ((absoluteTestMaps_llp_iff f).1 hf Z p hp) n

/-- Evaluation sends the projective trivial lifting class into the absolute
Cartesian weak class if its right adjoint has the marked cotensor
components. No model structure on the diagram category is required. -/
theorem absoluteCartesianEquivalences_evaluate_of_cotensor
    {B : SmallSimplicialCategory.{u}} (b : B)
    {R : MarkedSSet.{u} ⥤ MarkedSimplicialPresheafDiagram B}
    (adj : MarkedSimplicialPresheafDiagram.evaluate b ⊣ R)
    (cotensor : ∀ x : B,
      R ⋙ MarkedSimplicialPresheafDiagram.evaluate x ≅ ihom (sharp.obj (b ⟶[SSet.{u}] x)))
    {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G) (hf : projectiveTrivialCofibrations B f) :
    absoluteCartesianEquivalences (component f b) := by
  apply absoluteCartesianEquivalences_of_absoluteTestMaps_llp
  intro A C p hp
  apply (adj.hasLiftingProperty_iff f p).2
  apply hf
  have hp' : (absoluteCartesianEquivalences ⊓ cofibrations).rlp p := by
    intro X Y g hg
    have hg' := (absoluteCartesianEquivalences_and_cofibrations_eq.le _ hg).1
    exact hg' p hp
  intro x
  let H := sharp.obj (b ⟶[SSet.{u}] x)
  let I := ihom H
  let W := (absoluteCartesianEquivalences ⊓ cofibrations).rlp
  have hI : W (I.map p) := by
    intro X Y g hg
    apply ((ihom.adjunction H).hasLiftingProperty_iff g p).1
    have hC : cofibrations (H ◁ g) := by
      rw [cofibrations_iff, whiskerLeft_hom, ← MonoidalCategory.id_tensorHom]
      let : Mono g.hom := (cofibrations_iff g).1 hg.2
      exact mono_tensorHom _ _
    exact hp' _ ⟨absolute_whiskerLeft H hg.1, hC⟩
  let e := cotensor x
  have hn : component (R.map p) x ≫ (e.app C).hom = (e.app A).hom ≫ I.map p :=
    e.hom.naturality p
  exact (W.arrow_iso_iff (Arrow.isoMk' (component (R.map p) x) (I.map p)
    (e.app A) (e.app C) hn.symm)).2 hI

end

end HigherToposTheory
