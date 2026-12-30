module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction

/-!
# Examples for HTT Lemma 7.3.3.7 (the tensoring left adjoint of a corepresented functor)

On the ∞-topos `X = spaces.{u}` with the identity geometric morphism and its chosen space tensoring:

1. **Identity functor.** The identity of `S` is corepresented by the one-point space, so
   `* ⊗_{Δ¹} - : P(Δ¹) ⟶ P(Δ¹)` is left adjoint to postcomposition with the identity.
2. **A non-terminal corepresenting object.** The two-point space `Bool` corepresents a functor
   `g = Map(Bool, -)`. For `C = Δ¹`, the functor `Bool ⊗_{Δ¹} - : P(Δ¹) ⟶ P(Δ¹)` is left adjoint to
   postcomposition with `g`, and `Bool ⊗ * ≃ Bool`, which is not the point.
3. For every ∞-topos `X`, every geometric morphism `p : X ⟶ S`, every space tensoring and every
   object `x`, some functor `g` is corepresented by `x` and `x̲ ⊗_C -` is left adjoint to
   postcomposition with `g`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.ToposSpaceTensoring
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.TensoringCorepresentedAdjunction

/-- The identity geometric morphism of `spaces.{u}`. -/
noncomputable def idGeometricMorphismSpaces : GeometricMorphism.{u, u + 1} spaces.{u} spaces.{u} where
  sourceTopos := isInfinityTopos_spaces.{u}
  targetTopos := isInfinityTopos_spaces.{u}
  pushforward := 𝟙 spaces.{u}
  inverseImage := 𝟙 spaces.{u}
  adjunction := isQuasicategoryLeftAdjoint_of_iso (Iso.refl spaces.{u})
  leftExact := isLeftExact_of_isIso (𝟙 spaces.{u})

/-- The two-point discrete space `Bool ∈ spaces.{u}`. -/
noncomputable def boolSpace : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Bool))

/-- `Bool` is not the one-point space. -/
theorem pointSpace_ne_boolSpace : pointSpace.{u} ≠ boolSpace.{u} := by
  intro h
  have hKan : onePointSpace.{u} = discreteKan (ULift.{u} Bool) := by
    have h' := congrArg spaces.vertexEquiv h
    simpa [pointSpace, boolSpace, spaces.vertexEquiv_ofKan] using h'
  have hType : PUnit.{u + 1} = ULift.{u} Bool := congrArg (fun K : KanCat.{u} ↦ K.1 _⦋0⦌) hKan
  have hSub : Subsingleton (ULift.{u} Bool) := hType ▸ inferInstance
  exact Bool.false_ne_true (congrArg ULift.down (Subsingleton.elim (ULift.up false) (ULift.up true)))

/-- Example 1: the identity of `S` is corepresented by the point, and `* ⊗_{Δ¹} -` is left adjoint
to postcomposition with the identity. -/
example :
    let p := idGeometricMorphismSpaces.{u}
    let c := tensoringCone_geometricMorphism p
    IsQuasicategoryLeftAdjoint
      (tensorLeft (presheavesTensoring (Δ[1] : SSet.{u}) (tensoringFunctor c))
        (constPresheafWith (Δ[1] : SSet.{u}) pointSpace.{u}))
      ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}).op)).map (𝟙 spaces.{u})) :=
  isQuasicategoryLeftAdjoint_presheavesTensorLeft (Δ[1] : SSet.{u}) idGeometricMorphismSpaces
    (isTensoringCone_tensoringCone_geometricMorphism _) isCorepresentedInSmallSpaces_id

/-- Example 2: `Bool` corepresents a functor `g`, `Bool ⊗_{Δ¹} -` is left adjoint to
postcomposition with `g`, and `Bool ⊗ *` is equivalent to `Bool`, which is not the point. -/
example :
    let p := idGeometricMorphismSpaces.{u}
    let c := tensoringCone_geometricMorphism p
    ∃ g : spaces.{u} ⟶ spaces.{u}, IsCorepresentedInSmallSpaces boolSpace.{u} g ∧
      IsQuasicategoryLeftAdjoint
        (tensorLeft (presheavesTensoring (Δ[1] : SSet.{u}) (tensoringFunctor c))
          (constPresheafWith (Δ[1] : SSet.{u}) boolSpace.{u}))
        ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}).op)).map g) ∧
      Nonempty (HomotopyCategory.mk
          ((tensorLeft (tensoringFunctor c) boolSpace.{u}).app (op ⦋0⦌) pointSpace.{u}) ≅
        HomotopyCategory.mk boolSpace.{u}) ∧
      pointSpace.{u} ≠ boolSpace.{u} := by
  let p := idGeometricMorphismSpaces.{u}
  have hc := isTensoringCone_tensoringCone_geometricMorphism p
  obtain ⟨g, hg⟩ := isInfinityTopos_spaces.{u}.exists_isCorepresentedInSmallSpaces boolSpace.{u}
  exact ⟨g, hg, isQuasicategoryLeftAdjoint_presheavesTensorLeft (Δ[1] : SSet.{u}) p hc hg,
    hc.nonempty_iso_tensorLeft_point p boolSpace.{u}, pointSpace_ne_boolSpace⟩

/-- Example 3: the hypothesis of HTT Lemma 7.3.3.7 is met for every object of every ∞-topos. -/
example {X : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X spaces.{u}) (C : SSet.{u})
    (x : X _⦋0⦌) :
    ∃ g : X ⟶ spaces.{u}, IsCorepresentedInSmallSpaces x g ∧
      IsQuasicategoryLeftAdjoint
        (tensorLeft (presheavesTensoring C (tensoringFunctor (tensoringCone_geometricMorphism p)))
          (constPresheafWith C x))
        ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map g) := by
  obtain ⟨g, hg⟩ := p.sourceTopos.exists_isCorepresentedInSmallSpaces x
  exact ⟨g, hg, isQuasicategoryLeftAdjoint_presheavesTensorLeft C p
    (isTensoringCone_tensoringCone_geometricMorphism p) hg⟩

end HigherToposTheory.Examples.TensoringCorepresentedAdjunction
