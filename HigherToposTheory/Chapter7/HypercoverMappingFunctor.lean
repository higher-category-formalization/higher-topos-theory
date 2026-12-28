module

public import HigherToposTheory.Chapter7.BoundedHypercoverColimit
public import HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
public import HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.LocallySmallYoneda
public import HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
public import HigherToposTheory.Chapter5.SmallProjectiveObjects
import HigherToposTheory.Chapter5.GeneratedLocalSmallness
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction

/-!
# The functor presented by the bounded hypercover spaces

The opposite of the original restriction indexes the locally small Yoneda
diagram. Its pointwise colimit is a functor from Book spaces to Book spaces.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_op)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality

universe u
noncomputable section

private instance : spaces.{u}.op.Quasicategory := quasicategory_op

/-- The covariant corepresentables on spaces, indexed contravariantly by their corepresenting
vertices. -/
public def spacesCorepresentableFamily : spaces.{u}.op ⟶ (ihom spaces.{u}).obj spaces.{u} :=
  ToposShape.spacesCorepresentableFamily

/-- The actual fibre of the small-space Yoneda family is corepresented by the given space. -/
public theorem spacesCorepresentableFamily_corepresented (a : spaces.{u}.op _⦋0⦌) :
    IsCorepresentedInSmallSpaces (opObjEquiv a)
      ((functionSpaceVertexEquiv _ _).symm
        (spacesCorepresentableFamily.app (op ⦋0⦌) a)) :=
  ToposShape.spacesCorepresentableFamily_corepresented a

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

/-- The filtered index of the corepresentable diagram, in the universe of the functors. -/
public abbrev BoundedMappingIndex :=
  ((SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X))).op

public instance : FunctorToTypes.Small.{u} (BoundedMappingIndex J X) :=
  fun _ ↦ small_of_injective ULift.down_injective

/-- The coherent family indexed by opposites of actual hypercover refinements. -/
public def boundedCorepresentables :
    BoundedMappingIndex J X ⟶ (ihom spaces.{u}).obj spaces.{u} :=
  SSet.opFunctor.map (boundedToSpaces J X) ≫ spacesCorepresentableFamily

/-- The stage at a refinement vertex is corepresented by the actual restricted Kan stage. -/
public theorem boundedCorepresentables_corepresented (i : (BoundedMappingIndex J X) _⦋0⦌) :
    IsCorepresentedInSmallSpaces
      (opObjEquiv ((SSet.opFunctor.map (boundedToSpaces J X)).app (op ⦋0⦌) i))
      ((functionSpaceVertexEquiv _ _).symm
        ((boundedCorepresentables J X).app (op ⦋0⦌) i)) :=
  spacesCorepresentableFamily_corepresented _

/-- For each test space, the diagram of maps into that space from the actual stages. -/
public def boundedMappingDiagram : spaces.{u} ⟶
    (ihom (BoundedMappingIndex J X)).obj spaces.{u} :=
  transposeFamily (boundedCorepresentables J X)

/-- The mapping diagram at a coded hypercover is corepresented by its original
Ex∞ colimit stage. Its vertex is taken in the opposite bounded index. -/
public theorem boundedMappingDiagram_stage (i : BoundedSplitHypercover.Index J X) :
    IsCorepresentedInSmallSpaces
      (spaces.ofKan (DerivedHypercoverColimit.toKan.obj
        (CoherentHypercoverIndex.complete (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) i))))
      (boundedMappingDiagram J X ≫ evalAtVertex (opObjEquiv.symm (boundedVertex J X i)) spaces.{u}) := by
  rw [boundedMappingDiagram, transposeFamily_apply]
  have h := boundedCorepresentables_corepresented J X (opObjEquiv.symm (boundedVertex J X i))
  change IsCorepresentedInSmallSpaces
    ((boundedToSpaces J X).app (op ⦋0⦌) (boundedVertex J X i)) _ at h
  rw [boundedToSpaces_vertex] at h
  exact h

/-- The coherent colimit cone obtained by restricting the mounted universal colimit cone. -/
public def boundedMappingCone :
    simplicialRightCone (BoundedMappingIndex J X) ⟶ (ihom spaces.{u}).obj spaces.{u} :=
  spaceColimitCone (BoundedMappingIndex J X) ≫ (pre (boundedMappingDiagram J X)).app spaces.{u}

set_option backward.isDefEq.respectTransparency false in
public theorem boundedMappingCone_base :
    simplicialRightConeDiagram.app _ ≫ boundedMappingCone J X = boundedCorepresentables J X := by
  unfold boundedMappingCone
  rw [← Category.assoc, spaceColimitCone_base]
  change transposeFamily (𝟙 _) ≫ (pre (boundedMappingDiagram J X)).app spaces.{u} = _
  rw [← transposeFamily_pre, Category.comp_id]
  exact transposeFamily_twice _

public theorem isColimitDiagram_boundedMappingCone : IsColimitDiagram (boundedMappingCone J X) :=
  isColimitDiagram_spaceFamily_pre _ (isColimitDiagram_spaceColimitCone _)

/-- The mapping functor of the bounded hypercover diagram, given by the apex of the
colimit of the contravariant corepresentables. -/
public def boundedMappingFunctor : spaces.{u} ⟶ spaces.{u} :=
  (functionSpaceVertexEquiv _ _).symm (colimitConeApex (boundedMappingCone J X))

set_option backward.isDefEq.respectTransparency false in
/-- The colimit apex is the composite with the mounted space-colimit functor. -/
public theorem boundedMappingFunctor_eq_spaceColimitFunctor :
    boundedMappingFunctor J X =
      boundedMappingDiagram J X ≫ spaceColimitFunctor (BoundedMappingIndex J X) := by
  let I := BoundedMappingIndex J X
  let F := boundedMappingDiagram J X
  let t := simplicialRightConePoint.app I
  change (functionSpaceVertexEquiv _ _).symm
    (SSet.yonedaEquiv (t ≫ spaceColimitCone I ≫ (pre F).app spaces.{u})) = _
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  have h := functionSpaceVertexEquiv_pre (boundedMappingDiagram J X)
    (spaceColimitFunctor (BoundedMappingIndex J X))
  change _ = (boundedMappingDiagram J X) ≫ spaceColimitFunctor _
  rw [← Equiv.symm_apply_apply (functionSpaceVertexEquiv spaces.{u} spaces.{u})
    (boundedMappingDiagram J X ≫ spaceColimitFunctor _), ← h]
  congr 2
  exact (Equiv.apply_symm_apply _ _).symm

/-- At each test space the actual cocone computes the colimit of the corepresentables. -/
public theorem boundedMappingCone_eval (y : spaces.{u} _⦋0⦌) :
    IsColimitDiagram (boundedMappingCone J X ≫ evalAtVertex y spaces.{u}) :=
  (isColimitDiagram_functorSpaces_iff _).1 (isColimitDiagram_boundedMappingCone J X) y

public theorem boundedMappingCone_eval_base (y : spaces.{u} _⦋0⦌) :
    simplicialRightConeDiagram.app _ ≫ (boundedMappingCone J X ≫ evalAtVertex y spaces.{u}) =
      boundedCorepresentables J X ≫ evalAtVertex y spaces.{u} := by
  rw [← Category.assoc, boundedMappingCone_base]

set_option backward.isDefEq.respectTransparency false in
public theorem boundedMappingCone_eval_apex (y : spaces.{u} _⦋0⦌) :
    colimitConeApex (boundedMappingCone J X ≫ evalAtVertex y spaces.{u}) =
      (boundedMappingFunctor J X).app (op ⦋0⦌) y := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
    boundedMappingCone J X ≫ evalAtVertex y spaces.{u}) = _
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  have h := evalAtVertex_app_functionSpaceVertexEquiv (boundedMappingFunctor J X) y
  rw [boundedMappingFunctor, Equiv.apply_symm_apply] at h
  exact h

end
end HigherToposTheory.HypercoverInitiality
