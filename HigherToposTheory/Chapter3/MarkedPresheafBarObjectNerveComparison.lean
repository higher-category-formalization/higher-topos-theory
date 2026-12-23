module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseNerveComparison
public import HigherToposTheory.Chapter3.OrdinaryDiscreteAttachmentLift
import all HigherToposTheory.Chapter1.CoherentRealization
import all HigherToposTheory.Chapter1.SimplicialNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseWalking
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewisePushout
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseFactorization
import all Mathlib.AlgebraicTopology.SimplicialNerve
import LeanFormalizations.CompleteSegalSpaces.Reedy

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev objectLabelDegree (d : SimplexCategoryᵒᵖ) :
    SmallSimplicialCategory.{u} ⥤ Cat.{u, u} :=
  degreewiseCategories ⋙ (CategoryTheory.evaluation _ _).obj d

private theorem isEmpty_realizedBoundaryZero (d : SimplexCategoryᵒᵖ) :
    IsEmpty (degreeCat (coherentRealization.obj (∂Δ[0] : SSet.{u})) d) := by
  let := coherentRealizationAdjunction.{u}.isLeftAdjoint
  let := simplicialCategoryObjects_preservesColimits.{u}
  let h₀ := LeanFormalizations.CompleteSegalSpaces.initialBoundaryZero.{u}
  exact (Types.initial_iff_empty _).1 ⟨(h₀.isInitialObj coherentRealization).isInitialObj simplicialCategoryObjects⟩

private theorem thickPointArrow_eqToHom (d : SimplexCategoryᵒᵖ)
    {a b : degreeCat (cosimplicialThickening.{u}.obj ⦋0⦌) d} (g : a ⟶ b) :
    ∃ e : a = b, g = eqToHom e := by
  let : Subsingleton (ULift.{u} (Fin (⦋0⦌.len + 1))) := by
    change Subsingleton (ULift.{u} (Fin 1))
    infer_instance
  have e : a = b := by
    cases a with
    | mk a =>
      cases b with
      | mk b => exact congrArg SimplicialThickening.mk (Subsingleton.elim a b)
  cases e
  refine ⟨rfl, ?_⟩
  change (g : ComposableArrows (SimplicialThickening.Path a.as a.as) d.unop.len) =
    (𝟙 a : a ⟶ a)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ ?_)
  · apply SimplicialThickening.Path.ext
    ext t
    have ht : t = a.as := Subsingleton.elim _ _
    subst t
    exact iff_of_true (SimplicialThickening.Path.left _) (SimplicialThickening.Path.left _)
  · exact InducedCategory.hom_ext (Subsingleton.elim _ _)

private theorem realizedPointArrow_eqToHom (d : SimplexCategoryᵒᵖ)
    {a b : degreeCat (coherentRealization.obj (Δ[0] : SSet.{u})) d} (g : a ⟶ b) :
    ∃ e : a = b, g = eqToHom e := by
  let e := (objectLabelDegree d).mapIso (coherentRealizationStdSimplexIso.{u}.app ⦋0⦌)
  let E := e.hom.toFunctor
  have hE : E.Faithful := (Cat.equivOfIso e).fullyFaithfulFunctor.faithful
  obtain ⟨q, hq⟩ := thickPointArrow_eqToHom d (E.map g)
  have hab : a = b := (Cat.objects.mapIso e).toEquiv.injective q
  cases hab
  refine ⟨rfl, hE.map_injective ?_⟩
  exact hq.trans (E.map_id _).symm

variable {C P D : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram D}
  {x : D} {d : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}
  {t : coherentRealization.obj (∂Δ[0] : SSet.{u}) ⟶ C}
  {l : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ P} {r : C ⟶ P}
  (sq : IsPushout JoyalBergner.objectGenerator t l r) (R : P ⟶ D)

/-- The original simplicial label pushout along the object generator is
also a pushout on its ordinary labels in every degree. -/
theorem objectDegreePushout (sq : IsPushout JoyalBergner.objectGenerator t l r) :
    IsPushout (degreeFunctor JoyalBergner.objectGenerator d).toCatHom
      (degreeFunctor t d).toCatHom (degreeFunctor l d).toCatHom (degreeFunctor r d).toCatHom :=
  IsPushout.map (objectLabelDegree d) sq

/-- Adding an isolated label gives a Cartesian weak equivalence on the
sharp comparison of its exact decorated evaluation nerves. -/
theorem absoluteCartesianEquivalences_objectDegreeFactorizationNerveComparison :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSSet.sharp.map (degreeFactorizationNerveComparison
        (F := F) (x := x) (v := v) (objectDegreePushout (d := d) sq) (degreeFunctor R d))) := by
  let J := degreeFunctor l d ⋙ degreeFunctor R d
  let A := degreeFactorizationPushoutLeft (j := degreeFunctor JoyalBergner.objectGenerator d)
    (l := degreeFunctor l d) (F := F) (x := x) (v := v) (degreeFunctor R d)
  have hEmpty : IsEmpty (degreeCat (coherentRealization.obj (∂Δ[0] : SSet.{u})) d) := isEmpty_realizedBoundaryZero d
  let : IsEmpty (Cat.of (DegreeFactorization
      ((degreeFunctor JoyalBergner.objectGenerator d ⋙ degreeFunctor l d) ⋙ degreeFunctor R d) F x v)) :=
    Function.isEmpty DegreeFactorization.label
  let : Mono (nerveFunctor.{u, u}.map A.toCatHom) := by
    let : A.toCatHom.toFunctor.Faithful := ⟨fun {a _} _ _ _ ↦ False.elim (isEmptyElim a)⟩
    exact nerveFunctor_map_mono_of_faithful_obj_injective A.toCatHom (fun {a} _ _ ↦ False.elim (isEmptyElim a))
  have hCof := weakSaturation_bergnerGenerators_discrete_of_isEmpty_to_discrete A.toCatHom
    (fun g ↦ by
      obtain ⟨e, he⟩ := realizedPointArrow_eqToHom d (DegreeFactorization.labels.map g)
      exact degreeFactorization_arrow_eqToHom_of_label J g e he)
  exact absoluteCartesianEquivalences_degreeFactorizationNerveComparison
    (objectDegreePushout (d := d) sq) _ hCof

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
