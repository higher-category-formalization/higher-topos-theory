module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CoherentProductProjection
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.EnrichedProjectionPresheaf
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianConeLift
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter1.NerveJoin
import HigherToposTheory.Chapter4.FiniteColimits

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem evalAtVertex_functionSpaceVertex {A C : SSet.{u}} (f : A ⟶ C) (a : A _⦋0⦌) :
    (evalAtVertex a C).app (op ⦋0⦌) (functionSpaceVertexEquiv A C f) = f.app (op ⦋0⦌) a := by
  have h : functionSpaceDiagramPoint f ≫ evalAtVertex a C = SSet.const a ≫ f := by
    rw [comp_evalAtVertex, uncurryPoint, ← Category.assoc, lift_fst]
  have he := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at he

private theorem diagramVertex_initial_of_pointwise_initial
    {A C : SSet.{u}} [C.Quasicategory] (f : A ⟶ C)
    (h : ∀ a : A _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial C (f.app (op ⦋0⦌) a)) :
    LeanFormalizations.Quasicategories.IsInitial ((ihom A).obj C) (functionSpaceVertexEquiv A C f) := by
  let K := ⊥_ SSet.{u}
  let z := functionSpaceVertexEquiv A C f
  let p : simplicialRightCone K ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  let c := p ≫ SSet.const z
  have hApex : simplicialJoinInr K Δ[0] ≫ c = SSet.const z := by
    dsimp only [c]
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (simplicialJoinInr K Δ[0] ≫ p) (𝟙 _),
      Category.id_comp]
  have he (a : A _⦋0⦌) : IsColimitDiagram (c ≫ evalAtVertex a C) := by
    apply (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) _).2
    rw [← Category.assoc, hApex, SSet.const_comp, SSet.yonedaEquiv_const, evalAtVertex_functionSpaceVertex]
    exact h a
  have hc := (isColimitDiagram_functorSimplicialSet_iff c
    (fun a ↦ ⟨c ≫ evalAtVertex a C, Category.assoc _ _ _ |>.symm, he a⟩)).2 he
  have hh := (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) _).1 hc
  change LeanFormalizations.Quasicategories.IsInitial _ (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c)) at hh
  rw [hApex, SSet.yonedaEquiv_const] at hh
  exact hh

private theorem productRepresentable_restrict_initial_of_empty
    {A K : SSet.{u}} (s : K _⦋0⦌) (b : (A ⊗ K) _⦋0⦌)
    (hK : Limits.IsInitial
      (@EnrichedCategory.Hom SSet.{u} _ _ (coherentRealization.obj K) _
        (printedYonedaObject s) (printedYonedaObject ((snd A K).app (op ⦋0⦌) b)))) :
    LeanFormalizations.Quasicategories.IsInitial (printedPresheaves A)
      (functionSpaceVertexEquiv _ _ (U.map (SSet.opFunctor.map (productSlice s)) ≫ printedYonedaPresheaf b)) := by
  apply diagramVertex_initial_of_pointwise_initial
  rintro ⟨a⟩
  let a' : A _⦋0⦌ := SSet.opObjEquiv a
  let a'' : (A ⊗ K) _⦋0⦌ := (productSlice (A := A) s).app (op ⦋0⦌) a'
  have ha : (U.map (SSet.opFunctor.map (productSlice s))).app (op ⦋0⦌) (ULift.up a) =
      printedYonedaEvaluationVertex a'' := rfl
  change LeanFormalizations.Quasicategories.IsInitial spaces.{u}
    ((printedYonedaPresheaf b).app (op ⦋0⦌)
      ((U.map (SSet.opFunctor.map (productSlice s))).app (op ⦋0⦌) (ULift.up a)))
  rw [ha]
  let z := (printedYonedaPresheaf b).app (op ⦋0⦌) (printedYonedaEvaluationVertex a'')
  let X := spaces.vertexEquiv z
  have hX : X.obj = (printedYonedaObject a'' ⟶[SSet.{u}] printedYonedaObject b) :=
    printedYonedaPresheaf_vertex b a''
  have hx : (coherentRealization.map (snd A K)).obj (printedYonedaObject a'') =
      (printedYonedaObject s : coherentRealization.obj K) := by
    have h := productSlice_projection_obj (printedYonedaObject a') s
    rw [rsMap_yonedaObject] at h
    exact h
  have hy : (coherentRealization.map (snd A K)).obj (printedYonedaObject b) =
      (printedYonedaObject ((snd A K).app (op ⦋0⦌) b) : coherentRealization.obj K) :=
    rsMap_yonedaObject (snd A K) b
  have hI : Limits.IsInitial (@EnrichedCategory.Hom SSet.{u} _ _ (coherentRealization.obj (A ⊗ K)) _
      (printedYonedaObject a'') (printedYonedaObject b)) := by
    apply Limits.IsInitial.ofStrict ((coherentRealization.map (snd A K)).map _ _)
    rw [hx, hy]
    exact hK
  have hX' : Limits.IsInitial X.obj := by
    rw [hX]
    change Limits.IsInitial (cgSingular.obj (cgGeometricRealization.obj
      (@EnrichedCategory.Hom SSet.{u} _ _ (coherentRealization.obj (A ⊗ K)) _
        (printedYonedaObject a'') (printedYonedaObject b))))
    let : cgGeometricRealization.IsLeftAdjoint := cgGeometricRealizationAdjunction.isLeftAdjoint
    exact cgSingularIsInitial _ (hI.isInitialObj cgGeometricRealization _)
  change LeanFormalizations.Quasicategories.IsInitial spaces.{u} z
  have hz : z = spaces.ofKan X := (Equiv.symm_apply_apply spaces.vertexEquiv z).symm
  rw [hz]
  exact spaces_initial_of_empty X hX'

/-- A coherent Hom of a simplicial set identified with a poset nerve
is either weakly contractible or strictly empty. -/
private theorem coherentHom_poset_dichotomy
    {K : SSet.{u}} {P : Type u} [PartialOrder P] (e : K ≅ nerve P)
    (s t : K _⦋0⦌) :
    let H := @EnrichedCategory.Hom SSet.{u} _ _ (coherentRealization.obj K) _
      (printedYonedaObject s) (printedYonedaObject t)
    IsWeaklyContractible H ∨ Nonempty (Limits.IsInitial H) := by
  let E := coherentRealization.mapIso e
  let a := nerveEquiv (e.hom.app (op ⦋0⦌) s)
  let b := nerveEquiv (e.hom.app (op ⦋0⦌) t)
  have endpoint (x : K _⦋0⦌) : E.hom.obj (printedYonedaObject x) =
      EndpointChain.endpoint (nerveEquiv (e.hom.app (op ⦋0⦌) x)) := by
    have he : E.hom.obj (printedYonedaObject x) = printedYonedaObject (e.hom.app (op ⦋0⦌) x) :=
      LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
        coherentRealization coherentRealizationObjectsIso e.hom x
    rw [he]
    let v := e.hom.app (op ⦋0⦌) x
    apply (coherentRealizationObjectsIso.app (nerve P)).toEquiv.injective
    calc
      (coherentRealizationObjectsIso.app (nerve P)).toEquiv (printedYonedaObject v) = v :=
        (coherentRealizationObjectsIso.app (nerve P)).toEquiv.apply_symm_apply v
      _ = nerveEquiv.symm (nerveEquiv v) := (Equiv.symm_apply_apply _ _).symm
      _ = _ := (EndpointChain.endpoint_vertex (nerveEquiv v)).symm

  have ha : E.hom.obj (printedYonedaObject s) = EndpointChain.endpoint a := endpoint s
  have hb : E.hom.obj (printedYonedaObject t) = EndpointChain.endpoint b := endpoint t
  let : IsIso (E.hom.map (printedYonedaObject s) (printedYonedaObject t)) :=
    EndpointChain.homMap_isIso E _ _
  let m := asIso (E.hom.map (printedYonedaObject s) (printedYonedaObject t))
  by_cases h : a ≤ b
  · left
    apply (isWeaklyContractible_iff_of_iso m).2
    rw [ha, hb]
    exact coherentHom_weaklyContractible_of_le h
  · right
    apply Nonempty.intro
    apply Limits.IsInitial.ofIso _ m.symm
    rw [ha, hb]
    exact EndpointChain.isInitial_of_not_le h

/-- Slicing a literal product representable at a specified vertex of a poset
index leaves either an initial presheaf or the actual first representable. -/
private theorem restrict_productRepresentable_of_nervePoset
    {A K : SSet.{u}} {P : Type u} [PartialOrder P] (e : K ≅ nerve P)
    (s : K _⦋0⦌) (b : (A ⊗ K) _⦋0⦌) :
    let r := U.map (SSet.opFunctor.map (productSlice s)) ≫ printedYonedaPresheaf b
    LeanFormalizations.Quasicategories.IsInitial (printedPresheaves A) (functionSpaceVertexEquiv _ _ r) ∨
      AreHomotopic r (printedYonedaPresheaf ((fst A K).app (op ⦋0⦌) b)) := by
  rcases coherentHom_poset_dichotomy e s ((snd A K).app (op ⦋0⦌) b) with h | h
  · exact Or.inr (productRepresentable_restrict_of_weaklyContractible s b h)
  · exact Or.inl (productRepresentable_restrict_initial_of_empty s b h.some)

end
end HigherToposTheory.RelativeCompactCartesianPushout
