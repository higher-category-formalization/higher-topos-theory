module

public import HigherToposTheory.Chapter6.OriginalHemisphereSpacesExactness
import all HigherToposTheory.Chapter6.OriginalHemisphereSpacesExactness
public import HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.SubterminalPresheaves
public import HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.PresheafSequentialColimits
public import HigherToposTheory.Chapter6.LeftExactAt
import all HigherToposTheory.Chapter6.LeftExactAt
public import HigherToposTheory.Chapter7.InfinityToposConnectivity
public import HigherToposTheory.Chapter7.PresheafHomotopyDimension
public import HigherToposTheory.Chapter4.SpacesLimitExistence
public import HigherToposTheory.Chapter5.PresheafLimitsColimits
public import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
public import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Pointwise exactness in `functorSimplicialSet S spaces.{u}` (HTT Remark 6.5.1.5)

This module proves pointwise detection and preservation in
`functorSimplicialSet S spaces.{u}` for:
- finite limit diagrams (`isLimitDiagram_functorSpaces_iff`),
- Cartesian edges of `arrowEndpoint _ 1` (`isCartesianEdge_arrowEndpoint_one_functorSpaces_iff`),
- groupoid objects and Čech nerves (`isGroupoidObject_functorSpaces_iff`,
  `isCechNerve_functorSpaces_iff`, `isCechNerveOf_evalAtVertex_spaces`),
- simplicial resolutions (`isSimplicialResolution_functorSpaces_iff`),
- effective epimorphisms (`isEffectiveEpimorphism_functorSpaces_iff`,
  `isEffectiveEpimorphism_functorSpaces_of_pointSurjective`),
- exact pointed pairs (`isExactPointedPair_functorSpaces_of_pointwise`,
  `isExactPointedPair_functorSpaces_of_pointwise_pointSurjective`,
  `IsExactPointedPair.evalAtVertex_spaces`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

section FunctorSpaces

variable {S : SSet.{u + 1}}

private instance functorSpaces_quasicategory (S : SSet.{u + 1}) :
    (functorSimplicialSet S spaces.{u}).Quasicategory :=
  functorSimplicialSet_quasicategory S spaces.{u}

/-- Evaluation at a vertex `s : S₀` is a left exact functor
`functorSimplicialSet S spaces.{u} ⟶ spaces.{u}`. -/
theorem isLeftExact_evalAtVertex_spaces (S : SSet.{u + 1}) (s : S _⦋0⦌) :
    IsLeftExact (evalAtVertex s spaces.{u}) :=
  presheaves.isLeftExact_value S s

/-- Finite limit diagrams in `functorSimplicialSet S spaces.{u}` are detected
and preserved pointwise by evaluation at every vertex `s : S₀`. -/
theorem isLimitDiagram_functorSpaces_iff {K : SSet.{u + 1}} [K.Finite]
    (c : simplicialLeftCone K ⟶ functorSimplicialSet S spaces.{u}) :
    IsLimitDiagram c ↔ ∀ s : S _⦋0⦌, IsLimitDiagram (c ≫ evalAtVertex s spaces.{u}) := by
  constructor
  · intro hc s
    have hLim : AdmitsFiniteColimits (functorSimplicialSet S spaces.{u}).op :=
      admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun J hJ p ↦
        presheaves.finiteLimits_functorSpace S hJ p
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams hLim (evalAtVertex s spaces.{u})).1
      (isLeftExact_evalAtVertex_spaces S s) K c hc
  · intro h
    exact limitDiagram_of_pointwise c h

/-- Cartesian edges of `arrowEndpoint _ 1` (pullback squares) in
`functorSimplicialSet S spaces.{u}` are detected and preserved pointwise. -/
theorem isCartesianEdge_arrowEndpoint_one_functorSpaces_iff
    (E : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj
      (functorSimplicialSet S spaces.{u})) :
    IsCartesianEdge (arrowEndpoint (functorSimplicialSet S spaces.{u}) 1) E ↔
      ∀ s : S _⦋0⦌,
        IsCartesianEdge (arrowEndpoint spaces.{u} 1)
          (E ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex s spaces.{u})) := by
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram]
  simp_rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram]
  have hSq (s : S _⦋0⦌) :
      arrowCoherentSquare (E ≫ (ihom (Δ[1] : SSet.{u + 1})).map (evalAtVertex s spaces.{u})) =
        arrowCoherentSquare E ≫ evalAtVertex s spaces.{u} := by
    simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]
  simp_rw [hSq]
  exact isLimitDiagram_functorSpaces_iff (K := (Λ[2, 2] : SSet.{u + 1})) (arrowCoherentSquare E)

/-- Groupoid objects in `functorSimplicialSet S spaces.{u}` are detected and
preserved pointwise by evaluation at vertices of `S`. -/
theorem isGroupoidObject_functorSpaces_iff
    (U : SimplicialObjectIn (functorSimplicialSet S spaces.{u})) :
    IsGroupoidObject U ↔ ∀ s : S _⦋0⦌, IsGroupoidObject (U ≫ evalAtVertex s spaces.{u}) := by
  constructor
  · intro hU s
    exact hU.comp_of_isLeftExactAt ((isLeftExact_evalAtVertex_spaces S s).isLeftExactAt _)
  · intro h n A B a hUnion hInter
    apply limitDiagram_of_pointwise
    intro s
    rw [← SimplicialObjectRestriction.faceSquareDiagram_comp]
    exact h s n A B a hUnion hInter

/-- Čech nerves in `functorSimplicialSet S spaces.{u}` are detected and
preserved pointwise by evaluation at vertices of `S`. -/
theorem isCechNerve_functorSpaces_iff
    (V : AugmentedSimplicialObjectIn (functorSimplicialSet S spaces.{u})) :
    IsCechNerve V ↔ ∀ s : S _⦋0⦌, IsCechNerve (V ≫ evalAtVertex s spaces.{u}) := by
  constructor
  · intro hV s
    exact isCechNerve_comp_of_isLeftExactAt hV
      ((isLeftExact_evalAtVertex_spaces S s).isLeftExactAt _)
      ((isLeftExact_evalAtVertex_spaces S s).isLeftExactAt _)
  · intro h
    rw [isCechNerve_iff]
    refine ⟨(isGroupoidObject_functorSpaces_iff V.forget).2 fun s ↦ ?_, ?_⟩
    · have hs := (isCechNerve_iff (V ≫ evalAtVertex s spaces.{u})).1 (h s)
      have hforget : AugmentedSimplicialObjectIn.forget (V ≫ evalAtVertex s spaces.{u}) =
          V.forget ≫ evalAtVertex s spaces.{u} := by
        rw [AugmentedSimplicialObjectIn.forget_eq, AugmentedSimplicialObjectIn.forget_eq,
          Category.assoc]
      exact hforget ▸ hs.1
    · apply limitDiagram_of_pointwise
      intro s
      rw [← augmentationPullbackSquare_comp]
      exact ((isCechNerve_iff (V ≫ evalAtVertex s spaces.{u})).1 (h s)).2

/-- Evaluation of a Čech nerve of `f` at any vertex `s : S₀` is a Čech nerve of
`f.map (evalAtVertex s spaces.{u})`. -/
theorem isCechNerveOf_evalAtVertex_spaces
    {V : AugmentedSimplicialObjectIn (functorSimplicialSet S spaces.{u})}
    {a b : (functorSimplicialSet S spaces.{u}) _⦋0⦌} {f : Edge a b}
    (hV : IsCechNerveOf V f) (s : S _⦋0⦌) :
    IsCechNerveOf (V ≫ evalAtVertex s spaces.{u}) (f.map (evalAtVertex s spaces.{u})) := by
  refine ⟨(isCechNerve_functorSpaces_iff V).1 hV.1 s, ?_⟩
  change (evalAtVertex s spaces.{u}).app (op ⦋1⦌) (V.app (op ⦋1⦌) augmentationEdge) =
    (evalAtVertex s spaces.{u}).app (op ⦋1⦌) f.edge
  rw [hV.2]

/-- Simplicial resolutions in `functorSimplicialSet S spaces.{u}` are detected
and preserved pointwise by evaluation at vertices of `S`. -/
theorem isSimplicialResolution_functorSpaces_iff
    (V : AugmentedSimplicialObjectIn (functorSimplicialSet S spaces.{u})) :
    IsSimplicialResolution V ↔
      ∀ s : S _⦋0⦌, IsSimplicialResolution (V ≫ evalAtVertex s spaces.{u}) := by
  unfold IsSimplicialResolution
  simp_rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc]
  exact @isColimitDiagram_functorSpaces_iff _ _ small_simplexCategoryNerve_op.{u}
    (simplicialObjectAugmentationIso.hom ≫ V)

/-- Effective epimorphisms in `functorSimplicialSet S spaces.{u}` are detected and preserved
pointwise in `spaces.{u}`. Both directions are main's: `IsEffectiveEpimorphism.map_evalAtVertex`
and `isEffectiveEpimorphism_functorSpaces_of_forall` (Čech nerves exist by
`exists_isCechNerveOf_functorSpaces`). -/
theorem isEffectiveEpimorphism_functorSpaces_iff
    {a b : (functorSimplicialSet S spaces.{u}) _⦋0⦌} (f : Edge a b) :
    IsEffectiveEpimorphism f ↔
      ∀ s : S _⦋0⦌, IsEffectiveEpimorphism (f.map (evalAtVertex s spaces.{u})) :=
  ⟨fun hf s ↦ hf.map_evalAtVertex s, isEffectiveEpimorphism_functorSpaces_of_forall f⟩

/-- Combining pointwise detection with the `spaces.{u}` effective-epimorphism
criterion (HTT Corollary 7.2.1.15): a morphism in `functorSimplicialSet S spaces.{u}` whose
evaluation at every vertex `s : S₀` is point-surjective in `spaces.{u}` is an effective
epimorphism. -/
theorem isEffectiveEpimorphism_functorSpaces_of_pointSurjective
    {a b : (functorSimplicialSet S spaces.{u}) _⦋0⦌} (f : Edge a b)
    (hSurj : ∀ s : S _⦋0⦌, PointSurjective (f.map (evalAtVertex s spaces.{u}))) :
    IsEffectiveEpimorphism f :=
  (isEffectiveEpimorphism_functorSpaces_iff f).2 fun s ↦
    isEffectiveEpimorphism_spaces_of_pointSurjective _ (hSurj s)

/-- Pointwise exactness criterion in `functorSimplicialSet S spaces.{u}`: given a
kernel square `K` for `β` and a factorization `αBar` of `α` through `K.inclusion`, if
`αBar.map (evalAtVertex s spaces.{u})` is an effective epimorphism for every `s : S₀`, then
`(α, β)` is exact in `functorSimplicialSet S spaces.{u}`. -/
theorem isExactPointedPair_functorSpaces_of_pointwise
    {t : (functorSimplicialSet S spaces.{u}) _⦋0⦌}
    {A B C : PointedVertex (functorSimplicialSet S spaces.{u}) t}
    (α : PointedMorphism A B) (β : PointedMorphism B C)
    (K : KernelSquare β) (αBar : Edge A.obj K.obj)
    (hFac : HomotopyCategory.homMk αBar ≫ HomotopyCategory.homMk K.inclusion =
      HomotopyCategory.homMk α.edge)
    (hEpi : ∀ s : S _⦋0⦌, IsEffectiveEpimorphism (αBar.map (evalAtVertex s spaces.{u}))) :
    IsExactPointedPair α β :=
  ⟨K, αBar, hFac, (isEffectiveEpimorphism_functorSpaces_iff αBar).2 hEpi⟩

/-- Pointwise `PointSurjective` exactness criterion in `functorSimplicialSet S spaces.{u}`. -/
theorem isExactPointedPair_functorSpaces_of_pointwise_pointSurjective
    {t : (functorSimplicialSet S spaces.{u}) _⦋0⦌}
    {A B C : PointedVertex (functorSimplicialSet S spaces.{u}) t}
    (α : PointedMorphism A B) (β : PointedMorphism B C)
    (K : KernelSquare β) (αBar : Edge A.obj K.obj)
    (hFac : HomotopyCategory.homMk αBar ≫ HomotopyCategory.homMk K.inclusion =
      HomotopyCategory.homMk α.edge)
    (hSurj : ∀ s : S _⦋0⦌, PointSurjective (αBar.map (evalAtVertex s spaces.{u}))) :
    IsExactPointedPair α β :=
  ⟨K, αBar, hFac, isEffectiveEpimorphism_functorSpaces_of_pointSurjective αBar hSurj⟩

/-- Forward direction: any exact pointed pair in `functorSimplicialSet S spaces.{u}`
evaluates to an exact pointed pair in `spaces.{u}` at every vertex `s : S₀`. -/
theorem IsExactPointedPair.evalAtVertex_spaces
    {t : (functorSimplicialSet S spaces.{u}) _⦋0⦌}
    {A B C : PointedVertex (functorSimplicialSet S spaces.{u}) t}
    {α : PointedMorphism A B} {β : PointedMorphism B C}
    (h : IsExactPointedPair α β) (s : S _⦋0⦌) :
    IsExactPointedPair (α.map (evalAtVertex s spaces.{u})) (β.map (evalAtVertex s spaces.{u})) := by
  have hLim : AdmitsFiniteColimits (functorSimplicialSet S spaces.{u}).op :=
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun J hJ p ↦
      presheaves.finiteLimits_functorSpace S hJ p
  exact h.map
    (fun q hq ↦ (isLeftExact_iff_preservesFiniteLimitDiagrams hLim _).1
      (isLeftExact_evalAtVertex_spaces S s) (Λ[2, 2] : SSet.{u + 1}) q hq)
    (fun _ ↦ (isLeftExact_evalAtVertex_spaces S s).isLeftExactAt _)
    (fun q hq ↦ (@isColimitDiagram_functorSpaces_iff _ _ small_simplexCategoryNerve_op.{u} q).1 hq s)

end FunctorSpaces

end

end HigherToposTheory.RelativeHomotopyBoundary
