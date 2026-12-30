module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexSections
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PointFinal
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RealizationCone
import all HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.LTopEtaleDuality
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter5.LimitConeLegEvaluations

/-!
HTT 6.3.5.13 (b″), p. 625. Choose the final Cartesian section and identify
its values in the strict fibres before applying the terminal shift. For the
shift convention see Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open ProperGeometricMorphisms CartesianSections PointwiseKanExtension
open PresentableSectionLocalization

set_option backward.isDefEq.respectTransparency false

private noncomputable abbrev legCone
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})) :
    simplicialLeftCone Base.{u + 2}.op ⟶ catInfinity.{u + 1} :=
  oppositeCoconeDiagram (inverseImageCone V) ≫ (opFunctorCompOpFunctorIso.app _).hom

private noncomputable abbrev legProjection
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})) :=
  pullback.snd (cartesianClassifierPullback (oppositeLimitConeDiagram (legCone V))).hom.hom
    (simplicialRightConeDiagram.app Base.op.op)

/-- Every leg of the actual cone comes from an edge of LTop. -/
private theorem restrictedLeg
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hlim : IsLimitDiagram (oppositeCoconeDiagram (inverseImageCone V)))
    (k : Base.{u + 2}.op _⦋0⦌) :
    ∃ (C D : SSet.{u + 1}) (φ : GeometricMorphism.{u, u + 1} D C),
      AreEquivalentFunctors (cartesianSectionsEvaluation (legProjection V) (opObjEquiv.symm k))
        ((SSet.uliftFunctor.{u + 2, u + 1}).map φ.inverseImage) := by
  let p := augmentedSimplicialObjectConeEquiv _ V ≫ rTopToLTopOp
  let e := simplicialLeftConeLeg k ≫ oppositeCoconeDiagram p ≫
    (opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).hom
  have he : simplicialLeftConeLeg k ≫ legCone V = e ≫ LTop.ι := by
    change _ ≫ oppositeCoconeDiagram (p ≫ opFunctor.map LTop.ι) ≫ _ = _
    rw [oppositeCoconeDiagram_postcomp, Category.assoc,
      (show opFunctor.map (opFunctor.map LTop.ι) ≫ (opFunctorCompOpFunctorIso.app largeCatInfinity).hom =
        (opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).hom ≫ LTop.ι from
          opFunctorCompOpFunctorIso.hom.naturality LTop.ι)]
    simp only [e, Category.assoc]
  let b := SSet.yonedaEquiv e
  obtain ⟨hC, hD, hf⟩ := (mem_LTop_edge_iff b.1).1 b.2
  have := hC.quasicategory_ambient
  have := hD.quasicategory_ambient
  obtain ⟨G, hadj, -⟩ := lTopToRTopOp_edge_isAdjoint e
  have hlex : IsLeftExact (edgeInverseImage (Edge.mk' b)) :=
    (isLeftExact_iff_preservesFiniteLimits hC.exists_finiteLimitDiagram _).2
      (fun K hK c hc ↦ hf.2 K c hc)
  refine ⟨_, _, ⟨hD, hC, G, edgeInverseImage (Edge.mk' b), hadj, hlex⟩, ?_⟩
  apply areEquivalentFunctors_restrictedCartesianSectionsEvaluation_simplicialLeftConeLeg
    (legCone V) ((isLimitDiagram_oppositeCoconeDiagram_catInfinity_iff _).2 hlim) k
      (C := catInfinity.vertexEquiv ((LTop : SSet).δ 1 b).1)
      (D := catInfinity.vertexEquiv ((LTop : SSet).δ 0 b).1) (edgeInverseImage (Edge.mk' b))
  rw [he]
  change _ = ((catInfinity.edgeEquiv _ _).symm
    (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex b.1))).val
  rw [Equiv.symm_apply_apply]
  apply SSet.yonedaEquiv.injective
  change _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm b.1)
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

/-- The source of a functor equivalent to a lifted inverse image has a
final object, and the functor preserves finite limits. -/
private theorem finalOfLiftedInverseImage
    {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    {C D : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} D C)
    (h : AreEquivalentFunctors f ((SSet.uliftFunctor.{u + 2, u + 1}).map φ.inverseImage)) :
    (∃ t : A _⦋0⦌, IsFinal A t) ∧ IsLeftExact f := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 φ.targetTopos.quasicategory_ambient
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 φ.sourceTopos.quasicategory_ambient
  refine ⟨?_, h.isLeftExact_iff.2 ((isLeftExact_ulift_iff _).2 φ.leftExact)⟩
  obtain ⟨a, _, ha, -, -⟩ := h.symm
  obtain ⟨t, ht⟩ := φ.targetTopos.exists_isFinal
  exact ⟨_, (isLeftExact_of_categoricalEquivalences ha).isFinal_image
    (isFinal_ulift_iff.{u + 1, u + 2}.2 ht)⟩

/-- The final section on p. 625, evaluated in every strict fibre of the
given Cartesian fibration. The comparison is only needed at vertices. -/
private theorem realizationFinalLegs
    {F : SimplicialObjectIn (rTop.{u} : SSet.{u + 2})}
    {V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})}
    (hV : IsGeometricRealization F V)
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsCartesianFibration q)
    (heval : ∀ j : Base.{u + 2} _⦋0⦌, AreEquivalentFunctors (cartesianSectionsEvaluation q j)
      (cartesianSectionsEvaluation (legProjection V) (opObjEquiv.symm (opObjEquiv.symm j)))) :
    ∃ one : {s : (cartesianSections q : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections q : SSet.{u + 2}) s},
      ∀ j : Δ[0] ⟶ Base, ∃ y : (pullback q j) _⦋0⦌, IsFinal _ y ∧
        (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q j = j ≫ sectionMap q one.val := by
  let : (cartesianSections q : SSet.{u + 2}).Quasicategory :=
    quasicategory_cartesianSections_of_isCartesianFibration hq
  have legs (j : Base.{u + 2} _⦋0⦌) :
      (∃ s : (cartesianSections q : SSet.{u + 2}) _⦋0⦌, IsFinal _ s) ∧
        IsLeftExact (cartesianSectionsEvaluation q j) := by
    let : (pullback q (SSet.const (X := (Δ[0] : SSet.{u + 2})) j)).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration hq j
    obtain ⟨C, D, φ, hφ⟩ := restrictedLeg V (realizationCone_limit hV) (opObjEquiv.symm j)
    exact finalOfLiftedInverseImage φ ((heval j).trans hφ)
  obtain ⟨s, hs⟩ := (legs zeroVertex).1
  exact ⟨⟨s, hs⟩, pointFinal q (fun j ↦ (legs j).2) ⟨s, hs⟩⟩

end HigherToposTheory.ShiftSection
