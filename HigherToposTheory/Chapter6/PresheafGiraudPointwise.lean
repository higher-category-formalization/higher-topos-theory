module

public import HigherToposTheory.Chapter6.GeneratedGroupoidResolution
public import HigherToposTheory.Chapter6.EffectiveGroupoidsInSpaces
public import HigherToposTheory.Chapter6.PresheafGiraudUniversality
import all HigherToposTheory.Chapter5.PresheafSmallLimits
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Pointwise Giraud properties in the presheaf ambient

Evaluation tests disjointness and effectiveness using the original
coproduct square and the specified geometric realization.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

open DisjointCoproductPullback GroupoidResolution

set_option backward.isDefEq.respectTransparency false in
private theorem hasDisjointCoproducts_functor_of_finiteColimits {D : SSet.{v}} [D.Quasicategory]
    (S : SSet.{v}) (hD : AdmitsFiniteColimits D) (hDis : HasDisjointCoproducts D) :
    HasDisjointCoproducts ((ihom S).obj D) := by
  intro σ hCorner hPush
  let C := (ihom S).obj D
  let : C.Quasicategory := functorSimplicialSet_quasicategory S D
  apply limitDiagram_of_pointwise
  intro s
  let e := evalAtVertex s D
  have hVertex : upperLeftCorner (σ ≫ e) = e.app (op ⦋0⦌) (upperLeftCorner σ) := by
    rw [upperLeftCorner, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hI : IsInitial D (upperLeftCorner (σ ≫ e)) := by
    rw [hVertex, isInitial_iff_isColimitDiagram_empty, ← SSet.const_comp, ← Category.assoc]
    let K := (⊥_ SSet.{v})
    let : K.Finite := inferInstance
    exact (isColimitDiagram_functorSimplicialSet_iff (K := K) _
      (fun _ ↦ hD K _)).1 ((isInitial_iff_isColimitDiagram_empty _).1 hCorner) s
  have hP : IsPushoutSquare (σ ≫ e) := by
    rw [IsPushoutSquare, ← Category.assoc]
    let K : SSet.{v} := Λ[2, 0]
    let : K.Finite := inferInstance
    exact (isColimitDiagram_functorSimplicialSet_iff (K := K) _
      (fun _ ↦ hD K _)).1 hPush s
  have hL := hDis (σ ≫ e) hI hP
  rw [IsPullbackSquare, ← Category.assoc] at hL
  exact hL

set_option backward.isDefEq.respectTransparency false in
private theorem isLeftExact_evalAtVertex_of_finiteColimits_op {D : SSet.{v}} [D.Quasicategory]
    (S : SSet.{v}) (s : S _⦋0⦌) (hD : AdmitsFiniteColimits D.op) :
    IsLeftExact (evalAtVertex s D) := by
  let C := (ihom S).obj D
  let I := functorOppositeIso S D
  let : D.op.Quasicategory := quasicategory_op
  let : C.Quasicategory := functorSimplicialSet_quasicategory S D
  let : C.op.Quasicategory := quasicategory_op
  have hFin : IsKappaClosed C.op Cardinal.aleph0.{v} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
    intro K hK d
    let : K.Finite := (isKappaSmall_aleph0_iff K).1 hK
    obtain ⟨q, hq, hCol⟩ := exists_colimitDiagram_functorSimplicialSet (d ≫ I.hom) (fun _ ↦ hD K _)
    have hb : simplicialRightConeDiagram.app K ≫ (q ≫ I.inv) = d := by
      rw [← Category.assoc, hq, Category.assoc, I.hom_inv_id, Category.comp_id]
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q ≫ I.inv, hb⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso I.inv) q).2 hCol
  apply (isKappaLeftExact_iff_op _ _).2
  apply (isRightExact_iff_preservesFiniteColimits hFin _).2
  intro K hK q hq
  let : K.Finite := hK
  rw [← functorOppositeIso_evaluation, ← Category.assoc]
  exact (isColimitDiagram_functorSimplicialSet_iff (q ≫ I.hom) (fun _ ↦ hD K _)).1
    ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso I.hom) q).2 hq) (opObjEquiv.symm s)

set_option backward.isDefEq.respectTransparency false in
private theorem isEffectiveGroupoid_functor_of_smallColimits {D : SSet.{u}} [D.Quasicategory]
    (S : SSet.{u}) (hCol : PresheafAmbient.AdmitsSmallColimits.{0,u} D)
    (hEval : ∀ s : S _⦋0⦌, IsLeftExact (evalAtVertex s D))
    (hEff : ∀ U : SimplicialObjectIn D, IsGroupoidObject U → IsEffectiveGroupoid U)
    (U : SimplicialObjectIn ((ihom S).obj D)) (hU : IsGroupoidObject U) :
    IsEffectiveGroupoid U := by
  let C := (ihom S).obj D
  let : C.Quasicategory := functorSimplicialSet_quasicategory S D
  let K := (simplexCategoryNerve.{u}).op
  let : FunctorToTypes.Small.{0} K := by
    rintro ⟨⟨n⟩⟩
    change Small.{0} (ComposableArrows (AsSmall.{u} SimplexCategory) n)
    apply small_of_injective (f := fun t : ComposableArrows (AsSmall.{u} SimplexCategory) n ↦
      t ⋙ (AsSmall.down : AsSmall.{u} SimplexCategory ⥤ SimplexCategory))
    intro a b hab
    exact congrArg (· ⋙ (AsSmall.up : SimplexCategory ⥤ AsSmall.{u} SimplexCategory)) hab
  obtain ⟨q, hq, hc⟩ := exists_colimitDiagram_functorSimplicialSet (K := K) U (fun _ ↦ hCol _)
  let V := (augmentedSimplicialObjectConeEquiv C).symm q
  have hV : augmentedSimplicialObjectConeEquiv C V = q := Equiv.apply_symm_apply _ _
  have hFor : V.forget = U := by
    rw [← augmentedSimplicialObjectConeEquiv_inl, hV]
    exact hq
  refine ⟨V, ⟨hFor, hV.symm ▸ hc⟩, (isCechNerve_iff V).2 ⟨hFor.symm ▸ hU, ?_⟩⟩
  apply limitDiagram_of_pointwise
  intro s
  let e := evalAtVertex s D
  have hf : AugmentedSimplicialObjectIn.forget (V ≫ e) = V.forget ≫ e := by
    rw [AugmentedSimplicialObjectIn.forget_eq, ← Category.assoc, ← AugmentedSimplicialObjectIn.forget_eq]
  have hg : IsGroupoidObject (AugmentedSimplicialObjectIn.forget (V ≫ e)) := by
    rw [hf, hFor]
    exact hU.comp_of_isLeftExactAt ((hEval s).isLeftExactAt _)
  have hr : IsResolution (V ≫ e) := by
    have hb : augmentedSimplicialObjectConeEquiv D (V ≫ e) = q ≫ e := by
      rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc,
        ← augmentedSimplicialObjectConeEquiv_apply, hV]
    change IsColimitDiagram (augmentedSimplicialObjectConeEquiv D (V ≫ e))
    exact hb.symm ▸ (isColimitDiagram_functorSimplicialSet_iff q (fun _ ↦ hCol _)).1 hc s
  rw [← augmentationPullbackSquare_comp]
  exact ((isCechNerve_iff _).1
    (IsGroupoidResolution.isCechNerve ⟨hr, hg⟩ (hEff _ hg))).2

set_option backward.isDefEq.respectTransparency false in
private theorem hasDisjointCoproducts_of_iso {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (I : C ≅ D) (hD : HasDisjointCoproducts D) : HasDisjointCoproducts C := by
  intro σ hi hp
  have hV : upperLeftCorner (σ ≫ I.hom) = I.hom.app (op ⦋0⦌) (upperLeftCorner σ) := by
    rw [upperLeftCorner, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hE := SimplicialMap.IsCategoricalEquivalence.of_isIso I.hom
  have hi' : IsInitial D (upperLeftCorner (σ ≫ I.hom)) := by
    rw [hV]
    exact (isInitial_iff_of_iso I _).1 hi
  have hp' : IsPushoutSquare (σ ≫ I.hom) := by
    rw [IsPushoutSquare, ← Category.assoc]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence hE _).2 hp
  have hl := hD _ hi' hp'
  rw [IsPullbackSquare, ← Category.assoc] at hl
  exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hE _).1 hl

set_option backward.isDefEq.respectTransparency false in
private theorem isEffectiveGroupoid_of_iso {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (I : C ≅ D) (hD : ∀ U : SimplicialObjectIn D, IsGroupoidObject U → IsEffectiveGroupoid U)
    (U : SimplicialObjectIn C) (hU : IsGroupoidObject U) : IsEffectiveGroupoid U := by
  have hE := SimplicialMap.IsCategoricalEquivalence.of_isIso I.hom
  have hG : IsGroupoidObject (U ≫ I.hom) := by
    intro n S T s hST h
    rw [SimplicialObjectRestriction.faceSquareDiagram_comp]
    exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hE _).2 (hU n S T s hST h)
  obtain ⟨V, hV, hc⟩ := hD (U ≫ I.hom) hG
  let W : AugmentedSimplicialObjectIn C := V ≫ I.inv
  have hW : W.forget = U := by
    rw [AugmentedSimplicialObjectIn.forget_eq]
    change simplicialObjectAugmentationInclusion ≫ (V ≫ I.inv) = U
    rw [← Category.assoc]
    have hh := hV.1
    rw [AugmentedSimplicialObjectIn.forget_eq] at hh
    rw [hh, Category.assoc, I.hom_inv_id, Category.comp_id]
  have hEi := SimplicialMap.IsCategoricalEquivalence.of_isIso I.inv
  refine ⟨W, ⟨hW, ?_⟩, (isCechNerve_iff W).2 ⟨hW.symm ▸ hU, ?_⟩⟩
  · rw [augmentedSimplicialObjectConeEquiv_apply]
    change IsColimitDiagram (simplicialObjectAugmentationIso.hom ≫ (V ≫ I.inv))
    rw [← Category.assoc, ← augmentedSimplicialObjectConeEquiv_apply]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence hEi _).2 hV.2
  · change IsLimitDiagram (augmentationPullbackSquare (V ≫ I.inv))
    rw [augmentationPullbackSquare_comp]
    exact (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hEi _).2 ((isCechNerve_iff V).1 hc).2

private theorem finiteColimits_opSpaces : AdmitsFiniteColimits spaces.{u}.op := by
  intro K hK d
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  exact exists_colimitDiagram_opSpaces d

/-- Original printed presheaf groupoids are effective by pointwise
realization and HTT 6.1.3.20 for the original spaces. -/
theorem isEffectiveGroupoid_printedPresheaves_original (A : SSet.{u})
    (U : SimplicialObjectIn (printedPresheaves A)) (hU : IsGroupoidObject U) :
    IsEffectiveGroupoid U := by
  apply isEffectiveGroupoid_functor_of_smallColimits _ _ _ htt61320 U hU
  · intro K hK d
    let : FunctorToTypes.Small.{u} K := fun n ↦ _root_.small_lift.{_,u,0} (K.obj n)
    exact exists_colimitDiagram_spaces d
  · intro s
    exact isLeftExact_evalAtVertex_of_finiteColimits_op _ s finiteColimits_opSpaces

private theorem smallColimits_liftedSpaces :
    PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.ambientLift.{u,w}.obj spaces.{u}) :=
  PresheafAmbient.AdmitsSmallColimits.ulift (fun d ↦ exists_colimitDiagram_spaces d)

private theorem finiteColimits_opLiftedSpaces :
    AdmitsFiniteColimits (PresheafAmbient.ambientLift.{u,w}.obj spaces.{u}).op := by
  intro K hK d
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  exact PresheafAmbient.AdmitsSmallColimits.ulift
    (fun d ↦ exists_colimitDiagram_opSpaces d) d

/-- Disjointness for the original fixed-value ambient presheaves follows
from disjointness for the same lifted value category. -/
theorem PresheafAmbient.hasDisjointCoproducts_of_liftedSpaces (A : SSet.{u})
    (h : HasDisjointCoproducts (ambientLift.{u,w}.obj spaces.{u})) :
    HasDisjointCoproducts (presheaves.{u,w} A) := by
  let D := ambientLift.{u,w}.obj spaces.{u}
  let S := ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj A.op)
  let : D.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory S D
  apply hasDisjointCoproducts_of_iso (presheavesIso.{u,w} A)
  apply hasDisjointCoproducts_functor_of_finiteColimits S _ h
  intro K hK d
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  exact smallColimits_liftedSpaces.{u,w} d

/-- Effectiveness for the original fixed-value ambient presheaves follows
from effectiveness for the same lifted value category. -/
theorem PresheafAmbient.isEffectiveGroupoid_of_liftedSpaces (A : SSet.{u})
    (h : ∀ U : SimplicialObjectIn (ambientLift.{u,w}.obj spaces.{u}),
      IsGroupoidObject U → IsEffectiveGroupoid U)
    (U : SimplicialObjectIn (presheaves.{u,w} A)) (hU : IsGroupoidObject U) : IsEffectiveGroupoid U := by
  let D := ambientLift.{u,w}.obj spaces.{u}
  let S := ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj A.op)
  let : D.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory S D
  apply isEffectiveGroupoid_of_iso (presheavesIso.{u,w} A) _ U hU
  apply isEffectiveGroupoid_functor_of_smallColimits S _
    (fun s ↦ isLeftExact_evalAtVertex_of_finiteColimits_op S s finiteColimits_opLiftedSpaces.{u,w}) h
  intro K _ d
  let : FunctorToTypes.Small.{u} K := fun n ↦ _root_.small_lift.{_,u,0} (K.obj n)
  exact smallColimits_liftedSpaces.{u,w} d

/-- Within the native ambient universe, the ambient presheaves are
isomorphic to the original printed presheaves. -/
def PresheafAmbient.nativeIso (A : SSet.{u}) :
    presheaves.{u,0} A ≅ printedPresheaves A :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) (by intros; rfl)

/-- Native ambient presheaves inherit the original spaces disjointness. -/
theorem PresheafAmbient.hasDisjointCoproducts_native (A : SSet.{u}) :
    HasDisjointCoproducts (presheaves.{u,0} A) :=
  hasDisjointCoproducts_of_iso (nativeIso A) (hasDisjointCoproducts_printedPresheaves_original A)

/-- Native ambient presheaves inherit the original spaces effectiveness. -/
theorem PresheafAmbient.isEffectiveGroupoid_native (A : SSet.{u})
    (U : SimplicialObjectIn (presheaves.{u,0} A)) (hU : IsGroupoidObject U) : IsEffectiveGroupoid U :=
  isEffectiveGroupoid_of_iso (nativeIso A) (isEffectiveGroupoid_printedPresheaves_original A) U hU


end HigherToposTheory
