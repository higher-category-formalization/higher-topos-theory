module

public import HigherToposTheory.Chapter3.RelativeNerveUnstraightening
public import HigherToposTheory.Chapter2.CoherentUnstraighteningProducts

/-!
# Naturality of the relative nerve comparison

The actual comparison from the opposite relative nerve to coherent
unstraightening is natural in an ordinary diagram transformation. This
is naturality on the right-adjoint side of the comparison described
on the left-adjoint side in HTT Remark 3.2.5.10 (April 2017, printed
pp. 197–199), and is used for the marked right-adjoint comparison
associated to Remark 3.2.5.16.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SimplicialPresheaf.Correspondence (asSCat old apex inclusion)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable {C : Type u} [SmallCategory C]

private abbrev diagram (F : C ⥤ SSet.{u}) : SimplicialPresheafDiagram (OrdinaryOppositeBase C) :=
  ⟨ordinaryOppositePresheaf F⟩

private abbrev apexPoint (F : C ⥤ SSet.{u}) :=
  coherentUnstraighteningNervePoint (D := asSCat (ordinaryOppositePresheaf F))
    (apex (ordinaryOppositePresheaf F))

private abbrev baseLabel (F : C ⥤ SSet.{u}) :=
  (coherentRealizationAdjunction.homEquiv _ _)
    (ordinaryOppositeAugmentation C ≫ inclusion (ordinaryOppositePresheaf F))

private abbrev sliceProjection (F : C ⥤ SSet.{u}) :=
  pullback.fst (simplicialOvercategoryProjection (apexPoint F)) (baseLabel F)

private abbrev nerveMapAlong {F G : C ⥤ SSet.{u}} (a : diagram F ⟶ diagram G) :=
  simplicialNerveFunctor.map (SimplicialPresheaf.Correspondence.map a)

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_coneExtension {F G : C ⥤ SSet.{u}} (a : diagram F ⟶ diagram G) :
    (simplicialOvercategoryHomEquiv (apexPoint G) (relativeNerve F).op
      ((relativeNerveToCoherentUnstraightening F ≫ coherentUnstraighteningMap
        (ordinaryOppositeAugmentation C) a).left ≫ sliceProjection G)).val =
    (simplicialOvercategoryHomEquiv (apexPoint F) (relativeNerve F).op
      (relativeNerveCoherentSliceMap F)).val ≫ nerveMapAlong a := by
  let p := opFunctor.map (relativeNerveProjection F)
  let φ := ordinaryOppositeAugmentation C
  let m := relativeNerveToCoherentUnstraightening F
  let P := ordinaryOppositePresheaf F
  let Q := ordinaryOppositePresheaf G
  let leg := pushout.inl (coherentRealization.map (simplicialJoinInl (relativeNerve F).op (Δ[0] : SSet.{u})))
    (coherentRealization.map p ≫ φ)
  have h := congrArg (leg ≫ ·) (classifyUnstraighteningMap p φ m a)
  rw [← Category.assoc, coherentUnstraighteningHomEquiv_coneLeg,
    coherentUnstraighteningHomEquiv_coneLeg] at h
  apply (coherentRealizationAdjunction.homEquiv _ (asSCat Q)).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm]
  change _ = (coherentRealizationAdjunction.homEquiv _ (asSCat P)).symm
    (simplicialOvercategoryHomEquiv (apexPoint F) (relativeNerve F).op
      (m.left ≫ sliceProjection F)).val ≫ SimplicialPresheaf.Correspondence.map a at h
  rw [relativeNerveToCoherentUnstraightening_left_fst] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_slice_naturality {F G : C ⥤ SSet.{u}} (η : F ⟶ G)
    (a : diagram F ⟶ diagram G)
    (ha : ∀ c : C, SimplicialPresheafDiagram.component a (op c) = opFunctor.map (η.app c)) :
    (relativeNerveToCoherentUnstraightening F ≫ coherentUnstraighteningMap
        (ordinaryOppositeAugmentation C) a).left ≫ sliceProjection G =
      opFunctor.map (relativeNerveMap η) ≫ relativeNerveCoherentSliceMap G := by
  let l := (relativeNerveToCoherentUnstraightening F ≫ coherentUnstraighteningMap
        (ordinaryOppositeAugmentation C) a).left ≫ sliceProjection G
  let r := opFunctor.map (relativeNerveMap η) ≫ relativeNerveCoherentSliceMap G
  change l = r
  ext d z
  rcases d with ⟨⟨n⟩⟩
  let x : Simplex F n := opObjEquiv z
  let y : Simplex G n := (relativeNerveMap η).app (op ⦋n⦌) x
  let t : (Δ[n] : SSet.{u}) ⟶ (relativeNerve F).op := SSet.yonedaEquiv.symm z
  have ht : t ≫ opFunctor.map (relativeNerveMap η) = SSet.yonedaEquiv.symm (opObjEquiv.symm y) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  have hc : (SSet.yonedaEquiv.symm (relativeSimplexCoherentCone x) : (Δ[n + 1] : SSet.{u}) ⟶ _) ≫
      nerveMapAlong a = SSet.yonedaEquiv.symm (relativeSimplexCoherentCone y) := by
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    exact (congrArg ((nerveMapAlong a).app (op ⦋n + 1⦌)) (Equiv.apply_symm_apply _ _)).trans
      ((relativeSimplexCoherentCone_map η a ha x).trans (Equiv.apply_symm_apply _ _).symm)
  have h : t ≫ l = t ≫ r := by
    apply (simplicialOvercategoryHomEquiv (apexPoint G) Δ[n]).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, show
      (simplicialOvercategoryHomEquiv (apexPoint G) (relativeNerve F).op l).val = _ from
        comparison_coneExtension a, ← Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
    change (simplicialOvercategoryHomEquiv (apexPoint F) Δ[n]
      (SSet.yonedaEquiv.symm (opObjEquiv.symm x) ≫ relativeNerveCoherentSliceMap F)).val ≫ _ = _
    rw [relativeNerveCoherentSliceMap_generator, Category.assoc, hc]
    rw [show t ≫ r = SSet.yonedaEquiv.symm (opObjEquiv.symm y) ≫ relativeNerveCoherentSliceMap G by
      change t ≫ (opFunctor.map (relativeNerveMap η) ≫ relativeNerveCoherentSliceMap G) = _
      rw [← Category.assoc, ht], relativeNerveCoherentSliceMap_generator]
  change l.app (op ⦋n⦌) z = r.app (op ⦋n⦌) z
  have hEval (k : (relativeNerve F).op ⟶ simplicialOvercategory (apexPoint G)) :
      SSet.yonedaEquiv (t ≫ k) = k.app (op ⦋n⦌) z :=
    (SSet.yonedaEquiv_comp _ _).trans (congrArg (k.app (op ⦋n⦌)) (Equiv.apply_symm_apply _ _))
  exact (hEval l).symm.trans ((congrArg SSet.yonedaEquiv h).trans (hEval r))

set_option backward.isDefEq.respectTransparency false in
/-- The actual relative-nerve comparison is natural in a strict diagram map
whose opposed components induce the given enriched transformation. -/
theorem relativeNerveToCoherentUnstraightening_naturality {F G : C ⥤ SSet.{u}} (η : F ⟶ G)
    (a : SimplicialPresheafDiagram.mk (ordinaryOppositePresheaf F) ⟶
      SimplicialPresheafDiagram.mk (ordinaryOppositePresheaf G))
    (ha : ∀ c : C, SimplicialPresheafDiagram.component a (op c) = opFunctor.map (η.app c)) :
    relativeNerveToCoherentUnstraightening F ≫
        (coherentUnstraighteningFunctor (ordinaryOppositeAugmentation C)).map a =
      (Over.homMk (opFunctor.map (relativeNerveMap η)) (by
        change opFunctor.map (relativeNerveMap η) ≫ opFunctor.map (relativeNerveProjection G) = _
        rw [← Functor.map_comp, relativeNerveMap_projection]
        rfl) :
          Over.mk (opFunctor.map (relativeNerveProjection F)) ⟶
          Over.mk (opFunctor.map (relativeNerveProjection G))) ≫
        relativeNerveToCoherentUnstraightening G := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (relativeNerveToCoherentUnstraightening F ≫ coherentUnstraighteningMap
        (ordinaryOppositeAugmentation C) a).left ≫ sliceProjection G =
      (opFunctor.map (relativeNerveMap η) ≫ (relativeNerveToCoherentUnstraightening G).left) ≫ sliceProjection G
    rw [comparison_slice_naturality η a ha, Category.assoc, relativeNerveToCoherentUnstraightening_left_fst]
  · exact (Over.w _).trans (Over.w _).symm

end
end HigherToposTheory.RelativeNerve
