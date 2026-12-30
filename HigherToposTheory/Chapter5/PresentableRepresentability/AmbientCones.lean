module

public import HigherToposTheory.Chapter5.PresentableRepresentability.RepresentabilityAndLimits
import all HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter5.FactorizationSystems
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter6.UniversalColimits

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w s

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev lift := SSet.uliftFunctor.{w,v}

private abbrev leftConeIso (K : SSet.{v}) :=
  uliftStdJoinIso.{v,w} ⦋0⦌ K

private abbrev liftLimitCone {K B : SSet.{v}} (q : simplicialLeftCone K ⟶ B) :=
  (leftConeIso.{v,w} K).inv ≫ lift.{v,w}.map q

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_liftLimitCone_iff {K B : SSet.{v}} (q : simplicialLeftCone K ⟶ B) :
    IsLimitDiagram (liftLimitCone.{v,w} q) ↔ IsLimitDiagram q := by
  let p := simplicialLeftConeDiagram.app K ≫ q
  let e := uliftLeftJoinExtensionsIso.{v,w} p
  let x := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let a := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) x
  let q' := liftLimitCone.{v,w} q
  have hp : simplicialLeftConeDiagram.app (lift.{v,w}.obj K) ≫ q' = lift.{v,w}.map p := by
    change (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (lift.obj K) ≫
      (leftConeIso K).inv ≫ lift.map q) =
        lift.map (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] K ≫ q)
    rw [← uliftStdJoinIso_inr.{v,w} ⦋0⦌ K, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  let x' := (simplicialOvercategoryVertexEquiv (lift.{v,w}.map p)).symm ⟨q', hp⟩
  have he : e.hom.app (op ⦋0⦌) (ULift.up a) =
      (simplicialOvercategoryIsoShared (lift.{v,w}.map p)).hom.app (op ⦋0⦌) x' := by
    rw [show a = Under.homMk q rfl from sharedConeVertex _ _ _,
      show (simplicialOvercategoryIsoShared (lift.{v,w}.map p)).hom.app (op ⦋0⦌) x' =
        Under.homMk q' hp from sharedConeVertex _ _ _]
    apply Under.UnderMorphism.ext
    change q' ≫ 𝟙 _ = q'
    exact Category.comp_id _
  have hx : IsInfinityLimit p x ↔ IsLimitDiagram q := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    change IsLimitDiagram ((simplicialOvercategoryVertexEquiv p)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩)).val ↔ _
    rw [Equiv.apply_symm_apply]
  have hx' : IsInfinityLimit (lift.{v,w}.map p) x' ↔ IsLimitDiagram q' := by
    rw [isInfinityLimit_iff_isLimitDiagram]
    change IsLimitDiagram ((simplicialOvercategoryVertexEquiv (lift.{v,w}.map p))
      ((simplicialOvercategoryVertexEquiv (lift.{v,w}.map p)).symm ⟨q', hp⟩)).val ↔ _
    rw [Equiv.apply_symm_apply]
  have ha : IsFinal (lift.{v,w}.obj (leftJoinExtensions p)) (ULift.up a) ↔
      IsFinal (leftJoinExtensions p) a := by
    rw [isFinal_iff_isInitial_op, isFinal_iff_isInitial_op]
    exact IndAmbient.isInitial_lift_iff.{v,w} (SSet.opObjEquiv.symm a)
  rw [← hx', ← hx]
  constructor
  · intro h
    have hi : IsFinal (leftJoinExtensions (lift.{v,w}.map p))
        (e.hom.app (op ⦋0⦌) (ULift.up a)) := he ▸ IsFinal.map_iso h (simplicialOvercategoryIsoShared _)
    have hj := IsFinal.map_iso hi e.symm
    change IsFinal _ (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (ULift.up a))) at hj
    rw [Iso.hom_inv_id_app_apply] at hj
    have hk := IsFinal.map_iso (ha.1 hj) (simplicialOvercategoryIsoShared p).symm
    change IsFinal _ ((simplicialOvercategoryIsoShared p).inv.app (op ⦋0⦌)
      ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) x)) at hk
    rwa [Iso.hom_inv_id_app_apply] at hk
  · intro h
    have hi := IsFinal.map_iso (ha.2 (IsFinal.map_iso h (simplicialOvercategoryIsoShared p))) e
    rw [he] at hi
    have hj := IsFinal.map_iso hi (simplicialOvercategoryIsoShared (lift.{v,w}.map p)).symm
    change IsFinal _ ((simplicialOvercategoryIsoShared (lift.{v,w}.map p)).inv.app (op ⦋0⦌)
      ((simplicialOvercategoryIsoShared (lift.{v,w}.map p)).hom.app (op ⦋0⦌) x')) at hj
    rwa [Iso.hom_inv_id_app_apply] at hj

set_option backward.isDefEq.respectTransparency false in
/-- For a lifted map, testing the same small shapes in either ambient
universe gives equivalent limit conditions. -/
theorem preservesSmallLimits_lift_iff {C D : SSet.{max u v}} (f : C ⟶ D) :
    PreservesSmallLimits.{u,max u v w} (SSet.uliftFunctor.{w,max u v}.map f) ↔
      PreservesSmallLimits.{u,max u v} f := by
  constructor
  · intro h K hK q hq
    have hl := @h _ (IndAmbient.small_lift.{max u v,w,u} K) (liftLimitCone.{max u v,w} q) ((isLimitDiagram_liftLimitCone_iff q).2 hq)
    apply (isLimitDiagram_liftLimitCone_iff.{max u v,w} (q ≫ f)).1
    simpa only [liftLimitCone, Functor.map_comp, Category.assoc] using hl
  · intro h K hK c hc
    let : FunctorToTypes.Small.{max u v} K := fun d ↦ by
      let : Small.{u} (K.obj d) := hK d
      exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{v}.symm)
    let J := FunctorToTypes.shrink.{max u v} K
    let e := IndAmbient.shrinkLiftIso.{max u v,w} K
    let : FunctorToTypes.Small.{u} J := fun d ↦
      small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
    let t := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v w}) ×ₘ e.hom)
    let ff := fullyFaithfulSSetULift.{max u v,w}
    let q := ff.preimage ((leftConeIso J).hom ≫ t ≫ c)
    have hq : liftLimitCone.{max u v,w} q = t ≫ c := by
      change (leftConeIso J).inv ≫ lift.map (ff.preimage _) = _
      rw [ff.map_preimage, Iso.inv_hom_id_assoc]
    have hl := (isLimitDiagram_liftLimitCone_iff q).1
      (hq.symm ▸ (isLimitDiagram_iff_of_iso_left e c).2 hc)
    have hd := (isLimitDiagram_liftLimitCone_iff.{max u v,w} (q ≫ f)).2 (h q hl)
    apply (isLimitDiagram_iff_of_iso_left e _).1
    change IsLimitDiagram (t ≫ c ≫ lift.map f)
    rw [← Category.assoc t, ← hq]
    simpa only [liftLimitCone, Functor.map_comp, Category.assoc] using hd

/-- Precomposition by an equivalence tests exactly the same limit-preservation
condition on the given functor. -/
theorem preservesSmallLimits_comp_equivalence_iff {B C D : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {e : B ⟶ C} (he : categoricalEquivalences e) (f : C ⟶ D) :
    PreservesSmallLimits.{s,v} (e ≫ f) ↔ PreservesSmallLimits.{s,v} f := by
  constructor
  · intro h K hK q hq
    obtain ⟨g, heg, hge⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
    have hg := (categoricalEquivalences_iff_exists_inverse g).2 ⟨e, hge, heg⟩
    have hp := h (q ≫ g) ((isLimitDiagram_comp_iff_of_categoricalEquivalences hg q).2 hq)
    have hhom := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hge
    apply (isLimitDiagram_iff_of_areHomotopic (((hhom.comp_right f).comp_left q))).1
    exact (Category.assoc q g (e ≫ f)) ▸ hp
  · intro h K hK q hq
    exact (Category.assoc q e f) ▸ h (q ≫ e)
      ((isLimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq)

end
end HigherToposTheory.PresentableRepresentability
