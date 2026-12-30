module

import all HigherToposTheory.Chapter2.EnrichedCartesianSquares
import all HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTargetTransport

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (toUnit toUnit_unique)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial MonoidalCategory

universe u v

namespace HigherToposTheory.presheaves

noncomputable section

private abbrev I := (Δ[1] : SSet.{u + 1})
private abbrev T := cosimplicialThickening.{u}.obj ⦋1⦌
private abbrev zero := coherentIntervalSource.{u}
private abbrev one := coherentIntervalTarget.{u}

private def transportedHomMap {A : Type v} {B : Type*} [EnrichedCategory SSet.{u} A]
    [EnrichedCategory SSet.{u} B] (F : EnrichedFunctor SSet.{u} A B) {a b : A} {x y : B}
    (h₀ : F.obj a = x) (h₁ : F.obj b = y) :
    (a ⟶[SSet.{u}] b) ⟶ (x ⟶[SSet.{u}] y) :=
  F.map a b ≫ eqToHom (by rw [h₀, h₁])

set_option backward.isDefEq.respectTransparency false in
private theorem transportedHomMap_comp {A : Type v} {B D : Type*}
    [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B] [EnrichedCategory SSet.{u} D]
    {F : EnrichedFunctor SSet.{u} A B} {G : EnrichedFunctor SSet.{u} B D}
    {H : EnrichedFunctor SSet.{u} A D} (e : F.comp SSet.{u} G = H)
    {a b : A} {x y : B} {p q : D} (h₀ : F.obj a = x) (h₁ : F.obj b = y)
    (h₂ : G.obj x = p) (h₃ : G.obj y = q) (h₄ : H.obj a = p) (h₅ : H.obj b = q) :
    transportedHomMap F h₀ h₁ ≫ transportedHomMap G h₂ h₃ = transportedHomMap H h₄ h₅ := by
  subst H
  cases h₀
  cases h₁
  cases h₂
  cases h₃
  simp [transportedHomMap, EnrichedFunctor.comp_map]

set_option backward.isDefEq.respectTransparency false in
private theorem intervalFunctor_ext {D : Type v} [EnrichedCategory SSet.{u} D]
    {F G : EnrichedFunctor SSet.{u} T D} (a b : D)
    (F₀ : F.obj zero = a) (F₁ : F.obj one = b) (G₀ : G.obj zero = a) (G₁ : G.obj one = b)
    (h : coherentIntervalPathIso.hom ≫ transportedHomMap F F₀ F₁ =
      coherentIntervalPathIso.hom ≫ transportedHomMap G G₀ G₁) : F = G := by
  subst a b
  let s := intervalMarkedShape.{u}
  have ho (z : T) : F.obj z = G.obj z := by
    rcases s.cover z with rfl | rfl
    · exact G₀.symm
    · exact G₁.symm
  have hid (z : T) : F.map z z ≫ eqToHom (congrArg (fun d : D ↦ d ⟶[SSet.{u}] d) (ho z)) =
      G.map z z := by
    let : IsIso (eId SSet.{u} z) := SimplicialThickening.isIso_eId _
    apply (cancel_epi (eId SSet.{u} z)).1
    rw [EnrichedFunctor.map_id_assoc, EnrichedFunctor.map_id]
    have hId {b c : D} (e : b = c) : eId SSet.{u} b ≫
        eqToHom (congrArg (fun d : D ↦ d ⟶[SSet.{u}] d) e) = eId SSet.{u} c := by
      subst c
      simp
    exact hId (ho z)
  refine EnrichedFunctor.ext SSet.{u} ho fun x y ↦ ?_
  rcases s.cover x with rfl | rfl <;> rcases s.cover y with rfl | rfl
  · exact hid _
  · apply (cancel_epi coherentIntervalPathIso.hom).1 at h
    have ht := congrArg (· ≫ eqToHom (by rw [ho zero, ho one] :
      (F.obj zero ⟶[SSet.{u}] F.obj one) = (G.obj zero ⟶[SSet.{u}] G.obj one))) h
    simpa only [transportedHomMap, eqToHom_refl, Category.comp_id, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id] using ht
  · apply SSet.hom_ext
    intro j
    apply ConcreteCategory.hom_ext
    exact fun x ↦ ((s.back j.unop.len).false x).elim
  · exact hid _

variable {D : Type (u + 1)} [Category.{u} D] [SimplicialCategory D]

private abbrev ordinaryEdge {a b : D} (m : a ⟶ b) : I ⟶ SimplicialNerve D :=
  SSet.yonedaEquiv.symm (ordinaryChainSimplex (ComposableArrows.mk₁ m))

private theorem ordinaryInterval_point {a b : D} (m : a ⟶ b) :
    coherentIntervalPathIso.hom ≫
      (ordinaryChainSimplex (ComposableArrows.mk₁ m)).map zero one =
      eHomEquiv SSet.{u} m := by
  erw [ordinaryChainSimplex_map _ _ _ (by decide), ← Category.assoc]
  have he : coherentIntervalPathIso.{u}.hom ≫ toUnit _ = 𝟙 _ := toUnit_unique _ _
  erw [he, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem largeEdge_eq_ordinary {a b : D} (f : I ⟶ SimplicialNerve D)
    (h₀ : (SSet.yonedaEquiv f).obj zero = a) (h₁ : (SSet.yonedaEquiv f).obj one = b)
    (m : a ⟶ b)
    (h : coherentIntervalPathIso.hom ≫ transportedHomMap (SSet.yonedaEquiv f) h₀ h₁ = eHomEquiv SSet.{u} m) :
    f = ordinaryEdge m := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply intervalFunctor_ext a b h₀ h₁ rfl rfl
  rw [h]
  simpa only [transportedHomMap, eqToHom_refl, Category.comp_id] using (ordinaryInterval_point m).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual mixed-universe nerve sends the lifted edge of an enriched
point to the ordinary arrow of the actual labelled point. -/
theorem liftedLabelEdgeOfPoint {C : SmallSimplicialCategory.{u}} {a b : C}
    (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (F : EnrichedFunctor SSet.{u} C D) :
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (coherentNerveEdgeOfPoint p).val ≫
        liftedSimplicialNerveMap F =
    ordinaryEdge ((eHomEquiv SSet.{u}).symm (p ≫ F.map a b)) := by
  let e := coherentNerveEdgeOfPoint p
  let f := (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map e.val ≫ liftedSimplicialNerveMap F
  have hf : SSet.yonedaEquiv f = (SSet.yonedaEquiv e.val).comp SSet.{u} F := rfl
  let h₀ := (coherentNerveEdge_source e.val).symm.trans e.property.1
  let h₁ := (coherentNerveEdge_target e.val).symm.trans e.property.2
  let hF₀ : (SSet.yonedaEquiv f).obj zero = F.obj a :=
    (congrArg (fun G : EnrichedFunctor SSet.{u} T D ↦ G.obj zero) hf).trans (congrArg F.obj h₀)
  let hF₁ : (SSet.yonedaEquiv f).obj one = F.obj b :=
    (congrArg (fun G : EnrichedFunctor SSet.{u} T D ↦ G.obj one) hf).trans (congrArg F.obj h₁)
  refine largeEdge_eq_ordinary f hF₀ hF₁ _ ?_
  rw [Equiv.apply_symm_apply]
  have hp : coherentIntervalPathIso.hom ≫ LeanFormalizations.Quasicategories.RightMappingComparison.homMap (SSet.yonedaEquiv e.val) h₀ h₁ = p := by
    apply (SSet.unitHomEquiv _).injective
    rw [← coherentNerveEdgeEquiv_apply]
    exact Equiv.apply_symm_apply _ _
  have hc := transportedHomMap_comp (F := SSet.yonedaEquiv e.val) (G := F) (H := SSet.yonedaEquiv f)
    hf.symm h₀ h₁ rfl rfl hF₀ hF₁
  rw [← hc, ← Category.assoc]
  change (coherentIntervalPathIso.hom ≫ LeanFormalizations.Quasicategories.RightMappingComparison.homMap (SSet.yonedaEquiv e.val) h₀ h₁) ≫ _ = _
  rw [hp]
  simp only [transportedHomMap, eqToHom_refl, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem reversedOrdinaryEdge {a b : D} (f : a ⟶ b) :
    (stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫ opFunctor.map (ordinaryEdge f) ≫
      (simplicialNerveOppositeIso D).hom = ordinaryEdge f.op := by
  have hmap {E : SSet.{u + 1}} (e : I ⟶ E) :
      SSet.yonedaEquiv ((stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫ opFunctor.map e) =
        opObjEquiv.symm (SSet.yonedaEquiv e) := by
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
    rw [SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_app]
    have h : opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u + 1} ⦋1⦌).inv) =
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
      apply stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    rw [h, Equiv.apply_symm_apply, op_id]
    simp
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp, hmap]
  simp only [ordinaryEdge, Equiv.apply_symm_apply]
  change (NativeCoherentOpposite.revForward ⦋1⦌).comp SSet.{u}
      (enrichedOppositeFunctor (ordinaryChainSimplex (ComposableArrows.mk₁ f))) =
    ordinaryChainSimplex (ComposableArrows.mk₁ f.op)
  rw [RelativeNerve.ordinaryChainSimplex_reverse]
  congr 1
  refine ComposableArrows.ext₁ (F := reverseNerveChain D (ComposableArrows.mk₁ f))
    (G := ComposableArrows.mk₁ f.op) rfl rfl ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  with_unfolding_all rfl

set_option backward.isDefEq.respectTransparency false in
private theorem transportedHomMap_lift (F : EnrichedFunctor SSet.{u} T D)
    {a b : D} (ha : F.obj zero = a) (hb : F.obj one = b) :
    transportedHomMap (enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u}) F) ha hb =
    (SSet.uliftFunctor.{u + 1, u}).map (transportedHomMap F ha hb) := by
  subst a b
  simp only [transportedHomMap, eqToHom_refl, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- On an enriched point the actual lifted nerve comparison is the
ordinary edge of the corresponding map. -/
theorem liftedNerveEdgeOfPoint {a b : D} (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) :
    let L := SSet.uliftFunctor.{u + 1, u}
    let C := simplicialEnrichmentULift.{u, u + 1} D
    (coherentNerveEdgeOfPoint (C := C) (b := a) (c := b)
      (Functor.LaxMonoidal.ε L ≫ L.map p)).val ≫
      (simplicialNerveEnrichmentULiftIso.{u, u + 1} D).hom =
    ordinaryEdge ((eHomEquiv SSet.{u}).symm p) := by
  intro L C
  let e := coherentNerveEdgeOfPoint (C := C) (b := a) (c := b) (Functor.LaxMonoidal.ε L ≫ L.map p)
  let s := (simplicialNerveEnrichmentULiftIso.{u, u + 1} D).hom
  let f := e.val ≫ s
  let G := SSet.yonedaEquiv e.val
  let F := SSet.yonedaEquiv f
  let i := uliftOrdinalEnrichedFunctor.{u, u + 1} 1
  have hF : enrichedFunctorTransport L F = i.comp SSet.{u + 1} G := by
    dsimp only [F, f]
    rw [SSet.yonedaEquiv_comp]
    exact nerveSimplexEquiv_transport D (op ⦋1⦌) G
  let h₀ := (coherentNerveEdge_source e.val).symm.trans e.property.1
  let h₁ := (coherentNerveEdge_target e.val).symm.trans e.property.2
  have hF₀ : F.obj zero = a := by
    have h := congrArg (fun k ↦ k.obj (show TransportEnrichment L T from zero)) hF
    exact h.trans h₀
  have hF₁ : F.obj one = b := by
    have h := congrArg (fun k ↦ k.obj (show TransportEnrichment L T from one)) hF
    exact h.trans h₁
  refine largeEdge_eq_ordinary f hF₀ hF₁ _ ?_
  rw [Equiv.apply_symm_apply]
  apply fullyFaithfulSSetULift.map_injective
  apply (cancel_epi (Functor.LaxMonoidal.ε L)).1
  have ht : Functor.LaxMonoidal.ε L ≫ L.map coherentIntervalPathIso.{u}.hom ≫
      transportedHomMap i (a := zero) (b := one) (x := coherentIntervalSource.{u + 1})
        (y := coherentIntervalTarget.{u + 1}) rfl rfl = coherentIntervalPathIso.{u + 1}.hom := by
    apply (cancel_mono coherentIntervalPathIso.{u + 1}.inv).1
    exact toUnit_unique _ _
  have hG : coherentIntervalPathIso.hom ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap G h₀ h₁ =
      Functor.LaxMonoidal.ε L ≫ L.map p := by
    apply (SSet.unitHomEquiv _).injective
    erw [← coherentNerveEdgeEquiv_apply]
    exact Equiv.apply_symm_apply _ _
  let G' : EnrichedFunctor SSet.{u + 1}
      (SimplicialThickening (ULift.{u + 1} (Fin 2))) (TransportEnrichment L D) := G
  have hcomp := transportedHomMap_comp (F := i) (G := G') (H := enrichedFunctorTransport L F)
    hF.symm (a := zero) (b := one) rfl rfl h₀ h₁ hF₀ hF₁
  change Functor.LaxMonoidal.ε L ≫ L.map (coherentIntervalPathIso.hom ≫ transportedHomMap F hF₀ hF₁) = _
  rw [Functor.map_comp]
  erw [← transportedHomMap_lift F hF₀ hF₁, ← hcomp]
  simp only [← Category.assoc, ht]
  exact hG

end
end HigherToposTheory.presheaves
