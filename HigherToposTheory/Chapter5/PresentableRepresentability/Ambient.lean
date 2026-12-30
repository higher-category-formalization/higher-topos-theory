module

public import HigherToposTheory.Chapter5.PresentableRepresentability
public import HigherToposTheory.Chapter5.PresentableRepresentability.AmbientCones
import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientCones
import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientPresentation
import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientYoneda
import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientValueFaithfulness
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.LeftFibrationUniqueness

/-!
# Representability in an independently chosen ambient universe

HTT Proposition 5.5.2.2 with small spaces and the small index bound in
universe `u`, and the given category in universe `max (u+1) w`.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev A := SSet.uliftFunctor.{w,u+1}

set_option linter.checkUnivs false in
private abbrev Q := SSet.uliftFunctor.{(max (u+1) w)+1,max (u+1) w}

private abbrev V := SSet.uliftFunctor.{(max (u+1) w)+1,u+2}

/-- The small-space values are carried to the common classifier for the
original ambient category's mapping spaces. -/
def ambientSmallSpacesInclusion :
    (SSet.uliftFunctor.{(max (u+1) w)+1,max (u+1) w}).obj
      ((SSet.uliftFunctor.{w,u+1}).obj spaces.{u}) ⟶ spaces.{max (u+1) w} :=
  (classifierDomainIso.{u+1,w} spaces.{u}).hom ≫
    V.{u,w}.map spacesValueUniverseLift.{u} ≫ ambientSpacesValueLift.{u+1,w}

/-- The witness is an actual vertex of the given category, with a coherent
equivalence to its printed mapping-space classifier. -/
@[expose] def IsRepresentedInAmbient {C : SSet.{max (u+1) w}}
    (f : C.op ⟶ (SSet.uliftFunctor.{w,u+1}).obj spaces.{u}) : Prop :=
  ∃ x : C _⦋0⦌, AreHomotopic
    ((SSet.uliftFunctor.{(max (u+1) w)+1,max (u+1) w}).map f ≫ ambientSmallSpacesInclusion.{u,w})
    (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x : C.op _⦋0⦌))

set_option backward.isDefEq.respectTransparency false in
/-- An actual representer makes the original functor preserve the given
limiting cones at the original smallness bound. -/
theorem IsRepresentedInAmbient.preservesSmallLimits
    {C : SSet.{max (u+1) w}} [C.Quasicategory]
    {f : C.op ⟶ (SSet.uliftFunctor.{w,u+1}).obj spaces.{u}}
    (hf : IsRepresentedInAmbient f) : PreservesSmallLimits.{u,max (u+1) w} f := by
  obtain ⟨x, hx⟩ := hf
  let : C.op.Quasicategory := quasicategory_op
  let : (A.{u,w}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (Q.{u,w}.obj (A.{u,w}.obj spaces.{u})).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (V.{u,w}.obj spaces.{u+1}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let R := (classifierDomainIso.{u+1,w} spaces.{u}).hom
  let T := V.{u,w}.map spacesValueUniverseLift.{u}
  let : ((SSet.uliftFunctor.{u+2,u+1}).obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (V.{u,w}.obj ((SSet.uliftFunctor.{u+2,u+1}).obj spaces.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  intro K _ q hq
  let r := liftLimitCone.{max (u+1) w,(max (u+1) w)+1} q
  have hr := (isLimitDiagram_liftLimitCone_iff q).2 hq
  have hR := isLimitDiagram_comp_printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x) r hr
  have hcomp := (isLimitDiagram_iff_of_areHomotopic (hx.comp_left r)).2 hR
  let q' := ((r ≫ Q.{u,w}.map f) ≫ R) ≫ T
  have hcomp' : IsLimitDiagram (q' ≫ ambientSpacesValueLift.{u+1,w}) := by
    simpa only [q', ambientSmallSpacesInclusion, Category.assoc] using hcomp
  have h₀ := isLimitDiagram_of_fullyFaithful fullyFaithful_ambientSpacesValueLift q' hcomp'
  have h₁ := isLimitDiagram_of_fullyFaithful fullyFaithful_lift_spacesValueUniverseLift
    ((r ≫ Q.{u,w}.map f) ≫ R) h₀
  have h₂ := (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso R) (r ≫ Q.{u,w}.map f)).1 h₁
  apply (isLimitDiagram_liftLimitCone_iff.{max (u+1) w,(max (u+1) w)+1} (q ≫ f)).1
  simpa only [r, liftLimitCone, Functor.map_comp, Category.assoc] using h₂

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- HTT Proposition 5.5.2.2 in any ambient universe containing the
small-space classifier. The small value and index universe stays fixed. -/
theorem representable_iff_preservesSmallLimits_inAmbient
    {C : SSet.{max (u+1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u+1) w} C)
    (F : C.op ⟶ (SSet.uliftFunctor.{w,u+1}).obj spaces.{u}) :
    IsRepresentedInAmbient F ↔ PreservesSmallLimits.{u,max (u+1) w} F := by
  refine ⟨IsRepresentedInAmbient.preservesSmallLimits, fun hF ↦ ?_⟩
  obtain ⟨B, hB, e, he, hP⟩ := exists_adjacent_presentable_model hC
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : (A.{u,w}.obj B.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (Q.{u,w}.obj (A.{u,w}.obj B.op)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (Q.{u,w}.obj C.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (A.{u,w}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let e' : A.{u,w}.obj B.op ⟶ C.op := SSet.opFunctor.map e
  have he' : categoricalEquivalences e' := (categoricalEquivalences_op_iff e).2 he
  let ff := fullyFaithfulSSetULift.{u+1,w}
  let G := ff.preimage (e' ≫ F)
  have hG : A.{u,w}.map G = e' ≫ F := ff.map_preimage _
  have hg : PreservesSmallLimits.{u} G :=
    (preservesSmallLimits_lift_iff.{u,u+1,w} G).1 (hG.symm ▸
      (preservesSmallLimits_comp_equivalence_iff he' F).2 hF)
  obtain ⟨a, ha⟩ := (representable_iff_preservesSmallLimits hP G).2 hg
  let x : C _⦋0⦌ := e.app (op ⦋0⦌) (ULift.up a)
  let a' : B.op _⦋0⦌ := SSet.opObjEquiv.symm a
  let t := Q.{u,w}.map e'
  have ht : categoricalEquivalences t := categoricalEquivalences_uliftFunctor_map he'
  let M := Q.{u,w}.map F ≫ ambientSmallSpacesInclusion.{u,w}
  let Y := printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x : C.op _⦋0⦌)
  have hY : AreHomotopic (printedCovariantYonedaRestriction (ULift.up a')) (t ≫ Y) :=
    fullyFaithful_covariantYonedaRestriction e' (categoricalEquivalences.fullyFaithful he') (ULift.up a')
  have hA :
      AreHomotopic (t ≫ M)
        ((classifierDomainIso.{u+1,w} B.op).hom ≫ V.{u,w}.map (printedCovariantYonedaRestriction a') ≫
          ambientSpacesValueLift.{u+1,w}) := by
    have hLift := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_ulift_eq.{u+2,(max (u+1) w)+1}
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ha))
    have h := (hLift.comp_right ambientSpacesValueLift.{u+1,w}).comp_left
      (classifierDomainIso.{u+1,w} B.op).hom
    change AreHomotopic (Q.{u,w}.map e' ≫ Q.{u,w}.map F ≫
      (classifierDomainIso.{u+1,w} spaces.{u}).hom ≫ V.{u,w}.map spacesValueUniverseLift.{u} ≫
        ambientSpacesValueLift.{u+1,w}) _
    rw [← Functor.map_comp_assoc, ← hG, ← Category.assoc (Q.{u,w}.map (A.{u,w}.map G)),
      classifierDomainIso_naturality]
    simpa only [Category.assoc, Functor.map_comp] using h
  have hRead := hA.trans ((printedCovariantYonedaRestriction_ambientValueLift.{u+1,w} a').symm.trans hY)
  obtain ⟨s, _, hst⟩ := (categoricalEquivalences_iff_exists_inverse t).1 ht
  have hh := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hst
  have hm : AreHomotopic ((s ≫ t) ≫ M) M := by simpa using hh.comp_right M
  have hy : AreHomotopic ((s ≫ t) ≫ Y) Y := by simpa using hh.comp_right Y
  refine ⟨x, hm.symm.trans ?_⟩
  exact (by simpa only [Category.assoc] using hRead.comp_left s : AreHomotopic ((s ≫ t) ≫ M) ((s ≫ t) ≫ Y)).trans hy

end
end HigherToposTheory.PresentableRepresentability
