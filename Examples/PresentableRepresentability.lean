module

import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveValueLift
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import HigherToposTheory.Chapter5.PresentableRepresentability.RepresentabilityAndLimits
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter1.DiscreteSimplicialCategory

open CategoryTheory EnrichedCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PresentableRepresentability
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace PresentableRepresentabilityExamples

noncomputable section

private abbrev B := discreteSimplicialCategory (Cat.of (Fin 2))

private theorem homKan (x y : B) : (x ⟶[SSet.{0}] y).KanComplex :=
  kanComplex_const ((show Fin 2 from x) ⟶ (show Fin 2 from y))

private abbrev U := SSet.uliftFunctor.{1,0}
private abbrev V := SSet.uliftFunctor.{2,1}
private abbrev N := simplicialNerveFunctor.{0}
private abbrev C := U.obj (N.obj B)

private abbrev a : B := (0 : Fin 2)
private abbrev vertex (b : B) : C.op _⦋0⦌ :=
  SSet.opObjEquiv.symm (ULift.up ((coherentNerveVertexEquiv B).symm b))

private abbrev F : C.op ⟶ spaces.{0} :=
  (liftedOpposite (N.obj B)).inv ≫ strictNerveRepresentable a (fun x ↦ homKan x a)

set_option backward.isDefEq.respectTransparency false in
private theorem represented : IsRepresented F := by
  let D := coherentYonedaLift B
  let e := SSet.opFunctor.mapIso (coherentYonedaLiftNerveIso B)
  let hD (x y : D) := (kanComplex_ulift_iff _).2 (homKan x.down y.down)
  let : (N.obj B).Quasicategory := nerve_quasicategory_of_locallyKan B homKan
  let : C.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (simplicialNerveFunctor.obj D).Quasicategory := nerve_quasicategory_of_locallyKan D hD
  let : (simplicialNerveFunctor.obj D).op.Quasicategory := HigherToposTheory.quasicategory_op
  have hx : e.hom.app (op ⦋0⦌) (vertex a) =
      SSet.opObjEquiv.symm ((coherentNerveVertexEquiv D).symm (coherentYonedaLiftObject a)) := by
    apply SSet.opObjEquiv.injective
    apply (coherentNerveVertexEquiv D).injective
    change coherentNerveVertexEquiv D ((coherentYonedaLiftNerveIso B).hom.app (op ⦋0⦌)
      (ULift.up ((coherentNerveVertexEquiv B).symm a))) =
        coherentNerveVertexEquiv D ((coherentNerveVertexEquiv D).symm _)
    rw [coherentYonedaLiftNerveIso_vertex, Equiv.apply_symm_apply]
    exact ((coherentNerveVertexEquiv D).apply_symm_apply (coherentYonedaLiftObject a)).symm
  have h := fullyFaithful_covariantYonedaRestriction e.hom
    (categoricalEquivalences.fullyFaithful (categoricalEquivalences.of_isIso e.hom)) (vertex a)
  rw [hx] at h
  have hn := printedCovariantYonedaRestriction_homotopic_strictNerve D hD (coherentYonedaLiftObject a)
  exact ⟨SSet.opObjEquiv (vertex a),
    (h.trans ((hn.comp_left (V.map e.hom)).trans
      (strictNerveValueLiftCoherence B a (fun y ↦ homKan y a)))).symm⟩

private theorem value_vertex (b : B) :
    spaces.vertexEquiv (F.app (op ⦋0⦌) (vertex b)) =
      (kanLabel (coherentRepresentableDiagram a).presheaf (fun x ↦ homKan x a)).obj (op b) := by
  change spaces.vertexEquiv ((strictNerveRepresentable a (fun x ↦ homKan x a)).app
    (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm ((coherentNerveVertexEquiv B).symm b)))) = _
  change (kanLabel (coherentRepresentableDiagram a).presheaf (fun x ↦ homKan x a)).obj
    (op (((coherentNerveVertexEquiv B).symm b).obj ⟨⟨0⟩⟩)) = _
  rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]

-- The classifier has an empty value at 1 and an inhabited value at 0.
example : F.app (op ⦋0⦌) (vertex (1 : Fin 2)) ≠ F.app (op ⦋0⦌) (vertex a) := by
  intro h
  have hv := congrArg spaces.vertexEquiv h
  have hv' := (value_vertex (1 : Fin 2)).symm.trans (hv.trans (value_vertex a))
  clear hv
  have hn : Nonempty (((kanLabel (coherentRepresentableDiagram a).presheaf
      (fun x ↦ homKan x a)).obj (op a)).obj _⦋0⦌) := ⟨𝟙 (0 : Fin 2)⟩
  rw [← hv'] at hn
  obtain ⟨f⟩ := hn
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (show (1 : Fin 2) ⟶ 0 from f))

-- The represented, nonconstant classifier sends the supplied limit cone to a limit.
example {K : SSet.{1}} [FunctorToTypes.Small.{0} K]
    (q : simplicialLeftCone K ⟶ C.op) (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ F) := by
  let : (N.obj B).Quasicategory := nerve_quasicategory_of_locallyKan B homKan
  let : C.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  exact represented.preservesSmallLimits q hq

end
end PresentableRepresentabilityExamples
