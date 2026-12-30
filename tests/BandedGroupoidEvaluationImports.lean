module

import HigherToposTheory.Chapter7.BandedGroupoidEvaluation

/-! Narrow-import check for `HigherToposTheory.Chapter7.BandedGroupoidEvaluation`.

Checks that `module` consumers see the exposed bodies of `eval`, `lift`, `evalAll`, `encode`,
`decode`, `evalEquiv`, `allDegreesEquiv`, and `unrestrictedFiberEquiv`, and resolves every public
declaration name. -/

open CategoryTheory HigherToposTheory.BandedGroupoidEvaluation

universe u v w

namespace BandedGroupoidEvaluationImportTests

variable {A : Type u} [CommGroup A] {G : Type w} [Groupoid.{v} G] (b : Band A G)

example (θ : A →* A) (F : (hasDegree b θ).FullSubcategory) :
    (eval b θ).obj F = F.obj.obj (SingleObj.star A) :=
  rfl

example (θ : A →* A) (y : G) :
    (lift b θ).obj y = ⟨sectionAt b θ y, degree_section b θ y⟩ :=
  rfl

example (θ : A →* A) : (evalEquiv b θ).functor = eval b θ := rfl

example (θ : A →* A) : (evalEquiv b θ).inverse = lift b θ := rfl

example : (evalIdEquiv b).functor = evalId b := rfl

example : (evalIdEquiv b).inverse = liftId b := rfl

example : (allDegreesEquiv b).functor = encode b := rfl

example : (allDegreesEquiv b).inverse = decode b := rfl

example (F : SingleObj A ⥤ G) :
    (encode b).obj F = (Discrete.mk (degree b F), F.obj (SingleObj.star A)) :=
  rfl

example (y : G) : (unrestrictedFiberEquiv b y).functor = unrestrictedFiberDegree b y := rfl

example (y : G) : (unrestrictedFiberEquiv b y).inverse = unrestrictedFiberSection b y := rfl

end BandedGroupoidEvaluationImportTests

/-! Resolve all public declaration names explicitly. -/
example : List Lean.Name := [
  ``HigherToposTheory.BandedGroupoidEvaluation.Band,
  ``HigherToposTheory.BandedGroupoidEvaluation.degree,
  ``HigherToposTheory.BandedGroupoidEvaluation.map_eq_band,
  ``HigherToposTheory.BandedGroupoidEvaluation.degree_eq,
  ``HigherToposTheory.BandedGroupoidEvaluation.hasDegree,
  ``HigherToposTheory.BandedGroupoidEvaluation.hasIdentityBand,
  ``HigherToposTheory.BandedGroupoidEvaluation.sectionAt,
  ``HigherToposTheory.BandedGroupoidEvaluation.degree_section,
  ``HigherToposTheory.BandedGroupoidEvaluation.evalAll,
  ``HigherToposTheory.BandedGroupoidEvaluation.eval,
  ``HigherToposTheory.BandedGroupoidEvaluation.evalId,
  ``HigherToposTheory.BandedGroupoidEvaluation.lift,
  ``HigherToposTheory.BandedGroupoidEvaluation.liftId,
  ``HigherToposTheory.BandedGroupoidEvaluation.iota_comp_evalAll,
  ``HigherToposTheory.BandedGroupoidEvaluation.evalFF,
  ``HigherToposTheory.BandedGroupoidEvaluation.evalEquiv,
  ``HigherToposTheory.BandedGroupoidEvaluation.evalIdEquiv,
  ``HigherToposTheory.BandedGroupoidEvaluation.recover,
  ``HigherToposTheory.BandedGroupoidEvaluation.eval_lift,
  ``HigherToposTheory.BandedGroupoidEvaluation.lift_eval,
  ``HigherToposTheory.BandedGroupoidEvaluation.evalId_liftId,
  ``HigherToposTheory.BandedGroupoidEvaluation.liftId_evalId,
  ``HigherToposTheory.BandedGroupoidEvaluation.nerveIso,
  ``HigherToposTheory.BandedGroupoidEvaluation.nerveIsoId,
  ``HigherToposTheory.BandedGroupoidEvaluation.encode,
  ``HigherToposTheory.BandedGroupoidEvaluation.decode,
  ``HigherToposTheory.BandedGroupoidEvaluation.encodeFF,
  ``HigherToposTheory.BandedGroupoidEvaluation.allDegreesEquiv,
  ``HigherToposTheory.BandedGroupoidEvaluation.encode_comp_snd,
  ``HigherToposTheory.BandedGroupoidEvaluation.basedPoint,
  ``HigherToposTheory.BandedGroupoidEvaluation.basedPointId,
  ``HigherToposTheory.BandedGroupoidEvaluation.basedTerminal,
  ``HigherToposTheory.BandedGroupoidEvaluation.basedTerminalId,
  ``HigherToposTheory.BandedGroupoidEvaluation.unrestrictedFiberDegree,
  ``HigherToposTheory.BandedGroupoidEvaluation.unrestrictedFiberSection,
  ``HigherToposTheory.BandedGroupoidEvaluation.unrestrictedFiberDegreeFF,
  ``HigherToposTheory.BandedGroupoidEvaluation.unrestrictedFiberEquiv]
