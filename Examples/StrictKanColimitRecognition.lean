module

import HigherToposTheory.Chapter4.StrictKanColimitRecognition
import HigherToposTheory.Chapter4.StrictKanLimitRecognition
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter5.FilteredContractible

/-!
# Mapping-space tests for the empty diagram of Kan complexes

The cocones and cones here are under and over the empty diagram of Kan complexes. Each is tested
through the general recognition theorem
(`isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit_of_recognition`) and
through the mapping-space test of HTT Remark A.3.3.13
(`isHomotopyColimit_iff_forall_contravariantHom`).

* The empty Kan complex is a homotopy colimit of the empty diagram. Its mapping
  complexes into every Kan complex form a homotopy limit cone, and its cocone is a
  colimit diagram in `spaces`.
* The point is not a homotopy colimit of the empty diagram. Some Kan complex fails the
  mapping-space test, and the cocone of the point is not a colimit diagram in `spaces`.

The cones are tested through
`isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition` and
`isHomotopyLimit_iff_forall_covariantHom`.

* The point is a homotopy limit of the empty diagram. Its mapping complexes out of every
  Kan complex form a homotopy limit cone, and its cone is a limit diagram in `spaces`.
* The empty Kan complex is not a homotopy limit of the empty diagram, and its cone is not
  a limit diagram in `spaces`.
-/

open CategoryTheory Limits HomotopicalAlgebra SSet HigherToposTheory
open scoped Simplicial

namespace StrictKanColimitRecognitionExamples

noncomputable section

attribute [local instance] kanQuillenModelCategory

/-- The empty simplicial set. -/
private abbrev emptySSet : SSet.{0} := (SimplicialObject.const (Type 0)).obj PEmpty

private theorem empty_kan (a : Discrete.{0} PEmpty.{1}) :
    ((Functor.empty.{0} SSet.{0}).obj a).KanComplex :=
  PEmpty.elim a.as

/-- The cocone under the empty diagram with vertex `X`. -/
private abbrev emptyCocone (X : SSet.{0}) : Cocone (Functor.empty.{0} SSet.{0}) := asEmptyCocone X

/-- The cocone under an empty diagram with vertex `Y`. -/
private def toAny (G : Discrete.{0} PEmpty.{1} ⥤ SSet.{0}) (Y : SSet.{0}) : Cocone G where
  pt := Y
  ι := { app := fun j ↦ PEmpty.elim j.as, naturality := fun j ↦ PEmpty.elim j.as }

/-- The unique map out of the empty simplicial set. -/
private def fromEmpty (Y : SSet.{0}) : emptySSet ⟶ Y where
  app _ := ↾fun x ↦ PEmpty.elim x
  naturality _ _ _ := by
    ext x
    exact PEmpty.elim x

/-- The comparison of the empty cocone at the empty Kan complex is an isomorphism. -/
private theorem isIso_comparison_empty (R : ProjectiveCofibrantReplacement (Functor.empty.{0} SSet.{0})) :
    IsIso (R.comparison (emptyCocone emptySSet)) := by
  refine ⟨⟨fromEmpty _, colimit.hom_ext fun j ↦ PEmpty.elim j.as, ?_⟩⟩
  ext d x
  exact PEmpty.elim x

private theorem empty_isHomotopyColimit : IsHomotopyColimit (emptyCocone emptySSet) := by
  obtain ⟨R⟩ := (show Nonempty (ProjectiveCofibrantReplacement (Functor.empty.{0} SSet.{0})) from
    ⟨RelativeNerve.cofibrantReplacement _ empty_kan⟩)
  have := isIso_comparison_empty R
  exact ⟨R, inferInstance⟩

/-- The empty Kan complex passes the mapping-space test of Remark A.3.3.13 for the empty
diagram, and its cocone is a colimit diagram in `spaces`. -/
example : (∀ (W : SSet.{0}) [W.KanComplex],
      IsHomotopyLimit (((eHomFunctor SSet.{0} SSet.{0}).flip.obj W).mapCone
        (emptyCocone emptySSet).op)) ∧
    IsColimitDiagram (strictKanCoconeNerve (emptyCocone emptySSet) empty_kan
      (inferInstanceAs emptySSet.KanComplex)) :=
  ⟨(isHomotopyColimit_iff_forall_contravariantHom _).1 empty_isHomotopyColimit,
    (isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit_of_recognition _ _ _).2
      empty_isHomotopyColimit⟩

private theorem point_kan : (Δ[0] : SSet.{0}).KanComplex :=
  LeanFormalizations.Quasicategories.kanComplex_standardPoint

private theorem point_not_isHomotopyColimit : ¬ IsHomotopyColimit (emptyCocone Δ[0]) := by
  let R := RelativeNerve.cofibrantReplacement (Functor.empty.{0} SSet.{0}) empty_kan
  rw [isHomotopyColimit_kanQuillen_iff _ R (colimit.isColimit R.diagram)]
  intro h
  have hc : IsWeaklyContractible (colimit R.diagram) := by
    have he : stdSimplex.isTerminalObj₀.from (colimit R.diagram) =
        colimit.desc R.diagram ((Cocone.precompose R.hom).obj (emptyCocone Δ[0])) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    unfold IsWeaklyContractible
    rw [he]
    exact h
  obtain ⟨v⟩ := hc.nonempty
  exact PEmpty.elim ((colimit.desc R.diagram (toAny R.diagram emptySSet)).app _ v)

/-- The point fails the mapping-space test of Remark A.3.3.13 at some Kan complex, and
its cocone under the empty diagram is not a colimit diagram in `spaces`. -/
example : (∃ (W : SSet.{0}) (_ : W.KanComplex),
      ¬ IsHomotopyLimit (((eHomFunctor SSet.{0} SSet.{0}).flip.obj W).mapCone
        (emptyCocone Δ[0]).op)) ∧
    ¬ IsColimitDiagram (strictKanCoconeNerve (emptyCocone Δ[0]) empty_kan point_kan) := by
  refine ⟨?_, fun h ↦ point_not_isHomotopyColimit
    ((isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit_of_recognition _ _ _).1 h)⟩
  by_contra hW
  exact point_not_isHomotopyColimit
    ((isHomotopyColimit_iff_forall_contravariantHom _).2 fun W hK ↦
      not_not.1 fun hn ↦ hW ⟨W, hK, hn⟩)

/-! ### Cones over the empty diagram -/

/-- The cone over the empty diagram with vertex `X`. -/
private abbrev emptyCone (X : SSet.{0}) : Cone (Functor.empty.{0} SSet.{0}) := asEmptyCone X

/-- The cone over an empty diagram with vertex the point. -/
private def pointCone (G : Discrete.{0} PEmpty.{1} ⥤ SSet.{0}) : Cone G where
  pt := Δ[0]
  π := { app := fun j ↦ PEmpty.elim j.as, naturality := fun j ↦ PEmpty.elim j.as }

private def pointConeIsLimit (G : Discrete.{0} PEmpty.{1} ⥤ SSet.{0}) : IsLimit (pointCone G) where
  lift s := stdSimplex.isTerminalObj₀.from s.pt
  fac _ j := PEmpty.elim j.as
  uniq _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A cone over the empty diagram is a homotopy limit exactly when its vertex is weakly
contractible. -/
private theorem emptyCone_isHomotopyLimit_iff (X : SSet.{0}) :
    IsHomotopyLimit (emptyCone X) ↔ IsWeaklyContractible X := by
  obtain ⟨R⟩ := exists_injectiveFibrantReplacement_sSet (Functor.empty.{0} SSet.{0})
  rw [isHomotopyLimit_kanQuillen_iff _ R (pointConeIsLimit R.diagram)]
  unfold IsWeaklyContractible
  rw [stdSimplex.isTerminalObj₀.hom_ext ((pointConeIsLimit R.diagram).lift _)
    (stdSimplex.isTerminalObj₀.from X)]
  exact Iff.rfl

private theorem point_isHomotopyLimit : IsHomotopyLimit (emptyCone Δ[0]) :=
  (emptyCone_isHomotopyLimit_iff _).2 (isWeaklyContractible_stdSimplex ⦋0⦌)

/-- The point passes the mapping-space test of Remark A.3.3.13 for limits of the empty
diagram, and its cone is a limit diagram in `spaces`. -/
example : (∀ (W : SSet.{0}) [W.KanComplex],
      IsHomotopyLimit ((enrichedHomFunctor SSet.{0} SSet.{0} W).mapCone (emptyCone Δ[0]))) ∧
    IsLimitDiagram (strictKanConeNerve (emptyCone Δ[0]) empty_kan point_kan) :=
  ⟨(isHomotopyLimit_iff_forall_covariantHom _ empty_kan point_kan).1 point_isHomotopyLimit,
    (isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition _ _ _).2
      point_isHomotopyLimit⟩

/-- The empty Kan complex is not a homotopy limit of the empty diagram, and its cone is not
a limit diagram in `spaces`. -/
example : ¬ IsLimitDiagram (strictKanConeNerve (emptyCone emptySSet) empty_kan
      (inferInstanceAs emptySSet.KanComplex)) := by
  rw [isLimitDiagram_strictKanConeNerve_iff_isHomotopyLimit_of_recognition,
    emptyCone_isHomotopyLimit_iff]
  intro h
  obtain ⟨v⟩ := h.nonempty
  exact PEmpty.elim v

end

end StrictKanColimitRecognitionExamples
