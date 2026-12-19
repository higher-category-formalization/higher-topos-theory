module

import HigherToposTheory.Chapter6.SimplicialObjectFaceSquare

/-!
The faces `{0,1,3}` and `{1,2}` meet at an interior vertex of the
three-simplex. Their wedge contains all four vertices but omits the top
simplex. For the terminal-valued simplicial object, the actual restriction
along this proper wedge is a trivial Kan fibration.
The pullback criterion also applies to this square and to a repeated
face when one part of the partition is a singleton.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.SimplicialObjectRestriction
open scoped Simplicial

namespace GroupoidObjectCriteriaExamples

noncomputable section

private abbrev firstFace : Finset (Fin 4) := {0, 1, 3}
private abbrev secondFace : Finset (Fin 4) := {1, 2}

private abbrev wedge : (Δ[3] : SSet.{0}).Subcomplex := faceWedge firstFace secondFace

private def terminalObject : (simplexCategoryNerve.{0}).op ⟶ ⊤_ SSet.{0} :=
  terminal.from _

private def terminalOvercategory {K : SSet.{0}} (p : K ⟶ ⊤_ SSet.{0}) :
    IsTerminal (simplicialOvercategory p) := by
  refine IsTerminal.ofUniqueHom (fun X ↦ (simplicialOvercategoryHomEquiv p X).symm
    ⟨terminal.from _, terminalIsTerminal.hom_ext _ _⟩) ?_
  intro X f
  apply (simplicialOvercategoryHomEquiv p X).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact terminalIsTerminal.hom_ext _ _

private instance : (⊤_ SSet.{0}).Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.id_mem _⟩

private theorem terminalRestriction {K L : SSet.{0}} (f : K ⟶ L) :
    trivialKanFibrations (restrict terminalObject f) := by
  let : IsIso (restrict terminalObject f) :=
    isIso_of_isTerminal (terminalOvercategory _) (terminalOvercategory _) _
  exact MorphismProperty.of_isIso _ _

example :
    Function.Bijective (wedge.ι.app (op ⦋0⦌)) ∧
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋3⦌) ∉ wedge.obj (op ⦋3⦌) ∧
      trivialKanFibrations (restrict terminalObject wedge.ι) := by
  refine ⟨faceWedge_bijective_vertices firstFace secondFace (by decide), ?_, ?_⟩
  · intro h
    change _ ∈ (SSet.stdSimplex.face firstFace).obj _ ∪
      (SSet.stdSimplex.face secondFace).obj _ at h
    rcases h with h | h
    · have he := (SSet.stdSimplex.mem_face_iff _ _).1 h (2 : Fin 4)
      exact (show (2 : Fin 4) ∉ firstFace by decide) he
    · have he := (SSet.stdSimplex.mem_face_iff _ _).1 h (0 : Fin 4)
      exact (show (0 : Fin 4) ∉ secondFace by decide) he
  · exact terminalRestriction wedge.ι

example : IsLimitDiagram (faceSquareDiagram terminalObject firstFace secondFace 1 (by decide)) := by
  have h := (simplicialObjectRestriction_criteria terminalObject).out 7 8
  exact (h.mp (fun _ S T _ _ _ ↦ terminalRestriction (faceWedge S T).ι))
    3 firstFace secondFace 1 (by decide) (by decide)

example : IsLimitDiagram (faceSquareDiagram terminalObject
    (Finset.univ : Finset (Fin 3)) {1} 1 (by decide)) := by
  apply (categoricalEquivalence_restrict_faceWedge_iff_isLimitDiagram terminalObject
    Finset.univ {1} (1 : Fin 3) (by decide)).1
  exact (categoricalEquivalence_restrict_faceWedge_iff terminalObject _ _).2 (terminalRestriction _)

end

end GroupoidObjectCriteriaExamples
