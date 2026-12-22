module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.ColimitsHomotopyPullbacks

/-!
The diagonal edge in the product of two walking arrows projects to the
nondegenerate walking edge in each factor. A cone built from a colimit of the
walking edge is colimiting by detection. The existence clause separately gives
a cone on this same diagonal, and the forward implication checks both projections.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := I ⨯ I
private abbrev a : P ⟶ I := prod.fst
private abbrev b : P ⟶ I := prod.snd
private abbrev p : I ⟶ ⊤_ SSet.{0} := terminal.from I
private abbrev diagonal : I ⟶ P := prod.lift (𝟙 I) (𝟙 I)

private theorem productSquare : IsPullback a b p p := IsPullback.of_hasBinaryProduct' I I

example :
    (∃ c : simplicialRightCone I ⟶ P, simplicialRightConeDiagram.app I ≫ c = diagonal ∧
      IsColimitDiagram c ∧ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b)) ∧
    ∃ c : simplicialRightCone I ⟶ I, simplicialRightConeDiagram.app I ≫ c = 𝟙 I ∧
      IsColimitDiagram (prod.lift c c : simplicialRightCone I ⟶ P) := by
  have hp : categoricalFibrations p := (quasicategory_iff_categoricalFibrations_terminal_from I).1
    inferInstance
  let : (⊤_ SSet.{0}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let : InnerFibration b := ((quasicategoryIsofibrations_iff b).1
    (categoricalFibrations_le_quasicategoryIsofibrations b
      (categoricalFibrations.of_isPullback productSquare hp))).1
  let : P.Quasicategory := quasicategory_of_innerFibration b
  have h := (IsJoyalHomotopyCartesian.of_isPullback productSquare hp).colimitDiagrams
    (exists_isColimitDiagram_stdSimplex 1) (exists_isColimitDiagram_stdSimplex 1)
    (isColimitDiagram_postcomp_stdSimplex p 1) (isColimitDiagram_postcomp_stdSimplex p 1) diagonal
  constructor
  · obtain ⟨c, hc, hcol⟩ := h.2
    exact ⟨c, hc, hcol, (h.1 c hc).1 hcol⟩
  · obtain ⟨c, hc, hcol⟩ := exists_isColimitDiagram_stdSimplex 1 (𝟙 I)
    change simplicialRightConeDiagram.app I ≫ c = 𝟙 I at hc
    let d : simplicialRightCone I ⟶ P := prod.lift c c
    have ha : d ≫ a = c := prod.lift_fst _ _
    have hb : d ≫ b = c := prod.lift_snd _ _
    have hbase : simplicialRightConeDiagram.app I ≫ d = diagonal := by
      apply prod.hom_ext
      · change (simplicialRightConeDiagram.app I ≫ d) ≫ a = diagonal ≫ a
        rwa [Category.assoc, ha, prod.lift_fst]
      · change (simplicialRightConeDiagram.app I ≫ d) ≫ b = diagonal ≫ b
        rwa [Category.assoc, hb, prod.lift_snd]
    exact ⟨c, hc, (h.1 d hbase).2
      ⟨(congrArg (IsColimitDiagram (K := I)) ha).mpr hcol,
        (congrArg (IsColimitDiagram (K := I)) hb).mpr hcol⟩⟩
