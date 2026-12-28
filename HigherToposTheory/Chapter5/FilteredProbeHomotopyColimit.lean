module

public import HigherToposTheory.Chapter5.FilteredRelativeClasses
public import HigherToposTheory.Chapter5.KanHomotopyColimitComparison
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting

/-! Link to the projective Kan–Quillen homotopy colimit of the original ordinary diagram. -/

public section

open CategoryTheory Limits SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.FilteredRelativeProbes

noncomputable section

variable {J : Type u} [SmallCategory J] {F : J ⥤ SSet.{u}}

/-- Extend the actual cone by the formal terminal vertex, with the original legs. -/
@[expose] def coneExtension (c : Cocone F) : WithTerminal J ⥤ SSet.{u} :=
  WithTerminal.lift F c.ι.app (fun _ _ f ↦ c.w f)

theorem coneExtension_leg (c : Cocone F) (j : J) :
    (coneExtension c).map (WithTerminal.homFrom j) = c.ι.app j := rfl

variable [IsFiltered J]

/-- The original ordinary colimit cocone computes the projective homotopy colimit. -/
theorem isProjectiveKanHomotopyColimit_coneExtension {c : Cocone F} (hc : IsColimit c) :
    IsProjectiveKanHomotopyColimit (coneExtension c) := by
  apply (isProjectiveKanHomotopyColimit_iff _).2
  let D := WithTerminal.incl ⋙ coneExtension c
  let hc' : IsColimit (withTerminalCocone (coneExtension c)) := hc
  let e := (colimit.isColimit D).coconePointUniqueUpToIso hc'
  have he : withTerminalComparison (coneExtension c) = e.hom := by
    apply colimit.hom_ext
    intro k
    rw [ι_withTerminalComparison]
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit D) hc' k).symm
  rw [he]
  exact simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map e.hom
    (Iso.isIso_hom (toKanHomotopyCategory.mapIso e))

/-- The original cocone itself satisfies the Book's ordinary Kan–Quillen homotopy-colimit test. -/
theorem isHomotopyColimit_of_isColimit {c : Cocone F} (hc : IsColimit c) :
    letI := kanQuillenModelCategory.{u}
    IsHomotopyColimit c :=
  (isProjectiveKanHomotopyColimit_iff_isHomotopyColimit (coneExtension c)).1
    (isProjectiveKanHomotopyColimit_coneExtension hc)

/-- The original cone point is Kan when the original stages are Kan. -/
theorem kanComplex_apex {c : Cocone F} (hc : IsColimit c) (hKan : ∀ j, (F.obj j).KanComplex) :
    c.pt.KanComplex := by
  let : IsConnected J := IsFiltered.isConnected J
  let p : F ⟶ (Functor.const J).obj (⊤_ SSet.{u}) :=
    { app := fun _ ↦ terminal.from _
      naturality := fun _ _ _ ↦ terminal.hom_ext _ _ }
  have h : Fibration (terminal.from c.pt) :=
    fibration_of_isColimit_of_filtered p hc (isColimitConstCocone J _)
      (terminal.from _) (fun _ ↦ terminal.hom_ext _ _) fun j ↦ by
        let := hKan j
        exact inferInstanceAs (Fibration (terminal.from (F.obj j)))
  exact (isFibrant_iff _).2 h

/-- The same projective homotopy-colimit comparison applies to the actual diagram
of finite restriction fibers over the chosen stage. -/
theorem isProjectiveKanHomotopyColimit_restrictionFiber {c : Cocone F} (hc : IsColimit c)
    {K L : SSet.{u}} [K.Finite] [L.Finite] (i : K ⟶ L) {j : J} (b : K ⟶ F.obj j) :
    IsProjectiveKanHomotopyColimit (coneExtension (cocone i b c)) :=
  isProjectiveKanHomotopyColimit_coneExtension (isColimit i b hc)

end
end HigherToposTheory.FilteredRelativeProbes
