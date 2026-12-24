module

public import HigherToposTheory.Chapter2.JoyalBergnerComparison
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

public section

open CategoryTheory Limits SSet MorphismProperty

universe u

namespace HigherToposTheory.JoyalBergner

noncomputable section

private structure TerminalHomEnrichment (X : Type u) where
  val : X

private instance (X : Type u) : EnrichedCategory SSet.{u} (TerminalHomEnrichment X) where
  Hom _ _ := ⊤_ SSet.{u}
  id _ := terminal.from _
  comp _ _ _ := terminal.from _
  id_comp _ _ := terminalIsTerminal.hom_ext _ _
  comp_id _ _ := terminalIsTerminal.hom_ext _ _
  assoc _ _ _ _ := terminalIsTerminal.hom_ext _ _

private abbrev terminalHomCat (X : Type u) : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (TerminalHomEnrichment X)

private def toTerminalHomCat {A : SmallSimplicialCategory.{u}} {X : Type u} (f : A → X) :
    A ⟶ terminalHomCat X where
  obj x := ⟨f x⟩
  map _ _ := terminal.from _
  map_id _ := terminalIsTerminal.hom_ext _ _
  map_comp _ _ _ := terminalIsTerminal.hom_ext _ _

private theorem toTerminalHomCat_hom_ext {A : SmallSimplicialCategory.{u}} {X : Type u}
    {f g : A ⟶ terminalHomCat X} (h : ∀ a, f.obj a = g.obj a) : f = g := by
  refine EnrichedFunctor.ext _ h (fun x y ↦ ?_)
  exact terminalIsTerminal.hom_ext _ _

private abbrev forgetTerminalHomBool : terminalHomCat (ULift.{u} Bool) ⟶ terminalHomCat PUnit.{u + 1} :=
  toTerminalHomCat (fun _ ↦ PUnit.unit)

private theorem forgetTerminalHomBool_rlp : bergnerGenerators.rlp forgetTerminalHomBool.{u} := by
  apply (bergnerGenerators_rlp_iff _).2
  refine ⟨fun ⟨⟨⟩⟩ ↦ ⟨⟨⟨true⟩⟩, rfl⟩, fun x y ↦ ?_⟩
  change (monomorphisms SSet.{u}).rlp (terminal.from (⊤_ SSet.{u}))
  have h : terminal.from (⊤_ SSet.{u}) = 𝟙 _ := terminalIsTerminal.hom_ext _ _
  rw [h]
  exact (monomorphisms SSet.{u}).rlp.of_isIso _

/-- Each Bergner cellular cofibration is injective on the actual labels.
The two-object terminal-Hom category detects equality of old labels. -/
theorem weakSaturation_bergnerGenerators_injective_obj {A B : SmallSimplicialCategory.{u}}
    (i : A ⟶ B) (hi : weakSaturation.{u} bergnerGenerators i) :
    Function.Injective i.obj := by
  classical
  intro x y h
  by_contra hxy
  let f : A ⟶ terminalHomCat (ULift.{u} Bool) :=
    toTerminalHomCat (fun z ↦ ⟨if z = x then true else false⟩)
  let g : B ⟶ terminalHomCat PUnit.{u + 1} := toTerminalHomCat (fun _ ↦ PUnit.unit)
  have s : CommSq f i forgetTerminalHomBool g :=
    ⟨toTerminalHomCat_hom_ext (fun _ ↦ rfl)⟩
  have hl : HasLiftingProperty i forgetTerminalHomBool :=
    weakSaturation_le_llp_rlp _ i hi _ forgetTerminalHomBool_rlp
  obtain ⟨a⟩ := (hl.sq_hasLift s).exists_lift
  have h₁ : a.l.obj (i.obj x) = f.obj x :=
    congrArg (fun k : A ⟶ terminalHomCat (ULift.{u} Bool) ↦ k.obj x) a.fac_left
  have h₂ : a.l.obj (i.obj y) = f.obj y :=
    congrArg (fun k : A ⟶ terminalHomCat (ULift.{u} Bool) ↦ k.obj y) a.fac_left
  have hz := congrArg (fun z : TerminalHomEnrichment (ULift.{u} Bool) ↦ z.val.down)
    (h₁.symm.trans ((congrArg a.l.obj h).trans h₂))
  change (if x = x then true else false) = (if y = x then true else false) at hz
  have hyx : y ≠ x := fun t ↦ hxy t.symm
  simp [hyx] at hz

end
end HigherToposTheory.JoyalBergner
