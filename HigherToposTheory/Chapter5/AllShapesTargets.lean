module

public import HigherToposTheory.Chapter5.AllShapesMappingSpaces
public import HigherToposTheory.Chapter5.UnboundedCocompletionObstruction
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
public import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
The targets for the fixed-universe, all-shapes instance of [HTT Corollary 5.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=434). The Freyd theorem for homotopy-category hom-sets supplies the input to the self-indexed colimit argument.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.AllShapes

/-- Same-universe cocompleteness makes every Book right mapping space empty
or contractible. The shape chosen below is small in the original universe. -/
theorem rightMappingSpace_negOne_of_admitsAllColimits {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsColimitsIndexedBy (⊤ : ObjectProperty SSet.{u}) D) (x y : D _⦋0⦌) :
    IsHomotopyTruncated (-1) (rightMappingSpace x y) := by
  let M := LeanFormalizations.Quasicategories.cylinderMappingFiber x y
  obtain ⟨q, hq, hc⟩ := hD (show (⊤ : ObjectProperty SSet.{u}) M from trivial) (SSet.const x)
  exact rightMappingSpace_negOne_of_selfIndexedColimit x y q hq hc
    (UnboundedCocompletionObstruction.subsingleton_hom_of_admitsAllColimits hD _ _)

/-- The objects of the all-shapes target are precisely the quasicategories
categorically equivalent to nerves of complete lattices in the same universe. -/
theorem admitsAllColimits_iff_completeLatticeNerve {D : SSet.{u}} [D.Quasicategory] :
    AdmitsColimitsIndexedBy (⊤ : ObjectProperty SSet.{u}) D ↔
      ∃ (P : Type u) (_ : CompleteLattice P) (f : nerve P ⟶ D), categoricalEquivalences f := by
  constructor
  · intro hD
    have hTr : ∀ x y : D _⦋0⦌, IsHomotopyTruncated ((0 : ℤ) - 1) (rightMappingSpace x y) :=
      rightMappingSpace_negOne_of_admitsAllColimits hD
    obtain ⟨A, i, hA, hi⟩ := ((tfae_categoricalEquivalence_isNCategory (C := D) (n := 0)
      (by decide)).out 3 2).1 hTr
    obtain ⟨P, instP, ⟨e⟩⟩ := hA.exists_iso_nerve_partialOrder
    let f := e.inv ≫ i
    have hf : categoricalEquivalences f :=
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.inv)
        hi.categoricalEquivalences
    obtain ⟨g, hfg, hgf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
    have hg := (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
    have hP := AdmitsColimitsIndexedBy.of_categoricalEquivalences hg hD
    have hsup : ∀ s : Set P, ∃ a, IsLUB s a :=
      hasSmallColimits_nerve_iff.1 (fun _ p ↦ hP trivial p)
    let _ : SupSet P := ⟨fun s ↦ (hsup s).choose⟩
    let l := completeLatticeOfSup P fun s ↦ (hsup s).choose_spec
    exact ⟨P, l, f, hf⟩
  · rintro ⟨P, _, f, hf⟩
    have hP := (hasSmallColimits_nerve_iff (U := P)).2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)
    exact AdmitsColimitsIndexedBy.of_categoricalEquivalences hf (fun _ _ d ↦ hP _ d)

end HigherToposTheory.AllShapes
