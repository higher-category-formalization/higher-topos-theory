module

public import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.Cofinality
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Small Kan models of spaces of sections

For a small diagram of spaces, families of sections of the pointed-spaces
pullback have fixed base maps. They inject into maps between degreewise
small simplicial sets, so the actual section space has a model in the
universe of the Kan complexes being classified. Left fibrancy makes this
model Kan. This supplies the section-space input to
[HTT Corollary 3.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem small_simplicialHom (A B : SSet.{u + 1}) [FunctorToTypes.Small.{u} A]
    [FunctorToTypes.Small.{u} B] : Small.{u} (A ⟶ B) :=
  Small.mk' ((Iso.homCongr (simplicialShrinkLiftIso A) (simplicialShrinkLiftIso B)).symm.trans
    fullyFaithfulSSetULift.homEquiv.symm)

private theorem small_tensor_stdSimplex (K : SSet.{u + 1}) [hK : FunctorToTypes.Small.{u} K] (n : ℕ) :
    FunctorToTypes.Small.{u} (K ⊗ (Δ[n] : SSet.{u + 1})) := by
  intro d
  let : Small.{u} (K.obj d) := hK d
  let e := (uliftStdIso.{u, u + 1} ⦋n⦌).app d
  let : Small.{u} ((Δ[n] : SSet.{u + 1}).obj d) := Small.mk' (e.symm.toEquiv.trans Equiv.ulift)
  change Small.{u} (K.obj d × (Δ[n] : SSet.{u + 1}).obj d)
  infer_instance

/-- The actual section space for the pointed-spaces classifier over a
degreewise small diagram has small degrees. -/
theorem small_pointedSectionSpace {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : K ⟶ spaces.{u}) :
    FunctorToTypes.Small.{u} (sectionSpace pointedSpacesProjection b) := by
  intro d
  let p := pointedSpacesProjection.{u}
  let U := pullback b p
  let T := (Δ[d.unop.len] : SSet.{u + 1})
  let : FunctorToTypes.Small.{u} U := fun d' ↦ small_pointedSpacesPullback_degree b d'
  let : FunctorToTypes.Small.{u} (K ⊗ T) := small_tensor_stdSimplex K d.unop.len
  let : Small.{u} (K ⊗ T ⟶ U) := small_simplicialHom _ _
  let unprobe : (sectionSpace p b).obj d ≃ (T ⟶ sectionSpace p b) := SSet.yonedaEquiv.symm
  let e := sectionSpaceHomEquiv p b T
  let encode (x : (sectionSpace p b).obj d) : K ⊗ T ⟶ U :=
    pullback.lift (fst K T) (e (unprobe x)).val (e (unprobe x)).property.symm
  apply small_of_injective (f := encode)
  intro x y h
  apply unprobe.injective
  apply e.injective
  apply Subtype.ext
  have he := congrArg (· ≫ pullback.snd b p) h
  simpa only [encode, pullback.lift_snd] using he

/-- A small Kan complex representing the actual section space over a small
diagram of spaces. -/
def pointedSectionKan {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (b : K ⟶ spaces.{u}) :
    KanCat.{u} := by
  let X := sectionSpace pointedSpacesProjection b
  let : FunctorToTypes.Small.{u} X := small_pointedSectionSpace b
  let : X.KanComplex := kanComplex_sectionSpace_left leftFibrations_pointedSpacesProjection b
  refine ⟨FunctorToTypes.shrink.{u} X, (kanComplex_ulift_iff _).1 ?_⟩
  exact LeanFormalizations.Quasicategories.kanComplex_of_iso (simplicialShrinkLiftIso X).hom

/-- The universe lift of the small Kan model is the actual space of
sections of the pointed-spaces projection over the diagram. -/
def pointedSectionKanIso {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (b : K ⟶ spaces.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (pointedSectionKan b).obj ≅
      sectionSpace pointedSpacesProjection b := by
  let : FunctorToTypes.Small.{u} (sectionSpace pointedSpacesProjection b) := small_pointedSectionSpace b
  exact simplicialShrinkLiftIso _

/-- The small Kan model represents actual families of sections over every
parameter simplicial set in the universe of the diagram. -/
def pointedSectionKanHomEquiv {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : K ⟶ spaces.{u}) (T : SSet.{u + 1}) :
    (T ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (pointedSectionKan b).obj) ≃
      { f : K ⊗ T ⟶ simplicialUndercategory onePointSpaceVertex //
        f ≫ pointedSpacesProjection = fst K T ≫ b } :=
  (Iso.homCongr (Iso.refl T) (pointedSectionKanIso b)).trans
    (sectionSpaceHomEquiv pointedSpacesProjection b T)

/-- The family represented by the small model restricts along the actual
map on parameters. -/
theorem pointedSectionKanHomEquiv_parameter {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : K ⟶ spaces.{u}) {T V : SSet.{u + 1}} (a : T ⟶ V)
    (f : V ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (pointedSectionKan b).obj) :
    (pointedSectionKanHomEquiv b T (a ≫ f)).val =
      K ◁ a ≫ (pointedSectionKanHomEquiv b V f).val := by
  change (sectionSpaceHomEquiv _ b T (𝟙 T ≫ (a ≫ f) ≫ (pointedSectionKanIso b).hom)).val = _
  rw [Category.id_comp, Category.assoc, sectionSpaceHomEquiv_comp_parameter]
  simp [pointedSectionKanHomEquiv, Iso.homCongr]

end

end HigherToposTheory
