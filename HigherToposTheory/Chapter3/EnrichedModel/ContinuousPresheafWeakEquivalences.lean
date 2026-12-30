module

public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementCoreConstruction
public import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCartesianColimits
public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreFilteredDiagramDescent

/-! # Monoidality of the generated weak equivalences on continuous presheaves -/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel
open HigherToposTheory.PresentableUniverseCartesian
open HigherToposTheory.PresentableUniverseCartesianColimits
open scoped HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances

namespace HigherToposTheory.PresentableUniverseCore

universe w u v

variable {C : Type u} [Category.{w} C] [CartesianMonoidalCategory C] [ModelCategory C]
  (ρ : Cardinal.{w}) [Fact ρ.IsRegular] [IsCardinalLocallyPresentable C ρ]

/-- The actual generated model on the Cartesian continuous-presheaf enlargement has
monoidal weak equivalences if the source does, source weak equivalences are stable under
filtered colimits, and source Cartesian tensoring preserves small colimits. -/
theorem imageModelStructure_weakEquivalences_isMonoidal
    [(weakEquivalences C).IsMonoidal]
    (hOld : (weakEquivalences C).IsStableUnderFilteredColimits.{w, w})
    (hTensor : ∀ X : C, PreservesColimitsOfSize.{w, w} (tensorLeft X))
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty C) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.left κ)
    (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.right κ)
    (hI : (G true).rlp = trivialFibrations C) (hJ : (G false).rlp = fibrations C) :
    let V := (isContinuous.{w, max (w + 1) v} C ρ).FullSubcategory
    letI : IsLocallyPresentable.{w} C := ⟨⟨ρ, inferInstance, inferInstance⟩⟩
    letI := isLocallyPresentable_continuousPresheaves.{w, v} C ρ
    letI := (sharedSmallCore.{w, v} C ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    (weakEquivalences V).IsMonoidal := by
  let V := (isContinuous.{w, max (w + 1) v} C ρ).FullSubcategory
  let F := toContinuousPresheaves.{w, max (w + 1) v} C ρ
  let : IsLocallyPresentable.{w} C := ⟨⟨ρ, inferInstance, inferInstance⟩⟩
  let := isLocallyPresentable_continuousPresheaves.{w, v} C ρ
  let := hasLimitsOfSize_continuousPresheaves.{w, v} C ρ
  let := preservesLimitsOfSize_toContinuousPresheaves.{w, v} C ρ
  let core := sharedSmallCore.{w, v} C ρ
  let := core.imageModelStructure κ hκ G hG hleft hright hI hJ
  let (X : V) := preservesColimitsOfSize_tensorLeft.{w, v} C ρ hTensor X
  let (X : V) := preservesColimitsOfSize_tensorRight.{w, v} C ρ hTensor X
  let W := weakEquivalences V
  have hFiltered : W.IsStableUnderFilteredColimits.{max (w + 1) v, max (w + 1) v} :=
    core.imageModelStructure_weakEquivalences_filtered κ hκ G hG hleft hright hI hJ hOld
  have hImage {A B : C} (f : A ⟶ B) (hf : weakEquivalences C f) : W (F.map f) :=
    (core.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ f).1.2 hf
  have hImageLeft (Z : C) {X Y : V} (f : X ⟶ Y) (hf : W f) : W (F.obj Z ◁ f) := by
    obtain ⟨K, _, _, ⟨p⟩⟩ :=
      core.imageWeakEquivalences_filteredPresentation κ hκ G hG hleft hright hI hJ
        (f := Arrow.mk f) hf
    let L := tensorLeft (F.obj Z)
    have hStage (a : K) : W (L.map (p.diag.obj a).hom) := by
      obtain ⟨g, hg, ⟨e⟩⟩ := p.prop_diag_obj a
      let i := Arrow.isoMk' (F.obj Z ◁ F.map g.hom) (F.map (Z ◁ g.hom))
        (Functor.Monoidal.μIso F Z g.left) (Functor.Monoidal.μIso F Z g.right)
        (Functor.LaxMonoidal.μ_natural_right F Z g.hom).symm
      exact (W.arrow_iso_iff (L.mapArrow.mapIso e)).1
        ((W.arrow_mk_iso_iff i).2 (hImage _ ((weakEquivalences C).whiskerLeft_mem Z _ hg)))
    exact (hFiltered.isStableUnderColimitsOfShape K).condition _ _
      ((Arrow.leftFunc ⋙ L).mapCocone p.cocone) ((Arrow.rightFunc ⋙ L).mapCocone p.cocone)
      (isColimitOfPreserves (Arrow.leftFunc ⋙ L) p.isColimit)
      (isColimitOfPreserves (Arrow.rightFunc ⋙ L) p.isColimit)
      (Functor.whiskerLeft p.diag (Functor.whiskerRight Arrow.leftToRight L))
      hStage _ (fun a ↦ by
        change L.map (p.ι.app a).left ≫ L.map f =
          L.map (p.diag.obj a).hom ≫ L.map (p.ι.app a).right
        rw [← L.map_comp, ← L.map_comp]
        exact congrArg L.map (p.cocone.ι.app a).w)
  have hLeft (Z : V) {X Y : V} (f : X ⟶ Y) (hf : W f) : W (Z ◁ f) := by
    let : Fact (Cardinal.lift.{max (w + 1) v} ρ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    obtain ⟨K, _, hK, ⟨p⟩⟩ := exists_cardinalFilteredCoreImagePresentation C ρ Z
    let := hK
    let : CategoryTheory.IsFiltered K :=
      isFiltered_of_isCardinalFiltered K (Cardinal.lift.{max (w + 1) v} ρ)
    exact (hFiltered.isStableUnderColimitsOfShape K).condition _ _
      ((tensorRight X).mapCocone p.cocone) ((tensorRight Y).mapCocone p.cocone)
      (isColimitOfPreserves (tensorRight X) p.isColimit)
      (isColimitOfPreserves (tensorRight Y) p.isColimit)
      (Functor.whiskerLeft p.diag ((curriedTensor V).flip.map f))
      (fun a ↦ by
        obtain ⟨A, hA⟩ := (ObjectProperty.ofObj_iff _ _).1 (p.prop_diag_obj a)
        change W (p.diag.obj a ◁ f)
        rw [← hA]
        exact hImageLeft ((inclusion C ρ).obj A) f hf)
      _ (fun a ↦ ((curriedTensor V).flip.map f).naturality (p.cocone.ι.app a))
  exact
    { whiskerLeft := fun Z _ _ f hf ↦ hLeft Z f hf
      whiskerRight := fun f hf Z ↦
        (W.arrow_mk_iso_iff (Arrow.isoMk' (Z ◁ f) (f ▷ Z) (β_ Z _) (β_ Z _)
          (braiding_naturality_right Z f).symm)).1 (hLeft Z f hf) }

end HigherToposTheory.PresentableUniverseCore
