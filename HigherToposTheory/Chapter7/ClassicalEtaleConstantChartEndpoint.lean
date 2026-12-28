module

public import HigherToposTheory.Chapter7.ClassicalEtaleConstantChart
import all HigherToposTheory.Chapter7.ClassicalEtaleConstantChart
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafChartUnit
public import HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
import all HigherToposTheory.Chapter7.HypercoverFixedLocalHomEquivalence
import all HigherToposTheory.Chapter7.BoundedHypercoverKanTestNaturality
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
public import HigherToposTheory.Chapter7.HypercoverLocalizationCylinder

/-! The completed constant test through the original completed presheaf Hom chart. -/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open EnrichedFunctorCategory DerivedHypercoverColimit HypercoverExInfinity
  LocalModelStructure RestrictionEquivalence StrictSimplicialDiagrams

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory
attribute [local instance 4000] StrictDiagram.kanEnriched StrictDiagram.kanEnrichment

variable (C : Type u) [SmallCategory C]

private abbrev Strict :=
  EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}

private def forgetPointwiseProperty : EnrichedFunctor SSet.{u} (KDiagram C) (Strict C) where
  obj F := F.obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    rw [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    rfl

private def pointwiseToPresheaves : EnrichedFunctor SSet.{u} (KDiagram C) (Cᵒᵖ ⥤ SSet.{u}) :=
  (forgetPointwiseProperty C).comp SSet.{u} (strictToPresheaf C)

private theorem pointwiseToPresheaves_restrict :
    (pointwiseToPresheaves C).comp SSet.{u} (strictPresheafDiagrams C) = kanDiagramInclusion C := by
  have h := strictToPresheaf_comp_presheafToStrict C
  refine EnrichedFunctor.ext SSet.{u} (fun F ↦ ?_) (fun F G ↦ ?_)
  · apply congrArg (fun z : Strict C => (⟨z, trivial⟩ : AllStrict C))
    exact congrArg (fun H : EnrichedFunctor SSet.{u} (Strict C) (Strict C) ↦ H.obj F.obj) h
  · have hmap := EnrichedFunctor.map_eq_eqToHom_of_eq_id h F.obj G.obj
    change ((𝟙 _) ≫ (strictToPresheaf C).map F.obj G.obj) ≫
        (presheafToStrict C).map _ _ ≫ _ = 𝟙 _
    rw [Category.id_comp, ← Category.assoc]
    exact (congrArg (· ≫ eqToHom _) hmap).trans (by rw [eqToHom_trans, eqToHom_refl])

private def pointwiseCompletedPresheaves :=
  (pointwiseToPresheaves C).comp SSet.{u}
    (HypercoverExInfinity.unit (D := Cᵒᵖ ⥤ SSet.{u}))

private theorem pointwiseCompletedPresheaves_restrict :
    (pointwiseCompletedPresheaves C).comp SSet.{u}
        (enrichedFunctorTransport exInfinity (strictPresheafDiagrams C)) =
      completedKanDiagramInclusion C := by
  rw [pointwiseCompletedPresheaves, EnrichedFunctor.comp_assoc, stageZero_comp,
    ← EnrichedFunctor.comp_assoc, pointwiseToPresheaves_restrict]
  rfl

private def pointwiseCompletedNerve :
    enrichedNerve (KDiagram C) ⟶ SimplicialNerve (Completed.{u} (Cᵒᵖ ⥤ SSet.{u})) where
  app _ := ↾fun σ ↦ σ.comp SSet.{u} (pointwiseCompletedPresheaves C)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ (fun _ ↦ EnrichedFunctor.comp_assoc _ _ _)

private theorem pointwiseCompletedNerve_comp :
    pointwiseCompletedNerve C ≫ completedPresheafHomChart C =
      completedKanNerveInclusion C ≫ completedStrictPresheafChart C := by
  rw [completedPresheafHomChart, ← Category.assoc]
  apply congrArg (· ≫ completedStrictPresheafChart C)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro σ
  change (σ.comp SSet.{u} (pointwiseCompletedPresheaves C)).comp SSet.{u}
      (enrichedFunctorTransport exInfinity (strictPresheafDiagrams C)) =
    σ.comp SSet.{u} (completedKanDiagramInclusion C)
  rw [EnrichedFunctor.comp_assoc, pointwiseCompletedPresheaves_restrict]

variable {X : C} (hX : IsTerminal X)

public def raisedConstantTest :
    spaces.{u} ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C) :=
  pointwiseConstantTest hX ≫ pointwiseCompletedNerve C ≫ (raisedPresheafNerveIso C).inv

public theorem raisedConstantTest_chart :
    raisedConstantTest C hX ≫ raisedCompletedPresheafHomChart C =
      completedConstantTest hX := by
  unfold raisedConstantTest raisedCompletedPresheafHomChart completedConstantTest
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← pointwiseCompletedNerve_comp]

open HoyoisLocalizedComparison in
public theorem raisedConstantTest_vertex (Y : KanCat.{u}) :
    (raisedConstantTest C hX).app (op ⦋0⦌) (spaces.ofKan Y) =
      completedCoefficientVertex C (constantCoefficient Y.obj) := by
  let e := raisedPresheafNerveIso C
  let x := (pointwiseConstantTest hX ≫ pointwiseCompletedNerve C).app (op ⦋0⦌) (spaces.ofKan Y)
  let y := kanBifibrantNerveIso.inv.app (op ⦋0⦌) (spaces.ofKan Y)
  have hy : (ForgetEnrichment.to SSet.{u} (y.obj ⟨⟨0⟩⟩)).obj = Y.obj := by
    rw [← kanBifibrantNerveIso_hom_obj, show kanBifibrantNerveIso.hom.app (op ⦋0⦌) y =
      spaces.ofKan Y from Iso.inv_hom_id_app_apply kanBifibrantNerveIso _ _,
      spaces.vertexEquiv_ofKan]
  apply (coherentNerveVertexEquiv _).injective
  rw [completedCoefficientVertex, Equiv.apply_symm_apply]
  change coherentNerveVertexEquiv _ (e.inv.app (op ⦋0⦌) x) = _
  rw [← simplicialNerveEnrichmentULiftIso_vertex]
  change simplicialNerveVertexEquiv _ (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x)) = _
  rw [Iso.inv_hom_id_app_apply]
  change (strictToPresheaf C).obj
    ((nativeEnrichedDiagonal (presheafIndex C)).obj
      (ForgetEnrichment.to SSet.{u} (y.obj ⟨⟨0⟩⟩)).obj) = _
  rw [hy, constantStrictObj]

end

end HigherToposTheory.HoyoisTestSpaceNaturality
