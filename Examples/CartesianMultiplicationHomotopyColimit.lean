module

import HigherToposTheory.Chapter3.EnrichedModel.CartesianMultiplication
import HigherToposTheory.Chapter4.KanTensorHomotopyColimit

/-!
# HTT Example A.3.6.8 for a moving simplicial diagram

Start with the diagram on `0 < 1` from the empty simplicial category to the
walking arrow. Its projective replacement still has an empty first stage
and an inhabited second stage. Multiply by a fibrant replacement of the
walking arrow and resolve the resulting product diagram projectively.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace CartesianMultiplicationExamples

noncomputable section

attribute [local instance] enrichedCategory kanQuillenModelCategory
  isMonoidal_weakEquivalences_kan preservesColimits_tensorLeft_sset
  preservesColimits_tensorRight_sset

local instance : ModelCategory SmallSimplicialCategory.{0} :=
  isExcellentModelCategory_kan.{0}.enrichedModel

local instance : HasColimitsOfSize.{0, 0} SmallSimplicialCategory.{0} :=
  isExcellentModelCategory_kan.{0}.hasColimitsOfSize_enrichedCat

local instance : IsLocallyPresentable.{0} SmallSimplicialCategory.{0} :=
  have := isExcellentModelCategory_kan.{0}.isLocallyPresentable
  EnrichedCocompleteness.locallyPresentable

private abbrev interval : SmallSimplicialCategory.{0} := walkingArrow (𝟙_ SSet.{0})

private def diagram : Fin 2 ⥤ SmallSimplicialCategory.{0} :=
  ComposableArrows.mk₁ ((EnrichedCoproducts.emptyIsInitial SSet.{0}).to interval)

private abbrev factor := FibrantObject.HoCat.resolutionObj interval

example : ∃ Q : ProjectiveCofibrantReplacement diagram,
    IsEmpty (Q.diagram.obj 0) ∧ Nonempty (Q.diagram.obj 1) ∧
    ∃ R : ProjectiveCofibrantReplacement (Q.diagram ⋙ enrichedTensorRight factor),
      ∃ (a : R.diagram ⟶ Q.diagram) (b : R.diagram ⟶ (Functor.const (Fin 2)).obj factor),
        (∀ j, WeakEquivalence (prod.lift (a.app j) (b.app j))) ∧
          PresentsHomotopyProduct (colimMap a) (colimitToConstant R.diagram b) := by
  let h := isExcellentModelCategory_kan.{0}
  let f := factorizationData (cofibrations SmallSimplicialCategory.{0})
    (trivialFibrations SmallSimplicialCategory.{0}) (walkingArrowToIsomorphism SSet.{0})
  have : Cofibration f.i := (cofibration_iff _).2 f.hi
  have : WeakEquivalence f.p := (weakEquivalence_iff _).2 f.hp.2
  have replace (F : Fin 2 ⥤ SmallSimplicialCategory.{0}) :
      Nonempty (ProjectiveCofibrantReplacement F) := by
    obtain ⟨Q, -, hQ⟩ := h.grothLocalization_homotopyColimit F f.i f.p f.fac
    exact ⟨⟨Q.diagram, _, hQ, Q.cofibrant⟩⟩
  obtain ⟨Q⟩ := replace diagram
  have hEmpty : IsEmpty (Q.diagram.obj 0) :=
    ⟨fun x ↦ (Q.hom.app 0).obj x |>.elim⟩
  have hNonempty : Nonempty (Q.diagram.obj 1) := by
    have hw := (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 Q.weakEquivalence 1)
    rw [isExcellentModelCategory_kan.enrichedModel_weakEquivalences] at hw
    let z : enrichedHo interval := ForgetEnrichment.of _ WalkingArrow.Obj.source
    obtain ⟨x, _⟩ := hw.2.mem_essImage z
    exact ⟨ForgetEnrichment.to _ (C := TransportEnrichment (homotopyBase SSet.{0}) _) x⟩
  obtain ⟨R⟩ := replace (Q.diagram ⋙ enrichedTensorRight factor)
  let a : R.diagram ⟶ Q.diagram :=
    { app := fun j ↦ R.hom.app j ≫ tensorFst (Q.diagram.obj j) factor
      naturality := fun j k f ↦ by
        rw [← Category.assoc, R.hom.naturality, Category.assoc]
        simp }
  let b : R.diagram ⟶ (Functor.const (Fin 2)).obj factor :=
    { app := fun j ↦ R.hom.app j ≫ tensorSnd (Q.diagram.obj j) factor
      naturality := fun j k f ↦ by
        rw [← Category.assoc, R.hom.naturality, Category.assoc]
        simp }
  have hw (j : Fin 2) : WeakEquivalence (prod.lift (a.app j) (b.app j)) := by
    let e := (prodIsoTensorObj (Q.diagram.obj j) factor).symm
    have he₁ : e.hom ≫ prod.fst = tensorFst (Q.diagram.obj j) factor :=
      prodIsoTensorObj_inv_fst (Q.diagram.obj j) factor
    have he₂ : e.hom ≫ prod.snd = tensorSnd (Q.diagram.obj j) factor :=
      prodIsoTensorObj_inv_snd (Q.diagram.obj j) factor
    have he : prod.lift (a.app j) (b.app j) = R.hom.app j ≫ e.hom := by
      apply prod.hom_ext
      · simp [a, he₁]
      · simp [b, he₂]
    rw [he]
    have := (diagramWeakEquivalences_iff _).1 R.weakEquivalence j
    infer_instance
  exact ⟨Q, hEmpty, hNonempty, R, a, b, hw,
    h.multiplicationPreservesHomotopyColimitsForAll factor inferInstance _ Q.diagram R.diagram
      ((isProjectivelyCofibrant_iff_projectivelyCofibrant _).1 Q.cofibrant)
      ((isProjectivelyCofibrant_iff_projectivelyCofibrant _).1 R.cofibrant) a b hw⟩

end

end CartesianMultiplicationExamples
