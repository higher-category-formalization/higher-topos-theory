module

import HigherToposTheory.Chapter4.StrictEnrichedChunkPresentations
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter2.SimplicialWalkingArrow
import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence

/-!
A nonconstant strict diagram on the simplicial walking arrow with two parallel
labels. Restriction along the supplied coherent nerve counit preserves both
endpoints and distinguishes the labels in degree one of the coherent nerve.
-/

open CategoryTheory HomotopicalAlgebra EnrichedCategory HigherToposTheory Limits MonoidalCategory MonoidalClosed
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.EnrichedChunkPathObject
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.StrictEnrichedDiagramRestrictionExample

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def labels : SSet.{0} := (Functor.const _).obj Bool
private abbrev C := SimplicialWalkingArrow.asSCat labels
private abbrev A := ForgetEnrichment SSet.{0} C
private abbrev P : ObjectProperty (EnrichedFunctorCategory SSet.{0} C A) := ⊤
private abbrev Q : ObjectProperty A := ⊤
private theorem hPQ : ∀ (F : P.FullSubcategory) (X : C), Q (F.obj.toEnrichedFunctor.obj X) :=
  fun _ _ ↦ trivial

private def diagram : P.FullSubcategory :=
  ⟨EnrichedFunctorCategory.of (EnrichedFunctor.id SSet.{0} C), trivial⟩

private abbrev J := cosimplicialThickening.{0}.obj ⦋1⦌

private def fixedFamily : EnrichedFunctor SSet.{0} J P.FullSubcategory where
  obj _ := diagram
  map x y := (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{0})).from
    (x ⟶[SSet.{0}] y) ≫ eId SSet.{0} diagram
  map_id x := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    rfl
  map_comp x y z := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro p
    exact (congr($(e_id_comp SSet.{0} diagram diagram).app n (idAt n diagram))).symm

private def includeObj : EnrichedFunctor SSet.{0} C Q.FullSubcategory where
  obj x := ⟨x, trivial⟩
  map x y := 𝟙 (x ⟶[SSet.{0}] y)
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{0} x y z ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{0} x y z
    simp

private def forgetObj : EnrichedFunctor SSet.{0} Q.FullSubcategory C where
  obj x := x.obj
  map x y := 𝟙 (x ⟶[SSet.{0}] y)
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{0} x.obj y.obj z.obj ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{0} x.obj y.obj z.obj
    simp

private abbrev source : C := SimplicialWalkingArrow.source labels
private abbrev target : C := SimplicialWalkingArrow.target labels

private def edge (b : Bool) : CoherentNerveEdge (C := C) source target :=
  (coherentNerveEdgeEquiv (C := C) source target).symm b

private def labelSimplex (b : Bool) : (simplicialNerveFunctor.obj C).obj (Opposite.op ⦋1⦌) :=
  SSet.yonedaEquiv (edge b).val

private def u : coherentRealization.obj (simplicialNerveFunctor.obj C) ⟶ C :=
  coherentRealizationAdjunction.counit.app C

private theorem emptyHomKan : SSet.KanComplex ((⊥ : (𝟙_ SSet.{0}).Subcomplex).toSSet) := by
  let e : ((⊥ : (𝟙_ SSet.{0}).Subcomplex).toSSet) ≅ (Functor.const _).obj PEmpty := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine { app := fun _ ↦ ↾fun x ↦ x.property.elim, naturality := ?_ }
      intro _ _ _
      apply ConcreteCategory.hom_ext
      intro x
      exact x.property.elim
    · refine { app := fun _ ↦ ↾PEmpty.elim, naturality := ?_ }
      intro _ _ _
      apply ConcreteCategory.hom_ext
      rintro ⟨⟩
    · apply SSet.hom_ext
      intro _
      apply ConcreteCategory.hom_ext
      intro x
      exact x.property.elim
    · apply SSet.hom_ext
      intro _
      apply ConcreteCategory.hom_ext
      rintro ⟨⟩
  let : (show SSet.{0} from (Functor.const SimplexCategoryᵒᵖ).obj PEmpty).KanComplex := kanComplex_const PEmpty
  let : IsIso e.hom := e.isIso_hom
  let : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{0}).of_isIso _)
  exact isFibrant_of_fibration e.hom

example : SimplicialFunctor.IsGeometricEquivalence u := by
  let (x y : C) : (x ⟶[SSet.{0}] y).KanComplex := by
    rcases x with ⟨a⟩
    rcases y with ⟨b⟩
    cases a <;> cases b
    · exact kanComplex_const PUnit
    · exact kanComplex_const Bool
    · exact emptyHomKan
    · exact kanComplex_const PUnit
  exact coherentNerveCounit_isGeometricEquivalence C

private def restricted (b : Bool) : EnrichedFunctor SSet.{0} J Q.FullSubcategory :=
  (uncurry (restrictionSmall C P Q hPQ u)).app (Opposite.op ⦋1⦌) (labelSimplex b, fixedFamily)

private theorem restricted_eq (b : Bool) :
    restricted b = (labelSimplex b).comp _ includeObj := by
  unfold restricted
  rw [uncurry_restrictionSmall_app]
  have hu : coherentRealizationAdjunction.homEquiv _ _ u = 𝟙 _ :=
    by rw [u, ← coherentRealizationAdjunction.homEquiv_symm_id C, Equiv.apply_symm_apply]
  rw [hu]
  change evaluate C P Q hPQ fixedFamily (labelSimplex b) = _
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (evaluate C P Q hPQ fixedFamily (labelSimplex b)).map x y ≫ 𝟙 _ =
    (labelSimplex b).map x y ≫ 𝟙 _
  simp only [Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro f
  rw [evaluate_map_app]
  have hc := congr($(EnrichedFunctorCategory.diagram_eId_π
    diagram.obj ((labelSimplex b).obj x)).app n PUnit.unit)
  change (EnrichedFunctorCategory.diagramEnrichedHomProjection diagram.obj.toEnrichedFunctor
      diagram.obj.toEnrichedFunctor ((labelSimplex b).obj x)).app n
      (idAt n diagram.obj) = idAt n ((labelSimplex b).obj x) at hc
  change compAt
    ((EnrichedFunctorCategory.diagramEnrichedHomProjection diagram.obj.toEnrichedFunctor
        diagram.obj.toEnrichedFunctor ((labelSimplex b).obj x)).app n
      (idAt n diagram.obj))
    (((labelSimplex b).map x y).app n f) = ((labelSimplex b).map x y).app n f
  rw [hc]
  exact congr($(e_id_comp SSet.{0} ((labelSimplex b).obj x)
    ((labelSimplex b).obj y)).app n (((labelSimplex b).map x y).app n f))

example (b : Bool) :
    ((restricted b).obj coherentIntervalSource).obj = source ∧
      ((restricted b).obj coherentIntervalTarget).obj = target := by
  rw [restricted_eq]
  exact ⟨(coherentNerveEdge_source (edge b).val).symm.trans (edge b).property.1,
    (coherentNerveEdge_target (edge b).val).symm.trans (edge b).property.2⟩

private theorem restricted_labels_distinct : restricted false ≠ restricted true := by
  intro h
  have he (b : Bool) : (restricted b).comp _ forgetObj = labelSimplex b := by
    rw [restricted_eq]
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ ?_)
    simp [EnrichedFunctor.comp, includeObj, forgetObj]
  have hlabel : labelSimplex false = labelSimplex true :=
    (he false).symm.trans ((congrArg (fun f ↦ f.comp SSet.{0} forgetObj) h).trans (he true))
  have hval : (edge false).val = (edge true).val := SSet.yonedaEquiv.injective hlabel
  have hedge : edge false = edge true := Subtype.ext hval
  exact Bool.noConfusion ((coherentNerveEdgeEquiv (C := C) source target).symm.injective hedge)

private def presented (b : Bool) : EnrichedFunctor SSet.{0} J Q.FullSubcategory :=
  (SimplicialCategoryProduct.pair (labelSimplex b) (shrinkTarget fixedFamily) ≫
    presentedEvaluation C P Q hPQ).comp SSet.{0} (toOriginal Q.FullSubcategory)

private theorem presented_eq_restricted (b : Bool) : presented b = restricted b := by
  rw [presented, presentedEvaluation_comp_toOriginal, shrinkTarget_toOriginal,
    restricted, uncurry_restrictionSmall_app]
  have hu : coherentRealizationAdjunction.homEquiv _ _ u = 𝟙 _ :=
    by rw [u, ← coherentRealizationAdjunction.homEquiv_symm_id C, Equiv.apply_symm_apply]
  rw [hu]
  rfl

/-- The moving label is still distinguished when both targets are presented
on small object types and then transported back to the original chunk. -/
example : presented false ≠ presented true := by
  rw [presented_eq_restricted, presented_eq_restricted]
  exact restricted_labels_distinct

end

end HigherToposTheory.StrictEnrichedDiagramRestrictionExample
