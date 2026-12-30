module

import HigherToposTheory.Appendix.ProjectiveYonedaSharedUniverse
import all Examples.DerivedQuillenHomotopyCategories
import all Examples.ModelStructureChange
import HigherToposTheory.Chapter4.ModelStructureChange
import HigherToposTheory.Chapter5.PrintedYonedaNaturality

/-! The small walking-arrow model has a moving Hom even though each Hom is thin.
Already its canonical nonempty presentation has a presheaf carrier with a large skeleton. -/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Opposite SSet
open HigherToposTheory.EnrichedPresheafWeightedRealization HigherToposTheory.ProjectiveYoneda
open scoped Simplicial SimplicialSelfEnrichment

noncomputable section

set_option backward.isDefEq.respectTransparency false in
example :
    let x := over (0 : Fin 2)
    let y := over (1 : Fin 2)
    Subsingleton ((x ⟶[SSet.{0}] y) _⦋1⦌) ∧
      Nonempty ((x ⟶[SSet.{0}] y) _⦋1⦌) ∧ IsEmpty ((y ⟶[SSet.{0}] x) _⦋1⦌) := by
  let : ModelCategory (Underlying (Fin 2)) := trivialModelStructure _
  let : Quiver.IsThin (Underlying (Fin 2)) := fun _ _ ↦ inferInstance
  refine ⟨subsingleton_enrichedHom_simplex_of_thin (latticeModel (P := Fin 2)) _ _ _, ?_, ?_⟩
  · exact ⟨show (0 : Fin 2) ⟶ 1 from homOfLE (by decide)⟩
  · exact ⟨fun f ↦ (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (show (1 : Fin 2) ⟶ 0 from f))⟩

example : ¬ Small.{0} (Skeleton
    (EnrichedPresheaf SSet.{0} (realizationSingularCategory (Δ[1] : SSet.{0})))) :=
  not_small_skeleton_enrichedPresheaf (realizationSingularCategory (Δ[1] : SSet.{0}))
    (printedYonedaObject (SSet.stdSimplex.obj₀Equiv.symm 0))

/- In the model with only isomorphisms as cofibrations, the replacement of `1`
is `0`. Postcomposing its actual counit induces the original Hom isomorphism even
though the counit itself is a nonidentity morphism. -/
set_option backward.isDefEq.respectTransparency false in
example :
    letI := few
    letI : Quiver.IsThin (Underlying (Fin 2)) := fun _ _ ↦ inferInstance
    let y := over (1 : Fin 2)
    let x := CofibrantObject.HoCat.resolutionObj y
    let p := thinCofibrantCoreflectorAdjunction.counit.app y
    letI := thinCofibrantModel (M := Underlying (Fin 2))
    ¬ IsIso p ∧ IsIso (eHomWhiskerLeft SSet.{0} x p) ∧
      (thinCofibrantCoreflector_isQuillen (M := Underlying (Fin 2))).leftDerived.IsEquivalence ∧
      (SimplicialModelCat.ofEnrichedOrdinaryModel (CofibrantObject (Underlying (Fin 2)))
        (thinCofibrantModel_isSimplicial fewModel)).IsQuillenEquivalentTo
          (SimplicialModelCat.ofEnrichedOrdinaryModel (Underlying (Fin 2)) fewModel) := by
  let : ModelCategory (Underlying (Fin 2)) := few
  let : Quiver.IsThin (Underlying (Fin 2)) := fun _ _ ↦ inferInstance
  let : ModelCategory (CofibrantObject (Underlying (Fin 2))) := thinCofibrantModel
  let y := over (1 : Fin 2)
  let x := CofibrantObject.HoCat.resolutionObj y
  change ¬ IsIso (thinCofibrantCoreflectorAdjunction.counit.app y) ∧
    IsIso (eHomWhiskerLeft SSet.{0} x (thinCofibrantCoreflectorAdjunction.counit.app y)) ∧
    (thinCofibrantCoreflector_isQuillen (M := Underlying (Fin 2))).leftDerived.IsEquivalence ∧
      (SimplicialModelCat.ofEnrichedOrdinaryModel (CofibrantObject (Underlying (Fin 2)))
        (thinCofibrantModel_isSimplicial fewModel)).IsQuillenEquivalentTo
          (SimplicialModelCat.ofEnrichedOrdinaryModel (Underlying (Fin 2)) fewModel)
  rw [thinCofibrantCoreflectorAdjunction_counit]
  refine ⟨?_, isIso_enrichedHom_cofibrantResolution fewModel x y,
    thinCofibrantCoreflector_leftDerived_isEquivalence, thinCofibrantModel_isQuillenEquivalentTo fewModel⟩
  intro hp
  have hx : under x = 0 := eq_zero ⟨x, show IsCofibrant (CofibrantObject.HoCat.resolutionObj y) from inferInstance,
    ⟨trivial⟩⟩
  have h : (1 : Fin 2) ≤ under x :=
    leOfHom ((original (Fin 2)).map (inv (CofibrantObject.HoCat.pResolutionObj y)))
  rw [hx] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

/- In the all-cofibrant model on the walking arrow, fibrant replacement moves
from the bottom to the top object. The new simplicial model uses its full
fibrant subcategory. -/
set_option backward.isDefEq.respectTransparency false in
example :
    letI : ModelCategory (Underlying (Fin 2)) := many
    let x := over (0 : Fin 2)
    ¬ IsIso (thinFibrantReflectorAdjunction.unit.app x) ∧
      letI := thinFibrantTrivialModel (Underlying (Fin 2))
      (SimplicialModelCat.ofEnrichedOrdinaryModel (Underlying (Fin 2)) manyModel).IsQuillenEquivalentTo
        (SimplicialModelCat.ofEnrichedOrdinaryModel (FibrantObject (Underlying (Fin 2)))
          (thinFibrantTrivialModel_isSimplicial manyModel (fun _ ↦ ⟨trivial⟩))) := by
  let : ModelCategory (Underlying (Fin 2)) := many
  let : Quiver.IsThin (Underlying (Fin 2)) := fun _ _ ↦ inferInstance
  let : ModelCategory (FibrantObject (Underlying (Fin 2))) := thinFibrantTrivialModel _
  let x := over (0 : Fin 2)
  let y := FibrantObject.HoCat.resolutionObj x
  have hC (X : Underlying (Fin 2)) : IsCofibrant X := ⟨trivial⟩
  change ¬ IsIso (thinFibrantReflectorAdjunction.unit.app x) ∧
    (SimplicialModelCat.ofEnrichedOrdinaryModel (Underlying (Fin 2)) manyModel).IsQuillenEquivalentTo
      (SimplicialModelCat.ofEnrichedOrdinaryModel (FibrantObject (Underlying (Fin 2)))
        (thinFibrantTrivialModel_isSimplicial manyModel hC))
  refine ⟨?_, thinFibrantTrivialModel_isQuillenEquivalentTo manyModel hC⟩
  rw [thinFibrantReflectorAdjunction_unit]
  intro h
  have hy : under y = 1 := eq_one ⟨y, hC y, show IsFibrant y from inferInstance⟩
  have hinv : under y ≤ 0 :=
    leOfHom ((original (Fin 2)).map (inv (FibrantObject.HoCat.iResolutionObj x)))
  rw [hy] at hinv
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hinv

open HigherToposTheory.ModelStructureChange in
set_option backward.isDefEq.respectTransparency false in
/-- The two walking-arrow models have different bifibrant vertices. Their original nerve
comparison moves to the other endpoint and gives a chain entirely in object universe zero. -/
example :
    letI : ModelCategory (Underlying (Fin 2)) := few
    letI : ModelCategory (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) := many
    let A : SimplicialModelCat.{0, 0} :=
      SimplicialModelCat.ofEnrichedOrdinaryModel (Underlying (Fin 2)) fewModel
    let B : SimplicialModelCat.{0, 0} :=
      SimplicialModelCat.ofEnrichedOrdinaryModel
        (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) manyModel
    A.IsJoinedTo B ∧
      ∃ f : A.bifibrantNerve ⟶ B.bifibrantNerve, categoricalEquivalences f ∧
        ∀ x, (show Fin 2 from
          (simplicialNerveVertexEquiv _ (f.app (op ⦋0⦌) x)).val) = 1 := by
  let : ModelCategory (Underlying (Fin 2)) := few
  let : ModelCategory (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) := many
  let : Quiver.IsThin (Underlying (Fin 2)) := fun _ _ ↦ inferInstance
  let : Quiver.IsThin (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) :=
    fun X Y ↦ inferInstanceAs (Subsingleton ((show Underlying (Fin 2) from X) ⟶
      (show Underlying (Fin 2) from Y)))
  obtain ⟨f, hf, _⟩ := exists_nerve_equivalence_of_modelStructures (C := Arrow₂) (I := many)
    fewModel manyModel (fun _ _ _ _ ↦ trivial) rfl
  exact ⟨(exists_categoricalEquivalence_iff_isJoinedTo_of_thin fewModel manyModel).1 ⟨f, hf⟩,
    f, hf, fun x ↦ eq_one _⟩
