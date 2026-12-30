module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCofibrationPullbackProjective
import HigherToposTheory.Chapter1.TrivialModelStructure
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Pulling back projective cofibrations along an enriched cofibration

Over `Set` with the trivial model structure, adjoin a new object to the walking arrow with
a Boolean forward Hom. The object-adjoining leg of HTT Proposition A.3.3.9 is not surjective on
objects, yet its unit is a projective cofibration, and its restriction preserves projective
cofibrations. For any A.3.2.4-type model structure on enriched categories, the inclusion is a
cofibration and both statements of the proposition hold for it.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedModel.ObjectFirst
open HigherToposTheory.EnrichedFunctorCategory
open scoped MonoidalClosed

namespace EnrichedCofibrationPullbackProjectiveExamples

noncomputable section

attribute [local instance] enrichedCategory

private abbrev V := Type 0
private abbrev Enr := EnrichedCat.{0,1,0} V

private local instance : ModelCategory V := trivialModelStructure V

private theorem hR (K : V) : (tensorRight K).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso
    (show tensorLeft K ≅ tensorRight K from
      NatIso.ofComponents (fun L => β_ K L) (by intros; ext; rfl))

private theorem allCofibrant (K : V) : IsCofibrant K :=
  trivialModelStructure_cofibration _ (initial.to K)

private theorem productCof (P Q : Arrow V) (_ : Cofibration P.hom) (_ : Cofibration Q.hom) :
    Cofibration (P □ Q).hom :=
  trivialModelStructure_cofibration _ _

private def generator (b : Bool) : Arrow V :=
  if b then Arrow.mk (↾fun (_ : Bool) => ()) else Arrow.mk (↾PEmpty.elim : PEmpty ⟶ Unit)

private def generators : MorphismProperty V := ofHoms (fun b : Bool => (generator b).hom)

private local instance : IsSmall.{0} generators := isSmall_ofHoms _

private theorem generators_rlp : generators.rlp = trivialFibrations V := by
  change generators.rlp = ⊤ ⊓ isomorphisms V
  rw [top_inf_eq]
  ext X Y f
  constructor
  · intro hf
    apply (isIso_iff_bijective f).2
    constructor
    · intro x y h
      let q : Bool ⟶ Unit := ↾fun _ => ()
      have : HasLiftingProperty q f := hf q (show generators q from ⟨true⟩)
      let sq : CommSq (↾fun b : Bool => if b then y else x) q f (↾fun _ => f x) :=
        ⟨by ext b; cases b <;> simp [h, q]⟩
      have hx := ConcreteCategory.congr_hom sq.fac_left false
      have hy := ConcreteCategory.congr_hom sq.fac_left true
      exact hx.symm.trans hy
    · intro y
      let q : PEmpty ⟶ Unit := ↾PEmpty.elim
      have : HasLiftingProperty q f := hf q (show generators q from ⟨false⟩)
      let sq : CommSq (↾PEmpty.elim) q f (↾fun _ => y) := ⟨by ext x; exact x.elim⟩
      exact ⟨sq.lift (), ConcreteCategory.congr_hom sq.fac_right ()⟩
  · intro hf
    have : IsIso f := hf
    intro _ _ g _
    infer_instance

private abbrev A : Enr := walkingArrow Bool
private abbrev B : Enr := EnrichedCoproducts.adjoining A
private abbrev G : A ⟶ B := EnrichedCoproducts.incl A
private abbrev added : B := (EnrichedCoproducts.newPoint A).obj PUnit.unit

private def summand (b : B) : Bool :=
  (show EnrichedCoproducts.Obj (EnrichedCoproducts.adjoiningFamily A) from b).1.down

private theorem not_old (a : A) : G.obj a ≠ added := by
  intro h
  have h' := congrArg summand h
  cases h'

private def missingPoint : Missing G :=
  ⟨added, fun ⟨a, ha⟩ ↦ not_old a ha⟩

/-- The object-adjoining leg misses the new object, but its unit is a projective cofibration
and its restriction preserves projective cofibrations of `Set`-valued diagrams. -/
example :
    (∃ X : adjoined G, ∀ a : A, (old G).obj a ≠ X) ∧ HasProjectiveUnit (old G) ∧
      EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := adjoined G) (A := V) ≤
        (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := A) (A := V)).inverseImage
          (restriction V (old G)) := by
  refine ⟨⟨⟨some missingPoint, PUnit.unit⟩, fun a h ↦ ?_⟩,
    hasProjectiveUnit_of_isIso_map hR productCof generators generators_rlp (old G)
      (isIso_old_map hR G),
    restriction_old_preserves_projectiveCofibrations allCofibrant hR G
      (selfEnrichedTensors (V := V)) (selfEnrichedCotensors hR)
      (fun _ _ _ _ i j P hi hj ↦ selfEnrichedTensors_pushoutCofibration productCof i j P hi hj)
      generators generators_rlp⟩
  cases congrArg Sigma.fst h

/-- For any A.3.2.4-type model structure on `Set`-enriched categories, the inclusion of the
walking arrow into its coproduct with a point satisfies both statements of HTT Proposition
A.3.3.9. -/
example (M : ModelCategory Enr) {I : Type} {S T : I → V} (g : ∀ t, S t ⟶ T t)
    (hE : letI := M; cofibrations Enr = weakSaturation.{0} (mixedGenerators g)) :
    EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := B) (A := V) ≤
        (EnrichedFunctorCategory.projectiveCofibrations (V := V) (C := A) (A := V)).inverseImage
          (restriction V G) ∧
      HasProjectiveUnit G := by
  let := M
  have hAdd : cofibrations Enr (addObject V) := by
    rw [hE]
    exact le_weakSaturation _ _ ⟨none⟩
  let : Cofibration G := (cofibration_iff _).2
    (of_isPushout (EnrichedCoproducts.adjoiningPushout A (fromEmpty V A)).flip hAdd)
  obtain ⟨h1, h2⟩ := cofibration_pullback_projective hR allCofibrant productCof generators
    generators_rlp g (fun _ ↦ trivialModelStructure_cofibration _ _) hE G
  exact ⟨h1 (selfEnrichedTensors (V := V)) (selfEnrichedCotensors hR)
    (fun _ _ _ _ i j P hi hj ↦ selfEnrichedTensors_pushoutCofibration productCof i j P hi hj)
    generators generators_rlp, h2⟩

end

end EnrichedCofibrationPullbackProjectiveExamples
