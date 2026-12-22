module

public import HigherToposTheory.Chapter4.CoherentUnstraighteningAdjointEquivalence
public import HigherToposTheory.Chapter2.ContravariantModelCategory
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

import all HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
import all HigherToposTheory.Chapter2.CoherentDiagramProjective
import all HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import HigherToposTheory.Chapter2.CoherentUnstraighteningTrivialFibrations
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# The ordinary Quillen comparison for coherent straightening

The comparison of the original adjunction uses the actual relative cone.
A contravariant weak equivalence induces a categorical equivalence of cones
and therefore a weak equivalence on each realized Hom to the apex.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open LeanFormalizations.Quasicategories.Straightening
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}}

local notation "St" => coherentStraighteningFunctor (𝟙 (coherentRealization.obj S))
local notation "adj" => coherentStraighteningAdjunction (𝟙 (coherentRealization.obj S))

/-- Straightening of the original slice monomorphism is a projective cofibration. -/
theorem coherentStraightening_projectiveCofibration {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B)
    {P Q : Over S} (f : P ⟶ Q) [Mono f.left] :
    SimplicialPresheafDiagram.projectiveCofibrations B ((coherentStraighteningFunctor φ).map f) := by
  intro F G g hg
  apply ((coherentStraighteningAdjunction φ).hasLiftingProperty_iff f g).2
  let := coherentUnstraightening_rlp_monomorphisms φ g hg f.left (inferInstanceAs (Mono f.left))
  exact HasLiftingProperty.over f _

set_option backward.isDefEq.respectTransparency false in
/-- Straightening a contravariant weak equivalence gives a weak equivalence on
each of the actual enriched diagram values. -/
theorem coherentStraightening_projectiveWeakEquivalence {P Q : Over S}
    (f : P ⟶ Q) (hf : contravariantHEquivalences S f) :
    SimplicialPresheafDiagram.projectiveWeakEquivalences _ ((St).map f) := by
  intro b
  let s := (coherentRealizationObjectsIso.app S).hom b
  have hs : coherentUnstraighteningLabel (𝟙 (coherentRealization.obj S)) s = b :=
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.app S).hom_inv_id b
  rw [← hs]
  have hnat := (coherentStraighteningEvaluationIso s).hom.naturality f
  change SimplicialPresheafDiagram.component ((St).map f) _ ≫ _ =
    _ ≫ straighteningValueMap coherentRealization coherentRealizationObjectsIso s f.left f.w at hnat
  have he := (SimplicialMap.isGeometricEquivalence_iff _).1
    (isCategoricalEquivalence_relativeRightConeMap_of_contravariantHEquivalence f hf)
  have ht : IsIso (toKanHomotopyCategory.map
      (straighteningValueMap coherentRealization coherentRealizationObjectsIso s f.left f.w)) := by
    have := (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory _).1 he.1
      (vertex coherentRealization coherentRealizationObjectsIso (atBase P.hom s))
      (vertex coherentRealization coherentRealizationObjectsIso (apex P.hom))
    unfold straighteningValueMap realizedHomMap homMap
    rw [Functor.map_comp]
    exact IsIso.comp_isIso
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  have hc := congrArg toKanHomotopyCategory.map hnat
  rw [Functor.map_comp, Functor.map_comp] at hc
  let a := toKanHomotopyCategory.map ((coherentStraighteningEvaluationIso s).hom.app Q)
  apply (isIso_comp_right_iff _ a).1
  rw [show _ ≫ a = _ from hc]
  infer_instance


variable [ModelCategory (Over S)]
  (hC : cofibrations (Over S) = contravariantCofibrations S)
  (hW : weakEquivalences (Over S) = contravariantHEquivalences S)
  (hFib : fibrations (Over S) = contravariantHFibrations S)

local instance : ModelCategory (SimplicialPresheafDiagram (coherentRealization.obj S)) :=
  SimplicialPresheafDiagram.projectiveModelCategory _

include hC hW in
/-- The actual adjunction is Quillen for the contravariant and enriched projective structures. -/
theorem isQuillenAdjunction_coherentStraightening_id : IsQuillenAdjunction (adj) where
  map_cofibration P Q f hf := by
    rw [hC, contravariantCofibrations_iff] at hf
    let : Mono f.left := hf
    exact coherentStraightening_projectiveCofibration _ f
  map_trivialCofibration P Q f hf := by
    rw [trivialCofibrations, hC, hW] at hf
    let : Mono f.left := (contravariantCofibrations_iff f).1 hf.1
    exact ⟨coherentStraightening_projectiveCofibration _ f,
      coherentStraightening_projectiveWeakEquivalence f hf.2⟩

include hFib in
private theorem rightFibrations_of_isFibrant (P : Over S) [IsFibrant P] : rightFibrations P.hom := by
  let t : P ⟶ Over.mk (𝟙 S) := Over.mkIdTerminal.from P
  have : Fibration t := by
    let e := terminalIsTerminal.uniqueUpToIso (Over.mkIdTerminal (X := S))
    have he : t = terminal.from P ≫ e.hom := Over.mkIdTerminal.hom_ext _ _
    rw [he]
    infer_instance
  have ht := (fibration_iff t).1 inferInstance
  rw [hFib] at ht
  exact (isRightFibration_iff_rightFibrations _).1 (isRightFibration_hom_of_contravariantHFibrations t ht)

omit [ModelCategory (Over S)] in
private theorem projectiveFibrant_value_kanComplex
    (F : SimplicialPresheafDiagram (coherentRealization.obj S)) [IsFibrant F]
    (b : coherentRealization.obj S) : (F.presheaf.value b).KanComplex := by
  let t := SimplicialPresheafDiagram.toTerminalDiagram F
  have : Fibration t := by
    let hT := SimplicialPresheafDiagram.terminalDiagramIsTerminal (coherentRealization.obj S)
    let e := terminalIsTerminal.uniqueUpToIso hT
    have he : t = terminal.from F ≫ e.hom := hT.hom_ext _ _
    rw [he]
    infer_instance
  have ht : SimplicialPresheafDiagram.projectiveFibrations _ t :=
    (fibration_iff t).1 inferInstance
  have : Fibration (SimplicialPresheafDiagram.component t b) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (ht b)
  have : ((SimplicialPresheafDiagram.terminalDiagram
      (coherentRealization.obj S)).presheaf.value b).KanComplex := by
    change (𝟙_ SSet.{u}).KanComplex
    let hT := CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u})
    have : IsIso (terminal.from (𝟙_ SSet.{u})) := isIso_of_isTerminal hT terminalIsTerminal _
    infer_instance
  exact isFibrant_of_fibration (SimplicialPresheafDiagram.component t b)

/-- The actual coherent straightening adjunction satisfies the Quillen equivalence
criterion over every simplicial set. -/
theorem coherentStraightening_weakEquivalenceCriterion_id
    (hFib : fibrations (Over S) = contravariantHFibrations S) :
    (isQuillenAdjunction_coherentStraightening_id (S := S) hC hW).WeakEquivalenceCriterion := by
  intro P F _ _ f
  let : ∀ b, (F.presheaf.value b).KanComplex := projectiveFibrant_value_kanComplex F
  let U := (coherentUnstraighteningFunctor (𝟙 (coherentRealization.obj S))).obj F
  have hU : rightFibrations U.hom := (isRightFibration_iff_rightFibrations _).1
    (coherentUnstraighteningFunctor_isRightFibration _ F)
  let Q := FibrantObject.HoCat.resolutionObj P
  let i := FibrantObject.HoCat.iResolutionObj P
  have hQ := rightFibrations_of_isFibrant hFib Q
  have hiW : WeakEquivalence i := inferInstance
  have hi : contravariantHEquivalences S i := by
    rw [← hW]
    exact (weakEquivalence_iff i).1 hiW
  let : Mono i.left := (contravariantCofibrations_iff i).1 (hC ▸ (cofibration_iff i).1 inferInstance)
  obtain ⟨m, hm⟩ := extends_into_rightFibration_of_contravariantHEquivalence i hi hU f
  let a' := ((adj).homEquiv Q F).symm m
  have ha : (St).map i ≫ a' = ((adj).homEquiv P F).symm f := by
    dsimp only [a']
    rw [← Adjunction.homEquiv_naturality_left_symm, hm]
  have hw : WeakEquivalence ((St).map i) := (weakEquivalence_iff _).2
    (coherentStraightening_projectiveWeakEquivalence i hi)
  rw [← ha, weakEquivalence_precomp_iff, ← hm, weakEquivalence_precomp_iff]
  have h := coherentStraighteningAdjoint_pointwiseEquivalence_iff hQ F m
  rw [← contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence m hQ hU, ← hW] at h
  rw [weakEquivalence_iff m, weakEquivalence_iff a']
  exact h


omit [ModelCategory (Over S)] in
/-- The printed contravariant classes and the projective classes give a Quillen
equivalence for the literal coherent straightening and unstraightening. -/
theorem exists_coherentStraighteningQuillenEquivalence_id (S : SSet.{u}) :
    ∃ (M : ModelCategory (Over S)), letI := M
      cofibrations (Over S) = contravariantCofibrations S ∧
      weakEquivalences (Over S) = contravariantHEquivalences S ∧
      fibrations (Over S) = contravariantHFibrations S ∧
      letI := SimplicialPresheafDiagram.projectiveModelCategory (coherentRealization.obj S)
      ∃ q : IsQuillenAdjunction
        (coherentStraighteningAdjunction (𝟙 (coherentRealization.obj S))), q.WeakEquivalenceCriterion := by
  obtain ⟨M, hC, hW, hFib⟩ := exists_contravariantModelCategory S
  let := M
  exact ⟨M, hC, hW, hFib, isQuillenAdjunction_coherentStraightening_id hC hW,
    coherentStraightening_weakEquivalenceCriterion_id hC hW hFib⟩

end

end HigherToposTheory
