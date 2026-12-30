module

import HigherToposTheory.Chapter1.ReedyMeetMonoid
import HigherToposTheory.Chapter4.StrictificationAdjoinArrows
import HigherToposTheory.Chapter4.KanQuillenConeMappingTests
import HigherToposTheory.Chapter1.SpacesComponents
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Two commuting idempotents on the weighted diagram

The two generators retain different coordinates of a two-bit label.
Splitting the indexing idempotents lets the Reedy factorization preserve the
commuting relation and the distinct actions on components.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet MonoidalClosed
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.OrdinaryCofibrantStrictification

namespace HigherToposTheory.Examples.StrictificationReedyCompletion

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} := enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _

private abbrev Mask := Finset (Fin 2)

local instance : Monoid Mask where
  one := Finset.univ
  mul := (· ∩ ·)
  one_mul := Finset.univ_inter
  mul_one := Finset.inter_univ
  mul_assoc := Finset.inter_assoc

private abbrev I := SingleObj Mask
private abbrev star : I := SingleObj.star Mask
private abbrev first : star ⟶ star := ({0} : Mask)
private abbrev second : star ⟶ star := ({1} : Mask)
private abbrev Label := Fin 2 → Bool
private abbrev Space := (discreteKan Label).obj

private def underlyingMask {x y : I} (f : x ⟶ y) : Mask := f

private def retain (m : Mask) (x : Label) (k : Fin 2) : Bool := decide (k ∈ m) && x k

private def retainMap (m : Mask) : Space ⟶ Space where
  app _ := ↾retain m
  naturality _ _ _ := rfl

private def seed : I ⥤ SSet.{0} where
  obj _ := Space
  map e := retainMap e
  map_id _ := by
    ext d x
    funext k
    change (decide (k ∈ (Finset.univ : Mask)) && x k) = x k
    simp
  map_comp m n := by
    ext d x
    funext k
    change (decide (k ∈ underlyingMask n ∩ underlyingMask m) && x k) =
      (decide (k ∈ underlyingMask n) && (decide (k ∈ underlyingMask m) && x k))
    by_cases hm : k ∈ underlyingMask m <;> by_cases hn : k ∈ underlyingMask n <;>
      simp [Finset.mem_inter, hm, hn]

private abbrev augmentation := coherentRealizationOrdinaryAugmentation I

private abbrev coherent :=
  (restriction SSet.{0} augmentation).obj (EnrichedFunctorCategory.of (DiscreteIndex.enrich seed))

private theorem coherentCofibrant (x : coherentRealization.obj (nerve I)) :
    IsCofibrant (coherent.toEnrichedFunctor.obj x) :=
  (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance

private def weighted : Result coherent :=
  strictification kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    coherent coherentCofibrant

private def chosen := weakFibrantDiagramReplacement isSimplicialModelCategory_kanQuillen weighted.strict

private theorem distinctActions :
    π₀Functor.map (seed.map first) ≠ π₀Functor.map (seed.map second) := by
  intro h
  let x : Label := fun _ ↦ true
  have hv := ConcreteCategory.congr_hom h (π₀.mk (X := Space) x)
  change π₀.mk (X := Space) (retain first x) = π₀.mk (X := Space) (retain second x) at hv
  have hw := congrFun (congrArg (π₀DiscreteKanEquiv Label) hv) 0
  exact Bool.false_ne_true hw.symm

private theorem actions_eq_iff_of_weak {J : Type} [SmallCategory J] {D E : J ⥤ SSet.{0}}
    {j : J} (h : D ⟶ E) (first second : j ⟶ j) (hw : WeakEquivalence (h.app j)) :
    π₀Functor.map (D.map first) = π₀Functor.map (D.map second) ↔
      π₀Functor.map (E.map first) = π₀Functor.map (E.map second) := by
  let := simplicialGeometricWeakEquivalences_invertedBy_components (h.app j)
    ((weakEquivalence_iff _).1 hw)
  have hnat (m : j ⟶ j) := congrArg (fun f ↦ π₀Functor.map f) (h.naturality m)
  have hfirst := hnat first
  have hsecond := hnat second
  rw [Functor.map_comp, Functor.map_comp] at hfirst hsecond
  constructor
  · intro he
    apply (cancel_epi (π₀Functor.map (h.app j))).1
    rw [← hfirst, ← hsecond, he]
  · intro he
    apply (cancel_mono (π₀Functor.map (h.app j))).1
    rw [hfirst, hsecond, he]

private theorem commute : first ≫ second = second ≫ first := by
  change underlyingMask second ∩ underlyingMask first = underlyingMask first ∩ underlyingMask second
  exact Finset.inter_comm _ _

/-- The actual weighted comparison factors in the original model with
strictly commuting idempotents whose actions on components are distinct. -/
theorem weightedCommutingIdempotents_has_bifibrantFactorization :
    ∃ (Q : I ⥤ SSet.{0}) (i : weighted.strict ⟶ Q) (p : Q ⟶ chosen.target),
      i ≫ p = chosen.η ∧
      (∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j) ∧
        trivialCofibrations SSet.{0} (i.app j) ∧ trivialFibrations SSet.{0} (p.app j)) ∧
      Q.map first ≫ Q.map second = Q.map second ≫ Q.map first ∧
      (∀ m : star ⟶ star, Q.map m ≫ Q.map m = Q.map m) ∧
      π₀Functor.map (Q.map first) ≠ π₀Functor.map (Q.map second) := by
  obtain ⟨Q, i, p, fac, h⟩ := ReedyCategory.exists_pointwiseFactorization_of_karoubi
    (ReedyCategory.meetMonoidKaroubi_hasTrivialEndomorphisms
      (M := Mask) (fun _ _ ↦ rfl)) chosen.η
  obtain ⟨q, hq⟩ := OrdinaryWeightedCofibrantCover.strictification_exists_weakCover seed
    (𝟙 coherent) kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    coherentCofibrant (fun x ↦ by rw [component_id]; infer_instance)
  refine ⟨Q, i, p, fac, ?_, ?_, ?_, fun he ↦ distinctActions ((actions_eq_iff_of_weak q first second (hq star)).1 ?_)⟩
  · intro j
    let := weighted.cofibrant j
    let := chosen.fibrant j
    let := chosen.weakEquivalence j
    let htc := (mem_trivialCofibrations_iff _).1 (h j).1
    let := htc.1
    let := htc.2
    let := (h j).2
    exact ⟨isCofibrant_of_cofibration (i.app j), isFibrant_of_fibration (p.app j), (h j).1,
      (fibration_iff _).1 (h j).2,
      (weakEquivalence_iff _).1 (weakEquivalence_of_precomp_of_fac (NatTrans.congr_app fac j))⟩
  · rw [← Q.map_comp, ← Q.map_comp, commute]
  · intro m
    have hm : m ≫ m = m := by
      change underlyingMask m ∩ underlyingMask m = underlyingMask m
      exact Finset.inter_self _
    rw [← Q.map_comp, hm]
  · exact (actions_eq_iff_of_weak i first second ((mem_trivialCofibrations_iff _).1 (h star).1).2).2 he

private abbrev NewEdges : I → I → Type := fun _ _ ↦ PUnit
private abbrev Extended := AdjoinArrows NewEdges
private abbrev includeBase := AdjoinArrows.of NewEdges
private abbrev extendedStar := includeBase.obj star
private abbrev oldFirst := includeBase.map first
private abbrev oldSecond := includeBase.map second
private abbrev newLoop : extendedStar ⟶ extendedStar :=
  AdjoinArrows.edge NewEdges (x := star) (y := star) PUnit.unit

private def flipBits : Space ⟶ Space where
  app _ := ↾fun x k ↦ !x k
  naturality _ _ _ := rfl

private def extendedSeed : Extended ⥤ SSet.{0} :=
  AdjoinArrows.lift NewEdges seed (fun _ ↦ flipBits)

private abbrev extendedAugmentation := coherentRealizationOrdinaryAugmentation Extended
private abbrev extendedCoherent :=
  (restriction SSet.{0} extendedAugmentation).obj
    (EnrichedFunctorCategory.of (DiscreteIndex.enrich extendedSeed))

private theorem extendedCoherentCofibrant (x : coherentRealization.obj (nerve Extended)) :
    IsCofibrant (extendedCoherent.toEnrichedFunctor.obj x) :=
  (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance

private def extendedWeighted : Result extendedCoherent :=
  strictification kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    extendedCoherent extendedCoherentCofibrant

private def extendedChosen :=
  weakFibrantDiagramReplacement isSimplicialModelCategory_kanQuillen extendedWeighted.strict

private theorem oldCommute : oldFirst ≫ oldSecond = oldSecond ≫ oldFirst := by
  rw [← includeBase.map_comp, ← includeBase.map_comp, commute]

private theorem newMoves :
    π₀Functor.map (extendedSeed.map (oldFirst ≫ newLoop)) ≠
      π₀Functor.map (extendedSeed.map (newLoop ≫ oldFirst)) := by
  intro h
  simp only [Functor.map_comp, extendedSeed, oldFirst, newLoop] at h
  let x : Label := fun _ ↦ false
  have hv := ConcreteCategory.congr_hom h (π₀.mk (X := Space) x)
  let left : Label := fun k ↦ !(retain first x k)
  let right : Label := retain first (fun k ↦ !x k)
  change π₀.mk (X := Space) left = π₀.mk (X := Space) right at hv
  have hw := congrFun (congrArg (π₀DiscreteKanEquiv Label) hv) 1
  exact Bool.false_ne_true hw.symm

/-- A freely added generator acts on the actual weighted comparison alongside
two commuting idempotents. The old relation holds strictly and the new
generator has a distinct action on components on either side of the first
old generator. -/
theorem weightedIdempotentsWithLoop_has_bifibrantFactorization :
    ∃ (Q : Extended ⥤ SSet.{0}) (i : extendedWeighted.strict ⟶ Q) (p : Q ⟶ extendedChosen.target),
      i ≫ p = extendedChosen.η ∧
      (∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j) ∧
        trivialCofibrations SSet.{0} (i.app j) ∧ Fibration (p.app j)) ∧
      Q.map oldFirst ≫ Q.map oldSecond = Q.map oldSecond ≫ Q.map oldFirst ∧
      π₀Functor.map (Q.map (oldFirst ≫ newLoop)) ≠
        π₀Functor.map (Q.map (newLoop ≫ oldFirst)) := by
  obtain ⟨Q₀, a, b, fac₀, h₀⟩ := ReedyCategory.exists_pointwiseFactorization_of_karoubi
    (ReedyCategory.meetMonoidKaroubi_hasTrivialEndomorphisms (M := Mask) (fun _ _ ↦ rfl))
    (Functor.whiskerLeft includeBase extendedChosen.η)
  obtain ⟨Q, i, p, fac, h⟩ := AdjoinArrows.exists_extendFactorization NewEdges
    extendedChosen.η a b fac₀ (fun j ↦ (h₀ j).1) (fun j ↦ (h₀ j).2)
  obtain ⟨q, hq⟩ := OrdinaryWeightedCofibrantCover.strictification_exists_weakCover extendedSeed
    (𝟙 extendedCoherent) kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    extendedCoherentCofibrant (fun x ↦ by rw [component_id]; infer_instance)
  refine ⟨Q, i, p, fac, ?_, ?_, fun he ↦ newMoves ?_⟩
  · intro j
    let := extendedWeighted.cofibrant j
    let := extendedChosen.fibrant j
    let := ((mem_trivialCofibrations_iff _).1 (h j).1).1
    let := (h j).2
    exact ⟨isCofibrant_of_cofibration (i.app j), isFibrant_of_fibration (p.app j), h j⟩
  · rw [← Q.map_comp, ← Q.map_comp, oldCommute]
  · have hi := ((mem_trivialCofibrations_iff _).1 (h extendedStar).1).2
    exact (actions_eq_iff_of_weak q _ _ (hq extendedStar)).1
      ((actions_eq_iff_of_weak i _ _ hi).2 he)

end

end HigherToposTheory.Examples.StrictificationReedyCompletion
