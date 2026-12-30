module

import HigherToposTheory.Chapter1.FiniteShiftChains
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter4.StrictificationReedyCompletion
import HigherToposTheory.Chapter4.KanQuillenConeMappingTests

/-!
# A nilpotent action on the actual weighted diagram

On the three labels of the height-two chain, the shift sends `2` to `1`
and `1` to `0`. The actual weighted comparison has a strict bifibrant
factorization in which the third and second powers agree, and the first
and second powers act differently on connected components.
-/

open CategoryTheory CategoryTheory.Idempotents Limits HomotopicalAlgebra MorphismProperty SSet MonoidalClosed
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.OrdinaryCofibrantStrictification

namespace HigherToposTheory.Examples.StrictificationNilpotent

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} := enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _

private abbrev inclusion := FiniteShiftChain.topInclusion 2
private abbrev I := (ObjectProperty.ofObj (fun _ : Unit ↦ FiniteShiftChain.top 2)).FullSubcategory
private abbrev top : I := ⟨FiniteShiftChain.top 2, ⟨()⟩⟩

private abbrev shift : top ⟶ top := ObjectProperty.homMk ⟨1, by decide, by decide⟩

private theorem shiftCube : (shift ≫ shift) ≫ shift = shift ≫ shift := by
  apply inclusion.map_injective
  exact FiniteShiftChain.Hom.ext rfl

private abbrev seed : I ⥤ SSet.{0} :=
  inclusion ⋙ FiniteShiftChain.points 2 ⋙ SimplicialObject.const (Type 0)

private abbrev Space := (discreteKan (Fin 3)).obj

private theorem shiftMoves :
    π₀Functor.map (seed.map shift) ≠ π₀Functor.map (seed.map (shift ≫ shift)) := by
  intro h
  have hv := ConcreteCategory.congr_hom h (π₀.mk (X := Space) (2 : Fin 3))
  change π₀.mk (X := Space) (1 : Fin 3) = π₀.mk (X := Space) (0 : Fin 3) at hv
  exact (by decide : (1 : Fin 3) ≠ 0) (congrArg (π₀DiscreteKanEquiv (Fin 3)) hv)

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

/-- The shift on three labels has a strict bifibrant factorization of its
actual weighted comparison that preserves the cubic relation and the
distinction between its first and second powers on components. -/
theorem weightedShift_has_bifibrantFactorization :
    ∃ (Q : I ⥤ SSet.{0}) (i : weighted.strict ⟶ Q) (p : Q ⟶ chosen.target),
      i ≫ p = chosen.η ∧
      (∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j) ∧
        trivialCofibrations SSet.{0} (i.app j) ∧ Fibration (p.app j)) ∧
      (Q.map shift ≫ Q.map shift) ≫ Q.map shift = Q.map shift ≫ Q.map shift ∧
      π₀Functor.map (Q.map shift) ≠ π₀Functor.map (Q.map (shift ≫ shift)) := by
  obtain ⟨Q, i, p, fac, h⟩ := ReedyCategory.exists_pointwiseFactorization_of_fully_faithful
    inclusion (FiniteShiftChain.reedy_hasTrivialEndomorphisms 2) chosen.η
  obtain ⟨q, hq⟩ := OrdinaryWeightedCofibrantCover.strictification_exists_weakCover seed
    (𝟙 coherent) kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    coherentCofibrant (fun x ↦ by rw [component_id]; infer_instance)
  refine ⟨Q, i, p, fac, ?_, ?_, ?_⟩
  · intro j
    let := weighted.cofibrant j
    let := chosen.fibrant j
    let := ((mem_trivialCofibrations_iff _).1 (h j).1).1
    let := (h j).2
    exact ⟨isCofibrant_of_cofibration (i.app j), isFibrant_of_fibration (p.app j), h j⟩
  · rw [← Q.map_comp, ← Q.map_comp, shiftCube]
  · intro he
    let hi := ((mem_trivialCofibrations_iff _).1 (h top).1).2
    let := simplicialGeometricWeakEquivalences_invertedBy_components (i.app top)
      ((weakEquivalence_iff _).1 hi)
    let := simplicialGeometricWeakEquivalences_invertedBy_components (q.app top)
      ((weakEquivalence_iff _).1 (hq top))
    have naturality {D E : I ⥤ SSet.{0}} (a : D ⟶ E) (u : top ⟶ top) :
        π₀Functor.map (D.map u) ≫ π₀Functor.map (a.app top) =
          π₀Functor.map (a.app top) ≫ π₀Functor.map (E.map u) := by
      simp only [← π₀Functor.map_comp, a.naturality]
    have ni := naturality i shift
    have ni₂ := naturality i (shift ≫ shift)
    have hweighted : π₀Functor.map (weighted.strict.map shift) =
        π₀Functor.map (weighted.strict.map (shift ≫ shift)) := by
      apply (cancel_mono (π₀Functor.map (i.app top))).1
      rw [ni, ni₂, he]
    have nq := naturality q shift
    have nq₂ := naturality q (shift ≫ shift)
    apply shiftMoves
    apply (cancel_epi (π₀Functor.map (q.app top))).1
    rw [← nq, ← nq₂]
    exact congrArg (fun f ↦ f ≫ π₀Functor.map (q.app top)) hweighted

private theorem allTop (x : I) : x = top := by
  apply ObjectProperty.FullSubcategory.ext
  obtain ⟨_, e⟩ := (ObjectProperty.ofObj_iff _ x.obj).1 x.property
  exact e.symm

private theorem topHeight (x : I) : (inclusion.obj x).height.val = 2 := by
  rw [allTop x]
  rfl

private abbrev value {x y : I} (f : x ⟶ y) := (inclusion.map f).value

private theorem value_comp {x y z : I} (f : x ⟶ y) (g : y ⟶ z) :
    value (f ≫ g) = value f + value g - 2 := by
  unfold value
  rw [inclusion.map_comp, FiniteShiftChain.comp_value, topHeight]

/-- The nonidempotent shift cannot be factored by a Reedy pair in the Karoubi
completion of its own one-object index. The shift-chain embedding provides
an additional object through which the shift can factor. -/
theorem nilpotentIndex_has_noReedyKaroubi (R : ReedyCategory (Karoubi I)) :
    ¬ R.HasTrivialEndomorphisms := by
  intro hR
  let T := (toKaroubi I).obj top
  let s : T ⟶ T := (toKaroubi I).map shift
  let := R.factorizationSystem.hasFactorization
  obtain ⟨⟨P, i, p, fac, hi, hp⟩⟩ := HasFactorization.nonempty_mapFactorizationData
    (W₁ := R.left) (W₂ := R.right) s
  have bounded {x y : I} (f : x ⟶ y) : value f ≤ 2 := by
    have h := (inclusion.map f).le_target
    rwa [topHeight] at h
  have hp_bound := bounded P.p
  have hp_idem := congrArg (fun f ↦ value f) P.idem
  rw [value_comp] at hp_idem
  have hp_cases : value P.p = 0 ∨ value P.p = 2 := by omega
  have hs : value i.f + value p.f - 2 = 1 := by
    have hf := congrArg (fun f ↦ value f.f) fac
    change value (i.f ≫ p.f) = 1 at hf
    rwa [value_comp] at hf
  rcases hp_cases with hzero | htwo
  · have hz := congrArg (fun f ↦ value f) (Karoubi.comp_p i)
    rw [value_comp, hzero] at hz
    have hbound := bounded p.f
    omega
  · have e : P.X = T.X := allTop P.X
    have hId : P.p = 𝟙 P.X := by
      apply inclusion.map_injective
      apply FiniteShiftChain.Hom.ext
      change value P.p = value (𝟙 P.X)
      rw [htwo]
      unfold value
      rw [inclusion.map_id, FiniteShiftChain.id_value, topHeight]
    have hP : P = T := Karoubi.ext e (by
      change P.p ≫ eqToHom e = eqToHom e ≫ 𝟙 top
      rw [hId, Category.id_comp]
      exact (Category.comp_id (eqToHom e)).symm)
    subst P
    rw [hR.left_eq_id i hi, hR.right_eq_id p hp, Category.id_comp] at fac
    have hfalse := congrArg (fun f ↦ value f.f) fac
    change (2 : ℕ) = 1 at hfalse
    omega

end

end HigherToposTheory.Examples.StrictificationNilpotent
