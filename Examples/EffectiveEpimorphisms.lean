module

import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
Witnesses for left exactness at an object (HTT Definition 6.1.4.1 and Lemma 6.1.4.3) and for
effective epimorphisms (HTT Proposition 6.2.3.7).

- In the nerve of the walking isomorphism, the edge `x₀ ⟶ x₁` joins two distinct objects. It is an
  equivalence, hence an effective epimorphism by Proposition 6.2.3.7(1).
- In the nerve of the poset `Fin 2`, the edge `0 ⟶ 1` is not an effective epimorphism. Its Čech
  nerve is the nerve of the functor sending every `[n]` to `0` and `[-1]` to `1`: the underlying
  simplicial object is constant and the augmentation square is the pullback square
  `0 = 0 ×₁ 0`. The colimit of a constant diagram at `0` is `0`, not `1`, so this Čech nerve is
  not a simplicial resolution.
- A categorical equivalence between ∞-categories is left exact at every object and preserves
  colimit diagrams. It therefore satisfies the hypotheses of Lemma 6.1.4.3 and of
  Proposition 6.2.3.7(3): it carries groupoid objects to groupoid objects and effective
  epimorphisms to effective epimorphisms.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace EffectiveEpimorphismsExamples

/-- The walking isomorphism has two distinct objects. -/
example : SSet.coherentIso.x₀.{u} ≠ SSet.coherentIso.x₁ := coherentIso_x₀_ne_x₁

/-- The isomorphism `x₀ ⟶ x₁` of the walking isomorphism is invertible in the homotopy category. -/
theorem isIso_homMk_coherentIso_hom :
    IsIso (HomotopyCategory.homMk SSet.coherentIso.hom.{u}) :=
  (isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom⟩

/-- The isomorphism `x₀ ⟶ x₁` between distinct objects is an effective epimorphism. -/
theorem isEffectiveEpimorphism_coherentIso_hom :
    IsEffectiveEpimorphism SSet.coherentIso.hom.{u} :=
  isEffectiveEpimorphism_of_isIso _ isIso_homMk_coherentIso_hom

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- A categorical equivalence of ∞-categories is left exact at every object. -/
theorem isLeftExactAt_of_categoricalEquivalences {F : C ⟶ D}
    (hF : SSet.categoricalEquivalences F) (z : C _⦋0⦌) : IsLeftExactAt F z :=
  fun q hq _ ↦ (isLimitDiagram_comp_iff_of_categoricalEquivalences hF q).2 hq

/-- Lemma 6.1.4.3 for a categorical equivalence, applied to a constant groupoid object. -/
example {F : C ⟶ D} (hF : SSet.categoricalEquivalences F) (x : C _⦋0⦌) :
    IsGroupoidObject (SSet.const x ≫ F : SimplicialObjectIn D) :=
  (isGroupoidObject_const x).comp_of_isLeftExactAt
    (isLeftExactAt_of_categoricalEquivalences hF _)

/-- Proposition 6.2.3.7(3) for a categorical equivalence. -/
theorem IsEffectiveEpimorphism.map_of_categoricalEquivalences {c d : C _⦋0⦌}
    {f : SSet.Edge c d} (hf : IsEffectiveEpimorphism f) {F : C ⟶ D}
    (hF : SSet.categoricalEquivalences F) : IsEffectiveEpimorphism (f.map F) :=
  hf.map (isLeftExactAt_of_categoricalEquivalences hF c)
    (isLeftExactAt_of_categoricalEquivalences hF d)
    (fun q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences hF q).2 hq)

/-- The image of `x₀ ⟶ x₁` under a categorical equivalence out of the walking isomorphism is an
effective epimorphism. -/
example {F : SSet.coherentIso.{u} ⟶ D} (hF : SSet.categoricalEquivalences F) :
    IsEffectiveEpimorphism (SSet.coherentIso.hom.map F) :=
  IsEffectiveEpimorphism.map_of_categoricalEquivalences isEffectiveEpimorphism_coherentIso_hom hF

/-- In particular, the identity functor of the walking isomorphism preserves it. -/
example : IsEffectiveEpimorphism (SSet.coherentIso.hom.{u}.map (𝟙 _)) :=
  IsEffectiveEpimorphism.map_of_categoricalEquivalences isEffectiveEpimorphism_coherentIso_hom
    (SSet.categoricalEquivalences.id_mem _)

/-! ### A morphism that is not an effective epimorphism -/

section NotEffective

open CategoryTheory.Limits

private abbrev PosetTwo : SSet.{0} := nerve (Fin 2)

private abbrev AugIdx := (AsSmall.{0} AugmentedSimplexCategory)ᵒᵖ

/-- The value at `[-1]` is `1`; every other value is `0`. -/
private def augmentationLevel (x : AugIdx) : Fin 2 :=
  match ULift.down x.unop with
  | WithInitial.star => 1
  | WithInitial.of _ => 0

private theorem augmentationLevel_le {x y : AugIdx} (φ : x ⟶ y) :
    augmentationLevel x ≤ augmentationLevel y := by
  obtain ⟨⟨a⟩⟩ := x
  obtain ⟨⟨b⟩⟩ := y
  cases a with
  | star =>
    cases b with
    | star => exact le_rfl
    | of m => exact (WithInitial.false_of_to_star φ.unop.down).elim
  | of m => exact Fin.zero_le (augmentationLevel _)

private def augmentationLevelFunctor : AugIdx ⥤ Fin 2 where
  obj := augmentationLevel
  map φ := homOfLE (augmentationLevel_le φ)

/-- The augmented simplicial object `[n] ↦ 0`, `[-1] ↦ 1` of `N(Fin 2)`. -/
private def levelCech : AugmentedSimplicialObjectIn PosetTwo := nerveMap augmentationLevelFunctor

/-- The edge `0 ⟶ 1` of `N(Fin 2)`. -/
private def edgeZeroOne : PosetTwo _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))

private theorem levelCech_forget : levelCech.forget = SSet.const (nerveVertex (0 : Fin 2)) := by
  apply nerve_poset_hom_ext
  intro k
  rw [AugmentedSimplicialObjectIn.forget_eq, simplicialObjectAugmentationInclusion_eq]
  let w := (nerveOpIso (AsSmall.{0} SimplexCategory)).inv.app (op ⦋0⦌) k
  let m : SimplexCategory := AsSmall.down.obj (w.obj 0).unop
  have hv : ((nerveOpIso (AsSmall.{0} SimplexCategory)).inv ≫
      nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app
        (op ⦋0⦌) k = nerveVertex (op (AsSmall.up.obj (WithInitial.of m)) : AugIdx) :=
    ComposableArrows.ext₀ rfl
  change levelCech.app _ (((nerveOpIso (AsSmall.{0} SimplexCategory)).inv ≫
      nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app
        (op ⦋0⦌) k) = _
  rw [hv]
  exact ComposableArrows.ext₀ rfl

private theorem isCechNerve_levelCech : IsCechNerve levelCech := by
  rw [isCechNerve_iff]
  refine ⟨?_, ?_⟩
  · rw [levelCech_forget]
    exact isGroupoidObject_const _
  · rw [isLimitDiagram_nerve_iff]
    have hapex : leftConeApex (augmentationPullbackSquare levelCech) = 0 := by
      have := ConcreteCategory.congr_hom (congr_app
        (augmentationPullbackSquareIndex_inl.{0} =≫ levelCech) (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)
      exact (congrArg nerveEquiv this).trans rfl
    rw [hapex]
    refine ⟨fun _ _ ↦ Fin.zero_le _, fun b hb ↦ ?_⟩
    have hmem : (0 : Fin 2) ∈ Set.range (posetNerveEval
        (simplicialJoinInr (Δ[0] : SSet.{0}) _ ≫ augmentationPullbackSquare levelCech)) := by
      refine ⟨nerveVertex (AsSmall.up.obj (WalkingCospan.left : WalkingCospan)), ?_⟩
      have := ConcreteCategory.congr_hom (congr_app
        (augmentationPullbackSquareIndex_inr.{0} =≫ levelCech) (op ⦋0⦌))
          (nerveVertex (AsSmall.up.obj (WalkingCospan.left : WalkingCospan)))
      exact (congrArg nerveEquiv this).trans rfl
    exact hb hmem

/-- The augmented simplicial object `[n] ↦ 0`, `[-1] ↦ 1` is a Čech nerve of `0 ⟶ 1`. -/
theorem isCechNerveOf_levelCech : IsCechNerveOf levelCech (SSet.Edge.mk' edgeZeroOne) := by
  refine ⟨isCechNerve_levelCech, ?_⟩
  change (nerveMap augmentationLevelFunctor).app _ augmentationEdge = edgeZeroOne
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

/-- The edge `0 ⟶ 1` of `N(Fin 2)` has a Čech nerve but is not an effective epimorphism. -/
theorem not_isEffectiveEpimorphism_edgeZeroOne :
    ¬ IsEffectiveEpimorphism (SSet.Edge.mk' edgeZeroOne) := by
  intro hf
  have hres := hf.isSimplicialResolution isCechNerveOf_levelCech
  unfold IsSimplicialResolution at hres
  rw [isColimitDiagram_nerve_iff] at hres
  have happ : rightConeApex (augmentedSimplicialObjectConeEquiv PosetTwo levelCech) = 1 := by
    have := ConcreteCategory.congr_hom (congr_app (augmentedSimplicialObjectConeEquiv_inr levelCech)
      (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
    exact (congrArg nerveEquiv this).trans rfl
  have hub : (0 : Fin 2) ∈ upperBounds (Set.range (posetNerveEval
      (simplicialJoinInl _ _ ≫ augmentedSimplicialObjectConeEquiv PosetTwo levelCech))) := by
    rintro _ ⟨k, rfl⟩
    rw [augmentedSimplicialObjectConeEquiv_inl, levelCech_forget]
    exact le_rfl
  have := hres.2 hub
  rw [happ] at this
  exact absurd this (by decide)

end NotEffective

end EffectiveEpimorphismsExamples
