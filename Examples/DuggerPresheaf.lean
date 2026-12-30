module

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerSmallTargets
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The representable frames give the projective presheaf model back

For bisimplicial sets the frame distinguishes both pairs of vertex
inclusions, and the degree-one projection is a weak equivalence but
not a monomorphism. The generator tests and homotopy density hold for every
small indexing category, without any hypothesis on the frames.
-/

open CategoryTheory HomotopicalAlgebra Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open HigherToposTheory.WeakExponentialLimit.Dugger

universe u

namespace DuggerPresheafExample

noncomputable section

open SimplexCategory CategoryTheory.Prod in
private theorem distinctFaces :
    let F := representableFrame SimplexCategory
    F.map (δ (0 : Fin 2) ×ₘ 𝟙 (mk 0)) ≠ F.map (δ (1 : Fin 2) ×ₘ 𝟙 (mk 0)) ∧
    F.map (𝟙 (mk 0) ×ₘ δ (0 : Fin 2)) ≠ F.map (𝟙 (mk 0) ×ₘ δ (1 : Fin 2)) := by
  let F := representableFrame SimplexCategory
  have : F.Faithful := by unfold F representableFrame; infer_instance
  constructor
  · intro h
    exact zero_ne_one (δ_injective (congrArg Prod.fst (F.map_injective h)))
  · intro h
    exact zero_ne_one (δ_injective (congrArg Prod.snd (F.map_injective h)))

variable (C : Type u) [SmallCategory C]

local notation "F" => representableFrame C

private def realizationIsoId : realization F ≅ 𝟭 (Cᵒᵖ ⥤ SSet.{u}) :=
  realizationIso (𝟭 (Cᵒᵖ ⥤ SSet.{u}))

private theorem map_iff (W : MorphismProperty (Cᵒᵖ ⥤ SSet.{u})) [W.RespectsIso]
    {X Y : (Cᵒᵖ ⥤ SSet.{u})} (f : X ⟶ Y) : W ((realization F).map f) ↔ W f :=
  W.arrow_mk_iso_iff (Arrow.isoMk ((realizationIsoId C).app X)
    ((realizationIsoId C).app Y) ((realizationIsoId C).hom.naturality f).symm)

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

private theorem quillen : IsQuillenAdjunction (adjunction F) where
  map_cofibration _ _ f h := (map_iff C (cofibrations (Cᵒᵖ ⥤ SSet.{u})) f).2 h
  map_trivialCofibration _ _ f h := (map_iff C (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) f).2 h

private theorem frameTests :
    (∀ (c : C) ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.I i →
      cofibrations (Cᵒᵖ ⥤ SSet.{u}) ((fiberRealization F c).map i)) ∧
    (∀ (c : C) ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.J i →
      trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}) ((fiberRealization F c).map i)) :=
  (isQuillenAdjunction_iff F).1 (quillen C)

open SimplexCategory CategoryTheory.Prod in
private theorem movingProjection :
    let G := representableFrame SimplexCategory
    let p := G.map (𝟙 (mk 0) ×ₘ isTerminalZero.from (mk 1))
    WeakEquivalence p ∧ ¬ Mono p := by
  let G := representableFrame SimplexCategory
  let p := G.map (𝟙 (mk 0) ×ₘ isTerminalZero.from (mk 1))
  refine ⟨((isQuillenAdjunction_iff_frames G).1 (quillen SimplexCategory)).2 (mk 0) 1, ?_⟩
  intro hp
  apply distinctFaces.2
  apply (cancel_mono p).1
  unfold p
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg G.map (CategoryTheory.Prod.hom_ext rfl (isTerminalZero.hom_ext _ _))

private theorem counit_weakEquivalence {P X : Cᵒᵖ ⥤ SSet.{u}} (p : P ⟶ (singular F).obj X)
    (hp : trivialFibrations _ p) : WeakEquivalence (derivedCounit F p) := by
  let : (realization F).IsEquivalence := Functor.isEquivalence_of_iso (realizationIsoId C).symm
  rw [derivedCounit, Adjunction.homEquiv_counit, weakEquivalence_postcomp_iff,
    weakEquivalence_iff, map_iff C (weakEquivalences _)]
  exact hp.2

private theorem detects {A B : Cᵒᵖ ⥤ SSet.{u}} (f : A ⟶ B)
    (h : trivialFibrations _ ((singular F).map f)) : WeakEquivalence f := by
  let : (realization F).IsEquivalence := Functor.isEquivalence_of_iso (realizationIsoId C).symm
  let ε := (adjunction F).counit
  rw [weakEquivalence_iff]
  exact ((weakEquivalences _).arrow_mk_iso_iff (Arrow.isoMk (asIso (ε.app A))
    (asIso (ε.app B)) (ε.naturality f).symm)).1 ((map_iff C (weakEquivalences _) _).2 h.2)

/-- The positive boundary tests hold for the actual fibration factor,
including for the moving bisimplicial representables above. -/
private theorem positive {P X : Cᵒᵖ ⥤ SSet.{u}} [IsFibrant X] (p : P ⟶ (singular F).obj X)
    (hp : trivialFibrations _ p) :
    let d := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
      (derivedCounit F p)
    ∀ (c : C) (n : ℕ), HasLiftingProperty (boundary (n + 1)).ι
      (((singular F).map d.p).app (op c)) := by
  let d := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
    (derivedCounit F p)
  let : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
  let : Fibration d.p := (fibration_iff _).2 d.hp
  exact (derivedCounit_iff_positive F (quillen C) (fun _ _ _ f _ ↦ detects C f)
    p hp d.i d.p d.fac).1 (counit_weakEquivalence C p hp)

private theorem dense : HomotopyDense F := by
  refine (homotopyDense_iff_positive F (quillen C)).2 ⟨fun _ _ _ f _ ↦ detects C f, ?_⟩
  intro X _
  let d := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
    (Limits.initial.to ((singular F).obj X))
  exact positive C d.p d.hp

/-- In particular the new small-target criterion recovers density on
bisimplicial sets, with no hypothesis on the chosen small family. -/
private theorem denseViaSmallTargets : HomotopyDense F := by
  let := projectiveLocallyPresentable C
  let := smallBoundary.{u}
  let : MorphismProperty.IsSmall.{u} modelCategoryQuillen.J.{u} := by
    let : Small.{u} ℕ := small_lift.{0,0,u} _
    let (n : ℕ) : Small.{u} (Fin (n + 2)) := small_lift.{0,0,u} _
    unfold modelCategoryQuillen.J
    infer_instance
  have hJ : (projectiveGenerators Cᵒᵖ modelCategoryQuillen.J.{u}).rlp =
      fibrations (Cᵒᵖ ⥤ SSet.{u}) := by
    rw [projectiveGenerators_rlp, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  obtain ⟨ι, A, _, ht⟩ := exists_small_densityTargets F (projectiveBoundary_rlp C) hJ (quillen C)
  apply ht.2
  intro i p
  exact counit_weakEquivalence C p.p p.hp

end

end DuggerPresheafExample
