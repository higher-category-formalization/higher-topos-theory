module

import HigherToposTheory.Chapter3.LeftConeStrictificationModel
import all Examples.LeftConeClassifierReduction
import all Examples.LeftConeCofinalReduction

/-! Moving (nonconstant) examples for the strictification and unstraightening
model of HTT Proposition 3.3.4.2 (`LeftConeStrictificationModel`).

1. **Concrete moving strict diagram with three inequivalent fibers.** Over the
   2-object category `I = ULift (Fin 2)` (with `0 ⟶ 1`), its left cone
   `OrdinaryLeftCone I` has three objects `apex ⟶ 0 ⟶ 1`. We define a
   contravariant diagram `movingDiagram : (OrdinaryLeftCone I)ᵒᵖ ⥤ SSet.{0}`
   taking `1 ↦ N(Discrete Empty)`, `0 ↦ N(Discrete Unit)`,
   `apex ↦ N(Discrete Bool)` (quasicategories with 0, 1, and 2 vertices). We
   verify that:
   - its contravariant nerve `leftConeStrictNerve` classifies its marked
     unstraightening `Un⁺_φ(movingDiagram)`;
   - the apex value is the 2-point discrete quasicategory while the restricted
     base diagram takes values with 1 and 0 vertices (nonconstant);
   - pulling back `Un⁺_φ(movingDiagram)` to `N(I)` recovers `Un⁺_{φ_I}` of the
     restricted diagram.

2. **Strictification of a moving Cartesian fibration over `N(I)◁`.** Pulling
   back the moving Cartesian fibration `p` over `(Δ¹)◁` from
   `Examples/LeftConeCofinalReduction.lean` along `N(I)◁ ≅ (Δ¹)◁` yields a
   moving Cartesian fibration `pNerve` over `N(I)◁` for which condition (2)
   fails. Applying `exists_leftConeStrictificationModel` produces a strict
   contravariant quasicategory diagram `F` on `OrdinaryLeftCone I` whose nerve
   is homotopic to `χ`, whose unstraightening `Un⁺_φ(F)` is Cartesian
   equivalent to `pNerve` (preserving restriction to `N(I)` and cone-point
   fiber), and for which both condition (2) and the counit criterion fail. -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace LeftConeStrictificationModelExamples

noncomputable section

private abbrev Idx : Type 0 := ULift.{0} (Fin 2)

private abbrev discNerve (A : Type 0) : SSet.{0} := nerve (Discrete A)

private abbrev discNerveFunctor : Type 0 ⥤ SSet.{0} where
  obj A := discNerve A
  map f := nerveMap (Discrete.functor fun a ↦ Discrete.mk (f a))
  map_id A := by
    have h : Discrete.functor (fun a : A ↦ Discrete.mk a) = 𝟭 (Discrete A) :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    change nerveMap (Discrete.functor fun a : A ↦ Discrete.mk a) = 𝟙 _
    rw [h]
    rfl
  map_comp {A B C} f g := by
    have h : Discrete.functor (fun a : A ↦ Discrete.mk ((f ≫ g) a)) =
        Discrete.functor (fun a : A ↦ Discrete.mk (f a)) ⋙
          Discrete.functor (fun b : B ↦ Discrete.mk (g b)) :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    change nerveMap (Discrete.functor fun a : A ↦ Discrete.mk ((f ≫ g) a)) = _
    rw [h]
    rfl

private def baseTypeOp : Idx ⥤ (Type 0)ᵒᵖ where
  obj
    | ⟨0⟩ => op Unit
    | ⟨1⟩ => op Empty
  map {x y} f :=
    match x, y, f with
    | ⟨0⟩, ⟨0⟩, _ => 𝟙 (op Unit)
    | ⟨0⟩, ⟨1⟩, _ => (↾(Empty.elim : Empty → Unit)).op
    | ⟨1⟩, ⟨1⟩, _ => 𝟙 (op Empty)
    | ⟨1⟩, ⟨0⟩, g => False.elim (by have h : (1 : Fin 2) ≤ 0 := g.down.down; omega)
  map_id x := by
    rcases x with ⟨i⟩
    fin_cases i <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨i⟩; rcases y with ⟨j⟩; rcases z with ⟨k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k
    · rfl
    · apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro a; exact Empty.elim a
    · exfalso; have h : (1 : Fin 2) ≤ 0 := g.down.down; omega
    · apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro a; exact Empty.elim a
    · exfalso; have h : (1 : Fin 2) ≤ 0 := f.down.down; omega
    · exfalso; have h : (1 : Fin 2) ≤ 0 := f.down.down; omega
    · exfalso; have h : (1 : Fin 2) ≤ 0 := g.down.down; omega
    · apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro a; exact Empty.elim a

private def coneTypeOp : OrdinaryLeftCone Idx ⥤ (Type 0)ᵒᵖ :=
  Join.mkFunctor ((Functor.const _).obj (op Bool)) baseTypeOp
    { app := fun p ↦
        match p with
        | ⟨_, ⟨0⟩⟩ => (↾(fun _ : Unit ↦ true)).op
        | ⟨_, ⟨1⟩⟩ => (↾(Empty.elim : Empty → Bool)).op
      naturality := by
        rintro ⟨u, ⟨i⟩⟩ ⟨v, ⟨j⟩⟩ ⟨_, f⟩
        fin_cases i <;> fin_cases j
        · apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro a; rfl
        · apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro a; exact Empty.elim a
        · exfalso; have h : (1 : Fin 2) ≤ 0 := f.down.down; omega
        · apply Quiver.Hom.unop_inj; apply ConcreteCategory.hom_ext; intro a; exact Empty.elim a }

/-- A nonconstant contravariant diagram `(OrdinaryLeftCone (ULift (Fin 2)))ᵒᵖ ⥤ SSet.{0}`
sending `1 ↦ N(Discrete Empty)`, `0 ↦ N(Discrete Unit)`, `apex ↦ N(Discrete Bool)`. -/
private def movingDiagram : (OrdinaryLeftCone Idx)ᵒᵖ ⥤ SSet.{0} :=
  coneTypeOp.leftOp ⋙ discNerveFunctor

private theorem movingDiagram_quasicategory (x : (OrdinaryLeftCone Idx)ᵒᵖ) :
    (movingDiagram.obj x).Quasicategory :=
  inferInstanceAs (nerve (Discrete _)).Quasicategory

-- The moving diagram has pairwise non-equivalent fibers at `apex` (2 vertices),
-- `0` (1 vertex), and `1` (0 vertices).
example :
    Nonempty (movingDiagram.obj (op (OrdinaryLeftCone.apex Idx)) _⦋0⦌ ≃ Bool) ∧
    Nonempty (movingDiagram.obj (op (Join.right (ULift.up (0 : Fin 2)))) _⦋0⦌ ≃ Unit) ∧
    IsEmpty (movingDiagram.obj (op (Join.right (ULift.up (1 : Fin 2)))) _⦋0⦌) :=
  ⟨⟨(nerveEquiv (C := Discrete Bool)).trans ⟨Discrete.as, Discrete.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩,
    ⟨(nerveEquiv (C := Discrete Unit)).trans ⟨Discrete.as, Discrete.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩,
    ⟨fun x ↦ ((nerveEquiv (C := Discrete Empty)) x).as.elim⟩⟩

-- The contravariant nerve `leftConeStrictNerve` classifies the unstraightening of
-- `movingDiagram`, evaluates at the cone point to the 2-point discrete quasicategory,
-- and restricts strictly to the base diagram on `N(ULift (Fin 2))`.
example :
    ClassifiesCartesianFibration
        (unstraighteningProjection (leftConeOrdinaryAugmentation Idx)
          (discreteNaturalMarkedPresheaf movingDiagram movingDiagram_quasicategory))
        (leftConeStrictNerve movingDiagram movingDiagram_quasicategory) ∧
      (ambientOppositeVertex
        ((uliftStdIso.{0, 1} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{1, 0}).map (simplicialLeftConePoint.app (nerve Idx)) ≫
          leftConeStrictNerve movingDiagram movingDiagram_quasicategory)).1 =
        discNerve Bool ∧
      (SSet.uliftFunctor.{1, 0}).map (simplicialLeftConeDiagram.app (nerve Idx)) ≫
          leftConeStrictNerve movingDiagram movingDiagram_quasicategory =
        strictContravariantNerve ((OrdinaryLeftCone.incl Idx).op ⋙ movingDiagram)
          (fun x ↦ movingDiagram_quasicategory ((OrdinaryLeftCone.incl Idx).op.obj x)) :=
  ⟨classifiesCartesianFibration_leftConeUnstraightening movingDiagram movingDiagram_quasicategory,
    congrArg Subtype.val (leftConeStrictNerve_apex movingDiagram movingDiagram_quasicategory),
    leftConeStrictNerve_diagram movingDiagram movingDiagram_quasicategory⟩

-- Pulling back the moving family `p` over `(Δ¹)◁` from `Examples/LeftConeCofinalReduction.lean`
-- along `(stdSimplex.isoNerve 1).inv◁ : N(ULift (Fin 2))◁ ≅ (Δ¹)◁` gives a moving Cartesian
-- fibration over `N(ULift (Fin 2))◁` for which `exists_leftConeStrictificationModel` yields a
-- strict model where condition (2) and its counit reformulation both fail.
private abbrev baseIso : nerve Idx ≅ (Δ[1] : SSet.{0}) := (stdSimplex.isoNerve.{0} 1).symm

private abbrev pNerve :
    pullback LeftConeCofinalReductionExamples.p (simplicialLeftConeFunctor.map baseIso.hom) ⟶
      simplicialLeftCone (nerve Idx) :=
  pullback.snd LeftConeCofinalReductionExamples.p (simplicialLeftConeFunctor.map baseIso.hom)

private theorem hpNerve : IsCartesianFibration pNerve :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    LeftConeCofinalReductionExamples.hp

example :
    ∃ (χ : (SSet.uliftFunctor.{1, 0}).obj (simplicialLeftCone (nerve Idx)) ⟶
        ambientOppositeCatInfinity.{0})
      (F : (OrdinaryLeftCone Idx)ᵒᵖ ⥤ SSet.{0}) (hF : ∀ x, (F.obj x).Quasicategory),
      let R := discreteNaturalMarkedPresheaf F hF
      let φ := leftConeOrdinaryAugmentation Idx
      let q := unstraighteningProjection φ R
      let hq : IsCartesianFibration q :=
        isCartesianFibration_unstraightening φ R (discreteNaturalMarkedPresheaf_isNaturallyMarked F hF)
      ClassifiesCartesianFibration pNerve χ ∧
      AreHomotopic χ (leftConeStrictNerve F hF) ∧
      CartesianFibrationsEquivalent pNerve q ∧
      ¬ IsCartesianEquivalence (leftConeRestrictionInclusion q hq) ∧
      ¬ IsCartesianEquivalence
          ((Over.mapPullbackAdj (sharp.map (simplicialLeftConeDiagram.app (nerve Idx)))).counit.app
            ((coherentMarkedUnstraighteningFunctor φ).obj R)) := by
  obtain ⟨χ, hχ⟩ := exists_classifiesCartesianFibration hpNerve
  obtain ⟨F, hF, hHom, _, hEquiv, _, _, hCond2, hCounit, _, _, _⟩ :=
    exists_leftConeStrictificationModel pNerve hpNerve χ hχ
  have hNotP : ¬ IsCartesianEquivalence (leftConeRestrictionInclusion
      LeftConeCofinalReductionExamples.p LeftConeCofinalReductionExamples.hp) := by
    rw [isCartesianEquivalence_leftConeRestrictionInclusion_iff]
    intro h
    exact LeftConeCofinalReductionExamples.not_three_p'
      ((absoluteCartesianEquivalences_leftConeBase_iff_of_isLeftCofinal
        LeftConeCofinalReductionExamples.g isLeftCofinal_initialEndpoint
        LeftConeCofinalReductionExamples.p LeftConeCofinalReductionExamples.hp
        (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
        (IsPullback.of_hasPullback _ _)).1 h)
  have hBaseCof : IsLeftCofinal baseIso.hom :=
    (isLeftCofinal_iff_isCofinal_opFunctor _).2 (isCofinal_of_isIso _)
  have hNotPNerve : ¬ IsCartesianEquivalence (leftConeRestrictionInclusion pNerve hpNerve) := by
    rw [isCartesianEquivalence_leftConeRestrictionInclusion_iff]
    intro h
    apply hNotP
    rw [isCartesianEquivalence_leftConeRestrictionInclusion_iff]
    exact (absoluteCartesianEquivalences_leftConeBase_iff_of_isLeftCofinal
      baseIso.hom hBaseCof
      LeftConeCofinalReductionExamples.p LeftConeCofinalReductionExamples.hp
      (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      (IsPullback.of_hasPullback _ _)).2 h
  exact ⟨χ, F, hF, hχ, hHom, hEquiv, fun h ↦ hNotPNerve (hCond2.2 h),
    fun h ↦ hNotPNerve (hCond2.2 (hCounit.2 h))⟩

end

end LeftConeStrictificationModelExamples
