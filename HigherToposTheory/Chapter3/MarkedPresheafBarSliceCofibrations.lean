module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFactorizationColimits
public import HigherToposTheory.Chapter3.MarkedPresheafBarObjectNerveComparison
public import HigherToposTheory.Chapter3.MarkedPresheafBarWalkingNerveComparison
import all HigherToposTheory.Chapter3.MarkedPresheafBarObjectNerveComparison
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseWalking
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.IsDiscrete
import Mathlib.CategoryTheory.LiftingProperties.Over

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev bergnerGeneratorArrow (n : Option ℕ) : Arrow (SmallSimplicialCategory.{u}) :=
  match n with
  | .none => Arrow.mk JoyalBergner.objectGenerator
  | .some m => Arrow.mk (walkingSimplicialArrow.map (boundary m).ι)

private abbrev bergnerGeneratorOverArrow (D : SmallSimplicialCategory.{u}) (n : Option ℕ)
    (q : (bergnerGeneratorArrow n).right ⟶ D) :
    Over.mk ((bergnerGeneratorArrow n).hom ≫ q) ⟶ Over.mk q :=
  Over.homMk (bergnerGeneratorArrow n).hom rfl

private def bergnerGeneratorsOver (D : SmallSimplicialCategory.{u}) : MorphismProperty (Over D) :=
  ofHoms fun q : Σ n, (bergnerGeneratorArrow n).right ⟶ D ↦ bergnerGeneratorOverArrow D q.1 q.2

private instance (D : SmallSimplicialCategory.{u}) : IsSmall.{u} (bergnerGeneratorsOver D) := by
  unfold bergnerGeneratorsOver
  exact isSmall_ofHoms _

private theorem bergnerGeneratorsOver_rlp_iff {D : SmallSimplicialCategory.{u}} {A B : Over D}
    (p : A ⟶ B) : (bergnerGeneratorsOver D).rlp p ↔ JoyalBergner.bergnerGenerators.rlp p.left := by
  constructor
  · intro hp X Y i hi
    have aux (n : Option ℕ) :
        HasLiftingProperty (bergnerGeneratorArrow n).hom p.left := by
      refine ⟨fun {a b} sq ↦ ?_⟩
      let i := (bergnerGeneratorArrow n).hom
      let q := b ≫ B.hom
      have ha : a ≫ A.hom = i ≫ q := by rw [← Over.w p, reassoc_of% sq.w]
      let j := bergnerGeneratorOverArrow D n q
      have := hp j (ofHoms.mk (⟨n, q⟩ : Σ n, (bergnerGeneratorArrow n).right ⟶ D))
      have sq' : CommSq (Over.homMk a ha : Over.mk (i ≫ q) ⟶ A) j p
          (Over.homMk b rfl : Over.mk q ⟶ B) := ⟨Over.OverMorphism.ext sq.w⟩
      exact ⟨⟨sq'.lift.left, congrArg CommaMorphism.left sq'.fac_left,
        congrArg CommaMorphism.left sq'.fac_right⟩⟩
    cases hi with
    | object => exact aux none
    | homBoundary n => exact aux (some n)
  · intro hp
    rintro _ _ _ ⟨⟨n, q⟩⟩
    have h (n : Option ℕ) : JoyalBergner.bergnerGenerators (bergnerGeneratorArrow n).hom := by
      cases n with
      | none => exact .object
      | some n => exact .homBoundary n
    let : HasLiftingProperty (bergnerGeneratorOverArrow D n q).left p.left :=
      hp (bergnerGeneratorArrow n).hom (h n)
    exact HasLiftingProperty.over (bergnerGeneratorOverArrow D n q) p

private theorem isLocallyPresentable_bergnerSlice (D : SmallSimplicialCategory.{u}) :
    IsLocallyPresentable.{u} (Over D) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let := JoyalBergner.isLocallyFinitelyPresentable_smallSimplicialCategory.{u}
  let : IsCardinalAccessibleCategory (Over D) Cardinal.aleph0.{u} :=
    Comma.isCardinalAccessibleCategory (𝟭 SmallSimplicialCategory.{u}) (Functor.fromPUnit D) _
  exact ⟨Cardinal.aleph0, inferInstance, {}⟩

private theorem weakSaturation_bergnerGeneratorsOver_of_left
    {D : SmallSimplicialCategory.{u}} {A B : Over D} (f : A ⟶ B)
    (hf : weakSaturation.{u} JoyalBergner.bergnerGenerators f.left) :
    weakSaturation.{u} (bergnerGeneratorsOver D) f := by
  let := isLocallyPresentable_bergnerSlice D
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  intro X Y p hp
  let := JoyalBergner.isLocallyPresentable_smallSimplicialCategory.{u}
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable] at hf
  let := hf p.left ((bergnerGeneratorsOver_rlp_iff p).1 hp)
  exact HasLiftingProperty.over f p

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D)
  (x : D) (d : SimplexCategoryᵒᵖ) (v : (F.diagram.presheaf.value x).obj d)

private abbrev sliceLabelDegree :
    SmallSimplicialCategory.{u} ⥤ Cat.{u, u} :=
  degreewiseCategories ⋙ (CategoryTheory.evaluation _ _).obj d

private theorem preservesColimitsOfSize_postDegree (D : SmallSimplicialCategory.{u}) (d : SimplexCategoryᵒᵖ) :
    PreservesColimitsOfSize.{u, u} (Over.post (X := D) (sliceLabelDegree d)) := by
  let P := Over.post (X := D) (sliceLabelDegree d)
  let Q := Over.forget (degreeCat D d)
  let : PreservesColimitsOfSize.{u, u} (P ⋙ Q) :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (Over.forget D ⋙ sliceLabelDegree d))
  exact preservesColimits_of_reflects_of_preserves P Q

/-- Over the original full simplicial label, take the discrete
enrichment of the relative factorization at one fixed evaluated simplex. -/
@[expose, reducible] def discreteDegreeFactorizationFunctor :
    Over D ⥤ SmallSimplicialCategory.{u} :=
  Over.post (degreewiseCategories.{u} ⋙ (CategoryTheory.evaluation _ _).obj d) ⋙
    degreeFactorizationFunctor F x d v ⋙ discreteSimplicialEnrichment

private theorem discreteDegreeFactorizationFunctor_generator (n : Option ℕ)
    (R : (bergnerGeneratorArrow n).right ⟶ D) :
    weakSaturation.{u} JoyalBergner.bergnerGenerators
      ((discreteDegreeFactorizationFunctor F x d v).map (bergnerGeneratorOverArrow D n R)) := by
  cases n with
  | none =>
    let J := degreeFunctor R d
    let I := degreeFunctor JoyalBergner.objectGenerator d
    let T := DegreeFactorization.precompose (F := F) (x := x) (v := v) J I
    let : IsEmpty (degreeCat (coherentRealization.obj (∂Δ[0] : SSet.{u})) d) := isEmpty_realizedBoundaryZero d
    let : IsEmpty (Cat.of (DegreeFactorization (I ⋙ J) F x v)) := Function.isEmpty DegreeFactorization.label
    change weakSaturation.{u} JoyalBergner.bergnerGenerators (discreteSimplicialMap T.toCatHom)
    apply weakSaturation_bergnerGenerators_discrete_of_isEmpty_to_discrete
    intro a b g
    obtain ⟨e, he⟩ := realizedPointArrow_eqToHom d (DegreeFactorization.labels.map g)
    exact degreeFactorization_arrow_eqToHom_of_label J g e he
  | some n =>
    exact weakSaturation_bergnerGenerators_degreeFactorization_walkingMap (boundary n).ι (degreeFunctor R d)

private theorem isWeaklySaturated_inverseImage_of_preservesColimits
    {C E : Type*} [Category C] [Category E] (T : C ⥤ E) [PreservesColimitsOfSize.{u, u} T]
    (W : MorphismProperty E) [IsWeaklySaturated.{u} W] :
    IsWeaklySaturated.{u} (W.inverseImage T) := by
  let : PreservesColimitsOfSize.{0, 0} T := preservesSmallestColimits_of_preservesColimits T
  exact
    { of_isPushout := fun sq hf ↦ W.of_isPushout (sq.map T) hf
      isStableUnderTransfiniteCompositionOfShape := fun J _ _ _ _ ↦ by
        have : PreservesWellOrderContinuousOfShape J T := ⟨fun _ _ ↦ inferInstance⟩
        rw [isStableUnderTransfiniteCompositionOfShape_iff]
        intro _ _ f hf
        exact W.transfiniteCompositionsOfShape_le J _
          (transfiniteCompositionsOfShape_map_of_preserves J T f hf)
      of_retract := fun h hg ↦ W.of_retract (h.map T) hg
      isStableUnderCoproductsOfShape := fun J ↦ by
        constructor
        intro X₁ X₂ c₁ c₂ h₁ h₂ f hf φ hφ
        exact IsStableUnderColimitsOfShape.condition (W := W) (X₁ ⋙ T) (X₂ ⋙ T)
          (T.mapCocone c₁) (T.mapCocone c₂) (isColimitOfPreserves T h₁)
          (isColimitOfPreserves T h₂) (Functor.whiskerRight f T) (fun j ↦ hf j) (T.map φ)
          (fun j ↦ by
            simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← T.map_comp, hφ]) }

/-- At each fixed evaluated simplex, the original relative factorization
sends every Bergner cofibration of relative labels to a Bergner
cofibration on discrete enrichment. -/
theorem discreteDegreeFactorizationFunctor_bergnerCofibration
    {A B : Over D} (f : A ⟶ B) (hf : weakSaturation.{u} JoyalBergner.bergnerGenerators f.left) :
    weakSaturation.{u} JoyalBergner.bergnerGenerators ((discreteDegreeFactorizationFunctor F x d v).map f) := by
  let E := discreteDegreeFactorizationFunctor F x d v
  let W := weakSaturation.{u} JoyalBergner.bergnerGenerators
  let : PreservesColimitsOfSize.{u, u} E := by
    let A := Over.post (X := D) (sliceLabelDegree d)
    let B := degreeFactorizationFunctor F x d v
    let Q := discreteSimplicialEnrichment.{u}
    let : PreservesColimitsOfSize.{u, u} A := preservesColimitsOfSize_postDegree D d
    let : PreservesColimitsOfSize.{u, u} B := degreeFactorizationFunctor_preservesColimitsOfSize F x d v
    let : PreservesColimitsOfSize.{u, u} Q := discreteSimplicialEnrichment_preservesColimitsOfSize
    let : PreservesColimitsOfSize.{u, u} (B ⋙ Q) := comp_preservesColimits B Q
    exact comp_preservesColimits A (B ⋙ Q)
  let : IsWeaklySaturated.{u} (W.inverseImage E) := isWeaklySaturated_inverseImage_of_preservesColimits E W
  have h : bergnerGeneratorsOver D ≤ W.inverseImage E := by
    rintro _ _ _ ⟨n, R⟩
    exact discreteDegreeFactorizationFunctor_generator F x d v n R
  exact (weakSaturation_le h) _ (weakSaturation_bergnerGeneratorsOver_of_left f hf)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
