module

public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Presentable.Basic

import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The ordinary right lifting test functor

The opening construction in the proof of HTT Corollary A.2.6.8 (April 2017,
printed p. 821) sends an arrow to the map from possible diagonals to
commutative squares against a fixed arrow. This map is surjective exactly
when the given arrow has the right lifting property. If the two objects of
the fixed arrow are `κ`-presentable, the test preserves `κ`-filtered colimits
of the indicated small size.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

universe u v w

namespace HigherToposTheory.OrdinaryLiftingTest

noncomputable section

variable {C : Type u} [Category.{v} C] {A B : C}

private abbrev homFromLeft (Z : C) : Arrow C ⥤ Type v :=
  Arrow.leftFunc ⋙ coyoneda.obj (op Z)

private abbrev homFromRight (Z : C) : Arrow C ⥤ Type v :=
  Arrow.rightFunc ⋙ coyoneda.obj (op Z)

private def precompose (i : A ⟶ B) :
    homFromRight B ⟶ homFromRight A :=
  whiskerLeft Arrow.rightFunc (coyoneda.map i.op)

private def postcompose (Z : C) : homFromLeft Z ⟶ homFromRight Z :=
  whiskerRight Arrow.leftToRight (coyoneda.obj (op Z))

/-- The functor of commutative squares from the fixed arrow. -/
def target (i : A ⟶ B) : Arrow C ⥤ Type v :=
  pullback (precompose i) (postcompose A)

/-- Send a diagonal to the square obtained by composing it with the fixed and varying arrows. -/
def comparison (i : A ⟶ B) : Arrow.leftFunc ⋙ coyoneda.obj (op B) ⟶ target i :=
  pullback.lift (postcompose B) (whiskerLeft Arrow.leftFunc (coyoneda.map i.op)) (by
    ext f l
    exact (Category.assoc i l f.hom).symm)

/-- The arrow functor taking a possible diagonal to its bottom and top legs. -/
@[expose] def functor (i : A ⟶ B) : Arrow C ⥤ Arrow (Type v) where
  obj f := Arrow.mk ((comparison i).app f)
  map g := Arrow.homMk ((Arrow.leftFunc ⋙ coyoneda.obj (op B)).map g) ((target i).map g)
    ((comparison i).naturality g)
  map_id f := Arrow.hom_ext _ _ ((Arrow.leftFunc ⋙ coyoneda.obj (op B)).map_id f)
    ((target i).map_id f)
  map_comp g h := Arrow.hom_ext _ _ ((Arrow.leftFunc ⋙ coyoneda.obj (op B)).map_comp g h)
    ((target i).map_comp g h)

variable (i : A ⟶ B) (f : Arrow C)

/-- The bottom leg of the square represented by a point of the test target. -/
def bottom : ((functor i).obj f).right ⟶ (B ⟶ f.right) :=
  (pullback.fst (precompose i) (postcompose A)).app f

/-- The top leg of the square represented by a point of the test target. -/
def top : ((functor i).obj f).right ⟶ (A ⟶ f.left) :=
  (pullback.snd (precompose i) (postcompose A)).app f

/-- The target is the pullback of precomposition by `i` and postcomposition by `f.hom`. -/
theorem isPullback :
    IsPullback (bottom i f) (top i f)
      (↾fun g : B ⟶ f.right ↦ i ≫ g) (↾fun g : A ⟶ f.left ↦ g ≫ f.hom) :=
  ((evaluation (Arrow C) (Type v)).obj f).map_isPullback
    (IsPullback.of_hasPullback (precompose i) (postcompose A))

@[simp]
theorem bottom_apply (l : B ⟶ f.left) :
    bottom i f (((functor i).obj f).hom l) = l ≫ f.hom := by
  have h : comparison i ≫ pullback.fst (precompose i) (postcompose A) = postcompose B :=
    pullback.lift_fst _ _ _
  exact congrArg (fun α : homFromLeft B ⟶ homFromRight B ↦ α.app f l) h

@[simp]
theorem top_apply (l : B ⟶ f.left) :
    top i f (((functor i).obj f).hom l) = i ≫ l := by
  have h : comparison i ≫ pullback.snd (precompose i) (postcompose A) =
      whiskerLeft Arrow.leftFunc (coyoneda.map i.op) := pullback.lift_snd _ _ _
  exact congrArg (fun α : homFromLeft B ⟶ homFromLeft A ↦ α.app f l) h

/-- Surjectivity of the test map is precisely the right lifting property against `i`. -/
theorem surjective_iff_hasLiftingProperty :
    Function.Surjective ((functor i).obj f).hom ↔ HasLiftingProperty i f.hom := by
  constructor
  · intro hs
    refine ⟨fun {t} {b} sq ↦ ?_⟩
    obtain ⟨s, hb, ht⟩ := Types.exists_of_isPullback (isPullback i f) b t sq.w.symm
    obtain ⟨l, hl⟩ := hs s
    exact CommSq.HasLift.mk' ⟨l,
      (top_apply i f l).symm.trans ((congrArg (top i f) hl).trans ht),
      (bottom_apply i f l).symm.trans ((congrArg (bottom i f) hl).trans hb)⟩
  · intro hp s
    have sq : CommSq (top i f s) i f.hom (bottom i f s) :=
      ⟨(types_congr_hom (isPullback i f).w s).symm⟩
    let : sq.HasLift := hp.sq_hasLift sq
    exact ⟨sq.lift, Types.ext_of_isPullback (isPullback i f)
      ((bottom_apply i f _).trans sq.fac_right) ((top_apply i f _).trans sq.fac_left)⟩

/-- The test functor preserves colimits of a `κ`-filtered shape when the endpoints of
the fixed arrow are `κ`-presentable and the ambient category has these colimits. -/
theorem preservesColimitsOfShape (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalPresentable A κ] [IsCardinalPresentable B κ]
    (J : Type w) [SmallCategory J] [Small.{v} J] [IsCardinalFiltered J κ]
    [HasColimitsOfShape J C] : PreservesColimitsOfShape J (functor i) := by
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let := preservesColimitsOfShape_of_isCardinalPresentable A κ J
  let := preservesColimitsOfShape_of_isCardinalPresentable B κ J
  -- Each vertex of the cospan is a representable applied to an endpoint.
  let D := cospan (precompose i) (postcompose A)
  have : PreservesColimitsOfShape J D.flip := by
    apply preservesColimitsOfShape_of_evaluation
    intro j
    cases j with
    | none => exact inferInstanceAs (PreservesColimitsOfShape J (homFromRight A))
    | some pair =>
      cases pair with
      | left => exact inferInstanceAs (PreservesColimitsOfShape J (homFromRight B))
      | right => exact inferInstanceAs (PreservesColimitsOfShape J (homFromLeft A))
  -- The limit of the cospan preserves these colimits because they are filtered.
  have : PreservesColimitsOfShape J (lim : (WalkingCospan ⥤ Type v) ⥤ Type v) :=
    (preservesColimitsOfShape_lim_iff_preservesLimitsOfShape_colim WalkingCospan J (Type v)).2
      inferInstance
  have : PreservesColimitsOfShape J (target i) :=
    preservesColimitsOfShape_of_natIso (limitIsoFlipCompLim D).symm
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  refine Comma.fstSndJointlyReflectColimit (L := 𝟭 (Type v)) (R := 𝟭 (Type v)) ?_ ?_
  · exact isColimitOfPreserves (homFromLeft B) hc
  · exact isColimitOfPreserves (target i) hc

/-- At the hom universe, the lifting test is `κ`-accessible whenever the ambient category
has `κ`-filtered colimits and the two endpoints of the test arrow are `κ`-presentable. -/
theorem isCardinalAccessible (κ : Cardinal.{v}) [Fact κ.IsRegular]
    [IsCardinalPresentable A κ] [IsCardinalPresentable B κ]
    [HasCardinalFilteredColimits C κ] : (functor i).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let := HasCardinalFilteredColimits.hasColimitsOfShape' C κ J
    exact preservesColimitsOfShape i κ J

end

end HigherToposTheory.OrdinaryLiftingTest
