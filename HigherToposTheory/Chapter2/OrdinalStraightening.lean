module

public import HigherToposTheory.Chapter1.CoherentRealizationJoin
public import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
public import HigherToposTheory.Chapter2.PointBaseStraightening
public import HigherToposTheory.Chapter2.RightFibrationSimplexFiber
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import HigherToposTheory.Chapter2.OrdinalConeCollapse
import all HigherToposTheory.Chapter2.SimplicialJoinSlice
import LeanFormalizations.Quasicategories.EnrichedJoinExtension
import LeanFormalizations.Quasicategories.EnrichedOverNerve
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import Mathlib.CategoryTheory.Adjunction.Unique
import all HigherToposTheory.Chapter1.CoherentRealization
import all HigherToposTheory.Chapter1.CoherentRealizationJoin
import all HigherToposTheory.Chapter2.PointBaseStraightening

/-!
# Straightening over an ordinal

The ordinal on the right of the canonical augmentation in HTT Lemma 2.2.3.1
has constant simplicial Homs. The augmentation forgets the flag of subsets
and keeps the unique ordinary arrow between its endpoints. The actual ordinal
straightening value at `r` is naturally isomorphic to Q applied to the literal
final-face pullback. The isomorphism carries the Q-realized first-fiber
inclusion to the original marked map. These are the assertions used in the
proofs on [IAS pp. 79–80](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=97)
and [p. 83](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101).
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet AugmentedSimplexCategory
open LeanFormalizations.Quasicategories (EnrichedJoin existsUnique_enrichedFactor existsUnique_enrichedExtension)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private abbrev thickeningCategory (J : Type u) [LinearOrder J] : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (SimplicialThickening J)

private def thickeningToOrdinalAtDegree (J : Type u) [LinearOrder J] (d : SimplexCategoryᵒᵖ) :
    degreeCat (thickeningCategory J) d ⥤ J where
  obj x := (show SimplicialThickening J from x).as
  map {x y} f := by
    let p : (nerve (SimplicialThickening.Path x.as y.as)).obj d := f
    exact homOfLE (SimplicialThickening.Path.le (p.obj 0))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def thickeningToOrdinalDegrees (J : Type u) [LinearOrder J] :
    degreewiseCategories.obj (thickeningCategory J) ⟶ discreteSimplicialCategoryDegrees (Cat.of J) where
  app d := (thickeningToOrdinalAtDegree J d).toCatHom
  naturality _ _ _ := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro X Y f
    change @Eq ((show J from X.as) ⟶ (show J from Y.as)) _ _
    exact Subsingleton.elim _ _

/-- The simplicial augmentation of an ordinal thickening, acting in every hom degree. -/
def thickeningToOrdinal (J : Type u) [LinearOrder J] :
    EnrichedCat.of SSet.{u} (SimplicialThickening J) ⟶ discreteSimplicialCategory (Cat.of J) :=
  degreewiseCategoriesFullyFaithful.preimage
    (thickeningToOrdinalDegrees J ≫ (degreewiseCategoryOfFixedObjectsIso (discreteSimplicialCategoryFixedObjects (Cat.of J))).inv)

/-- The augmentation of `C[Δ[n]]` to the discrete simplicial category `[n]`. -/
def coherentRealizationOrdinalAugmentation (n : ℕ) :
    coherentRealization.obj (Δ[n] : SSet.{u}) ⟶
      discreteSimplicialCategory (Cat.of (ULift.{u} (Fin (n + 1)))) :=
  (coherentRealizationStdSimplexIso.app ⦋n⦌).hom ≫ thickeningToOrdinal (ULift.{u} (Fin (n + 1)))

theorem coherentRealizationOrdinalAugmentation_precomp (n : ℕ) :
    (coherentRealizationStdSimplexIso.app ⦋n⦌).inv ≫ coherentRealizationOrdinalAugmentation.{u} n =
      thickeningToOrdinal (ULift.{u} (Fin (n + 1))) := by
  exact Iso.inv_hom_id_assoc _ _

private def ordinalFinalFaceOperator {n : ℕ} (r : Fin (n + 1)) : ⦋n - r.val⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom {
    toFun i := ⟨r.val + i.val, by have := i.isLt; have := r.isLt; omega⟩
    monotone' _ _ h := Nat.add_le_add_left h r.val }

/-- The standard final face whose first vertex is `r`. Its degree is `n - r`. -/
def ordinalFinalFace {n : ℕ} (r : Fin (n + 1)) :
    (Δ[n - r.val] : SSet.{u}) ⟶ Δ[n] :=
  SSet.stdSimplex.map (ordinalFinalFaceOperator r)

private abbrev coneBaseInclusion (X : SSet.{u}) :=
  LeanFormalizations.Quasicategories.simplicialJoinInl X (Δ[0] : SSet.{u})
private abbrev ordinalBase {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :=
  coherentRealization.map p ≫ coherentRealizationOrdinalAugmentation n

/-- The actual enriched pushout defining the ordinal straightening diagram. -/
def ordinalStraighteningCategory {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    SmallSimplicialCategory.{u} :=
  pushout (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p)

/-- The image of an original ordinal object in the pushout defining straightening. -/
def ordinalStraighteningVertex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (r : Fin (n + 1)) : ordinalStraighteningCategory p :=
  (pushout.inr (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p)).obj (ULift.up r)

/-- The image of the appended cone point in the same enriched pushout. -/
def ordinalStraighteningApex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    ordinalStraighteningCategory p :=
  let point := coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0)
  let conePoint := (coherentRealization.map
    (LeanFormalizations.Quasicategories.simplicialJoinInr X (Δ[0] : SSet.{u}))).obj point
  (pushout.inl (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p)).obj conePoint

/-- The straightening value at the ordinal label `r`, indexed by `n-r` in the opposite order. -/
abbrev ordinalStraightening {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) : SSet.{u} :=
  ordinalStraighteningVertex p r ⟶[SSet.{u}] ordinalStraighteningApex p

private def fullSimplicialSubcategory (C : SmallSimplicialCategory.{u}) (P : C → Prop) :
    SmallSimplicialCategory.{u} :=
  letI : EnrichedCategory SSet.{u} {x : C // P x} :=
    { Hom x y := x.val ⟶[SSet.{u}] y.val
      id x := eId SSet.{u} x.val
      comp x y z := eComp SSet.{u} x.val y.val z.val
      id_comp x y := e_id_comp SSet.{u} x.val y.val
      comp_id x y := e_comp_id SSet.{u} x.val y.val
      assoc w x y z := e_assoc SSet.{u} w.val x.val y.val z.val }
  EnrichedCat.of SSet.{u} {x : C // P x}

private def fullSimplicialInclusion (C : SmallSimplicialCategory.{u}) (P : C → Prop) :
    fullSimplicialSubcategory C P ⟶ C where
  obj x := x.val
  map _ _ := 𝟙 _
  map_id x := (EnrichedFunctor.id SSet.{u} C).map_id x.val
  map_comp x y z := (EnrichedFunctor.id SSet.{u} C).map_comp x.val y.val z.val

private abbrev pullbackBlock {A B D : SmallSimplicialCategory.{u}} (a : A ⟶ D) (j : B ⟶ D) :=
  fullSimplicialSubcategory A fun x ↦ a.obj x ∈ Set.range j.obj

private abbrev pullbackBlockInclusion {A B D : SmallSimplicialCategory.{u}} (a : A ⟶ D) (j : B ⟶ D) :
    pullbackBlock a j ⟶ A :=
  fullSimplicialInclusion A _

private theorem existsUnique_pullbackBlockProjection {A B D : SmallSimplicialCategory.{u}}
    (a : A ⟶ D) (j : B ⟶ D) (hi : Function.Injective j.obj) (hf : ∀ x y, IsIso (j.map x y)) :
    ∃! F : pullbackBlock a j ⟶ B, F ≫ j = pullbackBlockInclusion a j ≫ a :=
  existsUnique_enrichedFactor j hi hf (pullbackBlockInclusion a j ≫ a) (fun x ↦ x.property)

private def pullbackBlockMap {A A' B D : SmallSimplicialCategory.{u}} {a : A ⟶ D} {a' : A' ⟶ D}
    (j : B ⟶ D) (f : A ⟶ A') (h : f ≫ a' = a) : pullbackBlock a j ⟶ pullbackBlock a' j where
  obj x := ⟨f.obj x.val, by
    have w : a'.obj (f.obj x.val) = a.obj x.val := congrArg (fun k : A ⟶ D ↦ k.obj x.val) h
    change a'.obj (f.obj x.val) ∈ Set.range j.obj
    rw [w]
    exact x.property⟩
  map x y := f.map x.val y.val
  map_id x := f.map_id x.val
  map_comp x y z := f.map_comp x.val y.val z.val

private theorem pullbackBlockMap_comp_inclusion {A A' B D : SmallSimplicialCategory.{u}}
    {a : A ⟶ D} {a' : A' ⟶ D} (j : B ⟶ D) (f : A ⟶ A') (h : f ≫ a' = a) :
    pullbackBlockMap j f h ≫ pullbackBlockInclusion a' j = pullbackBlockInclusion a j ≫ f := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

section JoinBlocks

variable {A L R : SmallSimplicialCategory.{u}}
  (a : A ⟶ simplicialCategoryJoin L R)

private abbrev leftBlock (a : A ⟶ simplicialCategoryJoin L R) : SmallSimplicialCategory.{u} :=
  pullbackBlock a (simplicialCategoryJoinInl L R)

private abbrev rightBlock (a : A ⟶ simplicialCategoryJoin L R) : SmallSimplicialCategory.{u} :=
  pullbackBlock a (simplicialCategoryJoinInr L R)
private abbrev leftBlockInclusion : leftBlock a ⟶ A := pullbackBlockInclusion a _
private abbrev rightBlockInclusion : rightBlock a ⟶ A := pullbackBlockInclusion a _

private theorem existsUnique_leftBlockProjection :
    ∃! p : leftBlock a ⟶ L, p ≫ simplicialCategoryJoinInl L R = leftBlockInclusion a ≫ a :=
  existsUnique_pullbackBlockProjection a _ (fun _ _ h ↦ EnrichedJoin.left.inj h)
    (EnrichedJoin.simplicialPresentation L R).left

private theorem existsUnique_rightBlockProjection :
    ∃! p : rightBlock a ⟶ R, p ≫ simplicialCategoryJoinInr L R = rightBlockInclusion a ≫ a :=
  existsUnique_pullbackBlockProjection a _ (fun _ _ h ↦ EnrichedJoin.right.inj h)
    (EnrichedJoin.simplicialPresentation L R).right

private def leftBlockProjection : leftBlock a ⟶ L := (existsUnique_leftBlockProjection a).choose
private def rightBlockProjection : rightBlock a ⟶ R := (existsUnique_rightBlockProjection a).choose

private theorem leftBlockProjection_comp :
    leftBlockProjection a ≫ simplicialCategoryJoinInl L R = leftBlockInclusion a ≫ a :=
  (existsUnique_leftBlockProjection a).choose_spec.1

private theorem rightBlockProjection_comp :
    rightBlockProjection a ≫ simplicialCategoryJoinInr L R = rightBlockInclusion a ≫ a :=
  (existsUnique_rightBlockProjection a).choose_spec.1

private theorem joinBlockObjects : Function.Bijective
    (Sum.elim (leftBlockInclusion a).obj (rightBlockInclusion a).obj) := by
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext h)
      | inr y =>
        obtain ⟨j, hj⟩ := x.property
        obtain ⟨k, hk⟩ := y.property
        have bad := hj.trans ((congrArg a.obj h).trans hk.symm)
        change (EnrichedJoin.left j : EnrichedJoin L R) = EnrichedJoin.right k at bad
        cases bad
    | inr x =>
      cases y with
      | inl y =>
        obtain ⟨j, hj⟩ := x.property
        obtain ⟨k, hk⟩ := y.property
        have bad := hj.trans ((congrArg a.obj h).trans hk.symm)
        change (EnrichedJoin.right j : EnrichedJoin L R) = EnrichedJoin.left k at bad
        cases bad
      | inr y => exact congrArg Sum.inr (Subtype.ext h)
  · intro x
    cases h : a.obj x with
    | left j => exact ⟨.inl ⟨x, ⟨j, h.symm⟩⟩, rfl⟩
    | right j => exact ⟨.inr ⟨x, ⟨j, h.symm⟩⟩, rfl⟩

private def joinBlockBackward (y : rightBlock a) (x : leftBlock a) :
    IsInitial ((rightBlockInclusion a).obj y ⟶[SSet.{u}] (leftBlockInclusion a).obj x) := by
  let j := y.property.choose
  let k := x.property.choose
  have hj : (simplicialCategoryJoinInr L R).obj j = a.obj y.val := y.property.choose_spec
  have hk : (simplicialCategoryJoinInl L R).obj k = a.obj x.val := x.property.choose_spec
  apply IsInitial.ofStrict (a.map y.val x.val)
  rw [← hj, ← hk]
  exact (EnrichedJoin.simplicialPresentation L R).backward j k

private theorem existsUnique_extendJoinBlocks {L' R' : SmallSimplicialCategory.{u}}
    (fl : leftBlock a ⟶ L') (fr : rightBlock a ⟶ R') :
    ∃! f : A ⟶ simplicialCategoryJoin L' R',
      leftBlockInclusion a ≫ f = fl ≫ simplicialCategoryJoinInl L' R' ∧
      rightBlockInclusion a ≫ f = fr ≫ simplicialCategoryJoinInr L' R' :=
  existsUnique_enrichedExtension _ _ (joinBlockObjects a)
    (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _))) (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))
    (joinBlockBackward a) _ _
    (fun x y ↦ (EnrichedJoin.simplicialPresentation L' R').forward (fl.obj x) (fr.obj y))

private abbrev joinRightMap (L : SmallSimplicialCategory.{u})
    {R D : SmallSimplicialCategory.{u}} (d : D ⟶ R) :
    simplicialCategoryJoin L D ⟶ simplicialCategoryJoin L R :=
  EnrichedJoin.mapPair SSet.{u} (𝟙 L) d

private theorem joinRightMap_left {D : SmallSimplicialCategory.{u}} (d : D ⟶ R) :
    simplicialCategoryJoinInl L D ≫ joinRightMap L d = simplicialCategoryJoinInl L R := by
  have h := EnrichedJoin.inclLeft_comp_mapPair SSet.{u} (𝟙 L) d
  change _ = (𝟙 L : L ⟶ L) ≫ simplicialCategoryJoinInl L R at h
  exact h.trans (Category.id_comp _)

private theorem joinRightMap_right {D : SmallSimplicialCategory.{u}} (d : D ⟶ R) :
    simplicialCategoryJoinInr L D ≫ joinRightMap L d = d ≫ simplicialCategoryJoinInr L R :=
  EnrichedJoin.inclRight_comp_mapPair SSet.{u} (𝟙 L) d

private theorem joinLift_restrictLeft {D : SmallSimplicialCategory.{u}} (d : D ⟶ R)
    (f : A ⟶ simplicialCategoryJoin L D) (hf : f ≫ joinRightMap L d = a) :
    leftBlockInclusion a ≫ f = leftBlockProjection a ≫ simplicialCategoryJoinInl L D := by
  let F := leftBlockInclusion a ≫ f
  have w : F ≫ joinRightMap L d = leftBlockInclusion a ≫ a := by simp [F, hf]
  have lands (x : leftBlock a) : ∃ z, (simplicialCategoryJoinInl L D).obj z = F.obj x := by
    cases h : F.obj x with
    | left z => exact ⟨z, rfl⟩
    | right z =>
      obtain ⟨k, hk⟩ := x.property
      have bad := congrArg (fun G : leftBlock a ⟶ simplicialCategoryJoin L R ↦ G.obj x) w
      change (joinRightMap L d).obj (F.obj x) = a.obj x.val at bad
      rw [h, ← hk] at bad
      change (EnrichedJoin.right (d.obj z) : EnrichedJoin L R) = EnrichedJoin.left k at bad
      cases bad
  obtain ⟨g, hg, _⟩ := existsUnique_enrichedFactor (simplicialCategoryJoinInl L D)
    (fun _ _ h ↦ EnrichedJoin.left.inj h) (EnrichedJoin.simplicialPresentation L D).left F lands
  change g ≫ simplicialCategoryJoinInl L D = F at hg
  have wg : g ≫ simplicialCategoryJoinInl L R = leftBlockInclusion a ≫ a := by
    rw [← joinRightMap_left d, ← Category.assoc, hg, w]
  have eq := (existsUnique_leftBlockProjection a).unique wg (leftBlockProjection_comp a)
  rw [← eq, hg]

private theorem existsUnique_rightJoinLift {D : SmallSimplicialCategory.{u}} (d : D ⟶ R)
    (g : rightBlock a ⟶ D) (hg : g ≫ d = rightBlockProjection a) :
    ∃! f : A ⟶ simplicialCategoryJoin L D,
      f ≫ joinRightMap L d = a ∧ rightBlockInclusion a ≫ f = g ≫ simplicialCategoryJoinInr L D := by
  obtain ⟨f, ⟨fl, fr⟩, hf⟩ := existsUnique_extendJoinBlocks a (leftBlockProjection a) g
  have w : f ≫ joinRightMap L d = a := by
    apply (existsUnique_extendJoinBlocks a (leftBlockProjection a) (rightBlockProjection a)).unique
    · constructor
      · rw [← Category.assoc, fl, Category.assoc, joinRightMap_left]
      · rw [← Category.assoc, fr, Category.assoc, joinRightMap_right, ← Category.assoc, hg]
    · exact ⟨(leftBlockProjection_comp a).symm, (rightBlockProjection_comp a).symm⟩
  exact ⟨f, ⟨w, fr⟩, fun e he ↦ hf e ⟨joinLift_restrictLeft a d e he.1, he.2⟩⟩

private abbrev rightBlockFunctor (L R : SmallSimplicialCategory.{u}) :
    Over (simplicialCategoryJoin L R) ⥤ Over R where
  obj X := Over.mk (rightBlockProjection X.hom)
  map {X Y} f := Over.homMk (pullbackBlockMap (simplicialCategoryJoinInr L R) f.left (Over.w f)) (by
    change _ ≫ rightBlockProjection Y.hom = rightBlockProjection X.hom
    apply (existsUnique_rightBlockProjection X.hom).unique _ (rightBlockProjection_comp X.hom)
    rw [Category.assoc, rightBlockProjection_comp, ← Category.assoc, pullbackBlockMap_comp_inclusion,
      Category.assoc, Over.w f])
  map_id X := by
    apply Over.OverMorphism.ext
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
    exact Category.comp_id _
  map_comp f g := by
    apply Over.OverMorphism.ext
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
    exact Category.comp_id _

private theorem joinRightMap_comp (L : SmallSimplicialCategory.{u})
    {B D E : SmallSimplicialCategory.{u}} (f : B ⟶ D) (g : D ⟶ E) :
    joinRightMap L (f ≫ g) = joinRightMap L f ≫ joinRightMap L g := by
  have h := EnrichedJoin.mapPair_comp SSet.{u} (𝟙 L) f (𝟙 L) g
  change EnrichedJoin.mapPair SSet.{u} ((𝟙 L : L ⟶ L) ≫ 𝟙 L) (f ≫ g) = _ at h
  rw [Category.id_comp] at h
  exact h

private abbrev joinRightFunctor (L R : SmallSimplicialCategory.{u}) :
    Over R ⥤ Over (simplicialCategoryJoin L R) where
  obj X := Over.mk (joinRightMap L X.hom)
  map f := Over.homMk (joinRightMap L f.left) (by
    dsimp
    rw [← joinRightMap_comp, Over.w f])
  map_id X := by
    apply Over.OverMorphism.ext
    exact EnrichedJoin.mapPair_id SSet.{u} L X.left
  map_comp f g := by
    apply Over.OverMorphism.ext
    exact joinRightMap_comp L f.left g.left

private theorem existsUnique_rightJoinRestriction {D : SmallSimplicialCategory.{u}} (d : D ⟶ R)
    (f : A ⟶ simplicialCategoryJoin L D) (hf : f ≫ joinRightMap L d = a) :
    ∃! g : rightBlock a ⟶ D,
      g ≫ d = rightBlockProjection a ∧ rightBlockInclusion a ≫ f = g ≫ simplicialCategoryJoinInr L D := by
  let F := rightBlockInclusion a ≫ f
  have w : F ≫ joinRightMap L d = rightBlockInclusion a ≫ a := by simp [F, hf]
  have lands (x : rightBlock a) : ∃ z, (simplicialCategoryJoinInr L D).obj z = F.obj x := by
    cases h : F.obj x with
    | left z =>
      obtain ⟨k, hk⟩ := x.property
      have bad := congrArg (fun G : rightBlock a ⟶ simplicialCategoryJoin L R ↦ G.obj x) w
      change (joinRightMap L d).obj (F.obj x) = a.obj x.val at bad
      rw [h, ← hk] at bad
      change (EnrichedJoin.left z : EnrichedJoin L R) = EnrichedJoin.right k at bad
      cases bad
    | right z => exact ⟨z, rfl⟩
  have hfactor := existsUnique_enrichedFactor (simplicialCategoryJoinInr L D)
    (fun _ _ h ↦ EnrichedJoin.right.inj h) (EnrichedJoin.simplicialPresentation L D).right F lands
  obtain ⟨g, hg, huniq⟩ := hfactor
  change g ≫ simplicialCategoryJoinInr L D = F at hg
  have wg : (g ≫ d) ≫ simplicialCategoryJoinInr L R = rightBlockInclusion a ≫ a := by
    rw [Category.assoc, ← joinRightMap_right, ← Category.assoc, hg, w]
  have eq := (existsUnique_rightBlockProjection a).unique wg (rightBlockProjection_comp a)
  exact ⟨g, ⟨eq, hg.symm⟩, fun e he ↦ huniq e he.2.symm⟩

private def rightJoinLift (L R : SmallSimplicialCategory.{u})
    {X : Over (simplicialCategoryJoin L R)} {Y : Over R} (g : (rightBlockFunctor L R).obj X ⟶ Y) :
    X ⟶ (joinRightFunctor L R).obj Y :=
  let h := existsUnique_rightJoinLift X.hom Y.hom g.left (Over.w g)
  Over.homMk h.choose h.choose_spec.1.1

private theorem rightJoinLift_spec (L R : SmallSimplicialCategory.{u})
    {X : Over (simplicialCategoryJoin L R)} {Y : Over R} (g : (rightBlockFunctor L R).obj X ⟶ Y) :
    rightBlockInclusion X.hom ≫ (rightJoinLift L R g).left = g.left ≫ simplicialCategoryJoinInr L Y.left :=
  (existsUnique_rightJoinLift X.hom Y.hom g.left (Over.w g)).choose_spec.1.2

private def rightJoinRestriction (L R : SmallSimplicialCategory.{u})
    {X : Over (simplicialCategoryJoin L R)} {Y : Over R} (f : X ⟶ (joinRightFunctor L R).obj Y) :
    (rightBlockFunctor L R).obj X ⟶ Y :=
  let h := existsUnique_rightJoinRestriction X.hom Y.hom f.left (Over.w f)
  Over.homMk h.choose h.choose_spec.1.1

private theorem rightJoinRestriction_spec (L R : SmallSimplicialCategory.{u})
    {X : Over (simplicialCategoryJoin L R)} {Y : Over R} (f : X ⟶ (joinRightFunctor L R).obj Y) :
    rightBlockInclusion X.hom ≫ f.left = (rightJoinRestriction L R f).left ≫ simplicialCategoryJoinInr L Y.left :=
  (existsUnique_rightJoinRestriction X.hom Y.hom f.left (Over.w f)).choose_spec.1.2

private def rightBlockHomEquiv (L R : SmallSimplicialCategory.{u})
    (X : Over (simplicialCategoryJoin L R)) (Y : Over R) :
    ((rightBlockFunctor L R).obj X ⟶ Y) ≃ (X ⟶ (joinRightFunctor L R).obj Y) where
  toFun := rightJoinLift L R
  invFun := rightJoinRestriction L R
  left_inv g := by
    apply Over.OverMorphism.ext
    apply (existsUnique_rightJoinRestriction X.hom Y.hom (rightJoinLift L R g).left (Over.w _)).unique
    · exact ⟨Over.w _, rightJoinRestriction_spec L R _⟩
    · exact ⟨Over.w _, rightJoinLift_spec L R _⟩
  right_inv f := by
    apply Over.OverMorphism.ext
    apply (existsUnique_rightJoinLift X.hom Y.hom (rightJoinRestriction L R f).left (Over.w _)).unique
    · exact ⟨Over.w _, rightJoinLift_spec L R _⟩
    · exact ⟨Over.w _, rightJoinRestriction_spec L R _⟩

private def rightBlockAdjunction (L R : SmallSimplicialCategory.{u}) :
    rightBlockFunctor L R ⊣ joinRightFunctor L R :=
  Adjunction.mkOfHomEquiv {
    homEquiv := rightBlockHomEquiv L R
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply Over.OverMorphism.ext
      change (rightJoinRestriction L R (f ≫ g)).left =
        (((rightBlockFunctor L R).map f) ≫ rightJoinRestriction L R g).left
      apply (existsUnique_rightJoinRestriction X'.hom Y.hom (f ≫ g).left (Over.w _)).unique
      · exact ⟨Over.w _, rightJoinRestriction_spec L R _⟩
      · refine ⟨Over.w (((rightBlockFunctor L R).map f) ≫ rightJoinRestriction L R g), ?_⟩
        have h : ((rightBlockFunctor L R).map f).left ≫ rightBlockInclusion X.hom =
            rightBlockInclusion X'.hom ≫ f.left :=
          pullbackBlockMap_comp_inclusion _ f.left (Over.w f)
        change rightBlockInclusion X'.hom ≫ f.left ≫ g.left =
          (((rightBlockFunctor L R).map f).left ≫ (rightJoinRestriction L R g).left) ≫ _
        rw [← Category.assoc, ← h, Category.assoc, rightJoinRestriction_spec L R g, Category.assoc]
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply Over.OverMorphism.ext
      change (rightJoinLift L R (f ≫ g)).left = (rightJoinLift L R f ≫ (joinRightFunctor L R).map g).left
      apply (existsUnique_rightJoinLift X.hom Y'.hom (f ≫ g).left (Over.w _)).unique
      · exact ⟨Over.w _, rightJoinLift_spec L R _⟩
      · refine ⟨Over.w (rightJoinLift L R f ≫ (joinRightFunctor L R).map g), ?_⟩
        change rightBlockInclusion X.hom ≫ (rightJoinLift L R f).left ≫ joinRightMap L g.left =
          (f.left ≫ g.left) ≫ _
        rw [← Category.assoc, rightJoinLift_spec L R f, Category.assoc, joinRightMap_right, Category.assoc] }

end JoinBlocks

local notation "nerveJoin" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "nerveJoinInr" => LeanFormalizations.Quasicategories.simplicialJoinInr

private abbrev smallNerve := simplicialNerveFunctor.{u}

private def bundledNerveJoinIso (L R : SmallSimplicialCategory.{u}) :
    smallNerve.obj (simplicialCategoryJoin L R) ≅ nerveJoin (smallNerve.obj L) (smallNerve.obj R) :=
  simplicialNerveJoinIso (ForgetEnrichment SSet.{u} L) (ForgetEnrichment SSet.{u} R)

private theorem bundledNerveJoinIso_right (L R : SmallSimplicialCategory.{u}) :
    nerveJoinInr (smallNerve.obj L) (smallNerve.obj R) ≫ (bundledNerveJoinIso L R).inv =
      smallNerve.map (simplicialCategoryJoinInr L R) :=
  LeanFormalizations.Quasicategories.simplicialNerveJoinIso_inr
    (ForgetEnrichment SSet.{u} L) (ForgetEnrichment SSet.{u} R)

private theorem bundledNerveJoinIso_right_naturality (L : SmallSimplicialCategory.{u})
    {R D : SmallSimplicialCategory.{u}} (d : D ⟶ R) :
    smallNerve.map (joinRightMap L d) ≫ (bundledNerveJoinIso L R).hom =
      (bundledNerveJoinIso L D).hom ≫ simplicialJoinMapRight (smallNerve.obj L) (smallNerve.map d) := by
  have h := LeanFormalizations.Quasicategories.simplicialNerveJoinIso_naturality
    (C := ForgetEnrichment SSet.{u} L) (D := ForgetEnrichment SSet.{u} D)
    (E := ForgetEnrichment SSet.{u} L) (F := ForgetEnrichment SSet.{u} R) (𝟙 L) d
  change _ = _ ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (smallNerve.map (𝟙 L) ×ₘ smallNerve.map d) at h
  rw [smallNerve.map_id] at h
  exact h

private abbrev realizeOver (C : SmallSimplicialCategory.{u}) : Over (smallNerve.obj C) ⥤ Over C :=
  Over.post coherentRealization ⋙ Over.map (coherentRealizationAdjunction.counit.app C)

private abbrev nerveOver (C : SmallSimplicialCategory.{u}) : Over C ⥤ Over (smallNerve.obj C) :=
  Over.post smallNerve

private abbrev realizeOverAdjunction (C : SmallSimplicialCategory.{u}) : realizeOver C ⊣ nerveOver C :=
  Over.postAdjunctionRight coherentRealizationAdjunction

private def nerveJoinRightOverIso (L R : SmallSimplicialCategory.{u}) :
    joinRightFunctor L R ⋙ nerveOver (simplicialCategoryJoin L R) ⋙ Over.map (bundledNerveJoinIso L R).hom ≅
      nerveOver R ⋙ simplicialJoinRightOver (smallNerve.obj L) (smallNerve.obj R) :=
  NatIso.ofComponents (fun X ↦ Over.isoMk (bundledNerveJoinIso L X.left)
    ((bundledNerveJoinIso_right_naturality L X.hom).symm)) (by
      intro X Y f
      apply Over.OverMorphism.ext
      exact bundledNerveJoinIso_right_naturality L f.left)

private abbrev simplicialThenRealizeRight (L R : SmallSimplicialCategory.{u}) :
    Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R)) ⥤ Over R :=
  Over.pullback (nerveJoinInr (smallNerve.obj L) (smallNerve.obj R)) ⋙ realizeOver R

private abbrev realizeThenEnrichedRight (L R : SmallSimplicialCategory.{u}) :
    Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R)) ⥤ Over R :=
  (Over.map (bundledNerveJoinIso L R).inv ⋙ realizeOver (simplicialCategoryJoin L R)) ⋙ rightBlockFunctor L R

private abbrev simplicialThenRealizeAdjunction (L R : SmallSimplicialCategory.{u}) :
    simplicialThenRealizeRight L R ⊣ nerveOver R ⋙ simplicialJoinRightOver (smallNerve.obj L) (smallNerve.obj R) :=
  (simplicialJoinRightOverAdjunction (smallNerve.obj L) (smallNerve.obj R)).comp (realizeOverAdjunction R)

private abbrev realizeThenEnrichedAdjunction (L R : SmallSimplicialCategory.{u}) :
    realizeThenEnrichedRight L R ⊣ nerveOver R ⋙ simplicialJoinRightOver (smallNerve.obj L) (smallNerve.obj R) :=
  let changeBase := (Over.mapIso (bundledNerveJoinIso L R).symm).toAdjunction
  ((changeBase.comp (realizeOverAdjunction (simplicialCategoryJoin L R))).comp (rightBlockAdjunction L R)).ofNatIsoRight
    (nerveJoinRightOverIso L R)

private def coherentRealizationRightBlockIso (L R : SmallSimplicialCategory.{u}) :
    simplicialThenRealizeRight L R ≅ realizeThenEnrichedRight L R :=
  (simplicialThenRealizeAdjunction L R).leftAdjointUniq (realizeThenEnrichedAdjunction L R)

private abbrev realizedJoinBase (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) : Over (simplicialCategoryJoin L R) :=
  (realizeOver (simplicialCategoryJoin L R)).obj ((Over.map (bundledNerveJoinIso L R).inv).obj X)

private abbrev nerveJoinRightInclusion (L R : SmallSimplicialCategory.{u}) :=
  nerveJoinInr (smallNerve.obj L) (smallNerve.obj R)

private theorem realizeRightPullback_fst (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) :
    coherentRealization.map (pullback.fst X.hom (nerveJoinRightInclusion L R)) ≫ (realizedJoinBase L R X).hom =
      ((simplicialThenRealizeRight L R).obj X).hom ≫ simplicialCategoryJoinInr L R := by
  have hb : (pullback.fst X.hom (nerveJoinRightInclusion L R) ≫ X.hom) ≫ (bundledNerveJoinIso L R).inv =
      pullback.snd X.hom (nerveJoinRightInclusion L R) ≫ smallNerve.map (simplicialCategoryJoinInr L R) := by
    rw [pullback.condition, Category.assoc, bundledNerveJoinIso_right]
  change coherentRealization.map (pullback.fst X.hom (nerveJoinRightInclusion L R)) ≫
      (coherentRealization.map (X.hom ≫ (bundledNerveJoinIso L R).inv) ≫
        coherentRealizationAdjunction.counit.app (simplicialCategoryJoin L R)) =
    (coherentRealization.map (pullback.snd X.hom (nerveJoinRightInclusion L R)) ≫
      coherentRealizationAdjunction.counit.app R) ≫ simplicialCategoryJoinInr L R
  have hc := coherentRealizationAdjunction.counit_naturality (simplicialCategoryJoinInr L R)
  change coherentRealization.map (smallNerve.map (simplicialCategoryJoinInr L R)) ≫
    coherentRealizationAdjunction.counit.app (simplicialCategoryJoin L R) = _ at hc
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← Category.assoc, hb,
    CategoryTheory.Functor.map_comp, Category.assoc, hc, Category.assoc]

private theorem existsUnique_realizeRightBlockComparison (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) :
    ∃! f : ((simplicialThenRealizeRight L R).obj X).left ⟶ rightBlock (realizedJoinBase L R X).hom,
      f ≫ rightBlockInclusion (realizedJoinBase L R X).hom =
        coherentRealization.map (pullback.fst X.hom (nerveJoinRightInclusion L R)) := by
  apply existsUnique_enrichedFactor (rightBlockInclusion (realizedJoinBase L R X).hom)
    (fun _ _ h ↦ Subtype.ext h) (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))
  intro x
  let z := ((simplicialThenRealizeRight L R).obj X).hom.obj x
  exact ⟨⟨_, z, (congrArg (fun G ↦ G.obj x) (realizeRightPullback_fst L R X)).symm⟩, rfl⟩

private theorem rightBlockAdjunction_unit_restriction (L R : SmallSimplicialCategory.{u})
    (X : Over (simplicialCategoryJoin L R)) :
    rightBlockInclusion X.hom ≫ ((rightBlockAdjunction L R).unit.app X).left =
      simplicialCategoryJoinInr L (rightBlock X.hom) := by
  change _ ≫ (rightJoinLift L R (𝟙 ((rightBlockFunctor L R).obj X))).left = _
  rw [rightJoinLift_spec]
  exact Category.id_comp _

private theorem realizeThenEnrichedAdjunction_unit_left (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) :
    ((realizeThenEnrichedAdjunction L R).unit.app X).left =
      coherentRealizationAdjunction.unit.app X.left ≫
        smallNerve.map ((rightBlockAdjunction L R).unit.app (realizedJoinBase L R X)).left ≫
          (bundledNerveJoinIso L (rightBlock (realizedJoinBase L R X).hom)).hom := by
  change ((𝟙 _ ≫ coherentRealizationAdjunction.unit.app X.left) ≫
    smallNerve.map ((rightBlockAdjunction L R).unit.app (realizedJoinBase L R X)).left) ≫
      (bundledNerveJoinIso L (rightBlock (realizedJoinBase L R X).hom)).hom = _
  rw [Category.id_comp, Category.assoc]

private theorem realizesRightBlockIso_transpose (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) :
    let A := realizedJoinBase L R X
    let B := rightBlock A.hom
    let i := ((rightBlockAdjunction L R).unit.app A).left
    let f := ((coherentRealizationRightBlockIso L R).hom.app X).left
    let t := pullback.fst X.hom (nerveJoinRightInclusion L R)
    (coherentRealization.map t) ≫ i = f ≫ simplicialCategoryJoinInr L B := by
  dsimp only
  have hm := Adjunction.homEquiv_leftAdjointUniq_hom_app (simplicialThenRealizeAdjunction L R)
    (realizeThenEnrichedAdjunction L R) X
  change (simplicialThenRealizeAdjunction L R).homEquiv _ _
    ((coherentRealizationRightBlockIso L R).hom.app X) = _ at hm
  dsimp only [simplicialThenRealizeAdjunction] at hm
  rw [Adjunction.comp_homEquiv] at hm
  change (simplicialJoinRightOverAdjunction (smallNerve.obj L) (smallNerve.obj R)).homEquiv _ _
    ((realizeOverAdjunction R).homEquiv _ _ ((coherentRealizationRightBlockIso L R).hom.app X)) = _ at hm
  have h := simplicialJoinRightOverAdjunction_homEquiv_restriction
    ((realizeOverAdjunction R).homEquiv _ _ ((coherentRealizationRightBlockIso L R).hom.app X))
  rw [hm] at h
  change pullback.fst _ _ ≫ ((realizeThenEnrichedAdjunction L R).unit.app X).left =
    ((realizeOverAdjunction R).homEquiv _ _ ((coherentRealizationRightBlockIso L R).hom.app X)).left ≫ _ at h
  rw [realizeThenEnrichedAdjunction_unit_left, Adjunction.homEquiv_unit] at h
  change _ = (coherentRealizationAdjunction.unit.app _ ≫
    smallNerve.map ((coherentRealizationRightBlockIso L R).hom.app X).left) ≫ _ at h
  have hh := congrArg (fun k ↦ k ≫ (bundledNerveJoinIso L (rightBlock (realizedJoinBase L R X).hom)).inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hh
  let B := rightBlock (realizedJoinBase L R X).hom
  change _ = _ ≫ _ ≫ nerveJoinRightInclusion L B ≫ (bundledNerveJoinIso L B).inv at hh
  rw [bundledNerveJoinIso_right L B] at hh
  have hn := (coherentRealizationAdjunction.unit_naturality
    (pullback.fst X.hom (nerveJoinRightInclusion L R))).symm
  change _ ≫ coherentRealizationAdjunction.unit.app X.left =
    coherentRealizationAdjunction.unit.app _ ≫ smallNerve.map (coherentRealization.map _) at hn
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp]
  rw [← Category.assoc (pullback.fst X.hom (nerveJoinRightInclusion L R))
    (coherentRealizationAdjunction.unit.app X.left), hn, Category.assoc] at hh
  exact hh

private theorem realizesRightBlockIso_comp_inclusion (L R : SmallSimplicialCategory.{u})
    (X : Over (nerveJoin (smallNerve.obj L) (smallNerve.obj R))) :
    ((coherentRealizationRightBlockIso L R).hom.app X).left ≫ rightBlockInclusion (realizedJoinBase L R X).hom =
      coherentRealization.map (pullback.fst X.hom (nerveJoinRightInclusion L R)) := by
  let A := realizedJoinBase L R X
  let B := rightBlock A.hom
  let f := ((coherentRealizationRightBlockIso L R).hom.app X).left
  obtain ⟨g, hg, _⟩ := existsUnique_realizeRightBlockComparison L R X
  have e : g ≫ simplicialCategoryJoinInr L B = f ≫ simplicialCategoryJoinInr L B := by
    calc
      _ = (g ≫ rightBlockInclusion A.hom) ≫ ((rightBlockAdjunction L R).unit.app A).left := by
        rw [Category.assoc, rightBlockAdjunction_unit_restriction]
      _ = _ := by rw [hg]; exact realizesRightBlockIso_transpose L R X
  have h := existsUnique_enrichedFactor (simplicialCategoryJoinInr L B)
    (fun _ _ eq ↦ EnrichedJoin.right.inj eq) (EnrichedJoin.simplicialPresentation L B).right
    (f ≫ simplicialCategoryJoinInr L B) (fun x ↦ ⟨f.obj x, rfl⟩)
  have eg := h.unique e rfl
  change f ≫ rightBlockInclusion A.hom = _
  rw [← eg, hg]

theorem thickeningToOrdinal_obj (J : Type u) [LinearOrder J] (x : SimplicialThickening J) :
    (thickeningToOrdinal J).obj x = x.as := by
  have h := degreewiseCategoriesFullyFaithful.map_preimage
    (thickeningToOrdinalDegrees J ≫ (degreewiseCategoryOfFixedObjectsIso (discreteSimplicialCategoryFixedObjects (Cat.of J))).inv)
  exact congrArg (fun η ↦ (η.app (op ⦋0⦌)).toFunctor.obj x) h

private abbrev discreteOrdinal (J : Type u) [LinearOrder J] := discreteSimplicialCategory (Cat.of J)

private def ordinalNerveSimplex (J : Type u) [LinearOrder J] (d : SimplexCategoryᵒᵖ)
    (F : (smallNerve.obj (discreteOrdinal J)).obj d) : (nerve J).obj d := by
  let E : EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) ⟶
      discreteOrdinal J := F
  let j (i : Fin (d.unop.len + 1)) : J := E.obj ⟨⟨i⟩⟩
  have mono : Monotone j := by
    intro i k h
    let x : SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))) := ⟨⟨i⟩⟩
    let y : SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))) := ⟨⟨k⟩⟩
    let p := nerveEquiv.symm (thickeningEndpointPath x.as y.as h)
    exact leOfHom ((E.map x y).app (op ⦋0⦌) p)
  exact mono.functor

private def ordinalNerveSimplexInv (J : Type u) [LinearOrder J] (d : SimplexCategoryᵒᵖ)
    (F : (nerve J).obj d) : (smallNerve.obj (discreteOrdinal J)).obj d :=
  let v : ULift.{u} (Fin (d.unop.len + 1)) ⥤ Fin (d.unop.len + 1) :=
    (show Monotone ULift.down from fun _ _ h ↦ h).functor
  thickeningToOrdinal _ ≫ discreteSimplicialMap (v ⋙ F).toCatHom

private def ordinalNerveSimplexEquiv (J : Type u) [LinearOrder J] (d : SimplexCategoryᵒᵖ) :
    (smallNerve.obj (discreteOrdinal J)).obj d ≃ (nerve J).obj d where
  toFun := ordinalNerveSimplex J d
  invFun := ordinalNerveSimplexInv J d
  left_inv F := by
    refine EnrichedFunctor.ext _ (fun x ↦ ?_) fun x y ↦ ?_
    · exact congrArg (fun z : ULift.{u} (Fin (d.unop.len + 1)) ↦ F.obj (SimplicialThickening.mk z))
        (thickeningToOrdinal_obj (ULift.{u} (Fin (d.unop.len + 1))) x)
    · ext n : 2
      ext t
      change @Eq (@Quiver.Hom J (inferInstance : Quiver J) (F.obj x) (F.obj y)) _ _
      exact (Preorder.subsingleton_hom (α := J) (F.obj x) (F.obj y)).elim _ _
  right_inv F := by
    apply nerve.ext_of_isThin
    funext x
    exact congrArg (fun z : ULift.{u} (Fin (d.unop.len + 1)) ↦ F.obj z.down)
      (thickeningToOrdinal_obj (ULift.{u} (Fin (d.unop.len + 1))) ⟨⟨x⟩⟩)

private def discreteOrdinalNerveIso (J : Type u) [LinearOrder J] :
    smallNerve.obj (discreteOrdinal J) ≅ nerve J :=
  NatIso.ofComponents (fun d ↦ (ordinalNerveSimplexEquiv J d).toIso) (by
    intro m n α
    apply ConcreteCategory.hom_ext
    intro F
    apply nerve.ext_of_isThin
    rfl)

private abbrev lowerOrdinal {J : Type u} [LinearOrder J] (r : J) := {j : J // j < r}
private abbrev upperOrdinal {J : Type u} [LinearOrder J] (r : J) := {j : J // r ≤ j}

private abbrev lowerOrdinalInclusion {J : Type u} [LinearOrder J] (r : J) :
    discreteOrdinal (lowerOrdinal r) ⟶ discreteOrdinal J :=
  discreteSimplicialMap (show lowerOrdinal r ⥤ J from (show Monotone Subtype.val from fun _ _ h ↦ h).functor).toCatHom

private abbrev upperOrdinalInclusion {J : Type u} [LinearOrder J] (r : J) :
    discreteOrdinal (upperOrdinal r) ⟶ discreteOrdinal J :=
  discreteSimplicialMap (show upperOrdinal r ⥤ J from (show Monotone Subtype.val from fun _ _ h ↦ h).functor).toCatHom

private theorem lowerOrdinalInclusion_obj {J : Type u} [LinearOrder J] (r : J)
    (x : discreteOrdinal (lowerOrdinal r)) : (lowerOrdinalInclusion r).obj x = x.val :=
  discreteSimplicialMap_obj _ x

private theorem upperOrdinalInclusion_obj {J : Type u} [LinearOrder J] (r : J)
    (x : discreteOrdinal (upperOrdinal r)) : (upperOrdinalInclusion r).obj x = x.val :=
  discreteSimplicialMap_obj _ x

private theorem discreteOrdinalHomSubsingleton {J : Type u} [LinearOrder J] (x y : discreteOrdinal J)
    (d : SimplexCategoryᵒᵖ) : Subsingleton ((x ⟶[SSet.{u}] y).obj d) :=
  Preorder.subsingleton_hom (α := J) x y

private def discreteOrdinalHomTerminal {J : Type u} [LinearOrder J] {x y : discreteOrdinal J}
    (h : (show J from x) ≤ (show J from y)) : IsTerminal (x ⟶[SSet.{u}] y) := by
  refine IsTerminal.ofUniqueHom (fun T ↦ ⟨fun _ ↦ ↾fun _ ↦ @homOfLE J _ x y h, ?_⟩) ?_
  · intro _ d _
    apply ConcreteCategory.hom_ext
    intro _
    exact (discreteOrdinalHomSubsingleton x y d).elim _ _
  · intro T f
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro _
    exact (discreteOrdinalHomSubsingleton x y d).elim _ _

private def discreteOrdinalHomInitial {J : Type u} [LinearOrder J] {x y : discreteOrdinal J}
    (h : (show J from y) < (show J from x)) : IsInitial (x ⟶[SSet.{u}] y) :=
  SSet.isInitialOfNotNonempty (fun ⟨f⟩ ↦ h.not_ge (@leOfHom J _ x y f))

private theorem discreteOrdinalEmbedding_full {J K : Type u} [LinearOrder J] [LinearOrder K]
    {f : J →o K} (hf : StrictMono f) (x y : discreteOrdinal J) :
    IsIso ((discreteSimplicialMap (f.monotone.functor.toCatHom)).map x y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  refine ⟨fun _ _ _ ↦ (discreteOrdinalHomSubsingleton x y d).elim _ _, fun q ↦ ?_⟩
  have hq : f (show J from x) ≤ f (show J from y) := by
    have hq := @leOfHom K _ ((discreteSimplicialMap (f.monotone.functor.toCatHom)).obj x)
      ((discreteSimplicialMap (f.monotone.functor.toCatHom)).obj y) q
    rw [discreteSimplicialMap_obj, discreteSimplicialMap_obj] at hq
    exact hq
  exact ⟨@homOfLE J _ x y (hf.le_iff_le.mp hq), (discreteOrdinalHomSubsingleton _ _ d).elim _ _⟩

private abbrev ordinalBlocks {J : Type u} [LinearOrder J] (r : J) :=
  simplicialCategoryJoin (discreteOrdinal (lowerOrdinal r)) (discreteOrdinal (upperOrdinal r))

private def ordinalBlocksComparison {J : Type u} [LinearOrder J] (r : J) :
    ordinalBlocks r ⟶ discreteOrdinal J :=
  EnrichedJoin.desc SSet.{u} (lowerOrdinalInclusion r) (upperOrdinalInclusion r) (by
    intro x y
    apply discreteOrdinalHomTerminal
    rw [lowerOrdinalInclusion_obj, upperOrdinalInclusion_obj]
    exact x.property.le.trans y.property)

private theorem ordinalBlocksComparison_left {J : Type u} [LinearOrder J] (r : J)
    (x : discreteOrdinal (lowerOrdinal r)) : (ordinalBlocksComparison r).obj (.left x) = x.val :=
  lowerOrdinalInclusion_obj r x

private theorem ordinalBlocksComparison_right {J : Type u} [LinearOrder J] (r : J)
    (x : discreteOrdinal (upperOrdinal r)) : (ordinalBlocksComparison r).obj (.right x) = x.val :=
  upperOrdinalInclusion_obj r x

private theorem ordinalBlocksComparison_bijective {J : Type u} [LinearOrder J] (r : J) :
    Function.Bijective (ordinalBlocksComparison r).obj := by
  constructor
  · rintro (x | x) (y | y) h
    · rw [ordinalBlocksComparison_left, ordinalBlocksComparison_left] at h
      exact congrArg EnrichedJoin.left (Subtype.ext h)
    · rw [ordinalBlocksComparison_left, ordinalBlocksComparison_right] at h
      exact (x.property.not_ge (h ▸ y.property)).elim
    · rw [ordinalBlocksComparison_right, ordinalBlocksComparison_left] at h
      exact (y.property.not_ge (h ▸ x.property)).elim
    · rw [ordinalBlocksComparison_right, ordinalBlocksComparison_right] at h
      exact congrArg EnrichedJoin.right (Subtype.ext h)
  · intro x
    by_cases h : (show J from x) < r
    · exact ⟨.left ⟨x, h⟩, ordinalBlocksComparison_left _ _⟩
    · exact ⟨.right ⟨x, le_of_not_gt h⟩, ordinalBlocksComparison_right _ _⟩

private theorem ordinalBlocksComparison_full {J : Type u} [LinearOrder J] (r : J) (x y : ordinalBlocks r) :
    IsIso ((ordinalBlocksComparison r).map x y) := by
  cases x with
  | left x =>
    cases y with
    | left y =>
      exact discreteOrdinalEmbedding_full (f := ⟨Subtype.val, fun _ _ h ↦ h⟩)
        (fun _ _ h ↦ h) x y
    | right y =>
      apply isIso_of_isTerminal (CartesianMonoidalCategory.isTerminalTensorUnit : IsTerminal (𝟙_ SSet.{u}))
      apply discreteOrdinalHomTerminal
      rw [ordinalBlocksComparison_left, ordinalBlocksComparison_right]
      exact x.property.le.trans y.property
  | right x =>
    cases y with
    | left y =>
      apply isIso_of_isInitial (initialIsInitial : IsInitial (⊥_ SSet.{u}))
      apply discreteOrdinalHomInitial
      rw [ordinalBlocksComparison_left, ordinalBlocksComparison_right]
      exact y.property.trans_le x.property
    | right y =>
      exact discreteOrdinalEmbedding_full (f := ⟨Subtype.val, fun _ _ h ↦ h⟩)
        (fun _ _ h ↦ h) x y

private def ordinalBlocksIso {J : Type u} [LinearOrder J] (r : J) :
    ordinalBlocks r ≅ discreteOrdinal J := by
  let f := ordinalBlocksComparison r
  let hbij := ordinalBlocksComparison_bijective r
  let hfull := ordinalBlocksComparison_full r
  let hi := existsUnique_enrichedFactor f hbij.injective hfull (𝟙 (discreteOrdinal J)) hbij.surjective
  let g : discreteOrdinal J ⟶ ordinalBlocks r := hi.choose
  have hg : g ≫ f = 𝟙 _ := hi.choose_spec.1
  let hh := existsUnique_enrichedFactor f hbij.injective hfull f (fun x ↦ ⟨x, rfl⟩)
  have hcomp : (f ≫ g) ≫ f = f := by rw [Category.assoc, hg, Category.comp_id]
  have hid : (𝟙 (ordinalBlocks r)) ≫ f = f := Category.id_comp f
  have hfg : f ≫ g = 𝟙 _ := hh.unique hcomp hid
  exact ⟨f, g, hfg, hg⟩

theorem coherentRealizationAdjunction_generator {X : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    (F : coherentRealization.obj X ⟶ C) {d : SimplexCategory} (a : SSet.stdSimplex.obj d ⟶ X) :
    (coherentRealizationAdjunction.homEquiv X C F).app (op d) (SSet.yonedaEquiv a) =
      (coherentRealizationStdSimplexIso.app d).inv ≫ coherentRealization.map a ≫ F := by
  let adj := Presheaf.restrictedULiftYonedaAdjunction.{0}
    (uliftYoneda.{u}.leftKanExtensionUnit cosimplicialThickening.{u})
  have he := congrArg (fun g : X ⟶ smallNerve.obj C ↦ g.app (op d) (SSet.yonedaEquiv a))
    (Adjunction.homEquiv_ofNatIsoRight_apply adj restrictedNerveIso F)
  change (coherentRealizationAdjunction.homEquiv X C F).app (op d) (SSet.yonedaEquiv a) =
    ((adj.homEquiv X C F).app (op d) (SSet.yonedaEquiv a)).down at he
  let L := uliftYoneda.{u}.leftKanExtension cosimplicialThickening.{u}
  let F' : L.obj X ⟶ C := F
  have h := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{0}
    (uliftYoneda.{u}.leftKanExtensionUnit cosimplicialThickening.{u}) F' (SSet.yonedaEquiv a)
  have hh := congrArg ULift.down h
  change _ = (coherentRealizationStdSimplexIso.app d).inv ≫
    L.map (uliftYonedaEquiv.symm (SSet.yonedaEquiv a)) ≫ F' at hh
  rw [show uliftYonedaEquiv.symm (SSet.yonedaEquiv a) = a from SSet.yonedaEquiv.symm_apply_apply a] at hh
  exact he.trans hh

private theorem discreteOrdinalNerveIso_naturality {J K : Type u} [LinearOrder J] [LinearOrder K]
    (f : J ⥤ K) :
    smallNerve.map (discreteSimplicialMap f.toCatHom) ≫ (discreteOrdinalNerveIso K).hom =
      (discreteOrdinalNerveIso J).hom ≫ nerveMap f := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro F
  apply nerve.ext_of_isThin
  funext i
  exact discreteSimplicialMap_obj f.toCatHom (F.obj ⟨⟨i⟩⟩)

private theorem ordinalAugmentation_mate (n : ℕ) :
    coherentRealizationAdjunction.homEquiv (Δ[n] : SSet.{u}) _ (coherentRealizationOrdinalAugmentation n) ≫
      (discreteOrdinalNerveIso (ULift.{u} (Fin (n + 1)))).hom = (SSet.stdSimplex.isoNerve n).hom := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  let a : d.unop ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv z
  have ha : SSet.yonedaEquiv (SSet.stdSimplex.map a) = z :=
    (SSet.yonedaEquiv_map a).trans (SSet.stdSimplex.objEquiv.symm_apply_apply z)
  have h := coherentRealizationAdjunction_generator (coherentRealizationOrdinalAugmentation n) (SSet.stdSimplex.map a)
  have hn := (coherentRealizationStdSimplexIso.inv.naturality a).symm
  change (coherentRealizationStdSimplexIso.app d.unop).inv ≫
    coherentRealization.map (SSet.stdSimplex.map a) = cosimplicialThickening.map a ≫
      (coherentRealizationStdSimplexIso.app ⦋n⦌).inv at hn
  have hc : (coherentRealizationStdSimplexIso.app ⦋n⦌).inv ≫ coherentRealizationOrdinalAugmentation n =
    thickeningToOrdinal (ULift.{u} (Fin (n + 1))) :=
    Iso.inv_hom_id_assoc _ _
  rw [ha, ← Category.assoc, hn, Category.assoc, hc] at h
  apply nerve.ext_of_isThin
  funext i
  change (((discreteOrdinalNerveIso (ULift.{u} (Fin (n + 1)))).hom.app d)
    ((coherentRealizationAdjunction.homEquiv (Δ[n] : SSet.{u}) _ (coherentRealizationOrdinalAugmentation n)).app d z)).obj i = _
  rw [h]
  exact thickeningToOrdinal_obj _ _

private abbrev ordinalIndex {n : ℕ} (r : Fin (n + 1)) : ULift.{u} (Fin (n + 1)) := ULift.up r

private def upperOrdinalOrderIso {n : ℕ} (r : Fin (n + 1)) :
    ULift.{u} (Fin (n - r.val + 1)) ≃o upperOrdinal (ordinalIndex.{u} r) where
  toFun j := ⟨⟨⟨r.val + j.down.val, by have := j.down.isLt; have := r.isLt; omega⟩⟩,
    Nat.le_add_right _ _⟩
  invFun j := ⟨⟨j.val.down.val - r.val, by have := j.val.down.isLt; omega⟩⟩
  left_inv j := by ext; simp
  right_inv j := by
    apply Subtype.ext
    apply ULift.ext
    apply Fin.ext
    have hj : r.val ≤ j.val.down.val := j.property
    dsimp
    omega
  map_rel_iff' := by
    intro i j
    change r.val + i.down.val ≤ r.val + j.down.val ↔ i.down.val ≤ j.down.val
    omega

private def orderIsoCat {J K : Type u} [LinearOrder J] [LinearOrder K] (e : J ≃o K) : Cat.of J ≅ Cat.of K :=
  Cat.isoOfEquiv e.equivalence e.left_inv e.right_inv
    (fun _ ↦ (Preorder.subsingleton_hom (α := J) _ _).elim _ _)
    (fun _ ↦ (Preorder.subsingleton_hom (α := K) _ _).elim _ _)

private def upperOrdinalStdIso {n : ℕ} (r : Fin (n + 1)) :
    (Δ[n - r.val] : SSet.{u}) ≅ smallNerve.obj (discreteOrdinal (upperOrdinal (ordinalIndex.{u} r))) :=
  let e := orderIsoCat (J := ULift.{u} (Fin (n - r.val + 1)))
    (K := upperOrdinal (ordinalIndex.{u} r)) (upperOrdinalOrderIso r)
  SSet.stdSimplex.isoNerve (n - r.val) ≪≫ nerveFunctor.mapIso e ≪≫
    (discreteOrdinalNerveIso (upperOrdinal (ordinalIndex.{u} r))).symm

private theorem upperOrdinalStdIso_comp_inclusion {n : ℕ} (r : Fin (n + 1)) :
    (upperOrdinalStdIso.{u} r).hom ≫ smallNerve.map (upperOrdinalInclusion (ordinalIndex r)) =
      ordinalFinalFace.{u} r ≫ (SSet.stdSimplex.isoNerve n).hom ≫ (discreteOrdinalNerveIso _).inv := by
  let J := ULift.{u} (Fin (n + 1))
  let U := upperOrdinal (ordinalIndex.{u} r)
  let i : U ⥤ J := (show Monotone (fun t : U ↦ (t.val : J)) from fun _ _ h ↦ h).functor
  let e : nerve (ULift.{u} (Fin (n - r.val + 1))) ⟶ nerve U :=
    (nerveFunctor.mapIso (orderIsoCat (upperOrdinalOrderIso.{u} r))).hom
  apply (cancel_mono (discreteOrdinalNerveIso J).hom).mp
  have h := discreteOrdinalNerveIso_naturality i
  change smallNerve.map (upperOrdinalInclusion (ordinalIndex r)) ≫ (discreteOrdinalNerveIso J).hom =
    (discreteOrdinalNerveIso U).hom ≫ nerveMap i at h
  rw [Category.assoc, h, ← Category.assoc]
  change (((SSet.stdSimplex.isoNerve (n - r.val)).hom ≫ e ≫ (discreteOrdinalNerveIso U).inv) ≫
      (discreteOrdinalNerveIso U).hom) ≫ nerveMap i =
    (ordinalFinalFace r ≫ (SSet.stdSimplex.isoNerve n).hom ≫ (discreteOrdinalNerveIso J).inv) ≫
      (discreteOrdinalNerveIso J).hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply nerve.ext_of_isThin
  rfl

private theorem discreteOrdinal_hom_ext {A : SmallSimplicialCategory.{u}} {J : Type u} [LinearOrder J]
    {f g : A ⟶ discreteOrdinal J} (h : ∀ x, f.obj x = g.obj x) : f = g := by
  refine EnrichedFunctor.ext _ h fun x y ↦ ?_
  ext d : 2
  ext t
  exact (discreteOrdinalHomSubsingleton (g.obj x) (g.obj y) d).elim _ _

private abbrev discreteOrdinalMap {a b : SimplexCategory} (f : a ⟶ b) :
    discreteOrdinal (ULift.{u} (Fin (a.len + 1))) ⟶ discreteOrdinal (ULift.{u} (Fin (b.len + 1))) :=
  discreteSimplicialMap f.toOrderHom.uliftMap.monotone.functor.toCatHom

private theorem discreteOrdinalMap_obj {a b : SimplexCategory} (f : a ⟶ b)
    (x : discreteOrdinal (ULift.{u} (Fin (a.len + 1)))) : (discreteOrdinalMap f).obj x = f.toOrderHom.uliftMap x :=
  discreteSimplicialMap_obj _ x

set_option backward.isDefEq.respectTransparency false in
private theorem coherentRealizationOrdinalAugmentation_naturality {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    coherentRealization.{u}.map (SSet.stdSimplex.map f) ≫ coherentRealizationOrdinalAugmentation n =
      coherentRealizationOrdinalAugmentation m ≫ discreteOrdinalMap f := by
  have h := coherentRealizationStdSimplexIso.hom.naturality f
  change coherentRealization.map (SSet.stdSimplex.map f) ≫ (coherentRealizationStdSimplexIso.app ⦋n⦌).hom =
    (coherentRealizationStdSimplexIso.app ⦋m⦌).hom ≫ cosimplicialThickening.map f at h
  rw [coherentRealizationOrdinalAugmentation, coherentRealizationOrdinalAugmentation, ← Category.assoc, h,
    Category.assoc, Category.assoc]
  congr 1
  apply discreteOrdinal_hom_ext (J := ULift.{u} (Fin (n + 1)))
  intro x
  change (thickeningToOrdinal _).obj ((cosimplicialThickening.map f).obj x) =
    (discreteOrdinalMap f).obj ((thickeningToOrdinal _).obj x)
  rw [discreteOrdinalMap_obj, thickeningToOrdinal_obj, thickeningToOrdinal_obj]
  rfl

private abbrev ordinalOldInclusion (n : ℕ) := discreteOrdinalMap (inl' ⦋n⦌ ⦋0⦌)

private def ordinalConeSimplex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    nerveJoin X Δ[0] ⟶ Δ[n + 1] :=
  simplicialJoinMapLeft Δ[0] p ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).hom

private def ordinalConeProjection {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :=
  coherentRealization.map (ordinalConeSimplex p) ≫ coherentRealizationOrdinalAugmentation (n + 1)

private theorem ordinalConeProjection_inl {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    coherentRealization.map (coneBaseInclusion X) ≫ ordinalConeProjection p = ordinalBase p ≫ ordinalOldInclusion n := by
  have h : coneBaseInclusion X ≫ ordinalConeSimplex p = p ≫ SSet.stdSimplex.map (inl' ⦋n⦌ ⦋0⦌) := by
    rw [ordinalConeSimplex, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  have haug : coherentRealization.map (SSet.stdSimplex.map (inl' ⦋n⦌ ⦋0⦌)) ≫
      coherentRealizationOrdinalAugmentation (n + 1) =
    coherentRealizationOrdinalAugmentation n ≫ ordinalOldInclusion n :=
    coherentRealizationOrdinalAugmentation_naturality _
  calc
    _ = coherentRealization.map (coneBaseInclusion X ≫ ordinalConeSimplex p) ≫
      coherentRealizationOrdinalAugmentation (n + 1) := by
      rw [CategoryTheory.Functor.map_comp, Category.assoc]
      rfl
    _ = _ := by rw [h, CategoryTheory.Functor.map_comp, Category.assoc, haug, ← Category.assoc]

private def ordinalRelativeProjection {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    ordinalStraighteningCategory p ⟶ discreteOrdinal (ULift.{u} (Fin (n + 2))) :=
  pushout.desc (ordinalConeProjection p) (ordinalOldInclusion n) (ordinalConeProjection_inl p)


private abbrev ordinalLower {n : ℕ} (r : Fin (n + 1)) := discreteOrdinal (lowerOrdinal (ordinalIndex.{u} r))

private abbrev ordinalUpper {n : ℕ} (r : Fin (n + 1)) := discreteOrdinal (upperOrdinal (ordinalIndex.{u} r))

private def ordinalSplitNerveIso {n : ℕ} (r : Fin (n + 1)) :
    nerveJoin (smallNerve.obj (ordinalLower.{u} r)) (smallNerve.obj (ordinalUpper.{u} r)) ≅ (Δ[n] : SSet.{u}) :=
  (bundledNerveJoinIso (ordinalLower r) (ordinalUpper r)).symm ≪≫
    smallNerve.mapIso (ordinalBlocksIso (ordinalIndex r)) ≪≫
    discreteOrdinalNerveIso _ ≪≫ (SSet.stdSimplex.isoNerve n).symm

private theorem ordinalBlocksIso_right {J : Type u} [LinearOrder J] (r : J) :
    simplicialCategoryJoinInr (discreteOrdinal (lowerOrdinal r)) (discreteOrdinal (upperOrdinal r)) ≫
      (ordinalBlocksIso r).hom = upperOrdinalInclusion r := by
  apply discreteOrdinal_hom_ext (J := J)
  exact fun x ↦ (ordinalBlocksComparison_right r x).trans (upperOrdinalInclusion_obj r x).symm

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalSplitNerveIso_right {n : ℕ} (r : Fin (n + 1)) :
    (upperOrdinalStdIso.{u} r).hom ≫ nerveJoinRightInclusion (ordinalLower r) (ordinalUpper r) ≫
      (ordinalSplitNerveIso r).hom = ordinalFinalFace r := by
  change _ ≫ _ ≫ (bundledNerveJoinIso _ _).inv ≫ smallNerve.map (ordinalBlocksIso _).hom ≫
    (discreteOrdinalNerveIso _).hom ≫ (SSet.stdSimplex.isoNerve n).inv = _
  rw [← Category.assoc (nerveJoinRightInclusion _ _) (bundledNerveJoinIso _ _).inv,
    bundledNerveJoinIso_right, ← smallNerve.map_comp_assoc, ordinalBlocksIso_right, ← Category.assoc,
    upperOrdinalStdIso_comp_inclusion]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

private abbrev ordinalSplitBase {n : ℕ} (r : Fin (n + 1)) {X : SSet.{u}} (p : X ⟶ Δ[n]) :=
  Over.mk (p ≫ (ordinalSplitNerveIso r).inv)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalRealizedJoinBase {n : ℕ} (r : Fin (n + 1)) {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    (realizedJoinBase (ordinalLower r) (ordinalUpper r) (ordinalSplitBase r p)).hom =
      ordinalBase p ≫ (ordinalBlocksIso (ordinalIndex r)).inv := by
  let B := ordinalBlocksIso (ordinalIndex.{u} r)
  let e := (discreteOrdinalNerveIso (ULift.{u} (Fin (n + 1))))
  let a := coherentRealizationOrdinalAugmentation.{u} n
  have ha : (coherentRealizationAdjunction.homEquiv _ _ a) = (SSet.stdSimplex.isoNerve n).hom ≫ e.inv := by
    rw [Iso.eq_comp_inv]
    exact ordinalAugmentation_mate n
  apply (coherentRealizationAdjunction.homEquiv X _).injective
  rw [Adjunction.homEquiv_naturality_right coherentRealizationAdjunction (ordinalBase p) B.inv,
    Adjunction.homEquiv_naturality_left coherentRealizationAdjunction p a, ha]
  change coherentRealizationAdjunction.homEquiv X _
    (coherentRealization.map ((p ≫ (ordinalSplitNerveIso r).inv) ≫ (bundledNerveJoinIso _ _).inv) ≫
      coherentRealizationAdjunction.counit.app _) = _
  let t := (p ≫ (ordinalSplitNerveIso r).inv) ≫ (bundledNerveJoinIso (ordinalLower r) (ordinalUpper r)).inv
  have ht := (coherentRealizationAdjunction.homEquiv X _).apply_symm_apply t
  rw [Adjunction.homEquiv_counit] at ht
  change (coherentRealizationAdjunction.homEquiv X _)
    (coherentRealization.map t ≫ coherentRealizationAdjunction.counit.app _) = _
  refine ht.trans ?_
  change (p ≫ ((SSet.stdSimplex.isoNerve n).hom ≫ e.inv ≫ smallNerve.map B.inv ≫
    (bundledNerveJoinIso _ _).hom)) ≫ (bundledNerveJoinIso _ _).inv = _
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def realizeOrdinalCut {n : ℕ} (r : Fin (n + 1)) {P X : SSet.{u}} {p : X ⟶ Δ[n]}
    {l : P ⟶ X} {q : P ⟶ Δ[n - r.val]} (h : IsPullback l q p (ordinalFinalFace r)) :
    coherentRealization.obj P ≅ rightBlock (realizedJoinBase (ordinalLower r) (ordinalUpper r)
      (ordinalSplitBase r p)).hom := by
  let L := ordinalLower.{u} r
  let R := ordinalUpper.{u} r
  have hp : IsPullback l (q ≫ (upperOrdinalStdIso r).hom)
      (ordinalSplitBase r p).hom (nerveJoinRightInclusion L R) := by
    refine h.of_iso (Iso.refl _) (Iso.refl _) (upperOrdinalStdIso r) (ordinalSplitNerveIso r).symm ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · change ordinalFinalFace r ≫ (ordinalSplitNerveIso r).inv = _
      apply (cancel_mono (ordinalSplitNerveIso r).hom).mp
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, ordinalSplitNerveIso_right]
  exact coherentRealization.mapIso hp.isoPullback ≪≫
    (Over.forget R).mapIso ((coherentRealizationRightBlockIso L R).app (ordinalSplitBase r p))


private theorem realizeOrdinalCut_comp_inclusion {n : ℕ} (r : Fin (n + 1)) {P X : SSet.{u}}
    {p : X ⟶ Δ[n]} {l : P ⟶ X} {q : P ⟶ Δ[n - r.val]} (h : IsPullback l q p (ordinalFinalFace r)) :
    (realizeOrdinalCut r h).hom ≫ rightBlockInclusion
      (realizedJoinBase (ordinalLower r) (ordinalUpper r) (ordinalSplitBase r p)).hom =
      coherentRealization.map l := by
  unfold realizeOrdinalCut
  dsimp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom]
  change coherentRealization.map _ ≫
    ((coherentRealizationRightBlockIso (ordinalLower r) (ordinalUpper r)).hom.app (ordinalSplitBase r p)).left ≫
      rightBlockInclusion (realizedJoinBase (ordinalLower r) (ordinalUpper r) (ordinalSplitBase r p)).hom = _
  rw [realizesRightBlockIso_comp_inclusion, ← CategoryTheory.Functor.map_comp,
    IsPullback.isoPullback_hom_fst]


set_option backward.isDefEq.respectTransparency false in
private theorem isPushout_rightBlock {L R A B C P : SmallSimplicialCategory.{u}}
    (a : A ⟶ simplicialCategoryJoin L R) (b : B ⟶ simplicialCategoryJoin L R)
    (c : C ⟶ simplicialCategoryJoin L R) (p : P ⟶ simplicialCategoryJoin L R)
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P}
    (hf : f ≫ b = a) (hg : g ≫ c = a) (hi : i ≫ p = b) (hj : j ≫ p = c)
    (h : IsPushout f g i j) :
    IsPushout (pullbackBlockMap (simplicialCategoryJoinInr L R) f hf)
      (pullbackBlockMap (simplicialCategoryJoinInr L R) g hg)
      (pullbackBlockMap (simplicialCategoryJoinInr L R) i hi)
      (pullbackBlockMap (simplicialCategoryJoinInr L R) j hj) := by
  let fa : Over.mk a ⟶ Over.mk b := Over.homMk f hf
  let ga : Over.mk a ⟶ Over.mk c := Over.homMk g hg
  let ia : Over.mk b ⟶ Over.mk p := Over.homMk i hi
  let ja : Over.mk c ⟶ Over.mk p := Over.homMk j hj
  have ho : IsPushout fa ga ia ja := IsPushout.of_map_of_faithful (Over.forget _) h
  let := (rightBlockAdjunction L R).leftAdjoint_preservesColimits
  exact (ho.map (rightBlockFunctor L R)).map (Over.forget R)


private abbrev ordinalConeCut {n : ℕ} (r : Fin (n + 1)) : Fin (n + 2) := r.castSucc

private theorem ordinalConeCutLength {n : ℕ} (r : Fin (n + 1)) :
    n - r.val + 1 = n + 1 - (ordinalConeCut r).val := by
  change n - r.val + 1 = n + 1 - r.val
  have := r.isLt
  omega

private def ordinalConeCutStdIso {n : ℕ} (r : Fin (n + 1)) :
    nerveJoin (Δ[n - r.val] : SSet.{u}) Δ[0] ≅ Δ[n + 1 - (ordinalConeCut r).val] :=
  LeanFormalizations.Quasicategories.simplicialJoinStdIso (n - r.val) 0 ≪≫
    SSet.stdSimplex.mapIso (eqToIso (congrArg SimplexCategory.mk (ordinalConeCutLength r)))

private theorem ordinalConeCutOperator {n : ℕ} (r : Fin (n + 1)) :
    tensorHomOf (ordinalFinalFaceOperator r) (𝟙 ⦋0⦌) =
      eqToHom (congrArg SimplexCategory.mk (ordinalConeCutLength r)) ≫
      ordinalFinalFaceOperator (ordinalConeCut r) := by
  ext i : 3
  apply Fin.ext
  dsimp [tensorHomOf]
  simp only [SimplexCategory.eqToHom_toOrderHom, SimplexCategory.len_mk, OrderHom.comp_coe, Function.comp_apply,
    OrderEmbedding.toOrderHom_coe, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply]
  change (Fin.addCases (motive := fun _ ↦ Fin (n + 1 + 1)) (fun j : Fin (n - r.val + 1) ↦ ((ordinalFinalFaceOperator r).toOrderHom j).castAdd 1)
    (fun j : Fin 1 ↦ j.natAdd (n + 1)) i).val = r.val + i.val
  cases i using Fin.addCases with
  | left j => rw [Fin.addCases_left]; rfl
  | right j =>
    have hj : j.val = 0 := by omega
    simp only [Fin.addCases_right, Fin.val_natAdd]
    have hr := r.isLt
    omega

private theorem ordinalConeCutStdIso_comp_inclusion {n : ℕ} (r : Fin (n + 1)) :
    (ordinalConeCutStdIso.{u} r).hom ≫ ordinalFinalFace (ordinalConeCut r) =
      simplicialJoinMapLeft Δ[0] (ordinalFinalFace r) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0).hom := by
  let k := ordinalFinalFaceOperator r
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u} k (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id, ordinalConeCutOperator, CategoryTheory.Functor.map_comp] at h
  exact (Category.assoc _ _ _).trans h.symm


private theorem ordinalConeCut_isPullback {n : ℕ} (r : Fin (n + 1)) {P X : SSet.{u}}
    {p : X ⟶ Δ[n]} {l : P ⟶ X} {q : P ⟶ Δ[n - r.val]} (h : IsPullback l q p (ordinalFinalFace r)) :
    IsPullback (simplicialJoinMapLeft Δ[0] l) (simplicialJoinMapLeft Δ[0] q ≫ (ordinalConeCutStdIso r).hom)
      (ordinalConeSimplex p) (ordinalFinalFace (ordinalConeCut r)) := by
  refine (isPullback_simplicialJoinMapLeft (Δ[0] : SSet.{u}) h).of_iso (Iso.refl _) (Iso.refl _)
    (ordinalConeCutStdIso r) (LeanFormalizations.Quasicategories.simplicialJoinStdIso n 0) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (ordinalConeCutStdIso_comp_inclusion r).symm

private theorem mem_ordinalRightBlock {J : Type u} [LinearOrder J] (r : J)
    {A : SmallSimplicialCategory.{u}} (a : A ⟶ discreteOrdinal J) (x : A) :
    (a ≫ (ordinalBlocksIso r).inv).obj x ∈ Set.range
      (simplicialCategoryJoinInr (discreteOrdinal (lowerOrdinal r)) (discreteOrdinal (upperOrdinal r))).obj ↔
      r ≤ (show J from a.obj x) := by
  have h (y : discreteOrdinal (upperOrdinal r)) :
      (ordinalBlocksIso r).hom.obj (.right y) = y.val := ordinalBlocksComparison_right r y
  have hr : (ordinalBlocksIso r).hom.obj ((ordinalBlocksIso r).inv.obj (a.obj x)) = a.obj x :=
    congrArg (fun F : discreteOrdinal J ⟶ discreteOrdinal J ↦ F.obj (a.obj x)) (ordinalBlocksIso r).inv_hom_id
  constructor
  · rintro ⟨y, hy⟩
    change EnrichedJoin.right y = (ordinalBlocksIso r).inv.obj (a.obj x) at hy
    rw [← hy, h] at hr
    exact hr ▸ y.property
  · intro hx
    refine ⟨⟨a.obj x, hx⟩, (ordinalBlocksComparison_bijective r).injective ?_⟩
    change (ordinalBlocksIso r).hom.obj (.right ⟨a.obj x, hx⟩) = _
    exact (h ⟨a.obj x, hx⟩).trans hr.symm

private def fullSubcategoryIsoOfIff (A : SmallSimplicialCategory.{u}) {P Q : A → Prop}
    (h : ∀ x, P x ↔ Q x) : fullSimplicialSubcategory A P ≅ fullSimplicialSubcategory A Q where
  hom := {
    obj x := ⟨x.val, (h x.val).mp x.property⟩
    map _ _ := 𝟙 _
    map_id x := (EnrichedFunctor.id SSet.{u} A).map_id x.val
    map_comp x y z := (EnrichedFunctor.id SSet.{u} A).map_comp x.val y.val z.val }
  inv := {
    obj x := ⟨x.val, (h x.val).mpr x.property⟩
    map _ _ := 𝟙 _
    map_id x := (EnrichedFunctor.id SSet.{u} A).map_id x.val
    map_comp x y z := (EnrichedFunctor.id SSet.{u} A).map_comp x.val y.val z.val }
  hom_inv_id := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
    exact Category.id_comp _
  inv_hom_id := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
    exact Category.id_comp _

private theorem fullSubcategoryIsoOfIff_inclusion (A : SmallSimplicialCategory.{u}) {P Q : A → Prop}
    (h : ∀ x, P x ↔ Q x) :
    (fullSubcategoryIsoOfIff A h).hom ≫ fullSimplicialInclusion A Q = fullSimplicialInclusion A P := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ ?_
  exact Category.id_comp _


private def fullSubcategoryIsoOfRange {A B : SmallSimplicialCategory.{u}} {P : A → Prop}
    (f : B ⟶ A) (hf : Function.Injective f.obj) (hfull : ∀ x y, IsIso (f.map x y))
    (hrange : ∀ x, P x ↔ x ∈ Set.range f.obj) : B ≅ fullSimplicialSubcategory A P := by
  let i := fullSimplicialInclusion A P
  have hi : Function.Injective i.obj := fun _ _ h ↦ Subtype.ext h
  have hif : ∀ x y, IsIso (i.map x y) := fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _))
  let h₁ := existsUnique_enrichedFactor i hi hif f (fun x ↦ ⟨⟨_, (hrange _).mpr ⟨x, rfl⟩⟩, rfl⟩)
  let h₂ := existsUnique_enrichedFactor f hf hfull i (fun x ↦ (hrange _).mp x.property)
  let into := h₁.choose
  let back := h₂.choose
  have hto : into ≫ i = f := h₁.choose_spec.1
  have hfrom : back ≫ f = i := h₂.choose_spec.1
  refine ⟨into, back, ?_, ?_⟩
  · apply (existsUnique_enrichedFactor f hf hfull f (fun x ↦ ⟨x, rfl⟩)).unique
    · change (into ≫ back) ≫ f = f
      rw [Category.assoc, hfrom, hto]
    · change (𝟙 B) ≫ f = f
      exact Category.id_comp _
  · apply (existsUnique_enrichedFactor i hi hif i (fun x ↦ ⟨x, rfl⟩)).unique
    · change (back ≫ into) ≫ i = i
      rw [Category.assoc, hto, hfrom]
    · change (𝟙 (fullSimplicialSubcategory A P)) ≫ i = i
      exact Category.id_comp _

private theorem fullSubcategoryIsoOfRange_inclusion {A B : SmallSimplicialCategory.{u}} {P : A → Prop}
    (f : B ⟶ A) (hf : Function.Injective f.obj) (hfull : ∀ x y, IsIso (f.map x y))
    (hrange : ∀ x, P x ↔ x ∈ Set.range f.obj) :
    (fullSubcategoryIsoOfRange f hf hfull hrange).hom ≫ fullSimplicialInclusion A P = f :=
  (existsUnique_enrichedFactor (fullSimplicialInclusion A P)
    (fun _ _ h ↦ Subtype.ext h) (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _))) f
    (fun x ↦ ⟨⟨_, (hrange _).mpr ⟨x, rfl⟩⟩, rfl⟩)).choose_spec.1

private theorem ordinalOldInclusion_obj_val (n : ℕ)
    (j : discreteOrdinal (ULift.{u} (Fin (n + 1)))) :
    ((show ULift.{u} (Fin (n + 2)) from (ordinalOldInclusion n).obj j).down).val =
      (show ULift.{u} (Fin (n + 1)) from j).down.val := by
  rw [discreteOrdinalMap_obj]
  rfl

private theorem ordinalFinalFaceOperator_obj_val {n : ℕ} (r : Fin (n + 1))
    (j : discreteOrdinal (ULift.{u} (Fin (n - r.val + 1)))) :
    ((show ULift.{u} (Fin (n + 1)) from (discreteOrdinalMap (ordinalFinalFaceOperator r)).obj j).down).val =
      r.val + (show ULift.{u} (Fin (n - r.val + 1)) from j).down.val := by
  rw [discreteOrdinalMap_obj]
  rfl

private theorem discreteOrdinalFinalFace_range {n : ℕ} (r : Fin (n + 1))
    (j : discreteOrdinal (ULift.{u} (Fin (n + 1)))) :
    j ∈ Set.range (discreteOrdinalMap (ordinalFinalFaceOperator r)).obj ↔
      ordinalIndex r ≤ (show ULift.{u} (Fin (n + 1)) from j) := by
  constructor
  · rintro ⟨k, rfl⟩
    change r.val ≤ ((show ULift.{u} (Fin (n + 1)) from (discreteOrdinalMap (ordinalFinalFaceOperator r)).obj k).down).val
    rw [ordinalFinalFaceOperator_obj_val]
    omega
  · intro h
    let k := (upperOrdinalOrderIso.{u} r).symm ⟨j, h⟩
    refine ⟨k, ULift.ext (Fin.ext ?_)⟩
    refine (ordinalFinalFaceOperator_obj_val r k).trans ?_
    exact congrArg (fun t : upperOrdinal (ordinalIndex.{u} r) ↦ t.val.down.val)
      ((upperOrdinalOrderIso.{u} r).apply_symm_apply ⟨j, h⟩)

private theorem ordinalFinalFaceOperator_strictMono {n : ℕ} (r : Fin (n + 1)) :
    StrictMono (ordinalFinalFaceOperator r).toOrderHom.uliftMap := by
  intro i j h
  exact Nat.add_lt_add_left h r.val

private abbrev ordinalExtendedSplit {n : ℕ} (r : Fin (n + 1)) :=
  (ordinalBlocksIso (ordinalIndex.{u} (ordinalConeCut r))).inv

private theorem mem_ordinalExtendedCut {n : ℕ} (r : Fin (n + 1)) {A : SmallSimplicialCategory.{u}}
    (a : A ⟶ discreteOrdinal (ULift.{u} (Fin (n + 1)))) (x : A) :
    ((a ≫ ordinalOldInclusion n) ≫ ordinalExtendedSplit r).obj x ∈ Set.range
      (simplicialCategoryJoinInr (ordinalLower (ordinalConeCut r)) (ordinalUpper (ordinalConeCut r))).obj ↔
      ordinalIndex r ≤ (show ULift.{u} (Fin (n + 1)) from a.obj x) := by
  rw [mem_ordinalRightBlock]
  change r.val ≤ ((show ULift.{u} (Fin (n + 2)) from (ordinalOldInclusion n).obj (a.obj x)).down).val ↔ _
  rw [ordinalOldInclusion_obj_val]
  rfl


private abbrev ordinalUpperTotal {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :=
  pullback p (ordinalFinalFace r)

/-- The projection of the literal final-face pullback to the standard final face. -/
abbrev ordinalUpperProjection {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :=
  pullback.snd p (ordinalFinalFace r)

set_option backward.isDefEq.respectTransparency false in
private def ordinalStraighteningInclusion {n m : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]}
    (f : Y ⟶ X) (g : ⦋m⦌ ⟶ ⦋n⦌) (h : f ≫ p = q ≫ SSet.stdSimplex.map g) :
    ordinalStraighteningCategory q ⟶ ordinalStraighteningCategory p := by
  refine pushout.desc (coherentRealization.map (simplicialJoinMapLeft Δ[0] f) ≫ pushout.inl _ _)
    (discreteOrdinalMap g ≫ pushout.inr _ _) ?_
  have hi : coneBaseInclusion Y ≫ simplicialJoinMapLeft Δ[0] f = f ≫ coneBaseInclusion X :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality f (𝟙 (Δ[0] : SSet.{u}))
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hi, CategoryTheory.Functor.map_comp,
    Category.assoc, pushout.condition, ← Category.assoc (coherentRealization.map f),
    ← Category.assoc (coherentRealization.map f), ← CategoryTheory.Functor.map_comp, h,
    CategoryTheory.Functor.map_comp, Category.assoc (coherentRealization.map q), Category.assoc,
    coherentRealizationOrdinalAugmentation_naturality]
  simp only [Category.assoc]

private theorem ordinalStraighteningInclusion_inl {n m : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]}
    (f : Y ⟶ X) (g : ⦋m⦌ ⟶ ⦋n⦌) (h : f ≫ p = q ≫ SSet.stdSimplex.map g) :
    pushout.inl (coherentRealization.map (coneBaseInclusion Y)) (ordinalBase q) ≫
      ordinalStraighteningInclusion f g h = coherentRealization.map (simplicialJoinMapLeft Δ[0] f) ≫
      pushout.inl (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p) :=
  pushout.inl_desc _ _ _

private theorem ordinalStraighteningInclusion_inr {n m : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]}
    (f : Y ⟶ X) (g : ⦋m⦌ ⟶ ⦋n⦌) (h : f ≫ p = q ≫ SSet.stdSimplex.map g) :
    pushout.inr (coherentRealization.map (coneBaseInclusion Y)) (ordinalBase q) ≫
      ordinalStraighteningInclusion f g h = discreteOrdinalMap g ≫
      pushout.inr (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p) :=
  pushout.inr_desc _ _ _

private abbrev ordinalStraighteningCutInclusion {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :=
  ordinalStraighteningInclusion (pullback.fst p (ordinalFinalFace r)) (ordinalFinalFaceOperator r) pullback.condition

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalStraighteningCutInclusion_vertex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (r : Fin (n + 1)) :
    (ordinalStraighteningCutInclusion p r).obj (ordinalStraighteningVertex (ordinalUpperProjection p r) 0) =
      ordinalStraighteningVertex p r := by
  let q := ordinalUpperProjection p r
  change (pushout.inr (coherentRealization.map (coneBaseInclusion (ordinalUpperTotal p r))) (ordinalBase q) ≫
    ordinalStraighteningCutInclusion p r).obj (ULift.up (0 : Fin (n - r.val + 1))) = _
  rw [ordinalStraighteningInclusion_inr]
  have h : (discreteOrdinalMap (ordinalFinalFaceOperator r)).obj (ULift.up 0) = ULift.up r := by
    apply ULift.ext
    apply Fin.ext
    rw [ordinalFinalFaceOperator_obj_val]
    exact Nat.add_zero _
  change (pushout.inr (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p)).obj
    ((discreteOrdinalMap (ordinalFinalFaceOperator r)).obj (ULift.up 0)) = _
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalStraighteningInclusion_apex {n m : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]}
    (f : Y ⟶ X) (g : ⦋m⦌ ⟶ ⦋n⦌) (h : f ≫ p = q ≫ SSet.stdSimplex.map g) :
    (ordinalStraighteningInclusion f g h).obj (ordinalStraighteningApex q) = ordinalStraighteningApex p := by
  let a := coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0)
  let k (T : SSet.{u}) := LeanFormalizations.Quasicategories.simplicialJoinInr T (Δ[0] : SSet.{u})
  have hh : k Y ≫ simplicialJoinMapLeft Δ[0] f = k X := by
    rw [simplicialJoinMapLeft, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
  have H : coherentRealization.map (k Y) ≫ coherentRealization.map (simplicialJoinMapLeft Δ[0] f) =
      coherentRealization.map (k X) := by rw [← CategoryTheory.Functor.map_comp, hh]
  change (coherentRealization.map (k Y) ≫ pushout.inl _ _ ≫ ordinalStraighteningInclusion f g h).obj a =
    (coherentRealization.map (k X) ≫ pushout.inl _ _).obj a
  rw [ordinalStraighteningInclusion_inl, ← Category.assoc, H]


private theorem cancel_fullSimplicialInclusion {A B : SmallSimplicialCategory.{u}} {P : B → Prop}
    {f g : A ⟶ fullSimplicialSubcategory B P}
    (h : f ≫ fullSimplicialInclusion B P = g ≫ fullSimplicialInclusion B P) : f = g :=
  (existsUnique_enrichedFactor (fullSimplicialInclusion B P)
    (fun _ _ w ↦ Subtype.ext w) (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))
    (g ≫ fullSimplicialInclusion B P) (fun x ↦ ⟨g.obj x, rfl⟩)).unique h rfl

private abbrev ordinalRelativeCutBase {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :=
  ordinalRelativeProjection p ≫ ordinalExtendedSplit r

set_option backward.isDefEq.respectTransparency false in
private theorem existsOrdinalCutFactor {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :
    ∃ F : ordinalStraighteningCategory (ordinalUpperProjection p r) ⟶ rightBlock (ordinalRelativeCutBase p r),
      IsIso F ∧ F ≫ rightBlockInclusion (ordinalRelativeCutBase p r) = ordinalStraighteningCutInclusion p r := by
  let L := ordinalLower.{u} (ordinalConeCut r)
  let R := ordinalUpper.{u} (ordinalConeCut r)
  let f := coherentRealization.map (coneBaseInclusion X)
  let g := ordinalBase p
  let i := pushout.inl f g
  let j := pushout.inr f g
  let a := (g ≫ ordinalOldInclusion n) ≫ ordinalExtendedSplit r
  let b := (realizedJoinBase L R (ordinalSplitBase (ordinalConeCut r) (ordinalConeSimplex p))).hom
  let c := ordinalOldInclusion n ≫ ordinalExtendedSplit r
  let t := ordinalRelativeCutBase p r
  let q := ordinalUpperProjection p r
  let l := pullback.fst p (ordinalFinalFace r)
  let A := ordinalUpperTotal p r
  let h : IsPullback l q p (ordinalFinalFace r) := IsPullback.of_hasPullback _ _
  have hb : b = ordinalConeProjection p ≫ ordinalExtendedSplit r := ordinalRealizedJoinBase _ _
  have hf : f ≫ b = a := by rw [hb, ← Category.assoc, ordinalConeProjection_inl]
  have hg : g ≫ c = a := (Category.assoc _ _ _).symm
  have hi : i ≫ t = b := by
    change i ≫ pushout.desc (ordinalConeProjection p) (ordinalOldInclusion n) (ordinalConeProjection_inl p) ≫
      ordinalExtendedSplit r = _
    rw [← Category.assoc, show i ≫ pushout.desc (ordinalConeProjection p) (ordinalOldInclusion n)
      (ordinalConeProjection_inl p) = _ from pushout.inl_desc _ _ _, hb]
  have hj : j ≫ t = c := by
    change j ≫ pushout.desc (ordinalConeProjection p) (ordinalOldInclusion n) (ordinalConeProjection_inl p) ≫
      ordinalExtendedSplit r = _
    rw [← Category.assoc, show j ≫ pushout.desc (ordinalConeProjection p) (ordinalOldInclusion n)
      (ordinalConeProjection_inl p) = _ from pushout.inr_desc _ _ _]
  have H := isPushout_rightBlock a b c t hf hg hi hj (IsPushout.of_hasPushout f g)
  let a₀ := (realizedJoinBase (ordinalLower r) (ordinalUpper r) (ordinalSplitBase r p)).hom
  have ha₀ : a₀ = g ≫ (ordinalBlocksIso (ordinalIndex r)).inv := ordinalRealizedJoinBase r p
  have ha (x : coherentRealization.obj X) :
      a₀.obj x ∈ Set.range (simplicialCategoryJoinInr (ordinalLower r) (ordinalUpper r)).obj ↔
        a.obj x ∈ Set.range (simplicialCategoryJoinInr L R).obj := by
    rw [ha₀, mem_ordinalRightBlock, mem_ordinalExtendedCut]
  let eA : coherentRealization.obj A ≅ rightBlock a :=
    realizeOrdinalCut r h ≪≫ fullSubcategoryIsoOfIff _ ha
  have eA_spec : eA.hom ≫ rightBlockInclusion a = coherentRealization.map l := by
    change (realizeOrdinalCut r h).hom ≫ (fullSubcategoryIsoOfIff _ ha).hom ≫ rightBlockInclusion a = _
    rw [fullSubcategoryIsoOfIff_inclusion]
    exact realizeOrdinalCut_comp_inclusion r h
  let eB := realizeOrdinalCut (ordinalConeCut r) (ordinalConeCut_isPullback r h)
  have eB_spec : eB.hom ≫ rightBlockInclusion b = coherentRealization.map (simplicialJoinMapLeft Δ[0] l) :=
    realizeOrdinalCut_comp_inclusion _ _
  let d := discreteOrdinalMap (ordinalFinalFaceOperator r)
  have hd : Function.Injective d.obj := by
    intro x y he
    have w := congrArg (fun z : discreteOrdinal (ULift.{u} (Fin (n + 1))) ↦ z.down.val) he
    apply ULift.ext
    apply Fin.ext
    exact Nat.add_left_cancel ((ordinalFinalFaceOperator_obj_val r x).symm.trans
      (w.trans (ordinalFinalFaceOperator_obj_val r y)))
  have hd' : ∀ x y, IsIso (d.map x y) :=
    discreteOrdinalEmbedding_full (ordinalFinalFaceOperator_strictMono.{u} r)
  have hc (x : discreteOrdinal (ULift.{u} (Fin (n + 1)))) : c.obj x ∈ Set.range
      (simplicialCategoryJoinInr L R).obj ↔ x ∈ Set.range d.obj := by
    change ((𝟙 _ ≫ ordinalOldInclusion n) ≫ ordinalExtendedSplit r).obj x ∈ _ ↔ _
    rw [mem_ordinalExtendedCut, discreteOrdinalFinalFace_range]
    rfl
  let eC : discreteOrdinal (ULift.{u} (Fin (n - r.val + 1))) ≅ rightBlock c :=
    fullSubcategoryIsoOfRange d hd hd' hc
  have eC_spec : eC.hom ≫ rightBlockInclusion c = d := fullSubcategoryIsoOfRange_inclusion d hd hd' hc
  let jB := pullbackBlockMap (simplicialCategoryJoinInr L R) i hi
  let jC := pullbackBlockMap (simplicialCategoryJoinInr L R) j hj
  have H' : IsPushout (coherentRealization.map (coneBaseInclusion A)) (ordinalBase q)
      (eB.hom ≫ jB) (eC.hom ≫ jC) := by
    apply H.of_iso' eA eB eC (Iso.refl _)
    · apply cancel_fullSimplicialInclusion
      rw [Category.assoc, pullbackBlockMap_comp_inclusion, ← Category.assoc, eA_spec,
        Category.assoc, eB_spec, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      exact congrArg coherentRealization.map
        (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality l (𝟙 (Δ[0] : SSet.{u}))).symm
    · apply cancel_fullSimplicialInclusion
      rw [Category.assoc, pullbackBlockMap_comp_inclusion, ← Category.assoc, eA_spec,
        Category.assoc, eC_spec]
      change coherentRealization.map l ≫ coherentRealization.map p ≫ coherentRealizationOrdinalAugmentation n =
        (coherentRealization.map q ≫ coherentRealizationOrdinalAugmentation (n - r.val)) ≫ d
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h.w, CategoryTheory.Functor.map_comp,
        Category.assoc]
      unfold ordinalFinalFace
      rw [coherentRealizationOrdinalAugmentation_naturality, Category.assoc]
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
  let F := H'.isoPushout.inv
  have e₁ : pushout.inl (coherentRealization.map (coneBaseInclusion A)) (ordinalBase q) ≫ F = eB.hom ≫ jB :=
    H'.inl_isoPushout_inv
  have e₂ : pushout.inr (coherentRealization.map (coneBaseInclusion A)) (ordinalBase q) ≫ F = eC.hom ≫ jC :=
    H'.inr_isoPushout_inv
  refine ⟨F, inferInstance, ?_⟩
  apply pushout.hom_ext
  · rw [← Category.assoc, e₁, Category.assoc, pullbackBlockMap_comp_inclusion, ← Category.assoc]
    change (eB.hom ≫ rightBlockInclusion b) ≫ i = _
    rw [eB_spec]
    exact (ordinalStraighteningInclusion_inl l (ordinalFinalFaceOperator r) h.w).symm
  · rw [← Category.assoc, e₂, Category.assoc, pullbackBlockMap_comp_inclusion, ← Category.assoc]
    change (eC.hom ≫ rightBlockInclusion c) ≫ j = _
    rw [eC_spec]
    exact (ordinalStraighteningInclusion_inr l (ordinalFinalFaceOperator r) h.w).symm


open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)

private theorem enrichedIso_full {A B : SmallSimplicialCategory.{u}} (e : A ≅ B) (x y : A) :
    IsIso (e.hom.map x y) := by
  have hx : e.inv.obj (e.hom.obj x) = x :=
    congrArg (fun F : A ⟶ A ↦ F.obj x) e.hom_inv_id
  have hy : e.inv.obj (e.hom.obj y) = y :=
    congrArg (fun F : A ⟶ A ↦ F.obj y) e.hom_inv_id
  have h₁ := homMap_comp e.hom_inv_id (a := x) (b := y) rfl rfl hx hy rfl rfl
  have h₂ := homMap_comp e.inv_hom_id (a := e.hom.obj x) (b := e.hom.obj y) hx hy rfl rfl rfl rfl
  refine ⟨homMap e.inv hx hy, ?_, ?_⟩
  · change (e.hom.map x y ≫ 𝟙 _) ≫ homMap e.inv hx hy = (𝟙 _ ≫ 𝟙 _) at h₁
    simpa only [Category.comp_id] using h₁
  · change homMap e.inv hx hy ≫ (e.hom.map x y ≫ 𝟙 _) = (𝟙 _ ≫ 𝟙 _) at h₂
    simpa only [Category.comp_id] using h₂

/-- Inclusion of the actual final-face pullback induces the indicated map on the marked Hom. -/
def ordinalStraighteningCutMap {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :
    ordinalStraightening (ordinalUpperProjection p r) 0 ⟶ ordinalStraightening p r :=
  homMap (ordinalStraighteningCutInclusion p r) (ordinalStraighteningCutInclusion_vertex p r)
    (ordinalStraighteningInclusion_apex _ _ _)

/-- Restricting to the actual final face preserves the straightening Hom at its first label. -/
theorem isIso_ordinalStraighteningCutMap {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :
    IsIso (ordinalStraighteningCutMap p r) := by
  obtain ⟨F, hF, hEq⟩ := existsOrdinalCutFactor p r
  let x := ordinalStraighteningVertex (ordinalUpperProjection p r) 0
  let y := ordinalStraighteningApex (ordinalUpperProjection p r)
  have hIso : IsIso (F.map x y) := enrichedIso_full (asIso F) x y
  have hComp : IsIso ((F ≫ rightBlockInclusion (ordinalRelativeCutBase p r)).map x y) := by
    change IsIso (F.map x y ≫ 𝟙 _)
    rwa [Category.comp_id]
  rw [hEq] at hComp
  unfold ordinalStraighteningCutMap homMap
  infer_instance


open LeanFormalizations.Quasicategories (rightMappingCone rightMappingConeSource rightMappingConeTarget)
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map)

private abbrev realizedPoint : coherentRealization.obj (Δ[0] : SSet.{u}) :=
  coherentRealizationObjectsIso.inv.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)

private theorem realizedPoint_unique (x : coherentRealization.obj (Δ[0] : SSet.{u})) : x = realizedPoint := by
  apply (Iso.toEquiv (coherentRealizationObjectsIso.app (Δ[0] : SSet.{u}))).injective
  exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

private theorem realizedPointHom_unique (x y : coherentRealization.obj (Δ[0] : SSet.{u}))
    (d : SimplexCategoryᵒᵖ) : Subsingleton ((x ⟶[SSet.{u}] y).obj d) :=
  ⟨fun f g ↦ SSet.yonedaEquiv.symm.injective
    (homsSubterminal_point x y (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm g))⟩

private theorem realizedPointMap_ext {A : SmallSimplicialCategory.{u}}
    (f g : A ⟶ coherentRealization.obj (Δ[0] : SSet.{u})) : f = g := by
  refine EnrichedFunctor.ext _ (fun x ↦ (realizedPoint_unique (f.obj x)).trans (realizedPoint_unique (g.obj x)).symm)
    fun x y ↦ ?_
  exact homsSubterminal_point (g.obj x) (g.obj y) _ _

private abbrev ordinalPointFunctor (n : ℕ) : discreteOrdinal (ULift.{u} (Fin (n + 1))) ⟶
    coherentRealization.obj (Δ[0] : SSet.{u}) :=
  LeanFormalizations.Quasicategories.EnrichedOver.constant SSet.{u}
    (discreteOrdinal (ULift.{u} (Fin (n + 1))) : Type u)
    (C := ForgetEnrichment SSet.{u} (coherentRealization.obj (Δ[0] : SSet.{u}))) realizedPoint

private theorem ordinalPointFunctor_base {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    ordinalBase p ≫ ordinalPointFunctor n = coherentRealization.map (SSet.stdSimplex.isTerminalObj₀.from X) :=
  realizedPointMap_ext _ _

private def ordinalPointCollapse {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    ordinalStraighteningCategory p ⟶ coherentRealization.obj (rightMappingCone X) := by
  refine pushout.desc (coherentRealization.map (pushout.inl (coneBaseInclusion X) (SSet.stdSimplex.isTerminalObj₀.from X)))
    (ordinalPointFunctor n ≫ coherentRealization.map (rightMappingConeSource X)) ?_
  rw [← Category.assoc, ordinalPointFunctor_base, ← coherentRealization.map_comp, ← coherentRealization.map_comp,
    pushout.condition]

private theorem ordinalPointCollapse_inl {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    pushout.inl (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p) ≫ ordinalPointCollapse p =
      coherentRealization.map (pushout.inl (coneBaseInclusion X) (SSet.stdSimplex.isTerminalObj₀.from X)) :=
  pushout.inl_desc _ _ _

private theorem ordinalPointCollapse_inr {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    pushout.inr (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p) ≫ ordinalPointCollapse p =
      ordinalPointFunctor n ≫ coherentRealization.map (rightMappingConeSource X) :=
  pushout.inr_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem realizedPoint_map {X : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ X) :
    (coherentRealization.map g).obj realizedPoint =
      vertex coherentRealization coherentRealizationObjectsIso (SSet.yonedaEquiv g) := by
  have h : (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = SSet.stdSimplex.obj₀Equiv.symm 0 :=
    SSet.stdSimplex.obj₀Equiv.injective (@Subsingleton.elim (Fin 1) inferInstance _ _)
  calc
    _ = (coherentRealization.map g).obj
        (vertex coherentRealization coherentRealizationObjectsIso (SSet.yonedaEquiv (𝟙 _))) :=
      congrArg (fun x ↦ (coherentRealization.map g).obj (vertex coherentRealization coherentRealizationObjectsIso x)) h.symm
    _ = _ := by rw [vertex_map, ← SSet.yonedaEquiv_comp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalPointCollapse_vertex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :
    (ordinalPointCollapse p).obj (ordinalStraighteningVertex p r) =
      vertex coherentRealization coherentRealizationObjectsIso (pointBaseSource X) := by
  change (pushout.inr (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p) ≫
    ordinalPointCollapse p).obj (ULift.up r) = _
  rw [ordinalPointCollapse_inr]
  exact realizedPoint_map (rightMappingConeSource X)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalPointCollapse_apex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    (ordinalPointCollapse p).obj (ordinalStraighteningApex p) =
      vertex coherentRealization coherentRealizationObjectsIso (pointBaseTarget X) := by
  let g := LeanFormalizations.Quasicategories.simplicialJoinInr X (Δ[0] : SSet.{u})
  change (coherentRealization.map g ≫ pushout.inl (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p) ≫
    ordinalPointCollapse p).obj realizedPoint = _
  rw [ordinalPointCollapse_inl, ← coherentRealization.map_comp]
  exact realizedPoint_map (rightMappingConeTarget X)

private abbrev degreeEvaluation (d : SimplexCategoryᵒᵖ) :=
  degreewiseCategories.{u} ⋙ (evaluation SimplexCategoryᵒᵖ Cat.{u, u}).obj d

private theorem degreeJoinInl_injective (X : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((degreeEvaluation d).map (coherentRealization.map (coneBaseInclusion X))).toFunctor.obj := by
  intro x y h
  exact Sum.inl.inj ((coherentRealizationJoinObjectEquiv X Δ[0]).injective h)

private theorem degreeJoinInl_full (X : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    ((degreeEvaluation d).map (coherentRealization.map (coneBaseInclusion X))).toFunctor.Full where
  map_surjective {x y} := by
    have h := (coherentRealizationJoinFull X (Δ[0] : SSet.{u})).1 x y
    rw [NatTrans.isIso_iff_isIso_app] at h
    exact ((isIso_iff_bijective _).mp (h d)).2

private theorem degreeJoinInl_closed (X : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    {x y : degreeCat (coherentRealization.obj (nerveJoin X Δ[0])) d} (f : x ⟶ y)
    (hy : y ∈ Set.range ((degreeEvaluation d).map (coherentRealization.map (coneBaseInclusion X))).toFunctor.obj) :
    x ∈ Set.range ((degreeEvaluation d).map (coherentRealization.map (coneBaseInclusion X))).toFunctor.obj := by
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨x | x, rfl⟩ := (coherentRealizationJoinObjectEquiv X (Δ[0] : SSet.{u})).surjective x
  · exact ⟨x, rfl⟩
  · let empty : SSet.{u} := (⊥ : (𝟙_ SSet.{u}).Subcomplex)
    exact ((coherentRealizationJoinBackward X (Δ[0] : SSet.{u}) x y).to empty |>.app d f).property.elim

private theorem degreeJoinApex_not_old (X : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    (coherentRealization.map (LeanFormalizations.Quasicategories.simplicialJoinInr X (Δ[0] : SSet.{u}))).obj
      realizedPoint ∉ Set.range ((degreeEvaluation d).map (coherentRealization.map (coneBaseInclusion X))).toFunctor.obj := by
  rintro ⟨x, hx⟩
  have he : Sum.inl x = Sum.inr realizedPoint := (coherentRealizationJoinObjectEquiv X Δ[0]).injective hx
  cases he

private def degreeOrdinalZero_initial (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    IsInitial (show degreeCat (discreteOrdinal (ULift.{u} (Fin (n + 1)))) d from ULift.up 0) := by
  refine IsInitial.ofUniqueHom (fun j ↦ @homOfLE (ULift.{u} (Fin (n + 1))) _ _ _ (Fin.zero_le j.down)) ?_
  intro j f
  exact (discreteOrdinalHomSubsingleton (ULift.up 0) j d).elim _ _

private theorem degreeFromPoint_constant (d : SimplexCategoryᵒᵖ) {C : Cat.{u, u}}
    (F : degreeCat (coherentRealization.obj (Δ[0] : SSet.{u})) d ⥤ C) :
    F = (CategoryTheory.Functor.const _).obj (F.obj realizedPoint) := by
  refine CategoryTheory.Functor.ext (fun x ↦ congrArg F.obj (realizedPoint_unique x)) ?_
  intro x y f
  obtain rfl := realizedPoint_unique x
  obtain rfl := realizedPoint_unique y
  have e : f = 𝟙 (show degreeCat (coherentRealization.obj (Δ[0] : SSet.{u})) d from realizedPoint) :=
    (realizedPointHom_unique realizedPoint realizedPoint d).elim _ _
  rw [e, F.map_id]
  simp only [CategoryTheory.Functor.const_obj_map, eqToHom_refl, Category.id_comp, Category.comp_id]


set_option backward.isDefEq.respectTransparency false in
private theorem ordinalPointCollapse_degree_bijective {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (((ordinalPointCollapse p).map (ordinalStraighteningVertex p 0) (ordinalStraighteningApex p)).app d) := by
  let D := degreeEvaluation.{u} d
  let f := coherentRealization.map (coneBaseInclusion X)
  let g := ordinalBase p
  let i := pushout.inl f g
  let j := pushout.inr f g
  let t := SSet.stdSimplex.isTerminalObj₀.from X
  let b₀ := coherentRealization.map (pushout.inl (coneBaseInclusion X) t)
  let t₀ := coherentRealization.map (rightMappingConeSource X)
  let k := ordinalPointFunctor n
  have hP := (IsPushout.of_hasPushout f g).map D
  have hQ : IsPushout (D.map f) (D.map g ≫ D.map k) (D.map b₀) (D.map t₀) := by
    rw [← D.map_comp, ordinalPointFunctor_base]
    exact (IsPushout.of_hasPushout (coneBaseInclusion X) t).map (coherentRealization ⋙ D)
  have hB : D.map i ≫ D.map (ordinalPointCollapse p) = D.map b₀ := by
    rw [← D.map_comp]
    exact congrArg D.map (ordinalPointCollapse_inl p)
  have hE : D.map j ≫ D.map (ordinalPointCollapse p) = D.map k ≫ D.map t₀ := by
    rw [← D.map_comp, ← D.map_comp]
    exact congrArg D.map (ordinalPointCollapse_inr p)
  exact OrdinalConeCollapse.initialCollapseBijective hP hQ hB hE realizedPoint
    (degreeFromPoint_constant d (D.map t₀).toFunctor) (degreeJoinInl_injective X d) (degreeJoinInl_full X d)
    (degreeJoinInl_closed X d) (degreeOrdinalZero_initial n d) _ (degreeJoinApex_not_old X d)

private def ordinalPointCollapseValue {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    ordinalStraightening p 0 ⟶ pointBaseStraightening X :=
  homMap (ordinalPointCollapse p) (ordinalPointCollapse_vertex p 0) (ordinalPointCollapse_apex p)

private theorem isIso_ordinalPointCollapseValue {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    IsIso (ordinalPointCollapseValue p) := by
  have h : IsIso ((ordinalPointCollapse p).map (ordinalStraighteningVertex p 0) (ordinalStraighteningApex p)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    exact (isIso_iff_bijective _).mpr (ordinalPointCollapse_degree_bijective p d)
  unfold ordinalPointCollapseValue homMap
  infer_instance

/-- For an arbitrary simplicial set over `Δ[n]`, the actual straightening value
at `r` is the Q-realization of its literal pullback to the final face beginning
at `r`. The opposite ordinal indexes the same value by `n-r`. -/
def ordinalStraighteningEvaluationIso {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :
    rightMappingRealization.obj (pullback p (ordinalFinalFace r)) ≅ ordinalStraightening p r := by
  let := isIso_ordinalPointCollapseValue (ordinalUpperProjection p r)
  let := isIso_ordinalStraighteningCutMap p r
  exact pointBaseStraighteningIso _ ≪≫ (asIso (ordinalPointCollapseValue (ordinalUpperProjection p r))).symm ≪≫
    asIso (ordinalStraighteningCutMap p r)


set_option backward.isDefEq.respectTransparency false in
private theorem ordinalStraighteningInclusion_vertex {n m : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]}
    (f : Y ⟶ X) (g : ⦋m⦌ ⟶ ⦋n⦌) (h : f ≫ p = q ≫ SSet.stdSimplex.map g) (r : Fin (m + 1)) :
    (ordinalStraighteningInclusion f g h).obj (ordinalStraighteningVertex q r) =
      ordinalStraighteningVertex p (g.toOrderHom r) := by
  change (pushout.inr (coherentRealization.map (coneBaseInclusion Y)) (ordinalBase q) ≫
    ordinalStraighteningInclusion f g h).obj (ULift.up r) = _
  rw [ordinalStraighteningInclusion_inr]
  exact congrArg (pushout.inr (coherentRealization.map (coneBaseInclusion X)) (ordinalBase p)).obj
    (discreteOrdinalMap_obj g (ULift.up r))

private def ordinalStraighteningMarkedMap {n m : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]}
    (f : Y ⟶ X) (g : ⦋m⦌ ⟶ ⦋n⦌) (h : f ≫ p = q ≫ SSet.stdSimplex.map g) (r : Fin (m + 1)) :
    ordinalStraightening q r ⟶ ordinalStraightening p (g.toOrderHom r) :=
  homMap (ordinalStraighteningInclusion f g h) (ordinalStraighteningInclusion_vertex f g h r)
    (ordinalStraighteningInclusion_apex f g h)

private theorem discreteOrdinalMap_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    discreteOrdinalMap.{u} (f ≫ g) = discreteOrdinalMap f ≫ discreteOrdinalMap g := by
  apply discreteOrdinal_hom_ext (J := ULift.{u} (Fin (c.len + 1)))
  intro x
  change (discreteOrdinalMap (f ≫ g)).obj x = (discreteOrdinalMap g).obj ((discreteOrdinalMap f).obj x)
  rw [discreteOrdinalMap_obj, discreteOrdinalMap_obj, discreteOrdinalMap_obj]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalStraighteningInclusion_comp {n m k : ℕ} {X Y Z : SSet.{u}}
    {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]} {s : Z ⟶ Δ[k]}
    (f : Z ⟶ Y) (g : Y ⟶ X) (a : ⦋k⦌ ⟶ ⦋m⦌) (b : ⦋m⦌ ⟶ ⦋n⦌)
    (ha : f ≫ q = s ≫ SSet.stdSimplex.map a) (hb : g ≫ p = q ≫ SSet.stdSimplex.map b)
    (hc : (f ≫ g) ≫ p = s ≫ SSet.stdSimplex.map (a ≫ b)) :
    ordinalStraighteningInclusion f a ha ≫ ordinalStraighteningInclusion g b hb =
      ordinalStraighteningInclusion (f ≫ g) (a ≫ b) hc := by
  apply pushout.hom_ext
  · rw [← Category.assoc, ordinalStraighteningInclusion_inl, Category.assoc, ordinalStraighteningInclusion_inl,
      ordinalStraighteningInclusion_inl, ← Category.assoc, ← coherentRealization.map_comp, simplicialJoinMapLeft_comp]
  · rw [← Category.assoc, ordinalStraighteningInclusion_inr, Category.assoc, ordinalStraighteningInclusion_inr,
      ordinalStraighteningInclusion_inr, discreteOrdinalMap_comp, Category.assoc]

private theorem ordinalStraighteningMarkedMap_comp {n m k : ℕ} {X Y Z : SSet.{u}}
    {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]} {s : Z ⟶ Δ[k]}
    (f : Z ⟶ Y) (g : Y ⟶ X) (a : ⦋k⦌ ⟶ ⦋m⦌) (b : ⦋m⦌ ⟶ ⦋n⦌)
    (ha : f ≫ q = s ≫ SSet.stdSimplex.map a) (hb : g ≫ p = q ≫ SSet.stdSimplex.map b)
    (hc : (f ≫ g) ≫ p = s ≫ SSet.stdSimplex.map (a ≫ b)) (r : Fin (k + 1)) :
    ordinalStraighteningMarkedMap f a ha r ≫ ordinalStraighteningMarkedMap g b hb (a.toOrderHom r) =
      ordinalStraighteningMarkedMap (f ≫ g) (a ≫ b) hc r :=
  homMap_comp (ordinalStraighteningInclusion_comp f g a b ha hb hc) _ _ _ _ _ _

open LeanFormalizations.Quasicategories (rightMappingConeMap rightMappingCone_inl_map rightMappingConeSource_map)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalPointCollapse_naturality {n m : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]}
    (f : Y ⟶ X) (g : ⦋m⦌ ⟶ ⦋n⦌) (h : f ≫ p = q ≫ SSet.stdSimplex.map g) :
    ordinalStraighteningInclusion f g h ≫ ordinalPointCollapse p =
      ordinalPointCollapse q ≫ coherentRealization.map (rightMappingConeMap f) := by
  apply pushout.hom_ext
  · rw [← Category.assoc, ordinalStraighteningInclusion_inl, Category.assoc, ordinalPointCollapse_inl,
      ← Category.assoc, ordinalPointCollapse_inl, ← coherentRealization.map_comp, ← coherentRealization.map_comp,
      rightMappingCone_inl_map]
  · rw [← Category.assoc, ordinalStraighteningInclusion_inr, Category.assoc, ordinalPointCollapse_inr,
      ← Category.assoc (pushout.inr (coherentRealization.map (coneBaseInclusion Y)) (ordinalBase q)),
      ordinalPointCollapse_inr, Category.assoc, ← coherentRealization.map_comp,
      rightMappingConeSource_map, ← Category.assoc]
    exact congrArg (fun F ↦ F ≫ coherentRealization.map (rightMappingConeSource X)) (realizedPointMap_ext _ _)


private def ordinalInitialMap {n m : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]}
    (f : Y ⟶ X) (g : ⦋m⦌ ⟶ ⦋n⦌) (h : f ≫ p = q ≫ SSet.stdSimplex.map g) (h₀ : g.toOrderHom 0 = 0) :
    ordinalStraightening q 0 ⟶ ordinalStraightening p 0 :=
  homMap (ordinalStraighteningInclusion f g h)
    ((ordinalStraighteningInclusion_vertex f g h 0).trans (congrArg (ordinalStraighteningVertex p) h₀))
    (ordinalStraighteningInclusion_apex f g h)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalPointCollapseValue_naturality {n m : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]}
    (f : Y ⟶ X) (g : ⦋m⦌ ⟶ ⦋n⦌) (h : f ≫ p = q ≫ SSet.stdSimplex.map g) (h₀ : g.toOrderHom 0 = 0) :
    ordinalInitialMap f g h h₀ ≫ ordinalPointCollapseValue p =
      ordinalPointCollapseValue q ≫ pointBaseStraighteningMap f := by
  let R := coherentRealization.{u}
  let v := coherentRealizationObjectsIso.{u}
  have hx : (R.map (rightMappingConeMap f)).obj (vertex R v (pointBaseSource Y)) = vertex R v (pointBaseSource X) :=
    (vertex_map R v _ _).trans (congrArg (vertex R v) (pointBaseConeMap_source f))
  have hy : (R.map (rightMappingConeMap f)).obj (vertex R v (pointBaseTarget Y)) = vertex R v (pointBaseTarget X) :=
    (vertex_map R v _ _).trans (congrArg (vertex R v) (pointBaseConeMap_target f))
  let K := ordinalPointCollapse q ≫ R.map (rightMappingConeMap f)
  have hx' : K.obj (ordinalStraighteningVertex q 0) = vertex R v (pointBaseSource X) :=
    (congrArg (R.map (rightMappingConeMap f)).obj (ordinalPointCollapse_vertex q 0)).trans hx
  have hy' : K.obj (ordinalStraighteningApex q) = vertex R v (pointBaseTarget X) :=
    (congrArg (R.map (rightMappingConeMap f)).obj (ordinalPointCollapse_apex q)).trans hy
  unfold ordinalInitialMap ordinalPointCollapseValue pointBaseStraighteningMap
    LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
  exact (homMap_comp (ordinalPointCollapse_naturality f g h) _ _ _ _ hx' hy').trans
    (homMap_comp rfl _ _ hx hy hx' hy').symm

private def ordinalInitialComparison {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) :
    rightMappingRealization.obj X ≅ ordinalStraightening p 0 := by
  let := isIso_ordinalPointCollapseValue p
  exact pointBaseStraighteningIso X ≪≫ (asIso (ordinalPointCollapseValue p)).symm

private theorem ordinalInitialComparison_naturality {n m : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[m]}
    (f : Y ⟶ X) (g : ⦋m⦌ ⟶ ⦋n⦌) (h : f ≫ p = q ≫ SSet.stdSimplex.map g) (h₀ : g.toOrderHom 0 = 0) :
    rightMappingRealization.map f ≫ (ordinalInitialComparison p).hom =
      (ordinalInitialComparison q).hom ≫ ordinalInitialMap f g h h₀ := by
  let := isIso_ordinalPointCollapseValue p
  let := isIso_ordinalPointCollapseValue q
  apply (cancel_mono (ordinalPointCollapseValue p)).mp
  change (rightMappingRealization.map f ≫ pointBaseStraighteningComparison X ≫ inv (ordinalPointCollapseValue p)) ≫
      ordinalPointCollapseValue p =
    ((pointBaseStraighteningComparison Y ≫ inv (ordinalPointCollapseValue q)) ≫ ordinalInitialMap f g h h₀) ≫
      ordinalPointCollapseValue p
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [ordinalPointCollapseValue_naturality, IsIso.inv_hom_id_assoc, pointBaseStraighteningComparison_naturality]

/-- The map on the literal final-face pullbacks induced by a map over the ordinal. -/
def ordinalFinalFaceTotalMap {n : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[n]}
    (f : X ⟶ Y) (h : f ≫ q = p) (r : Fin (n + 1)) :
    pullback p (ordinalFinalFace r) ⟶ pullback q (ordinalFinalFace r) :=
  pullback.lift (pullback.fst p (ordinalFinalFace r) ≫ f) (ordinalUpperProjection p r)
    (by rw [Category.assoc, h, pullback.condition])

private theorem ordinalFinalFaceTotalMap_over {n : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[n]}
    (f : X ⟶ Y) (h : f ≫ q = p) (r : Fin (n + 1)) :
    ordinalFinalFaceTotalMap f h r ≫ ordinalUpperProjection q r =
      ordinalUpperProjection p r ≫ SSet.stdSimplex.map (𝟙 ⦋n - r.val⦌) := by
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact pullback.lift_snd _ _ _

private theorem ordinalOverMap_equation {n : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[n]}
    (f : X ⟶ Y) (h : f ≫ q = p) : f ≫ q = p ≫ SSet.stdSimplex.map (𝟙 ⦋n⦌) := by
  rwa [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The map on the actual straightening Hom induced by a map over the fixed ordinal. -/
def ordinalStraighteningValueMap {n : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[n]}
    (f : X ⟶ Y) (h : f ≫ q = p) (r : Fin (n + 1)) : ordinalStraightening p r ⟶ ordinalStraightening q r :=
  ordinalStraighteningMarkedMap f (𝟙 ⦋n⦌) (ordinalOverMap_equation f h) r

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalStraighteningCutMap_naturality {n : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[n]}
    (f : X ⟶ Y) (h : f ≫ q = p) (r : Fin (n + 1)) :
    ordinalInitialMap (ordinalFinalFaceTotalMap f h r) (𝟙 ⦋n - r.val⦌) (ordinalFinalFaceTotalMap_over f h r) rfl ≫
      ordinalStraighteningCutMap q r = ordinalStraighteningCutMap p r ≫ ordinalStraighteningValueMap f h r := by
  let z := ordinalUpperProjection p r
  let j := ordinalFinalFaceOperator r
  let g := ordinalFinalFaceTotalMap f h r
  let l := pullback.fst p (ordinalFinalFace r)
  let m := pullback.fst q (ordinalFinalFace r)
  have hl : g ≫ m = l ≫ f := pullback.lift_fst _ _ _
  let a := ordinalStraighteningInclusion g (𝟙 ⦋n - r.val⦌) (ordinalFinalFaceTotalMap_over f h r)
  let b := ordinalStraighteningInclusion f (𝟙 ⦋n⦌) (ordinalOverMap_equation f h)
  let K := ordinalStraighteningCutInclusion p r ≫ b
  have hk : a ≫ ordinalStraighteningCutInclusion q r = K := by
    have hs : (l ≫ f) ≫ q = z ≫ SSet.stdSimplex.map j := by
      rw [Category.assoc, h]
      exact pullback.condition
    have hs₁ : (g ≫ m) ≫ q = z ≫ SSet.stdSimplex.map (𝟙 ⦋n - r.val⦌ ≫ j) := by rw [hl, Category.id_comp]; exact hs
    have hs₂ : (l ≫ f) ≫ q = z ≫ SSet.stdSimplex.map (j ≫ 𝟙 ⦋n⦌) := by rw [Category.comp_id]; exact hs
    rw [show a ≫ ordinalStraighteningCutInclusion q r = _ from
      ordinalStraighteningInclusion_comp g m _ j (ordinalFinalFaceTotalMap_over f h r) pullback.condition hs₁]
    refine Eq.trans ?_ (ordinalStraighteningInclusion_comp l f j _ pullback.condition (ordinalOverMap_equation f h) hs₂).symm
    congr 1
  have hx : K.obj (ordinalStraighteningVertex z 0) = ordinalStraighteningVertex q r :=
    (congrArg b.obj (ordinalStraighteningCutInclusion_vertex p r)).trans
      (ordinalStraighteningInclusion_vertex f _ (ordinalOverMap_equation f h) r)
  have hy : K.obj (ordinalStraighteningApex z) = ordinalStraighteningApex q :=
    (congrArg b.obj (ordinalStraighteningInclusion_apex _ _ _)).trans (ordinalStraighteningInclusion_apex f _ _)
  unfold ordinalInitialMap ordinalStraighteningCutMap ordinalStraighteningValueMap ordinalStraighteningMarkedMap
  exact (homMap_comp hk _ _ _ _ hx hy).trans (homMap_comp rfl _ _ _ _ hx hy).symm

/-- The ordinal evaluation isomorphism is natural on the actual maps over the base. -/
theorem ordinalStraighteningEvaluationIso_naturality {n : ℕ} {X Y : SSet.{u}} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[n]}
    (f : X ⟶ Y) (h : f ≫ q = p) (r : Fin (n + 1)) :
    rightMappingRealization.map (ordinalFinalFaceTotalMap f h r) ≫ (ordinalStraighteningEvaluationIso q r).hom =
      (ordinalStraighteningEvaluationIso p r).hom ≫ ordinalStraighteningValueMap f h r := by
  let g := ordinalFinalFaceTotalMap f h r
  let z := ordinalUpperProjection p r
  let w := ordinalUpperProjection q r
  change rightMappingRealization.map g ≫ (ordinalInitialComparison w).hom ≫ ordinalStraighteningCutMap q r =
    ((ordinalInitialComparison z).hom ≫ ordinalStraighteningCutMap p r) ≫ ordinalStraighteningValueMap f h r
  rw [← Category.assoc, ordinalInitialComparison_naturality g _ (ordinalFinalFaceTotalMap_over f h r) rfl,
    Category.assoc, Category.assoc, ordinalStraighteningCutMap_naturality]


private theorem stdSimplex_map_vertex {n : ℕ} (r : Fin (n + 1)) :
    SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ r) = SSet.const (SSet.stdSimplex.obj₀Equiv.symm r) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
  rfl

private theorem ordinalFinalFaceOperator_first {n : ℕ} (r : Fin (n + 1)) :
    SimplexCategory.const ⦋0⦌ ⦋n - r.val⦌ 0 ≫ ordinalFinalFaceOperator r =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ r := by
  ext i : 3
  apply Fin.ext
  exact Nat.add_zero _

/-- The first vertex of the specified final face is the original ordinal label `r`. -/
theorem ordinalFinalFace_firstVertex {n : ℕ} (r : Fin (n + 1)) :
    simplexFirstVertex (ordinalFinalFace.{u} r) = SSet.const (SSet.stdSimplex.obj₀Equiv.symm r) := by
  unfold simplexFirstVertex ordinalFinalFace
  rw [← stdSimplex_map_vertex, ← CategoryTheory.Functor.map_comp, ordinalFinalFaceOperator_first, stdSimplex_map_vertex]

private abbrev ordinalFiber {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :=
  pullback p (simplexFirstVertex (ordinalFinalFace r))

private theorem ordinalFiberProjection_comm {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :
    pullback.fst p (simplexFirstVertex (ordinalFinalFace r)) ≫ p =
      pullback.snd p (simplexFirstVertex (ordinalFinalFace r)) ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ r) := by
  refine pullback.condition.trans ?_
  exact congrArg (pullback.snd p (simplexFirstVertex (ordinalFinalFace r)) ≫ ·)
    ((ordinalFinalFace_firstVertex r).trans (stdSimplex_map_vertex r).symm)

/-- The original marked comparison from the actual fiber at `r`, using the map
of relative cones from the point base to the original ordinal base. -/
def ordinalFiberToStraightening {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :
    rightMappingRealization.obj (pullback p (simplexFirstVertex (ordinalFinalFace r))) ⟶ ordinalStraightening p r :=
  (ordinalInitialComparison (pullback.snd p (simplexFirstVertex (ordinalFinalFace r)))).hom ≫
    ordinalStraighteningMarkedMap (pullback.fst p (simplexFirstVertex (ordinalFinalFace r)))
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ r) (ordinalFiberProjection_comm p r) 0

private theorem ordinalFiberInclusion_over {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :
    firstSimplexFiberInclusion p (ordinalFinalFace r) ≫ ordinalUpperProjection p r =
      pullback.snd p (simplexFirstVertex (ordinalFinalFace r)) ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n - r.val⦌ 0) := by
  rw [stdSimplex_map_vertex]
  exact pullback.lift_snd _ _ _

/-- Under the evaluation isomorphism, the original marked map is Q applied to
the actual first-fiber inclusion, as used in the proof on IAS pp. 80 and 83. -/
theorem ordinalFiberToStraightening_eq {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) (r : Fin (n + 1)) :
    rightMappingRealization.map (firstSimplexFiberInclusion p (ordinalFinalFace r)) ≫
      (ordinalStraighteningEvaluationIso p r).hom = ordinalFiberToStraightening p r := by
  let f := firstSimplexFiberInclusion p (ordinalFinalFace r)
  let l := pullback.fst p (ordinalFinalFace r)
  let z := pullback.snd p (simplexFirstVertex (ordinalFinalFace r))
  let O := SimplexCategory.const ⦋0⦌ ⦋n - r.val⦌ 0
  let J := ordinalFinalFaceOperator r
  have h₁ : f ≫ l = pullback.fst p (simplexFirstVertex (ordinalFinalFace r)) := pullback.lift_fst _ _ _
  have h₂ : (f ≫ l) ≫ p = z ≫ SSet.stdSimplex.map (O ≫ J) := by
    rw [h₁, ordinalFinalFaceOperator_first]
    exact ordinalFiberProjection_comm p r
  change rightMappingRealization.map f ≫ (ordinalInitialComparison (ordinalUpperProjection p r)).hom ≫
    ordinalStraighteningCutMap p r = _
  rw [← Category.assoc, ordinalInitialComparison_naturality f O (ordinalFiberInclusion_over p r) rfl,
    Category.assoc]
  unfold ordinalFiberToStraightening
  congr 1
  have hcomp := ordinalStraighteningMarkedMap_comp f l O J (ordinalFiberInclusion_over p r)
    (pullback.condition (f := p) (g := ordinalFinalFace r)) h₂ 0
  change ordinalInitialMap f O (ordinalFiberInclusion_over p r) rfl ≫ ordinalStraighteningCutMap p r = _
  have ho : O ≫ J = SimplexCategory.const ⦋0⦌ ⦋n⦌ r := ordinalFinalFaceOperator_first r
  calc
    _ = ordinalStraighteningMarkedMap (f ≫ l) (O ≫ J) h₂ 0 := hcomp
    _ = _ := by
      congr 1

/-- For a right fibration over an ordinal, the original marked first-fiber
comparison is a geometric weak equivalence. -/
theorem ordinalFiberToStraightening_geometricWeakEquivalence {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (hp : LeanFormalizations.Quasicategories.rightFibrations p) (r : Fin (n + 1)) :
    simplicialGeometricWeakEquivalences (ordinalFiberToStraightening p r) := by
  rw [← ordinalFiberToStraightening_eq]
  have hf : IsWeakHomotopyEquivalence
      (toTop.map (rightMappingRealization.map (firstSimplexFiberInclusion p (ordinalFinalFace r)))).hom :=
    rightMappingRealization_map_firstSimplexFiberInclusion_geometricWeakEquivalence p hp (ordinalFinalFace r)
  have hIso := isWeakHomotopyEquivalence_of_isIso (toTop.map (ordinalStraighteningEvaluationIso p r).hom)
  simpa only [simplicialGeometricWeakEquivalences, CategoryTheory.Functor.map_comp, TopCat.hom_comp]
    using hIso.comp hf

end

end HigherToposTheory
