/-
The join comparison for left cones and its cobase-change square adapt the
right-cone argument in LeanFormalizations/Quasicategories/StraighteningInnerAnodyne.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import HigherToposTheory.Chapter2.RelativeCones
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter2.SimplicialJoinPushouts
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# The covariant classes over a simplicial set

[HTT Definition 2.1.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=86)
(April 9, 2017, printed pp. 68–69) introduces three classes of maps in the
category of simplicial sets over `S`. Here they are morphism properties of
`Over S`.

* `covariantCofibrations S`: the underlying simplicial map is a monomorphism.
* `covariantHEquivalences S`: the induced map of left cones
  `C◁(X ⟶ S) ⟶ C◁(Y ⟶ S)` is a categorical equivalence in the sense of HTT
  Definition 1.1.5.14 (`SimplicialMap.IsCategoricalEquivalence`), as printed.
* `covariantHFibrations S`: the right lifting property against the maps that
  lie in both previous classes, as printed.

The classes `covariantEquivalences S` and `covariantFibrations S` are the
variants that test the map of left cones with the shared
`SSet.categoricalEquivalences` instead. That test restricts along the map into
every quasicategory of the same universe and compares isomorphism classes in
the homotopy categories. Every map in that test is a categorical equivalence in
the sense of Definition 1.1.5.14
(`SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences`, in the
later module `HigherToposTheory.Chapter4.RightMappingComparisonConsequences`).
The converse is proved in `HigherToposTheory.Chapter4.CategoricalEquivalenceConverse`
as part of `SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences`.
So the variants agree with the printed classes
(`covariantHEquivalences_eq_covariantEquivalences` and
`covariantHFibrations_eq_covariantFibrations`, in the later module
`HigherToposTheory.Chapter2.CovariantPerfectness`).

[HTT Lemma 2.1.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=87)
(printed p. 69) says that left anodyne maps over `S` are covariant
equivalences. The source reduces to left horns and identifies the map of left
cones with a pushout of an inner horn. We use the saturated form of this
observation instead, HTT Lemma 2.1.2.3 for the empty inclusion `∅ ⟶ Δ[0]`.
For a left anodyne `i : X ⟶ Y` it makes the comparison `X◁ ⊔_X Y ⟶ Y◁`
inner anodyne. The map of left cones over `S` is a cobase change of that
comparison, so it is itself inner anodyne. Inner anodyne maps are categorical
equivalences in both senses: for Definition 1.1.5.14 this is HTT Lemma 2.2.5.2
(`SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions`).

[HTT Proposition 2.1.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=88)
(printed pp. 70–71) is phrased in terms of the covariant model structure. We state it for the
classes that the model structure of HTT Proposition 2.1.4.7 has as its trivial cofibrations,
fibrations and fibrant objects. That model structure is constructed later
(`exists_covariantModelCategory`) and is not used here.

* Left anodyne maps are monomorphisms, so with Lemma 2.1.4.6 they lie in both (C) and (W)
  (`covariantCofibrations_inf_covariantHEquivalences_of_isLeftAnodyne`).
* A covariant fibration `p` is a left fibration on underlying simplicial sets
  (`isLeftFibration_of_covariantHFibrations`). A lifting problem for a left horn against
  `p.left` has a simplex `σ` of `Y.left` as the bottom map of its square. Placing the horn
  inclusion over `S` through `σ` followed by `Y.hom` gives a left anodyne map over `S`, and its
  lift in `Over S` solves the original problem.
* If the map from `X` to the terminal object `Over.mk (𝟙 S)` is a covariant fibration, then the
  structure map of `X` is a left fibration (`isLeftFibration_hom_of_covariantHFibrations`).
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y S : SSet.{u}}

section LeftAnodyne

/-- The cone of the source glued to the larger simplicial set along `i`. -/
private abbrev leftConeJoinPushout (i : X ⟶ Y) : SSet.{u} :=
  pushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) i

/-- The comparison `X◁ ⊔_X Y ⟶ Y◁`. -/
private def leftConeJoinComparison (i : X ⟶ Y) :
    leftConeJoinPushout i ⟶ simplicialJoin (Δ[0] : SSet.{u}) Y :=
  pushout.desc (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i))
    (simplicialJoinInr (Δ[0] : SSet.{u}) Y) (simplicialJoinInr_naturality (𝟙 _) i)

private theorem isPushout_leftConeJoinPushout (i : X ⟶ Y) :
    IsPushout
      (simplicialJoinBifunctor.map (initial.to (Δ[0] : SSet.{u}) ×ₘ 𝟙 X))
      (simplicialJoinBifunctor.map (𝟙 (⊥_ SSet.{u}) ×ₘ i))
      (pushout.inl (simplicialJoinInr (Δ[0] : SSet.{u}) X) i)
      ((simplicialJoinLeftUnitIso (initialIsInitial : IsInitial (⊥_ SSet.{u})) Y).inv ≫
        pushout.inr (simplicialJoinInr (Δ[0] : SSet.{u}) X) i) := by
  let E := ⊥_ SSet.{u}
  let k : E ⟶ Δ[0] := initial.to _
  let eX := simplicialJoinLeftUnitIso (initialIsInitial : IsInitial E) X
  let eY := simplicialJoinLeftUnitIso (initialIsInitial : IsInitial E) Y
  let t := pushout.inr (simplicialJoinInr (Δ[0] : SSet.{u}) X) i
  exact (IsPushout.of_hasPushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) i).of_iso
    eX (Iso.refl _) eY (Iso.refl _)
    ((Category.comp_id _).trans
      ((simplicialJoinInr_naturality k (𝟙 X)).trans (Category.id_comp _)).symm)
    (simplicialJoinInr_naturality (𝟙 E) i).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (eY.hom_inv_id_assoc t).symm)

private theorem leftConeJoinComparison_inr (i : X ⟶ Y) :
    ((simplicialJoinLeftUnitIso (initialIsInitial : IsInitial (⊥_ SSet.{u})) Y).inv ≫
      pushout.inr (simplicialJoinInr (Δ[0] : SSet.{u}) X) i) ≫ leftConeJoinComparison i =
      simplicialJoinBifunctor.map (initial.to (Δ[0] : SSet.{u}) ×ₘ 𝟙 Y) := by
  let eY := simplicialJoinLeftUnitIso (initialIsInitial : IsInitial (⊥_ SSet.{u})) Y
  have hY : eY.hom ≫ _ = simplicialJoinInr (Δ[0] : SSet.{u}) Y :=
    (simplicialJoinInr_naturality (initial.to (Δ[0] : SSet.{u})) (𝟙 Y)).trans (Category.id_comp _)
  rw [Category.assoc, show pushout.inr _ _ ≫ leftConeJoinComparison i =
    simplicialJoinInr (Δ[0] : SSet.{u}) Y from pushout.inr_desc _ _ _, ← hY, Iso.inv_hom_id_assoc]

/-- The left-cone comparison of a left anodyne map is inner anodyne (HTT 2.1.2.3). -/
private theorem innerAnodyneExtensions_leftConeJoinComparison (i : X ⟶ Y)
    (hi : IsLeftAnodyne i) : SSet.innerAnodyneExtensions (leftConeJoinComparison i) :=
  innerAnodyneExtensions_of_isPushout_join_leftAnodyne (initial.to (Δ[0] : SSet.{u})) i hi
    (isPushout_leftConeJoinPushout i) (pushout.inl_desc _ _ _) (leftConeJoinComparison_inr i)

variable {f : X ⟶ S} {g : Y ⟶ S}

/-- The glued cone maps to the left cone of `f` by sending `Y` into `S`. -/
private def leftConeJoinToRelativeCone (i : X ⟶ Y) (hi : i ≫ g = f) :
    leftConeJoinPushout i ⟶ simplicialRelativeLeftCone f :=
  pushout.desc (simplicialRelativeLeftConeLeg f) (g ≫ simplicialRelativeLeftConeBase f) (by
    rw [pushout.condition, ← hi, Category.assoc])

/-- The map of left cones is a cobase change of the join comparison. -/
private theorem isPushout_simplicialRelativeLeftConeMap (i : X ⟶ Y) (hi : i ≫ g = f) :
    IsPushout (leftConeJoinComparison i) (leftConeJoinToRelativeCone i hi)
      (simplicialRelativeLeftConeLeg g) (simplicialRelativeLeftConeMap i hi) := by
  let s := pushout.inl (simplicialJoinInr (Δ[0] : SSet.{u}) X) i
  let t := pushout.inr (simplicialJoinInr (Δ[0] : SSet.{u}) X) i
  have hs : s ≫ leftConeJoinToRelativeCone i hi = simplicialRelativeLeftConeLeg f :=
    pushout.inl_desc _ _ _
  have ht : t ≫ leftConeJoinToRelativeCone i hi = g ≫ simplicialRelativeLeftConeBase f :=
    pushout.inr_desc _ _ _
  have hc : t ≫ leftConeJoinComparison i = simplicialJoinInr (Δ[0] : SSet.{u}) Y :=
    pushout.inr_desc _ _ _
  have left : IsPushout t g (leftConeJoinToRelativeCone i hi)
      (simplicialRelativeLeftConeBase f) := by
    have outer : IsPushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) (i ≫ g)
        (s ≫ leftConeJoinToRelativeCone i hi) (simplicialRelativeLeftConeBase f) := by
      rw [hi, hs]
      exact IsPushout.of_hasPushout _ _
    exact outer.of_top ht (IsPushout.of_hasPushout _ _)
  have outer : IsPushout (t ≫ leftConeJoinComparison i) g (simplicialRelativeLeftConeLeg g)
      (simplicialRelativeLeftConeBase f ≫ simplicialRelativeLeftConeMap i hi) := by
    rw [hc, simplicialRelativeLeftConeBase_map]
    exact IsPushout.of_hasPushout _ _
  refine outer.of_left ?_ left
  apply pushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc, hs, simplicialRelativeLeftConeLeg_map]
    rw [show s ≫ leftConeJoinComparison i =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ i) from pushout.inl_desc _ _ _]
  · rw [← Category.assoc, ← Category.assoc, hc, ht, Category.assoc,
      simplicialRelativeLeftConeBase_map, pushout.condition]

/-- The map of left cones induced by a left anodyne map over `S` is inner anodyne.
This is the observation in the proof of HTT Lemma 2.1.4.6, for all left anodyne maps. -/
theorem innerAnodyneExtensions_simplicialRelativeLeftConeMap (i : X ⟶ Y) (hi : i ≫ g = f)
    (h : IsLeftAnodyne i) : SSet.innerAnodyneExtensions (simplicialRelativeLeftConeMap i hi) :=
  SSet.innerAnodyneExtensions.of_isPushout (isPushout_simplicialRelativeLeftConeMap i hi).flip
    (innerAnodyneExtensions_leftConeJoinComparison i h)

/-- A monomorphism over the base induces a monomorphism of the relative left cones. -/
theorem mono_simplicialRelativeLeftConeMap (i : X ⟶ Y) (hi : i ≫ g = f) [Mono i] :
    Mono (simplicialRelativeLeftConeMap i hi) := by
  have h : Mono (leftConeJoinComparison i) :=
    mono_of_isPushout_join (initial.to (Δ[0] : SSet.{u})) i (isPushout_leftConeJoinPushout i).flip
      (leftConeJoinComparison_inr i) (pushout.inl_desc _ _ _)
  exact (monomorphisms SSet.{u}).of_isPushout (isPushout_simplicialRelativeLeftConeMap i hi).flip h

end LeftAnodyne

/-- Covariant cofibrations over `S`: maps whose underlying simplicial map is a
monomorphism (HTT Definition 2.1.4.5 (C)). -/
def covariantCofibrations (S : SSet.{u}) : MorphismProperty (Over S) :=
  (monomorphisms SSet.{u}).inverseImage (Over.forget S)

/-- Covariant equivalences over `S` as printed in HTT Definition 2.1.4.5 (W): maps whose
induced map of left cones is a categorical equivalence in the sense of HTT Definition 1.1.5.14.
-/
def covariantHEquivalences (S : SSet.{u}) : MorphismProperty (Over S) :=
  fun _ _ f ↦ SimplicialMap.IsCategoricalEquivalence ((simplicialRelativeLeftConeFunctor S).map f)

/-- Covariant fibrations over `S` as printed in HTT Definition 2.1.4.5 (F): maps that lift on
the right against every covariant cofibration that is a covariant equivalence in the sense of
`covariantHEquivalences`. -/
def covariantHFibrations (S : SSet.{u}) : MorphismProperty (Over S) :=
  (covariantCofibrations S ⊓ covariantHEquivalences S).rlp

/-- Covariant equivalences over `S`: maps whose induced map of left cones passes
the shared categorical-equivalence test (HTT Definition 2.1.4.5 (W), with the
shared test in place of HTT Definition 1.1.5.14). The printed class is
`covariantHEquivalences`. -/
def covariantEquivalences (S : SSet.{u}) : MorphismProperty (Over S) :=
  SSet.categoricalEquivalences.inverseImage (simplicialRelativeLeftConeFunctor S)

/-- Covariant fibrations over `S`: maps that lift on the right against all maps
lying in both previous classes (HTT Definition 2.1.4.5 (F), inheriting from
`covariantEquivalences` the shared test in place of HTT Definition 1.1.5.14 in (W)). The printed
class is `covariantHFibrations`. -/
def covariantFibrations (S : SSet.{u}) : MorphismProperty (Over S) :=
  (covariantCofibrations S ⊓ covariantEquivalences S).rlp

theorem covariantCofibrations_iff {X Y : Over S} (f : X ⟶ Y) :
    covariantCofibrations S f ↔ Mono f.left :=
  Iff.rfl

theorem covariantEquivalences_iff {X Y : Over S} (f : X ⟶ Y) :
    covariantEquivalences S f ↔
      SSet.categoricalEquivalences (simplicialRelativeLeftConeMap f.left (Over.w f)) :=
  Iff.rfl

theorem covariantFibrations_iff {X Y : Over S} (p : X ⟶ Y) :
    covariantFibrations S p ↔ ∀ ⦃A B : Over S⦄ (i : A ⟶ B), covariantCofibrations S i →
      covariantEquivalences S i → HasLiftingProperty i p :=
  ⟨fun h _ _ i hc he ↦ h i ⟨hc, he⟩, fun h _ _ i hi ↦ h i hi.1 hi.2⟩

theorem covariantHEquivalences_iff {X Y : Over S} (f : X ⟶ Y) :
    covariantHEquivalences S f ↔
      SimplicialMap.IsCategoricalEquivalence (simplicialRelativeLeftConeMap f.left (Over.w f)) :=
  Iff.rfl

theorem covariantHFibrations_iff {X Y : Over S} (p : X ⟶ Y) :
    covariantHFibrations S p ↔ ∀ ⦃A B : Over S⦄ (i : A ⟶ B), covariantCofibrations S i →
      covariantHEquivalences S i → HasLiftingProperty i p :=
  ⟨fun h _ _ i hc he ↦ h i ⟨hc, he⟩, fun h _ _ i hi ↦ h i hi.1 hi.2⟩

/-- **HTT Lemma 2.1.4.6.** Every left anodyne map over `S` is a covariant equivalence in the
printed sense: its map of left cones is inner anodyne, hence a categorical equivalence by HTT
Lemma 2.2.5.2. -/
theorem covariantHEquivalences_of_isLeftAnodyne {X Y : Over S} (f : X ⟶ Y)
    (hf : IsLeftAnodyne f.left) : covariantHEquivalences S f :=
  SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
    (innerAnodyneExtensions_simplicialRelativeLeftConeMap f.left (Over.w f) hf)

/-- Every left anodyne map over `S` is a covariant equivalence (HTT Lemma 2.1.4.6,
with the shared categorical-equivalence test). -/
theorem covariantEquivalences_of_isLeftAnodyne {X Y : Over S} (f : X ⟶ Y)
    (hf : IsLeftAnodyne f.left) : covariantEquivalences S f :=
  (innerAnodyneExtensions_simplicialRelativeLeftConeMap f.left (Over.w f) hf).categoricalEquivalence

section Fibrations

/-- Left anodyne maps are monomorphisms, since they are anodyne. -/
theorem mono_of_isLeftAnodyne {A B : SSet.{u}} {f : A ⟶ B} (hf : IsLeftAnodyne f) : Mono f :=
  anodyneExtensions_le_monomorphisms _
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
      ((isLeftAnodyne_iff_leftAnodyneExtensions f).1 hf))

/-- A map `p` over `S` lifts against a simplicial map `i : A ⟶ B` on underlying simplicial sets
as soon as it lifts against `i` regarded as a map over `S` through each `g : B ⟶ S`. -/
theorem hasLiftingProperty_left_of_forall_over {A B : SSet.{u}} (i : A ⟶ B) {X Y : Over S}
    (p : X ⟶ Y)
    (h : ∀ g : B ⟶ S, HasLiftingProperty (Over.homMk i rfl : Over.mk (i ≫ g) ⟶ Over.mk g) p) :
    HasLiftingProperty i p.left := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  have ha : a ≫ X.hom = i ≫ b ≫ Y.hom := by
    rw [← Over.w p, reassoc_of% sq.w]
  have := h (b ≫ Y.hom)
  have sq' : CommSq (Over.homMk a ha : Over.mk (i ≫ b ≫ Y.hom) ⟶ X)
      (Over.homMk i rfl : Over.mk (i ≫ b ≫ Y.hom) ⟶ Over.mk (b ≫ Y.hom)) p
      (Over.homMk b rfl : Over.mk (b ≫ Y.hom) ⟶ Y) :=
    ⟨Over.OverMorphism.ext sq.w⟩
  exact ⟨⟨{ l := sq'.lift.left
            fac_left := congrArg CommaMorphism.left sq'.fac_left
            fac_right := congrArg CommaMorphism.left sq'.fac_right }⟩⟩

/-- A map over `S` that lifts against every map over `S` with left anodyne underlying map is a
left fibration of the underlying simplicial sets. Each left horn inclusion, placed over `S`
through an arbitrary simplex of `S`, is such a map. -/
theorem isLeftFibration_left_of_forall_isLeftAnodyne {X Y : Over S} (p : X ⟶ Y)
    (h : ∀ ⦃A B : Over S⦄ (i : A ⟶ B), IsLeftAnodyne i.left → HasLiftingProperty i p) :
    IsLeftFibration p.left := fun n j hj ↦
  hasLiftingProperty_left_of_forall_over _ p fun _ ↦ h _ fun _ _ _ hq ↦ hq n j hj

/-- **HTT Proposition 2.1.4.9 (1).** Every left anodyne map over `S` is a covariant cofibration
and a covariant equivalence in the printed sense of HTT Definition 2.1.4.5, that is, a trivial
cofibration for the covariant classes. It is a monomorphism, and HTT Lemma 2.1.4.6 applies. -/
theorem covariantCofibrations_inf_covariantHEquivalences_of_isLeftAnodyne {X Y : Over S}
    (f : X ⟶ Y) (hf : IsLeftAnodyne f.left) :
    (covariantCofibrations S ⊓ covariantHEquivalences S) f :=
  ⟨mono_of_isLeftAnodyne hf, covariantHEquivalences_of_isLeftAnodyne f hf⟩

/-- **HTT Proposition 2.1.4.9 (2).** Every covariant fibration over `S` in the printed sense is a
left fibration of the underlying simplicial sets. -/
theorem isLeftFibration_of_covariantHFibrations {X Y : Over S} {p : X ⟶ Y}
    (hp : covariantHFibrations S p) : IsLeftFibration p.left :=
  isLeftFibration_left_of_forall_isLeftAnodyne p fun _ _ i hi ↦
    hp i (covariantCofibrations_inf_covariantHEquivalences_of_isLeftAnodyne i hi)

/-- **HTT Proposition 2.1.4.9 (3).** If the map from `X` to `Over.mk (𝟙 S)`, the terminal object
of `Over S` (`Over.mkIdTerminal`), is a covariant fibration in the printed sense, then the
structure map `X ⟶ S` is a left fibration. -/
theorem isLeftFibration_hom_of_covariantHFibrations {X : Over S} (t : X ⟶ Over.mk (𝟙 S))
    (ht : covariantHFibrations S t) : IsLeftFibration X.hom := by
  have h : t.left = X.hom := by simpa using Over.w t
  exact h ▸ isLeftFibration_of_covariantHFibrations ht

end Fibrations

end

end HigherToposTheory
