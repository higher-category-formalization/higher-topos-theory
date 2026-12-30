module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowPrism
public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import all LeanFormalizations.Quasicategories.RightMappingSpaces
import all LeanFormalizations.Quasicategories.JoinExtensionsAdjunction

/-!
# The source pullback for the walking-arrow end comparison

Split families in the *right* mapping space of diagrams by the prism pushout.
The lower triangle is a section of the point slice over `Z`, the upper triangle
is a cone under `Z(0)` on `E`, and the shared diagonal lies in the right mapping
space from `Z(0)` to `E(1)`. No fibrancy assumption is needed for this split.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit.WalkingArrowPrism

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "J" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "J₁" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "J₂" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "joinMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
local notation "I" => (Δ[1] : SSet)
local notation "P" => (Δ[0] : SSet)
local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "RMHom" => LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv

variable {C K T U : SSet.{u}}

/-- Join families with the two specified restrictions. -/
abbrev Cones (a : T ⟶ C) (b : K ⟶ C) :=
  {f : J T K ⟶ C // J₁ T K ≫ f = a ∧ J₂ T K ≫ f = b}

private def conesEquiv (a : T ⟶ C) (b : K ⟶ C) :
    {f : T ⟶ leftJoinExtensions b // f ≫ leftJoinExtensionsProjection b = a} ≃ Cones a b := by
  let e := (simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk b)
  refine
    { toFun := fun f ↦ ⟨(e.symm f.val).right, ?_, Under.w (e.symm f.val)⟩
      invFun := fun g ↦ ⟨e (Under.homMk g.val g.property.2), ?_⟩
      left_inv := fun f ↦ Subtype.ext (e.apply_symm_apply f.val)
      right_inv := fun g ↦ Subtype.ext (congrArg Under.Hom.right
        (e.symm_apply_apply (Under.homMk g.val g.property.2))) }
  · exact (simplicialJoinUnderRight_homEquiv_projection (e.symm f.val)).symm.trans
      ((congrArg (· ≫ leftJoinExtensionsProjection b) (e.apply_symm_apply f.val)).trans f.property)
  · exact (simplicialJoinUnderRight_homEquiv_projection _).trans g.property.1

private theorem cones_natural (b : K ⟶ C) (k : U ⟶ T) (f : T ⟶ leftJoinExtensions b) :
    (((simplicialJoinUnderRightAdjunction K).homEquiv U (Under.mk b)).symm (k ≫ f)).right =
      joinMap (k ×ₘ 𝟙 K) ≫
        (((simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk b)).symm f).right :=
  congrArg Under.Hom.right ((simplicialJoinUnderRightAdjunction K).homEquiv_naturality_left_symm
    (Y := Under.mk b) k f)

variable (Z E : (I : SSet.{u}) ⟶ C)

abbrev start := SSet.yonedaEquiv (stdSimplex.δ 1 ≫ Z)
abbrev finish := SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E)

/-- The triangle varying the source. -/
abbrev Lower := sectionSpace (sliceSource (finish E)) Z

/-- The triangle varying the target. -/
abbrev Upper := pullback (leftJoinExtensionsProjection E) (SSet.const (start Z) : P ⟶ C)

/-- The common diagonal. -/
abbrev Middle := RM (start Z) (finish E)

def lowerEquiv (T : SSet.{u}) : (T ⟶ Lower Z E) ≃
    Cones (fst I T ≫ Z) (SSet.const (finish E) : P ⟶ C) :=
  (sectionSpaceHomEquiv _ _ T).trans (conesEquiv _ _)

def upperEquiv (T : SSet.{u}) : (T ⟶ Upper Z E) ≃ Cones (SSet.const (start Z) : T ⟶ C) E :=
  (homFiberAtVertexEquiv _ _).trans (conesEquiv _ _)

abbrev middleEquiv (T : SSet.{u}) := RMHom T (start Z) (finish E)

theorem lowerEquiv_natural (k : U ⟶ T) (s : T ⟶ Lower Z E) :
    (lowerEquiv Z E U (k ≫ s)).val =
      joinMap ((I ◁ k) ×ₘ 𝟙 P) ≫ (lowerEquiv Z E T s).val := by
  change (((simplicialJoinUnderRightAdjunction P).homEquiv _ (Under.mk (SSet.const (finish E)))).symm
    (uncurry ((k ≫ s) ≫ pullback.fst _ _))).right = _
  rw [Category.assoc, uncurry_natural_left]
  exact cones_natural _ _ _

theorem upperEquiv_natural (k : U ⟶ T) (s : T ⟶ Upper Z E) :
    (upperEquiv Z E U (k ≫ s)).val =
      joinMap (k ×ₘ 𝟙 I) ≫ (upperEquiv Z E T s).val := by
  change (((simplicialJoinUnderRightAdjunction I).homEquiv _ (Under.mk E)).symm
    ((k ≫ s) ≫ pullback.fst _ _)).right = _
  rw [Category.assoc]
  exact cones_natural _ _ _

private theorem uncurry_const (T : SSet.{u}) (F : K ⟶ C) :
    uncurry (SSet.const (diagramVertex F) : T ⟶ _) = fst K T ≫ F := by
  rw [← uncurry_functionSpaceDiagramPoint F T, SSet.const_comp]
  rfl

/-- Both whole boundary diagrams are prescribed, not just their endpoints. -/
def prismEquiv (T : SSet.{u}) : (T ⟶ RightTransformations Z E) ≃
    {q : I ⊗ J T P ⟶ C //
      I ◁ J₁ T P ≫ q = fst _ _ ≫ Z ∧
      I ◁ J₂ T P ≫ q = fst _ _ ≫ E} := by
  refine (RMHom T (diagramVertex Z) (diagramVertex E)).trans ?_
  let e : (J T P ⟶ (ihom I).obj C) ≃ (I ⊗ J T P ⟶ C) :=
    ⟨uncurry, curry, curry_uncurry, uncurry_curry⟩
  apply Equiv.subtypeEquiv e
  intro q
  change _ ↔ _ ≫ uncurry q = _ ∧ _ ≫ uncurry q = _
  rw [← uncurry_natural_left, ← uncurry_natural_left, ← uncurry_const, ← uncurry_const]
  exact and_congr uncurry_injective.eq_iff.symm uncurry_injective.eq_iff.symm

theorem prismEquiv_natural (k : U ⟶ T) (s : T ⟶ RightTransformations Z E) :
    (prismEquiv Z E U (k ≫ s)).val = I ◁ joinMap (k ×ₘ 𝟙 P) ≫
      (prismEquiv Z E T s).val := by
  change uncurry ((RMHom U (diagramVertex Z) (diagramVertex E) (k ≫ s)).val) = _
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality, uncurry_natural_left]
  rfl

private theorem atStart (T : SSet.{u}) : pt T ≫ stdSimplex.δ 1 ≫ Z = SSet.const (start Z) := by
  have h : stdSimplex.δ 1 ≫ Z = SSet.const (start Z) :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  rw [h, SSet.comp_const]

private theorem atFinish : stdSimplex.δ 0 ≫ E = SSet.const (finish E) :=
  SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm

/-- Restrict the lower triangle to its diagonal, i.e. evaluate the section at `0`. -/
def lowerMiddle : Lower Z E ⟶ Middle Z E := by
  let T := Lower Z E
  let f := lowerEquiv Z E T (𝟙 _)
  refine (middleEquiv Z E T).symm ⟨lowerFace T ≫ f.val, ?_, ?_⟩
  · rw [lowerFace, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.assoc, f.property.1, ← Category.assoc, lift_fst, Category.assoc, atStart]
  · rw [lowerFace, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.id_comp, f.property.2]

/-- Restrict the cone to the final vertex of `E`. -/
def upperMiddle : Upper Z E ⟶ Middle Z E := by
  let T := Upper Z E
  let f := upperEquiv Z E T (𝟙 _)
  refine (middleEquiv Z E T).symm ⟨upperFace T ≫ f.val, ?_, ?_⟩
  · rw [upperFace, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.id_comp, f.property.1]
  · rw [upperFace, ← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, f.property.2, atFinish]

/-- Restriction to the face containing all of `Z`. -/
def toLower : RightTransformations Z E ⟶ Lower Z E := by
  let T := RightTransformations Z E
  let q := prismEquiv Z E T (𝟙 _)
  refine (lowerEquiv Z E T).symm ⟨lower T ≫ q.val, ?_, ?_⟩
  · rw [inl_lower_assoc, q.property.1]
  · have h : lift (𝟙 I) (pt I ≫ J₂ T P) ≫ q.val = E := by
      rw [← lift_whiskerLeft (𝟙 I) (pt I), Category.assoc, q.property.2,
        ← Category.assoc, lift_fst, Category.id_comp]
    rw [inr_lower_assoc, h, atFinish]

/-- Restriction to the face containing all of `E`. -/
def toUpper : RightTransformations Z E ⟶ Upper Z E := by
  let T := RightTransformations Z E
  let q := prismEquiv Z E T (𝟙 _)
  refine (upperEquiv Z E T).symm ⟨upper T ≫ q.val, ?_, ?_⟩
  · rw [inl_upper_assoc, q.property.1, ← Category.assoc, lift_fst, Category.assoc, atStart]
  · rw [inr_upper_assoc, ← lift_whiskerLeft (𝟙 I) (pt I), Category.assoc, q.property.2,
      ← Category.assoc, lift_fst, Category.id_comp]

theorem middleEquiv_lowerMiddle (s : T ⟶ Lower Z E) :
    (middleEquiv Z E T (s ≫ lowerMiddle Z E)).val = lowerFace T ≫ (lowerEquiv Z E T s).val := by
  rw [middleEquiv, LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality]
  unfold lowerMiddle middleEquiv
  rw [Equiv.apply_symm_apply]
  change joinMap (s ×ₘ 𝟙 P) ≫ lowerFace _ ≫ _ = _
  rw [lowerFace_naturality_assoc, ← lowerEquiv_natural, Category.comp_id]

theorem middleEquiv_upperMiddle (s : T ⟶ Upper Z E) :
    (middleEquiv Z E T (s ≫ upperMiddle Z E)).val = upperFace T ≫ (upperEquiv Z E T s).val := by
  rw [middleEquiv, LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality]
  unfold upperMiddle middleEquiv
  rw [Equiv.apply_symm_apply]
  change joinMap (s ×ₘ 𝟙 P) ≫ upperFace _ ≫ _ = _
  rw [upperFace_naturality_assoc, ← upperEquiv_natural, Category.comp_id]

theorem lowerEquiv_toLower (s : T ⟶ RightTransformations Z E) :
    (lowerEquiv Z E T (s ≫ toLower Z E)).val = lower T ≫ (prismEquiv Z E T s).val := by
  rw [lowerEquiv_natural, toLower, Equiv.apply_symm_apply]
  dsimp only
  rw [lower_naturality_assoc, ← prismEquiv_natural, Category.comp_id]

theorem upperEquiv_toUpper (s : T ⟶ RightTransformations Z E) :
    (upperEquiv Z E T (s ≫ toUpper Z E)).val = upper T ≫ (prismEquiv Z E T s).val := by
  rw [upperEquiv_natural, toUpper, Equiv.apply_symm_apply]
  dsimp only
  rw [upper_naturality_assoc, ← prismEquiv_natural, Category.comp_id]

private theorem upper_boundary (T : SSet.{u}) :
    I ◁ J₂ T P = fst I P ≫ J₂ T I ≫ upper T := by
  rw [inr_upper, comp_lift, Category.comp_id, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (fst I P ≫ pt I) (snd I P)]
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, lift_fst]
  · rw [whiskerLeft_snd, lift_snd]

/-- The source analogue of `isPullback_comparisonEnd_walkingArrow`, with `Upper`
corresponding to the left twisted edge and `Lower` to the right twisted edge. -/
theorem isPullback_rightTransformations :
    IsPullback (toUpper Z E) (toLower Z E) (upperMiddle Z E) (lowerMiddle Z E) := by
  refine .mk' ?_ ?_ ?_
  · apply (middleEquiv Z E _).injective
    apply Subtype.ext
    rw [middleEquiv_upperMiddle, middleEquiv_lowerMiddle]
    have l := lowerEquiv_toLower Z E (𝟙 _)
    have u := upperEquiv_toUpper Z E (𝟙 _)
    rw [Category.id_comp] at l u
    rw [u, l, ← Category.assoc, ← Category.assoc, (isPushout _).w]
  · intro T f g hu hl
    apply (prismEquiv Z E T).injective
    apply Subtype.ext
    apply (isPushout T).hom_ext
    · rw [← lowerEquiv_toLower, ← lowerEquiv_toLower, hl]
    · rw [← upperEquiv_toUpper, ← upperEquiv_toUpper, hu]
  · intro T u l h
    have w := congrArg (fun m ↦ (middleEquiv Z E T m).val) h
    rw [middleEquiv_upperMiddle, middleEquiv_lowerMiddle] at w
    let a := lowerEquiv Z E T l
    let b := upperEquiv Z E T u
    let q := (isPushout T).desc a.val b.val w.symm
    have ha : lower T ≫ q = a.val := (isPushout T).inl_desc _ _ _
    have hb : upper T ≫ q = b.val := (isPushout T).inr_desc _ _ _
    have hZ : I ◁ J₁ T P ≫ q = fst _ _ ≫ Z := by
      rw [← inl_lower, Category.assoc, ha, a.property.1]
    have hE : I ◁ J₂ T P ≫ q = fst _ _ ≫ E := by
      rw [upper_boundary, Category.assoc, Category.assoc, hb, b.property.2]
    refine ⟨(prismEquiv Z E T).symm ⟨q, hZ, hE⟩, ?_, ?_⟩
    · apply (upperEquiv Z E T).injective
      apply Subtype.ext
      rw [upperEquiv_toUpper, Equiv.apply_symm_apply]
      exact hb
    · apply (lowerEquiv Z E T).injective
      apply Subtype.ext
      rw [lowerEquiv_toLower, Equiv.apply_symm_apply]
      exact ha

end

end HigherToposTheory.WeakExponentialLimit.WalkingArrowPrism
