module

public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Instances
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Relative coinduction of a chosen factor

Pulling cofree evaluation back over a strict diagram preserves the literal
indexing equations. In the group case the objects are tuples over the
translates of the target, and the action reindexes those tuples.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.StrictificationCoinducedCover

noncomputable section

universe u v w

variable {I : Type u} [SmallCategory I] {A : Type v} [Category.{w} A]
  [HasProducts.{u} A] [HasPullbacks A]

/-- Relative coinduction from the component at `j` to the diagram over `Y`. -/
def relative (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) : I ⥤ A :=
  pullback ((evaluationAdjunctionLeft A j).unit.app Y) ((evaluationRightAdjoint A j).map b)

/-- The projection from the relative coinduction to its base diagram. -/
def toTarget (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) : relative Y j b ⟶ Y :=
  pullback.fst _ _

/-- The projection to the factor indexed by an arrow to `j`. -/
def coordinate (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) {k : I} (g : k ⟶ j) :
    (relative Y j b).obj k ⟶ B :=
  (pullback.snd ((evaluationAdjunctionLeft A j).unit.app Y)
    ((evaluationRightAdjoint A j).map b)).app k ≫ Pi.π (fun _ : k ⟶ j ↦ B) g

omit [HasPullbacks A] in
private theorem cofree_map_π (j : I) {B C : A} (b : B ⟶ C) (k : I) (g : k ⟶ j) :
    ((evaluationRightAdjoint A j).map b).app k ≫ Pi.π (fun _ : k ⟶ j ↦ C) g =
      Pi.π (fun _ : k ⟶ j ↦ B) g ≫ b :=
  Pi.lift_comp_π _ _

omit [HasPullbacks A] in
private theorem unit_π (Y : I ⥤ A) (j k : I) (g : k ⟶ j) :
    ((evaluationAdjunctionLeft A j).unit.app Y).app k ≫ Pi.π (fun _ : k ⟶ j ↦ Y.obj j) g =
      Y.map g := by
  rw [evaluationAdjunctionLeft_unit_app_app]
  change Pi.lift (fun h : k ⟶ j ↦ Y.map h) ≫ Pi.π (fun _ : k ⟶ j ↦ Y.obj j) g = _
  exact Pi.lift_comp_π _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem coordinate_over (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) {k : I}
    (g : k ⟶ j) : coordinate Y j b g ≫ b = (toTarget Y j b).app k ≫ Y.map g := by
  have h := NatTrans.congr_app (pullback.condition (f := (evaluationAdjunctionLeft A j).unit.app Y)
    (g := (evaluationRightAdjoint A j).map b)) k
  have h' := (congrArg (fun f ↦ f ≫ Pi.π (fun _ : k ⟶ j ↦ Y.obj j) g) h).symm
  simp only [NatTrans.comp_app, Category.assoc, cofree_map_π, unit_π] at h'
  simpa only [coordinate, toTarget, Category.assoc] using h'

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem map_coordinate (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) {k l : I}
    (f : k ⟶ l) (g : l ⟶ j) :
    (relative Y j b).map f ≫ coordinate Y j b g = coordinate Y j b (f ≫ g) := by
  unfold coordinate
  rw [← Category.assoc, NatTrans.naturality, Category.assoc, evaluationRightAdjoint_obj_map,
    Pi.lift_comp_π]

/-- A chosen factor of the component of `η` defines a literal natural map to
the relative coinduction. -/
def lift {X Y : I ⥤ A} (η : X ⟶ Y) (j : I) {B : A} {b : B ⟶ Y.obj j}
    (a : X.obj j ⟶ B) (fac : a ≫ b = η.app j) : X ⟶ relative Y j b :=
  pullback.lift η ((evaluationAdjunctionLeft A j).homEquiv X B a) (by
    have h := (evaluationAdjunctionLeft A j).homEquiv_naturality_left_square η (𝟙 (Y.obj j)) a b
      (by simpa using fac.symm)
    change η ≫ ((evaluationAdjunctionLeft A j).homEquiv Y _)
      (𝟙 (((evaluation I A).obj j).obj Y)) = _ at h
    rwa [Adjunction.homEquiv_id] at h)

@[reassoc (attr := simp)]
theorem lift_toTarget {X Y : I ⥤ A} (η : X ⟶ Y) (j : I) {B : A} {b : B ⟶ Y.obj j}
    (a : X.obj j ⟶ B) (fac : a ≫ b = η.app j) :
    lift η j a fac ≫ toTarget Y j b = η := pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem lift_coordinate {X Y : I ⥤ A} (η : X ⟶ Y) (j : I) {B : A} {b : B ⟶ Y.obj j}
    (a : X.obj j ⟶ B) (fac : a ≫ b = η.app j) {k : I} (g : k ⟶ j) :
    (lift η j a fac).app k ≫ coordinate Y j b g = X.map g ≫ a := by
  have h : (lift η j a fac).app k ≫
      (pullback.snd ((evaluationAdjunctionLeft A j).unit.app Y)
        ((evaluationRightAdjoint A j).map b)).app k =
      ((evaluationAdjunctionLeft A j).homEquiv X B a).app k :=
    NatTrans.congr_app (pullback.lift_snd _ _ _) k
  rw [coordinate, ← Category.assoc, h, Adjunction.homEquiv_unit]
  rw [NatTrans.comp_app, Category.assoc, cofree_map_π, ← Category.assoc]
  exact congrArg (fun g ↦ g ≫ a) (unit_π X j k g)

/-- The defining pullback is computed objectwise. -/
theorem component_isPullback (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) (k : I) :
    IsPullback ((toTarget Y j b).app k) ((pullback.snd ((evaluationAdjunctionLeft A j).unit.app Y)
      ((evaluationRightAdjoint A j).map b)).app k)
      (((evaluationAdjunctionLeft A j).unit.app Y).app k)
      (((evaluationRightAdjoint A j).map b).app k) :=
  (IsPullback.of_hasPullback _ _).map ((evaluation I A).obj k)

set_option backward.isDefEq.respectTransparency false in
/-- A pointwise tuple of arrows above the translates of a base map defines an
arrow into the relative coinduction. -/
def pointwiseLift (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) {k : I}
    {W : A} (p : W ⟶ Y.obj k) (a : (k ⟶ j) → (W ⟶ B))
    (comm : ∀ g, a g ≫ b = p ≫ Y.map g) : W ⟶ (relative Y j b).obj k :=
  (component_isPullback Y j b k).lift p (Pi.lift a) (by
    apply Pi.hom_ext
    intro g
    calc
      _ = p ≫ Y.map g := (Category.assoc _ _ _).trans
        (congrArg (fun f ↦ p ≫ f) (unit_π Y j k g))
      _ = _ := by
        rw [Category.assoc, cofree_map_π, ← Category.assoc, Pi.lift_comp_π]
        exact (comm g).symm)

@[reassoc (attr := simp)]
theorem pointwiseLift_toTarget (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) {k : I}
    {W : A} (p : W ⟶ Y.obj k) (a : (k ⟶ j) → (W ⟶ B))
    (comm : ∀ g, a g ≫ b = p ≫ Y.map g) :
    pointwiseLift Y j b p a comm ≫ (toTarget Y j b).app k = p :=
  (component_isPullback Y j b k).lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem pointwiseLift_coordinate (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) {k : I}
    {W : A} (p : W ⟶ Y.obj k) (a : (k ⟶ j) → (W ⟶ B))
    (comm : ∀ g, a g ≫ b = p ≫ Y.map g) (g : k ⟶ j) :
    pointwiseLift Y j b p a comm ≫ coordinate Y j b g = a g := by
  rw [coordinate]
  exact ((component_isPullback Y j b k).lift_snd_assoc p (Pi.lift a) _ _).trans
    (Pi.lift_comp_π _ _)

set_option backward.isDefEq.respectTransparency false in
theorem hom_ext (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j) {k : I}
    {W : A} {f h : W ⟶ (relative Y j b).obj k}
    (hp : f ≫ (toTarget Y j b).app k = h ≫ (toTarget Y j b).app k)
    (ha : ∀ g : k ⟶ j, f ≫ coordinate Y j b g = h ≫ coordinate Y j b g) : f = h := by
  refine (component_isPullback Y j b k).hom_ext hp (Pi.hom_ext _ _ fun g ↦ ?_)
  exact (Category.assoc _ _ _).trans ((ha g).trans (Category.assoc _ _ _).symm)

variable [ModelCategory A]

set_option backward.isDefEq.respectTransparency false in
/-- Relative coinduction sends a trivial fibration to a strict pointwise
trivial fibration. Each component is a base change of a small product of
copies of the given trivial fibration. -/
theorem toTarget_trivialFibration (Y : I ⥤ A) (j : I) {B : A} (b : B ⟶ Y.obj j)
    (hb : trivialFibrations A b) (k : I) : trivialFibrations A ((toTarget Y j b).app k) := by
  apply (trivialFibrations A).of_isPullback (component_isPullback Y j b k).flip
  rw [evaluationRightAdjoint_map_app]
  have h : Pi.lift (fun g : k ⟶ j ↦ Pi.π _ g ≫ b) = Limits.Pi.map (fun _ : k ⟶ j ↦ b) :=
    Pi.hom_ext _ _ (by simp)
  change trivialFibrations A (Pi.lift (fun g : k ⟶ j ↦ Pi.π _ g ≫ b))
  exact h.symm ▸ (show trivialFibrations A (Limits.Pi.map (fun _ : k ⟶ j ↦ b)) from
    MorphismProperty.limMap _ (fun _ ↦ hb))

/-- At the identity coordinate the other entries can be lifted independently.
Thus the relative coinduction also projects by a trivial fibration to the
chosen ambient factor. -/
theorem identityCoordinate_trivialFibration (Y : I ⥤ A) (j : I) {B : A}
    (b : B ⟶ Y.obj j) (hb : trivialFibrations A b) :
    trivialFibrations A (coordinate Y j b (𝟙 j)) := by
  classical
  rw [← cofibrations_rlp]
  intro U V i hi
  constructor
  intro u v sq
  let p := v ≫ b
  have overId : coordinate Y j b (𝟙 j) ≫ b = (toTarget Y j b).app j := by
    simpa only [Y.map_id, Category.comp_id] using coordinate_over Y j b (𝟙 j)
  have base : u ≫ (toTarget Y j b).app j = i ≫ p := by
    rw [← overId, ← Category.assoc, sq.w, Category.assoc]
  let s (g : j ⟶ j) : CommSq (u ≫ coordinate Y j b g) i b (p ≫ Y.map g) :=
    ⟨by rw [Category.assoc, coordinate_over, ← Category.assoc, base, Category.assoc]⟩
  let := hasLiftingProperty_of_wfs _ _ hi hb
  let a (g : j ⟶ j) : V ⟶ B := if g = 𝟙 j then v else (s g).lift
  have over (g : j ⟶ j) : a g ≫ b = p ≫ Y.map g := by
    by_cases h : g = 𝟙 j
    · subst g
      simp [a, p]
    · simpa only [a, ite_eq_right h] using (s g).fac_right
  have left (g : j ⟶ j) : i ≫ a g = u ≫ coordinate Y j b g := by
    by_cases h : g = 𝟙 j
    · subst g
      simpa [a] using sq.w.symm
    · simpa only [a, ite_eq_right h] using (s g).fac_left
  let l := pointwiseLift Y j b p a over
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply hom_ext Y j b
    · rw [Category.assoc, pointwiseLift_toTarget, base]
    · intro g
      rw [Category.assoc, pointwiseLift_coordinate, left]
  · rw [pointwiseLift_coordinate]
    simp [a]

/-- A cofibration in the chosen ambient factor extends to a section of the
identity coordinate, over the target and under the original component. -/
theorem exists_factorSection {X Y : I ⥤ A} (η : X ⟶ Y) (j : I)
    {B : A} {a : X.obj j ⟶ B} {b : B ⟶ Y.obj j} (fac : a ≫ b = η.app j)
    (ha : cofibrations A a) (hb : trivialFibrations A b) :
    ∃ s : B ⟶ (relative Y j b).obj j,
      a ≫ s = (lift η j a fac).app j ∧ s ≫ coordinate Y j b (𝟙 j) = 𝟙 B ∧
      s ≫ (toTarget Y j b).app j = b := by
  have ha' : (lift η j a fac).app j ≫ coordinate Y j b (𝟙 j) = a := by
    simpa only [X.map_id, Category.id_comp] using lift_coordinate η j a fac (𝟙 j)
  let sq : CommSq ((lift η j a fac).app j) a (coordinate Y j b (𝟙 j)) (𝟙 B) :=
    ⟨ha'.trans (Category.comp_id _).symm⟩
  let := hasLiftingProperty_of_wfs _ _ ha (identityCoordinate_trivialFibration Y j b hb)
  refine ⟨sq.lift, sq.fac_left, sq.fac_right, ?_⟩
  have overId : coordinate Y j b (𝟙 j) ≫ b = (toTarget Y j b).app j := by
    simpa only [Y.map_id, Category.comp_id] using coordinate_over Y j b (𝟙 j)
  rw [← overId, ← Category.assoc, sq.fac_right, Category.id_comp]

end

end HigherToposTheory.StrictificationCoinducedCover
