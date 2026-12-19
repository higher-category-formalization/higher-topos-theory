/-
The internal-hom lifting proof follows
LeanFormalizations.Quasicategories.kanComplex_sectionSpace_left
at add9228c0df77a23adcc9653d123929c556bdde1, as in JoinParameterComparison.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import LeanFormalizations.Quasicategories.LeftRightFibrations
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Cotensors of left fibrations

The cotensor of a left fibration by a simplicial set has fibres of maps
into the original fibres. Taking sections of this cotensor gives the
internal hom into the actual section space of the original fibration.
The identification commutes with variation of the test object,
precomposition in the cotensor parameter, and restriction of the indexing
diagram.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Exponentiating a map of simplicial sets preserves left fibrations. -/
theorem leftFibrations_ihom_map (A : SSet.{u}) {E S : SSet.{u}} {p : E ⟶ S}
    (hp : leftFibrations p) : leftFibrations ((ihom A).map p) := by
  rintro _ _ _ @⟨n, k, hk⟩
  let j := (horn.{u} (n + 1) k).ι
  let i := initial.to A
  let : Mono i := inferInstanceAs (Mono (initial.to A))
  have hj : leftAnodyneExtensions j := fun _ _ q hq ↦
    hq _ (leftHornInclusions.intro k hk)
  apply ((ihom.adjunction A).hasLiftingProperty_iff j p).1
  exact leftAnodyneExtensions_cartesianPushoutProduct hj
    (.ofIsInitialLeft (curriedTensor _) i j initialIsInitial) _ hp

variable {E S B B' : SSet.{u}}

/-- The total simplicial set of the cotensor of `p` by `A`. -/
abbrev leftFibrationCotensor (p : E ⟶ S) (A : SSet.{u}) : SSet.{u} :=
  pullback ((ihom A).map p) (curry (snd A S))

/-- The cotensor projection to the original base. -/
abbrev leftFibrationCotensorProjection (p : E ⟶ S) (A : SSet.{u}) :
    leftFibrationCotensor p A ⟶ S :=
  pullback.snd ((ihom A).map p) (curry (snd A S))

/-- The cotensor projection of a left fibration is a left fibration. -/
theorem leftFibrations_cotensor {p : E ⟶ S} (hp : leftFibrations p) (A : SSet.{u}) :
    leftFibrations (leftFibrationCotensorProjection p A) :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback ((ihom A).map p) (curry (snd A S)))
    (leftFibrations_ihom_map A hp)

private abbrev cotensorFst (p : E ⟶ S) (A : SSet.{u}) :
    leftFibrationCotensor p A ⟶ (ihom A).obj E :=
  pullback.fst ((ihom A).map p) (curry (snd A S))

/-- A map of cotensor parameters acts on the actual cotensors by
precomposition in the fibres. -/
def leftFibrationCotensorMap (p : E ⟶ S) {A A' : SSet.{u}} (a : A' ⟶ A) :
    leftFibrationCotensor p A ⟶ leftFibrationCotensor p A' :=
  pullback.lift (cotensorFst p A ≫ (pre a).app E) (leftFibrationCotensorProjection p A) (by
    rw [Category.assoc, ← (pre a).naturality p, ← Category.assoc,
      show cotensorFst p A ≫ (ihom A).map p =
        leftFibrationCotensorProjection p A ≫ curry (snd A S) from pullback.condition,
      Category.assoc, curry_pre_app, CartesianMonoidalCategory.whiskerRight_snd])

/-- Changing the cotensor parameter preserves the projection to the base. -/
@[reassoc (attr := simp)]
theorem leftFibrationCotensorMap_projection (p : E ⟶ S) {A A' : SSet.{u}} (a : A' ⟶ A) :
    leftFibrationCotensorMap p a ≫ leftFibrationCotensorProjection p A' =
      leftFibrationCotensorProjection p A :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
private theorem leftFibrationCotensorMap_fst (p : E ⟶ S) {A A' : SSet.{u}} (a : A' ⟶ A) :
    leftFibrationCotensorMap p a ≫ cotensorFst p A' = cotensorFst p A ≫ (pre a).app E :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
private def cotensorProbeEquiv (p : E ⟶ S) (A : SSet.{u}) (b : B ⟶ S) :
    { f : B ⟶ leftFibrationCotensor p A // f ≫ leftFibrationCotensorProjection p A = b } ≃
      { g : A ⊗ B ⟶ E // g ≫ p = snd A B ≫ b } where
  toFun f := ⟨uncurry (f.val ≫ cotensorFst p A), by
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc, f.property,
      uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]⟩
  invFun g :=
    ⟨pullback.lift (curry g.val) b (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, g.property,
        uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]),
      pullback.lift_snd _ _ _⟩
  left_inv f := by
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · rw [pullback.lift_snd, f.property]
  right_inv g := by
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, uncurry_curry]

private def sectionParameterSwap (A B T : SSet.{u}) : A ⊗ (B ⊗ T) ≅ B ⊗ (A ⊗ T) :=
  (α_ A B T).symm ≪≫ ((β_ A B) ⊗ᵢ Iso.refl T) ≪≫ α_ B A T

private theorem sectionParameterSwap_fst (A B T : SSet.{u}) :
    (sectionParameterSwap A B T).hom ≫ fst B (A ⊗ T) = snd A (B ⊗ T) ≫ fst B T := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b, t⟩
  rfl

@[reassoc]
private theorem sectionParameterSwap_inv_naturality (A : SSet.{u}) {T U : SSet.{u}}
    (i : B' ⟶ B) (k : T ⟶ U) :
    (i ⊗ₘ (A ◁ k)) ≫ (sectionParameterSwap A B U).inv =
      (sectionParameterSwap A B' T).inv ≫ (A ◁ (i ⊗ₘ k)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨b, a, t⟩
  rfl

@[reassoc]
private theorem sectionParameterSwap_inv_cotensor {A A' : SSet.{u}} (a : A' ⟶ A)
    (B T : SSet.{u}) :
    (B ◁ (a ▷ T)) ≫ (sectionParameterSwap A B T).inv =
      (sectionParameterSwap A' B T).inv ≫ (a ▷ (B ⊗ T)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨b, a, t⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
private def sectionFamilySwap (p : E ⟶ S) (b : B ⟶ S) (A T : SSet.{u}) :
    { g : A ⊗ (B ⊗ T) ⟶ E // g ≫ p = snd A (B ⊗ T) ≫ fst B T ≫ b } ≃
      { g : B ⊗ (A ⊗ T) ⟶ E // g ≫ p = fst B (A ⊗ T) ≫ b } where
  toFun f := ⟨(sectionParameterSwap A B T).inv ≫ f.val, by
    rw [Category.assoc, f.property, ← Category.assoc (snd A (B ⊗ T)), ← sectionParameterSwap_fst,
      Category.assoc, Iso.inv_hom_id_assoc]⟩
  invFun f := ⟨(sectionParameterSwap A B T).hom ≫ f.val, by
    rw [Category.assoc, f.property, ← Category.assoc, sectionParameterSwap_fst, Category.assoc]⟩
  left_inv f := Subtype.ext (Iso.hom_inv_id_assoc _ _)
  right_inv f := Subtype.ext (Iso.inv_hom_id_assoc _ _)

private def cotensorSectionFamilyEquiv (p : E ⟶ S) (b : B ⟶ S) (A T : SSet.{u}) :
    (T ⟶ sectionSpace (leftFibrationCotensorProjection p A) b) ≃
      (A ⊗ T ⟶ sectionSpace p b) :=
  (sectionSpaceHomEquiv _ b T).trans <|
    (cotensorProbeEquiv p A (fst B T ≫ b)).trans <|
      (sectionFamilySwap p b A T).trans (sectionSpaceHomEquiv p b (A ⊗ T)).symm

private theorem cotensorSectionFamilyEquiv_val (p : E ⟶ S) (b : B ⟶ S) (A T : SSet.{u})
    (f : T ⟶ sectionSpace (leftFibrationCotensorProjection p A) b) :
    (sectionSpaceHomEquiv p b (A ⊗ T) (cotensorSectionFamilyEquiv p b A T f)).val =
      (sectionParameterSwap A B T).inv ≫
        uncurry ((sectionSpaceHomEquiv _ b T f).val ≫ cotensorFst p A) := by
  simp only [cotensorSectionFamilyEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem cotensorSectionFamilyEquiv_parameter (p : E ⟶ S) (b : B ⟶ S) (A : SSet.{u})
    {T U : SSet.{u}} (k : T ⟶ U) (f : U ⟶ sectionSpace (leftFibrationCotensorProjection p A) b) :
    cotensorSectionFamilyEquiv p b A T (k ≫ f) =
      (A ◁ k) ≫ cotensorSectionFamilyEquiv p b A U f := by
  apply (sectionSpaceHomEquiv p b (A ⊗ T)).injective
  apply Subtype.ext
  rw [cotensorSectionFamilyEquiv_val, sectionSpaceHomEquiv_comp_parameter,
    sectionSpaceHomEquiv_comp_parameter, cotensorSectionFamilyEquiv_val,
    Category.assoc (B ◁ k), uncurry_natural_left]
  simpa only [id_tensorHom] using
    (sectionParameterSwap_inv_naturality_assoc A (𝟙 B) k
      (uncurry ((sectionSpaceHomEquiv _ b U f).val ≫ cotensorFst p A))).symm

private theorem cotensorSectionFamilyEquiv_restriction (p : E ⟶ S) (b : B ⟶ S) (A T : SSet.{u})
    (i : B' ⟶ B) (f : T ⟶ sectionSpace (leftFibrationCotensorProjection p A) b) :
    cotensorSectionFamilyEquiv p (i ≫ b) A T
      (f ≫ sectionSpaceRestriction i (leftFibrationCotensorProjection p A) b) =
        cotensorSectionFamilyEquiv p b A T f ≫ sectionSpaceRestriction i p b := by
  apply (sectionSpaceHomEquiv p (i ≫ b) (A ⊗ T)).injective
  apply Subtype.ext
  rw [cotensorSectionFamilyEquiv_val, sectionSpaceHomEquiv_comp_restriction,
    sectionSpaceHomEquiv_comp_restriction, cotensorSectionFamilyEquiv_val,
    Category.assoc (i ▷ T), uncurry_natural_left]
  simpa only [tensorHom_id, whiskerLeft_id] using
    (sectionParameterSwap_inv_naturality_assoc A i (𝟙 T)
      (uncurry ((sectionSpaceHomEquiv _ b T f).val ≫ cotensorFst p A))).symm

private theorem cotensorSectionFamilyEquiv_cotensorMap (p : E ⟶ S) (b : B ⟶ S)
    {A A' T : SSet.{u}} (a : A' ⟶ A) (f : T ⟶ sectionSpace (leftFibrationCotensorProjection p A) b) :
    cotensorSectionFamilyEquiv p b A' T
      (f ≫ sectionSpacePostcompose _ _ (leftFibrationCotensorMap p a)
        (leftFibrationCotensorMap_projection p a) b) =
      (a ▷ T) ≫ cotensorSectionFamilyEquiv p b A T f := by
  apply (sectionSpaceHomEquiv p b (A' ⊗ T)).injective
  apply Subtype.ext
  rw [cotensorSectionFamilyEquiv_val, sectionSpaceHomEquiv_comp_postcompose,
    sectionSpaceHomEquiv_comp_parameter, cotensorSectionFamilyEquiv_val,
    Category.assoc, leftFibrationCotensorMap_fst, ← Category.assoc _ (cotensorFst p A),
    uncurry_pre_app, sectionParameterSwap_inv_cotensor_assoc]

private abbrev cotensorSectionTests (p : E ⟶ S) (b : B ⟶ S) (A T : SSet.{u}) :=
  (cotensorSectionFamilyEquiv p b A T).trans ((ihom.adjunction A).homEquiv T (sectionSpace p b))

private theorem cotensorSectionTests_parameter (p : E ⟶ S) (b : B ⟶ S) (A : SSet.{u})
    {T U : SSet.{u}} (k : T ⟶ U) (f : U ⟶ sectionSpace (leftFibrationCotensorProjection p A) b) :
    cotensorSectionTests p b A T (k ≫ f) = k ≫ cotensorSectionTests p b A U f := by
  change curry (cotensorSectionFamilyEquiv p b A T (k ≫ f)) =
    k ≫ curry (cotensorSectionFamilyEquiv p b A U f)
  rw [cotensorSectionFamilyEquiv_parameter, curry_natural_left]

/-- Sections of the cotensor of a left fibration identify with the internal
hom into the original section space. -/
def leftFibrationCotensorSectionsIso (p : E ⟶ S) (b : B ⟶ S) (A : SSet.{u}) :
    sectionSpace (leftFibrationCotensorProjection p A) b ≅ (ihom A).obj (sectionSpace p b) := by
  let X := sectionSpace (leftFibrationCotensorProjection p A) b
  let Y := (ihom A).obj (sectionSpace p b)
  let e := cotensorSectionTests p b A X
  let e' := cotensorSectionTests p b A Y
  let f := e (𝟙 _)
  let g := e'.symm (𝟙 _)
  have hg : e' g = 𝟙 _ := e'.apply_symm_apply _
  refine ⟨f, g, ?_, ?_⟩
  · apply e.injective
    exact (cotensorSectionTests_parameter p b A f g).trans (by rw [hg, Category.comp_id])
  · exact (cotensorSectionTests_parameter p b A g (𝟙 _)).symm.trans (by
      rw [Category.comp_id]
      exact hg)

/-- The comparison on sections of a cotensor commutes with the actual
restriction of the indexing diagram. -/
theorem leftFibrationCotensorSectionsIso_restriction (p : E ⟶ S) (b : B ⟶ S)
    (A : SSet.{u}) (i : B' ⟶ B) :
    sectionSpaceRestriction i (leftFibrationCotensorProjection p A) b ≫
      (leftFibrationCotensorSectionsIso p (i ≫ b) A).hom =
    (leftFibrationCotensorSectionsIso p b A).hom ≫ (ihom A).map (sectionSpaceRestriction i p b) := by
  change _ ≫ cotensorSectionTests p (i ≫ b) A _ (𝟙 _) =
    curry (cotensorSectionFamilyEquiv p b A _ (𝟙 _)) ≫ _
  rw [← cotensorSectionTests_parameter, Category.comp_id, ← curry_natural_right]
  change curry (cotensorSectionFamilyEquiv p (i ≫ b) A _ _) = _
  rw [← Category.id_comp (sectionSpaceRestriction i (leftFibrationCotensorProjection p A) b),
    cotensorSectionFamilyEquiv_restriction]

/-- Changing the cotensor parameter induces precomposition in the internal
hom on sections. -/
theorem leftFibrationCotensorSectionsIso_cotensorMap (p : E ⟶ S) (b : B ⟶ S)
    {A A' : SSet.{u}} (a : A' ⟶ A) :
    sectionSpacePostcompose _ _ (leftFibrationCotensorMap p a)
        (leftFibrationCotensorMap_projection p a) b ≫ (leftFibrationCotensorSectionsIso p b A').hom =
      (leftFibrationCotensorSectionsIso p b A).hom ≫ (pre a).app (sectionSpace p b) := by
  change _ ≫ cotensorSectionTests p b A' _ (𝟙 _) =
    curry (cotensorSectionFamilyEquiv p b A _ (𝟙 _)) ≫ _
  rw [← cotensorSectionTests_parameter, Category.comp_id, curry_pre_app]
  change curry (cotensorSectionFamilyEquiv p b A' _ _) = _
  rw [← Category.id_comp (sectionSpacePostcompose _ _ (leftFibrationCotensorMap p a)
      (leftFibrationCotensorMap_projection p a) b),
    cotensorSectionFamilyEquiv_cotensorMap]

end

end HigherToposTheory
