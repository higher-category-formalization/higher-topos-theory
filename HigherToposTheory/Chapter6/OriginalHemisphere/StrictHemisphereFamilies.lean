module

import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyKanBoundary

/-!
Coordinates of the strict pullback product and the constant upper comparison
on arbitrary simplicial probes.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X Y Z T K : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)

private abbrev normalizedBase (r : X ⟶ Y) (K : SSet.{u}) : relativeCotensor r K ⟶ Y :=
  pullback.snd _ _ ≫ pointCotensorNatIso.hom.app Y

private theorem constantFamily_normalized (K Y : SSet.{u}) :
    constantFamily K Y = pointCotensorNatIso.hom.app Y ≫ curry (snd K Y) := by
  rw [← constantFamily_pointCotensor_inv, ← Category.assoc]
  exact (Iso.hom_inv_id_assoc (pointCotensorNatIso.app Y) _).symm

private theorem uncurry_constantFamily (K Y : SSet.{u}) :
    uncurry (constantFamily K Y) =
      snd K ((ihom (Δ[0] : SSet.{u})).obj Y) ≫ pointCotensorNatIso.hom.app Y := by
  rw [constantFamily_normalized, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]

private theorem relativeFamily_base (m : T ⟶ relativeCotensor p K) :
    uncurry (m ≫ pullback.fst _ _) ≫ p = snd K T ≫ m ≫ normalizedBase p K := by
  rw [← uncurry_natural_right, Category.assoc, pullback.condition,
    ← Category.assoc, uncurry_natural_left, uncurry_constantFamily, whiskerLeft_snd_assoc]
  rfl

private theorem relativeEvaluation_base {K : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ K) :
    relativeEvaluation p a ≫ pointCotensorNatIso.hom.app X ≫ p = normalizedBase p K := by
  have hn : pointCotensorNatIso.hom.app X ≫ p =
      (ihom (Δ[0] : SSet.{u})).map p ≫ pointCotensorNatIso.hom.app Y :=
    (pointCotensorNatIso.hom.naturality p).symm
  rw [hn, relativeEvaluation, Category.assoc,
    ← (pre a).naturality_assoc, pullback.condition_assoc, ← Category.assoc (constantFamily K Y),
    constantFamily_pointEvaluation, Category.id_comp]

private theorem uncurry_familyRestrict {L : SSet.{u}} (j : L ⟶ K) (m : T ⟶ (ihom K).obj X) :
    uncurry (m ≫ (pre j).app X) = (j ▷ T) ≫ uncurry m := by
  rw [← curry_uncurry m, curry_pre_app, uncurry_curry, uncurry_curry]

/-- The lower lift of a strict source probe, as an actual parametrized
family on the full lower hemisphere. -/
def strictLowerFamily (i : ℕ) (m : T ⟶ liftedSphere p q i) : Lower i ⊗ T ⟶ X :=
  uncurry (m ≫ pullback.fst _ _)

/-- The sphere leg of the original strict pullback product. -/
def strictSphereFamily (i : ℕ) (m : T ⟶ liftedSphere p q i) : Sphere i ⊗ T ⟶ Y :=
  uncurry (m ≫ pullback.snd _ _ ≫ pullback.fst _ _)

/-- The chosen upper family stays in the same relative cotensor, including
its image in the third space. -/
def strictUpperFamily (i : ℕ) (m : T ⟶ liftedEquatorOver p q i) : Upper i ⊗ T ⟶ Y :=
  uncurry (m ≫ pullback.snd _ _ ≫ pullback.fst _ _)

def strictEquatorFamily (i : ℕ) (m : T ⟶ liftedEquatorOver p q i) : Equator i ⊗ T ⟶ X :=
  uncurry (m ≫ pullback.fst _ _)

theorem strictLowerFamily_compatible (i : ℕ) (m : T ⟶ liftedSphere p q i) :
    strictLowerFamily p q i m ≫ p = (lowerSphere i ▷ T) ≫ strictSphereFamily p q i m := by
  rw [strictLowerFamily, strictSphereFamily, ← uncurry_natural_right, Category.assoc,
    pullback.condition]
  simp only [← Category.assoc]
  exact uncurry_familyRestrict _ _

theorem strictEquatorFamily_compatible (i : ℕ) (m : T ⟶ liftedEquatorOver p q i) :
    strictEquatorFamily p q i m ≫ p = (equatorUpper i ▷ T) ≫ strictUpperFamily p q i m := by
  rw [strictEquatorFamily, strictUpperFamily, ← uncurry_natural_right, Category.assoc,
    pullback.condition]
  simp only [← Category.assoc]
  exact uncurry_familyRestrict _ _

/-- Both legs of the strict restriction are literal shape restriction.
The same probe receives the two coordinate families on the right. -/
theorem strictBoundaryRestriction_families (i : ℕ) (m : T ⟶ liftedSphere p q i) :
    strictEquatorFamily p q i (m ≫ (strictBoundaryRestriction p q i).left) =
      (equatorLower i ▷ T) ≫ strictLowerFamily p q i m ∧
    strictUpperFamily p q i (m ≫ (strictBoundaryRestriction p q i).left) =
      (upperSphere i ▷ T) ≫ strictSphereFamily p q i m := by
  constructor
  · simp only [strictEquatorFamily, strictLowerFamily, strictBoundaryRestriction, Over.homMk_left,
      Category.assoc, restrictionOver, pullback.lift_fst]
    simp only [← Category.assoc]
    exact uncurry_familyRestrict _ _
  · simp only [strictUpperFamily, strictSphereFamily, strictBoundaryRestriction, Over.homMk_left,
      Category.assoc, restrictionOver, pullback.lift_snd_assoc, relativeCotensorRestrict,
      pullback.lift_fst]
    simp only [← Category.assoc]
    exact uncurry_familyRestrict _ _

/-- The sphere family really comes from the sphere leg in the strict
pullback of its last-vertex evaluation along the given first map. -/
theorem strictSphereFamily_pullbackComparison (i : ℕ) (m : T ⟶ liftedSphere p q i) :
    strictSphereFamily p q i m =
      uncurry (m ≫ (strictSourcePullbackComparison p q i).left ≫
        pullback.fst (normalizedSphereEvaluation q i) p ≫ pullback.fst _ _) := by
  rw [strictSphereFamily, ← Category.assoc (strictSourcePullbackComparison p q i).left,
    strictSourcePullbackComparison_sphere]

/-- The target comparison takes the same strict equator family and inserts
the constant upper family. This identity holds before evaluating at any
simplex of the parameter. -/
theorem strictTargetComparison_families (i : ℕ) (m : T ⟶ relativeCotensor p (Equator i)) :
    strictEquatorFamily p q i (m ≫ (strictTargetComparison p q i).left) =
      uncurry (m ≫ pullback.fst _ _) ∧
    strictUpperFamily p q i (m ≫ (strictTargetComparison p q i).left) =
      snd (Upper i) T ≫ m ≫ normalizedBase p (Equator i) := by
  constructor
  · simp only [strictEquatorFamily, strictTargetComparison, Over.homMk_left, Category.assoc,
      targetComparisonOver, pullback.lift_fst]
  · simp only [strictUpperFamily, strictTargetComparison, Over.homMk_left, Category.assoc,
      targetComparisonOver, pullback.lift_snd_assoc, relativeCotensorPoint_fst]
    rw [← Category.assoc m, uncurry_natural_left, uncurry_constantFamily, whiskerLeft_snd_assoc]
    rfl

/-- Evaluating the lower family at the specified last vertex and then
removing the point cotensor is the same base used in the actual strict slice. -/
theorem strictLowerFamily_last (i : ℕ) (m : T ⟶ liftedSphere p q i) :
    (lowerPoint i ▷ T) ≫ strictLowerFamily p q i m =
      snd (Δ[0] : SSet.{u}) T ≫ m ≫ liftedSphereLastEvaluation p q i ≫
        pointCotensorNatIso.hom.app X := by
  rw [strictLowerFamily, ← uncurry_familyRestrict, liftedSphereLastEvaluation, pointEvaluation]
  let m' := m ≫ pullback.fst ((ihom (Lower i)).map p)
    (pullback.fst ((ihom (Sphere i)).map q) (constantFamily (Sphere i) Z) ≫
      (pre (lowerSphere i)).app Y) ≫ (pre (lowerPoint i)).app X
  change uncurry m' = snd (Δ[0] : SSet.{u}) T ≫ m' ≫ pointCotensorNatIso.hom.app X
  conv_lhs => rw [← Category.comp_id m', uncurry_natural_left]
  have h : constantFamily (Δ[0] : SSet.{u}) X = 𝟙 _ := by
    have h₀ : SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [constantFamily, h₀, pre_id, NatTrans.id_app]
  rw [show uncurry (𝟙 ((ihom (Δ[0] : SSet.{u})).obj X)) =
      snd (Δ[0] : SSet.{u}) ((ihom (Δ[0] : SSet.{u})).obj X) ≫ pointCotensorNatIso.hom.app X by
    rw [← h, uncurry_constantFamily]]
  simp only [whiskerLeft_snd_assoc]

/-- Keep the base in the third space of the original triangle. -/
abbrev strictSphereBase (i : ℕ) : liftedSphere p q i ⟶ Z :=
  liftedSphereLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X ≫ p ≫ q

abbrev strictEquatorBase (i : ℕ) : liftedEquatorOver p q i ⟶ Z :=
  liftedEquatorOverLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X ≫ p ≫ q

private theorem strictSphereBase_eq (i : ℕ) :
    strictSphereBase p q i = pullback.snd _ _ ≫ normalizedBase q (Sphere i) := by
  let c := strictSourcePullbackComparison p q i
  have h := Over.w c
  change c.left ≫ pullback.snd (normalizedSphereEvaluation q i) p =
    liftedSphereLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X at h
  rw [strictSphereBase, ← Category.assoc (liftedSphereLastEvaluation p q i), ← h,
    Category.assoc, ← pullback.condition_assoc, ← Category.assoc c.left,
    strictSourcePullbackComparison_sphere, Category.assoc,
    show normalizedSphereEvaluation q i ≫ q = normalizedBase q (Sphere i) from
      relativeEvaluation_base q (SSet.const (boundaryLastVertex (i + 1)))]

private theorem strictEquatorBase_eq (i : ℕ) :
    strictEquatorBase p q i = pullback.snd _ _ ≫ normalizedBase q (Upper i) := by
  let b : (Δ[0] : SSet.{u}) ⟶ Equator i := SSet.const (boundaryLastVertex i)
  have h : liftedEquatorOverLastEvaluation p q i ≫ (ihom (Δ[0] : SSet.{u})).map p =
      pullback.snd _ _ ≫ relativeEvaluation q (b ≫ equatorUpper i) := by
    simp only [liftedEquatorOverLastEvaluation, relativeEvaluation, Category.assoc]
    rw [← (pre b).naturality, ← Category.assoc, pullback.condition]
    simp only [Category.assoc, pre_comp_app, b]
  have hn : pointCotensorNatIso.hom.app X ≫ p =
      (ihom (Δ[0] : SSet.{u})).map p ≫ pointCotensorNatIso.hom.app Y :=
    (pointCotensorNatIso.hom.naturality p).symm
  calc
    strictEquatorBase p q i =
        (liftedEquatorOverLastEvaluation p q i ≫ (ihom (Δ[0] : SSet.{u})).map p) ≫
          pointCotensorNatIso.hom.app Y ≫ q := by
      unfold strictEquatorBase
      simp only [Category.assoc, ← reassoc_of% hn]
    _ = _ := by rw [h, Category.assoc, relativeEvaluation_base]

theorem strictSphereFamily_base (i : ℕ) (m : T ⟶ liftedSphere p q i) :
    strictSphereFamily p q i m ≫ q = snd (Sphere i) T ≫ m ≫ strictSphereBase p q i := by
  rw [strictSphereBase_eq, strictSphereFamily, ← Category.assoc m]
  simpa only [Category.assoc] using relativeFamily_base q (m ≫ pullback.snd _ _)

theorem strictLowerFamily_base (i : ℕ) (m : T ⟶ liftedSphere p q i) :
    strictLowerFamily p q i m ≫ (p ≫ q) = snd (Lower i) T ≫ m ≫ strictSphereBase p q i := by
  rw [← Category.assoc, strictLowerFamily_compatible, Category.assoc, strictSphereFamily_base,
    whiskerRight_snd_assoc]

theorem strictUpperFamily_base (i : ℕ) (m : T ⟶ liftedEquatorOver p q i) :
    strictUpperFamily p q i m ≫ q = snd (Upper i) T ≫ m ≫ strictEquatorBase p q i := by
  rw [strictEquatorBase_eq, strictUpperFamily, ← Category.assoc m]
  simpa only [Category.assoc] using relativeFamily_base q (m ≫ pullback.snd _ _)

theorem strictEquatorFamily_base (i : ℕ) (m : T ⟶ liftedEquatorOver p q i) :
    strictEquatorFamily p q i m ≫ (p ≫ q) = snd (Equator i) T ≫ m ≫ strictEquatorBase p q i := by
  rw [← Category.assoc, strictEquatorFamily_compatible, Category.assoc, strictUpperFamily_base,
    whiskerRight_snd_assoc]

theorem strictBoundaryRestriction_base (i : ℕ) :
    (strictBoundaryRestriction p q i).left ≫ strictEquatorBase p q i = strictSphereBase p q i := by
  simp only [strictBoundaryRestriction, strictEquatorBase, strictSphereBase, Over.homMk_left,
    ← Category.assoc _ (liftedEquatorOverLastEvaluation p q i), restrictionOver_lastEvaluation]

end

end HigherToposTheory.RelativeHomotopyBoundary
