module

public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
public import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct

/-!
# Maps out of a left fibration

The dependent product of a constant Kan target along a left fibration
is a right fibration. A section over a probe is a map into the target
from the pulled-back total space. This identification uses the chosen
pullback projections and commutes with restriction of probes.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open SSet.modelCategoryQuillen
open scoped Simplicial MonoidalCategory MonoidalCategory.Arrow CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- The adjunction for actual pullback along `p` followed by taking the
total simplicial set. Its right adjoint sends `Y` to the dependent
product of the constant target `E × Y` over `E`. -/
def mappingRightAdjunction {E S : SSet.{u}} (p : E ⟶ S) :
    Over.pullback p ⋙ Over.forget E ⊣
      Over.star E ⋙ @Functor.rightAdjoint _ _ _ _ (Over.pullback p) (simplicialSlicePullback_isLeftAdjoint p) :=
  letI := simplicialSlicePullback_isLeftAdjoint p
  (Adjunction.ofIsLeftAdjoint (Over.pullback p)).comp (Over.forgetAdjStar E)

/-- The object whose sections are maps from pulled-back total spaces to `Y`. -/
abbrev mappingRightFibration {E S : SSet.{u}} (p : E ⟶ S) (Y : SSet.{u}) : Over S :=
  letI := simplicialSlicePullback_isLeftAdjoint p
  (Over.pullback p).rightAdjoint.obj ((Over.star E).obj Y)

private abbrev mappingRightHomEquiv {E S : SSet.{u}} (p : E ⟶ S) (A : Over S) (Y : SSet.{u}) :
    (((Over.pullback p).obj A).left ⟶ Y) ≃ (A ⟶ mappingRightFibration p Y) :=
  (mappingRightAdjunction p).homEquiv A Y

set_option backward.isDefEq.respectTransparency false in
/-- For Kan `Y`, maps into `Y` from the fibres of a left fibration form
a right fibration over the same base. -/
theorem rightFibrations_mappingRightFibration {E S Y : SSet.{u}} [Y.KanComplex] (p : E ⟶ S)
    (hp : leftFibrations p) : rightFibrations (mappingRightFibration p Y).hom := by
  intro U V i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let k : Over.mk (i ≫ b) ⟶ Over.mk b := Over.homMk i rfl
  let f : Over.mk (i ≫ b) ⟶ mappingRightFibration p Y := Over.homMk a sq.w
  let u := (mappingRightHomEquiv p _ Y).symm f
  have ha := rightAnodyneExtensions_le_anodyneExtensions _
    (smoothMaps_of_leftFibrations hp k (rightHornInclusions.le_llp_rlp i hi))
  let q := SSet.stdSimplex.isTerminalObj₀.from Y
  have hq : Fibration q := (isFibrant_iff_of_isTerminal q SSet.stdSimplex.isTerminalObj₀).1 inferInstance
  let liftSq : CommSq u ((Over.pullback p).map k).left q (SSet.stdSimplex.isTerminalObj₀.from _) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨r⟩ := (ha _ ((SSet.modelCategoryQuillen.fibration_iff _).1 hq)).sq_hasLift liftSq |>.exists_lift
  let g := mappingRightHomEquiv p _ Y r.l
  have hg : k ≫ g = f := by
    exact ((mappingRightAdjunction p).homEquiv_naturality_left k r.l).symm.trans
      ((congrArg (mappingRightHomEquiv p _ Y) r.fac_left).trans (Equiv.apply_symm_apply _ _))
  exact CommSq.HasLift.mk' ⟨g.left, congrArg Over.Hom.left hg, Over.w g⟩

/-- For a map of diagrams over a base, its pullback and the projections to
the original diagrams form a pullback square. -/
theorem isPullback_overPullbackMap {E S : SSet.{u}} (p : E ⟶ S)
    {A B : Over S} (i : A ⟶ B) :
    IsPullback ((Over.pullback p).map i).left (pullback.fst A.hom p)
      (pullback.fst B.hom p) i.left := by
  apply IsPullback.flip
  apply IsPullback.of_bot _ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback B.hom p)
  change IsPullback _ (((Over.pullback p).map i).left ≫ pullback.snd B.hom p) _ _
  rw [show _ ≫ pullback.snd B.hom p = pullback.snd A.hom p from Over.w _]
  rw [Over.w i]
  exact IsPullback.of_hasPullback A.hom p

private abbrev parameterProbe {A S : SSet.{u}} (a : A ⟶ S) (T : SSet.{u}) :=
  Over.mk (fst A T ≫ a)

set_option backward.isDefEq.respectTransparency false in
private def parameterPullbackInv {A E S : SSet.{u}} (a : A ⟶ S) (p : E ⟶ S) (T : SSet.{u}) :
    pullback a p ⊗ T ⟶ pullback (fst A T ≫ a) p :=
  pullback.lift (lift (fst (pullback a p) T ≫ pullback.fst a p) (snd _ _))
    (fst _ _ ≫ pullback.snd a p) (by
      rw [lift_fst_assoc, Category.assoc, pullback.condition, ← Category.assoc])

@[reassoc]
private theorem parameterPullbackInv_fst {A E S : SSet.{u}} (a : A ⟶ S) (p : E ⟶ S) (T : SSet.{u}) :
    parameterPullbackInv a p T ≫ pullback.fst (fst A T ≫ a) p =
      lift (fst (pullback a p) T ≫ pullback.fst a p) (snd _ _) :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem parameterPullbackInv_snd {A E S : SSet.{u}} (a : A ⟶ S) (p : E ⟶ S) (T : SSet.{u}) :
    parameterPullbackInv a p T ≫ pullback.snd (fst A T ≫ a) p = fst _ _ ≫ pullback.snd a p :=
  pullback.lift_snd _ _ _

private def parameterPullbackHom {A E S : SSet.{u}} (a : A ⟶ S) (p : E ⟶ S) (T : SSet.{u}) :
    pullback (fst A T ≫ a) p ⟶ pullback a p ⊗ T :=
  lift (pullback.lift (pullback.fst (fst A T ≫ a) p ≫ fst A T) (pullback.snd (fst A T ≫ a) p)
    ((Category.assoc _ _ _).trans pullback.condition)) (pullback.fst (fst A T ≫ a) p ≫ snd A T)

set_option backward.isDefEq.respectTransparency false in
private def parameterPullbackIso {A E S : SSet.{u}} (a : A ⟶ S) (p : E ⟶ S) (T : SSet.{u}) :
    pullback (fst A T ≫ a) p ≅ pullback a p ⊗ T where
  hom := parameterPullbackHom a p T
  inv := parameterPullbackInv a p T
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, parameterPullbackInv_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp [parameterPullbackHom]
      · simp [parameterPullbackHom]
    · simp [parameterPullbackHom, Category.assoc, parameterPullbackInv_snd]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, parameterPullbackHom, lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · simp [Category.assoc, parameterPullbackInv_fst_assoc]
      · simp [Category.assoc, parameterPullbackInv_snd]
    · simp [parameterPullbackHom, parameterPullbackInv_fst_assoc]

private def parameterProbeMap {A B S T U : SSet.{u}} {a : A ⟶ S} {b : B ⟶ S}
    (i : A ⟶ B) (hi : i ≫ b = a) (k : T ⟶ U) :
    parameterProbe a T ⟶ parameterProbe b U :=
  Over.homMk (i ⊗ₘ k) (by
    change (i ⊗ₘ k) ≫ fst B U ≫ b = fst A T ≫ a
    rw [tensorHom_fst_assoc, hi])

private abbrev fiberRestriction {A B E S : SSet.{u}} (p : E ⟶ S)
    {a : A ⟶ S} {b : B ⟶ S} (i : A ⟶ B) (hi : i ≫ b = a) :
    pullback a p ⟶ pullback b p :=
  ((Over.pullback p).map (Over.homMk i hi : Over.mk a ⟶ Over.mk b)).left

set_option backward.isDefEq.respectTransparency false in
private theorem parameterPullbackIso_naturality {A B E S T U : SSet.{u}} (p : E ⟶ S)
    {a : A ⟶ S} {b : B ⟶ S} (i : A ⟶ B) (hi : i ≫ b = a) (k : T ⟶ U) :
    (parameterPullbackIso a p T).inv ≫ ((Over.pullback p).map (parameterProbeMap i hi k)).left =
      (fiberRestriction p i hi ⊗ₘ k) ≫ (parameterPullbackIso b p U).inv := by
  apply pullback.hom_ext
  · change (parameterPullbackInv a p T ≫ _) ≫ _ = (_ ≫ parameterPullbackInv b p U) ≫ _
    simp only [Category.assoc, Over.pullback_map_left, parameterProbeMap,
      Over.homMk_left, pullback.lift_fst]
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc, parameterProbe, parameterPullbackInv_fst_assoc]
    · simp [Category.assoc, parameterProbe, parameterPullbackInv_fst_assoc]
  · change (parameterPullbackInv a p T ≫ _) ≫ _ = (_ ≫ parameterPullbackInv b p U) ≫ _
    simp [Category.assoc, parameterPullbackInv_snd, Over.pullback_map_left, fiberRestriction]

private def sectionProbeEquiv {A S : SSet.{u}} (a : A ⟶ S) (R : Over S) (T : SSet.{u}) :
    (T ⟶ sectionSpace R.hom a) ≃ (parameterProbe a T ⟶ R) :=
  (sectionSpaceHomEquiv R.hom a T).trans
    { toFun := fun f ↦ Over.homMk f.val f.property
      invFun := fun f ↦ ⟨f.left, f.w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Over.OverMorphism.ext rfl }

set_option backward.isDefEq.respectTransparency false in
private theorem sectionProbeEquiv_naturality {A B S T U : SSet.{u}} (R : Over S)
    {a : A ⟶ S} {b : B ⟶ S} (i : A ⟶ B) (hi : i ≫ b = a) (k : T ⟶ U)
    (f : U ⟶ sectionSpace R.hom b) :
    sectionProbeEquiv a R T (k ≫ f ≫ sectionSpaceRestriction i R.hom b ≫
      eqToHom (congrArg (sectionSpace R.hom) hi)) =
      parameterProbeMap i hi k ≫ sectionProbeEquiv b R U f := by
  subst a
  apply Over.OverMorphism.ext
  change (sectionSpaceHomEquiv R.hom (i ≫ b) T
      (k ≫ f ≫ sectionSpaceRestriction i R.hom b ≫ 𝟙 _)).val =
    (i ⊗ₘ k) ≫ (sectionSpaceHomEquiv R.hom b U f).val
  rw [Category.comp_id, sectionSpaceHomEquiv_comp_parameter, sectionSpaceHomEquiv_comp_restriction,
    ← Category.assoc, tensorHom_def']

/-- The exact correspondence between section families over a probe and
maps out of the pulled-back total simplicial set. -/
def mappingRightSectionHomEquiv {A E S : SSet.{u}} (p : E ⟶ S) (Y : SSet.{u}) (a : A ⟶ S) (T : SSet.{u}) :
    (T ⟶ sectionSpace (mappingRightFibration p Y).hom a) ≃ (pullback a p ⊗ T ⟶ Y) :=
  (sectionProbeEquiv a (mappingRightFibration p Y) T).trans
    ((mappingRightHomEquiv p (parameterProbe a T) Y).symm.trans ((parameterPullbackIso a p T).homCongr (Iso.refl Y)))

set_option backward.isDefEq.respectTransparency false in
theorem mappingRightSectionHomEquiv_naturality {A B E S Y T U : SSet.{u}} (p : E ⟶ S)
    {a : A ⟶ S} {b : B ⟶ S} (i : A ⟶ B) (hi : i ≫ b = a) (k : T ⟶ U)
    (f : U ⟶ sectionSpace (mappingRightFibration p Y).hom b) :
    mappingRightSectionHomEquiv p Y a T (k ≫ f ≫ sectionSpaceRestriction i (mappingRightFibration p Y).hom b ≫
      eqToHom (congrArg (sectionSpace (mappingRightFibration p Y).hom) hi)) =
      (((Over.pullback p).map (Over.homMk i hi : Over.mk a ⟶ Over.mk b)).left ⊗ₘ k) ≫
        mappingRightSectionHomEquiv p Y b U f := by
  let R := mappingRightFibration p Y
  let q := (mappingRightHomEquiv p _ Y).symm (sectionProbeEquiv b R U f)
  change (parameterPullbackIso a p T).inv ≫ (mappingRightHomEquiv p _ Y).symm
      (sectionProbeEquiv a R T (k ≫ f ≫ sectionSpaceRestriction i _ b ≫ eqToHom _)) ≫ 𝟙 _ =
    (fiberRestriction p i hi ⊗ₘ k) ≫ (parameterPullbackIso b p U).inv ≫ q ≫ 𝟙 _
  rw [sectionProbeEquiv_naturality R i hi k f]
  rw [show (mappingRightHomEquiv p _ Y).symm (parameterProbeMap i hi k ≫ sectionProbeEquiv b R U f) =
    ((Over.pullback p).map (parameterProbeMap i hi k)).left ≫ q from
    (mappingRightAdjunction p).homEquiv_naturality_left_symm (parameterProbeMap i hi k) (sectionProbeEquiv b R U f)]
  change _ ≫ ((Over.pullback p).map (parameterProbeMap i hi k)).left ≫ q ≫ 𝟙 _ = _
  rw [← Category.assoc (parameterPullbackIso a p T).inv, parameterPullbackIso_naturality, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem mappingRightSectionHomEquiv_parameter {A E S Y T U : SSet.{u}}
    (p : E ⟶ S) (a : A ⟶ S) (k : T ⟶ U)
    (f : U ⟶ sectionSpace (mappingRightFibration p Y).hom a) :
    mappingRightSectionHomEquiv p Y a T (k ≫ f) =
      pullback a p ◁ k ≫ mappingRightSectionHomEquiv p Y a U f := by
  let m := parameterProbeMap (𝟙 A) (Category.id_comp a) k
  let R := mappingRightFibration p Y
  have h₁ : sectionProbeEquiv a R T (k ≫ f) = m ≫ sectionProbeEquiv a R U f := by
    apply Over.OverMorphism.ext
    change (sectionSpaceHomEquiv R.hom a T (k ≫ f)).val =
      (𝟙 A ⊗ₘ k) ≫ (sectionSpaceHomEquiv R.hom a U f).val
    rw [id_tensorHom, sectionSpaceHomEquiv_comp_parameter]
  have h₂ : fiberRestriction p (𝟙 A) (Category.id_comp a) = 𝟙 _ := by
    unfold fiberRestriction
    rw [show (Over.homMk (𝟙 A) (Category.id_comp a) : Over.mk a ⟶ Over.mk a) = 𝟙 _ from
      Over.OverMorphism.ext rfl, CategoryTheory.Functor.map_id]
    rfl
  have h₃ := parameterPullbackIso_naturality p (𝟙 A) (Category.id_comp a) k
  rw [h₂, id_tensorHom] at h₃
  let g := (mappingRightHomEquiv p _ Y).symm (sectionProbeEquiv a R U f)
  have h₄ : (mappingRightHomEquiv p _ Y).symm (m ≫ sectionProbeEquiv a R U f) =
      ((Over.pullback p).map m).left ≫ g :=
    (mappingRightAdjunction p).homEquiv_naturality_left_symm m _
  change (parameterPullbackIso a p T).inv ≫ (mappingRightHomEquiv p _ Y).symm
    (sectionProbeEquiv a R T (k ≫ f)) ≫ 𝟙 _ = _ ≫ (parameterPullbackIso a p U).inv ≫ g ≫ 𝟙 _
  rw [h₁, h₄]
  simp only [Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) h₃).trans (Category.assoc _ _ _))

private abbrev curriedMappingSectionEquiv {A E S : SSet.{u}} (p : E ⟶ S) (Y : SSet.{u}) (a : A ⟶ S)
    (T : SSet.{u}) :=
  (mappingRightSectionHomEquiv p Y a T).trans ((ihom.adjunction (pullback a p)).homEquiv T Y)

private theorem curriedMappingSectionEquiv_parameter {A E S Y T U : SSet.{u}} (p : E ⟶ S) (a : A ⟶ S)
    (k : T ⟶ U) (f : U ⟶ sectionSpace (mappingRightFibration p Y).hom a) :
    curriedMappingSectionEquiv p Y a T (k ≫ f) = k ≫ curriedMappingSectionEquiv p Y a U f := by
  change curry (mappingRightSectionHomEquiv p Y a T (k ≫ f)) =
    k ≫ curry (mappingRightSectionHomEquiv p Y a U f)
  rw [mappingRightSectionHomEquiv_parameter, curry_natural_left]

/-- The section space over a probe is the internal Hom out of the
actual pulled-back total space. -/
def mappingRightSectionIso {A E S : SSet.{u}} (p : E ⟶ S) (Y : SSet.{u}) (a : A ⟶ S) :
    sectionSpace (mappingRightFibration p Y).hom a ≅ (ihom (pullback a p)).obj Y := by
  let U := sectionSpace (mappingRightFibration p Y).hom a
  let V := (ihom (pullback a p)).obj Y
  let e T := curriedMappingSectionEquiv p Y a T
  let f := e U (𝟙 U)
  let g := (e V).symm (𝟙 V)
  refine ⟨f, g, ?_, ?_⟩
  · apply (e U).injective
    rw [curriedMappingSectionEquiv_parameter, show e V g = 𝟙 V from Equiv.apply_symm_apply _ _, Category.comp_id]
  · exact (curriedMappingSectionEquiv_parameter p a g (𝟙 U)).symm.trans
      ((congrArg (e V) (Category.comp_id g)).trans (Equiv.apply_symm_apply _ _))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem mappingRightSectionIso_restriction {A B E S : SSet.{u}} (p : E ⟶ S) (Y : SSet.{u})
    (b : B ⟶ S) (i : A ⟶ B) :
    sectionSpaceRestriction i (mappingRightFibration p Y).hom b ≫ (mappingRightSectionIso p Y (i ≫ b)).hom =
      (mappingRightSectionIso p Y b).hom ≫
        (pre (((Over.pullback p).map (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b)).left)).app Y := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app]
  let k := sectionSpaceRestriction i (mappingRightFibration p Y).hom b
  let T := sectionSpace (mappingRightFibration p Y).hom b
  let U := sectionSpace (mappingRightFibration p Y).hom (i ≫ b)
  change pullback (i ≫ b) p ◁ k ≫ uncurry (curry (mappingRightSectionHomEquiv p Y (i ≫ b) U (𝟙 U))) =
    fiberRestriction p i rfl ▷ T ≫ uncurry (curry (mappingRightSectionHomEquiv p Y b T (𝟙 T)))
  rw [uncurry_curry, uncurry_curry, ← mappingRightSectionHomEquiv_parameter]
  rw [show k ≫ 𝟙 U = k from Category.comp_id k]
  simpa only [Category.id_comp, eqToHom_refl, Category.comp_id, tensorHom_id] using
    mappingRightSectionHomEquiv_naturality p i rfl (𝟙 T) (𝟙 T)

/-- The actual vertex fibre consists of maps from the actual fibre of
the original simplicial map into the specified target. -/
def mappingRightFibrationFiberIso {E S : SSet.{u}} (p : E ⟶ S) (Y : SSet.{u})
    (y : (Δ[0] : SSet.{u}) ⟶ S) :
    pullback (mappingRightFibration p Y).hom y ≅ (ihom (pullback y p)).obj Y :=
  (pointSectionSpaceIso (mappingRightFibration p Y).hom y).symm ≪≫ mappingRightSectionIso p Y y

/-- A family in a strict fibre and a family in the lifted fibre of the
original projection together map into the pullback of the original diagram. -/
def mappingRightFiberFamily {A E S T : SSet.{u}} (p : E ⟶ S) (a : A ⟶ S)
    (v : (Δ[0] : SSet.{u}) ⟶ S) (b : T ⟶ pullback a v) :
    pullback v p ⊗ T ⟶ pullback a p :=
  pullback.lift (snd _ _ ≫ b ≫ pullback.fst a v) (fst _ _ ≫ pullback.snd v p) (by
    have h : snd (pullback v p) T ≫ b ≫ pullback.snd a v =
        fst (pullback v p) T ≫ pullback.fst v p := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    calc
      (snd _ _ ≫ b ≫ pullback.fst a v) ≫ a =
          (snd _ _ ≫ b ≫ pullback.snd a v) ≫ v := by simp only [Category.assoc, pullback.condition]
      _ = (fst _ _ ≫ pullback.fst v p) ≫ v := congrArg (· ≫ v) h
      _ = (fst _ _ ≫ pullback.snd v p) ≫ p := by simp only [Category.assoc, pullback.condition])

/-- The base projection of a fibre family remembers the parameter's base point. -/
@[reassoc]
theorem mappingRightFiberFamily_fst {A E S T : SSet.{u}} (p : E ⟶ S) (a : A ⟶ S)
    (v : (Δ[0] : SSet.{u}) ⟶ S) (b : T ⟶ pullback a v) :
    mappingRightFiberFamily p a v b ≫ pullback.fst a p = snd _ _ ≫ b ≫ pullback.fst a v :=
  pullback.lift_fst _ _ _

/-- The total-space projection of a fibre family remembers its fibre value. -/
@[reassoc]
theorem mappingRightFiberFamily_snd {A E S T : SSet.{u}} (p : E ⟶ S) (a : A ⟶ S)
    (v : (Δ[0] : SSet.{u}) ⟶ S) (b : T ⟶ pullback a v) :
    mappingRightFiberFamily p a v b ≫ pullback.snd a p = fst _ _ ≫ pullback.snd v p :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem pointSectionProbe_eval {S T : SSet.{u}} (R : Over S)
    (v : (Δ[0] : SSet.{u}) ⟶ S) (f : T ⟶ pullback R.hom v) :
    (sectionProbeEquiv v R T (f ≫ (pointSectionSpaceIso R.hom v).inv)).left =
      snd _ _ ≫ f ≫ pullback.fst R.hom v := by
  let z := f ≫ (pointSectionSpaceIso R.hom v).inv
  let s := z ≫ pullback.fst ((ihom (Δ[0] : SSet.{u})).map R.hom) (functionSpaceDiagramPoint v)
  change uncurry s = _
  have he : z ≫ (pointSectionSpaceIso R.hom v).hom ≫ pullback.fst R.hom v =
      s ≫ pointCotensorNatIso.hom.app R.left := by
    rw [pointSectionSpaceIso_hom_fst, ← Category.assoc]
  have ht : snd (Δ[0] : SSet.{u}) T ≫ s ≫ lift
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) = Δ[0] ◁ s := by
    apply CartesianMonoidalCategory.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  simp only [uncurry_eq, ← ht, Category.assoc, ← pointCotensorNatIso_hom_app,
    ← he, z, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Uncurrying the actual map on strict fibres is restriction of the total
adjoint along the family in the pullback. -/
theorem mappingRightFibrationFiberIso_uncurry {A E S Y T : SSet.{u}}
    (p : E ⟶ S) (a : A ⟶ S) (v : (Δ[0] : SSet.{u}) ⟶ S)
    (f : Over.mk a ⟶ mappingRightFibration p Y) (b : T ⟶ pullback a v) :
    uncurry (b ≫ vertexFiberMap a (mappingRightFibration p Y).hom f.left f.w v ≫
      (mappingRightFibrationFiberIso p Y v).hom) =
    mappingRightFiberFamily p a v b ≫ ((mappingRightAdjunction p).homEquiv (Over.mk a) Y).symm f := by
  let R := mappingRightFibration p Y
  let m : parameterProbe v T ⟶ Over.mk a :=
    Over.homMk (snd _ _ ≫ b ≫ pullback.fst a v) (by
      change snd _ _ ≫ b ≫ pullback.fst a v ≫ a = fst _ _ ≫ v
      rw [pullback.condition, ← Category.assoc (snd _ _) b, ← Category.assoc _ (pullback.snd a v)]
      congr 1
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let k := b ≫ vertexFiberMap a R.hom f.left f.w v ≫ (pointSectionSpaceIso R.hom v).inv
  have hk : sectionProbeEquiv v R T k = m ≫ f := by
    apply Over.OverMorphism.ext
    change (sectionProbeEquiv v R T (b ≫ vertexFiberMap a R.hom f.left f.w v ≫
      (pointSectionSpaceIso R.hom v).inv)).left = _
    rw [← Category.assoc b, pointSectionProbe_eval]
    change _ = (snd _ _ ≫ b ≫ pullback.fst a v) ≫ f.left
    simp only [Category.assoc, vertexFiberMap, pullback.lift_fst]
  have hfamily : (parameterPullbackIso v p T).inv ≫ ((Over.pullback p).map m).left =
      mappingRightFiberFamily p a v b := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst]
      change parameterPullbackInv v p T ≫ pullback.fst (fst Δ[0] T ≫ v) p ≫
          (snd Δ[0] T ≫ b ≫ pullback.fst a v) =
        mappingRightFiberFamily p a v b ≫ pullback.fst a p
      rw [parameterPullbackInv_fst_assoc, lift_snd_assoc, mappingRightFiberFamily, pullback.lift_fst]
    · simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd]
      change parameterPullbackInv v p T ≫ pullback.snd (fst Δ[0] T ≫ v) p =
        mappingRightFiberFamily p a v b ≫ pullback.snd a p
      rw [parameterPullbackInv_snd, mappingRightFiberFamily, pullback.lift_snd]
  change uncurry (k ≫ (mappingRightSectionIso p Y v).hom) = _
  have h := curriedMappingSectionEquiv_parameter p v k (𝟙 (sectionSpace R.hom v))
  rw [Category.comp_id] at h
  change curry (mappingRightSectionHomEquiv p Y v T k) =
    k ≫ (mappingRightSectionIso p Y v).hom at h
  rw [← h, uncurry_curry]
  change (parameterPullbackIso v p T).inv ≫
      ((mappingRightAdjunction p).homEquiv (parameterProbe v T) Y).symm
        (sectionProbeEquiv v R T k) ≫ 𝟙 _ = _
  rw [hk, Category.comp_id, Adjunction.homEquiv_naturality_left_symm, ← Category.assoc]
  exact congrArg (· ≫ ((mappingRightAdjunction p).homEquiv (Over.mk a) Y).symm f) hfamily

private theorem rlp_monomorphisms_pre_of_anodyne {A B Y : SSet.{u}} [Y.KanComplex]
    (f : A ⟶ B) (hf : anodyneExtensions f) :
    (monomorphisms SSet.{u}).rlp ((pre f).app Y) := by
  intro T U i hi
  let : Mono i := hi
  apply (MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff (f := f) (g := i)
    (X := Y) SSet.stdSimplex.isTerminalObj₀.{u}).1
  have h : anodyneExtensions (Arrow.mk f □ Arrow.mk i).hom :=
    anodyneExtensions_pushoutObjObjι' (Functor.PushoutObjObj.ofHasPushout (curriedTensor _) f i) hf
  let q := SSet.stdSimplex.isTerminalObj₀.from Y
  have hq : Fibration q := (isFibrant_iff_of_isTerminal q SSet.stdSimplex.isTerminalObj₀).1 inferInstance
  exact h _ ((SSet.modelCategoryQuillen.fibration_iff _).1 hq)

/-- Restriction is a trivial Kan fibration when the map on the
pulled-back total simplicial sets is anodyne and the target is Kan. -/
theorem rlp_monomorphisms_mappingRightSectionRestriction {A B E S Y : SSet.{u}} [Y.KanComplex]
    (p : E ⟶ S) (b : B ⟶ S) (i : A ⟶ B)
    (hi : anodyneExtensions (((Over.pullback p).map (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b)).left)) :
    (monomorphisms SSet.{u}).rlp (sectionSpaceRestriction i (mappingRightFibration p Y).hom b) :=
  ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (mappingRightSectionIso p Y b) (mappingRightSectionIso p Y (i ≫ b))
      (mappingRightSectionIso_restriction p Y b i).symm)).2 (rlp_monomorphisms_pre_of_anodyne _ hi)

end

end HigherToposTheory
