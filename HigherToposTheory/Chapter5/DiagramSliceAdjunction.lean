module

public import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
public import HigherToposTheory.Chapter2.RelativeOvercategories
public import HigherToposTheory.Chapter4.FatOvercategory
public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter5.CocartesianParametrizedOvercategories
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter5.AdjunctionComposition
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionIntervalStrictification
import HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.CartesianCocartesianAdjoints
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import HigherToposTheory.Chapter5.CocartesianCylinderComposition
import all HigherToposTheory.Chapter5.CocartesianParametrizedOvercategories
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import all HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.ArrowPullbacks
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.RightConeAnodyne

/-!
# Adjunctions on diagram overcategories

[HTT Lemma 5.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=372),
April 2017, printed pp. 354–355 and 358–359. Suppose `F ⊣ G` is an adjunction of
quasicategories `C ⇄ D` whose source `C` has pullbacks and `K`-indexed limits, and let
`h : K ⊗ Δ[1] ⟶ D` be a cylinder from `p₀ ≫ F` to `p₁` for maps `p₀ : K ⟶ C` and
`p₁ : K ⟶ D`.
1. Postcomposition with `F` followed by slice change along `h` yields a functor
   `C_{/p₀} ⟶ D_{/p₁}` with a right adjoint `g`.
2. Up to homotopy, `g` factors as postcomposition `D_{/p₁} ⟶ C_{/p₁ ≫ G}` with `G`
   followed by a right adjoint to slice change along an adjoint cylinder
   `h' : K ⊗ Δ[1] ⟶ C` from `p₀` to `p₁ ≫ G`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open HigherToposTheory.AssociatedRelativeOvercategory
open HigherToposTheory.CocartesianParametrizedOvercategories
open LeanFormalizations.Quasicategories
  (arrowEndpoint arrowEndpoint_postcomp curry_arrowEndpoint leftCylinderEndpoint
   leftAnodyneExtensions leftAnodyneExtensions_initialEndpoint
   leftAnodyneExtensions_initialCylinderEndpoint leftAnodyneExtensions_simplicialJoinInl_point
   functionSpaceIsoClass_eq_of_coherentCylinder IsFinal)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

namespace DiagramSliceAdjunction

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I : SSet.{u} := Δ[1]
private abbrev P : SSet.{u} := Δ[0]

/-! ### Section 1: Change-of-diagram functors on fat and join slices -/

/-- A chosen section of the trivial Kan fibration `fatOvercategory h ⟶ fatOvercategory (face K 0 ≫ h)`
for a cylinder `h : K ⊗ Δ[1] ⟶ D` in a quasicategory `D`. -/
def fatSliceChangeSection {K D : SSet.{u}} [D.Quasicategory] (h : K ⊗ Δ[1] ⟶ D) :
    fatOvercategory (face K 0 ≫ h) ⟶ fatOvercategory h :=
  (SSet.exists_coherentSection_of_rlp_monomorphisms (productRestriction_zero_rlp h)).choose

theorem fatSliceChangeSection_spec {K D : SSet.{u}} [D.Quasicategory] (h : K ⊗ Δ[1] ⟶ D) :
    fatSliceChangeSection h ≫ productRestriction h 0 = 𝟙 _ :=
  (SSet.exists_coherentSection_of_rlp_monomorphisms (productRestriction_zero_rlp h)).choose_spec.choose_spec.1

/-- Change of diagram `fatOvercategory (face K 0 ≫ h) ⟶ fatOvercategory (face K 1 ≫ h)`
along a cylinder `h : K ⊗ Δ[1] ⟶ D`, formed by taking a section of the source restriction
followed by target restriction. -/
@[expose]
def fatSliceChange {K D : SSet.{u}} [D.Quasicategory] (h : K ⊗ Δ[1] ⟶ D) :
    fatOvercategory (face K 0 ≫ h) ⟶ fatOvercategory (face K 1 ≫ h) :=
  fatSliceChangeSection h ≫ productRestriction h 1

theorem areHomotopic_fatSliceChange_of_section {K D : SSet.{u}} [D.Quasicategory]
    (h : K ⊗ Δ[1] ⟶ D) {s : fatOvercategory (face K 0 ≫ h) ⟶ fatOvercategory h}
    (hs : s ≫ productRestriction h 0 = 𝟙 _) :
    AreHomotopic (s ≫ productRestriction h 1) (fatSliceChange h) := by
  let : (fatOvercategory (face K 1 ≫ h)).Quasicategory := quasicategory_fatOvercategory _
  obtain ⟨H, h0, h1, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (productRestriction_zero_rlp h) hs (fatSliceChangeSection_spec h)
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder
      (H ≫ productRestriction h 1)
      (by rw [← Category.assoc, h0]) (by rw [← Category.assoc, h1]; rfl))

private theorem rlp_simplicialOvercategoryRestrict_face_zero {K D : SSet.{u}} [D.Quasicategory]
    (h : K ⊗ Δ[1] ⟶ D) :
    (monomorphisms SSet.{u}).rlp (simplicialOvercategoryRestrict (face K 0) (rfl : face K 0 ≫ h = _)) := by
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (face K 0) (leftAnodyneExtensions_initialCylinderEndpoint K) rfl

/-- A chosen section of the trivial Kan fibration
`simplicialOvercategory h ⟶ simplicialOvercategory (face K 0 ≫ h)`. -/
def sliceChangeSection {K D : SSet.{u}} [D.Quasicategory] (h : K ⊗ Δ[1] ⟶ D) :
    simplicialOvercategory (face K 0 ≫ h) ⟶ simplicialOvercategory h :=
  (SSet.exists_coherentSection_of_rlp_monomorphisms
    (rlp_simplicialOvercategoryRestrict_face_zero h)).choose

theorem sliceChangeSection_spec {K D : SSet.{u}} [D.Quasicategory] (h : K ⊗ Δ[1] ⟶ D) :
    sliceChangeSection h ≫ simplicialOvercategoryRestrict (face K 0) rfl = 𝟙 _ :=
  (SSet.exists_coherentSection_of_rlp_monomorphisms
    (rlp_simplicialOvercategoryRestrict_face_zero h)).choose_spec.choose_spec.1

/-- Change of diagram `C_{/h₀} ⟶ C_{/h₁}` on join overcategories along a cylinder
`h : K ⊗ Δ[1] ⟶ D`. -/
@[expose]
def sliceChange {K D : SSet.{u}} [D.Quasicategory] (h : K ⊗ Δ[1] ⟶ D) :
    simplicialOvercategory (face K 0 ≫ h) ⟶ simplicialOvercategory (face K 1 ≫ h) :=
  sliceChangeSection h ≫ simplicialOvercategoryRestrict (face K 1) rfl

theorem areHomotopic_sliceChange_of_section {K D : SSet.{u}} [D.Quasicategory]
    (h : K ⊗ Δ[1] ⟶ D) {s : simplicialOvercategory (face K 0 ≫ h) ⟶ simplicialOvercategory h}
    (hs : s ≫ simplicialOvercategoryRestrict (face K 0) rfl = 𝟙 _) :
    AreHomotopic (s ≫ simplicialOvercategoryRestrict (face K 1) rfl) (sliceChange h) := by
  let : (simplicialOvercategory (face K 1 ≫ h)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨H, h0, h1, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (rlp_simplicialOvercategoryRestrict_face_zero h) hs (sliceChangeSection_spec h)
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder
      (H ≫ simplicialOvercategoryRestrict (face K 1) rfl)
      (by rw [← Category.assoc, h0]) (by rw [← Category.assoc, h1]; rfl))

private theorem fatOvercategoryComparison_restrict {A B D : SSet.{u}} {p : B ⟶ D} {r : A ⟶ D}
    (i : A ⟶ B) (hi : i ≫ p = r) :
    simplicialOvercategoryRestrict i hi ≫ fatOvercategoryComparison r =
      fatOvercategoryComparison p ≫ fatOvercategoryChange p i (𝟙 D) (by rw [Category.comp_id, hi]) := by
  apply (fatOvercategoryHomEquiv r _).injective
  apply Subtype.ext
  rw [fatOvercategoryHomEquiv_comparison, fatOvercategoryHomEquiv_change,
    show (fatOvercategoryHomEquiv p _ (fatOvercategoryComparison p)).val =
      fatJoinComparison _ B ≫ (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val from by
      simpa only [Category.id_comp] using fatOvercategoryHomEquiv_comparison p (𝟙 _),
    Category.comp_id, ← Category.id_comp (simplicialOvercategoryRestrict i hi),
    simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (fatJoinComparison_naturality (𝟙 _) i).symm

private theorem fatOvercategoryComparison_postcomp {K C D : SSet.{u}} (p : K ⟶ C) (F : C ⟶ D) :
    simplicialOvercategoryPostcomp p F ≫ fatOvercategoryComparison (p ≫ F) =
      fatOvercategoryComparison p ≫ fatOvercategoryChange p (𝟙 K) F (Category.id_comp _) := by
  apply (fatOvercategoryHomEquiv (p ≫ F) _).injective
  apply Subtype.ext
  rw [fatOvercategoryHomEquiv_comparison, fatOvercategoryHomEquiv_change,
    show (fatOvercategoryHomEquiv p _ (fatOvercategoryComparison p)).val =
      fatJoinComparison _ K ≫ (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val from by
      simpa only [Category.id_comp] using fatOvercategoryHomEquiv_comparison p (𝟙 _),
    fatJoin.map_id, Category.id_comp, ← Category.id_comp (simplicialOvercategoryPostcomp p F),
    simplicialOvercategoryHomEquiv_postcomp, Category.assoc]

private theorem areHomotopic_sliceChange_comparison {K D : SSet.{u}} [D.Quasicategory]
    (h : K ⊗ Δ[1] ⟶ D) :
    AreHomotopic (sliceChange h ≫ fatOvercategoryComparison (face K 1 ≫ h))
      (fatOvercategoryComparison (face K 0 ≫ h) ≫ fatSliceChange h) := by
  let : (fatOvercategory (face K 1 ≫ h)).Quasicategory := quasicategory_fatOvercategory _
  have h0 : (sliceChangeSection h ≫ fatOvercategoryComparison h) ≫ productRestriction h 0 =
      fatOvercategoryComparison (face K 0 ≫ h) := by
    rw [Category.assoc, productRestriction, ← fatOvercategoryComparison_restrict (face K 0) rfl,
      ← Category.assoc, sliceChangeSection_spec, Category.id_comp]
  have h0' : (fatOvercategoryComparison (face K 0 ≫ h) ≫ fatSliceChangeSection h) ≫
      productRestriction h 0 = fatOvercategoryComparison (face K 0 ≫ h) := by
    rw [Category.assoc, fatSliceChangeSection_spec, Category.comp_id]
  obtain ⟨H, hH0, hH1, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (productRestriction_zero_rlp h) h0 h0'
  have h1 : sliceChange h ≫ fatOvercategoryComparison (face K 1 ≫ h) =
      (sliceChangeSection h ≫ fatOvercategoryComparison h) ≫ productRestriction h 1 := by
    rw [sliceChange, Category.assoc, fatOvercategoryComparison_restrict (face K 1) rfl,
      ← Category.assoc]
    rfl
  rw [h1]
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder
      (H ≫ productRestriction h 1)
      (by rw [← Category.assoc, hH0])
      (by rw [← Category.assoc, hH1, Category.assoc]; rfl))

private theorem simplicialOvercategoryRestrict_comp {A B D C : SSet.{u}}
    {p : D ⟶ C} {q : B ⟶ C} {r : A ⟶ C} (j : B ⟶ D) (hj : j ≫ p = q)
    (i : A ⟶ B) (hi : i ≫ q = r) :
    simplicialOvercategoryRestrict j hj ≫ simplicialOvercategoryRestrict i hi =
      simplicialOvercategoryRestrict (i ≫ j) (by rw [Category.assoc, hj, hi]) := by
  apply (simplicialOvercategoryHomEquiv r _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict j hj),
    simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict (i ≫ j) _),
    simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
  simp

/-! ### Section 2: Point-slice pullback adjunction along an edge -/

private def pointPairsIso {Z : SSet.{u}} (a : Z ⟶ I) :
    Z ≅ RelativeFatJoin.pairs (Over.mk a) (ParametrizedFatOvercategory.productOver P I) where
  hom := pullback.lift (𝟙 Z) (lift (stdSimplex.isTerminalObj₀.from Z) a) (by simp)
  inv := RelativeFatJoin.first (Over.mk a) (ParametrizedFatOvercategory.productOver P I)
  hom_inv_id := pullback.lift_fst _ _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, lift_snd]
        exact (pullback.condition :
          RelativeFatJoin.first (Over.mk a) (ParametrizedFatOvercategory.productOver P I) ≫ a =
          RelativeFatJoin.second (Over.mk a) (ParametrizedFatOvercategory.productOver P I) ≫ snd P I)

private def pointProductOvercategoryIsoArrowPullbackOver {C : SSet.{u}} (j : I ⟶ C) :
    ParametrizedFatOvercategory.overObj (snd C I) (productDiagram (snd P I ≫ j)) ≅
      Over.mk (pullback.snd (arrowEndpoint C 1) j) := by
  let j' : P ⊗ I ⟶ C := snd P I ≫ j
  let pj : P ⊗ I ⟶ C ⊗ I := productDiagram j'
  let X := ParametrizedFatOvercategory.overObj (snd C I) pj
  let Y := Over.mk (pullback.snd (arrowEndpoint C 1) j)
  let eX := ParametrizedFatOvercategory.homEquiv X.hom (snd C I) pj (lift_snd _ _) (𝟙 X)
  let cX : X.left ⊗ I ⟶ C :=
    ((pointPairsIso X.hom).hom ▷ I) ≫ RelativeFatJoin.middle _ _ ≫ eX.val.left ≫ fst C I
  have hcX₁ : face X.left 1 ≫ cX = X.hom ≫ j := by
    have hface : face X.left 1 ≫ ((pointPairsIso X.hom).hom ▷ I) =
        (pointPairsIso X.hom).hom ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [face, SSet.ι₁]
    dsimp only [cX]
    rw [← Category.assoc, hface, Category.assoc, RelativeFatJoin.ι₁_middle_assoc]
    have hprop := congrArg Over.Hom.left eX.property
    change RelativeFatJoin.inr _ _ ≫ eX.val.left = pj at hprop
    rw [← Category.assoc (RelativeFatJoin.inr _ _), hprop]
    dsimp only [pj, productDiagram, j', pointPairsIso]
    rw [lift_fst, RelativeFatJoin.second, pullback.lift_snd_assoc, ← Category.assoc, lift_snd]
  let αX : X.left ⟶ (ihom I).obj C := curry ((β_ I X.left).hom ≫ cX)
  have hαX₁ : αX ≫ arrowEndpoint C 1 = X.hom ≫ j := by
    rw [curry_arrowEndpoint, ← Category.assoc]
    simpa only [← hcX₁] using congrArg (· ≫ cX) (by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, face])
  let hom : X ⟶ Y := Over.homMk (pullback.lift αX X.hom hαX₁) (pullback.lift_snd _ _ _)
  let αY : Y.left ⟶ (ihom I).obj C := pullback.fst (arrowEndpoint C 1) j
  let cY : Y.left ⊗ I ⟶ C := (β_ Y.left I).hom ≫ uncurry αY
  have hcY₀ : SSet.ι₀ ≫ ((pointPairsIso Y.hom).inv ▷ I) ≫ cY =
      RelativeFatJoin.first _ _ ≫ (αY ≫ arrowEndpoint C 0) := by
    have h1 : SSet.ι₀ ≫ ((pointPairsIso Y.hom).inv ▷ I) =
        (pointPairsIso Y.hom).inv ≫ face Y.left 0 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, face]
    rw [← Category.assoc, h1, Category.assoc]
    have h2 : face Y.left 0 ≫ cY = αY ≫ arrowEndpoint C 0 := by
      dsimp only [cY]
      rw [arrowEndpoint, ← Category.assoc]
      have hb : face Y.left 0 ≫ (β_ Y.left I).hom = leftCylinderEndpoint 0 Y.left := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [face, leftCylinderEndpoint]
      rw [hb, uncurry_eq, ← Category.assoc]
      have hnat : leftCylinderEndpoint 0 Y.left ≫ (I ◁ αY) = αY ≫ leftCylinderEndpoint 0 _ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
      rw [hnat, Category.assoc]
    rw [h2]; rfl
  have hcY₁ : SSet.ι₁ ≫ ((pointPairsIso Y.hom).inv ▷ I) ≫ cY =
      RelativeFatJoin.second _ _ ≫ j' := by
    have h1 : SSet.ι₁ ≫ ((pointPairsIso Y.hom).inv ▷ I) =
        (pointPairsIso Y.hom).inv ≫ face Y.left 1 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, face]
    rw [← Category.assoc, h1, Category.assoc]
    have h2 : face Y.left 1 ≫ cY = Y.hom ≫ j := by
      dsimp only [cY]
      have hb : face Y.left 1 ≫ (β_ Y.left I).hom = leftCylinderEndpoint 1 Y.left := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [face, leftCylinderEndpoint]
      rw [← Category.assoc, hb, uncurry_eq, ← Category.assoc]
      have hnat : leftCylinderEndpoint 1 Y.left ≫ (I ◁ αY) = αY ≫ leftCylinderEndpoint 1 _ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
      rw [hnat, Category.assoc]
      exact pullback.condition
    rw [h2]
    dsimp only [j', pointPairsIso]
    rw [← Category.assoc]
    exact congrArg (· ≫ j) (pullback.condition :
      RelativeFatJoin.first (Over.mk Y.hom) (ParametrizedFatOvercategory.productOver P I) ≫ Y.hom =
      RelativeFatJoin.second (Over.mk Y.hom) (ParametrizedFatOvercategory.productOver P I) ≫ snd P I)
  let dY : RelativeFatJoin.obj (Over.mk Y.hom) (ParametrizedFatOvercategory.productOver P I) ⟶
      Over.mk (snd C I) :=
    RelativeFatJoin.descOver (Over.mk Y.hom) (ParametrizedFatOvercategory.productOver P I)
      (Over.homMk (lift (αY ≫ arrowEndpoint C 0) Y.hom) (lift_snd _ _))
      (Over.homMk (lift (((pointPairsIso Y.hom).inv ▷ I) ≫ cY)
        (fst _ I ≫ RelativeFatJoin.first _ _ ≫ Y.hom)) (lift_snd _ _))
      (Over.homMk pj (lift_snd _ _))
      (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Over.homMk_left, Category.assoc, lift_fst]
          exact hcY₀
        · simp only [Over.homMk_left, Category.assoc, lift_snd]
          rw [← Category.assoc, SSet.ι₀, lift_fst, Category.id_comp])
      (by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Over.homMk_left, Category.assoc, lift_fst]
          exact hcY₁
        · simp only [Over.homMk_left, Category.assoc, lift_snd]
          rw [← Category.assoc, SSet.ι₁, lift_fst, Category.id_comp]
          exact (pullback.condition :
            RelativeFatJoin.first (Over.mk Y.hom) (ParametrizedFatOvercategory.productOver P I) ≫ Y.hom =
            RelativeFatJoin.second (Over.mk Y.hom) (ParametrizedFatOvercategory.productOver P I) ≫ snd P I))
  let inv : Y ⟶ X :=
    (ParametrizedFatOvercategory.homEquiv Y.hom (snd C I) pj (lift_snd _ _)).symm
      ⟨dY, RelativeFatJoin.inrOver_descOver ..⟩
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (ParametrizedFatOvercategory.homEquiv X.hom (snd C I) pj (lift_snd _ _)).injective
    apply Subtype.ext
    rw [ParametrizedFatOvercategory.homEquiv_precomp]
    change ParametrizedFatOvercategory.mapProbe hom ≫
      (ParametrizedFatOvercategory.homEquiv _ _ _ _ inv).val = eX.val
    rw [show (ParametrizedFatOvercategory.homEquiv _ _ _ _ inv).val = dY from
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)]
    apply RelativeFatJoin.hom_ext_over
    · apply Over.OverMorphism.ext
      apply CartesianMonoidalCategory.hom_ext
      · rw [← Category.assoc, ParametrizedFatOvercategory.mapProbe, RelativeFatJoin.inlOver_descOver,
          Category.assoc]
        change hom.left ≫ (RelativeFatJoin.inlOver _ _ ≫ dY).left ≫ fst C I = _
        rw [RelativeFatJoin.inlOver_descOver]
        change hom.left ≫ lift (αY ≫ arrowEndpoint C 0) Y.hom ≫ fst C I = _
        rw [lift_fst]
        change (pullback.lift αX X.hom hαX₁ ≫ pullback.fst (arrowEndpoint C 1) j) ≫
            arrowEndpoint C 0 = _
        rw [pullback.lift_fst]
        dsimp only [αX]
        rw [curry_arrowEndpoint]
        have hb : leftCylinderEndpoint 0 X.left ≫ (β_ I X.left).hom = face X.left 0 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, face]
        rw [← Category.assoc, hb]
        dsimp only [cX]
        have h0 : face X.left 0 ≫ ((pointPairsIso X.hom).hom ▷ I) =
            (pointPairsIso X.hom).hom ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [face, SSet.ι₀]
        rw [← Category.assoc, h0, Category.assoc, RelativeFatJoin.ι₀_middle_assoc,
          ← Category.assoc, show (pointPairsIso X.hom).hom ≫
            RelativeFatJoin.first (Over.mk X.hom) (ParametrizedFatOvercategory.productOver P I) =
            𝟙 X.left from (pointPairsIso X.hom).hom_inv_id, Category.id_comp]
        rfl
      · exact (Over.w _).trans (Over.w _).symm
    · apply Over.OverMorphism.ext
      apply CartesianMonoidalCategory.hom_ext
      · rw [← Category.assoc, ParametrizedFatOvercategory.mapProbe,
          RelativeFatJoin.middleOver_descOver, Category.assoc]
        change (ParametrizedFatOvercategory.probePairsMap hom ▷ I) ≫
            (RelativeFatJoin.middleOver _ _ ≫ dY).left ≫ fst C I = _
        rw [RelativeFatJoin.middleOver_descOver]
        change (ParametrizedFatOvercategory.probePairsMap hom ▷ I) ≫
            lift (((pointPairsIso Y.hom).inv ▷ I) ≫ cY) _ ≫ fst C I = _
        rw [lift_fst, ← Category.assoc, ← comp_whiskerRight]
        have hp : ParametrizedFatOvercategory.probePairsMap hom ≫ (pointPairsIso Y.hom).inv =
            (pointPairsIso X.hom).inv ≫ hom.left := pullback.lift_fst _ _ _
        rw [hp, comp_whiskerRight, Category.assoc]
        have hcY_pull : (hom.left ▷ I) ≫ cY = cX := by
          change (pullback.lift αX X.hom hαX₁ ▷ I) ≫ (β_ (pullback (arrowEndpoint C 1) j) I).hom ≫
              uncurry (pullback.fst (arrowEndpoint C 1) j) = cX
          rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
            ← uncurry_natural_left, pullback.lift_fst]
          dsimp only [αX]
          rw [uncurry_curry, ← Category.assoc]
          simp
        rw [hcY_pull]
        dsimp only [cX]
        rw [← Category.assoc, ← comp_whiskerRight, (pointPairsIso X.hom).inv_hom_id]
        have hid : 𝟙 (RelativeFatJoin.pairs (Over.mk X.hom) (ParametrizedFatOvercategory.productOver P I)) ▷ I = 𝟙 _ :=
          MonoidalCategory.id_whiskerRight _ _
        rw [hid]
        change 𝟙 _ ≫ _ = _
        rw [Category.id_comp]
        rfl
      · exact (Over.w _).trans (Over.w _).symm
    · rw [← Category.assoc, ParametrizedFatOvercategory.mapProbe,
        RelativeFatJoin.inrOver_descOver]
      exact (RelativeFatJoin.inrOver_descOver ..).trans eX.property.symm
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · rw [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
      change inv.left ≫ (pullback.lift αX X.hom hαX₁) ≫ pullback.fst (arrowEndpoint C 1) j = αY
      rw [pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left]
      dsimp only [αX]
      rw [uncurry_curry, ← Category.assoc, BraidedCategory.braiding_naturality_right,
        Category.assoc]
      have hinv_c : (inv.left ▷ I) ≫ cX = cY := by
        dsimp only [cX]
        have hp : inv.left ≫ (pointPairsIso X.hom).hom =
            (pointPairsIso Y.hom).hom ≫ ParametrizedFatOvercategory.probePairsMap inv := by
          apply (cancel_mono (pointPairsIso X.hom).inv).1
          rw [Category.assoc, (pointPairsIso X.hom).hom_inv_id, Category.comp_id, Category.assoc]
          have h1 : ParametrizedFatOvercategory.probePairsMap (K := P) inv ≫
              (pointPairsIso X.hom).inv = (pointPairsIso Y.hom).inv ≫ inv.left :=
            ParametrizedFatOvercategory.probePairsMap_first inv
          rw [h1, ← Category.assoc, (pointPairsIso Y.hom).hom_inv_id, Category.id_comp]
        have hmid_map : (ParametrizedFatOvercategory.probePairsMap (K := P) inv ▷ I) ≫
            RelativeFatJoin.middle (Over.mk X.hom) (ParametrizedFatOvercategory.productOver P I) =
            RelativeFatJoin.middle (Over.mk Y.hom) (ParametrizedFatOvercategory.productOver P I) ≫
              (ParametrizedFatOvercategory.mapProbe (K := P) inv).left := by
          change (ParametrizedFatOvercategory.probeCylinderMap (K := P) inv ≫
              RelativeFatJoin.middleOver (Over.mk X.hom) (ParametrizedFatOvercategory.productOver P I)).left =
            (RelativeFatJoin.middleOver (Over.mk Y.hom) (ParametrizedFatOvercategory.productOver P I) ≫
              ParametrizedFatOvercategory.mapProbe (K := P) inv).left
          rw [ParametrizedFatOvercategory.mapProbe, RelativeFatJoin.middleOver_descOver]
          rfl
        rw [← Category.assoc, ← comp_whiskerRight, hp, comp_whiskerRight, Category.assoc,
          ← Category.assoc _ (RelativeFatJoin.middle _ _), hmid_map, Category.assoc]
        have hmap : ParametrizedFatOvercategory.mapProbe (K := P) inv ≫ eX.val = dY := by
          have hpre := ParametrizedFatOvercategory.homEquiv_precomp (K := P) (snd C I) pj
            (lift_snd _ _) (f := (inv : Over.mk Y.hom ⟶ Over.mk X.hom)) (g := 𝟙 X)
          have hid : (inv : Over.mk Y.hom ⟶ Over.mk X.hom) ≫ (𝟙 X : Over.mk X.hom ⟶ _) = inv :=
            Category.comp_id inv
          rw [hid] at hpre
          exact hpre.symm.trans (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
        rw [← Category.assoc (ParametrizedFatOvercategory.mapProbe inv).left,
          ← Over.comp_left, hmap]
        change ((pointPairsIso Y.hom).hom ▷ I) ≫ (RelativeFatJoin.middleOver _ _ ≫ dY).left ≫
            fst C I = cY
        rw [RelativeFatJoin.middleOver_descOver]
        change ((pointPairsIso Y.hom).hom ▷ I) ≫
            lift (((pointPairsIso Y.hom).inv ▷ I) ≫ cY) _ ≫ fst C I = cY
        rw [lift_fst, ← Category.assoc, ← comp_whiskerRight, (pointPairsIso Y.hom).hom_inv_id,
          id_whiskerRight, Category.id_comp]
      rw [hinv_c]
      dsimp only [cY]
      rw [← Category.assoc]
      simp
    · exact (Over.w _).trans (Over.w _).symm

/-- For an edge `j : Δ[1] ⟶ C` in a quasicategory `C` with pullbacks, change of diagram
`fatSliceChange (snd Δ[0] Δ[1] ≫ j)` has a right adjoint. -/
private theorem exists_pointFatSlicePullbackAdjoint {C : SSet.{u}} [C.Quasicategory]
    (hPull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit q c)
    (j : I ⟶ C) :
    ∃ g : fatOvercategory (face P 1 ≫ (snd P I ≫ j)) ⟶
        fatOvercategory (face P 0 ≫ (snd P I ≫ j)),
      IsQuasicategoryLeftAdjoint (fatSliceChange (snd P I ≫ j)) g := by
  let j' : P ⊗ I ⟶ C := snd P I ≫ j
  let pj := productDiagram j'
  have hq : IsCocartesianFibration (snd C I) := isCocartesianFibration_productProjection C I
  have hproj_cocart : IsCocartesianFibration (projection (snd C I) pj) :=
    (CocartesianParametrizedOvercategories.isCocartesianFibration_projection hq pj (lift_snd _ _)).1
  have hArrowCart : IsCartesianFibration (arrowEndpoint C 1) :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.2 hPull
  have hPbCart : IsCartesianFibration (pullback.snd (arrowEndpoint C 1) j) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) j) hArrowCart
  let eOver := pointProductOvercategoryIsoArrowPullbackOver j
  let e : ParametrizedFatOvercategory.obj (snd C I) pj ≅ pullback (arrowEndpoint C 1) j :=
    (Over.forget I).mapIso eOver
  have he_proj : e.hom ≫ pullback.snd (arrowEndpoint C 1) j = projection (snd C I) pj :=
    Over.w eOver.hom
  have hproj_cart : IsCartesianFibration (projection (snd C I) pj) := by
    rw [← he_proj]
    have hpb : IsPullback e.hom (e.hom ≫ pullback.snd (arrowEndpoint C 1) j)
        (pullback.snd (arrowEndpoint C 1) j) (𝟙 I) :=
      IsPullback.of_horiz_isIso (CommSq.mk (by rw [Category.comp_id]))
    exact isCartesianFibration_of_isPullback hpb hPbCart
  obtain ⟨s, r, hs, hr_fun, _⟩ := exists_productTransport j' hq
  let M := CocartesianParametrizedOvercategories.intervalCorrespondence pj (lift_snd _ _)
  let : (correspondenceFiber (snd C I) 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : (correspondenceFiber (snd C I) 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : (fatOvercategory (endpointDiagram pj (lift_snd _ _) 0)).Quasicategory :=
    quasicategory_fatOvercategory _
  let : (fatOvercategory (endpointDiagram pj (lift_snd _ _) 1)).Quasicategory :=
    quasicategory_fatOvercategory _
  let : (fatOvercategory (face P 0 ≫ j')).Quasicategory := quasicategory_fatOvercategory _
  let : (fatOvercategory (face P 1 ≫ j')).Quasicategory := quasicategory_fatOvercategory _
  have : IsIso M.source := inferInstanceAs (IsIso (endpointIso pj (lift_snd _ _) 0).inv)
  obtain ⟨g₀, hg₀⟩ := M.exists_isAssociatedRight_of_isIso_source hproj_cart
  have hAdj₀ : IsQuasicategoryLeftAdjoint r.functor g₀ :=
    ⟨{ toIntervalCorrespondence := M
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hproj_cart
       cocartesian := hproj_cocart }, r.isAssociatedLeft, hg₀⟩
  let e₀ := productEndpointSliceIso j' 0
  let e₁ := productEndpointSliceIso j' 1
  let g := e₁.inv ≫ g₀ ≫ e₀.hom
  refine ⟨g, ?_⟩
  have hfat_eq : AreHomotopic (s ≫ productRestriction j' 1) (fatSliceChange j') :=
    areHomotopic_fatSliceChange_of_section j' hs
  have hf_comm : AreHomotopic (fatSliceChange j' ≫ e₁.inv) (e₀.inv ≫ r.functor) := by
    rw [hr_fun]
    have h1 : e₀.inv ≫ e₀.hom ≫ s ≫ productRestriction j' 1 ≫ e₁.inv =
        (s ≫ productRestriction j' 1) ≫ e₁.inv := by
      rw [Iso.inv_hom_id_assoc, Category.assoc]
    rw [h1]
    exact hfat_eq.symm.comp_right e₁.inv
  have hg_comm : AreHomotopic (g ≫ e₀.inv) (e₁.inv ≫ g₀) := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact AreHomotopic.refl _
  exact hAdj₀.of_categoricalEquivalences
    (categoricalEquivalences.of_isIso e₀.inv)
    (categoricalEquivalences.of_isIso e₁.inv)
    hf_comm hg_comm

/-- Point-slice pullback adjunction on join overcategories for an edge `j : Δ[1] ⟶ C`. -/
private theorem exists_pointSlicePullbackAdjoint {C : SSet.{u}} [C.Quasicategory]
    (hPull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit q c)
    (j : I ⟶ C) :
    ∃ g : simplicialOvercategory (face P 1 ≫ (snd P I ≫ j)) ⟶
        simplicialOvercategory (face P 0 ≫ (snd P I ≫ j)),
      IsQuasicategoryLeftAdjoint (sliceChange (snd P I ≫ j)) g := by
  let j' : P ⊗ I ⟶ C := snd P I ≫ j
  let : (simplicialOvercategory (face P 0 ≫ j')).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (face P 1 ≫ j')).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (fatOvercategory (face P 0 ≫ j')).Quasicategory := quasicategory_fatOvercategory _
  let : (fatOvercategory (face P 1 ≫ j')).Quasicategory := quasicategory_fatOvercategory _
  obtain ⟨gFat, hgFat⟩ := exists_pointFatSlicePullbackAdjoint hPull j
  let c₀ := fatOvercategoryComparison (face P 0 ≫ j')
  let c₁ := fatOvercategoryComparison (face P 1 ≫ j')
  have hc₀ : categoricalEquivalences c₀ := categoricalEquivalences_fatOvercategoryComparison _
  have hc₁ : categoricalEquivalences c₁ := categoricalEquivalences_fatOvercategoryComparison _
  obtain ⟨c₀', hc₀'_l, hc₀'_r⟩ := exists_homotopyInverse hc₀
  let g := c₁ ≫ gFat ≫ c₀'
  refine ⟨g, hgFat.of_categoricalEquivalences hc₀ hc₁ (areHomotopic_sliceChange_comparison j') ?_⟩
  dsimp only [g]
  have h2 := hc₀'_r.comp_left (c₁ ≫ gFat)
  rw [Category.comp_id] at h2
  simpa only [Category.assoc] using h2

/-! ### Section 3: Diagram-slice pullback adjunction via `K`-indexed limits -/

/-- General reassociation equivalence `(C_{/p})_{/q} ≅ C_{/q̄}` for any diagram `q : A ⟶ C_{/p}`
with associated cone `q̄ : A ⋆ K ⟶ C`. -/
private def iteratedSliceProbe {A K C : SSet.{u}} (p : K ⟶ C)
    (q : A ⟶ simplicialOvercategory p) (Y : SSet.{u}) :
    (Y ⟶ simplicialOvercategory q) ≃
      (Y ⟶ simplicialOvercategory (simplicialOvercategoryHomEquiv p A q).val) := by
  let qBar := (simplicialOvercategoryHomEquiv p A q).val
  let e := joinAssoc Y A K
  refine (simplicialOvercategoryHomEquiv q Y).trans
    ((Equiv.trans ?_ (simplicialOvercategoryHomEquiv qBar Y).symm))
  refine
    { toFun := fun g ↦
        ⟨e.inv ≫ (simplicialOvercategoryHomEquiv p (simplicialJoin Y A) g.val).val, by
          have h1 := simplicialOvercategoryHomEquiv_naturality p (simplicialJoinInr Y A) g.val
          rw [g.property] at h1
          have h2 : simplicialJoinInr Y (simplicialJoin A K) ≫ e.inv =
              simplicialJoinBifunctor.map (simplicialJoinInr Y A ×ₘ 𝟙 K) := by
            rw [Iso.comp_inv_eq]
            exact (mapInr_joinAssoc Y A K).symm
          rw [← Category.assoc, h2]
          exact h1.symm⟩
      invFun := fun h ↦
        ⟨(simplicialOvercategoryHomEquiv p (simplicialJoin Y A)).symm
          ⟨e.hom ≫ h.val, by
            rw [← Category.assoc, inr_joinAssoc, Category.assoc, h.property,
              (simplicialOvercategoryHomEquiv p A q).property]⟩, by
          apply (simplicialOvercategoryHomEquiv p A).injective
          apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
            ← Category.assoc, mapInr_joinAssoc Y A K, h.property]⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        apply (simplicialOvercategoryHomEquiv p (simplicialJoin Y A)).injective
        apply Subtype.ext
        dsimp only
        rw [Equiv.apply_symm_apply]
        exact Iso.hom_inv_id_assoc e _
      right_inv := fun h ↦ by
        apply Subtype.ext
        dsimp only
        rw [Equiv.apply_symm_apply]
        exact Iso.inv_hom_id_assoc e _ }

private theorem iteratedSliceProbe_naturality {A K C Y Z : SSet.{u}} (p : K ⟶ C)
    (q : A ⟶ simplicialOvercategory p) (k : Y ⟶ Z) (g : Z ⟶ simplicialOvercategory q) :
    iteratedSliceProbe p q Y (k ≫ g) = k ≫ iteratedSliceProbe p q Z g := by
  apply (simplicialOvercategoryHomEquiv _ Y).injective
  apply Subtype.ext
  simp only [iteratedSliceProbe, Equiv.trans_apply, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply, simplicialOvercategoryHomEquiv_naturality]
  have hnat := joinAssoc_naturality k (𝟙 A) (𝟙 K)
  simp only [← prod_id, CategoryTheory.Functor.map_id] at hnat
  have hinv : (joinAssoc Y A K).inv ≫
      simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ×ₘ 𝟙 K) =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 (simplicialJoin A K)) ≫ (joinAssoc Z A K).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hinv, Category.assoc]

private def iteratedSliceIso {A K C : SSet.{u}} (p : K ⟶ C)
    (q : A ⟶ simplicialOvercategory p) :
    simplicialOvercategory q ≅
      simplicialOvercategory (simplicialOvercategoryHomEquiv p A q).val where
  hom := iteratedSliceProbe p q _ (𝟙 _)
  inv := (iteratedSliceProbe p q _).symm (𝟙 _)
  hom_inv_id := by
    apply (iteratedSliceProbe p q _).injective
    rw [iteratedSliceProbe_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← iteratedSliceProbe_naturality, Category.comp_id, Equiv.apply_symm_apply]

private theorem iteratedSliceIso_hom_restrict_inner {A B K C : SSet.{u}} (p : K ⟶ C)
    (q : B ⟶ simplicialOvercategory p) (i : A ⟶ B) :
    (iteratedSliceIso p q).hom ≫
        simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (i ×ₘ 𝟙 K))
          (simplicialOvercategoryHomEquiv_naturality p i q).symm =
      simplicialOvercategoryRestrict i rfl ≫ (iteratedSliceIso p (i ≫ q)).hom := by
  let X := simplicialOvercategory q
  apply (simplicialOvercategoryHomEquiv _ X).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict]
  change simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinBifunctor.map (i ×ₘ 𝟙 K)) ≫
      (simplicialOvercategoryHomEquiv _ X (iteratedSliceProbe p q X (𝟙 X))).val =
    (simplicialOvercategoryHomEquiv _ X
      (simplicialOvercategoryRestrict i rfl ≫ iteratedSliceProbe p (i ≫ q) _ (𝟙 _))).val
  rw [← iteratedSliceProbe_naturality p (i ≫ q) (simplicialOvercategoryRestrict i rfl) (𝟙 _),
    Category.comp_id]
  dsimp only [iteratedSliceProbe, Equiv.trans_apply, Equiv.coe_fn_mk, X]
  let dB := (simplicialOvercategoryHomEquiv p B q).val
  let dA := (simplicialOvercategoryHomEquiv p A (i ≫ q)).val
  change simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory q) ×ₘ simplicialJoinBifunctor.map (i ×ₘ 𝟙 K)) ≫
      (simplicialOvercategoryHomEquiv dB (simplicialOvercategory q)
        ((simplicialOvercategoryHomEquiv dB (simplicialOvercategory q)).symm _)).val =
    (simplicialOvercategoryHomEquiv dA (simplicialOvercategory q)
      ((simplicialOvercategoryHomEquiv dA (simplicialOvercategory q)).symm _)).val
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory q) ×ₘ simplicialJoinBifunctor.map (i ×ₘ 𝟙 K)) ≫
      (joinAssoc (simplicialOvercategory q) B K).inv ≫
        (simplicialOvercategoryHomEquiv p (simplicialJoin (simplicialOvercategory q) B)
          ((simplicialOvercategoryHomEquiv q (simplicialOvercategory q) (𝟙 _)).val)).val =
    (joinAssoc (simplicialOvercategory q) A K).inv ≫
      (simplicialOvercategoryHomEquiv p (simplicialJoin (simplicialOvercategory q) A)
        ((simplicialOvercategoryHomEquiv (i ≫ q) (simplicialOvercategory q)
          (simplicialOvercategoryRestrict i rfl)).val)).val
  rw [← Category.id_comp (simplicialOvercategoryRestrict i rfl),
    simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality]
  have hnat := joinAssoc_naturality (𝟙 X) i (𝟙 K)
  have hinv : simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinBifunctor.map (i ×ₘ 𝟙 K)) ≫
      (joinAssoc X B K).inv =
      (joinAssoc X A K).inv ≫
        simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (𝟙 X ×ₘ i) ×ₘ 𝟙 K) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hinv, Category.assoc]

private theorem trivialKanFibrations_restrict_of_isFinal {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) (c : (simplicialOvercategory p) _⦋0⦌) (hc : IsInfinityLimit p c) :
    trivialKanFibrations
      (simplicialOvercategoryRestrict (simplicialJoinInr P K)
        (simplicialOvercategoryHomEquiv p P (SSet.yonedaEquiv.symm c)).property) := by
  let pBar : simplicialJoin P K ⟶ C :=
    (simplicialOvercategoryHomEquiv p P (SSet.yonedaEquiv.symm c)).val
  have hpBar : simplicialJoinInr P K ≫ pBar = p :=
    (simplicialOvercategoryHomEquiv p P (SSet.yonedaEquiv.symm c)).property
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have htriv : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const c : P ⟶ simplicialOvercategory p)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection c).1 hc
  have hconst : SSet.const c = SSet.yonedaEquiv.symm c := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  let e := iteratedSliceIso p (SSet.yonedaEquiv.symm c)
  have hfac : e.hom ≫ simplicialOvercategoryRestrict (simplicialJoinInr P K) hpBar =
      simplicialOvercategoryProjection (SSet.yonedaEquiv.symm c) := by
    let X := simplicialOvercategory (SSet.yonedaEquiv.symm c)
    apply (simplicialOvercategoryHomEquiv p X).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict]
    have hProj := simplicialOvercategoryProjection_homEquiv (SSet.yonedaEquiv.symm c) (𝟙 X)
    rw [Category.id_comp] at hProj
    rw [hProj, simplicialOvercategoryHomEquiv_naturality]
    simp only [e, iteratedSliceIso, iteratedSliceProbe, Equiv.trans_apply, Equiv.coe_fn_mk]
    dsimp only [X]
    rw [Equiv.apply_symm_apply]
    have hMap : simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr P K) ≫
        (joinAssoc X P K).inv =
        simplicialJoinBifunctor.map (simplicialJoinInl X P ×ₘ 𝟙 K) := by
      rw [Iso.comp_inv_eq]
      exact (mapInl_joinAssoc X P K).symm
    dsimp only [X] at hMap
    rw [← Category.assoc, hMap]
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv ⊢
  have htriv' : (monomorphisms SSet.{u}).rlp
      (e.hom ≫ simplicialOvercategoryRestrict (simplicialJoinInr P K) hpBar) := by
    rw [hfac, ← hconst]
    exact htriv
  exact ((monomorphisms SSet.{u}).rlp.cancel_left_of_respectsIso e.hom _).1 htriv'

private theorem areHomotopic_cancel_postcomp_equiv {A B C : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {f g : A ⟶ B} {e : B ⟶ C} (he : categoricalEquivalences e)
    (h : AreHomotopic (f ≫ e) (g ≫ e)) : AreHomotopic f g := by
  obtain ⟨e', he1, _⟩ := exists_homotopyInverse he
  have h1 : AreHomotopic ((f ≫ e) ≫ e') f := by
    simpa only [Category.assoc, Category.comp_id] using he1.comp_left f
  have h2 : AreHomotopic ((g ≫ e) ≫ e') g := by
    simpa only [Category.assoc, Category.comp_id] using he1.comp_left g
  exact h1.symm.trans ((h.comp_right e').trans h2)

private theorem areHomotopic_cancel_precomp_equiv {A B C : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {e : A ⟶ B} {f g : B ⟶ C} (he : categoricalEquivalences e)
    (h : AreHomotopic (e ≫ f) (e ≫ g)) : AreHomotopic f g := by
  obtain ⟨e', _, he2⟩ := exists_homotopyInverse he
  have h1 : AreHomotopic (e' ≫ (e ≫ f)) f := by
    simpa only [← Category.assoc, Category.id_comp] using he2.comp_right f
  have h2 : AreHomotopic (e' ≫ (e ≫ g)) g := by
    simpa only [← Category.assoc, Category.id_comp] using he2.comp_right g
  exact h1.symm.trans ((h.comp_left e').trans h2)

/-- Helper comparing `sliceChange h'` to `sliceChange (snd Δ[0] Δ[1] ≫ j)` along two
categorical equivalences `a₀`, `a₁`, given the limit cones `p₀Bar`, `q₁Bar`, lift `w`,
and edge `e` in `C_{/q₁}`. -/
private theorem sliceChange_homotopic_pointEdge
    {K C : SSet.{u}} [C.Quasicategory] {h' : K ⊗ Δ[1] ⟶ C}
    {p₀Bar q₁Bar u : simplicialJoin P K ⟶ C}
    {w : simplicialJoin P (K ⊗ I) ⟶ C} {e : simplicialJoin I K ⟶ C}
    {c₀ c₁ : P ⟶ C} {j : I ⟶ C}
    (hp₀Bar_inr : simplicialJoinInr P K ≫ p₀Bar = face K 0 ≫ h')
    (hq₁Bar_inr : simplicialJoinInr P K ≫ q₁Bar = face K 1 ≫ h')
    (hc₀ : simplicialJoinInl P K ≫ p₀Bar = c₀)
    (hc₁ : simplicialJoinInl P K ≫ q₁Bar = c₁)
    (hw_inr : simplicialJoinInr P (K ⊗ I) ≫ w = h')
    (hw_face0 : simplicialJoinBifunctor.map (𝟙 P ×ₘ face K 0) ≫ w = p₀Bar)
    (hw_face1 : simplicialJoinBifunctor.map (𝟙 P ×ₘ face K 1) ≫ w = u)
    (hw_inl : simplicialJoinInl P (K ⊗ I) ≫ w = c₀)
    (hu_inr : simplicialJoinInr P K ≫ u = face K 1 ≫ h')
    (hu_inl : simplicialJoinInl P K ≫ u = c₀)
    (he_0 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ e = u)
    (he_1 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ e = q₁Bar)
    (hj_def : simplicialJoinInl I K ≫ e = j)
    (hj_src : stdSimplex.δ (1 : Fin 2) ≫ j = c₀)
    (hj_tgt : stdSimplex.δ (0 : Fin 2) ≫ j = c₁)
    (heq_p₀Bar_p₀ : categoricalEquivalences (simplicialOvercategoryRestrict (simplicialJoinInr P K) hp₀Bar_inr))
    (heq_q₁Bar_q₁ : categoricalEquivalences (simplicialOvercategoryRestrict (simplicialJoinInr P K) hq₁Bar_inr))
    (heq_e_u : categoricalEquivalences (simplicialOvercategoryRestrict
      (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) he_0)) :
    ∃ (a₀ : simplicialOvercategory (face K 0 ≫ h') ⟶ simplicialOvercategory (face P 0 ≫ (snd P I ≫ j)))
      (a₁ : simplicialOvercategory (face K 1 ≫ h') ⟶ simplicialOvercategory (face P 1 ≫ (snd P I ≫ j))),
      categoricalEquivalences a₀ ∧ categoricalEquivalences a₁ ∧
      AreHomotopic (sliceChange h' ≫ a₁) (a₀ ≫ sliceChange (snd P I ≫ j)) := by
  let p₀ := face K 0 ≫ h'
  let q₁ := face K 1 ≫ h'
  let j' : P ⊗ I ⟶ C := snd P I ≫ j
  have hj_0 : face P 0 ≫ j' = c₀ := by
    dsimp only [j']
    have h0 : face P 0 ≫ snd P I = stdSimplex.δ (1 : Fin 2) := by
      rw [face, lift_snd, stdSimplex.δ_one_eq_const]
    rw [← Category.assoc, h0, hj_src]
  have hj_1 : face P 1 ≫ j' = c₁ := by
    dsimp only [j']
    have h1 : face P 1 ≫ snd P I = stdSimplex.δ (0 : Fin 2) := by
      rw [face, lift_snd, stdSimplex.δ_zero_eq_const]
    rw [← Category.assoc, h1, hj_tgt]
  let : (simplicialOvercategory p₀).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory q₁).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory h').Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory p₀Bar).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory q₁Bar).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory c₀).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory c₁).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory w).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory u).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory e).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory j).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory j').Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (face P 0 ≫ j')).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (face P 1 ≫ j')).Quasicategory := quasicategory_simplicialOvercategory _
  have hcat_of_la {A B : SSet.{u}} (i : A ⟶ B) (hi : leftAnodyneExtensions i)
      {p : B ⟶ C} {r : A ⟶ C} (h : i ≫ p = r) :
      categoricalEquivalences (simplicialOvercategoryRestrict i h) :=
    categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸
        Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne i hi h)
  let r_p₀Bar_p₀ := simplicialOvercategoryRestrict (simplicialJoinInr P K) hp₀Bar_inr
  let r_p₀Bar_c₀ := simplicialOvercategoryRestrict (simplicialJoinInl P K) hc₀
  let r_q₁Bar_q₁ := simplicialOvercategoryRestrict (simplicialJoinInr P K) hq₁Bar_inr
  let r_q₁Bar_c₁ := simplicialOvercategoryRestrict (simplicialJoinInl P K) hc₁
  let r_w_p₀Bar := simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (𝟙 P ×ₘ face K 0)) hw_face0
  let r_w_c₀ := simplicialOvercategoryRestrict (simplicialJoinInl P (K ⊗ I)) hw_inl
  let r_w_u := simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (𝟙 P ×ₘ face K 1)) hw_face1
  let r_w_h' := simplicialOvercategoryRestrict (simplicialJoinInr P (K ⊗ I)) hw_inr
  let r_u_c₀ := simplicialOvercategoryRestrict (simplicialJoinInl P K) hu_inl
  let r_u_q₁ := simplicialOvercategoryRestrict (simplicialJoinInr P K) hu_inr
  let r_e_u := simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) he_0
  let r_e_q₁Bar := simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K)) he_1
  let r_e_j := simplicialOvercategoryRestrict (simplicialJoinInl I K) hj_def
  let r_j_c₀ := simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) hj_src
  let r_j_c₁ := simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) hj_tgt
  have heq_p₀Bar_c₀ : categoricalEquivalences r_p₀Bar_c₀ :=
    hcat_of_la _ (leftAnodyneExtensions_simplicialJoinInl_point K) hc₀
  have heq_q₁Bar_c₁ : categoricalEquivalences r_q₁Bar_c₁ :=
    hcat_of_la _ (leftAnodyneExtensions_simplicialJoinInl_point K) hc₁
  have heq_w_c₀ : categoricalEquivalences r_w_c₀ :=
    hcat_of_la _ (leftAnodyneExtensions_simplicialJoinInl_point (K ⊗ I)) hw_inl
  have hcomp_w_p₀Bar : r_w_p₀Bar ≫ r_p₀Bar_c₀ = r_w_c₀ := by
    rw [simplicialOvercategoryRestrict_comp]; congr 1
    exact (simplicialJoinInl_naturality (𝟙 P) (face K 0)).trans (Category.id_comp _)
  have heq_w_p₀Bar : categoricalEquivalences r_w_p₀Bar :=
    categoricalEquivalences.of_postcomp r_w_p₀Bar r_p₀Bar_c₀ heq_p₀Bar_c₀
      (hcomp_w_p₀Bar.symm ▸ heq_w_c₀)
  have hcomp_w_u : r_w_u ≫ r_u_c₀ = r_w_c₀ := by
    rw [simplicialOvercategoryRestrict_comp]; congr 1
    exact (simplicialJoinInl_naturality (𝟙 P) (face K 1)).trans (Category.id_comp _)
  have hcomp_e_j : r_e_j ≫ r_j_c₀ = r_e_u ≫ r_u_c₀ := by
    rw [simplicialOvercategoryRestrict_comp, simplicialOvercategoryRestrict_comp]; congr 1
    exact (simplicialJoinInl_naturality (stdSimplex.δ (1 : Fin 2)) (𝟙 K)).symm
  have hsq_w_p₀ : r_w_p₀Bar ≫ r_p₀Bar_p₀ = r_w_h' ≫ simplicialOvercategoryRestrict (face K 0) rfl := by
    rw [simplicialOvercategoryRestrict_comp, simplicialOvercategoryRestrict_comp]; congr 1
    exact simplicialJoinInr_naturality (𝟙 P) (face K 0)
  have hsq_w_q₁ : r_w_u ≫ r_u_q₁ = r_w_h' ≫ simplicialOvercategoryRestrict (face K 1) rfl := by
    rw [simplicialOvercategoryRestrict_comp, simplicialOvercategoryRestrict_comp]; congr 1
    exact simplicialJoinInr_naturality (𝟙 P) (face K 1)
  have hsq_e_q₁ : r_e_u ≫ r_u_q₁ = r_e_q₁Bar ≫ r_q₁Bar_q₁ := by
    rw [simplicialOvercategoryRestrict_comp, simplicialOvercategoryRestrict_comp]; congr 1
    exact (simplicialJoinInr_naturality (stdSimplex.δ (1 : Fin 2)) (𝟙 K)).trans
      (simplicialJoinInr_naturality (stdSimplex.δ (0 : Fin 2)) (𝟙 K)).symm
  have hsq_e_c₁ : r_e_j ≫ r_j_c₁ = r_e_q₁Bar ≫ r_q₁Bar_c₁ := by
    rw [simplicialOvercategoryRestrict_comp, simplicialOvercategoryRestrict_comp]; congr 1
    exact (simplicialJoinInl_naturality (stdSimplex.δ (0 : Fin 2)) (𝟙 K)).symm
  have hIsoSnd : IsIso (snd P.{u} I.{u}) :=
    (BinaryFan.isLimit_iff_isIso_snd stdSimplex.isTerminalObj₀ _).1
      ⟨tensorProductIsBinaryProduct P.{u} I.{u}⟩
  let eJ_inv : simplicialOvercategory j ⟶ simplicialOvercategory j' :=
    simplicialOvercategoryRestrict (snd P I) rfl
  obtain ⟨s₀, hs₀_l, hs₀_r⟩ := exists_homotopyInverse heq_p₀Bar_p₀
  obtain ⟨s₁, hs₁_l, hs₁_r⟩ := exists_homotopyInverse heq_q₁Bar_q₁
  let a₀ : simplicialOvercategory p₀ ⟶ simplicialOvercategory (face P 0 ≫ j') :=
    s₀ ≫ r_p₀Bar_c₀ ≫ eqToHom (congrArg simplicialOvercategory hj_0.symm)
  let a₁ : simplicialOvercategory q₁ ⟶ simplicialOvercategory (face P 1 ≫ j') :=
    s₁ ≫ r_q₁Bar_c₁ ≫ eqToHom (congrArg simplicialOvercategory hj_1.symm)
  have ha₀ : categoricalEquivalences a₀ :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_postcomp s₀ r_p₀Bar_p₀ heq_p₀Bar_p₀
        ((categoricalEquivalences_iff_exists_inverse _).2 ⟨𝟙 _,
          by rw [Category.comp_id]; exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₀_r,
          by rw [Category.id_comp]; exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₀_r⟩))
      (categoricalEquivalences.comp_mem _ _ heq_p₀Bar_c₀ (categoricalEquivalences.of_isIso _))
  have ha₁ : categoricalEquivalences a₁ :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_postcomp s₁ r_q₁Bar_q₁ heq_q₁Bar_q₁
        ((categoricalEquivalences_iff_exists_inverse _).2 ⟨𝟙 _,
          by rw [Category.comp_id]; exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₁_r,
          by rw [Category.id_comp]; exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs₁_r⟩))
      (categoricalEquivalences.comp_mem _ _ heq_q₁Bar_c₁ (categoricalEquivalences.of_isIso _))
  refine ⟨a₀, a₁, ha₀, ha₁, ?_⟩
  apply areHomotopic_cancel_precomp_equiv
    (categoricalEquivalences.comp_mem _ _ heq_w_p₀Bar heq_p₀Bar_p₀)
  have hL1 : AreHomotopic ((r_w_p₀Bar ≫ r_p₀Bar_p₀) ≫ sliceChange h') (r_w_u ≫ r_u_q₁) := by
    rw [hsq_w_p₀, Category.assoc, sliceChange]
    have hsec_eq : AreHomotopic
        ((simplicialOvercategoryRestrict (face K 0) rfl) ≫ sliceChangeSection h') (𝟙 _) := by
      apply areHomotopic_cancel_postcomp_equiv
        (hcat_of_la (face K 0) (leftAnodyneExtensions_initialCylinderEndpoint K) rfl)
      rw [Category.assoc, sliceChangeSection_spec, Category.comp_id, Category.id_comp]
      exact AreHomotopic.refl _
    have hmid := (hsec_eq.comp_left r_w_h').comp_right
      (simplicialOvercategoryRestrict (face K 1) rfl)
    rw [Category.comp_id, Category.assoc, Category.assoc, ← hsq_w_q₁] at hmid
    exact hmid
  have hL : AreHomotopic ((r_w_p₀Bar ≫ r_p₀Bar_p₀) ≫ sliceChange h' ≫ a₁)
      (r_w_u ≫ r_u_q₁ ≫ a₁) := by
    simpa only [Category.assoc] using hL1.comp_right a₁
  have hR1 : AreHomotopic ((r_w_p₀Bar ≫ r_p₀Bar_p₀) ≫ a₀)
      (r_w_u ≫ r_u_c₀ ≫ eqToHom (congrArg simplicialOvercategory hj_0.symm)) := by
    dsimp only [a₀]
    have h1 := ((hs₀_l.comp_left r_w_p₀Bar).comp_right
      (r_p₀Bar_c₀ ≫ eqToHom (congrArg simplicialOvercategory hj_0.symm)))
    rw [Category.comp_id, Category.assoc, Category.assoc,
      ← Category.assoc r_w_p₀Bar r_p₀Bar_c₀, hcomp_w_p₀Bar, ← hcomp_w_u, Category.assoc] at h1
    simpa only [Category.assoc] using h1
  have hR : AreHomotopic ((r_w_p₀Bar ≫ r_p₀Bar_p₀) ≫ a₀ ≫ sliceChange j')
      (r_w_u ≫ r_u_c₀ ≫ eqToHom (congrArg simplicialOvercategory hj_0.symm) ≫ sliceChange j') := by
    simpa only [Category.assoc] using hR1.comp_right (sliceChange j')
  refine hL.trans (AreHomotopic.trans ?_ hR.symm)
  apply AreHomotopic.comp_left r_w_u
  apply areHomotopic_cancel_precomp_equiv heq_e_u
  have hEL : AreHomotopic (r_e_u ≫ r_u_q₁ ≫ a₁)
      (r_e_j ≫ r_j_c₁ ≫ eqToHom (congrArg simplicialOvercategory hj_1.symm)) := by
    dsimp only [a₁]
    have hpre : r_e_u ≫ r_u_q₁ ≫ s₁ ≫ r_q₁Bar_c₁ ≫ eqToHom (congrArg simplicialOvercategory hj_1.symm) =
        r_e_q₁Bar ≫ (r_q₁Bar_q₁ ≫ s₁) ≫ r_q₁Bar_c₁ ≫ eqToHom (congrArg simplicialOvercategory hj_1.symm) := by
      rw [← Category.assoc r_e_u, hsq_e_q₁, Category.assoc r_e_q₁Bar, ← Category.assoc r_q₁Bar_q₁]
    rw [hpre]
    have h1 := (hs₁_l.comp_left r_e_q₁Bar).comp_right
      (r_q₁Bar_c₁ ≫ eqToHom (congrArg simplicialOvercategory hj_1.symm))
    rw [Category.comp_id, Category.assoc, Category.assoc,
      ← Category.assoc r_e_q₁Bar r_q₁Bar_c₁, ← hsq_e_c₁, Category.assoc] at h1
    simpa only [Category.assoc] using h1
  have hER : AreHomotopic
      (r_e_u ≫ r_u_c₀ ≫ eqToHom (congrArg simplicialOvercategory hj_0.symm) ≫ sliceChange j')
      (r_e_j ≫ r_j_c₁ ≫ eqToHom (congrArg simplicialOvercategory hj_1.symm)) := by
    have hpre : r_e_u ≫ r_u_c₀ ≫ eqToHom (congrArg simplicialOvercategory hj_0.symm) ≫ sliceChange j' =
        r_e_j ≫ r_j_c₀ ≫ eqToHom (congrArg simplicialOvercategory hj_0.symm) ≫ sliceChange j' := by
      rw [← Category.assoc r_e_u, ← hcomp_e_j, Category.assoc r_e_j]
    rw [hpre]
    apply AreHomotopic.comp_left r_e_j
    have heJ_0 : eJ_inv ≫ simplicialOvercategoryRestrict (face P 0) rfl =
        r_j_c₀ ≫ eqToHom (congrArg simplicialOvercategory hj_0.symm) := by
      cases hj_0
      rw [eqToHom_refl, Category.comp_id]
      dsimp only [eJ_inv, r_j_c₀]
      rw [simplicialOvercategoryRestrict_comp]
      congr 1
      rw [face, lift_snd, stdSimplex.δ_one_eq_const]
    have heJ_1 : eJ_inv ≫ simplicialOvercategoryRestrict (face P 1) rfl =
        r_j_c₁ ≫ eqToHom (congrArg simplicialOvercategory hj_1.symm) := by
      cases hj_1
      rw [eqToHom_refl, Category.comp_id]
      dsimp only [eJ_inv, r_j_c₁]
      rw [simplicialOvercategoryRestrict_comp]
      congr 1
      rw [face, lift_snd, stdSimplex.δ_zero_eq_const]
    rw [← Category.assoc r_j_c₀, ← heJ_0, ← heJ_1, Category.assoc eJ_inv, sliceChange]
    have hsec_j : AreHomotopic
        (simplicialOvercategoryRestrict (face P 0) rfl ≫ sliceChangeSection j') (𝟙 _) := by
      apply areHomotopic_cancel_postcomp_equiv
        (hcat_of_la (face P 0) (leftAnodyneExtensions_initialCylinderEndpoint P) rfl)
      rw [Category.assoc, sliceChangeSection_spec, Category.comp_id, Category.id_comp]
      exact AreHomotopic.refl _
    have hmid := (hsec_j.comp_left eJ_inv).comp_right
      (simplicialOvercategoryRestrict (face P 1) rfl)
    rw [Category.comp_id, Category.assoc, Category.assoc] at hmid
    exact hmid
  exact hEL.trans hER.symm

private theorem exists_diagramSlicePullbackAdjoint {K C : SSet.{u}} [C.Quasicategory]
    (hPull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit q c)
    (hKLim : ∀ q : K ⟶ C, ∃ c, IsInfinityLimit q c)
    (h' : K ⊗ Δ[1] ⟶ C) :
    ∃ g : simplicialOvercategory (face K 1 ≫ h') ⟶ simplicialOvercategory (face K 0 ≫ h'),
      IsQuasicategoryLeftAdjoint (sliceChange h') g := by
  let p₀ := face K 0 ≫ h'
  let q₁ := face K 1 ≫ h'
  let : (simplicialOvercategory p₀).Quasicategory := quasicategory_simplicialOvercategory p₀
  let : (simplicialOvercategory q₁).Quasicategory := quasicategory_simplicialOvercategory q₁
  let : (simplicialOvercategory h').Quasicategory := quasicategory_simplicialOvercategory h'
  obtain ⟨v₀, hv₀⟩ := hKLim p₀
  obtain ⟨v₁, hv₁⟩ := hKLim q₁
  let p₀Bar : simplicialJoin P K ⟶ C :=
    (simplicialOvercategoryHomEquiv p₀ P (SSet.yonedaEquiv.symm v₀)).val
  have hp₀Bar_inr : simplicialJoinInr P K ≫ p₀Bar = p₀ :=
    (simplicialOvercategoryHomEquiv p₀ P (SSet.yonedaEquiv.symm v₀)).property
  let q₁Bar : simplicialJoin P K ⟶ C :=
    (simplicialOvercategoryHomEquiv q₁ P (SSet.yonedaEquiv.symm v₁)).val
  have hq₁Bar_inr : simplicialJoinInr P K ≫ q₁Bar = q₁ :=
    (simplicialOvercategoryHomEquiv q₁ P (SSet.yonedaEquiv.symm v₁)).property
  let c₀ : P ⟶ C := simplicialJoinInl P K ≫ p₀Bar
  let c₁ : P ⟶ C := simplicialJoinInl P K ≫ q₁Bar
  let wMap : P ⟶ simplicialOvercategory h' := SSet.yonedaEquiv.symm v₀ ≫ sliceChangeSection h'
  let w : simplicialJoin P (K ⊗ I) ⟶ C := (simplicialOvercategoryHomEquiv h' P wMap).val
  have hw_inr : simplicialJoinInr P (K ⊗ I) ≫ w = h' :=
    (simplicialOvercategoryHomEquiv h' P wMap).property
  have hw_face0 : simplicialJoinBifunctor.map (𝟙 P ×ₘ face K 0) ≫ w = p₀Bar := by
    have h1 := simplicialOvercategoryHomEquiv_restrict (face K 0) (rfl : face K 0 ≫ h' = p₀) wMap
    have h2 : wMap ≫ simplicialOvercategoryRestrict (face K 0) rfl = SSet.yonedaEquiv.symm v₀ := by
      dsimp only [wMap]
      rw [Category.assoc, sliceChangeSection_spec, Category.comp_id]
    rw [h2] at h1
    exact h1.symm
  have hw_inl : simplicialJoinInl P (K ⊗ I) ≫ w = c₀ := by
    dsimp only [c₀]
    rw [← hw_face0, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  let u : simplicialJoin P K ⟶ C := simplicialJoinBifunctor.map (𝟙 P ×ₘ face K 1) ≫ w
  have hu_inr : simplicialJoinInr P K ≫ u = q₁ := by
    dsimp only [u, q₁]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hw_inr]
  have hu_inl : simplicialJoinInl P K ≫ u = c₀ := by
    dsimp only [u]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hw_inl]
  let uVtx : (simplicialOvercategory q₁) _⦋0⦌ :=
    SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv q₁ P).symm ⟨u, hu_inr⟩)
  obtain ⟨eSimp, heSrc, heTgt⟩ := hv₁.exists_hom uVtx
  let eEdge : I ⟶ simplicialOvercategory q₁ := SSet.yonedaEquiv.symm eSimp
  have heEdge_0 : stdSimplex.δ (1 : Fin 2) ≫ eEdge = SSet.yonedaEquiv.symm uVtx := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact heSrc
  have heEdge_1 : stdSimplex.δ (0 : Fin 2) ≫ eEdge = SSet.yonedaEquiv.symm v₁ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact heTgt
  let e : simplicialJoin I K ⟶ C := (simplicialOvercategoryHomEquiv q₁ I eEdge).val
  have he_0 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ e = u := by
    have h1 := simplicialOvercategoryHomEquiv_naturality q₁ (stdSimplex.δ (1 : Fin 2)) eEdge
    rw [heEdge_0] at h1
    dsimp only [uVtx] at h1
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1
    exact h1.symm
  have he_1 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ e = q₁Bar := by
    have h1 := simplicialOvercategoryHomEquiv_naturality q₁ (stdSimplex.δ (0 : Fin 2)) eEdge
    rw [heEdge_1] at h1
    exact h1.symm
  let j : I ⟶ C := simplicialJoinInl I K ≫ e
  have hj_src : stdSimplex.δ (1 : Fin 2) ≫ j = c₀ := by
    dsimp only [j]
    rw [← hu_inl, ← he_0, ← Category.assoc, ← Category.assoc, ← simplicialJoinInl_naturality]
  have hj_tgt : stdSimplex.δ (0 : Fin 2) ≫ j = c₁ := by
    dsimp only [j, c₁]
    rw [← he_1, ← Category.assoc, ← Category.assoc, ← simplicialJoinInl_naturality]
  have heq_p₀Bar_p₀ : categoricalEquivalences
      (simplicialOvercategoryRestrict (simplicialJoinInr P K) hp₀Bar_inr) :=
    categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸
        trivialKanFibrations_restrict_of_isFinal p₀ v₀ hv₀)
  have heq_q₁Bar_q₁ : categoricalEquivalences
      (simplicialOvercategoryRestrict (simplicialJoinInr P K) hq₁Bar_inr) :=
    categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸
        trivialKanFibrations_restrict_of_isFinal q₁ v₁ hv₁)
  have heq_e_u : categoricalEquivalences
      (simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) he_0) := by
    have hcomm := iteratedSliceIso_hom_restrict_inner q₁ eEdge (stdSimplex.δ (1 : Fin 2))
    have hu_eq : (simplicialOvercategoryHomEquiv q₁ P (stdSimplex.δ (1 : Fin 2) ≫ eEdge)).val = u := by
      rw [heEdge_0]
      dsimp only [uVtx]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    have hcomm' : (iteratedSliceIso q₁ eEdge).hom ≫
        simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) he_0 =
        simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) rfl ≫
          (iteratedSliceIso q₁ (stdSimplex.δ (1 : Fin 2) ≫ eEdge)).hom ≫
            eqToHom (congrArg simplicialOvercategory hu_eq) := by
      have hgen : ∀ (u' : simplicialJoin P K ⟶ C)
          (h1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ e = u')
          (h2 : u' = u),
          (iteratedSliceIso q₁ eEdge).hom ≫
            simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) he_0 =
          ((iteratedSliceIso q₁ eEdge).hom ≫
            simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) h1) ≫
            eqToHom (congrArg simplicialOvercategory h2) := by
        rintro _ _ rfl
        rw [eqToHom_refl, Category.comp_id]
      rw [hgen _ (simplicialOvercategoryHomEquiv_naturality q₁ (stdSimplex.δ (1 : Fin 2)) eEdge).symm hu_eq,
        hcomm, Category.assoc]
    have heq_edge : categoricalEquivalences
        (simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (rfl : stdSimplex.δ (1 : Fin 2) ≫ eEdge = _)) :=
      categoricalEquivalence_of_rlp_monomorphisms
        (trivialKanFibrations_eq_rlp_monomorphisms ▸
          Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
            (stdSimplex.δ (1 : Fin 2)) leftAnodyneExtensions_initialEndpoint rfl)
    have h1 : categoricalEquivalences ((iteratedSliceIso q₁ eEdge).hom ≫
        simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)) he_0) := by
      rw [hcomm']
      exact categoricalEquivalences.comp_mem _ _ heq_edge
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.of_isIso _))
    exact categoricalEquivalences.of_precomp (iteratedSliceIso q₁ eEdge).hom _
      (categoricalEquivalences.of_isIso _) h1
  obtain ⟨a₀, a₁, ha₀, ha₁, hcomm_j⟩ := sliceChange_homotopic_pointEdge
    hp₀Bar_inr hq₁Bar_inr rfl rfl hw_inr hw_face0 rfl hw_inl hu_inr hu_inl
    he_0 he_1 rfl hj_src hj_tgt heq_p₀Bar_p₀ heq_q₁Bar_q₁ heq_e_u
  let : (simplicialOvercategory (face P 0 ≫ (snd P I ≫ j))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (face P 1 ≫ (snd P I ≫ j))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨gJ, hgJ⟩ := exists_pointSlicePullbackAdjoint hPull j
  obtain ⟨a₀', ha₀'_l, ha₀'_r⟩ := exists_homotopyInverse ha₀
  let g := a₁ ≫ gJ ≫ a₀'
  refine ⟨g, hgJ.of_categoricalEquivalences ha₀ ha₁ hcomm_j ?_⟩
  dsimp only [g]
  have h2 := ha₀'_r.comp_left (a₁ ≫ gJ)
  rw [Category.comp_id] at h2
  simpa only [Category.assoc] using h2

private theorem exists_fatDiagramSlicePullbackAdjoint {K C : SSet.{u}} [C.Quasicategory]
    (hPull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit q c)
    (hKLim : ∀ q : K ⟶ C, ∃ c, IsInfinityLimit q c)
    (h' : K ⊗ Δ[1] ⟶ C) :
    ∃ g : fatOvercategory (face K 1 ≫ h') ⟶ fatOvercategory (face K 0 ≫ h'),
      IsQuasicategoryLeftAdjoint (fatSliceChange h') g := by
  let : (simplicialOvercategory (face K 0 ≫ h')).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (face K 1 ≫ h')).Quasicategory := quasicategory_simplicialOvercategory _
  let : (fatOvercategory (face K 0 ≫ h')).Quasicategory := quasicategory_fatOvercategory _
  let : (fatOvercategory (face K 1 ≫ h')).Quasicategory := quasicategory_fatOvercategory _
  obtain ⟨gS, hgS⟩ := exists_diagramSlicePullbackAdjoint hPull hKLim h'
  have hc0 : categoricalEquivalences (fatOvercategoryComparison (face K 0 ≫ h')) :=
    categoricalEquivalences_fatOvercategoryComparison _
  have hc1 : categoricalEquivalences (fatOvercategoryComparison (face K 1 ≫ h')) :=
    categoricalEquivalences_fatOvercategoryComparison _
  obtain ⟨s0, hs0_l, hs0_r⟩ := exists_homotopyInverse hc0
  obtain ⟨s1, hs1_l, hs1_r⟩ := exists_homotopyInverse hc1
  let g := s1 ≫ gS ≫ fatOvercategoryComparison (face K 0 ≫ h')
  have hL : AreHomotopic (s0 ≫ sliceChange h') (fatSliceChange h' ≫ s1) := by
    apply areHomotopic_cancel_postcomp_equiv hc1
    have h3 := (hs1_r.comp_left (fatSliceChange h')).symm
    rw [Category.comp_id] at h3
    have h4 : AreHomotopic (s0 ≫ sliceChange h' ≫ fatOvercategoryComparison (face K 1 ≫ h'))
        (fatSliceChange h' ≫ s1 ≫ fatOvercategoryComparison (face K 1 ≫ h')) := by
      have ha : AreHomotopic ((s0 ≫ fatOvercategoryComparison (face K 0 ≫ h')) ≫ fatSliceChange h')
          (fatSliceChange h') := by
        simpa only [Category.id_comp] using hs0_r.comp_right (fatSliceChange h')
      have hb : AreHomotopic (s0 ≫ fatOvercategoryComparison (face K 0 ≫ h') ≫ fatSliceChange h')
          (s0 ≫ sliceChange h' ≫ fatOvercategoryComparison (face K 1 ≫ h')) :=
        (areHomotopic_sliceChange_comparison h').symm.comp_left s0
      have ha' : AreHomotopic (s0 ≫ fatOvercategoryComparison (face K 0 ≫ h') ≫ fatSliceChange h')
          (fatSliceChange h') := by
        simpa only [Category.assoc] using ha
      exact hb.symm.trans (ha'.trans h3)
    simpa only [Category.assoc] using h4
  have hR : AreHomotopic (g ≫ s0) (s1 ≫ gS) := by
    dsimp only [g]
    have h1 := (hs0_l.comp_left (s1 ≫ gS))
    rw [Category.comp_id] at h1
    simpa only [Category.assoc] using h1
  have hs0_eq : categoricalEquivalences s0 :=
    (categoricalEquivalences_iff_exists_inverse s0).2
      ⟨fatOvercategoryComparison (face K 0 ≫ h'),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs0_r,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs0_l⟩
  have hs1_eq : categoricalEquivalences s1 :=
    (categoricalEquivalences_iff_exists_inverse s1).2
      ⟨fatOvercategoryComparison (face K 1 ≫ h'),
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs1_r,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hs1_l⟩
  exact ⟨g, hgS.of_categoricalEquivalences hs0_eq hs1_eq hL.symm hR⟩

/-! ### Section 4: Base change and coCartesian triangle composition for relative slices -/

private theorem areHomotopic_of_associatedTransport {K M : SSet.{u}} {q : M ⟶ I.{u}}
    (hq : IsCocartesianFibration q) {p : K ⊗ I ⟶ M} {hp : p ≫ q = snd K I}
    (a b : AssociatedTransport p hp) : AreHomotopic a.functor b.functor := by
  let : InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq |>.1
  let : (correspondenceFiber q 1).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let : (fatOvercategory (endpointDiagram p hp 1)).Quasicategory := quasicategory_fatOvercategory _
  obtain ⟨H, h0, h1⟩ := a.exists_coherentComparison hq b
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder H h0 h1)

private def baseChangePairsIso {Z K S₁ S₂ : SSet.{u}} (a : Z ⟶ S₁) (i : S₁ ⟶ S₂) :
    RelativeFatJoin.pairs (Over.mk a) (ParametrizedFatOvercategory.productOver K S₁) ≅
      RelativeFatJoin.pairs (Over.mk (a ≫ i)) (ParametrizedFatOvercategory.productOver K S₂) where
  hom := pullback.lift (RelativeFatJoin.first _ _) (RelativeFatJoin.second _ _ ≫ (K ◁ i)) (by
    change pullback.fst _ _ ≫ a ≫ i = (pullback.snd _ _ ≫ (K ◁ i)) ≫ snd K S₂
    rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ i) (pullback.condition (f := (Over.mk a).hom)
      (g := (ParametrizedFatOvercategory.productOver K S₁).hom)))
  inv := pullback.lift (RelativeFatJoin.first _ _)
    (lift (RelativeFatJoin.second _ _ ≫ fst K S₂) (RelativeFatJoin.first _ _ ≫ a)) (by
      change pullback.fst _ _ ≫ a = lift _ _ ≫ snd K S₁
      rw [lift_snd])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, pullback.lift_snd_assoc, whiskerLeft_fst]
      · simp only [Category.assoc, lift_snd, pullback.lift_fst_assoc]
        exact pullback.condition
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, pullback.lift_snd_assoc, whiskerLeft_fst, lift_fst]
      · simp only [Category.assoc, pullback.lift_snd_assoc, whiskerLeft_snd]
        rw [← Category.assoc, lift_snd, Category.assoc]
        exact pullback.condition (f := (Over.mk (a ≫ i)).hom)
          (g := (ParametrizedFatOvercategory.productOver K S₂).hom)

@[reassoc (attr := simp)]
private theorem baseChangePairsIso_hom_first {Z K S₁ S₂ : SSet.{u}} (a : Z ⟶ S₁) (i : S₁ ⟶ S₂) :
    (baseChangePairsIso (K := K) a i).hom ≫ RelativeFatJoin.first _ _ =
      RelativeFatJoin.first _ _ :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
private theorem baseChangePairsIso_hom_second {Z K S₁ S₂ : SSet.{u}} (a : Z ⟶ S₁) (i : S₁ ⟶ S₂) :
    (baseChangePairsIso (K := K) a i).hom ≫ RelativeFatJoin.second _ _ =
      RelativeFatJoin.second _ _ ≫ (K ◁ i) :=
  pullback.lift_snd ..

@[reassoc (attr := simp)]
private theorem baseChangePairsIso_inv_first {Z K S₁ S₂ : SSet.{u}} (a : Z ⟶ S₁) (i : S₁ ⟶ S₂) :
    (baseChangePairsIso (K := K) a i).inv ≫ RelativeFatJoin.first _ _ =
      RelativeFatJoin.first _ _ :=
  pullback.lift_fst ..

@[reassoc]
private theorem baseChangePairsIso_inv_second_whisker {Z K S₁ S₂ : SSet.{u}}
    (a : Z ⟶ S₁) (i : S₁ ⟶ S₂) :
    (baseChangePairsIso (K := K) a i).inv ≫ RelativeFatJoin.second _ _ ≫ (K ◁ i) =
      RelativeFatJoin.second _ _ := by
  rw [← baseChangePairsIso_hom_second, Iso.inv_hom_id_assoc]

private def baseChangeJoinMap {Z K S₁ S₂ : SSet.{u}} (a : Z ⟶ S₁) (i : S₁ ⟶ S₂) :
    RelativeFatJoin.carrier (Over.mk a) (ParametrizedFatOvercategory.productOver K S₁) ⟶
      RelativeFatJoin.carrier (Over.mk (a ≫ i)) (ParametrizedFatOvercategory.productOver K S₂) :=
  let X₁ := Over.mk a
  let Y₁ := ParametrizedFatOvercategory.productOver K S₁
  let X₂ := Over.mk (a ≫ i)
  let Y₂ := ParametrizedFatOvercategory.productOver K S₂
  RelativeFatJoin.desc (X := X₁) (Y := Y₁)
    (RelativeFatJoin.inl X₂ Y₂)
    (((baseChangePairsIso (K := K) a i).hom ▷ I) ≫ RelativeFatJoin.middle X₂ Y₂)
    ((K ◁ i) ≫ RelativeFatJoin.inr X₂ Y₂)
    (by rw [SSet.ι₀_comp_assoc, RelativeFatJoin.ι₀_middle, baseChangePairsIso_hom_first_assoc])
    (by rw [SSet.ι₁_comp_assoc, RelativeFatJoin.ι₁_middle, baseChangePairsIso_hom_second_assoc])

private theorem baseChangeJoinMap_over {Z K S₁ S₂ : SSet.{u}} (a : Z ⟶ S₁) (i : S₁ ⟶ S₂) :
    baseChangeJoinMap (K := K) a i ≫
        RelativeFatJoin.projection (Over.mk (a ≫ i)) (ParametrizedFatOvercategory.productOver K S₂) =
      RelativeFatJoin.projection (Over.mk a) (ParametrizedFatOvercategory.productOver K S₁) ≫ i := by
  apply RelativeFatJoin.hom_ext
  · simp [baseChangeJoinMap]
  · simp [baseChangeJoinMap, RelativeFatJoin.cylinderProjection]
  · simp [baseChangeJoinMap]

private def baseChangeExtension {K Z M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    (m : M₁ ⟶ M₂) (i : S₁ ⟶ S₂) (hm : m ≫ q₂ = q₁ ≫ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂) (a : Z ⟶ S₁)
    (d₁ : ParametrizedFatOvercategory.Extensions a q₁ p₁ hp₁) :
    ParametrizedFatOvercategory.Extensions (a ≫ i) q₂ p₂ hp₂ := by
  let X₁ := Over.mk a
  let Y₁ := ParametrizedFatOvercategory.productOver K S₁
  let X₂ := Over.mk (a ≫ i)
  let Y₂ := ParametrizedFatOvercategory.productOver K S₂
  have hd₁ : d₁.val.left ≫ q₁ = RelativeFatJoin.projection X₁ Y₁ := Over.w d₁.val
  let left : X₂ ⟶ Over.mk q₂ :=
    Over.homMk (RelativeFatJoin.inl X₁ Y₁ ≫ d₁.val.left ≫ m) (by
      change (RelativeFatJoin.inl X₁ Y₁ ≫ d₁.val.left ≫ m) ≫ q₂ = a ≫ i
      rw [Category.assoc, Category.assoc, hm, ← Category.assoc d₁.val.left, hd₁,
        ← Category.assoc, RelativeFatJoin.inl_projection]
      rfl)
  let middle : RelativeFatJoin.cylinderOver X₂ Y₂ ⟶ Over.mk q₂ :=
    Over.homMk (((baseChangePairsIso (K := K) a i).inv ▷ I) ≫
        RelativeFatJoin.middle X₁ Y₁ ≫ d₁.val.left ≫ m) (by
      change (((baseChangePairsIso (K := K) a i).inv ▷ I) ≫
        RelativeFatJoin.middle X₁ Y₁ ≫ d₁.val.left ≫ m) ≫ q₂ =
        RelativeFatJoin.cylinderProjection X₂ Y₂
      rw [Category.assoc, Category.assoc, Category.assoc, hm, ← Category.assoc d₁.val.left,
        hd₁, ← Category.assoc (RelativeFatJoin.middle X₁ Y₁),
        RelativeFatJoin.middle_projection]
      dsimp only [RelativeFatJoin.cylinderProjection, I]
      rw [← Category.assoc ((baseChangePairsIso (K := K) a i).inv ▷ Δ[1]),
        whiskerRight_fst_assoc, baseChangePairsIso_inv_first_assoc]
      rfl)
  let right : Y₂ ⟶ Over.mk q₂ := Over.homMk p₂ hp₂
  have h₀ : SSet.ι₀ ≫ middle.left = RelativeFatJoin.first X₂ Y₂ ≫ left.left := by
    change SSet.ι₀ ≫ ((baseChangePairsIso (K := K) a i).inv ▷ I) ≫
      RelativeFatJoin.middle X₁ Y₁ ≫ d₁.val.left ≫ m =
      RelativeFatJoin.first X₂ Y₂ ≫ RelativeFatJoin.inl X₁ Y₁ ≫ d₁.val.left ≫ m
    rw [SSet.ι₀_comp_assoc, RelativeFatJoin.ι₀_middle_assoc, baseChangePairsIso_inv_first_assoc]
  have h₁ : SSet.ι₁ ≫ middle.left = RelativeFatJoin.second X₂ Y₂ ≫ right.left := by
    change SSet.ι₁ ≫ ((baseChangePairsIso (K := K) a i).inv ▷ I) ≫
      RelativeFatJoin.middle X₁ Y₁ ≫ d₁.val.left ≫ m = RelativeFatJoin.second X₂ Y₂ ≫ p₂
    rw [SSet.ι₁_comp_assoc, RelativeFatJoin.ι₁_middle_assoc]
    have hinr : RelativeFatJoin.inr X₁ Y₁ ≫ d₁.val.left = p₁ := congrArg Over.Hom.left d₁.property
    rw [← Category.assoc (RelativeFatJoin.inr X₁ Y₁), hinr, hp,
      baseChangePairsIso_inv_second_whisker_assoc]
  exact ⟨RelativeFatJoin.descOver X₂ Y₂ left middle right h₀ h₁,
    RelativeFatJoin.inrOver_descOver X₂ Y₂ left middle right h₀ h₁⟩

private theorem baseChangeExtension_inl {K Z M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    (m : M₁ ⟶ M₂) (i : S₁ ⟶ S₂) (hm : m ≫ q₂ = q₁ ≫ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂) (a : Z ⟶ S₁)
    (d₁ : ParametrizedFatOvercategory.Extensions a q₁ p₁ hp₁) :
    RelativeFatJoin.inl (Over.mk (a ≫ i)) (ParametrizedFatOvercategory.productOver K S₂) ≫
        (baseChangeExtension m i hm p₁ hp₁ p₂ hp₂ hp a d₁).val.left =
      RelativeFatJoin.inl (Over.mk a) (ParametrizedFatOvercategory.productOver K S₁) ≫
        d₁.val.left ≫ m := by
  unfold baseChangeExtension
  exact congrArg Over.Hom.left (RelativeFatJoin.inlOver_descOver ..)

private theorem baseChangeExtension_middle {K Z M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    (m : M₁ ⟶ M₂) (i : S₁ ⟶ S₂) (hm : m ≫ q₂ = q₁ ≫ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂) (a : Z ⟶ S₁)
    (d₁ : ParametrizedFatOvercategory.Extensions a q₁ p₁ hp₁) :
    RelativeFatJoin.middle (Over.mk (a ≫ i)) (ParametrizedFatOvercategory.productOver K S₂) ≫
        (baseChangeExtension m i hm p₁ hp₁ p₂ hp₂ hp a d₁).val.left =
      ((baseChangePairsIso (K := K) a i).inv ▷ I) ≫
        RelativeFatJoin.middle (Over.mk a) (ParametrizedFatOvercategory.productOver K S₁) ≫
          d₁.val.left ≫ m := by
  unfold baseChangeExtension
  exact congrArg Over.Hom.left (RelativeFatJoin.middleOver_descOver ..)

private theorem baseChangeJoinMap_comp_baseChangeExtension
    {K Z M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    (m : M₁ ⟶ M₂) (i : S₁ ⟶ S₂) (hm : m ≫ q₂ = q₁ ≫ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂) (a : Z ⟶ S₁)
    (d₁ : ParametrizedFatOvercategory.Extensions a q₁ p₁ hp₁) :
    baseChangeJoinMap (K := K) a i ≫
        (baseChangeExtension m i hm p₁ hp₁ p₂ hp₂ hp a d₁).val.left =
      d₁.val.left ≫ m := by
  apply RelativeFatJoin.hom_ext
  · rw [baseChangeJoinMap, RelativeFatJoin.inl_desc_assoc]
    exact baseChangeExtension_inl m i hm p₁ hp₁ p₂ hp₂ hp a d₁
  · rw [baseChangeJoinMap, RelativeFatJoin.middle_desc_assoc, Category.assoc,
      baseChangeExtension_middle, ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  · rw [baseChangeJoinMap, RelativeFatJoin.inr_desc_assoc]
    have hinr : RelativeFatJoin.inr (Over.mk (a ≫ i))
        (ParametrizedFatOvercategory.productOver K S₂) ≫
        (baseChangeExtension m i hm p₁ hp₁ p₂ hp₂ hp a d₁).val.left = p₂ :=
      congrArg Over.Hom.left (baseChangeExtension m i hm p₁ hp₁ p₂ hp₂ hp a d₁).property
    have hinr1 : RelativeFatJoin.inr (Over.mk a)
        (ParametrizedFatOvercategory.productOver K S₁) ≫ d₁.val.left = p₁ :=
      congrArg Over.Hom.left d₁.property
    rw [Category.assoc, hinr, ← hp, ← Category.assoc, hinr1]

private def mapParametrizedFatOvercategoryOver
    {K M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    (m : M₁ ⟶ M₂) (i : S₁ ⟶ S₂) (hm : m ≫ q₂ = q₁ ≫ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂) :
    Over.mk ((ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁) ≫ i) ⟶
      ParametrizedFatOvercategory.overObj q₂ p₂ :=
  (ParametrizedFatOvercategory.homEquiv _ q₂ p₂ hp₂).symm
    (baseChangeExtension m i hm p₁ hp₁ p₂ hp₂ hp _
      (ParametrizedFatOvercategory.homEquiv _ q₁ p₁ hp₁ (𝟙 _)))

private def mapParametrizedFatOvercategory
    {K M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    (m : M₁ ⟶ M₂) (i : S₁ ⟶ S₂) (hm : m ≫ q₂ = q₁ ≫ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂) :
    ParametrizedFatOvercategory.obj q₁ p₁ ⟶ ParametrizedFatOvercategory.obj q₂ p₂ :=
  (mapParametrizedFatOvercategoryOver m i hm p₁ hp₁ p₂ hp₂ hp).left

private theorem mapParametrizedFatOvercategory_over
    {K M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    (m : M₁ ⟶ M₂) (i : S₁ ⟶ S₂) (hm : m ≫ q₂ = q₁ ≫ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂) :
    mapParametrizedFatOvercategory m i hm p₁ hp₁ p₂ hp₂ hp ≫
        (ParametrizedFatOvercategory.projection q₂ p₂ ≫ q₂) =
      (ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁) ≫ i :=
  Over.w (mapParametrizedFatOvercategoryOver m i hm p₁ hp₁ p₂ hp₂ hp)

private theorem mapParametrizedFatOvercategory_projection
    {K M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    (m : M₁ ⟶ M₂) (i : S₁ ⟶ S₂) (hm : m ≫ q₂ = q₁ ≫ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂) :
    mapParametrizedFatOvercategory m i hm p₁ hp₁ p₂ hp₂ hp ≫
        ParametrizedFatOvercategory.projection q₂ p₂ =
      ParametrizedFatOvercategory.projection q₁ p₁ ≫ m := by
  have h1 := congrArg Over.Hom.left (ParametrizedFatOvercategory.homEquiv_inl
    ((ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁) ≫ i) q₂ p₂ hp₂
    (mapParametrizedFatOvercategoryOver m i hm p₁ hp₁ p₂ hp₂ hp))
  have h2 := congrArg Over.Hom.left (ParametrizedFatOvercategory.homEquiv_inl
    (ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁) q₁ p₁ hp₁ (𝟙 _))
  rw [mapParametrizedFatOvercategoryOver, Equiv.apply_symm_apply] at h1
  simp only [Over.comp_left, RelativeFatJoin.inlOver_left,
    ParametrizedFatOvercategory.projectionOver_left, Category.id_comp] at h1 h2
  have h3 := baseChangeExtension_inl m i hm p₁ hp₁ p₂ hp₂ hp _
    (ParametrizedFatOvercategory.homEquiv _ q₁ p₁ hp₁ (𝟙 _))
  change _ = mapParametrizedFatOvercategory m i hm p₁ hp₁ p₂ hp₂ hp ≫
    ParametrizedFatOvercategory.projection q₂ p₂ at h1
  rw [← h1, h3, ← Category.assoc, h2]

private theorem mapProbe_inl {K S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    RelativeFatJoin.inl X (ParametrizedFatOvercategory.productOver K S) ≫
      (ParametrizedFatOvercategory.mapProbe (K := K) f).left =
      f.left ≫ RelativeFatJoin.inl Y (ParametrizedFatOvercategory.productOver K S) := by
  unfold ParametrizedFatOvercategory.mapProbe
  exact congrArg Over.Hom.left (RelativeFatJoin.inlOver_descOver ..)

private theorem mapProbe_middle {K S : SSet.{u}} {X Y : Over S} (f : X ⟶ Y) :
    RelativeFatJoin.middle X (ParametrizedFatOvercategory.productOver K S) ≫
      (ParametrizedFatOvercategory.mapProbe (K := K) f).left =
      (ParametrizedFatOvercategory.probePairsMap (K := K) f ▷ I) ≫
        RelativeFatJoin.middle Y (ParametrizedFatOvercategory.productOver K S) := by
  unfold ParametrizedFatOvercategory.mapProbe
  exact congrArg Over.Hom.left (RelativeFatJoin.middleOver_descOver ..)

private theorem homEquiv_comp_mapParametrizedFatOvercategory
    {K Z M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    (m : M₁ ⟶ M₂) (i : S₁ ⟶ S₂) (hm : m ≫ q₂ = q₁ ≫ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂) {a : Z ⟶ S₁}
    (f : Over.mk a ⟶ ParametrizedFatOvercategory.overObj q₁ p₁) :
    have hf_w : f.left ≫ ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁ = a := Over.w f
    let f₂ : Over.mk (a ≫ i) ⟶ ParametrizedFatOvercategory.overObj q₂ p₂ :=
      Over.homMk (f.left ≫ mapParametrizedFatOvercategory m i hm p₁ hp₁ p₂ hp₂ hp) (by
        change (f.left ≫ mapParametrizedFatOvercategory m i hm p₁ hp₁ p₂ hp₂ hp) ≫
          (ParametrizedFatOvercategory.projection q₂ p₂ ≫ q₂) = a ≫ i
        rw [Category.assoc, mapParametrizedFatOvercategory_over, ← Category.assoc, hf_w])
    (ParametrizedFatOvercategory.homEquiv (a ≫ i) q₂ p₂ hp₂ f₂).val =
      (baseChangeExtension m i hm p₁ hp₁ p₂ hp₂ hp a
        (ParametrizedFatOvercategory.homEquiv a q₁ p₁ hp₁ f)).val := by
  intro hf_w f₂
  let fOver : Over.mk (a ≫ i) ⟶ Over.mk ((ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁) ≫ i) :=
    Over.homMk f.left (by
      change f.left ≫ (ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁) ≫ i = a ≫ i
      rw [← Category.assoc, hf_w])
  have hf₂ : f₂ = fOver ≫ mapParametrizedFatOvercategoryOver m i hm p₁ hp₁ p₂ hp₂ hp := by
    apply Over.OverMorphism.ext
    rfl
  rw [hf₂, ParametrizedFatOvercategory.homEquiv_precomp]
  rw [mapParametrizedFatOvercategoryOver, Equiv.apply_symm_apply]
  have hf₁ := ParametrizedFatOvercategory.homEquiv_precomp (K := K) q₁ p₁ hp₁
    (f := (f : Over.mk a ⟶ Over.mk (ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁)))
    (g := 𝟙 _)
  rw [Category.comp_id] at hf₁
  apply RelativeFatJoin.hom_ext_over
  · apply Over.OverMorphism.ext
    simp only [Over.comp_left, RelativeFatJoin.inlOver_left]
    rw [← Category.assoc, mapProbe_inl fOver, Category.assoc,
      baseChangeExtension_inl, baseChangeExtension_inl, hf₁, Over.comp_left,
      Category.assoc (ParametrizedFatOvercategory.mapProbe (K := K)
        (f : Over.mk a ⟶ Over.mk (ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁))).left,
      ← Category.assoc (RelativeFatJoin.inl (Over.mk a) _),
      mapProbe_inl (f : Over.mk a ⟶ Over.mk (ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁))]
    simp only [Category.assoc]; rfl
  · apply Over.OverMorphism.ext
    simp only [Over.comp_left, RelativeFatJoin.middleOver_left]
    rw [← Category.assoc, mapProbe_middle fOver, Category.assoc,
      baseChangeExtension_middle, baseChangeExtension_middle, hf₁, Over.comp_left,
      Category.assoc (ParametrizedFatOvercategory.mapProbe (K := K)
        (f : Over.mk a ⟶ Over.mk (ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁))).left,
      ← Category.assoc (RelativeFatJoin.middle (Over.mk a) _),
      mapProbe_middle (f : Over.mk a ⟶ Over.mk (ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁))]
    have hPair : ParametrizedFatOvercategory.probePairsMap (K := K) fOver ≫
          (baseChangePairsIso (K := K) (ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁) i).inv =
        (baseChangePairsIso (K := K) a i).inv ≫
          ParametrizedFatOvercategory.probePairsMap (K := K)
            (f : Over.mk a ⟶ Over.mk (ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁)) := by
      apply pullback.hom_ext
      · simp only [Category.assoc, baseChangePairsIso_inv_first, baseChangePairsIso_inv_first_assoc,
          ParametrizedFatOvercategory.probePairsMap_first]
        rfl
      · simp only [Category.assoc, ParametrizedFatOvercategory.probePairsMap_second]
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, baseChangePairsIso, pullback.lift_snd_assoc, lift_fst,
            ParametrizedFatOvercategory.probePairsMap_second_assoc]
        · simp only [Category.assoc, baseChangePairsIso, pullback.lift_snd_assoc, lift_snd,
            ParametrizedFatOvercategory.probePairsMap_first_assoc]
          exact congrArg (RelativeFatJoin.first _ _ ≫ ·) hf_w
    rw [← Category.assoc (ParametrizedFatOvercategory.probePairsMap (K := K) fOver ▷ I),
      ← comp_whiskerRight, hPair, comp_whiskerRight, Category.assoc, Category.assoc]
  · rw [← Category.assoc]
    have h1 : RelativeFatJoin.inrOver _ _ ≫ ParametrizedFatOvercategory.mapProbe (K := K) fOver =
        RelativeFatJoin.inrOver _ _ := by
      unfold ParametrizedFatOvercategory.mapProbe
      exact RelativeFatJoin.inrOver_descOver ..
    rw [h1]
    exact (baseChangeExtension m i hm p₁ hp₁ p₂ hp₂ hp _ _).property.trans
      (baseChangeExtension m i hm p₁ hp₁ p₂ hp₂ hp a _).property.symm

private def baseChangePullbackLift
    {K M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    {m : M₁ ⟶ M₂} {i : S₁ ⟶ S₂} (pb : IsPullback m q₁ q₂ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂)
    (s : PullbackCone (ParametrizedFatOvercategory.projection q₂ p₂ ≫ q₂) i) :
    Over.mk s.snd ⟶ ParametrizedFatOvercategory.overObj q₁ p₁ :=
  let a := s.snd
  let gOver : Over.mk (a ≫ i) ⟶ ParametrizedFatOvercategory.overObj q₂ p₂ :=
    Over.homMk s.fst s.condition
  let d₂ := ParametrizedFatOvercategory.homEquiv (a ≫ i) q₂ p₂ hp₂ gOver
  have hd₂_w : d₂.val.left ≫ q₂ =
      RelativeFatJoin.projection (Over.mk (a ≫ i)) (ParametrizedFatOvercategory.productOver K S₂) :=
    Over.w d₂.val
  let d₁Left := pb.lift (baseChangeJoinMap (K := K) a i ≫ d₂.val.left)
    (RelativeFatJoin.projection (Over.mk a) (ParametrizedFatOvercategory.productOver K S₁))
    (by rw [Category.assoc, hd₂_w, baseChangeJoinMap_over])
  let d₁ : ParametrizedFatOvercategory.Extensions a q₁ p₁ hp₁ :=
    ⟨Over.homMk d₁Left (pb.lift_snd _ _ _), by
      apply Over.OverMorphism.ext
      apply pb.hom_ext
      · change (RelativeFatJoin.inr _ _ ≫ d₁Left) ≫ m = p₁ ≫ m
        rw [Category.assoc, pb.lift_fst, baseChangeJoinMap, RelativeFatJoin.inr_desc_assoc,
          Category.assoc,
          show RelativeFatJoin.inr _ _ ≫ d₂.val.left = p₂ from congrArg Over.Hom.left d₂.property,
          hp]
      · change (RelativeFatJoin.inr _ _ ≫ d₁Left) ≫ q₁ = p₁ ≫ q₁
        rw [Category.assoc, pb.lift_snd, RelativeFatJoin.inr_projection, hp₁]
        rfl⟩
  (ParametrizedFatOvercategory.homEquiv a q₁ p₁ hp₁).symm d₁

private theorem baseChangePullbackLift_fac_left
    {K M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    {m : M₁ ⟶ M₂} {i : S₁ ⟶ S₂} (pb : IsPullback m q₁ q₂ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂)
    (s : PullbackCone (ParametrizedFatOvercategory.projection q₂ p₂ ≫ q₂) i) :
    (baseChangePullbackLift pb p₁ hp₁ p₂ hp₂ hp s).left ≫
      mapParametrizedFatOvercategory m i pb.w p₁ hp₁ p₂ hp₂ hp = s.fst := by
  let a := s.snd
  let gOver : Over.mk (a ≫ i) ⟶ ParametrizedFatOvercategory.overObj q₂ p₂ :=
    Over.homMk s.fst s.condition
  let d₂ := ParametrizedFatOvercategory.homEquiv (a ≫ i) q₂ p₂ hp₂ gOver
  let fOver := baseChangePullbackLift pb p₁ hp₁ p₂ hp₂ hp s
  have hf_w : fOver.left ≫ ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁ = a := Over.w fOver
  let f₂ : Over.mk (a ≫ i) ⟶ ParametrizedFatOvercategory.overObj q₂ p₂ :=
    Over.homMk (fOver.left ≫ mapParametrizedFatOvercategory m i pb.w p₁ hp₁ p₂ hp₂ hp) (by
      change (fOver.left ≫ mapParametrizedFatOvercategory m i pb.w p₁ hp₁ p₂ hp₂ hp) ≫
        (ParametrizedFatOvercategory.projection q₂ p₂ ≫ q₂) = a ≫ i
      rw [Category.assoc, mapParametrizedFatOvercategory_over, ← Category.assoc, hf_w])
  have hEq : f₂ = gOver := by
    apply (ParametrizedFatOvercategory.homEquiv (a ≫ i) q₂ p₂ hp₂).injective
    apply Subtype.ext
    have h1 := homEquiv_comp_mapParametrizedFatOvercategory m i pb.w p₁ hp₁ p₂ hp₂ hp fOver
    dsimp only at h1
    rw [show (ParametrizedFatOvercategory.homEquiv (a ≫ i) q₂ p₂ hp₂ f₂).val =
      (baseChangeExtension m i pb.w p₁ hp₁ p₂ hp₂ hp a
        (ParametrizedFatOvercategory.homEquiv a q₁ p₁ hp₁ fOver)).val from h1]
    have hd₂_w : d₂.val.left ≫ q₂ =
        RelativeFatJoin.projection (Over.mk (a ≫ i)) (ParametrizedFatOvercategory.productOver K S₂) :=
      Over.w d₂.val
    have hL_hom : (ParametrizedFatOvercategory.homEquiv a q₁ p₁ hp₁ fOver).val.left =
        pb.lift (baseChangeJoinMap (K := K) a i ≫ d₂.val.left)
          (RelativeFatJoin.projection (Over.mk a) (ParametrizedFatOvercategory.productOver K S₁))
          (by
            rw [Category.assoc, hd₂_w, baseChangeJoinMap_over]) := by
      dsimp only [fOver, baseChangePullbackLift]
      rw [Equiv.apply_symm_apply]
      rfl
    apply RelativeFatJoin.hom_ext_over
    · apply Over.OverMorphism.ext
      simp only [Over.comp_left, RelativeFatJoin.inlOver_left]
      rw [baseChangeExtension_inl, hL_hom, pb.lift_fst, baseChangeJoinMap,
        RelativeFatJoin.inl_desc_assoc]
    · apply Over.OverMorphism.ext
      simp only [Over.comp_left, RelativeFatJoin.middleOver_left]
      rw [baseChangeExtension_middle, hL_hom, pb.lift_fst, baseChangeJoinMap,
        RelativeFatJoin.middle_desc_assoc,
        ← Category.assoc ((baseChangePairsIso (K := K) a i).inv ▷ I),
        ← Category.assoc ((baseChangePairsIso (K := K) a i).inv ▷ I),
        ← comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
    · exact (baseChangeExtension m i pb.w p₁ hp₁ p₂ hp₂ hp a _).property.trans d₂.property.symm
  exact congrArg Over.Hom.left hEq

private theorem baseChangePullbackLift_uniq
    {K M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    {m : M₁ ⟶ M₂} {i : S₁ ⟶ S₂} (pb : IsPullback m q₁ q₂ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂)
    (s : PullbackCone (ParametrizedFatOvercategory.projection q₂ p₂ ≫ q₂) i)
    (l : s.pt ⟶ ParametrizedFatOvercategory.obj q₁ p₁)
    (hl₁ : l ≫ mapParametrizedFatOvercategory m i pb.w p₁ hp₁ p₂ hp₂ hp = s.fst)
    (hl₂ : l ≫ ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁ = s.snd) :
    l = (baseChangePullbackLift pb p₁ hp₁ p₂ hp₂ hp s).left := by
  let lOver : Over.mk s.snd ⟶ ParametrizedFatOvercategory.overObj q₁ p₁ := Over.homMk l hl₂
  have hEq : lOver = baseChangePullbackLift pb p₁ hp₁ p₂ hp₂ hp s := by
    apply (ParametrizedFatOvercategory.homEquiv s.snd q₁ p₁ hp₁).injective
    apply Subtype.ext
    dsimp only [baseChangePullbackLift]
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    apply pb.hom_ext
    · change (ParametrizedFatOvercategory.homEquiv s.snd q₁ p₁ hp₁ lOver).val.left ≫ m =
        pb.lift _ _ _ ≫ m
      rw [pb.lift_fst]
      have h1 := homEquiv_comp_mapParametrizedFatOvercategory m i pb.w p₁ hp₁ p₂ hp₂ hp lOver
      dsimp only at h1
      have hlOver_w : lOver.left ≫ ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁ = s.snd :=
        Over.w lOver
      have h2 : (Over.homMk (lOver.left ≫ mapParametrizedFatOvercategory m i pb.w p₁ hp₁ p₂ hp₂ hp)
          (by
            change (lOver.left ≫ mapParametrizedFatOvercategory m i pb.w p₁ hp₁ p₂ hp₂ hp) ≫
              (ParametrizedFatOvercategory.projection q₂ p₂ ≫ q₂) = s.snd ≫ i
            rw [Category.assoc, mapParametrizedFatOvercategory_over, ← Category.assoc, hlOver_w]) :
          Over.mk (s.snd ≫ i) ⟶ ParametrizedFatOvercategory.overObj q₂ p₂) =
          Over.homMk s.fst s.condition := Over.OverMorphism.ext hl₁
      rw [h2] at h1
      rw [← baseChangeJoinMap_comp_baseChangeExtension m i pb.w p₁ hp₁ p₂ hp₂ hp s.snd
        (ParametrizedFatOvercategory.homEquiv s.snd q₁ p₁ hp₁ lOver),
        ← congrArg Over.Hom.left h1]
    · change (ParametrizedFatOvercategory.homEquiv s.snd q₁ p₁ hp₁ lOver).val.left ≫ q₁ =
        pb.lift _ _ _ ≫ q₁
      rw [pb.lift_snd]
      exact Over.w (ParametrizedFatOvercategory.homEquiv s.snd q₁ p₁ hp₁ lOver).val
  exact congrArg Over.Hom.left hEq

private theorem isPullback_mapParametrizedFatOvercategory
    {K M₁ M₂ S₁ S₂ : SSet.{u}} {q₁ : M₁ ⟶ S₁} {q₂ : M₂ ⟶ S₂}
    {m : M₁ ⟶ M₂} {i : S₁ ⟶ S₂} (pb : IsPullback m q₁ q₂ i)
    (p₁ : K ⊗ S₁ ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K S₁)
    (p₂ : K ⊗ S₂ ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K S₂)
    (hp : p₁ ≫ m = (K ◁ i) ≫ p₂) :
    IsPullback (mapParametrizedFatOvercategory m i pb.w p₁ hp₁ p₂ hp₂ hp)
      (ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁)
      (ParametrizedFatOvercategory.projection q₂ p₂ ≫ q₂) i :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (mapParametrizedFatOvercategory_over m i pb.w p₁ hp₁ p₂ hp₂ hp)
    (fun s ↦ (baseChangePullbackLift pb p₁ hp₁ p₂ hp₂ hp s).left)
    (fun s ↦ baseChangePullbackLift_fac_left pb p₁ hp₁ p₂ hp₂ hp s)
    (fun s ↦ Over.w (baseChangePullbackLift pb p₁ hp₁ p₂ hp₂ hp s))
    (fun s l hl₁ hl₂ ↦ baseChangePullbackLift_uniq pb p₁ hp₁ p₂ hp₂ hp s l hl₁ hl₂))

private theorem relativeFatJoin_eqToHom_inl {Z K S : SSet.{u}} {x y : Z ⟶ S} (h : x = y) :
    RelativeFatJoin.inl (Over.mk x) (ParametrizedFatOvercategory.productOver K S) ≫
      (eqToHom (congrArg (fun a ↦ RelativeFatJoin.obj (Over.mk a)
        (ParametrizedFatOvercategory.productOver K S)) h)).left =
      RelativeFatJoin.inl (Over.mk y) (ParametrizedFatOvercategory.productOver K S) := by
  cases h; exact Category.comp_id _

private theorem relativeFatJoin_eqToHom_middle {Z K S : SSet.{u}} {x y : Z ⟶ S} (h : x = y) :
    RelativeFatJoin.middle (Over.mk x) (ParametrizedFatOvercategory.productOver K S) ≫
      (eqToHom (congrArg (fun a ↦ RelativeFatJoin.obj (Over.mk a)
        (ParametrizedFatOvercategory.productOver K S)) h)).left =
      (eqToHom (congrArg (fun a ↦ RelativeFatJoin.pairs (Over.mk a)
        (ParametrizedFatOvercategory.productOver K S)) h) ▷ I) ≫
        RelativeFatJoin.middle (Over.mk y) (ParametrizedFatOvercategory.productOver K S) := by
  cases h; simp

private theorem relativeFatJoin_eqToHom_inrOver {Z K S : SSet.{u}} {x y : Z ⟶ S} (h : x = y) :
    RelativeFatJoin.inrOver (Over.mk x) (ParametrizedFatOvercategory.productOver K S) ≫
      eqToHom (congrArg (fun a ↦ RelativeFatJoin.obj (Over.mk a)
        (ParametrizedFatOvercategory.productOver K S)) h) =
      RelativeFatJoin.inrOver (Over.mk y) (ParametrizedFatOvercategory.productOver K S) := by
  cases h; exact Category.comp_id _

private theorem relativeFatJoin_eqToHom_first {Z K S : SSet.{u}} {x y : Z ⟶ S} (h : x = y) :
    eqToHom (congrArg (fun a ↦ RelativeFatJoin.pairs (Over.mk a)
        (ParametrizedFatOvercategory.productOver K S)) h) ≫
      RelativeFatJoin.first (Over.mk y) (ParametrizedFatOvercategory.productOver K S) =
      RelativeFatJoin.first (Over.mk x) (ParametrizedFatOvercategory.productOver K S) := by
  cases h; exact Category.id_comp _

private theorem relativeFatJoin_eqToHom_second {Z K S : SSet.{u}} {x y : Z ⟶ S} (h : x = y) :
    eqToHom (congrArg (fun a ↦ RelativeFatJoin.pairs (Over.mk a)
        (ParametrizedFatOvercategory.productOver K S)) h) ≫
      RelativeFatJoin.second (Over.mk y) (ParametrizedFatOvercategory.productOver K S) =
      RelativeFatJoin.second (Over.mk x) (ParametrizedFatOvercategory.productOver K S) := by
  cases h; exact Category.id_comp _

private theorem endpointIso_inv_comp_mapParametrizedFatOvercategory
    {K M₁ M₂ M S : SSet.{u}} {q₁ : M₁ ⟶ I.{u}} {q₂ : M₂ ⟶ I.{u}} {q : M ⟶ S}
    (m₁ : M₁ ⟶ M) (i₁ : I ⟶ S) (hm₁ : m₁ ≫ q = q₁ ≫ i₁)
    (m₂ : M₂ ⟶ M) (i₂ : I ⟶ S) (hm₂ : m₂ ≫ q = q₂ ≫ i₂)
    (p₁ : K ⊗ I ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K I)
    (p₂ : K ⊗ I ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K I)
    (p : K ⊗ S ⟶ M) (hp : p ≫ q = snd K S)
    (hpm₁ : p₁ ≫ m₁ = (K ◁ i₁) ≫ p) (hpm₂ : p₂ ≫ m₂ = (K ◁ i₂) ≫ p)
    (j₁ j₂ : Fin 2)
    (hi : SSet.const (X := P) (stdSimplex.obj₀Equiv.symm j₁) ≫ i₁ =
      SSet.const (X := P) (stdSimplex.obj₀Equiv.symm j₂) ≫ i₂)
    (e : correspondenceFiber q₁ j₁ ⟶ correspondenceFiber q₂ j₂)
    (he_m : e ≫ pullback.fst _ _ ≫ m₂ = pullback.fst _ _ ≫ m₁)
    (he_d : endpointDiagram p₁ hp₁ j₁ ≫ e = endpointDiagram p₂ hp₂ j₂) :
    fatOvercategoryChange (endpointDiagram p₁ hp₁ j₁) (𝟙 K) e ((Category.id_comp _).trans he_d) ≫
        (endpointIso p₂ hp₂ j₂).inv ≫ pullback.fst _ _ ≫
          mapParametrizedFatOvercategory m₂ i₂ hm₂ p₂ hp₂ p hp hpm₂ =
      (endpointIso p₁ hp₁ j₁).inv ≫ pullback.fst _ _ ≫
        mapParametrizedFatOvercategory m₁ i₁ hm₁ p₁ hp₁ p hp hpm₁ := by
  let T := fatOvercategory (endpointDiagram p₁ hp₁ j₁)
  let c₁ : T ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm j₁)
  let c₂ : T ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm j₂)
  have hc : c₁ ≫ i₁ = c₂ ≫ i₂ := by
    dsimp only [c₁, c₂]
    have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm j₁) : T ⟶ I) =
        stdSimplex.isTerminalObj₀.from T ≫ SSet.const (stdSimplex.obj₀Equiv.symm j₁) := by
      rw [SSet.comp_const]
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm j₂) : T ⟶ I) =
        stdSimplex.isTerminalObj₀.from T ≫ SSet.const (stdSimplex.obj₀Equiv.symm j₂) := by
      rw [SSet.comp_const]
    rw [h1, h2, Category.assoc, Category.assoc, hi]
  let lhs₁ : Over.mk c₂ ⟶ ParametrizedFatOvercategory.overObj q₂ p₂ :=
    Over.homMk (fatOvercategoryChange (endpointDiagram p₁ hp₁ j₁) (𝟙 K) e
        ((Category.id_comp _).trans he_d) ≫ (endpointIso p₂ hp₂ j₂).inv ≫ pullback.fst _ _) (by
      change (_ ≫ _ ≫ pullback.fst _ _) ≫ projection q₂ p₂ = c₂
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc,
        SSet.comp_const])
  let rhs₁ : Over.mk c₁ ⟶ ParametrizedFatOvercategory.overObj q₁ p₁ :=
    Over.homMk ((endpointIso p₁ hp₁ j₁).inv ≫ pullback.fst _ _) (by
      change (_ ≫ pullback.fst _ _) ≫ projection q₁ p₁ = c₁
      rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const])
  have hL_ext : (ParametrizedFatOvercategory.homEquiv c₂ q₂ p₂ hp₂ lhs₁).val =
      (AssociatedRelativeOvercategory.relativeExtension p₂ hp₂ j₂ T
        (fatOvercategoryHomEquiv (endpointDiagram p₂ hp₂ j₂) T
          (fatOvercategoryChange (endpointDiagram p₁ hp₁ j₁) (𝟙 K) e
            ((Category.id_comp _).trans he_d)))).val := by
    have h1 : lhs₁ = AssociatedRelativeOvercategory.overProbeEquiv (projection q₂ p₂) j₂
        (fatOvercategoryChange (endpointDiagram p₁ hp₁ j₁) (𝟙 K) e ((Category.id_comp _).trans he_d) ≫
          (endpointIso p₂ hp₂ j₂).inv) := by
      apply Over.OverMorphism.ext; rfl
    have h2 : AssociatedRelativeOvercategory.endpointHomEquiv p₂ hp₂ j₂ T
        (fatOvercategoryChange (endpointDiagram p₁ hp₁ j₁) (𝟙 K) e ((Category.id_comp _).trans he_d) ≫
          (endpointIso p₂ hp₂ j₂).inv) =
        fatOvercategoryChange (endpointDiagram p₁ hp₁ j₁) (𝟙 K) e ((Category.id_comp _).trans he_d) := by
      rw [AssociatedRelativeOvercategory.endpointHomEquiv_precomp, endpointIso,
        Equiv.apply_symm_apply, Category.comp_id]
    have h3 := congrArg (fun x ↦ (AssociatedRelativeOvercategory.extensionEquiv p₂ hp₂ j₂ T).symm
      (fatOvercategoryHomEquiv (endpointDiagram p₂ hp₂ j₂) T x)) h2
    dsimp only [AssociatedRelativeOvercategory.endpointHomEquiv, Equiv.trans_apply] at h3
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← h1] at h3
    exact congrArg Subtype.val h3
  have hR_ext : (ParametrizedFatOvercategory.homEquiv c₁ q₁ p₁ hp₁ rhs₁).val =
      (AssociatedRelativeOvercategory.relativeExtension p₁ hp₁ j₁ T
        (fatOvercategoryHomEquiv (endpointDiagram p₁ hp₁ j₁) T (𝟙 T))).val := by
    have h1 : rhs₁ = AssociatedRelativeOvercategory.overProbeEquiv (projection q₁ p₁) j₁
        (endpointIso p₁ hp₁ j₁).inv := by
      apply Over.OverMorphism.ext; rfl
    have h2 : AssociatedRelativeOvercategory.endpointHomEquiv p₁ hp₁ j₁ T
        (endpointIso p₁ hp₁ j₁).inv = 𝟙 T := by
      rw [endpointIso, Equiv.apply_symm_apply]
    have h3 := congrArg (fun x ↦ (AssociatedRelativeOvercategory.extensionEquiv p₁ hp₁ j₁ T).symm
      (fatOvercategoryHomEquiv (endpointDiagram p₁ hp₁ j₁) T x)) h2
    dsimp only [AssociatedRelativeOvercategory.endpointHomEquiv, Equiv.trans_apply] at h3
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← h1] at h3
    exact congrArg Subtype.val h3
  have hlhs₁_w : lhs₁.left ≫ ParametrizedFatOvercategory.projection q₂ p₂ ≫ q₂ = c₂ := Over.w lhs₁
  have hrhs₁_w : rhs₁.left ≫ ParametrizedFatOvercategory.projection q₁ p₁ ≫ q₁ = c₁ := Over.w rhs₁
  let uL : Over.mk (c₁ ≫ i₁) ⟶ ParametrizedFatOvercategory.overObj q p :=
    Over.homMk (lhs₁.left ≫ mapParametrizedFatOvercategory m₂ i₂ hm₂ p₂ hp₂ p hp hpm₂) (by
      change (lhs₁.left ≫ _) ≫ (ParametrizedFatOvercategory.projection q p ≫ q) = c₁ ≫ i₁
      rw [Category.assoc, mapParametrizedFatOvercategory_over, ← Category.assoc, hlhs₁_w, hc])
  let uR : Over.mk (c₁ ≫ i₁) ⟶ ParametrizedFatOvercategory.overObj q p :=
    Over.homMk (rhs₁.left ≫ mapParametrizedFatOvercategory m₁ i₁ hm₁ p₁ hp₁ p hp hpm₁) (by
      change (rhs₁.left ≫ _) ≫ (ParametrizedFatOvercategory.projection q p ≫ q) = c₁ ≫ i₁
      rw [Category.assoc, mapParametrizedFatOvercategory_over, ← Category.assoc, hrhs₁_w])
  suffices hEq : uL = uR by
    simpa only [uL, uR, lhs₁, rhs₁, Over.homMk_left, Category.assoc] using congrArg Over.Hom.left hEq
  have hCone : (fatOvercategoryHomEquiv (endpointDiagram p₂ hp₂ j₂) T
      (fatOvercategoryChange (endpointDiagram p₁ hp₁ j₁) (𝟙 K) e ((Category.id_comp _).trans he_d))).val =
      (fatOvercategoryHomEquiv (endpointDiagram p₁ hp₁ j₁) T (𝟙 T)).val ≫ e := by
    calc
      _ = (fatOvercategoryHomEquiv (endpointDiagram p₂ hp₂ j₂) T
            (𝟙 T ≫ fatOvercategoryChange (endpointDiagram p₁ hp₁ j₁) (𝟙 K) e
              ((Category.id_comp _).trans he_d))).val := by
        rw [Category.id_comp (fatOvercategoryChange _ _ _ _)]
      _ = _ := by rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
  apply (ParametrizedFatOvercategory.homEquiv (c₁ ≫ i₁) q p hp).injective
  apply Subtype.ext
  have hL_map : (ParametrizedFatOvercategory.homEquiv (c₁ ≫ i₁) q p hp uL).val =
      eqToHom (congrArg (fun x ↦ RelativeFatJoin.obj (Over.mk x)
        (ParametrizedFatOvercategory.productOver K S)) hc) ≫
        (baseChangeExtension m₂ i₂ hm₂ p₂ hp₂ p hp hpm₂ c₂
          (ParametrizedFatOvercategory.homEquiv c₂ q₂ p₂ hp₂ lhs₁)).val := by
    have hgen : ∀ (x : T ⟶ S) (hx : x = c₂ ≫ i₂)
        (w : (lhs₁.left ≫ mapParametrizedFatOvercategory m₂ i₂ hm₂ p₂ hp₂ p hp hpm₂) ≫
          (ParametrizedFatOvercategory.projection q p ≫ q) = x),
        (ParametrizedFatOvercategory.homEquiv x q p hp (Over.homMk _ w)).val =
        eqToHom (congrArg (fun y ↦ RelativeFatJoin.obj (Over.mk y)
          (ParametrizedFatOvercategory.productOver K S)) hx) ≫
          (baseChangeExtension m₂ i₂ hm₂ p₂ hp₂ p hp hpm₂ c₂
            (ParametrizedFatOvercategory.homEquiv c₂ q₂ p₂ hp₂ lhs₁)).val := by
      rintro _ rfl _
      rw [eqToHom_refl, Category.id_comp]
      exact homEquiv_comp_mapParametrizedFatOvercategory m₂ i₂ hm₂ p₂ hp₂ p hp hpm₂ lhs₁
    exact hgen (c₁ ≫ i₁) hc _
  rw [hL_map, homEquiv_comp_mapParametrizedFatOvercategory]
  apply RelativeFatJoin.hom_ext_over
  · apply Over.OverMorphism.ext
    simp only [Over.comp_left, RelativeFatJoin.inlOver_left]
    rw [← Category.assoc, relativeFatJoin_eqToHom_inl hc,
      baseChangeExtension_inl, baseChangeExtension_inl, hL_ext, hR_ext,
      ← Category.assoc (RelativeFatJoin.inl (Over.mk c₂) _),
      ← Category.assoc (RelativeFatJoin.inl (Over.mk c₁) _),
      AssociatedRelativeOvercategory.relativeExtension_inl,
      AssociatedRelativeOvercategory.relativeExtension_inl, hCone]
    simp only [Category.assoc, he_m]
  · apply Over.OverMorphism.ext
    simp only [Over.comp_left, RelativeFatJoin.middleOver_left]
    rw [← Category.assoc, relativeFatJoin_eqToHom_middle hc, Category.assoc,
      baseChangeExtension_middle, baseChangeExtension_middle, hL_ext, hR_ext,
      ← Category.assoc (RelativeFatJoin.middle _ _),
      ← Category.assoc (RelativeFatJoin.middle _ _),
      AssociatedRelativeOvercategory.relativeExtension_middle,
      AssociatedRelativeOvercategory.relativeExtension_middle, hCone]
    have hPair : eqToHom (congrArg (fun x ↦ RelativeFatJoin.pairs (Over.mk x)
          (ParametrizedFatOvercategory.productOver K S)) hc) ≫
        (baseChangePairsIso (K := K) c₂ i₂).inv ≫
        (AssociatedRelativeOvercategory.fiberPairsIso T K j₂).hom =
        (baseChangePairsIso (K := K) c₁ i₁).inv ≫
        (AssociatedRelativeOvercategory.fiberPairsIso T K j₁).hom := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, AssociatedRelativeOvercategory.fiberPairsIso_hom_fst]
        dsimp only [AssociatedRelativeOvercategory.fiberProbe, AssociatedRelativeOvercategory.fixedProbe]
        rw [baseChangePairsIso_inv_first, baseChangePairsIso_inv_first, relativeFatJoin_eqToHom_first hc]
      · have hSnd : ∀ (j : Fin 2), (AssociatedRelativeOvercategory.fiberPairsIso T K j).hom ≫ snd T K =
            RelativeFatJoin.second (Over.mk (SSet.const (stdSimplex.obj₀Equiv.symm j)))
              (ParametrizedFatOvercategory.productOver K I) ≫ fst K I := fun j ↦ by
          dsimp only [AssociatedRelativeOvercategory.fiberPairsIso]
          exact lift_snd _ _
        have hInvSnd : ∀ (a : T ⟶ I) (i : I ⟶ S),
            (baseChangePairsIso (K := K) a i).inv ≫
              RelativeFatJoin.second (Over.mk a) (ParametrizedFatOvercategory.productOver K I) ≫ fst K I =
              RelativeFatJoin.second (Over.mk (a ≫ i)) (ParametrizedFatOvercategory.productOver K S) ≫
                fst K S := fun a i ↦ by
          dsimp only [baseChangePairsIso, RelativeFatJoin.second]
          rw [pullback.lift_snd_assoc, lift_fst]
        rw [Category.assoc, Category.assoc, hSnd j₂, Category.assoc, hSnd j₁]
        change eqToHom (congrArg (fun x ↦ RelativeFatJoin.pairs (Over.mk x)
              (ParametrizedFatOvercategory.productOver K S)) hc) ≫
            ((baseChangePairsIso (K := K) c₂ i₂).inv ≫
              RelativeFatJoin.second (Over.mk c₂) (ParametrizedFatOvercategory.productOver K I) ≫ fst K I) =
          (baseChangePairsIso (K := K) c₁ i₁).inv ≫
            RelativeFatJoin.second (Over.mk c₁) (ParametrizedFatOvercategory.productOver K I) ≫ fst K I
        rw [hInvSnd c₂ i₂, hInvSnd c₁ i₁, ← Category.assoc, relativeFatJoin_eqToHom_second hc]
    simp only [Category.assoc, he_m]
    rw [← Category.assoc _ ((baseChangePairsIso (K := K) c₂ i₂).inv ▷ I), ← comp_whiskerRight,
      ← Category.assoc _ ((AssociatedRelativeOvercategory.fiberPairsIso T K j₂).hom ▷ I),
      ← comp_whiskerRight,
      ← Category.assoc ((baseChangePairsIso (K := K) c₁ i₁).inv ▷ I), ← comp_whiskerRight]
    rw [Category.assoc (eqToHom _), hPair]
  · rw [← Category.assoc, relativeFatJoin_eqToHom_inrOver hc]
    exact (baseChangeExtension m₂ i₂ hm₂ p₂ hp₂ p hp hpm₂ c₂ _).property.trans
      (baseChangeExtension m₁ i₁ hm₁ p₁ hp₁ p hp hpm₁ c₁ _).property.symm

private theorem stdSimplex_const0_δ1_eq_δ2 :
    SSet.const (X := P.{u}) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ stdSimplex.δ (1 : Fin 3) =
      SSet.const (X := P.{u}) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ stdSimplex.δ (2 : Fin 3) := by
  rw [← stdSimplex.δ_one_eq_const]
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
    stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
  rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
  apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext k; fin_cases k; rfl

private theorem stdSimplex_const1_δ2_eq_const0_δ0 :
    SSet.const (X := P.{u}) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ stdSimplex.δ (2 : Fin 3) =
      SSet.const (X := P.{u}) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ stdSimplex.δ (0 : Fin 3) := by
  rw [← stdSimplex.δ_zero_eq_const, ← stdSimplex.δ_one_eq_const]
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) =
    stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
  rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
  apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext k; fin_cases k; rfl

private theorem stdSimplex_const1_δ0_eq_δ1 :
    SSet.const (X := P.{u}) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ stdSimplex.δ (0 : Fin 3) =
      SSet.const (X := P.{u}) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ stdSimplex.δ (1 : Fin 3) := by
  rw [← stdSimplex.δ_zero_eq_const]
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
    stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3))
  rw [← Functor.map_comp, ← Functor.map_comp]; congr 1

private theorem isCocartesianEdge_of_bicartesian_pullback {X' X S' S : SSet.{u}}
    {m : X' ⟶ X} {q' : X' ⟶ S'} {q : X ⟶ S} {i : S' ⟶ S}
    (pb : IsPullback m q' q i) (hq_cart : IsCartesianFibration q)
    (e : I ⟶ X') (he : IsCocartesianEdge q' e) : IsCocartesianEdge q (e ≫ m) :=
  (hq_cart.isCocartesianEdge_iff_isLocallyCocartesianEdge _).2
    ((isLocallyCocartesianEdge_iff_of_isPullback pb e).1 he.isLocallyCocartesianEdge)

private theorem associatedTransport_comp_of_triangle
    {K M M₀ M₁ M₂ : SSet.{u}} {q : M ⟶ (Δ[2] : SSet.{u})}
    (hq_cart : IsCartesianFibration q) (hq_cocart : IsCocartesianFibration q)
    (σ : K ⊗ (Δ[2] : SSet.{u}) ⟶ M) (hσ : σ ≫ q = snd K Δ[2])
    {q₀ : M₀ ⟶ I.{u}} {q₁ : M₁ ⟶ I.{u}} {q₂ : M₂ ⟶ I.{u}}
    (hq₀ : IsCocartesianFibration q₀) (hq₁ : IsCocartesianFibration q₁)
    (hq₂ : IsCocartesianFibration q₂)
    (m₀ : M₀ ⟶ M) (m₁ : M₁ ⟶ M) (m₂ : M₂ ⟶ M)
    (pb₀ : IsPullback m₀ q₀ q (stdSimplex.δ (0 : Fin 3)))
    (pb₁ : IsPullback m₁ q₁ q (stdSimplex.δ (1 : Fin 3)))
    (pb₂ : IsPullback m₂ q₂ q (stdSimplex.δ (2 : Fin 3)))
    (p₀ : K ⊗ I ⟶ M₀) (hp₀ : p₀ ≫ q₀ = snd K I) (hpm₀ : p₀ ≫ m₀ = (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ σ)
    (p₁ : K ⊗ I ⟶ M₁) (hp₁ : p₁ ≫ q₁ = snd K I) (hpm₁ : p₁ ≫ m₁ = (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ)
    (p₂ : K ⊗ I ⟶ M₂) (hp₂ : p₂ ≫ q₂ = snd K I) (hpm₂ : p₂ ≫ m₂ = (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ σ)
    (e₀ : correspondenceFiber q₁ 0 ⟶ correspondenceFiber q₂ 0)
    (he₀_m : e₀ ≫ pullback.fst _ _ ≫ m₂ = pullback.fst _ _ ≫ m₁)
    (he₀_d : endpointDiagram p₁ hp₁ 0 ≫ e₀ = endpointDiagram p₂ hp₂ 0)
    (e₁ : correspondenceFiber q₂ 1 ⟶ correspondenceFiber q₀ 0)
    (he₁_m : e₁ ≫ pullback.fst _ _ ≫ m₀ = pullback.fst _ _ ≫ m₂)
    (he₁_d : endpointDiagram p₂ hp₂ 1 ≫ e₁ = endpointDiagram p₀ hp₀ 0)
    (e₂ : correspondenceFiber q₀ 1 ⟶ correspondenceFiber q₁ 1)
    (he₂_m : e₂ ≫ pullback.fst _ _ ≫ m₁ = pullback.fst _ _ ≫ m₀)
    (he₂_d : endpointDiagram p₀ hp₀ 1 ≫ e₂ = endpointDiagram p₁ hp₁ 1)
    (r₂ : AssociatedTransport p₂ hp₂) (r₀ : AssociatedTransport p₀ hp₀) :
    ∃ r₁ : AssociatedTransport p₁ hp₁,
      r₁.functor =
        fatOvercategoryChange (endpointDiagram p₁ hp₁ 0) (𝟙 K) e₀ ((Category.id_comp _).trans he₀_d) ≫
        r₂.functor ≫
        fatOvercategoryChange (endpointDiagram p₂ hp₂ 1) (𝟙 K) e₁ ((Category.id_comp _).trans he₁_d) ≫
        r₀.functor ≫
        fatOvercategoryChange (endpointDiagram p₀ hp₀ 1) (𝟙 K) e₂ ((Category.id_comp _).trans he₂_d) := by
  let π := ParametrizedFatOvercategory.projection q σ ≫ q
  have hπ := isCocartesianFibration_projection hq_cocart σ hσ
  let : InnerFibration π := (isCocartesianFibration_iff_exists_isCocartesianEdge π).1 hπ.1 |>.1
  let map₀ := mapParametrizedFatOvercategory m₀ (stdSimplex.δ (0 : Fin 3)) pb₀.w p₀ hp₀ σ hσ hpm₀
  let map₁ := mapParametrizedFatOvercategory m₁ (stdSimplex.δ (1 : Fin 3)) pb₁.w p₁ hp₁ σ hσ hpm₁
  let map₂ := mapParametrizedFatOvercategory m₂ (stdSimplex.δ (2 : Fin 3)) pb₂.w p₂ hp₂ σ hσ hpm₂
  have pbMap₁ := isPullback_mapParametrizedFatOvercategory pb₁ p₁ hp₁ σ hσ hpm₁
  let c₀ := fatOvercategoryChange (endpointDiagram p₁ hp₁ 0) (𝟙 K) e₀ ((Category.id_comp _).trans he₀_d)
  let c₁ := fatOvercategoryChange (endpointDiagram p₂ hp₂ 1) (𝟙 K) e₁ ((Category.id_comp _).trans he₁_d)
  let c₂ := fatOvercategoryChange (endpointDiagram p₀ hp₀ 1) (𝟙 K) e₂ ((Category.id_comp _).trans he₂_d)
  let F_Q := (c₀ ▷ I) ≫ r₂.cylinder ≫ map₂
  let G_Q := r₀.cylinder ≫ map₀
  let aQ := (endpointIso p₁ hp₁ 0).inv ≫ pullback.fst _ _ ≫ map₁
  let bQ := (endpointIso p₀ hp₀ 0).inv ≫ pullback.fst _ _ ≫ map₀
  let cQ := (endpointIso p₁ hp₁ 1).inv ≫ pullback.fst _ _ ≫ map₁
  have ha_eq : c₀ ≫ (endpointIso p₂ hp₂ 0).inv ≫ pullback.fst _ _ ≫ map₂ = aQ :=
    endpointIso_inv_comp_mapParametrizedFatOvercategory m₁ (stdSimplex.δ 1) pb₁.w
      m₂ (stdSimplex.δ 2) pb₂.w p₁ hp₁ p₂ hp₂ σ hσ hpm₁ hpm₂ 0 0 stdSimplex_const0_δ1_eq_δ2 e₀ he₀_m he₀_d
  have hb_eq : c₁ ≫ bQ = (endpointIso p₂ hp₂ 1).inv ≫ pullback.fst _ _ ≫ map₂ :=
    endpointIso_inv_comp_mapParametrizedFatOvercategory m₂ (stdSimplex.δ 2) pb₂.w
      m₀ (stdSimplex.δ 0) pb₀.w p₂ hp₂ p₀ hp₀ σ hσ hpm₂ hpm₀ 1 0 stdSimplex_const1_δ2_eq_const0_δ0 e₁ he₁_m he₁_d
  have hc_eq : c₂ ≫ cQ = (endpointIso p₀ hp₀ 1).inv ≫ pullback.fst _ _ ≫ map₀ :=
    endpointIso_inv_comp_mapParametrizedFatOvercategory m₀ (stdSimplex.δ 0) pb₀.w
      m₁ (stdSimplex.δ 1) pb₁.w p₀ hp₀ p₁ hp₁ σ hσ hpm₀ hpm₁ 1 1 stdSimplex_const1_δ0_eq_δ1 e₂ he₂_m he₂_d
  have hFp : F_Q ≫ π = snd _ I ≫ stdSimplex.δ (2 : Fin 3) ≫ 𝟙 (Δ[2] : SSet.{u}) := by
    dsimp only [F_Q, π]
    rw [Category.comp_id, Category.assoc, Category.assoc,
      mapParametrizedFatOvercategory_over, ← Category.assoc r₂.cylinder, r₂.over,
      whiskerRight_snd_assoc]
  have hGp : G_Q ≫ π = snd _ I ≫ stdSimplex.δ (0 : Fin 3) ≫ 𝟙 (Δ[2] : SSet.{u}) := by
    dsimp only [G_Q, π]
    rw [Category.comp_id, Category.assoc, mapParametrizedFatOvercategory_over,
      ← Category.assoc r₀.cylinder, r₀.over]
  have hF0 : face _ 0 ≫ F_Q = aQ := by
    dsimp only [F_Q]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
      ← Category.assoc _ r₂.cylinder, r₂.source, Category.assoc, ha_eq]
  have hF1 : face _ 1 ≫ F_Q = (c₀ ≫ r₂.functor ≫ c₁) ≫ bQ := by
    dsimp only [F_Q]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
      ← Category.assoc _ r₂.cylinder, r₂.target]
    simp only [Category.assoc, ← hb_eq]
  have hG0 : face _ 0 ≫ G_Q = bQ := by
    dsimp only [G_Q]
    rw [← Category.assoc, r₀.source, Category.assoc]
  have hG1 : face _ 1 ≫ G_Q = (r₀.functor ≫ c₂) ≫ cQ := by
    dsimp only [G_Q]
    rw [← Category.assoc, r₀.target]
    simp only [Category.assoc, ← hc_eq]
  have hF_cocart : ∀ x, IsCocartesianEdge π (IntervalCorrespondence.intervalEdge x ≫ F_Q) := by
    intro x
    apply (hπ.2 _).2
    have hproj : (IntervalCorrespondence.intervalEdge x ≫ F_Q) ≫
        ParametrizedFatOvercategory.projection q σ =
        (IntervalCorrespondence.intervalEdge x ≫ (c₀ ▷ I) ≫ r₂.cylinder ≫
          ParametrizedFatOvercategory.projection q₂ p₂) ≫ m₂ := by
      simp only [F_Q, map₂, Category.assoc, mapParametrizedFatOvercategory_projection]
    rw [hproj]
    apply isCocartesianEdge_of_bicartesian_pullback pb₂ hq_cart
    have h1 := ((isCocartesianFibration_projection hq₂ p₂ hp₂).2 _).1
      (r₂.cocartesian (c₀.app (op ⦋0⦌) x))
    have he : IntervalCorrespondence.intervalEdge x ≫ (c₀ ▷ I) =
        IntervalCorrespondence.intervalEdge (c₀.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalEdge,
          Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    simpa only [← Category.assoc, he] using h1
  have hG_cocart : ∀ x, IsCocartesianEdge π (IntervalCorrespondence.intervalEdge x ≫ G_Q) := by
    intro x
    apply (hπ.2 _).2
    have hproj : (IntervalCorrespondence.intervalEdge x ≫ G_Q) ≫
        ParametrizedFatOvercategory.projection q σ =
        (IntervalCorrespondence.intervalEdge x ≫ r₀.cylinder ≫
          ParametrizedFatOvercategory.projection q₀ p₀) ≫ m₀ := by
      simp only [G_Q, map₀, Category.assoc, mapParametrizedFatOvercategory_projection]
    rw [hproj]
    apply isCocartesianEdge_of_bicartesian_pullback pb₀ hq_cart
    have h1 := ((isCocartesianFibration_projection hq₀ p₀ hp₀).2 _).1 (r₀.cocartesian x)
    simpa only [Category.assoc] using h1
  obtain ⟨H_Q, hHp, hH0, hH1, hH_cocart⟩ :=
    IntervalCorrespondence.exists_cocartesianCylinder_of_composable π (𝟙 (Δ[2] : SSet.{u}))
      aQ bQ cQ (c₀ ≫ r₂.functor ≫ c₁) (r₀.functor ≫ c₂) F_Q G_Q
      hFp hGp hF0 hF1 hG0 hG1 hF_cocart hG_cocart
  rw [Category.comp_id] at hHp
  let H₁ := pbMap₁.lift H_Q (snd _ I) hHp
  refine ⟨{
    functor := c₀ ≫ r₂.functor ≫ c₁ ≫ r₀.functor ≫ c₂
    cylinder := H₁
    over := pbMap₁.lift_snd _ _ _
    source := by
      apply pbMap₁.hom_ext
      · rw [Category.assoc, pbMap₁.lift_fst, hH0]
        rfl
      · rw [Category.assoc, pbMap₁.lift_snd, face, lift_snd, Category.assoc, pullback.condition,
          ← Category.assoc, SSet.comp_const]
    target := by
      apply pbMap₁.hom_ext
      · rw [Category.assoc, pbMap₁.lift_fst, hH1]
        simp only [cQ, Category.assoc]
        rfl
      · dsimp only [H₁]
        rw [Category.assoc, pbMap₁.lift_snd, face, lift_snd]
        simp only [Category.assoc, pullback.condition, SSet.comp_const]
    cocartesian := fun x ↦ by
      apply ((isCocartesianFibration_projection hq₁ p₁ hp₁).2 _).2
      apply isCocartesianEdge_of_isPullback pb₁
      have h1 : (IntervalCorrespondence.intervalEdge x ≫ H₁) ≫
          ParametrizedFatOvercategory.projection q₁ p₁ ≫ m₁ =
          (IntervalCorrespondence.intervalEdge x ≫ H_Q) ≫ ParametrizedFatOvercategory.projection q σ := by
        rw [← mapParametrizedFatOvercategory_projection m₁ (stdSimplex.δ 1) pb₁.w p₁ hp₁ σ hσ hpm₁,
          Category.assoc, ← Category.assoc H₁, pbMap₁.lift_fst, Category.assoc]
      rw [Category.assoc, h1]
      exact (hπ.2 _).1 (hH_cocart x)
  }, rfl⟩

/-- Direct coCartesian transport cylinder when `p = (p₀ ▷ Δ[1]) ≫ F_cyl.hom` factors through
an associated left cylinder `F_cyl` of a strict correspondence `N`. -/
private theorem exists_directLeftTransport {K C D : SSet.{u}}
    {N : IntervalCorrespondence C D} [IsIso N.source] [IsIso N.target]
    (hN_cocart : IsCocartesianFibration N.projection)
    {F : C ⟶ D} (F_cyl : N.Cylinder N.sourceInclusion (F ≫ N.targetInclusion))
    (hF_cyl : ∀ x : C _⦋0⦌, IsCocartesianEdge N.projection (IntervalCorrespondence.intervalEdge x ≫ F_cyl.hom))
    (p₀ : K ⟶ C) :
    let ψ : K ⊗ I ⟶ N.total := (p₀ ▷ I) ≫ F_cyl.hom
    have hψ : ψ ≫ N.projection = snd K I := by
      rw [Category.assoc, F_cyl.over, whiskerRight_snd]
    have hd₀ : endpointDiagram ψ hψ 0 = p₀ ≫ N.source := by
      apply AssociatedRelativeOvercategory.fiberHom_ext
      rw [endpointDiagram_fst, Category.assoc, ← Category.assoc (face K 0),
        AssociatedRelativeOvercategory.face_natural, Category.assoc, F_cyl.atSource]
    have hd₁ : endpointDiagram ψ hψ 1 = p₀ ≫ F ≫ N.target := by
      apply AssociatedRelativeOvercategory.fiberHom_ext
      rw [endpointDiagram_fst, Category.assoc, ← Category.assoc (face K 1),
        AssociatedRelativeOvercategory.face_natural, Category.assoc, F_cyl.atTarget,
        Category.assoc]
    ∃ r : AssociatedTransport ψ hψ,
      r.functor = fatOvercategoryChange (endpointDiagram ψ hψ 0) (𝟙 K)
        (inv N.source ≫ F ≫ N.target)
        (by rw [Category.id_comp, hd₀, Category.assoc, IsIso.hom_inv_id_assoc, hd₁]) := by
  intro ψ hψ hd₀ hd₁
  let d₀ := endpointDiagram ψ hψ 0
  let d₁ := endpointDiagram ψ hψ 1
  let T := fatOvercategory d₀
  let b : fatJoin T K ⟶ correspondenceFiber N.projection 0 :=
    (fatOvercategoryHomEquiv d₀ T (𝟙 T)).val
  have hb : fatJoinInr T K ≫ b = d₀ := (fatOvercategoryHomEquiv d₀ T (𝟙 T)).property
  let cyl : fatJoin T K ⊗ I ⟶ N.total := ((b ≫ inv N.source) ▷ I) ≫ F_cyl.hom
  have hOver : cyl ≫ N.projection = snd (fatJoin T K) I := by
    dsimp only [cyl]; rw [Category.assoc, F_cyl.over, whiskerRight_snd]
  have hFixed : (fatJoinInr T K ▷ I) ≫ cyl = ψ := by
    dsimp only [cyl, ψ]
    rw [← Category.assoc, ← comp_whiskerRight, ← Category.assoc, hb]
    dsimp only [d₀]
    rw [hd₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let f : T ⟶ fatOvercategory d₁ :=
    fatOvercategoryChange d₀ (𝟙 K) (inv N.source ≫ F ≫ N.target)
      (by dsimp only [d₀, d₁]; rw [Category.id_comp, hd₀, Category.assoc, IsIso.hom_inv_id_assoc, hd₁])
  let U := AssociatedRelativeOvercategory.relativeCone ψ hψ cyl hOver hFixed
  have hU₀ : AssociatedRelativeOvercategory.relativeConeAt ψ hψ cyl hOver hFixed 0 ≫
      (endpointIso ψ hψ 0).hom = 𝟙 T := by
    apply AssociatedRelativeOvercategory.relativeConeAt_eq
    dsimp only [cyl]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
      F_cyl.atSource, Category.assoc, IsIso.inv_hom_id_assoc]
  have hU₁ : AssociatedRelativeOvercategory.relativeConeAt ψ hψ cyl hOver hFixed 1 ≫
      (endpointIso ψ hψ 1).hom = f := by
    apply AssociatedRelativeOvercategory.relativeConeAt_eq
    have hf : (fatOvercategoryHomEquiv d₁ T f).val = b ≫ inv N.source ≫ F ≫ N.target := by
      calc
        _ = (fatOvercategoryHomEquiv d₁ T (𝟙 T ≫ f)).val := by rw [Category.id_comp]
        _ = _ := by rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    rw [hf]
    dsimp only [cyl]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
      F_cyl.atTarget, Category.assoc, Category.assoc, Category.assoc]
    rfl
  refine ⟨{
    functor := f
    cylinder := U
    over := AssociatedRelativeOvercategory.relativeCone_over ψ hψ cyl hOver hFixed
    source := by
      rw [← AssociatedRelativeOvercategory.relativeConeAt_fst,
        ← Category.id_comp ((endpointIso ψ hψ 0).inv ≫ _), ← hU₀,
        Category.assoc, Iso.hom_inv_id_assoc]
    target := by
      rw [← AssociatedRelativeOvercategory.relativeConeAt_fst, ← hU₁,
        Category.assoc, Iso.hom_inv_id_assoc]
    cocartesian := fun x ↦ by
      apply ((isCocartesianFibration_projection hN_cocart ψ hψ).2 _).2
      rw [Category.assoc, AssociatedRelativeOvercategory.relativeCone_projection]
      dsimp only [cyl]
      rw [← Category.assoc (fatJoinInl T K ▷ I), ← comp_whiskerRight, ← Category.assoc]
      have he : IntervalCorrespondence.intervalEdge x ≫ ((fatJoinInl T K ≫ b ≫ inv N.source) ▷ I) =
          IntervalCorrespondence.intervalEdge ((fatJoinInl T K ≫ b ≫ inv N.source).app (op ⦋0⦌) x) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalEdge,
            Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
        · simp [IntervalCorrespondence.intervalEdge]
      rw [he]
      exact hF_cyl _
  }, rfl⟩

/-- Direct Cartesian associated right functor when `φ = (p₁ ▷ Δ[1]) ≫ G_cyl.hom` factors through
an associated right cylinder `G_cyl` of a strict correspondence `N`. -/
private theorem isAssociatedRight_directRightCylinder {K C D : SSet.{u}}
    {N : IntervalCorrespondence C D} [IsIso N.source] [IsIso N.target]
    (hN_cart : IsCartesianFibration N.projection)
    {G : D ⟶ C} (G_cyl : N.Cylinder (G ≫ N.sourceInclusion) N.targetInclusion)
    (hG_cyl : ∀ y : D _⦋0⦌, IsCartesianEdge N.projection (IntervalCorrespondence.intervalEdge y ≫ G_cyl.hom))
    (p₁ : K ⟶ D) :
    let φ : K ⊗ I ⟶ N.total := (p₁ ▷ I) ≫ G_cyl.hom
    have hφ : φ ≫ N.projection = snd K I := by
      rw [Category.assoc, G_cyl.over, whiskerRight_snd]
    have hd₀ : endpointDiagram φ hφ 0 = p₁ ≫ G ≫ N.source := by
      apply AssociatedRelativeOvercategory.fiberHom_ext
      rw [endpointDiagram_fst, Category.assoc, ← Category.assoc (face K 0),
        AssociatedRelativeOvercategory.face_natural, Category.assoc, G_cyl.atSource,
        Category.assoc]
    have hd₁ : endpointDiagram φ hφ 1 = p₁ ≫ N.target := by
      apply AssociatedRelativeOvercategory.fiberHom_ext
      rw [endpointDiagram_fst, Category.assoc, ← Category.assoc (face K 1),
        AssociatedRelativeOvercategory.face_natural, Category.assoc, G_cyl.atTarget]
    (intervalCorrespondence φ hφ).IsAssociatedRight
      (fatOvercategoryChange (endpointDiagram φ hφ 1) (𝟙 K)
        (inv N.target ≫ G ≫ N.source)
        (by rw [Category.id_comp, hd₁, Category.assoc, IsIso.hom_inv_id_assoc, hd₀])) := by
  intro φ hφ hd₀ hd₁
  let d₀ := endpointDiagram φ hφ 0
  let d₁ := endpointDiagram φ hφ 1
  let T := fatOvercategory d₁
  let b : fatJoin T K ⟶ correspondenceFiber N.projection 1 :=
    (fatOvercategoryHomEquiv d₁ T (𝟙 T)).val
  have hb : fatJoinInr T K ≫ b = d₁ := (fatOvercategoryHomEquiv d₁ T (𝟙 T)).property
  let cyl : fatJoin T K ⊗ I ⟶ N.total := ((b ≫ inv N.target) ▷ I) ≫ G_cyl.hom
  have hOver : cyl ≫ N.projection = snd (fatJoin T K) I := by
    dsimp only [cyl]; rw [Category.assoc, G_cyl.over, whiskerRight_snd]
  have hFixed : (fatJoinInr T K ▷ I) ≫ cyl = φ := by
    dsimp only [cyl, φ]
    rw [← Category.assoc, ← comp_whiskerRight, ← Category.assoc, hb]
    dsimp only [d₁]
    rw [hd₁, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let g : T ⟶ fatOvercategory d₀ :=
    fatOvercategoryChange d₁ (𝟙 K) (inv N.target ≫ G ≫ N.source)
      (by dsimp only [d₀, d₁]; rw [Category.id_comp, hd₁, Category.assoc, IsIso.hom_inv_id_assoc, hd₀])
  let U := AssociatedRelativeOvercategory.relativeCone φ hφ cyl hOver hFixed
  have hφ_cart : ∀ k : K _⦋0⦌,
      IsCartesianEdge N.projection (IntervalCorrespondence.intervalEdge k ≫ φ) := by
    intro k
    dsimp only [φ]
    have he : IntervalCorrespondence.intervalEdge k ≫ (p₁ ▷ I) =
        IntervalCorrespondence.intervalEdge (p₁.app (op ⦋0⦌) k) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [← Category.assoc, he]
    exact hG_cyl _
  have hU₀ : AssociatedRelativeOvercategory.relativeConeAt φ hφ cyl hOver hFixed 0 ≫
      (endpointIso φ hφ 0).hom = g := by
    apply AssociatedRelativeOvercategory.relativeConeAt_eq
    have hg : (fatOvercategoryHomEquiv d₀ T g).val = b ≫ inv N.target ≫ G ≫ N.source := by
      calc
        _ = (fatOvercategoryHomEquiv d₀ T (𝟙 T ≫ g)).val := by rw [Category.id_comp]
        _ = _ := by rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    rw [hg]
    dsimp only [cyl]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
      G_cyl.atSource, Category.assoc, Category.assoc, Category.assoc]
    rfl
  have hU₁ : AssociatedRelativeOvercategory.relativeConeAt φ hφ cyl hOver hFixed 1 ≫
      (endpointIso φ hφ 1).hom = 𝟙 T := by
    apply AssociatedRelativeOvercategory.relativeConeAt_eq
    dsimp only [cyl]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
      G_cyl.atTarget, Category.assoc, IsIso.inv_hom_id_assoc]
  refine ⟨⟨U, AssociatedRelativeOvercategory.relativeCone_over φ hφ cyl hOver hFixed, ?_, ?_⟩, fun x ↦ ?_⟩
  · change face T 0 ≫ U = g ≫ (endpointIso φ hφ 0).inv ≫ pullback.fst _ _
    rw [← AssociatedRelativeOvercategory.relativeConeAt_fst, ← hU₀,
      Category.assoc, Iso.hom_inv_id_assoc]
  · change face T 1 ≫ U = (endpointIso φ hφ 1).inv ≫ pullback.fst _ _
    rw [← AssociatedRelativeOvercategory.relativeConeAt_fst,
      ← Category.id_comp ((endpointIso φ hφ 1).inv ≫ _), ← hU₁,
      Category.assoc, Iso.hom_inv_id_assoc]
  · apply ((AssociatedRelativeOvercategory.isCartesianFibration_projection hN_cart φ hφ hφ_cart).2 _).2
    rw [Category.assoc, AssociatedRelativeOvercategory.relativeCone_projection]
    dsimp only [cyl]
    rw [← Category.assoc (fatJoinInl T K ▷ I), ← comp_whiskerRight, ← Category.assoc]
    have he : IntervalCorrespondence.intervalEdge x ≫ ((fatJoinInl T K ≫ b ≫ inv N.target) ▷ I) =
        IntervalCorrespondence.intervalEdge ((fatJoinInl T K ≫ b ≫ inv N.target).app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalEdge,
          Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [he]
    exact hG_cyl _

private def fatOvercategoryFiberIso {K A B : SSet.{u}} (d : K ⟶ A) (e : A ≅ B) :
    fatOvercategory d ≅ fatOvercategory (d ≫ e.hom) where
  hom := fatOvercategoryChange d (𝟙 K) e.hom (Category.id_comp _)
  inv := fatOvercategoryChange (d ≫ e.hom) (𝟙 K) e.inv
    (by rw [Category.id_comp, Category.assoc, e.hom_inv_id, Category.comp_id])
  hom_inv_id := by
    apply (fatOvercategoryHomEquiv d (fatOvercategory d)).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    have hf : (fatOvercategoryHomEquiv (d ≫ e.hom) (fatOvercategory d)
        (fatOvercategoryChange d (𝟙 K) e.hom (Category.id_comp _))).val =
        (fatOvercategoryHomEquiv d (fatOvercategory d) (𝟙 _)).val ≫ e.hom := by
      calc
        _ = (fatOvercategoryHomEquiv (d ≫ e.hom) _
              (𝟙 _ ≫ fatOvercategoryChange d (𝟙 K) e.hom (Category.id_comp _))).val := by
          rw [Category.id_comp]
        _ = _ := by rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    rw [hf, Category.assoc, e.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    apply (fatOvercategoryHomEquiv (d ≫ e.hom) (fatOvercategory (d ≫ e.hom))).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    have he : 𝟙 K ≫ (d ≫ e.hom) ≫ e.inv = d := by
      rw [Category.id_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
    have hf : (fatOvercategoryHomEquiv d (fatOvercategory (d ≫ e.hom))
        (fatOvercategoryChange (d ≫ e.hom) (𝟙 K) e.inv he)).val =
        (fatOvercategoryHomEquiv (d ≫ e.hom) (fatOvercategory (d ≫ e.hom)) (𝟙 _)).val ≫ e.inv := by
      calc
        _ = (fatOvercategoryHomEquiv d _
              (𝟙 _ ≫ fatOvercategoryChange (d ≫ e.hom) (𝟙 K) e.inv he)).val := by
          rw [Category.id_comp]
        _ = _ := by rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    rw [hf, Category.assoc, e.inv_hom_id, Category.comp_id]

private theorem fatOvercategoryHomEquiv_fiberIso_hom {K X Y T : SSet.{u}}
    (p : K ⟶ X) (e : X ≅ Y) {d : K ⟶ Y} (hd : p ≫ e.hom = d) (f : T ⟶ fatOvercategory p) :
    (fatOvercategoryHomEquiv d T
      (f ≫ (fatOvercategoryFiberIso p e).hom ≫ (eqToIso (congrArg fatOvercategory hd)).hom)).val =
      (fatOvercategoryHomEquiv p T f).val ≫ e.hom := by
  cases hd
  dsimp only [fatOvercategoryFiberIso, eqToIso_refl, Iso.refl_hom]
  rw [Category.comp_id, fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]

private theorem fatOvercategoryHomEquiv_fiberIso_inv {K X Y T : SSet.{u}}
    (p : K ⟶ X) (e : X ≅ Y) {d : K ⟶ Y} (hd : d = p ≫ e.hom) (f : T ⟶ fatOvercategory d) :
    (fatOvercategoryHomEquiv p T
      (f ≫ (eqToIso (congrArg fatOvercategory hd)).hom ≫ (fatOvercategoryFiberIso p e).inv)).val =
      (fatOvercategoryHomEquiv d T f).val ≫ e.inv := by
  cases hd
  dsimp only [fatOvercategoryFiberIso, eqToIso_refl, Iso.refl_hom]
  rw [Category.id_comp, fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]

private theorem fatOvercategoryHomEquiv_fiberIso_hom_eqToIso_inv {K X Y T : SSet.{u}}
    (p : K ⟶ X) (e : X ≅ Y) {d : K ⟶ Y} (hd : d = p ≫ e.hom) (f : T ⟶ fatOvercategory p) :
    (fatOvercategoryHomEquiv d T
      (f ≫ (fatOvercategoryFiberIso p e).hom ≫ (eqToIso (congrArg fatOvercategory hd)).inv)).val =
      (fatOvercategoryHomEquiv p T f).val ≫ e.hom := by
  cases hd
  dsimp only [fatOvercategoryFiberIso, eqToIso_refl, Iso.refl_inv]
  rw [Category.comp_id, fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]

private theorem stdSimplex_δ2_σ1 : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 I := by
  rw [← stdSimplex.map_id ⦋1⦌]
  change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
    stdSimplex.map (𝟙 ⦋1⦌)
  rw [← Functor.map_comp]; congr 1
  apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext k; fin_cases k <;> decide

private theorem stdSimplex_δ1_σ1 : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 I := by
  rw [← stdSimplex.map_id ⦋1⦌]
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
    stdSimplex.map (𝟙 ⦋1⦌)
  rw [← Functor.map_comp]; congr 1
  apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext k; fin_cases k <;> decide

private theorem stdSimplex_δ0_σ1 :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0 ≫ SimplexCategory.σ 1)) = _
  rw [SSet.yonedaEquiv_map, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  apply stdSimplex.ext; intro k; fin_cases k <;> decide

private theorem stdSimplex_δ0_σ0 : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 I := by
  rw [← stdSimplex.map_id ⦋1⦌]
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
    stdSimplex.map (𝟙 ⦋1⦌)
  rw [← Functor.map_comp]; congr 1

private theorem stdSimplex_δ1_σ0 : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 I := by
  rw [← stdSimplex.map_id ⦋1⦌]
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
    stdSimplex.map (𝟙 ⦋1⦌)
  rw [← Functor.map_comp]; congr 1
  apply SimplexCategory.Hom.ext _ _; apply OrderHom.ext; funext k; fin_cases k <;> decide

private theorem stdSimplex_δ2_σ0 :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 2 ≫ SimplexCategory.σ 0)) = _
  rw [SSet.yonedaEquiv_map, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  apply stdSimplex.ext; intro k; fin_cases k <;> decide

/-! ### Section 5: Adjoint natural transformations and HTT Lemma 5.2.5.2 -/

/-- A natural transformation `h' : K ⊗ Δ[1] ⟶ C` (from `p₀` to `G ∘ p₁`) is adjoint to
`h : K ⊗ Δ[1] ⟶ D` (from `F ∘ p₀` to `p₁`) across the strict Cartesian correspondence
`N := CartesianIntervalCorrespondence.correspondence G` when `h` and `h'` fit into a pair
of 2-simplices `σ_bot, σ_top : K ⊗ Δ[2] ⟶ N.total` sharing their long edge `α`, with
coCartesian first edge `((face K 0 ≫ h') ▷ Δ[1]) ≫ F_cyl.hom` and Cartesian last edge
`((face K 1 ≫ h) ▷ Δ[1]) ≫ G_cyl.hom`. -/
@[expose]
def IsAdjointTransformation {K C D : SSet.{u}} (F : C ⟶ D) (G : D ⟶ C)
    (h : K ⊗ Δ[1] ⟶ D) (h' : K ⊗ Δ[1] ⟶ C) : Prop :=
  let N := CartesianIntervalCorrespondence.correspondence G
  ∃ (F_cyl : N.Cylinder N.sourceInclusion (F ≫ N.targetInclusion))
    (G_cyl : N.Cylinder (G ≫ N.sourceInclusion) N.targetInclusion)
    (σ_bot σ_top : K ⊗ (Δ[2] : SSet.{u}) ⟶ N.total),
    (∀ x : C _⦋0⦌, IsCocartesianEdge N.projection (IntervalCorrespondence.intervalEdge x ≫ F_cyl.hom)) ∧
    (∀ y : D _⦋0⦌, IsCartesianEdge N.projection (IntervalCorrespondence.intervalEdge y ≫ G_cyl.hom)) ∧
    σ_bot ≫ N.projection = snd K Δ[2] ≫ stdSimplex.σ (1 : Fin 2) ∧
    (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ σ_bot = ((face K 0 ≫ h') ▷ Δ[1]) ≫ F_cyl.hom ∧
    (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ σ_bot = h ≫ N.targetInclusion ∧
    σ_top ≫ N.projection = snd K Δ[2] ≫ stdSimplex.σ (0 : Fin 2) ∧
    (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ σ_top = h' ≫ N.sourceInclusion ∧
    (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ σ_top = ((face K 1 ≫ h) ▷ Δ[1]) ≫ G_cyl.hom ∧
    (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ_bot = (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ_top

/-- Every natural transformation `h : F ∘ p₀ → p₁` has an adjoint natural transformation
`h' : p₀ → G ∘ p₁`. -/
theorem exists_adjointTransformation {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (p₀ : K ⟶ C) (p₁ : K ⟶ D) (h : K ⊗ Δ[1] ⟶ D)
    (h₀ : face K 0 ≫ h = p₀ ≫ F) (h₁ : face K 1 ≫ h = p₁) :
    ∃ h' : K ⊗ Δ[1] ⟶ C, face K 0 ≫ h' = p₀ ∧ face K 1 ≫ h' = p₁ ≫ G ∧
      IsAdjointTransformation F G h h' := by
  let N := CartesianIntervalCorrespondence.correspondence G
  have hN_cart : IsCartesianFibration N.projection :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence G
  let : InnerFibration N.projection := hN_cart.innerFibration
  obtain ⟨F_cyl, hF_cyl⟩ := isAssociatedLeft_correspondence_of_isQuasicategoryLeftAdjoint hAdj
  obtain ⟨G_cyl, hG_cyl⟩ := CartesianIntervalCorrespondence.isAssociatedRight G
  let ψ : K ⊗ I ⟶ N.total := (p₀ ▷ I) ≫ F_cyl.hom
  let φ : K ⊗ I ⟶ N.total := (p₁ ▷ I) ≫ G_cyl.hom
  have hJoin : face K 1 ≫ ψ = face K 0 ≫ (h ≫ N.targetInclusion) := by
    dsimp only [ψ]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
      F_cyl.atTarget, ← Category.assoc p₀, ← h₀, Category.assoc]
  have hψp : ψ ≫ N.projection = snd K I ≫ stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) := by
    dsimp only [ψ]
    rw [stdSimplex_δ2_σ1, Category.comp_id, Category.assoc, F_cyl.over, whiskerRight_snd]
  have hhp : (h ≫ N.targetInclusion) ≫ N.projection =
      snd K I ≫ stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) := by
    rw [stdSimplex_δ0_σ1, Category.assoc, Category.assoc, pullback.condition,
      ← Category.assoc, ← Category.assoc, SSet.comp_const, SSet.comp_const]
  obtain ⟨σ_bot, hσb_p, hσb_2, hσb_0⟩ :=
    IntervalCorrespondence.exists_triangleCylinder N.projection (stdSimplex.σ (1 : Fin 2))
      ψ (h ≫ N.targetInclusion) hJoin hψp hhp
  let α : K ⊗ I ⟶ N.total := (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ_bot
  have hα_p : α ≫ N.projection = snd K I := by
    dsimp only [α]
    rw [Category.assoc, hσb_p, ← Category.assoc, whiskerLeft_snd, Category.assoc,
      stdSimplex_δ1_σ1, Category.comp_id]
  have hα_0 : face K 0 ≫ α = p₀ ≫ N.sourceInclusion := by
    have hface : face K 0 ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) =
        face K 0 ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) := by
      rw [face, lift_whiskerLeft, lift_whiskerLeft]; congr 1
    dsimp only [α]
    rw [← Category.assoc, hface, Category.assoc, hσb_2]
    dsimp only [ψ]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc, F_cyl.atSource]
  have hα_1 : face K 1 ≫ α = p₁ ≫ N.targetInclusion := by
    have hface : face K 1 ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) =
        face K 1 ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) := by
      rw [face, lift_whiskerLeft, lift_whiskerLeft]; congr 1
    dsimp only [α]
    rw [← Category.assoc, hface, Category.assoc, hσb_0, ← Category.assoc, h₁]
  let pK := (ihom K).map N.projection
  let e_φ := curry φ
  let e_α := curry α
  have he_φ_cart : IsCartesianEdge pK e_φ := (isCartesianEdge_ihom_map_iff hN_cart K e_φ).2 fun k ↦ by
    rw [comp_evalAtVertex, uncurry_curry]
    dsimp only [φ]
    have he : IntervalCorrespondence.intervalEdge k ≫ (p₁ ▷ I) =
        IntervalCorrespondence.intervalEdge (p₁.app (op ⦋0⦌) k) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [← Category.assoc, he]
    exact hG_cyl _
  have hTgt : stdSimplex.δ (0 : Fin 2) ≫ e_φ = stdSimplex.δ (0 : Fin 2) ≫ e_α := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
    have hδ : K ◁ stdSimplex.δ (0 : Fin 2) = fst K P ≫ face K 1 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [face]
      · simp [face, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hδ, Category.assoc, Category.assoc, hα_1]
    dsimp only [φ]
    rw [← Category.assoc (face K 1), AssociatedRelativeOvercategory.face_natural, Category.assoc,
      G_cyl.atTarget]
  have hBase : e_φ ≫ pK = e_α ≫ pK := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_right, uncurry_curry, uncurry_curry, hα_p]
    dsimp only [φ]
    rw [Category.assoc, G_cyl.over, whiskerRight_snd]
  obtain ⟨T_top, hT_0, hT_1, hT_p⟩ := exists_triangle_of_isCartesianEdge pK he_φ_cart hTgt hBase
  let σ_top : K ⊗ (Δ[2] : SSet.{u}) ⟶ N.total := uncurry T_top
  have hσt_0 : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ σ_top = φ := by
    simpa only [σ_top, e_φ, uncurry_natural_left, uncurry_curry] using congrArg uncurry hT_0
  have hσt_1 : (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ_top = α := by
    simpa only [σ_top, e_α, uncurry_natural_left, uncurry_curry] using congrArg uncurry hT_1
  have hσt_p : σ_top ≫ N.projection = snd K Δ[2] ≫ stdSimplex.σ (0 : Fin 2) := by
    rw [← uncurry_natural_right, hT_p, uncurry_natural_left, uncurry_natural_right,
      uncurry_curry, hα_p, whiskerLeft_snd]
  let h'_M : K ⊗ I ⟶ N.total := (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ σ_top
  have hh'_Mp : h'_M ≫ N.projection = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    dsimp only [h'_M]
    rw [Category.assoc, hσt_p, ← Category.assoc, whiskerLeft_snd, Category.assoc,
      stdSimplex_δ2_σ0, SSet.comp_const]
  let h'_fib : K ⊗ I ⟶ correspondenceFiber N.projection 0 :=
    AssociatedRelativeOvercategory.fiberLift N.projection 0 h'_M hh'_Mp
  let h' : K ⊗ I ⟶ C := h'_fib ≫ inv N.source
  have hh'_inc : h' ≫ N.sourceInclusion = h'_M := by
    dsimp only [h', IntervalCorrespondence.sourceInclusion]
    rw [Category.assoc, IsIso.inv_hom_id_assoc, AssociatedRelativeOvercategory.fiberLift_fst]
  have hh'_0 : face K 0 ≫ h' = p₀ := by
    have hface : face K 0 ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) =
        face K 0 ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) := by
      rw [face, lift_whiskerLeft, lift_whiskerLeft]; congr 1
    apply (cancel_mono N.source).1
    apply AssociatedRelativeOvercategory.fiberHom_ext
    rw [Category.assoc, Category.assoc, show N.source ≫ pullback.fst _ _ = N.sourceInclusion from rfl,
      hh'_inc]
    dsimp only [h'_M]
    rw [← Category.assoc, hface, Category.assoc, hσt_1, hα_0]
    exact (Category.assoc _ _ _).symm
  have hh'_1 : face K 1 ≫ h' = p₁ ≫ G := by
    have hface : face K 1 ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) =
        face K 0 ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) := by
      rw [face, face, lift_whiskerLeft, lift_whiskerLeft]; congr 1
    apply (cancel_mono N.source).1
    apply AssociatedRelativeOvercategory.fiberHom_ext
    rw [Category.assoc, Category.assoc, show N.source ≫ pullback.fst _ _ = N.sourceInclusion from rfl,
      hh'_inc]
    dsimp only [h'_M]
    rw [← Category.assoc, hface, Category.assoc, hσt_0]
    dsimp only [φ]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
      G_cyl.atSource, Category.assoc]
    rfl
  refine ⟨h', hh'_0, hh'_1, F_cyl, G_cyl, σ_bot, σ_top, hF_cyl, hG_cyl,
    hσb_p, ?_, hσb_0, hσt_p, hh'_inc.symm, ?_, hσt_1.symm⟩
  · rw [hh'_0]; exact hσb_2
  · rw [h₁]; exact hσt_0

private theorem exists_bottomTriangleTransport
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {N : IntervalCorrespondence C D} [IsIso N.source] [IsIso N.target]
    (hN_cart : IsCartesianFibration N.projection)
    (hN_cocart : IsCocartesianFibration N.projection)
    {F : C ⟶ D}
    (p₀ : K ⟶ C) (h : K ⊗ I ⟶ D)
    (h₀ : face K 0 ≫ h = p₀ ≫ F)
    (F_cyl : N.Cylinder N.sourceInclusion (F ≫ N.targetInclusion))
    (hF_cyl : ∀ c : C _⦋0⦌,
      IsCocartesianEdge N.projection (IntervalCorrespondence.intervalEdge c ≫ F_cyl.hom))
    (σ_bot : K ⊗ (Δ[2] : SSet.{u}) ⟶ N.total)
    (hσb_p : σ_bot ≫ N.projection = snd K Δ[2] ≫ stdSimplex.σ (1 : Fin 2))
    (hσb_2 : (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ σ_bot = (p₀ ▷ I) ≫ F_cyl.hom)
    (hσb_0 : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ σ_bot = h ≫ N.targetInclusion)
    (α : K ⊗ I ⟶ N.total)
    (hα_def : α = (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ_bot)
    (hα : α ≫ N.projection = snd K I)
    (hα_0 : endpointDiagram α hα 0 = p₀ ≫ N.source)
    (hα_1 : endpointDiagram α hα 1 = (face K 1 ≫ h) ≫ N.target) :
    let p₁ : K ⟶ D := face K 1 ≫ h
    ∃ r_bot : AssociatedTransport α hα,
      AreHomotopic
        ((fatOvercategoryFiberIso p₀ (asIso N.source) ≪≫
            eqToIso (congrArg fatOvercategory hα_0.symm)).hom ≫
          r_bot.functor ≫
          (eqToIso (congrArg fatOvercategory hα_1) ≪≫
            (fatOvercategoryFiberIso p₁ (asIso N.target)).symm).hom)
        (fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans h₀.symm) ≫
          fatSliceChange h) := by
  intro p₁
  let ψ : K ⊗ I ⟶ N.total := (p₀ ▷ I) ≫ F_cyl.hom
  have hψ : ψ ≫ N.projection = snd K I := by
    dsimp only [ψ]; rw [Category.assoc, F_cyl.over, whiskerRight_snd]
  let s₁ : (Δ[2] : SSet.{u}) ⟶ I := stdSimplex.σ (1 : Fin 2)
  let M_bot := pullback N.projection s₁
  let q_bot : M_bot ⟶ (Δ[2] : SSet.{u}) := pullback.snd N.projection s₁
  have hqb_cart : IsCartesianFibration q_bot :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback N.projection s₁) hN_cart
  have hqb_cocart : IsCocartesianFibration q_bot :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback N.projection s₁) ((isCocartesianFibration_iff_shared _).1 hN_cocart))
  let σ_bot' : K ⊗ (Δ[2] : SSet.{u}) ⟶ M_bot := pullback.lift σ_bot (snd K Δ[2]) hσb_p
  have hσb' : σ_bot' ≫ q_bot = snd K Δ[2] := pullback.lift_snd ..
  let m_b2 : N.total ⟶ M_bot :=
    pullback.lift (𝟙 N.total) (N.projection ≫ stdSimplex.δ (2 : Fin 3)) (by
      rw [Category.id_comp, Category.assoc, stdSimplex_δ2_σ1, Category.comp_id])
  let m_b1 : N.total ⟶ M_bot :=
    pullback.lift (𝟙 N.total) (N.projection ≫ stdSimplex.δ (1 : Fin 3)) (by
      rw [Category.id_comp, Category.assoc, stdSimplex_δ1_σ1, Category.comp_id])
  let m_b0 : D ⊗ I ⟶ M_bot :=
    pullback.lift (fst D I ≫ N.targetInclusion) (snd D I ≫ stdSimplex.δ (0 : Fin 3)) (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc,
        SSet.comp_const, Category.assoc, stdSimplex_δ0_σ1, SSet.comp_const])
  have hpb_b2 : IsPullback m_b2 N.projection q_bot (stdSimplex.δ (2 : Fin 3)) := by
    have hcomp : IsPullback (m_b2 ≫ pullback.fst N.projection s₁) N.projection N.projection
        (stdSimplex.δ (2 : Fin 3) ≫ s₁) := by
      rw [pullback.lift_fst, stdSimplex_δ2_σ1]
      exact IsPullback.of_id_fst
    exact IsPullback.of_right hcomp (pullback.lift_snd ..) (IsPullback.of_hasPullback N.projection s₁)
  have hpb_b1 : IsPullback m_b1 N.projection q_bot (stdSimplex.δ (1 : Fin 3)) := by
    have hcomp : IsPullback (m_b1 ≫ pullback.fst N.projection s₁) N.projection N.projection
        (stdSimplex.δ (1 : Fin 3) ≫ s₁) := by
      rw [pullback.lift_fst, stdSimplex_δ1_σ1]
      exact IsPullback.of_id_fst
    exact IsPullback.of_right hcomp (pullback.lift_snd ..) (IsPullback.of_hasPullback N.projection s₁)
  have hpb_b0 : IsPullback m_b0 (snd D I) q_bot (stdSimplex.δ (0 : Fin 3)) := by
    have hcomp : IsPullback (m_b0 ≫ pullback.fst N.projection s₁) (snd D I) N.projection
        (stdSimplex.δ (0 : Fin 3) ≫ s₁) := by
      rw [pullback.lift_fst, stdSimplex_δ0_σ1]
      have h1 : IsPullback (N.target ≫ pullback.fst N.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
          (stdSimplex.isTerminalObj₀.from D) N.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
        (IsPullback.of_hasPullback N.projection _).of_iso (asIso N.target).symm
          (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp)
          (stdSimplex.isTerminalObj₀.hom_ext _ _) (Category.comp_id _) (Category.comp_id _)
      have h2 : IsPullback (fst D I) (snd D I) (stdSimplex.isTerminalObj₀.from D)
          (stdSimplex.isTerminalObj₀.from I) :=
        IsPullback.of_is_product' (tensorProductIsBinaryProduct D I) stdSimplex.isTerminalObj₀
      have h3 := h2.paste_horiz h1
      simpa only [SSet.comp_const] using h3
    exact IsPullback.of_right hcomp (pullback.lift_snd ..) (IsPullback.of_hasPullback N.projection s₁)
  obtain ⟨r_ψ, hr_ψ⟩ := exists_directLeftTransport hN_cocart F_cyl hF_cyl p₀
  have hD_cocart : IsCocartesianFibration (snd D I.{u}) :=
    isCocartesianFibration_productProjection D I
  obtain ⟨s_h, r_h, hs_h, hr_h, _⟩ := exists_productTransport h hD_cocart
  have hpm_b2 : ψ ≫ m_b2 = (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ σ_bot' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, pullback.lift_fst]
      exact hσb_2.symm
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hψ, Category.assoc,
        pullback.lift_snd, whiskerLeft_snd]
  have hpm_b1 : α ≫ m_b1 = (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ_bot' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, pullback.lift_fst]
      exact hα_def
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hα, Category.assoc,
        pullback.lift_snd, whiskerLeft_snd]
  have hpm_b0 : productDiagram h ≫ m_b0 = (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ σ_bot' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, lift_fst_assoc, Category.assoc, pullback.lift_fst]
      exact hσb_0.symm
    · rw [Category.assoc, pullback.lift_snd, lift_snd_assoc, Category.assoc, pullback.lift_snd,
        whiskerLeft_snd]
  have hψ_0 : endpointDiagram ψ hψ 0 = p₀ ≫ N.source := by
    apply AssociatedRelativeOvercategory.fiberHom_ext
    rw [endpointDiagram_fst]; dsimp only [ψ]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc, F_cyl.atSource,
      Category.assoc]
  have hψ_1 : endpointDiagram ψ hψ 1 = p₀ ≫ F ≫ N.target := by
    apply AssociatedRelativeOvercategory.fiberHom_ext
    rw [endpointDiagram_fst]; dsimp only [ψ]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc, F_cyl.atTarget,
      Category.assoc, Category.assoc]
  let eb₀ : correspondenceFiber N.projection 0 ⟶ correspondenceFiber N.projection 0 := 𝟙 _
  let eb₁ : correspondenceFiber N.projection 1 ⟶ correspondenceFiber (snd D I) 0 :=
    inv N.target ≫ (CocartesianParametrizedOvercategories.productFiberIso D 0).inv
  let eb₂ : correspondenceFiber (snd D I) 1 ⟶ correspondenceFiber N.projection 1 :=
    (CocartesianParametrizedOvercategories.productFiberIso D 1).hom ≫ N.target
  have heb₀_d : endpointDiagram α hα 0 ≫ eb₀ = endpointDiagram ψ hψ 0 := by
    simp [eb₀, hα_0, hψ_0]
  have hψ_d : 𝟙 K ≫ endpointDiagram ψ hψ 0 ≫ (inv N.source ≫ F ≫ N.target) =
      endpointDiagram ψ hψ 1 := by
    rw [Category.id_comp, hψ_0, Category.assoc, IsIso.hom_inv_id_assoc, hψ_1]
  have heb₁_d : endpointDiagram ψ hψ 1 ≫ eb₁ = endpointDiagram (productDiagram h) (lift_snd _ _) 0 := by
    dsimp only [eb₁]
    rw [hψ_1, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc p₀, ← h₀]
    exact productEndpointDiagram_inv h 0
  have heb₂_d : endpointDiagram (productDiagram h) (lift_snd _ _) 1 ≫ eb₂ = endpointDiagram α hα 1 := by
    dsimp only [eb₂]
    rw [← Category.assoc, productEndpointDiagram h 1, hα_1]
  obtain ⟨r_bot, hr_bot⟩ := associatedTransport_comp_of_triangle hqb_cart hqb_cocart σ_bot' hσb'
    hD_cocart hN_cocart hN_cocart m_b0 m_b1 m_b2 hpb_b0 hpb_b1 hpb_b2
    (productDiagram h) (lift_snd _ _) hpm_b0 α hα hpm_b1 ψ hψ hpm_b2
    eb₀ (by
      apply pullback.hom_ext
      · simp [eb₀, m_b1, m_b2]
      · dsimp only [eb₀, m_b1, m_b2]
        rw [Category.id_comp, Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
          pullback.condition_assoc, pullback.condition_assoc]
        exact congrArg (pullback.snd _ _ ≫ ·) stdSimplex_const0_δ1_eq_δ2.symm)
    heb₀_d
    eb₁ (by
      apply pullback.hom_ext
      · dsimp only [eb₁, m_b0, m_b2]
        simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
        rw [← Category.assoc (pullback.fst _ _),
          ← Category.assoc (CocartesianParametrizedOvercategories.productFiberIso D 0).inv,
          show (CocartesianParametrizedOvercategories.productFiberIso D 0).inv ≫
            pullback.fst _ _ ≫ fst D I = 𝟙 D from
            (CocartesianParametrizedOvercategories.productFiberIso D 0).inv_hom_id,
          Category.id_comp, IntervalCorrespondence.targetInclusion, IsIso.inv_hom_id_assoc]
      · dsimp only [eb₁, m_b0, m_b2]
        simp only [Category.assoc, pullback.lift_snd, pullback.condition_assoc]
        have hterm : inv N.target ≫ (CocartesianParametrizedOvercategories.productFiberIso D 0).inv ≫
            pullback.snd (snd D I) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
            pullback.snd N.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc (CocartesianParametrizedOvercategories.productFiberIso D 0).inv,
          ← Category.assoc (inv N.target), hterm, stdSimplex_const1_δ2_eq_const0_δ0.symm])
    heb₁_d
    eb₂ (by
      apply pullback.hom_ext
      · dsimp only [eb₂, m_b0, m_b1]
        simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
        rfl
      · dsimp only [eb₂, m_b0, m_b1]
        simp only [Category.assoc, pullback.lift_snd, pullback.condition_assoc]
        have hterm : (CocartesianParametrizedOvercategories.productFiberIso D 1).hom ≫ N.target ≫
            pullback.snd N.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
            pullback.snd (snd D I) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc N.target,
          ← Category.assoc (CocartesianParametrizedOvercategories.productFiberIso D 1).hom,
          hterm, stdSimplex_const1_δ0_eq_δ1.symm])
    heb₂_d
    r_ψ r_h
  refine ⟨r_bot, ?_⟩
  let iC₀ : fatOvercategory p₀ ≅ fatOvercategory (endpointDiagram α hα 0) :=
    fatOvercategoryFiberIso p₀ (asIso N.source) ≪≫
      eqToIso (congrArg fatOvercategory hα_0.symm)
  let iD₁ : fatOvercategory (endpointDiagram α hα 1) ≅ fatOvercategory p₁ :=
    eqToIso (congrArg fatOvercategory hα_1) ≪≫
      (fatOvercategoryFiberIso p₁ (asIso N.target)).symm
  change AreHomotopic (iC₀.hom ≫ r_bot.functor ≫ iD₁.hom) _
  rw [hr_bot, hr_ψ, hr_h]
  have hsec := areHomotopic_fatSliceChange_of_section h hs_h
  have hL_id : iC₀.hom ≫
      fatOvercategoryChange (endpointDiagram α hα 0) (𝟙 K) eb₀ ((Category.id_comp _).trans heb₀_d) ≫
      fatOvercategoryChange (endpointDiagram ψ hψ 0) (𝟙 K) (inv N.source ≫ F ≫ N.target) hψ_d ≫
      fatOvercategoryChange (endpointDiagram ψ hψ 1) (𝟙 K) eb₁ ((Category.id_comp _).trans heb₁_d) ≫
      (productEndpointSliceIso h 0).hom =
      fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans h₀.symm) := by
    apply (fatOvercategoryHomEquiv (face K 0 ≫ h) (fatOvercategory p₀)).injective
    apply Subtype.ext
    dsimp only [productEndpointSliceIso]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
      fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp,
      fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp,
      fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp,
      fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    have hiC₀ : (fatOvercategoryHomEquiv (endpointDiagram α hα 0) (fatOvercategory p₀) iC₀.hom).val =
        (fatOvercategoryHomEquiv p₀ (fatOvercategory p₀) (𝟙 _)).val ≫ N.source := by
      simpa only [iC₀, Iso.trans_hom, Category.id_comp, asIso_hom] using
        fatOvercategoryHomEquiv_fiberIso_hom p₀ (asIso N.source) hα_0.symm (𝟙 _)
    rw [hiC₀]
    have hRHS : (fatOvercategoryHomEquiv (face K 0 ≫ h) (fatOvercategory p₀)
        (fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans h₀.symm))).val =
        (fatOvercategoryHomEquiv p₀ (fatOvercategory p₀) (𝟙 _)).val ≫ F := by
      calc
        _ = (fatOvercategoryHomEquiv (face K 0 ≫ h) _
              (𝟙 _ ≫ fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans h₀.symm))).val := by
          rw [Category.id_comp (fatOvercategoryChange _ _ _ _)]
        _ = _ := by rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    rw [hRHS]
    dsimp only [eb₀, eb₁]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hR_id : (productEndpointSliceIso h 1).inv ≫
      fatOvercategoryChange (endpointDiagram (productDiagram h) (lift_snd _ _) 1) (𝟙 K) eb₂
        ((Category.id_comp _).trans heb₂_d) ≫
      iD₁.hom = 𝟙 (fatOvercategory p₁) := by
    apply (fatOvercategoryHomEquiv p₁ (fatOvercategory p₁)).injective
    apply Subtype.ext
    rw [← Category.assoc]
    have hstep := fatOvercategoryHomEquiv_fiberIso_inv p₁ (asIso N.target) hα_1
      ((productEndpointSliceIso h 1).inv ≫
        fatOvercategoryChange (endpointDiagram (productDiagram h) (lift_snd _ _) 1) (𝟙 K) eb₂
          ((Category.id_comp _).trans heb₂_d))
    change (fatOvercategoryHomEquiv p₁ (fatOvercategory p₁)
      (((productEndpointSliceIso h 1).inv ≫
        fatOvercategoryChange (endpointDiagram (productDiagram h) (lift_snd _ _) 1) (𝟙 K) eb₂
          ((Category.id_comp _).trans heb₂_d)) ≫
        (eqToIso (congrArg fatOvercategory hα_1)).hom ≫
        (fatOvercategoryFiberIso p₁ (asIso N.target)).inv)).val = _
    rw [hstep, asIso_inv, fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    have h1 : (fatOvercategoryHomEquiv (endpointDiagram (productDiagram h) (lift_snd _ _) 1)
        (fatOvercategory p₁) (productEndpointSliceIso h 1).inv).val =
        (fatOvercategoryHomEquiv p₁ (fatOvercategory p₁) (𝟙 _)).val ≫
          (CocartesianParametrizedOvercategories.productFiberIso D 1).inv := by
      calc
        _ = (fatOvercategoryHomEquiv _ _ (𝟙 _ ≫ (productEndpointSliceIso h 1).inv)).val := by
          rw [Category.id_comp]
        _ = _ := by dsimp only [productEndpointSliceIso]; rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    rw [h1]
    dsimp only [eb₂]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id, Category.comp_id]
  have hcomp_eq : iC₀.hom ≫
      (fatOvercategoryChange (endpointDiagram α hα 0) (𝟙 K) eb₀ ((Category.id_comp _).trans heb₀_d) ≫
        fatOvercategoryChange (endpointDiagram ψ hψ 0) (𝟙 K) (inv N.source ≫ F ≫ N.target) hψ_d ≫
        fatOvercategoryChange (endpointDiagram ψ hψ 1) (𝟙 K) eb₁ ((Category.id_comp _).trans heb₁_d) ≫
        ((productEndpointSliceIso h 0).hom ≫ s_h ≫ productRestriction h 1 ≫
          (productEndpointSliceIso h 1).inv) ≫
        fatOvercategoryChange (endpointDiagram (productDiagram h) (lift_snd _ _) 1) (𝟙 K) eb₂
          ((Category.id_comp _).trans heb₂_d)) ≫
      iD₁.hom =
      fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans h₀.symm) ≫
        (s_h ≫ productRestriction h 1) := by
    calc
      _ = (iC₀.hom ≫
            fatOvercategoryChange (endpointDiagram α hα 0) (𝟙 K) eb₀ ((Category.id_comp _).trans heb₀_d) ≫
            fatOvercategoryChange (endpointDiagram ψ hψ 0) (𝟙 K) (inv N.source ≫ F ≫ N.target) hψ_d ≫
            fatOvercategoryChange (endpointDiagram ψ hψ 1) (𝟙 K) eb₁ ((Category.id_comp _).trans heb₁_d) ≫
            (productEndpointSliceIso h 0).hom) ≫ (s_h ≫ productRestriction h 1) ≫
            ((productEndpointSliceIso h 1).inv ≫
              fatOvercategoryChange (endpointDiagram (productDiagram h) (lift_snd _ _) 1) (𝟙 K) eb₂
                ((Category.id_comp _).trans heb₂_d) ≫
              iD₁.hom) := by simp only [Category.assoc]
      _ = _ := by rw [hL_id, hR_id, Category.comp_id]
  change AreHomotopic
    (iC₀.hom ≫
      (fatOvercategoryChange (endpointDiagram α hα 0) (𝟙 K) eb₀ ((Category.id_comp _).trans heb₀_d) ≫
        fatOvercategoryChange (endpointDiagram ψ hψ 0) (𝟙 K) (inv N.source ≫ F ≫ N.target) hψ_d ≫
        fatOvercategoryChange (endpointDiagram ψ hψ 1) (𝟙 K) eb₁ ((Category.id_comp _).trans heb₁_d) ≫
        ((productEndpointSliceIso h 0).hom ≫ s_h ≫ productRestriction h 1 ≫
          (productEndpointSliceIso h 1).inv) ≫
        fatOvercategoryChange (endpointDiagram (productDiagram h) (lift_snd _ _) 1) (𝟙 K) eb₂
          ((Category.id_comp _).trans heb₂_d)) ≫
      iD₁.hom) _
  rw [hcomp_eq]
  exact hsec.comp_left _

private theorem exists_topTriangleTransport
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {N : IntervalCorrespondence C D} [IsIso N.source] [IsIso N.target]
    (hN_cart : IsCartesianFibration N.projection)
    (hN_cocart : IsCocartesianFibration N.projection)
    {G : D ⟶ C}
    (p₁ : K ⟶ D) (h' : K ⊗ I ⟶ C)
    (h₁' : face K 1 ≫ h' = p₁ ≫ G)
    (G_cyl : N.Cylinder (G ≫ N.sourceInclusion) N.targetInclusion)
    (σ_top : K ⊗ (Δ[2] : SSet.{u}) ⟶ N.total)
    (hσt_p : σ_top ≫ N.projection = snd K Δ[2] ≫ stdSimplex.σ (0 : Fin 2))
    (hσt_2 : (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ σ_top = h' ≫ N.sourceInclusion)
    (hσt_0 : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ σ_top = (p₁ ▷ I) ≫ G_cyl.hom)
    (α : K ⊗ I ⟶ N.total)
    (hσ_long : α = (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ_top)
    (hα : α ≫ N.projection = snd K I)
    (hα_0 : endpointDiagram α hα 0 = (face K 0 ≫ h') ≫ N.source)
    (hα_1 : endpointDiagram α hα 1 = p₁ ≫ N.target)
    (hφ : ((p₁ ▷ I) ≫ G_cyl.hom) ≫ N.projection = snd K I)
    (hφ_0 : endpointDiagram ((p₁ ▷ I) ≫ G_cyl.hom) hφ 0 = p₁ ≫ G ≫ N.source)
    (hφ_1 : endpointDiagram ((p₁ ▷ I) ≫ G_cyl.hom) hφ 1 = p₁ ≫ N.target)
    (r_φ : AssociatedTransport ((p₁ ▷ I) ≫ G_cyl.hom) hφ) :
    let p₀ : K ⟶ C := face K 0 ≫ h'
    let iC₀ : fatOvercategory p₀ ≅ fatOvercategory (endpointDiagram α hα 0) :=
      fatOvercategoryFiberIso p₀ (asIso N.source) ≪≫
        eqToIso (congrArg fatOvercategory hα_0.symm)
    let iD₁ : fatOvercategory (endpointDiagram α hα 1) ≅ fatOvercategory p₁ :=
      eqToIso (congrArg fatOvercategory hα_1) ≪≫
        (fatOvercategoryFiberIso p₁ (asIso N.target)).symm
    let iC₁ : fatOvercategory (face K 1 ≫ h') ≅ fatOvercategory (endpointDiagram ((p₁ ▷ I) ≫ G_cyl.hom) hφ 0) :=
      fatOvercategoryFiberIso (face K 1 ≫ h') (asIso N.source) ≪≫
        eqToIso (congrArg fatOvercategory (by rw [hφ_0, h₁', Category.assoc]; rfl))
    let iD₁' : fatOvercategory (endpointDiagram ((p₁ ▷ I) ≫ G_cyl.hom) hφ 1) ≅ fatOvercategory p₁ :=
      eqToIso (congrArg fatOvercategory hφ_1) ≪≫
        (fatOvercategoryFiberIso p₁ (asIso N.target)).symm
    ∃ r_top : AssociatedTransport α hα,
      AreHomotopic (iC₀.hom ≫ r_top.functor ≫ iD₁.hom)
        (fatSliceChange h' ≫ (iC₁.hom ≫ r_φ.functor ≫ iD₁'.hom)) := by
  intro p₀ iC₀ iD₁ iC₁ iD₁'
  let φ : K ⊗ I ⟶ N.total := (p₁ ▷ I) ≫ G_cyl.hom
  let f'_CD : fatOvercategory (face K 1 ≫ h') ⟶ fatOvercategory p₁ :=
    iC₁.hom ≫ r_φ.functor ≫ iD₁'.hom
  let s₀ : (Δ[2] : SSet.{u}) ⟶ I := stdSimplex.σ (0 : Fin 2)
  let M_top := pullback N.projection s₀
  let q_top : M_top ⟶ (Δ[2] : SSet.{u}) := pullback.snd N.projection s₀
  have hqt_cart : IsCartesianFibration q_top :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback N.projection s₀) hN_cart
  have hqt_cocart : IsCocartesianFibration q_top :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback N.projection s₀) ((isCocartesianFibration_iff_shared _).1 hN_cocart))
  let σ_top' : K ⊗ (Δ[2] : SSet.{u}) ⟶ M_top := pullback.lift σ_top (snd K Δ[2]) hσt_p
  have hσt' : σ_top' ≫ q_top = snd K Δ[2] := pullback.lift_snd ..
  let m_t2 : C ⊗ I ⟶ M_top :=
    pullback.lift (fst C I ≫ N.sourceInclusion) (snd C I ≫ stdSimplex.δ (2 : Fin 3)) (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc,
        SSet.comp_const, Category.assoc, stdSimplex_δ2_σ0, SSet.comp_const])
  let m_t1 : N.total ⟶ M_top :=
    pullback.lift (𝟙 N.total) (N.projection ≫ stdSimplex.δ (1 : Fin 3)) (by
      rw [Category.id_comp, Category.assoc, stdSimplex_δ1_σ0, Category.comp_id])
  let m_t0 : N.total ⟶ M_top :=
    pullback.lift (𝟙 N.total) (N.projection ≫ stdSimplex.δ (0 : Fin 3)) (by
      rw [Category.id_comp, Category.assoc, stdSimplex_δ0_σ0, Category.comp_id])
  have hpb_t2 : IsPullback m_t2 (snd C I) q_top (stdSimplex.δ (2 : Fin 3)) := by
    have hcomp : IsPullback (m_t2 ≫ pullback.fst N.projection s₀) (snd C I) N.projection
        (stdSimplex.δ (2 : Fin 3) ≫ s₀) := by
      rw [pullback.lift_fst, stdSimplex_δ2_σ0]
      have h1 : IsPullback (N.source ≫ pullback.fst N.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
          (stdSimplex.isTerminalObj₀.from C) N.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0)) :=
        (IsPullback.of_hasPullback N.projection _).of_iso (asIso N.source).symm
          (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp)
          (stdSimplex.isTerminalObj₀.hom_ext _ _) (Category.comp_id _) (Category.comp_id _)
      have h2 : IsPullback (fst C I) (snd C I) (stdSimplex.isTerminalObj₀.from C)
          (stdSimplex.isTerminalObj₀.from I) :=
        IsPullback.of_is_product' (tensorProductIsBinaryProduct C I) stdSimplex.isTerminalObj₀
      have h3 := h2.paste_horiz h1
      simpa only [SSet.comp_const] using h3
    exact IsPullback.of_right hcomp (pullback.lift_snd ..) (IsPullback.of_hasPullback N.projection s₀)
  have hpb_t1 : IsPullback m_t1 N.projection q_top (stdSimplex.δ (1 : Fin 3)) := by
    have hcomp : IsPullback (m_t1 ≫ pullback.fst N.projection s₀) N.projection N.projection
        (stdSimplex.δ (1 : Fin 3) ≫ s₀) := by
      rw [pullback.lift_fst, stdSimplex_δ1_σ0]
      exact IsPullback.of_id_fst
    exact IsPullback.of_right hcomp (pullback.lift_snd ..) (IsPullback.of_hasPullback N.projection s₀)
  have hpb_t0 : IsPullback m_t0 N.projection q_top (stdSimplex.δ (0 : Fin 3)) := by
    have hcomp : IsPullback (m_t0 ≫ pullback.fst N.projection s₀) N.projection N.projection
        (stdSimplex.δ (0 : Fin 3) ≫ s₀) := by
      rw [pullback.lift_fst, stdSimplex_δ0_σ0]
      exact IsPullback.of_id_fst
    exact IsPullback.of_right hcomp (pullback.lift_snd ..) (IsPullback.of_hasPullback N.projection s₀)
  have hC_cocart : IsCocartesianFibration (snd C I.{u}) :=
    isCocartesianFibration_productProjection C I
  obtain ⟨s_h', r_h', hs_h', hr_h', _⟩ := exists_productTransport h' hC_cocart
  have hpm_t2 : productDiagram h' ≫ m_t2 = (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ σ_top' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, lift_fst_assoc, Category.assoc, pullback.lift_fst]
      exact hσt_2.symm
    · rw [Category.assoc, pullback.lift_snd, lift_snd_assoc, Category.assoc, pullback.lift_snd,
        whiskerLeft_snd]
  have hpm_t1 : α ≫ m_t1 = (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ_top' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, pullback.lift_fst]
      exact hσ_long
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hα, Category.assoc,
        pullback.lift_snd, whiskerLeft_snd]
  have hpm_t0 : φ ≫ m_t0 = (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ σ_top' := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, pullback.lift_fst]
      exact hσt_0.symm
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hφ, Category.assoc,
        pullback.lift_snd, whiskerLeft_snd]
  let et₀ : correspondenceFiber N.projection 0 ⟶ correspondenceFiber (snd C I) 0 :=
    inv N.source ≫ (CocartesianParametrizedOvercategories.productFiberIso C 0).inv
  let et₁ : correspondenceFiber (snd C I) 1 ⟶ correspondenceFiber N.projection 0 :=
    (CocartesianParametrizedOvercategories.productFiberIso C 1).hom ≫ N.source
  let et₂ : correspondenceFiber N.projection 1 ⟶ correspondenceFiber N.projection 1 := 𝟙 _
  have het₀_d : endpointDiagram α hα 0 ≫ et₀ = endpointDiagram (productDiagram h') (lift_snd _ _) 0 := by
    dsimp only [et₀]
    rw [hα_0, Category.assoc, IsIso.hom_inv_id_assoc]
    exact productEndpointDiagram_inv h' 0
  have het₁_d : endpointDiagram (productDiagram h') (lift_snd _ _) 1 ≫ et₁ = endpointDiagram φ hφ 0 := by
    dsimp only [et₁, φ]
    rw [← Category.assoc, productEndpointDiagram h' 1, h₁', hφ_0, Category.assoc]
  have het₂_d : endpointDiagram φ hφ 1 ≫ et₂ = endpointDiagram α hα 1 := by
    dsimp only [et₂, φ]
    rw [Category.comp_id, hφ_1, hα_1]
  obtain ⟨r_top, hr_top⟩ := associatedTransport_comp_of_triangle hqt_cart hqt_cocart σ_top' hσt'
    hN_cocart hN_cocart hC_cocart m_t0 m_t1 m_t2 hpb_t0 hpb_t1 hpb_t2
    φ hφ hpm_t0 α hα hpm_t1 (productDiagram h') (lift_snd _ _) hpm_t2
    et₀ (by
      apply pullback.hom_ext
      · dsimp only [et₀, m_t2, m_t1]
        simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
        rw [← Category.assoc (pullback.fst _ _),
          ← Category.assoc (CocartesianParametrizedOvercategories.productFiberIso C 0).inv,
          show (CocartesianParametrizedOvercategories.productFiberIso C 0).inv ≫
            pullback.fst _ _ ≫ fst C I = 𝟙 C from
            (CocartesianParametrizedOvercategories.productFiberIso C 0).inv_hom_id,
          Category.id_comp, IntervalCorrespondence.sourceInclusion, IsIso.inv_hom_id_assoc]
      · dsimp only [et₀, m_t2, m_t1]
        simp only [Category.assoc, pullback.lift_snd, pullback.condition_assoc]
        have hterm : inv N.source ≫ (CocartesianParametrizedOvercategories.productFiberIso C 0).inv ≫
            pullback.snd (snd C I) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
            pullback.snd N.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0)) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc (CocartesianParametrizedOvercategories.productFiberIso C 0).inv,
          ← Category.assoc (inv N.source), hterm, stdSimplex_const0_δ1_eq_δ2.symm])
    het₀_d
    et₁ (by
      apply pullback.hom_ext
      · dsimp only [et₁, m_t0, m_t2]
        simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
        rfl
      · dsimp only [et₁, m_t0, m_t2]
        simp only [Category.assoc, pullback.lift_snd, pullback.condition_assoc]
        have hterm : (CocartesianParametrizedOvercategories.productFiberIso C 1).hom ≫ N.source ≫
            pullback.snd N.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
            pullback.snd (snd C I) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc N.source,
          ← Category.assoc (CocartesianParametrizedOvercategories.productFiberIso C 1).hom,
          hterm, stdSimplex_const1_δ2_eq_const0_δ0.symm])
    het₁_d
    et₂ (by
      apply pullback.hom_ext
      · simp [et₂, m_t0, m_t1]
      · dsimp only [et₂, m_t0, m_t1]
        rw [Category.id_comp, Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
          pullback.condition_assoc, pullback.condition_assoc]
        exact congrArg (pullback.snd _ _ ≫ ·) stdSimplex_const1_δ0_eq_δ1.symm)
    het₂_d
    r_h' r_φ
  refine ⟨r_top, ?_⟩
  rw [hr_top, hr_h']
  have hsec' := areHomotopic_fatSliceChange_of_section h' hs_h'
  have hL_id' : iC₀.hom ≫
      fatOvercategoryChange (endpointDiagram α hα 0) (𝟙 K) et₀ ((Category.id_comp _).trans het₀_d) ≫
      (productEndpointSliceIso h' 0).hom = 𝟙 (fatOvercategory p₀) := by
    apply (fatOvercategoryHomEquiv p₀ (fatOvercategory p₀)).injective
    apply Subtype.ext
    dsimp only [productEndpointSliceIso]
    rw [← Category.assoc, fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp,
      fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    have hiC₀ : (fatOvercategoryHomEquiv (endpointDiagram α hα 0) (fatOvercategory p₀) iC₀.hom).val =
        (fatOvercategoryHomEquiv p₀ (fatOvercategory p₀) (𝟙 _)).val ≫ N.source := by
      simpa only [iC₀, Iso.trans_hom, Category.id_comp, asIso_hom] using
        fatOvercategoryHomEquiv_fiberIso_hom p₀ (asIso N.source) hα_0.symm (𝟙 _)
    rw [hiC₀]
    dsimp only [et₀]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hMid_id' : (productEndpointSliceIso h' 1).inv ≫
      fatOvercategoryChange (endpointDiagram (productDiagram h') (lift_snd _ _) 1) (𝟙 K) et₁
        ((Category.id_comp _).trans het₁_d) =
      iC₁.hom := by
    apply (fatOvercategoryHomEquiv (endpointDiagram φ hφ 0) (fatOvercategory (face K 1 ≫ h'))).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    have h1 : (fatOvercategoryHomEquiv (endpointDiagram (productDiagram h') (lift_snd _ _) 1)
        (fatOvercategory (face K 1 ≫ h')) (productEndpointSliceIso h' 1).inv).val =
        (fatOvercategoryHomEquiv (face K 1 ≫ h') (fatOvercategory (face K 1 ≫ h')) (𝟙 _)).val ≫
          (CocartesianParametrizedOvercategories.productFiberIso C 1).inv := by
      calc
        _ = (fatOvercategoryHomEquiv _ _ (𝟙 _ ≫ (productEndpointSliceIso h' 1).inv)).val := by
          rw [Category.id_comp]
        _ = _ := by dsimp only [productEndpointSliceIso]; rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
    have hiC₁ : (fatOvercategoryHomEquiv (endpointDiagram φ hφ 0)
        (fatOvercategory (face K 1 ≫ h')) iC₁.hom).val =
        (fatOvercategoryHomEquiv (face K 1 ≫ h') (fatOvercategory (face K 1 ≫ h')) (𝟙 _)).val ≫
          N.source := by
      simpa only [iC₁, Iso.trans_hom, Category.id_comp, asIso_hom] using
        fatOvercategoryHomEquiv_fiberIso_hom (face K 1 ≫ h') (asIso N.source)
          (d := endpointDiagram φ hφ 0) (by rw [hφ_0, h₁', Category.assoc]; rfl) (𝟙 _)
    rw [h1, hiC₁]
    dsimp only [et₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hR_id' : fatOvercategoryChange (endpointDiagram φ hφ 1) (𝟙 K) et₂
      ((Category.id_comp _).trans het₂_d) ≫ iD₁.hom = iD₁'.hom := by
    apply (fatOvercategoryHomEquiv p₁ (fatOvercategory (endpointDiagram φ hφ 1))).injective
    apply Subtype.ext
    have hL := fatOvercategoryHomEquiv_fiberIso_inv p₁ (asIso N.target) hα_1
      (fatOvercategoryChange (endpointDiagram φ hφ 1) (𝟙 K) et₂ ((Category.id_comp _).trans het₂_d))
    have hR := fatOvercategoryHomEquiv_fiberIso_inv p₁ (asIso N.target) hφ_1
      (𝟙 (fatOvercategory (endpointDiagram φ hφ 1)))
    change (fatOvercategoryHomEquiv p₁ _
      (fatOvercategoryChange (endpointDiagram φ hφ 1) (𝟙 K) et₂ ((Category.id_comp _).trans het₂_d) ≫
        (eqToIso (congrArg fatOvercategory hα_1)).hom ≫
        (fatOvercategoryFiberIso p₁ (asIso N.target)).inv)).val =
      (fatOvercategoryHomEquiv p₁ _
        (𝟙 _ ≫ (eqToIso (congrArg fatOvercategory hφ_1)).hom ≫
          (fatOvercategoryFiberIso p₁ (asIso N.target)).inv)).val
    rw [hL, hR]
    congr 1
    calc
      _ = (fatOvercategoryHomEquiv (endpointDiagram α hα 1) _
            (𝟙 _ ≫ fatOvercategoryChange (endpointDiagram φ hφ 1) (𝟙 K) et₂
              ((Category.id_comp _).trans het₂_d))).val := by
        rw [Category.id_comp (fatOvercategoryChange _ _ _ _)]
      _ = _ := by
        rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
        dsimp only [et₂]; rw [Category.comp_id]
  have hcomp_eq' : iC₀.hom ≫
      (fatOvercategoryChange (endpointDiagram α hα 0) (𝟙 K) et₀ ((Category.id_comp _).trans het₀_d) ≫
        ((productEndpointSliceIso h' 0).hom ≫ s_h' ≫ productRestriction h' 1 ≫
          (productEndpointSliceIso h' 1).inv) ≫
        fatOvercategoryChange (endpointDiagram (productDiagram h') (lift_snd _ _) 1) (𝟙 K) et₁
          ((Category.id_comp _).trans het₁_d) ≫
        r_φ.functor ≫
        fatOvercategoryChange (endpointDiagram φ hφ 1) (𝟙 K) et₂
          ((Category.id_comp _).trans het₂_d)) ≫
      iD₁.hom = (s_h' ≫ productRestriction h' 1) ≫ f'_CD := by
    dsimp only [f'_CD]
    calc
      _ = (iC₀.hom ≫
            fatOvercategoryChange (endpointDiagram α hα 0) (𝟙 K) et₀ ((Category.id_comp _).trans het₀_d) ≫
            (productEndpointSliceIso h' 0).hom) ≫ (s_h' ≫ productRestriction h' 1) ≫
            ((productEndpointSliceIso h' 1).inv ≫
              fatOvercategoryChange (endpointDiagram (productDiagram h') (lift_snd _ _) 1) (𝟙 K) et₁
                ((Category.id_comp _).trans het₁_d)) ≫
            r_φ.functor ≫
            (fatOvercategoryChange (endpointDiagram φ hφ 1) (𝟙 K) et₂
              ((Category.id_comp _).trans het₂_d) ≫ iD₁.hom) := by
        simp only [Category.assoc]
      _ = _ := by rw [hL_id', hMid_id', hR_id', Category.id_comp]
  rw [hcomp_eq']
  exact hsec'.comp_right f'_CD

/-- **HTT Lemma 5.2.5.2 (fat overcategory form, for any adjoint transformation `h'`).**
Given an adjunction `F ⊣ G` between quasicategories `C` and `D` where `C` has pullbacks and
`K`-indexed limits, and a natural transformation `h : K ⊗ Δ[1] ⟶ D` with adjoint transformation
`h' : K ⊗ Δ[1] ⟶ C`, the composite
`fatOvercategory p₀ ⟶ fatOvercategory (p₀ ≫ F) ⟶ fatOvercategory p₁` has a right adjoint `g`,
and `g` is homotopic to `fatOvercategory p₁ ⟶ fatOvercategory (p₁ ≫ G) ⟶ fatOvercategory p₀`
where the second functor is right adjoint to `fatSliceChange h'`. -/
theorem exists_fatDiagramSliceAdjunction_of_isAdjointTransformation
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C}
    (hPull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit q c)
    (hKLim : ∀ q : K ⟶ C, ∃ c, IsInfinityLimit q c)
    (h : K ⊗ Δ[1] ⟶ D) (h' : K ⊗ Δ[1] ⟶ C)
    (hAdjTrans : IsAdjointTransformation F G h h') :
    let p₀ : K ⟶ C := face K 0 ≫ h'
    let p₁ : K ⟶ D := face K 1 ≫ h
    have h₀ : face K 0 ≫ h = p₀ ≫ F := by
      obtain ⟨F_cyl, _, σ_bot, _, _, _, _, hσb_2, hσb_0, _, _, _, _⟩ := hAdjTrans
      let N := CartesianIntervalCorrespondence.correspondence G
      have hface : face K 1 ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) =
          face K 0 ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) := by
        rw [face, face, lift_whiskerLeft, lift_whiskerLeft]; congr 1
      apply (cancel_mono N.target).1
      apply AssociatedRelativeOvercategory.fiberHom_ext
      rw [Category.assoc, Category.assoc,
        show N.target ≫ pullback.fst _ _ = N.targetInclusion from rfl,
        Category.assoc (face K 0), ← hσb_0, ← Category.assoc, ← hface, Category.assoc,
        hσb_2, ← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
        F_cyl.atTarget, Category.assoc]
      rfl
    have h₁' : face K 1 ≫ h' = p₁ ≫ G := by
      obtain ⟨_, G_cyl, _, σ_top, _, _, _, _, _, _, hσt_2, hσt_0, _⟩ := hAdjTrans
      let N := CartesianIntervalCorrespondence.correspondence G
      have hface : face K 1 ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) =
          face K 0 ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) := by
        rw [face, face, lift_whiskerLeft, lift_whiskerLeft]; congr 1
      apply (cancel_mono N.source).1
      apply AssociatedRelativeOvercategory.fiberHom_ext
      rw [Category.assoc, Category.assoc,
        show N.source ≫ pullback.fst _ _ = N.sourceInclusion from rfl,
        Category.assoc (face K 1), ← hσt_2, ← Category.assoc, hface, Category.assoc,
        hσt_0, ← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
        G_cyl.atSource, Category.assoc]
      rfl
    ∃ (g : fatOvercategory p₁ ⟶ fatOvercategory p₀)
      (g'' : fatOvercategory (face K 1 ≫ h') ⟶ fatOvercategory (face K 0 ≫ h')),
      IsQuasicategoryLeftAdjoint
        (fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans h₀.symm) ≫
          fatSliceChange h) g ∧
      IsQuasicategoryLeftAdjoint (fatSliceChange h') g'' ∧
      AreHomotopic g
        (fatOvercategoryChange p₁ (𝟙 K) G ((Category.id_comp _).trans h₁'.symm) ≫ g'') := by
  intro p₀ p₁ h₀ h₁'
  let N := CartesianIntervalCorrespondence.correspondence G
  have hN_cart : IsCartesianFibration N.projection :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence G
  let : InnerFibration N.projection := hN_cart.innerFibration
  obtain ⟨F_cyl, G_cyl, σ_bot, σ_top, hF_cyl, hG_cyl,
    hσb_p, hσb_2, hσb_0, hσt_p, hσt_2, hσt_0, hσ_long⟩ := hAdjTrans
  have hN_cocart : IsCocartesianFibration N.projection :=
    N.isCocartesianFibration_of_associatedLeft ⟨F_cyl, hF_cyl⟩
  let ψ : K ⊗ I ⟶ N.total := (p₀ ▷ I) ≫ F_cyl.hom
  let φ : K ⊗ I ⟶ N.total := (p₁ ▷ I) ≫ G_cyl.hom
  let α : K ⊗ I ⟶ N.total := (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ σ_bot
  have hψ : ψ ≫ N.projection = snd K I := by
    dsimp only [ψ]; rw [Category.assoc, F_cyl.over, whiskerRight_snd]
  have hφ : φ ≫ N.projection = snd K I := by
    dsimp only [φ]; rw [Category.assoc, G_cyl.over, whiskerRight_snd]
  have hα : α ≫ N.projection = snd K I := by
    dsimp only [α]
    rw [Category.assoc, hσb_p, ← Category.assoc, whiskerLeft_snd, Category.assoc,
      stdSimplex_δ1_σ1, Category.comp_id]
  have hα_0 : endpointDiagram α hα 0 = p₀ ≫ N.source := by
    apply AssociatedRelativeOvercategory.fiberHom_ext
    have hface : face K 0 ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) =
        face K 0 ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) := by
      rw [face, lift_whiskerLeft, lift_whiskerLeft]; congr 1
    rw [endpointDiagram_fst]
    dsimp only [α]
    rw [← Category.assoc, hface, Category.assoc, hσb_2, ← Category.assoc,
      AssociatedRelativeOvercategory.face_natural, Category.assoc, F_cyl.atSource, Category.assoc]
    rfl
  have hα_1 : endpointDiagram α hα 1 = p₁ ≫ N.target := by
    apply AssociatedRelativeOvercategory.fiberHom_ext
    have hface : face K 1 ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) =
        face K 1 ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) := by
      rw [face, lift_whiskerLeft, lift_whiskerLeft]; congr 1
    rw [endpointDiagram_fst]
    dsimp only [α]
    rw [← Category.assoc, hface, Category.assoc, hσb_0, Category.assoc]
    rfl
  -- Step 1: Bottom triangle (over σ₁) gives r_bot : AssociatedTransport α hα
  obtain ⟨r_bot, hr_bot_hom⟩ :=
    exists_bottomTriangleTransport hN_cart hN_cocart p₀ h h₀ F_cyl hF_cyl σ_bot hσb_p hσb_2 hσb_0
      α rfl hα hα_0 hα_1
  -- Step 2: Top triangle (over σ₀) gives r_top : AssociatedTransport α hα and r_φ : AssociatedTransport φ hφ
  have hφ_0 : endpointDiagram φ hφ 0 = p₁ ≫ G ≫ N.source := by
    apply AssociatedRelativeOvercategory.fiberHom_ext
    rw [endpointDiagram_fst]; dsimp only [φ]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc, G_cyl.atSource,
      Category.assoc, Category.assoc]
    rfl
  have hφ_1 : endpointDiagram φ hφ 1 = p₁ ≫ N.target := by
    apply AssociatedRelativeOvercategory.fiberHom_ext
    rw [endpointDiagram_fst]; dsimp only [φ]
    rw [← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc, G_cyl.atTarget,
      Category.assoc]
    rfl
  let iC₀ : fatOvercategory p₀ ≅ fatOvercategory (endpointDiagram α hα 0) :=
    fatOvercategoryFiberIso p₀ (asIso N.source) ≪≫
      eqToIso (congrArg fatOvercategory hα_0.symm)
  let iD₁ : fatOvercategory (endpointDiagram α hα 1) ≅ fatOvercategory p₁ :=
    eqToIso (congrArg fatOvercategory hα_1) ≪≫
      (fatOvercategoryFiberIso p₁ (asIso N.target)).symm
  let iC₁ : fatOvercategory (face K 1 ≫ h') ≅ fatOvercategory (endpointDiagram φ hφ 0) :=
    fatOvercategoryFiberIso (face K 1 ≫ h') (asIso N.source) ≪≫
      eqToIso (congrArg fatOvercategory (by rw [hφ_0, h₁', Category.assoc]; rfl))
  let iD₁' : fatOvercategory (endpointDiagram φ hφ 1) ≅ fatOvercategory p₁ :=
    eqToIso (congrArg fatOvercategory hφ_1) ≪≫
      (fatOvercategoryFiberIso p₁ (asIso N.target)).symm
  obtain ⟨r_φ⟩ := exists_associatedTransport hN_cocart φ hφ
  let f'_CD : fatOvercategory (face K 1 ≫ h') ⟶ fatOvercategory p₁ :=
    iC₁.hom ≫ r_φ.functor ≫ iD₁'.hom
  obtain ⟨r_top, hTop_eq⟩ :=
    exists_topTriangleTransport hN_cart hN_cocart p₁ h' h₁' G_cyl σ_top hσt_p hσt_2 hσt_0
      α hσ_long hα hα_0 hα_1 hφ hφ_0 hφ_1 r_φ
  -- Step 3: Compare r_bot and r_top
  have hBotTop : AreHomotopic r_bot.functor r_top.functor :=
    areHomotopic_of_associatedTransport hN_cocart r_bot r_top
  let : (fatOvercategory p₀).Quasicategory := quasicategory_fatOvercategory _
  let : (fatOvercategory p₁).Quasicategory := quasicategory_fatOvercategory _
  let : (fatOvercategory (face K 1 ≫ h')).Quasicategory := quasicategory_fatOvercategory _
  have hSquare : AreHomotopic
      (fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans h₀.symm) ≫ fatSliceChange h)
      (fatSliceChange h' ≫ f'_CD) :=
    hr_bot_hom.symm.trans (((hBotTop.comp_right iD₁.hom).comp_left iC₀.hom).trans hTop_eq)
  -- Step 4: Adjointness of f'_CD and fatOvercategoryChange p₁ (𝟙 K) G _
  have hφ_cart : ∀ k : K _⦋0⦌,
      IsCartesianEdge N.projection (IntervalCorrespondence.intervalEdge k ≫ φ) := by
    intro k
    dsimp only [φ]
    have he : IntervalCorrespondence.intervalEdge k ≫ (p₁ ▷ I) =
        IntervalCorrespondence.intervalEdge (p₁.app (op ⦋0⦌) k) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [← Category.assoc, he]
    exact hG_cyl _
  have hMφ_cart : IsCartesianFibration (intervalCorrespondence φ hφ).projection :=
    (AssociatedRelativeOvercategory.isCartesianFibration_projection hN_cart φ hφ hφ_cart).1
  have hMφ_cocart : IsCocartesianFibration (intervalCorrespondence φ hφ).projection :=
    (isCocartesianFibration_projection hN_cocart φ hφ).1
  let : (correspondenceFiber N.projection 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : (correspondenceFiber N.projection 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  let : (fatOvercategory (endpointDiagram φ hφ 0)).Quasicategory := quasicategory_fatOvercategory _
  let : (fatOvercategory (endpointDiagram φ hφ 1)).Quasicategory := quasicategory_fatOvercategory _
  have hAdj_φ : IsQuasicategoryLeftAdjoint r_φ.functor
      (fatOvercategoryChange (endpointDiagram φ hφ 1) (𝟙 K) (inv N.target ≫ G ≫ N.source)
        (by rw [Category.id_comp, hφ_1, Category.assoc, IsIso.hom_inv_id_assoc, hφ_0])) :=
    ⟨{ toIntervalCorrespondence := intervalCorrespondence φ hφ
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hMφ_cart
       cocartesian := hMφ_cocart },
      r_φ.isAssociatedLeft,
      isAssociatedRight_directRightCylinder hN_cart G_cyl hG_cyl p₁⟩
  let g'_CD : fatOvercategory p₁ ⟶ fatOvercategory (face K 1 ≫ h') :=
    fatOvercategoryChange p₁ (𝟙 K) G ((Category.id_comp _).trans h₁'.symm)
  have hAdj_f' : IsQuasicategoryLeftAdjoint f'_CD g'_CD := by
    refine hAdj_φ.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso iC₁.hom)
      (categoricalEquivalences.of_isIso iD₁'.inv)
      (by
        dsimp only [f'_CD]
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        exact AreHomotopic.refl _)
      ?_
    have hEq : g'_CD ≫ iC₁.hom = iD₁'.inv ≫
        fatOvercategoryChange (endpointDiagram φ hφ 1) (𝟙 K) (inv N.target ≫ G ≫ N.source)
          (by rw [Category.id_comp, hφ_1, Category.assoc, IsIso.hom_inv_id_assoc, hφ_0]) := by
      apply (fatOvercategoryHomEquiv (endpointDiagram φ hφ 0) (fatOvercategory p₁)).injective
      apply Subtype.ext
      have hL := fatOvercategoryHomEquiv_fiberIso_hom (face K 1 ≫ h') (asIso N.source)
        (d := endpointDiagram φ hφ 0) (by rw [hφ_0, h₁', Category.assoc]; rfl) g'_CD
      have hR := fatOvercategoryHomEquiv_fiberIso_hom_eqToIso_inv p₁ (asIso N.target) hφ_1
        (𝟙 (fatOvercategory p₁))
      have hg' : (fatOvercategoryHomEquiv (face K 1 ≫ h') (fatOvercategory p₁) g'_CD).val =
          (fatOvercategoryHomEquiv p₁ (fatOvercategory p₁) (𝟙 _)).val ≫ G := by
        calc
          _ = (fatOvercategoryHomEquiv _ _ (𝟙 _ ≫ g'_CD)).val := by
            rw [Category.id_comp g'_CD]
          _ = _ := by dsimp only [g'_CD]; rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
      rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp]
      change (fatOvercategoryHomEquiv (endpointDiagram φ hφ 0) (fatOvercategory p₁)
          (g'_CD ≫ (fatOvercategoryFiberIso (face K 1 ≫ h') (asIso N.source)).hom ≫
            (eqToIso _).hom)).val =
        (fatOvercategoryHomEquiv (endpointDiagram φ hφ 1) (fatOvercategory p₁)
          (𝟙 _ ≫ (fatOvercategoryFiberIso p₁ (asIso N.target)).hom ≫
            (eqToIso (congrArg fatOvercategory hφ_1)).inv)).val ≫
          (inv N.target ≫ G ≫ N.source)
      rw [hL, hR, hg', asIso_hom, asIso_hom, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [hEq]
    exact AreHomotopic.refl _
  -- Step 5: Right adjoint of fatSliceChange h' from Section 3 and compose!
  obtain ⟨g'', hg''⟩ := exists_fatDiagramSlicePullbackAdjoint hPull hKLim h'
  have hComp := isQuasicategoryLeftAdjoint_comp (fatSliceChange h') f'_CD g'' g'_CD hg'' hAdj_f'
  exact ⟨g'_CD ≫ g'', g'', hComp.of_areHomotopic_left hSquare.symm, hg'', AreHomotopic.refl _⟩

/-- **HTT Lemma 5.2.5.2 (fat overcategory form).**
For an adjunction `F ⊣ G` between quasicategories `C` and `D` where `C` has pullbacks and
`K`-indexed limits, given morphisms `p₀ : K ⟶ C` into `C` and `p₁ : K ⟶ D` into `D` with a cylinder
`h : K ⊗ Δ[1] ⟶ D` linking `p₀ ≫ F` to `p₁`:
1. The composite `fatOvercategory p₀ ⟶ fatOvercategory (p₀ ≫ F) ⟶ fatOvercategory p₁`
   has a right adjoint `g`.
2. There exist an adjoint cylinder `h' : K ⊗ Δ[1] ⟶ C` linking `p₀` to `p₁ ≫ G` and
   a right adjoint `g''` to `fatSliceChange h'` such that `g` is homotopic to
   `fatOvercategory p₁ ⟶ fatOvercategory (p₁ ≫ G) ⟶ fatOvercategory p₀`. -/
theorem exists_fatDiagramSliceAdjunction
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hPull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit q c)
    (hKLim : ∀ q : K ⟶ C, ∃ c, IsInfinityLimit q c)
    (p₀ : K ⟶ C) (p₁ : K ⟶ D) (h : K ⊗ Δ[1] ⟶ D)
    (h₀ : face K 0 ≫ h = p₀ ≫ F) (h₁ : face K 1 ≫ h = p₁) :
    ∃ (h' : K ⊗ Δ[1] ⟶ C) (h₀' : face K 0 ≫ h' = p₀) (h₁' : face K 1 ≫ h' = p₁ ≫ G)
      (g : fatOvercategory p₁ ⟶ fatOvercategory p₀)
      (g'' : fatOvercategory (face K 1 ≫ h') ⟶ fatOvercategory (face K 0 ≫ h')),
      IsAdjointTransformation F G h h' ∧
      IsQuasicategoryLeftAdjoint
        (fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans h₀.symm) ≫
          fatSliceChange h ≫ eqToHom (congrArg fatOvercategory h₁)) g ∧
      IsQuasicategoryLeftAdjoint (fatSliceChange h') g'' ∧
      AreHomotopic g
        (fatOvercategoryChange p₁ (𝟙 K) G ((Category.id_comp _).trans h₁'.symm) ≫
          g'' ≫ eqToHom (congrArg fatOvercategory h₀')) := by
  obtain ⟨h', h₀', h₁', hAdjTrans⟩ := exists_adjointTransformation hAdj p₀ p₁ h h₀ h₁
  obtain ⟨g₀, g'', hg₀, hg'', hhom⟩ :=
    exists_fatDiagramSliceAdjunction_of_isAdjointTransformation hPull hKLim h h' hAdjTrans
  cases h₀'
  cases h₁
  refine ⟨h', rfl, h₁', g₀, g'', hAdjTrans, ?_, hg'', ?_⟩
  · simpa only [eqToHom_refl, Category.comp_id] using hg₀
  · simpa only [eqToHom_refl, Category.comp_id] using hhom

/-- **HTT Lemma 5.2.5.2 (join overcategory form, for any adjoint transformation `h'`).**
Given an adjunction `F ⊣ G` between quasicategories `C` and `D` where `C` has pullbacks and
`K`-indexed limits, and a natural transformation `h : K ⊗ Δ[1] ⟶ D` with adjoint transformation
`h' : K ⊗ Δ[1] ⟶ C`, the composite
`simplicialOvercategory p₀ ⟶ simplicialOvercategory (p₀ ≫ F) ⟶ simplicialOvercategory p₁`
has a right adjoint `g`, and `g` is homotopic to
`simplicialOvercategory p₁ ⟶ simplicialOvercategory (p₁ ≫ G) ⟶ simplicialOvercategory p₀`
where the second functor is right adjoint to `sliceChange h'`. -/
theorem exists_diagramSliceAdjunction_of_isAdjointTransformation
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C}
    (hPull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit q c)
    (hKLim : ∀ q : K ⟶ C, ∃ c, IsInfinityLimit q c)
    (h : K ⊗ Δ[1] ⟶ D) (h' : K ⊗ Δ[1] ⟶ C)
    (hAdjTrans : IsAdjointTransformation F G h h') :
    let p₀ : K ⟶ C := face K 0 ≫ h'
    let p₁ : K ⟶ D := face K 1 ≫ h
    have h₀ : face K 0 ≫ h = p₀ ≫ F := by
      obtain ⟨F_cyl, _, σ_bot, _, _, _, _, hσb_2, hσb_0, _, _, _, _⟩ := hAdjTrans
      let N := CartesianIntervalCorrespondence.correspondence G
      have hface : face K 1 ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) =
          face K 0 ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) := by
        rw [face, face, lift_whiskerLeft, lift_whiskerLeft]; congr 1
      apply (cancel_mono N.target).1
      apply AssociatedRelativeOvercategory.fiberHom_ext
      rw [Category.assoc, Category.assoc,
        show N.target ≫ pullback.fst _ _ = N.targetInclusion from rfl,
        Category.assoc (face K 0), ← hσb_0, ← Category.assoc, ← hface, Category.assoc,
        hσb_2, ← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
        F_cyl.atTarget, Category.assoc]
      rfl
    have h₁' : face K 1 ≫ h' = p₁ ≫ G := by
      obtain ⟨_, G_cyl, _, σ_top, _, _, _, _, _, _, hσt_2, hσt_0, _⟩ := hAdjTrans
      let N := CartesianIntervalCorrespondence.correspondence G
      have hface : face K 1 ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) =
          face K 0 ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) := by
        rw [face, face, lift_whiskerLeft, lift_whiskerLeft]; congr 1
      apply (cancel_mono N.source).1
      apply AssociatedRelativeOvercategory.fiberHom_ext
      rw [Category.assoc, Category.assoc,
        show N.source ≫ pullback.fst _ _ = N.sourceInclusion from rfl,
        Category.assoc (face K 1), ← hσt_2, ← Category.assoc, hface, Category.assoc,
        hσt_0, ← Category.assoc, AssociatedRelativeOvercategory.face_natural, Category.assoc,
        G_cyl.atSource, Category.assoc]
      rfl
    ∃ (g : simplicialOvercategory p₁ ⟶ simplicialOvercategory p₀)
      (g'' : simplicialOvercategory (face K 1 ≫ h') ⟶ simplicialOvercategory (face K 0 ≫ h')),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryPostcomp p₀ F ≫
          eqToHom (congrArg simplicialOvercategory h₀.symm) ≫ sliceChange h) g ∧
      IsQuasicategoryLeftAdjoint (sliceChange h') g'' ∧
      AreHomotopic g
        (simplicialOvercategoryPostcomp p₁ G ≫
          eqToHom (congrArg simplicialOvercategory h₁'.symm) ≫ g'') := by
  intro p₀ p₁ h₀ h₁'
  let : (simplicialOvercategory p₀).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (p₀ ≫ F)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (face K 0 ≫ h)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory p₁).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (p₁ ≫ G)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (face K 1 ≫ h')).Quasicategory := quasicategory_simplicialOvercategory _
  let : (fatOvercategory p₀).Quasicategory := quasicategory_fatOvercategory _
  let : (fatOvercategory (face K 0 ≫ h)).Quasicategory := quasicategory_fatOvercategory _
  let : (fatOvercategory p₁).Quasicategory := quasicategory_fatOvercategory _
  let : (fatOvercategory (face K 1 ≫ h')).Quasicategory := quasicategory_fatOvercategory _
  obtain ⟨gF, gF'', hgF, hgF'', hhomF⟩ :=
    exists_fatDiagramSliceAdjunction_of_isAdjointTransformation hPull hKLim h h' hAdjTrans
  let c₀ := fatOvercategoryComparison p₀
  let c₁ := fatOvercategoryComparison p₁
  let c₁' := fatOvercategoryComparison (face K 1 ≫ h')
  have hc₀ : categoricalEquivalences c₀ := categoricalEquivalences_fatOvercategoryComparison _
  have hc₁ : categoricalEquivalences c₁ := categoricalEquivalences_fatOvercategoryComparison _
  have hc₁' : categoricalEquivalences c₁' := categoricalEquivalences_fatOvercategoryComparison _
  obtain ⟨s₀, hs₀_l, hs₀_r⟩ := exists_homotopyInverse hc₀
  let g'' : simplicialOvercategory (face K 1 ≫ h') ⟶ simplicialOvercategory p₀ :=
    c₁' ≫ gF'' ≫ s₀
  let g : simplicialOvercategory p₁ ⟶ simplicialOvercategory p₀ :=
    c₁ ≫ gF ≫ s₀
  have hPostF : c₀ ≫ fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans h₀.symm) =
      simplicialOvercategoryPostcomp p₀ F ≫
        eqToHom (congrArg simplicialOvercategory h₀.symm) ≫
        fatOvercategoryComparison (face K 0 ≫ h) := by
    have hgen : ∀ (d : K ⟶ D) (hd : p₀ ≫ F = d),
        c₀ ≫ fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans hd) =
        simplicialOvercategoryPostcomp p₀ F ≫
          eqToHom (congrArg simplicialOvercategory hd) ≫
          fatOvercategoryComparison d := by
      rintro _ rfl
      rw [eqToHom_refl, Category.id_comp (fatOvercategoryComparison _)]
      exact (fatOvercategoryComparison_postcomp p₀ F).symm
    exact hgen (face K 0 ≫ h) h₀.symm
  have hPostG : c₁ ≫ fatOvercategoryChange p₁ (𝟙 K) G ((Category.id_comp _).trans h₁'.symm) =
      simplicialOvercategoryPostcomp p₁ G ≫
        eqToHom (congrArg simplicialOvercategory h₁'.symm) ≫ c₁' := by
    have hgen : ∀ (d : K ⟶ C) (hd : p₁ ≫ G = d),
        c₁ ≫ fatOvercategoryChange p₁ (𝟙 K) G ((Category.id_comp _).trans hd) =
        simplicialOvercategoryPostcomp p₁ G ≫
          eqToHom (congrArg simplicialOvercategory hd) ≫
          fatOvercategoryComparison d := by
      rintro _ rfl
      rw [eqToHom_refl, Category.id_comp (fatOvercategoryComparison _)]
      exact (fatOvercategoryComparison_postcomp p₁ G).symm
    exact hgen (face K 1 ≫ h') h₁'.symm
  have hLeftSq : AreHomotopic
      (c₀ ≫ fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans h₀.symm) ≫
        fatSliceChange h)
      ((simplicialOvercategoryPostcomp p₀ F ≫
        eqToHom (congrArg simplicialOvercategory h₀.symm) ≫ sliceChange h) ≫ c₁) := by
    have hpre : c₀ ≫ fatOvercategoryChange p₀ (𝟙 K) F ((Category.id_comp _).trans h₀.symm) ≫
        fatSliceChange h =
        (simplicialOvercategoryPostcomp p₀ F ≫
          eqToHom (congrArg simplicialOvercategory h₀.symm)) ≫
          fatOvercategoryComparison (face K 0 ≫ h) ≫ fatSliceChange h := by
      rw [← Category.assoc c₀, hPostF]
      simp only [Category.assoc]
    rw [hpre]
    have h1 := (areHomotopic_sliceChange_comparison h).symm.comp_left
      (simplicialOvercategoryPostcomp p₀ F ≫ eqToHom (congrArg simplicialOvercategory h₀.symm))
    simpa only [Category.assoc] using h1
  have hRightSq : AreHomotopic (g ≫ c₀) (c₁ ≫ gF) := by
    dsimp only [g]
    have h1 := hs₀_r.comp_left (c₁ ≫ gF)
    rw [Category.comp_id] at h1
    simpa only [Category.assoc] using h1
  have hRightSq'' : AreHomotopic (g'' ≫ c₀) (c₁' ≫ gF'') := by
    dsimp only [g'']
    have h1 := hs₀_r.comp_left (c₁' ≫ gF'')
    rw [Category.comp_id] at h1
    simpa only [Category.assoc] using h1
  have hg_adj : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryPostcomp p₀ F ≫
        eqToHom (congrArg simplicialOvercategory h₀.symm) ≫ sliceChange h) g :=
    hgF.of_categoricalEquivalences hc₀ hc₁ hLeftSq.symm hRightSq
  have hg''_adj : IsQuasicategoryLeftAdjoint (sliceChange h') g'' :=
    hgF''.of_categoricalEquivalences hc₀ hc₁' (areHomotopic_sliceChange_comparison h') hRightSq''
  have hFactor : AreHomotopic g
      (simplicialOvercategoryPostcomp p₁ G ≫
        eqToHom (congrArg simplicialOvercategory h₁'.symm) ≫ g'') := by
    dsimp only [g, g'']
    have h1 : AreHomotopic (c₁ ≫ gF ≫ s₀)
        ((c₁ ≫ fatOvercategoryChange p₁ (𝟙 K) G ((Category.id_comp _).trans h₁'.symm) ≫ gF'') ≫ s₀) := by
      simpa only [Category.assoc] using (hhomF.comp_left c₁).comp_right s₀
    have h2 : (c₁ ≫ fatOvercategoryChange p₁ (𝟙 K) G ((Category.id_comp _).trans h₁'.symm) ≫ gF'') ≫ s₀ =
        simplicialOvercategoryPostcomp p₁ G ≫
          eqToHom (congrArg simplicialOvercategory h₁'.symm) ≫ c₁' ≫ gF'' ≫ s₀ := by
      rw [← Category.assoc c₁, hPostG]
      simp only [Category.assoc]
    rwa [h2] at h1
  exact ⟨g, g'', hg_adj, hg''_adj, hFactor⟩

/-- **HTT Lemma 5.2.5.2 (join overcategory form).**
For an adjunction `F ⊣ G` between quasicategories `C` and `D` where `C` has pullbacks and
`K`-indexed limits, given morphisms `p₀ : K ⟶ C` into `C` and `p₁ : K ⟶ D` into `D` with a cylinder
`h : K ⊗ Δ[1] ⟶ D` linking `p₀ ≫ F` to `p₁`:
1. The composite
   `simplicialOvercategory p₀ ⟶ simplicialOvercategory (p₀ ≫ F) ⟶ simplicialOvercategory p₁`
   has a right adjoint `g`.
2. There exist an adjoint cylinder `h' : K ⊗ Δ[1] ⟶ C` linking `p₀` to `p₁ ≫ G` and
   a right adjoint `g''` to `sliceChange h'` such that `g` is homotopic to
   `simplicialOvercategory p₁ ⟶ simplicialOvercategory (p₁ ≫ G) ⟶ simplicialOvercategory p₀`. -/
theorem exists_diagramSliceAdjunction
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} {G : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hPull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit q c)
    (hKLim : ∀ q : K ⟶ C, ∃ c, IsInfinityLimit q c)
    (p₀ : K ⟶ C) (p₁ : K ⟶ D) (h : K ⊗ Δ[1] ⟶ D)
    (h₀ : face K 0 ≫ h = p₀ ≫ F) (h₁ : face K 1 ≫ h = p₁) :
    ∃ (h' : K ⊗ Δ[1] ⟶ C) (h₀' : face K 0 ≫ h' = p₀) (h₁' : face K 1 ≫ h' = p₁ ≫ G)
      (g : simplicialOvercategory p₁ ⟶ simplicialOvercategory p₀)
      (g'' : simplicialOvercategory (face K 1 ≫ h') ⟶ simplicialOvercategory (face K 0 ≫ h')),
      IsAdjointTransformation F G h h' ∧
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryPostcomp p₀ F ≫
          eqToHom (congrArg simplicialOvercategory h₀.symm) ≫
          sliceChange h ≫ eqToHom (congrArg simplicialOvercategory h₁)) g ∧
      IsQuasicategoryLeftAdjoint (sliceChange h') g'' ∧
      AreHomotopic g
        (simplicialOvercategoryPostcomp p₁ G ≫
          eqToHom (congrArg simplicialOvercategory h₁'.symm) ≫
          g'' ≫ eqToHom (congrArg simplicialOvercategory h₀')) := by
  obtain ⟨h', h₀', h₁', hAdjTrans⟩ := exists_adjointTransformation hAdj p₀ p₁ h h₀ h₁
  obtain ⟨g₀, g'', hg₀, hg'', hhom⟩ :=
    exists_diagramSliceAdjunction_of_isAdjointTransformation hPull hKLim h h' hAdjTrans
  cases h₀'
  cases h₁
  refine ⟨h', rfl, h₁', g₀, g'', hAdjTrans, ?_, hg'', ?_⟩
  · simpa only [eqToHom_refl, Category.comp_id] using hg₀
  · simpa only [eqToHom_refl, Category.comp_id] using hhom

end

end DiagramSliceAdjunction

end HigherToposTheory
