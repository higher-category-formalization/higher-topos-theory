module

public import HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
public import HigherToposTheory.Chapter6.RelativeHomotopyReflection

import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.KanArrowPushout
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.PresentableSmallLimits
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# The native boundary on evaluated relative homotopy objects

The source is the original slice product representing the pullback of the
evaluated sphere. The target is the evaluated equator in the codomain
slice. The comparison acts on all section spaces of the two representables.
Evaluating it on the identity gives the boundary edge in the original slice.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

private def overSection {S : SSet.{u}} {A B : Over S} (f : A ⟶ B)
    (h : trivialKanFibrations f.left) : { s : B ⟶ A // s ≫ f = 𝟙 B } := by
  let hs := exists_coherentSection_of_rlp_monomorphisms
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ h)
  let s := hs.choose
  have w := hs.choose_spec.choose_spec.1
  refine ⟨Over.homMk s ?_, ?_⟩
  · rw [← CategoryTheory.Over.w f, ← Category.assoc, w, Category.id_comp]
  · exact Over.OverMorphism.ext w

private theorem overSection_categorical {S : SSet.{u}} {A B : Over S} (f : A ⟶ B)
    (h : trivialKanFibrations f.left) :
    categoricalEquivalences (overSection f h).val.left := by
  have w : (overSection f h).val.left ≫ f.left = 𝟙 B.left :=
    congrArg Over.Hom.left (overSection f h).property
  exact categoricalEquivalences.of_postcomp _ f.left (categorical_of_trivial h)
    (w.symm ▸ categoricalEquivalences.id_mem _)

private theorem overPullback_trivial {S T : SSet.{u}} (p : T ⟶ S) {A B : Over S}
    (f : A ⟶ B) (h : trivialKanFibrations f.left) :
    trivialKanFibrations ((Over.pullback p).map f).left :=
  trivialKanFibrations.of_isPullback (HigherToposTheory.pullback_over_map_isPullback p f).flip h

/-- An equivalence of total quasicategories admits an inverse over the base
when its source is a right fibration. The retraction is taken over the
specified base projection. -/
private theorem exists_inverse_over_rightFibration {S : SSet.{u}} [S.Quasicategory]
    {A B : Over S} [B.left.Quasicategory] (f : A ⟶ B) (h : categoricalEquivalences f.left)
    (hp : IsRightFibration A.hom) :
    ∃ r : B ⟶ A, categoricalEquivalences r.left := by
  let F := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations f.left
  have hi := quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ F.hi
  have hp' : categoricalEquivalences F.p :=
    categoricalEquivalences.of_precomp F.i F.p hi.2 (by rw [F.fac]; exact h)
  have ht : (monomorphisms SSet.{u}).rlp F.p := by
    rw [← categoricalFibrations_inf_categoricalEquivalences]
    exact ⟨(categoricalFibrations_iff_quasicategoryIsofibrations _).2 F.hp, hp'⟩
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms ht
  let sq : CommSq (𝟙 A.left) F.i A.hom (F.p ≫ B.hom) :=
    ⟨by rw [Category.id_comp, ← Category.assoc, F.fac, CategoryTheory.Over.w]⟩
  let : sq.HasLift := (F.hi _ (quasicategoryIsofibrations_of_isRightFibration hp)).sq_hasLift sq
  refine ⟨Over.homMk (s ≫ sq.lift) (by rw [Category.assoc, sq.fac_right, ← Category.assoc, hs, Category.id_comp]), ?_⟩
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_postcomp s F.p hp' (hs.symm ▸ categoricalEquivalences.id_mem _))
    (categoricalEquivalences.of_precomp F.i sq.lift hi.2 (sq.fac_left.symm ▸ categoricalEquivalences.id_mem _))

private abbrev overInverse {S : SSet.{u}} [S.Quasicategory] {A B : Over S}
    [B.left.Quasicategory] (f : A ⟶ B) (h : categoricalEquivalences f.left)
    (hp : IsRightFibration A.hom) : B ⟶ A :=
  (exists_inverse_over_rightFibration f h hp).choose

/-- The original slice of the codomain slice over the given arrow. -/
abbrev boundarySlice {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :=
  pointSlice (pointSlice C y) (overcategoryVertex f)

/-- The actual source product in the codomain slice. Its evaluation to the
second factor will be the source of the boundary in `boundarySlice f`. -/
abbrev BoundarySourceProduct {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) {n : ℕ}
    (τ : SphereTruncation y n) :=
  EvaluatedProduct (overcategoryVertex τ.evaluation) (overcategoryVertex f)

abbrev pointRepresentable {C : SSet.{u}} (x : C _⦋0⦌) : Over C :=
  Over.mk (simplicialOvercategoryProjection (pointClass x))

private abbrev sourceOver {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) (i : ℕ) :
    Over (boundarySlice f) :=
  Over.mk (hemisphereSourceEvaluation f i ≫ (nativeBaseIso f).inv)

abbrev targetOver {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) (i : ℕ) :
    Over (boundarySlice f) :=
  Over.mk (hemisphereTargetEvaluation f i ≫ (nativeBaseIso f).inv)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private def sourcePairComparisonData {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) (i : ℕ)
    (τ : SphereTruncation y (i + 1)) [C.Quasicategory] :
    { m : (Over.pullback (simplicialOvercategoryProjection (pointClass (overcategoryVertex f)))).obj
        (pointRepresentable (overcategoryVertex τ.evaluation)) ⟶
      Over.mk (pullback.snd (coneEvaluation y (sphereLast i)) (edgeTargetSlice f) ≫ (nativeBaseIso f).inv) //
      categoricalEquivalences m.left } := by
  let ev := coneEvaluation y (sphereLast i)
  let p := simplicialOvercategoryProjection (pointClass (overcategoryVertex f))
  let v := edgeTargetSlice f
  let O := Over.mk (sphereConeRestriction τ ≫ ev)
  let A := pointRepresentable (overcategoryVertex τ.evaluation)
  let r : O ⟶ A := Over.homMk (sphereConeToRepresentable τ) (sphereConeToRepresentable_projection τ)
  let s : O ⟶ Over.mk ev := Over.homMk (sphereConeRestriction τ) rfl
  let j := (Over.pullback p).map ((overSection r (sphereConeToRepresentable_trivialKanFibrations τ)).val ≫ s)
  let k : pullback ev p ⟶ pullback ev v :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (nativeBaseIso f).hom) (by
      rw [Category.assoc, nativeBaseIso_projection, pullback.condition])
  have hk : k ≫ (pullback.snd ev v ≫ (nativeBaseIso f).inv) = pullback.snd ev p := by
    rw [← Category.assoc, pullback.lift_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hk' : IsIso k := by
    let l : pullback ev v ⟶ pullback ev p :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (nativeBaseIso f).inv) (by
        have hv : (nativeBaseIso f).hom ≫ v = p := nativeBaseIso_projection f
        rw [Category.assoc, ← hv, Iso.inv_hom_id_assoc, pullback.condition])
    refine ⟨⟨l, ?_, ?_⟩⟩
    · apply pullback.hom_ext
      · simp [k, l]
      · simp only [Category.assoc, l, pullback.lift_snd, hk, Category.id_comp]
    · apply pullback.hom_ext
      · simp [k, l]
      · simp [k, l]
  have hj : categoricalEquivalences j.left := by
    change categoricalEquivalences (((Over.pullback p).map
      ((overSection r (sphereConeToRepresentable_trivialKanFibrations τ)).val ≫ s)).left)
    rw [Functor.map_comp]
    apply categoricalEquivalences.comp_mem
    · have w := congrArg Over.Hom.left ((Over.pullback p).congr_map
          (overSection r (sphereConeToRepresentable_trivialKanFibrations τ)).property)
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at w
      apply categoricalEquivalences.of_postcomp _ _
        (categorical_of_trivial (overPullback_trivial p r (sphereConeToRepresentable_trivialKanFibrations τ)))
      change categoricalEquivalences (((Over.pullback p).map
        (overSection r (sphereConeToRepresentable_trivialKanFibrations τ)).val).left ≫
        ((Over.pullback p).map r).left)
      have w' : ((Over.pullback p).map
          (overSection r (sphereConeToRepresentable_trivialKanFibrations τ)).val).left ≫
          ((Over.pullback p).map r).left = 𝟙 _ := w
      rw [w']
      exact categoricalEquivalences.id_mem _
    · exact categorical_of_trivial (overPullback_trivial p s (sphereConeRestriction_trivialKanFibrations τ))
  exact ⟨j ≫ Over.homMk k hk, categoricalEquivalences.comp_mem _ _ hj
    (categoricalEquivalences.of_isIso k)⟩

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private def sourceRepresentableComparisonData {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (i : ℕ) (τ : SphereTruncation y (i + 1)) (P : BoundarySourceProduct f τ) :
    { m : pointRepresentable (overcategoryVertex P.evaluation) ⟶ sourceOver f i //
      categoricalEquivalences m.left } := by
  let ev := coneEvaluation y (sphereLast i)
  let v := edgeTargetSlice f
  let Q := Over.mk (productConeToPair P ≫ pullback.snd _ _)
  let r : Q ⟶ pointRepresentable (overcategoryVertex P.evaluation) :=
    Over.homMk _ (productConeToRepresentable_projection P)
  let s : Q ⟶ (Over.pullback (simplicialOvercategoryProjection (pointClass (overcategoryVertex f)))).obj
      (pointRepresentable (overcategoryVertex τ.evaluation)) := Over.homMk (productConeToPair P) rfl
  let t : sourceOver f i ⟶ Over.mk (pullback.snd ev v ≫ (nativeBaseIso f).inv) :=
    Over.homMk (hemisphereSourceComparison f i) (by
      change _ ≫ (pullback.snd ev v ≫ (nativeBaseIso f).inv) =
        hemisphereSourceEvaluation f i ≫ (nativeBaseIso f).inv
      rw [← Category.assoc, hemisphereSourceComparison_projection])
  let v' := sourcePairComparisonData f i τ
  refine ⟨(overSection r (productConeToRepresentable_trivialKanFibrations P)).val ≫ s ≫
    v'.val ≫ (overSection t (hemisphereSourceComparison_trivialKanFibrations f i)).val, ?_⟩
  exact categoricalEquivalences.comp_mem _ _
    (overSection_categorical r (productConeToRepresentable_trivialKanFibrations P))
    (categoricalEquivalences.comp_mem _ _
      (categorical_of_trivial (productConeToPair_trivialKanFibrations P))
      (categoricalEquivalences.comp_mem _ _ v'.property
        (overSection_categorical t (hemisphereSourceComparison_trivialKanFibrations f i))))

private theorem targetOver_quasicategory {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (i : ℕ) : (targetOver f i).left.Quasicategory := by
  have h : rightFibrations (cylinderTop f (Equator i)) := by
    let : Mono (SSet.ι₁ : Equator.{u} i ⟶ _) := mono_of_mono_fac (SSet.ι₁_fst (Equator i))
    exact (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryRestrict _ _)
  let a := simplicialOvercategoryRestrict (equatorUpper i) (SSet.comp_const (equatorUpper i) y)
  let b := cylinderTop f (Equator i)
  let p := pullback.fst a b
  have h' : rightFibrations p := rightFibrations.of_isPullback (IsPullback.of_hasPullback a b).flip h
  let : InnerFibration p := (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ h')
  exact quasicategory_of_innerFibration p

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private def targetRepresentableComparisonData {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (i : ℕ) (τ : SphereTruncation (overcategoryVertex f) i) :
    { m : targetOver f i ⟶ pointRepresentable (overcategoryVertex τ.evaluation) //
      categoricalEquivalences m.left } := by
  let ev := coneEvaluation (overcategoryVertex f) (SSet.const (boundaryLastVertex i))
  let R := Over.mk ev
  let q : R ⟶ targetOver f i := Over.homMk (nativeTargetComparison f i) (by
    change _ ≫ (hemisphereTargetEvaluation f i ≫ (nativeBaseIso f).inv) = ev
    rw [← Category.assoc, nativeTargetComparison_evaluation, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  let : (targetOver f i).left.Quasicategory := targetOver_quasicategory f i
  have hR : IsRightFibration R.hom := by
    let : Mono (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator i) :=
      stdSimplex.isTerminalObj₀.mono_from _
    exact isRightFibration_simplicialOvercategoryRestrict _ _
  let k := overInverse q (nativeTargetComparison_categoricalEquivalences f i) hR
  let Q := Over.mk (sphereConeRestriction τ ≫ ev)
  let r : Q ⟶ R := Over.homMk (sphereConeRestriction τ) rfl
  let s : Q ⟶ pointRepresentable (overcategoryVertex τ.evaluation) :=
    Over.homMk (sphereConeToRepresentable τ) (sphereConeToRepresentable_projection τ)
  refine ⟨k ≫ (overSection r (sphereConeRestriction_trivialKanFibrations τ)).val ≫ s, ?_⟩
  exact categoricalEquivalences.comp_mem _ _
    (exists_inverse_over_rightFibration q (nativeTargetComparison_categoricalEquivalences f i) hR).choose_spec
    (categoricalEquivalences.comp_mem _ _
      (overSection_categorical r (sphereConeRestriction_trivialKanFibrations τ))
      (categorical_of_trivial (sphereConeToRepresentable_trivialKanFibrations τ)))

/-- The coherent boundary map between the two original represented mapping
functors. Both projections are the actual sphere evaluation edges. -/
def nativeBoundaryRepresentableMap {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (i : ℕ) (τ : SphereTruncation y (i + 1))
    (P : BoundarySourceProduct f τ) (υ : SphereTruncation (overcategoryVertex f) i) :
    pointRepresentable (overcategoryVertex P.evaluation) ⟶ pointRepresentable (overcategoryVertex υ.evaluation) :=
  (sourceRepresentableComparisonData f i τ P).val ≫
    (Over.homMk (hemisphereRestriction f i) (by
      change _ ≫ (hemisphereTargetEvaluation f i ≫ (nativeBaseIso f).inv) =
        hemisphereSourceEvaluation f i ≫ (nativeBaseIso f).inv
      rw [← Category.assoc, hemisphereRestriction_evaluation]) : sourceOver f i ⟶ targetOver f i) ≫
    (targetRepresentableComparisonData f i υ).val

/-- A categorical equivalence on the hemisphere classifiers induces a
categorical equivalence of the actual representables. -/
theorem nativeBoundaryRepresentableMap_categorical {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y) (i : ℕ) (τ : SphereTruncation y (i + 1))
    (P : BoundarySourceProduct f τ) (υ : SphereTruncation (overcategoryVertex f) i)
    (h : categoricalEquivalences (hemisphereRestriction f i)) :
    categoricalEquivalences (nativeBoundaryRepresentableMap f i τ P υ).left :=
  categoricalEquivalences.comp_mem _ _ (sourceRepresentableComparisonData f i τ P).property
    (categoricalEquivalences.comp_mem _ _ h (targetRepresentableComparisonData f i υ).property)

/-- The operation acts on mapping spaces naturally for all test diagrams
over the original iterated point slice. -/
def nativeBoundarySections {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (i : ℕ) (τ : SphereTruncation y (i + 1))
    (P : BoundarySourceProduct f τ) (υ : SphereTruncation (overcategoryVertex f) i) :
    sectionSpaceFunctor (simplicialOvercategoryProjection (pointClass (overcategoryVertex P.evaluation))) ⟶
      sectionSpaceFunctor (simplicialOvercategoryProjection (pointClass (overcategoryVertex υ.evaluation))) :=
  let m := nativeBoundaryRepresentableMap f i τ P υ
  sectionSpacePostcomposeNatTrans _ _ m.left (CategoryTheory.Over.w m)

section SectionComparisons

open CategoryTheory.MonoidalClosed

private theorem sectionEquivalence_of_categorical {S : SSet.{u}} [S.Quasicategory]
    {P Q : Over S} (m : P ⟶ Q) (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (he : categoricalEquivalences m.left) : RightFibrationSectionEquivalence m := by
  intro A
  have h₁ := sectionSpace_kanComplex_of_rightFibration P.hom hp A.hom
  have h₂ := sectionSpace_kanComplex_of_rightFibration Q.hom hq A.hom
  let C := (ihom A.left).obj S
  let X := (ihom A.left).obj P.left
  let Y := (ihom A.left).obj Q.left
  let p : X ⟶ C := (ihom A.left).map P.hom
  let q : Y ⟶ C := (ihom A.left).map Q.hom
  let b : (Δ[0] : SSet.{u}) ⟶ C := SSet.const (functionSpaceVertexEquiv _ _ A.hom)
  let f : X ⟶ Y := (ihom A.left).map m.left
  have h : f ≫ q = p := by
    change (ihom A.left).map m.left ≫ (ihom A.left).map Q.hom = (ihom A.left).map P.hom
    rw [← CategoryTheory.Functor.map_comp, CategoryTheory.Over.w]
  let : InnerFibration P.hom := (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hp)
  let : InnerFibration Q.hom := (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hq)
  let : P.left.Quasicategory := quasicategory_of_innerFibration P.hom
  let : Q.left.Quasicategory := quasicategory_of_innerFibration Q.hom
  have hf : categoricalEquivalences f := he.ihom_map _
  have hp' := quasicategoryIsofibrations_of_isRightFibration
    ((isRightFibration_iff_rightFibrations p).2 (rightFibrations_ihom_map _ hp))
  have hq' := quasicategoryIsofibrations_of_isRightFibration
    ((isRightFibration_iff_rightFibrations q).2 (rightFibrations_ihom_map _ hq))
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : C.Quasicategory := inferInstanceAs (((ihom A.left).obj S).Quasicategory)
  let g := sectionSpacePostcompose P.hom Q.hom m.left m.w A.hom
  have hg : categoricalEquivalences g := by
    apply HigherToposTheory.categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback p b).flip
      (IsPullback.of_hasPullback q b).flip hp' hq' (by simp) (by simpa using h.symm)
      (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) hf
    · change g ≫ pullback.snd q b = pullback.snd p b ≫ 𝟙 _
      simp only [Category.comp_id]
      exact pullback.lift_snd _ _ _
    · change g ≫ pullback.fst q b = pullback.fst p b ≫ f
      exact pullback.lift_fst _ _ _
  exact ⟨h₁, h₂, (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan g).1 hg⟩

private theorem cylinderEvaluation_rightFibrations {C K : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (b : (Δ[0] : SSet.{u}) ⟶ K) :
    rightFibrations (cylinderEvaluation f b) := by
  rw [cylinderEvaluation_eq]
  let : Mono (vertexCylinder b) := mono_of_mono_fac (CategoryTheory.CartesianMonoidalCategory.lift_snd _ _)
  exact (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryRestrict _ _)

private theorem sourceOver_rightFibrations {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (i : ℕ) : rightFibrations (sourceOver f i).hom := by
  let : Mono (lowerSphere.{u} i) := lowerSphere_mono i
  apply rightFibrations.comp_mem _ _ _ (rightFibrations.of_isIso _)
  apply rightFibrations.comp_mem _ _ _ (cylinderEvaluation_rightFibrations f _)
  exact rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryRestrict
      (lowerSphere i) (SSet.comp_const (lowerSphere i) y)))

private theorem targetOver_rightFibrations {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (i : ℕ) : rightFibrations (targetOver f i).hom := by
  let : Mono (equatorUpper.{u} i) := inferInstance
  apply rightFibrations.comp_mem _ _ _ (rightFibrations.of_isIso _)
  apply rightFibrations.comp_mem _ _ _ (cylinderEvaluation_rightFibrations f _)
  exact rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryRestrict
      (equatorUpper i) (SSet.comp_const (equatorUpper i) y)))

private theorem pointRepresentable_rightFibrations {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    rightFibrations (pointRepresentable x).hom :=
  (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)

/-- The source evaluation comparison used by the boundary, on all section
spaces of the original iterated slice. -/
def nativeBoundarySourceSections {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (i : ℕ) (τ : SphereTruncation y (i + 1)) (P : BoundarySourceProduct f τ) :
    sectionSpaceFunctor (simplicialOvercategoryProjection (pointClass (overcategoryVertex P.evaluation))) ⟶
      sectionSpaceFunctor (hemisphereSourceEvaluation f i ≫ (nativeBaseIso f).inv) :=
  let m := (sourceRepresentableComparisonData f i τ P).val
  sectionSpacePostcomposeNatTrans _ _ m.left (CategoryTheory.Over.w m)

/-- The target evaluation comparison used by the boundary, on all section
spaces of the original iterated slice. -/
def nativeBoundaryTargetSections {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (i : ℕ) (υ : SphereTruncation (overcategoryVertex f) i) :
    sectionSpaceFunctor (hemisphereTargetEvaluation f i ≫ (nativeBaseIso f).inv) ⟶
      sectionSpaceFunctor (simplicialOvercategoryProjection (pointClass (overcategoryVertex υ.evaluation))) :=
  let m := (targetRepresentableComparisonData f i υ).val
  sectionSpacePostcomposeNatTrans _ _ m.left (CategoryTheory.Over.w m)

/-- The source comparison has a homotopy inverse on the mapping space from
any test diagram over the original slice. -/
theorem nativeBoundarySourceSections_hasHomotopyInverse {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y) (i : ℕ) (τ : SphereTruncation y (i + 1))
    (P : BoundarySourceProduct f τ) (A : Over (boundarySlice f)) :
    HasSimplicialHomotopyInverse ((nativeBoundarySourceSections f i τ P).app (op A)) :=
  (sectionEquivalence_of_categorical _ (pointRepresentable_rightFibrations _)
    (sourceOver_rightFibrations f i) (sourceRepresentableComparisonData f i τ P).property A).2.2

/-- The target comparison has a homotopy inverse on the mapping space from
any test diagram over the original slice. -/
theorem nativeBoundaryTargetSections_hasHomotopyInverse {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y) (i : ℕ) (υ : SphereTruncation (overcategoryVertex f) i)
    (A : Over (boundarySlice f)) :
    HasSimplicialHomotopyInverse ((nativeBoundaryTargetSections f i υ).app (op A)) :=
  (sectionEquivalence_of_categorical _ (targetOver_rightFibrations f i)
    (pointRepresentable_rightFibrations _) (targetRepresentableComparisonData f i υ).property A).2.2


end SectionComparisons

section RepresentedEdge

variable {C : SSet.{u}} {a b : C _⦋0⦌}

private theorem pointProjection_edge (e : Edge a b) :
    SSet.const (overcategoryVertex e) ≫ simplicialOvercategoryProjection (pointClass b) =
      pointClass a := by
  rw [simplicialOvercategoryProjection_homEquiv]
  have h : (simplicialOvercategoryHomEquiv (pointClass b) (Δ[0] : SSet.{u})
        (SSet.const (overcategoryVertex e))).val = joinPointIso.hom ≫ edgeSimplex e := by
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact simplicialOvercategoryVertexEquiv_overcategoryVertex e
  rw [h, ← Category.assoc, HigherToposTheory.simplicialJoinStdIso_inl]
  have hδ : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) = stdSimplex.δ (1 : Fin 2) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  rw [hδ]
  exact e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero a)

def sectionOnIdentity (F : pointRepresentable a ⟶ pointRepresentable b) :
    (Δ[0] : SSet.{u}) ⟶ pointSlice C b :=
  SSet.const (overcategoryVertex (Edge.id a)) ≫ F.left

private theorem sectionOnIdentity_projection (F : pointRepresentable a ⟶ pointRepresentable b) :
    sectionOnIdentity F ≫ simplicialOvercategoryProjection (pointClass b) = pointClass a := by
  have h := CategoryTheory.Over.w F
  change F.left ≫ simplicialOvercategoryProjection (pointClass b) =
    simplicialOvercategoryProjection (pointClass a) at h
  rw [sectionOnIdentity, Category.assoc, h]
  exact pointProjection_edge (Edge.id a)

set_option backward.isDefEq.respectTransparency false in
private def edgeOfPointSection {C : SSet.{u}} {a b : C _⦋0⦌}
    (s : (Δ[0] : SSet.{u}) ⟶ pointSlice C b)
    (hs : s ≫ simplicialOvercategoryProjection (pointClass b) = pointClass a) :
    Edge a b := by
  let p := pointClass b
  let u := (simplicialOvercategoryHomEquiv p _ s).val
  let v := joinPointIso.inv ≫ u
  have ha : stdSimplex.δ (1 : Fin 2) ≫ v = pointClass a := by
    have hδ : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ joinPointIso.hom = stdSimplex.δ (1 : Fin 2) := by
      rw [HigherToposTheory.simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro i
      fin_cases i
      rfl
    dsimp only [v]
    rw [← hδ, Category.assoc, Iso.hom_inv_id_assoc, ← simplicialOvercategoryProjection_homEquiv]
    exact hs
  have hb : stdSimplex.δ (0 : Fin 2) ≫ v = p := by
    dsimp only [v]
    rw [← Category.assoc, edgeJoin_inv_target]
    exact (simplicialOvercategoryHomEquiv p _ s).property
  exact
    ⟨SSet.yonedaEquiv v, by
        change C.δ 1 (SSet.yonedaEquiv v) = a
        rw [← stdSimplex.yonedaEquiv_δ_comp, ha, SSet.yonedaEquiv_const],
      by
        change C.δ 0 (SSet.yonedaEquiv v) = b
        rw [← stdSimplex.yonedaEquiv_δ_comp, hb, SSet.yonedaEquiv_const]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem edgeOfPointSection_value {t : C _⦋0⦌}
    (s : (Δ[0] : SSet.{u}) ⟶ pointSlice C b)
    (hs : s ≫ simplicialOvercategoryProjection (pointClass b) = pointClass t) :
    SSet.const (overcategoryVertex (edgeOfPointSection s hs)) = s := by
  apply (simplicialOvercategoryHomEquiv (pointClass b) (Δ[0] : SSet.{u})).injective
  apply Subtype.ext
  rw [← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryVertexEquiv_overcategoryVertex]
  change joinPointIso.hom ≫ SSet.yonedaEquiv.symm
    (SSet.yonedaEquiv (joinPointIso.inv ≫ (simplicialOvercategoryHomEquiv (pointClass b) _ s).val)) = _
  rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

/-- Evaluate a map between the original represented families on the
identity of its source. -/
def representedEdge (F : pointRepresentable a ⟶ pointRepresentable b) : Edge a b :=
  edgeOfPointSection (sectionOnIdentity F) (sectionOnIdentity_projection F)

/-- The edge read in the original point-slice classifier is exactly the
value of the represented map on the identity test. -/
theorem representedEdge_value (F : pointRepresentable a ⟶ pointRepresentable b) :
    SSet.const (overcategoryVertex (representedEdge F)) = sectionOnIdentity F :=
  edgeOfPointSection_value _ _

end RepresentedEdge

section Triangle

variable {C : SSet.{u}} {a b c : C _⦋0⦌} {e : Edge a b} {g : Edge b c} {h : Edge a c}

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Reading an edge of the original point slice as its joined simplex
recovers a composition triangle on its two vertices and its projection. -/
theorem compStruct_of_sliceEdge
    (k : Edge (overcategoryVertex h) (overcategoryVertex g))
    (hk : SSet.yonedaEquiv.symm k.edge ≫ simplicialOvercategoryProjection (pointClass c) =
      SSet.yonedaEquiv.symm e.edge) :
    Nonempty (Edge.CompStruct e g h) := by
  let p := pointClass c
  let I := HigherToposTheory.simplicialJoinStdIso.{u} 1 0
  let q := (simplicialOvercategoryHomEquiv p _ (edgeSimplex k)).val
  let v := I.inv ≫ q
  have face (i : Fin 2) {d : C _⦋0⦌} (l : Edge d c)
      (hl : stdSimplex.δ i ≫ edgeSimplex k = pointClass (overcategoryVertex l)) :
      stdSimplex.δ i.castSucc ≫ v = edgeSimplex l := by
    let j := simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    have hj : j ≫ I.hom = joinPointIso.hom ≫ stdSimplex.δ i.castSucc := triangleJoin_face i
    have hj' : stdSimplex.δ i.castSucc ≫ I.inv = joinPointIso.inv ≫ j := by
      apply (Iso.comp_inv_eq I).2
      rw [Category.assoc, hj, Iso.inv_hom_id_assoc]
    have hq : j ≫ q = (simplicialOvercategoryHomEquiv p _ (pointClass (overcategoryVertex l))).val :=
      (simplicialOvercategoryHomEquiv_naturality p (stdSimplex.δ i) (edgeSimplex k)).symm.trans
        (congrArg (fun t ↦ (simplicialOvercategoryHomEquiv p _ t).val) hl)
    have hq' : (simplicialOvercategoryHomEquiv p _ (pointClass (overcategoryVertex l))).val =
        joinPointIso.hom ≫ edgeSimplex l := by
      change (simplicialOvercategoryHomEquiv p _ (SSet.const (overcategoryVertex l))).val = _
      rw [← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val]
      exact simplicialOvercategoryVertexEquiv_overcategoryVertex l
    calc
      _ = (stdSimplex.δ i.castSucc ≫ I.inv) ≫ q := (Category.assoc _ _ _).symm
      _ = joinPointIso.inv ≫ (j ≫ q) :=
        (congrArg (· ≫ q) hj').trans (Category.assoc _ _ _)
      _ = edgeSimplex l := by rw [hq, hq', Iso.inv_hom_id_assoc]
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ v = edgeSimplex e := by
    have hi : stdSimplex.δ (2 : Fin 3) ≫ I.inv = simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] :=
      ((Iso.comp_inv_eq I).2 triangleJoin_inl.symm)
    dsimp only [v]
    rw [← Category.assoc, hi, ← simplicialOvercategoryProjection_homEquiv]
    exact hk
  refine ⟨⟨SSet.yonedaEquiv v, ?_, ?_, ?_⟩⟩
  · change C.δ (2 : Fin 3) (SSet.yonedaEquiv v) = e.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂]
    exact SSet.yonedaEquiv.apply_symm_apply _
  · change C.δ (0 : Fin 3) (SSet.yonedaEquiv v) = g.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.δ ((0 : Fin 2).castSucc) ≫ v) = _
    rw [face 0 g (k.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))]
    exact SSet.yonedaEquiv.apply_symm_apply _
  · change C.δ (1 : Fin 3) (SSet.yonedaEquiv v) = h.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.δ ((1 : Fin 2).castSucc) ≫ v) = _
    rw [face 1 h (k.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))]
    exact SSet.yonedaEquiv.apply_symm_apply _

end Triangle

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- At any vertex probe, the value of a map of the actual represented
families is a composite with the edge read on the identity probe. The
diagram in the original target slice supplies the composition triangle. -/
theorem representedMap_value_triangle {C : SSet.{u}} {a b t : C _⦋0⦌}
    (F : pointRepresentable a ⟶ pointRepresentable b) (l : Edge t a) :
    ∃ m : Edge t b, (SSet.const (overcategoryVertex m) : (Δ[0] : SSet.{u}) ⟶ pointSlice C b) =
      SSet.const (overcategoryVertex l) ≫ F.left ∧ Nonempty (Edge.CompStruct l (representedEdge F) m) := by
  let p := simplicialOvercategoryProjection (pointClass a)
  let q := simplicialOvercategoryProjection (pointClass b)
  have hF : F.left ≫ q = p := F.w
  have hs : (SSet.const (overcategoryVertex l) ≫ F.left) ≫ q = pointClass t := by
    rw [Category.assoc, hF]
    exact pointProjection_edge l
  let m := edgeOfPointSection _ hs
  have hm := edgeOfPointSection_value _ hs
  refine ⟨m, hm, ?_⟩
  let w := triangleEdgeInSlice (Edge.CompStruct.compId l)
  let k := w.map F.left
  have hsrc : F.left.app (op ⦋0⦌) (overcategoryVertex l) = overcategoryVertex m := by
    have e := congrArg SSet.yonedaEquiv hm
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at e
    exact e.symm
  have htgt : F.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id a)) =
      overcategoryVertex (representedEdge F) := by
    have e := representedEdge_value F
    change SSet.const (overcategoryVertex (representedEdge F)) =
      SSet.const (overcategoryVertex (Edge.id a)) ≫ F.left at e
    have e' := congrArg SSet.yonedaEquiv e
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at e'
    exact e'.symm
  let j : Edge (overcategoryVertex m) (overcategoryVertex (representedEdge F)) :=
    ⟨k.edge, k.src_eq.trans hsrc, k.tgt_eq.trans htgt⟩
  apply compStruct_of_sliceEdge j
  change SSet.yonedaEquiv.symm (w.map F.left).edge ≫ q = _
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hF]
  exact (SSet.yonedaEquiv_symm_comp w.edge p).trans (triangleEdgeInSlice_projection (Edge.CompStruct.compId l))


/-- The native boundary before reflection, in the iterated slice of the
given arrow. Its source is the evaluated product and its target is the
actual evaluation of the equator. -/
def nativeBoundaryEdge {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (f : Edge x y) (i : ℕ) (τ : SphereTruncation y (i + 1))
    (P : BoundarySourceProduct f τ) (υ : SphereTruncation (overcategoryVertex f) i) :
    Edge (overcategoryVertex P.evaluation) (overcategoryVertex υ.evaluation) :=
  representedEdge (nativeBoundaryRepresentableMap f i τ P υ)

/-- The edge-classifier restriction to the source of a literal edge. -/
def edgeSourceSlice {C : SSet.{u}} {a b : C _⦋0⦌} (e : Edge a b) :
    simplicialOvercategory (SSet.yonedaEquiv.symm e.edge) ⟶ pointSlice C a :=
  simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2))
    (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero a))

theorem edgeSourceSlice_trivialKanFibrations {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    (e : Edge a b) : trivialKanFibrations (edgeSourceSlice e) := by
  apply HigherToposTheory.Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
  have w : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  rw [w]
  exact HigherToposTheory.Chapter5.ArrowLimits.leftAnodyneExtensions_firstVertex 1

section TriangleBoundary

variable {C : SSet.{u}} {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}

/-- The original point-slice projection sends an edge object to its source. -/
theorem pointProjection_vertex (e : Edge x z) :
    (simplicialOvercategoryProjection (pointClass z)).app (op ⦋0⦌) (overcategoryVertex e) = x := by
  have w := pointProjection_edge e
  rw [SSet.const_comp] at w
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv w

/-- The base map for the boundary lands in the literal slice over the first
vertex of the supplied triangle. -/
def triangleBoundaryProjection (σ : Edge.CompStruct f g h) :
    boundarySlice (triangleEdgeInSlice σ) ⟶ pointSlice C x :=
  (nativeBaseIso (triangleEdgeInSlice σ)).hom ≫ edgeSourceSlice (triangleEdgeInSlice σ) ≫
    pointSliceMap (simplicialOvercategoryProjection (pointClass z)) (overcategoryVertex h) ≫
      eqToHom (congrArg (pointSlice C) (pointProjection_vertex h))

theorem triangleBoundaryProjection_trivialKanFibrations [C.Quasicategory]
    (σ : Edge.CompStruct f g h) : trivialKanFibrations (triangleBoundaryProjection σ) :=
  trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
    (trivialKanFibrations.comp_mem _ _ (edgeSourceSlice_trivialKanFibrations _)
      (trivialKanFibrations.comp_mem _ _
        ((isRightFibration_simplicialOvercategoryProjection (pointClass z)).trivialKanFibrations_pointSliceMap _)
        (trivialKanFibrations.of_isIso _)))

/-- The boundary edge in the original source slice `C/x`, with both
vertices projected from their chosen evaluated cones. -/
def triangleBoundaryEdge [C.Quasicategory] (σ : Edge.CompStruct f g h) (i : ℕ)
    (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i) :
    Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
      ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex υ.evaluation)) :=
  (nativeBoundaryEdge (triangleEdgeInSlice σ) i τ P υ).map (triangleBoundaryProjection σ)

/-- The pointwise 0-truncation units reflect the represented hemisphere
boundary to an edge in the actual discrete source slice. The two triangles
retain the supplied source unit and the target's sphere evaluation unit. -/
theorem exists_triangleBoundaryInDisc [C.Quasicategory] (σ : Edge.CompStruct f g h) (i : ℕ)
    (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    {t : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
    (η : Edge (overcategoryVertex P.evaluation) t)
    (hη : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm η.edge)) :
    let proj := triangleBoundaryProjection σ
    ∃ (ht : IsTruncatedObject 0 (proj.app (op ⦋0⦌) t))
      (hu : IsTruncatedObject 0 (proj.app (op ⦋0⦌) υ.object))
      (δ : Edge (discreteVertex ht) (discreteVertex hu))
      (e : Edge (proj.app (op ⦋0⦌) t) (proj.app (op ⦋0⦌) υ.object)),
      (δ.map (truncatedObjects 0 (pointSlice C x)).ι).edge = e.edge ∧
      ∃ l : Edge (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) (proj.app (op ⦋0⦌) υ.object),
        Nonempty (Edge.CompStruct (triangleBoundaryEdge σ i τ P υ) (υ.unit.map proj) l) ∧
        Nonempty (Edge.CompStruct (η.map proj) e l) := by
  dsimp only
  let proj := triangleBoundaryProjection σ
  have he : categoricalEquivalences proj := categorical_of_trivial
    (triangleBoundaryProjection_trivialKanFibrations σ)
  have hη' := truncationUnit_map he 0 η hη
  have hθ' := truncationUnit_map he 0 υ.unit υ.isLocalization
  obtain ⟨r, l, hl, hr, _⟩ := exists_reflectedUnitSquare (truncatedObjectProperty 0 _)
    (η.map proj) (υ.unit.map proj) hη' hθ' (triangleBoundaryEdge σ i τ P υ)
  have ht : IsTruncatedObject 0 (proj.app (op ⦋0⦌) t) :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge _ (η.map proj)).1 hη').1
  have hu : IsTruncatedObject 0 (proj.app (op ⦋0⦌) υ.object) :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge _ (υ.unit.map proj)).1 hθ').1
  exact ⟨ht, hu, discreteEdge r ht hu, r, discreteEdge_map r ht hu, l, hl, hr⟩

end TriangleBoundary

section SplitBoundary

private theorem overcategoryVertex_id_final {C : SSet.{u}} [C.Quasicategory] (a : C _⦋0⦌) :
    IsFinal (pointSlice C a) (overcategoryVertex (Edge.id a)) := by
  apply (isTruncatedObject_neg_two_iff_isFinal _).1
  apply (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) (Edge.id a)).1
  apply (isTruncatedMorphism_neg_two_iff_isIso _).2
  rw [HomotopyCategory.homMk_id]
  infer_instance

private theorem representedEdge_isIso {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    (F : pointRepresentable a ⟶ pointRepresentable b) (hF : categoricalEquivalences F.left) :
    IsIso (HomotopyCategory.homMk (representedEdge F)) := by
  have w : overcategoryVertex (representedEdge F) =
      F.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id a)) := by
    have h := representedEdge_value F
    rw [sectionOnIdentity, SSet.const_comp] at h
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  apply (isTruncatedMorphism_neg_two_iff_isIso _).1
  apply (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) (representedEdge F)).2
  rw [w]
  let : (pointRepresentable a).left.Quasicategory := quasicategory_simplicialOvercategory _
  let : (pointRepresentable b).left.Quasicategory := quasicategory_simplicialOvercategory _
  apply (isTruncatedObject_iff_of_categoricalEquivalence hF _).2
  exact (isTruncatedObject_neg_two_iff_isFinal _).2 (overcategoryVertex_id_final a)

private theorem triangleBoundaryEdge_isIso {C : SSet.{u}} [C.Quasicategory]
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) (i : ℕ) (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    (hR : categoricalEquivalences (hemisphereRestriction (triangleEdgeInSlice σ) i)) :
    IsIso (HomotopyCategory.homMk (triangleBoundaryEdge σ i τ P υ)) := by
  have hF := nativeBoundaryRepresentableMap_categorical (triangleEdgeInSlice σ) i τ P υ hR
  let e := representedEdge (nativeBoundaryRepresentableMap (triangleEdgeInSlice σ) i τ P υ)
  let : IsIso (HomotopyCategory.homMk e) := representedEdge_isIso _ hF
  change IsIso (HomotopyCategory.homMk
    ((representedEdge (nativeBoundaryRepresentableMap (triangleEdgeInSlice σ) i τ P υ)).map
      (triangleBoundaryProjection σ)))
  rw [← SSet.mapHomotopyCategory_map_homMk]
  exact CategoryTheory.Functor.map_isIso (SSet.mapHomotopyCategory (triangleBoundaryProjection σ))
    (HomotopyCategory.homMk e)

private theorem discreteBoundary_invStruct {C : SSet.{u}} [C.Quasicategory]
    {a b : (truncatedObjects 0 C : SSet.{u}) _⦋0⦌} {δ : Edge a b}
    (h : IsIso (HomotopyCategory.homMk (δ.map (truncatedObjects 0 C).ι))) :
    Nonempty δ.InvStruct := by
  obtain ⟨hFF⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 C)).ordinary
  have h' : IsIso (SSet.mapHomotopyCategory (truncatedObjects 0 C).ι |>.map
      (HomotopyCategory.homMk δ)) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    exact h
  let := h'
  exact (isIso_homMk_iff_nonempty_invStruct _).1
    (hFF.isIso_of_isIso_map (HomotopyCategory.homMk δ))

end SplitBoundary

section PresentableBoundary

universe v w

variable {C : SSet.{max (v + 1) w}} [C.Quasicategory]
  {x y : C _⦋0⦌} {s : Edge y x} {f : Edge x y}

/-- Given the comparison of the evaluated product with the actual inverse
image of the sphere evaluation, the image of the supplied sphere unit
gives the source localization edge of the native boundary. -/
theorem exists_boundarySourceUnit_of_comparison
    {C : SSet.{max (v + 1) w}} [C.Quasicategory] (hC : IsIndPresentableQuasicategory.{v,w} C)
    {x y : C _⦋0⦌} (f : Edge x y) {n : ℕ} (τ : SphereTruncation y n)
    (P : BoundarySourceProduct f τ)
    {F : pointSlice C y ⟶ boundarySlice f} {G : boundarySlice f ⟶ pointSlice C y}
    (hF : IsLeftExact F) (hAdj : IsQuasicategoryLeftAdjoint F G)
    (b : Edge (overcategoryVertex P.evaluation) (F.app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))
    (hb : IsIso (HomotopyCategory.homMk b)) :
    ∃ η : Edge (overcategoryVertex P.evaluation) (F.app (op ⦋0⦌) τ.object),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm η.edge) ∧
      Nonempty (Edge.CompStruct b (τ.unit.map F) η) := by
  let ηF := τ.unit.map F
  have hCy := isPresentable_pointSlice hC y
  have hCf := isPresentable_pointSlice hCy (overcategoryVertex f)
  have hηF := map_zeroTruncationUnit hCy hCf hF hAdj τ.unit τ.isLocalization
  obtain ⟨η, h⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk b ≫ HomotopyCategory.homMk ηF)
  obtain ⟨σ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h.symm
  exact ⟨η, isLocalizationMorphism_of_equivalence_comp _ σ hb hηF, ⟨σ⟩⟩


private theorem splitHemisphereRestriction_trivial (hC : IsIndPresentableQuasicategory.{v,w} C)
    (σ : Edge.CompStruct s f (Edge.id y)) (i : ℕ) :
    trivialKanFibrations (hemisphereRestriction (triangleEdgeInSlice σ) i) := by
  let D := pointSlice C y
  let a : D _⦋0⦌ := overcategoryVertex (Edge.id y)
  have hD := (isPresentableQuasicategory_iff_isIndPresentableQuasicategory _).2
    (isPresentable_pointSlice hC y)
  let : FunctorToTypes.Small.{v} (Equator.{max (v + 1) w} i) := by
    intro d
    change Small.{v} {q : (Δ[i + 1] : SSet.{max (v + 1) w}).obj d //
      q ∈ (∂Δ[i + 1]).obj d}
    infer_instance
  let : FunctorToTypes.Small.{v} (Lower.{max (v + 1) w} i) := by
    intro d
    let : Mono (lowerSphere.{max (v + 1) w} i) := lowerSphere_mono i
    have hinj := (CategoryTheory.mono_iff_injective ((lowerSphere.{max (v + 1) w} i).app d)).1
      ((NatTrans.mono_iff_mono_app (lowerSphere.{max (v + 1) w} i)).1 inferInstance d)
    let : Small.{v} ((Equator.{max (v + 1) w} (i + 1)).obj d) := by
      change Small.{v} {q : (Δ[i + 2] : SSet.{max (v + 1) w}).obj d //
        q ∈ (∂Δ[i + 2]).obj d}
      infer_instance
    exact small_of_injective hinj
  obtain ⟨qE, hE, he⟩ := hD.exists_limitDiagram (K := Equator i) (SSet.const a)
  obtain ⟨qL, hL, hl⟩ := hD.exists_limitDiagram (K := Lower i) (SSet.const a)
  exact hemisphereRestriction_trivial_of_final (triangleEdgeInSlice σ) i
    (overcategoryVertex_id_final y) qE qL hE hL he hl

/-- For a supplied split triangle, the same reflected hemisphere boundary
has an inverse in the original discrete slice, witnessed by composition
triangles with both identity edges. -/
theorem exists_splitTriangleBoundaryInverse (hC : IsIndPresentableQuasicategory.{v,w} C)
    (σ : Edge.CompStruct s f (Edge.id y)) (i : ℕ)
    (τ : SphereTruncation (overcategoryVertex f) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    {t : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
    (η : Edge (overcategoryVertex P.evaluation) t)
    (hη : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm η.edge)) :
    let proj := triangleBoundaryProjection σ
    ∃ (ht : IsTruncatedObject 0 (proj.app (op ⦋0⦌) t))
      (hu : IsTruncatedObject 0 (proj.app (op ⦋0⦌) υ.object))
      (δ : Edge (discreteVertex ht) (discreteVertex hu))
      (e : Edge (proj.app (op ⦋0⦌) t) (proj.app (op ⦋0⦌) υ.object)),
      (δ.map (truncatedObjects 0 (pointSlice C y)).ι).edge = e.edge ∧
      Nonempty δ.InvStruct ∧
      ∃ l : Edge (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) (proj.app (op ⦋0⦌) υ.object),
        Nonempty (Edge.CompStruct (triangleBoundaryEdge σ i τ P υ) (υ.unit.map proj) l) ∧
        Nonempty (Edge.CompStruct (η.map proj) e l) := by
  dsimp only
  let proj := triangleBoundaryProjection σ
  obtain ⟨ht, hu, δ, e, he, l, h₁, h₂⟩ := exists_triangleBoundaryInDisc σ i τ P υ η hη
  refine ⟨ht, hu, δ, e, he, ?_, l, h₁, h₂⟩
  have hEq := categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ)
  have hIso := triangleBoundaryEdge_isIso σ i τ P υ
    (categorical_of_trivial (splitHemisphereRestriction_trivial hC σ i))
  have hIso' := isIso_reflectedUnitSquare (truncatedObjectProperty 0 _) (η.map proj) (υ.unit.map proj)
    (triangleBoundaryEdge σ i τ P υ) e (truncationUnit_map hEq 0 η hη)
    (truncationUnit_map hEq 0 υ.unit υ.isLocalization) hIso
    ((HomotopyCategory.homMk_comp_homMk h₂.some).trans
      (HomotopyCategory.homMk_comp_homMk h₁.some).symm)
  apply discreteBoundary_invStruct
  have hey : δ.map (truncatedObjects 0 (pointSlice C y)).ι = e := Edge.ext he
  rwa [hey]

end PresentableBoundary

end

end HigherToposTheory.RelativeHomotopyBoundary
