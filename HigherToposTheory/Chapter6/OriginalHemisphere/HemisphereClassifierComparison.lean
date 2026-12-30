module

public import HigherToposTheory.Chapter6.OriginalHemisphere.OriginalHemisphereNaturality
import all HigherToposTheory.Chapter6.OriginalHemisphere.OriginalHemisphereNaturality
public import HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
public import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary

/-!
The native and fat hemisphere classifiers use the same shape maps and the
same overcategory of the given edge.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

public abbrev fatRestrict {A B C : SSet.{u}} {p : B ⟶ C} {q : A ⟶ C}
    (j : A ⟶ B) (h : j ≫ p = q) : fatOvercategory p ⟶ fatOvercategory q :=
  fatOvercategoryChange p j (𝟙 C) (by simpa only [Category.comp_id] using h)

private theorem fatRestrict_probe {A B C T : SSet.{u}} {p : B ⟶ C} {q : A ⟶ C}
    (j : A ⟶ B) (h : j ≫ p = q) (t : T ⟶ fatOvercategory p) :
    (fatOvercategoryHomEquiv q T (t ≫ fatRestrict j h)).val =
      fatJoin.map (𝟙 T) j ≫ (fatOvercategoryHomEquiv p T t).val := by
  rw [fatRestrict, fatOvercategoryHomEquiv_change, Category.comp_id]

private theorem fatRestrict_comp {A B K C : SSet.{u}}
    {p : K ⟶ C} {q : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (j : B ⟶ K) (hi : i ≫ q = r) (hj : j ≫ p = q) :
    fatRestrict j hj ≫ fatRestrict i hi =
      fatRestrict (i ≫ j) (by rw [Category.assoc, hj, hi]) := by
  let T := fatOvercategory p
  apply (fatOvercategoryHomEquiv r T).injective
  apply Subtype.ext
  rw [fatRestrict_probe, ← Category.id_comp (fatRestrict j hj), fatRestrict_probe,
    ← Category.id_comp (fatRestrict (i ≫ j) _), fatRestrict_probe]
  rw [← Category.assoc, ← fatJoin.map_comp, Category.id_comp]

private theorem fatRestrict_congr {A K C : SSet.{u}} {p : K ⟶ C} {q : A ⟶ C}
    {i j : A ⟶ K} (w : i = j) (hi : i ≫ p = q) (hj : j ≫ p = q) :
    fatRestrict i hi = fatRestrict j hj := by
  subst j
  rfl

@[reassoc]
private theorem fatComparison_restrict {A B C : SSet.{u}} {p : B ⟶ C} {q : A ⟶ C}
    (j : A ⟶ B) (h : j ≫ p = q) :
    simplicialOvercategoryRestrict j h ≫ fatOvercategoryComparison q =
      fatOvercategoryComparison p ≫ fatRestrict j h := by
  let T := simplicialOvercategory p
  apply (fatOvercategoryHomEquiv q T).injective
  apply Subtype.ext
  rw [fatOvercategoryHomEquiv_comparison, fatRestrict_probe,
    ← Category.id_comp (simplicialOvercategoryRestrict j h),
    simplicialOvercategoryHomEquiv_restrict, ← Category.id_comp (fatOvercategoryComparison p),
    fatOvercategoryHomEquiv_comparison, ← Category.assoc, ← Category.assoc,
    fatJoinComparison_naturality]

variable {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y)

public abbrev fatCylinderTop (K : SSet.{u}) :=
  fatRestrict (p := cylinderDiagram e K) SSet.ι₁ (cylinderDiagram_top e K)

private abbrev fatCylinderRestrict {A K : SSet.{u}} (j : A ⟶ K) :=
  fatRestrict (j ▷ (Δ[1] : SSet.{u})) (cylinderDiagram_map e j)

private theorem fatCylinder_top_restrict {A K : SSet.{u}} (j : A ⟶ K) :
    fatCylinderRestrict e j ≫ fatCylinderTop e A =
      fatCylinderTop e K ≫ fatRestrict j (SSet.comp_const j y) := by
  simp only [fatCylinderTop, fatCylinderRestrict, fatRestrict_comp]
  exact fatRestrict_congr (SSet.ι₁_comp j) _ _

public abbrev sphereLow (i : ℕ) := fatRestrict (lowerSphere i) (SSet.comp_const (lowerSphere i) y)
private abbrev sphereUp (i : ℕ) := fatRestrict (upperSphere i) (SSet.comp_const (upperSphere i) y)
public abbrev equatorUp (i : ℕ) := fatRestrict (equatorUpper i) (SSet.comp_const (equatorUpper i) y)
private abbrev equatorLow (i : ℕ) := fatRestrict (equatorLower i) (SSet.comp_const (equatorLower i) y)

/-- The fat source retains the whole sphere and the lower lift over the
prescribed arrow. -/
public abbrev fatHemisphereSource (i : ℕ) :=
  pullback (sphereLow (y := y) i) (fatCylinderTop e (Lower i))

/-- The fat target retains the upper family and the same lift on the
equator. -/
public abbrev fatHemisphereTarget (i : ℕ) :=
  pullback (equatorUp (y := y) i) (fatCylinderTop e (Equator i))

/-- The literal restriction of the two legs of the fat pullback. -/
def fatHemisphereRestriction (i : ℕ) : fatHemisphereSource e i ⟶ fatHemisphereTarget e i :=
  pullback.lift (pullback.fst _ _ ≫ sphereUp (y := y) i)
    (pullback.snd _ _ ≫ fatCylinderRestrict e (equatorLower i)) (by
      simp only [Category.assoc, fatCylinder_top_restrict, ← pullback.condition_assoc]
      change pullback.fst _ _ ≫ sphereUp (y := y) i ≫ equatorUp (y := y) i =
        pullback.fst _ _ ≫ sphereLow (y := y) i ≫ equatorLow (y := y) i
      dsimp only [sphereUp, equatorUp, sphereLow, equatorLow]
      rw [fatRestrict_comp, fatRestrict_comp]
      rw [fatRestrict_congr (isPushout_hemispheres i).w])

private def thinToFatHemisphereSource (i : ℕ) : hemisphereSource e i ⟶ fatHemisphereSource e i :=
  pullback.lift
    (pullback.fst _ _ ≫ fatOvercategoryComparison (SSet.const y : Sphere i ⟶ C))
    (pullback.snd _ _ ≫ fatOvercategoryComparison (cylinderDiagram e (Lower i))) (by
      simp only [Category.assoc, sphereLow, fatCylinderTop, ← fatComparison_restrict,
        pullback.condition_assoc]
      rfl)

private def thinToFatHemisphereTarget (i : ℕ) : hemisphereTarget e i ⟶ fatHemisphereTarget e i :=
  pullback.lift
    (pullback.fst _ _ ≫ fatOvercategoryComparison (SSet.const y : Upper i ⟶ C))
    (pullback.snd _ _ ≫ fatOvercategoryComparison (cylinderDiagram e (Equator i))) (by
      simp only [Category.assoc, equatorUp, fatCylinderTop, ← fatComparison_restrict,
        pullback.condition_assoc]
      rfl)

/-- Reading the thin joins as fat joins intertwines the two restrictions
on the entire classifiers. -/
theorem hemisphereRestriction_thinToFat (i : ℕ) :
    hemisphereRestriction e i ≫ thinToFatHemisphereTarget e i =
      thinToFatHemisphereSource e i ≫ fatHemisphereRestriction e i := by
  apply pullback.hom_ext
  · simp only [hemisphereRestriction, fatHemisphereRestriction, thinToFatHemisphereSource,
      thinToFatHemisphereTarget, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      sphereUp, fatComparison_restrict]
  · simp only [hemisphereRestriction, fatHemisphereRestriction, thinToFatHemisphereSource,
      thinToFatHemisphereTarget, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      cylinderRestrict, fatCylinderRestrict, fatComparison_restrict]

private abbrev edgeParameter : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _)

private def fatCylinderEvaluation {K : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ K) :
    fatOvercategory (cylinderDiagram e K) ⟶
      fatOvercategory (SSet.yonedaEquiv.symm e.edge) :=
  fatCylinderRestrict e b ≫ fatRestrict edgeParameter (by
    rw [cylinderDiagram, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp])

private theorem fatCylinderRestrict_evaluation {A K : SSet.{u}}
    (j : A ⟶ K) (b : (Δ[0] : SSet.{u}) ⟶ A) :
    fatCylinderRestrict e j ≫ fatCylinderEvaluation e b = fatCylinderEvaluation e (b ≫ j) := by
  unfold fatCylinderEvaluation
  rw [← Category.assoc, fatRestrict_comp,
    fatRestrict_congr (comp_whiskerRight b j _).symm]

/-- Evaluation of the fat source at the very same vertex in the
equator, before restricting the lower lift. -/
public def fatHemisphereSourceEvaluation (i : ℕ) :
    fatHemisphereSource e i ⟶ fatOvercategory (SSet.yonedaEquiv.symm e.edge) :=
  pullback.snd _ _ ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i)

/-- Evaluation of the fat target at the actual last vertex. -/
public def fatHemisphereTargetEvaluation (i : ℕ) :
    fatHemisphereTarget e i ⟶ fatOvercategory (SSet.yonedaEquiv.symm e.edge) :=
  pullback.snd _ _ ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i))

theorem fatHemisphereRestriction_evaluation (i : ℕ) :
    fatHemisphereRestriction e i ≫ fatHemisphereTargetEvaluation e i =
      fatHemisphereSourceEvaluation e i := by
  rw [fatHemisphereTargetEvaluation, ← Category.assoc, fatHemisphereRestriction,
    pullback.lift_snd, Category.assoc, fatCylinderRestrict_evaluation, fatHemisphereSourceEvaluation]

private theorem cylinderEvaluation_thinToFat {K : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ K) :
    cylinderEvaluation e b ≫ fatOvercategoryComparison (SSet.yonedaEquiv.symm e.edge) =
      fatOvercategoryComparison (cylinderDiagram e K) ≫ fatCylinderEvaluation e b := by
  simp only [cylinderEvaluation, fatCylinderEvaluation, cylinderRestrict,
    fatCylinderRestrict, Category.assoc, fatComparison_restrict]
  rw [fatComparison_restrict_assoc]

/-- The source comparison is over the actual edge classifier, including
the whole extension of the arrow at the prescribed last vertex. -/
theorem hemisphereSource_thinToFat_evaluation (i : ℕ) :
    thinToFatHemisphereSource e i ≫ fatHemisphereSourceEvaluation e i =
      hemisphereSourceEvaluation e i ≫ fatOvercategoryComparison (SSet.yonedaEquiv.symm e.edge) := by
  simp only [thinToFatHemisphereSource, fatHemisphereSourceEvaluation, hemisphereSourceEvaluation,
    Category.assoc, pullback.lift_snd_assoc, ← cylinderEvaluation_thinToFat]

/-- The target comparison is over the very same arrow classifier. -/
theorem hemisphereTarget_thinToFat_evaluation (i : ℕ) :
    thinToFatHemisphereTarget e i ≫ fatHemisphereTargetEvaluation e i =
      hemisphereTargetEvaluation e i ≫ fatOvercategoryComparison (SSet.yonedaEquiv.symm e.edge) := by
  simp only [thinToFatHemisphereTarget, fatHemisphereTargetEvaluation, hemisphereTargetEvaluation,
    Category.assoc, pullback.lift_snd_assoc, ← cylinderEvaluation_thinToFat]

private def isTerminal_fatOvercategory {K Z : SSet.{u}} (p : K ⟶ Z)
    (hZ : IsTerminal Z) : IsTerminal (fatOvercategory p) := by
  refine IsTerminal.ofUniqueHom
    (fun T ↦ (fatOvercategoryHomEquiv p T).symm
      ⟨hZ.from (fatJoin T K), hZ.hom_ext _ _⟩) ?_
  intro T m
  apply (fatOvercategoryHomEquiv p T).injective
  apply Subtype.ext
  exact hZ.hom_ext _ _

private theorem fatRestrict_rightFibrations [C.Quasicategory] {A K : SSet.{u}}
    {p : K ⟶ C} {q : A ⟶ C} (j : A ⟶ K) [Mono j] (h : j ≫ p = q) :
    rightFibrations (fatRestrict j h) := by
  subst q
  let Z : SSet.{u} := ⊤_ SSet.{u}
  let t : C ⟶ Z := terminal.from C
  have ht : categoricalFibrations t :=
    (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance
  let v := fatOvercategoryChange (r := j ≫ p ≫ t) (p ≫ t) j (𝟙 Z) (by simp)
  have hZ : IsTerminal Z := terminalIsTerminal
  let v' := (isTerminal_fatOvercategory (p ≫ t) hZ).uniqueUpToIso
    (isTerminal_fatOvercategory (j ≫ p ≫ t) hZ)
  have hv : v = v'.hom := (isTerminal_fatOvercategory (j ≫ p ≫ t) hZ).hom_ext _ _
  let : IsIso v := hv.symm ▸ inferInstanceAs (IsIso v'.hom)
  let π : relativeFatOvercategory j p t ⟶ fatOvercategory (j ≫ p) := pullback.fst _ v
  let : IsIso π := (IsPullback.of_hasPullback _ v).isIso_fst_of_isIso
  have hπ : fatOvercategoryRelativeComparison j p t ≫ π = fatRestrict j rfl :=
    fatOvercategoryRelativeComparison_fst j p t
  rw [← hπ]
  exact rightFibrations.comp_mem _ π
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryRelativeComparison j p t ht))
    (rightFibrations.of_isIso _)

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

private theorem thinToFatClassifier_categorical [C.Quasicategory]
    {A K L : SSet.{u}} {p : K ⟶ C} {q : L ⟶ C} {r : A ⟶ C}
    (j : A ⟶ K) (k : A ⟶ L) (hj : j ≫ p = r) (hk : k ≫ q = r) [Mono k]
    (m : pullback (simplicialOvercategoryRestrict j hj) (simplicialOvercategoryRestrict k hk) ⟶
      pullback (fatRestrict j hj) (fatRestrict k hk))
    (h₁ : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ fatOvercategoryComparison p)
    (h₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ fatOvercategoryComparison q) :
    categoricalEquivalences m :=
  categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryRestrict k hk))
    (quasicategoryIsofibrations_of_isRightFibration
      ((isRightFibration_iff_rightFibrations _).2 (fatRestrict_rightFibrations k hk)))
    (fatComparison_restrict j hj) (fatComparison_restrict k hk)
    (categoricalEquivalences_fatOvercategoryComparison p)
    (categoricalEquivalences_fatOvercategoryComparison r)
    (categoricalEquivalences_fatOvercategoryComparison q) h₁ h₂

theorem thinToFatHemisphereSource_categorical [C.Quasicategory] (i : ℕ) :
    categoricalEquivalences (thinToFatHemisphereSource e i) := by
  let : Mono (SSet.ι₁ : Lower.{u} i ⟶ _ ⊗ (Δ[1] : SSet.{u})) :=
    mono_of_mono_fac (SSet.ι₁_fst (Lower i))
  apply thinToFatClassifier_categorical
    (lowerSphere i) (SSet.ι₁ : Lower.{u} i ⟶ _) (SSet.comp_const _ y) (cylinderDiagram_top e _)
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

theorem thinToFatHemisphereTarget_categorical [C.Quasicategory] (i : ℕ) :
    categoricalEquivalences (thinToFatHemisphereTarget e i) := by
  let : Mono (SSet.ι₁ : Equator.{u} i ⟶ _ ⊗ (Δ[1] : SSet.{u})) :=
    mono_of_mono_fac (SSet.ι₁_fst (Equator i))
  apply thinToFatClassifier_categorical
    (equatorUpper i) (SSet.ι₁ : Equator.{u} i ⟶ _) (SSet.comp_const _ y) (cylinderDiagram_top e _)
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

public abbrev fatBoundaryBase := fatOvercategory (SSet.yonedaEquiv.symm e.edge)

public def fatBoundaryBaseMap : boundarySlice e ⟶ fatBoundaryBase e :=
  (nativeBaseIso e).hom ≫ fatOvercategoryComparison (SSet.yonedaEquiv.symm e.edge)

/-- Return the fat classifier to the literal iterated slice of the arrow. -/
public abbrev fatHemisphereSourceInSlice (i : ℕ) : Over (boundarySlice e) :=
  (Over.pullback (fatBoundaryBaseMap e)).obj (Over.mk (fatHemisphereSourceEvaluation e i))

public abbrev fatHemisphereTargetInSlice (i : ℕ) : Over (boundarySlice e) :=
  (Over.pullback (fatBoundaryBaseMap e)).obj (Over.mk (fatHemisphereTargetEvaluation e i))

def fatHemisphereRestrictionInSlice (i : ℕ) :
    fatHemisphereSourceInSlice e i ⟶ fatHemisphereTargetInSlice e i :=
  (Over.pullback (fatBoundaryBaseMap e)).map
    (Over.homMk (fatHemisphereRestriction e i) (fatHemisphereRestriction_evaluation e i))

private def nativeHemisphereRestriction (i : ℕ) : sourceOver e i ⟶ targetOver e i :=
  Over.homMk (hemisphereRestriction e i) (by
    change _ ≫ (hemisphereTargetEvaluation e i ≫ (nativeBaseIso e).inv) =
      hemisphereSourceEvaluation e i ≫ (nativeBaseIso e).inv
    rw [← Category.assoc, hemisphereRestriction_evaluation])

private def liftToClassifierPullback {X Y : SSet.{u}} (b : X ⟶ Y)
    (A : Over X) (V : Over Y) (k : A.left ⟶ V.left) (hk : k ≫ V.hom = A.hom ≫ b) :
    A ⟶ (Over.pullback b).obj V :=
  Over.homMk (pullback.lift k A.hom hk) (pullback.lift_snd _ _ _)

private theorem liftToClassifierPullback_naturality {X Y : SSet.{u}} (b : X ⟶ Y)
    {A A' : Over X} {V V' : Over Y} (m : A ⟶ A') (n : V ⟶ V')
    (k : A.left ⟶ V.left) (k' : A'.left ⟶ V'.left)
    (hk : k ≫ V.hom = A.hom ≫ b) (hk' : k' ≫ V'.hom = A'.hom ≫ b)
    (w : m.left ≫ k' = k ≫ n.left) :
    m ≫ liftToClassifierPullback b A' V' k' hk' =
      liftToClassifierPullback b A V k hk ≫ (Over.pullback b).map n := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (m.left ≫ pullback.lift k' A'.hom hk') ≫ pullback.fst V'.hom b =
      (pullback.lift k A.hom hk ≫ ((Over.pullback b).map n).left) ≫ pullback.fst V'.hom b
    simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    exact w
  · exact (Over.w (m ≫ liftToClassifierPullback b A' V' k' hk')).trans
      (Over.w (liftToClassifierPullback b A V k hk ≫ (Over.pullback b).map n)).symm

def thinToFatSourceInSlice (i : ℕ) : sourceOver e i ⟶ fatHemisphereSourceInSlice e i :=
  liftToClassifierPullback (fatBoundaryBaseMap e) _ _ (thinToFatHemisphereSource e i) (by
    change thinToFatHemisphereSource e i ≫ fatHemisphereSourceEvaluation e i =
      (hemisphereSourceEvaluation e i ≫ (nativeBaseIso e).inv) ≫ fatBoundaryBaseMap e
    rw [hemisphereSource_thinToFat_evaluation, fatBoundaryBaseMap, Category.assoc,
      Iso.inv_hom_id_assoc])

public def thinToFatTargetInSlice (i : ℕ) : targetOver e i ⟶ fatHemisphereTargetInSlice e i :=
  liftToClassifierPullback (fatBoundaryBaseMap e) _ _ (thinToFatHemisphereTarget e i) (by
    change thinToFatHemisphereTarget e i ≫ fatHemisphereTargetEvaluation e i =
      (hemisphereTargetEvaluation e i ≫ (nativeBaseIso e).inv) ≫ fatBoundaryBaseMap e
    rw [hemisphereTarget_thinToFat_evaluation, fatBoundaryBaseMap, Category.assoc,
      Iso.inv_hom_id_assoc])

/-- The classifier square commutes in the ordinary overcategory of the
original iterated slice. Its bottom uses the same last-vertex evaluation. -/
theorem hemisphereRestriction_thinToFatInSlice (i : ℕ) :
    nativeHemisphereRestriction e i ≫ thinToFatTargetInSlice e i =
      thinToFatSourceInSlice e i ≫ fatHemisphereRestrictionInSlice e i := by
  unfold thinToFatSourceInSlice thinToFatTargetInSlice fatHemisphereRestrictionInSlice
  apply liftToClassifierPullback_naturality
  exact hemisphereRestriction_thinToFat e i

end

end HigherToposTheory.RelativeHomotopyBoundary
