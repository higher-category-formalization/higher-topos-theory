module

public import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
public import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
public import HigherToposTheory.Chapter5.CompactDiagramObjects
public import HigherToposTheory.Chapter5.FilteredSections
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative

/-!
# Comma diagrams for accessibility of functor quasicategories

This is the comma-to-sections comparison used in HTT Proposition 5.4.4.3
(April 2017, printed p. 434). The parameter is an arbitrary simplicial set.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoints leftCylinderEndpoint
  curry_arrowEndpoint sectionSpace sectionSpaceHomEquiv functionSpaceDiagramPoint
  uncurry_functionSpaceDiagramPoint IsKappaSmall)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.FunctorAccessibility

noncomputable section

variable {D C K L T : SSet.{u}}

/-- The family of arrows from an object of `D` to the value of `F` at the
parameter. The pullback imposes both endpoints of the actual arrows of `C`. -/
abbrev arrowFamily (i : D ⟶ C) (F : K ⟶ C) : SSet.{u} :=
  pullback (arrowEndpoints C) (lift (fst D K ≫ i) (snd D K ≫ F))

/-- The actual arrow in `C` belonging to a point of the family. -/
abbrev arrow (i : D ⟶ C) (F : K ⟶ C) : arrowFamily i F ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  pullback.fst _ _

/-- The actual source object in the chosen generator subcategory. -/
def source (i : D ⟶ C) (F : K ⟶ C) : arrowFamily i F ⟶ D :=
  pullback.snd _ _ ≫ fst D K

/-- The base projection for the family of restricted slices. -/
def projection (i : D ⟶ C) (F : K ⟶ C) : arrowFamily i F ⟶ K :=
  pullback.snd _ _ ≫ snd D K

@[reassoc]
theorem arrow_source (i : D ⟶ C) (F : K ⟶ C) :
    arrow i F ≫ arrowEndpoint C 0 = source i F ≫ i := by
  have h := pullback.condition_assoc (f := arrowEndpoints C)
    (g := lift (fst D K ≫ i) (snd D K ≫ F)) (fst C C)
  rw [show arrowEndpoints C ≫ fst C C = arrowEndpoint C 0 from
    CartesianMonoidalCategory.lift_fst _ _, CartesianMonoidalCategory.lift_fst] at h
  simpa only [source, Category.assoc] using h

@[reassoc]
theorem arrow_target (i : D ⟶ C) (F : K ⟶ C) :
    arrow i F ≫ arrowEndpoint C 1 = projection i F ≫ F := by
  have h := pullback.condition_assoc (f := arrowEndpoints C)
    (g := lift (fst D K ≫ i) (snd D K ≫ F)) (snd C C)
  rw [show arrowEndpoints C ≫ snd C C = arrowEndpoint C 1 from
    CartesianMonoidalCategory.lift_snd _ _, CartesianMonoidalCategory.lift_snd] at h
  simpa only [projection, Category.assoc] using h

private def familyLift (i : D ⟶ C) (F : K ⟶ C)
    (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (d : T ⟶ D) (k : T ⟶ K)
    (h₀ : a ≫ arrowEndpoint C 0 = d ≫ i) (h₁ : a ≫ arrowEndpoint C 1 = k ≫ F) :
    T ⟶ arrowFamily i F :=
  pullback.lift a (lift d k) (by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_fst_assoc] using h₀
    · simpa only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_snd_assoc] using h₁)

@[reassoc (attr := simp)]
private theorem familyLift_arrow (i : D ⟶ C) (F : K ⟶ C)
    (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (d : T ⟶ D) (k : T ⟶ K) (h₀) (h₁) :
    familyLift i F a d k h₀ h₁ ≫ arrow i F = a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem familyLift_source (i : D ⟶ C) (F : K ⟶ C)
    (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (d : T ⟶ D) (k : T ⟶ K) (h₀) (h₁) :
    familyLift i F a d k h₀ h₁ ≫ source i F = d := by
  simp [familyLift, source]

@[reassoc (attr := simp)]
private theorem familyLift_projection (i : D ⟶ C) (F : K ⟶ C)
    (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (d : T ⟶ D) (k : T ⟶ K) (h₀) (h₁) :
    familyLift i F a d k h₀ h₁ ≫ projection i F = k := by
  simp [familyLift, projection]

private theorem family_hom_ext (i : D ⟶ C) (F : K ⟶ C) {f g : T ⟶ arrowFamily i F}
    (ha : f ≫ arrow i F = g ≫ arrow i F) (hd : f ≫ source i F = g ≫ source i F)
    (hk : f ≫ projection i F = g ≫ projection i F) : f = g := by
  apply pullback.hom_ext ha
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [source, Category.assoc] using hd
  · simpa only [projection, Category.assoc] using hk

/-- Restrict the family along the actual base map. -/
def restrict (i : D ⟶ C) (F : K ⟶ C) (g : L ⟶ K) :
    arrowFamily i (g ≫ F) ⟶ arrowFamily i F :=
  familyLift i F (arrow i (g ≫ F)) (source i (g ≫ F)) (projection i (g ≫ F) ≫ g)
    (arrow_source i _) (by rw [Category.assoc, arrow_target])

@[reassoc (attr := simp)]
theorem restrict_arrow (i : D ⟶ C) (F : K ⟶ C) (g : L ⟶ K) :
    restrict i F g ≫ arrow i F = arrow i (g ≫ F) := by simp [restrict]

@[reassoc (attr := simp)]
theorem restrict_source (i : D ⟶ C) (F : K ⟶ C) (g : L ⟶ K) :
    restrict i F g ≫ source i F = source i (g ≫ F) := by simp [restrict]

@[reassoc (attr := simp)]
theorem restrict_projection (i : D ⟶ C) (F : K ⟶ C) (g : L ⟶ K) :
    restrict i F g ≫ projection i F = projection i (g ≫ F) ≫ g := by simp [restrict]

/-- Restriction is a pullback with the displayed original projection and base map. -/
theorem isPullback_restrict (i : D ⟶ C) (F : K ⟶ C) (g : L ⟶ K) :
    IsPullback (restrict i F g) (projection i (g ≫ F)) (projection i F) g := by
  let fill (s : PullbackCone (projection i F) g) : s.pt ⟶ arrowFamily i (g ≫ F) :=
    familyLift i (g ≫ F) (s.fst ≫ arrow i F) (s.fst ≫ source i F) s.snd
      (by simp only [Category.assoc, arrow_source]) (by
        simp only [Category.assoc, arrow_target]
        rw [← Category.assoc, s.condition, Category.assoc])
  refine IsPullback.of_isLimit' ⟨restrict_projection i F g⟩
    (PullbackCone.IsLimit.mk _ fill ?_ ?_ ?_)
  · intro s
    apply family_hom_ext i F
    · simp [fill]
    · simp [fill]
    · simp [fill, s.condition]
  · intro s
    simp [fill]
  · intro s f hf hg
    apply family_hom_ext i (g ≫ F)
    · simpa [fill] using congrArg (· ≫ arrow i F) hf
    · simpa [fill] using congrArg (· ≫ source i F) hf
    · simpa [fill] using hg

/-- The strict fiber of the family over a vertex is the arrow comma with
that literal vertex value as target. -/
def fiberIso (i : D ⟶ C) (F : K ⟶ C) (x : K _⦋0⦌) :
    arrowFamily i ((SSet.const x : Δ[0] ⟶ K) ≫ F) ≅
      pullback (projection i F) (SSet.const x : Δ[0] ⟶ K) :=
  (isPullback_restrict i F (SSet.const x)).isoPullback

@[reassoc (attr := simp)]
theorem fiberIso_hom_fst (i : D ⟶ C) (F : K ⟶ C) (x : K _⦋0⦌) :
    (fiberIso i F x).hom ≫ pullback.fst _ _ = restrict i F (SSet.const x) :=
  (isPullback_restrict i F (SSet.const x)).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem fiberIso_hom_snd (i : D ⟶ C) (F : K ⟶ C) (x : K _⦋0⦌) :
    (fiberIso i F x).hom ≫ pullback.snd _ _ = projection i ((SSet.const x : Δ[0] ⟶ K) ≫ F) :=
  (isPullback_restrict i F (SSet.const x)).isoPullback_hom_snd

private abbrev I : SSet.{u} := Δ[1]

private def swapParameter (K T : SSet.{u}) : I ⊗ (K ⊗ T) ≅ K ⊗ (I ⊗ T) :=
  (α_ I K T).symm ≪≫ ((β_ I K) ⊗ᵢ Iso.refl T) ≪≫ α_ K I T

@[reassoc]
private theorem endpoint_swapParameter (j : Fin 2) (K T : SSet.{u}) :
    leftCylinderEndpoint j (K ⊗ T) ≫ (swapParameter K T).hom = K ◁ leftCylinderEndpoint j T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [swapParameter, leftCylinderEndpoint]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapParameter, leftCylinderEndpoint]

@[reassoc]
private theorem swapParameter_naturality {K' T' : SSet.{u}} (g : K ⟶ K') (t : T ⟶ T') :
    I ◁ (g ⊗ₘ t) ≫ (swapParameter K' T').hom =
      (swapParameter K T).hom ≫ (g ⊗ₘ (I ◁ t)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [swapParameter]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapParameter]

/-- The actual comma in the functor quasicategory in the fixed-target
arrow presentation. Its simplices are natural transformations with the
specified target, and the source factors through the original generator map. -/
abbrev diagramArrowComma (i : D ⟶ C) (F : K ⟶ C) : SSet.{u} :=
  arrowFamily ((ihom K).map i) (functionSpaceDiagramPoint F)

private def commaArrowFamily (i : D ⟶ C) (F : K ⟶ C)
    (a : T ⟶ diagramArrowComma i F) : K ⊗ T ⟶ (ihom I).obj C :=
  curry ((swapParameter K T).hom ≫ uncurry (uncurry (a ≫ arrow _ _)))

private theorem commaArrowFamily_endpoint (i : D ⟶ C) (F : K ⟶ C)
    (a : T ⟶ diagramArrowComma i F) (j : Fin 2) :
    commaArrowFamily i F a ≫ arrowEndpoint C j =
      uncurry (a ≫ arrow _ _ ≫ arrowEndpoint ((ihom K).obj C) j) := by
  rw [commaArrowFamily, curry_arrowEndpoint, endpoint_swapParameter_assoc, ← uncurry_natural_left,
    ← curry_arrowEndpoint, curry_uncurry, Category.assoc]

private def commaFamily (i : D ⟶ C) (F : K ⟶ C) (a : T ⟶ diagramArrowComma i F) :
    K ⊗ T ⟶ arrowFamily i F :=
  familyLift i F (commaArrowFamily i F a) (uncurry (a ≫ source _ _)) (fst K T)
    (by
      rw [commaArrowFamily_endpoint, ← uncurry_natural_right]
      simpa only [Category.assoc] using
        congrArg (fun f ↦ uncurry (a ≫ f))
          (arrow_source ((ihom K).map i) (functionSpaceDiagramPoint F)))
    (by
      rw [commaArrowFamily_endpoint]
      have h : a ≫ projection ((ihom K).map i) (functionSpaceDiagramPoint F) =
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : T ⟶ Δ[0]) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      calc
        _ = uncurry ((a ≫ projection _ _) ≫ functionSpaceDiagramPoint F) := by
          simpa only [Category.assoc] using congrArg (fun f ↦ uncurry (a ≫ f))
            (arrow_target ((ihom K).map i) (functionSpaceDiagramPoint F))
        _ = _ := by rw [h, uncurry_functionSpaceDiagramPoint])

private def commaArrow (i : D ⟶ C) (F : K ⟶ C) (b : K ⊗ T ⟶ arrowFamily i F) :
    T ⟶ (ihom I).obj ((ihom K).obj C) :=
  curry (curry ((swapParameter K T).inv ≫ uncurry (b ≫ arrow _ _)))

private theorem commaArrow_endpoint (i : D ⟶ C) (F : K ⟶ C)
    (b : K ⊗ T ⟶ arrowFamily i F) (j : Fin 2) :
    commaArrow i F b ≫ arrowEndpoint ((ihom K).obj C) j =
      curry (b ≫ arrow i F ≫ arrowEndpoint C j) := by
  rw [commaArrow, curry_arrowEndpoint, ← curry_natural_left]
  have h : K ◁ leftCylinderEndpoint j T ≫ (swapParameter K T).inv =
      leftCylinderEndpoint j (K ⊗ T) := by
    rw [← endpoint_swapParameter, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc (K ◁ leftCylinderEndpoint j T), h, ← curry_arrowEndpoint,
    curry_uncurry, Category.assoc]

private def commaOfFamily (i : D ⟶ C) (F : K ⟶ C) (b : K ⊗ T ⟶ arrowFamily i F)
    (hb : b ≫ projection i F = fst K T) : T ⟶ diagramArrowComma i F :=
  familyLift ((ihom K).map i) (functionSpaceDiagramPoint F)
    (commaArrow i F b) (curry (b ≫ source i F)) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (by
      apply uncurry_injective
      rw [commaArrow_endpoint, uncurry_curry, uncurry_natural_right, uncurry_curry]
      simpa only [Category.assoc] using congrArg (b ≫ ·) (arrow_source i F))
    (by
      apply uncurry_injective
      rw [commaArrow_endpoint, uncurry_curry, uncurry_functionSpaceDiagramPoint]
      calc
        _ = (b ≫ projection i F) ≫ F := by
          simpa only [Category.assoc] using congrArg (b ≫ ·) (arrow_target i F)
        _ = _ := by rw [hb])

private def commaFamilyEquiv (i : D ⟶ C) (F : K ⟶ C) (T : SSet.{u}) :
    (T ⟶ diagramArrowComma i F) ≃
      {b : K ⊗ T ⟶ arrowFamily i F // b ≫ projection i F = fst K T ≫ 𝟙 K} where
  toFun a := ⟨commaFamily i F a, by simp [commaFamily]⟩
  invFun b := commaOfFamily i F b.val (by simpa using b.property)
  left_inv a := by
    apply family_hom_ext ((ihom K).map i) (functionSpaceDiagramPoint F)
    · simp [commaOfFamily, commaArrow, commaFamily, commaArrowFamily]
    · simp [commaOfFamily, commaFamily]
    · apply stdSimplex.isTerminalObj₀.hom_ext
  right_inv b := by
    apply Subtype.ext
    apply family_hom_ext i F
    · simp [commaFamily, commaArrowFamily, commaOfFamily, commaArrow]
    · simp [commaFamily, commaOfFamily]
    · simpa [commaFamily] using b.property.symm

private theorem commaFamily_naturality (i : D ⟶ C) (F : K ⟶ C)
    {U : SSet.{u}} (t : U ⟶ T) (a : T ⟶ diagramArrowComma i F) :
    commaFamily i F (t ≫ a) = (K ◁ t) ≫ commaFamily i F a := by
  apply family_hom_ext i F
  · simp only [commaFamily, familyLift_arrow, Category.assoc, commaArrowFamily]
    apply uncurry_injective
    simp only [uncurry_curry, uncurry_natural_left]
    have h := swapParameter_naturality (𝟙 K) t
    simp only [id_tensorHom] at h
    rw [← Category.assoc, ← h, Category.assoc]
  · simp only [commaFamily, familyLift_source, Category.assoc,
      uncurry_natural_left]
  · simp [commaFamily]

private def commaSectionHomEquiv (i : D ⟶ C) (F : K ⟶ C) (T : SSet.{u}) :
    (T ⟶ diagramArrowComma i F) ≃ (T ⟶ sectionSpace (projection i F) (𝟙 K)) :=
  (commaFamilyEquiv i F T).trans (sectionSpaceHomEquiv (projection i F) (𝟙 K) T).symm

private theorem commaSectionHomEquiv_naturality (i : D ⟶ C) (F : K ⟶ C)
    {U : SSet.{u}} (t : U ⟶ T) (a : T ⟶ diagramArrowComma i F) :
    commaSectionHomEquiv i F U (t ≫ a) = t ≫ commaSectionHomEquiv i F T a := by
  apply (sectionSpaceHomEquiv (projection i F) (𝟙 K) U).injective
  apply Subtype.ext
  have h (W : SSet.{u}) (f : W ⟶ diagramArrowComma i F) :
      (sectionSpaceHomEquiv (projection i F) (𝟙 K) W (commaSectionHomEquiv i F W f)).val =
        commaFamily i F f := by simp [commaSectionHomEquiv, commaFamilyEquiv]
  rw [h, commaFamily_naturality]
  change _ = uncurry ((t ≫ commaSectionHomEquiv i F T a) ≫ pullback.fst _ _)
  rw [Category.assoc, uncurry_natural_left]
  exact congrArg (fun f ↦ (K ◁ t) ≫ f) (h T a).symm

/-- The comma is the strict section space on the original simplicial base. -/
def diagramArrowCommaIsoSections (i : D ⟶ C) (F : K ⟶ C) :
    diagramArrowComma i F ≅ sectionSpace (projection i F) (𝟙 K) where
  hom := commaSectionHomEquiv i F _ (𝟙 _)
  inv := (commaSectionHomEquiv i F _).symm (𝟙 _)
  hom_inv_id := by
    apply (commaSectionHomEquiv i F _).injective
    rw [commaSectionHomEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← commaSectionHomEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]

private theorem diagramArrowCommaIsoSections_family (i : D ⟶ C) (F : K ⟶ C)
    (a : T ⟶ diagramArrowComma i F) :
    (sectionSpaceHomEquiv (projection i F) (𝟙 K) T
      (a ≫ (diagramArrowCommaIsoSections i F).hom)).val = commaFamily i F a := by
  change (sectionSpaceHomEquiv _ _ _ (a ≫ commaSectionHomEquiv i F _ (𝟙 _))).val = _
  rw [← commaSectionHomEquiv_naturality]
  simp only [Category.comp_id, commaSectionHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem evalAtVertex_postcomp (x : K _⦋0⦌) (i : D ⟶ C) :
    (ihom K).map i ≫ evalAtVertex x C = evalAtVertex x D ≫ i := by
  rw [comp_evalAtVertex]
  rw [show uncurry ((ihom K).map i) = uncurry (𝟙 ((ihom K).obj D)) ≫ i by
    rw [← uncurry_natural_right, Category.id_comp]]
  rw [← Category.assoc, ← comp_evalAtVertex, Category.id_comp]

/-- The original diagram point evaluates to the original value of the diagram. -/
theorem functionSpaceDiagramPoint_eval (x : K _⦋0⦌) (F : K ⟶ C) :
    functionSpaceDiagramPoint F ≫ evalAtVertex x C = (SSet.const x : Δ[0] ⟶ K) ≫ F := by
  rw [comp_evalAtVertex]
  have h := uncurry_functionSpaceDiagramPoint F (Δ[0] : SSet.{u})
  rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) =
      𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h
  rw [h, CartesianMonoidalCategory.lift_fst_assoc]

/-- Evaluate the actual transformation and its source diagram at a vertex
of the original parameter. The target is the comma at the evaluated diagram. -/
def diagramArrowCommaEval (i : D ⟶ C) (F : K ⟶ C) (x : K _⦋0⦌) :
    diagramArrowComma i F ⟶ arrowFamily i ((SSet.const x : Δ[0] ⟶ K) ≫ F) :=
  familyLift i _ (arrow _ _ ≫ (ihom (Δ[1] : SSet.{u})).map (evalAtVertex x C))
    (source _ _ ≫ evalAtVertex x D) (projection _ _)
    (by rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
      arrow_source_assoc, evalAtVertex_postcomp, Category.assoc])
    (by rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
      arrow_target_assoc, functionSpaceDiagramPoint_eval])

@[reassoc]
theorem diagramArrowCommaEval_arrow (i : D ⟶ C) (F : K ⟶ C) (x : K _⦋0⦌) :
    diagramArrowCommaEval i F x ≫ arrow i ((SSet.const x : Δ[0] ⟶ K) ≫ F) =
      arrow _ _ ≫ (ihom (Δ[1] : SSet.{u})).map (evalAtVertex x C) := by simp [diagramArrowCommaEval]

@[reassoc]
theorem diagramArrowCommaEval_source (i : D ⟶ C) (F : K ⟶ C) (x : K _⦋0⦌) :
    diagramArrowCommaEval i F x ≫ source i ((SSet.const x : Δ[0] ⟶ K) ≫ F) =
      source _ _ ≫ evalAtVertex x D := by simp [diagramArrowCommaEval]

@[reassoc]
private theorem vertex_swapParameter (x : K _⦋0⦌) (T : SSet.{u}) :
    I ◁ lift (SSet.const x) (𝟙 T) ≫ (swapParameter K T).hom =
      lift (SSet.const x) (𝟙 (I ⊗ T)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [swapParameter]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [swapParameter]

/-- The comma comparison intertwines the original vertex evaluation with
evaluation of the strict section into the original pullback fiber. -/
@[reassoc]
theorem diagramArrowCommaIsoSections_evaluation (i : D ⟶ C) (F : K ⟶ C) (x : K _⦋0⦌) :
    (diagramArrowCommaIsoSections i F).hom ≫ strictFiberSectionEvaluation (projection i F) x =
      diagramArrowCommaEval i F x ≫ (fiberIso i F x).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    have h := diagramArrowCommaIsoSections_family i F (𝟙 (diagramArrowComma i F))
    simp only [Category.id_comp] at h
    rw [comp_strictFiberSectionEvaluation_fst, h, fiberIso_hom_fst]
    apply family_hom_ext i F
    · simp only [Category.assoc, restrict_arrow, diagramArrowCommaEval_arrow]
      simp only [commaFamily, familyLift_arrow, commaArrowFamily]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, vertex_swapParameter_assoc, uncurry_natural_right,
        comp_evalAtVertex, Category.id_comp]
    · simp only [Category.assoc, restrict_source, diagramArrowCommaEval_source, comp_evalAtVertex]
      simp only [commaFamily, familyLift_source]
      rfl
    · simp [Category.assoc, commaFamily, restrict_projection]
  · apply stdSimplex.isTerminalObj₀.hom_ext

/-- The original join-model comma over a point, with its source in `D`. -/
abbrev joinComma (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) : SSet.{u} :=
  pullback (simplicialOvercategoryProjection p) i

/-- The original cone of HTT 5.4.4.3 comes from the universal join extension
on the overcategory leg of the comma. -/
def joinCommaCone (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialRightCone (joinComma i p) ⟶ C :=
  (simplicialOvercategoryHomEquiv p _ (pullback.fst _ _)).val

@[reassoc]
theorem joinCommaCone_base (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialRightConeDiagram.app (joinComma i p) ≫ joinCommaCone i p =
      pullback.snd (simplicialOvercategoryProjection p) i ≫ i := by
  rw [← pullback.condition]
  exact (simplicialOvercategoryProjection_homEquiv p (pullback.fst _ _)).symm

@[reassoc]
theorem joinCommaCone_tip (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialJoinInr (joinComma i p) Δ[0] ≫ joinCommaCone i p = p :=
  (simplicialOvercategoryHomEquiv p _ (pullback.fst _ _)).property

private abbrev fixedTargetSource (p : (Δ[0] : SSet.{u}) ⟶ C) :
    fixedTargetArrowFiber p ⟶ C :=
  pullback.fst (arrowEndpoint C 1) p ≫ arrowEndpoint C 0

private theorem isRightFibration_fixedTargetSource [C.Quasicategory]
    (p : (Δ[0] : SSet.{u}) ⟶ C) : IsRightFibration (fixedTargetSource p) := by
  rw [isRightFibration_iff_rightFibrations]
  let e : Arrow.mk (fatOvercategoryProjection p) ≅ Arrow.mk (fixedTargetSource p) :=
    Arrow.isoMk (fatOvercategoryFixedTargetIso p) (Iso.refl _)
      ((fatOvercategoryFixedTargetIso_hom_source p).trans (Category.comp_id _).symm)
  exact (LeanFormalizations.Quasicategories.rightFibrations.arrow_mk_iso_iff e).1
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection p))

private def toFixedTarget (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    arrowFamily i p ⟶ fixedTargetArrowFiber p :=
  pullback.lift (arrow i p) (projection i p) (arrow_target i p)

@[reassoc (attr := simp)]
private theorem toFixedTarget_arrow (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    toFixedTarget i p ≫ pullback.fst _ _ = arrow i p := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem toFixedTarget_tip (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    toFixedTarget i p ≫ pullback.snd _ _ = projection i p := pullback.lift_snd _ _ _

private theorem isPullback_toFixedTarget (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    IsPullback (toFixedTarget i p) (source i p) (fixedTargetSource p) i := by
  let fill (s : PullbackCone (fixedTargetSource p) i) : s.pt ⟶ arrowFamily i p :=
    familyLift i p (s.fst ≫ pullback.fst _ _) s.snd (s.fst ≫ pullback.snd _ _)
      (by rw [Category.assoc]; exact s.condition)
      (by rw [Category.assoc, pullback.condition, Category.assoc])
  refine IsPullback.of_isLimit' ⟨by simp [fixedTargetSource, arrow_source]⟩
    (PullbackCone.IsLimit.mk _ fill ?_ ?_ ?_)
  · intro s
    apply pullback.hom_ext <;> simp [fill]
  · intro s
    simp [fill]
  · intro s f hf hg
    apply family_hom_ext i p
    · simpa [fill] using congrArg (· ≫ pullback.fst (arrowEndpoint C 1) p) hf
    · simpa [fill] using hg
    · simpa [fill] using congrArg (· ≫ pullback.snd (arrowEndpoint C 1) p) hf

/-- The literal thin overcategory comma maps to the arrow comma through the
canonical fat-join comparison on the overcategory leg. -/
def joinCommaToArrow (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    joinComma i p ⟶ arrowFamily i p :=
  (isPullback_toFixedTarget i p).lift
    (pullback.fst _ _ ≫ overcategoryToFixedTargetArrowFiber p) (pullback.snd _ _)
    (by rw [Category.assoc, overcategoryToFixedTargetArrowFiber_source, pullback.condition])

@[reassoc]
private theorem joinCommaToArrow_toFixedTarget (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    joinCommaToArrow i p ≫ toFixedTarget i p =
      pullback.fst _ _ ≫ overcategoryToFixedTargetArrowFiber p :=
  (isPullback_toFixedTarget i p).lift_fst _ _ _

@[reassoc]
theorem joinCommaToArrow_source (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    joinCommaToArrow i p ≫ source i p = pullback.snd (simplicialOvercategoryProjection p) i :=
  (isPullback_toFixedTarget i p).lift_snd _ _ _

/-- Comparison of actual commas preserves the original restricted source
and is a categorical equivalence for quasicategory inputs. -/
theorem categoricalEquivalences_joinCommaToArrow [C.Quasicategory] [D.Quasicategory]
    (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    categoricalEquivalences (joinCommaToArrow i p) := by
  have hp := quasicategoryIsofibrations_of_isRightFibration
    (isRightFibration_simplicialOvercategoryProjection p)
  have hp' := quasicategoryIsofibrations_of_isRightFibration (isRightFibration_fixedTargetSource p)
  let h := (IsPullback.of_hasPullback (simplicialOvercategoryProjection p) i).flip
  let h' := (isPullback_toFixedTarget i p).flip
  exact categoricalEquivalences_of_pullbackMap h h' hp hp'
    (by simp : i ≫ 𝟙 C = 𝟙 D ≫ i)
    (by rw [Category.comp_id]; exact (overcategoryToFixedTargetArrowFiber_source p).symm)
    (categoricalEquivalences.id_mem D) (categoricalEquivalences.id_mem C)
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber p)
    ((joinCommaToArrow_source i p).trans (Category.comp_id _).symm)
    (joinCommaToArrow_toFixedTarget i p)

private theorem overcategoryPostcomp_projection {C' : SSet.{u}}
    (p : (Δ[0] : SSet.{u}) ⟶ C) (g : C ⟶ C') :
    simplicialOvercategoryPostcomp p g ≫ simplicialOvercategoryProjection (p ≫ g) =
      simplicialOvercategoryProjection p ≫ g := by
  have hp := simplicialOvercategoryHomEquiv_postcomp p g (𝟙 (simplicialOvercategory p))
  simp only [Category.id_comp] at hp
  rw [simplicialOvercategoryProjection_homEquiv, hp, ← Category.assoc]
  have h := simplicialOvercategoryProjection_homEquiv p (𝟙 (simplicialOvercategory p))
  rw [Category.id_comp] at h
  rw [← h]

/-- Change both legs of a literal join comma by a commutative square, with
the target point changed by postcomposition. -/
def joinCommaMap {D' C' : SSet.{u}} (i : D ⟶ C) (i' : D' ⟶ C')
    (p : (Δ[0] : SSet.{u}) ⟶ C) (f : D ⟶ D') (g : C ⟶ C') (h : i ≫ g = f ≫ i') :
    joinComma i p ⟶ joinComma i' (p ≫ g) :=
  pullback.map _ _ _ _ (simplicialOvercategoryPostcomp p g) f g
    (overcategoryPostcomp_projection p g).symm h

/-- Changing a comma by a commutative square pulls back its actual
universal cone to the postcomposition of the original cone. -/
theorem joinCommaMap_cone {D' C' : SSet.{u}} (i : D ⟶ C) (i' : D' ⟶ C')
    (p : (Δ[0] : SSet.{u}) ⟶ C) (f : D ⟶ D') (g : C ⟶ C') (h : i ≫ g = f ≫ i') :
    simplicialRightConeFunctor.map (joinCommaMap i i' p f g h) ≫ joinCommaCone i' (p ≫ g) =
      joinCommaCone i p ≫ g := by
  change simplicialJoinBifunctor.map (joinCommaMap i i' p f g h ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    (simplicialOvercategoryHomEquiv (p ≫ g) _ (pullback.fst
      (simplicialOvercategoryProjection (p ≫ g)) i')).val = _
  rw [← simplicialOvercategoryHomEquiv_naturality]
  rw [joinCommaMap, pullback.lift_fst, simplicialOvercategoryHomEquiv_postcomp]
  rfl

/-- Evaluate the original comma in the original functor category into the
original under-target comma at a vertex. -/
def joinDiagramCommaEval (i : D ⟶ C) (F : K ⟶ C) (x : K _⦋0⦌) :
    joinComma ((ihom K).map i) (functionSpaceDiagramPoint F) ⟶
      joinComma i ((SSet.const x : Δ[0] ⟶ K) ≫ F) :=
  joinCommaMap _ i _ (evalAtVertex x D) (evalAtVertex x C) (evalAtVertex_postcomp x i) ≫
    eqToHom (congrArg (joinComma i) (functionSpaceDiagramPoint_eval x F))

/-- The two original cones agree after reindexing by the literal evaluation
functor, including their cone points. -/
theorem joinDiagramCommaEval_cone (i : D ⟶ C) (F : K ⟶ C) (x : K _⦋0⦌) :
    simplicialRightConeFunctor.map (joinDiagramCommaEval i F x) ≫
        joinCommaCone i ((SSet.const x : Δ[0] ⟶ K) ≫ F) =
      joinCommaCone ((ihom K).map i) (functionSpaceDiagramPoint F) ≫ evalAtVertex x C := by
  have h (p p' : (Δ[0] : SSet.{u}) ⟶ C) (e : p = p') :
      simplicialRightConeFunctor.map (eqToHom (congrArg (joinComma i) e)) ≫ joinCommaCone i p' =
        joinCommaCone i p := by
    subst p'
    simp
  rw [joinDiagramCommaEval, Functor.map_comp, Category.assoc,
    h _ _ (functionSpaceDiagramPoint_eval x F), joinCommaMap_cone]

@[reassoc]
private theorem joinCommaToArrow_arrow (i : D ⟶ C) (p : (Δ[0] : SSet.{u}) ⟶ C) :
    joinCommaToArrow i p ≫ arrow i p =
      pullback.fst _ _ ≫ overcategoryToFixedTargetArrowFiber p ≫ pullback.fst _ _ := by
  simpa only [Category.assoc, toFixedTarget_arrow] using
    joinCommaToArrow_toFixedTarget_assoc i p (pullback.fst (arrowEndpoint C 1) p)

private theorem overcategoryToFixedTargetArrowFiber_on_probe
    (p : (Δ[0] : SSet.{u}) ⟶ C) (a : T ⟶ simplicialOvercategory p) :
    a ≫ overcategoryToFixedTargetArrowFiber p ≫ pullback.fst (arrowEndpoint C 1) p =
      curry ((targetCylinderIso T).inv ≫ fatJoinCylinder T Δ[0] ≫ fatJoinComparison T Δ[0] ≫
        (simplicialOvercategoryHomEquiv p T a).val) := by
  let b := a ≫ fatOvercategoryComparison p
  have h : b ≫ (fatOvercategoryFixedTargetIso p).hom = fixedTargetFatHomEquiv p T b := by
    change b ≫ fixedTargetFatHomEquiv p _ (𝟙 (fatOvercategory p)) = _
    rw [← fixedTargetFatHomEquiv_natural, Category.comp_id]
  calc
    _ = fixedTargetFatHomEquiv p T b ≫ pullback.fst (arrowEndpoint C 1) p := by
      rw [← h]
      simp only [b, overcategoryToFixedTargetArrowFiber, Category.assoc]
    _ = _ := by
      simp only [b, fixedTargetFatHomEquiv, Equiv.trans_apply, targetFiberHomEquiv,
        Equiv.coe_fn_mk, pullback.lift_fst, targetCylinderEquiv,
        fatOvercategoryHomEquiv_comparison]

private theorem joinCommaMap_source {D' C' : SSet.{u}} (i : D ⟶ C) (i' : D' ⟶ C')
    (p : (Δ[0] : SSet.{u}) ⟶ C) (f : D ⟶ D') (g : C ⟶ C') (h : i ≫ g = f ≫ i') :
    joinCommaMap i i' p f g h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ f :=
  pullback.lift_snd _ _ _

private theorem joinCommaMap_arrow {D' C' : SSet.{u}} (i : D ⟶ C) (i' : D' ⟶ C')
    (p : (Δ[0] : SSet.{u}) ⟶ C) (f : D ⟶ D') (g : C ⟶ C') (h : i ≫ g = f ≫ i') :
    joinCommaMap i i' p f g h ≫ joinCommaToArrow i' (p ≫ g) ≫ arrow i' (p ≫ g) =
      joinCommaToArrow i p ≫ arrow i p ≫ (ihom (Δ[1] : SSet.{u})).map g := by
  let a := pullback.fst (simplicialOvercategoryProjection p) i
  have he := overcategoryToFixedTargetArrowFiber_on_probe (p ≫ g)
    (a ≫ simplicialOvercategoryPostcomp p g)
  rw [simplicialOvercategoryHomEquiv_postcomp] at he
  have hf := congrArg (fun m ↦ m ≫ (ihom (Δ[1] : SSet.{u})).map g)
    (overcategoryToFixedTargetArrowFiber_on_probe p a)
  rw [← curry_natural_right] at hf
  have hh : joinCommaMap i i' p f g h ≫ pullback.fst _ _ =
      a ≫ simplicialOvercategoryPostcomp p g := pullback.lift_fst _ _ _
  calc
    _ = (a ≫ simplicialOvercategoryPostcomp p g) ≫ overcategoryToFixedTargetArrowFiber (p ≫ g) ≫
        pullback.fst (arrowEndpoint C' 1) (p ≫ g) := by
      rw [joinCommaToArrow_arrow, ← Category.assoc (joinCommaMap i i' p f g h), hh]
    _ = (a ≫ overcategoryToFixedTargetArrowFiber p ≫ pullback.fst (arrowEndpoint C 1) p) ≫
        (ihom (Δ[1] : SSet.{u})).map g := by
      rw [he, hf]
      simp only [Category.assoc]
    _ = _ := by rw [← joinCommaToArrow_arrow i p, Category.assoc]

/-- Literal evaluation in the thin comma agrees with evaluation of natural
transformations under the canonical comparison at both endpoints. -/
theorem joinDiagramCommaEval_arrowComparison (i : D ⟶ C) (F : K ⟶ C) (x : K _⦋0⦌) :
    joinDiagramCommaEval i F x ≫ joinCommaToArrow i ((SSet.const x : Δ[0] ⟶ K) ≫ F) =
      joinCommaToArrow ((ihom K).map i) (functionSpaceDiagramPoint F) ≫
        diagramArrowCommaEval i F x := by
  have ha (p p' : (Δ[0] : SSet.{u}) ⟶ C) (e : p = p') :
      eqToHom (congrArg (joinComma i) e) ≫ joinCommaToArrow i p' ≫ arrow i p' =
        joinCommaToArrow i p ≫ arrow i p := by subst p'; simp
  have hs (p p' : (Δ[0] : SSet.{u}) ⟶ C) (e : p = p') :
      eqToHom (congrArg (joinComma i) e) ≫ pullback.snd (simplicialOvercategoryProjection p') i =
        pullback.snd (simplicialOvercategoryProjection p) i := by subst p'; simp
  apply family_hom_ext i ((SSet.const x : Δ[0] ⟶ K) ≫ F)
  · simp only [joinDiagramCommaEval, Category.assoc, diagramArrowCommaEval_arrow]
    rw [ha _ _ (functionSpaceDiagramPoint_eval x F)]
    exact joinCommaMap_arrow _ _ _ _ _ _
  · simp only [joinDiagramCommaEval, Category.assoc, diagramArrowCommaEval_source,
      joinCommaToArrow_source, joinCommaToArrow_source_assoc]
    rw [hs _ _ (functionSpaceDiagramPoint_eval x F)]
    exact joinCommaMap_source _ _ _ _ _ _
  · apply stdSimplex.isTerminalObj₀.hom_ext

/-- The original evaluation retains the evaluated generator diagram as its source. -/
@[reassoc]
theorem joinDiagramCommaEval_source (i : D ⟶ C) (F : K ⟶ C) (x : K _⦋0⦌) :
    joinDiagramCommaEval i F x ≫ pullback.snd (simplicialOvercategoryProjection _) i =
      pullback.snd (simplicialOvercategoryProjection (functionSpaceDiagramPoint F)) ((ihom K).map i) ≫
        evalAtVertex x D := by
  have h := congrArg (· ≫ source i ((SSet.const x : Δ[0] ⟶ K) ≫ F))
    (joinDiagramCommaEval_arrowComparison i F x)
  simpa only [Category.assoc, joinCommaToArrow_source, diagramArrowCommaEval_source,
    joinCommaToArrow_source_assoc] using h

/-- A sufficiently large successor satisfies the literal strict power
bound of Lemma 5.4.4.2 as well as smallness of the original diagram shape. -/
theorem exists_sharpCardinalForShape (K : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ < τ ∧ HasSharpCardinalBound κ τ ∧ IsKappaSmall K τ := by
  let μ := max κ (Cardinal.mk K.N)
  have hκμ : κ ≤ μ := le_max_left _ _
  have hnμ : Cardinal.mk K.N ≤ μ := le_max_right _ _
  have hμ : Cardinal.aleph0 ≤ μ := hκ.aleph0_le.trans hκμ
  have hpow : μ < 2 ^ μ := Cardinal.cantor μ
  refine ⟨Order.succ (2 ^ μ), Cardinal.isRegular_succ (hμ.trans hpow.le), ?_, ?_, ?_⟩
  · exact Order.lt_succ_iff.mpr (hκμ.trans hpow.le)
  · intro a ha b hb
    rw [Order.lt_succ_iff] at ha ⊢
    refine (Cardinal.power_le_power_right ha).trans ?_
    rw [← Cardinal.power_mul]
    apply Cardinal.power_le_power_left (by simp)
    exact (mul_le_mul_right (hb.le.trans hκμ) μ).trans_eq (Cardinal.mul_eq_self hμ)
  · exact (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr (Order.lt_succ_iff.mpr (hnμ.trans hpow.le))

/-- The original join comma maps by categorical equivalence to the
literal section space on the given simplicial base. -/
theorem categoricalEquivalences_joinDiagramCommaToSections [C.Quasicategory] [D.Quasicategory]
    (i : D ⟶ C) (F : K ⟶ C) :
    categoricalEquivalences
      (joinCommaToArrow ((ihom K).map i) (functionSpaceDiagramPoint F) ≫
        (diagramArrowCommaIsoSections i F).hom) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_joinCommaToArrow _ _)
    (categoricalEquivalences.of_isIso _)

/-- The generation step of Proposition 5.4.4.3 on the original comma and
original cone, given the hypotheses on the family of slices and the
pointwise density cones. -/
theorem filtered_joinDiagramComma_and_colimit [C.Quasicategory] [D.Quasicategory]
    (i : D ⟶ C) (F : K ⟶ C) {κ τ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hsharp : HasSharpCardinalBound κ τ) (hK : IsKappaSmall K τ)
    (hq : IsCocartesianFibration (projection i F))
    (hfib : ∀ x : K _⦋0⦌, IsKappaFiltered (pullback (projection i F)
      (SSet.const x : Δ[0] ⟶ K)) τ)
    (hcolim : AdmitsSmallFilteredFiberColimits (projection i F) κ τ)
    (htransport : PreservesSmallFilteredFiberColimits (projection i F) κ τ)
    (hdensity : ∀ x : K _⦋0⦌, IsColimitDiagram (joinCommaCone i ((SSet.const x : Δ[0] ⟶ K) ≫ F))) :
    IsKappaFiltered (joinComma ((ihom K).map i) (functionSpaceDiagramPoint F)) τ ∧
      (∀ x : K _⦋0⦌, IsCofinal (joinDiagramCommaEval i F x)) ∧
      IsColimitDiagram (joinCommaCone ((ihom K).map i) (functionSpaceDiagramPoint F)) := by
  obtain ⟨hsec, heval⟩ :=
    filtered_sections_and_cofinal_evaluation hq hκ hτ hκτ hsharp hK hfib hcolim htransport
  let : (sectionSpace (projection i F) (𝟙 K)).Quasicategory := hsec.1
  let : (joinComma ((ihom K).map i) (functionSpaceDiagramPoint F)).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration
        (isRightFibration_simplicialOvercategoryProjection (functionSpaceDiagramPoint F)))).1
  have he := categoricalEquivalences_joinDiagramCommaToSections i F
  have hcofinal (x : K _⦋0⦌) : IsCofinal (joinDiagramCommaEval i F x) := by
    have hcmp : SimplicialMap.IsCategoricalEquivalence
        (joinCommaToArrow i ((SSet.const x : Δ[0] ⟶ K) ≫ F) ≫ (fiberIso i F x).hom) :=
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_joinCommaToArrow _ _)
          (categoricalEquivalences.of_isIso _))
    apply (isCofinal_comp_iff_of_isCategoricalEquivalence _ hcmp).1
    rw [← Category.assoc, joinDiagramCommaEval_arrowComparison, Category.assoc,
      ← diagramArrowCommaIsoSections_evaluation, ← Category.assoc]
    exact (isCofinal_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 he)).comp (heval x)
  refine ⟨(isKappaFiltered_iff_of_categoricalEquivalence he).2 hsec, hcofinal, ?_⟩
  have hpoint (x : K _⦋0⦌) :
      IsColimitDiagram (joinCommaCone ((ihom K).map i) (functionSpaceDiagramPoint F) ≫
        evalAtVertex x C) := by
    exact (congrArg (fun c : simplicialRightCone _ ⟶ C ↦ IsColimitDiagram c)
      (joinDiagramCommaEval_cone i F x)).mp
      (((hcofinal x).isColimitDiagram_reindex_iff _).2 (hdensity x))
  exact (isColimitDiagram_functorSimplicialSet_iff _ (fun x ↦
    ⟨_, (Category.assoc _ _ _).symm, hpoint x⟩)).2 hpoint

/-- The original generator diagrams have compact images in the actual
functor category, by the staged form of Proposition 5.3.4.13. -/
theorem isKappaCompact_generatorDiagram (i : D ⟶ C) {τ : Cardinal.{u}}
    (hC : HasKappaFilteredColimits C τ) (hK : IsKappaSmall K τ)
    (hi : ∀ d : D _⦋0⦌, IsKappaCompact ((SSet.const d : Δ[0] ⟶ D) ≫ i) τ)
    (p : K ⟶ D) : IsKappaCompact (diagramPoint (p ≫ i)) τ := by
  let : C.Quasicategory := hC.quasicategory
  have hC' : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u, u, u} C τ :=
    fun hL f ↦ hC.exists_colimit hL f
  have hC'' := (CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hC.isRegular).2 hC'
  apply (isSmallKappaCompact_iff_isKappaCompact _ τ).1
  apply (isSmallKappaCompact_iff_isKappaCompactObject (hC''.diagramCategory K) _).2
  rw [diagramPoint_eq_functionSpaceDiagramPoint]
  refine isSmallKappaCompact_diagramPoint_of_vertexwise hC'' hK (p ≫ i) fun x ↦ ?_
  have h := (isSmallKappaCompact_iff_isKappaCompactObject hC'' _).1
    ((isSmallKappaCompact_iff_isKappaCompact _ τ).2 (hi (p.app _ x)))
  simpa only [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply,
    NatTrans.comp_app, types_comp_apply] using h

end

end HigherToposTheory.FunctorAccessibility
