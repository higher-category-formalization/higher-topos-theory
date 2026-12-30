module

public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
public import HigherToposTheory.Chapter4.ClassifiedRightFibrationColimits
public import HigherToposTheory.Chapter3.CatInfinity
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter3.CartesianCylinderEndpoint
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
public import HigherToposTheory.Chapter3.SharpMappingRightFibration
import all HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import all LeanFormalizations.Quasicategories.StraighteningInnerAnodyne
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.SectionSpaceGluing
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.ArrowLimits
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreIsoClasses
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter5.SliceAdjunction

/-!
# Arrow-class descent on a fixed colimit cone

The transformation categories in the proof of
[HTT Lemma 6.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=564)
are formed over the given target diagram and its literal restriction.
Fixed-target transformations are modeled as sections of target evaluation
on the arrow simplicial set.

The restriction for the supplied classifier into opposite spaces satisfies
the colimit test exactly when descent holds. The comparison with the
supplied classifier into the opposite of `Cat∞` is stated as
`CartesianClassifierSectionCriterion`, the instance of HTT Proposition
3.3.3.1 needed to conclude the three-way equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint sectionSpace sectionSpaceRestriction)
open scoped Simplicial

universe u v

namespace HigherToposTheory
namespace ArrowClassColimitDescent

open PointwiseKanExtension (strictSectionVertexEquiv strictSectionVertexEquiv_restriction)

noncomputable section

variable {K X B : SSet.{u}}

local notation "baseι" => simplicialJoinInl K Δ[0]

/-- The strict fixed-target transformation category over the given diagram. -/
abbrev transformations (q : B ⟶ X) : SSet.{u} :=
  sectionSpace (arrowEndpoint X 1) q

section FixedTarget

open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
  (curry_arrowEndpoint functionSpaceDiagramPoint leftCylinderEndpoint sectionSpaceHomEquiv
    sectionSpaceHomEquiv_comp_parameter uncurry_functionSpaceDiagramPoint)

private def interchange (B T : SSet.{u}) :
    B ⊗ ((Δ[1] : SSet.{u}) ⊗ T) ≅ Δ[1] ⊗ (B ⊗ T) :=
  (α_ B Δ[1] T).symm ≪≫ ((β_ B Δ[1]) ⊗ᵢ Iso.refl T) ≪≫ α_ Δ[1] B T

private theorem interchange_endpoint (B T : SSet.{u}) (j : Fin 2) :
    B ◁ leftCylinderEndpoint j T ≫ (interchange B T).hom = leftCylinderEndpoint j (B ⊗ T) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [interchange, leftCylinderEndpoint, SSet.comp_const]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [interchange, leftCylinderEndpoint]

private def interchangeCurry (B T X : SSet.{u}) :
    (B ⊗ T ⟶ (ihom (Δ[1] : SSet.{u})).obj X) ≃
      (Δ[1] ⊗ T ⟶ (ihom B).obj X) :=
  ((ihom.adjunction (Δ[1] : SSet.{u})).homEquiv _ _).symm.trans
    (((interchange B T).symm.homCongr (Iso.refl X)).trans ((ihom.adjunction B).homEquiv _ _))

private theorem interchangeCurry_val {T : SSet.{u}}
    (f : B ⊗ T ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    interchangeCurry B T X f = curry ((interchange B T).hom ≫ uncurry f) := by
  simp [interchangeCurry, ← homEquiv_apply_eq, ← homEquiv_symm_apply_eq]

private def sliceFamilyEquiv (q : B ⟶ X) (T : SSet.{u}) :
    {F : B ⊗ T ⟶ (ihom (Δ[1] : SSet.{u})).obj X //
      F ≫ arrowEndpoint X 1 = fst B T ≫ q} ≃
    {G : Δ[1] ⊗ T ⟶ (ihom B).obj X //
      leftCylinderEndpoint 1 T ≫ G = stdSimplex.isTerminalObj₀.from T ≫ functionSpaceDiagramPoint q} :=
  (interchangeCurry B T X).subtypeEquiv fun F ↦ by
    rw [interchangeCurry_val, ← curry_natural_left, ← Category.assoc, interchange_endpoint,
      ← curry_arrowEndpoint, curry_uncurry]
    have hq : curry (fst B T ≫ q) =
        stdSimplex.isTerminalObj₀.from T ≫ functionSpaceDiagramPoint q := by
      apply uncurry_injective
      rw [uncurry_curry]
      have h := stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from T)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      rw [h, uncurry_functionSpaceDiagramPoint]
    rw [← hq]
    exact curry_injective.eq_iff.symm

private def fixedTargetSliceHomEquiv (q : B ⟶ X) (T : SSet.{u}) :
    (T ⟶ transformations q) ≃ (T ⟶ fixedTargetArrowFiber (functionSpaceDiagramPoint q)) :=
  (sectionSpaceHomEquiv (arrowEndpoint X 1) q T).trans
    ((sliceFamilyEquiv q T).trans (targetFiberHomEquiv (functionSpaceDiagramPoint q)))

private theorem interchange_parameter {T U : SSet.{u}} (k : T ⟶ U) :
    (B ◁ ((Δ[1] : SSet.{u}) ◁ k)) ≫ (interchange B U).hom =
      (interchange B T).hom ≫ Δ[1] ◁ (B ◁ k) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [interchange]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [interchange]

private theorem fixedTargetSliceHomEquiv_fst {T : SSet.{u}} (q : B ⟶ X)
    (f : T ⟶ transformations q) :
    fixedTargetSliceHomEquiv q T f ≫ pullback.fst (arrowEndpoint ((ihom B).obj X) 1)
      (functionSpaceDiagramPoint q) =
      curry (curry ((interchange B T).hom ≫ uncurry
        (sectionSpaceHomEquiv (arrowEndpoint X 1) q T f).val)) := by
  simp only [fixedTargetSliceHomEquiv, Equiv.trans_apply, targetFiberHomEquiv,
    Equiv.coe_fn_mk, pullback.lift_fst, sliceFamilyEquiv, Equiv.subtypeEquiv_apply, interchangeCurry_val]

private theorem fixedTargetSliceHomEquiv_parameter {T U : SSet.{u}} (k : T ⟶ U) (q : B ⟶ X)
    (f : U ⟶ transformations q) :
    fixedTargetSliceHomEquiv q T (k ≫ f) = k ≫ fixedTargetSliceHomEquiv q U f := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedTargetSliceHomEquiv_fst, fixedTargetSliceHomEquiv_fst,
      ← curry_natural_left, ← curry_natural_left, sectionSpaceHomEquiv_comp_parameter,
      uncurry_natural_left, ← Category.assoc, ← Category.assoc, ← interchange_parameter]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Fixed-target transformations are the strict arrow-fiber model of the
overcategory of the original diagram in its functor quasicategory. -/
def transformationsOvercategoryIso (q : B ⟶ X) :
    transformations q ≅ fatOvercategory (functionSpaceDiagramPoint q) :=
  Yoneda.fullyFaithful.preimageIso
    (NatIso.ofComponents (fun T ↦ (fixedTargetSliceHomEquiv q T.unop).toIso)
      (fun k ↦ by ext f; exact fixedTargetSliceHomEquiv_parameter k.unop q f)) ≪≫
    (fatOvercategoryFixedTargetIso (functionSpaceDiagramPoint q)).symm

/-- The join model of the overcategory maps by a categorical equivalence
to the fixed-target transformation category. -/
def overcategoryToTransformations (q : B ⟶ X) :
    simplicialOvercategory (functionSpaceDiagramPoint q) ⟶ transformations q :=
  fatOvercategoryComparison _ ≫ (transformationsOvercategoryIso q).inv

theorem categoricalEquivalences_overcategoryToTransformations [X.Quasicategory] (q : B ⟶ X) :
    categoricalEquivalences (overcategoryToTransformations q) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fatOvercategoryComparison _)
    (categoricalEquivalences.of_isIso _)

end FixedTarget

/-- The actual natural transformation represented by a vertex of the fixed-target category. -/
abbrev transformation (q : B ⟶ X) (x : (transformations q) _⦋0⦌) :
    B ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  (strictSectionVertexEquiv (arrowEndpoint X 1) q x).val

/-- The component of the transformation at the specified vertex, as an edge of `X`. -/
@[expose] def component (α : B ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (x : B _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  arrowVertexEquiv X (α.app (op ⦋0⦌) x)

/-- The apex component of a transformation on the original right cone. -/
@[expose] def apexComponent (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  component α (simplicialRightConeVertex K)

@[simp]
theorem component_precomp {A : SSet.{u}} (i : A ⟶ B)
    (α : B ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (x : A _⦋0⦌) :
    component (i ≫ α) x = component α (i.app (op ⦋0⦌) x) :=
  rfl

variable (S : Set ((Δ[1] : SSet.{u}) ⟶ X))

/-- The predicate on transformations defining the Cartesian full subcategory. -/
@[expose] def cartesianObjects (q : B ⟶ X) : ObjectProperty (transformations q).HomotopyCategory :=
  fun x ↦
    let α := transformation q (HomotopyCategory.objEquiv x)
    IsCartesianTransformation α ∧ ∀ v, component α v ∈ S

/-- The full subcategory of Cartesian transformations whose components are in the class.
Over the cone and over its base, this gives the two Cartesian transformation categories
in the proof of HTT Lemma 6.1.3.5. -/
abbrev cartesianTransformations (q : B ⟶ X) : (transformations q).Subcomplex :=
  fullSubcategory _ (cartesianObjects S q)

/-- The predicate defining `C¹` in the printed proof. -/
@[expose] def colimitSourceObjects (q : simplicialRightCone K ⟶ X) :
    ObjectProperty (transformations q).HomotopyCategory :=
  fun x ↦
    let α := transformation q (HomotopyCategory.objEquiv x)
    IsColimitDiagram (α ≫ arrowEndpoint X 0) ∧
      IsCartesianTransformation (baseι ≫ α) ∧ ∀ v, component (baseι ≫ α) v ∈ S

/-- The full subcategory of transformations from colimit cones which are Cartesian
and in the class on the base of the given cone. -/
abbrev colimitSourceTransformations (q : simplicialRightCone K ⟶ X) :
    (transformations q).Subcomplex :=
  fullSubcategory _ (colimitSourceObjects S q)

variable {S}

/-- The vertex test for a Cartesian transformation in the class. -/
theorem mem_cartesianTransformations_vertex (q : B ⟶ X) (x : (transformations q) _⦋0⦌) :
    x ∈ (cartesianTransformations S q).obj (op ⦋0⦌) ↔
      IsCartesianTransformation (transformation q x) ∧
        ∀ v, component (transformation q x) v ∈ S :=
  mem_fullSubcategory_obj_zero _ _

/-- The vertex test for a transformation in `C¹`. -/
theorem mem_colimitSourceTransformations_vertex (q : simplicialRightCone K ⟶ X)
    (x : (transformations q) _⦋0⦌) :
    x ∈ (colimitSourceTransformations S q).obj (op ⦋0⦌) ↔
      IsColimitDiagram (transformation q x ≫ arrowEndpoint X 0) ∧
        IsCartesianTransformation (baseι ≫ transformation q x) ∧
          ∀ v, component (baseι ≫ transformation q x) v ∈ S :=
  mem_fullSubcategory_obj_zero _ _

private theorem cartesian_precomp {A : SSet.{u}} (i : A ⟶ B)
    {α : B ⟶ (ihom (Δ[1] : SSet.{u})).obj X} (hα : IsCartesianTransformation α) :
    IsCartesianTransformation (i ≫ α) :=
  fun e ↦ by rw [← Category.assoc]; exact hα (e ≫ i)

/-- Membership of the components on the original base and apex detects membership on
every vertex of the original cone. -/
theorem all_components_mem_iff (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    (∀ v, component α v ∈ S) ↔
      (∀ v, component (baseι ≫ α) v ∈ S) ∧ apexComponent α ∈ S := by
  refine ⟨fun h ↦ ⟨fun v ↦ h _, h _⟩, fun h v ↦ ?_⟩
  rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u}) v with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact h.1 w
  · have hw : w = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hw]
    exact h.2

variable (S)

/-- The assertion about every transformation of the given colimit cone in clause (3). -/
@[expose] def Descends (q : simplicialRightCone K ⟶ X) : Prop :=
  ∀ α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
    α ≫ arrowEndpoint X 1 = q →
    IsColimitDiagram (α ≫ arrowEndpoint X 0) →
    IsCartesianTransformation (baseι ≫ α) →
    (∀ v, component (baseι ≫ α) v ∈ S) →
    IsCartesianTransformation α ∧ apexComponent α ∈ S

variable {S}

/-- Descent is the inclusion of `C¹` in the Cartesian full subcategory on the cone. -/
theorem descends_iff_subcomplex_le (q : simplicialRightCone K ⟶ X) :
    Descends S q ↔ colimitSourceTransformations S q ≤ cartesianTransformations S q := by
  constructor
  · intro h n x hx
    apply (mem_fullSubcategory_obj (cartesianObjects S q) x).2
    intro v
    let y := (transformations q).map v.op x
    have hy : y ∈ (colimitSourceTransformations S q).obj (op ⦋0⦌) :=
      (colimitSourceTransformations S q).map v.op hx
    obtain ⟨hColimit, hBase, hS⟩ := (mem_colimitSourceTransformations_vertex q y).1 hy
    let F := strictSectionVertexEquiv (arrowEndpoint X 1) q y
    obtain ⟨hCart, hApex⟩ := h F.val F.property hColimit hBase hS
    exact ⟨hCart, (all_components_mem_iff F.val).2 ⟨hS, hApex⟩⟩
  · intro h α hq hColimit hBase hS
    let e := strictSectionVertexEquiv (arrowEndpoint X 1) q
    let x := e.symm ⟨α, hq⟩
    have hx : transformation q x = α :=
      congrArg Subtype.val (e.apply_symm_apply ⟨α, hq⟩)
    have hm : x ∈ (colimitSourceTransformations S q).obj (op ⦋0⦌) := by
      apply (mem_colimitSourceTransformations_vertex q x).2
      have hSource := congrArg (· ≫ arrowEndpoint X 0) hx
      have hRestr := congrArg (baseι ≫ ·) hx
      exact ⟨hSource.symm ▸ hColimit, hRestr.symm ▸ hBase, hRestr.symm ▸ hS⟩
    obtain ⟨hc, ha⟩ := (mem_cartesianTransformations_vertex q x).1 (h _ hm)
    rw [hx] at hc ha
    exact ⟨hc, ha _⟩

/-- Universal colimits give the forward inclusion of the printed proof. -/
theorem cartesianTransformations_le_colimitSource [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (hPullbacks : IsCartesianFibration (arrowEndpoint X 1))
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniversal : HasUniversalColimitsOfShape K X) :
    cartesianTransformations S q ≤ colimitSourceTransformations S q := by
  intro n x hx
  apply (mem_fullSubcategory_obj (colimitSourceObjects S q) x).2
  intro v
  let y := (transformations q).map v.op x
  have hy : y ∈ (cartesianTransformations S q).obj (op ⦋0⦌) :=
    (cartesianTransformations S q).map v.op hx
  obtain ⟨hCart, hS⟩ := (mem_cartesianTransformations_vertex q y).1 hy
  let F := strictSectionVertexEquiv (arrowEndpoint X 1) q y
  exact ⟨(hasUniversalColimitsOfShape_iff_cartesianTransformation hPullbacks hColimits).1
    hUniversal F.val hCart (F.property.symm ▸ hq), cartesian_precomp baseι hCart, fun v ↦ hS _⟩

private def restrictFull {A : SSet.{u}} (i : A ⟶ B) (q : B ⟶ X)
    (P : ObjectProperty (transformations q).HomotopyCategory)
    (Q : ObjectProperty (transformations (i ≫ q)).HomotopyCategory)
    (h : ∀ x : (transformations q) _⦋0⦌, P (HomotopyCategory.mk x) →
      Q (HomotopyCategory.mk ((sectionSpaceRestriction i (arrowEndpoint X 1) q).app _ x))) :
    (fullSubcategory _ P : SSet.{u}) ⟶ (fullSubcategory _ Q : SSet.{u}) := by
  let r := sectionSpaceRestriction i (arrowEndpoint X 1) q
  refine Subcomplex.lift ((fullSubcategory _ P).ι ≫ r) ?_
  apply range_le_fullSubcategory_of_vertices Q
  intro x
  exact h x.val ((mem_fullSubcategory_obj_zero P _).1 x.property)

/-- Restriction between the two original Cartesian transformation categories. -/
def cartesianRestriction {A : SSet.{u}} (i : A ⟶ B) (q : B ⟶ X) :
    (cartesianTransformations S q : SSet.{u}) ⟶ cartesianTransformations S (i ≫ q) :=
  restrictFull i q _ _ fun x hx ↦ by
    change IsCartesianTransformation (transformation q x) ∧
      (∀ v, component (transformation q x) v ∈ S) at hx
    let y := (sectionSpaceRestriction i (arrowEndpoint X 1) q).app (op ⦋0⦌) x
    change IsCartesianTransformation (transformation (i ≫ q) y) ∧
      (∀ v, component (transformation (i ≫ q) y) v ∈ S)
    have he : transformation (i ≫ q) y = i ≫ transformation q x :=
      strictSectionVertexEquiv_restriction (arrowEndpoint X 1) q i x
    rw [he]
    exact ⟨cartesian_precomp i hx.1, fun v ↦ hx.2 _⟩

/-- The Cartesian restriction has the original ambient restriction as its underlying map. -/
@[reassoc]
theorem cartesianRestriction_ι {A : SSet.{u}} (i : A ⟶ B) (q : B ⟶ X) :
    cartesianRestriction (S := S) i q ≫ (cartesianTransformations S (i ≫ q)).ι =
      (cartesianTransformations S q).ι ≫ sectionSpaceRestriction i (arrowEndpoint X 1) q :=
  by unfold cartesianRestriction restrictFull; exact Subcomplex.lift_ι _ _

/-- Restriction from the original `C¹` to the Cartesian transformations on the base. -/
def colimitSourceRestriction (q : simplicialRightCone K ⟶ X) :
    (colimitSourceTransformations S q : SSet.{u}) ⟶ cartesianTransformations S (baseι ≫ q) :=
  restrictFull baseι q _ _ fun x hx ↦ by
    change IsColimitDiagram (transformation q x ≫ arrowEndpoint X 0) ∧
      IsCartesianTransformation (baseι ≫ transformation q x) ∧
      (∀ v, component (baseι ≫ transformation q x) v ∈ S) at hx
    let y := (sectionSpaceRestriction baseι (arrowEndpoint X 1) q).app (op ⦋0⦌) x
    change IsCartesianTransformation (transformation (baseι ≫ q) y) ∧
      (∀ v, component (transformation (baseι ≫ q) y) v ∈ S)
    have he : transformation (baseι ≫ q) y = baseι ≫ transformation q x :=
      strictSectionVertexEquiv_restriction (arrowEndpoint X 1) q baseι x
    rw [he]
    exact hx.2

/-- Restriction from `C¹` lies over the same original ambient map. -/
@[reassoc]
theorem colimitSourceRestriction_ι (q : simplicialRightCone K ⟶ X) :
    colimitSourceRestriction (S := S) q ≫ (cartesianTransformations S (baseι ≫ q)).ι =
      (colimitSourceTransformations S q).ι ≫ sectionSpaceRestriction baseι (arrowEndpoint X 1) q :=
  by unfold colimitSourceRestriction restrictFull; exact Subcomplex.lift_ι _ _

open Chapter5.ArrowLimits in
open LeanFormalizations.Quasicategories (leftCylinderEndpoint curry_arrowEndpoint) in
/-- Specified endpoint cones on an arrow diagram extend jointly when the
target cone is limiting. The resulting arrow cone has the two given endpoint
evaluations. -/
private theorem exists_limitArrowCone_of_endpoints {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (c0 c1 : sJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hc0_eq : sJoinInr (Δ[0] : SSet.{u}) K ≫ c0 = p ≫ arrowEndpoint C 0)
    (hc1_eq : sJoinInr (Δ[0] : SSet.{u}) K ≫ c1 = p ≫ arrowEndpoint C 1)
    (hc1_lim : IsLimitDiagram (c1 : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)) :
    ∃ q' : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      sJoinInr (Δ[0] : SSet.{u}) K ≫ q' = p ∧
        q' ≫ arrowEndpoint C 0 = c0 ∧ q' ≫ arrowEndpoint C 1 = c1 := by
  let d : coneCylBase K ⟶ C :=
    pushout.desc (MonoidalClosed.uncurry p) c1 (by
      rw [← curry_arrowEndpoint, MonoidalClosed.curry_uncurry, hc1_eq])
  have hd_inr : pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ d = c1 :=
    pushout.inr_desc _ _ _
  have hd_inl : pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ d =
      MonoidalClosed.uncurry p :=
    pushout.inl_desc _ _ _
  have hd_zero : (leftCylinderEndpoint 0 K ≫ pushout.inl (leftCylinderEndpoint 1 K)
      (sJoinInr (Δ[0] : SSet.{u}) K)) ≫ d = p ≫ arrowEndpoint C 0 := by
    rw [Category.assoc, hd_inl, ← curry_arrowEndpoint, MonoidalClosed.curry_uncurry]
  have hπ := trivialKanFibrations_coneCylBase_restrict_zero d (isLimitDiagram_of_eq hd_inr.symm hc1_lim)
  let π : simplicialOvercategory d ⟶ simplicialOvercategory (p ≫ arrowEndpoint C 0) :=
    simplicialOvercategoryRestrict (p := d) (r := p ≫ arrowEndpoint C 0)
      (leftCylinderEndpoint 0 K ≫ pushout.inl (leftCylinderEndpoint 1 K)
        (sJoinInr (Δ[0] : SSet.{u}) K)) hd_zero
  have hπ_triv : trivialKanFibrations π :=
    trivialKanFibrations_simplicialOvercategoryRestrict_of_eq _ hd_zero hπ
  let v0 : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (p ≫ arrowEndpoint C 0) :=
    (sOverEquiv (p ≫ arrowEndpoint C 0) (Δ[0] : SSet.{u})).symm ⟨c0, hc0_eq⟩
  have hsq : CommSq (initial.to (simplicialOvercategory d)) (initial.to (Δ[0] : SSet.{u})) π v0 :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have hLift : HasLiftingProperty (initial.to (Δ[0] : SSet.{u})) π := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hπ_triv
    exact hπ_triv _ inferInstance
  obtain ⟨⟨l⟩⟩ := hLift.sq_hasLift hsq
  let H' := sOverEquiv d (Δ[0] : SSet.{u}) l.l
  let q' : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    MonoidalClosed.curry ((intervalProdConeIso K).inv ≫ H'.val)
  have hq'_inr : sJoinInr (Δ[0] : SSet.{u}) K ≫ q' = p := by
    rw [← MonoidalClosed.curry_uncurry (sJoinInr (Δ[0] : SSet.{u}) K ≫ q'),
      ← MonoidalClosed.curry_uncurry p]
    congr 1
    dsimp only [q']
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    have h2 := congrArg (pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inl_desc] at h2
    rw [← h2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, H'.property, hd_inl]
  have hq'_0 : q' ≫ arrowEndpoint C 0 = c0 := by
    dsimp only [q']
    rw [curry_arrowEndpoint, ← intervalProdConeIso_hom_leftEndpoint_zero, Category.assoc,
      Iso.hom_inv_id_assoc]
    have hf := congrArg (fun f ↦ (sOverEquiv (p ≫ arrowEndpoint C 0) (Δ[0] : SSet.{u}) f).val)
      l.fac_right
    rwa [sOverEquiv_restrict, Equiv.apply_symm_apply] at hf
  have hq'_1 : q' ≫ arrowEndpoint C 1 = c1 := by
    dsimp only [q']
    rw [curry_arrowEndpoint]
    have h2 := congrArg (pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inr_desc] at h2
    rw [← h2, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, H'.property, hd_inr]
  exact ⟨q', hq'_inr, hq'_0, hq'_1⟩

set_option backward.isDefEq.respectTransparency false

private abbrev Arrows (X : SSet.{u}) := (ihom (Δ[1] : SSet.{u})).obj X

private def oppositeArrowCone (α : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Arrows X) :
    simplicialJoin (Δ[0] : SSet.{u}) K.op ⟶ Arrows X.op :=
  oppositeCoconeDiagram α ≫ (arrowOpIso X).hom

private theorem oppositeArrowCone_endpoint (α : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Arrows X) (j : Fin 2) :
    oppositeArrowCone α ≫ arrowEndpoint X.op j.rev =
      oppositeCoconeDiagram (α ≫ arrowEndpoint X j) := by
  rw [oppositeArrowCone, Category.assoc, SliceAdjunction.arrowOp_end,
    oppositeCoconeDiagram_postcomp]

private theorem isColimitDiagram_arrow_of_endpoints [X.Quasicategory]
    (α : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Arrows X)
    (h₀ : IsColimitDiagram (α ≫ arrowEndpoint X 0))
    (h₁ : IsColimitDiagram (α ≫ arrowEndpoint X 1)) : IsColimitDiagram α := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  apply (isColimitDiagram_iff_isLimitDiagram_opposite α).2
  let e := arrowOpIso X
  have hColim : IsLimitDiagram (oppositeArrowCone α) := by
    apply Chapter5.ArrowLimits.isLimitDiagram_arrow_of_eval
    · rw [← show (1 : Fin 2).rev = 0 by decide, oppositeArrowCone_endpoint]
      exact (isColimitDiagram_iff_isLimitDiagram_opposite _).1 h₁
    · rw [← show (0 : Fin 2).rev = 1 by decide, oppositeArrowCone_endpoint]
      exact (isColimitDiagram_iff_isLimitDiagram_opposite _).1 h₀
  exact (isLimitDiagram_iff_postcomp_iso _ e).2 hColim

private theorem isRelativeColimitDiagram_arrowTarget_of_endpoints [X.Quasicategory]
    (α : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Arrows X)
    (h₀ : IsColimitDiagram (α ≫ arrowEndpoint X 0))
    (h₁ : IsColimitDiagram (α ≫ arrowEndpoint X 1)) :
    IsRelativeColimitDiagram (arrowEndpoint X 1) α := by
  let p := arrowEndpoint X 1
  let t := stdSimplex.isTerminalObj₀.from X
  let : InnerFibration p := arrowTarget_innerFibration
  let : InnerFibration t := (quasicategory_iff_of_isTerminal t stdSimplex.isTerminalObj₀).1 inferInstance
  apply (isRelativeColimitDiagram_iff_comp p t
    ((isRelativeColimitDiagram_stdSimplexZero_iff _).2 h₁)).2
  have ht : p ≫ t = stdSimplex.isTerminalObj₀.from (Arrows X) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [ht, isRelativeColimitDiagram_stdSimplexZero_iff]
  exact isColimitDiagram_arrow_of_endpoints α h₀ h₁

private theorem exists_arrowCone_of_endpoints [X.Quasicategory]
    (α : K ⟶ Arrows X) (c₀ c₁ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
    (h₀ : baseι ≫ c₀ = α ≫ arrowEndpoint X 0)
    (h₁ : baseι ≫ c₁ = α ≫ arrowEndpoint X 1)
    (hColimit : IsColimitDiagram c₀) :
    ∃ β : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Arrows X,
      baseι ≫ β = α ∧ β ≫ arrowEndpoint X 0 = c₀ ∧ β ≫ arrowEndpoint X 1 = c₁ := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let eCone := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋0⦌
  let i := eCone.inv
  let o := SSet.opFunctor.{u}
  let : o.Faithful := SSet.opEquivalence.fullyFaithfulFunctor.faithful
  let e := arrowOpIso X
  let a := o.map α ≫ e.hom
  let b := LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) K.op
  have hBase : b ≫ i = o.map baseι := by
    apply (cancel_mono eCone.hom).1
    rw [Category.assoc, eCone.inv_hom_id, Category.comp_id]
    exact (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed K ⦋0⦌).symm
  have hEnd (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (j : Fin 2)
      (h : baseι ≫ c = α ≫ arrowEndpoint X j) :
      b ≫ oppositeCoconeDiagram c = a ≫ arrowEndpoint X.op j.rev := by
    change b ≫ (i ≫ o.map c) = (o.map α ≫ (arrowOpIso X).hom) ≫ _
    rw [← Category.assoc, hBase, ← o.map_comp, h, o.map_comp, Category.assoc,
      SliceAdjunction.arrowOp_end]
  obtain ⟨β', hβ', hβ₀, hβ₁⟩ :=
    exists_limitArrowCone_of_endpoints a
      (oppositeCoconeDiagram c₁) (oppositeCoconeDiagram c₀)
      (hEnd c₁ 1 h₁) (hEnd c₀ 0 h₀) ((isColimitDiagram_iff_isLimitDiagram_opposite _).1 hColimit)
  change b ≫ β' = a at hβ'
  let β := SSet.opEquivalence.fullyFaithfulFunctor.preimage (eCone.hom ≫ β' ≫ e.inv)
  have hβ : o.map β = eCone.hom ≫ β' ≫ e.inv := SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
  have hw : i ≫ o.map β ≫ e.hom = β' := by rw [hβ]; simp [i]
  refine ⟨β, o.map_injective ?_, o.map_injective ?_, o.map_injective ?_⟩
  · rw [o.map_comp, ← hBase, Category.assoc, hβ]
    rw [← Category.assoc i, eCone.inv_hom_id, Category.id_comp, ← Category.assoc, hβ']
    simp [a]
  · apply (cancel_epi i).1
    rw [o.map_comp, ← SliceAdjunction.arrowOp_end (M := X) 0]
    change i ≫ o.map β ≫ e.hom ≫ arrowEndpoint X.op 1 = oppositeCoconeDiagram c₀
    exact (congrArg (· ≫ arrowEndpoint X.op 1) hw).trans hβ₁
  · apply (cancel_epi i).1
    rw [o.map_comp, ← SliceAdjunction.arrowOp_end (M := X) 1]
    change i ≫ o.map β ≫ e.hom ≫ arrowEndpoint X.op 0 = oppositeCoconeDiagram c₁
    exact (congrArg (· ≫ arrowEndpoint X.op 0) hw).trans hβ₀

private theorem exists_arrowCone_with_colimitSource [X.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (α : K ⟶ Arrows X) (hα : α ≫ arrowEndpoint X 1 = baseι ≫ q) :
    ∃ β : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Arrows X,
      baseι ≫ β = α ∧ β ≫ arrowEndpoint X 1 = q ∧
        IsColimitDiagram (β ≫ arrowEndpoint X 0) := by
  let d := α ≫ arrowEndpoint X 0
  obtain ⟨z, hz⟩ := hColimits d
  let c := simplicialUndercategoryVertexEquiv d z
  have hc : IsColimitDiagram c.val := (isInfinityColimit_iff_isColimitDiagram d z).1 hz
  obtain ⟨β, hr, hs, ht⟩ := exists_arrowCone_of_endpoints α c.val q c.property hα.symm hc
  exact ⟨β, hr, ht, hs.symm ▸ hc⟩

private theorem colimitSourceRestriction_surjective [X.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c) :
    Function.Surjective ((colimitSourceRestriction (S := S) q).app (op ⦋0⦌)) := by
  intro y
  let p := arrowEndpoint X 1
  let a := strictSectionVertexEquiv p (baseι ≫ q) y.val
  obtain ⟨β, hβ, hβ₁, hc⟩ := exists_arrowCone_with_colimitSource q hColimits a.val a.property
  let e := strictSectionVertexEquiv p q
  let x := e.symm ⟨β, hβ₁⟩
  have hx : transformation q x = β := congrArg Subtype.val (e.apply_symm_apply ⟨β, hβ₁⟩)
  have hRestr := strictSectionVertexEquiv_restriction p q baseι x
  rw [show (strictSectionVertexEquiv p q x).val = β from hx, hβ] at hRestr
  have hxy : (sectionSpaceRestriction baseι p q).app (op ⦋0⦌) x = y.val :=
    (strictSectionVertexEquiv p (baseι ≫ q)).injective (Subtype.ext hRestr)
  obtain ⟨hCart, hClass⟩ := (mem_cartesianTransformations_vertex (baseι ≫ q) y.val).1 y.property
  have hm : x ∈ (colimitSourceTransformations S q).obj (op ⦋0⦌) := by
    apply (mem_colimitSourceTransformations_vertex q x).2
    have hSource := congrArg (· ≫ arrowEndpoint X 0) hx
    have hBase := (congrArg (baseι ≫ ·) hx).trans hβ
    exact ⟨hSource.symm ▸ hc, hBase.symm ▸ hCart, hBase.symm ▸ hClass⟩
  let x' : (colimitSourceTransformations S q : SSet.{u}) _⦋0⦌ := ⟨x, hm⟩
  refine ⟨x', Subtype.ext ?_⟩
  exact (ConcreteCategory.congr_hom
    (congr_app (colimitSourceRestriction_ι (S := S) q) (op ⦋0⦌)) x').trans hxy

private theorem hasLift_coneRestriction [K.Quasicategory] [X.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (hq : IsColimitDiagram q)
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c) (n : ℕ)
    {F : (∂Δ[n + 1] : SSet.{u}) ⟶ transformations q}
    {G : (Δ[n + 1] : SSet.{u}) ⟶ transformations (baseι ≫ q)}
    (sq : CommSq F (boundary (n + 1)).ι (sectionSpaceRestriction baseι (arrowEndpoint X 1) q) G)
    (hF : ∀ v, IsColimitDiagram (transformation q (F.app (op ⦋0⦌) v) ≫ arrowEndpoint X 0)) :
    sq.HasLift := by
  let p := arrowEndpoint X 1
  let P := PointwiseKanExtension.rightConeBaseObjects K
  let j := (fullSubcategory (simplicialJoin K (Δ[0] : SSet.{u})) P).ι
  let e := PointwiseKanExtension.rightConeBaseIso K
  let t := sectionSpaceRestrictTo p (g := baseι ≫ q) (g' := j ≫ q) e.inv
    (PointwiseKanExtension.rightConeBaseIso_inv_diagram_assoc K q)
  let t' := sectionSpaceRestrictTo p (g := j ≫ q) (g' := baseι ≫ q) e.hom
    (PointwiseKanExtension.rightConeBaseIso_hom_ι_assoc K q)
  have ht : t ≫ t' = 𝟙 _ := by
    dsimp only [t, t']
    rw [sectionSpaceRestrictTo_comp]
    have hid := Category.id_comp (baseι ≫ q)
    exact (sectionSpaceRestrictTo_congr p e.hom_inv_id _ hid).trans
      (sectionSpaceRestrictTo_id p (baseι ≫ q) hid)
  have hr : sectionSpaceRestriction baseι p q ≫ t = sectionSpaceRestriction j p q := by
    dsimp only [t]
    rw [← sectionSpaceRestrictTo_rfl p q baseι, sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr p (PointwiseKanExtension.rightConeBaseIso_inv_diagram K)
      _ _).trans (sectionSpaceRestrictTo_rfl p q j)
  let sq' : CommSq F (boundary (n + 1)).ι (sectionSpaceRestriction j p q) (G ≫ t) :=
    ⟨by rw [← hr, ← Category.assoc, sq.w, Category.assoc]⟩
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (simplicialJoin K (Δ[0] : SSet.{u})).Quasicategory := quasicategory_simplicialJoin K Δ[0]
  let : InnerFibration p := hp.innerFibration
  have hKan (β : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ Arrows X)
      (hβ : β ≫ p = q) (hc : IsColimitDiagram (β ≫ arrowEndpoint X 0)) :
      PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension P (j ≫ β) p q β := by
    have h := (PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_rightCone_iff
      p (baseι ≫ β) q β rfl hβ).2
      (isRelativeColimitDiagram_arrowTarget_of_endpoints β hc (hβ.symm ▸ hq))
    have he : e.inv ≫ baseι ≫ β = j ≫ β :=
      PointwiseKanExtension.rightConeBaseIso_inv_diagram_assoc K β
    rw [← he]
    exact h
  have hExt : PointwiseKanExtension.HasPointwiseExtensions P p q := by
    intro α hα
    obtain ⟨β, hβ, hβq, hc⟩ := exists_arrowCone_with_colimitSource q hColimits
      (e.hom ≫ α) (by rw [Category.assoc, hα, ← Category.assoc,
        PointwiseKanExtension.rightConeBaseIso_hom_ι])
    refine ⟨β, ?_⟩
    have h := hKan β hβq hc
    have he : j ≫ β = α := by
      have hj : e.inv ≫ baseι = j := PointwiseKanExtension.rightConeBaseIso_inv_diagram K
      rw [← hj, Category.assoc, hβ, e.inv_hom_id_assoc]
    rwa [he] at h
  let U := PointwiseKanExtension.pointwiseExtensions P p q
  let V := PointwiseKanExtension.commaColimitDiagrams P p q
  let rKan := PointwiseKanExtension.pointwiseRestriction P p q
  have hRange : Subcomplex.range F ≤ U := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    let x := F.app (op ⦋0⦌) v
    let α := strictSectionVertexEquiv p q x
    exact (mem_fullSubcategory_obj_zero _ x).1
      ((PointwiseKanExtension.mem_pointwiseExtensions_vertex P p q x).2 (hKan α.val α.property (hF v)))
  let F₁ := Subcomplex.lift F hRange
  let eV := PointwiseKanExtension.commaColimitDiagramsIso P p q hExt
  let G₁ := G ≫ t ≫ eV.inv
  have hF₁ : F₁ ≫ U.ι = F := Subcomplex.lift_ι _ _
  have hG₁ : G₁ ≫ V.ι = G ≫ t := by
    have hv : eV.hom = V.ι := rfl
    rw [← hv]
    change (G ≫ t ≫ eV.inv) ≫ eV.hom = _
    simp only [Category.assoc, eV.inv_hom_id]
    exact congrArg (G ≫ ·) (Category.comp_id t)
  let test : CommSq F₁ (boundary (n + 1)).ι rKan G₁ := by
    constructor
    apply (cancel_mono V.ι).1
    rw [Category.assoc, PointwiseKanExtension.pointwiseRestriction_ι, ← Category.assoc, hF₁,
      Category.assoc, hG₁]
    exact sq'.w
  have htriv := PointwiseKanExtension.trivialKanFibrations_pointwiseRestriction P p q
    hp.categoricalFibrations
  have hLift := (trivialKanFibrations_iff _).1 htriv (n + 1)
  obtain ⟨l⟩ := (hLift.sq_hasLift test).exists_lift
  have hl : (l.l ≫ U.ι) ≫ sectionSpaceRestriction j p q = G ≫ t := by
    rw [Category.assoc, ← PointwiseKanExtension.pointwiseRestriction_ι, ← Category.assoc,
      l.fac_right, hG₁]
  let l₀ := l.l ≫ U.ι
  refine CommSq.HasLift.mk' ⟨l₀, ?_, ?_⟩
  · change (boundary (n + 1)).ι ≫ l.l ≫ U.ι = F
    rw [← Category.assoc, l.fac_left, hF₁]
  · calc
      l₀ ≫ sectionSpaceRestriction baseι p q =
          (l₀ ≫ sectionSpaceRestriction j p q) ≫ t' := by
        have hrt : sectionSpaceRestriction j p q ≫ t' = sectionSpaceRestriction baseι p q := by
          rw [← hr, Category.assoc, ht, Category.comp_id]
        exact (congrArg (l₀ ≫ ·) hrt.symm).trans (Category.assoc _ _ _).symm
      _ = G := by rw [hl, Category.assoc, ht, Category.comp_id]

private theorem trivialKanFibrations_restrictTo_of_innerAnodyne
    {D E A T : SSet.{u}} (p : D ⟶ E) [InnerFibration p]
    {i : A ⟶ T} (hi : innerAnodyneExtensions i) {g : T ⟶ E} {g' : A ⟶ E}
    (h : i ≫ g = g') : trivialKanFibrations (sectionSpaceRestrictTo p i h) := by
  let Q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨_, _, _, pb⟩ :=
    LeanFormalizations.Quasicategories.isPullback_sectionSpaceRestriction i p g Q
  rw [sectionSpaceRestrictTo_eq]
  exact trivialKanFibrations.comp_mem _ _
    (by
      rw [trivialKanFibrations_eq_rlp_monomorphisms]
      apply (MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback pb
      rw [← trivialKanFibrations_eq_rlp_monomorphisms]
      exact trivialKanFibrations_pullbackHom_of_innerAnodyne hi p)
    (trivialKanFibrations.of_isIso _)

private theorem extends_along_trivialKanFibration {D E T : SSet.{u}} {p : D ⟶ E}
    (hp : trivialKanFibrations p) (f : T ⟶ E) : ∃ g : T ⟶ D, g ≫ p = f := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hp
  exact ⟨f ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩

open LeanFormalizations.Quasicategories.Straightening
  (rightConeJoinPushout rightConeJoinComparison innerAnodyneExtensions_rightConeJoinComparison)
open scoped CategoryTheory.Prod

private theorem strictSectionVertexEquiv_restrictTo {A T D E : SSet.{u}}
    (p : D ⟶ E) {g : T ⟶ E} {g' : A ⟶ E} (i : A ⟶ T) (h : i ≫ g = g')
    (x : (sectionSpace p g) _⦋0⦌) :
    (strictSectionVertexEquiv p g' ((sectionSpaceRestrictTo p i h).app (op ⦋0⦌) x)).val =
      i ≫ (strictSectionVertexEquiv p g x).val := by
  subst g'
  exact strictSectionVertexEquiv_restriction p g i x

set_option maxHeartbeats 800000 in
private theorem hasLift_coneRestriction_arbitrary [X.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (hq : IsColimitDiagram q)
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c) (n : ℕ)
    {F : (∂Δ[n + 1] : SSet.{u}) ⟶ transformations q}
    {G : (Δ[n + 1] : SSet.{u}) ⟶ transformations (baseι ≫ q)}
    (sq : CommSq F (boundary (n + 1)).ι (sectionSpaceRestriction baseι (arrowEndpoint X 1) q) G)
    (hF : ∀ v, IsColimitDiagram (transformation q (F.app (op ⦋0⦌) v) ≫ arrowEndpoint X 0)) :
    sq.HasLift := by
  let p := arrowEndpoint X 1
  let : InnerFibration p := hp.innerFibration
  let K' := quasicategoryReplacement.obj K
  let i : K ⟶ K' := quasicategoryReplacementUnit.app K
  have hi : innerAnodyneExtensions i := innerAnodyneExtensions_quasicategoryReplacementUnit K
  let j := simplicialJoinInl K' (Δ[0] : SSet.{u})
  let a := pushout.inl baseι i
  let b := pushout.inr baseι i
  let c := rightConeJoinComparison i
  let ic := simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have ha : a ≫ c = ic := by
    dsimp only [a, c, rightConeJoinComparison, ic]
    exact pushout.inl_desc _ _ _
  have hb : b ≫ c = j := by
    dsimp only [b, c, rightConeJoinComparison, j]
    exact pushout.inr_desc _ _ _
  have hc : innerAnodyneExtensions c :=
    innerAnodyneExtensions_rightConeJoinComparison i
      (by
        change LeanFormalizations.Quasicategories.rightFibrations.llp i
        intro A B g h
        exact hi g (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations g h))
  have hcon : innerAnodyneExtensions ic := ha ▸
    innerAnodyneExtensions.comp_mem _ _
      (innerAnodyneExtensions.of_isPushout (IsPushout.of_hasPushout baseι i) hi) hc
  let t := stdSimplex.isTerminalObj₀.from X
  let ht : InnerFibration t := (quasicategory_iff_of_isTerminal t stdSimplex.isTerminalObj₀).1 inferInstance
  have extend {A B : SSet.{u}} {k : A ⟶ B} (hk : innerAnodyneExtensions k) (f : A ⟶ X) :
      ∃ g : B ⟶ X, k ≫ g = f := by
    let sq₀ : CommSq f k t (stdSimplex.isTerminalObj₀.from B) :=
      ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    let _ := hk _ ht.mem
    exact ⟨sq₀.lift, sq₀.fac_left⟩
  obtain ⟨q', hq'⟩ := extend hcon q
  have hI := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences i hi.categoricalEquivalence)
  have hColimits' (d : K' ⟶ X) : ∃ z, IsInfinityColimit d z := by
    obtain ⟨z, hz⟩ := hColimits (i ≫ d)
    let f := simplicialUndercategoryVertexEquiv (i ≫ d) z
    let d₀ := pushout.desc f.val d f.property
    obtain ⟨D, hD⟩ := extend hc d₀
    have hbD : j ≫ D = d := by rw [← hb, Category.assoc, hD]; exact pushout.inr_desc _ _ _
    have haD : ic ≫ D = f.val := by rw [← ha, Category.assoc, hD]; exact pushout.inl_desc _ _ _
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨D, hbD⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    apply (isColimitDiagram_restrict_iff hI D).2
    change IsColimitDiagram (ic ≫ D)
    rw [haD]
    exact (isInfinityColimit_iff_isColimitDiagram (i ≫ d) z).1 hz
  have hColimit : IsColimitDiagram q' :=
    (isColimitDiagram_restrict_iff hI q').2 (hq'.symm ▸ hq)
  have hJ : i ≫ j ≫ q' = baseι ≫ q := by
    rw [← Category.assoc, ← simplicialJoinInl_naturality i (𝟙 (Δ[0] : SSet.{u})),
      Category.assoc, hq']
  let r := sectionSpaceRestriction baseι p q
  let rI := sectionSpaceRestrictTo p i hJ
  let rJ := sectionSpaceRestriction j p q'
  let rC := sectionSpaceRestrictTo p ic hq'
  obtain ⟨G', hG'⟩ := extends_along_trivialKanFibration
    (trivialKanFibrations_restrictTo_of_innerAnodyne p hi hJ) G
  let qP := c ≫ q'
  have hA : a ≫ qP = q := by rw [← Category.assoc, ha, hq']
  have hB : b ≫ qP = j ≫ q' := by rw [← Category.assoc, hb]
  let rA := sectionSpaceRestrictTo p a hA
  let rB := sectionSpaceRestrictTo p b hB
  let rP := sectionSpaceRestriction c p q'
  have hGlue := isPullback_sectionSpaceRestrictTo_of_isPushout (IsPushout.of_hasPushout baseι i)
    p hA hB (rfl : baseι ≫ q = _) hJ
  have hCompat : F ≫ r = (boundary (n + 1)).ι ≫ G' ≫ rI := sq.w.trans
    (congrArg ((boundary (n + 1)).ι ≫ ·) hG'.symm)
  let F₀ := hGlue.lift F ((boundary (n + 1)).ι ≫ G') hCompat
  have hF₀A : F₀ ≫ rA = F := hGlue.lift_fst _ _ _
  have hF₀B : F₀ ≫ rB = (boundary (n + 1)).ι ≫ G' := hGlue.lift_snd _ _ _
  obtain ⟨F', hF'⟩ := extends_along_trivialKanFibration
    (trivialKanFibrations_restrictTo_of_innerAnodyne p hc (rfl : c ≫ q' = qP)) F₀
  change F' ≫ rP = F₀ at hF'
  have hPA : rP ≫ rA = rC := by
    change sectionSpaceRestrictTo p c rfl ≫ sectionSpaceRestrictTo p a hA =
      sectionSpaceRestrictTo p ic hq'
    rw [sectionSpaceRestrictTo_comp]
    exact sectionSpaceRestrictTo_congr p ha _ _
  have hPB : rP ≫ rB = rJ := by
    change sectionSpaceRestrictTo p c rfl ≫ sectionSpaceRestrictTo p b hB =
      sectionSpaceRestrictTo p j rfl
    rw [sectionSpaceRestrictTo_comp]
    exact sectionSpaceRestrictTo_congr p hb _ _
  have hResA : F' ≫ rC = F := by rw [← hPA, ← Category.assoc, hF', hF₀A]
  have hResB : F' ≫ rJ = (boundary (n + 1)).ι ≫ G' := by
    rw [← hPB, ← Category.assoc, hF', hF₀B]
  have hRA : rC ≫ r = rJ ≫ rI :=
    sectionSpaceRestrictTo_comm p (simplicialJoinInl_naturality i (𝟙 _)) hq' rfl rfl hJ
  have hVF (v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
      transformation q (F.app (op ⦋0⦌) v) = ic ≫ transformation q' (F'.app (op ⦋0⦌) v) := by
    have hV := strictSectionVertexEquiv_restrictTo p ic hq' (F'.app (op ⦋0⦌) v)
    have hz := ConcreteCategory.congr_hom (congr_app hResA (op ⦋0⦌)) v
    change rC.app (op ⦋0⦌) (F'.app (op ⦋0⦌) v) = F.app (op ⦋0⦌) v at hz
    exact (congrArg (transformation q) hz).symm.trans hV
  have hFcol (v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
      IsColimitDiagram (transformation q' (F'.app (op ⦋0⦌) v) ≫ arrowEndpoint X 0) := by
    apply (isColimitDiagram_restrict_iff hI _).2
    rw [← Category.assoc, ← hVF v]
    exact hF v
  let sq' : CommSq F' (boundary (n + 1)).ι rJ G' := ⟨hResB⟩
  obtain ⟨L⟩ := (hasLift_coneRestriction q' hColimit hp hColimits' n sq' hFcol).exists_lift
  let l := L.l
  have hl₀ : (boundary (n + 1)).ι ≫ l = F' := L.fac_left
  have hl₁ : l ≫ rJ = G' := L.fac_right
  refine CommSq.HasLift.mk' ⟨l ≫ rC, ?_, ?_⟩
  · rw [← Category.assoc, hl₀, hResA]
  · rw [Category.assoc, hRA, ← Category.assoc, hl₁, hG']

/-- The restriction of `C¹` to Cartesian transformations on the original base
is a trivial Kan fibration. -/
theorem trivialKanFibrations_colimitSourceRestriction [X.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (hq : IsColimitDiagram q)
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c) :
    trivialKanFibrations (colimitSourceRestriction (S := S) q) := by
  apply (trivialKanFibrations_iff _).2
  intro n
  cases n with
  | zero =>
    exact hasLiftingProperty_boundary_zero_of_surjective_vertices _
      (colimitSourceRestriction_surjective q hColimits)
  | succ n =>
    constructor
    intro f g sq
    let r := sectionSpaceRestriction baseι (arrowEndpoint X 1) q
    let i := (colimitSourceTransformations S q).ι
    let j := (cartesianTransformations S (baseι ≫ q)).ι
    let ambient : CommSq (f ≫ i) (boundary (n + 1)).ι r (g ≫ j) :=
      ⟨by rw [Category.assoc, ← colimitSourceRestriction_ι, ← Category.assoc, sq.w,
        Category.assoc]⟩
    have hF (v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :=
      ((mem_colimitSourceTransformations_vertex q _).1 (f.app (op ⦋0⦌) v).property).1
    obtain ⟨l⟩ := (hasLift_coneRestriction_arbitrary q hq hp hColimits n ambient hF).exists_lift
    obtain ⟨l', hl', hlr, _⟩ := exists_fullSubcategoryBoundaryLift_of_ambient r
      (colimitSourceObjects S q) f l.l l.fac_left l.fac_right
    refine CommSq.HasLift.mk' ⟨l', hl', (cancel_mono j).1 ?_⟩
    rw [Category.assoc, colimitSourceRestriction_ι]
    exact hlr

section MarkedSections

open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)

variable [X.Quasicategory]

private abbrev classInclusion (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :=
  (arrowClassFullSubcategory S).ι

/-- The specified diagram, with every edge marked, as an object over the original base. -/
def markedDiagram (q : B ⟶ X) : MarkedSSetOver X :=
  MarkedSSetOver.mk (MarkedSSet.sharp.obj B) q

/-- The actual arrow fibration restricted to the class, with its Cartesian marking. -/
def markedArrowClass (S : Set ((Δ[1] : SSet.{u}) ⟶ X))
    (hp : IsCartesianFibration (arrowClassTarget S)) : MarkedSSetOver X :=
  MarkedSSetOver.mk (MarkedSSet.natural (arrowClassTarget S) hp) (arrowClassTarget S)

private abbrev markedSections (S : Set ((Δ[1] : SSet.{u}) ⟶ X))
    (hp : IsCartesianFibration (arrowClassTarget S)) (q : B ⟶ X) :=
  (MarkedSSet.flatMapOver (markedDiagram q) (markedArrowClass S hp) : SSet.{u})

omit [X.Quasicategory] in
private theorem strictSectionVertexEquiv_family {D T : SSet.{u}} (p : D ⟶ X) (q : B ⟶ X)
    (f : T ⟶ sectionSpace p q) (v : T _⦋0⦌) :
    (strictSectionVertexEquiv p q (f.app (op ⦋0⦌) v)).val =
      lift (𝟙 B) (SSet.const v) ≫ (sectionSpaceHomEquiv p q T f).val := by
  rw [PointwiseKanExtension.strictSectionVertexEquiv_parameter,
    PointwiseKanExtension.sectionSpaceParameterFamily_eq, ← Category.assoc]
  congr 1

/-- The Cartesian transformation category is closed under equivalences in the
original fixed-target transformation category. -/
theorem cartesianObjects_isClosedUnderIsomorphisms (q : B ⟶ X)
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (hS : IsPullbackStableArrowClass S) :
    (cartesianObjects S q).IsClosedUnderIsomorphisms := by
  let p := arrowEndpoint X 1
  let : InnerFibration p := hp.innerFibration
  let : (transformations q).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p q
  constructor
  intro x y iso hx
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y =>
      change IsCartesianTransformation (transformation q x) ∧ _ at hx
      change IsCartesianTransformation (transformation q y) ∧ _
      obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom iso.inv
      let f := SSet.yonedaEquiv.symm e.edge
      let H := (sectionSpaceHomEquiv p q (Δ[1] : SSet.{u}) f).val
      have hEnd (j : Fin 2) :
          (lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm j))) ≫ H =
            transformation q (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) :=
        (strictSectionVertexEquiv_family p q f _).symm
      have h₀ : (SSet.ι₀ : B ⟶ B ⊗ Δ[1]) ≫ H = transformation q y := by
        rw [show (SSet.ι₀ : B ⟶ B ⊗ Δ[1]) =
          lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from rfl, hEnd]
        have hy : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y := by
          dsimp only [f]
          rw [SSet.yonedaEquiv_symm_app]
          rw [show stdSimplex.objEquiv (stdSimplex.obj₀Equiv.{u}.symm 0) =
            SimplexCategory.δ (1 : Fin 2) by decide]
          exact e.src_eq
        rw [hy]
      have h₁ : (SSet.ι₁ : B ⟶ B ⊗ Δ[1]) ≫ H = transformation q x := by
        rw [show (SSet.ι₁ : B ⟶ B ⊗ Δ[1]) =
          lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from rfl, hEnd]
        have hx' : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = x := by
          dsimp only [f]
          rw [SSet.yonedaEquiv_symm_app]
          rw [show stdSimplex.objEquiv (stdSimplex.obj₀Equiv.{u}.symm 1) =
            SimplexCategory.δ (0 : Fin 2) by decide]
          exact e.tgt_eq
        rw [hx']
      have hVertical (w : B _⦋0⦌) :
          IsCartesianEdge p (lift (SSet.const w) (𝟙 (Δ[1] : SSet.{u})) ≫ H) := by
        let k := pullback.fst ((ihom B).map p)
          (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint q) ≫ evalAtVertex w (Arrows X)
        have hk : f ≫ k = lift (SSet.const w) (𝟙 (Δ[1] : SSet.{u})) ≫ H := by
          rw [← Category.assoc, comp_evalAtVertex]
          rfl
        have hi : IsIso (HomotopyCategory.homMk e) := he.symm ▸ iso.isIso_inv
        have hLift : IsIso (HomotopyCategory.homMk (e.map k)) := by
          rw [← mapHomotopyCategory_map_homMk]
          exact (mapHomotopyCategory k).map_isIso _
        rw [← hk]
        dsimp only [f]
        rw [SSet.yonedaEquiv_symm_comp]
        exact ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p (e.map k)).1 hLift).1
      refine ⟨(isCartesianTransformation_iff_cartesianEdges _).2 fun a ↦ ?_, fun w ↦ ?_⟩
      · rw [← h₀]
        exact SimplicialSliceCylinder.isCartesianEdge_timeZero_of_timeOne hp H hVertical a
          (by rw [h₁]; exact (isCartesianTransformation_iff_cartesianEdges _).1 hx.1 a)
      · let k := lift (SSet.const w) (𝟙 (Δ[1] : SSet.{u})) ≫ H
        have hk (i : Fin 2) : stdSimplex.δ i ≫ k =
            SSet.yonedaEquiv.symm w ≫
              (lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ H) := by
          dsimp only [k]
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.comp_const, SSet.yonedaEquiv_symm_zero]
          · fin_cases i <;> simp [SSet.comp_const, stdSimplex.δ_zero_eq_const,
              stdSimplex.δ_one_eq_const]
        have hzero : stdSimplex.δ (0 : Fin 2) ≫ k = SSet.yonedaEquiv.symm w ≫ transformation q x :=
          (hk 0).trans (congrArg (SSet.yonedaEquiv.symm w ≫ ·) h₁)
        have hone : stdSimplex.δ (1 : Fin 2) ≫ k = SSet.yonedaEquiv.symm w ≫ transformation q y :=
          (hk 1).trans (congrArg (SSet.yonedaEquiv.symm w ≫ ·) h₀)
        have hmem : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ k)) ∈ S := by
          rw [hzero, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact hx.2 w
        have hBuilt := hS k ((isCartesianEdge_arrowTarget_iff_isLimitDiagram k).1 (hVertical w)) hmem
        rw [hone, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hBuilt
        exact hBuilt

private def markedToAmbientFamily {T : SSet.{u}}
    {hp : IsCartesianFibration (arrowClassTarget S)} (q : B ⟶ X)
    (f : T ⟶ markedSections S hp q) :
    {F : B ⊗ T ⟶ Arrows X // F ≫ arrowEndpoint X 1 = fst B T ≫ q} := by
  let F := MarkedSSet.markedMapOverEquiv (markedDiagram q) (markedArrowClass S hp)
    (MarkedSSet.flat.obj T)
    ((MarkedSSet.flatHomEquiv T _).symm f)
  refine ⟨F.val.hom ≫ classInclusion S, ?_⟩
  exact (Category.assoc _ _ _).trans (congrArg MarkedSSet.Hom.hom F.property)

private theorem markedToAmbientFamily_cartesian {T : SSet.{u}}
    {hp : IsCartesianFibration (arrowClassTarget S)} (q : B ⟶ X)
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (f : T ⟶ markedSections S hp q) (v : T _⦋0⦌) :
    let α := lift (𝟙 B) (SSet.const v) ≫ (markedToAmbientFamily q f).val
    IsCartesianTransformation α ∧ ∀ w, component α w ∈ S := by
  let F := MarkedSSet.markedMapOverEquiv (markedDiagram q) (markedArrowClass S hp)
    (MarkedSSet.flat.obj T) ((MarkedSSet.flatHomEquiv T _).symm f)
  change IsCartesianTransformation (lift (𝟙 B) (SSet.const v) ≫ F.val.hom ≫ classInclusion S)
    ∧ _
  constructor
  · intro e
    let l := e ≫ lift (𝟙 B) (SSet.const v)
    have hMarked : l ∈ ((MarkedSSet.sharp.obj B) ⊗ (MarkedSSet.flat.obj T)).marked :=
      (MarkedSSet.mem_tensorObj_marked_iff (MarkedSSet.sharp.obj B) (MarkedSSet.flat.obj T) l).2 ⟨trivial,
        ⟨v, by simp [l, SSet.comp_const]⟩⟩
    have hc := (isCartesianEdge_arrowClassTarget_iff hS hX (l ≫ F.val.hom)).1 (F.val.map_mem hMarked)
    simpa only [l, Category.assoc] using hc
  · intro w
    let a := (lift (𝟙 B) (SSet.const v) ≫ F.val.hom).app (op ⦋0⦌) w
    exact (mem_fullSubcategory_obj_zero _ _).1 a.property

omit [X.Quasicategory] in
private theorem cartesian_vertices_of_probe {T : SSet.{u}} (q : B ⟶ X)
    (f : T ⟶ (cartesianTransformations S q : SSet.{u})) (v : T _⦋0⦌) :
    let α := lift (𝟙 B) (SSet.const v) ≫
      (sectionSpaceHomEquiv (arrowEndpoint X 1) q T (f ≫ (cartesianTransformations S q).ι)).val
    IsCartesianTransformation α ∧ ∀ w, component α w ∈ S := by
  have h := (mem_cartesianTransformations_vertex q _).1 (f.app (op ⦋0⦌) v).property
  have e := strictSectionVertexEquiv_family (arrowEndpoint X 1) q
    (f ≫ (cartesianTransformations S q).ι) v
  change transformation q (f.app (op ⦋0⦌) v).val = _ at e
  rw [e] at h
  exact h

private def markedToAmbient (q : B ⟶ X) {hp : IsCartesianFibration (arrowClassTarget S)} :
    markedSections S hp q ⟶ transformations q :=
  (sectionSpaceHomEquiv (arrowEndpoint X 1) q _).symm (markedToAmbientFamily q (𝟙 _))

omit [X.Quasicategory] in
private theorem markedToAmbient_probe {T : SSet.{u}} (q : B ⟶ X)
    {hp : IsCartesianFibration (arrowClassTarget S)} (f : T ⟶ markedSections S hp q) :
    (sectionSpaceHomEquiv (arrowEndpoint X 1) q T (f ≫ markedToAmbient q)).val =
      (markedToAmbientFamily q f).val := by
  rw [sectionSpaceHomEquiv_comp_parameter, markedToAmbient, Equiv.apply_symm_apply]
  rfl

private def markedToCartesian (q : B ⟶ X) {hp : IsCartesianFibration (arrowClassTarget S)}
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c) :
    markedSections S hp q ⟶ cartesianTransformations S q := by
  apply Subcomplex.lift (markedToAmbient q)
  apply range_le_fullSubcategory_of_vertices
  intro v
  have hv := strictSectionVertexEquiv_family (arrowEndpoint X 1) q (markedToAmbient (hp := hp) q) v
  have hf := markedToAmbient_probe q (𝟙 (markedSections S hp q))
  rw [Category.id_comp] at hf
  rw [hf] at hv
  change IsCartesianTransformation (transformation q ((markedToAmbient (hp := hp) q).app _ v)) ∧
    (∀ w, component (transformation q ((markedToAmbient (hp := hp) q).app _ v)) w ∈ S)
  change transformation q ((markedToAmbient (hp := hp) q).app (op ⦋0⦌) v) = _ at hv
  rw [hv]
  exact markedToAmbientFamily_cartesian q hS hX (𝟙 _) v

private theorem markedToCartesian_family {T : SSet.{u}} (q : B ⟶ X)
    {hp : IsCartesianFibration (arrowClassTarget S)}
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (f : T ⟶ markedSections S hp q) :
    (sectionSpaceHomEquiv (arrowEndpoint X 1) q T
      (f ≫ markedToCartesian q hS hX ≫ (cartesianTransformations S q).ι)).val =
      (markedToAmbientFamily q f).val := by
  have hι : markedToCartesian (hp := hp) q hS hX ≫ (cartesianTransformations S q).ι =
      markedToAmbient q := by unfold markedToCartesian; exact Subcomplex.lift_ι _ _
  rw [hι]
  exact markedToAmbient_probe q f

set_option maxHeartbeats 1000000 in
private theorem markedToCartesian_bijective (q : B ⟶ X)
    {hp : IsCartesianFibration (arrowClassTarget S)}
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (T : SSet.{u}) :
    Function.Bijective fun f : T ⟶ markedSections S hp q ↦ f ≫ markedToCartesian q hS hX := by
  let E := MarkedSSet.markedMapOverEquiv (markedDiagram q) (markedArrowClass S hp) (MarkedSSet.flat.obj T)
  let e : (T ⟶ markedSections S hp q) ≃ _ :=
    (MarkedSSet.flatHomEquiv T (MarkedSSet.markedMapOver (markedDiagram q) (markedArrowClass S hp))).symm.trans E
  constructor
  · intro f g h
    refine e.injective ?_
    apply Subtype.ext
    apply MarkedSSet.hom_ext
    apply (cancel_mono (classInclusion S)).1
    change (markedToAmbientFamily q f).val = (markedToAmbientFamily q g).val
    rw [← markedToCartesian_family q hS hX f, ← markedToCartesian_family q hS hX g]
    change f ≫ markedToCartesian q hS hX = g ≫ markedToCartesian q hS hX at h
    simp only [← Category.assoc, h]
  · intro f
    let Q := sectionSpaceHomEquiv (arrowEndpoint X 1) q T
      (f ≫ (cartesianTransformations S q).ι)
    have hRange : Subcomplex.range Q.val ≤ arrowClassFullSubcategory S := by
      apply range_le_fullSubcategory_of_vertices
      rintro ⟨w, v⟩
      have hm := (cartesian_vertices_of_probe q f v).2 w
      change arrowVertexEquiv X (Q.val.app _ ((lift (𝟙 B) (SSet.const v)).app _ w)) ∈ S at hm
      have hw : (lift (𝟙 B) (SSet.const v)).app (op ⦋0⦌) w = (w, v) := by
        apply Prod.ext
        · exact ConcreteCategory.congr_hom
            (congr_app (CartesianMonoidalCategory.lift_fst (𝟙 B) (SSet.const v)) (op ⦋0⦌)) w
        · have he := ConcreteCategory.congr_hom
            (congr_app (CartesianMonoidalCategory.lift_snd (𝟙 B) (SSet.const v)) (op ⦋0⦌)) w
          apply he.trans
          rw [← Equiv.apply_symm_apply (SSet.yonedaEquiv (X := B)) w, ← SSet.yonedaEquiv_comp,
            SSet.comp_const, SSet.yonedaEquiv_const]
      rwa [hw] at hm
    let H := Subcomplex.lift Q.val hRange
    have hH : H ≫ classInclusion S = Q.val := Subcomplex.lift_ι _ _
    let F : MarkedSSet.sharp.obj B ⊗ MarkedSSet.flat.obj T ⟶ MarkedSSet.natural (arrowClassTarget S) hp :=
      { hom := H
        map_mem := fun {a} ha ↦ by
          obtain ⟨_, v, hv⟩ := (MarkedSSet.mem_tensorObj_marked_iff (MarkedSSet.sharp.obj B) (MarkedSSet.flat.obj T) a).1 ha
          change IsCartesianEdge (arrowClassTarget S) (a ≫ H)
          apply (isCartesianEdge_arrowClassTarget_iff hS hX _).2
          rw [Category.assoc, hH]
          have ha' : a = (a ≫ fst _ _) ≫ lift (𝟙 B) (SSet.const v) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const] using hv.symm
          rw [ha', Category.assoc]
          exact (cartesian_vertices_of_probe q f v).1 _ }
    let m := e.symm ⟨F, MarkedSSet.hom_ext (by
      change H ≫ classInclusion S ≫ arrowEndpoint X 1 = _
      rw [← Category.assoc, hH]
      exact Q.property)⟩
    refine ⟨m, (cancel_mono (cartesianTransformations S q).ι).1 ?_⟩
    apply (sectionSpaceHomEquiv (arrowEndpoint X 1) q T).injective
    apply Subtype.ext
    rw [Category.assoc, markedToCartesian_family]
    change (e m).val.hom ≫ classInclusion S = Q.val
    rw [show (e m).val = F from congrArg Subtype.val (e.apply_symm_apply _)]
    exact hH

/-- The actual Cartesian section quasicategory of the restricted arrow fibration
is the full subcategory of the original fixed-target transformations. -/
def cartesianSectionsIso (q : B ⟶ X) (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c) :
    (MarkedSSet.flatMapOver (markedDiagram q)
      (markedArrowClass S (isCartesianFibration_arrowClassTarget hS hX)) : SSet.{u}) ≅
        (cartesianTransformations S q : SSet.{u}) := by
  let hp := isCartesianFibration_arrowClassTarget hS hX
  let f := markedToCartesian (hp := hp) q hS hX
  let : IsIso f := isIso_of_yoneda_map_bijective f (markedToCartesian_bijective q hS hX)
  exact asIso f

/-- The original change of diagram, with the maximal markings. -/
def markedDiagramRestriction {A : SSet.{u}} (i : A ⟶ B) (q : B ⟶ X) :
    markedDiagram (i ≫ q) ⟶ markedDiagram q :=
  Over.homMk (MarkedSSet.sharp.map i) (MarkedSSet.hom_ext rfl)

omit [X.Quasicategory] in
private theorem markedToAmbientFamily_restriction {A T : SSet.{u}} (i : A ⟶ B) (q : B ⟶ X)
    {hp : IsCartesianFibration (arrowClassTarget S)} (f : T ⟶ markedSections S hp q) :
    (markedToAmbientFamily (i ≫ q) (f ≫
      MarkedSSet.flatMapOverPrecomp (markedDiagramRestriction i q) (markedArrowClass S hp))).val =
        i ▷ T ≫ (markedToAmbientFamily q f).val := by
  let U := markedDiagram (i ≫ q)
  let V := markedDiagram q
  let Z := markedArrowClass S hp
  let m := markedDiagramRestriction i q
  let E := @MarkedSSet.markedMapOverEquiv.{u} X
  let g := (MarkedSSet.flatHomEquiv T (MarkedSSet.markedMapOver V Z)).symm f
  have h : (MarkedSSet.flatHomEquiv T (MarkedSSet.markedMapOver U Z)).symm
      (f ≫ MarkedSSet.flatMapOverPrecomp m Z) = g ≫ MarkedSSet.markedMapOverPrecomp m Z :=
    MarkedSSet.hom_ext rfl
  change (E U Z (MarkedSSet.flat.obj T) ((MarkedSSet.flatHomEquiv T _).symm
    (f ≫ MarkedSSet.flatMapOverPrecomp m Z))).val.hom ≫ classInclusion S =
      i ▷ T ≫ (E V Z (MarkedSSet.flat.obj T) g).val.hom ≫ classInclusion S
  rw [h]
  have hF := congrArg MarkedSSet.Hom.hom (MarkedSSet.markedMapOverEquiv_comp_precomp m Z g)
  exact (congrArg (· ≫ classInclusion S) hF).trans (Category.assoc _ _ _)

open LeanFormalizations.Quasicategories (sectionSpaceHomEquiv_comp_restriction) in
/-- The Cartesian section comparison intertwines precomposition by the
literal map of diagram shapes. -/
theorem cartesianSectionsIso_restriction {A : SSet.{u}} (i : A ⟶ B) (q : B ⟶ X)
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c) :
    MarkedSSet.flatMapOverPrecomp (markedDiagramRestriction i q)
        (markedArrowClass S (isCartesianFibration_arrowClassTarget hS hX)) ≫
      (cartesianSectionsIso (i ≫ q) hS hX).hom =
    (cartesianSectionsIso q hS hX).hom ≫ cartesianRestriction i q := by
  let p := arrowEndpoint X 1
  let hp := isCartesianFibration_arrowClassTarget hS hX
  apply (cancel_mono (cartesianTransformations S (i ≫ q)).ι).1
  apply sectionSpace_hom_ext
  rw [Category.assoc, Category.assoc, cartesianRestriction_ι, ← Category.assoc _ _ (sectionSpaceRestriction i p q),
    sectionSpaceHomEquiv_comp_restriction]
  change _ =
    i ▷ _ ≫ (sectionSpaceHomEquiv p q _ (markedToCartesian q hS hX ≫ (cartesianTransformations S q).ι)).val
  have h := markedToCartesian_family q hS hX (𝟙 (markedSections S hp q))
  rw [Category.id_comp] at h
  rw [h]
  change (sectionSpaceHomEquiv p (i ≫ q) _
    (_ ≫ markedToCartesian (i ≫ q) hS hX ≫ (cartesianTransformations S (i ≫ q)).ι)).val = _
  rw [markedToCartesian_family, ← Category.id_comp (MarkedSSet.flatMapOverPrecomp
    (markedDiagramRestriction i q) (markedArrowClass S (isCartesianFibration_arrowClassTarget hS hX)))]
  exact markedToAmbientFamily_restriction i q (𝟙 _)

/-- Sections of the actual right fibration on the arrow class identify with
the equivalence core of the original Cartesian transformation category. -/
def pullbackSectionsCoreIso (q : B ⟶ X) (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c) :
    sectionSpace (arrowClassPullbackTarget S) q ≅
      (equivalenceCore (cartesianTransformations S q : SSet.{u}) : SSet.{u}) := by
  let hp := isCartesianFibration_arrowClassTarget hS hX
  let U := markedDiagram q
  let V := markedArrowClass S hp
  let e := MarkedSSet.sharpMapOverSharpIsoRightSections q hp
  let eCore := Subcomplex.eqToIso (MarkedSSet.sharpMapOver_natural_eq_equivalenceCore U hp)
  exact e.symm ≪≫ eCore ≪≫ equivalenceCoreFunctor.mapIso (cartesianSectionsIso q hS hX)

/-- The right-section comparison commutes with restriction along the original map. -/
theorem pullbackSectionsCoreIso_restriction {A : SSet.{u}} (i : A ⟶ B) (q : B ⟶ X)
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c) :
    sectionSpaceRestriction i (arrowClassPullbackTarget S) q ≫
      (pullbackSectionsCoreIso (i ≫ q) hS hX).hom =
    (pullbackSectionsCoreIso q hS hX).hom ≫ equivalenceCoreMap (cartesianRestriction i q) := by
  let hp := isCartesianFibration_arrowClassTarget hS hX
  let V := markedArrowClass S hp
  let U := markedDiagram q
  let U' := markedDiagram (i ≫ q)
  let m := markedDiagramRestriction i q
  let e := MarkedSSet.sharpMapOverSharpIsoRightSections q hp
  let e' := MarkedSSet.sharpMapOverSharpIsoRightSections (i ≫ q) hp
  let r := sectionSpaceRestriction i (arrowClassPullbackTarget S) q
  let φ := MarkedSSet.sharpMapOverPrecomp m V
  have h : r ≫ e'.inv = e.inv ≫ φ := by
    apply (cancel_mono (MarkedSSet.sharpMapOver U' V).ι).1
    rw [Category.assoc, Category.assoc, MarkedSSet.sharpMapOverPrecomp_ι]
    exact MarkedSSet.sectionSpaceRestriction_comp_sharpMapOverSharpIsoRightSections_inv q hp i
  let eC := Subcomplex.eqToIso (MarkedSSet.sharpMapOver_natural_eq_equivalenceCore U hp)
  let eC' := Subcomplex.eqToIso (MarkedSSet.sharpMapOver_natural_eq_equivalenceCore U' hp)
  have hC : φ ≫ eC'.hom = eC.hom ≫ equivalenceCoreMap (MarkedSSet.flatMapOverPrecomp m V) :=
    MarkedSSet.sharpMapOverPrecomp_core m V (MarkedSSet.rlp_markedAnodyne_naturalHom hp)
  let eF := (cartesianSectionsIso q hS hX).hom
  let eF' := (cartesianSectionsIso (i ≫ q) hS hX).hom
  have hf : MarkedSSet.flatMapOverPrecomp m V ≫ eF' = eF ≫ cartesianRestriction i q :=
    cartesianSectionsIso_restriction i q hS hX
  change r ≫ e'.inv ≫ eC'.hom ≫ equivalenceCoreMap eF' =
    (e.inv ≫ eC.hom ≫ equivalenceCoreMap eF) ≫ equivalenceCoreMap (cartesianRestriction i q)
  rw [← Category.assoc r, h, Category.assoc, ← Category.assoc φ, hC, Category.assoc]
  change e.inv ≫ eC.hom ≫
      (equivalenceCoreFunctor.map (MarkedSSet.flatMapOverPrecomp m V) ≫ equivalenceCoreFunctor.map eF') =
    (e.inv ≫ eC.hom ≫ equivalenceCoreFunctor.map eF) ≫
      equivalenceCoreFunctor.map (cartesianRestriction i q)
  rw [← equivalenceCoreFunctor.map_comp, hf, equivalenceCoreFunctor.map_comp]
  simp only [Category.assoc]

end MarkedSections

/-- On the given colimit cone, descent is equality of the two original full subcategories. -/
theorem descends_iff_subcomplex_eq [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (hPullbacks : IsCartesianFibration (arrowEndpoint X 1))
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniversal : HasUniversalColimitsOfShape K X) :
    Descends S q ↔ cartesianTransformations S q = colimitSourceTransformations S q :=
  (descends_iff_subcomplex_le q).trans
    ⟨fun h ↦ le_antisymm
      (cartesianTransformations_le_colimitSource q hq hPullbacks hColimits hUniversal) h,
      fun h ↦ h.symm.le⟩

private theorem descends_of_essSurj_cartesianRestriction [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (hS : IsPullbackStableArrowClass S)
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniversal : HasUniversalColimitsOfShape K X)
    (h : (mapHomotopyCategory (cartesianRestriction (S := S) baseι q)).EssSurj) :
    Descends S q := by
  let p := arrowEndpoint X 1
  let : InnerFibration p := hp.innerFibration
  let : (transformations q).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p q
  let : (cartesianTransformations S q : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  let : (colimitSourceTransformations S q : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  let C₀ := cartesianTransformations S q
  let C₁ := colimitSourceTransformations S q
  let j := (cartesianTransformations S (baseι ≫ q)).ι
  let r := cartesianRestriction (S := S) baseι q
  let r₁ := colimitSourceRestriction (S := S) q
  have hle : C₀ ≤ C₁ := cartesianTransformations_le_colimitSource q hq hp hColimits hUniversal
  let i : (C₀ : SSet.{u}) ⟶ C₁ := Subcomplex.homOfLE hle
  have hi : i ≫ C₁.ι = C₀.ι := Subcomplex.homOfLE_ι _
  have hr : i ≫ r₁ = r := by
    apply (cancel_mono j).1
    rw [Category.assoc, colimitSourceRestriction_ι, ← Category.assoc, hi, cartesianRestriction_ι]
    rfl
  have ht : trivialKanFibrations r₁ := trivialKanFibrations_colimitSourceRestriction q hq hp hColimits
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
  have he : categoricalEquivalences r₁ := SSet.categoricalEquivalence_of_rlp_monomorphisms ht
  let : (mapHomotopyCategory r₁).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences r₁ he).isEquivalence_mapHomotopyCategory
  let : (cartesianObjects S q).IsClosedUnderIsomorphisms :=
    cartesianObjects_isClosedUnderIsomorphisms q hp hS
  apply (descends_iff_subcomplex_le q).2
  intro n x hx
  apply (mem_fullSubcategory_obj (cartesianObjects S q) x).2
  intro v
  let y := (C₁ : SSet.{u}).map v.op ⟨x, hx⟩
  obtain ⟨z, ⟨e⟩⟩ := h.mem_essImage ((mapHomotopyCategory r₁).obj (HomotopyCategory.mk y))
  let z₀ := HomotopyCategory.objEquiv z
  have hObj : (mapHomotopyCategory r₁).obj ((mapHomotopyCategory i).obj z) =
      (mapHomotopyCategory r).obj z := by
    apply HomotopyCategory.objEquiv.injective
    exact ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌)) z₀
  let e' := (mapHomotopyCategory r₁).preimageIso (eqToIso hObj ≪≫ e)
  have hIso := (mapHomotopyCategory C₁.ι).mapIso e'
  have hObj' : (mapHomotopyCategory C₁.ι).obj ((mapHomotopyCategory i).obj z) =
      HomotopyCategory.mk z₀.val := by
    apply HomotopyCategory.objEquiv.injective
    exact ConcreteCategory.congr_hom (congr_app hi (op ⦋0⦌)) z₀
  exact (cartesianObjects S q).prop_of_iso (eqToIso hObj'.symm ≪≫ hIso)
    ((mem_fullSubcategory_obj_zero _ _).1 z₀.property)

/-- The restriction between the printed Cartesian transformation categories
is a categorical equivalence exactly when the apex descent condition holds. -/
theorem categoricalEquivalences_cartesianRestriction_iff_descends [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (hp : IsCartesianFibration (arrowEndpoint X 1)) (hS : IsPullbackStableArrowClass S)
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniversal : HasUniversalColimitsOfShape K X) :
    categoricalEquivalences (cartesianRestriction (S := S) baseι q) ↔ Descends S q := by
  let p := arrowEndpoint X 1
  let : InnerFibration p := hp.innerFibration
  let : (transformations q).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p q
  let : (transformations (baseι ≫ q)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  let : (cartesianTransformations S q : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  let : (cartesianTransformations S (baseι ≫ q) : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  constructor
  · intro h
    let r := cartesianRestriction (S := S) baseι q
    let : (mapHomotopyCategory r).IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences r h).isEquivalence_mapHomotopyCategory
    exact descends_of_essSurj_cartesianRestriction q hq hp hS hColimits hUniversal inferInstance
  · intro h
    have heq := (descends_iff_subcomplex_eq q hq hp hColimits hUniversal).1 h
    have ht := trivialKanFibrations_colimitSourceRestriction (S := S) q hq hp hColimits
    let i := (Subcomplex.eqToIso heq).hom
    have hi : i ≫ (colimitSourceTransformations S q).ι = (cartesianTransformations S q).ι := by
      generalize colimitSourceTransformations S q = C₁ at heq ⊢
      subst C₁
      exact Category.id_comp _
    have hr : i ≫ colimitSourceRestriction q = cartesianRestriction baseι q := by
      apply (cancel_mono (cartesianTransformations S (baseι ≫ q)).ι).1
      rw [Category.assoc, colimitSourceRestriction_ι, ← Category.assoc, hi, cartesianRestriction_ι]
      rfl
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at ht
    rw [← hr]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso i)
      (SSet.categoricalEquivalence_of_rlp_monomorphisms ht)

private theorem essSurj_of_equivalenceCoreMap {A D : SSet.{u}} [A.Quasicategory]
    [D.Quasicategory] {f : A ⟶ D}
    (hf : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse (equivalenceCoreMap f)) :
    (mapHomotopyCategory f).EssSurj := by
  open LeanFormalizations.Quasicategories in
  let F := hoFunctor ⋙ isomorphismClasses
  have hD := LeanFormalizations.Quasicategories.bijective_hoIsoClasses_equivalenceCore_inclusion D
  let : (equivalenceCore A : SSet.{u}).KanComplex := kanComplex_equivalenceCore A
  let : (equivalenceCore D : SSet.{u}).KanComplex := kanComplex_equivalenceCore D
  have hK := LeanFormalizations.Quasicategories.bijective_hoIsoClasses_of_kanHomotopyInverse hf
  have hn : F.map (equivalenceCore A).ι ≫ F.map f =
      F.map (equivalenceCoreMap f) ≫ F.map (equivalenceCore D).ι := by
    rw [← F.map_comp, ← F.map_comp, equivalenceCoreMap_ι]
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨y', hy⟩ := hD.2 (Quotient.mk _ y)
  obtain ⟨x', hx⟩ := hK.2 y'
  have h := ConcreteCategory.congr_hom hn x'
  change F.map f (F.map (equivalenceCore A).ι x') =
    F.map (equivalenceCore D).ι (F.map (equivalenceCoreMap f) x') at h
  rw [hx, hy] at h
  obtain ⟨x, he⟩ : ∃ x : A.HomotopyCategory,
      Quotient.mk _ x = F.map (equivalenceCore A).ι x' :=
    Quotient.exists_rep _
  rw [← he] at h
  exact ⟨x, Quotient.exact h⟩

/-- Restriction on sections of the actual right fibration of pullback squares
detects descent on the apex of the original cone. -/
theorem hasSimplicialHomotopyInverse_pullbackSectionRestriction_iff_descends [X.Quasicategory]
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (hq : IsColimitDiagram q)
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniversal : HasUniversalColimitsOfShape K X) :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
        (sectionSpaceRestriction baseι (arrowClassPullbackTarget S) q) ↔ Descends S q := by
  let hp := isCartesianFibration_arrowTarget_iff_cospanLimits.2 hX
  let p := arrowEndpoint X 1
  let : InnerFibration p := hp.innerFibration
  let : (transformations q).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p q
  let : (transformations (baseι ≫ q)).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration p _
  let : (cartesianTransformations S q : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  let : (cartesianTransformations S (baseι ≫ q) : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  let a := pullbackSectionsCoreIso q hS hX
  let b := pullbackSectionsCoreIso (baseι ≫ q) hS hX
  let r := cartesianRestriction (S := S) baseι q
  let s := sectionSpaceRestriction baseι (arrowClassPullbackTarget S) q
  have h : s ≫ b.hom = a.hom ≫ equivalenceCoreMap r :=
    pullbackSectionsCoreIso_restriction baseι q hS hX
  refine ⟨fun hs ↦ ?_, fun hd ↦ ?_⟩
  · exact descends_of_essSurj_cartesianRestriction q hq hp hS hColimits hUniversal
      (essSurj_of_equivalenceCoreMap
        (hasSimplicialHomotopyInverse_of_arrowIso a b h hs))
  · have hr := (categoricalEquivalences_cartesianRestriction_iff_descends
      q hq hp hS hColimits hUniversal).2 hd
    apply hasSimplicialHomotopyInverse_of_arrowIso a.symm b.symm
    · change equivalenceCoreMap r ≫ b.inv = a.inv ≫ s
      apply (cancel_mono b.hom).1
      rw [Category.assoc, b.inv_hom_id, Category.comp_id, Category.assoc, h,
        a.inv_hom_id_assoc]
    · exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hr

/-- Clauses (2) and (3) of HTT Lemma 6.1.3.5 for the supplied original space
classifier. The colimit condition uses its literal composite with the lifted
original cone. The descent condition uses the original apex edge in `X`. -/
theorem isColimitDiagram_rightClassifier_iff_descends [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniversal : HasUniversalColimitsOfShape K X)
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ spaces.{max u v}.op)
    (hf : RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{max u v + 1, u}).map (arrowClassPullbackTarget S)) f) :
    IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f) ↔ Descends S q :=
  (isColimitDiagram_iff_classifiedRightSectionRestriction_native.{u, v}
    (arrowClassPullbackTarget S)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_arrowClassPullbackTarget hS hX))
    q f hf).trans
      (hasSimplicialHomotopyInverse_pullbackSectionRestriction_iff_descends
        q hq hS hX hColimits hUniversal)

/-- The marked universal diagram pulled back along the supplied categorical
classifier, using the Book comparison with the ambient opposite category. -/
def categoricalClassifierPullback
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ catInfinity.{max u v}.op) :
    MarkedSSetOver ((SSet.uliftFunctor.{max u v + 1, u}).obj X) :=
  (Over.pullback (MarkedSSet.sharp.map (f ≫ catInfinity.oppositeIso.hom))).obj
    ambientMarkedUniversalProjection

/-- Restricting the original categorical classifier to the given cone
pulls the marked universal diagram back along the literal composite.
The limit test for this pullback is the remaining comparison from
HTT Proposition 3.3.3.1. -/
def categoricalClassifierPullback_coneIso
    (q : simplicialRightCone K ⟶ X)
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ catInfinity.{max u v}.op) :
    (Over.pullback (MarkedSSet.sharp.map (uliftRightConeDiagram.{u, max u v + 1} q))).obj
        (categoricalClassifierPullback f) ≅
      (Over.pullback (MarkedSSet.sharp.map
        ((uliftRightConeDiagram.{u, max u v + 1} q ≫ f) ≫ catInfinity.oppositeIso.hom))).obj
        ambientMarkedUniversalProjection := by
  let q' := uliftRightConeDiagram.{u, max u v + 1} q
  let U := ambientMarkedUniversalProjection.{max u v}
  let e := catInfinity.oppositeIso.{max u v}.hom
  let a := MarkedSSet.sharp.map q'
  let b := MarkedSSet.sharp.map (f ≫ e)
  have w : MarkedSSet.sharp.map ((q' ≫ f) ≫ e) = a ≫ b := by
    rw [Category.assoc, Functor.map_comp]
  change (Over.pullback a).obj ((Over.pullback b).obj U) ≅ _
  rw [w]
  exact ((Over.pullbackComp a b).app U).symm

/-- The equivalence test on the actual marked Cartesian section restriction
is the descent test on the original apex edge. -/
theorem categoricalEquivalences_markedRestriction_iff_descends [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniversal : HasUniversalColimitsOfShape K X) :
    categoricalEquivalences (MarkedSSet.flatMapOverPrecomp (markedDiagramRestriction baseι q)
      (markedArrowClass S (isCartesianFibration_arrowClassTarget hS hX))) ↔ Descends S q := by
  rw [← categoricalEquivalences.cancel_right_of_respectsIso _ (cartesianSectionsIso (baseι ≫ q) hS hX).hom,
    cartesianSectionsIso_restriction, categoricalEquivalences.cancel_left_of_respectsIso]
  exact categoricalEquivalences_cartesianRestriction_iff_descends q hq
    (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hX) hS hColimits hUniversal

/-- The categorical section-limit comparison needed from HTT Proposition
3.3.3.1. It connects the supplied categorical classifier on the given cone
to the marked Cartesian sections of the original restricted arrow fibration. -/
def CartesianClassifierSectionCriterion [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X)
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ catInfinity.{max u v}.op)
    (hp : IsCartesianFibration (arrowClassTarget S)) : Prop :=
  IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f) ↔
    categoricalEquivalences (MarkedSSet.flatMapOverPrecomp (markedDiagramRestriction baseι q)
      (markedArrowClass S hp))

/-- The three original conditions of HTT Lemma 6.1.3.5, reduced to the categorical
section-limit comparison in HTT Proposition 3.3.3.1. The space classifier and
the Cartesian section equivalences are evaluated on the same given cone. -/
theorem tfae_of_cartesianClassifierSectionCriterion [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniversal : HasUniversalColimitsOfShape K X)
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ catInfinity.{max u v}.op)
    (f' : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ spaces.{max u v}.op)
    (hf : CartesianClassifierSectionCriterion q f (isCartesianFibration_arrowClassTarget hS hX))
    (hf' : RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{max u v + 1, u}).map (arrowClassPullbackTarget S)) f') :
    List.TFAE [IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f),
      IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f'), Descends S q] := by
  tfae_have 1 ↔ 3 := hf.trans (categoricalEquivalences_markedRestriction_iff_descends
    q hq hS hX hColimits hUniversal)
  tfae_have 2 ↔ 3 := isColimitDiagram_rightClassifier_iff_descends q hq hS hX hColimits hUniversal f' hf'
  tfae_finish

end
end ArrowClassColimitDescent
end HigherToposTheory
