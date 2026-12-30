module

public import HigherToposTheory.Chapter5.IndAmbientArrows
public import HigherToposTheory.Chapter5.IndUniversalPropertyFixedAmbient
public import HigherToposTheory.Chapter5.IndObjectsCharacterization
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter4.SpacesColimitExistence
import all HigherToposTheory.Chapter5.IndUniversalPropertyFixedAmbient
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
import all HigherToposTheory.Chapter5.ColimitArrowFamilyRecognition
import all HigherToposTheory.Chapter5.PrintedRepresentableArrowColimits
import all HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter4.GeometricUniverseLift
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# The original Ind-category in a larger ambient universe

The presheaf values defining Ind stay in the original universe. The model,
Yoneda map, and evaluated comma cones lift together, with the same smallness
bound and the same regular cardinal.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.PresheafArrowColimit
open LeanFormalizations.Quasicategories (sectionSpace sectionSpaceRestriction)
open HigherToposTheory.PointwiseKanExtension
open scoped CategoryTheory.Prod Simplicial

universe u v w b

namespace HigherToposTheory.IndAmbient

noncomputable section

open IndUniversalProperty

/-- Every degreewise `u`-small, `κ`-filtered diagram in the ambient target
admits an actual colimit cone. -/
@[expose] def AdmitsColimits (D : SSet.{b}) (κ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{b}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ → ∀ d : K ⟶ D,
    ∃ c : simplicialRightCone K ⟶ D, simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c

/-- The functor sends each supplied small filtered colimit cone to a colimit cone. -/
@[expose] def PreservesColimits {B D : SSet.{b}} (f : B ⟶ D) (κ : Cardinal.{v}) : Prop :=
  ∀ {K : SSet.{b}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
    ∀ c : simplicialRightCone K ⟶ B, IsColimitDiagram c → IsColimitDiagram (c ≫ f)

/-- The concrete large-space target admits all the prescribed small colimits. -/
theorem admitsColimits_largeSpaces (κ : Cardinal.{v}) :
    AdmitsColimits.{u,v,u + 2} largeSpaces.{u} κ := by
  intro K _ _ d
  let : FunctorToTypes.Small.{u + 1} K := fun e ↦ by
    let : Small.{u} (K.obj e) := ‹FunctorToTypes.Small.{u} K› e
    exact Small.mk' ((equivShrink.{u} (K.obj e)).trans Equiv.ulift.{u + 1,u}.symm)
  exact exists_colimitDiagram_spaces d

variable {A : SSet.{u}} [A.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)

/-- The original Ind-category viewed in the common ambient universe. -/
abbrev ambientInd (A : SSet.{u}) (κ : Cardinal.{v}) : SSet.{max (u + 1) w} :=
  lift.{u + 1, w}.obj (indObjects A κ : SSet.{u + 1})

/-- The domain of the original Yoneda map in the common ambient universe. -/
abbrev ambientSource (A : SSet.{u}) : SSet.{max (u + 1) w} :=
  lift.{u + 1, w}.obj (SSet.uliftFunctor.{u + 1, u}.obj A)

/-- Universe lift of the literal Yoneda corestriction into the original Ind-category. -/
abbrev ambientYoneda : ambientSource.{u,w} A ⟶ ambientInd.{u,v,w} A κ :=
  lift.{u + 1, w}.map (printedIndYoneda A hκ)

/-- The actual comma simplicial set in the common ambient universe. -/
abbrev ambientComma (x : (ambientInd.{u,v,w} A κ) _⦋0⦌) :=
  relativeLink (ambientYoneda hκ) (SSet.const x : Δ[0] ⟶ _)

/-- The actual ambient comma index compared with the lift of the original density index. -/
def densityToAmbientComma (x : (indObjects A κ : SSet.{u + 1}) _⦋0⦌) :
    lift.{u + 1,w}.obj (printedYonedaDensityIndex A x.val) ≅
      ambientComma.{u,v,w} hκ (ULift.up x) := by
  letI := isIso_commaToDensity hκ x
  letI := isIso_liftComma.{u + 1,w} (printedIndYoneda A hκ) x
  exact lift.mapIso (asIso (commaToDensity hκ x)).symm ≪≫
    asIso (liftComma (printedIndYoneda A hκ) x)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem densityToAmbientComma_projection (x : (indObjects A κ : SSet.{u + 1}) _⦋0⦌) :
    (densityToAmbientComma.{u,v,w} hκ x).hom ≫
        linkProjection (ambientYoneda hκ) (SSet.const (ULift.up x) : Δ[0] ⟶ _) =
      lift.{u+1,w}.map (printedYonedaDensityProjection A x.val) := by
  let := isIso_commaToDensity hκ x
  change lift.{u + 1,w}.map (inv (commaToDensity hκ x)) ≫
    liftComma (printedIndYoneda A hκ) x ≫ _ = _
  rw [liftComma_projection, ← Functor.map_comp]
  have h : inv (commaToDensity hκ x) ≫ linkProjection (printedIndYoneda A hκ) (SSet.const x : Δ[0] ⟶ _) =
      printedYonedaDensityProjection A x.val := by
    apply (cancel_epi (commaToDensity hκ x)).1
    rw [IsIso.hom_inv_id_assoc]
    exact ((linkPostcomp_projection _ _).trans (Category.comp_id _)).symm
  rw [h]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the lifted presheaf category, the actual Ind comma cone, reindexed
by the density comparison, is the lift of the original density evaluation. -/
theorem densityToAmbientComma_evaluation (x : (indObjects A κ : SSet.{u + 1}) _⦋0⦌) :
    simplicialJoinBifunctor.map ((densityToAmbientComma.{u,v,w} hκ x).hom ×ₘ 𝟙 Δ[0]) ≫
      linkEvaluation (ambientYoneda.{u,v,w} (A := A) hκ)
        (SSet.const (ULift.up x) : Δ[0] ⟶ ambientInd.{u,v,w} A κ) ≫
      lift.{u + 1,w}.map (indObjects A κ).ι =
    liftCone.{u + 1,w} (printedYonedaDensityCone A x.val) := by
  let F := lift.{u + 1,w}
  let m := commaToDensity hκ x
  let n := liftComma.{u + 1,w} (printedIndYoneda A hκ) x
  let z : (Δ[0] : SSet.{u + 1}) ⟶ (indObjects A κ : SSet.{u + 1}) := SSet.const x
  let c := linkEvaluation (printedIndYoneda A hκ) z
  let ι := (indObjects A κ).ι
  let := isIso_commaToDensity hκ x
  have hm : simplicialJoinBifunctor.map (m ×ₘ 𝟙 Δ[0]) ≫ printedYonedaDensityCone A x.val = c ≫ ι :=
    linkPostcomp_evaluation
      ((printedIndYoneda_ι A hκ).trans (Category.id_comp _).symm) (SSet.const_comp x ι)
  have h : simplicialJoinBifunctor.map (inv m ×ₘ 𝟙 Δ[0]) ≫ c ≫ ι =
        printedYonedaDensityCone A x.val := by
    rw [← hm, ← Category.assoc, ← Functor.map_comp, prod_comp, IsIso.inv_hom_id, Category.id_comp,
      ← prod_id]
    exact (congrArg (fun k ↦ k ≫ printedYonedaDensityCone A x.val)
      (simplicialJoinBifunctor.map_id (printedYonedaDensityIndex A x.val, (Δ[0] : SSet.{u + 1})))).trans
      (Category.id_comp _)
  have hn : (F.map (inv m) ≫ n) ×ₘ 𝟙 Δ[0] =
      (F.map (inv m) ×ₘ 𝟙 Δ[0]) ≫ (n ×ₘ 𝟙 Δ[0]) := by rw [prod_comp, Category.comp_id]
  change simplicialJoinBifunctor.map ((F.map (inv m) ≫ n) ×ₘ 𝟙 Δ[0]) ≫ _ ≫ F.map ι = _
  rw [hn, Functor.map_comp, Category.assoc, liftComma_evaluation_assoc, liftCone_naturality_assoc]
  rw [← h]
  unfold liftCone
  rw [Category.assoc, ← Functor.map_comp, Category.assoc]

/-- The ambient comma index is degreewise small at the original bound. -/
theorem ambientComma_small (x : (ambientInd.{u,v,w} A κ) _⦋0⦌) :
    FunctorToTypes.Small.{u} (ambientComma hκ x) := by
  obtain ⟨x, rfl⟩ := ULift.up_surjective x
  let := commaIndex_small hκ x
  let := small_lift.{u + 1,w,u} (commaIndex hκ x)
  let := isIso_liftComma.{u + 1,w} (printedIndYoneda A hκ) x
  intro d
  exact small_of_injective ((asIso (liftComma.{u + 1,w} (printedIndYoneda A hκ) x)).app d).symm.toEquiv.injective

/-- The comma index keeps the independently universed filter cardinal. -/
theorem ambientComma_filtered (x : (ambientInd.{u,v,w} A κ) _⦋0⦌) :
    IsKappaFiltered (ambientComma hκ x) κ := by
  obtain ⟨x, rfl⟩ := ULift.up_surjective x
  let := isIso_liftComma.{u + 1,w} (printedIndYoneda A hκ) x
  exact (isKappaFiltered_iff_of_iso (asIso (liftComma.{u + 1,w} (printedIndYoneda A hκ) x)) κ).1
    ((isKappaFiltered_iff_shared _ κ).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff _ κ).2
        ((isKappaFiltered_iff_shared _ κ).1 (commaIndex_filtered hκ x))))

set_option backward.isDefEq.respectTransparency false in
/-- The actual ambient comma evaluation is a colimit cone in the lifted Ind-category. -/
theorem isColimitDiagram_ambientComma (x : (ambientInd.{u,v,w} A κ) _⦋0⦌) :
    IsColimitDiagram (linkEvaluation (ambientYoneda hκ) (SSet.const x : Δ[0] ⟶ _)) := by
  obtain ⟨x, rfl⟩ := ULift.up_surjective x
  let := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff
    (indObjects A κ : SSet.{u + 1})).2 inferInstance
  let := isIso_liftComma.{u + 1,w} (printedIndYoneda A hκ) x
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso (liftComma.{u + 1,w}
    (printedIndYoneda A hκ) x)) _).2
  rw [liftComma_evaluation]
  exact (isColimitDiagram_liftCone_iff.{u + 1,w} _).2 (isColimitDiagram_comma hκ x)

/-- The actual ambient comma evaluation ends at the specified original apex. -/
@[reassoc]
theorem ambientComma_apex (x : (ambientInd.{u,v,w} A κ) _⦋0⦌) :
    simplicialRightConePoint.app (ambientComma hκ x) ≫
        linkEvaluation (ambientYoneda hκ) (SSet.const x : Δ[0] ⟶ _) = SSet.const x :=
  linkEvaluation_inr ..

/-- Preservation of the supplied small colimit cones implies the pointwise
condition on the actual ambient Yoneda comma evaluations. -/
theorem isColimitDiagram_ambientComma_comp_of_preserves
    {D : SSet.{max (u + 1) w}} {f : ambientInd.{u,v,w} A κ ⟶ D}
    (hf : PreservesColimits.{u,v,max (u + 1) w} f κ)
    (x : (ambientInd.{u,v,w} A κ) _⦋0⦌) :
    IsColimitDiagram (linkEvaluation (ambientYoneda hκ) (SSet.const x : Δ[0] ⟶ _) ≫ f) := by
  let := ambientComma_small hκ x
  exact hf (ambientComma_filtered hκ x) _ (isColimitDiagram_ambientComma hκ x)


/-- The full essential image from the original ambient, viewed as a vertex
predicate in the lifted Ind-category. -/
abbrev ambientRepresentativeVertices :
    ObjectProperty (ambientInd.{u,v,w} A κ).HomotopyCategory :=
  fun y ↦ representativeVertices A hκ
    (SSet.HomotopyCategory.mk (SSet.HomotopyCategory.objEquiv y).down)

/-- The full subcategory on the lifted original representable vertices. -/
abbrev ambientRepresentables :=
  fullSubcategory (ambientInd.{u,v,w} A κ) (ambientRepresentativeVertices.{u,v,w} (A := A) hκ)

/-- The lifted full subcategory identifies with the full subcategory of
the lifted model, over that model. -/
def liftRepresentablesIso :
    lift.{u + 1,w}.obj (representables A hκ : SSet.{u + 1}) ≅
      (ambientRepresentables.{u,v,w} (A := A) hκ : SSet.{max (u + 1) w}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

@[reassoc]
theorem liftRepresentablesIso_inclusion :
    (liftRepresentablesIso.{u,v,w} (A := A) hκ).hom ≫ (ambientRepresentables (A := A) hκ).ι =
      lift.map (representables A hκ).ι := by
  apply SSet.hom_ext
  intro d
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- Factor the lifted original Yoneda corestriction through its lifted full image. -/
def ambientToRepresentables :
    ambientSource.{u,w} A ⟶ (ambientRepresentables.{u,v,w} (A := A) hκ : SSet.{max (u + 1) w}) :=
  lift.map (toRepresentables hκ) ≫ (liftRepresentablesIso (A := A) hκ).hom

theorem ambientToRepresentables_inclusion :
    ambientToRepresentables.{u,v,w} (A := A) hκ ≫ (ambientRepresentables (A := A) hκ).ι = ambientYoneda hκ := by
  rw [ambientToRepresentables, Category.assoc, liftRepresentablesIso_inclusion, ← Functor.map_comp,
    toRepresentables_ι]

private theorem categoricalEquivalences_ambientToRepresentables :
    SSet.categoricalEquivalences (ambientToRepresentables.{u,v,w} (A := A) hκ) := by
  let : (SSet.uliftFunctor.{u + 1,u}.obj A).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff A).2 inferInstance
  exact SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map (categoricalEquivalences_toRepresentables (A := A) hκ))
    (SSet.categoricalEquivalences.of_isIso (liftRepresentablesIso (A := A) hκ).hom)

omit [A.Quasicategory] in
private theorem ambientInd_quasicategory : (ambientInd.{u,v,w} A κ).Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff
    (indObjects A κ : SSet.{u + 1})).2 inferInstance

private abbrev ambientCommaToFull (x : (ambientInd.{u,v,w} A κ) _⦋0⦌) :
    ambientComma hκ x ⟶ relativeLink (ambientRepresentables.{u,v,w} (A := A) hκ).ι (SSet.const x : Δ[0] ⟶ _) :=
  linkPostcomp (g := 𝟙 _) ((Category.comp_id _).trans (ambientToRepresentables_inclusion (A := A) hκ).symm)
    (Category.comp_id (SSet.const x))

set_option backward.isDefEq.respectTransparency false in
private theorem cofinal_ambientCommaToFull (x : (ambientInd.{u,v,w} A κ) _⦋0⦌) :
    IsCofinal (ambientCommaToFull hκ x) := by
  let := ambientInd_quasicategory.{u,v,w} (A := A) (κ := κ)
  let : (ambientRepresentables.{u,v,w} (A := A) hκ : SSet.{max (u + 1) w}).Quasicategory :=
    quasicategory_fullSubcategory (ambientRepresentativeVertices (A := A) hκ)
  exact isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_linkPostcomp_over_identity _ _
        (ambientToRepresentables_inclusion (A := A) hκ).symm
        (categoricalEquivalences_ambientToRepresentables (A := A) hκ) _))

set_option backward.isDefEq.respectTransparency false in
/-- The actual comma cone tested on the lifted full image is colimiting
exactly when its restriction to the lifted original Yoneda comma index is. -/
theorem isPointwiseLeftKan_iff_ambientComma
    {D : SSet.{max (u + 1) w}} [D.Quasicategory] (f : ambientInd.{u,v,w} A κ ⟶ D) :
    FullInclusionKanExtension.IsPointwiseLeftKan (ambientRepresentativeVertices (A := A) hκ) f ↔
    ∀ x : (ambientInd.{u,v,w} A κ) _⦋0⦌,
      IsColimitDiagram (linkEvaluation (ambientYoneda hκ) (SSet.const x : Δ[0] ⟶ _) ≫ f) := by
  apply forall_congr'
  intro x
  have hx := SSet.yonedaEquiv_symm_zero x
  change IsColimitDiagram (linkEvaluation (ambientRepresentables (A := A) hκ).ι
    (SSet.yonedaEquiv.symm x) ≫ f) ↔ _
  rw [hx]
  refine (isColimitDiagram_restrict_iff (cofinal_ambientCommaToFull hκ x) _).trans ?_
  rw [← Category.assoc]
  rw [ambientCommaToFull, linkPostcomp_evaluation, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem ambient_hasPointwiseExtensions
    {D : SSet.{max (u + 1) w}} [D.Quasicategory] (hD : AdmitsColimits.{u,v,max (u + 1) w} D κ) :
    HasPointwiseExtensions (ambientRepresentativeVertices.{u,v,w} (A := A) hκ) (terminal.from D)
      (terminal.from (ambientInd.{u,v,w} A κ)) := by
  let P := ambientRepresentativeVertices.{u,v,w} (A := A) hκ
  let i := (ambientRepresentables.{u,v,w} (A := A) hκ).ι
  let p := terminal.from D
  let G := terminal.from (ambientInd.{u,v,w} A κ)
  let := ambientInd_quasicategory.{u,v,w} (A := A) (κ := κ)
  let : (⊤_ SSet.{max (u + 1) w}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  intro f hf
  apply (exists_pointwiseRelativeLeftKanExtension_iff P f p G (categoricalFibrations_terminal D) hf).2
  intro x
  let aux (z : (Δ[0] : SSet.{max (u + 1) w}) ⟶ ambientInd.{u,v,w} A κ)
      (hz : z = SSet.const x) :
      ∃ c : simplicialRightCone (relativeLink i z) ⟶ D,
        simplicialRightConeDiagram.app (relativeLink i z) ≫ c = linkProjection i z ≫ f ∧
          IsColimitDiagram c := by
    subst z
    let m := ambientCommaToFull hκ x
    let := ambientComma_small hκ x
    obtain ⟨c, hc, hcol⟩ := hD (ambientComma_filtered hκ x)
      (m ≫ linkProjection i (SSet.const x) ≫ f)
    have hp : IsCocartesianFibration p := (isCocartesianFibration_iff_shared p).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isTerminal p terminalIsTerminal)
    obtain ⟨q, hq, _, hqc⟩ := exists_relativeColimit_of_isCofinal_of_isCocartesianFibration p hp
      (cofinal_ambientCommaToFull hκ x) (linkProjection i (SSet.const x) ≫ f)
      (terminal.from _) (terminalIsTerminal.hom_ext _ _)
      ⟨c, hc, terminalIsTerminal.hom_ext _ _, (isRelativeColimitDiagram_terminal_iff c).2 hcol⟩
    exact ⟨q, hq, (isRelativeColimitDiagram_terminal_iff q).1 hqc⟩
  obtain ⟨q, hq, hqc⟩ := aux _ (SSet.yonedaEquiv_symm_zero x)
  exact ⟨q, hq, terminalIsTerminal.hom_ext _ _, (FullInclusionKanExtension.absolute_iff_relative q).2 hqc⟩

/-- Strict extension from the lifted full essential image into a common-ambient
target with the original small filtered colimits. -/
theorem exists_isPointwiseLeftKan
    {D : SSet.{max (u + 1) w}} [D.Quasicategory] (hD : AdmitsColimits.{u,v,max (u + 1) w} D κ)
    (f₀ : (ambientRepresentables.{u,v,w} (A := A) hκ : SSet.{max (u + 1) w}) ⟶ D) :
    ∃ f : ambientInd.{u,v,w} A κ ⟶ D, (ambientRepresentables (A := A) hκ).ι ≫ f = f₀ ∧
      FullInclusionKanExtension.IsPointwiseLeftKan (ambientRepresentativeVertices (A := A) hκ) f := by
  obtain ⟨f, hf⟩ := ambient_hasPointwiseExtensions hκ hD f₀ (terminalIsTerminal.hom_ext _ _)
  exact ⟨f, hf.prefix_eq, fun x ↦ (FullInclusionKanExtension.absolute_iff_relative _).1 (hf.pointwise x)⟩

/-- An ambient functor preserving the prescribed small colimit cones is
pointwise left Kan along the lifted full essential image. -/
theorem isPointwiseLeftKan_of_preserves
    {D : SSet.{max (u + 1) w}} [D.Quasicategory] {f : ambientInd.{u,v,w} A κ ⟶ D}
    (hf : PreservesColimits.{u,v,max (u + 1) w} f κ) :
    FullInclusionKanExtension.IsPointwiseLeftKan (ambientRepresentativeVertices (A := A) hκ) f :=
  (isPointwiseLeftKan_iff_ambientComma hκ f).2 (isColimitDiagram_ambientComma_comp_of_preserves hκ hf)

open LeanFormalizations.Quasicategories in
set_option backward.isDefEq.respectTransparency false in
private theorem geometric_yonedaFixedSource {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hK : HigherToposTheory.IsKappaFiltered K κ)
    (q : simplicialRightCone K ⟶ (indObjects A κ : SSet.{u + 1})) (hq : IsColimitDiagram q)
    (a : A _⦋0⦌) :
    simplicialGeometricWeakEquivalences (pullback.fst
      (pullback.snd (fixedSourceArrowsTarget (printedIndYonedaVertex hκ a)) q)
      (simplicialRightConeDiagram.app K)) := by
  let p := fixedSourceArrowsTarget (printedIndYonedaVertex hκ a)
  let j := simplicialRightConeDiagram.app K
  let ev := printedIndEvaluation κ a
  let T := Over.mk pointedSpacesProjection.{u}
  have hz : LeftFibrationCovariantZigzag ((Over.pullback q).obj (Over.mk p))
      ((Over.pullback (q ≫ ev)).obj T) :=
    Relation.EqvGen.trans _ _ _ (zigzag_pullback q (fixedSource_classifiedBy_indEvaluation hκ a))
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp q ev).app T).symm
        (leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection))
  have hi := hz.geometric_restriction_iff j
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hi
  exact hi.2 (geometric_pointedBaseInclusion_of_isColimitDiagram _
    (isColimitDiagram_printedIndEvaluation hK q hq a))

open LeanFormalizations.Quasicategories in
set_option backward.isDefEq.respectTransparency false in
private theorem contravariant_ambientYonedaArrowFamilyRestriction
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : HigherToposTheory.IsKappaFiltered K κ)
    (q : simplicialRightCone K ⟶ (indObjects A κ : SSet.{u + 1})) (hq : IsColimitDiagram q) :
    contravariantHEquivalences _ (arrowFamilyRestriction (ambientYoneda.{u,v,w} (A := A) hκ)
      (liftCone.{u + 1,w} q) (simplicialRightConeDiagram.app _)) := by
  let i := ambientYoneda.{u,v,w} (A := A) hκ
  let Q := liftCone.{u + 1,w} q
  let j := simplicialRightConeDiagram.app (lift.{u + 1,w}.obj K)
  let := ambientInd_quasicategory.{u,v,w} (A := A) (κ := κ)
  let : (ambientSource.{u,w} A).Quasicategory := (quasicategory_ulift_iff _).2
    ((quasicategory_ulift_iff A).2 inferInstance)
  apply contravariant_arrowFamilyRestriction_of_fibers
  intro r
  let a : A _⦋0⦌ := r.down.down
  let y := printedIndYonedaVertex hκ a
  let vert : (Δ[0] : SSet.{max (u + 1) w}) ⟶ ambientSource.{u,w} A := SSet.const r
  have hv : vert ≫ i = SSet.const (ULift.up y) := SSet.const_comp r i
  let p := fixedSourceArrowsTarget (X := ambientInd.{u,v,w} A κ) (ULift.up y)
  let e := (isPullback_fiberFixedSource (q := Q) vert hv).isoPullback
  let e' := (isPullback_fiberFixedSource (q := j ≫ Q) vert hv).isoPullback
  let m := ((Over.pullback vert).map (arrowFamilyRestriction i Q j)).left
  let n := ((Over.pullback p).map (Over.homMk j rfl : Over.mk (j ≫ Q) ⟶ Over.mk Q)).left
  have he : m ≫ e.hom = e'.hom ≫ n := fiberFixedSource_iso_naturality vert hv j
  change simplicialGeometricWeakEquivalences m
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso m e.hom, he,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact (geometric_rightConePullbackBaseInclusion_iff p Q).1
    (geometric_pullback_liftCone _ q p (liftFixedSourceIso y) (liftFixedSourceIso_target y)
      (geometric_yonedaFixedSource hκ hK q hq a))

open LeanFormalizations.Quasicategories in
set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_liftCone_comp_of_isPointwiseLeftKan
    {D : SSet.{max (u + 1) w}} [D.Quasicategory] {f : ambientInd.{u,v,w} A κ ⟶ D}
    (hf : FullInclusionKanExtension.IsPointwiseLeftKan (ambientRepresentativeVertices (A := A) hκ) f)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : HigherToposTheory.IsKappaFiltered K κ)
    (q : simplicialRightCone K ⟶ (indObjects A κ : SSet.{u + 1})) (hq : IsColimitDiagram q) :
    IsColimitDiagram (liftCone.{u + 1,w} q ≫ f) := by
  let i := ambientYoneda.{u,v,w} (A := A) hκ
  let Q := liftCone.{u + 1,w} q
  let j := simplicialRightConeDiagram.app (lift.{u + 1,w}.obj K)
  let T := simplicialRightCone (lift.{u + 1,w}.obj K)
  let := ambientInd_quasicategory.{u,v,w} (A := A) (κ := κ)
  apply (isColimitDiagram_iff_representableSectionRestriction _).2
  intro y
  let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)
  let z := Over.mk p
  have hz : rightFibrations p := (isRightFibration_iff_rightFibrations p).1
    (isRightFibration_simplicialOvercategoryProjection _)
  obtain ⟨L⟩ := nonempty_arrowFamilyCylinderLift i Q f z hz
  let π := arrowFamilyTarget i Q
  let W := (Over.pullback (Q ≫ f)).obj z
  let Z := arrowComparisonTarget i Q f z
  let m := L.comparison i Q f z
  have hm : RightFibrationPointwiseEquivalence m := by
    apply L.pointwiseEquivalence i Q f
    intro t
    let x := SSet.yonedaEquiv (t ≫ Q)
    have hx : t ≫ Q = SSet.const x :=
      (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero x)
    rw [hx]
    exact (isPointwiseLeftKan_iff_ambientComma hκ f).1 hf x
  have hW : rightFibrations W.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hz
  have hZ : rightFibrations Z.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hz
  have hDep := rightFibrations_dependentProduct_of_smooth π (isSmooth_arrowFamilyTarget i Q) hZ
  have hSec := ((rightFibrationPointwiseEquivalence_tfae m hW hDep).out 1 3).1 hm
  let k : Over.mk j ⟶ Over.mk (𝟙 T) := Over.homMk j (Category.comp_id _)
  let : Mono j := mono_simplicialJoinInl _ (Δ[0] : SSet.{max (u + 1) w})
  have hR := geometric_dependentSectionBase_of_contravariant i Q j (i ≫ f) z hz
    (contravariant_ambientYonedaArrowFamilyRestriction hκ hK q hq)
  have hW' := (geometric_sectionRestriction_iff_dependentProduct π Z W m hSec k).2 hR
  have hP := (geometric_sectionRestriction_iff_baseChange (Q ≫ f) k z).1 hW'
  let σ := sectionSpaceRestriction j p (Q ≫ f)
  let : (sectionSpace p (Q ≫ f)).KanComplex := sectionSpace_kanComplex_of_rightFibration p hz (Q ≫ f)
  let : (sectionSpace p (j ≫ Q ≫ f)).KanComplex := sectionSpace_kanComplex_of_rightFibration p hz (j ≫ Q ≫ f)
  change HasSimplicialHomotopyInverse σ
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan σ).1
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map σ).1
  change simplicialGeometricWeakEquivalences (sectionSpaceRestriction j p (𝟙 T ≫ Q ≫ f) ≫
    eqToHom _) at hP
  rw [simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso] at hP
  exact (congrArg (fun t : T ⟶ D ↦ simplicialGeometricWeakEquivalences
    (sectionSpaceRestriction j p t)) (Category.id_comp (Q ≫ f))).mp hP

set_option backward.isDefEq.respectTransparency false in
/-- An ambient pointwise extension preserves every supplied colimit cone
on a `κ`-filtered shape of the original size. -/
theorem preservesColimits_of_isPointwiseLeftKan
    {D : SSet.{max (u + 1) w}} [D.Quasicategory] {f : ambientInd.{u,v,w} A κ ⟶ D}
    (hf : FullInclusionKanExtension.IsPointwiseLeftKan (ambientRepresentativeVertices (A := A) hκ) f) :
    PreservesColimits.{u,v,max (u + 1) w} f κ := by
  intro K _ hK c hc
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := ‹FunctorToTypes.Small.{u} K› d
    exact Small.mk' ((equivShrink.{u} (K.obj d)).trans Equiv.ulift.{u + 1,u}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := shrinkLiftIso.{u + 1,w} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective (f := fun x ↦ (e.hom.app d) (ULift.up x))
      ((e.app d).toEquiv.injective.comp ULift.up_injective)
  have hJ : HigherToposTheory.IsKappaFiltered J κ :=
    (isKappaFiltered_iff_shared J κ).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff J κ).1
        ((isKappaFiltered_iff_shared _ κ).1 ((isKappaFiltered_iff_of_iso e κ).2 hK)))
  let t := simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0])
  let q := descendCone.{u + 1,w} (t ≫ c)
  let := ambientInd_quasicategory.{u,v,w} (A := A) (κ := κ)
  have hq : IsColimitDiagram q := by
    apply (isColimitDiagram_liftCone_iff.{u + 1,w} q).1
    rw [liftCone_descendCone]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) (c ≫ f)).2
  rw [← Category.assoc]
  change IsColimitDiagram ((t ≫ c) ≫ f)
  rw [← liftCone_descendCone.{u + 1,w} (t ≫ c)]
  exact isColimitDiagram_liftCone_comp_of_isPointwiseLeftKan hκ hf hJ q hq

/-- **HTT Lemma 5.3.5.8(2).** Pointwise extension along the full image of
the original Yoneda corestriction is equivalent to continuity at the original
smallness bound, in a common ambient. -/
theorem isPointwiseLeftKan_iff_preservesColimits
    {D : SSet.{max (u + 1) w}} [D.Quasicategory] (f : ambientInd.{u,v,w} A κ ⟶ D) :
    FullInclusionKanExtension.IsPointwiseLeftKan (ambientRepresentativeVertices (A := A) hκ) f ↔
      PreservesColimits.{u,v,max (u + 1) w} f κ :=
  ⟨preservesColimits_of_isPointwiseLeftKan hκ, isPointwiseLeftKan_of_preserves hκ⟩

omit [A.Quasicategory] in
/-- The full subcategory of continuous functors on the lifted original Ind-category. -/
def continuousFunctors (A : SSet.{u}) (κ : Cardinal.{v}) (D : SSet.{max (u + 1) w}) :
    ((ihom (ambientInd.{u,v,w} A κ)).obj D).Subcomplex :=
  fullSubcategory _ fun x ↦ PreservesColimits.{u,v,max (u + 1) w}
    ((functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x)) κ

omit [A.Quasicategory] in
@[simp]
theorem mem_continuousFunctors_obj_zero (A : SSet.{u}) (κ : Cardinal.{v}) (D : SSet.{max (u + 1) w})
    (f : ((ihom (ambientInd.{u,v,w} A κ)).obj D) _⦋0⦌) :
    f ∈ (continuousFunctors A κ D).obj (op ⦋0⦌) ↔
      PreservesColimits.{u,v,max (u + 1) w} ((functionSpaceVertexEquiv _ _).symm f) κ := by
  unfold continuousFunctors
  rw [mem_fullSubcategory_obj_zero]
  rfl

/-- Restriction is actual precomposition by the lifted original Yoneda map. -/
def yonedaRestriction (D : SSet.{max (u + 1) w}) :
    (continuousFunctors A κ D : SSet.{max (u + 1) w}) ⟶ (ihom (ambientSource.{u,w} A)).obj D :=
  (continuousFunctors A κ D).ι ≫ (pre (ambientYoneda hκ)).app D

theorem yonedaRestriction_eq (D : SSet.{max (u + 1) w}) :
    yonedaRestriction (A := A) hκ D =
      (continuousFunctors A κ D).ι ≫ (pre (ambientYoneda hκ)).app D := by
  unfold yonedaRestriction
  rfl

omit [A.Quasicategory] in
/-- Continuous postcomposition maps the full subcategories of continuous functors. -/
def continuousPostcomp (A : SSet.{u}) {κ : Cardinal.{v}} {D E : SSet.{max (u + 1) w}}
    {g : D ⟶ E} (hg : PreservesColimits.{u,v,max (u + 1) w} g κ) :
    (continuousFunctors A κ D : SSet.{max (u + 1) w}) ⟶
      (continuousFunctors A κ E : SSet.{max (u + 1) w}) :=
  Subcomplex.lift ((continuousFunctors A κ D).ι ≫ (ihom (ambientInd A κ)).map g) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let B := ambientInd.{u,v,w} A κ
    let f := (functionSpaceVertexEquiv B D).symm x.val
    change PreservesColimits.{u,v,max (u + 1) w}
      ((functionSpaceVertexEquiv B E).symm (((ihom B).map g).app (op ⦋0⦌) x.val)) κ
    have hfg : ((ihom B).map g).app (op ⦋0⦌) x.val = functionSpaceVertexEquiv B E (f ≫ g) := by
      rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    rw [hfg, Equiv.symm_apply_apply]
    have hx : PreservesColimits.{u,v,max (u + 1) w} f κ :=
      (mem_continuousFunctors_obj_zero A κ D x.val).1 x.property
    intro K _ hK c hc
    exact (congrArg (fun q : simplicialRightCone K ⟶ E ↦ IsColimitDiagram q)
      (Category.assoc c f g)).mp (hg hK (c ≫ f) (hx hK c hc)))

/-- Naturality of restriction is an equality of the actual simplicial maps. -/
theorem yonedaRestriction_naturality
    {D E : SSet.{max (u + 1) w}} {g : D ⟶ E} (hg : PreservesColimits.{u,v,max (u + 1) w} g κ) :
    continuousPostcomp A hg ≫ yonedaRestriction (A := A) hκ E =
      yonedaRestriction (A := A) hκ D ≫ (ihom (ambientSource.{u,w} A)).map g := by
  have hPost : continuousPostcomp A hg ≫ (continuousFunctors A κ E).ι =
      (continuousFunctors A κ D).ι ≫ (ihom (ambientInd A κ)).map g :=
    Subcomplex.lift_ι _ _
  rw [yonedaRestriction_eq, yonedaRestriction_eq, ← Category.assoc, hPost, Category.assoc,
    (pre (ambientYoneda hκ)).naturality, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.3.5.10.** Restriction along the original Yoneda
corestriction gives an equivalence from continuous Ind-functors to functors
out of the original small quasicategory in the common ambient. -/
theorem categoricalEquivalences_yonedaRestriction
    {D : SSet.{max (u + 1) w}} [D.Quasicategory] (hD : AdmitsColimits.{u,v,max (u + 1) w} D κ) :
    SSet.categoricalEquivalences (yonedaRestriction (A := A) hκ D) := by
  let B := ambientInd.{u,v,w} A κ
  let := ambientInd_quasicategory.{u,v,w} (A := A) (κ := κ)
  let P := ambientRepresentativeVertices.{u,v,w} (A := A) hκ
  let T := (⊤_ SSet.{max (u + 1) w})
  let p : D ⟶ T := terminal.from D
  let G : B ⟶ T := terminal.from B
  let i := (ambientRepresentables.{u,v,w} (A := A) hκ).ι
  let e := FullInclusionKanExtension.terminalSectionSpaceIso (D := D) G
  let e₀ := FullInclusionKanExtension.terminalSectionSpaceIso (D := D) (i ≫ G)
  let L := continuousFunctors A κ D
  let W := pointwiseExtensions P p G
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hp : SSet.categoricalFibrations p := categoricalFibrations_terminal D
  have hObj (x : (sectionSpace p G) _⦋0⦌) :
      x ∈ W.obj (op ⦋0⦌) ↔ e.hom.app (op ⦋0⦌) x ∈ L.obj (op ⦋0⦌) := by
    rw [mem_pointwiseExtensions_vertex]
    change _ ↔ _ ∈ (fullSubcategory _ _).obj _
    rw [mem_fullSubcategory_obj_zero]
    have hρ : e.hom.app (op ⦋0⦌) x =
        functionSpaceVertexEquiv B D (strictSectionVertexEquiv p G x).val :=
      (strictSectionVertex_projection p G x).symm
    change _ ↔ PreservesColimits.{u,v,max (u + 1) w}
      ((functionSpaceVertexEquiv B D).symm (e.hom.app (op ⦋0⦌) x)) κ
    rw [hρ, Equiv.symm_apply_apply]
    have hKan := isPointwiseLeftKan_iff_preservesColimits
      hκ (strictSectionVertexEquiv p G x).val
    exact ⟨fun hx ↦ hKan.1 fun z ↦ (FullInclusionKanExtension.absolute_iff_relative _).1 (hx.pointwise z),
      fun hx ↦ ⟨rfl, (strictSectionVertexEquiv p G x).property, fun z ↦
        (FullInclusionKanExtension.absolute_iff_relative _).2 (hKan.2 hx z)⟩⟩
  have hTo : SSet.Subcomplex.range (L.ι ≫ e.inv) ≤ W := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    apply (mem_fullSubcategory_obj_zero _ _).1
    apply (hObj _).2
    change e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x.val) ∈ L.obj (op ⦋0⦌)
    simpa only [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app,
      ConcreteCategory.id_apply] using x.property
  have hFrom : SSet.Subcomplex.range (W.ι ≫ e.hom) ≤ L := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    exact (mem_fullSubcategory_obj_zero _ (e.hom.app (op ⦋0⦌) x.val)).1 ((hObj x.val).1 x.property)
  let E : (L : SSet.{max (u + 1) w}) ≅ (W : SSet.{max (u + 1) w}) := {
    hom := SSet.Subcomplex.lift (L.ι ≫ e.inv) hTo
    inv := SSet.Subcomplex.lift (W.ι ≫ e.hom) hFrom
    hom_inv_id := (cancel_mono L.ι).1 (by
      simp only [Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp])
    inv_hom_id := (cancel_mono W.ι).1 (by
      simp only [Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]) }
  have hE : E.hom ≫ W.ι = L.ι ≫ e.inv := SSet.Subcomplex.lift_ι _ hTo
  let r := pointwiseRestriction P p G
  let Z := commaColimitDiagramsIso P p G (ambient_hasPointwiseExtensions (A := A) hκ hD)
  let j := ambientToRepresentables.{u,v,w} (A := A) hκ
  have hpre : SSet.categoricalEquivalences ((pre j).app D) :=
    (SSet.categoricalEquivalences_iff_pre j).1
      (categoricalEquivalences_ambientToRepresentables.{u,v,w} (A := A) hκ) D
  have hr : r ≫ Z.hom = W.ι ≫ sectionSpaceRestriction i p G := pointwiseRestriction_ι P p G
  have hre : sectionSpaceRestriction i p G ≫ e₀.hom = e.hom ≫ (pre i).app D :=
    pullback.lift_fst _ _ _
  have hRestriction : yonedaRestriction (A := A) hκ D = E.hom ≫ r ≫ Z.hom ≫ e₀.hom ≫ (pre j).app D := by
    change L.ι ≫ (pre (ambientYoneda (A := A) hκ)).app D = _
    rw [← Category.assoc r, hr, Category.assoc W.ι, ← Category.assoc (sectionSpaceRestriction i p G),
      hre, ← Category.assoc E.hom, hE]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← NatTrans.comp_app, ← pre_map, ambientToRepresentables_inclusion]
  rw [hRestriction]
  let : IsIso E.hom := ⟨⟨E.inv, E.hom_inv_id, E.inv_hom_id⟩⟩
  apply SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso E.hom)
  apply SSet.categoricalEquivalences.comp_mem
  · have hrTrivial := trivialKanFibrations_pointwiseRestriction P p G hp
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hrTrivial
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms hrTrivial
  apply SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso Z.hom)
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso e₀.hom) hpre

end

end HigherToposTheory.IndAmbient
