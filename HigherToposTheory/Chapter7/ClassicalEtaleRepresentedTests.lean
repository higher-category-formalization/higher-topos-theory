module

public import HigherToposTheory.Chapter7.EtaleClassicalPostnikovTests
import all HigherToposTheory.Chapter7.EtaleClassicalPostnikovTests
public import HigherToposTheory.Chapter7.ClassicalEtaleIndex
import all HigherToposTheory.Chapter7.ClassicalEtaleIndex
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import all HigherToposTheory.Chapter7.EtaleRefinementComponentHomotopies
import HigherToposTheory.Chapter1.KanJoyalLocalization

/-! Represented ordinary colimits on the existing actual classical étale quotient. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents SimplicialCopower VerdierClasses

noncomputable section

universe u
variable (X : Scheme.{u})

set_option backward.isDefEq.respectTransparency false

/-- Taking the actual scheme components of a relative cylinder gives the same map
in the homotopy category of spaces. -/
private theorem actualComponentClass_eq {U V : SimplicialObject X.Etale} {f g : U ⟶ V}
    (H : ActualRelativeHomotopy X f g) :
    toKanHomotopyCategory.map ((simplicialComponents X).map f) =
      toKanHomotopyCategory.map ((simplicialComponents X).map g) := by
  let F := components X
  let h := tensorToCopower (U ⋙ F) Δ[1] ≫ (componentsCopowerIso X U Δ[1]).hom ≫
    Functor.whiskerRight H.val F
  have endpoint (j : Fin 2) (k : U ⟶ V)
      (hk : SimplicialCopower.atVertex U (SSet.yonedaEquiv (stdSimplex.δ j)) ≫ H.val = k) :
      SimplicialCopower.atVertex (U ⋙ F) (SSet.yonedaEquiv (stdSimplex.δ j)) ≫
          (componentsCopowerIso X U Δ[1]).hom ≫ Functor.whiskerRight H.val F =
        (simplicialComponents X).map k := by
    rw [atVertex_comparison_assoc, ← Functor.whiskerRight_comp, hk]
    rfl
  have hH : SSet.Homotopy ((simplicialComponents X).map f) ((simplicialComponents X).map g) := by
    refine ⟨h, ?_, ?_, ?_⟩
    · change SSet.ι₀ ≫ h = _
      rw [show h = _ from rfl, ← Category.assoc, tensorToCopower_zero]
      exact endpoint 1 f H.property.1
    · change SSet.ι₁ ≫ h = _
      rw [show h = _ from rfl, ← Category.assoc, tensorToCopower_one]
      exact endpoint 0 g H.property.2
    · ext n ⟨⟨_, hx⟩, _⟩
      exact hx.elim
  exact map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun {_ _} _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi) hH

/-- The actual component functor descends through the fixed classical quotient. -/
public def classicalSchemesInHomotopyCategory : ClassicalIndex X ⥤ KanHomotopyCategory.{u} :=
  CategoryTheory.Quotient.lift (classicalHomotopy X)
    ((classicalStages X).ι ⋙ simplicialComponents X ⋙ toKanHomotopyCategory)
    (fun _ _ _ _ ⟨H⟩ ↦ actualComponentClass_eq X H)

/-- The two component functors agree on original refinement classes, using the same
actual scheme on each stage of the existing comparison. -/
public def classicalComponentsOnOriginal [IsLocallyNoetherian X] :
    classicalComparison X ⋙ classicalSchemesInHomotopyCategory X ≅
      schemeComponentsOnRefinementClasses X :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro a b f
    obtain ⟨r, hr⟩ := exists_strict_refinement X f
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    change (classicalSchemesInHomotopyCategory X).map (realizedMap X f) =
      componentClassMap X f
    rw [realizedMap_eq X f r hr, componentClassMap_eq X f r hr]
    rfl)

/-- The exact represented test diagram on the actual classical étale hypercovers. -/
public def actualClassicalRepresentedTests (Y : KanCat.{u}) : (ClassicalIndex X)ᵒᵖ ⥤ Type u :=
  (classicalSchemesInHomotopyCategory X).op ⋙ yoneda.obj (toKanHomotopyCategory.obj Y.obj)

/-- The classical test diagram restricts to the original connected affine represented tests. -/
public def actualClassicalRepresentedTestsRestriction [IsLocallyNoetherian X] (Y : KanCat.{u}) :
    connectedEtaleRepresentedTests X Y ≅
      (classicalComparison X).op ⋙ actualClassicalRepresentedTests X Y :=
  Functor.isoWhiskerRight
    (NatIso.op (classicalComponentsOnOriginal X) ≪≫
      Functor.opComp (classicalComparison X) (classicalSchemesInHomotopyCategory X))
    (yoneda.obj (toKanHomotopyCategory.obj Y.obj)) ≪≫ Functor.associator _ _ _

public instance actualClassicalRepresentedTests_hasColimit [IsLocallyNoetherian X] (Y : KanCat.{u}) :
    HasColimit (actualClassicalRepresentedTests X Y) := by
  let := classicalComparison_op_final X
  let : HasColimit ((classicalComparison X).op ⋙ actualClassicalRepresentedTests X Y) :=
    hasColimit_of_iso (actualClassicalRepresentedTestsRestriction X Y).symm
  exact Functor.Final.hasColimit_of_comp (classicalComparison X).op

/-- The actual ordinary colimit is computed by the connected affine stages, via the
existing final functor on opposite classes. -/
public def connectedToActualClassicalColimit [IsLocallyNoetherian X] (Y : KanCat.{u}) :
    colimit (connectedEtaleRepresentedTests X Y) ≅ colimit (actualClassicalRepresentedTests X Y) :=
  let := classicalComparison_op_final X
  HasColimit.isoOfNatIso (actualClassicalRepresentedTestsRestriction X Y) ≪≫
    Functor.Final.colimitIso (classicalComparison X).op _

/-- The colimit isomorphism carries the original represented test leg to the actual
classical colimit leg at the same realized stage. -/
public theorem connectedToActualClassicalColimit_leg [IsLocallyNoetherian X] (Y : KanCat.{u})
    (a : (OriginalIndex X)ᵒᵖ) :
    colimit.ι (connectedEtaleRepresentedTests X Y) a ≫ (connectedToActualClassicalColimit X Y).hom =
      (actualClassicalRepresentedTestsRestriction X Y).hom.app a ≫
        colimit.ι (actualClassicalRepresentedTests X Y) ((classicalComparison X).op.obj a) := by
  let := classicalComparison_op_final X
  change colimit.ι _ a ≫ colimMap (actualClassicalRepresentedTestsRestriction X Y).hom ≫
    (Functor.Final.colimitIso (classicalComparison X).op _).hom = _
  rw [ι_colimMap_assoc, Functor.Final.ι_colimitIso_hom]

/-- The ordinary colimit of homotopy classes represented by the actual classical scheme
components computes the literal anchored bounded Postnikov test. -/
public def actualClassicalColimitIsoPostnikov [IsLocallyNoetherian X] (Y : KanCat.{u})
    (h : ∃ n : ℤ, IsTruncatedObject n (spaces.ofKan Y)) :
    ULift.{u + 1} (colimit (actualClassicalRepresentedTests X Y)) ≅ boundedPostnikovWeakTest X Y h :=
  CategoryTheory.uliftFunctor.mapIso (connectedToActualClassicalColimit X Y).symm ≪≫
    connectedEtaleColimitIsoPostnikov X Y h

/-- Inserting a test at the actual classical realization of an original chart and
then comparing to the Postnikov test agrees with inserting at the original chart
and applying its Postnikov comparison. -/
public theorem actualClassicalColimitIsoPostnikov_leg [IsLocallyNoetherian X] (Y : KanCat.{u})
    (h : ∃ n : ℤ, IsTruncatedObject n (spaces.ofKan Y)) (a : (OriginalIndex X)ᵒᵖ)
    (c : (connectedEtaleRepresentedTests X Y).obj a) :
    (actualClassicalColimitIsoPostnikov X Y h).hom (ULift.up
      (colimit.ι (actualClassicalRepresentedTests X Y) ((classicalComparison X).op.obj a)
        ((actualClassicalRepresentedTestsRestriction X Y).hom.app a c))) =
    (connectedEtaleColimitIsoPostnikov X Y h).hom
      (ULift.up (colimit.ι (connectedEtaleRepresentedTests X Y) a c)) := by
  let e := connectedToActualClassicalColimit X Y
  let z := colimit.ι (connectedEtaleRepresentedTests X Y) a c
  have he := ConcreteCategory.congr_hom (connectedToActualClassicalColimit_leg X Y a) c
  have hd := ConcreteCategory.congr_hom e.hom_inv_id z
  exact (congrArg (fun v : colimit (actualClassicalRepresentedTests X Y) ↦
    (actualClassicalColimitIsoPostnikov X Y h).hom (ULift.up v)) he.symm).trans
    (congrArg (fun v : colimit (connectedEtaleRepresentedTests X Y) ↦
      (connectedEtaleColimitIsoPostnikov X Y h).hom (ULift.up v)) hd)

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
