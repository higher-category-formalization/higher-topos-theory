module

public import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
public import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.LeftExactLocalizations.SuppliedConeComparison
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Transporting existence of joined limits and colimits

A categorical equivalence of diagram categories supplies an isomorphism class
representative of the original diagram. The following transports recover actual
cones with exactly the desired base, including after a change of target.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Equivalent diagrams have the same colimit existence property. The resulting
cocone has the supplied second diagram as its base. -/
theorem exists_colimitDiagram_of_functionSpaceIsoClass_eq {K C : SSet.{u}} [C.Quasicategory]
    {p r : K ⟶ C} (h : functionSpaceIsoClass p = functionSpaceIsoClass r)
    {q : simplicialRightCone K ⟶ C} (hq : simplicialRightConeDiagram.app K ≫ q = p)
    (hc : IsColimitDiagram q) :
    ∃ c : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ c = r ∧
      IsColimitDiagram c := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  let e (x : coherentIso.{u} _⦋0⦌) : K ⟶ K ⊗ coherentIso := lift (𝟙 K) (SSet.const x)
  have he (x : coherentIso.{u} _⦋0⦌) : IsCofinal (e x) :=
    isCofinal_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
        (coherentIso.categoricalEquivalence_cylinder_endpoint K x))
  obtain ⟨d, hd, hdColimit⟩ :=
    exists_colimitDiagram_of_cofinal_restriction (he coherentIso.x₀) H (hq.trans h₀.symm) hc
  let c := simplicialRightConeFunctor.map (e coherentIso.x₁) ≫ d
  refine ⟨c, ?_, (isColimitDiagram_restrict_iff (he coherentIso.x₁) d).1 hdColimit⟩
  change simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map (e coherentIso.x₁) ≫ d = r
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hd]
  exact h₁

set_option backward.isDefEq.respectTransparency false in
/-- Equivalent diagrams have the same limit existence property. The resulting
cone has the supplied second diagram as its base. -/
theorem exists_limitDiagram_of_functionSpaceIsoClass_eq {K C : SSet.{u}} [C.Quasicategory]
    {p r : K ⟶ C} (h : functionSpaceIsoClass p = functionSpaceIsoClass r)
    {q : simplicialLeftCone K ⟶ C} (hq : simplicialLeftConeDiagram.app K ≫ q = p)
    (hc : IsLimitDiagram q) :
    ∃ c : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ c = r ∧
      IsLimitDiagram c := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  let i := simplicialLeftConeDiagram.app K
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  obtain ⟨E, hE₀, hE⟩ := exists_coherentCylinder_extension_of_mono i q H (h₀.trans hq.symm)
  let c : simplicialLeftCone K ⟶ C := lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ E
  refine ⟨c, ?_, (isLimitDiagram_iff_of_coherentCylinder E).1 (hE₀.symm ▸ hc)⟩
  have hs : i ≫ lift (𝟙 _) (SSet.const coherentIso.x₁) =
      lift (𝟙 K) (SSet.const coherentIso.x₁) ≫ (i ▷ coherentIso.{u}) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  change i ≫ lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ E = r
  rw [← Category.assoc, hs, Category.assoc, hE, h₁]

/-- Essential surjectivity of the actual diagram comparison gives a
representative among its source vertices for the supplied diagram. -/
theorem exists_diagram_representative {K C T : SSet.{u}} [C.Quasicategory]
    {f : T ⟶ (ihom K).obj C} (hf : SimplicialMap.IsCategoricalEquivalence f) (p : K ⟶ C) :
    ∃ x : T _⦋0⦌, functionSpaceIsoClass
      ((functionSpaceVertexEquiv K C).symm (f.app (op ⦋0⦌) x)) = functionSpaceIsoClass p := by
  let F := mapHomotopyCategory f
  let : F.IsEquivalence := hf.isEquivalence_mapHomotopyCategory
  let y := HomotopyCategory.mk (functionSpaceVertexEquiv K C p)
  let x := HomotopyCategory.objEquiv (F.objPreimage y)
  have hx : HomotopyCategory.mk x = F.objPreimage y :=
    HomotopyCategory.objEquiv.symm_apply_apply _
  refine ⟨x, ?_⟩
  rw [functionSpaceIsoClass, Equiv.apply_symm_apply, functionSpaceIsoClass]
  exact Quotient.sound ⟨eqToIso (congrArg F.obj hx) ≪≫ F.objObjPreimageIso y⟩

/-- Colimit existence descends through a categorical equivalence of targets,
with the base equation in the actual target. -/
theorem exists_colimitDiagram_of_categoricalEquivalence {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} (hf : categoricalEquivalences f)
    (p : K ⟶ D) (h : ∀ d : K ⟶ C, ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q) :
    ∃ q : simplicialRightCone K ⟶ D, simplicialRightConeDiagram.app K ≫ q = p ∧
      IsColimitDiagram q := by
  obtain ⟨z, hz⟩ := ((categoricalEquivalences_iff_postcomposition f).1 hf K).surjective
    (functionSpaceIsoClass p)
  obtain ⟨d, rfl⟩ := functionSpaceIsoClass_surjective K C z
  rw [post_functionSpaceIsoClass] at hz
  obtain ⟨q, hq, hc⟩ := h d
  exact exists_colimitDiagram_of_functionSpaceIsoClass_eq hz
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hq))
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences hf q).2 hc)

/-- Limit existence descends through a categorical equivalence of targets,
with the base equation in the actual target. -/
theorem exists_limitDiagram_of_categoricalEquivalence {K C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} (hf : categoricalEquivalences f)
    (p : K ⟶ D) (h : ∀ d : K ⟶ C, ∃ q : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q) :
    ∃ q : simplicialLeftCone K ⟶ D, simplicialLeftConeDiagram.app K ≫ q = p ∧
      IsLimitDiagram q := by
  obtain ⟨z, hz⟩ := ((categoricalEquivalences_iff_postcomposition f).1 hf K).surjective
    (functionSpaceIsoClass p)
  obtain ⟨d, rfl⟩ := functionSpaceIsoClass_surjective K C z
  rw [post_functionSpaceIsoClass] at hz
  obtain ⟨q, hq, hc⟩ := h d
  exact exists_limitDiagram_of_functionSpaceIsoClass_eq hz
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hq))
    ((isLimitDiagram_comp_iff_of_categoricalEquivalences hf q).2 hc)

end HigherToposTheory
