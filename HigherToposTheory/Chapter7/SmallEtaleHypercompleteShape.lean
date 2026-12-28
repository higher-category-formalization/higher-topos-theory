module

public import HigherToposTheory.Chapter7.SmallEtaleLimitSiteSheaves
public import HigherToposTheory.Chapter7.BoundedHypercoverShapeEquivalence
public import HigherToposTheory.Chapter7.ToposShape.HypercompletionTruncatedTests
public import HigherToposTheory.Chapter7.ToposShape.CofilteredProtruncation

import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter5.ConstantConeFamilies
import HigherToposTheory.Chapter5.LocalizationMorphismColimits
import all HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces

/-!
# The hypercomplete étale shape on the small finite-limit presentation

The source is the hypercompletion of `SmallEtaleLimitSite.spaceSheaves X`, the
chosen 1-localic topos whose internal zero-truncation gives the ordinary étale
sheaves of `X`. Global sections evaluate at the terminal representative, whose
image in the actual étale site is isomorphic to `X ⟶ X`. The canonical bounded
split-hypercover comparison applies to this induced topology for any scheme.
On finitely truncated tests, a small cofiltered diagram of finitely truncated
spaces presents the bounded pro-space and computes the ordinary étale shape.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite

open DerivedHypercoverColimit HypercoverInitiality HoyoisFullDHI HoyoisTestSpaceNaturality
open PresheafToposProducts StrictHypercoverMapping ToposShape

universe u

variable (X : Scheme.{u})

/-- The original global sections of the hypercompletion, using the specified reflectors. -/
def hypercompleteSections :
    GeometricMorphism.{u, u + 1} (hypercompletion (spaceSheaves X)).toSSet spaces.{u} :=
  let A := fixedGlobalSectionsSiteData (topology X)
  namedGlobalSections (topology X) (terminalIsTerminal (C := Site X))
    A.a A.L A.ha A.hL A.haLex A.hLLex

/-- Global sections evaluate at the representative of the identity étale scheme. -/
theorem hypercompleteSections_pushforward :
    (hypercompleteSections X).pushforward =
      ((hypercompletion (spaceSheaves X)).ι ≫
        (SiteSheaves.sheavesOnSite (infinityTopology X)).ι) ≫
          evalAtFinal (nerve (Site X)) (nerveEquiv.symm (⊤_ (Site X))) spaces.{u} :=
  rfl

/-- The inverse image is the coherent constant presheaf followed by the named reflectors. -/
theorem hypercompleteSections_inverseImage :
    let A := fixedGlobalSectionsSiteData (topology X)
    (hypercompleteSections X).inverseImage = testPresheaf (Site X) ≫ A.a ≫ A.L :=
  inverseImage_eq_testPresheaf (topology X) (terminalIsTerminal (C := Site X)) _ _ _ _ _ _

/-- The directed comparison to the canonical bounded split-hypercover pro-space. -/
def hypercompleteShapeComparison :
    Edge (toposShape (hypercompleteSections X)) (boundedProVertex (topology X) (⊤_ (Site X))) :=
  let A := fixedGlobalSectionsSiteData (topology X)
  boundedActualProComparison (topology X) (terminalIsTerminal (C := Site X))
    A.a A.L A.ha A.hL A.haLex A.hLLex

/-- The directed comparison is an isomorphism in the homotopy category of pro-spaces. -/
theorem hypercompleteShapeComparison_isIso : IsIso (homMk (hypercompleteShapeComparison X)) :=
  boundedActualProComparison_isIso_of_site (topology X) (terminalIsTerminal (C := Site X))

/-- The hypercompletion of the chosen 1-localic étale presentation, using the same reflector. -/
def etaleHypercompletion :
    GeometricMorphism.{u, u + 1} (hypercompletion (spaceSheaves X)).toSSet (spaceSheaves X) := by
  let : (spaceSheaves X).Quasicategory := fullSubcategory_quasicategory _
  exact hypercompletionMorphism (isInfinityTopos_sheavesOnSite (infinityTopology X))
    (fixedGlobalSectionsSiteData (topology X)).hL

/-- The ordinary global sections use evaluation at the same terminal representative. -/
def ordinarySections : GeometricMorphism.{u, u + 1} (spaceSheaves X) spaces.{u} :=
  let A := fixedGlobalSectionsSiteData (topology X)
  let e := evalAtFinalGeometricMorphism (nerve (Site X))
    ((isFinal_nerve_iff_nonempty_isTerminal (⊤_ (Site X))).2 ⟨terminalIsTerminal⟩)
    isInfinityTopos_spaces.{u}
  let s : GeometricMorphism.{u, u + 1} (spaceSheaves X) (presheaves (nerve (Site X))) :=
    ⟨isInfinityTopos_sheavesOnSite (infinityTopology X), e.sourceTopos,
      (SiteSheaves.sheavesOnSite (infinityTopology X)).ι, A.a, A.ha, A.haLex⟩
  s.comp e

/-- The named hypercomplete sections factor through the ordinary sections by hypercompletion. -/
theorem hypercompleteSections_eq_comp :
    hypercompleteSections X = (etaleHypercompletion X).comp (ordinarySections X) := by
  unfold hypercompleteSections namedGlobalSections ordinarySections etaleHypercompletion
    hypercompletionMorphism
  simp only [GeometricMorphism.comp, Category.assoc]
  rfl

/-- The hypercompletion shape map, expressed with the bounded split-hypercover source. -/
def boundedShapeToOrdinaryShape :
    HomotopyCategory.mk (boundedProVertex (topology X) (⊤_ (Site X))) ⟶
      HomotopyCategory.mk (toposShape (ordinarySections X)) :=
  let := hypercompleteShapeComparison_isIso X
  inv (homMk (hypercompleteShapeComparison X)) ≫
    shapeMap (etaleHypercompletion X) (ordinarySections X) (hypercompleteSections X)

/-- The map with bounded split-hypercover source agrees with the actual hypercompletion map
after the directed comparison. -/
theorem comparison_comp_boundedShapeToOrdinaryShape :
    homMk (hypercompleteShapeComparison X) ≫ boundedShapeToOrdinaryShape X =
      shapeMap (etaleHypercompletion X) (ordinarySections X) (hypercompleteSections X) := by
  have := hypercompleteShapeComparison_isIso X
  exact IsIso.hom_inv_id_assoc _ _

/-- The actual bounded-to-ordinary comparison is invertible on diagrams of truncated tests. -/
theorem isIso_restrict_boundedShapeToOrdinaryShape {I : SSet.{u + 1}} (j : I ⟶ spaces.{u})
    (hj : ∀ t : I _⦋0⦌, ∃ n : ℤ, IsTruncatedObject n (j.app (op ⦋0⦌) t)) :
    IsIso ((mapHomotopyCategory (restrictProSpaceAlong j)).map (boundedShapeToOrdinaryShape X)) := by
  let : (spaceSheaves X).Quasicategory := fullSubcategory_quasicategory _
  have := hypercompleteShapeComparison_isIso X
  have h : IsIso ((mapHomotopyCategory (restrictProSpaceAlong j)).map
      (shapeMap (etaleHypercompletion X) (ordinarySections X) (hypercompleteSections X))) := by
    rw [hypercompleteSections_eq_comp]
    exact isIso_restrictProSpaceAlong_map_shapeMap (ordinarySections X)
      (isInfinityTopos_sheavesOnSite (infinityTopology X))
      (fixedGlobalSectionsSiteData (topology X)).hL j hj
  unfold boundedShapeToOrdinaryShape
  rw [Functor.map_comp]
  infer_instance

/-- The bounded-to-ordinary comparison on the full category of finitely truncated spaces. -/
theorem isIso_restrict_finitelyTruncated_boundedShapeToOrdinaryShape :
    IsIso ((mapHomotopyCategory (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι)).map
      (boundedShapeToOrdinaryShape X)) :=
  isIso_restrict_boundedShapeToOrdinaryShape X _ fun t ↦
    (mem_fullSubcategory_obj_zero _ _).1 t.2

set_option backward.isDefEq.respectTransparency false in
private theorem exists_postnikovRefinement_of_representablePresentation
    {x : proSpaces.{u} _⦋0⦌} (P : CofilteredProSpacePresentation x) :
    Nonempty (CofilteredPostnikovRefinement (opFunctor.map P.diagram) x) := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj P.index
  let I := K.op
  let C := (proSpaceFunctors.{u} : SSet.{u + 1})
  let y := spacesCorepresentableProFunctors.{u}
  let i : C ⟶ (ihom spaces.{u}).obj spaces.{u} := proSpaceFunctors.ι
  let e : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
  let q : simplicialRightCone I ⟶ C.op.op := oppositeLimitConeDiagram P.cone
  let r : simplicialRightCone I ⟶ C := q ≫ e.hom
  let hSmall : FunctorToTypes.Small.{u} I := fun _ ↦ small_of_injective ULift.down_injective
  let : FunctorToTypes.Small.{u} I := hSmall
  let : C.Quasicategory := fullSubcategory_quasicategory _
  let : C.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  have hr : IsColimitDiagram r :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.hom) q).2
      ((isLimitDiagram_iff_isColimitDiagram_opposite _).1 P.isLimit)
  have hI : HigherToposTheory.IsKappaFiltered I Cardinal.aleph0.{u} := by
    change HigherToposTheory.IsKappaFiltered
      ((SSet.uliftFunctor.{u + 1, u}).obj P.index.op) Cardinal.aleph0.{u}
    exact (HigherToposTheory.isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff P.index.op _).2
        ((HigherToposTheory.isKappaFiltered_iff_shared _ _).1 P.filteredOpposite))
  have hrAmbient : IsColimitDiagram (r ≫ i) :=
    LocalizationMorphismColimits.isColimitDiagram_fullSubcategory_ι
      (P := proSpaceObjects.{u}) (isProSpace_colimitApex hI) hr
      (@exists_colimitDiagram_functorSpaces I _ hSmall (simplicialRightConeDiagram.app I ≫ r ≫ i))
  have hYoneda : opFunctor.map spacesToProSpaces.{u} ≫ e.hom = y := by
    have hLift : opFunctor.map (opFunctorCompOpFunctorIso.app spaces.{u}).inv =
        (opFunctorCompOpFunctorIso.app spaces.{u}.op).inv := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro a
      rfl
    have hn : opFunctor.map (opFunctor.map y) ≫ e.hom =
        (opFunctorCompOpFunctorIso.app spaces.{u}.op).hom ≫ y :=
      opFunctorCompOpFunctorIso.hom.naturality y
    rw [spacesToProSpaces, Functor.map_comp, hLift, Category.assoc, hn, Iso.inv_hom_id_assoc]
  have hb : simplicialRightConeDiagram.app I ≫ (r ≫ i) =
      opFunctor.map P.diagram ≫ ToposShape.spacesCorepresentableFamily := by
    change simplicialRightConeDiagram.app I ≫ ((oppositeLimitConeDiagram P.cone ≫ e.hom) ≫ i) = _
    rw [← Category.assoc, ← Category.assoc, oppositeLimitConeDiagram_diagram, P.cone_base,
      Functor.map_comp]
    simp only [Category.assoc, reassoc_of% hYoneda]
    exact congrArg (opFunctor.map P.diagram ≫ ·) spacesCorepresentableProFunctors_ι
  have hpt : simplicialLeftConePoint.app K ≫ P.cone = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact P.cone_apex
  have htip : colimitConeApex (r ≫ i) = (opObjEquiv x).val := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app I ≫
      ((oppositeLimitConeDiagram P.cone ≫ e.hom) ≫ i)) = _
    rw [← Category.assoc, ← Category.assoc, oppositeLimitConeDiagram_point_const P.cone hpt,
      SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  exact exists_cofilteredPostnikovRefinement (opFunctor.map P.diagram) x hI (r ≫ i)
    hb hrAmbient htip

/-- The general small cofiltered representable presentation at the actual bounded
split-hypercover apex of the small étale site. -/
def boundedShapeRepresentablePresentation :
    CofilteredProSpacePresentation (boundedProVertex (topology X) (⊤_ (Site X))) :=
  cofilteredProSpacePresentation _

/-- The chosen representable diagram for the bounded apex admits a coherent Postnikov refinement. -/
theorem exists_boundedShapePostnikovRefinement :
    Nonempty (CofilteredPostnikovRefinement (opFunctor.map (boundedShapeRepresentablePresentation X).diagram)
      (boundedProVertex (topology X) (⊤_ (Site X)))) :=
  exists_postnikovRefinement_of_representablePresentation (boundedShapeRepresentablePresentation X)

/-- The coherent Postnikov refinement of that same representable diagram. -/
def boundedShapePostnikovRefinement :
    CofilteredPostnikovRefinement (opFunctor.map (boundedShapeRepresentablePresentation X).diagram)
      (boundedProVertex (topology X) (⊤_ (Site X))) :=
  (exists_boundedShapePostnikovRefinement X).some

/-- The tower family at infinity is the whole original representing diagram, with the
double opposite of its index identified with the original index. -/
theorem boundedShapePostnikovRefinement_top :
    (boundedShapePostnikovRefinement X).towers ≫ postnikovEvalTop spaces.{u} =
      (opFunctorCompOpFunctorIso.app
        ((SSet.uliftFunctor.{u + 1, u}).obj (boundedShapeRepresentablePresentation X).index)).hom ≫
        (boundedShapeRepresentablePresentation X).diagram :=
  (boundedShapePostnikovRefinement X).towers_top.trans
    (opFunctorCompOpFunctorIso.hom.naturality (boundedShapeRepresentablePresentation X).diagram)

/-- The canonical bounded split-hypercover apex on the actual small étale site,
presented by a small cofiltered diagram of finitely truncated spaces. -/
def boundedShapeProtruncation :
    CofilteredProtruncationPresentation (boundedProVertex (topology X) (⊤_ (Site X))) :=
  (boundedShapePostnikovRefinement X).presentation

/-- The named map to ordinary étale shape on finitely truncated tests, starting at
the literal apex of the bounded Postnikov cone. -/
def boundedShapeProtruncationToOrdinaryShape :
    let P := boundedShapeProtruncation X
    let r := restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι
    HomotopyCategory.mk (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex P.index)) ⟶
      (mapHomotopyCategory r).obj (HomotopyCategory.mk (toposShape (ordinarySections X))) :=
  let P := boundedShapeProtruncation X
  let r := restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι
  let v := boundedProVertex (topology X) (⊤_ (Site X))
  eqToHom ((congrArg HomotopyCategory.mk P.cone_apex).trans
      (mapHomotopyCategory_obj_mk r v).symm) ≫
    (mapHomotopyCategory r).map (boundedShapeToOrdinaryShape X)

/-- The limit cone of the bounded Postnikov presentation computes the ordinary étale
shape on the finitely truncated tests via the named bounded-to-ordinary comparison. -/
theorem isIso_boundedShapeProtruncationToOrdinaryShape :
    IsIso (boundedShapeProtruncationToOrdinaryShape X) := by
  unfold boundedShapeProtruncationToOrdinaryShape
  dsimp only
  let := isIso_restrict_finitelyTruncated_boundedShapeToOrdinaryShape X
  infer_instance

end HigherToposTheory.SmallEtaleLimitSite
