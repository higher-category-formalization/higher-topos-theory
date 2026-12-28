module

public import HigherToposTheory.Chapter7.BoundedOrdinaryCofinal
public import HigherToposTheory.Chapter4.FilteredPointedRightCones
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.KanJoyalLocalization
import HigherToposTheory.Chapter5.StrictKanRectification
import HigherToposTheory.Chapter5.ProductPreservingDiagramNerve
import HigherToposTheory.Chapter4.StrictKanColimitRecognition
import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter5.StrictArrowDiagrams

/-!
# The strict filtered model of the bounded hypercover mapping colimit

The ordinary colimit cocone on the projectively bifibrant representative gives
a coherent colimit cocone by the mounted Kan–Quillen recognition theorem.
The comparison with the original cone is an equivalence of coherent diagrams.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HypercoverInitiality

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
variable {P : Type u} [PartialOrder P]

/-- The actual bounded mapping cone evaluated at the coefficient and restricted
along the lift of the ordinary cofinal map. -/
@[expose] noncomputable def boundedOrdinaryMappingCone
    (i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op) (y : spaces.{u} _⦋0⦌) :
    simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P)) ⟶ spaces.{u} :=
  simplicialRightConeFunctor.map (boundedOrdinaryReindex i) ≫
    (boundedMappingCone J X ≫ evalAtVertex y spaces.{u})

theorem boundedOrdinaryMappingCone_base
    (i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op) (y : spaces.{u} _⦋0⦌) :
    simplicialRightConeDiagram.app _ ≫ boundedOrdinaryMappingCone i y =
      boundedOrdinaryReindex i ≫ boundedCorepresentables J X ≫ evalAtVertex y spaces.{u} := by
  rw [boundedOrdinaryMappingCone, ← Category.assoc, ← simplicialRightConeDiagram.naturality,
    Category.assoc, boundedMappingCone_eval_base, Functor.id_map]

theorem isColimitDiagram_boundedOrdinaryMappingCone
    {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op} (hi : IsCofinal i) (y : spaces.{u} _⦋0⦌) :
    IsColimitDiagram (boundedOrdinaryMappingCone i y) :=
  (boundedOrdinaryReindex_isColimitDiagram_iff hi _).2 (boundedMappingCone_eval J X y)

/-- The original cone's apex is the evaluation of the bounded hypercover mapping functor. -/
theorem boundedOrdinaryMappingCone_apex
    (i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op) (y : spaces.{u} _⦋0⦌) :
    colimitConeApex (boundedOrdinaryMappingCone i y) = (boundedMappingFunctor J X).app (op ⦋0⦌) y := by
  rw [← boundedMappingCone_eval_apex, boundedOrdinaryMappingCone]
  let f := boundedOrdinaryReindex i
  let q := boundedMappingCone J X ≫ evalAtVertex y spaces.{u}
  have h := (simplicialRightConePoint.naturality f).symm
  change simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map f =
    𝟙 Δ[0] ≫ simplicialRightConePoint.app _ at h
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
    simplicialRightConeFunctor.map f ≫ q) =
    SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ q)
  rw [← Category.assoc, h, Category.id_comp]

attribute [local instance] kanQuillenModelCategory

private theorem exists_projectiveRepresentative
    (p : (SSet.uliftFunctor.{u + 1, u}).obj (nerve P) ⟶ spaces.{u}) :
    ∃ (G : P ⥤ SSet.{u})
      (_ : letI := projectiveKanQuillenModelCategory P; IsCofibrant G)
      (_ : letI := projectiveKanQuillenModelCategory P; IsFibrant G)
      (hG : ∀ j, (G.obj j).KanComplex),
      AreHomotopic (strictKanDiagramNerve G hG) p := by
  obtain ⟨F, hF, hStrict⟩ := exists_strictKanDiagramNerve_areHomotopic p
  let : ModelCategory (P ⥤ SSet.{u}) := projectiveKanQuillenModelCategory P
  let hTerminal := Functor.isTerminalConst P (terminalIsTerminal (C := SSet.{u}))
  let : IsFibrant F := (isFibrant_iff_of_isTerminal (hTerminal.from F) hTerminal).2 (by
    rw [fibration_iff, projectiveKanQuillenModelCategory_fibrations]
    exact (projectiveFibrations_iff _).2 fun j ↦
      (isFibrant_iff _).1 ((kanQuillen_isFibrant_iff_kanComplex _).2 (hF j)))
  let G := CofibrantObject.HoCat.resolutionObj F
  let w := CofibrantObject.HoCat.pResolutionObj F
  have hw : projectiveFibrations P SSet.{u} w :=
    (projectiveKanQuillenModelCategory_fibrations P) ▸
      (fibration_iff w).1 (inferInstance : Fibration w)
  have hG (j : P) : (G.obj j).KanComplex := by
    let : IsFibrant (F.obj j) := (kanQuillen_isFibrant_iff_kanComplex _).2 (hF j)
    let : Fibration (w.app j) := (projectiveFibrations_iff w).1 hw j
    exact (kanQuillen_isFibrant_iff_kanComplex _).1 (isFibrant_of_fibration (w.app j))
  have hWeak : simplicialGeometricWeakEquivalences.functorCategory P w :=
    (projectiveKanQuillenModelCategory_geometricWeakEquivalences P) ▸
      (weakEquivalence_iff w).1 (inferInstance : WeakEquivalence w)
  exact ⟨G, inferInstance, inferInstance, hG,
    (ProductPreservingDiagramModel.areHomotopic_strictKanDiagramNerve_of_isPointwise w hG hF hWeak).trans hStrict.symm⟩

private theorem strictCoconeApex {G : P ⥤ SSet.{u}} (c : Cocone G)
    (hG : ∀ j, (G.obj j).KanComplex) (hc : c.pt.KanComplex) :
    colimitConeApex (strictKanCoconeNerve c hG hc) = spaces.ofKan ⟨c.pt, hc⟩ := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ strictKanCoconeNerve c hG hc) = _
  rw [SSet.yonedaEquiv_comp, strictKanCoconeNerve]
  change (strictKanDiagramNerve _ _).app (op ⦋0⦌)
    ((liftedOrdinaryRightConeIso P).inv.app (op ⦋0⦌) (simplicialRightConeVertex _)) = _
  rw [liftedOrdinaryRightConeIso_apex]
  exact strictKanDiagramNerve_vertex _ _ _

/-- The ordinary simplicial colimit represents the value of the bounded mapping
functor at the coefficient, as an object of the homotopy category of spaces. -/
theorem boundedMappingRectification_apex_iso
    {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op} {y : spaces.{u} _⦋0⦌}
    {G : P ⥤ SSet.{u}} (c : Cocone G)
    (hG : ∀ j, (G.obj j).KanComplex) (hc : c.pt.KanComplex)
    (h : AreHomotopic (strictKanCoconeNerve c hG hc) (boundedOrdinaryMappingCone i y)) :
    Nonempty (HomotopyCategory.mk (spaces.ofKan (⟨c.pt, hc⟩ : KanCat.{u})) ≅
      HomotopyCategory.mk ((boundedMappingFunctor J X).app (op ⦋0⦌) y)) := by
  have eqApex {T : SSet.{u + 1}} (q : simplicialRightCone T ⟶ spaces.{u}) :
      colimitConeApex q = q.app (op ⦋0⦌) (simplicialRightConeVertex T) :=
    SSet.yonedaEquiv_comp _ _
  have e := h.nonempty_vertex_iso (simplicialRightConeVertex _)
  rw [← eqApex, ← eqApex, strictCoconeApex, boundedOrdinaryMappingCone_apex] at e
  exact e

variable [CategoryTheory.IsFiltered P]

/-- The ordinary colimit cocone on a projectively bifibrant strict representative
gives the coherent colimit of the actual reindexed mapping diagram. -/
theorem exists_boundedMappingRectification
    {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op} (hi : IsCofinal i) (y : spaces.{u} _⦋0⦌) :
    ∃ (G : P ⥤ SSet.{u})
      (_ : letI := projectiveKanQuillenModelCategory P; IsCofibrant G)
      (_ : letI := projectiveKanQuillenModelCategory P; IsFibrant G)
      (hG : ∀ j, (G.obj j).KanComplex) (hCol : (colimit G).KanComplex),
      IsColimitDiagram (strictKanCoconeNerve (colimit.cocone G) hG hCol) ∧
      AreHomotopic (strictKanCoconeNerve (colimit.cocone G) hG hCol)
        (boundedOrdinaryMappingCone i y) := by
  let q := boundedOrdinaryMappingCone i y
  obtain ⟨G, hC, hF, hG, hbase⟩ := exists_projectiveRepresentative
    (simplicialRightConeDiagram.app _ ≫ q)
  let hCol := kanComplex_colimit_of_filtered G hG
  have hc : IsColimitDiagram (strictKanCoconeNerve (colimit.cocone G) hG hCol) := by
    apply (isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit_of_recognition _ _ _).2
    let : ModelCategory (P ⥤ SSet.{u}) := projectiveKanQuillenModelCategory P
    let R : ProjectiveCofibrantReplacement G :=
      ⟨G, 𝟙 G, (diagramWeakEquivalences_iff (𝟙 G)).2 (fun j ↦
        inferInstanceAs (WeakEquivalence (𝟙 (G.obj j)))),
        (isProjectivelyCofibrant_iff_isCofibrant
          (projectiveKanQuillenModelCategory_cofibrations P) G).2 hC⟩
    refine ⟨R, ?_⟩
    rw [ProjectiveCofibrantReplacement.comparison_eq_colimMap_desc]
    change WeakEquivalence (colimMap (𝟙 G) ≫ colimit.desc G (colimit.cocone G))
    rw [colimit.desc_cocone, Category.comp_id]
    infer_instance
  refine ⟨G, hC, hF, hG, hCol, hc, ?_⟩
  apply areHomotopic_of_isColimitDiagram_of_areHomotopic_base hc
    (isColimitDiagram_boundedOrdinaryMappingCone hi y)
  rwa [strictKanCoconeNerve_base]

end HigherToposTheory.HypercoverInitiality
