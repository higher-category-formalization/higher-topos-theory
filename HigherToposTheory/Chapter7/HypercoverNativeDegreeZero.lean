module

public import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.ActualAlignedEndpointComponents
import all HigherToposTheory.Chapter7.HypercoverNativeCoconeLift
import all HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import all HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
import HigherToposTheory.Chapter1.SpacesComponents

/-!
# Components of the native full hypercover comparison

The full DHI edge into the named global-sections mapping space induces the
degree-zero comparison of Hoyois (5.2). The change of source goes through
the original split displayed cocone, and the endpoint edge is the same one
used by the fixed receiver.
-/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisFullDHI

open HypercoverIndex CoherentHypercoverIndex DerivedHypercoverColimit HypercoverDisplayedColimit
open HoyoisLocalizedComparison HoyoisDegreeZero StrictHypercoverMapping FilteredDiagonalBaseChange
open HypercoverFiniteRefinement (representableSSet)

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = LocalModelStructure.localEquivalences J)
  (K : KanCat.{u})

/-- The lift of the factor of the original split cocone is the chosen large
split mate under the isomorphism induced by their cocones. -/
private theorem liftedSplitFactor_eq_fullColimitComparison
    {r : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u}}
    (hr : colimitConeDiagram r = strictDiagram K) (hc : IsColimitDiagram r)
    (d : Edge (colimitConeApex r) (value M dM (X := X) K))
    (hD : homMk (displayedCocone r hr) ≫
        homMk (d.map (diagonalFunctor (comparisonIndex J X) spaces.{u})) =
      homMk ((functorSimplicialSetEdgeEquiv _ _).symm
        (comparisonCylinder M dM hMcof hMw K)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (coconeDiagonal_eq_constVertex (comparisonIndex J X) spaces.{u} (value M dM (X := X) K)).symm)) :
    let I := largeComparisonIndex J X
    let F := largeStrictDiagram (J := J) (X := X) K
    ∃ j : HomotopyCategory.mk (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (colimitConeApex r))) ≅
        HomotopyCategory.mk ((spaceColimitFunctor I).app (op ⦋0⦌) (coconeDiagramVertex F)),
      homMk ((edgeULiftUp d).map spacesValueUniverseLift.{u}) =
        j.hom ≫ homMk (fullColimitComparison M dM hMcof hMw K) := by
  dsimp only
  let I := largeComparisonIndex J X
  let F := largeStrictDiagram (J := J) (X := X) K
  let v := coconeDiagramVertex F
  let R := liftedSplitCone r
  let Q := spaceColimitCone I ≫ evalAtVertex v spaces.{u + 1}
  let V := spacesValueUniverseLift.{u}
  let δ := diagonalFunctor I spaces.{u + 1}
  let f := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K
  let a := liftedConeApex V r
  let d' := ((edgeULiftUp d).map V).ofEq a.symm rfl
  let A := (fullColimitComparison_source_isColimit (J := J) (X := X) K).2.2
  obtain ⟨hR, hQ, i, hi⟩ := exists_liftedSplitColimitIso K r hr hc
  have hd := liftedDisplayedCoconeFactor V hr (comparisonCylinder M dM hMcof hMw K) d hD hR
    (largeComparisonCylinder M dM hMcof hMw K) rfl
  have hf := fullColimitComparison_cocone (J := J) (X := X) M dM hMcof hMw K
  let i' := i ≪≫ eqToIso (congrArg HomotopyCategory.mk A.symm)
  have hUnit : homMk (displayedCocone Q hQ) =
      homMk (spaceColimitUnit v) ≫ (mapHomotopyCategory δ).map
        (eqToHom (congrArg HomotopyCategory.mk A)) := by
    have hU : (spaceColimitUnit v).edge = (displayedCocone Q hQ).edge := by
      rw [spaceColimitUnit_edge, displayedCocone_edge]
    have he := HypercoverDisplayedColimit.homMk_transport
      (displayedCocone Q hQ) (spaceColimitUnit v) hU.symm
    rw [eqToHom_refl, Category.id_comp] at he
    rw [eqToHom_map]
    exact he
  have hFactor : homMk d' = i'.hom ≫ homMk f := by
    apply (displayedCocone_bijective R (isColimitDiagram_liftedSplitCone r hc) hR
      (largeTarget M dM (X := X) K)).injective
    change homMk (displayedCocone R hR) ≫ (mapHomotopyCategory δ).map (homMk d') =
      homMk (displayedCocone R hR) ≫ (mapHomotopyCategory δ).map (i'.hom ≫ homMk f)
    rw [mapHomotopyCategory_map_homMk, hd]
    simp only [i', Iso.trans_hom, eqToIso.hom, CategoryTheory.Functor.map_comp]
    change homMk (displayedCocone R hR) ≫ (mapHomotopyCategory δ).map i.hom =
      homMk (displayedCocone Q hQ) at hi
    simp only [Category.assoc]
    rw [← Category.assoc (homMk (displayedCocone R hR)) ((mapHomotopyCategory δ).map i.hom), hi, hUnit]
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id (mapHomotopyCategory δ), Category.id_comp,
      mapHomotopyCategory_map_homMk]
    exact hf.symm
  let j := eqToIso (congrArg HomotopyCategory.mk a.symm) ≪≫ i'
  refine ⟨j, ?_⟩
  have hT := HypercoverDisplayedColimit.homMk_transport ((edgeULiftUp d).map V) d' rfl
  rw [eqToHom_refl, Category.comp_id, hFactor] at hT
  simpa only [j, Iso.trans_hom, eqToIso.hom, Category.assoc] using hT


/-- The class of the specified native edge is the fixed mate after the
cocone-induced source change, followed by the specified endpoint edge. -/
public theorem nativeGlobalSections_eq_fullSplitMate
    {q : simplicialRightCone (IndexNerve (ObjectClass.all J X)).op ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = coefficientDiagram J X K) (hc : IsColimitDiagram q)
    {r : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u}}
    (hr : colimitConeDiagram r = strictDiagram K) (hd : IsColimitDiagram r)
    (d : Edge (colimitConeApex r) (value M dM (X := X) K))
    (hD : homMk (displayedCocone r hr) ≫
        homMk (d.map (diagonalFunctor (comparisonIndex J X) spaces.{u})) =
      homMk ((functorSimplicialSetEdgeEquiv _ _).symm
        (comparisonCylinder M dM hMcof hMw K)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (coconeDiagonal_eq_constVertex (comparisonIndex J X) spaces.{u}
            (value M dM (X := X) K)).symm))
    {y : spaces.{u + 1} _⦋0⦌} {b : Edge (largeTarget M dM (X := X) K) y}
    {g : Edge (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (colimitConeApex q))) y}
    (hg :
      let U := homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
      homMk g = U.map ((fullToSplitColimitIso J X K (boundedCoefficientIdentification J X K)
        hq hc hr hd).hom ≫ homMk d) ≫ homMk b) :
    ∃ j : HomotopyCategory.mk (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (colimitConeApex q))) ≅
        HomotopyCategory.mk (originalComparisonSource (J := J) (X := X) K),
      homMk g = j.hom ≫ homMk (originalFullComparison M hMcof hMw dM K) ≫ homMk b := by
  obtain ⟨j, hj⟩ := liftedSplitFactor_eq_fullColimitComparison M dM hMcof hMw K hr hd d hD
  let U := homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
  let s := fullToSplitColimitIso J X K (boundedCoefficientIdentification J X K) hq hc hr hd
  refine ⟨U.mapIso s ≪≫ j, ?_⟩
  change homMk g = (U.mapIso s ≪≫ j).hom ≫ _ ≫ _
  rw [hg]
  change U.map (s.hom ≫ homMk d) ≫ homMk b = _
  rw [CategoryTheory.Functor.map_comp, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  have hLift : U.map (homMk d) = homMk ((edgeULiftUp d).map spacesValueUniverseLift.{u}) := by
    rw [Functor.comp_map, homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk]
  rw [hLift, hj]
  simp only [Category.assoc, originalFullComparison]

/-- A native edge with the class of the fixed mate after the source change
induces a bijection on components. -/
public theorem nativeGlobalSections_bijective_components
    {w : spaces.{u + 1} _⦋0⦌} {B : KanCat.{u + 1}}
    (j : HomotopyCategory.mk w ≅ HomotopyCategory.mk (originalComparisonSource (J := J) (X := X) K))
    {b : Edge (largeTarget M dM (X := X) K) (spaces.ofKan B)}
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge))
    {g : Edge w (spaces.ofKan B)}
    (hg : homMk g = j.hom ≫ homMk (originalFullComparison M hMcof hMw dM K) ≫ homMk b) :
    Function.Bijective (mapπ₀ (spacesHom g).hom) := by
  let f := originalFullComparison (J := J) (X := X) M hMcof hMw dM K
  obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom (homMk f ≫ homMk b)
  obtain ⟨triangle⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq ht.symm
  have h₀ := originalFullDegreeZero_publicBijective K M hMcof hMw dM hb triangle
  have hG : homMk g = j.hom ≫ homMk t := hg.trans (congrArg (j.hom ≫ ·) ht.symm)
  let E := (spacesπ₀.mapIso j).toEquiv
  have hMap : mapπ₀ (spacesHom g).hom = mapπ₀ (spacesHom t).hom ∘ E := by
    funext x
    have h := congrArg (fun m : HomotopyCategory.mk w ⟶ HomotopyCategory.mk (spaces.ofKan B) ↦
      spacesπ₀.map m x) hG
    rw [spacesπ₀_map_homMk, CategoryTheory.Functor.map_comp] at h
    change _ = spacesπ₀.map (homMk t) (spacesπ₀.map j.hom x) at h
    rw [spacesπ₀_map_homMk] at h
    exact h
  rw [hMap]
  exact h₀.comp E.bijective

/-- At the named global-sections mapping space on an ordinary site, the original
full-DHI colimit edge is bijective on components. Its original cone-leg equations
and the class of its factor through the fixed split mate use the same edge. -/
public theorem exists_nativeGlobalSections_degreeZero_of_site {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (X : C) (hX : IsTerminal X) (K : KanCat.{u}) :
    let D := fixedGlobalSectionsSiteData J
    let π := namedGlobalSections J hX D.a D.L D.ha D.hL D.haLex D.hLLex
    let x := hypercompleteVertex J D.M D.hMcof D.dM D.F (representableSSet X)
    let Y := rightMappingSpace x (π.inverseImage.app (op ⦋0⦌) (spaces.ofKan K))
    let y := value D.M D.dM (X := X) K
    let U := homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
    let i := smallOppositeInclusion J X
    IsFinal (Hypersheaves J) x ∧
      ∃ (hY : Y.KanComplex)
        (b : Edge (largeTarget D.M D.dM (X := X) K) (spaces.ofKan ⟨Y, hY⟩)),
        IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge) ∧
        ∃ (q : simplicialRightCone (IndexNerve (ObjectClass.all J X)).op ⟶ spaces.{u})
          (hq : colimitConeDiagram q = coefficientDiagram J X K) (_ : IsColimitDiagram q)
          (e : Edge (colimitConeApex q) y)
          (H : SSet.Homotopy (boundedCoefficientDiagram J X K) (SSet.const y))
          (g : Edge (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (colimitConeApex q)))
            (spaces.ofKan ⟨Y, hY⟩)),
          Nonempty (Edge.CompStruct ((edgeULiftUp e).map spacesValueUniverseLift.{u}) b g) ∧
          (∀ v : (BoundedCoefficientIndex J X) _⦋0⦌,
            U.map (homMk (displayedConeLeg q hq rfl (i.app (op ⦋0⦌) v))) ≫ homMk g =
              U.map (homMk (SliceClassification.homEdge H v) ≫
                eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex y v))) ≫ homMk b) ∧
          ∃ j : HomotopyCategory.mk (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (colimitConeApex q))) ≅
              HomotopyCategory.mk (originalComparisonSource (J := J) (X := X) K),
            homMk g = j.hom ≫ homMk (originalFullComparison D.M D.hMcof D.hMw D.dM K) ≫ homMk b ∧
            Function.Bijective (mapπ₀ (spacesHom g).hom) := by
  dsimp only
  let D := fixedGlobalSectionsSiteData J
  obtain ⟨hx, hY, b, hb, q, hq, hc, e, H, _, _, _, _, _, _, _, g, hg, hLeg, r, hr, hd, d, hD, _, hEq⟩ :=
    exists_fixedFullSplitGlobalSectionsComparison_of_site J X hX K
  obtain ⟨j, hj⟩ :=
    nativeGlobalSections_eq_fullSplitMate D.M D.dM D.hMcof D.hMw K hq hc hr hd d hD hEq
  exact ⟨hx, hY, b, hb, q, hq, hc, e, H, g, hg, hLeg, j, hj,
    nativeGlobalSections_bijective_components D.M D.dM D.hMcof D.hMw K j hb hj⟩

end

end HigherToposTheory.HoyoisFullDHI
