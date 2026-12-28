module

public import HigherToposTheory.Chapter7.BoundedHypercoverShapeComparison
public import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all HigherToposTheory.Chapter7.BoundedHypercoverShapeComparison
import all HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter6.AdjunctionCounits

/-! Read the actual varying comparison through the original split displayed cocone. -/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality LocalModelStructure StrictHypercoverMapping SliceClassification
open HypercoverDisplayedColimit HoyoisLocalizedComparison FilteredDiagonalBaseChange
open HypercoverIndex DerivedHypercoverColimit HoyoisFullDHI
open HypercoverInitiality (coherent_small_op_cofinal)

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C}
  (hX : IsTerminal X)
  (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (haLex : IsLeftExact a) (hLLex : IsLeftExact L)
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)

public abbrev splitRestriction (X : C) : BoundedMappingIndex J X ⟶ comparisonIndex J X :=
  SSet.opFunctor.map (smallInclusion (HypercoverIndex.ObjectClass.split J X))

private theorem mate_from_displayedFactor {A B : Type*} [Category A] [Category B]
    {P : A ⥤ B} {D : B ⥤ A} (adj : P ⊣ D) {v w : A} {z w' x y : B}
    (s : v ≅ w) (t : x ≅ y) (j : w' ≅ P.obj w)
    (f : v ⟶ D.obj x) (e : P.obj w ⟶ y) (d : w' ⟶ y)
    (hSquare : f ≫ D.map t.hom = s.hom ≫ adj.homEquiv w y e)
    (hFactor : d = j.hom ≫ e)
    (base : z ≅ P.obj v) (n : z ⟶ x)
    (hComponent : n = base.hom ≫ (adj.homEquiv v x).symm f) :
    n ≫ t.hom = (base ≪≫ P.mapIso s ≪≫ j.symm).hom ≫ d := by
  have hm : (adj.homEquiv v x).symm f ≫ t.hom = P.map s.hom ≫ e := by
    rw [← adj.homEquiv_naturality_right_symm, hSquare, adj.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply]
  rw [hComponent, hFactor]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, hm]

/-- The fixed specialization of the actual coefficient cylinder agrees with
the original strict cylinder on the entire bounded split diagram. -/
public abbrev ActualFixedDiagramSquare (K : KanCat.{u}) : Prop :=
    let I := BoundedMappingIndex J X
    let k := spaces.ofKan K
    let v := (boundedMappingDiagram J X).app (op ⦋0⦌) k
    let w := coconeDiagramVertex (splitRestriction J X ≫ strictDiagram K)
    let x := (namedShape J hX a L ha hL haLex hLLex).app (op ⦋0⦌) k
    let y := value M dM (X := X) K
    let H := boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex
    ∃ (s : HomotopyCategory.mk v ≅ HomotopyCategory.mk w)
      (t : HomotopyCategory.mk x ≅ HomotopyCategory.mk y),
      homMk (homEdge H k) ≫ (mapHomotopyCategory (diagonalFunctor I spaces.{u})).map t.hom =
          s.hom ≫ natTransHom (restrictConstantHomotopy (splitRestriction J X)
            (comparisonCylinder (X := X) M dM hMcof hMw K)) ≫
          eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I spaces.{u} y).symm)

/-- The whole bounded diagram square identifies the varying component with the
specified factor of the original split displayed cocone. -/
public theorem boundedActualComponent_originalSplit (K : KanCat.{u})
    {r : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u}}
    (hr : colimitConeDiagram r = strictDiagram K) (hc : IsColimitDiagram r)
    (d : Edge (colimitConeApex r) (value M dM (X := X) K))
    (hD : homMk (displayedCocone r hr) ≫ homMk (d.map (diagonalFunctor (comparisonIndex J X) spaces.{u})) =
      natTransHom (comparisonCylinder (X := X) M dM hMcof hMw K) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (coconeDiagonal_eq_constVertex (comparisonIndex J X) spaces.{u} (value M dM (X := X) K)).symm)) :
    ActualFixedDiagramSquare J hX a L ha hL haLex hLLex M dM hMcof hMw K →
    let k := spaces.ofKan K
    let x := (namedShape J hX a L ha hL haLex hLLex).app (op ⦋0⦌) k
    let y := value M dM (X := X) K
    let H := boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex
    ∃ (t : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
      (s' : HomotopyCategory.mk ((boundedMappingFunctor J X).app (op ⦋0⦌) k) ≅
          HomotopyCategory.mk (colimitConeApex r)),
        homMk (homEdge (boundedNaturalComparison J hX a L ha hL haLex hLLex H) k) ≫ t.hom =
          s'.hom ≫ homMk d := by
  dsimp only
  rintro ⟨s, t, hSquare⟩
  let k := spaces.ofKan K
  let I := BoundedMappingIndex J X
  let i := splitRestriction J X
  let w := coconeDiagramVertex (i ≫ strictDiagram K)
  let H := boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex
  let adj := spaceColimitSectionAdjunction I
  let P := mapHomotopyCategory (spaceColimitFunctor I)
  let D := mapHomotopyCategory (diagonalFunctor I spaces.{u})
  let H₀ := comparisonCylinder (X := X) M dM hMcof hMw K
  let e := comparisonEdge (restrictConstantHomotopy i H₀)
  have hcofinal : IsCofinal i := coherent_small_op_cofinal (HypercoverIndex.ObjectClass.split J X)
  let hr' := (isColimitDiagram_restrict_iff hcofinal r).mp hc
  let j := restrictedColimitIso i hr hr'
  have hFactor : homMk d = j.hom ≫ homMk e :=
    restrictedCoconeFactor_mate i hr hr' H₀ d hD
  have hMate : adj.homEquiv (HomotopyCategory.mk w)
      (HomotopyCategory.mk (value M dM (X := X) K)) (homMk e) = _ :=
    (exists_colimitComparisonEdge (restrictConstantHomotopy i H₀)).choose_spec
  have hSq := hSquare.trans (congrArg (s.hom ≫ ·) hMate.symm)
  let base := eqToIso (congrArg (fun F : spaces.{u} ⟶ spaces.{u} ↦
    HomotopyCategory.mk (F.app (op ⦋0⦌) k)) (boundedMappingFunctor_eq_spaceColimitFunctor J X))
  have hComponent := boundedNaturalComparison_component J hX a L ha hL haLex hLLex H k
  exact ⟨t, base ≪≫ P.mapIso s ≪≫ j.symm,
    mate_from_displayedFactor adj s t j (homMk (homEdge H k)) (homMk e) (homMk d) hSq
      hFactor base (homMk (homEdge (boundedNaturalComparison J hX a L ha hL haLex hLLex H) k)) hComponent⟩

private theorem map_split_square {A B : Type*} [Category A] [Category B]
    (U : A ⥤ B) {v w w' x y : A} {z : B}
    (s : v ≅ w) (t : x ≅ y) (j : w' ≅ w) (b : U.obj y ≅ z)
    {n : v ⟶ x} {d : w ⟶ y} {g : U.obj w' ⟶ z}
    (h : n ≫ t.hom = s.hom ≫ d) (hg : g = U.map (j.hom ≫ d) ≫ b.hom) :
    ∃ (s' : U.obj v ≅ U.obj w') (t' : U.obj x ≅ z),
      U.map n ≫ t'.hom = s'.hom ≫ g := by
  have hU := congrArg U.map h
  simp only [Functor.map_comp] at hU
  refine ⟨U.mapIso (s ≪≫ j.symm), U.mapIso t ≪≫ b, ?_⟩
  simp only [hg, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp]
  rw [← Category.assoc (U.map n), hU]
  simp only [Category.assoc]
  rw [← U.map_comp_assoc j.inv j.hom, j.inv_hom_id, U.map_id w, Category.id_comp]

/-- The class equation of the fixed global-sections receiver transports the very
same native edge to the varying test. Its original cone and endpoint stay fixed. -/
public theorem boundedActualComponent_nativeFromOriginalSplit (K : KanCat.{u})
    (hSquare : ActualFixedDiagramSquare J hX a L ha hL haLex hLLex M dM hMcof hMw K)
    {q : simplicialRightCone (CoherentHypercoverIndex.IndexNerve (ObjectClass.all J X)).op ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = coefficientDiagram J X K) (hqCol : IsColimitDiagram q)
    {r : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u}}
    (hr : colimitConeDiagram r = strictDiagram K) (hrCol : IsColimitDiagram r)
    (d : Edge (colimitConeApex r) (value M dM (X := X) K))
    (hD : homMk (displayedCocone r hr) ≫ homMk (d.map (diagonalFunctor (comparisonIndex J X) spaces.{u})) =
      natTransHom (comparisonCylinder (X := X) M dM hMcof hMw K) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (coconeDiagonal_eq_constVertex (comparisonIndex J X) spaces.{u} (value M dM (X := X) K)).symm))
    {z : spaces.{u + 1} _⦋0⦌} (b : Edge (liftedAugmentationValue M dM (X := X) K) z)
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge))
    (g : Edge (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (colimitConeApex q))) z)
    (hg :
      let U := homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
      homMk g = U.map ((fullToSplitColimitIso J X K (boundedCoefficientIdentification J X K)
        hq hqCol hr hrCol).hom ≫ homMk d) ≫ homMk b) :
    let k := spaces.ofKan K
    let H := boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex
    let U := homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
    ∃ (s : U.obj (HomotopyCategory.mk ((boundedMappingFunctor J X).app (op ⦋0⦌) k)) ≅
        U.obj (HomotopyCategory.mk (colimitConeApex q)))
      (t : U.obj (HomotopyCategory.mk ((namedShape J hX a L ha hL haLex hLLex).app (op ⦋0⦌) k)) ≅
        HomotopyCategory.mk z),
      U.map (homMk (homEdge (boundedNaturalComparison J hX a L ha hL haLex hLLex H) k)) ≫ t.hom =
        s.hom ≫ homMk g := by
  dsimp only
  obtain ⟨t, s, ht⟩ := boundedActualComponent_originalSplit J hX a L ha hL haLex hLLex
    M dM hMcof hMw K hr hrCol d hD hSquare
  let U := homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
  let j := fullToSplitColimitIso J X K (boundedCoefficientIdentification J X K) hq hqCol hr hrCol
  let b' := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm b.edge))
  have : IsIso (homMk b) :=
    isIso_homMk_of_edge_eq b' b (SSet.yonedaEquiv.apply_symm_apply b.edge) hb
  exact map_split_square U s t j (asIso (homMk b)) ht hg

end

end HigherToposTheory.HoyoisTestSpaceNaturality
