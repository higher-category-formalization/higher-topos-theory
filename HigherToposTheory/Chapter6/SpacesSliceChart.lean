module

public import HigherToposTheory.Chapter6.SpacesSliceMappingModel
public import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.SpacesDescent.KanOriginalEndpoint
import all HigherToposTheory.Chapter6.SpacesDescent.KanAmbientComparison
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter2.RightMappingComparison
import all HigherToposTheory.Chapter1.SimplicialNerve
import all HigherToposTheory.Chapter2.CartesianEdges
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter5.AccKappaSubcategory
import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalKanModelGap
import all HigherToposTheory.Chapter6.SpacesDescent.KanSliceBifibrantChart
import all HigherToposTheory.Chapter6.SpacesSliceMappingModel

/-!
# The Kan model chart of `S_{/Y}` and the 6.5.1.14 test in spaces (Hub #3459)

[HTT Proposition 6.1.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=561),
[HTT Corollary 6.5.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680),
[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697).

For a map `f : X → Y` of Kan complexes, factor `f = j ≫ q` with `j` a trivial cofibration and
`q` a Kan fibration. The original 6.1.3.13 comparison at the endpoint `Y`
(`exists_kanOriginalEndpoint`) is homotopic to a categorical equivalence
`a : nerve Y → spaces_{/Y}` out of the coherent nerve of Kan fibrations over `Y`; its value at
`q` is the object `spacesEdge q` of `spaces_{/Y}` (`comparison_vertex`). The coherent nerve of
the bifibrant Kan model supplies a triangle `spacesEdge j, spacesEdge q, spacesEdge (j ≫ q)` in
`spaces` whose first edge is an equivalence (`spacesEdge_triangle`), and in any quasicategory
such a triangle identifies `j ≫ q` and `q` as objects of the overcategory
(`nonempty_iso_overcategoryVertex_of_compStruct`). This proves `KanSliceChartAt f`
unconditionally, hence the Kan model of the 6.5.1.14 test in spaces
(`SpacesSliceMapping.hasFinalRelativeTruncation_spacesEdge`).
-/

open CategoryTheory HomotopicalAlgebra SSet Opposite Limits
open CartesianMonoidalCategory MonoidalCategory MonoidalClosed EnrichedOrdinaryCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The Book edge `spacesEdge f` is the coherent nerve edge of the point `f` of the lifted
Kan enrichment, transported along the identification of the nerve with `spaces`. -/
theorem spacesEdge_eq_coherentNerveEdgeOfPoint {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) :
    SSet.yonedaEquiv.symm (spacesEdge f).edge =
      (coherentNerveEdgeOfPoint (C := simplicialEnrichmentULift.{u,u+1} KanCat.{u})
        (b := KanCat.of X) (c := KanCat.of Y)
        (SplitUniverseQuillen.liftPointEquiv.{u,u+1} _ (eHomEquiv SSet.{u}
          (ObjectProperty.homMk f : KanCat.of X ⟶ KanCat.of Y)))).val ≫
        (simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}).hom := by
  let X' := KanCat.of X
  let Y' := KanCat.of Y
  let g : X' ⟶ Y' := ObjectProperty.homMk f
  let D := simplicialEnrichmentULift.{u,u+1} KanCat.{u}
  let i := (simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}).hom
  let x := (coherentNerveVertexEquiv D).symm X'
  let y := (coherentNerveVertexEquiv D).symm Y'
  have hx : i.app (op ⦋0⦌) x = spaces.ofKan X' :=
    simplicialNerveEnrichmentULiftIso_ofObjects KanCat X'
  have hy : i.app (op ⦋0⦌) y = spaces.ofKan Y' :=
    simplicialNerveEnrichmentULiftIso_ofObjects KanCat Y'
  have h :
      coherentHomToRightMapping (C := D) X' Y' ≫ rightMappingSpaceMap i x y ≫
        eqToHom (by rw [hx, hy]) = spacesInternalHomToRightMapping X' Y' := by
    apply (cancel_mono (spacesRightMappingIso X' Y').hom).1
    have hm := simplicialNerveRightMappingULiftIso_comp.{u,u+1} KanCat X' Y'
    change rightMappingSpaceMap i x y ≫ eqToHom (by rw [hx, hy]) ≫
      (spacesRightMappingIso X' Y').hom =
        (coherentNerveRightMappingIsoOfObjects (C := D) X' Y').hom at hm
    rw [coherentHomToRightMapping, spacesInternalHomToRightMapping]
    simp only [Category.assoc, hm, Iso.inv_hom_id, Category.comp_id]
    with_unfolding_all rfl
  let q : (Δ[0] : SSet.{u+1}) ⟶ (SSet.uliftFunctor.{u+1,u}).obj ((ihom X).obj Y) :=
    SSet.const (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} g)))
  have he : edgeOfRightPoint (q ≫ spacesInternalHomToRightMapping X' Y') =
      SSet.yonedaEquiv.symm (spacesEdge f).edge := by
    rw [edgeOfRightPoint, ← rightMappingSpaceIso_probe]
    let r := q ≫ spacesInternalHomToRightMapping X' Y' ≫ (rightMappingSpaceIso _ _).hom
    change _ ≫ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv _ _ _ r).val = _
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv r,
      rightMappingSpaceHomEquiv_vertex_val, Iso.inv_hom_id_assoc]
    congr 2
  rw [← h, ← Category.assoc, ← Category.assoc, edgeOfRightPoint_transport hx hy,
    edgeOfRightPoint_map] at he
  rw [← he]
  congr 1
  let u' : 𝟙_ SSet.{u+1} ⟶ ((show D from X') ⟶[SSet.{u+1}] (show D from Y')) :=
    SplitUniverseQuillen.liftPointEquiv.{u,u+1} _ (eHomEquiv SSet.{u} g)
  have hc := canonicalRightEdge (C := D) (coherentNerveEdgeOfPoint (C := D) u')
  rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply] at hc
  rw [coherentNerveEdgeOfPoint_eq]
  refine Eq.trans ?_ hc
  have hq : q = SSet.const (SSet.unitHomEquiv _ u') := by
    simp only [u', SplitUniverseQuillen.liftPointEquiv_apply]
    with_unfolding_all rfl
  rw [hq]


open BifibrantSliceNerve KanAmbientComparison

local instance (priority := 2000) sliceChartSelfEnrichment : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

attribute [local instance] kanQuillenModelCategory

attribute [local instance] liftedModelCategory

abbrev apexPoint {S : SSet.{u}} (hS : IsCofibrant S ∧ IsFibrant S) :
    (Δ[0] : SSet.{u+1}) ⟶ simplicialNerveFunctor.obj
      (DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} SSet.{u})) :=
  EnrichedOver.nervePoint.{u+1,u+1} (ForgetEnrichment.of SSet.{u+1}
    (liftedApex SSet.{u} S hS : DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} SSet.{u})))

theorem p1_point {S : SSet.{u}} [S.KanComplex] (hS : IsCofibrant S ∧ IsFibrant S) :
    apexPoint hS ≫ ambientNerveIso.hom =
      (SSet.const (spaces.ofKan (KanCat.of S)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  erw [objectVertex_nervePoint]
  change (originalSpacesChart.hom).app _ (((simplicialNerveFunctor.map ambientIso.hom).app _)
    ((coherentNerveVertexEquiv _).symm _)) = _
  rw [nerveMap_vertex_of_object]
  have h : ambientIso.hom.obj (ForgetEnrichment.of SSet.{u+1} (liftedApex SSet.{u} S hS)) =
      KanCat.of S := rfl
  rw [h]
  with_unfolding_all exact simplicialNerveEnrichmentULiftIso_ofObjects.{u, u+1} KanCat.{u} (KanCat.of S)


theorem comparison_vertex_coneDiagram {S : SSet.{u}} (hS : IsCofibrant S ∧ IsFibrant S)
    {v : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}} (h : apexPoint hS ≫ ambientNerveIso.hom = v)
    (b : comparisonSource SSet.{u} S hS) :
    overcategoryConeDiagram v ((simplicialOvercategoryIsoShared v).hom.app (op ⦋0⦌)
      ((kanOriginalSliceComparison.{u} hS h).app (op ⦋0⦌)
        ((coherentNerveVertexEquiv (comparisonSource SSet.{u} S hS)).symm b))) =
    (simplicialJoinStdIso 0 0).hom ≫
      (coherentNerveEdgeOfPoint
        (C := DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} SSet.{u}))
        (b := (BifibrantSliceNerve.projection (liftedApex SSet.{u} S hS)).obj b)
        (c := liftedApex SSet.{u} S hS)
        (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u+1,u} ≫
          (SSet.uliftFunctor.{u+1,u}).map (eHomEquiv SSet.{u} (originalArrow b).hom) ≫
          eqToHom (originalLegHom_eq b))).val ≫ ambientNerveIso.hom := by
  subst h
  have hv := comparisonInObjectUniverse_vertex (D := SSet.{u}) (z := S) (hz := hS) b
  let y := (coherentNerveVertexEquiv (comparisonSource SSet.{u} S hS)).symm b
  let z := (comparisonInObjectUniverse SSet.{u} S hS).app (op ⦋0⦌) y
  have hk : (kanOriginalSliceComparison.{u} hS (rfl : apexPoint hS ≫ ambientNerveIso.hom = _)).app
      (op ⦋0⦌) y = (simplicialOvercategoryPostcomp (apexPoint hS) ambientNerveIso.hom).app (op ⦋0⦌)
        ((simplicialOvercategoryIsoShared (apexPoint hS)).inv.app (op ⦋0⦌) z) := by
    simp only [kanOriginalSliceComparison, eqToHom_refl, Category.comp_id]
    rfl
  let w := (simplicialOvercategoryIsoShared (apexPoint hS)).inv.app (op ⦋0⦌) z
  have h2 : (simplicialOvercategoryIsoShared (apexPoint hS ≫ ambientNerveIso.hom)).hom.app (op ⦋0⦌)
      ((simplicialOvercategoryPostcomp (apexPoint hS) ambientNerveIso.hom).app (op ⦋0⦌) w) =
      (leftJoinExtensionsPostcomp (apexPoint hS) ambientNerveIso.hom).app (op ⦋0⦌)
        ((simplicialOvercategoryIsoShared (apexPoint hS)).hom.app (op ⦋0⦌) w) :=
    congrArg (fun φ ↦ φ.app (op ⦋0⦌) w)
      (simplicialOvercategoryPostcomp_isoShared (apexPoint hS) ambientNerveIso.hom)
  have h3 : (simplicialOvercategoryIsoShared (apexPoint hS)).hom.app (op ⦋0⦌) w = z :=
    congrArg (fun φ ↦ φ.app (op ⦋0⦌) z) (simplicialOvercategoryIsoShared (apexPoint hS)).inv_hom_id
  rw [hk, h2, h3, ← overcategoryConeDiagram_postcomp]
  change overcategoryConeDiagram _ z ≫ _ = _
  rw [hv, Category.assoc]
  rfl

theorem ambient_edge_eq {S : SSet.{u}} [S.KanComplex] (hS : IsCofibrant S ∧ IsFibrant S)
    (b : comparisonSource SSet.{u} S hS) [((originalArrow b).left).KanComplex] :
    (coherentNerveEdgeOfPoint
        (C := DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} SSet.{u}))
        (b := (BifibrantSliceNerve.projection (liftedApex SSet.{u} S hS)).obj b)
        (c := liftedApex SSet.{u} S hS)
        (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u+1,u} ≫
          (SSet.uliftFunctor.{u+1,u}).map (eHomEquiv SSet.{u} (originalArrow b).hom) ≫
          eqToHom (originalLegHom_eq b))).val ≫ ambientNerveIso.hom =
      SSet.yonedaEquiv.symm (spacesEdge (originalArrow b).hom).edge := by
  rw [spacesEdge_eq_coherentNerveEdgeOfPoint, ambientNerveIso, Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc]
  change ((coherentNerveEdgeOfPoint _).map ambientIso.hom).val ≫ _ = _
  rw [coherentNerveEdgeOfPoint_map]
  rw [SplitUniverseQuillen.liftPointEquiv_apply]
  rfl

theorem coneDiagram_injective {K X : SSet.{u}} (p : K ⟶ X)
    {c d : (leftJoinExtensions p) _⦋0⦌}
    (h : overcategoryConeDiagram p c = overcategoryConeDiagram p d) : c = d := by
  rw [overcategoryConeDiagram_eq_right, overcategoryConeDiagram_eq_right] at h
  exact (leftJoinExtensionsSimplexEquiv p ⦋0⦌).injective (Subtype.ext h)

theorem comparison_vertex_shared {S : SSet.{u}} [S.KanComplex] (hS : IsCofibrant S ∧ IsFibrant S)
    (b : comparisonSource SSet.{u} S hS) [((originalArrow b).left).KanComplex] :
    (simplicialOvercategoryIsoShared
        (SSet.const (spaces.ofKan (KanCat.of S)) : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})).hom.app
      (op ⦋0⦌) ((kanOriginalSliceComparison.{u} hS (p1_point hS)).app (op ⦋0⦌)
        ((coherentNerveVertexEquiv (comparisonSource SSet.{u} S hS)).symm b)) =
    sharedOvercategoryVertex (spacesEdge (originalArrow b).hom) := by
  apply coneDiagram_injective
  rw [comparison_vertex_coneDiagram, overcategoryConeDiagram_sharedOvercategoryVertex]
  exact congrArg (fun g ↦ (simplicialJoinStdIso 0 0).hom ≫ g) (ambient_edge_eq hS b)

theorem comparison_vertex {S : SSet.{u}} [S.KanComplex] (hS : IsCofibrant S ∧ IsFibrant S)
    (b : comparisonSource SSet.{u} S hS) [((originalArrow b).left).KanComplex] :
    (kanOriginalSliceComparison.{u} hS (p1_point hS)).app (op ⦋0⦌)
        ((coherentNerveVertexEquiv (comparisonSource SSet.{u} S hS)).symm b) =
    overcategoryVertex (spacesEdge (originalArrow b).hom) := by
  rw [overcategoryVertex, ← comparison_vertex_shared hS b]
  change _ = ((simplicialOvercategoryIsoShared _).hom ≫
    (simplicialOvercategoryIsoShared _).inv).app (op ⦋0⦌) _
  rw [Iso.hom_inv_id]
  rfl

theorem isIso_homMk_of_edge_eq' {C : SSet.{u}} [C.Quasicategory]
    {x y x' y' : C _⦋0⦌} (e : C.Edge x y) (e' : C.Edge x' y')
    (h : e.edge = e'.edge) (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    IsIso (SSet.HomotopyCategory.homMk e') := by
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 he
  have hx : x = x' := by rw [← e.src_eq, h, e'.src_eq]
  have hy : y = y' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst hx; subst hy
  have hee : e = e' := SSet.Edge.ext h
  subst hee
  exact he

theorem joinStd_face (i : Fin 2) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (Prod.mkHom (stdSimplex.δ i) (𝟙 (Δ[0] : SSet.{u}))) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ i.castSucc := by
    fin_cases i <;> decide
  have hnat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  have hi : stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) :=
    CategoryTheory.Functor.map_id stdSimplex ⦋0⦌
  rw [hi, h] at hnat
  exact hnat

/-- In a quasicategory `C`, a triangle `σ` with first edge an equivalence `c → c'`
identifies the objects `e₀₂ : c → d` and `e₁₂ : c' → d` of `C_{/d}` up to isomorphism. -/
public theorem nonempty_iso_overcategoryVertex_of_compStruct {C : SSet.{u}} [C.Quasicategory]
    {c c' d : C _⦋0⦌} {e₀₁ : Edge c c'} {e₁₂ : Edge c' d} {e₀₂ : Edge c d}
    (σ : Edge.CompStruct e₀₁ e₁₂ e₀₂) (he : IsIso (SSet.HomotopyCategory.homMk e₀₁)) :
    Nonempty (SSet.HomotopyCategory.mk (overcategoryVertex e₀₂) ≅
      SSet.HomotopyCategory.mk (overcategoryVertex e₁₂)) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const d
  let t : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm σ.simplex
  let s : LeanFormalizations.Quasicategories.simplicialJoin (Δ[1] : SSet.{u}) Δ[0] ⟶ C := (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫ t
  have hs : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ s = p := by
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
      show AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) from by decide,
      Functor.map_comp, Category.assoc]
    change stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm σ.simplex = _
    rw [σ.δ_zero_yonedaEquiv_symm, e₁₂.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let E : (leftJoinExtensions p) _⦋1⦌ := (leftJoinExtensionsSimplexEquiv p ⦋1⦌).symm ⟨s, hs⟩
  have hface (i : Fin 2) : overcategoryConeDiagram p ((leftJoinExtensions p).δ i E) =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc ≫ t := by
    rw [overcategoryConeDiagram_eq_right]
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (Prod.mkHom (stdSimplex.δ i) (𝟙 (Δ[0] : SSet.{u}))) ≫ s = _
    rw [← Category.assoc, joinStd_face, Category.assoc]
  have h1 : (leftJoinExtensions p).δ 1 E = sharedOvercategoryVertex e₀₂ := by
    apply coneDiagram_injective
    rw [hface, overcategoryConeDiagram_sharedOvercategoryVertex]
    change _ ≫ stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm σ.simplex = _
    rw [σ.δ_one_yonedaEquiv_symm]
  have h0 : (leftJoinExtensions p).δ 0 E = sharedOvercategoryVertex e₁₂ := by
    apply coneDiagram_injective
    rw [hface, overcategoryConeDiagram_sharedOvercategoryVertex]
    change _ ≫ stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm σ.simplex = _
    rw [σ.δ_zero_yonedaEquiv_symm]
  let F : Edge (sharedOvercategoryVertex e₀₂) (sharedOvercategoryVertex e₁₂) := Edge.mk E h1 h0
  let G : Edge (overcategoryVertex e₀₂) (overcategoryVertex e₁₂) :=
    F.map (simplicialOvercategoryIsoShared p).inv
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory _
  have hproj : (simplicialOvercategoryIsoShared p).inv ≫ simplicialOvercategoryProjection p =
      leftJoinExtensionsProjection p := by
    rw [← simplicialOvercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
  have hG : e₀₁.edge = (G.map (simplicialOvercategoryProjection p)).edge := by
    change _ = ((simplicialOvercategoryIsoShared p).inv ≫
      simplicialOvercategoryProjection p).app (op ⦋1⦌) E
    rw [hproj]
    change _ = SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ s)
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
      show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) from by decide]
    change _ = SSet.yonedaEquiv (stdSimplex.δ 2 ≫ SSet.yonedaEquiv.symm σ.simplex)
    rw [σ.δ_two_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hGp := isIso_homMk_of_edge_eq' _ _ hG he
  have := isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection p) G hGp
  exact ⟨asIso (SSet.HomotopyCategory.homMk G)⟩


theorem ambient_edge_eq_apex {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (hX : IsCofibrant X ∧ IsFibrant X) (hY : IsCofibrant Y ∧ IsFibrant Y) (g : X ⟶ Y) :
    (coherentNerveEdgeOfPoint
        (C := DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} SSet.{u}))
        (b := liftedApex SSet.{u} X hX) (c := liftedApex SSet.{u} Y hY)
        (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u+1,u} ≫
          (SSet.uliftFunctor.{u+1,u}).map (eHomEquiv SSet.{u} (C := SSet.{u}) g))).val ≫ ambientNerveIso.hom =
      SSet.yonedaEquiv.symm (spacesEdge g).edge := by
  rw [spacesEdge_eq_coherentNerveEdgeOfPoint, ambientNerveIso, Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc]
  change ((coherentNerveEdgeOfPoint _).map ambientIso.hom).val ≫ _ = _
  rw [coherentNerveEdgeOfPoint_map]
  rw [SplitUniverseQuillen.liftPointEquiv_apply]
  rfl

/-- The morphism of bifibrant objects given by a map of Kan complexes. -/
def apexHom {X Y : SSet.{u}} (hX : IsCofibrant X ∧ IsFibrant X) (hY : IsCofibrant Y ∧ IsFibrant Y)
    (g : X ⟶ Y) :
    ForgetEnrichment.of SSet.{u+1} (liftedApex SSet.{u} X hX) ⟶
      ForgetEnrichment.of SSet.{u+1} (liftedApex SSet.{u} Y hY) :=
  ForgetEnrichment.homOf SSet.{u+1} (eHomEquiv SSet.{u+1} ((down SSet.{u}).inverse.map g))

theorem apexHom_ι {X Y : SSet.{u}} (hX : IsCofibrant X ∧ IsFibrant X)
    (hY : IsCofibrant Y ∧ IsFibrant Y) (g : X ⟶ Y) :
    (DerivedQuillenAdjunction.bifibrantInclusion
        (liftedModelEnrichment.{u,u+1,u} SSet.{u})).forget.map (apexHom hX hY g) =
      (down SSet.{u}).inverse.map g :=
  bifibrantInclusion_fromMap _

theorem eHomEquiv_apexHom {X Y : SSet.{u}} (hX : IsCofibrant X ∧ IsFibrant X)
    (hY : IsCofibrant Y ∧ IsFibrant Y) (g : X ⟶ Y) :
    eHomEquiv SSet.{u+1} (apexHom hX hY g) =
      Functor.LaxMonoidal.ε SSet.uliftFunctor.{u+1,u} ≫
        (SSet.uliftFunctor.{u+1,u}).map (eHomEquiv SSet.{u} g) := by
  have h := point_down (D := SSet.{u}) ((down SSet.{u}).inverse.map g)
  rw [down_up_arrow] at h
  exact h

theorem apexHom_comp {X Y Z : SSet.{u}} (hX : IsCofibrant X ∧ IsFibrant X)
    (hY : IsCofibrant Y ∧ IsFibrant Y) (hZ : IsCofibrant Z ∧ IsFibrant Z) (g : X ⟶ Y) (h : Y ⟶ Z) :
    apexHom hX hZ (g ≫ h) = apexHom hX hY g ≫ apexHom hY hZ h := by
  have e : (DerivedQuillenAdjunction.bifibrantInclusion
        (liftedModelEnrichment.{u,u+1,u} SSet.{u})).forget.map (apexHom hX hZ (g ≫ h)) =
      (DerivedQuillenAdjunction.bifibrantInclusion
        (liftedModelEnrichment.{u,u+1,u} SSet.{u})).forget.map (apexHom hX hY g ≫ apexHom hY hZ h) := by
    rw [Functor.map_comp, apexHom_ι, apexHom_ι, apexHom_ι, Functor.map_comp]
  rw [bifibrantInclusion_map, bifibrantInclusion_map] at e
  exact e

theorem ordinaryPointEdge_apexHom_edge {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (hX : IsCofibrant X ∧ IsFibrant X) (hY : IsCofibrant Y ∧ IsFibrant Y) (g : X ⟶ Y) :
    ((ordinaryPointEdge
        (C := DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} SSet.{u}))
        (apexHom hX hY g)).map ambientNerveIso.hom).edge = (spacesEdge g).edge := by
  change ambientNerveIso.hom.app _ (SSet.yonedaEquiv (coherentNerveEdgeOfPoint
    (C := DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} SSet.{u}))
    (eHomEquiv SSet.{u+1} (apexHom hX hY g))).val) = _
  rw [← SSet.yonedaEquiv_comp, eHomEquiv_apexHom]
  exact (congrArg SSet.yonedaEquiv (ambient_edge_eq_apex hX hY g)).trans
    (Equiv.apply_symm_apply _ _)

theorem compStruct_of_edge_eq {C : SSet.{u}} {x y z x' y' z' : C _⦋0⦌}
    {e₀₁ : Edge x y} {e₁₂ : Edge y z} {e₀₂ : Edge x z}
    {e₀₁' : Edge x' y'} {e₁₂' : Edge y' z'} {e₀₂' : Edge x' z'}
    (σ : Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀₁ : e₀₁.edge = e₀₁'.edge) (h₁₂ : e₁₂.edge = e₁₂'.edge)
    (h₀₂ : e₀₂.edge = e₀₂'.edge) : Nonempty (Edge.CompStruct e₀₁' e₁₂' e₀₂') := by
  have hx : x = x' := by rw [← e₀₁.src_eq, h₀₁, e₀₁'.src_eq]
  have hy : y = y' := by rw [← e₀₁.tgt_eq, h₀₁, e₀₁'.tgt_eq]
  have hz : z = z' := by rw [← e₁₂.tgt_eq, h₁₂, e₁₂'.tgt_eq]
  subst hx hy hz
  obtain rfl : e₀₁ = e₀₁' := Edge.ext h₀₁
  obtain rfl : e₁₂ = e₁₂' := Edge.ext h₁₂
  obtain rfl : e₀₂ = e₀₂' := Edge.ext h₀₂
  exact ⟨σ⟩

/-- Kan complexes are bifibrant in the Kan–Quillen model structure. -/
theorem kanBifibrant (X : SSet.{u}) [X.KanComplex] : IsCofibrant X ∧ IsFibrant X :=
  ⟨(isCofibrant_iff _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance),
    inferInstance⟩

/-- Strict composition of Kan maps gives a triangle in the Book's `spaces`.
No fibration or equivalence condition on either leg is needed. -/
public theorem spacesEdge_compStruct {X Y Z : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    [Z.KanComplex] (j : X ⟶ Z) (q : Z ⟶ Y) :
    Nonempty (Edge.CompStruct (spacesEdge j) (spacesEdge q) (spacesEdge (j ≫ q))) := by
  let hX := kanBifibrant X
  let hY := kanBifibrant Y
  let hZ := kanBifibrant Z
  let i := apexHom hX hZ j
  let p := apexHom hZ hY q
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff i p (i ≫ p)).2 rfl
  let t' := t.map (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u+1}
    (DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} SSet.{u}))))
  let T : SSet.Edge.CompStruct
      (ordinaryPointEdge (C := DerivedQuillenAdjunction.bifibrant
        (liftedModelEnrichment.{u,u+1,u} SSet.{u})) i)
      (ordinaryPointEdge (C := DerivedQuillenAdjunction.bifibrant
        (liftedModelEnrichment.{u,u+1,u} SSet.{u})) p)
      (ordinaryPointEdge (C := DerivedQuillenAdjunction.bifibrant
        (liftedModelEnrichment.{u,u+1,u} SSet.{u})) (i ≫ p)) :=
    SSet.Edge.CompStruct.mk t'.simplex
      (t'.d₂.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge i)))
      (t'.d₀.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge p)))
      (t'.d₁.trans (congrArg SSet.Edge.edge (ordinaryNerve_edge (i ≫ p))))
  have hip : i ≫ p = apexHom hX hY (j ≫ q) := (apexHom_comp hX hZ hY j q).symm
  have h₀₂ : ((ordinaryPointEdge (C := DerivedQuillenAdjunction.bifibrant
      (liftedModelEnrichment.{u,u+1,u} SSet.{u})) (i ≫ p)).map ambientNerveIso.hom).edge =
      (spacesEdge (j ≫ q)).edge := by
    rw [hip]
    exact ordinaryPointEdge_apexHom_edge hX hY (j ≫ q)
  exact compStruct_of_edge_eq (T.map ambientNerveIso.hom)
    (ordinaryPointEdge_apexHom_edge hX hZ j) (ordinaryPointEdge_apexHom_edge hZ hY q) h₀₂

/-- For a trivial cofibration `j` and any `q` of Kan complexes, the Book edges of `j`, `q` and
`j ≫ q` in `spaces` span a triangle whose first edge is an equivalence. -/
public theorem spacesEdge_triangle {X Y Z : SSet.{u}} [X.KanComplex] [Y.KanComplex] [Z.KanComplex]
    (j : X ⟶ Z) (q : Z ⟶ Y) (hc : Cofibration j) (hw : WeakEquivalence j) :
    Nonempty (Edge.CompStruct (spacesEdge j) (spacesEdge q) (spacesEdge (j ≫ q))) ∧
      IsIso (SSet.HomotopyCategory.homMk (spacesEdge j)) := by
  refine ⟨spacesEdge_compStruct j q, ?_⟩
  let hX := kanBifibrant X
  let hZ := kanBifibrant Z
  let i := apexHom hX hZ j
  have hi : Cofibration ((DerivedQuillenAdjunction.bifibrantInclusion
      (liftedModelEnrichment.{u,u+1,u} SSet.{u})).forget.map i) := by
    rw [apexHom_ι]
    have h := (cofibration_iff j).1 hc
    rw [← down_up_arrow (D := SSet.{u}) j] at h
    exact (cofibration_iff _).2 h
  have hi' : WeakEquivalence ((DerivedQuillenAdjunction.bifibrantInclusion
      (liftedModelEnrichment.{u,u+1,u} SSet.{u})).forget.map i) := by
    rw [apexHom_ι]
    have h := (weakEquivalence_iff j).1 hw
    rw [← down_up_arrow (D := SSet.{u}) j] at h
    exact (weakEquivalence_iff _).2 h
  have h₁ : IsIso (ordinaryPointHom (C := DerivedQuillenAdjunction.bifibrant
      (liftedModelEnrichment.{u,u+1,u} SSet.{u})) i) :=
    trivialCofibration_ordinaryPointHom_isIso kanModelHomAxiom i hi hi'
  have h₂ : IsIso (SSet.HomotopyCategory.homMk ((ordinaryPointEdge
      (C := DerivedQuillenAdjunction.bifibrant (liftedModelEnrichment.{u,u+1,u} SSet.{u}))
        i).map ambientNerveIso.hom)) := by
    change IsIso ((SSet.mapHomotopyCategory ambientNerveIso.hom).map
      (ordinaryPointHom (C := DerivedQuillenAdjunction.bifibrant
        (liftedModelEnrichment.{u,u+1,u} SSet.{u})) i))
    infer_instance
  exact isIso_homMk_of_edge_eq' _ _ (ordinaryPointEdge_apexHom_edge hX hZ j) h₂

/-- Every geometric weak equivalence between Kan complexes represents an
isomorphism in `h spaces`. Factor through a trivial fibration and apply the
trivial-cofibration comparison to its section. -/
public theorem isIso_homMk_spacesEdge {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (hf : simplicialGeometricWeakEquivalences f) :
    IsIso (SSet.HomotopyCategory.homMk (spacesEdge f)) := by
  let M := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) f
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff M.i).1 M.hi
  let : Fibration M.p := (fibration_iff _).2 M.hp
  let : M.Z.KanComplex := isFibrant_of_fibration M.p
  let : WeakEquivalence f := (weakEquivalence_iff _).2 hf
  let : WeakEquivalence M.p := weakEquivalence_of_precomp_of_fac M.fac
  let : IsCofibrant Y := (kanBifibrant Y).1
  let sq : CommSq (initial.to M.Z) (initial.to Y) M.p (𝟙 Y) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let s := sq.lift
  have hs : s ≫ M.p = 𝟙 Y := sq.fac_right
  let : IsSplitMono s := IsSplitMono.mk' ⟨M.p, hs⟩
  obtain ⟨⟨t⟩, hi⟩ := spacesEdge_triangle M.i M.p hc hw
  obtain ⟨⟨r⟩, hj⟩ := spacesEdge_triangle s M.p
    ((modelCategoryQuillen.cofibration_iff _).2 inferInstance)
    (weakEquivalence_of_postcomp_of_fac hs)
  rw [← M.fac, ← SSet.HomotopyCategory.homMk_comp_homMk t, isIso_comp_left_iff,
    ← isIso_comp_left_iff (SSet.HomotopyCategory.homMk (spacesEdge s)),
    SSet.HomotopyCategory.homMk_comp_homMk r, hs]
  exact (spacesEdge_triangle (𝟙 Y) (𝟙 Y) inferInstance inferInstance).2

/-- For a trivial cofibration `j` and any `q` of Kan complexes, the objects `j ≫ q` and `q` of
`spaces_{/Y}` are isomorphic in its homotopy category. -/
public theorem nonempty_iso_overcategoryVertex_spacesEdge_comp {X Y Z : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] [Z.KanComplex] (j : X ⟶ Z) (q : Z ⟶ Y) (hc : Cofibration j)
    (hw : WeakEquivalence j) :
    Nonempty (SSet.HomotopyCategory.mk (overcategoryVertex (spacesEdge (j ≫ q))) ≅
      SSet.HomotopyCategory.mk (overcategoryVertex (spacesEdge q))) := by
  obtain ⟨⟨σ⟩, he⟩ := spacesEdge_triangle j q hc hw
  exact nonempty_iso_overcategoryVertex_of_compStruct σ he

theorem overcategoryVertex_spacesEdge_congr {Y Z : SSet.{u}} [Y.KanComplex] [Z.KanComplex]
    {A : Over Y} (q : Z ⟶ Y) (h : A = Over.mk q) [A.left.KanComplex] :
    overcategoryVertex (spacesEdge A.hom) = overcategoryVertex (spacesEdge q) := by
  subst h
  rfl

/-- **The Kan model chart of `S_{/Y}` at `f` (HTT 6.1.3.13 for the Kan model).** -/
public theorem SpacesSliceMapping.kanSliceChartAt_holds {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    SpacesSliceMapping.KanSliceChartAt f := by
  let M := MorphismProperty.factorizationData (trivialCofibrations SSet.{u})
    (fibrations SSet.{u}) f
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff M.i).1 M.hi
  let : Fibration M.p := (fibration_iff _).2 M.hp
  let : M.Z.KanComplex := isFibrant_of_fibration M.p
  let hY := kanBifibrant Y
  obtain ⟨a, ha, hk⟩ := exists_kanOriginalEndpoint hY (p1_point hY)
  unfold SpacesSliceMapping.KanSliceChartAt
  refine ⟨M.Z, M.i, M.p, inferInstance, (weakEquivalence_iff _).1 hw, M.fac, a, ha, ?_⟩
  let b := fromStrictSliceObject hY (SpacesSliceMapping.kanSliceObj M.p)
  have hb' : originalArrow b = Over.mk M.p := originalArrow_ofOriginalArrow _ _
  have hb : strictSliceObject hY b = SpacesSliceMapping.kanSliceObj M.p :=
    Subtype.ext (originalArrow_ofOriginalArrow _ _)
  let : ((originalArrow b).left).KanComplex := by
    rw [hb']
    exact ‹M.Z.KanComplex›
  let : (simplicialOvercategory (SSet.const (spaces.ofKan (KanCat.of Y)) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have h1 := nonempty_iso_app_of_areHomotopic hk
    ((coherentNerveVertexEquiv (comparisonSource SSet.{u} Y hY)).symm b)
  rw [comparison_vertex] at h1
  have h2 : (simplicialNerveFunctor.map (strictSliceChart hY) ≫ a).app (op ⦋0⦌)
      ((coherentNerveVertexEquiv (comparisonSource SSet.{u} Y hY)).symm b) =
      a.app (op ⦋0⦌) ((coherentNerveVertexEquiv (SplitUniverseQuillen.lifted.{u, u + 1}
        (KanSliceBaseChange.KanSlice Y))).symm
        (SpacesSliceMapping.kanSliceObj M.p)) := by
    change a.app _ ((simplicialNerveFunctor.map (strictSliceChart hY)).app _
      ((coherentNerveVertexEquiv (comparisonSource SSet.{u} Y hY)).symm b)) = _
    rw [nerveMap_vertex_of_object]
    change a.app _ ((coherentNerveVertexEquiv _).symm (strictSliceObject hY b)) = _
    rw [hb]
  rw [h2, overcategoryVertex_spacesEdge_congr M.p hb'] at h1
  obtain ⟨e1⟩ := nonempty_iso_overcategoryVertex_spacesEdge_comp M.i M.p hc hw
  obtain ⟨e2⟩ := h1
  have hf : spacesEdge f = spacesEdge (M.i ≫ M.p) := congrArg spacesEdge M.fac.symm
  rw [hf]
  exact ⟨e1 ≪≫ e2.symm⟩

/-- **HTT 6.5.1.14 test in spaces, unconditional Kan model.** If precomposition with `f` on the
strict relative mapping objects into every Kan fibration with `k`-truncated fibers is a weak
equivalence, then `spacesEdge f` has a final relative `k`-truncation. -/
public theorem SpacesSliceMapping.hasFinalRelativeTruncation_spacesEdge {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (k : ℤ)
    (h : ∀ {A : SSet.{u}} (p : A ⟶ Y) [Fibration p],
        (∀ v : (Δ[0] : SSet.{u}) ⟶ Y, IsHomotopyTruncated k (pullback p v)) →
          simplicialGeometricWeakEquivalences
            (RealizationConnectivity.slicePrecomp p f (𝟙 Y) f (Category.comp_id f))) :
    SpacesSliceMapping.HasFinalRelativeTruncation k (spacesEdge f) :=
  SpacesSliceMapping.hasFinalRelativeTruncation_of_kanSliceChartAt f k (SpacesSliceMapping.kanSliceChartAt_holds f) h

end
end HigherToposTheory
