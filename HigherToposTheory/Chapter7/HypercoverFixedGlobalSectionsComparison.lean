module

public import HigherToposTheory.Chapter7.HypercoverCoefficientZigzag
import all HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
public import HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
public import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
public import HigherToposTheory.Chapter6.CatInfinityLexCocone
import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter7.HypercompletionExistence
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# The fixed full and split hypercover comparison into global sections

For a single Kan coefficient, the original full and split DHI colimit
comparisons have the same class after transport across the common bounded
index and into the actual global-sections mapping space. The equations use
the full displayed cocones and their literal radial simplices.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisFullDHI

open HypercoverIndex CoherentHypercoverIndex DerivedHypercoverColimit HypercoverDisplayedColimit
open HoyoisLocalizedComparison StrictHypercoverMapping LocalModelStructure FilteredDiagonalBaseChange
open HypercoverFiniteRefinement
open CoskeletalHypercoverEffectivity.FiniteMatchingComparison (coneApex_restrict)

universe u

attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = LocalModelStructure.localEquivalences J)

local notation "B" => BoundedCoefficientIndex J X
local notation "Full" => IndexNerve (ObjectClass.all J X)

abbrev boundedLocalDiagram (K : KanCat.{u}) : B ⟶ spaces.{u} :=
  boundedSplitProjection J X ≫ localDiagram (J := J) (X := X) M dM K

/-- Restriction of the actual local coefficient map to the common bounded index. -/
def boundedCoefficientHomotopy (K : KanCat.{u}) :
    SSet.Homotopy (boundedSplitProjection J X ≫ strictDiagram K) (boundedLocalDiagram J X M dM K) :=
  SliceClassification.homotopyPrecomp (boundedSplitProjection J X) (coefficientHomotopy M dM K)

/-- Restriction of the original augmentation into the same local mapping diagram. -/
def boundedAugmentationHomotopy (K : KanCat.{u}) :
    SSet.Homotopy (SSet.const (value M dM (X := X) K)) (boundedLocalDiagram J X M dM K) := by
  rw [← SSet.comp_const (boundedSplitProjection J X)]
  exact SliceClassification.homotopyPrecomp (boundedSplitProjection J X)
    (augmentationHomotopy (J := J) (X := X) M dM K)

include hMcof hMw in
private theorem boundedSplitCospan_triangle (K : KanCat.{u}) :
    Nonempty (Edge.CompStruct
      ((functorSimplicialSetEdgeEquiv _ _).symm
        (restrictConstantHomotopy (boundedSplitProjection J X) (comparisonCylinder M dM hMcof hMw K)))
      ((functorSimplicialSetEdgeEquiv _ _).symm (boundedAugmentationHomotopy J X M dM K))
      ((functorSimplicialSetEdgeEquiv _ _).symm (boundedCoefficientHomotopy J X M dM K))) := by
  obtain ⟨t⟩ := comparisonCylinder_triangle (J := J) (X := X) M dM hMcof hMw K
  have h : natTransHom (comparisonCylinder (J := J) (X := X) M dM hMcof hMw K) ≫
      natTransHom (augmentationHomotopy (J := J) (X := X) M dM K) =
      natTransHom (coefficientHomotopy (J := J) (X := X) M dM K) :=
    HomotopyCategory.homMk_comp_homMk t
  let i := boundedSplitProjection J X
  have hconst : i ≫ SSet.const (value M dM (X := X) K) = SSet.const _ := SSet.comp_const _ _
  have h' := congrArg (natTransWhiskerLeft i rfl rfl) h
  rw [natTransWhiskerLeft_comp i rfl hconst rfl] at h'
  rw [natTransWhiskerLeft_natTransHom _ _ _ _
      (restrictConstantHomotopy i (comparisonCylinder M dM hMcof hMw K)),
    natTransWhiskerLeft_natTransHom _ _ _ _ (boundedAugmentationHomotopy J X M dM K),
    natTransWhiskerLeft_natTransHom _ _ _ _ (boundedCoefficientHomotopy J X M dM K)] at h'
  · let : (functorSimplicialSet B spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
    exact ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h'
  all_goals rfl

include hMcof hMw in
/-- A transported bounded comparison composes with the original bounded augmentation
to the transported original coefficient map. The equality is realized by a triangle. -/
theorem exists_boundedDerivedLocalizationCospan (K : KanCat.{u})
    (H : SSet.Homotopy (boundedCoefficientDiagram J X K) (SSet.const (value M dM (X := X) K)))
    (hH : homMk ((functorSimplicialSetEdgeEquiv _ _).symm H) =
      (boundedCoefficientIdentification J X K).hom ≫
        homMk ((functorSimplicialSetEdgeEquiv _ _).symm
          (restrictConstantHomotopy (boundedSplitProjection J X) (comparisonCylinder M dM hMcof hMw K)))) :
    ∃ E : SSet.Homotopy (boundedCoefficientDiagram J X K) (boundedLocalDiagram J X M dM K),
      homMk ((functorSimplicialSetEdgeEquiv _ _).symm E) =
        (boundedCoefficientIdentification J X K).hom ≫
          homMk ((functorSimplicialSetEdgeEquiv _ _).symm (boundedCoefficientHomotopy J X M dM K)) ∧
      Nonempty (Edge.CompStruct ((functorSimplicialSetEdgeEquiv _ _).symm H)
        ((functorSimplicialSetEdgeEquiv _ _).symm (boundedAugmentationHomotopy J X M dM K))
        ((functorSimplicialSetEdgeEquiv _ _).symm E)) := by
  let : (functorSimplicialSet B spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    ((boundedCoefficientIdentification J X K).hom ≫ homMk
      ((functorSimplicialSetEdgeEquiv _ _).symm (boundedCoefficientHomotopy J X M dM K)))
  let E := functorSimplicialSetEdgeEquiv (boundedCoefficientDiagram J X K) (boundedLocalDiagram J X M dM K) e
  have hE : homMk ((functorSimplicialSetEdgeEquiv _ _).symm E) =
      (boundedCoefficientIdentification J X K).hom ≫
        homMk ((functorSimplicialSetEdgeEquiv _ _).symm (boundedCoefficientHomotopy J X M dM K)) :=
    (congrArg homMk ((functorSimplicialSetEdgeEquiv _ _).symm_apply_apply e)).trans he
  obtain ⟨t⟩ := boundedSplitCospan_triangle J X M dM hMcof hMw K
  refine ⟨E, hE, ArrowHomotopyComparison.compStruct_of_homMk_comp_eq ?_⟩
  erw [hH, hE, Category.assoc]
  exact congrArg ((boundedCoefficientIdentification J X K).hom ≫ ·)
    (HomotopyCategory.homMk_comp_homMk t)

section NativeComparison

variable (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (F : bifibrantNerve M ⟶ Hypersheaves J)
  (hF : F ≫ (hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
    bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ injectivePresheafComparison C I hIcof hIw)
  (heF : SSet.categoricalEquivalences F)
  (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)

/-- The full and split comparisons into the native global-sections mapping space,
with the original colimit cones and radial-leg equations. -/
abbrev FixedFullSplitGlobalSectionsComparison (hX : IsTerminal X)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) (K : KanCat.{u}) : Prop :=
    let π := namedGlobalSections J hX a L ha hL haLex hLLex
    let x := hypercompleteVertex J M hMcof dM F (representableSSet X)
    let Y := rightMappingSpace x (π.inverseImage.app (op ⦋0⦌) (spaces.ofKan K))
    let y := value M dM (X := X) K
    let U := homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
    let i := smallOppositeInclusion J X
    let j := boundedSplitProjection J X
    let H₀ := comparisonCylinder (X := X) M dM hMcof hMw K
    let s := boundedCoefficientIdentification J X K
    IsFinal (Hypersheaves J) x ∧
      ∃ (hY : Y.KanComplex)
        (b : Edge (liftedAugmentationValue M dM (X := X) K) (spaces.ofKan ⟨Y, hY⟩)),
        IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge) ∧
        ∃ (q : simplicialRightCone (Full).op ⟶ spaces.{u})
          (hq : colimitConeDiagram q = coefficientDiagram J X K) (hc : IsColimitDiagram q)
          (e : Edge (colimitConeApex q) y)
          (H : SSet.Homotopy (boundedCoefficientDiagram J X K) (SSet.const y))
          (E : SSet.Homotopy (boundedCoefficientDiagram J X K) (boundedLocalDiagram J X M dM K)),
          (homMk e = (fullToBoundedColimitIso J X K hq hc).hom ≫
            (mapHomotopyCategory (spaceColimitFunctor B)).map s.hom ≫
            homMk (comparisonEdge (restrictConstantHomotopy j H₀))) ∧
          (∃ t : simplicialJoin (Full).op (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u},
            joinIntervalConeInclusion (Full).op 0 ≫ t = q ∧
              simplicialJoinInr (Full).op Δ[1] ≫ t = SSet.yonedaEquiv.symm e.edge) ∧
          (homMk ((functorSimplicialSetEdgeEquiv _ _).symm H) =
            s.hom ≫ homMk ((functorSimplicialSetEdgeEquiv _ _).symm (restrictConstantHomotopy j H₀))) ∧
          (homMk ((functorSimplicialSetEdgeEquiv _ _).symm E) =
            s.hom ≫ homMk ((functorSimplicialSetEdgeEquiv _ _).symm (boundedCoefficientHomotopy J X M dM K))) ∧
          Nonempty (Edge.CompStruct ((functorSimplicialSetEdgeEquiv _ _).symm H)
            ((functorSimplicialSetEdgeEquiv _ _).symm (boundedAugmentationHomotopy J X M dM K))
            ((functorSimplicialSetEdgeEquiv _ _).symm E)) ∧
          (homMk (displayedCocone (simplicialRightConeFunctor.map i ≫ q)
              (colimitConeDiagram_restrict i q hq)) ≫
            homMk ((e.ofEq (coneApex_restrict i q).symm rfl).map (diagonalFunctor B spaces.{u})) =
            homMk ((functorSimplicialSetEdgeEquiv _ _).symm H) ≫
              eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex B spaces.{u} y).symm)) ∧
          ∃ g, Nonempty (Edge.CompStruct ((edgeULiftUp e).map spacesValueUniverseLift.{u}) b g) ∧
            (∀ v : B _⦋0⦌,
              U.map (homMk (displayedConeLeg q hq rfl (i.app (op ⦋0⦌) v))) ≫ homMk g =
                U.map (homMk (SliceClassification.homEdge H v) ≫
                  eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex y v))) ≫ homMk b) ∧
            ∃ (r : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u})
              (hr : colimitConeDiagram r = strictDiagram K) (hd : IsColimitDiagram r)
              (d : Edge (colimitConeApex r) y),
              (homMk (displayedCocone r hr) ≫ homMk (d.map (diagonalFunctor (comparisonIndex J X) spaces.{u})) =
                homMk ((functorSimplicialSetEdgeEquiv _ _).symm H₀) ≫
                  eqToHom (congrArg HomotopyCategory.mk
                    (coconeDiagonal_eq_constVertex (comparisonIndex J X) spaces.{u} y).symm)) ∧
              (∀ v : (comparisonIndex J X) _⦋0⦌,
                homMk (displayedConeLeg r hr rfl v) ≫ homMk d =
                  homMk (SliceClassification.homEdge H₀ v) ≫
                    eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex y v))) ∧
              homMk g = U.map ((fullToSplitColimitIso J X K s hq hc hr hd).hom ≫ homMk d) ≫ homMk b

include dI hF heF in
/-- The fixed full and split DHI global-sections comparison of Hoyois (5.2).
The map into the native right mapping space comes from the actual bounded mate.
Its class agrees with the original split displayed-cocone factor. -/
theorem exists_fixedFullSplitGlobalSectionsComparison (hX : IsTerminal X)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) (K : KanCat.{u}) :
    FixedFullSplitGlobalSectionsComparison J X M dM hMcof hMw F a L ha hL hX haLex hLLex K := by
  dsimp only [FixedFullSplitGlobalSectionsComparison]
  obtain ⟨hx, hY, b, hb⟩ :=
    exists_globalSectionsEndpoint M I hMcof hMw hIcof hIw dM dI F hF heF a L ha hL hX haLex hLLex K
  obtain ⟨q, hq, hc⟩ := exists_coefficient_colimit J X K
  let s := boundedCoefficientIdentification J X K
  let H₀ := comparisonCylinder (X := X) M dM hMcof hMw K
  obtain ⟨H, e, hH, he, hFull, hFullLeg, r, hr, hd, d, hSplit, hSplitLeg, hEq⟩ :=
    exists_originalFullSplitComparison J X K H₀ s hq hc
  obtain ⟨E, hE, hTriangle⟩ := exists_boundedDerivedLocalizationCospan J X M dM hMcof hMw K H hH
  have he₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      simplicialRightConePoint.app _ ≫ q := by
    exact (SSet.stdSimplex.δ_comp_yonedaEquiv_symm e.edge 1).trans
      ((congrArg SSet.yonedaEquiv.symm e.src_eq).trans (SSet.yonedaEquiv.symm_apply_apply _))
  have hJoin := FiniteLimitColimit.exists_coconeInterval q _ he₀
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom
    (homMk ((edgeULiftUp e).map spacesValueUniverseLift.{u}) ≫ homMk b)
  let U := homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
  have heU : U.map (homMk e) = homMk ((edgeULiftUp e).map spacesValueUniverseLift.{u}) := by
    change (mapHomotopyCategory spacesValueUniverseLift.{u}).map
      ((homotopyCategoryULiftUp.{u + 2} spaces.{u}).map (homMk e)) = _
    rw [homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk]
  have hLeg v := congrArg U.map (hFullLeg v)
  simp only [CategoryTheory.Functor.map_comp, heU] at hLeg
  refine ⟨hx, hY, b, hb, q, hq, hc, e, H, E, he, hJoin, hH, hE, hTriangle, hFull, g,
    ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hg.symm, ?_,
    r, hr, hd, d, hSplit, hSplitLeg, ?_⟩
  · intro v
    rw [hg, ← Category.assoc, hLeg]
    exact congrArg (· ≫ homMk b) (U.map_comp _ _).symm
  · rw [hg, ← heU, hEq]

end NativeComparison

/-- The local and injective model presentations and the two reflectors used by the fixed
global-sections comparison on an ordinary site. -/
structure FixedGlobalSectionsSiteData {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) where
  M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})
  I : ModelCategory (Cᵒᵖ ⥤ SSet.{u})
  hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}
  hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J
  hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}
  hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u}
  dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)
  dI : letI := I; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)
  F : bifibrantNerve M ⟶ Hypersheaves J
  hF : F ≫ (hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
    bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ injectivePresheafComparison C I hIcof hIw
  heF : SSet.categoricalEquivalences F
  a : presheaves (nerve C) ⟶ Sheaves J
  L : Sheaves J ⟶ Hypersheaves J
  ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι
  hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι
  haLex : IsLeftExact a
  hLLex : IsLeftExact L

private theorem hasFunctorialFibrantFactorization {D : Type*} [Category D] [ModelCategory D]
    (h : IsCombinatorialModelCategory.{u} D) :
    HasFunctorialFactorization (trivialCofibrations D) (fibrations D) := by
  let := h.isLocallyPresentable
  obtain ⟨G, _, hG⟩ := h.exists_generatingTrivialCofibrations
  rw [hG, ← (trivialCofibrations_eq_weakSaturation_iff_rlp G).1 hG]
  exact hasFunctorialFactorization_smallObject G

/-- Choose the model and reflector inputs on the original site. The two functorial replacements
come from small generating trivial cofibrations of the respective model structures. -/
noncomputable def fixedGlobalSectionsSiteData {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) : FixedGlobalSectionsSiteData J := Classical.choice (by
  obtain ⟨M, hMcof, hMw, _, hMcomb, _, _, _, _⟩ := exists_localModelStructure_hypercompletion J
  let : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.2.1
  have hIgen : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨I, G, H, _, _, hIcof, hIw, _, hIlocal, hIG, hIH⟩ :=
    exists_injectiveDiagramModelCategory Cᵒᵖ SSet.{u} SSet.modelCategoryQuillen.I
      SSet.modelCategoryQuillen.J hIgen SSet.modelCategoryQuillen.fibrations_eq.symm
  let hIcomb : letI := I; IsCombinatorialModelCategory.{u} (Cᵒᵖ ⥤ SSet.{u}) :=
    ⟨hIlocal, ⟨G, inferInstance, hIG⟩, ⟨H, inferInstance, hIH⟩⟩
  let dM := by
    letI := M
    let := hasFunctorialFibrantFactorization hMcomb
    exact functorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)
  let dI := by
    letI := I
    let := hasFunctorialFibrantFactorization hIcomb
    exact functorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)
  obtain ⟨F, hF, heF⟩ :=
    exists_categoricalEquivalence_hypercompletion_localModel_unconditional J M I hMcof hMw hIcof hIw
  obtain ⟨a, ha, haLex⟩ := isGeometricPushforward_sheavesOnSite_ι (nerveTopology J)
  let : (Sheaves J).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := IsInfinityTopos.exists_accessibleLeftExactLocalization_hypercompletion
    (isInfinityTopos_sheavesOnSite (nerveTopology J))
  exact ⟨⟨M, I, hMcof, hMw, hIcof, hIw, dM, dI, F, hF, heF, a, L, ha, hL.adjunction,
    haLex, hL.leftExact⟩⟩)

/-- The fixed comparison for any small ordinary site with a terminal object. -/
theorem exists_fixedFullSplitGlobalSectionsComparison_of_site {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (X : C) (hX : IsTerminal X) (K : KanCat.{u}) :
    let D := fixedGlobalSectionsSiteData J
    FixedFullSplitGlobalSectionsComparison J X D.M D.dM D.hMcof D.hMw D.F
      D.a D.L D.ha D.hL hX D.haLex D.hLLex K :=
  let D := fixedGlobalSectionsSiteData J
  exists_fixedFullSplitGlobalSectionsComparison J X D.M D.dM D.hMcof D.hMw
    D.I D.hIcof D.hIw D.dI D.F D.hF D.heF D.a D.L D.ha D.hL hX D.haLex D.hLLex K

end

end HigherToposTheory.HoyoisFullDHI
