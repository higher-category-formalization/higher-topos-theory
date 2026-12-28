module

public import HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
public import HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
public import HigherToposTheory.Chapter6.SpacesUniverseEmbedding
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter6.AdjunctionUniverseLift
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# The fixed-coefficient Hoyois colimit mate

For the selected localization cylinder of a single Kan coefficient, the chosen
space-colimit adjunction recovers both the displayed cocone and each of its
radial legs. This is the split-index comparison underlying Hoyois (5.2).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HomotopicalAlgebra MorphismProperty
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.FilteredDiagonalBaseChange (diagonalFunctor)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder uliftStdIso)
open scoped Simplicial

namespace HigherToposTheory.HoyoisLocalizedComparison

open HypercoverDisplayedColimit

universe u

attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (replacement : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u}))
    (fibrations (Cᵒᵖ ⥤ SSet.{u})))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = LocalModelStructure.localEquivalences J)

/-- The fixed comparison uses the adjunction induced by the chosen colimit section. -/
abbrev colimitAdjunction (I : SSet.{u + 1}) [FunctorToTypes.Small.{u} I] :
    mapHomotopyCategory (spaceColimitFunctor I) ⊣ mapHomotopyCategory (diagonalFunctor I spaces.{u}) :=
  spaceColimitSectionAdjunction I

@[expose] def restrictedComparisonCylinder {I : SSet.{u + 1}}
    (i : I ⟶ comparisonIndex J X) (K : KanCat.{u}) :
    SSet.Homotopy (i ≫ strictDiagram K) (SSet.const (value M replacement (X := X) K)) :=
  restrictConstantHomotopy i (comparisonCylinder M replacement hMcof hMw K)

/-- Colimit comparison over any small shape mapping to the original completed split index. -/
@[expose] def restrictedColimitComparison {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (i : I ⟶ comparisonIndex J X) (K : KanCat.{u}) :
    Edge ((spaceColimitFunctor I).app (op ⦋0⦌) (coconeDiagramVertex
      (i ≫ strictDiagram (J := J) (X := X) K))) (value M replacement (X := X) K) :=
  comparisonEdge (restrictedComparisonCylinder M replacement hMcof hMw i K)

theorem restrictedColimitComparison_mate {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (i : I ⟶ comparisonIndex J X) (K : KanCat.{u}) :
    let F := i ≫ strictDiagram K
    let x := value M replacement (X := X) K
    (colimitAdjunction I).homEquiv (HomotopyCategory.mk (coconeDiagramVertex F))
        (HomotopyCategory.mk x)
        (homMk (restrictedColimitComparison M replacement hMcof hMw i K)) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm
        (restrictedComparisonCylinder M replacement hMcof hMw i K)) ≫
      eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I _ x).symm) :=
  (exists_colimitComparisonEdge (restrictedComparisonCylinder M replacement hMcof hMw i K)).choose_spec

/-- The restricted comparison, composed with the entire displayed cocone, is the
restriction of the selected comparison cylinder in the homotopy category. -/
theorem restrictedColimitComparison_cocone {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (i : I ⟶ comparisonIndex J X) (K : KanCat.{u}) :
    let F := i ≫ strictDiagram K
    let x := value M replacement (X := X) K
    homMk (spaceColimitUnit (coconeDiagramVertex F)) ≫
        homMk ((restrictedColimitComparison M replacement hMcof hMw i K).map
          (diagonalFunctor I spaces.{u})) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm
        (restrictedComparisonCylinder M replacement hMcof hMw i K)) ≫
      eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I _ x).symm) :=
  comparisonEdge_cocone _

/-- Each literal radial leg over the restricted index, followed by the mate,
gives the component of the selected comparison restricted to that stage. -/
theorem restrictedColimitComparison_leg {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (i : I ⟶ comparisonIndex J X) (K : KanCat.{u}) (j : I _⦋0⦌) :
    homMk (spaceColimitLeg (i ≫ strictDiagram K) j) ≫
        homMk (restrictedColimitComparison M replacement hMcof hMw i K) =
      homMk (SliceClassification.homEdge
        (restrictedComparisonCylinder M replacement hMcof hMw i K) j) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (constMap_app_vertex (value M replacement (X := X) K) j)) :=
  comparisonEdge_leg _ j

/-- The full original completed split index lifted once, so that its diagrams
have a colimit in the next Book space universe. -/
abbrev largeComparisonIndex (J : GrothendieckTopology C) (X : C) :=
  SSet.uliftFunctor.{u + 2, u + 1}.obj (comparisonIndex J X)

abbrev largeStrictDiagram (K : KanCat.{u}) :
    largeComparisonIndex J X ⟶ spaces.{u + 1} :=
  SSet.uliftFunctor.{u + 2, u + 1}.map (strictDiagram K) ≫ spacesValueUniverseLift.{u}

abbrev largeTarget (K : KanCat.{u}) : spaces.{u + 1} _⦋0⦌ :=
  spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (value M replacement (X := X) K))

def largeComparisonCylinder (K : KanCat.{u}) :
    SSet.Homotopy (largeStrictDiagram (J := J) (X := X) K)
      (SSet.const (largeTarget M replacement (X := X) K)) := by
  let H := comparisonCylinder (J := J) (X := X) M replacement hMcof hMw K
  let t := (AdjunctionUniverseLift.uliftIntervalProdIso.{u + 1, u + 2} (comparisonIndex J X)).hom
  refine simplicialHomotopyOfCylinder (t ≫ SSet.uliftFunctor.{u + 2, u + 1}.map H.h ≫ spacesValueUniverseLift.{u}) ?_ ?_
  · rw [← Category.assoc, AdjunctionUniverseLift.uliftIntervalProdIso_ι₀,
      ← SSet.uliftFunctor.{u + 2, u + 1}.map_comp_assoc, H.h₀]
  · rw [← Category.assoc, AdjunctionUniverseLift.uliftIntervalProdIso_ι₁,
      ← SSet.uliftFunctor.{u + 2, u + 1}.map_comp_assoc, H.h₁]
    change SSet.uliftFunctor.{u + 2, u + 1}.map (SSet.const (value M replacement (X := X) K)) ≫
      spacesValueUniverseLift.{u} = _
    exact SSet.const_comp _ _

instance largeComparisonIndex_small : FunctorToTypes.Small.{u + 1}
    (largeComparisonIndex J X) := fun n ↦
  Small.mk' (Equiv.ulift : ULift.{u + 2} ((comparisonIndex J X).obj n) ≃ _)

/-- The map out of the actual colimit over the full completed split index, in the
next space universe. It is the mate of the original comparison cylinder. -/
def fullColimitComparison (K : KanCat.{u}) :
    Edge ((spaceColimitFunctor (largeComparisonIndex J X)).app (op ⦋0⦌)
      (coconeDiagramVertex (largeStrictDiagram K))) (largeTarget M replacement (X := X) K) :=
  comparisonEdge (largeComparisonCylinder (J := J) M replacement hMcof hMw K)

theorem fullColimitComparison_mate (K : KanCat.{u}) :
    let I := largeComparisonIndex J X
    let x := largeTarget M replacement (X := X) K
    (colimitAdjunction I).homEquiv (HomotopyCategory.mk (coconeDiagramVertex (largeStrictDiagram K)))
        (HomotopyCategory.mk x) (homMk (fullColimitComparison M replacement hMcof hMw K)) =
      homMk ((functorSimplicialSetEdgeEquiv (largeStrictDiagram K) (SSet.const x)).symm
        (largeComparisonCylinder (J := J) M replacement hMcof hMw K)) ≫
      eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I _ x).symm) :=
  (exists_colimitComparisonEdge
    (largeComparisonCylinder (J := J) M replacement hMcof hMw K)).choose_spec

/-- The full lifted comparison composes with the entire displayed cocone to
give the lift of the selected comparison cylinder in the homotopy category. -/
theorem fullColimitComparison_cocone (K : KanCat.{u}) :
    let I := largeComparisonIndex J X
    let F := largeStrictDiagram K
    let x := largeTarget M replacement (X := X) K
    homMk (spaceColimitUnit (coconeDiagramVertex F)) ≫
        homMk ((fullColimitComparison M replacement hMcof hMw K).map
          (diagonalFunctor I spaces.{u + 1})) =
      homMk ((functorSimplicialSetEdgeEquiv F (SSet.const x)).symm
        (largeComparisonCylinder (J := J) M replacement hMcof hMw K)) ≫
      eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex I _ x).symm) :=
  comparisonEdge_cocone _

/-- Each literal radial leg over the whole lifted index, followed by the mate,
gives the component of the lifted selected comparison at that stage. -/
theorem fullColimitComparison_leg (K : KanCat.{u}) (j : (largeComparisonIndex J X) _⦋0⦌) :
    homMk (spaceColimitLeg (largeStrictDiagram K) j) ≫
        homMk (fullColimitComparison M replacement hMcof hMw K) =
      homMk (SliceClassification.homEdge
        (largeComparisonCylinder (J := J) M replacement hMcof hMw K) j) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (constMap_app_vertex (largeTarget M replacement (X := X) K) j)) :=
  comparisonEdge_leg _ j

/-- The source vertex of the full comparison is the apex of the Book's colimit cone
on the transported original diagram. -/
theorem fullColimitComparison_source_isColimit (K : KanCat.{u}) :
    let I := largeComparisonIndex J X
    let F := largeStrictDiagram (J := J) (X := X) K
    let v := coconeDiagramVertex F
    let q := spaceColimitCone I ≫ evalAtVertex v spaces.{u + 1}
    simplicialRightConeDiagram.app I ≫ q = F ∧ IsColimitDiagram q ∧
      (spaceColimitFunctor I).app (op ⦋0⦌) v = colimitConeApex q :=
  spaceColimitFunctor_vertex (largeStrictDiagram K)

private theorem homEdge_cast_target_edge {I Y : SSet.{u}} {F G G' : I ⟶ Y}
    (h : G = G') (H : SSet.Homotopy F G) (j : I _⦋0⦌) :
    (SliceClassification.homEdge (h ▸ H) j).edge = (SliceClassification.homEdge H j).edge := by
  cases h
  rfl

/-- The restricted component is the very same edge at the corresponding original stage. -/
theorem restrictedComparisonCylinder_component_edge {I : SSet.{u + 1}}
    (i : I ⟶ comparisonIndex J X) (K : KanCat.{u}) (j : I _⦋0⦌) :
    (SliceClassification.homEdge (restrictedComparisonCylinder M replacement hMcof hMw i K) j).edge =
      (SliceClassification.homEdge (comparisonCylinder M replacement hMcof hMw K)
        (i.app (op ⦋0⦌) j)).edge := by
  let H := comparisonCylinder (J := J) (X := X) M replacement hMcof hMw K
  let x := value M replacement (X := X) K
  have h := SliceClassification.homEdge_homotopyPrecomp i H j
  have h' := homEdge_cast_target_edge (SSet.comp_const i x)
    (SliceClassification.homotopyPrecomp i H) j
  exact h'.trans (congrArg (fun e ↦ e.edge) h)

/-- The component of the lifted cylinder is the universe lift of the original
component at the same stage, including the standard-simplex transport. -/
theorem largeComparisonCylinder_component_yoneda (K : KanCat.{u}) (j : (comparisonIndex J X) _⦋0⦌) :
    SSet.yonedaEquiv.symm (SliceClassification.homEdge
        (largeComparisonCylinder (J := J) M replacement hMcof hMw K) (ULift.up j)).edge =
      (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ SSet.uliftFunctor.{u + 2, u + 1}.map (SSet.yonedaEquiv.symm
        (SliceClassification.homEdge (comparisonCylinder M replacement hMcof hMw K) j).edge) ≫
        spacesValueUniverseLift.{u} := by
  let H := comparisonCylinder (J := J) (X := X) M replacement hMcof hMw K
  rw [SliceClassification.homEdge_yoneda, SliceClassification.homEdge_yoneda]
  change IntervalCorrespondence.intervalEdge (ULift.up j :
      (largeComparisonIndex J X) _⦋0⦌) ≫
    ((AdjunctionUniverseLift.uliftIntervalProdIso (comparisonIndex J X)).hom ≫
      SSet.uliftFunctor.{u + 2, u + 1}.map H.h ≫ spacesValueUniverseLift.{u}) =
    (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      SSet.uliftFunctor.{u + 2, u + 1}.map (IntervalCorrespondence.intervalEdge j ≫ H.h) ≫ spacesValueUniverseLift.{u}
  rw [← Category.assoc, ← Category.assoc, AdjunctionUniverseLift.uliftIntervalProdIso_intervalEdge,
    Functor.map_comp]
  simp only [Category.assoc]

section OriginalUniverse

open DerivedHypercoverColimit

/-- The selected comparison factors through the supplied original-universe
colimit and recovers its component along every original radial leg. -/
theorem exists_originalColimitComparison_readback
    {q : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u}}
    (K : KanCat.{u}) (hq : colimitConeDiagram q = strictDiagram K) (hc : IsColimitDiagram q) :
    let H := comparisonCylinder (J := J) (X := X) M replacement hMcof hMw K
    let x := value M replacement (X := X) K
    ∃ e : Edge (colimitConeApex q) x,
      (homMk (displayedCocone q hq) ≫
        homMk (e.map (diagonalFunctor (comparisonIndex J X) spaces.{u})) =
          homMk ((functorSimplicialSetEdgeEquiv _ _).symm H) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (coconeDiagonal_eq_constVertex (comparisonIndex J X) spaces.{u} x).symm)) ∧
      ∀ j : (comparisonIndex J X) _⦋0⦌,
        homMk (displayedConeLeg q hq rfl j) ≫ homMk e =
          homMk (SliceClassification.homEdge H j) ≫
            eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex x j)) := by
  dsimp only
  let H := comparisonCylinder (J := J) (X := X) M replacement hMcof hMw K
  obtain ⟨e, he⟩ := exists_displayedCoconeFactor q hc hq H
  exact ⟨e, he, cocone_leg_class q hq rfl _ (displayedCocone_edge q hq) H e he⟩

/-- The canonical bounded apex isomorphism preserves the entire restricted
cocone and identifies its original factor with the chosen mate. -/
theorem originalColimitComparison_restrict
    {q : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u}}
    (K : KanCat.{u}) (hq : colimitConeDiagram q = strictDiagram K) (hc : IsColimitDiagram q)
    (e : Edge (colimitConeApex q) (value M replacement (X := X) K))
    (he : homMk (displayedCocone q hq) ≫
        homMk (e.map (diagonalFunctor (comparisonIndex J X) spaces.{u})) =
      homMk ((functorSimplicialSetEdgeEquiv _ _).symm
        (comparisonCylinder (J := J) (X := X) M replacement hMcof hMw K)) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex
          (comparisonIndex J X) spaces.{u} (value M replacement (X := X) K)).symm)) :
    let i := boundedSplitProjection J X
    let r := simplicialRightConeFunctor.map i ≫ q
    let j := splitToBoundedColimitIso J X hq hc
    (homMk (displayedCocone r (colimitConeDiagram_restrict i q hq)) ≫
      (mapHomotopyCategory (diagonalFunctor (BoundedCoefficientIndex J X) spaces.{u})).map
        (eqToHom (congrArg HomotopyCategory.mk
          (CoskeletalHypercoverEffectivity.FiniteMatchingComparison.coneApex_restrict i q)) ≫ j.hom) =
        homMk (spaceColimitUnit (coconeDiagramVertex (i ≫ strictDiagram K)))) ∧
    homMk e = j.hom ≫ homMk (restrictedColimitComparison M replacement hMcof hMw i K) := by
  dsimp only
  let i := boundedSplitProjection J X
  have hr : IsColimitDiagram (simplicialRightConeFunctor.map i ≫ q) :=
    (isColimitDiagram_restrict_iff (boundedSplitProjection_cofinal J X) q).mp hc
  exact ⟨restrictedColimitIso_unit i hq hr, restrictedCoconeFactor_mate i hq hr _ e he⟩

/-- The original-universe colimit factor through the displayed apex agrees
with the mate on the common bounded split index. -/
theorem exists_originalColimitComparison
    {q : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u}}
    (K : KanCat.{u}) (hq : simplicialRightConeDiagram.app _ ≫ q = strictDiagram K)
    (hc : IsColimitDiagram q) :
    let i := boundedSplitProjection J X
    let v := coconeDiagramVertex (i ≫ strictDiagram K)
    ∃ (e : Edge (colimitConeApex q) (value M replacement (X := X) K))
      (j : HomotopyCategory.mk (colimitConeApex q) ≅
        HomotopyCategory.mk ((spaceColimitFunctor (BoundedCoefficientIndex J X)).app (op ⦋0⦌) v)),
      homMk e = j.hom ≫ homMk (restrictedColimitComparison M replacement hMcof hMw i K) := by
  dsimp only
  obtain ⟨e, he, _⟩ := exists_originalColimitComparison_readback M replacement hMcof hMw K hq hc
  exact ⟨e, splitToBoundedColimitIso J X hq hc,
    (originalColimitComparison_restrict M replacement hMcof hMw K hq hc e he).2⟩

end OriginalUniverse

end

end HigherToposTheory.HoyoisLocalizedComparison
