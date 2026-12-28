module
public import HigherToposTheory.Chapter7.DisjointEtaleChartStrictSourcePrism
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSource
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSourcePrism
public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
public noncomputable section
open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.PresentableRepresentability
open scoped Simplicial
namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
universe u
set_option backward.isDefEq.respectTransparency false

local notation "Q" => toSimplicialGeometricHomotopyCategory

/-- A displayed prism on the original chart classifier, with its literal ends. -/
abbrev ChartSourcePrism :=
  (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} ⊗ (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}

private def chartPrismHomotopy (P : ChartSourcePrism.{u}) :
    SSet.Homotopy (SSet.ι₀ ≫ P) (SSet.ι₁ ≫ P) where
  h := P
  h₀ := rfl
  h₁ := rfl
  rel := ((SSet.Subcomplex.isInitialBot (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj
    spaces.{u})).isInitialObj (tensorRight (Δ[1] : SSet.{u + 2}))).hom_ext _ _

/-- The coherent arrow represented by this prism. -/
def chartPrismClass (P : ChartSourcePrism.{u}) :
    chartSectionDiagramObject (SSet.ι₀ ≫ P) ⟶ chartSectionDiagramObject (SSet.ι₁ ≫ P) :=
  homMk ((functorSimplicialSetEdgeEquiv _ _).symm (chartPrismHomotopy P))

theorem chartPrismClass_at (P : ChartSourcePrism.{u}) (y : spaces.{u} _⦋0⦌)
    {X Y : KanCat.{u + 1}} (m : X ⟶ Y)
    (h : lift (SSet.const (ULift.up y)) (𝟙 _) ≫ P =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom m).edge) :
    let E := PointwiseIsomorphisms.evaluation ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u})
      spaces.{u + 1} (ULift.up y)
    let V := functorSimplicialSetVertexEquiv ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) spaces.{u + 1}
    ∃ (hs : E.app (op ⦋0⦌) (V.symm (SSet.ι₀ ≫ P)) = spaces.ofKan X)
      (ht : E.app (op ⦋0⦌) (V.symm (SSet.ι₁ ≫ P)) = spaces.ofKan Y),
      (mapHomotopyCategory E).map (chartPrismClass P) =
        eqToHom (congrArg HomotopyCategory.mk hs) ≫ homMk (spacesEdgeOfHom m) ≫
          eqToHom (congrArg HomotopyCategory.mk ht.symm) := by
  intro E V
  let e := ((functorSimplicialSetEdgeEquiv _ _).symm (chartPrismHomotopy P)).map E
  have he : e.edge = (spacesEdgeOfHom m).edge :=
    (map_evaluation_edge _ _).trans ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _))
  have hs := e.src_eq.symm.trans ((congrArg _ he).trans (spacesEdgeOfHom m).src_eq)
  have ht := e.tgt_eq.symm.trans ((congrArg _ he).trans (spacesEdgeOfHom m).tgt_eq)
  exact ⟨hs, ht, (homMk_transport (e := e) (e' := spacesEdgeOfHom m) hs.symm ht.symm he.symm).symm⟩

private theorem chartPrismClass_isIso (P : ChartSourcePrism.{u})
    (h : ∀ y : spaces.{u} _⦋0⦌, ∃ (X Y : KanCat.{u + 1}) (m : X ⟶ Y),
      lift (SSet.const (ULift.up y)) (𝟙 _) ≫ P =
        SSet.yonedaEquiv.symm (spacesEdgeOfHom m).edge ∧ simplicialGeometricWeakEquivalences m.hom) :
    IsIso (chartPrismClass P) := by
  apply (PointwiseIsomorphisms.isIso_iff _).2
  rintro ⟨y⟩
  obtain ⟨X,Y,m,he,hi⟩ := h y
  obtain ⟨_,_,hc⟩ := chartPrismClass_at P y m he
  have : IsIso (homMk (spacesEdgeOfHom m)) :=
    isIso_homMk_of_edge_eq (kanOrdinaryEdge m) _ rfl (kanOrdinaryEdge_isIso m hi)
  rw [hc]
  infer_instance

/-- The direct counit prism gives a specific coherent equivalence. -/
theorem chartDirectCounitPrism_isIso (I : Type u) :
    IsIso (chartPrismClass (chartDirectCounitPrism I)) := by
  apply chartPrismClass_isIso
  intro y
  refine ⟨_, _, chartDirectCounitKanMap I y, chartDirectCounitPrism_vertical I y, ?_⟩
  change simplicialGeometricWeakEquivalences (chartStrictSingularCounitMap I y)
  apply geometric_of_localized_iso
  rw [chartStrictSingularCounitMap_eq]
  have : IsIso ((Q).map ((cgEnrichmentAdjunction.unit.app chartStrictKanEnrichment.{u}).map
      (chartStrictObject (chartSmallYonedaSource I)) (chartStrictObject y))) :=
    Localization.inverts (Q) simplicialGeometricWeakEquivalences _
    (cgGeometricRealization_unit_weakEquivalence
      (chartStrictObject (chartSmallYonedaSource I) ⟶[SSet.{u + 1}] chartStrictObject y))
  exact IsIso.comp_isIso

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
