module

public import HigherToposTheory.Chapter7.DisjointEtaleLabeledCoproduct
public import HigherToposTheory.Chapter7.DisjointGeometricEtaleChartSections
import all HigherToposTheory.Chapter7.DisjointEtaleLabeledCoproduct
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit

/-! The actual colimit-to-diagonal and diagonal-to-sections mates, evaluated
on the original geometric summand coordinates. -/

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.FilteredDiagonalBaseChange HigherToposTheory.HypercoverDisplayedColimit
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

private instance (I : Type u) : FunctorToTypes.Small.{u} (chartIndex I) :=
  fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _))

private abbrev point : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace.{u}
private abbrev diagonal (I : Type u) := diagonalFunctor (chartIndex I) spaces.{u}
private abbrev chartColim (I : Type u) := spaceColimitFunctor (chartIndex I)
private abbrev chartLimit (I : Type u) := (chartSections I).pushforward
private abbrev hoDiagonal (I : Type u) := mapHomotopyCategory (diagonal I)
private abbrev atSummand {I : Type u} (i : I) :=
  evalAtVertex (chartCoproductVertex i) spaces.{u}
private abbrev hoSummand {I : Type u} (i : I) := mapHomotopyCategory (atSummand i)

/-- A homotopy-category adjunction for the native chart-section functors.
The diagonal and limit functor are the ones of the original chart sections. -/
def chartSectionAdjunction (I : Type u) :
    mapHomotopyCategory (diagonalFunctor (chartIndex I) spaces.{u}) ⊣
      mapHomotopyCategory (chartSections I).pushforward :=
  (chartSections I).adjunction.nonempty_adjunction.some

private theorem chartDiagonalPoint_apex (I : Type u) :
    (chartColim I).app (op ⦋0⦌) ((diagonal I).app (op ⦋0⦌) point) = chartPointColimit I := by
  rw [coconeDiagonal_eq_constVertex]
  exact (spaceColimitFunctor_vertex (I := chartIndex I) (SSet.const point)).2.2

private theorem evaluatedDiagonal {I : Type u} (i : I) :
    hoDiagonal I ⋙ hoSummand i = 𝟭 spaces.{u}.HomotopyCategory := by
  change Cat.Hom.toFunctor (SSet.hoFunctor.map (diagonal I) ≫ SSet.hoFunctor.map (atSummand i)) =
    Cat.Hom.toFunctor (𝟙 (SSet.hoFunctor.obj spaces.{u}))
  rw [← Functor.map_comp, diagonalFunctor_comp_evalAtVertex, SSet.hoFunctor.map_id]

private def diagonalCoordinate {I : Type u} (i : I) :
    hoDiagonal I ⋙ hoSummand i ≅ 𝟭 spaces.{u}.HomotopyCategory :=
  eqToIso (evaluatedDiagonal i)

private abbrev pointObj := HomotopyCategory.mk point

/-- The mate of a map from the original chart point colimit to a test space,
under the displayed colimit adjunction followed by the native section adjunction. -/
def chartPointSectionMate (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (HomotopyCategory.mk (chartPointColimit I) ⟶ HomotopyCategory.mk y) ≃
      (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶ HomotopyCategory.mk
        (((chartSections I).inverseImage ≫ (chartSections I).pushforward).app (op ⦋0⦌) y)) :=
  ((Iso.homCongr (eqToIso (congrArg HomotopyCategory.mk (chartDiagonalPoint_apex I))).symm
    (Iso.refl _)).trans
      ((spaceColimitSectionAdjunction (chartIndex I)).homEquiv
        ((hoDiagonal I).obj pointObj) (HomotopyCategory.mk y))).trans
    ((chartSectionAdjunction I).homEquiv pointObj ((hoDiagonal I).obj (HomotopyCategory.mk y)))

/-- Project a point of the native chart sections to the actual summand, by
evaluating its uncurried section at that summand. -/
def chartSectionCoordinate {I : Type u} (i : I) (y : spaces.{u} _⦋0⦌)
    (s : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶ HomotopyCategory.mk
      (((chartSections I).inverseImage ≫ (chartSections I).pushforward).app (op ⦋0⦌) y)) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶ HomotopyCategory.mk y :=
  (diagonalCoordinate i).inv.app pointObj ≫
    (hoSummand i).map (((chartSectionAdjunction I).homEquiv pointObj
      ((hoDiagonal I).obj (HomotopyCategory.mk y))).symm s) ≫
    (diagonalCoordinate i).hom.app (HomotopyCategory.mk y)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem chartColimitUnit_coordinate {I : Type u} (i : I) :
    let A := (mapHomotopyCategory (chartColim I)).obj ((hoDiagonal I).obj pointObj)
    (diagonalCoordinate i).inv.app pointObj ≫
        (hoSummand i).map ((spaceColimitSectionAdjunction (chartIndex I)).unit.app
          ((hoDiagonal I).obj pointObj)) ≫ (diagonalCoordinate i).hom.app A ≫
          eqToHom (congrArg HomotopyCategory.mk (chartDiagonalPoint_apex I)) = chartPointLeg i := by
  let v := chartCoproductVertex i
  let x := (diagonal I).app (op ⦋0⦌) point
  let e := spaceColimitUnit x
  have hunit : (spaceColimitSectionAdjunction (chartIndex I)).unit.app
      ((hoDiagonal I).obj pointObj) = homMk e := colimitAdjunction_unit x
  dsimp only
  rw [hunit, mapHomotopyCategory_map_homMk]
  change _ ≫ homMk (e.map (atSummand i)) ≫ _ ≫ _ = _
  have he : (e.map (atSummand i)).edge =
      (colimitConeLeg (chartPointColimitCone I) v).edge := by
    have hx : x = coconeDiagramVertex (SSet.const point) := coconeDiagonal_eq_constVertex _ _ _
    apply (eval_cone_edge (chartPointColimitCone I) v e ?_).trans
    · rw [colimitConeLeg_edge, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    · rw [spaceColimitUnit_edge]
      exact congrArg (fun z ↦ SSet.yonedaEquiv (colimitConeNaturalTransformation
        (spaceColimitCone (chartIndex I) ≫ evalAtVertex z spaces.{u}))) hx
  have ht := HypercoverDisplayedColimit.homMk_transport (e.map (atSummand i)) (colimitConeLeg (chartPointColimitCone I) v) he
  have hcongr := congrArg (fun f ↦ (diagonalCoordinate i).inv.app pointObj ≫ f ≫
    (diagonalCoordinate i).hom.app ((mapHomotopyCategory (chartColim I)).obj ((hoDiagonal I).obj pointObj)) ≫
      eqToHom (congrArg HomotopyCategory.mk (chartDiagonalPoint_apex I))) ht
  refine hcongr.trans ?_
  dsimp only [chartPointLeg, diagonalCoordinate, eqToIso.hom, eqToIso.inv]
  simp only [eqToHom_app, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The actual two adjunction mates evaluate on the original point leg, for
every original summand and any test space. -/
theorem chartPointSectionMate_coordinate {I : Type u} (i : I) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (chartPointColimit I) ⟶ HomotopyCategory.mk y) :
    chartSectionCoordinate i y (chartPointSectionMate I y f) = chartPointLeg i ≫ f := by
  let A := (mapHomotopyCategory (chartColim I)).obj ((hoDiagonal I).obj pointObj)
  let s : A ⟶ HomotopyCategory.mk (chartPointColimit I) :=
    eqToHom (congrArg HomotopyCategory.mk (chartDiagonalPoint_apex I))
  let c := diagonalCoordinate i
  let R := (chartSectionAdjunction I).homEquiv pointObj ((hoDiagonal I).obj (HomotopyCategory.mk y))
  let L := (spaceColimitSectionAdjunction (chartIndex I)).homEquiv
    ((hoDiagonal I).obj pointObj) (HomotopyCategory.mk y)
  simp only [chartSectionCoordinate, chartPointSectionMate, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.symm_inv, eqToIso.hom, Iso.refl_hom, Category.comp_id]
  change c.inv.app pointObj ≫ (hoSummand i).map (R.symm (R (L (s ≫ f)))) ≫
    c.hom.app (HomotopyCategory.mk y) = _
  rw [R.symm_apply_apply]
  have hL : L (s ≫ f) =
      (spaceColimitSectionAdjunction (chartIndex I)).unit.app ((hoDiagonal I).obj pointObj) ≫
        (hoDiagonal I).map (s ≫ f) := Adjunction.homEquiv_unit _ _ _ _
  rw [hL]
  simp only [(hoSummand i).map_comp, Category.assoc]
  have hc := c.hom.naturality (s ≫ f)
  change (hoSummand i).map ((hoDiagonal I).map (s ≫ f)) ≫ c.hom.app _ =
    c.hom.app A ≫ (s ≫ f) at hc
  rw [hc]
  simpa only [Category.assoc] using congrArg (fun m ↦ m ≫ f) (chartColimitUnit_coordinate i)

/-- The summand projection is evaluation of the native section counit at the
original chart vertex, with the diagonal evaluated at that same vertex. -/
def chartSectionProjection {I : Type u} (i : I) (y : spaces.{u} _⦋0⦌) :
    HomotopyCategory.mk
      (((chartSections I).inverseImage ≫ (chartSections I).pushforward).app (op ⦋0⦌) y) ⟶
        HomotopyCategory.mk y :=
  (diagonalCoordinate i).inv.app (HomotopyCategory.mk ((diagonal I ≫ chartLimit I).app (op ⦋0⦌) y)) ≫
    (hoSummand i).map ((chartSectionAdjunction I).counit.app ((hoDiagonal I).obj (HomotopyCategory.mk y))) ≫
    (diagonalCoordinate i).hom.app (HomotopyCategory.mk y)

set_option backward.isDefEq.respectTransparency false in
theorem chartSectionCoordinate_eq_comp {I : Type u} (i : I) (y : spaces.{u} _⦋0⦌)
    (s : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶ HomotopyCategory.mk
      (((chartSections I).inverseImage ≫ (chartSections I).pushforward).app (op ⦋0⦌) y)) :
    chartSectionCoordinate i y s = s ≫ chartSectionProjection i y := by
  let c := diagonalCoordinate i
  let Y := HomotopyCategory.mk y
  let S := (mapHomotopyCategory (chartLimit I)).obj ((hoDiagonal I).obj Y)
  let adj := chartSectionAdjunction I
  have hreg : (adj.homEquiv pointObj ((hoDiagonal I).obj Y)).symm s =
      (hoDiagonal I).map s ≫ adj.counit.app ((hoDiagonal I).obj Y) :=
    adj.homEquiv_counit _ _ _
  change c.inv.app pointObj ≫ (hoSummand i).map
      ((adj.homEquiv pointObj ((hoDiagonal I).obj Y)).symm s) ≫ c.hom.app Y =
    s ≫ c.inv.app S ≫ (hoSummand i).map (adj.counit.app ((hoDiagonal I).obj Y)) ≫ c.hom.app Y
  simp only [hreg, Functor.map_comp, Category.assoc]
  have hn := c.inv.naturality s
  change s ≫ c.inv.app S = c.inv.app pointObj ≫ (hoSummand i).map ((hoDiagonal I).map s) at hn
  rw [← Category.assoc (c.inv.app pointObj), ← hn, Category.assoc]

/-- Read the native chart-section mate on the finite discrete corepresentable
using the leg-specified comparison at the colimit point. -/
def chartDiscreteSectionMate (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶ HomotopyCategory.mk y) ≃
      (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶ HomotopyCategory.mk
        (((chartSections I).inverseImage ≫ (chartSections I).pushforward).app (op ⦋0⦌) y)) :=
  ((chartLabeledDiscreteIso I).symm.homCongr (Iso.refl _)).trans (chartPointSectionMate I y)

set_option backward.isDefEq.respectTransparency false in
/-- The mate in section coordinates is precomposition by the actual labeled
point inclusion of the finite discrete corepresentable. -/
theorem chartDiscreteSectionMate_coordinate {I : Type u} (i : I) (y : spaces.{u} _⦋0⦌)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶ HomotopyCategory.mk y) :
    chartDiscreteSectionMate I y f ≫ chartSectionProjection i y =
      homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
        onePointSpace.{u} ⟶ discreteKan I)) ≫ f := by
  rw [← chartSectionCoordinate_eq_comp]
  simp only [chartDiscreteSectionMate, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Category.comp_id, chartPointSectionMate_coordinate,
    ← Category.assoc, chartPointLeg_labeledDiscreteIso]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
