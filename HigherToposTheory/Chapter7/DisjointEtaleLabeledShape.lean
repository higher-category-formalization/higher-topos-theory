module

public import HigherToposTheory.Chapter7.DisjointEtaleLabeledCoproduct
import all HigherToposTheory.Chapter7.DisjointEtaleLabeledCoproduct
import all HigherToposTheory.Chapter7.DisjointEtaleDiscreteShape
public import HigherToposTheory.Chapter7.DisjointEtaleDiscretePostnikov
import all HigherToposTheory.Chapter7.DisjointEtaleDiscretePostnikov
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms

/-! Factor the coherent comparison through the actual colimit of the diagonal
point. The discrete factor is specified by the original point legs. -/

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.FilteredDiagonalBaseChange HigherToposTheory.HypercoverDisplayedColimit
open HigherToposTheory.ToposShape
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

private instance (I : Type u) : FunctorToTypes.Small.{u} (chartIndex I) :=
  fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _))

set_option backward.isDefEq.respectTransparency false in
/-- The composite of the diagonal and chart sections is corepresented by
the actual colimit of the diagonal point. -/
theorem chartPoint_corepresented (I : Type u) :
    IsCorepresentedInSmallSpaces (chartPointColimit I)
      ((chartSections I).inverseImage ≫ (chartSections I).pushforward) := by
  let J := chartIndex I
  let Q := chartSections I
  let δ := diagonalFunctor J spaces.{u}
  let L := spaceColimitFunctor J
  let R := Q.pushforward
  let p := spaces.ofKan onePointSpace.{u}
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : ((ihom J).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hL : IsQuasicategoryLeftAdjoint L δ := by
    have h := colimitFunctorFromSection_isQuasicategoryLeftAdjoint J
      isInfinityTopos_spaces.admitsSmallColimits
      (spaceColimitDiagramSection J) (spaceColimitDiagramSection_restriction J)
    rw [colimitFunctorFromSection_spaceColimitDiagramSection] at h
    exact h
  have hR : IsQuasicategoryLeftAdjoint δ R := Q.adjunction
  have h := isQuasicategoryLeftAdjoint_comp δ L R δ hR hL
  have hh := h.areHomotopic_printedCovariantYonedaRestriction p
  have hp := areHomotopic_printedCovariantYonedaRestriction_point.{u}.comp_left (U.map (δ ≫ R))
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hp
  have hpoint : (δ ≫ L).app (op ⦋0⦌) p = chartPointColimit I := by
    change L.app (op ⦋0⦌) (δ.app (op ⦋0⦌) p) = _
    rw [coconeDiagonal_eq_constVertex]
    exact (spaceColimitFunctor_vertex (I := J) (SSet.const p)).2.2
  exact hp.symm.trans (hpoint ▸ hh.symm)

/-- Comparison through the actual corepresenting chart point colimit. -/
def chartPointIsoShape (I : Type u) :
    HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (chartPointColimit I)) ≅
      HomotopyCategory.mk (toposShape (chartSections I)) := by
  let a := chartPointColimit I
  let F := (chartSections I).inverseImage ≫ (chartSections I).pushforward
  let hF : IsProSpace F := isProSpace_shapeFunctor (chartSections I)
  have hG := ToposShape.spacesCorepresentableFamily_corepresented (opObjEquiv.symm a)
  rw [Equiv.apply_symm_apply] at hG
  have hFG : AreHomotopic F ((functionSpaceVertexEquiv _ _).symm
      (ToposShape.spacesCorepresentableFamily.app (op ⦋0⦌) (opObjEquiv.symm a))) := by
    have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    apply AreHomotopic.of_uliftFunctor_map
    apply AreHomotopic.of_comp_isFullyFaithful spacesValueUniverseLift_isFullyFaithful
    exact (chartPoint_corepresented I).trans hG.symm
  change HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) a) ≅
    HomotopyCategory.mk (proVertex F hF)
  rw [spacesToProSpaces_vertex]
  exact ((nonempty_proVertex_iso_iff hF (isProSpace_of_corepresentedInSmallSpaces
    (ToposShape.spacesCorepresentableFamily_corepresented (opObjEquiv.symm a)))).2 hFG).some

/-- This comparison uses the labeled coproduct map as its discrete factor. -/
def chartLabeledIsoShape (I : Type u) :
    HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))) ≅
      HomotopyCategory.mk (toposShape (chartSections I)) :=
  (mapHomotopyCategory spacesToProSpaces).mapIso (chartLabeledDiscreteIso I).symm ≪≫
    chartPointIsoShape I

set_option backward.isDefEq.respectTransparency false in
/-- Along the fixed chart point corepresentability comparison, each point
inclusion is the image of the original chart point leg. -/
theorem chartLabeledIsoShape_point {I : Type u} (i : I) :
    (mapHomotopyCategory spacesToProSpaces).map
        (HomotopyCategory.homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
          onePointSpace.{u} ⟶ discreteKan I))) ≫ (chartLabeledIsoShape I).hom =
      (mapHomotopyCategory spacesToProSpaces).map (chartPointLeg i) ≫ (chartPointIsoShape I).hom := by
  rw [← chartPointLeg_labeledDiscreteIso i]
  dsimp only [chartLabeledIsoShape, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The coherent comparison is determined by the original point legs once
the chart point corepresentability comparison is fixed. -/
theorem chartLabeledIsoShape_unique (I : Type u)
    (g : HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))) ⟶
      HomotopyCategory.mk (toposShape (chartSections I)))
    (h : ∀ i : I, (mapHomotopyCategory spacesToProSpaces).map
        (HomotopyCategory.homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
          onePointSpace.{u} ⟶ discreteKan I))) ≫ g =
      (mapHomotopyCategory spacesToProSpaces).map (chartPointLeg i) ≫ (chartPointIsoShape I).hom) :
    g = (chartLabeledIsoShape I).hom := by
  let F := mapHomotopyCategory spacesToProSpaces.{u}
  let Ff := spacesToProSpaces_isFullyFaithful.ordinary.some
  let D := HomotopyCategory.mk (spaces.ofKan (discreteKan I))
  let e : F.obj D ≅ HomotopyCategory.mk (toposShape (chartSections I)) := chartLabeledIsoShape I
  let f : D ⟶ D := Ff.preimage (g ≫ e.inv)
  have hf : F.map f = g ≫ e.inv := Ff.map_preimage _
  have hfix (i : I) :
      let p := HomotopyCategory.homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
        onePointSpace.{u} ⟶ discreteKan I))
      p ≫ f = p := by
    dsimp only
    apply Ff.map_injective
    rw [F.map_comp, hf, ← Category.assoc, h i, ← chartLabeledIsoShape_point i, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hfid : f = 𝟙 _ := by
    apply (bijective_spacesπ₀_map (A := I) rfl).1
    funext c
    let i := π₀DiscreteKanEquiv I c
    have hc : π₀.mk (X := (discreteKan I).obj) i = c := (π₀DiscreteKanEquiv I).symm_apply_apply c
    let b : π₀ onePointSpace.{u}.obj := π₀.mk PUnit.unit
    have hp := congrArg
      (fun m : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶ D ↦ spacesπ₀.map m b) (hfix i)
    rw [spacesπ₀.map_comp, types_comp_apply, spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom] at hp
    change spacesπ₀.map f (π₀.mk (X := (discreteKan I).obj) i) = π₀.mk i at hp
    rw [hc] at hp
    change spacesπ₀.map f c = spacesπ₀.map (𝟙 D) c
    rw [spacesπ₀.map_id]
    exact hp
  apply (cancel_mono e.inv).1
  rw [← hf, hfid, F.map_id, Iso.hom_inv_id]
  rfl

/-- The earlier choice agrees with the specified factorization precisely
when it carries the actual point legs through the fixed point comparison. -/
theorem chartDiscreteIsoShape_eq_labeled_iff (I : Type u) :
    chartDiscreteIsoShape I = chartLabeledIsoShape I ↔
      ∀ i : I, (mapHomotopyCategory spacesToProSpaces).map
          (HomotopyCategory.homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
            onePointSpace.{u} ⟶ discreteKan I))) ≫ (chartDiscreteIsoShape I).hom =
        (mapHomotopyCategory spacesToProSpaces).map (chartPointLeg i) ≫ (chartPointIsoShape I).hom := by
  constructor
  · intro h i
    rw [h]
    exact chartLabeledIsoShape_point i
  · intro h
    exact Iso.ext (chartLabeledIsoShape_unique I _ h)

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

/-- The discrete relabeling that compares the two choices through the same
chart-sections pro-space. -/
def chartDiscreteComparisonCorrection (I : Type u) :
    HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))) ≅
      HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))) :=
  chartDiscreteIsoShape I ≪≫ (chartLabeledIsoShape I).symm

/-- The original bounded apex compared through the leg-specified coproduct. -/
def chartLabeledIsoBounded :
    HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))) ≅
      HomotopyCategory.mk (boundedProVertex (smallAffineTopology K) (smallAffineTerminal K)) :=
  chartLabeledIsoShape I ≪≫ chartShapeIsoBounded K

set_option backward.isDefEq.respectTransparency false in
/-- On the literal restricted Postnikov apex, postcompose the previous
comparison with the correction between the original and leg-specified choices. -/
def chartLabeledPostnikovIsoDiscrete {J : SSet.{u + 1}}
    (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet) :=
  chartBoundedPostnikovIsoDiscrete K j ≪≫
    (mapHomotopyCategory (restrictProSpaceAlong (j ≫ (finitelyTruncatedObjects spaces.{u}).ι))).mapIso
      (chartDiscreteComparisonCorrection I)

set_option maxRecDepth 1000 in
/-- The corrected comparison is exactly the restriction of the new factorization
with the same identification of the literal Postnikov apex. -/
theorem chartLabeledPostnikovIsoDiscrete_eq {J : SSet.{u + 1}}
    (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet) :
    chartLabeledPostnikovIsoDiscrete K j =
      let r := restrictProSpaceAlong (j ≫ (finitelyTruncatedObjects spaces.{u}).ι)
      let v := boundedProVertex (smallAffineTopology K) (smallAffineTerminal K)
      eqToIso ((congrArg HomotopyCategory.mk (chartBoundedPostnikov_restrict K j).2.2).trans
        (mapHomotopyCategory_obj_mk r v).symm) ≪≫
        (mapHomotopyCategory r).mapIso (chartLabeledIsoBounded K).symm := by
  have h : (chartDiscreteIsoBounded K).symm ≪≫ chartDiscreteComparisonCorrection I =
      (chartLabeledIsoBounded K).symm := by
    apply Iso.ext
    simp only [chartDiscreteIsoBounded, chartDiscreteComparisonCorrection, chartLabeledIsoBounded,
      Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  dsimp only [chartLabeledPostnikovIsoDiscrete, chartBoundedPostnikovIsoDiscrete]
  rw [Iso.trans_assoc, ← Functor.mapIso_trans, h]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
