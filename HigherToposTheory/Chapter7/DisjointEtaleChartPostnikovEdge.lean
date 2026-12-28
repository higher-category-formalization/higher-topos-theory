module

public import HigherToposTheory.Chapter7.DisjointEtaleChartCalibratedNaturality
public import HigherToposTheory.Chapter7.DisjointEtalePostnikovEvaluation
public import HigherToposTheory.Chapter7.DisjointEtaleLabeledShape
import all HigherToposTheory.Chapter7.DisjointEtalePostnikovEvaluation
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import all HigherToposTheory.Chapter7.HypercoverMappingFunctor

/-! Restriction of the fixed labeled factorization along coefficient edges. -/

public noncomputable section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ToposShape
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1800

variable {J : SSet.{u+1}} {k l : J _⦋0⦌}

private theorem restrictedSquare (e : Edge k l)
    (a b : ((ihom J).obj spaces.{u}).op _⦋0⦌)
    (m n : J ⟶ spaces.{u})
    (ha : functionSpaceVertexEquiv _ _ m = opObjEquiv a)
    (hb : functionSpaceVertexEquiv _ _ n = opObjEquiv b)
    (f : HomotopyCategory.mk b ⟶ HomotopyCategory.mk a) :
    let t (v : J _⦋0⦌) :=
      eqToHom (congrArg HomotopyCategory.mk
        (show (evalAtVertex v spaces.{u}).app (op ⦋0⦌) (opObjEquiv a) = m.app (op ⦋0⦌) v by
          rw [← ha, evalAtVertex_app_functionSpaceVertexEquiv]).symm) ≫
      (opHomEquiv ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) (opObjEquiv a))
        ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) (opObjEquiv b))).symm
        ((mapHomotopyCategory (opFunctor.map (evalAtVertex v spaces.{u}))).map f) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (show (evalAtVertex v spaces.{u}).app (op ⦋0⦌) (opObjEquiv b) = n.app (op ⦋0⦌) v by
          rw [← hb, evalAtVertex_app_functionSpaceVertexEquiv]))
    t k ≫ homMk (e.map n) = homMk (e.map m) ≫ t l := by
  let : ((ihom J).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom
    ((opHomEquiv (opObjEquiv a) (opObjEquiv b)).symm f)
  have hf := congrArg (opHomEquiv (opObjEquiv a) (opObjEquiv b)) hd
  rw [opHomEquiv_homMk, Equiv.apply_symm_apply] at hf
  obtain ⟨η, hη⟩ := exists_natTrans_evalAtVertex (C := spaces.{u}) e
  have h := η.naturality (homMk d)
  erw [hη m _ ha, hη n _ hb] at h
  have hd' (v : J _⦋0⦌) :
      (opHomEquiv ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) (opObjEquiv a))
        ((evalAtVertex v spaces.{u}).app (op ⦋0⦌) (opObjEquiv b))).symm
        ((mapHomotopyCategory (opFunctor.map (evalAtVertex v spaces.{u}))).map f) =
      (mapHomotopyCategory (evalAtVertex v spaces.{u})).map (homMk d) := by
    apply (opHomEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    rw [← hf, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, opHomEquiv_homMk]
    rfl
  dsimp only
  rw [hd', hd']
  have hm := evalAtVertex_app_functionSpaceVertexEquiv m k
  have hn := evalAtVertex_app_functionSpaceVertexEquiv n l
  rw [ha] at hm
  rw [hb] at hn
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using congrArg (fun g ↦
      eqToHom (congrArg HomotopyCategory.mk hm.symm) ≫ g ≫
      eqToHom (congrArg HomotopyCategory.mk hn)) h

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)]
  [∀ i, IsSepClosed (K i)] (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet)

private theorem reverseComp {x y z : spaces.{u} _⦋0⦌}
    (f : HomotopyCategory.mk (X := spaces.{u}.op) (opObjEquiv.symm z) ⟶
      HomotopyCategory.mk (opObjEquiv.symm y))
    (g : HomotopyCategory.mk (X := spaces.{u}.op) (opObjEquiv.symm y) ⟶
      HomotopyCategory.mk (opObjEquiv.symm x)) :
    (opHomEquiv x z).symm (f ≫ g) =
      (opHomEquiv x y).symm g ≫ (opHomEquiv y z).symm f := by
  apply (opHomEquiv x z).injective
  rw [opHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

set_option quotPrecheck false
local notation "B" => j ≫ (finitelyTruncatedObjects spaces).ι
local notation "R" => restrictProSpaceAlong (B)
local notation "S" => toposShape (chartSections I)
local notation "D" => spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))
local notation "A" => ((chartBoundedPostnikovPresentation K).cone ≫
    opFunctor.map ((pre j).app spaces)).app (op ⦋0⦌)
      (simplicialLeftConeVertex (chartBoundedPostnikovPresentation K).index)
local notation "M" => boundedMappingFunctor (smallAffineTopology K) (smallAffineTerminal K)

omit [Finite I] in
private theorem sectionDiagram :
    functionSpaceVertexEquiv _ _ (B ≫ chartSectionsFunctor I) =
      opObjEquiv ((R).app (op ⦋0⦌) (S)) := by
  change _ = ((pre (B)).app spaces.{u}).app (op ⦋0⦌)
    (functionSpaceVertexEquiv _ _ (chartSectionsFunctor I))
  rw [functionSpaceVertexEquiv_pre]

omit [∀ i, IsSepClosed (K i)] in
private theorem apexDiagram :
    functionSpaceVertexEquiv _ _ (B ≫ M) = opObjEquiv (A) := by
  rw [(chartBoundedPostnikov_restrict K j).2.2]
  change _ = ((pre (B)).app spaces.{u}).app (op ⦋0⦌)
    (opObjEquiv (boundedProVertex (smallAffineTopology K) (smallAffineTerminal K))).val
  rw [boundedProVertex_functor, ← functionSpaceVertexEquiv_pre, boundedMappingFunctor,
    Equiv.apply_symm_apply]

/-- Evaluate the restricted labeled shape leg and then return through
the inverse of the very same labeled Postnikov comparison. -/
def chartSectionToPostnikov (v : J _⦋0⦌) :
    HomotopyCategory.mk ((B ≫ chartSectionsFunctor I).app (op ⦋0⦌) v) ⟶
      HomotopyCategory.mk ((B ≫ M).app (op ⦋0⦌) v) :=
  let V := opFunctor.map (evalAtVertex v spaces.{u})
  let hs := evalAtVertex_app_functionSpaceVertexEquiv (B ≫ chartSectionsFunctor I) v
  eqToHom (congrArg HomotopyCategory.mk
    (show (evalAtVertex v spaces.{u}).app (op ⦋0⦌) (opObjEquiv ((R).app (op ⦋0⦌) (S))) =
      (B ≫ chartSectionsFunctor I).app (op ⦋0⦌) v by rw [← sectionDiagram, hs]).symm) ≫
    (opHomEquiv (opObjEquiv (V.app (op ⦋0⦌) ((R).app (op ⦋0⦌) (S))))
      (opObjEquiv (V.app (op ⦋0⦌) ((R).app (op ⦋0⦌) (D))))).symm
      ((mapHomotopyCategory V).map ((mapHomotopyCategory (R)).map (chartLabeledIsoShape I).hom)) ≫
    (chartBoundedPostnikovIsoAtTest K j v (chartLabeledPostnikovIsoDiscrete K j)).inv

set_option maxHeartbeats 600000 in
theorem chartSectionToPostnikov_edge (e : Edge k l) :
    chartSectionToPostnikov K j k ≫ homMk (e.map (B ≫ M)) =
      homMk (e.map (B ≫ chartSectionsFunctor I)) ≫ chartSectionToPostnikov K j l := by
  let c : ChartBoundedPostnikovComparison K j := chartLabeledPostnikovIsoDiscrete K j
  let g := (mapHomotopyCategory (R)).map (chartLabeledIsoShape I).hom
  let f : HomotopyCategory.mk (A) ⟶ HomotopyCategory.mk ((R).app (op ⦋0⦌) (S)) := c.hom ≫ g
  have h := restrictedSquare e ((R).app (op ⦋0⦌) (S)) (A)
    (B ≫ chartSectionsFunctor I) (B ≫ M) (sectionDiagram j) (apexDiagram K j)
    f
  dsimp only [f, c, g] at h
  dsimp only [chartSectionToPostnikov, chartBoundedPostnikovIsoAtTest, Iso.trans_inv,
    eqToIso.inv, Functor.mapIso_hom]
  simp only [Functor.map_comp, reverseComp, Category.assoc] at h
  simpa only [Category.assoc] using! h

/-- On the lifted section legs the same transport carries calibrated
points along the bounded coefficient edge by original postcomposition. -/
theorem chartCalibratedPoint_postnikov_edge (e : Edge k l)
    (f : HomotopyCategory.mk (spaces.ofKan (discreteKan I)) ⟶
      HomotopyCategory.mk ((B).app (op ⦋0⦌) k)) :
    chartCalibratedPoint I (B) k f ≫
      chartValueLiftFunctor.{u}.map (chartSectionToPostnikov K j k) ≫
      chartValueLiftFunctor.{u}.map (homMk (e.map (B ≫ M))) =
    chartCalibratedPoint I (B) l (f ≫ homMk (e.map (B))) ≫
      chartValueLiftFunctor.{u}.map (chartSectionToPostnikov K j l) := by
  rw [← Functor.map_comp, chartSectionToPostnikov_edge, Functor.map_comp,
    ← Category.assoc, ← chartCalibratedPoint_edge I (B) e f]
  rw [show chartValueLiftFunctor.{u}.map (homMk (e.map (B ≫ chartSectionsFunctor I))) =
      homMk ((edgeULiftUp e).map (chartLiftedSectionDiagram I (B))) by
    rw [Functor.comp_map, homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk]
    rfl]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
