module

import HigherToposTheory.Chapter7.WielandOrbitChartLimits

/-! Narrow-import regression tests for canonical orbit charts and limit decomposition. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.WielandProfiniteSite SieveComponents
open scoped Simplicial

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p}

-- 1. Canonical orbit-chart isomorphism commutes with the branch embedding and pins the level.
example (c : Branch p X) {U : WielandObj p} (e : (orbitInclusion p).obj U ≅ branchObj p X c) :
    (branchChart p X c).hom ≫ branchι p X c = finiteOrbitι p X c ∧
      U.level = finiteOrbitLevel p X c :=
  ⟨branchChart_hom_comp_branchι p X c, branchChart_level_unique p X c e⟩

-- 2. Orbit-chart sieve decomposition commutes with sieve inclusion and projection to WielandObj.
example {R T : Sieve X} (h : R ≤ T) :
    orbitChartBranchesInclusion p h ≫ (restrictedSieveOrbitIso p T).hom =
      (restrictedSieveOrbitIso p R).hom ≫ restrictedInclusion p h :=
  restrictedSieveOrbitIso_inclusion p h

-- 3. Nerve projection compatibility on the opposite restricted probe category.
example (R : Sieve X) :
    nerveMap (orbitSliceOverOpIso R).hom.toFunctor ≫ nerveMap (restrictedOverProj R).op =
      nerveMap (orbitSliceSigmaProj R) :=
  (orbitSliceOverOp_nerve R).2

-- 4. Orbit-chart top inclusion is opposite-cofinal and preserves cone apices.
example {C : SSet.{1}}
    (q : simplicialLeftCone (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) ⟶ C)
    (R : Sieve X) :
    IsCofinal (SSet.opFunctor.map (nerveMap (orbitChartTopInclusion p X))) ∧
      simplicialLeftConePoint.app _ ≫ orbitChartProductCone p X q =
        simplicialLeftConePoint.app _ ≫ q ∧
      simplicialLeftConePoint.app _ ≫ restrictedSieveSubcone p R q =
        simplicialLeftConePoint.app _ ≫ q :=
  ⟨orbitChartTopInclusion_op_cofinal p X,
    orbitChartProductCone_point p X q,
    restrictedSieveSubcone_point p R q⟩

-- 5. Unconditional top-probe and covering-sieve loop-space descent in a narrow consumer.
example (R : Sieve X) (hR : R ∈ finiteTopology p X) (K : CompactlyGeneratedWeakHausdorff.{0})
    (q : simplicialLeftCone (SSet.uliftFunctor.{1, 0}.obj (nerve (restrictedOver (⊤ : Sieve X))ᵒᵖ)) ⟶
      spaces.{0})
    (hq : simplicialLeftConeDiagram.app _ ≫ q =
      SSet.uliftFunctor.{1, 0}.map (nerveMap (restrictedOverProj (⊤ : Sieve X)).op) ≫
        circleLoopOpNerveDiagram p K) :
    (IsLimitDiagram (restrictedSieveSubcone p R q) ↔ IsLimitDiagram q) ∧
      (IsLimitDiagram q ↔ IsProductDiagram (orbitChartProductCone p X q)) :=
  ⟨isLimitDiagram_restrictedSieveSubcone_circleLoop_iff_top p R hR K q hq,
    isLimitDiagram_topProbeCone_iff_product p X q⟩
