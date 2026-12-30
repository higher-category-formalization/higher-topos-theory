module

import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter7.KSpaceConstantRealizationProduct
import Mathlib.Topology.UnitInterval

/-!
# Moving examples for k-space constant-presheaf realization (HTT Remark 7.1.5.4)

1. **Unit interval with `Δ[1]`**: `unitInterval` is compactly generated (`UCompactlyGeneratedSpace`),
   so `constantRealizationToProduct_weakEquivalence_of_compactlyGenerated` and
   `isIso_relativeSingularPostcomp_constantRealizationToProduct_of_compactlyGenerated` apply to
   `X = TopCat.of unitInterval` and the non-Kan simplicial set `K = Δ[1]`. Moreover, the global
   sections `Sing_I(I × |Δ[1]|)(⊤)` contain both constant sections and the moving diagonal
   section `t ↦ (t, |id|(t))`, which is nonconstant.
2. **Non-Hausdorff k-space**: the indiscrete two-point space `IndiscreteTwo` is a k-space
   (`UCompactlyGeneratedSpace.{0}`) that is not Hausdorff (`¬ T2Space`), demonstrating that
   `constantRealizationToProduct_weakEquivalence_of_compactlyGenerated` applies strictly outside
   the paracompact Hausdorff hypothesis of `constantRealizationToProduct_weakEquivalence`.
3. **Connection to HTT Theorem 7.1.0.1 on a compactly generated paracompact Hausdorff space**:
   for `X = unitInterval` and the discrete two-point Kan complex `K = TopCat.toSSet.obj (TopCat.of Bool)`,
   the two constant maps `false` and `true` land in distinct elements of
   `π₀(Sing([I, |K|]ₖ))` under `homotopyClassesEquivPi0KFunction` and hence in distinct components
   of `π₀((p_* p^* K_*)(⊤))` under `kFunction_pi0_equiv_paracompact_constantSheaf`.
-/

open CategoryTheory Convexity HomotopicalAlgebra Opposite SSet TopologicalSpace Topology
  unitInterval
open HigherToposTheory HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.KSpaceDependentProduct
open scoped Simplicial Classical

namespace HigherToposTheory.Examples.KSpaceConstantRealizationProduct

/-- The indiscrete two-point space: a k-space that is not Hausdorff. -/
inductive IndiscreteTwo : Type where
  | a
  | b

noncomputable section

/-- The unit interval `I = [0, 1]` is compactly generated (`UCompactlyGeneratedSpace.{0}`). -/
instance : UCompactlyGeneratedSpace.{0} (TopCat.of unitInterval) :=
  inferInstanceAs (UCompactlyGeneratedSpace.{0} unitInterval)

/-- `constantRealizationToProduct` for `X = I` and `K = Δ[1]` is a weak equivalence via k-space
base change (no cofibrancy or Proposition 7.1.5.1 needed). -/
theorem interval_delta1_weakEquivalence :
    letI := spacesOverBaseModelCategory (TopCat.of unitInterval)
      (paracompactOpens (TopCat.of unitInterval))
    WeakEquivalence (constantRealizationToProduct (TopCat.of unitInterval) (Δ[1] : SSet.{0})) :=
  constantRealizationToProduct_weakEquivalence_of_compactlyGenerated (Δ[1] : SSet.{0})

/-- On every open subset `U ⊆ I`, `constantRealizationToProduct I Δ[1]` induces a simplicial
isomorphism on `relativeSingularSet _ U`. -/
theorem interval_delta1_isIso_relativeSingularPostcomp (U : Opens (TopCat.of unitInterval)) :
    IsIso (relativeSingularPostcomp
      (constantRealizationToProduct (TopCat.of unitInterval) (Δ[1] : SSet.{0})) U) :=
  isIso_relativeSingularPostcomp_constantRealizationToProduct_of_compactlyGenerated
    (Δ[1] : SSet.{0}) U

/-- The canonical nondegenerate 1-simplex of `Δ[1]`. -/
abbrev delta1Edge : (Δ[1] : SSet.{0}) _⦋1⦌ :=
  stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- The moving diagonal 0-simplex `t ↦ (t, |id|(t))` of `Sing_I(I × |Δ[1]|)(⊤)`, witnessing
nonconstant sections of `trivialRealizationOver I Δ[1]`. -/
def movingDiagonalSection :
    (relativeSingularSet
      (trivialRealizationOver (TopCat.of unitInterval) (Δ[1] : SSet.{0})) ⊤) _⦋0⦌ :=
  ⟨⟨fun q ↦ (q.1.1, realizationPoint delta1Edge (StdSimplex.homeomorphI.symm q.1.1)),
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_realizationPoint delta1Edge).comp
        (StdSimplex.homeomorphI.symm.continuous.comp
          (continuous_subtype_val.comp continuous_fst)))⟩,
   fun _ ↦ rfl⟩

/-- The moving diagonal section takes distinct values at `0` and `1` in `|Δ[1]|`. -/
theorem movingDiagonalSection_nonconstant :
    (movingDiagonalSection.val (⟨(0 : unitInterval), trivial⟩, StdSimplex.single 0)).2 ≠
      (movingDiagonalSection.val (⟨(1 : unitInterval), trivial⟩, StdSimplex.single 0)).2 := by
  intro h
  have h0 : (movingDiagonalSection.val (⟨(0 : unitInterval), trivial⟩, StdSimplex.single 0)).2 =
      realizationPoint delta1Edge (StdSimplex.homeomorphI.symm (0 : unitInterval)) := rfl
  have h1 : (movingDiagonalSection.val (⟨(1 : unitInterval), trivial⟩, StdSimplex.single 0)).2 =
      realizationPoint delta1Edge (StdSimplex.homeomorphI.symm (1 : unitInterval)) := rfl
  rw [h0, h1] at h
  have hmap := congrArg (⦋1⦌ : SimplexCategory).toTopHomeo.{0} h
  rw [realizationPoint_stdSimplex, realizationPoint_stdSimplex] at hmap
  have heq : StdSimplex.homeomorphI.symm (0 : unitInterval) =
      StdSimplex.homeomorphI.symm (1 : unitInterval) := by
    simpa [delta1Edge] using hmap
  have h01 : (0 : unitInterval) = 1 := StdSimplex.homeomorphI.symm.injective heq
  have hval := congrArg Subtype.val h01
  norm_num at hval

instance : TopologicalSpace IndiscreteTwo := ⊤

theorem indiscreteTwo_not_t2 : ¬ T2Space IndiscreteTwo := by
  intro h
  have hne : IndiscreteTwo.a ≠ IndiscreteTwo.b := IndiscreteTwo.noConfusion
  obtain ⟨u, v, hu, hv, hau, hbv, hdisj⟩ := h.t2 hne
  have hu_univ : u = Set.univ := by
    rcases (TopologicalSpace.isOpen_top_iff (U := u)).mp hu with rfl | rfl
    · exact (Set.notMem_empty _ hau).elim
    · rfl
  have hv_univ : v = Set.univ := by
    rcases (TopologicalSpace.isOpen_top_iff (U := v)).mp hv with rfl | rfl
    · exact (Set.notMem_empty _ hbv).elim
    · rfl
  rw [hu_univ, hv_univ] at hdisj
  exact Set.disjoint_left.mp hdisj (Set.mem_univ IndiscreteTwo.a) (Set.mem_univ _)

private theorem not_isOpen_singleton_zero_unitInterval :
    ¬ IsOpen ({(0 : unitInterval)} : Set unitInterval) := by
  intro hopen
  have hnhds : ({(0 : unitInterval)} : Set unitInterval) ∈ 𝓝 (0 : unitInterval) :=
    hopen.mem_nhds rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let x : unitInterval := ⟨min (ε / 2) 1, ⟨by positivity, min_le_right _ _⟩⟩
  have hx_mem : x ∈ Metric.ball (0 : unitInterval) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := x.2.1
    have hx_lt : (x : ℝ) < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    simp only [Set.Icc.coe_zero, sub_zero, abs_of_nonneg hx_nonneg]
    exact hx_lt
  have hx0 : x = 0 := Set.mem_singleton_iff.mp (hball hx_mem)
  have hpos : (0 : ℝ) < (x : ℝ) := lt_min (half_pos hε) zero_lt_one
  rw [hx0] at hpos
  exact lt_irrefl 0 hpos

instance : UCompactlyGeneratedSpace.{0} IndiscreteTwo := by
  apply uCompactlyGeneratedSpace_of_isOpen
  intro s hs
  rw [TopologicalSpace.isOpen_top_iff]
  by_cases ha : IndiscreteTwo.a ∈ s <;> by_cases hb : IndiscreteTwo.b ∈ s
  · right
    ext x
    cases x <;> simp [ha, hb]
  · exfalso
    let g : C(CompHaus.of unitInterval, IndiscreteTwo) :=
      ⟨fun t ↦ if t = 0 then IndiscreteTwo.a else IndiscreteTwo.b, continuous_top⟩
    have hopen : IsOpen (g ⁻¹' s) := hs (CompHaus.of unitInterval) g
    have hpre : g ⁻¹' s = {(0 : unitInterval)} := by
      ext t
      by_cases h0 : t = 0
      · subst h0; simp [g, ha]
      · simp [g, h0, hb]
    rw [hpre] at hopen
    exact not_isOpen_singleton_zero_unitInterval hopen
  · exfalso
    let g : C(CompHaus.of unitInterval, IndiscreteTwo) :=
      ⟨fun t ↦ if t = 0 then IndiscreteTwo.b else IndiscreteTwo.a, continuous_top⟩
    have hopen : IsOpen (g ⁻¹' s) := hs (CompHaus.of unitInterval) g
    have hpre : g ⁻¹' s = {(0 : unitInterval)} := by
      ext t
      by_cases h0 : t = 0
      · subst h0; simp [g, hb]
      · simp [g, h0, ha]
    rw [hpre] at hopen
    exact not_isOpen_singleton_zero_unitInterval hopen
  · left
    ext x
    cases x <;> simp [ha, hb]

/-- `constantRealizationToProduct_weakEquivalence_of_compactlyGenerated` applies to the
non-Hausdorff k-space `IndiscreteTwo` and the non-Kan simplicial set `Δ[1]`. -/
theorem indiscreteTwo_delta1_weakEquivalence :
    letI := spacesOverBaseModelCategory (TopCat.of IndiscreteTwo)
      (paracompactOpens (TopCat.of IndiscreteTwo))
    WeakEquivalence (constantRealizationToProduct (TopCat.of IndiscreteTwo) (Δ[1] : SSet.{0})) :=
  constantRealizationToProduct_weakEquivalence_of_compactlyGenerated (Δ[1] : SSet.{0})

/-- The singular complex of discrete `Bool`, equipped with its Kan complex instance. -/
instance : (TopCat.toSSet.obj (TopCat.of Bool)).KanComplex :=
  singularSet_kanComplex (TopCat.of Bool)

/-- On the compactly generated paracompact Hausdorff space `I = [0, 1]` with the discrete
two-point Kan complex `K = Sing(Bool)`, the constant maps at `false` and `true` yield distinct
elements of `π₀(Sing([I, |K|]ₖ))` and of `π₀((p_* p^* K_*)(⊤))`. -/
theorem interval_singBool_distinct_components
    {pStar : (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1}) ⟶
      (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint unitInterval) spaces.{0}))
    (K_pt : (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅
      HomotopyCategory.mk (spaces.ofKan (KanCat.of (TopCat.toSSet.obj (TopCat.of Bool))))) :
    let K : SSet.{0} := TopCat.toSSet.obj (TopCat.of Bool)
    let f₀ : C(unitInterval, |K|) := ContinuousMap.const unitInterval
      (realizationPoint ((TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌)).symm
        (ContinuousMap.const _ false)) (StdSimplex.single 0))
    let f₁ : C(unitInterval, |K|) := ContinuousMap.const unitInterval
      (realizationPoint ((TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌)).symm
        (ContinuousMap.const _ true)) (StdSimplex.single 0))
    kFunction_pi0_equiv_paracompact_constantSheaf unitInterval adj K K_pt i
        (homotopyClassesEquivPi0KFunction unitInterval K (Quot.mk _ f₀)) ≠
      kFunction_pi0_equiv_paracompact_constantSheaf unitInterval adj K K_pt i
        (homotopyClassesEquivPi0KFunction unitInterval K (Quot.mk _ f₁)) := by
  intro K f₀ f₁ h
  rw [kFunction_pi0_equiv_paracompact_constantSheaf_comp,
    kFunction_pi0_equiv_paracompact_constantSheaf_comp] at h
  have hq : (Quot.mk _ f₀ : ContinuousMapHomotopyClasses unitInterval |K|) = Quot.mk _ f₁ :=
    (paracompact_constantSheaf_equiv unitInterval adj K K_pt i).injective h
  have hhom : f₀.Homotopic f₁ :=
    ContinuousMap.Homotopic.equivalence.eqvGen_iff.1 (Quot.eqvGen_exact hq)
  obtain ⟨H⟩ := hhom
  let ev : |K| ⟶ TopCat.of Bool := sSetTopAdj.counit.app (TopCat.of Bool)
  let γ : C(unitInterval, Bool) :=
    ⟨fun t ↦ ev (H (t, 0)), ev.hom.continuous.comp (H.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hcounit_eq : sSetTopAdj.homEquiv K (TopCat.of Bool) (sSetTopAdj.counit.app (TopCat.of Bool)) =
      𝟙 K := by
    rw [Adjunction.homEquiv_unit, sSetTopAdj.right_triangle_components]
  have h0 : γ 0 = false := by
    change ev (H (0, 0)) = false
    rw [H.apply_zero]
    change (sSetTopAdj.counit.app (TopCat.of Bool)) (realizationPoint _ _) = false
    rw [realizationPoint_homEquiv_apply]
    erw [hcounit_eq]
    change (TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌)
      ((TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌)).symm (ContinuousMap.const _ false)))
      (StdSimplex.single 0) = false
    rw [Equiv.apply_symm_apply]
    rfl
  have h1 : γ 1 = true := by
    change ev (H (1, 0)) = true
    rw [H.apply_one]
    change (sSetTopAdj.counit.app (TopCat.of Bool)) (realizationPoint _ _) = true
    rw [realizationPoint_homEquiv_apply]
    erw [hcounit_eq]
    change (TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌)
      ((TopCat.toSSetObjEquiv (TopCat.of Bool) (op ⦋0⦌)).symm (ContinuousMap.const _ true)))
      (StdSimplex.single 0) = true
    rw [Equiv.apply_symm_apply]
    rfl
  have hclopen : IsClopen (γ ⁻¹' {false}) :=
    (isClopen_discrete ({false} : Set Bool)).preimage γ.continuous
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · have hmem : (0 : unitInterval) ∈ γ ⁻¹' {false} := h0
    rw [hempty] at hmem
    exact hmem
  · have hmem : (1 : unitInterval) ∈ γ ⁻¹' {false} := huniv.symm ▸ Set.mem_univ 1
    have hfalse : γ 1 = false := hmem
    rw [h1] at hfalse
    exact Bool.false_ne_true hfalse.symm

end

end HigherToposTheory.Examples.KSpaceConstantRealizationProduct
