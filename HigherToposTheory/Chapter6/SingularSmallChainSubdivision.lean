module

public import HigherToposTheory.Chapter6.SingularCochainSheafSmallChains
public import Mathlib.Topology.Metrizable.Basic

import all HigherToposTheory.Chapter6.SingularCochainSheafComparison
import all LeanFormalizations.Topology.CubicalSingularComparison
import LeanFormalizations.Topology.CubicalGridSubdivision
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex

/-!
# Small singular chains by cubical grid subdivision

On a compact parameter cube, the inverse images of the cover have a
Lebesgue number. Subdivision of a finite cubical chain is eventually small.
The natural cubical/simplicial comparisons transfer subdivision and its
homotopy to ordinary unnormalized singular chains.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open TopologicalSpace CubicalComparison
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory.SingularCochainSheaf

private abbrev ringZ := ULift.{u} ℤ

private abbrev moduleZ := ModuleCat.of ringZ.{u} ringZ.{u}

private theorem grid_small {X : TopCat.{u}} {U : Opens X} {ι : Type*}
    (V : ι → Opens X) (hV : ∀ x : U, ∃ k, x.val ∈ V k)
    {n : ℕ} (c : SingularCube U n) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ p : Fin n → Fin (m + 1),
      ∃ k, ∀ t, (c (CubicalGrid.cell p t)).val ∈ V k := by
  let W (k : ι) : Set (Fin n → unitInterval) := (Subtype.val ∘ c) ⁻¹' V k
  have hW k : IsOpen (W k) := (V k).isOpen.preimage (continuous_subtype_val.comp c.continuous)
  have hcov : Set.univ ⊆ ⋃ k, W k := by
    intro x _
    exact Set.mem_iUnion.mpr (hV (c x))
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (c := W) isCompact_univ hW hcov
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨m₀, fun m hm p ↦ ?_⟩
  obtain ⟨k, hk⟩ := hball (CubicalGrid.cell p 0) trivial
  refine ⟨k, fun t ↦ hk ?_⟩
  have hm' : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmesh : 1 / ((m : ℝ) + 1) < δ := (div_lt_iff₀ hp).mpr (by
    have h := (div_lt_iff₀ hδ).mp hm₀
    nlinarith)
  exact (CubicalGrid.dist_cell_le p t 0).trans_lt hmesh

set_option backward.isDefEq.respectTransparency false in
private theorem pushforward_then_quotient_zero {X : TopCat.{u}} {U : Opens X} {ι : Type*}
    (V : ι → Opens X) (i : ∀ k, V k ⟶ U) (k : ι) (n : ℕ) :
    ((singularChains ringZ.{u}).map ((Opens.toTopCat X).map (i k))).f n ≫
      ((smallSimplexSubcomplex V i).pair.chainComplexπ moduleZ.{u}).f n = 0 := by
  let P := (smallSimplexSubcomplex V i).pair
  let W := TopCat.toSSet.map ((Opens.toTopCat X).map (i k))
  have le : SSet.Subcomplex.range W ≤ smallSimplexSubcomplex V i := by
    unfold smallSimplexSubcomplex
    exact le_iSup (fun j ↦ SSet.Subcomplex.range (TopCat.toSSet.map ((Opens.toTopCat X).map (i j)))) k
  let j : _ ⟶ P.left := SSet.Subcomplex.toRange W ≫ SSet.Subcomplex.homOfLE le
  have hj : j ≫ P.hom = W := rfl
  change (SSet.chainComplexMap W moduleZ.{u}).f n ≫ (P.chainComplexπ moduleZ.{u}).f n = 0
  rw [← hj]
  change (((SSet.chainComplexFunctor _).obj _).map (j ≫ P.hom)).f n ≫ _ = 0
  rw [Functor.map_comp, HomologicalComplex.comp_f, Category.assoc,
    P.chainComplex_condition_f, comp_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem cubical_subdivision_eventually_zero
    {X : TopCat.{u}} {U : Opens X} {ι : Type*} (V : ι → Opens X) (i : ∀ k, V k ⟶ U)
    (hV : ∀ x : U, ∃ k, x.val ∈ V k) {n : ℕ} (a : NormalizedCubicalChain U ringZ.{u} n) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ((smallSimplexSubcomplex V i).pair.chainComplexπ moduleZ.{u}).f n
        (((cubicalToSingular ringZ.{u}).app ((Opens.toTopCat X).obj U)).f n
          (CubicalGrid.subdivide ringZ.{u} m n a)) = 0 := by
  let Y := (Opens.toTopCat X).obj U
  let π := ((smallSimplexSubcomplex V i).pair.chainComplexπ moduleZ.{u}).f n
  let T := ((cubicalToSingular ringZ.{u}).app Y).f n
  let F (m : ℕ) := π.hom.comp (T.hom.comp (CubicalGrid.subdivide (X := U) ringZ.{u} m n))
  change ∃ m₀ : ℕ, ∀ m ≥ m₀, F m a = 0
  induction a using NormalizedCubicalChain.induction_on with
  | zero => exact ⟨0, fun m _ ↦ (F m).map_zero⟩
  | add a b ha hb =>
    obtain ⟨j, hj⟩ := ha
    obtain ⟨k, hk⟩ := hb
    exact ⟨max j k, fun m hm ↦ by rw [(F m).map_add, hj m (le_trans (le_max_left _ _) hm),
      hk m (le_trans (le_max_right _ _) hm), add_zero]⟩
  | smul r a ha =>
    obtain ⟨j, hj⟩ := ha
    refine ⟨j, fun m hm ↦ ?_⟩
    exact (F m).ker.smul_mem r (show a ∈ (F m).ker from hj m hm)
  | ofCube c =>
    obtain ⟨j, hj⟩ := grid_small V hV c
    refine ⟨j, fun m hm ↦ ?_⟩
    let d : SingularCube Y n := c
    change π.hom (T.hom (CubicalGrid.subdivide ringZ.{u} m n (NormalizedCubicalChain.ofCube Y ringZ.{u} d))) = 0
    rw [CubicalGrid.subdivide_ofCube ringZ.{u} m d, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro p _
    obtain ⟨k, hk⟩ := hj m hm p
    let b : SingularCube (V k) n :=
      ⟨fun t ↦ ⟨(c (CubicalGrid.cell p t)).val, hk t⟩,
        (continuous_subtype_val.comp (c.continuous.comp (CubicalGrid.cell p).continuous)).subtype_mk _⟩
    let f := (Opens.toTopCat X).map (i k)
    have hmap : f.hom.comp b = d.comp (CubicalGrid.cell p) := by
      ext t
      rfl
    rw [← hmap, ← NormalizedCubicalChain.map_ofCube]
    change π (T (((normalizedCubicalChainComplex ringZ.{u}).map f).f n
      (NormalizedCubicalChain.ofCube (V k) ringZ.{u} b))) = 0
    have he := congrArg (fun g ↦ g.f n) ((cubicalToSingular ringZ.{u}).naturality f)
    change (((normalizedCubicalChainComplex ringZ.{u}).map f).f n ≫ T) = _ at he
    rw [← ConcreteCategory.comp_apply, he, HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
    let z := ((cubicalToSingular ringZ.{u}).app ((Opens.toTopCat X).obj (V k))).f n
      (NormalizedCubicalChain.ofCube (V k) ringZ.{u} b)
    change (((singularChains ringZ.{u}).map f).f n ≫ π).hom z = 0
    exact congrArg (fun g : _ ⟶ _ ↦ (ModuleCat.Hom.hom g) z) (pushforward_then_quotient_zero V i k n)

private abbrev singularSubdiv (m : ℕ) : singularChains ringZ.{u} ⟶ singularChains ringZ.{u} :=
  singularToCubical ringZ.{u} ≫ CubicalGrid.subdivision ringZ.{u} m ≫ cubicalToSingular ringZ.{u}

private def singularSubdivHomotopy (m : ℕ) (Y : TopCat.{u}) :
    Homotopy ((singularSubdiv m).app Y) (𝟙 _) :=
  (((CubicalGrid.subdivisionHomotopy ringZ.{u} m Y).compRightId
      ((cubicalToSingular ringZ.{u}).app Y)).compLeft ((singularToCubical ringZ.{u}).app Y)).trans
    (singularToCubicalCompHomotopy ringZ.{u} Y)

private theorem comparisonHomotopy_naturality {Y Z : TopCat.{u}} (f : Y ⟶ Z) (n l : ℕ) :
    ((singularChains ringZ.{u}).map f).f n ≫
        (singularToCubicalCompHomotopy ringZ.{u} Z).hom n l =
      (singularToCubicalCompHomotopy ringZ.{u} Y).hom n l ≫
        ((singularChains ringZ.{u}).map f).f l := by
  unfold singularToCubicalCompHomotopy
  apply AcyclicModels.ModelPresentation.homotopy_naturality

private theorem singularSubdivHomotopy_naturality (m : ℕ) {Y Z : TopCat.{u}} (f : Y ⟶ Z)
    (n l : ℕ) :
    ((singularChains ringZ.{u}).map f).f n ≫ (singularSubdivHomotopy m Z).hom n l =
      (singularSubdivHomotopy m Y).hom n l ≫ ((singularChains ringZ.{u}).map f).f l := by
  have hs := congrArg (fun g ↦ g.f n) ((singularToCubical ringZ.{u}).naturality f)
  have ht := congrArg (fun g ↦ g.f l) ((cubicalToSingular ringZ.{u}).naturality f)
  simp only [HomologicalComplex.comp_f] at hs ht
  simp only [singularSubdivHomotopy, Homotopy.trans_hom, Homotopy.compLeft_hom,
    Homotopy.compRightId_hom, Preadditive.comp_add, Preadditive.add_comp]
  rw [comparisonHomotopy_naturality f]
  congr 1
  simp only [← Category.assoc]
  rw [hs]
  simp only [Category.assoc]
  have h := CubicalGrid.subdivisionHomotopy_naturality ringZ.{u} m f n l
  rw [← Category.assoc (((normalizedCubicalChainComplex ringZ.{u}).map f).f n), h,
    Category.assoc, ← ht]

set_option backward.isDefEq.respectTransparency false in
private theorem singularSubdivHomotopy_quotient_condition
    {X : TopCat.{u}} {U : Opens X} {ι : Type*} (V : ι → Opens X) (i : ∀ k, V k ⟶ U)
    (m n l : ℕ) :
    (SSet.chainComplexMap (smallSimplexSubcomplex V i).pair.hom moduleZ.{u}).f n ≫
        (singularSubdivHomotopy m ((Opens.toTopCat X).obj U)).hom n l ≫
      ((smallSimplexSubcomplex V i).pair.chainComplexπ moduleZ.{u}).f l = 0 := by
  let P := (smallSimplexSubcomplex V i).pair
  let π := (P.chainComplexπ moduleZ.{u}).f l
  let H := (singularSubdivHomotopy m ((Opens.toTopCat X).obj U)).hom n l
  apply SSet.chainComplex_hom_ext
  intro b
  change P.left.ιChainComplex b ≫ (SSet.chainComplexMap P.hom moduleZ.{u}).f n ≫ H ≫ π =
    P.left.ιChainComplex b ≫ 0
  rw [SSet.ι_chainComplexMap_f_assoc, comp_zero]
  obtain ⟨k, a, ha⟩ := (mem_smallSimplexSubcomplex_iff V i b.val).mp b.property
  let f := (Opens.toTopCat X).map (i k)
  change P.right.ιChainComplex b.val ≫ H ≫ π = 0
  rw [← ha]
  erw [← SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map f) (R := moduleZ.{u})]
  simp only [Category.assoc]
  change _ ≫ ((singularChains ringZ.{u}).map f).f n ≫ H ≫ π = 0
  rw [← Category.assoc (((singularChains ringZ.{u}).map f).f n) H π,
    singularSubdivHomotopy_naturality, Category.assoc, pushforward_then_quotient_zero,
    comp_zero, comp_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem acyclic_smallSimplexQuotient_module
    {X : TopCat.{u}} {U : Opens X} {ι : Type*} (V : ι → Opens X) (i : ∀ k, V k ⟶ U)
    (hV : ∀ x : U, ∃ k, x.val ∈ V k) :
    ((smallSimplexSubcomplex V i).pair.chainComplex moduleZ.{u}).Acyclic := by
  let P := (smallSimplexSubcomplex V i).pair
  let Y := (Opens.toTopCat X).obj U
  let C := (singularChains ringZ.{u}).obj Y
  let Q := P.chainComplex moduleZ.{u}
  let π : C ⟶ Q := P.chainComplexπ moduleZ.{u}
  let j := SSet.chainComplexMap P.hom moduleZ.{u}
  have hex (l : ℕ) : (ShortComplex.mk (j.f l) (π.f l)
      (P.chainComplex_condition_f moduleZ.{u} l)).Exact := by
    exact (P.shortExact_chainComplexShortComplex moduleZ.{u}).exact.map (eval _ _ l)
  intro n
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 := (ComplexShape.down ℕ).prev_eq' rfl
  have hnext : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero => exact (ComplexShape.down ℕ).next_eq_self' _ (fun k ↦ Nat.succ_ne_zero k)
    | succ n => exact (ComplexShape.down ℕ).next_eq' rfl
  change Q.ExactAt n
  rw [Q.exactAt_iff' _ _ _ hprev hnext, ShortComplex.moduleCat_exact_iff]
  intro z hz
  change Q.d n (n - 1) z = 0 at hz
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective (π.f n)).mp inferInstance z
  have hd : π.f (n - 1) (C.d n (n - 1) a) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← π.comm, ConcreteCategory.comp_apply, ha, hz]
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hex (n - 1)) _ hd
  obtain ⟨m, hm⟩ := cubical_subdivision_eventually_zero V i hV
    (((singularToCubical ringZ.{u}).app Y).f n a)
  let H := singularSubdivHomotopy m Y
  have hsmall : π.f n (((singularSubdiv m).app Y).f n a) = 0 := hm m le_rfl
  have hkill : π.f n (H.hom (n - 1) n (C.d n (n - 1) a)) = 0 := by
    change j.f (n - 1) b = _ at hb
    rw [← hb]
    exact congrArg (fun g : _ ⟶ _ ↦ (ModuleCat.Hom.hom g) b)
      (singularSubdivHomotopy_quotient_condition V i m (n - 1) n)
  refine ⟨-(π.f (n + 1) (H.hom n (n + 1) a)), ?_⟩
  change Q.d (n + 1) n (-(π.f (n + 1) (H.hom n (n + 1) a))) = z
  have h := H.comm n
  rw [dNext_nat, prevD_eq H.hom (rfl : (ComplexShape.down ℕ).Rel (n + 1) n),
    HomologicalComplex.id_f] at h
  have hh := congrArg (fun g : C.X n ⟶ C.X n ↦ (π.f n).hom (g.hom a)) h
  change π.f n (((singularSubdiv m).app Y).f n a) =
    (π.f n).hom ((H.hom (n - 1) n (C.d n (n - 1) a)) +
      C.d (n + 1) n (H.hom n (n + 1) a) + a) at hh
  rw [hsmall, map_add, map_add, hkill, zero_add, ha] at hh
  rw [map_neg, ← ConcreteCategory.comp_apply, π.comm, ConcreteCategory.comp_apply]
  exact neg_eq_of_add_eq_zero_right hh.symm

/-- Small simplices for an open cover have acyclic quotient in ordinary integral
singular chains. The proof uses the pinned cubical comparison and grid subdivision. -/
theorem acyclic_smallSimplexQuotient
    {X : TopCat.{u}} {U : Opens X} {ι : Type*} (V : ι → Opens X) (i : ∀ k, V k ⟶ U)
    (hV : ∀ x : U, ∃ k, x.val ∈ V k) :
    ((smallSimplexSubcomplex V i).pair.chainComplex integers.{u}).Acyclic := by
  let P := (smallSimplexSubcomplex V i).pair
  let F := forget₂ (ModuleCat.{u} ringZ.{u}) AddCommGrpCat.{u}
  let G := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let M := P.chainComplex moduleZ.{u}
  let A := P.chainComplex integers.{u}
  let μ := SSet.chainComplexMap P.hom moduleZ.{u}
  let α := SSet.chainComplexMap P.hom integers.{u}
  let e := SSet.chainComplexFunctorObjCompMapIso F moduleZ.{u}
  have sq : (e.app P.left).hom ≫ α = G.map μ ≫ (e.app P.right).hom :=
    (e.hom.naturality P.hom).symm
  let e' : Arrow.mk (G.map μ) ≅ Arrow.mk α :=
    Arrow.isoMk (e.app P.left) (e.app P.right) sq
  let eQ : G.obj M ≅ A := CokernelCofork.mapIsoOfIsColimit
    (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex moduleZ.{u}) G)
    (P.isColimitCokernelCoforkChainComplex integers.{u}) e'
  have hM := acyclic_smallSimplexQuotient_module V i hV
  intro n
  have hGM : (G.obj M).ExactAt n := by
    change ((M.sc n).map F).Exact
    exact (hM n).map F
  exact (exactAt_iff_of_quasiIsoAt eQ.hom n).mp hGM

/-- On a regular paracompact open, the raw singular cochains compute the
cohomology of the ordinary sections of the degreewise sheafified complex. -/
theorem quasiIso_sectionComparison (X : TopCat.{u}) (U : Opens X)
    [RegularSpace U] [ParacompactSpace U] :
    QuasiIso ((sectionComparison X).app (op U)) :=
  quasiIso_sectionComparison_of_smallSimplexQuotients U (fun V i hV ↦
    acyclic_smallSimplexQuotient V i (fun x ↦ ⟨x, hV x⟩))

/-- The natural comparison is an objectwise quasi-isomorphism on all opens of a
pseudometrizable space. -/
theorem quasiIso_sectionComparison_of_pseudoMetrizableSpace (X : TopCat.{u})
    [PseudoMetrizableSpace X] (U : Opens X) :
    QuasiIso ((sectionComparison X).app (op U)) := by
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  exact quasiIso_sectionComparison X U

end HigherToposTheory.SingularCochainSheaf
