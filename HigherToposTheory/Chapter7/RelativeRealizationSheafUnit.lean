module

public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.SimplicialPresheafCellularModel
public import HigherToposTheory.Chapter7.SpacesOverBaseModel
public import HigherToposTheory.Chapter7.StrictSheafPresentations

import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.RealizationHausdorff
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.Topology.PartitionOfUnity
import all HigherToposTheory.Chapter1.KanModelStructure
import all HigherToposTheory.Chapter1.ProjectiveDiagramModel
import all HigherToposTheory.Chapter7.BasisSheaves
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
import all HigherToposTheory.Chapter7.SheafBasisEquivalences
import all HigherToposTheory.Chapter7.StrictSheafMorphisms

/-!
# Relative realization unit and surjectivity of `Sing_X` on `Shv(X)` (HTT Lemma 7.1.4.2)

For a paracompact Hausdorff space `X` with basis `B = paracompactOpens X` of open `F_σ` subsets,
we prove **HTT Lemma 7.1.4.2** for cellular ordered-simplex sheaves `M : CellularOrderedSimplexModel G`:
the comparison map `Sing |M.F'(U)| ⟶ Sing_X(U, |M.F'|_X)` is a weak homotopy equivalence for every
`U ∈ B`.

Combining this with `exists_strictSheaf_iso` and `exists_cellularOrderedSimplexModel_of_orderTop`
(HTT Lemma 7.1.4.1), we obtain the surjectivity corollary (`exists_iso_relativeSingularSheaf`): every
sheaf of spaces `F ∈ Shv(ULift X)` on a paracompact Hausdorff space `X` is equivalent in `Shv(ULift X)`
to `relativeSingularSheaf p` for some continuous map `p : Over X`.
-/

public section

open CategoryTheory Convexity HomotopicalAlgebra Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial unitInterval SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory
namespace RelativeSingularNotHypercomplete

noncomputable section

/-! ### Section 1: Relative homotopy lifting criterion for weak equivalences of Kan complexes -/

section HomotopyLiftingCriterion

/-- Pushout-product `(∂Δ[n] ⊗ Δ[1]) ∪_{∂Δ[n] ⊗ {ε}} (Δ[n] ⊗ {ε}) ⟶ Δ[n] ⊗ Δ[1]` is a trivial
cofibration in `kanQuillenModelCategory`. -/
private theorem trivialCofibration_boundary_endpoint_pushoutProduct (n : ℕ) (k : Fin 2) :
    letI := kanQuillenModelCategory.{u}
    ∀ (P : (curriedTensor SSet.{u}).PushoutObjObj (boundary.{u} n).ι
        (SSet.const (X := 𝟙_ SSet.{u}) (stdSimplex.obj₀Equiv.symm k))),
      trivialCofibrations SSet.{u} P.ι := by
  let := kanQuillenModelCategory.{u}
  intro P
  let δk : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm k)
  have hi : Cofibration (boundary.{u} n).ι :=
    (modelCategoryQuillen.cofibration_iff _).2 inferInstance
  have hsplit : IsSplitMono δk :=
    IsSplitMono.mk' { retraction := toUnit _, id := toUnit_unique _ _ }
  have hmono_δ : Mono δk := inferInstance
  have hj : Cofibration δk :=
    (modelCategoryQuillen.cofibration_iff _).2 hmono_δ
  have hterm : simplicialGeometricWeakEquivalences (toUnit (Δ[1] : SSet.{u})) := by
    let e := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso (isTerminalTensorUnit (C := SSet.{u}))
    have heq : toUnit (Δ[1] : SSet.{u}) =
        SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ e.hom :=
      toUnit_unique _ _
    rw [heq]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ (isWeaklyContractible_stdSimplex ⦋1⦌)
      (simplicialGeometricWeakEquivalences.of_isIso e.hom)
  have hw : WeakEquivalence δk := by
    rw [weakEquivalence_iff]
    refine simplicialGeometricWeakEquivalences.of_postcomp δk (toUnit _) hterm ?_
    rw [toUnit_unique (δk ≫ toUnit _) (𝟙 _)]
    exact simplicialGeometricWeakEquivalences.id_mem _
  exact (kanQuillen_cartesian_pushoutProduct P hi hj).2 (Or.inr hw)

set_option maxHeartbeats 600000 in
/-- **Relative homotopy lifting criterion for Kan complexes.** Let `p : A ⟶ C` be a morphism of
Kan complexes. Suppose that for every `n : ℕ` and every commutative square `(a : ∂Δ[n] ⟶ A,
g : Δ[n] ⟶ C)` with `(boundary n).ι ≫ g = a ≫ p`, there exist Kan complexes `A', C'`, weak
equivalences `r₁ : A ⟶ A'` and `r₂ : C ⟶ C'`, a map `p' : A' ⟶ C'` with `p ≫ r₂ = r₁ ≫ p'`,
a map `g' : Δ[n] ⟶ A'`, and homotopies `H_bd : a ≫ r₁ ~ ι ≫ g'` and `H : g ≫ r₂ ~ g' ≫ p'`
compatible on `∂Δ[n]`. Then `p` is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_forall_boundary_homotopy_lift
    {A C : SSet.{u}} [A.KanComplex] [C.KanComplex] (p : A ⟶ C)
    (hlift : ∀ (n : ℕ) (a : (boundary.{u} n : SSet.{u}) ⟶ A) (g : (Δ[n] : SSet.{u}) ⟶ C),
      (boundary.{u} n).ι ≫ g = a ≫ p →
      ∃ (A' C' : SSet.{u}) (_ : A'.KanComplex) (_ : C'.KanComplex)
        (r₁ : A ⟶ A') (r₂ : C ⟶ C') (p' : A' ⟶ C'),
        simplicialGeometricWeakEquivalences r₁ ∧
        simplicialGeometricWeakEquivalences r₂ ∧
        p ≫ r₂ = r₁ ≫ p' ∧
        ∃ (g' : (Δ[n] : SSet.{u}) ⟶ A')
          (H_bd : SSet.Homotopy (a ≫ r₁) ((boundary.{u} n).ι ≫ g'))
          (H : SSet.Homotopy (g ≫ r₂) (g' ≫ p')),
          ((boundary.{u} n).ι ▷ (Δ[1] : SSet.{u})) ≫ H.h = H_bd.h ≫ p') :
    simplicialGeometricWeakEquivalences p := by
  let := kanQuillenModelCategory.{u}
  -- Factor `p = i ≫ q` with `i : A ⟶ E` trivial cofibration and `q : E ⟶ C` Kan fibration.
  let fac := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) p
  let E := fac.Z
  let i : A ⟶ E := fac.i
  let q : E ⟶ C := fac.p
  have hi_tc : trivialCofibrations SSet.{u} i := fac.hi
  have hq_fib : Fibration q := (fibration_iff q).2 fac.hp
  have hi_cof : Cofibration i := ((mem_trivialCofibrations_iff i).1 hi_tc).1
  have hi_weq : WeakEquivalence i := ((mem_trivialCofibrations_iff i).1 hi_tc).2
  have hE_kan : E.KanComplex := by
    have : IsFibrant C := (isFibrant_iff C).2 (by
      rw [fibration_iff]; exact (modelCategoryQuillen.fibration_iff _).1 inferInstance)
    have : Fibration (q ≫ terminal.from C) := inferInstance
    have : Fibration (terminal.from E) := by
      rwa [show q ≫ terminal.from C = terminal.from E from terminal.hom_ext _ _] at this
    exact (modelCategoryQuillen.fibration_iff (terminal.from E)).2 ((fibration_iff _).1 this)
  -- Since `i` is a weak equivalence, it suffices to show `q` is a weak equivalence (trivial fibration).
  suffices hq_triv : trivialFibrations SSet.{u} q by
    have hq_weq : WeakEquivalence q := ((mem_trivialFibrations_iff q).1 hq_triv).2
    have hp_weq : WeakEquivalence p := fac.fac ▸
      (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences.comp_mem _ _
        ((weakEquivalence_iff i).1 hi_weq) ((weakEquivalence_iff q).1 hq_weq))
    exact (weakEquivalence_iff p).1 hp_weq
  rw [trivialFibrations_eq_boundaryRlp]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u g} sq ↦ ?_⟩
  -- Retraction `r : E ⟶ A` (`i ≫ r = 𝟙 A`) and homotopy `L : r ≫ i ~ 𝟙 E`.
  have hA_term : Fibration (terminal.from A) :=
    (fibration_iff _).2 ((modelCategoryQuillen.fibration_iff _).1 inferInstance)
  have sq_ret : CommSq (𝟙 A) i (terminal.from A) (terminal.from E) := ⟨terminal.hom_ext _ _⟩
  let r : E ⟶ A := sq_ret.lift
  have hir : i ≫ r = 𝟙 A := sq_ret.fac_left
  have hr_weq : WeakEquivalence r :=
    weakEquivalence_of_precomp_of_fac (f := i) (g := r) (fg := 𝟙 A) hir
  have hL_eq : toKanHomotopyCategory.map (r ≫ i) = toKanHomotopyCategory.map (𝟙 E) := by
    have : IsIso (toKanHomotopyCategory.map i) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map i).1
        ((weakEquivalence_iff i).1 hi_weq)
    apply (cancel_epi (toKanHomotopyCategory.map i)).1
    rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, hir, Category.id_comp,
      Category.comp_id]
  obtain ⟨L⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy (r ≫ i) (𝟙 E)).1 hL_eq
  -- Step 1: Extend `(u ▷ Δ[1]) ≫ L.h ≫ q` (on `∂Δ[n] ⊗ Δ[1]`) and `g` (on `Δ[n] ⊗ {1}`) to
  -- `M : Δ[n] ⊗ Δ[1] ⟶ C`.
  let δ0 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  let δ1 : (𝟙_ SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hC_term : Fibration (terminal.from C) :=
    (fibration_iff _).2 ((modelCategoryQuillen.fibration_iff _).1 inferInstance)
  let P1 := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (boundary.{u} n).ι δ0
  have hP1_tc : trivialCofibrations SSet.{u} P1.ι :=
    trivialCofibration_boundary_endpoint_pushoutProduct n 1 P1
  have hP1_cof : Cofibration P1.ι := ((mem_trivialCofibrations_iff _).1 hP1_tc).1
  have hP1_weq : WeakEquivalence P1.ι := ((mem_trivialCofibrations_iff _).1 hP1_tc).2
  have hι1_eq (X : SSet.{u}) : SSet.ι₁ (X := X) = (ρ_ X).inv ≫ (X ◁ δ0) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₁, lift_fst]
    · simp [SSet.ι₁, δ0, SSet.comp_const]
  have hι0_eq (X : SSet.{u}) : SSet.ι₀ (X := X) = (ρ_ X).inv ≫ (X ◁ δ1) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₀, lift_fst]
    · simp [SSet.ι₀, δ1, SSet.comp_const]
  have hM_compat : ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})) ≫ (ρ_ (Δ[n] : SSet.{u})).hom ≫ g =
      ((boundary.{u} n : SSet.{u}) ◁ δ0) ≫ (u ▷ Δ[1]) ≫ L.h ≫ q := by
    apply (cancel_epi (ρ_ (boundary.{u} n : SSet.{u})).inv).1
    have h2 : (ρ_ (boundary.{u} n : SSet.{u})).inv ≫ ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})) ≫
        (ρ_ (Δ[n] : SSet.{u})).hom = (boundary.{u} n).ι := by
      rw [← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have hL : (ρ_ (boundary.{u} n : SSet.{u})).inv ≫ ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})) ≫
        (ρ_ (Δ[n] : SSet.{u})).hom ≫ g = (boundary.{u} n).ι ≫ g := by
      rw [← Category.assoc ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})), ← Category.assoc (ρ_ _).inv, h2]
    have hR : (ρ_ (boundary.{u} n : SSet.{u})).inv ≫ ((boundary.{u} n : SSet.{u}) ◁ δ0) ≫
        (u ▷ Δ[1]) ≫ L.h ≫ q = u ≫ q := by
      rw [← Category.assoc (ρ_ _).inv, ← hι1_eq, ← Category.assoc SSet.ι₁, SSet.ι₁_comp,
        Category.assoc u, L.h₁_assoc, Category.id_comp]
    rw [hL, hR, sq.w]
  let mTop : P1.pt ⟶ C := P1.isPushout.desc ((ρ_ (Δ[n] : SSet.{u})).hom ≫ g) ((u ▷ Δ[1]) ≫ L.h ≫ q) hM_compat
  have sqM : CommSq mTop P1.ι (terminal.from C) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let M : (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C := sqM.lift
  have hM1 : SSet.ι₁ ≫ M = g := by
    rw [hι1_eq, Category.assoc]
    have hfac := congrArg ((ρ_ (Δ[n] : SSet.{u})).inv ≫ ·) (P1.inl_ι_assoc M)
    rw [sqM.fac_left, P1.isPushout.inl_desc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hfac
    exact hfac.symm
  have hMbd : ((boundary.{u} n).ι ▷ (Δ[1] : SSet.{u})) ≫ M = (u ▷ Δ[1]) ≫ L.h ≫ q := by
    have hfac := P1.inr_ι_assoc M
    rw [sqM.fac_left, P1.isPushout.inr_desc] at hfac
    exact hfac.symm
  let g₀ : (Δ[n] : SSet.{u}) ⟶ C := SSet.ι₀ ≫ M
  let a : (boundary.{u} n : SSet.{u}) ⟶ A := u ≫ r
  have hag₀ : (boundary.{u} n).ι ≫ g₀ = a ≫ p := by
    dsimp only [g₀, a]
    rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hMbd, ← Category.assoc, SSet.ι₀_comp,
      Category.assoc, L.h₀_assoc, Category.assoc, fac.fac, Category.assoc]
  -- Step 2: Invoke the hypothesis on `(a, g₀)`.
  obtain ⟨A', C', hA'_kan, hC'_kan, r₁, r₂, p', hr₁, hr₂, hsq_p, g', H_bd, H, hH_bd⟩ :=
    hlift n a g₀ hag₀
  have hr₁_weq : WeakEquivalence r₁ := (weakEquivalence_iff r₁).2 hr₁
  have hr₂_weq : WeakEquivalence r₂ := (weakEquivalence_iff r₂).2 hr₂
  -- Step 3: Factor `p' = i' ≫ q'` and obtain weak equivalence `r_E : E ⟶ E'`.
  let fac' := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) p'
  let E' := fac'.Z
  let i' : A' ⟶ E' := fac'.i
  let q' : E' ⟶ C' := fac'.p
  have hi'_tc : trivialCofibrations SSet.{u} i' := fac'.hi
  have hq'_fib : Fibration q' := (fibration_iff q').2 fac'.hp
  have hi'_weq : WeakEquivalence i' := ((mem_trivialCofibrations_iff i').1 hi'_tc).2
  have sq_rE : CommSq (r₁ ≫ i') i q' (q ≫ r₂) :=
    ⟨by rw [Category.assoc, fac'.fac, ← hsq_p, ← Category.assoc, fac.fac]⟩
  let r_E : E ⟶ E' := sq_rE.lift
  have hirE : i ≫ r_E = r₁ ≫ i' := sq_rE.fac_left
  have hrEq' : r_E ≫ q' = q ≫ r₂ := sq_rE.fac_right
  have hrE_weq : WeakEquivalence r_E := by
    have : WeakEquivalence (r₁ ≫ i') :=
      (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences.comp_mem _ _
        hr₁ ((weakEquivalence_iff i').1 hi'_weq))
    exact weakEquivalence_of_precomp_of_fac hirE
  -- Step 4: Lift `H : g₀ ≫ r₂ ~ g' ≫ p'` along `q'` relative to `H_bd ≫ i'` and `g' ≫ i'`.
  have hH1_compat : ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})) ≫
        (ρ_ (Δ[n] : SSet.{u})).hom ≫ g' ≫ i' =
      ((boundary.{u} n : SSet.{u}) ◁ δ0) ≫ H_bd.h ≫ i' := by
    apply (cancel_epi (ρ_ (boundary.{u} n : SSet.{u})).inv).1
    have h2 : (ρ_ (boundary.{u} n : SSet.{u})).inv ≫ ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})) ≫
        (ρ_ (Δ[n] : SSet.{u})).hom = (boundary.{u} n).ι := by
      rw [← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have hL : (ρ_ (boundary.{u} n : SSet.{u})).inv ≫ ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})) ≫
        (ρ_ (Δ[n] : SSet.{u})).hom ≫ g' ≫ i' = (boundary.{u} n).ι ≫ g' ≫ i' := by
      rw [← Category.assoc ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})), ← Category.assoc (ρ_ _).inv, h2]
    have hR : (ρ_ (boundary.{u} n : SSet.{u})).inv ≫ ((boundary.{u} n : SSet.{u}) ◁ δ0) ≫
        H_bd.h ≫ i' = (boundary.{u} n).ι ≫ g' ≫ i' := by
      rw [← Category.assoc (ρ_ _).inv, ← hι1_eq, H_bd.h₁_assoc, Category.assoc]
    rw [hL, hR]
  let h1Top : P1.pt ⟶ E' := P1.isPushout.desc ((ρ_ (Δ[n] : SSet.{u})).hom ≫ g' ≫ i') (H_bd.h ≫ i') hH1_compat
  have sqH1 : CommSq h1Top P1.ι q' H.h := by
    refine ⟨P1.isPushout.hom_ext ?_ ?_⟩
    · rw [← Category.assoc P1.inl h1Top, P1.isPushout.inl_desc, ← Category.assoc P1.inl P1.ι,
        P1.inl_ι]
      change ((ρ_ (Δ[n] : SSet.{u})).hom ≫ g' ≫ i') ≫ q' = ((Δ[n] : SSet.{u}) ◁ δ0) ≫ H.h
      apply (cancel_epi (ρ_ (Δ[n] : SSet.{u})).inv).1
      rw [← Category.assoc (ρ_ _).inv, ← Category.assoc (ρ_ _).inv, Iso.inv_hom_id, Category.id_comp,
        Category.assoc g', fac'.fac, ← Category.assoc (ρ_ _).inv, ← hι1_eq, H.h₁]
    · rw [← Category.assoc P1.inr h1Top, P1.isPushout.inr_desc, ← Category.assoc P1.inr P1.ι,
        P1.inr_ι]
      change (H_bd.h ≫ i') ≫ q' = ((boundary.{u} n).ι ▷ (Δ[1] : SSet.{u})) ≫ H.h
      rw [Category.assoc H_bd.h, fac'.fac, hH_bd]
  let H1_lift : (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E' := sqH1.lift
  let h₀' : (Δ[n] : SSet.{u}) ⟶ E' := SSet.ι₀ ≫ H1_lift
  have hh₀'_bd : (boundary.{u} n).ι ≫ h₀' = u ≫ r ≫ i ≫ r_E := by
    dsimp only [h₀']
    rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc]
    have hfac := P1.inr_ι_assoc H1_lift
    rw [sqH1.fac_left, P1.isPushout.inr_desc] at hfac
    have hfac' : ((boundary.{u} n).ι ▷ (Δ[1] : SSet.{u})) ≫ H1_lift = H_bd.h ≫ i' := hfac.symm
    rw [hfac', H_bd.h₀_assoc, Category.assoc, ← hirE]
    dsimp only [a]
    simp [Category.assoc]
  have hh₀'_q' : h₀' ≫ q' = g₀ ≫ r₂ := by
    dsimp only [h₀']
    rw [Category.assoc, sqH1.fac_right, H.h₀]
  -- Step 5: Lift `M ≫ r₂ : g₀ ≫ r₂ ~ g ≫ r₂` along `q'` relative to `(u ▷ Δ[1]) ≫ L.h ≫ r_E`.
  let P0 := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (boundary.{u} n).ι δ1
  have hP0_tc : trivialCofibrations SSet.{u} P0.ι :=
    trivialCofibration_boundary_endpoint_pushoutProduct n 0 P0
  have hP0_cof : Cofibration P0.ι := ((mem_trivialCofibrations_iff _).1 hP0_tc).1
  have hP0_weq : WeakEquivalence P0.ι := ((mem_trivialCofibrations_iff _).1 hP0_tc).2
  have hM2_compat : ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})) ≫ (ρ_ (Δ[n] : SSet.{u})).hom ≫ h₀' =
      ((boundary.{u} n : SSet.{u}) ◁ δ1) ≫ (u ▷ Δ[1]) ≫ L.h ≫ r_E := by
    apply (cancel_epi (ρ_ (boundary.{u} n : SSet.{u})).inv).1
    have h2 : (ρ_ (boundary.{u} n : SSet.{u})).inv ≫ ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})) ≫
        (ρ_ (Δ[n] : SSet.{u})).hom = (boundary.{u} n).ι := by
      rw [← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have hL : (ρ_ (boundary.{u} n : SSet.{u})).inv ≫ ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})) ≫
        (ρ_ (Δ[n] : SSet.{u})).hom ≫ h₀' = (boundary.{u} n).ι ≫ h₀' := by
      rw [← Category.assoc ((boundary.{u} n).ι ▷ (𝟙_ SSet.{u})), ← Category.assoc (ρ_ _).inv, h2]
    have hR : (ρ_ (boundary.{u} n : SSet.{u})).inv ≫ ((boundary.{u} n : SSet.{u}) ◁ δ1) ≫
        (u ▷ Δ[1]) ≫ L.h ≫ r_E = u ≫ r ≫ i ≫ r_E := by
      rw [← Category.assoc (ρ_ _).inv, ← hι0_eq, ← Category.assoc SSet.ι₀, SSet.ι₀_comp,
        Category.assoc u, L.h₀_assoc, Category.assoc r]
    rw [hL, hR, hh₀'_bd]
  let h2Top : P0.pt ⟶ E' := P0.isPushout.desc ((ρ_ (Δ[n] : SSet.{u})).hom ≫ h₀') ((u ▷ Δ[1]) ≫ L.h ≫ r_E) hM2_compat
  have sqH2 : CommSq h2Top P0.ι q' (M ≫ r₂) := by
    refine ⟨P0.isPushout.hom_ext ?_ ?_⟩
    · rw [← Category.assoc P0.inl h2Top, P0.isPushout.inl_desc, ← Category.assoc P0.inl P0.ι,
        P0.inl_ι]
      change ((ρ_ (Δ[n] : SSet.{u})).hom ≫ h₀') ≫ q' = ((Δ[n] : SSet.{u}) ◁ δ1) ≫ M ≫ r₂
      apply (cancel_epi (ρ_ (Δ[n] : SSet.{u})).inv).1
      rw [← Category.assoc (ρ_ _).inv, ← Category.assoc (ρ_ _).inv, Iso.inv_hom_id, Category.id_comp,
        hh₀'_q', ← Category.assoc (ρ_ _).inv, ← hι0_eq, Category.assoc]
    · rw [← Category.assoc P0.inr h2Top, P0.isPushout.inr_desc, ← Category.assoc P0.inr P0.ι,
        P0.inr_ι]
      change ((u ▷ Δ[1]) ≫ L.h ≫ r_E) ≫ q' = ((boundary.{u} n).ι ▷ (Δ[1] : SSet.{u})) ≫ M ≫ r₂
      rw [Category.assoc (u ▷ Δ[1]), Category.assoc L.h, hrEq',
        ← Category.assoc ((boundary.{u} n).ι ▷ (Δ[1] : SSet.{u})) M r₂, hMbd,
        Category.assoc (u ▷ Δ[1]), Category.assoc L.h]
  let H2_lift : (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E' := sqH2.lift
  let h' : (Δ[n] : SSet.{u}) ⟶ E' := SSet.ι₁ ≫ H2_lift
  have hh'_bd : (boundary.{u} n).ι ≫ h' = u ≫ r_E := by
    dsimp only [h']
    rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc]
    have hfac := P0.inr_ι_assoc H2_lift
    rw [sqH2.fac_left, P0.isPushout.inr_desc] at hfac
    have hfac' : ((boundary.{u} n).ι ▷ (Δ[1] : SSet.{u})) ≫ H2_lift = (u ▷ Δ[1]) ≫ L.h ≫ r_E :=
      hfac.symm
    rw [hfac', ← Category.assoc SSet.ι₁, SSet.ι₁_comp, Category.assoc u, L.h₁_assoc, Category.id_comp]
  have hh'_q' : h' ≫ q' = g ≫ r₂ := by
    dsimp only [h']
    rw [Category.assoc, sqH2.fac_right, ← Category.assoc, hM1]
  -- Step 6: Pull back `q'` along `r₂` using right properness of `SSet`.
  let F := pullback q' r₂
  let φ : E ⟶ F := pullback.lift r_E q hrEq'
  have hfst_weq : WeakEquivalence (pullback.fst q' r₂) := by
    have hpb : IsPullback (pullback.fst q' r₂) (pullback.snd q' r₂) q' r₂ :=
      IsPullback.of_hasPullback q' r₂
    exact (isRightProper_iff SSet.{u}).1 KanModelStructure.rightProper hpb.flip inferInstance hr₂_weq
  have hφ_weq : WeakEquivalence φ :=
    weakEquivalence_of_postcomp_of_fac (pullback.lift_fst r_E q hrEq')
  let facφ := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) φ
  let W := facφ.Z
  let j : E ⟶ W := facφ.i
  let π : W ⟶ F := facφ.p
  have hj_tc : trivialCofibrations SSet.{u} j := facφ.hi
  have hj_cof : Cofibration j := ((mem_trivialCofibrations_iff j).1 hj_tc).1
  have hj_weq : WeakEquivalence j := ((mem_trivialCofibrations_iff j).1 hj_tc).2
  have hπ_fib : Fibration π := (fibration_iff π).2 facφ.hp
  have hπ_weq : WeakEquivalence π := weakEquivalence_of_precomp_of_fac facφ.fac
  -- Retract `W ⟶ E` over `C`.
  have sq_ρ : CommSq (𝟙 E) j q (π ≫ pullback.snd q' r₂) :=
    ⟨by rw [Category.id_comp, ← Category.assoc, facφ.fac, pullback.lift_snd]⟩
  let ρ : W ⟶ E := sq_ρ.lift
  have hjρ : j ≫ ρ = 𝟙 E := sq_ρ.fac_left
  have hρq : ρ ≫ q = π ≫ pullback.snd q' r₂ := sq_ρ.fac_right
  -- Lift `(u ≫ j, (h', g))` along the trivial Kan fibration `π : W ⟶ F`.
  let fg : (Δ[n] : SSet.{u}) ⟶ F := pullback.lift h' g hh'_q'
  have hbd_cof : Cofibration (boundary.{u} n).ι :=
    (modelCategoryQuillen.cofibration_iff _).2 inferInstance
  have sq_w : CommSq (u ≫ j) (boundary.{u} n).ι π fg := by
    refine ⟨pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc u, facφ.fac, Category.assoc u, pullback.lift_fst, Category.assoc,
        pullback.lift_fst, hh'_bd]
    · rw [Category.assoc u, facφ.fac, Category.assoc u, pullback.lift_snd, Category.assoc,
        pullback.lift_snd, sq.w]
  let w : (Δ[n] : SSet.{u}) ⟶ W := sq_w.lift
  refine ⟨⟨w ≫ ρ, ?_, ?_⟩⟩
  · rw [← Category.assoc, sq_w.fac_left, Category.assoc, hjρ, Category.comp_id]
  · rw [Category.assoc, hρq, ← Category.assoc, sq_w.fac_right, pullback.lift_snd]

end HomotopyLiftingCriterion

/-! ### Section 2: Barycentric geometry of cellular ordered-simplex realizations -/

section CellularRealization

variable {X : TopCat.{u}} {B : Set (Opens X)} {V : Type u} [LinearOrder V]
variable {F : Bᵒᵖ ⥤ SSet.{u}} (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V))
variable [∀ U, Mono (ι.app U)]
variable (supp : Finset V → B)
variable (hsupp : ∀ (V₀ : Finset V) (U : B),
  U ≤ supp V₀ ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U)))

include ι in
/-- The ordered tuple of vertices in `V` of a simplex `a : F(U)_n`. -/
private def cellVertices {U : B} {n : SimplexCategory} (a : (F.obj (op U)).obj (op n)) :
    Fin (n.len + 1) →o V :=
  orderedSimplexEquiv n ((ι.app (op U)).app (op n) a)

include ι in
omit [∀ U, Mono (ι.app U)] in
private theorem cellVertices_restrict {U₁ U₂ : B} (f : U₁ ⟶ U₂) {n : SimplexCategory}
    (a : (F.obj (op U₂)).obj (op n)) :
    cellVertices ι ((F.map f.op).app (op n) a) = cellVertices ι a := by
  dsimp only [cellVertices]
  congr 1
  exact congrFun (congrArg (fun t ↦ (t.app (op n) : _ → _)) (ι.naturality f.op)) a

include ι in
omit [∀ U, Mono (ι.app U)] in
private theorem cellVertices_map {U : B} {m n : SimplexCategory} (f : m ⟶ n)
    (a : (F.obj (op U)).obj (op n)) :
    cellVertices ι ((F.obj (op U)).map f.op a) = (cellVertices ι a).comp f.toOrderHom := by
  dsimp only [cellVertices]
  have h := (ι.app (op U)).naturality_apply f.op a
  rw [h]
  rfl

include ι in
/-- Two simplices of `F(U)` with the same vertices are equal (since `ι` is a monomorphism). -/
private theorem cell_ext {U : B} {n : SimplexCategory} {a b : (F.obj (op U)).obj (op n)}
    (h : cellVertices ι a = cellVertices ι b) : a = b := by
  have h1 : (ι.app (op U)).app (op n) a = (ι.app (op U)).app (op n) b :=
    (orderedSimplexEquiv n).injective h
  exact (mono_iff_injective ((ι.app (op U)).app (op n))).1 inferInstance h1

include ι hsupp in
omit [∀ U, Mono (ι.app U)] in
private theorem le_supp_image_vertices {U : B} {n : SimplexCategory}
    (a : (F.obj (op U)).obj (op n)) :
    U ≤ supp (Finset.image (cellVertices ι a) Finset.univ) := by
  rw [hsupp]
  let S := Finset.image (cellVertices ι a) Finset.univ
  have hS : S.Nonempty := ⟨cellVertices ι a 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let m := S.card - 1
  have hcard : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 hS)).symm
  -- Find a section `s : ⦋m⦌ ⟶ n` hitting the strictly increasing vertices of `S`.
  let e := S.orderIsoOfFin hcard
  have hex : ∀ j : Fin (m + 1), ∃ i : Fin (n.len + 1), cellVertices ι a i = (e j).1 := fun j ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (e j).2
    exact ⟨i, hi⟩
  let pre (j : Fin (m + 1)) : Finset (Fin (n.len + 1)) :=
    Finset.univ.filter fun i ↦ cellVertices ι a i = (e j).1
  have hpre : ∀ j, (pre j).Nonempty := fun j ↦ by
    obtain ⟨i, hi⟩ := hex j
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  let sFun (j : Fin (m + 1)) : Fin (n.len + 1) := (pre j).min' (hpre j)
  have hs_spec (j : Fin (m + 1)) : cellVertices ι a (sFun j) = (e j).1 :=
    (Finset.mem_filter.1 (Finset.min'_mem (pre j) (hpre j))).2
  have hs_mono : Monotone sFun := by
    intro j₁ j₂ hj
    by_contra hlt
    push Not at hlt
    have hle := (cellVertices ι a).monotone hlt.le
    rw [hs_spec, hs_spec] at hle
    have heq : j₁ = j₂ := le_antisymm hj (e.le_iff_le.1 hle)
    subst heq; exact lt_irrefl _ hlt
  let s : ⦋m⦌ ⟶ n := SimplexCategory.Hom.mk ⟨sFun, hs_mono⟩
  intro d x hx
  let θ : d.unop ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
    ⟨fun i ↦ e.symm ⟨orderedSimplexEquiv d.unop x i, hx i⟩,
     fun _ _ hij ↦ e.symm.monotone ((orderedSimplexEquiv d.unop x).monotone hij)⟩
  refine ⟨(F.obj (op U)).map (θ ≫ s).op a, ?_⟩
  apply (orderedSimplexEquiv d.unop).injective
  ext i
  change cellVertices ι ((F.obj (op U)).map (θ ≫ s).op a) i = orderedSimplexEquiv d.unop x i
  rw [cellVertices_map]
  change cellVertices ι a (sFun (θ.toOrderHom i)) = _
  rw [hs_spec]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨orderedSimplexEquiv d.unop x i, hx i⟩)

include ι hsupp in
omit [∀ U, Mono (ι.app U)] in
private theorem supp_antitone {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) : supp S₂ ≤ supp S₁ :=
  (hsupp S₁ (supp S₂)).2 ((orderedSubSimplex_mono h).trans ((hsupp S₂ (supp S₂)).1 le_rfl))

include ι hsupp in
/-- Canonical simplex of `F(supp S)` spanning a nonempty finite vertex set `S : Finset V`. -/
private def suppSimplex (S : Finset V) (hS : S.Nonempty) :
    (F.obj (op (supp S))) _⦋S.card - 1⦌ := by
  have hcard : S.card = S.card - 1 + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 hS)).symm
  let e := S.orderIsoOfFin hcard
  let x : (orderedSimplex V) _⦋S.card - 1⦌ :=
    (orderedSimplexEquiv ⦋S.card - 1⦌).symm ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.monotone h⟩
  have hx : x ∈ (Subcomplex.range (ι.app (op (supp S)))).obj (op ⦋S.card - 1⦌) :=
    ((hsupp S (supp S)).1 le_rfl) (op ⦋S.card - 1⦌) (fun i ↦ by
      change (orderedSimplexEquiv ⦋S.card - 1⦌ x) i ∈ S
      simp only [x, Equiv.apply_symm_apply]
      exact (e i).2)
  exact hx.choose

include ι hsupp in
omit [∀ U, Mono (ι.app U)] in
private theorem cellVertices_suppSimplex (S : Finset V) (hS : S.Nonempty) (i : Fin (S.card - 1 + 1)) :
    cellVertices ι (suppSimplex ι supp hsupp S hS) i =
      (S.orderIsoOfFin (Nat.sub_add_cancel (Finset.card_pos.2 hS)).symm i).1 := by
  have hcard : S.card = S.card - 1 + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 hS)).symm
  let e := S.orderIsoOfFin hcard
  let x : (orderedSimplex V) _⦋S.card - 1⦌ :=
    (orderedSimplexEquiv ⦋S.card - 1⦌).symm ⟨fun j ↦ (e j).1, fun _ _ h ↦ e.monotone h⟩
  have hx : x ∈ (Subcomplex.range (ι.app (op (supp S)))).obj (op ⦋S.card - 1⦌) :=
    ((hsupp S (supp S)).1 le_rfl) (op ⦋S.card - 1⦌) (fun j ↦ by
      change (orderedSimplexEquiv ⦋S.card - 1⦌ x) j ∈ S
      simp only [x, Equiv.apply_symm_apply]
      exact (e j).2)
  have hspec : (ι.app (op (supp S))).app (op ⦋S.card - 1⦌) (suppSimplex ι supp hsupp S hS) = x :=
    hx.choose_spec
  change orderedSimplexEquiv ⦋S.card - 1⦌ _ i = _
  rw [hspec]
  simp [x, e]

include ι in
/-- Barycentric weights of a point in `RelativeRealization.Space F`. -/
private def cellWeights : RelativeRealization.Space F → StdSimplex ℝ V :=
  Quot.lift (fun z ↦ z.2.2.map (cellVertices ι z.1.2.2)) (by
    rintro _ _ (⟨f, n, a, x, t⟩ | ⟨U, f, a, x, t⟩)
    · dsimp only [RelativeRealization.cell]; rw [cellVertices_restrict]; rfl
    · change t.map (cellVertices ι ((F.obj (op U)).map f.op a)) =
        (t.map f.toOrderHom).map (cellVertices ι a)
      rw [cellVertices_map, StdSimplex.map_map]; rfl)

include ι in
omit [∀ U, Mono (ι.app U)] in
@[simp]
private theorem cellWeights_ι (U : B) (n : SimplexCategory) (a : (F.obj (op U)).obj (op n))
    (z : U.1 × StdSimplex ℝ (Fin (n.len + 1))) :
    cellWeights ι (RelativeRealization.ι F U n a z) = z.2.map (cellVertices ι a) := rfl

include ι in
omit [∀ U, Mono (ι.app U)] in
private theorem continuous_cellWeight (v : V) :
    Continuous (fun z : RelativeRealization.Space F ↦ (cellWeights ι z).weights v) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  apply continuous_sigma
  intro i
  exact (StdSimplex.continuous_weights_apply ℝ v).comp
    ((StdSimplex.continuous_map ℝ (cellVertices ι i.2.2)).comp continuous_snd)

include ι hsupp in
/-- Finite barycentric chart `supp S × StdSimplex ℝ S ⟶ RelativeRealization.Space F`. -/
private def cellChart (S : Finset V) (hS : S.Nonempty) :
    C((supp S).1 × StdSimplex ℝ S, RelativeRealization.Space F) :=
  let e := S.orderIsoOfFin (Nat.sub_add_cancel (Finset.card_pos.2 hS)).symm
  (RelativeRealization.ι F (supp S) ⦋S.card - 1⦌ (suppSimplex ι supp hsupp S hS)).comp
    ((ContinuousMap.id _).prodMap ⟨_, StdSimplex.continuous_map ℝ e.symm⟩)

include ι hsupp in
omit [∀ U, Mono (ι.app U)] in
@[simp]
private theorem cellWeights_cellChart (S : Finset V) (hS : S.Nonempty)
    (x : (supp S).1) (t : StdSimplex ℝ S) :
    cellWeights ι (cellChart ι supp hsupp S hS (x, t)) = t.map Subtype.val := by
  change cellWeights ι (RelativeRealization.ι F (supp S) ⦋S.card - 1⦌
    (suppSimplex ι supp hsupp S hS)
    (x, t.map (S.orderIsoOfFin (Nat.sub_add_cancel (Finset.card_pos.2 hS)).symm).symm)) = _
  rw [cellWeights_ι, StdSimplex.map_map]
  congr 1; funext i
  rw [cellVertices_suppSimplex]
  exact congrArg Subtype.val ((S.orderIsoOfFin _).apply_symm_apply i)

include ι hsupp in
omit [∀ U, Mono (ι.app U)] in
@[simp]
private theorem base_cellChart (S : Finset V) (hS : S.Nonempty)
    (x : (supp S).1) (t : StdSimplex ℝ S) :
    RelativeRealization.base F (cellChart ι supp hsupp S hS (x, t)) = (x : X) :=
  RelativeRealization.base_ι F (supp S) _ _ _

include ι hsupp in
private theorem ι_eq_cellChart (S : Finset V) (hS : S.Nonempty)
    {U : B} {n : SimplexCategory} (a : (F.obj (op U)).obj (op n))
    (z : U.1 × StdSimplex ℝ (Fin (n.len + 1)))
    (hUS : U ≤ supp S) (hV : ∀ i, cellVertices ι a i ∈ S) :
    RelativeRealization.ι F U n a z =
      cellChart ι supp hsupp S hS (⟨z.1.1, hUS z.1.2⟩,
        z.2.map (fun i ↦ (⟨cellVertices ι a i, hV i⟩ : S))) := by
  let e := S.orderIsoOfFin (Nat.sub_add_cancel (Finset.card_pos.2 hS)).symm
  let f : n ⟶ ⦋S.card - 1⦌ := SimplexCategory.Hom.mk
    ⟨fun i ↦ e.symm ⟨cellVertices ι a i, hV i⟩,
     fun _ _ hij ↦ e.symm.monotone ((cellVertices ι a).monotone hij)⟩
  have ha : (F.map (homOfLE hUS).op).app (op n)
      ((F.obj (op (supp S))).map f.op (suppSimplex ι supp hsupp S hS)) = a := by
    apply cell_ext ι
    rw [cellVertices_restrict, cellVertices_map]
    ext i
    change cellVertices ι (suppSimplex ι supp hsupp S hS) (f.toOrderHom i) = cellVertices ι a i
    rw [cellVertices_suppSimplex]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨cellVertices ι a i, hV i⟩)
  change RelativeRealization.ι F U n a z =
    RelativeRealization.ι F (supp S) ⦋S.card - 1⦌ (suppSimplex ι supp hsupp S hS)
      (⟨z.1.1, hUS z.1.2⟩, (z.2.map _).map e.symm)
  rw [StdSimplex.map_map]
  change RelativeRealization.ι F U n a z =
    RelativeRealization.ι F (supp S) ⦋S.card - 1⦌ (suppSimplex ι supp hsupp S hS)
      (⟨z.1.1, hUS z.1.2⟩, z.2.map f.toOrderHom)
  rw [← RelativeRealization.ι_simplex F (supp S) f _ _ z.2,
    ← RelativeRealization.ι_restrict F (homOfLE hUS) n _ z.1 z.2, ha]

include ι hsupp in
omit [∀ U, Mono (ι.app U)] in
private theorem base_mem_supp_support (y : RelativeRealization.Space F) :
    RelativeRealization.base F y ∈ (supp (cellWeights ι y).weights.support).1 := by
  induction y using Quot.ind with
  | _ z =>
    have hsub : (z.2.2.map (cellVertices ι z.1.2.2)).weights.support ⊆
        Finset.image (cellVertices ι z.1.2.2) Finset.univ := by
      intro v hv
      have hne : (z.2.2.map (cellVertices ι z.1.2.2)).weights v ≠ 0 := Finsupp.mem_support_iff.1 hv
      by_contra hnot
      apply hne
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨i, rfl⟩
      exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact (supp_antitone ι supp hsupp hsub) (le_supp_image_vertices ι supp hsupp z.1.2.2 z.2.1.2)

include ι hsupp in
/-- Points of `RelativeRealization.Space F` are determined by their base point and weights. -/
private theorem cellSpace_ext {y z : RelativeRealization.Space F}
    (hb : RelativeRealization.base F y = RelativeRealization.base F z)
    (hw : cellWeights ι y = cellWeights ι z) : y = z := by
  induction y using Quot.ind with
  | _ y =>
    induction z using Quot.ind with
    | _ z =>
      obtain ⟨⟨U, n, a⟩, u, t⟩ := y
      obtain ⟨⟨W, m, b⟩, w, r⟩ := z
      let S := (t.map (cellVertices ι a)).weights.support
      have hS : S.Nonempty := (t.map (cellVertices ι a)).support_weights_nonempty
      have hsubA : S ⊆ Finset.image (cellVertices ι a) Finset.univ := by
        intro v hv
        have hne := Finsupp.mem_support_iff.1 hv
        by_contra hnot
        exact hne (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦
          hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩))
      have hsubB : S ⊆ Finset.image (cellVertices ι b) Finset.univ := by
        intro v hv
        have hw' : t.map (cellVertices ι a) = r.map (cellVertices ι b) := hw
        have hne : (r.map (cellVertices ι b)).weights v ≠ 0 := by
          rw [← hw']; exact Finsupp.mem_support_iff.1 hv
        by_contra hnot
        exact hne (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦
          hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩))
      -- Restrict `a` to the positive-weight vertices in `S`, and similarly `b`.
      have hmem_range : ∀ {U' : B} {k : SimplexCategory} (c : (F.obj (op U')).obj (op k))
          (s' : StdSimplex ℝ (Fin (k.len + 1)))
          (hS' : (s'.map (cellVertices ι c)).weights.support = S),
          s'.map (cellVertices ι c) ∈ Set.range (StdSimplex.map (Subtype.val : S → V)) :=
        fun c s' hS' ↦ (StdSimplex.mem_range_map_iff (Subtype.val : S → V)
          (s'.map (cellVertices ι c))).2 (fun v hv ↦
            Finsupp.notMem_support_iff.1 (fun hmem ↦ hv ⟨⟨v, hS' ▸ hmem⟩, rfl⟩))
      have hrep : ∀ {U' : B} {k : SimplexCategory} (c : (F.obj (op U')).obj (op k))
          (x' : U'.1) (s' : StdSimplex ℝ (Fin (k.len + 1)))
          (hS' : (s'.map (cellVertices ι c)).weights.support = S),
          RelativeRealization.ι F U' k c (x', s') =
            cellChart ι supp hsupp S hS
              (⟨x'.1, (supp_antitone ι supp hsupp (hS' ▸ by
                intro v hv; by_contra hnot
                exact Finsupp.mem_support_iff.1 hv (Finsupp.mapDomain_of_notMem_range _ _
                  fun ⟨i, hi⟩ ↦ hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩))))
                (le_supp_image_vertices ι supp hsupp c x'.2)⟩,
               (hmem_range c s' hS').choose) := by
        intro U' k c x' s' hS'
        let pos : Finset (Fin (k.len + 1)) := s'.weights.support
        have hpos_ne : pos.Nonempty := s'.support_weights_nonempty
        let d := pos.card - 1
        have hd : pos.card = d + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 hpos_ne)).symm
        let ep := pos.orderIsoOfFin hd
        let θ : ⦋d⦌ ⟶ k := SimplexCategory.Hom.mk ⟨fun i ↦ (ep i).1, fun _ _ h ↦ ep.monotone h⟩
        obtain ⟨s0, hs0⟩ := (StdSimplex.mem_range_map_iff θ.toOrderHom s').2 (fun i hi ↦
          Finsupp.notMem_support_iff.1 fun hmem ↦ hi ⟨ep.symm ⟨i, hmem⟩,
            congrArg Subtype.val (ep.apply_symm_apply ⟨i, hmem⟩)⟩)
        have hLHS : RelativeRealization.ι F U' k c (x', s') =
            RelativeRealization.ι F U' ⦋d⦌ ((F.obj (op U')).map θ.op c) (x', s0) := by
          rw [← hs0, RelativeRealization.ι_simplex]
        rw [hLHS]
        have hmemS : ∀ i : Fin (d + 1), cellVertices ι ((F.obj (op U')).map θ.op c) i ∈ S := by
          intro i
          rw [← hS', Finsupp.mem_support_iff, cellVertices_map]
          change (s'.map (cellVertices ι c)).weights (cellVertices ι c (ep i).1) ≠ 0
          rw [StdSimplex.weights_map]
          have hpos_i : 0 < s'.weights (ep i).1 :=
            lt_of_le_of_ne (s'.nonneg _) (Finsupp.mem_support_iff.1 (ep i).2).symm
          have hle : s'.weights (ep i).1 ≤
              Finsupp.mapDomain (cellVertices ι c) s'.weights (cellVertices ι c (ep i).1) := by
            rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
            have h1 := Finset.single_le_sum (f := fun j ↦
                Finsupp.single (cellVertices ι c j) (s'.weights j) (cellVertices ι c (ep i).1))
              (fun j _ ↦ by rw [Finsupp.single_apply]; split_ifs <;> [exact s'.nonneg j; exact le_rfl])
              (ep i).2
            simpa [Finsupp.single_apply] using h1
          linarith
        have hUS' : U' ≤ supp S := by
          have himg : Finset.image (cellVertices ι ((F.obj (op U')).map θ.op c)) Finset.univ ⊆ S := by
            intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv; exact hmemS i
          have hS_sub : S ⊆ Finset.image (cellVertices ι ((F.obj (op U')).map θ.op c)) Finset.univ := by
            intro v hv
            rw [← hS', Finsupp.mem_support_iff, ← hs0, StdSimplex.map_map] at hv
            by_contra hnot
            exact hv (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦
              hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ i, by
                rw [cellVertices_map]; exact hi⟩))
          exact (le_supp_image_vertices ι supp hsupp ((F.obj (op U')).map θ.op c)).trans
            (supp_antitone ι supp hsupp hS_sub)
        rw [ι_eq_cellChart ι supp hsupp S hS _ (x', s0) hUS' hmemS]
        congr 1
        refine Prod.ext (Subtype.ext rfl) ?_
        apply StdSimplex.weights_inj.1
        apply Finsupp.mapDomain_injective (f := (Subtype.val : S → V)) Subtype.val_injective
        change ((s0.map _).map (Subtype.val : S → V)).weights = _
        rw [StdSimplex.map_map]
        have hch := (hmem_range c s' hS').choose_spec
        rw [← StdSimplex.weights_map, hch, ← hs0, StdSimplex.map_map]
        congr 2; funext x
        exact congrArg (fun f : Fin _ →o V ↦ f x) (cellVertices_map ι θ c)
      have hSb : (r.map (cellVertices ι b)).weights.support = S :=
        congrArg (fun q : StdSimplex ℝ V ↦ q.weights.support) hw.symm
      change RelativeRealization.ι F U n a (u, t) = RelativeRealization.ι F W m b (w, r)
      rw [hrep a u t rfl, hrep b w r hSb]
      congr 1
      refine Prod.ext (Subtype.ext hb) ?_
      apply StdSimplex.weights_inj.1
      apply Finsupp.mapDomain_injective (f := (Subtype.val : S → V)) Subtype.val_injective
      rw [← StdSimplex.weights_map, ← StdSimplex.weights_map]
      have h1 := (hmem_range a t rfl).choose_spec
      have h2 := (hmem_range b r hSb).choose_spec
      exact congrArg StdSimplex.weights (h1.trans (hw.trans h2.symm))

include ι hsupp in
/-- Barycentric description of `RelativeRealization.Space F`. -/
private abbrev CellBarycentric :=
  { p : X × StdSimplex ℝ V // p.1 ∈ (supp p.2.weights.support).1 }

include ι hsupp in
private def cellBarycentricEquiv :
    RelativeRealization.Space F ≃ CellBarycentric supp :=
  Equiv.ofBijective
    (fun y ↦ ⟨(RelativeRealization.base F y, cellWeights ι y),
      base_mem_supp_support ι supp hsupp y⟩)
    ⟨fun _ _ h ↦ cellSpace_ext ι supp hsupp
        (congrArg (fun p : CellBarycentric supp ↦ p.1.1) h)
        (congrArg (fun p : CellBarycentric supp ↦ p.1.2) h),
     fun ⟨⟨x, w⟩, hw⟩ ↦ by
      let S := w.weights.support
      have hS : S.Nonempty := w.support_weights_nonempty
      obtain ⟨t, ht⟩ := (StdSimplex.mem_range_map_iff (Subtype.val : S → V) w).2 (fun v hv ↦
        Finsupp.notMem_support_iff.1 fun hmem ↦ hv ⟨⟨v, hmem⟩, rfl⟩)
      exact ⟨cellChart ι supp hsupp S hS (⟨x, hw⟩, t),
        Subtype.ext (Prod.ext (base_cellChart ι supp hsupp S hS _ _)
          ((cellWeights_cellChart ι supp hsupp S hS _ _).trans ht))⟩⟩

include ι hsupp in
@[simp]
private theorem base_cellBarycentricEquiv_symm (p : CellBarycentric supp) :
    RelativeRealization.base F ((cellBarycentricEquiv ι supp hsupp).symm p) = p.1.1 :=
  congrArg (fun q : CellBarycentric supp ↦ q.1.1)
    ((cellBarycentricEquiv ι supp hsupp).apply_symm_apply p)

include ι hsupp in
@[simp]
private theorem cellWeights_cellBarycentricEquiv_symm (p : CellBarycentric supp) :
    cellWeights ι ((cellBarycentricEquiv ι supp hsupp).symm p) = p.1.2 :=
  congrArg (fun q : CellBarycentric supp ↦ q.1.2)
    ((cellBarycentricEquiv ι supp hsupp).apply_symm_apply p)

/-! #### Barycentric coordinates on `|F(U)|` and factorization of `Sing |F(U)| ⟶ Sing_X(U, |F|_X)` -/

include ι in
/-- Simplicial map `F(U) ⟶ Sing(V → ℝ)` computing barycentric weights. -/
private def fiberWeightsMap (U : B) : F.obj (op U) ⟶ TopCat.toSSet.obj (TopCat.of (V → ℝ)) :=
  let toW (n : SimplexCategory) (a : (F.obj (op U)).obj (op n)) :
      C(StdSimplex ℝ (Fin (n.len + 1)), TopCat.of (V → ℝ)) :=
    ⟨fun w v ↦ (w.map (cellVertices ι a)).weights v,
     continuous_pi fun v ↦ (StdSimplex.continuous_weights_apply ℝ v).comp
       (StdSimplex.continuous_map ℝ (cellVertices ι a))⟩
  { app n := ↾fun a ↦ (TopCat.toSSetObjEquiv _ n).symm (toW n.unop a)
    naturality m n f := by
      apply ConcreteCategory.hom_ext; intro a
      apply (TopCat.toSSetObjEquiv _ n).injective
      ext w v
      have h := TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of (V → ℝ)) f.unop
        ((TopCat.toSSetObjEquiv _ m).symm (toW m.unop a)) w
      change TopCat.toSSetObjEquiv _ n ((TopCat.toSSet.obj (TopCat.of (V → ℝ))).map f
        ((TopCat.toSSetObjEquiv _ m).symm (toW m.unop a))) w = _ at h
      rw [Equiv.apply_symm_apply] at h
      change (toW n.unop ((F.obj (op U)).map f a)) w v =
        (TopCat.toSSetObjEquiv _ n ((TopCat.toSSet.obj (TopCat.of (V → ℝ))).map f
          ((TopCat.toSSetObjEquiv _ m).symm (toW m.unop a)))) w v
      rw [congrFun h v]
      change ((w.map (cellVertices ι ((F.obj (op U)).map f a))).weights v) =
        (((w.map f.unop.toOrderHom).map (cellVertices ι a)).weights v)
      rw [show f = f.unop.op from rfl, cellVertices_map, StdSimplex.map_map]; rfl }

include ι in
/-- Barycentric weights on the geometric realization `|F(U)|`. -/
private def fiberWeights (U : B) : C(|F.obj (op U)|, V → ℝ) :=
  ((sSetTopAdj.homEquiv (F.obj (op U)) (TopCat.of (V → ℝ))).symm (fiberWeightsMap ι U)).hom

include ι in
omit [∀ U, Mono (ι.app U)] in
private theorem fiberWeights_realizationPoint (U : B) {d : ℕ} (a : (F.obj (op U)) _⦋d⦌)
    (w : StdSimplex ℝ (Fin (d + 1))) (v : V) :
    fiberWeights ι U (realizationPoint a w) v = (w.map (cellVertices ι a)).weights v := by
  dsimp only [fiberWeights]
  have h := realizationPoint_homEquiv_apply
    ((sSetTopAdj.homEquiv (F.obj (op U)) (TopCat.of (V → ℝ))).symm (fiberWeightsMap ι U)) a w
  rw [Equiv.apply_symm_apply] at h
  exact congrFun h v

include ι in
/-- The barycentric simplex `StdSimplex ℝ V` attached to a point of `|F(U)|`. -/
private def fiberSimplex (U : B) (z : |F.obj (op U)|) : StdSimplex ℝ V :=
  let h := exists_realizationPoint z
  h.choose_spec.choose_spec.choose.map (cellVertices ι h.choose_spec.choose)

include ι in
omit [∀ U, Mono (ι.app U)] in
private theorem fiberSimplex_weight (U : B) (z : |F.obj (op U)|) (v : V) :
    (fiberSimplex ι U z).weights v = fiberWeights ι U z v := by
  dsimp only [fiberSimplex]
  rw [← fiberWeights_realizationPoint ι U]
  exact congrArg (fun p ↦ fiberWeights ι U p v) (exists_realizationPoint z).choose_spec.choose_spec.choose_spec

include ι in
omit [∀ U, Mono (ι.app U)] in
private theorem fiberSimplex_realizationPoint (U : B) {d : ℕ} (a : (F.obj (op U)) _⦋d⦌)
    (w : StdSimplex ℝ (Fin (d + 1))) :
    fiberSimplex ι U (realizationPoint a w) = w.map (cellVertices ι a) := by
  ext v
  rw [fiberSimplex_weight, fiberWeights_realizationPoint]

include ι in
/-- `fiberSimplex ι U` is injective on `|F(U)|`. -/
private theorem fiberSimplex_injective (U : B) : Function.Injective (fiberSimplex ι U) := by
  intro z₁ z₂ h
  obtain ⟨d₁, a₁, w₁, rfl⟩ := exists_realizationPoint z₁
  obtain ⟨d₂, a₂, w₂, rfl⟩ := exists_realizationPoint z₂
  rw [fiberSimplex_realizationPoint, fiberSimplex_realizationPoint] at h
  -- Reduce both representatives to their positive support, where both simplices coincide by `cell_ext`.
  have hred : ∀ {d : ℕ} (a : (F.obj (op U)) _⦋d⦌) (w : StdSimplex ℝ (Fin (d + 1))),
      ∃ (k : ℕ) (b : (F.obj (op U)) _⦋k⦌) (t : StdSimplex ℝ (Fin (k + 1))),
        realizationPoint a w = realizationPoint b t ∧
        StrictMono (cellVertices ι b) ∧
        t.map (cellVertices ι b) = w.map (cellVertices ι a) ∧
        ∀ i, 0 < t.weights i := by
    intro d a w
    let S := (w.map (cellVertices ι a)).weights.support
    have hS : S.Nonempty := (w.map (cellVertices ι a)).support_weights_nonempty
    let k := S.card - 1
    have hk : S.card = k + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 hS)).symm
    let e := S.orderIsoOfFin hk
    -- Restrict `a` to the positive-weight vertices `pos ⊆ Fin (d+1)`, then factor onto `S`.
    let pos := w.weights.support
    have hpos_ne : pos.Nonempty := w.support_weights_nonempty
    have hex : ∀ j : Fin (k + 1), ∃ i ∈ pos, cellVertices ι a i = (e j).1 := fun j ↦ by
      have hj : (e j).1 ∈ (Finsupp.mapDomain (cellVertices ι a) w.weights).support := (e j).2
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hj)
      exact ⟨i, hi, heq⟩
    let pick (j : Fin (k + 1)) : Fin (d + 1) :=
      (pos.filter fun i ↦ cellVertices ι a i = (e j).1).min' (by
        obtain ⟨i, hi, heq⟩ := hex j; exact ⟨i, Finset.mem_filter.2 ⟨hi, heq⟩⟩)
    have hpick_spec (j : Fin (k + 1)) : cellVertices ι a (pick j) = (e j).1 := by
      dsimp only [pick]
      exact (Finset.mem_filter.1 (Finset.min'_mem (pos.filter fun i ↦ cellVertices ι a i = (e j).1) _)).2
    have hpick_mono : Monotone pick := by
      intro j₁ j₂ hj
      by_contra hlt
      push Not at hlt
      have hle := (cellVertices ι a).monotone hlt.le
      rw [hpick_spec, hpick_spec] at hle
      have heq : j₁ = j₂ := le_antisymm hj (e.le_iff_le.1 hle)
      subst heq; exact lt_irrefl _ hlt
    let θ : ⦋k⦌ ⟶ ⦋d⦌ := SimplexCategory.Hom.mk ⟨pick, hpick_mono⟩
    let b : (F.obj (op U)) _⦋k⦌ := (F.obj (op U)).map θ.op a
    have hb_vert (j : Fin (k + 1)) : cellVertices ι b j = (e j).1 := by
      rw [cellVertices_map]; exact hpick_spec j
    have hb_strict : StrictMono (cellVertices ι b) := fun j₁ j₂ hlt ↦ by
      rw [hb_vert, hb_vert]; exact e.strictMono hlt
    -- Factor `a` restricted to `pos` through `b`!
    let dp := pos.card - 1
    have hdp : pos.card = dp + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 hpos_ne)).symm
    let ep := pos.orderIsoOfFin hdp
    let θp : ⦋dp⦌ ⟶ ⦋d⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ (ep i).1, fun _ _ h ↦ ep.monotone h⟩
    obtain ⟨wp, hwp⟩ := (StdSimplex.mem_range_map_iff θp.toOrderHom w).2 (fun i hi ↦
      Finsupp.notMem_support_iff.1 fun hmem ↦ hi ⟨ep.symm ⟨i, hmem⟩,
        congrArg Subtype.val (ep.apply_symm_apply ⟨i, hmem⟩)⟩)
    have hmemS (i : Fin (dp + 1)) : cellVertices ι a (ep i).1 ∈ S := by
      rw [Finsupp.mem_support_iff, StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
        Finsupp.sum]
      have h1 : 0 < w.weights (ep i).1 :=
        lt_of_le_of_ne (w.nonneg _) (Finsupp.mem_support_iff.1 (ep i).2).symm
      have h2 : w.weights (ep i).1 ≤ ∑ x ∈ w.weights.support,
          Finsupp.single (cellVertices ι a x) (w.weights x) (cellVertices ι a (ep i).1) := by
        have := Finset.single_le_sum (f := fun x ↦
            Finsupp.single (cellVertices ι a x) (w.weights x) (cellVertices ι a (ep i).1))
          (fun j _ ↦ by rw [Finsupp.single_apply]; split_ifs <;> [exact w.nonneg j; exact le_rfl])
          (ep i).2
        simpa [Finsupp.single_apply] using this
      linarith
    let σp : ⦋dp⦌ ⟶ ⦋k⦌ := SimplexCategory.Hom.mk
      ⟨fun i ↦ e.symm ⟨cellVertices ι a (ep i).1, hmemS i⟩,
       fun _ _ h ↦ e.symm.monotone ((cellVertices ι a).monotone (ep.monotone h))⟩
    have hfac_b : (F.obj (op U)).map σp.op b = (F.obj (op U)).map θp.op a := by
      apply cell_ext ι
      ext i
      change cellVertices ι ((F.obj (op U)).map σp.op b) i =
        cellVertices ι ((F.obj (op U)).map θp.op a) i
      rw [cellVertices_map ι σp b, cellVertices_map ι θp a]
      change cellVertices ι b (σp.toOrderHom i) = cellVertices ι a (ep i).1
      rw [hb_vert]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    let t := wp.map σp.toOrderHom
    refine ⟨k, b, t, ?_, hb_strict, ?_, ?_⟩
    · rw [← hwp, ← realizationPoint_map θp a wp, ← hfac_b, realizationPoint_map σp b wp]
    · dsimp only [t]
      rw [StdSimplex.map_map, ← hwp, StdSimplex.map_map]
      congr 1; funext i
      change cellVertices ι b (σp.toOrderHom i) = cellVertices ι a (ep i).1
      rw [hb_vert]; exact congrArg Subtype.val (e.apply_symm_apply _)
    · intro j
      have htw : (t.map (cellVertices ι b)).weights (e j).1 = t.weights j := by
        rw [← hb_vert j]
        exact Finsupp.mapDomain_apply_of_injective hb_strict.injective _ j
      have hpos_j : 0 < (w.map (cellVertices ι a)).weights (e j).1 :=
        lt_of_le_of_ne ((w.map _).nonneg _) (Finsupp.mem_support_iff.1 (e j).2).symm
      rw [← htw]
      have heq_t : t.map (cellVertices ι b) = w.map (cellVertices ι a) := by
        dsimp only [t]
        rw [StdSimplex.map_map, ← hwp, StdSimplex.map_map]
        congr 1; funext i
        change cellVertices ι b (σp.toOrderHom i) = cellVertices ι a (ep i).1
        rw [hb_vert]; exact congrArg Subtype.val (e.apply_symm_apply _)
      rwa [heq_t]
  obtain ⟨k₁, b₁, t₁, hr₁, hs₁, hw₁, hp₁⟩ := hred a₁ w₁
  obtain ⟨k₂, b₂, t₂, hr₂, hs₂, hw₂, hp₂⟩ := hred a₂ w₂
  rw [hr₁, hr₂]
  have hwt : t₁.map (cellVertices ι b₁) = t₂.map (cellVertices ι b₂) := hw₁.trans (h.trans hw₂.symm)
  have himg : Finset.image (cellVertices ι b₁) Finset.univ =
      Finset.image (cellVertices ι b₂) Finset.univ := by
    have h1 (k : ℕ) (b : (F.obj (op U)) _⦋k⦌) (t : StdSimplex ℝ (Fin (k + 1)))
        (hs : StrictMono (cellVertices ι b)) (hp : ∀ i, 0 < t.weights i) :
        (t.map (cellVertices ι b)).weights.support = Finset.image (cellVertices ι b) Finset.univ := by
      ext v
      simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hne
        by_contra hnot
        exact hne (Finsupp.mapDomain_of_notMem_range _ _ hnot)
      · rintro ⟨i, rfl⟩
        rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hs.injective]
        exact (hp i).ne'
    rw [← h1 k₁ b₁ t₁ hs₁ hp₁, ← h1 k₂ b₂ t₂ hs₂ hp₂, hwt]
  have hcard : k₁ = k₂ := by
    have h1 := Finset.card_image_of_injective (s := Finset.univ) hs₁.injective
    have h2 := Finset.card_image_of_injective (s := Finset.univ) hs₂.injective
    have h3 : (Finset.image (cellVertices ι b₁) Finset.univ).card =
        (Finset.image (cellVertices ι b₂) Finset.univ).card := congrArg Finset.card himg
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  subst hcard
  have hb_eq : b₁ = b₂ := by
    apply cell_ext ι
    have hord : ∀ i : Fin (k₁ + 1), cellVertices ι b₁ i = cellVertices ι b₂ i := by
      rintro ⟨m, hm⟩
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        let i : Fin (k₁ + 1) := ⟨m, hm⟩
        have h12 : ∃ j, cellVertices ι b₂ j = cellVertices ι b₁ i := by
          have : cellVertices ι b₁ i ∈ Finset.image (cellVertices ι b₂) Finset.univ :=
            himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
          obtain ⟨j, _, hj⟩ := Finset.mem_image.1 this; exact ⟨j, hj⟩
        have h21 : ∃ j, cellVertices ι b₁ j = cellVertices ι b₂ i := by
          have : cellVertices ι b₂ i ∈ Finset.image (cellVertices ι b₁) Finset.univ :=
            himg.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
          obtain ⟨j, _, hj⟩ := Finset.mem_image.1 this; exact ⟨j, hj⟩
        obtain ⟨j₂, hj₂⟩ := h12; obtain ⟨j₁, hj₁⟩ := h21
        have hle1 : i ≤ j₂ := by
          by_contra hlt; push Not at hlt
          have hlt' : j₂.1 < m := hlt
          have := hs₁ hlt
          rw [ih j₂.1 hlt' j₂.2, hj₂] at this
          exact lt_irrefl _ this
        have hle2 : i ≤ j₁ := by
          by_contra hlt; push Not at hlt
          have hlt' : j₁.1 < m := hlt
          have := hs₂ hlt
          rw [← ih j₁.1 hlt' j₁.2, hj₁] at this
          exact lt_irrefl _ this
        exact le_antisymm (hj₁ ▸ hs₁.monotone hle2) (hj₂ ▸ hs₂.monotone hle1)
    exact OrderHom.ext _ _ (funext hord)
  subst hb_eq
  have ht_eq : t₁ = t₂ := by
    apply StdSimplex.weights_inj.1
    exact Finsupp.mapDomain_injective hs₁.injective (congrArg StdSimplex.weights hwt)
  subst ht_eq
  rfl

include ι in
omit [∀ U, Mono (ι.app U)] in
/-- Every compact space mapping continuously into `|F(U)|` has only finitely many distinct vertex
supports in its image. -/
private theorem finite_support_image_of_compact {K : Type v} [TopologicalSpace K] [CompactSpace K]
    (U : B) (f : C(K, |F.obj (op U)|)) :
    (Set.range fun k : K ↦ (fiberSimplex ι U (f k)).weights.support).Finite := by
  by_contra hinf
  have : Infinite (Set.range fun k : K ↦ (fiberSimplex ι U (f k)).weights.support) :=
    Set.infinite_coe_iff.2 hinf
  let emb : ℕ ↪ Set.range (fun k : K ↦ (fiberSimplex ι U (f k)).weights.support) :=
    Infinite.natEmbedding _
  let pick (m : ℕ) : K := (emb m).2.choose
  have hpick (m : ℕ) : (fiberSimplex ι U (f (pick m))).weights.support = (emb m).1 :=
    (emb m).2.choose_spec
  let pts : ℕ → |F.obj (op U)| := fun m ↦ f (pick m)
  have hpts_inj : Function.Injective pts := fun m₁ m₂ heq ↦ emb.injective (Subtype.ext (by
    rw [← hpick m₁, ← hpick m₂]; exact congrArg (fun z ↦ (fiberSimplex ι U z).weights.support) heq))
  -- Every subset of `Set.range pts` is closed in `|F(U)|` (hence `Set.range pts` is closed discrete).
  have hclosed_sub : ∀ s : Set ℕ, IsClosed (pts '' s) := by
    intro s
    rw [TopCat.isClosed_iff_of_isColimit _ (isColimitOfPreserves toTop
      (denseAtUliftYoneda (F.obj (op U))))]
    intro j
    let a : (F.obj (op U)) _⦋j.left.len⦌ := SSet.yonedaEquiv j.hom
    let Vj := Finset.image (cellVertices ι a) Finset.univ
    -- Any `m` with `pts m ∈ Set.range (toTop.map j.hom)` satisfies `(emb m).1 ⊆ Vj`.
    let Mset : Set ℕ := Set.ofPred fun m ↦ m ∈ s ∧ pts m ∈ Set.range (toTop.map j.hom)
    have hfin_pre : Mset.Finite := by
      refine (Vj.powerset.finite_toSet.preimage (f := fun m ↦ (emb m).1)
        (fun m₁ _ m₂ _ h ↦ emb.injective (Subtype.ext h))).subset ?_
      rintro m ⟨_, z, hz⟩
      change (emb m).1 ∈ (Vj.powerset : Set (Finset V))
      rw [Finset.mem_coe, Finset.mem_powerset, ← hpick m]
      obtain ⟨d, θ, w, hzw⟩ := exists_realizationPoint (z : |Δ[j.left.len]|)
      have hmap : toTop.map j.hom z = realizationPoint (j.hom.app (op ⦋d⦌) θ) w := by
        rw [← hzw, realizationPoint_naturality]
      have hfac : j.hom.app (op ⦋d⦌) θ = (F.obj (op U)).map (stdSimplex.objEquiv θ).op a := by
        conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv j.hom]
        rfl
      change (fiberSimplex ι U (pts m)).weights.support ⊆ Vj
      rw [← hz, hmap, hfac, fiberSimplex_realizationPoint]
      intro v hv
      by_contra hnot
      exact Finsupp.mem_support_iff.1 hv (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦ by
        rw [cellVertices_map] at hi
        exact hnot (Finset.mem_image.2 ⟨(stdSimplex.objEquiv θ).toOrderHom i, Finset.mem_univ _, hi⟩))
    have heq_pre : (toTop.map j.hom) ⁻¹' (pts '' s) =
        ⋃ m ∈ Mset, (toTop.map j.hom) ⁻¹' {pts m} := by
      ext z
      simp only [Mset, Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨m, hm, hz⟩ ↦ ⟨m, ⟨hm, z, hz.symm⟩, hz.symm⟩,
        fun ⟨m, ⟨hm, _⟩, hz⟩ ↦ ⟨m, hm, hz.symm⟩⟩
    change IsClosed ((toTop.map j.hom) ⁻¹' (pts '' s))
    rw [heq_pre]
    have : T2Space |F.obj (op U)| := t2Space_realization _
    exact hfin_pre.isClosed_biUnion fun m _ ↦
      isClosed_singleton.preimage (toTop.map j.hom).hom.continuous
  -- `pts '' Set.univ` is compact (closed subset of compact `Set.range f`) and infinite discrete!
  have hcomp : IsCompact (pts '' Set.univ) :=
    (isCompact_range f.continuous).of_isClosed_subset (hclosed_sub Set.univ)
      (by rintro _ ⟨m, _, rfl⟩; exact ⟨pick m, rfl⟩)
  -- Cover `pts '' Set.univ` by open sets `O_m := (pts '' {k | k ≠ m})ᶜ`, each containing only `pts m`.
  let O (m : ℕ) : Set |F.obj (op U)| := (pts '' {k | k ≠ m})ᶜ
  have hO_open (m : ℕ) : IsOpen (O m) := (hclosed_sub _).isOpen_compl
  have hO_cov : pts '' Set.univ ⊆ ⋃ m : ℕ, O m := by
    rintro _ ⟨m, _, rfl⟩
    refine Set.mem_iUnion.2 ⟨m, ?_⟩
    rintro ⟨k, hk, heq⟩
    exact hk (hpts_inj heq)
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover O hO_open hO_cov
  let m₀ := T.sup id + 1
  have hm₀_not : m₀ ∉ T := fun h ↦ by have := Finset.le_sup (f := id) h; dsimp at this; omega
  have hmem := hT (Set.mem_image_of_mem pts (Set.mem_univ m₀))
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨m, hmT, hmO⟩ := hmem
  exact hmO ⟨m₀, fun heq ↦ hm₀_not (heq ▸ hmT), rfl⟩

include ι hsupp in
/-- Fiberwise chart `U × |F(U)| ⟶ RelativeRealization.Space F`, which is continuous on `U × K`
whenever a continuous map `f : K ⟶ |F(U)|` has compact domain `K`. -/
private def fiberToSpace (U : B) (u : U.1) (z : |F.obj (op U)|) :
    RelativeRealization.Space F :=
  (cellBarycentricEquiv ι supp hsupp).symm
    ⟨(u.1, fiberSimplex ι U z), by
      obtain ⟨d, a, w, rfl⟩ := exists_realizationPoint z
      rw [fiberSimplex_realizationPoint]
      have hsub : (w.map (cellVertices ι a)).weights.support ⊆
          Finset.image (cellVertices ι a) Finset.univ := by
        intro v hv; by_contra hnot
        exact Finsupp.mem_support_iff.1 hv (Finsupp.mapDomain_of_notMem_range _ _
          fun ⟨i, hi⟩ ↦ hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩))
      exact (supp_antitone ι supp hsupp hsub) (le_supp_image_vertices ι supp hsupp a u.2)⟩

include ι hsupp in
@[simp]
private theorem base_fiberToSpace (U : B) (u : U.1) (z : |F.obj (op U)|) :
    RelativeRealization.base F (fiberToSpace ι supp hsupp U u z) = u.1 :=
  base_cellBarycentricEquiv_symm ι supp hsupp _

include ι hsupp in
@[simp]
private theorem cellWeights_fiberToSpace (U : B) (u : U.1) (z : |F.obj (op U)|) :
    cellWeights ι (fiberToSpace ι supp hsupp U u z) = fiberSimplex ι U z :=
  cellWeights_cellBarycentricEquiv_symm ι supp hsupp _

include ι hsupp in
private theorem fiberToSpace_realizationPoint (U : B) (u : U.1) {d : ℕ}
    (a : (F.obj (op U)) _⦋d⦌) (w : StdSimplex ℝ (Fin (d + 1))) :
    fiberToSpace ι supp hsupp U u (realizationPoint a w) =
      RelativeRealization.ι F U ⦋d⦌ a (u, w) := by
  apply cellSpace_ext ι supp hsupp
  · rw [base_fiberToSpace, RelativeRealization.base_ι]
  · rw [cellWeights_fiberToSpace, fiberSimplex_realizationPoint, cellWeights_ι]

include ι hsupp in
/-- Continuity of `(u, k) ↦ fiberToSpace U u (f k)` for any continuous `f : K ⟶ |F(U)|` from a
compact space `K`! -/
private theorem continuous_fiberToSpace_comp {K : Type v} [TopologicalSpace K] [CompactSpace K]
    (U : B) (f : C(K, |F.obj (op U)|)) :
    Continuous (fun p : U.1 × K ↦ fiberToSpace ι supp hsupp U p.1 (f p.2)) := by
  have hfin := finite_support_image_of_compact ι U f
  let FinS : Finset (Finset V) := hfin.toFinset
  -- Build a finite closed cover of `U × K` indexed by `S ∈ FinS`:
  -- `C_S := {(u, k) | support(fiberSimplex(f k)) ⊆ S}` is closed because `w_v(f k) = 0` for `v ∉ S`!
  -- Wait: `S ∈ FinS` implies `U ≤ supp S`!
  have hU_le : ∀ S ∈ FinS, U ≤ supp S := by
    intro S hS
    obtain ⟨k, hk⟩ := hfin.mem_toFinset.1 hS
    dsimp only at hk
    obtain ⟨d, a, w, hfk⟩ := exists_realizationPoint (f k)
    rw [← hfk, fiberSimplex_realizationPoint] at hk
    have hsub : S ⊆ Finset.image (cellVertices ι a) Finset.univ := by
      rw [← hk]; intro v hv; by_contra hnot
      exact Finsupp.mem_support_iff.1 hv (Finsupp.mapDomain_of_notMem_range _ _
        fun ⟨i, hi⟩ ↦ hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩))
    exact (le_supp_image_vertices ι supp hsupp a).trans (supp_antitone ι supp hsupp hsub)
  have hS_ne : ∀ S ∈ FinS, S.Nonempty := by
    intro S hS
    obtain ⟨k, hk⟩ := hfin.mem_toFinset.1 hS
    exact hk ▸ (fiberSimplex ι U (f k)).support_weights_nonempty
  -- `C S := { p : U × K | ∀ v ∉ S, fiberWeights U (f p.2) v = 0 }` is closed and covers `U × K`!
  let C (S : Finset V) : Set (U.1 × K) :=
    Set.ofPred fun p ↦ ∀ v ∉ S, fiberWeights ι U (f p.2) v = 0
  have hC_closed (S : Finset V) : IsClosed (C S) := by
    have : C S = ⋂ v ∈ (S : Set V)ᶜ, (fun p : U.1 × K ↦ fiberWeights ι U (f p.2) v) ⁻¹' {0} := by
      ext p; simp [C]
    rw [this]
    exact isClosed_biInter fun v _ ↦ isClosed_singleton.preimage
      (((continuous_apply v).comp (fiberWeights ι U).continuous).comp (f.continuous.comp continuous_snd))
  have hC_cov : (⋃ S ∈ FinS, C S) = Set.univ := by
    refine Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion₂.2
      ⟨(fiberSimplex ι U (f p.2)).weights.support, hfin.mem_toFinset.2 ⟨p.2, rfl⟩,
        fun v hv ↦ by rw [← fiberSimplex_weight]; exact Finsupp.notMem_support_iff.1 hv⟩
  rw [continuous_iff_isClosed]
  intro Z hZ
  have hdecomp : (fun p : U.1 × K ↦ fiberToSpace ι supp hsupp U p.1 (f p.2)) ⁻¹' Z =
      ⋃ S : {S // S ∈ FinS},
        ((fun p : U.1 × K ↦ fiberToSpace ι supp hsupp U p.1 (f p.2)) ⁻¹' Z ∩ C S.1) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hp
      have hmem : p ∈ ⋃ S ∈ FinS, C S := hC_cov ▸ Set.mem_univ p
      obtain ⟨S, hS, hpC⟩ := Set.mem_iUnion₂.1 hmem
      exact ⟨⟨S, hS⟩, hp, hpC⟩
    · rintro ⟨_, hp, _⟩; exact hp
  rw [hdecomp]
  refine isClosed_iUnion_of_finite fun ⟨S, hS⟩ ↦ ?_
  have hne := hS_ne S hS
  have hle := hU_le S hS
  -- On `C S`, `(u, k) ↦ fiberToSpace U u (f k)` factors continuously through `cellChart S hne`!
  have hwMap_mem (p : C S) :
      fiberSimplex ι U (f p.1.2) ∈ Set.range (StdSimplex.map (Subtype.val : S → V)) :=
    (StdSimplex.mem_range_map_iff (Subtype.val : S → V) (fiberSimplex ι U (f p.1.2))).2
      (fun v hv ↦ by
        rw [fiberSimplex_weight]
        exact p.2 v fun hmem ↦ hv ⟨⟨v, hmem⟩, rfl⟩)
  let wMap (p : C S) : StdSimplex ℝ S := (hwMap_mem p).choose
  have hwMap_spec (p : C S) : (wMap p).map Subtype.val = fiberSimplex ι U (f p.1.2) :=
    (hwMap_mem p).choose_spec
  have hwMap_cont : Continuous wMap := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ S).continuous_iff]
    refine continuous_pi fun v ↦ ?_
    have heq (p : C S) : (wMap p).weights v = fiberWeights ι U (f p.1.2) v.1 := by
      rw [← fiberSimplex_weight, ← hwMap_spec p]
      exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ v).symm
    exact (((continuous_apply v.1).comp (fiberWeights ι U).continuous).comp
      (f.continuous.comp (continuous_snd.comp continuous_subtype_val))).congr fun p ↦ (heq p).symm
  let chartOnCS : C(C S, RelativeRealization.Space F) :=
    (cellChart ι supp hsupp S hne).comp
      (ContinuousMap.prodMk
        ⟨fun p : C S ↦ ⟨p.1.1.1, hle p.1.1.2⟩,
         (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _⟩
        ⟨wMap, hwMap_cont⟩)
  have hagree (p : C S) : chartOnCS p = fiberToSpace ι supp hsupp U p.1.1 (f p.1.2) := by
    apply cellSpace_ext ι supp hsupp
    · rw [base_fiberToSpace]; exact base_cellChart ι supp hsupp S hne _ _
    · rw [cellWeights_fiberToSpace]
      exact (cellWeights_cellChart ι supp hsupp S hne _ _).trans (hwMap_spec p)
  have hpre : (Subtype.val : C S → U.1 × K) '' (chartOnCS ⁻¹' Z) =
      (fun p : U.1 × K ↦ fiberToSpace ι supp hsupp U p.1 (f p.2)) ⁻¹' Z ∩ C S := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨q, hq⟩, hZ', rfl⟩
      exact ⟨by rwa [← hagree ⟨q, hq⟩], hq⟩
    · rintro ⟨hZ', hp⟩
      exact ⟨⟨p, hp⟩, by rwa [hagree ⟨p, hp⟩], rfl⟩
  rw [← hpre]
  exact (hC_closed S).isClosedEmbedding_subtypeVal.isClosedMap _ (hZ.preimage chartOnCS.continuous)

include ι hsupp in
/-- The natural transformation `Sing |F| ⟶ Sing_X |F|_X` on `B`. -/
def singularToRelativeSingular :
    (F ⋙ SSet.toTop ⋙ TopCat.toSSet) ⟶
      relativeSingularBasisPresheaf B (RelativeRealization.obj F) where
  app U :=
    { app m := ↾fun s ↦
        let f := TopCat.toSSetObjEquiv |F.obj U| m s
        ⟨⟨fun p ↦ fiberToSpace ι supp hsupp U.unop p.1 (f p.2),
          continuous_fiberToSpace_comp ι supp hsupp U.unop f⟩,
         fun p ↦ base_fiberToSpace ι supp hsupp U.unop p.1 (f p.2)⟩
      naturality m n k := by
        apply ConcreteCategory.hom_ext; intro s
        apply Subtype.ext; ext ⟨u, t⟩
        dsimp only [relativeSingularSet, ContinuousMap.coe_mk,
          ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, ContinuousMap.id_apply]
        exact congrArg (fiberToSpace ι supp hsupp U.unop u)
          (TopCat.toSSetObjEquiv_naturality_apply k.unop s t) }
  naturality U₁ U₂ g := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext ⟨u, t⟩
    let u₂ : U₂.unop.1 := u
    let u₁ : U₁.unop.1 := ⟨u.1, leOfHom g.unop u.2⟩
    apply cellSpace_ext ι supp hsupp
    · change RelativeRealization.base F (fiberToSpace ι supp hsupp U₂.unop u₂
          (TopCat.toSSetObjEquiv |F.obj U₂| m ((TopCat.toSSet.map (toTop.map (F.map g))).app m s) t)) =
        RelativeRealization.base F (fiberToSpace ι supp hsupp U₁.unop u₁
          (TopCat.toSSetObjEquiv |F.obj U₁| m s t))
      rw [base_fiberToSpace, base_fiberToSpace]
    · change cellWeights ι (fiberToSpace ι supp hsupp U₂.unop u₂
          (TopCat.toSSetObjEquiv |F.obj U₂| m ((TopCat.toSSet.map (toTop.map (F.map g))).app m s) t)) =
        cellWeights ι (fiberToSpace ι supp hsupp U₁.unop u₁
          (TopCat.toSSetObjEquiv |F.obj U₁| m s t))
      rw [cellWeights_fiberToSpace, cellWeights_fiberToSpace]
      have hnat : TopCat.toSSetObjEquiv |F.obj U₂| m ((TopCat.toSSet.map (toTop.map (F.map g))).app m s) t =
          toTop.map (F.map g) (TopCat.toSSetObjEquiv |F.obj U₁| m s t) := rfl
      rw [hnat]
      obtain ⟨d, a, w, hz⟩ := exists_realizationPoint (TopCat.toSSetObjEquiv |F.obj U₁| m s t)
      rw [← hz, realizationPoint_naturality, fiberSimplex_realizationPoint,
        fiberSimplex_realizationPoint, show g = g.unop.op from rfl, cellVertices_restrict]

end CellularRealization

/-! ### Section 3: HTT Lemma 7.1.4.2 on `paracompactOpens X` -/

section Lemma7142

variable {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]

omit [T2Space X] [ParacompactSpace X] in
/-- Continuity of straight-line homotopy `H(p, λ) = (1 - s(λ)) * p + s(λ) * w(λ)` on the open
subset `Ω ⊆ Space F × P` where `λ ∈ tsupport (w_v) → cellWeight_v(p) > 0`. -/
private theorem continuous_straightLine_on_open
    {B : Set (Opens X)} {V : Type u} [LinearOrder V]
    {F : Bᵒᵖ ⥤ SSet.{u}} (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V))
    [∀ U, Mono (ι.app U)]
    (supp : Finset V → B)
    (hsupp : ∀ (V₀ : Finset V) (U : B),
      U ≤ supp V₀ ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U)))
    {P : Type v} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    (V₀ : Finset V) (w : C(P, StdSimplex ℝ V₀)) (s : C(P, I))
    {Y : Type u} [TopologicalSpace Y]
    (g : C(Y, RelativeRealization.Space F)) (qP : C(Y, P))
    (hdom : ∀ (y : Y) (v : V₀), qP y ∈ tsupport (fun z ↦ (w z).weights v) →
      0 < (cellWeights ι (g y)).weights v.1) :
    let H (y : Y) : RelativeRealization.Space F :=
      (cellBarycentricEquiv ι supp hsupp).symm
        ⟨(RelativeRealization.base F (g y),
          convexCombPair (1 - (s (qP y) : ℝ)) (s (qP y) : ℝ)
            (sub_nonneg.2 (s (qP y)).2.2) (s (qP y)).2.1 (sub_add_cancel _ _)
            (cellWeights ι (g y)) ((w (qP y)).map Subtype.val)),
         by
          have hsub : (convexCombPair (1 - (s (qP y) : ℝ)) (s (qP y) : ℝ)
              (sub_nonneg.2 (s (qP y)).2.2) (s (qP y)).2.1 (sub_add_cancel _ _)
              (cellWeights ι (g y)) ((w (qP y)).map Subtype.val)).weights.support ⊆
              (cellWeights ι (g y)).weights.support := by
            intro v hv
            rw [Finsupp.mem_support_iff] at hv ⊢
            intro h0
            apply hv
            simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, h0, mul_zero, zero_add]
            have hw0 : ((w (qP y)).map Subtype.val).weights v = 0 := by
              by_cases hv0 : v ∈ V₀
              · rw [StdSimplex.weights_map,
                  show ((Finsupp.mapDomain (Subtype.val : V₀ → V) (w (qP y)).weights) v) =
                    (w (qP y)).weights ⟨v, hv0⟩ from
                    Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨v, hv0⟩]
                by_contra hne
                have hgt := hdom y ⟨v, hv0⟩ (subset_tsupport _ (Function.mem_support.2 hne))
                linarith
              · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ ↦ hv0 (ha ▸ a.2)
            rw [hw0, mul_zero]
          exact (supp_antitone ι supp hsupp hsub) (base_mem_supp_support ι supp hsupp (g y))⟩
    Continuous H := by
  intro H
  -- Factor `H` through the open subset `Ω ⊆ Space F × P` where
  -- `∀ v : V₀, z ∈ tsupport (w_v) → 0 < cellWeight_v(p)`.
  let Ω : Set (RelativeRealization.Space F × P) :=
    Set.ofPred fun pz ↦ ∀ v : V₀, pz.2 ∈ tsupport (fun z ↦ (w z).weights v) →
      0 < (cellWeights ι pz.1).weights v.1
  have hΩ_open : IsOpen Ω := by
    have heq : Ω = ⋂ v : V₀,
        (((fun pz : RelativeRealization.Space F × P ↦ (cellWeights ι pz.1).weights v.1) ⁻¹'
          Set.Ioi 0) ∪ (Prod.snd ⁻¹' (tsupport (fun z ↦ (w z).weights v))ᶜ)) := by
      ext ⟨p, z⟩
      simp only [Ω, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_preimage,
        Set.mem_Ioi, Set.mem_compl_iff]
      exact forall_congr' fun v ↦ by tauto
    rw [heq]
    exact isOpen_iInter_of_finite fun v ↦
      (isOpen_Ioi.preimage ((continuous_cellWeight ι v.1).comp continuous_fst)).union
        ((isClosed_tsupport _).isOpen_compl.preimage continuous_snd)
  -- Define `H_Ω : Ω → Space F` and prove continuity via `isQuotientMap_quot_mk.continuous_lift_prod_left`!
  let H_Ω (pz : Ω) : RelativeRealization.Space F :=
    (cellBarycentricEquiv ι supp hsupp).symm
      ⟨(RelativeRealization.base F pz.1.1,
        convexCombPair (1 - (s pz.1.2 : ℝ)) (s pz.1.2 : ℝ)
          (sub_nonneg.2 (s pz.1.2).2.2) (s pz.1.2).2.1 (sub_add_cancel _ _)
          (cellWeights ι pz.1.1) ((w pz.1.2).map Subtype.val)),
       by
        have hsub : (convexCombPair (1 - (s pz.1.2 : ℝ)) (s pz.1.2 : ℝ)
            (sub_nonneg.2 (s pz.1.2).2.2) (s pz.1.2).2.1 (sub_add_cancel _ _)
            (cellWeights ι pz.1.1) ((w pz.1.2).map Subtype.val)).weights.support ⊆
            (cellWeights ι pz.1.1).weights.support := by
          intro v hv
          rw [Finsupp.mem_support_iff] at hv ⊢
          intro h0; apply hv
          simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, h0, mul_zero, zero_add]
          have hw0 : ((w pz.1.2).map Subtype.val).weights v = 0 := by
            by_cases hv0 : v ∈ V₀
            · rw [StdSimplex.weights_map,
                Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨v, hv0⟩]
              by_contra hne
              linarith [pz.2 ⟨v, hv0⟩ (subset_tsupport _ (Function.mem_support.2 hne))]
            · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ ↦ hv0 (ha ▸ a.2)
          rw [hw0, mul_zero]
        exact (supp_antitone ι supp hsupp hsub) (base_mem_supp_support ι supp hsupp pz.1.1)⟩
  have hH_Ω_cont : Continuous H_Ω := by
    -- Show `H_Ω` is continuous by checking on every open preimage `U ⊆ Space F`, using that
    -- `Quot.mk × id : Cells F × P → Space F × P` is a quotient map (`continuous_lift_prod_left`).
    rw [continuous_def]
    intro O hO
    -- `Subtype.val '' (H_Ω ⁻¹' O)` is open in `Space F × P` iff its preimage in `Cells F × P` is open!
    let S_open : Set (RelativeRealization.Space F × P) := Subtype.val '' (H_Ω ⁻¹' O)
    suffices hS_open : IsOpen S_open by
      have : H_Ω ⁻¹' O = Subtype.val ⁻¹' S_open := by
        ext ⟨pz, h⟩; simp [S_open]
      rw [this]
      exact hS_open.preimage continuous_subtype_val
    suffices hpre : IsOpen ((Prod.map (Quot.mk (RelativeRealization.Relation F)) (id : P → P)) ⁻¹' S_open) by
      have hcont : Continuous (fun pq : RelativeRealization.Space F × P ↦ ULift.up.{u} (pq ∈ S_open)) :=
        isQuotientMap_quot_mk.continuous_lift_prod_left
          (continuous_uliftUp.comp (continuous_Prop.2 hpre))
      have : S_open = (fun pq : RelativeRealization.Space F × P ↦ ULift.up.{u} (pq ∈ S_open)) ⁻¹'
          (ULift.down ⁻¹' {True}) := by ext pq; simp
      rw [this]
      exact (isOpen_singleton_true.preimage continuous_uliftDown).preimage hcont
    let e : RelativeRealization.Cells F × P ≃ₜ
        Σ i : RelativeRealization.Index F,
          (i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1))) × P := Homeomorph.sigmaProdDistrib
    rw [← e.symm.isOpen_preimage, isOpen_sigma_iff]
    rintro ⟨U, m, a⟩
    -- On cell `(U, m, a)`, the open set `Ω_cell` of `((u, t), z)` with `(ι(u, t), z) ∈ Ω` satisfies
    -- that `w(z)` is supported inside `S_a := image (cellVertices a) univ`!
    let S_a := Finset.image (cellVertices ι a) Finset.univ
    have hS_a_ne : S_a.Nonempty := ⟨cellVertices ι a 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    have hU_le : U ≤ supp S_a := le_supp_image_vertices ι supp hsupp a
    let Ω_cell : Set ((U.1 × StdSimplex ℝ (Fin (m.len + 1))) × P) :=
      (fun p ↦ (RelativeRealization.ι F U m a p.1, p.2)) ⁻¹' Ω
    have hΩ_cell_open : IsOpen Ω_cell :=
      hΩ_open.preimage ((RelativeRealization.ι F U m a).continuous.prodMap continuous_id)
    -- On `Ω_cell`, `H_Ω` factors continuously through `cellChart S_a hS_a_ne`!
    have hwCell_mem (p : Ω_cell) :
        convexCombPair (1 - (s p.1.2 : ℝ)) (s p.1.2 : ℝ)
          (sub_nonneg.2 (s p.1.2).2.2) (s p.1.2).2.1 (sub_add_cancel _ _)
          (p.1.1.2.map (cellVertices ι a)) ((w p.1.2).map Subtype.val) ∈
          Set.range (StdSimplex.map (Subtype.val : S_a → V)) :=
      (StdSimplex.mem_range_map_iff (Subtype.val : S_a → V) _).2 (fun v hv ↦ by
        simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        have h1 : (p.1.1.2.map (cellVertices ι a)).weights v = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦
            hv ⟨⟨v, Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩⟩, rfl⟩
        have h2 : ((w p.1.2).map Subtype.val).weights v = 0 := by
          by_cases hv0 : v ∈ V₀
          · rw [StdSimplex.weights_map,
              Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨v, hv0⟩]
            by_contra hne
            have hgt := p.2 ⟨v, hv0⟩ (subset_tsupport _ (Function.mem_support.2 hne))
            rw [cellWeights_ι] at hgt
            linarith
          · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a', ha'⟩ ↦ hv0 (ha' ▸ a'.2)
        rw [h1, h2, mul_zero, mul_zero, add_zero])
    let wCell (p : Ω_cell) : StdSimplex ℝ S_a := (hwCell_mem p).choose
    have hwCell_spec (p : Ω_cell) : (wCell p).map Subtype.val =
        convexCombPair (1 - (s p.1.2 : ℝ)) (s p.1.2 : ℝ)
          (sub_nonneg.2 (s p.1.2).2.2) (s p.1.2).2.1 (sub_add_cancel _ _)
          (p.1.1.2.map (cellVertices ι a)) ((w p.1.2).map Subtype.val) :=
      (hwCell_mem p).choose_spec
    have hwCell_cont : Continuous wCell := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ S_a).continuous_iff]
      refine continuous_pi fun v ↦ ?_
      have heq (p : Ω_cell) : (wCell p).weights v =
          (1 - (s p.1.2 : ℝ)) * (p.1.1.2.map (cellVertices ι a)).weights v.1 +
            (s p.1.2 : ℝ) * (if hv0 : v.1 ∈ V₀ then (w p.1.2).weights ⟨v.1, hv0⟩ else 0) := by
        have h1 := congrArg (fun q : StdSimplex ℝ V ↦ q.weights v.1) (hwCell_spec p)
        rw [StdSimplex.weights_map,
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ v] at h1
        rw [h1]
        simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        congr 2
        split_ifs with hv0
        · exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨v.1, hv0⟩
        · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a', ha'⟩ ↦ hv0 (ha' ▸ a'.2)
      have hs_cont : Continuous (fun p : Ω_cell ↦ (s p.1.2 : ℝ)) :=
        continuous_subtype_val.comp (s.continuous.comp (continuous_snd.comp continuous_subtype_val))
      have ha_cont : Continuous (fun p : Ω_cell ↦ (p.1.1.2.map (cellVertices ι a)).weights v.1) :=
        (StdSimplex.continuous_weights_apply ℝ v.1).comp
          ((StdSimplex.continuous_map ℝ (cellVertices ι a)).comp
            (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))
      have hw_cont : Continuous (fun p : Ω_cell ↦
          if hv0 : v.1 ∈ V₀ then (w p.1.2).weights ⟨v.1, hv0⟩ else 0) := by
        by_cases hv0 : v.1 ∈ V₀
        · simp only [hv0, ↓reduceDIte]
          exact (StdSimplex.continuous_weights_apply ℝ (⟨v.1, hv0⟩ : V₀)).comp
            (w.continuous.comp ((continuous_snd (X := U.1 × StdSimplex ℝ (Fin (m.len + 1)))
              (Y := P)).comp continuous_subtype_val))
        · simp only [hv0, ↓reduceDIte]
          exact continuous_const
      exact (((continuous_const.sub hs_cont).mul ha_cont).add (hs_cont.mul hw_cont)).congr
        fun p ↦ (heq p).symm
    let mapCell : C(Ω_cell, RelativeRealization.Space F) :=
      (cellChart ι supp hsupp S_a hS_a_ne).comp
        ⟨fun p : Ω_cell ↦ ((⟨p.1.1.1.1, hU_le p.1.1.1.2⟩ : (supp S_a).1), wCell p),
         ((continuous_subtype_val.comp (continuous_fst.comp
           (continuous_fst.comp continuous_subtype_val))).subtype_mk _).prodMk hwCell_cont⟩
    have hmapCell_eq (p : Ω_cell) :
        mapCell p = H_Ω ⟨(RelativeRealization.ι F U m a p.1.1, p.1.2), p.2⟩ := by
      apply cellSpace_ext ι supp hsupp
      · change RelativeRealization.base F (cellChart ι supp hsupp S_a hS_a_ne
            (⟨p.1.1.1.1, hU_le p.1.1.1.2⟩, wCell p)) =
          RelativeRealization.base F ((cellBarycentricEquiv ι supp hsupp).symm _)
        rw [base_cellChart, base_cellBarycentricEquiv_symm]
        exact (RelativeRealization.base_ι F U m a p.1.1).symm
      · change cellWeights ι (cellChart ι supp hsupp S_a hS_a_ne
            (⟨p.1.1.1.1, hU_le p.1.1.1.2⟩, wCell p)) =
          cellWeights ι ((cellBarycentricEquiv ι supp hsupp).symm _)
        rw [cellWeights_cellChart, hwCell_spec, cellWeights_cellBarycentricEquiv_symm]
        exact congrArg (fun q ↦ convexCombPair _ _ _ _ _ q _) (cellWeights_ι ι U m a p.1.1).symm
    have hset : (Sigma.mk (⟨U, m, a⟩ : RelativeRealization.Index F)) ⁻¹'
        (e.symm ⁻¹' ((Prod.map (Quot.mk _) id) ⁻¹' S_open)) =
        (Subtype.val : Ω_cell → _) '' (mapCell ⁻¹' O) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_image, S_open]
      constructor
      · rintro ⟨⟨⟨y, z⟩, hyz⟩, hO', heq⟩
        have hpΩ : p ∈ Ω_cell := by
          change (RelativeRealization.ι F U m a p.1, p.2) ∈ Ω
          have : (RelativeRealization.ι F U m a p.1, p.2) = (y, z) := heq.symm
          rwa [this]
        refine ⟨⟨p, hpΩ⟩, ?_, rfl⟩
        rw [hmapCell_eq]
        have : (⟨(RelativeRealization.ι F U m a p.1, p.2), hpΩ⟩ : Ω) = ⟨(y, z), hyz⟩ :=
          Subtype.ext heq.symm
        rwa [this]
      · rintro ⟨⟨q, hq⟩, hO', rfl⟩
        exact ⟨⟨(RelativeRealization.ι F U m a q.1, q.2), hq⟩,
          by rwa [← hmapCell_eq ⟨q, hq⟩], rfl⟩
    rw [hset]
    exact hΩ_cell_open.isOpenEmbedding_subtypeVal.isOpenMap _ (hO.preimage mapCell.continuous)
  exact hH_Ω_cont.comp ((g.continuous.prodMk qP.continuous).subtype_mk hdom)

omit [T2Space X] [ParacompactSpace X] in
/-- Continuity of straight-line homotopy inside a single fiber `|F(U)|` (used for `H_bd`). -/
private theorem continuous_fiber_straightLine
    {B : Set (Opens X)} {V : Type u} [LinearOrder V]
    {F : Bᵒᵖ ⥤ SSet.{u}} (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V))
    [∀ U, Mono (ι.app U)]
    (supp : Finset V → B)
    (hsupp : ∀ (V₀ : Finset V) (U : B),
      U ≤ supp V₀ ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U)))
    {U V' : B} (hVU : V' ≤ U)
    {P : Type v} [TopologicalSpace P] [CompactSpace P]
    (a : C(P, |F.obj (op U)|)) (w : P → StdSimplex ℝ V) (s : C(P, I))
    (hw_cont : ∀ v : V, Continuous (fun p ↦ (w p).weights v))
    (hw_sub : ∀ (p : P) (v : V), (w p).weights v ≠ 0 → 0 < (fiberSimplex ι U (a p)).weights v) :
    ∃ h : C(P, |F.obj (op V')|), ∀ p : P,
      fiberSimplex ι V' (h p) =
        convexCombPair (1 - (s p : ℝ)) (s p : ℝ)
          (sub_nonneg.2 (s p).2.2) (s p).2.1 (sub_add_cancel _ _)
          (fiberSimplex ι U (a p)) (w p) := by
  -- Use the finite closed cover of `P` by the finitely many supports of `a(P)`!
  have hfin := finite_support_image_of_compact ι U a
  let FinS : Finset (Finset V) := hfin.toFinset
  have hS_ne : ∀ S ∈ FinS, S.Nonempty := fun S hS ↦ by
    obtain ⟨p, hp⟩ := hfin.mem_toFinset.1 hS
    exact hp ▸ (fiberSimplex ι U (a p)).support_weights_nonempty
  have hV'_le : ∀ S ∈ FinS, V' ≤ supp S := fun S hS ↦ by
    obtain ⟨p, hp⟩ := hfin.mem_toFinset.1 hS
    dsimp only at hp
    obtain ⟨d, x, t, hax⟩ := exists_realizationPoint (a p)
    rw [← hax, fiberSimplex_realizationPoint] at hp
    have hsub : S ⊆ Finset.image (cellVertices ι x) Finset.univ := by
      rw [← hp]; intro v hv; by_contra hnot
      exact Finsupp.mem_support_iff.1 hv (Finsupp.mapDomain_of_notMem_range _ _
        fun ⟨i, hi⟩ ↦ hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩))
    exact hVU.trans ((le_supp_image_vertices ι supp hsupp x).trans (supp_antitone ι supp hsupp hsub))
  -- For each `S ∈ FinS`, `V' ≤ supp S` gives a continuous simplex map `StdSimplex ℝ S ⟶ |F(V')|`.
  let fiberChart (S : Finset V) (hS : S.Nonempty) (hle : V' ≤ supp S) :
      C(StdSimplex ℝ S, |F.obj (op V')|) :=
    let e := S.orderIsoOfFin (Nat.sub_add_cancel (Finset.card_pos.2 hS)).symm
    let σS : (F.obj (op V')) _⦋S.card - 1⦌ :=
      (F.map (homOfLE hle).op).app (op ⦋S.card - 1⦌) (suppSimplex ι supp hsupp S hS)
    ⟨fun t ↦ realizationPoint σS (t.map e.symm),
     (continuous_realizationPoint σS).comp (StdSimplex.continuous_map ℝ e.symm)⟩
  have hfc_simp (S : Finset V) (hS : S.Nonempty) (hle : V' ≤ supp S) (t : StdSimplex ℝ S) :
      fiberSimplex ι V' (fiberChart S hS hle t) = t.map Subtype.val := by
    dsimp only [fiberChart, ContinuousMap.coe_mk]
    rw [fiberSimplex_realizationPoint, StdSimplex.map_map]
    congr 1; funext i
    rw [cellVertices_restrict, cellVertices_suppSimplex]
    exact congrArg Subtype.val ((S.orderIsoOfFin _).apply_symm_apply i)
  -- Target weights at each `p : P`.
  let targetW (p : P) : StdSimplex ℝ V :=
    convexCombPair (1 - (s p : ℝ)) (s p : ℝ)
      (sub_nonneg.2 (s p).2.2) (s p).2.1 (sub_add_cancel _ _)
      (fiberSimplex ι U (a p)) (w p)
  have htarget_supp (p : P) : (targetW p).weights.support ⊆ (fiberSimplex ι U (a p)).weights.support := by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv ⊢
    intro h0; apply hv
    simp only [targetW, StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, h0, mul_zero, zero_add]
    have : (w p).weights v = 0 := by
      by_contra hne; linarith [hw_sub p v hne]
    rw [this, mul_zero]
  have hhFun_mem (p : P) :
      targetW p ∈ Set.range (StdSimplex.map (Subtype.val : (fiberSimplex ι U (a p)).weights.support → V)) :=
    (StdSimplex.mem_range_map_iff (Subtype.val : _ → V) (targetW p)).2
      (fun v hv ↦ Finsupp.notMem_support_iff.1 fun hmem ↦
        hv ⟨⟨v, htarget_supp p hmem⟩, rfl⟩)
  let hFun (p : P) : |F.obj (op V')| :=
    let S := (fiberSimplex ι U (a p)).weights.support
    have hS : S ∈ FinS := hfin.mem_toFinset.2 ⟨p, rfl⟩
    fiberChart S (hS_ne S hS) (hV'_le S hS) (hhFun_mem p).choose
  have hhFun_simp (p : P) : fiberSimplex ι V' (hFun p) = targetW p := by
    dsimp only [hFun]
    rw [hfc_simp]
    exact (hhFun_mem p).choose_spec
  -- Check continuity on the finite closed cover `C S := {p | ∀ v ∉ S, fiberWeights U (a p) v = 0}`.
  let C (S : Finset V) : Set P := Set.ofPred fun p ↦ ∀ v ∉ S, fiberWeights ι U (a p) v = 0
  have hC_closed (S : Finset V) : IsClosed (C S) := by
    have : C S = ⋂ v ∈ (S : Set V)ᶜ, (fun p : P ↦ fiberWeights ι U (a p) v) ⁻¹' {0} := by
      ext p; simp [C]
    rw [this]
    exact isClosed_biInter fun v _ ↦ isClosed_singleton.preimage
      (((continuous_apply v).comp (fiberWeights ι U).continuous).comp a.continuous)
  have hC_cov : (⋃ S ∈ FinS, C S) = Set.univ := by
    refine Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion₂.2
      ⟨(fiberSimplex ι U (a p)).weights.support, hfin.mem_toFinset.2 ⟨p, rfl⟩,
        fun v hv ↦ by rw [← fiberSimplex_weight]; exact Finsupp.notMem_support_iff.1 hv⟩
  have hhFun_cont : Continuous hFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    have hdecomp : hFun ⁻¹' Z = ⋃ S : {S // S ∈ FinS}, (hFun ⁻¹' Z ∩ C S.1) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hp
        obtain ⟨S, hS, hpC⟩ := Set.mem_iUnion₂.1 (hC_cov ▸ Set.mem_univ p)
        exact ⟨⟨S, hS⟩, hp, hpC⟩
      · rintro ⟨_, hp, _⟩; exact hp
    rw [hdecomp]
    refine isClosed_iUnion_of_finite fun ⟨S, hS⟩ ↦ ?_
    have htMap_mem (p : C S) :
        targetW p.1 ∈ Set.range (StdSimplex.map (Subtype.val : S → V)) :=
      (StdSimplex.mem_range_map_iff (Subtype.val : S → V) (targetW p.1)).2
        (fun v hv ↦ Finsupp.notMem_support_iff.1 fun hmem ↦ by
          have hmem2 := htarget_supp p.1 hmem
          rw [Finsupp.mem_support_iff, fiberSimplex_weight] at hmem2
          exact hmem2 (p.2 v fun hmemS ↦ hv ⟨⟨v, hmemS⟩, rfl⟩))
    let tMap (p : C S) : StdSimplex ℝ S := (htMap_mem p).choose
    have htMap_spec (p : C S) : (tMap p).map Subtype.val = targetW p.1 :=
      (htMap_mem p).choose_spec
    have htMap_cont : Continuous tMap := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ S).continuous_iff]
      refine continuous_pi fun v ↦ ?_
      have heq (p : C S) : (tMap p).weights v =
          (1 - (s p.1 : ℝ)) * fiberWeights ι U (a p.1) v.1 + (s p.1 : ℝ) * (w p.1).weights v.1 := by
        have h1 := congrArg (fun q : StdSimplex ℝ V ↦ q.weights v.1) (htMap_spec p)
        rw [StdSimplex.weights_map,
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ v] at h1
        rw [h1, ← fiberSimplex_weight]
        simp [targetW, smul_eq_mul]
      have hs_cont : Continuous (fun p : C S ↦ (s p.1 : ℝ)) :=
        continuous_subtype_val.comp (s.continuous.comp continuous_subtype_val)
      have ha_cont : Continuous (fun p : C S ↦ fiberWeights ι U (a p.1) v.1) :=
        ((continuous_apply v.1).comp (fiberWeights ι U).continuous).comp
          (a.continuous.comp continuous_subtype_val)
      exact (((continuous_const.sub hs_cont).mul ha_cont).add
        (hs_cont.mul ((hw_cont v.1).comp continuous_subtype_val))).congr fun p ↦ (heq p).symm
    let chartCS : C(C S, |F.obj (op V')|) :=
      (fiberChart S (hS_ne S hS) (hV'_le S hS)).comp ⟨tMap, htMap_cont⟩
    have hagree (p : C S) : chartCS p = hFun p.1 :=
      fiberSimplex_injective ι V' ((hfc_simp _ _ _ _).trans ((htMap_spec p).trans (hhFun_simp p.1).symm))
    have hpre : (Subtype.val : C S → P) '' (chartCS ⁻¹' Z) = hFun ⁻¹' Z ∩ C S := by
      ext p; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      exact ⟨by rintro ⟨⟨q, hq⟩, hZ', rfl⟩; exact ⟨by rwa [← hagree ⟨q, hq⟩], hq⟩,
        by rintro ⟨hZ', hp⟩; exact ⟨⟨p, hp⟩, by rwa [hagree ⟨p, hp⟩], rfl⟩⟩
    rw [← hpre]
    exact (hC_closed S).isClosedEmbedding_subtypeVal.isClosedMap _ (hZ.preimage chartCS.continuous)
  exact ⟨⟨hFun, hhFun_cont⟩, hhFun_simp⟩

omit [T2Space X] [ParacompactSpace X] in
open Classical in
/-- Helper: given a continuous weight map `w : P → StdSimplex ℝ V₀` on a compact space `P`, if for
every `λ ∈ P` the `tsupport`-active vertices `T(λ)` satisfy `V' ≤ supp (T(λ))`, then `w` lifts to a
continuous map `P ⟶ |F(V')|`. -/
private theorem continuous_fiber_of_tsupport
    {B : Set (Opens X)} {V : Type u} [LinearOrder V]
    {F : Bᵒᵖ ⥤ SSet.{u}} (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V))
    [∀ U, Mono (ι.app U)]
    (supp : Finset V → B)
    (hsupp : ∀ (V₀ : Finset V) (U : B),
      U ≤ supp V₀ ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U)))
    (V' : B) {P : Type v} [TopologicalSpace P]
    (V₀ : Finset V) (w : C(P, StdSimplex ℝ V₀))
    (hV'_tsupp : ∀ p : P,
      V' ≤ supp (V₀.filter fun v ↦ ∃ hv : v ∈ V₀, p ∈ tsupport (fun q ↦ (w q).weights ⟨v, hv⟩))) :
    ∃ h : C(P, |F.obj (op V')|), ∀ p : P,
      fiberSimplex ι V' (h p) = (w p).map Subtype.val := by
  let T (p : P) : Finset V :=
    V₀.filter fun v ↦ ∃ hv : v ∈ V₀, p ∈ tsupport (fun q ↦ (w q).weights ⟨v, hv⟩)
  have hT_ne (p : P) : (T p).Nonempty := by
    obtain ⟨v, hv⟩ := (w p).support_weights_nonempty
    exact ⟨v.1, Finset.mem_filter.2 ⟨v.2, v.2, subset_tsupport _ (Finsupp.mem_support_iff.1 hv)⟩⟩
  let fiberChart (S : Finset V) (hS : S.Nonempty) (hle : V' ≤ supp S) :
      C(StdSimplex ℝ S, |F.obj (op V')|) :=
    let e := S.orderIsoOfFin (Nat.sub_add_cancel (Finset.card_pos.2 hS)).symm
    let σS : (F.obj (op V')) _⦋S.card - 1⦌ :=
      (F.map (homOfLE hle).op).app (op ⦋S.card - 1⦌) (suppSimplex ι supp hsupp S hS)
    ⟨fun t ↦ realizationPoint σS (t.map e.symm),
     (continuous_realizationPoint σS).comp (StdSimplex.continuous_map ℝ e.symm)⟩
  have hfc_simp (S : Finset V) (hS : S.Nonempty) (hle : V' ≤ supp S) (t : StdSimplex ℝ S) :
      fiberSimplex ι V' (fiberChart S hS hle t) = t.map Subtype.val := by
    dsimp only [fiberChart, ContinuousMap.coe_mk]
    rw [fiberSimplex_realizationPoint, StdSimplex.map_map]
    congr 1; funext i
    rw [cellVertices_restrict, cellVertices_suppSimplex]
    exact congrArg Subtype.val ((S.orderIsoOfFin _).apply_symm_apply i)
  have hhFun_mem (p : P) :
      (w p).map Subtype.val ∈ Set.range (StdSimplex.map (Subtype.val : T p → V)) :=
    (StdSimplex.mem_range_map_iff (Subtype.val : T p → V) ((w p).map Subtype.val)).2
      (fun v hv ↦ by
        by_cases hv0 : v ∈ V₀
        · rw [StdSimplex.weights_map,
            Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨v, hv0⟩]
          by_contra hne
          exact hv ⟨⟨v, Finset.mem_filter.2 ⟨hv0, hv0, subset_tsupport _ hne⟩⟩, rfl⟩
        · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ ↦ hv0 (ha ▸ a.2))
  let hFun (p : P) : |F.obj (op V')| :=
    fiberChart (T p) (hT_ne p) (hV'_tsupp p) (hhFun_mem p).choose
  have hhFun_simp (p : P) : fiberSimplex ι V' (hFun p) = (w p).map Subtype.val := by
    dsimp only [hFun]
    rw [hfc_simp]
    exact (hhFun_mem p).choose_spec
  have hhFun_cont : Continuous hFun := by
    rw [continuous_iff_continuousAt]
    intro p₀
    -- Open neighborhood `N` of `p₀` where every `v ∈ V₀ \ T p₀` has `w_v(q) = 0`.
    let N : Set P := ⋂ v : {v : V₀ // v.1 ∉ T p₀}, (tsupport (fun q ↦ (w q).weights v.1))ᶜ
    have hN_open : IsOpen N :=
      isOpen_iInter_of_finite fun v ↦ (isClosed_tsupport _).isOpen_compl
    have hp₀N : p₀ ∈ N := by
      simp only [N, Set.mem_iInter, Set.mem_compl_iff]
      intro ⟨v, hv⟩ hts
      exact hv (Finset.mem_filter.2 ⟨v.2, v.2, hts⟩)
    have htMap_mem (p : N) :
        (w p.1).map Subtype.val ∈ Set.range (StdSimplex.map (Subtype.val : T p₀ → V)) :=
      (StdSimplex.mem_range_map_iff (Subtype.val : T p₀ → V) ((w p.1).map Subtype.val)).2
        (fun v hv ↦ by
          by_cases hv0 : v ∈ V₀
          · rw [StdSimplex.weights_map,
              Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨v, hv0⟩]
            have hnotT : v ∉ T p₀ := fun hmem ↦ hv ⟨⟨v, hmem⟩, rfl⟩
            have hnotTs : p.1 ∉ tsupport (fun q : P ↦ (w q).weights ⟨v, hv0⟩) :=
              Set.mem_iInter.1 p.2 ⟨⟨v, hv0⟩, hnotT⟩
            exact image_eq_zero_of_notMem_tsupport (f := fun q : P ↦ (w q).weights ⟨v, hv0⟩) hnotTs
          · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ ↦ hv0 (ha ▸ a.2))
    let tMap (p : N) : StdSimplex ℝ (T p₀) := (htMap_mem p).choose
    have htMap_spec (p : N) : (tMap p).map Subtype.val = (w p.1).map Subtype.val :=
      (htMap_mem p).choose_spec
    have htMap_cont : Continuous tMap := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (T p₀)).continuous_iff]
      refine continuous_pi fun v ↦ ?_
      have hv0 : v.1 ∈ V₀ := (Finset.mem_filter.1 v.2).1
      have heq (p : N) : (tMap p).weights v = (w p.1).weights ⟨v.1, hv0⟩ := by
        have h1 := congrArg (fun q : StdSimplex ℝ V ↦ q.weights v.1) (htMap_spec p)
        rw [StdSimplex.weights_map,
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ v,
          StdSimplex.weights_map,
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨v.1, hv0⟩] at h1
        exact h1
      change Continuous fun p : N ↦ (tMap p).weights v
      exact ((StdSimplex.continuous_weights_apply ℝ (⟨v.1, hv0⟩ : V₀)).comp
        (w.continuous.comp continuous_subtype_val)).congr fun p ↦ (heq p).symm
    have hcontOn : Continuous (N.domRestrict hFun) := by
      refine ((fiberChart (T p₀) (hT_ne p₀) (hV'_tsupp p₀)).continuous.comp htMap_cont).congr fun p ↦ ?_
      exact fiberSimplex_injective ι V' ((hfc_simp _ _ _ _).trans ((htMap_spec p).trans (hhFun_simp p.1).symm))
    exact ((continuousOn_iff_continuous_domRestrict.2 hcontOn) p₀ hp₀N).continuousAt (hN_open.mem_nhds hp₀N)
  exact ⟨⟨hFun, hhFun_cont⟩, hhFun_simp⟩

/-- Postcomposition on `simplicialPresheafMappingSpace P -`. -/
private def simplicialPresheafMappingPostcomp {B : Type u} [Preorder B]
    (P : Bᵒᵖ ⥤ SSet.{u}) {F G : Bᵒᵖ ⥤ SSet.{u}} (τ : F ⟶ G) :
    simplicialPresheafMappingSpace P F ⟶ simplicialPresheafMappingSpace P G where
  app n := TypeCat.ofHom fun α ↦ α ≫ τ
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro α
    apply NatTrans.ext; funext V; exact Category.assoc _ _ _

private theorem simplicialPresheafMappingPostcomp_comp {B : Type u} [Preorder B]
    (P : Bᵒᵖ ⥤ SSet.{u}) {F G H : Bᵒᵖ ⥤ SSet.{u}} (τ : F ⟶ G) (ρ : G ⟶ H) :
    simplicialPresheafMappingPostcomp P (τ ≫ ρ) =
      simplicialPresheafMappingPostcomp P τ ≫ simplicialPresheafMappingPostcomp P ρ := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
  exact (Category.assoc α τ ρ).symm

private theorem simplicialPresheafMappingPostcomp_id {B : Type u} [Preorder B]
    (P F : Bᵒᵖ ⥤ SSet.{u}) :
    simplicialPresheafMappingPostcomp P (𝟙 F) = 𝟙 _ := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
  exact Category.comp_id α

/-- If `P : Bᵒᵖ ⥤ SSet` is projectively cofibrant and `F` is objectwise Kan, then
`simplicialPresheafMappingSpace P F` is a Kan complex. -/
private theorem kanComplex_simplicialPresheafMappingSpace {B : Type u} [Preorder B]
    (P F : Bᵒᵖ ⥤ SSet.{u})
    (hP : letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant P)
    (hF : ∀ V, (F.obj V).KanComplex) :
    (simplicialPresheafMappingSpace P F).KanComplex := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  have : IsCofibrant P := hP
  suffices hfib : Fibration (terminal.from (simplicialPresheafMappingSpace P F)) by
    exact (modelCategoryQuillen.fibration_iff (terminal.from _)).2 ((fibration_iff (C := SSet.{u}) _).1 hfib)
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L u hu
  have hu_cof : Cofibration u := ((mem_trivialCofibrations_iff u).1 hu).1
  have hu_weq : WeakEquivalence u := ((mem_trivialCofibrations_iff u).1 hu).2
  constructor
  intro a b sq
  -- Show `cotensorPrecomp u F : F ⋙ ihom L ⟶ F ⋙ ihom K` is a projective trivial fibration!
  have htriv : trivialFibrations (Bᵒᵖ ⥤ SSet.{u}) (cotensorPrecomp u F) := by
    have hpt : ∀ V, trivialFibrations SSet.{u} ((cotensorPrecomp u F).app V) := by
      intro V
      rw [← cofibrations_rlp]
      intro X Y v hv
      have hv_cof : Cofibration v := (cofibration_iff (C := SSet.{u}) v).2 hv
      let Puv := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) u v
      have hPuv_tc : trivialCofibrations SSet.{u} Puv.ι :=
        (kanQuillen_cartesian_pushoutProduct Puv hu_cof hv_cof).2 (Or.inl hu_weq)
      have hPuv_cof : Cofibration Puv.ι := ((mem_trivialCofibrations_iff _).1 hPuv_tc).1
      have hPuv_weq : WeakEquivalence Puv.ι := ((mem_trivialCofibrations_iff _).1 hPuv_tc).2
      have hFV_fib : Fibration (terminal.from (F.obj V)) :=
        (fibration_iff (C := SSet.{u}) _).2 ((modelCategoryQuillen.fibration_iff _).1 (hF V))
      constructor
      intro f g sq'
      have hcompat : (u ▷ X) ≫ uncurry f = (K ◁ v) ≫ uncurry g := by
        dsimp only [cotensorPrecomp, Functor.whiskerLeft] at sq'
        rw [← uncurry_pre_app, ← uncurry_natural_left, sq'.w]
      let top : Puv.pt ⟶ F.obj V := Puv.isPushout.desc (uncurry f) (uncurry g) hcompat
      have sqT : CommSq top Puv.ι (terminal.from (F.obj V)) (terminal.from _) :=
        ⟨terminal.hom_ext _ _⟩
      let l : L ⊗ Y ⟶ F.obj V := sqT.lift
      refine ⟨⟨curry l, ?_, ?_⟩⟩
      · apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry]
        have h := Puv.inl_ι_assoc l
        rw [sqT.fac_left, Puv.isPushout.inl_desc] at h
        exact h.symm
      · apply uncurry_injective
        dsimp only [cotensorPrecomp, Functor.whiskerLeft]
        rw [uncurry_pre_app, uncurry_curry]
        have h := Puv.inr_ι_assoc l
        rw [sqT.fac_left, Puv.isPushout.inr_desc] at h
        exact h.symm
    refine ⟨?_, ?_⟩
    · rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
      intro V
      exact (modelCategoryQuillen.fibration_iff _).1 ((mem_trivialFibrations_iff _).1 (hpt V)).1
    · rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences]
      intro V
      exact (weakEquivalence_iff (C := SSet.{u}) _).1 ((mem_trivialFibrations_iff _).1 (hpt V)).2
  have hllp : HasLiftingProperty (initial.to P) (cotensorPrecomp u F) := by
    have hcof : cofibrations (Bᵒᵖ ⥤ SSet.{u}) (initial.to P) :=
      (cofibration_iff (C := Bᵒᵖ ⥤ SSet.{u}) (initial.to P)).1 inferInstance
    rw [← trivialFibrations_llp] at hcof
    exact hcof _ htriv
  have sqP : CommSq (initial.to _) (initial.to P) (cotensorPrecomp u F)
      (mappingCotensorEquiv P F K a) :=
    ⟨initial.hom_ext _ _⟩
  let l := (mappingCotensorEquiv P F L).symm sqP.lift
  refine ⟨⟨l, ?_, terminal.hom_ext _ _⟩⟩
  apply (mappingCotensorEquiv P F K).injective
  rw [mappingCotensorEquiv_parameter, Equiv.apply_symm_apply]
  exact sqP.fac_right

/-- Postcomposition along a projective trivial fibration yields a trivial Kan fibration on
`simplicialPresheafMappingSpace P -` for any projectively cofibrant `P`. -/
private theorem rlp_monomorphisms_mappingPostcomp {B : Type u} [Preorder B]
    (P : Bᵒᵖ ⥤ SSet.{u}) {F G : Bᵒᵖ ⥤ SSet.{u}} (τ : F ⟶ G)
    (hP : letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant P)
    (hτ : letI := projectiveKanQuillenModelCategory Bᵒᵖ; trivialFibrations (Bᵒᵖ ⥤ SSet.{u}) τ) :
    (monomorphisms SSet.{u}).rlp (simplicialPresheafMappingPostcomp P τ) := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  have : IsCofibrant P := hP
  have hτ_pt : ∀ V, trivialFibrations SSet.{u} (τ.app V) := fun V ↦ by
    refine ⟨?_, ?_⟩
    · have hf := hτ.1
      rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp] at hf
      exact (fibration_iff (C := SSet.{u}) _).1 ((modelCategoryQuillen.fibration_iff _).2 (hf V))
    · have hw := hτ.2
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw
      exact hw V
  intro K L j hj
  have : Mono j := hj
  have hj_cof : Cofibration j := (modelCategoryQuillen.cofibration_iff j).2 inferInstance
  -- Pullback-power `F ⋙ ihom L ⟶ PB := pullback (τ ▷ ihom K) (cotensorPrecomp j G)`.
  let pbFst := Functor.whiskerRight τ (ihom K)
  let pbSnd := cotensorPrecomp j G
  let PB := pullback pbFst pbSnd
  have hpb_sq : cotensorPrecomp j F ≫ pbFst = Functor.whiskerRight τ (ihom L) ≫ pbSnd := by
    apply NatTrans.ext; funext V
    exact ((MonoidalClosed.pre j).naturality (τ.app V)).symm
  let φ : F ⋙ ihom L ⟶ PB := pullback.lift (cotensorPrecomp j F) (Functor.whiskerRight τ (ihom L)) hpb_sq
  have hφ_triv : trivialFibrations (Bᵒᵖ ⥤ SSet.{u}) φ := by
    have hpt : ∀ V, trivialFibrations SSet.{u} (φ.app V) := by
      intro V
      rw [← cofibrations_rlp]
      intro X Y u hu
      have hu_cof : Cofibration u := (cofibration_iff (C := SSet.{u}) u).2 hu
      let Pju := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j u
      have hPju_cof : Cofibration Pju.ι := (kanQuillen_cartesian_pushoutProduct Pju hj_cof hu_cof).1
      have hτV_fib : Fibration (τ.app V) := ((mem_trivialFibrations_iff _).1 (hτ_pt V)).1
      have hτV_weq : WeakEquivalence (τ.app V) := ((mem_trivialFibrations_iff _).1 (hτ_pt V)).2
      have hpbV : IsPullback ((pullback.fst pbFst pbSnd).app V) ((pullback.snd pbFst pbSnd).app V)
          (pbFst.app V) (pbSnd.app V) :=
        (IsPullback.of_hasPullback pbFst pbSnd).map ((evaluation Bᵒᵖ SSet.{u}).obj V)
      constructor
      intro f g sq'
      let g₁ : Y ⟶ (ihom K).obj (F.obj V) := g ≫ (pullback.fst pbFst pbSnd).app V
      let g₂ : Y ⟶ (ihom L).obj (G.obj V) := g ≫ (pullback.snd pbFst pbSnd).app V
      have hcompat : (j ▷ X) ≫ uncurry f = (K ◁ u) ≫ uncurry g₁ := by
        rw [← uncurry_pre_app, ← uncurry_natural_left]
        congr 1
        dsimp only [g₁]
        rw [← Category.assoc, ← sq'.w, Category.assoc]
        have hfac := NatTrans.congr_app (pullback.lift_fst (cotensorPrecomp j F)
          (Functor.whiskerRight τ (ihom L)) hpb_sq) V
        exact (congrArg (f ≫ ·) hfac).symm
      let top : Pju.pt ⟶ F.obj V := Pju.isPushout.desc (uncurry f) (uncurry g₁) hcompat
      have sqT : CommSq top Pju.ι (τ.app V) (uncurry g₂) := by
        refine ⟨Pju.isPushout.hom_ext ?_ ?_⟩
        · rw [← Category.assoc Pju.inl top, Pju.isPushout.inl_desc, ← Category.assoc Pju.inl Pju.ι,
            Pju.inl_ι]
          change uncurry f ≫ τ.app V = (L ◁ u) ≫ uncurry g₂
          rw [← uncurry_natural_right, ← uncurry_natural_left]
          congr 1
          dsimp only [g₂]
          rw [← Category.assoc, ← sq'.w, Category.assoc]
          have hfac : φ.app V ≫ (pullback.snd pbFst pbSnd).app V = (ihom L).map (τ.app V) := by
            rw [← NatTrans.comp_app, pullback.lift_snd]; rfl
          exact (congrArg (f ≫ ·) hfac).symm
        · rw [← Category.assoc Pju.inr top, Pju.isPushout.inr_desc, ← Category.assoc Pju.inr Pju.ι,
            Pju.inr_ι]
          change uncurry g₁ ≫ τ.app V = (j ▷ Y) ≫ uncurry g₂
          rw [← uncurry_natural_right, ← uncurry_pre_app]
          congr 1
          dsimp only [g₁, g₂]
          rw [Category.assoc, Category.assoc]
          exact congrArg (g ≫ ·) hpbV.w
      let l : L ⊗ Y ⟶ F.obj V := sqT.lift
      refine ⟨⟨curry l, ?_, ?_⟩⟩
      · apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry]
        have h := Pju.inl_ι_assoc l
        rw [sqT.fac_left, Pju.isPushout.inl_desc] at h
        exact h.symm
      · refine hpbV.hom_ext ?_ ?_
        · rw [Category.assoc, ← NatTrans.comp_app, pullback.lift_fst]
          apply uncurry_injective
          dsimp only [cotensorPrecomp, Functor.whiskerLeft]
          rw [uncurry_pre_app, uncurry_curry]
          have h := Pju.inr_ι_assoc l
          rw [sqT.fac_left, Pju.isPushout.inr_desc] at h
          exact h.symm
        · rw [Category.assoc, ← NatTrans.comp_app, pullback.lift_snd]
          apply uncurry_injective
          dsimp only [Functor.whiskerRight]
          rw [uncurry_natural_right, uncurry_curry]
          exact sqT.fac_right
    refine ⟨?_, ?_⟩
    · rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
      intro V
      exact (modelCategoryQuillen.fibration_iff _).1 ((mem_trivialFibrations_iff _).1 (hpt V)).1
    · rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences]
      intro V
      exact (weakEquivalence_iff (C := SSet.{u}) _).1 ((mem_trivialFibrations_iff _).1 (hpt V)).2
  have hllp : HasLiftingProperty (initial.to P) φ := by
    have hcof : cofibrations (Bᵒᵖ ⥤ SSet.{u}) (initial.to P) :=
      (cofibration_iff (C := Bᵒᵖ ⥤ SSet.{u}) (initial.to P)).1 inferInstance
    rw [← trivialFibrations_llp] at hcof
    exact hcof _ hφ_triv
  have hmc_post (M : SSet.{u}) (c : M ⟶ simplicialPresheafMappingSpace P F) :
      mappingCotensorEquiv P G M (c ≫ simplicialPresheafMappingPostcomp P τ) =
        mappingCotensorEquiv P F M c ≫ Functor.whiskerRight τ (ihom M) := by
    have hmpe : simplicialPresheafMappingHomEquiv P G M (c ≫ simplicialPresheafMappingPostcomp P τ) =
        simplicialPresheafMappingHomEquiv P F M c ≫ τ := by
      apply NatTrans.ext; funext V; apply NatTrans.ext; funext n
      apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩; rfl
    change tensorCotensorEquiv P G M (simplicialPresheafMappingHomEquiv P G M (c ≫ simplicialPresheafMappingPostcomp P τ)) = _
    rw [hmpe]
    apply NatTrans.ext; funext V
    let αV : P.obj V ⊗ M ⟶ F.obj V := (simplicialPresheafMappingHomEquiv P F M c).app V
    change curry ((β_ M (P.obj V)).hom ≫ αV ≫ τ.app V) =
      curry ((β_ M (P.obj V)).hom ≫ αV) ≫ (ihom M).map (τ.app V)
    rw [← Category.assoc (β_ M (P.obj V)).hom αV (τ.app V), curry_natural_right]
  constructor
  intro a b sq
  have hcompat : mappingCotensorEquiv P F K a ≫ pbFst = mappingCotensorEquiv P G L b ≫ pbSnd := by
    rw [← hmc_post K a, sq.w, mappingCotensorEquiv_parameter]
  let target : P ⟶ PB := pullback.lift (mappingCotensorEquiv P F K a) (mappingCotensorEquiv P G L b) hcompat
  have sqP : CommSq (initial.to _) (initial.to P) φ target := ⟨initial.hom_ext _ _⟩
  let l := (mappingCotensorEquiv P F L).symm sqP.lift
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply (mappingCotensorEquiv P F K).injective
    rw [mappingCotensorEquiv_parameter, Equiv.apply_symm_apply]
    have h : sqP.lift ≫ (φ ≫ pullback.fst pbFst pbSnd) = target ≫ pullback.fst pbFst pbSnd := by
      rw [← Category.assoc, sqP.fac_right]
    rwa [pullback.lift_fst, pullback.lift_fst] at h
  · apply (mappingCotensorEquiv P G L).injective
    rw [hmc_post L l, Equiv.apply_symm_apply]
    have h : sqP.lift ≫ (φ ≫ pullback.snd pbFst pbSnd) = target ≫ pullback.snd pbFst pbSnd := by
      rw [← Category.assoc, sqP.fac_right]
    rwa [pullback.lift_snd, pullback.lift_snd] at h

/-- For a projectively cofibrant presheaf `P`, postcomposition along a pointwise weak equivalence
`τ : F ⟶ G` between objectwise Kan presheaves is a geometric weak equivalence of mapping spaces. -/
private theorem weakEquivalence_mappingPostcomp {B : Type u} [SemilatticeInf B]
    (P : Bᵒᵖ ⥤ SSet.{u}) {F G : Bᵒᵖ ⥤ SSet.{u}}
    (hP : letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant P)
    (hF : ∀ V, (F.obj V).KanComplex) (hG : ∀ V, (G.obj V).KanComplex)
    (τ : F ⟶ G) (hτ : ∀ V, simplicialGeometricWeakEquivalences (τ.app V)) :
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp P τ) := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  have : IsCofibrant P := hP
  have : IsFibrant F := (isProjectivelyFibrant_iff_kanValues F).2 hF
  have : IsFibrant G := (isProjectivelyFibrant_iff_kanValues G).2 hG
  have : WeakEquivalence τ := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    exact hτ
  have htriv : ∀ {X Y : Bᵒᵖ ⥤ SSet.{u}} (k : X ⟶ Y) [Fibration k] [WeakEquivalence k],
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp P k) := by
    intro X Y k _ _
    have h := rlp_monomorphisms_mappingPostcomp P k hP (mem_trivialFibrations k)
    rw [← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp] at h
    exact (weakEquivalence_iff (C := SSet.{u}) _).1 ((mem_trivialFibrations_iff _).1 h).2
  obtain ⟨d⟩ := (inferInstance : Nonempty (FibrantBrownFactorization τ))
  have hr := htriv d.r
  have hp := htriv d.p
  have hi : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp P d.i) :=
    simplicialGeometricWeakEquivalences.of_postcomp _ _ hr (by
      rw [← simplicialPresheafMappingPostcomp_comp, d.i_r, simplicialPresheafMappingPostcomp_id]
      exact simplicialGeometricWeakEquivalences.id_mem _)
  rw [← d.fac, simplicialPresheafMappingPostcomp_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hi hp

/-- Presheaf-level invariance of `IsSimplicialPresheafSheaf` under pointwise weak equivalences of
Kan-complex presheaves on a semilattice `B`. -/
private theorem isSimplicialPresheafSheaf_of_weakEquiv {B : Type u} [SemilatticeInf B]
    {covers : B → Set B → Prop} {F G : Bᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ U, (F.obj U).KanComplex) (hG : ∀ U, (G.obj U).KanComplex)
    (τ : F ⟶ G) (hτ : ∀ U, simplicialGeometricWeakEquivalences (τ.app U)) :
    IsSimplicialPresheafSheaf covers F ↔ IsSimplicialPresheafSheaf covers G := by
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  refine forall₅_congr fun U S hS hU _ ↦ forall₄_congr fun R r hR hr ↦ ?_
  have hsq : simplicialPresheafMappingPrecomp F (r ≫ sieveInclusion hS hU) ≫
      simplicialPresheafMappingPostcomp R τ =
      simplicialPresheafMappingPostcomp (representableSimplicialPresheaf U) τ ≫
      simplicialPresheafMappingPrecomp G (r ≫ sieveInclusion hS hU) := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
    apply NatTrans.ext; funext V; exact Category.assoc _ _ _
  have h1 := weakEquivalence_mappingPostcomp R hR hF hG τ hτ
  have h2 := weakEquivalence_mappingPostcomp (representableSimplicialPresheaf U)
    (isProjectivelyCofibrant_representableSimplicialPresheaf U) hF hG τ hτ
  constructor
  · intro h
    have hcomp := simplicialGeometricWeakEquivalences.comp_mem _ _ h h1
    rw [hsq] at hcomp
    exact simplicialGeometricWeakEquivalences.of_precomp _ _ h2 hcomp
  · intro h
    have hcomp := simplicialGeometricWeakEquivalences.comp_mem _ _ h2 h
    rw [← hsq] at hcomp
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ h1 hcomp

set_option maxHeartbeats 1600000 in
/-- **HTT Lemma 7.1.4.2** for a cellular ordered-simplex sheaf `F` on `B = paracompactOpens X`:
for every `U ∈ B`, the map `Sing |F(U)| ⟶ Sing_X(U, |F|_X)` is a geometric weak equivalence. -/
theorem isWeakEquivalence_singularToRelativeSingular
    {V : Type u} [LinearOrder V]
    {F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (ι : F ⟶ (Functor.const (paracompactOpens X)ᵒᵖ).obj (orderedSimplex V))
    [∀ U, Mono (ι.app U)]
    (supp : Finset V → paracompactOpens X)
    (hsupp : ∀ (V₀ : Finset V) (U : paracompactOpens X),
      U ≤ supp V₀ ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U)))
    (hSheaf : letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
      IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X))
        (F ⋙ SSet.toTop ⋙ TopCat.toSSet))
    (U : paracompactOpens X) :
    simplicialGeometricWeakEquivalences
      ((singularToRelativeSingular ι supp hsupp).app (op U)) := by
  classical
  let B := paracompactOpens X
  let : SemilatticeInf B := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  let p : Over X := RelativeRealization.obj F
  let SF : Bᵒᵖ ⥤ SSet.{u} := F ⋙ SSet.toTop ⋙ TopCat.toSSet
  let SingX : Bᵒᵖ ⥤ SSet.{u} := relativeSingularBasisPresheaf B p
  let η : SF ⟶ SingX := singularToRelativeSingular ι supp hsupp
  have hSF_kan : ∀ W : Bᵒᵖ, (SF.obj W).KanComplex := fun _ ↦ singularSet_kanComplex _
  have hSingX_kan : ∀ W : Bᵒᵖ, (SingX.obj W).KanComplex := fun W ↦
    relativeSingularSet_kanComplex p W.unop.1
  refine simplicialGeometricWeakEquivalences_of_forall_boundary_homotopy_lift (η.app (op U))
    fun n a g hcomm ↦ ?_
  -- Step 1: Extract `gTop : U × |Δ^n| ⟶ Space F` and build a cover `s : U → B` with partitions of unity.
  let gSimp : RelativeSingularSimplex p U.1 ⦋n⦌ := SSet.yonedaEquiv g
  let gTop : C(U.1 × StdSimplex ℝ (Fin (n + 1)), RelativeRealization.Space F) := gSimp.val
  have hcover_x : ∀ x : U.1, ∃ (Vx : Finset V) (Nx : B),
      x.1 ∈ Nx.1 ∧ Nx ≤ U ∧
      ∃ (Wx : Vx → Set (StdSimplex ℝ (Fin (n + 1)))),
        (∀ v, IsOpen (Wx v)) ∧ (⋃ v : Vx, Wx v = Set.univ) ∧
        ∀ (v : Vx) (y : U.1) (t : StdSimplex ℝ (Fin (n + 1))),
          y.1 ∈ Nx.1 → t ∈ Wx v → 0 < (cellWeights ι (gTop (y, t))).weights v.1 := by
    intro x
    -- For each `t ∈ |Δ^n|`, pick `v_t` with `cellWeight_{v_t}(gTop(x, t)) > 0` and a product open
    -- neighborhood `N_t × W_t` on which it stays positive.
    have hex_t : ∀ t : StdSimplex ℝ (Fin (n + 1)), ∃ (v : V) (Nt : Opens X)
        (Wt : Set (StdSimplex ℝ (Fin (n + 1)))),
        x.1 ∈ Nt ∧ Nt ≤ U.1 ∧ IsOpen Wt ∧ t ∈ Wt ∧
        ∀ (y : U.1) (t' : StdSimplex ℝ (Fin (n + 1))),
          y.1 ∈ Nt → t' ∈ Wt → 0 < (cellWeights ι (gTop (y, t'))).weights v := by
      intro t
      obtain ⟨v, hv⟩ := (cellWeights ι (gTop (x, t))).support_weights_nonempty
      have hpos : 0 < (cellWeights ι (gTop (x, t))).weights v :=
        lt_of_le_of_ne ((cellWeights ι (gTop (x, t))).nonneg v) (Finsupp.mem_support_iff.1 hv).symm
      let O : Set (U.1 × StdSimplex ℝ (Fin (n + 1))) :=
        (fun z ↦ (cellWeights ι (gTop z)).weights v) ⁻¹' Set.Ioi 0
      have hO : IsOpen O := isOpen_Ioi.preimage ((continuous_cellWeight ι v).comp gTop.continuous)
      obtain ⟨O1, O2, hO1, hO2, hxO1, htO2, hsub⟩ := isOpen_prod_iff.1 hO x t hpos
      obtain ⟨N0, hN0, hN0eq⟩ := isOpen_induced_iff.1 hO1
      let Nt : Opens X := ⟨N0 ∩ U.1, hN0.inter U.1.isOpen⟩
      refine ⟨v, Nt, O2, ⟨?_, x.2⟩, fun _ h ↦ h.2, hO2, htO2, fun y t' hy ht' ↦ hsub ⟨?_, ht'⟩⟩
      · have : x ∈ Subtype.val ⁻¹' N0 := hN0eq.symm ▸ hxO1; exact this
      · rw [← hN0eq]; exact hy.1
    choose v_t N_t W_t hxNt hNtU hWt_open htWt hpos_t using hex_t
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover W_t hWt_open
      (fun t _ ↦ Set.mem_iUnion.2 ⟨t, htWt t⟩)
    -- Shrink `⋂_{t ∈ T} N_t` to a basis open `Nx ∈ B = paracompactOpens X` containing `x`.
    have hInter_open : IsOpen ((U.1 : Set X) ∩ ⋂ t ∈ T, (N_t t : Set X)) :=
      U.1.isOpen.inter (isOpen_biInter_finset fun t _ ↦ (N_t t).isOpen)
    have hxInter : x.1 ∈ (U.1 : Set X) ∩ ⋂ t ∈ T, (N_t t : Set X) :=
      ⟨x.2, Set.mem_iInter₂.2 fun t _ ↦ hxNt t⟩
    obtain ⟨Nx_set, hNxB, hxNx, hNxSub⟩ :=
      (isTopologicalBasis_paracompactOpenBasis (X := X)).exists_subset_of_mem_open hxInter hInter_open
    let Nx : B := ⟨⟨Nx_set, hNxB.1⟩, hNxB⟩
    let Vx : Finset V := T.image v_t
    let Wx (v : Vx) : Set (StdSimplex ℝ (Fin (n + 1))) :=
      ⋃ t ∈ T.filter (fun t ↦ v_t t = v.1), W_t t
    refine ⟨Vx, Nx, hxNx, fun y hy ↦ (hNxSub hy).1, Wx,
      fun v ↦ isOpen_biUnion fun t _ ↦ hWt_open t, ?_, fun v y t' hy ht' ↦ ?_⟩
    · refine Set.eq_univ_of_forall fun t' ↦ ?_
      obtain ⟨t, htT, ht'W⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ t'))
      exact Set.mem_iUnion.2 ⟨⟨v_t t, Finset.mem_image_of_mem v_t htT⟩,
        Set.mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨htT, rfl⟩, ht'W⟩⟩
    · obtain ⟨t, htF, ht'W⟩ := Set.mem_iUnion₂.1 ht'
      obtain ⟨htT, hvt⟩ := Finset.mem_filter.1 htF
      rw [← hvt]
      exact hpos_t t y t' (Set.mem_iInter₂.1 (hNxSub hy).2 t htT) ht'W
  choose Vx Nx hxNx hNxU Wx hWx_open hWx_cov hWx_pos using hcover_x
  -- For each `x : U.1`, choose a partition of unity `φ_x` on `StdSimplex ℝ (Fin (n + 1))`
  -- subordinate to `Wx x`.
  have : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  have hpart : ∀ x : U.1, ∃ ρ : PartitionOfUnity (Vx x) (StdSimplex ℝ (Fin (n + 1))),
      ρ.IsSubordinate (Wx x) := fun x ↦
    PartitionOfUnity.exists_isSubordinate isClosed_univ (Wx x) (hWx_open x)
      (fun _ _ ↦ (hWx_cov x).symm ▸ Set.mem_univ _)
  choose φ hφ_sub using hpart
  -- Step 2: Set up the covering family `s : U.1 → B` (`x ↦ Nx x`) with a well-ordering on `U.1`.
  let : LinearOrder U.1 := linearOrderOfSTO WellOrderingRel
  let s : U.1 → B := Nx
  let S_cov : Set B := {W | ∃ x : U.1, W ≤ s x}
  have hS_low : IsLowerSet S_cov := fun _ _ hle ⟨x, hx⟩ ↦ ⟨x, hle.trans hx⟩
  have hS_le : ∀ W ∈ S_cov, W ≤ U := fun W ⟨x, hx⟩ ↦ hx.trans (hNxU x)
  have hS_gen : GeneratesCoveringSieve s S_cov := fun _ ↦ Iff.rfl
  have hS_cover : basisOpensCover U S_cov := fun x ↦ ⟨s x, ⟨x, le_rfl⟩, hxNx x⟩
  let A' : SSet.{u} := simplicialPresheafMappingSpace (coveringNervePresheaf s) SF
  let C' : SSet.{u} := simplicialPresheafMappingSpace (coveringNervePresheaf s) SingX
  let r₁ : SF.obj (op U) ⟶ A' := coveringNerveRestriction SF hNxU
  let r₂ : SingX.obj (op U) ⟶ C' := coveringNerveRestriction SingX hNxU
  let p' : A' ⟶ C' := simplicialPresheafMappingPostcomp (coveringNervePresheaf s) η
  have hA'_kan : A'.KanComplex :=
    kanComplex_simplicialPresheafMappingSpace (coveringNervePresheaf s) SF
      (isCofibrant_coveringNerve s) hSF_kan
  have hC'_kan : C'.KanComplex :=
    kanComplex_simplicialPresheafMappingSpace (coveringNervePresheaf s) SingX
      (isCofibrant_coveringNerve s) hSingX_kan
  have hr₁_weq : simplicialGeometricWeakEquivalences r₁ :=
    (isLocalAtCoveringSieve_iff_coveringNerveRestriction SF hSF_kan hS_low hS_le hS_gen).1
      (hSheaf U S_cov hS_low hS_le hS_cover)
  have hr₂_weq : simplicialGeometricWeakEquivalences r₂ := by
    have hB_int : RealizedCoveringNerve.HasIntersections s := fun T _ ↦
      biInter_finset_mem_paracompactOpenBasis T (fun x ↦ ((s x).1 : Set X)) fun x _ ↦ (s x).2
    have : ParacompactSpace U.1 := paracompactSpace_of_mem_paracompactOpenBasis U.2
    obtain ⟨hcontr⟩ := RealizedCoveringNerve.projection_homotopyEquivalence s hB_int hNxU
      (fun x ↦ ⟨x, hxNx x⟩)
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse
      (relativeSingular_coveringNerveRestriction_hasSimplicialHomotopyInverse s hNxU p hcontr)
  have hp_sq : η.app (op U) ≫ r₂ = r₁ ≫ p' := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    apply NatTrans.ext; funext V'; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
    rintro ⟨b, c⟩
    have hleft : ((((η.app (op U) ≫ r₂).app m z).app V').app d (b, c)) =
        (SingX.map (homOfLE ((orderedSimplexEquiv d.unop b 0).2.trans
          (hNxU (orderedSimplexEquiv d.unop b 0).1))).op).app d
          ((SingX.obj (op U)).map (stdSimplex.objEquiv c).op ((η.app (op U)).app m z)) := rfl
    have hright : ((((r₁ ≫ p').app m z).app V').app d (b, c)) =
        (η.app V').app d ((SF.map (homOfLE ((orderedSimplexEquiv d.unop b 0).2.trans
          (hNxU (orderedSimplexEquiv d.unop b 0).1))).op).app d
          ((SF.obj (op U)).map (stdSimplex.objEquiv c).op z)) := rfl
    rw [hleft, hright]
    have hnat_d := (η.app (op U)).naturality_apply (stdSimplex.objEquiv c).op z
    rw [← hnat_d]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (η.naturality (homOfLE ((orderedSimplexEquiv d.unop b 0).2.trans
        (hNxU (orderedSimplexEquiv d.unop b 0).1))).op) d) _).symm
  -- Step 3: Build `g' : Δ[n] ⟶ A'`, `H_bd`, and `H`!
  -- For any `V' : B`, `d : SimplexCategory`, `b : (N_s)(V')_d`, `c : Δ[n]_d`, define the convex
  -- weight map `w_{b, c} : StdSimplex ℝ (Fin (d+1)) ⟶ StdSimplex ℝ V_b` by
  -- `w_{b, c}(λ)_v = ∑_{j : Fin (d+1)} λ_j * φ_{b j}(c(λ))_v`.
  let V_b {V' : B} {d : SimplexCategory} (b : ((coveringNervePresheaf s).obj (op V')).obj (op d)) :
      Finset V :=
    Finset.univ.biUnion fun j : Fin (d.len + 1) ↦ Vx (orderedSimplexEquiv d b j).1
  let wMap {V' : B} {d : SimplexCategory}
      (b : ((coveringNervePresheaf s).obj (op V')).obj (op d))
      (c : (Δ[n] : SSet.{u}).obj (op d)) :
      C(StdSimplex ℝ (Fin (d.len + 1)), StdSimplex ℝ (V_b b)) :=
    let wFun (lam : StdSimplex ℝ (Fin (d.len + 1))) (v : V_b b) : ℝ :=
      ∑ j : Fin (d.len + 1),
        lam.weights j *
          if hv : v.1 ∈ Vx (orderedSimplexEquiv d b j).1 then
            φ (orderedSimplexEquiv d b j).1 ⟨v.1, hv⟩ (lam.map (stdSimplex.objEquiv c).toOrderHom)
          else 0
    have hw_nonneg (lam) (v : V_b b) : 0 ≤ wFun lam v :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (lam.nonneg j) (by
        split_ifs with hv
        · exact (φ _).nonneg _ _
        · exact le_rfl)
    have hw_total (lam) : ∑ v : V_b b, wFun lam v = 1 := by
      dsimp only [wFun]
      rw [Finset.sum_comm]
      have hterm (j : Fin (d.len + 1)) :
          ∑ v : V_b b, lam.weights j *
            (if hv : v.1 ∈ Vx (orderedSimplexEquiv d b j).1 then
              φ (orderedSimplexEquiv d b j).1 ⟨v.1, hv⟩ (lam.map (stdSimplex.objEquiv c).toOrderHom)
            else 0) = lam.weights j := by
        rw [← Finset.mul_sum]
        have hsum1 : ∑ v : V_b b,
            (if hv : v.1 ∈ Vx (orderedSimplexEquiv d b j).1 then
              φ (orderedSimplexEquiv d b j).1 ⟨v.1, hv⟩ (lam.map (stdSimplex.objEquiv c).toOrderHom)
            else 0) = 1 := by
          let xj := (orderedSimplexEquiv d b j).1
          have h1 := (φ xj).sum_eq_one (Set.mem_univ (lam.map (stdSimplex.objEquiv c).toOrderHom))
          -- `∑_{v : Vx xj} φ xj v t = 1`
          have hbij : ∑ v : V_b b,
              (if hv : v.1 ∈ Vx xj then φ xj ⟨v.1, hv⟩ (lam.map (stdSimplex.objEquiv c).toOrderHom)
              else 0) = ∑ v : Vx xj, φ xj v (lam.map (stdSimplex.objEquiv c).toOrderHom) := by
            have hsub : ∑ v : V_b b,
                (if hv : v.1 ∈ Vx xj then φ xj ⟨v.1, hv⟩ (lam.map (stdSimplex.objEquiv c).toOrderHom)
                else 0) = ∑ v ∈ Finset.univ.filter (fun v : V_b b ↦ v.1 ∈ Vx xj),
                (if hv : v.1 ∈ Vx xj then φ xj ⟨v.1, hv⟩ (lam.map (stdSimplex.objEquiv c).toOrderHom)
                else 0) :=
              (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnot ↦ by
                have hnot' : v.1 ∉ Vx xj := fun h ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)
                exact dite_eq_right_iff.2 fun h ↦ absurd h hnot').symm
            rw [hsub]
            refine Finset.sum_bij (fun v hv ↦ (⟨v.1, (Finset.mem_filter.1 hv).2⟩ : Vx xj))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p := (· ∈ Vx xj))) h))
              (fun v _ ↦ ⟨⟨v.1, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, v.2⟩⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
              (fun v hv ↦ by simp only [(Finset.mem_filter.1 hv).2, ↓reduceDIte])
          rw [hbij]
          rw [finsum_eq_sum_of_fintype] at h1
          exact h1
        rw [hsum1, mul_one]
      simp_rw [hterm]
      exact lam.total_of_fintype
    let toS (lam : StdSimplex ℝ (Fin (d.len + 1))) : StdSimplex ℝ (V_b b) :=
      ⟨Finsupp.equivFunOnFinite.symm (wFun lam), fun v ↦ by simpa using hw_nonneg lam v,
       by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simpa using hw_total lam⟩
    ⟨toS, by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (V_b b)).continuous_iff]
      refine continuous_pi fun v ↦ ?_
      change Continuous fun lam ↦ wFun lam v
      have hterm_cont (j : Fin (d.len + 1)) : Continuous fun lam : StdSimplex ℝ (Fin (d.len + 1)) ↦
          lam.weights j *
            if hv : v.1 ∈ Vx (orderedSimplexEquiv d b j).1 then
              φ (orderedSimplexEquiv d b j).1 ⟨v.1, hv⟩ (lam.map (stdSimplex.objEquiv c).toOrderHom)
            else 0 := by
        refine (StdSimplex.continuous_weights_apply ℝ j).mul ?_
        by_cases hv : v.1 ∈ Vx (orderedSimplexEquiv d b j).1
        · simp only [hv, ↓reduceDIte]
          exact (φ _ ⟨v.1, hv⟩).continuous.comp
            (StdSimplex.continuous_map ℝ (stdSimplex.objEquiv c).toOrderHom)
        · simp only [hv, ↓reduceDIte]
          exact continuous_const
      have hsum_cont : ∀ S : Finset (Fin (d.len + 1)),
          Continuous fun lam : StdSimplex ℝ (Fin (d.len + 1)) ↦
            ∑ j ∈ S, lam.weights j *
              if hv : v.1 ∈ Vx (orderedSimplexEquiv d b j).1 then
                φ (orderedSimplexEquiv d b j).1 ⟨v.1, hv⟩ (lam.map (stdSimplex.objEquiv c).toOrderHom)
              else 0 := fun S ↦
        Finset.induction_on S
          (by simp only [Finset.sum_empty]; exact continuous_const)
          (fun j S hj ih ↦ by simp only [Finset.sum_insert hj]; exact (hterm_cont j).add ih)
      exact hsum_cont Finset.univ⟩
  -- Key support property: if `lam ∈ tsupport (wMap b c · v)`, then for EVERY `u ∈ V'`,
  -- `cellWeight_{v}(gTop(u, c(lam))) > 0`!
  have hw_tsupp_pos {V' : B} {d : SimplexCategory}
      (b : ((coveringNervePresheaf s).obj (op V')).obj (op d))
      (c : (Δ[n] : SSet.{u}).obj (op d)) (v : V_b b)
      (lam : StdSimplex ℝ (Fin (d.len + 1)))
      (hlam : lam ∈ tsupport (fun q ↦ (wMap b c q).weights v)) (u : V'.1) :
      0 < (cellWeights ι (gTop (⟨u.1, hNxU (orderedSimplexEquiv d b 0).1
        ((orderedSimplexEquiv d b 0).2 u.2)⟩,
        lam.map (stdSimplex.objEquiv c).toOrderHom))).weights v.1 := by
    -- If `lam ∈ tsupport (∑_j f_j)`, then `∃ j` with `lam ∈ tsupport f_j`, hence `c(lam) ∈ tsupport φ_{b j} v ⊆ Wx_{b j} v`!
    have hex_j : ∃ j : Fin (d.len + 1), ∃ hv : v.1 ∈ Vx (orderedSimplexEquiv d b j).1,
        lam.map (stdSimplex.objEquiv c).toOrderHom ∈
          tsupport (φ (orderedSimplexEquiv d b j).1 ⟨v.1, hv⟩) := by
      by_contra hall
      push Not at hall
      let O : Set (StdSimplex ℝ (Fin (d.len + 1))) :=
        ⋂ j : Fin (d.len + 1),
          if hv : v.1 ∈ Vx (orderedSimplexEquiv d b j).1 then
            (fun q : StdSimplex ℝ (Fin (d.len + 1)) ↦ q.map (stdSimplex.objEquiv c).toOrderHom) ⁻¹'
              (tsupport (φ (orderedSimplexEquiv d b j).1 ⟨v.1, hv⟩))ᶜ
          else Set.univ
      have hO_open : IsOpen O := isOpen_iInter_of_finite fun j ↦ by
        split_ifs with hv
        · exact (isClosed_tsupport _).isOpen_compl.preimage
            (StdSimplex.continuous_map ℝ (stdSimplex.objEquiv c).toOrderHom)
        · exact isOpen_univ
      have hlamO : lam ∈ O := Set.mem_iInter.2 fun j ↦ by
        split_ifs with hv
        · exact hall j hv
        · trivial
      have hzero : ∀ q ∈ O, (wMap b c q).weights v = 0 := fun q hq ↦ by
        change ∑ j : Fin (d.len + 1), q.weights j * _ = 0
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hv
        · have hqj := Set.mem_iInter.1 hq j
          simp only [hv, ↓reduceDIte, Set.mem_preimage, Set.mem_compl_iff] at hqj
          rw [image_eq_zero_of_notMem_tsupport hqj, mul_zero]
        · exact mul_zero _
      exact (notMem_tsupport_iff_eventuallyEq.2
        (Filter.eventually_of_mem (hO_open.mem_nhds hlamO) hzero)) hlam
    obtain ⟨j, hv, hts⟩ := hex_j
    have hmemW := hφ_sub (orderedSimplexEquiv d b j).1 ⟨v.1, hv⟩ hts
    exact hWx_pos (orderedSimplexEquiv d b j).1 ⟨v.1, hv⟩ _ _
      ((orderedSimplexEquiv d b j).2 u.2) hmemW
  -- Now construct `g' : Δ[n] ⟶ A'`, `H_bd`, and `H`!
  have hg'_cell {V' : B} {d : SimplexCategory}
      (b : ((coveringNervePresheaf s).obj (op V')).obj (op d))
      (c : (Δ[n] : SSet.{u}).obj (op d)) :
      ∃ h : C(StdSimplex ℝ (Fin (d.len + 1)), |F.obj (op V')|),
        ∀ lam, fiberSimplex ι V' (h lam) = (wMap b c lam).map Subtype.val := by
    refine continuous_fiber_of_tsupport ι supp hsupp V' (V_b b) (wMap b c) fun lam ↦ ?_
    -- Show `V' ≤ supp (T lam)`.
    intro x hx
    let Tlam := (V_b b).filter fun v ↦
      ∃ hv : v ∈ V_b b, lam ∈ tsupport (fun q ↦ (wMap b c q).weights ⟨v, hv⟩)
    let y : U.1 := ⟨x, hNxU (orderedSimplexEquiv d b 0).1 ((orderedSimplexEquiv d b 0).2 hx)⟩
    have hsub : Tlam ⊆ (cellWeights ι (gTop (y, lam.map (stdSimplex.objEquiv c).toOrderHom))).weights.support := by
      intro v hv
      obtain ⟨_, hv_mem, hts⟩ := Finset.mem_filter.1 hv
      rw [Finsupp.mem_support_iff]
      exact (hw_tsupp_pos b c ⟨v, hv_mem⟩ lam hts ⟨x, hx⟩).ne'
    have hbase : RelativeRealization.base F (gTop (y, lam.map (stdSimplex.objEquiv c).toOrderHom)) = x :=
      gSimp.property _
    exact (supp_antitone ι supp hsupp hsub)
      (hbase ▸ base_mem_supp_support ι supp hsupp (gTop (y, lam.map (stdSimplex.objEquiv c).toOrderHom)))
  -- Weight-value formula for `wMap b c lam` at any `v : V`.
  have hwMap_weight {V' : B} {d : SimplexCategory}
      (b : ((coveringNervePresheaf s).obj (op V')).obj (op d))
      (c : (Δ[n] : SSet.{u}).obj (op d)) (lam : StdSimplex ℝ (Fin (d.len + 1))) (v : V) :
      ((wMap b c lam).map Subtype.val).weights v =
        ∑ j : Fin (d.len + 1),
          lam.weights j *
            if hv : v ∈ Vx (orderedSimplexEquiv d b j).1 then
              φ (orderedSimplexEquiv d b j).1 ⟨v, hv⟩ (lam.map (stdSimplex.objEquiv c).toOrderHom)
            else 0 := by
    by_cases hvB : v ∈ V_b b
    · rw [StdSimplex.weights_map,
        Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨v, hvB⟩]
      rfl
    · rw [StdSimplex.weights_map,
        Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ ↦ hvB (ha ▸ a.2)]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : v ∉ Vx (orderedSimplexEquiv d b j).1 := fun hmem ↦
        hvB (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hmem⟩)
      simp [hnot]
  -- Naturality of `wMap` in simplicial operators `k : d₁ ⟶ d₂` in `SimplexCategoryᵒᵖ`.
  have hwMap_nat_d {V' : B} {d₁ d₂ : SimplexCategoryᵒᵖ} (k : d₁ ⟶ d₂)
      (b : ((coveringNervePresheaf s).obj (op V')).obj d₁) (c : (Δ[n] : SSet.{u}).obj d₁)
      (lam : StdSimplex ℝ (Fin (d₂.unop.len + 1))) :
      (wMap (((coveringNervePresheaf s).obj (op V')).map k b) ((Δ[n] : SSet.{u}).map k c) lam).map
        Subtype.val =
      (wMap b c (lam.map k.unop.toOrderHom)).map Subtype.val := by
    ext v
    rw [hwMap_weight, hwMap_weight]
    have hc_eq : lam.map (stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map k c)).toOrderHom =
        (lam.map k.unop.toOrderHom).map (stdSimplex.objEquiv c).toOrderHom := by
      rw [StdSimplex.map_map]; rfl
    have hb_eq (j : Fin (d₂.unop.len + 1)) :
        (orderedSimplexEquiv d₂.unop (((coveringNervePresheaf s).obj (op V')).map k b) j).1 =
          (orderedSimplexEquiv d₁.unop b (k.unop.toOrderHom j)).1 := rfl
    simp_rw [hc_eq, hb_eq]
    have hweights (i : Fin (d₁.unop.len + 1)) :
        (lam.map k.unop.toOrderHom).weights i =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (d₂.unop.len + 1) ↦ k.unop.toOrderHom j = i),
            lam.weights j := by
      rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      simp_rw [Finsupp.single_apply]
      rw [← Finset.sum_filter]
      refine (Finset.sum_subset (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ j,
        (Finset.mem_filter.1 hj).2⟩) fun j hj hnot ↦ ?_)
      have hnotSupp : j ∉ lam.weights.support := fun hmem ↦
        hnot (Finset.mem_filter.2 ⟨hmem, (Finset.mem_filter.1 hj).2⟩)
      exact Finsupp.notMem_support_iff.1 hnotSupp
    simp_rw [hweights, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := k.unop.toOrderHom) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    cases (Finset.mem_filter.1 hj).2; rfl
  -- Naturality of `wMap` in open restrictions `k : V₁ ⟶ V₂` in `Bᵒᵖ`.
  have hwMap_nat_V {V₁ V₂ : Bᵒᵖ} (k : V₁ ⟶ V₂) {d : SimplexCategory}
      (b : ((coveringNervePresheaf s).obj V₁).obj (op d)) (c : (Δ[n] : SSet.{u}).obj (op d))
      (lam : StdSimplex ℝ (Fin (d.len + 1))) :
      (wMap (((coveringNervePresheaf s).map k).app (op d) b) c lam).map Subtype.val =
      (wMap b c lam).map Subtype.val := by
    ext v
    rw [hwMap_weight, hwMap_weight]
    rfl
  -- Helper: restriction of a point in `|F(V₁)|` to `|F(V₂)|` preserves `fiberSimplex`.
  have hfiberSimplex_map {V₁ V₂ : Bᵒᵖ} (k : V₁ ⟶ V₂) (z : |F.obj V₁|) :
      fiberSimplex ι V₂.unop (toTop.map (F.map k) z) = fiberSimplex ι V₁.unop z := by
    obtain ⟨m, a0, w0, rfl⟩ := exists_realizationPoint z
    rw [realizationPoint_naturality, fiberSimplex_realizationPoint, fiberSimplex_realizationPoint,
      show k = k.unop.op from rfl, cellVertices_restrict]
  -- Helper: naturality of `simplicialPresheafMappingHomEquiv` with respect to precomposition and `mappingProbeFromTensor`.
  have hprobe_comp {K₁ K₂ : SSet.{u}} {G : Bᵒᵖ ⥤ SSet.{u}} (u : K₁ ⟶ K₂)
      (T : presheafTensor (coveringNervePresheaf s) K₂ ⟶ G) :
      simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) G K₁ (u ≫ mappingProbeFromTensor T) =
        presheafTensorMapRight (coveringNervePresheaf s) u ≫ T := by
    have hnat : simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) G K₁ (u ≫ mappingProbeFromTensor T) =
        presheafTensorMapRight (coveringNervePresheaf s) u ≫
          simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) G K₂ (mappingProbeFromTensor T) := by
      apply NatTrans.ext; funext V'; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
      rintro ⟨b, c⟩; rfl
    rw [hnat]
    exact congrArg (presheafTensorMapRight (coveringNervePresheaf s) u ≫ ·)
      ((simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) G K₂).apply_symm_apply T)
  let g'_tensor : presheafTensor (coveringNervePresheaf s) (Δ[n] : SSet.{u}) ⟶ SF :=
    { app V' :=
        { app d := ↾fun pair ↦
            (TopCat.toSSetObjEquiv _ d).symm (hg'_cell pair.1 pair.2).choose
          naturality d₁ d₂ k := by
            induction V' using Opposite.rec with | op V' =>
            induction d₁ using Opposite.rec with | op d₁ =>
            induction d₂ using Opposite.rec with | op d₂ =>
            apply ConcreteCategory.hom_ext; rintro ⟨b, c⟩
            apply (TopCat.toSSetObjEquiv _ (op d₂)).injective
            ext lam
            apply fiberSimplex_injective ι V'
            have h1 := (hg'_cell (((coveringNervePresheaf s).obj (op V')).map k b)
              ((Δ[n] : SSet.{u}).map k c)).choose_spec lam
            have h2 := TopCat.toSSetObjEquiv_naturality_apply (X := |F.obj (op V')|) k.unop
              ((TopCat.toSSetObjEquiv _ (op d₁)).symm (hg'_cell b c).choose) lam
            change TopCat.toSSetObjEquiv _ (op d₂) ((TopCat.toSSet.obj |F.obj (op V')|).map k
              ((TopCat.toSSetObjEquiv _ (op d₁)).symm (hg'_cell b c).choose)) lam = _ at h2
            rw [Equiv.apply_symm_apply] at h2
            change fiberSimplex ι V' ((hg'_cell (((coveringNervePresheaf s).obj (op V')).map k b)
                ((Δ[n] : SSet.{u}).map k c)).choose lam) =
              fiberSimplex ι V' (TopCat.toSSetObjEquiv _ (op d₂)
                ((TopCat.toSSet.obj |F.obj (op V')|).map k
                  ((TopCat.toSSetObjEquiv _ (op d₁)).symm (hg'_cell b c).choose)) lam)
            rw [h1, h2, (hg'_cell b c).choose_spec]
            exact hwMap_nat_d k b c lam }
      naturality V₁ V₂ k := by
        induction V₁ using Opposite.rec with | op V₁ =>
        induction V₂ using Opposite.rec with | op V₂ =>
        apply NatTrans.ext; funext d
        induction d using Opposite.rec with | op d =>
        apply ConcreteCategory.hom_ext; rintro ⟨b, c⟩
        apply (TopCat.toSSetObjEquiv _ (op d)).injective
        ext lam
        apply fiberSimplex_injective ι V₂
        change fiberSimplex ι V₂ ((hg'_cell (((coveringNervePresheaf s).map k).app (op d) b) c).choose lam) =
          fiberSimplex ι V₂ (toTop.map (F.map k) ((hg'_cell b c).choose lam))
        rw [(hg'_cell _ _).choose_spec, hfiberSimplex_map, (hg'_cell b c).choose_spec]
        exact hwMap_nat_V k b c lam }
  let g' : (Δ[n] : SSet.{u}) ⟶ A' := mappingProbeFromTensor g'_tensor
  -- Helper for evaluating `Δ[1]`-simplices as continuous functions `StdSimplex ℝ (Fin (d+1)) ⟶ I`.
  let sEval {d : SimplexCategory} (e : (Δ[1] : SSet.{u}).obj (op d)) :
      C(StdSimplex ℝ (Fin (d.len + 1)), I) :=
    ⟨fun lam ↦ ⟨(lam.map (stdSimplex.objEquiv e).toOrderHom).weights 1,
       (lam.map (stdSimplex.objEquiv e).toOrderHom).nonneg 1,
       by
         let q := lam.map (stdSimplex.objEquiv e).toOrderHom
         have hsum : q.weights 0 + q.weights 1 = 1 := by
           have := q.total_of_fintype
           rwa [Fin.sum_univ_two] at this
         have h0 : 0 ≤ q.weights 0 := q.nonneg 0
         change q.weights 1 ≤ 1
         linarith⟩,
     Continuous.subtype_mk ((StdSimplex.continuous_weights_apply ℝ (1 : Fin 2)).comp
       (StdSimplex.continuous_map ℝ (stdSimplex.objEquiv e).toOrderHom)) _⟩
  have hsEval_nat {d₁ d₂ : SimplexCategoryᵒᵖ} (k : d₁ ⟶ d₂)
      (e : (Δ[1] : SSet.{u}).obj d₁) (lam : StdSimplex ℝ (Fin (d₂.unop.len + 1))) :
      sEval ((Δ[1] : SSet.{u}).map k e) lam = sEval e (lam.map k.unop.toOrderHom) := by
    apply Subtype.ext
    change (lam.map (fun i ↦ (stdSimplex.objEquiv e).toOrderHom (k.unop.toOrderHom i))).weights 1 =
      ((lam.map k.unop.toOrderHom).map (stdSimplex.objEquiv e).toOrderHom).weights 1
    rw [StdSimplex.map_map]
  -- Step 4: Construct `H_bd : Homotopy (a ≫ r₁) ((boundary n).ι ≫ g')` via `mappingProbeFromTensor`!
  -- First show `wMap` weight positive ⇒ `fiberSimplex ι U (a_c lam)` positive (even when `V'` is empty!).
  have hcomm_eval {d : SimplexCategory} (c_bd : (boundary.{u} n : SSet.{u}).obj (op d))
      (u : U.1) (lam : StdSimplex ℝ (Fin (d.len + 1))) :
      gTop (u, lam.map (stdSimplex.objEquiv ((boundary.{u} n).ι.app (op d) c_bd)).toOrderHom) =
        fiberToSpace ι supp hsupp U u
          (TopCat.toSSetObjEquiv |F.obj (op U)| (op d) (a.app (op d) c_bd) lam) := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op d)) c_bd
    have hg_eq : g.app (op d) ((boundary.{u} n).ι.app (op d) c_bd) =
        (SingX.obj (op U)).map (stdSimplex.objEquiv ((boundary.{u} n).ι.app (op d) c_bd)).op gSimp := by
      conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv g]
      rfl
    have h2 := congrArg (fun r : RelativeSingularSimplex p U.1 d ↦ r.val (u, lam)) h1
    change (g.app (op d) ((boundary.{u} n).ι.app (op d) c_bd)).val (u, lam) = _ at h2
    rw [hg_eq] at h2
    exact h2
  have hbd_cell {V' : B} {d : SimplexCategory}
      (b : ((coveringNervePresheaf s).obj (op V')).obj (op d))
      (c_bd : (boundary.{u} n : SSet.{u}).obj (op d))
      (e : (Δ[1] : SSet.{u}).obj (op d)) :
      ∃ h : C(StdSimplex ℝ (Fin (d.len + 1)), |F.obj (op V')|), ∀ lam,
        fiberSimplex ι V' (h lam) =
          convexCombPair (1 - (sEval e lam : ℝ)) (sEval e lam : ℝ)
            (sub_nonneg.2 (sEval e lam).2.2) (sEval e lam).2.1 (sub_add_cancel _ _)
            (fiberSimplex ι U (TopCat.toSSetObjEquiv |F.obj (op U)| (op d) (a.app (op d) c_bd) lam))
            ((wMap b ((boundary.{u} n).ι.app (op d) c_bd) lam).map Subtype.val) := by
    let c := (boundary.{u} n).ι.app (op d) c_bd
    have hV'U : V' ≤ U := (orderedSimplexEquiv d b 0).2.trans (hNxU (orderedSimplexEquiv d b 0).1)
    refine continuous_fiber_straightLine ι supp hsupp hV'U
      (TopCat.toSSetObjEquiv |F.obj (op U)| (op d) (a.app (op d) c_bd))
      (fun lam ↦ (wMap b c lam).map Subtype.val) (sEval e)
      (fun v ↦ (StdSimplex.continuous_weights_apply ℝ v).comp
        ((StdSimplex.continuous_map ℝ (Subtype.val : V_b b → V)).comp (wMap b c).continuous))
      fun lam v hv ↦ ?_
    rw [hwMap_weight] at hv
    have hex_j : ∃ j : Fin (d.len + 1),
        lam.weights j * (if hv' : v ∈ Vx (orderedSimplexEquiv d b j).1 then
          φ (orderedSimplexEquiv d b j).1 ⟨v, hv'⟩ (lam.map (stdSimplex.objEquiv c).toOrderHom)
        else 0) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (Finset.sum_eq_zero fun j _ ↦ hall j)
    obtain ⟨j, hj⟩ := hex_j
    have hif_ne : (if hv' : v ∈ Vx (orderedSimplexEquiv d b j).1 then
        φ (orderedSimplexEquiv d b j).1 ⟨v, hv'⟩ (lam.map (stdSimplex.objEquiv c).toOrderHom)
      else 0) ≠ 0 := right_ne_zero_of_mul hj
    have hv' : v ∈ Vx (orderedSimplexEquiv d b j).1 := by
      by_contra hnot; exact hif_ne (dite_eq_right_iff.2 fun h ↦ absurd h hnot)
    simp only [hv', ↓reduceDIte] at hif_ne
    let xj : U.1 := (orderedSimplexEquiv d b j).1
    have hmemW := hφ_sub xj ⟨v, hv'⟩ (subset_tsupport _ (Function.mem_support.2 hif_ne))
    have hpos := hWx_pos xj ⟨v, hv'⟩ xj (lam.map (stdSimplex.objEquiv c).toOrderHom) (hxNx xj) hmemW
    rw [hcomm_eval c_bd xj lam, cellWeights_fiberToSpace] at hpos
    exact hpos
  let H_bd_tensor : presheafTensor (coveringNervePresheaf s)
      ((boundary.{u} n : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ SF :=
    { app V' :=
        { app d := ↾fun triple ↦
            (TopCat.toSSetObjEquiv |F.obj V'| d).symm (hbd_cell triple.1 triple.2.1 triple.2.2).choose
          naturality d₁ d₂ k := by
            induction V' using Opposite.rec with | op V' =>
            induction d₁ using Opposite.rec with | op d₁ =>
            induction d₂ using Opposite.rec with | op d₂ =>
            apply ConcreteCategory.hom_ext; rintro ⟨b, ⟨c_bd, e⟩⟩
            apply (TopCat.toSSetObjEquiv |F.obj (op V')| (op d₂)).injective
            ext lam
            apply fiberSimplex_injective ι V'
            have h1 := (hbd_cell (((coveringNervePresheaf s).obj (op V')).map k b)
              ((boundary.{u} n : SSet.{u}).map k c_bd) ((Δ[1] : SSet.{u}).map k e)).choose_spec lam
            have h2 := TopCat.toSSetObjEquiv_naturality_apply (X := |F.obj (op V')|) k.unop
              ((TopCat.toSSetObjEquiv |F.obj (op V')| (op d₁)).symm (hbd_cell b c_bd e).choose) lam
            change TopCat.toSSetObjEquiv |F.obj (op V')| (op d₂)
              ((TopCat.toSSet.obj |F.obj (op V')|).map k
                ((TopCat.toSSetObjEquiv |F.obj (op V')| (op d₁)).symm (hbd_cell b c_bd e).choose)) lam = _ at h2
            rw [Equiv.apply_symm_apply] at h2
            change fiberSimplex ι V' ((hbd_cell (((coveringNervePresheaf s).obj (op V')).map k b)
                ((boundary.{u} n : SSet.{u}).map k c_bd) ((Δ[1] : SSet.{u}).map k e)).choose lam) =
              fiberSimplex ι V' (TopCat.toSSetObjEquiv |F.obj (op V')| (op d₂)
                ((TopCat.toSSet.obj |F.obj (op V')|).map k
                  ((TopCat.toSSetObjEquiv |F.obj (op V')| (op d₁)).symm (hbd_cell b c_bd e).choose)) lam)
            rw [h1, h2, (hbd_cell b c_bd e).choose_spec]
            have ha_nat : TopCat.toSSetObjEquiv |F.obj (op U)| (op d₂)
                (a.app (op d₂) ((boundary.{u} n : SSet.{u}).map k c_bd)) lam =
                TopCat.toSSetObjEquiv |F.obj (op U)| (op d₁) (a.app (op d₁) c_bd)
                  (lam.map k.unop.toOrderHom) := by
              rw [a.naturality_apply k c_bd]
              exact TopCat.toSSetObjEquiv_naturality_apply k.unop (a.app (op d₁) c_bd) lam
            have hc_nat : (boundary.{u} n).ι.app (op d₂) ((boundary.{u} n : SSet.{u}).map k c_bd) =
                (Δ[n] : SSet.{u}).map k ((boundary.{u} n).ι.app (op d₁) c_bd) :=
              (boundary.{u} n).ι.naturality_apply k c_bd
            ext v
            simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, hsEval_nat k e lam, ha_nat, hc_nat]
            rw [hwMap_nat_d k b ((boundary.{u} n).ι.app (op d₁) c_bd) lam]; rfl }
      naturality V₁ V₂ k := by
        induction V₁ using Opposite.rec with | op V₁ =>
        induction V₂ using Opposite.rec with | op V₂ =>
        apply NatTrans.ext; funext d
        induction d using Opposite.rec with | op d =>
        apply ConcreteCategory.hom_ext; rintro ⟨b, ⟨c_bd, e⟩⟩
        apply (TopCat.toSSetObjEquiv |F.obj (op V₂)| (op d)).injective
        ext lam
        apply fiberSimplex_injective ι V₂
        change fiberSimplex ι V₂ ((hbd_cell (((coveringNervePresheaf s).map k).app (op d) b) c_bd e).choose lam) =
          fiberSimplex ι V₂ (toTop.map (F.map k) ((hbd_cell b c_bd e).choose lam))
        rw [(hbd_cell _ _ _).choose_spec, hfiberSimplex_map, (hbd_cell b c_bd e).choose_spec]
        ext v
        simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [hwMap_nat_V k b ((boundary.{u} n).ι.app (op d) c_bd) lam] }
  let H_bd_h : (boundary.{u} n : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ A' :=
    mappingProbeFromTensor H_bd_tensor
  have hH_bd_0 : SSet.ι₀ ≫ H_bd_h = a ≫ r₁ := by
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) SF (boundary.{u} n : SSet.{u})).injective
    exact (hprobe_comp SSet.ι₀ H_bd_tensor).trans (by
      apply NatTrans.ext; funext V'
      induction V' using Opposite.rec with | op V' =>
      apply NatTrans.ext; funext d
      induction d using Opposite.rec with | op d =>
      apply ConcreteCategory.hom_ext; rintro ⟨b, c_bd⟩
      apply (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)).injective
      ext lam
      apply fiberSimplex_injective ι V'
      have hV'U : V' ≤ U := (orderedSimplexEquiv d b 0).2.trans (hNxU (orderedSimplexEquiv d b 0).1)
      have hLHS : fiberSimplex ι V' (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)
          (((presheafTensorMapRight (coveringNervePresheaf s) SSet.ι₀ ≫ H_bd_tensor).app (op V')).app
            (op d) (b, c_bd)) lam) =
          fiberSimplex ι U (TopCat.toSSetObjEquiv |F.obj (op U)| (op d) (a.app (op d) c_bd) lam) := by
        change fiberSimplex ι V' (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)
          ((TopCat.toSSetObjEquiv |F.obj (op V')| (op d)).symm (hbd_cell b c_bd
            (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 0))).choose) lam) = _
        rw [Equiv.apply_symm_apply, (hbd_cell _ _ _).choose_spec]
        have hs0 : (sEval (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 0)) lam : ℝ) = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ ↦ by cases h
        ext v
        simp [hs0]
      have hRHS : fiberSimplex ι V' (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)
          (((simplicialPresheafMappingHomEquiv _ _ _ (a ≫ r₁)).app (op V')).app (op d) (b, c_bd)) lam) =
          fiberSimplex ι U (TopCat.toSSetObjEquiv |F.obj (op U)| (op d) (a.app (op d) c_bd) lam) := by
        change fiberSimplex ι V' (toTop.map (F.map (homOfLE hV'U).op)
          (TopCat.toSSetObjEquiv |F.obj (op U)| (op d)
            ((SF.obj (op U)).map (𝟙 (op d)) (a.app (op d) c_bd)) lam)) = _
        rw [hfiberSimplex_map, CategoryTheory.Functor.map_id]; rfl
      exact hLHS.trans hRHS.symm)
  have hH_bd_1 : SSet.ι₁ ≫ H_bd_h = (boundary.{u} n).ι ≫ g' := by
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) SF (boundary.{u} n : SSet.{u})).injective
    refine (hprobe_comp SSet.ι₁ H_bd_tensor).trans (Eq.trans ?_ (hprobe_comp (boundary.{u} n).ι g'_tensor).symm)
    apply NatTrans.ext; funext V'
    induction V' using Opposite.rec with | op V' =>
    apply NatTrans.ext; funext d
    induction d using Opposite.rec with | op d =>
    apply ConcreteCategory.hom_ext; rintro ⟨b, c_bd⟩
    apply (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)).injective
    ext lam
    apply fiberSimplex_injective ι V'
    have hLHS : fiberSimplex ι V' (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)
        (((presheafTensorMapRight (coveringNervePresheaf s) SSet.ι₁ ≫ H_bd_tensor).app (op V')).app
          (op d) (b, c_bd)) lam) =
        (wMap b ((boundary.{u} n).ι.app (op d) c_bd) lam).map Subtype.val := by
      change fiberSimplex ι V' (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)
        ((TopCat.toSSetObjEquiv |F.obj (op V')| (op d)).symm (hbd_cell b c_bd
          (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 1))).choose) lam) = _
      rw [Equiv.apply_symm_apply, (hbd_cell _ _ _).choose_spec]
      have hs1 : (sEval (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 1)) lam : ℝ) = 1 := by
        change (lam.map (fun _ ↦ (1 : Fin 2))).weights 1 = 1
        rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
        simp_rw [Finsupp.single_eq_same]
        exact lam.total
      ext v
      simp [hs1]
    have hRHS : fiberSimplex ι V' (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)
        (((presheafTensorMapRight (coveringNervePresheaf s) (boundary.{u} n).ι ≫ g'_tensor).app
          (op V')).app (op d) (b, c_bd)) lam) =
        (wMap b ((boundary.{u} n).ι.app (op d) c_bd) lam).map Subtype.val := by
      change fiberSimplex ι V' (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)
        ((TopCat.toSSetObjEquiv |F.obj (op V')| (op d)).symm
          (hg'_cell b ((boundary.{u} n).ι.app (op d) c_bd)).choose) lam) = _
      rw [Equiv.apply_symm_apply]
      exact (hg'_cell b ((boundary.{u} n).ι.app (op d) c_bd)).choose_spec lam
    exact hLHS.trans hRHS.symm
  let H_bd : SSet.Homotopy (a ≫ r₁) ((boundary.{u} n).ι ≫ g') :=
    { h := H_bd_h, h₀ := hH_bd_0, h₁ := hH_bd_1,
      rel := by apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩; exact h.elim }
  -- Step 5: Construct `H : Homotopy (g ≫ r₂) (g' ≫ p')` via `continuous_straightLine_on_open`!
  let H_cell {V' : B} {d : SimplexCategory}
      (b : ((coveringNervePresheaf s).obj (op V')).obj (op d))
      (c : (Δ[n] : SSet.{u}).obj (op d))
      (e : (Δ[1] : SSet.{u}).obj (op d)) : RelativeSingularSimplex p V'.1 d :=
    have hV'U : V' ≤ U := (orderedSimplexEquiv d b 0).2.trans (hNxU (orderedSimplexEquiv d b 0).1)
    let g_bc : C(V'.1 × StdSimplex ℝ (Fin (d.len + 1)), RelativeRealization.Space F) :=
      gTop.comp (ContinuousMap.prodMap
        ⟨fun u : V'.1 ↦ ⟨u.1, hV'U u.2⟩, continuous_subtype_val.subtype_mk _⟩
        ⟨fun lam ↦ lam.map (stdSimplex.objEquiv c).toOrderHom,
         StdSimplex.continuous_map ℝ (stdSimplex.objEquiv c).toOrderHom⟩)
    have hdom : ∀ (y : V'.1 × StdSimplex ℝ (Fin (d.len + 1))) (v : V_b b),
        y.2 ∈ tsupport (fun q ↦ (wMap b c q).weights v) →
          0 < (cellWeights ι (g_bc y)).weights v.1 := fun ⟨u, lam⟩ v hts ↦
      hw_tsupp_pos b c v lam hts u
    have : T2Space (StdSimplex ℝ (Fin (d.len + 1))) :=
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
    have hcont := continuous_straightLine_on_open ι supp hsupp (V_b b) (wMap b c) (sEval e)
      g_bc ContinuousMap.snd hdom
    ⟨⟨_, hcont⟩, fun ⟨u, lam⟩ ↦ by
      change RelativeRealization.base F ((cellBarycentricEquiv ι supp hsupp).symm _) = u.1
      rw [base_cellBarycentricEquiv_symm]
      exact gSimp.property (⟨u.1, hV'U u.2⟩, lam.map (stdSimplex.objEquiv c).toOrderHom)⟩
  have hH_cell_weights {V' : B} {d : SimplexCategory}
      (b : ((coveringNervePresheaf s).obj (op V')).obj (op d))
      (c : (Δ[n] : SSet.{u}).obj (op d))
      (e : (Δ[1] : SSet.{u}).obj (op d))
      (u : V'.1) (lam : StdSimplex ℝ (Fin (d.len + 1))) :
      cellWeights ι ((H_cell b c e).val (u, lam)) =
        convexCombPair (1 - (sEval e lam : ℝ)) (sEval e lam : ℝ)
          (sub_nonneg.2 (sEval e lam).2.2) (sEval e lam).2.1 (sub_add_cancel _ _)
          (cellWeights ι (gTop (⟨u.1, ((orderedSimplexEquiv d b 0).2.trans
            (hNxU (orderedSimplexEquiv d b 0).1)) u.2⟩,
            lam.map (stdSimplex.objEquiv c).toOrderHom)))
          ((wMap b c lam).map Subtype.val) := by
    dsimp only [H_cell, ContinuousMap.coe_mk]
    exact cellWeights_cellBarycentricEquiv_symm ι supp hsupp _
  let H_tensor : presheafTensor (coveringNervePresheaf s)
      ((Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ SingX :=
    { app V' :=
        { app d := ↾fun triple ↦ H_cell triple.1 triple.2.1 triple.2.2
          naturality d₁ d₂ k := by
            induction V' using Opposite.rec with | op V' =>
            induction d₁ using Opposite.rec with | op d₁ =>
            induction d₂ using Opposite.rec with | op d₂ =>
            apply ConcreteCategory.hom_ext; rintro ⟨b, ⟨c, e⟩⟩
            apply Subtype.ext; apply ContinuousMap.ext; intro (p_ul : V'.1 × _); rcases p_ul with ⟨u, lam⟩
            apply cellSpace_ext ι supp hsupp
            · exact (H_cell (((coveringNervePresheaf s).obj (op V')).map k b)
                ((Δ[n] : SSet.{u}).map k c) ((Δ[1] : SSet.{u}).map k e)).property (u, lam) |>.trans
                  ((H_cell b c e).property (u, lam.map k.unop.toOrderHom)).symm
            · change cellWeights ι ((H_cell (((coveringNervePresheaf s).obj (op V')).map k b)
                  ((Δ[n] : SSet.{u}).map k c) ((Δ[1] : SSet.{u}).map k e)).val (u, lam)) =
                cellWeights ι ((H_cell b c e).val (u, lam.map k.unop.toOrderHom))
              rw [hH_cell_weights, hH_cell_weights]
              ext v
              simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul, hsEval_nat k e lam]
              rw [hwMap_nat_d k b c lam]
              have hmap_c : lam.map (stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map k c)).toOrderHom =
                  (lam.map k.unop.toOrderHom).map (stdSimplex.objEquiv c).toOrderHom := by
                rw [StdSimplex.map_map]; rfl
              rw [hmap_c] }
      naturality V₁ V₂ k := by
        induction V₁ using Opposite.rec with | op V₁ =>
        induction V₂ using Opposite.rec with | op V₂ =>
        apply NatTrans.ext; funext d
        induction d using Opposite.rec with | op d =>
        apply ConcreteCategory.hom_ext; rintro ⟨b, ⟨c, e⟩⟩
        apply Subtype.ext; apply ContinuousMap.ext; intro (p_ul : V₂.1 × _); rcases p_ul with ⟨u, lam⟩
        apply cellSpace_ext ι supp hsupp
        · exact (H_cell (((coveringNervePresheaf s).map k).app (op d) b) c e).property (u, lam) |>.trans
            ((H_cell b c e).property (⟨u.1, leOfHom k.unop u.2⟩, lam)).symm
        · change cellWeights ι ((H_cell (((coveringNervePresheaf s).map k).app (op d) b) c e).val (u, lam)) =
            cellWeights ι ((H_cell b c e).val (⟨u.1, leOfHom k.unop u.2⟩, lam))
          rw [hH_cell_weights, hH_cell_weights]
          ext v
          simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [hwMap_nat_V k b c lam] }
  let H_h : (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C' := mappingProbeFromTensor H_tensor
  have hprobe_post {K : SSet.{u}} (T : presheafTensor (coveringNervePresheaf s) K ⟶ SF) :
      simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) SingX K
        ((mappingProbeFromTensor T : K ⟶ A') ≫ p') = T ≫ η := by
    have hnat : simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) SingX K
        ((mappingProbeFromTensor T : K ⟶ A') ≫ p') =
        simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) SF K (mappingProbeFromTensor T) ≫ η := by
      apply NatTrans.ext; funext V'; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
      rintro ⟨b, c⟩; rfl
    rw [hnat]
    exact congrArg (· ≫ η) ((simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) SF K).apply_symm_apply T)
  have hH_0 : SSet.ι₀ ≫ H_h = g ≫ r₂ := by
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) SingX (Δ[n] : SSet.{u})).injective
    refine (hprobe_comp SSet.ι₀ H_tensor).trans (by
      apply NatTrans.ext; funext V'
      induction V' using Opposite.rec with | op V' =>
      apply NatTrans.ext; funext d
      induction d using Opposite.rec with | op d =>
      apply ConcreteCategory.hom_ext; rintro ⟨b, c⟩
      apply Subtype.ext; apply ContinuousMap.ext; intro (p_ul : V'.1 × _); rcases p_ul with ⟨u, lam⟩
      have hV'U : V' ≤ U := (orderedSimplexEquiv d b 0).2.trans (hNxU (orderedSimplexEquiv d b 0).1)
      have hg_eval : ((simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) SingX (Δ[n] : SSet.{u}) (g ≫ r₂)).app
          (op V')).app (op d) (b, c) =
          (SingX.map (homOfLE hV'U).op).app (op d)
            ((SingX.obj (op U)).map (stdSimplex.objEquiv c).op gSimp) := by
        have hg_c : g.app (op d) c = (SingX.obj (op U)).map (stdSimplex.objEquiv c).op gSimp := by
          conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv g]
          rfl
        change (SingX.map (homOfLE hV'U).op).app (op d)
          ((SingX.obj (op U)).map (𝟙 (op d)) (g.app (op d) c)) = _
        rw [CategoryTheory.Functor.map_id, hg_c]; rfl
      rw [hg_eval]
      apply cellSpace_ext ι supp hsupp
      · change RelativeRealization.base F
            ((H_cell b c (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 0))).val (u, lam)) =
          RelativeRealization.base F
            (gTop (⟨u.1, hV'U u.2⟩, lam.map (stdSimplex.objEquiv c).toOrderHom))
        exact ((H_cell b c (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 0))).property
          (u, lam)).trans (gSimp.property (⟨u.1, hV'U u.2⟩, lam.map (stdSimplex.objEquiv c).toOrderHom)).symm
      · change cellWeights ι
            ((H_cell b c (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 0))).val (u, lam)) =
          cellWeights ι (gTop (⟨u.1, hV'U u.2⟩, lam.map (stdSimplex.objEquiv c).toOrderHom))
        rw [hH_cell_weights]
        have hs0 : (sEval (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 0)) lam : ℝ) = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ ↦ by cases h
        ext v
        simp [hs0])
  have hH_1 : SSet.ι₁ ≫ H_h = g' ≫ p' := by
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) SingX (Δ[n] : SSet.{u})).injective
    refine (hprobe_comp SSet.ι₁ H_tensor).trans (Eq.trans ?_ (hprobe_post g'_tensor).symm)
    apply NatTrans.ext; funext V'
    induction V' using Opposite.rec with | op V' =>
    apply NatTrans.ext; funext d
    induction d using Opposite.rec with | op d =>
    apply ConcreteCategory.hom_ext; rintro ⟨b, c⟩
    apply Subtype.ext; apply ContinuousMap.ext; intro (p_ul : V'.1 × _); rcases p_ul with ⟨u, lam⟩
    apply cellSpace_ext ι supp hsupp
    · change RelativeRealization.base F
          ((H_cell b c (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 1))).val (u, lam)) =
        RelativeRealization.base F (fiberToSpace ι supp hsupp V' u
          (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)
            ((TopCat.toSSetObjEquiv |F.obj (op V')| (op d)).symm (hg'_cell b c).choose) lam))
      exact ((H_cell b c (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 1))).property
        (u, lam)).trans (base_fiberToSpace ι supp hsupp V' u _).symm
    · change cellWeights ι
          ((H_cell b c (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 1))).val (u, lam)) =
        cellWeights ι (fiberToSpace ι supp hsupp V' u
          (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)
            ((TopCat.toSSetObjEquiv |F.obj (op V')| (op d)).symm (hg'_cell b c).choose) lam))
      rw [hH_cell_weights, cellWeights_fiberToSpace, Equiv.apply_symm_apply,
        (hg'_cell b c).choose_spec]
      have hs1 : (sEval (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋1⦌ 1)) lam : ℝ) = 1 := by
        change (lam.map (fun _ ↦ (1 : Fin 2))).weights 1 = 1
        rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
        simp_rw [Finsupp.single_eq_same]
        exact lam.total
      ext v
      simp [hs1]
  let H : SSet.Homotopy (g ≫ r₂) (g' ≫ p') :=
    { h := H_h, h₀ := hH_0, h₁ := hH_1,
      rel := by apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, h⟩, _⟩; exact h.elim }
  refine ⟨A', C', hA'_kan, hC'_kan, r₁, r₂, p', hr₁_weq, hr₂_weq, hp_sq, g', H_bd, H, ?_⟩
  apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) SingX
    ((boundary.{u} n : SSet.{u}) ⊗ (Δ[1] : SSet.{u}))).injective
  refine (hprobe_comp ((boundary.{u} n).ι ▷ (Δ[1] : SSet.{u})) H_tensor).trans
    (Eq.trans ?_ (hprobe_post H_bd_tensor).symm)
  apply NatTrans.ext; funext V'
  induction V' using Opposite.rec with | op V' =>
  apply NatTrans.ext; funext d
  induction d using Opposite.rec with | op d =>
  apply ConcreteCategory.hom_ext; rintro ⟨b, ⟨c_bd, e⟩⟩
  apply Subtype.ext; apply ContinuousMap.ext; intro (p_ul : V'.1 × _); rcases p_ul with ⟨u, lam⟩
  have hV'U : V' ≤ U := (orderedSimplexEquiv d b 0).2.trans (hNxU (orderedSimplexEquiv d b 0).1)
  apply cellSpace_ext ι supp hsupp
  · change RelativeRealization.base F ((H_cell b ((boundary.{u} n).ι.app (op d) c_bd) e).val (u, lam)) =
      RelativeRealization.base F (fiberToSpace ι supp hsupp V' u
        (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)
          ((TopCat.toSSetObjEquiv |F.obj (op V')| (op d)).symm (hbd_cell b c_bd e).choose) lam))
    exact ((H_cell b ((boundary.{u} n).ι.app (op d) c_bd) e).property (u, lam)).trans
      (base_fiberToSpace ι supp hsupp V' u _).symm
  · change cellWeights ι ((H_cell b ((boundary.{u} n).ι.app (op d) c_bd) e).val (u, lam)) =
      cellWeights ι (fiberToSpace ι supp hsupp V' u
        (TopCat.toSSetObjEquiv |F.obj (op V')| (op d)
          ((TopCat.toSSetObjEquiv |F.obj (op V')| (op d)).symm (hbd_cell b c_bd e).choose) lam))
    rw [hH_cell_weights, cellWeights_fiberToSpace, Equiv.apply_symm_apply,
      (hbd_cell b c_bd e).choose_spec]
    have hcell_eq : cellWeights ι (gTop (⟨u.1, hV'U u.2⟩,
        lam.map (stdSimplex.objEquiv ((boundary.{u} n).ι.app (op d) c_bd)).toOrderHom)) =
        fiberSimplex ι U (TopCat.toSSetObjEquiv |F.obj (op U)| (op d) (a.app (op d) c_bd) lam) := by
      rw [hcomm_eval c_bd ⟨u.1, hV'U u.2⟩ lam, cellWeights_fiberToSpace]
    ext v
    simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hcell_eq]

end Lemma7142

/-! ### Section 4: Every sheaf on a paracompact Hausdorff space is `relativeSingularSheaf p` -/

section Surjectivity

/-- A pointwise geometric weak equivalence between Kan-complex presheaves on `B` induces a homotopy
between their `strictPresheafDiagram`s in `spaces`. -/
private theorem areHomotopic_strictPresheafDiagram_of_weakEquiv {P : Type (u + 1)} [PartialOrder P]
    {B : Type u} [PartialOrder B] (φ : P ≃o B) {F₁ F₂ : Bᵒᵖ ⥤ SSet.{u}}
    (h₁ : ∀ V, (F₁.obj V).KanComplex) (h₂ : ∀ V, (F₂.obj V).KanComplex)
    (τ : F₁ ⟶ F₂) (hτ : ∀ V, simplicialGeometricWeakEquivalences (τ.app V)) :
    AreHomotopic (strictPresheafDiagram φ F₁ h₁) (strictPresheafDiagram φ F₂ h₂) := by
  let K := transfDiagram τ
  have hK := transfDiagram_kanComplex τ h₁ h₂
  let H : nerve Pᵒᵖ ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (nerveOpLiftIso φ).hom ▷ Δ[1] ≫ strictKanArrowDiagram K hK
  have h₀ : SSet.ι₀ ≫ H = strictPresheafDiagram φ F₁ h₁ := by
    rw [SSet.ι₀_comp_assoc, ι₀_strictKanArrowDiagram]
    exact congrArg (_ ≫ ·) (strictKanDiagramNerve_eq_of_eq (prodIntervalIncl_zero_transfDiagram τ)
      _ _)
  have h₁' : SSet.ι₁ ≫ H = strictPresheafDiagram φ F₂ h₂ := by
    rw [SSet.ι₁_comp_assoc, ι₁_strictKanArrowDiagram]
    exact congrArg (_ ≫ ·) (strictKanDiagramNerve_eq_of_eq (prodIntervalIncl_one_transfDiagram τ)
      _ _)
  let : ((ihom (nerve Pᵒᵖ)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let e : Edge (functionSpaceVertexEquiv _ _ (strictPresheafDiagram φ F₁ h₁))
      (functionSpaceVertexEquiv _ _ (strictPresheafDiagram φ F₂ h₂)) :=
    Edge.mk (SSet.yonedaEquiv (curry H))
      ((cylinder_endpoint_vertex H 1).trans (congrArg (functionSpaceVertexEquiv _ _) h₀))
      ((cylinder_endpoint_vertex H 0).trans (congrArg (functionSpaceVertexEquiv _ _) h₁'))
  have he : IsIso (homMk e) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff e).2 fun v ↦ ?_
    obtain ⟨V, rfl⟩ := nerveVertex_surjective v
    have h₃ : (e.map (evalAtVertex (posetOpVertex V.unop) spaces.{u})).edge =
        (spacesEdgeOfHom ((strictKanDiagram K hK).map (prodIntervalArrow (op (φ V.unop))))).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← lift_vertex_strictKanArrowDiagram, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      refine (congrArg (· ≫ evalAtVertex (posetOpVertex V.unop) spaces.{u})
        (Equiv.symm_apply_apply _ _)).trans ((comp_evalAtVertex _ _).trans ?_)
      rw [uncurry_curry, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
      rfl
    refine isIso_homMk_of_edge_eq _ _ h₃.symm (isIso_homMk_spacesEdgeOfHom _ ?_)
    change HasSimplicialHomotopyInverse (K.map _)
    rw [transfDiagram_map_prodIntervalArrow]
    have : (F₁.obj (op (φ V.unop))).KanComplex := h₁ _
    have : (F₂.obj (op (φ V.unop))).KanComplex := h₂ _
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hτ _))
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨@asIso _ _ _ _ (homMk e) he⟩

/-- Two sheaves of spaces on `X` whose restrictions to a basis `B` closed under binary intersections
are homotopic as diagrams `N(Bᵒᵖ) ⟶ spaces` are equivalent in `Shv(X)`. -/
private theorem nonempty_iso_of_areHomotopic_basis {X : Type (u + 1)} [TopologicalSpace X]
    {B : Set (Opens X)} (hB : Opens.IsBasis B) (hinf : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B)
    {F₁ F₂ : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (h : AreHomotopic (basisInclusion B ≫ sheafDiagram F₁) (basisInclusion B ≫ sheafDiagram F₂)) :
    Nonempty (HomotopyCategory.mk F₁ ≅ HomotopyCategory.mk F₂) := by
  let N := nerve (Opens X)ᵒᵖ
  let P := posetObjProp (fun V : Opens X ↦ V ∈ B)
  let : ((ihom N).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (fullSubcategory N P : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hle : sheavesOfSpace X spaces.{u} ≤ pointwiseRightExtensions N P spaces.{u} := by
    intro d x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    exact fun v ↦ IsSheaf.isPointwiseRightKanExtension_basis hB hinf (hx v)
  let hR := pointwiseRightRestriction N P spaces.{u}
  have hR_eq : Subcomplex.homOfLE hle ≫ hR ≫
      (commaLimitDiagrams N P spaces.{u}).ι =
      (sheavesOfSpace X spaces.{u}).ι ≫ (pre (fullSubcategory N P).ι).app spaces.{u} := by
    rw [pointwiseRightRestriction_ι, ← Category.assoc, Subcomplex.homOfLE_ι]
  -- Transfer `h` along `(posetFullIso (· ∈ B)).inv : fullSubcategory N P ≅ nerve Bᵒᵖ`.
  have h' : AreHomotopic ((fullSubcategory N P).ι ≫ sheafDiagram F₁)
      ((fullSubcategory N P).ι ≫ sheafDiagram F₂) := by
    have h1 := h.comp_left (posetFullIso (fun V : Opens X ↦ V ∈ B)).inv
    have hfac (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
        (posetFullIso (fun V : Opens X ↦ V ∈ B)).inv ≫ basisInclusion B ≫ sheafDiagram F =
          (fullSubcategory N P).ι ≫ sheafDiagram F := by
      rw [← Category.assoc]
      congr 1
    rwa [hfac F₁, hfac F₂] at h1
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h'
  obtain ⟨iFull⟩ := h'
  have hval (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      ((commaLimitDiagrams N P spaces.{u}).ι.app (op ⦋0⦌)
        (hR.app (op ⦋0⦌) ((Subcomplex.homOfLE hle).app (op ⦋0⦌) F))) =
      functionSpaceVertexEquiv _ spaces.{u} ((fullSubcategory N P).ι ≫ sheafDiagram F) := by
    have hev := ConcreteCategory.congr_hom (NatTrans.congr_app hR_eq (op ⦋0⦌)) F
    change ((commaLimitDiagrams N P spaces.{u}).ι.app (op ⦋0⦌)
      (hR.app (op ⦋0⦌) ((Subcomplex.homOfLE hle).app (op ⦋0⦌) F))) =
      ((pre (fullSubcategory N P).ι).app spaces.{u}).app (op ⦋0⦌) F.val at hev
    rw [hev, show F.val = functionSpaceVertexEquiv N spaces.{u} (sheafDiagram F) from
      (Equiv.apply_symm_apply _ F.val).symm, functionSpaceVertexEquiv_pre]
  obtain ⟨ff_cl⟩ := (isFullyFaithful_fullSubcategory_ι
    (commaLimitObjects N P spaces.{u})).ordinary
  obtain ⟨ff_hR⟩ := fullyFaithful_homotopyCategory_of_trivialKanFibrations _
    (trivialKanFibrations_pointwiseRightRestriction N P spaces.{u})
  obtain ⟨ff_rke⟩ := (isFullyFaithful_fullSubcategory_ι
    (pointwiseRightExtensionObjects N P spaces.{u})).ordinary
  obtain ⟨ff_shv⟩ := (isFullyFaithful_fullSubcategory_ι (sheafObjects X spaces.{u})).ordinary
  let iCL : HomotopyCategory.mk (hR.app (op ⦋0⦌) ((Subcomplex.homOfLE hle).app (op ⦋0⦌) F₁)) ≅
      HomotopyCategory.mk (hR.app (op ⦋0⦌) ((Subcomplex.homOfLE hle).app (op ⦋0⦌) F₂)) :=
    ff_cl.preimageIso (eqToIso (congrArg HomotopyCategory.mk (hval F₁)) ≪≫ iFull ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hval F₂)).symm)
  let iRKE : HomotopyCategory.mk ((Subcomplex.homOfLE hle).app (op ⦋0⦌) F₁) ≅
      HomotopyCategory.mk ((Subcomplex.homOfLE hle).app (op ⦋0⦌) F₂) :=
    ff_hR.preimageIso iCL
  exact ⟨ff_shv.preimageIso ((mapHomotopyCategory
    (pointwiseRightExtensions N P spaces.{u}).ι).mapIso iRKE)⟩

set_option maxHeartbeats 1200000 in
/-- **Surjectivity of `Sing_X` on `Shv(X)` over a paracompact Hausdorff space** (consequence of
HTT Lemmas 7.1.4.1–7.1.4.2). Every sheaf of spaces `F ∈ Shv(ULift X)` on a paracompact Hausdorff
space `X` is equivalent in `Shv(ULift X)` to `relativeSingularSheaf p` for some continuous map
`p : Over X`. -/
theorem exists_iso_relativeSingularSheaf {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ p : Over X,
      Nonempty (HomotopyCategory.mk F ≅ HomotopyCategory.mk (relativeSingularSheaf p)) := by
  classical
  let B := paracompactOpens X
  let : SemilatticeInf B := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  let : OrderBot B :=
    { bot := ⟨⊥, isOpen_empty, fun _ ↦ ∅, fun _ ↦ isClosed_empty, (Set.iUnion_const ∅).symm⟩
      bot_le := fun _ _ h ↦ h.elim }
  let : OrderTop B :=
    { top := ⟨⊤, univ_mem_paracompactOpenBasis⟩
      le_top := fun _ _ _ ↦ trivial }
  -- Step 1: Present `F` by a strict Kan-complex sheaf `G : (Opens X)ᵒᵖ ⥤ SSet.{u}`.
  obtain ⟨G, hG, hs, ⟨iF⟩⟩ := exists_strictSheaf_iso F
  -- Step 2: Restrict `G` to `B = paracompactOpens X` and verify the sheaf condition on `B`.
  let G_B : Bᵒᵖ ⥤ SSet.{u} := posetSubIncl (fun V : Opens X ↦ V ∈ B) ⋙ G
  have hG_B : ∀ V, (G_B.obj V).KanComplex := fun V ↦ hG _
  have hG_B_diag : strictPresheafDiagram (liftedParacompactOpensIso X) G_B hG_B =
      basisInclusion (liftedParacompactOpens X) ≫ strictPresheafDiagramOfSpace G hG := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
    rfl
  have hinf_lifted : ∀ V ∈ liftedParacompactOpens X, ∀ W ∈ liftedParacompactOpens X,
      V ⊓ W ∈ liftedParacompactOpens X := by
    intro V hV W hW
    change (Homeomorph.ulift.opensCongr (V ⊓ W) : Set X) ∈ paracompactOpenBasis X
    rw [map_inf]
    have := intersection_mem_paracompactOpens X ({⟨Homeomorph.ulift.opensCongr V, hV⟩,
      ⟨Homeomorph.ulift.opensCongr W, hW⟩} : Finset (paracompactOpens X))
    simpa [RealizedCoveringNerve.intersection] using this
  have hG_B_sheaf : IsSimplicialPresheafSheaf (basisOpensCover (B := B)) G_B := by
    rw [isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone (liftedParacompactOpensIso X)
      (basisOpensCover (B := B)) G_B hG_B]
    intro U S hS hU hcov
    let S' : Set (Opens (ULift.{u + 1} X)) := {W | ∃ V ∈ S, W ≤ V.1}
    have hS'_cov : IsCoveringSieve U.1 S' := by
      refine ⟨fun W₁ W₂ hle ⟨V, hV, hW⟩ ↦ ⟨V, hV, hle.trans hW⟩,
        fun W ⟨V, hV, hW⟩ ↦ hW.trans (hU V hV), fun x hx ↦ ?_⟩
      obtain ⟨V₀, hV₀, hxV₀⟩ := hcov ⟨x.down, hx⟩
      let V : liftedParacompactOpens X := (liftedParacompactOpensIso X).symm V₀
      exact Set.mem_iUnion₂.2 ⟨V.1, ⟨V, hV₀, le_rfl⟩, by
        change x.down ∈ Homeomorph.ulift.opensCongr V.1
        have : Homeomorph.ulift.opensCongr V.1 = V₀.1 :=
          congrArg Subtype.val ((liftedParacompactOpensIso X).apply_symm_apply V₀)
        rw [this]; exact hxV₀⟩
    have hlim' : IsLimitDiagram (posetCone (· ∈ S') U.1 ≫ strictPresheafDiagramOfSpace G hG) :=
      hs U.1 S' hS'_cov
    -- Compare `posetCone (· ∈ S) U ≫ strictPresheafDiagram ... G_B` with `posetCone (· ∈ S') U.1`.
    let subS : Set (Opens (ULift.{u + 1} X)) := {W | ∃ hW : W ∈ liftedParacompactOpens X, ⟨W, hW⟩ ∈ S}
    have hlim_sub : IsLimitDiagram (posetCone (· ∈ subS) U.1 ≫ strictPresheafDiagramOfSpace G hG) :=
      (isLimitDiagram_posetCone_iff_of_subset (strictPresheafDiagramOfSpace G hG)
        (Q₁ := (· ∈ S'))
        (fun W _ ⟨hW, hWS⟩ ↦ ⟨⟨W, hW⟩, hWS, le_rfl⟩)
        (fun W _ ⟨V, hVS, hWV⟩ ↦ ⟨⟨V.1, hU V hVS, ⟨V.2, hVS⟩, hWV⟩,
          .inr fun W₁ h₁ W₂ h₂ ↦ by
            obtain ⟨hW₁B, hW₁S⟩ := h₁.2.1
            obtain ⟨hW₂B, hW₂S⟩ := h₂.2.1
            refine ⟨W₁ ⊓ W₂, ⟨inf_le_left.trans h₁.1, ⟨hinf_lifted W₁ hW₁B W₂ hW₂B,
              hS (show W₁ ⊓ W₂ ≤ W₁ from inf_le_left) hW₁S⟩, le_inf h₁.2.2 h₂.2.2⟩,
              inf_le_left, inf_le_right⟩⟩)).2 hlim'
    let eSub : nerve (posetSubBelow (· ∈ S) U)ᵒᵖ ≅ nerve (posetSubBelow (· ∈ subS) U.1)ᵒᵖ :=
      { hom := nerveMap
          { obj := fun W ↦ op ⟨W.unop.1.1, W.unop.2.1, W.unop.1.2, W.unop.2.2⟩
            map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
        inv := nerveMap
          { obj := fun W ↦ op ⟨⟨W.unop.1, W.unop.2.2.1⟩, W.unop.2.1, W.unop.2.2.2⟩
            map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
        hom_inv_id := by
          apply nerve_thin_hom_ext; intro _
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
        inv_hom_id := by
          apply nerve_thin_hom_ext; intro _
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
    have hConeEq : (simplicialJoinBifunctor.map
          ((𝟙 (Δ[0] : SSet.{u + 1}), eSub.hom) :
            ((Δ[0] : SSet.{u + 1}), nerve (posetSubBelow (· ∈ S) U)ᵒᵖ) ⟶
            ((Δ[0] : SSet.{u + 1}), nerve (posetSubBelow (· ∈ subS) U.1)ᵒᵖ)) :
          simplicialJoin _ _ ⟶ simplicialJoin _ _) ≫
          posetCone (· ∈ subS) U.1 =
        posetCone (· ∈ S) U ≫ basisInclusion (liftedParacompactOpens X) := by
      apply nerve_join_hom_ext
      · intro y
        rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl, ← Category.assoc,
          posetCone_inl, SSet.const_comp]
        rfl
      · intro y
        rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, ← Category.assoc,
          posetCone_inr]
        rfl
    have hConeF : simplicialJoinBifunctor.map
          ((𝟙 (Δ[0] : SSet.{u + 1}), eSub.hom) :
            ((Δ[0] : SSet.{u + 1}), nerve (posetSubBelow (· ∈ S) U)ᵒᵖ) ⟶
            ((Δ[0] : SSet.{u + 1}), nerve (posetSubBelow (· ∈ subS) U.1)ᵒᵖ)) ≫
          (posetCone (· ∈ subS) U.1 ≫ strictPresheafDiagramOfSpace G hG) =
        posetCone (· ∈ S) U ≫ strictPresheafDiagram (liftedParacompactOpensIso X) G_B hG_B := by
      rw [hG_B_diag]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hConeEq).trans (Category.assoc _ _ _))
    exact Eq.mp (congrArg IsLimitDiagram hConeF)
      ((isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (O.mapIso eSub).hom) _).1
        hlim_sub)
  -- `G_B(⊥)` is weakly contractible since `∅` is a covering sieve of `⊥`.
  have hBot : IsWeaklyContractible (G_B.obj (op ⊥)) := by
    have hcov_bot : basisOpensCover (⊥ : B) (∅ : Set B) := fun x ↦ x.2.elim
    have hloc := (isLocalAtCoveringSieve_iff_coveringNerveRestriction G_B hG_B
      (s := (PEmpty.elim : PEmpty.{u + 1} → B)) (S := ∅) (fun _ _ _ h ↦ h.elim)
      (fun _ h ↦ h.elim) (fun V ↦ ⟨fun h ↦ h.elim, fun ⟨i, _⟩ ↦ i.elim⟩)).1
      (hG_B_sheaf ⊥ ∅ (fun _ _ _ h ↦ h.elim) (fun _ h ↦ h.elim) hcov_bot)
    let eBot : coveringNerveEval G_B (PEmpty.elim : PEmpty.{u + 1} → B) ≅ (Δ[0] : SSet.{u}) :=
      { hom := SSet.stdSimplex.isTerminalObj₀.from _
        inv :=
          { app n := ↾fun _ ↦
              { app V :=
                  { app m := ↾fun p ↦ (orderedSimplexEquiv m.unop p.1 0).1.elim
                    naturality _ _ _ := by
                      apply ConcreteCategory.hom_ext; intro p
                      exact (orderedSimplexEquiv _ p.1 0).1.elim }
                naturality _ _ _ := by
                  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
                  exact (orderedSimplexEquiv _ p.1 0).1.elim }
            naturality _ _ _ := by
              apply ConcreteCategory.hom_ext; intro _; apply NatTrans.ext; funext V
              apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
              exact (orderedSimplexEquiv _ p.1 0).1.elim }
        hom_inv_id := by
          apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
          apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
          apply ConcreteCategory.hom_ext; intro p
          exact (orderedSimplexEquiv _ p.1 0).1.elim
        inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have hterm : coveringNerveRestriction G_B (fun i : PEmpty.{u + 1} ↦ i.elim) ≫ eBot.hom =
        SSet.stdSimplex.isTerminalObj₀.from (G_B.obj (op ⊥)) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    have : IsIso eBot.hom := eBot.isIso_hom
    have hweq := simplicialGeometricWeakEquivalences.comp_mem _ _ hloc
      (simplicialGeometricWeakEquivalences.of_isIso eBot.hom)
    rwa [hterm] at hweq
  -- Step 3: Apply HTT Lemma 7.1.4.1 (`exists_cellularOrderedSimplexModel_of_orderTop`) to `G_B`.
  obtain ⟨M, hMsupp⟩ := exists_cellularOrderedSimplexModel_of_orderTop G_B hBot
  choose supp hsupp using hMsupp
  let SF : Bᵒᵖ ⥤ SSet.{u} := M.F' ⋙ SSet.toTop ⋙ TopCat.toSSet
  let SF'' : Bᵒᵖ ⥤ SSet.{u} := M.F'' ⋙ SSet.toTop ⋙ TopCat.toSSet
  let SG : Bᵒᵖ ⥤ SSet.{u} := G_B ⋙ SSet.toTop ⋙ TopCat.toSSet
  have hSF_kan : ∀ V, (SF.obj V).KanComplex := fun _ ↦ singularSet_kanComplex _
  have hSF''_kan : ∀ V, (SF''.obj V).KanComplex := fun _ ↦ singularSet_kanComplex _
  have hSG_kan : ∀ V, (SG.obj V).KanComplex := fun _ ↦ singularSet_kanComplex _
  -- Four pointwise weak equivalences of Kan-complex presheaves on `B`:
  -- `G_B —u_G→ SG ←w₁— SF'' —w₂→ SF —η→ Sing_X |M.F'|_X`.
  let u_G : G_B ⟶ SG := Functor.whiskerLeft G_B sSetTopAdj.unit
  have hu_G : ∀ V, simplicialGeometricWeakEquivalences (u_G.app V) := fun V ↦
    simplicialGeometricWeakEquivalences_unit (G_B.obj V)
  let w₁ : SF'' ⟶ SG := Functor.whiskerRight M.toF (SSet.toTop ⋙ TopCat.toSSet)
  have hw₁ : ∀ V, simplicialGeometricWeakEquivalences (w₁.app V) := fun V ↦ by
    let := kanQuillenModelCategory.{u}
    have hw : simplicialGeometricWeakEquivalences (M.toF.app V) :=
      (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 M.weakEquiv_toF V)
    exact (singular_map_weakEquivalence_iff (toTop.map (M.toF.app V))).2 hw
  let w₂ : SF'' ⟶ SF := Functor.whiskerRight M.toF' (SSet.toTop ⋙ TopCat.toSSet)
  have hw₂ : ∀ V, simplicialGeometricWeakEquivalences (w₂.app V) := fun V ↦ by
    let := kanQuillenModelCategory.{u}
    have hw : simplicialGeometricWeakEquivalences (M.toF'.app V) :=
      (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 M.weakEquiv_toF' V)
    exact (singular_map_weakEquivalence_iff (toTop.map (M.toF'.app V))).2 hw
  have hSF_sheaf : IsSimplicialPresheafSheaf (basisOpensCover (B := B)) SF :=
    (isSimplicialPresheafSheaf_of_weakEquiv hSF''_kan hSF_kan w₂ hw₂).1
      ((isSimplicialPresheafSheaf_of_weakEquiv hSF''_kan hSG_kan w₁ hw₁).2
        ((isSimplicialPresheafSheaf_of_weakEquiv hG_B hSG_kan u_G hu_G).1 hG_B_sheaf))
  -- Step 4: Apply HTT Lemma 7.1.4.2 (`isWeakEquivalence_singularToRelativeSingular`) to `M.F'`.
  let p : Over X := RelativeRealization.obj M.F'
  let η : SF ⟶ relativeSingularBasisPresheaf B p := singularToRelativeSingular M.ι supp hsupp
  have hη : ∀ V, simplicialGeometricWeakEquivalences (η.app V) := fun V ↦
    isWeakEquivalence_singularToRelativeSingular M.ι supp hsupp hSF_sheaf V.unop
  -- Step 5: Chain the 4 `AreHomotopic` links on `liftedParacompactOpens X`.
  have ha1 := areHomotopic_strictPresheafDiagram_of_weakEquiv (liftedParacompactOpensIso X)
    hG_B hSG_kan u_G hu_G
  have ha2 := areHomotopic_strictPresheafDiagram_of_weakEquiv (liftedParacompactOpensIso X)
    hSF''_kan hSG_kan w₁ hw₁
  have ha3 := areHomotopic_strictPresheafDiagram_of_weakEquiv (liftedParacompactOpensIso X)
    hSF''_kan hSF_kan w₂ hw₂
  have ha4 := areHomotopic_strictPresheafDiagram_of_weakEquiv (liftedParacompactOpensIso X)
    hSF_kan (relativeSingularBasisPresheaf_kan p) η hη
  have hchain : AreHomotopic
      (basisInclusion (liftedParacompactOpens X) ≫ sheafDiagram (sheafOfDiagram _ hs))
      (basisInclusion (liftedParacompactOpens X) ≫ sheafDiagram (relativeSingularSheaf p)) := by
    dsimp only [relativeSingularSheaf]
    rw [sheafDiagram_sheafOfDiagram, ← hG_B_diag,
      basisInclusion_comp_sheafDiagram_sheafOfBasis]
    exact ha1.trans (ha2.symm.trans (ha3.trans ha4))
  obtain ⟨iB⟩ := nonempty_iso_of_areHomotopic_basis (isBasis_liftedParacompactOpens X)
    hinf_lifted hchain
  exact ⟨p, ⟨iF ≪≫ iB⟩⟩

end Surjectivity

end
end RelativeSingularNotHypercomplete
end HigherToposTheory
