module

public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter6.ConnectiveTruncatedOrthogonality

import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.OrthogonalityPrecomposition
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.ArrowHomotopySmothering
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Connective and truncated morphisms as a factorization system

Let `C` be a quasicategory with the exactness properties `ConnectivityAmbient` of an ∞-topos.

* `ConnectivityAmbient.isOrthogonal_of_mem`: every `(n + 1)`-connective morphism is left orthogonal
  to every `n`-truncated morphism.
* `ConnectivityAmbient.isFactorizationSystem_of_exists`: if every morphism is the composition of an
  `(n + 1)`-connective morphism and an `n`-truncated one, then the two classes form a factorization
  system in the sense of [HTT Definition
  5.2.8.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=390). Every ∞-topos satisfies this
  hypothesis (`IsInfinityTopos.isFactorizationSystem_connective_truncated` in
  `Chapter7/InfinityToposConnectiveTruncatedFactorization.lean`), which gives [HTT Example
  5.2.8.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=391).

Two general facts are used.

* `isFactorizationSystem_of_isOrthogonal_of_exists`: in the definition of a factorization system the
  closure of the classes under retracts follows from orthogonality and the existence of
  factorizations, if the classes are stable under composition with equivalences.
* `isTruncatedMorphism_iff_of_homMk_comp_eq`: for a `k`-truncated morphism `g`, a morphism `f` is
  `k`-truncated if and only if `g ∘ f` is ([HTT Lemma
  5.5.6.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=513) for morphisms).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {C : SSet.{u}} [C.Quasicategory]

/-! ### Truncated morphisms and compositions -/

private theorem trivialKanFibrations_evaluation (v : coherentIso.{u} _⦋0⦌) :
    trivialKanFibrations (coherentIsoEvaluation C v) := by
  let c : (Δ[0] : SSet.{u}) ⟶ coherentIso := SSet.const v
  let : Mono c := stdSimplex.isTerminalObj₀.mono_from c
  let : ((ihom (Δ[0] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  have hc : coherentIsoEvaluation C v = (pre c).app C ≫ (pointIhomIso C).hom := by
    rw [← Category.id_comp ((pre c).app C ≫ (pointIhomIso C).hom)]
    rfl
  rw [hc]
  refine trivialKanFibrations.comp_mem _ _ ?_ (trivialKanFibrations.of_isIso _)
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨(categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono c C),
    (categoricalEquivalences_iff_pre c).1 (coherentIso_endpoint_categoricalEquivalence v) C⟩

private theorem isTruncatedMorphism_congr_of_areHomotopic {k : ℤ} {x y x' y' : C _⦋0⦌}
    {f : Edge x y} {g : Edge x' y'}
    (h : AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge)) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k g := by
  obtain ⟨a, h₀, h₁⟩ := (functionSpaceIsoClass_eq_iff_exists_coherentHomotopy _ _).1
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let : ((ihom coherentIso.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  let e := Edge.mk' (SSet.yonedaEquiv a)
  have key (v : coherentIso.{u} _⦋0⦌) := (isRightFibration_of_trivialKanFibrations
    (trivialKanFibrations_evaluation v)).isTruncatedMorphism_map_iff k e
  have he (v : coherentIso.{u} _⦋0⦌) : (e.map (coherentIsoEvaluation C v)).edge =
      SSet.yonedaEquiv (a ≫ coherentIsoEvaluation C v) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  refine (isTruncatedMorphism_iff_of_edge ?_).trans ((key coherentIso.x₀).symm.trans
    ((key coherentIso.x₁).trans (isTruncatedMorphism_iff_of_edge ?_)))
  · rw [he, h₀, Equiv.apply_symm_apply]
  · rw [he, h₁, Equiv.apply_symm_apply]

/-- **Truncated morphisms and compositions.** Let `h` be a composite of `f` and `g`, and let `g` be
`k`-truncated. Then `f` is `k`-truncated if and only if `h` is. This is
[HTT Lemma 5.5.6.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=513) for the slice over the
target of `g`. -/
theorem isTruncatedMorphism_iff_of_homMk_comp_eq {k : ℤ} {x y z : C _⦋0⦌} {f : Edge x y}
    {g : Edge y z} {h : Edge x z} (hfg : homMk f ≫ homMk g = homMk h)
    (hg : IsTruncatedMorphism k g) : IsTruncatedMorphism k f ↔ IsTruncatedMorphism k h := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨e, he⟩ := exists_edge_overcategoryVertex hfg
  rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory k h,
    isTruncatedObject_source_iff_isTruncatedMorphism
      ((isTruncatedMorphism_iff_isTruncatedObject_overcategory k g).1 hg) e,
    (isRightFibration_simplicialOvercategoryProjection _).isTruncatedMorphism_map_iff]
  exact (isTruncatedMorphism_congr_of_areHomotopic he).symm

/-! ### A criterion for factorization systems -/

/-- A morphism which is orthogonal to itself is an equivalence. -/
private theorem isEquivalenceEdge_of_isOrthogonal_self {p : (Δ[1] : SSet.{u}) ⟶ C}
    (hp : IsOrthogonal p p) : IsEquivalenceEdge p := by
  have h₀ : stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have h₁ : stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have h₂ : stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  obtain ⟨-, -, -, -, -, -, h⟩ := exists_retract_data_of_isOrthogonal
    (stdSimplex.σ (0 : Fin 2) ≫ p) (h := p) (by rw [← Category.assoc, h₁, Category.id_comp])
    (by rw [← Category.assoc, h₀, Category.id_comp]; exact hp)
  refine isEquivalenceEdge_of_isEdgeRetract h ?_
  rw [← Category.assoc, h₂, Category.assoc, delta_one_comp_eq_const_edgeSource]
  exact isIso_homMk_of_edge_eq (Edge.id (edgeSource p)) _ (by rw [yonedaEquiv_deg_const]; rfl)
    (by rw [HomotopyCategory.homMk_id]; infer_instance)

/-- **Factorization systems without retracts.** Let `SL` and `SR` be classes of morphisms such that
every morphism in `SL` is left orthogonal to every morphism in `SR` and every morphism is a morphism
in `SL` followed by one in `SR`. If `SL` and `SR` are stable under composition with equivalences on
the inner side, then they form a factorization system. The closure under retracts in
[HTT Definition 5.2.8.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=390) is automatic. -/
theorem isFactorizationSystem_of_isOrthogonal_of_exists {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (orth : ∀ {f g : (Δ[1] : SSet.{u}) ⟶ C}, f ∈ SL → g ∈ SR → IsOrthogonal f g)
    (fact : ∀ h : (Δ[1] : SSet.{u}) ⟶ C, ∃ σ : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ (1 : Fin 3) ≫ σ = h ∧ stdSimplex.δ (2 : Fin 3) ≫ σ ∈ SL ∧
        stdSimplex.δ (0 : Fin 3) ≫ σ ∈ SR)
    (left_comp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ (2 : Fin 3) ≫ σ ∈ SL →
      IsEquivalenceEdge (stdSimplex.δ (0 : Fin 3) ≫ σ) → stdSimplex.δ (1 : Fin 3) ≫ σ ∈ SL)
    (right_comp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ C, stdSimplex.δ (0 : Fin 3) ≫ σ ∈ SR →
      IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → stdSimplex.δ (1 : Fin 3) ≫ σ ∈ SR) :
    IsFactorizationSystem SL SR where
  left_retract {f' f} hr hf := by
    obtain ⟨σ, rfl, hσ₂, hσ₀⟩ := fact f'
    refine left_comp σ hσ₂ (isEquivalenceEdge_of_isOrthogonal_self ?_)
    exact (isOrthogonal_triangle_left_iff σ (orth hσ₂ hσ₀)).2
      (isOrthogonal_of_isEdgeRetract_left hr (orth hf hσ₀))
  right_retract {g' g} hr hg := by
    obtain ⟨σ, rfl, hσ₂, hσ₀⟩ := fact g'
    refine right_comp σ hσ₀ (isEquivalenceEdge_of_isOrthogonal_self ?_)
    exact (isOrthogonal_triangle_right_iff σ (orth hσ₂ hσ₀)).2
      (isOrthogonal_of_isEdgeRetract_right hr (orth hσ₂ hg))
  orthogonal := orth
  exists_factorization := fact

/-! ### The factorization system -/

/-- The `n`-connective morphisms of `C`, as a class of maps `Δ[1] ⟶ C`. -/
@[expose] def connectiveEdges (C : SSet.{u}) (n : WithBot (WithTop ℕ)) :
    Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  {f | IsNConnective n (Edge.mk' (SSet.yonedaEquiv f))}

/-- The `k`-truncated morphisms of `C`, as a class of maps `Δ[1] ⟶ C`. -/
@[expose] def truncatedEdges (C : SSet.{u}) [C.Quasicategory] (k : ℤ) :
    Set ((Δ[1] : SSet.{u}) ⟶ C) :=
  {f | IsTruncatedMorphism k (Edge.mk' (SSet.yonedaEquiv f))}

theorem yonedaEquiv_symm_edge_mem_connectiveEdges_iff {n : WithBot (WithTop ℕ)} {x y : C _⦋0⦌}
    (f : Edge x y) : SSet.yonedaEquiv.symm f.edge ∈ connectiveEdges C n ↔ IsNConnective n f :=
  isNConnective_iff_of_edge_eq (Equiv.apply_symm_apply _ _) n

theorem yonedaEquiv_symm_edge_mem_truncatedEdges_iff {k : ℤ} {x y : C _⦋0⦌}
    (f : Edge x y) : SSet.yonedaEquiv.symm f.edge ∈ truncatedEdges C k ↔ IsTruncatedMorphism k f :=
  isTruncatedMorphism_iff_of_edge (Equiv.apply_symm_apply _ _)

private theorem isIso_homMk_mk'_iff {f : (Δ[1] : SSet.{u}) ⟶ C} {x y : C _⦋0⦌} {e : Edge x y}
    (h : e.edge = SSet.yonedaEquiv f) : IsEquivalenceEdge f ↔ IsIso (homMk e) :=
  ⟨isIso_homMk_of_edge_eq _ _ h.symm, isIso_homMk_of_edge_eq _ _ h⟩

omit [C.Quasicategory] in
/-- A `2`-simplex as a composition of edges. -/
private theorem exists_edges (σ : (Δ[2] : SSet.{u}) ⟶ C) :
    ∃ (x y z : C _⦋0⦌) (f : Edge x y) (g : Edge y z) (h : Edge x z),
      homMk f ≫ homMk g = homMk h ∧ SSet.yonedaEquiv.symm f.edge = stdSimplex.δ (2 : Fin 3) ≫ σ ∧
        SSet.yonedaEquiv.symm g.edge = stdSimplex.δ (0 : Fin 3) ≫ σ ∧
          SSet.yonedaEquiv.symm h.edge = stdSimplex.δ (1 : Fin 3) ≫ σ := by
  let s := SSet.yonedaEquiv σ
  let f := Edge.mk' (C.δ 2 s)
  let g : Edge (C.δ 0 (C.δ 2 s)) (C.δ 0 (C.δ 0 s)) := Edge.mk (C.δ 0 s)
    (C.δ_comp_δ_apply (i := 0) (j := 1) (by decide) s).symm rfl
  let h : Edge (C.δ 1 (C.δ 2 s)) (C.δ 0 (C.δ 0 s)) := Edge.mk (C.δ 1 s)
    (C.δ_comp_δ_apply (i := 1) (j := 1) le_rfl s).symm
    (C.δ_comp_δ_apply (i := 0) (j := 0) le_rfl s)
  have e (i : Fin 3) : SSet.yonedaEquiv.symm (C.δ i s) = stdSimplex.δ i ≫ σ := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  exact ⟨_, _, _, f, g, h, HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk s rfl rfl rfl),
    e 2, e 0, e 1⟩

omit [C.Quasicategory] in
/-- The factorization of an edge in a factorization system. -/
theorem IsFactorizationSystem.exists_homMk_comp_eq {SL SR : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (F : IsFactorizationSystem SL SR) {x y : C _⦋0⦌} (f : Edge x y) :
    ∃ (z : C _⦋0⦌) (g : Edge x z) (p : Edge z y), homMk g ≫ homMk p = homMk f ∧
      SSet.yonedaEquiv.symm g.edge ∈ SL ∧ SSet.yonedaEquiv.symm p.edge ∈ SR := by
  obtain ⟨σ, h₁, h₂, h₀⟩ := F.exists_factorization (SSet.yonedaEquiv.symm f.edge)
  obtain ⟨x', z, y', g, p, h, hgp, e₂, e₀, e₁⟩ := exists_edges σ
  have he : h.edge = f.edge := SSet.yonedaEquiv.symm.injective (e₁.trans h₁)
  obtain rfl : x' = x := by rw [← h.src_eq, ← f.src_eq, he]
  obtain rfl : y' = y := by rw [← h.tgt_eq, ← f.tgt_eq, he]
  obtain rfl : h = f := Edge.ext he
  exact ⟨z, g, p, hgp, e₂ ▸ h₂, e₀ ▸ h₀⟩

namespace ConnectivityAmbient

/-- **HTT Example 5.2.8.16**, orthogonality. An `(n + 1)`-connective morphism is left orthogonal to
an `n`-truncated morphism. -/
theorem isOrthogonal_of_mem (hC : ConnectivityAmbient C) {n : ℤ} {f g : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : f ∈ connectiveEdges C (connectivityDegreeOfInt (n + 1))) (hg : g ∈ truncatedEdges C n) :
    IsOrthogonal f g := by
  let := quasicategory_simplicialOvercategory
    (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ C)
  refine (isOrthogonal_iff_forall_isIso_nativePrecomposition f g).2 fun l hl ↦ ?_
  have h := hC.isIso_nativePrecomposition_overcategory (n := n) (Edge.mk' (SSet.yonedaEquiv l))
    (w := edgeToOvercategoryVertex g) ?_ ?_
  · rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at h
  · subst hl
    exact (isNConnective_iff_of_edge_eq (SSet.yonedaEquiv_comp _ _) _).1 hf
  · have he : (overVertexEdgeStruct (edgeTarget g) (edgeToOvercategoryVertex g)).edge =
        SSet.yonedaEquiv g := by
      change SSet.yonedaEquiv (overVertexEdge _ _) = _
      exact congrArg _ (overcategoryVertexToEdge_edgeToOvercategoryVertex g)
    rw [← overcategoryVertex_overVertexEdgeStruct _ (edgeToOvercategoryVertex g),
      ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
    exact (isTruncatedMorphism_iff_of_edge he).2 hg

/-- A morphism which is `(n + 1)`-connective and `n`-truncated is an equivalence. -/
theorem isIso_homMk_of_isNConnective_of_isTruncatedMorphism (hC : ConnectivityAmbient C) {n : ℤ}
    {x y : C _⦋0⦌} {f : Edge x y} (hf : IsNConnective (connectivityDegreeOfInt (n + 1)) f)
    (hf' : IsTruncatedMorphism n f) : IsIso (homMk f) :=
  (isIso_homMk_mk'_iff (Equiv.apply_symm_apply _ _).symm).1
    (isEquivalenceEdge_of_isOrthogonal_self (hC.isOrthogonal_of_mem
      ((yonedaEquiv_symm_edge_mem_connectiveEdges_iff f).2 hf)
      ((yonedaEquiv_symm_edge_mem_truncatedEdges_iff f).2 hf')))

/-- **HTT Example 5.2.8.16** in a quasicategory with the exactness properties of an ∞-topos. Let
`n ≥ -2` and suppose that every morphism is the composition of an `(n + 1)`-connective morphism and
an `n`-truncated one. Then the two classes of morphisms form a factorization system. The hypothesis
holds in every ∞-topos, see `IsInfinityTopos.isFactorizationSystem_connective_truncated`. -/
theorem isFactorizationSystem_of_exists (hC : ConnectivityAmbient C) {n : ℤ} (hn : -2 ≤ n)
    (h : ∀ ⦃x y : C _⦋0⦌⦄ (f : Edge x y), ∃ (z : C _⦋0⦌) (g : Edge x z) (p : Edge z y),
      homMk g ≫ homMk p = homMk f ∧ IsNConnective (connectivityDegreeOfInt (n + 1)) g ∧
        IsTruncatedMorphism n p) :
    IsFactorizationSystem (connectiveEdges C (connectivityDegreeOfInt (n + 1)))
      (truncatedEdges C n) := by
  refine isFactorizationSystem_of_isOrthogonal_of_exists hC.isOrthogonal_of_mem (fun f ↦ ?_)
    (fun σ h₂ h₀ ↦ ?_) fun σ h₀ h₂ ↦ ?_
  · obtain ⟨z, g, p, hgp, hg, hp⟩ := h (Edge.mk' (SSet.yonedaEquiv f))
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq hgp
    refine ⟨SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_⟩
    · rw [t.δ_one_yonedaEquiv_symm, Edge.mk'_edge, Equiv.symm_apply_apply]
    · rwa [t.δ_two_yonedaEquiv_symm, yonedaEquiv_symm_edge_mem_connectiveEdges_iff]
    · rwa [t.δ_zero_yonedaEquiv_symm, yonedaEquiv_symm_edge_mem_truncatedEdges_iff]
  · obtain ⟨x, y, z, f, g, h, hfg, e₂, e₀, e₁⟩ := exists_edges σ
    rw [← e₂, yonedaEquiv_symm_edge_mem_connectiveEdges_iff] at h₂
    rw [← e₁, yonedaEquiv_symm_edge_mem_connectiveEdges_iff]
    rw [← e₀, isIso_homMk_mk'_iff (Equiv.apply_symm_apply _ _).symm] at h₀
    exact hC.isNConnective_comp hfg h₂ (isNConnective_of_isIso g h₀ _)
  · obtain ⟨x, y, z, f, g, h, hfg, e₂, e₀, e₁⟩ := exists_edges σ
    rw [← e₀, yonedaEquiv_symm_edge_mem_truncatedEdges_iff] at h₀
    rw [← e₁, yonedaEquiv_symm_edge_mem_truncatedEdges_iff]
    rw [← e₂, isIso_homMk_mk'_iff (Equiv.apply_symm_apply _ _).symm] at h₂
    exact (isTruncatedMorphism_iff_of_homMk_comp_eq hfg h₀).1
      (((isTruncatedMorphism_neg_two_iff_isIso f).2 h₂).mono hn)

end ConnectivityAmbient

end HigherToposTheory
