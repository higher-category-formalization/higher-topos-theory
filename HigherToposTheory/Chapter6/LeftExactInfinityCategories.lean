module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.HomotopySubcategories
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.NerveInnerFibrations
import HigherToposTheory.Chapter3.CatInfinityTriangles
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# The ∞-category `Cat_∞^lex` of small ∞-categories admitting finite limits

[HTT Definition 6.3.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=629)
(April 9, 2017, printed p. 611) defines the subcategory `Cat_∞^lex ⊆ Cat_∞` as follows:
1. A small ∞-category `C` belongs to `Cat_∞^lex` if and only if `C` admits finite limits.
2. Let `f : C ⟶ D` be a functor between small ∞-categories which admit finite limits.
   Then `f` is a morphism in `Cat_∞^lex` if and only if `f` preserves finite limits.

Following [HTT §1.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=62)
(printed p. 44), a subcategory of an ∞-category `C` is obtained by choosing a subcategory
`(hC)' ⊆ hC` of its homotopy category and forming the pullback of `N((hC)') ⟶ N(hC)` along the
unit `C ⟶ N(hC)` of the nerve-homotopy category adjunction.

## Construction and Main Statements

* `AdmitsFiniteLimits C`: abbreviation for `AdmitsFiniteColimits C.op`, shown equivalent to
  existence of limit vertices (`admitsFiniteLimits_iff_exists_isInfinityLimit`) and limit cones
  (`admitsFiniteLimits_iff_exists_isLimitDiagram`) for all finite simplicial diagrams, and
  invariant under categorical equivalences (`admitsFiniteLimits_iff_of_categoricalEquivalences`).
* `edgeFunctor`, `functorEdge`, `simplexEdgeFunctor`: the identification of edges of `Cat_∞`
  with functors between small ∞-categories, with `edgeFunctor_id`,
  `areHomotopic_edgeFunctor_of_compStruct`, and `homMk_eq_iff_areHomotopic_edgeFunctor`.
* `HCatInfinityLex` and `hCatInfinityLexIncl`: the ordinary subcategory of
  `catInfinity.HomotopyCategory` spanned by small ∞-categories admitting finite limits and
  homotopy classes represented by left exact (equivalently finite-limit-preserving) functors.
* `catInfinityLex : catInfinity.Subcomplex`: the simplicial subcomplex `Cat_∞^lex ⊆ Cat_∞` of
  simplices whose vertices admit finite limits and whose edges are left exact.
* `catInfinityLex_isPullback`, `catInfinityLexPullbackIso`, and
  `catInfinityLex_eq_homotopySubcategory`: `catInfinityLex` is canonically isomorphic over
  `catInfinity` to the HTT §1.2.11 pullback of `N(HCatInfinityLex) ⟶ N(hCat_∞)` along
  `nerveAdjunction.unit.app catInfinity`, and coincides as a simplicial subcomplex with
  `homotopySubcategory hCatInfinityLexIncl`.
* `innerFibration_catInfinityLex_ι` and `quasicategory_catInfinityLex`: the inclusion
  `Cat_∞^lex ↪ Cat_∞` is an inner fibration (by base change of `innerFibration_nerveMap`), so
  `Cat_∞^lex` is a quasicategory.
* `mem_catInfinityLex_obj_zero`, `vertex_mem_catInfinityLex_iff`, `mem_catInfinityLex_obj_one`,
  `edge_mem_catInfinityLex_iff`, `edge_mem_catInfinityLex_iff_preservesFiniteLimitDiagrams`,
  `mem_catInfinityLex_obj_iff_vertices_and_edges`, `id_edge_mem_catInfinityLex`,
  `compStruct_mem_catInfinityLex`, and `categoricalEquivalences_mem_catInfinityLex_iff`:
  exact vertex, edge, higher-simplex, and closure characterizations matching HTT Definition 6.3.4.3.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (edge_mem_equivalenceCore_iff_isIso_homMk
  exists_edge_of_homotopyCategory_hom quasicategory_op)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.LeftExactInfinityCategories

noncomputable section

private instance (C : SmallQuasicategory.{u}) : C.1.Quasicategory := C.2

private theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

/-! ### Finite limits and left exact functors -/

/-- A simplicial set `C` admits all finite limits when its opposite admits all finite colimits,
matching the Book convention throughout Chapters 6 and 7. -/
abbrev AdmitsFiniteLimits (C : SSet.{u}) : Prop :=
  AdmitsFiniteColimits C.op

/-- `AdmitsFiniteLimits C` is equivalent to the existence of a limit vertex in `C_{/p}` for every
diagram `p : K ⟶ C` indexed by a finite simplicial set `K`. -/
theorem admitsFiniteLimits_iff_exists_isInfinityLimit (C : SSet.{u}) :
    AdmitsFiniteLimits C ↔
      ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ c, IsInfinityLimit p c :=
  admitsFiniteColimits_op_iff_exists_isInfinityLimit

/-- `AdmitsFiniteLimits C` is equivalent to the existence of a limit diagram extending every
diagram `p : K ⟶ C` indexed by a finite simplicial set `K`. -/
theorem admitsFiniteLimits_iff_exists_isLimitDiagram (C : SSet.{u}) :
    AdmitsFiniteLimits C ↔
      ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
        ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
          simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = p ∧ IsLimitDiagram q := by
  rw [admitsFiniteLimits_iff_exists_isInfinityLimit]
  constructor
  · intro h K _ p
    obtain ⟨c, hc⟩ := h K p
    exact ⟨(simplicialOvercategoryVertexEquiv p c).val,
      (simplicialOvercategoryVertexEquiv p c).property,
      (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩
  · intro h K _ p
    obtain ⟨q, hq, hlim⟩ := h K p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hlim

/-- The identity functor on a quasicategory is left exact. -/
theorem isLeftExact_id (C : SSet.{u}) [C.Quasicategory] : IsLeftExact (𝟙 C) :=
  isLeftExact_of_isIso (𝟙 C)

/-- Composites of left exact functors are left exact (dual of HTT Proposition 5.3.2.4(1)). -/
theorem isLeftExact_comp {C D E : SSet.{u}} {f : C ⟶ D} {g : D ⟶ E}
    (hf : IsLeftExact f) (hg : IsLeftExact g) : IsLeftExact (f ≫ g) :=
  IsKappaLeftExact.comp hf hg

/-- Categorical equivalences between quasicategories are left exact
(dual of HTT Proposition 5.3.2.4(2)). -/
theorem isLeftExact_of_categoricalEquivalences {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : SSet.categoricalEquivalences f) : IsLeftExact f := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  change IsKappaLeftExact f Cardinal.aleph0.{u}
  rw [isKappaLeftExact_iff_op]
  exact isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
    ((SSet.categoricalEquivalences_op_iff f).2 hf)

/-- Homotopic functors out of a quasicategory admitting finite limits are left exact together. -/
theorem isLeftExact_iff_of_areHomotopic {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteLimits C) {f g : C ⟶ D} (h : AreHomotopic f g) :
    IsLeftExact f ↔ IsLeftExact g := by
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hC,
    isLeftExact_iff_preservesFiniteLimitDiagrams hC]
  exact forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun q ↦
    imp_congr_right fun _ ↦ isLimitDiagram_iff_of_areHomotopic (h.comp_left q)

private theorem mono_simplicialJoinInr (X Y : SSet.{u}) : Mono (simplicialJoinInr X Y) := by
  let E : SSet.{u} := ⊥_ SSet.{u}
  have : IsIso (simplicialJoinInr E Y) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Y
  have hinit : initial.to X =
      ((SSet.Subcomplex.isInitialBot (X := X)).uniqueUpToIso initialIsInitial).inv ≫
        (⊥ : X.Subcomplex).ι :=
    initialIsInitial.hom_ext _ _
  have : Mono (initial.to X) := by
    rw [hinit]
    exact @mono_comp _ _ _ _ _ _ inferInstance _ (Subcomplex.instMonoι _)
  have : Mono (simplicialJoinBifunctor.map (initial.to X ×ₘ 𝟙 Y)) :=
    simplicialJoin_map_mono (initial.to X) (𝟙 Y)
  have h : simplicialJoinInr E Y ≫ simplicialJoinBifunctor.map (initial.to X ×ₘ 𝟙 Y) =
      simplicialJoinInr X Y := by
    simpa [Category.id_comp] using simplicialJoinInr_naturality (initial.to X) (𝟙 Y)
  rw [← h]
  exact mono_comp _ _

private theorem exists_homotopic_extension_of_mono {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i] (q : B ⟶ C) {b : A ⟶ C} (h : AreHomotopic (i ≫ q) b) :
    ∃ q' : B ⟶ C, i ≫ q' = b ∧ AreHomotopic q q' := by
  let : SSet.coherentIso.{u}.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  obtain ⟨M, hM, hr⟩ := LeanFormalizations.Quasicategories.exists_coherentCylinder_extension_of_mono
    i q H h₀
  refine ⟨lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ M, ?_,
    (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨M, hM, rfl⟩⟩
  rw [← h₁, ← hr, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Existence of finite limits is invariant under categorical equivalences between
quasicategories. -/
theorem admitsFiniteLimits_iff_of_categoricalEquivalences {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} (hf : SSet.categoricalEquivalences f) :
    AdmitsFiniteLimits C ↔ AdmitsFiniteLimits D := by
  obtain ⟨g, hfg, hgf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
  have hfg' : AreHomotopic (f ≫ g) (𝟙 C) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfg
  have hgf' : AreHomotopic (g ≫ f) (𝟙 D) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf
  have transfer : ∀ {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
      {u : A ⟶ B} {v : B ⟶ A}, SSet.categoricalEquivalences u →
      AreHomotopic (v ≫ u) (𝟙 B) → AdmitsFiniteLimits A → AdmitsFiniteLimits B := by
    intro A B _ _ u v hu hvu hA
    rw [admitsFiniteLimits_iff_exists_isLimitDiagram] at hA ⊢
    intro K _ p
    obtain ⟨q, hq, hlim⟩ := hA K (p ≫ v)
    have hqu : IsLimitDiagram (q ≫ u) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences hu q).2 hlim
    have hbase : AreHomotopic (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ (q ≫ u)) p := by
      rw [← Category.assoc, hq, Category.assoc]
      exact (hvu.comp_left p).trans (by rw [Category.comp_id]; exact AreHomotopic.refl p)
    have : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) K) := mono_simplicialJoinInr _ _
    obtain ⟨q', hq', hqq'⟩ :=
      exists_homotopic_extension_of_mono (simplicialJoinInr (Δ[0] : SSet.{u}) K) (q ≫ u) hbase
    exact ⟨q', hq', (isLimitDiagram_iff_of_areHomotopic hqq').1 hqu⟩
  exact ⟨transfer hf hgf', transfer hg hfg'⟩

/-! ### Edges, triangles, and homotopies in `Cat_∞` -/

/-- Convert an edge `e : Edge x y` of `catInfinity` to a `CoherentNerveEdge` between the
corresponding small quasicategories. -/
@[expose] def edgeToCoherent {x y : catInfinity.{u} _⦋0⦌} (e : Edge x y) :
    CoherentNerveEdge (show catInfinitySimplicial.{u} from catInfinity.vertexEquiv x)
      (catInfinity.vertexEquiv y) :=
  ⟨SSet.yonedaEquiv.symm e.edge, by
    constructor
    · rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact congrArg catInfinity.vertexEquiv e.src_eq
    · rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact congrArg catInfinity.vertexEquiv e.tgt_eq⟩

/-- The functor `C ⟶ D` classified by an edge `e : Edge x y` of `catInfinity`. -/
@[expose] def edgeFunctor {x y : catInfinity.{u} _⦋0⦌} (e : Edge x y) :
    (catInfinity.vertexEquiv x).1 ⟶ (catInfinity.vertexEquiv y).1 :=
  catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y) (edgeToCoherent e)

/-- The functor classified by a 1-simplex `s : catInfinity _⦋1⦌`. -/
@[expose] def simplexEdgeFunctor (s : catInfinity.{u} _⦋1⦌) :
    (catInfinity.vertexEquiv (catInfinity.{u}.δ 1 s)).1 ⟶
      (catInfinity.vertexEquiv (catInfinity.{u}.δ 0 s)).1 :=
  edgeFunctor (Edge.mk' s)

private theorem isLeftExact_simplexEdgeFunctor_of_edge {x y : catInfinity.{u} _⦋0⦌}
    (e : Edge x y) :
    IsLeftExact (simplexEdgeFunctor e.edge) ↔ IsLeftExact (edgeFunctor e) := by
  rcases e with ⟨s, hs, ht⟩
  subst hs ht
  rfl

/-- The edge of `catInfinity` corresponding to a functor `f : C.1 ⟶ D.1` between small
quasicategories. -/
@[expose] def functorEdge {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    Edge (catInfinity.vertexEquiv.symm C) (catInfinity.vertexEquiv.symm D) :=
  Edge.mk (SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm f).val)
    (by
      apply catInfinity.vertexEquiv.injective
      rw [Equiv.apply_symm_apply]
      have h := ((catInfinity.edgeEquiv C D).symm f).property.1
      rw [← SSet.yonedaEquiv_naturality] at h
      exact h)
    (by
      apply catInfinity.vertexEquiv.injective
      rw [Equiv.apply_symm_apply]
      have h := ((catInfinity.edgeEquiv C D).symm f).property.2
      rw [← SSet.yonedaEquiv_naturality] at h
      exact h)

private theorem edgeFunctor_of_edgeEquiv_symm {x y : catInfinity.{u} _⦋0⦌}
    {C D : SmallQuasicategory.{u}} (hC : catInfinity.vertexEquiv x = C)
    (hD : catInfinity.vertexEquiv y = D) (e : Edge x y) (f : C.1 ⟶ D.1)
    (he : SSet.yonedaEquiv.symm e.edge = ((catInfinity.edgeEquiv C D).symm f).val) :
    edgeFunctor e = eqToHom (congrArg Subtype.val hC) ≫ f ≫ eqToHom (congrArg Subtype.val hD).symm := by
  subst hC hD
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change catInfinity.edgeEquiv _ _ (edgeToCoherent e) = f
  have hcoh : edgeToCoherent e = (catInfinity.edgeEquiv _ _).symm f := Subtype.ext he
  rw [hcoh, Equiv.apply_symm_apply]

/-- The functor recovered from `functorEdge f` is `f` (transported across
`vertexEquiv.apply_symm_apply`). -/
theorem edgeFunctor_functorEdge_eq {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    edgeFunctor (functorEdge f) =
      eqToHom (congrArg Subtype.val (catInfinity.vertexEquiv.apply_symm_apply C)) ≫
        f ≫ eqToHom (congrArg Subtype.val (catInfinity.vertexEquiv.apply_symm_apply D)).symm :=
  edgeFunctor_of_edgeEquiv_symm (catInfinity.vertexEquiv.apply_symm_apply C)
    (catInfinity.vertexEquiv.apply_symm_apply D) (functorEdge f) f
    (Equiv.symm_apply_apply _ _)

private theorem isLeftExact_eqToHom_conj_iff {A B C D : SSet.{u}}
    (hA : A = C) (hB : B = D) (f : C ⟶ D) :
    IsLeftExact (eqToHom hA ≫ f ≫ eqToHom hB.symm) ↔ IsLeftExact f := by
  subst hA hB
  simp

/-- The degenerate edge `Edge.id x` in `catInfinity` classifies the identity functor `𝟙 C`. -/
theorem edgeFunctor_id (x : catInfinity.{u} _⦋0⦌) :
    edgeFunctor (Edge.id x) = 𝟙 (catInfinity.vertexEquiv x).1 := by
  let C : SmallQuasicategory.{u} := catInfinity.vertexEquiv x
  let C' : catInfinitySimplicial.{u} := C
  change catInfinity.edgeEquiv C C (edgeToCoherent (Edge.id x)) = 𝟙 C.1
  apply (catInfinity.homVertexEquiv C C).symm.injective
  have hLHS : (catInfinity.homVertexEquiv C C).symm
      (catInfinity.edgeEquiv C C (edgeToCoherent (Edge.id x))) =
      coherentNerveEdgeEquiv C' C' (edgeToCoherent (Edge.id x)) :=
    (catInfinity.homVertexEquiv C C).symm_apply_apply _
  rw [hLHS]
  change coherentNerveEdgeEquiv C' C' (edgeToCoherent (Edge.id x)) =
    SSet.unitHomEquiv _ (catInfinity.homPointEquiv C C (𝟙 C.1))
  rw [catInfinity.homPointEquiv_id]
  have happ := coherentNerveEdgeEquiv_apply (C := catInfinitySimplicial.{u})
    (x := C') (y := C') (edgeToCoherent (Edge.id x))
  rw [happ]
  congr 1
  let p : (Δ[0] : SSet.{u + 1}) ⟶ catInfinity.{u} := SSet.yonedaEquiv.symm x
  have hedge : SSet.yonedaEquiv.symm (Edge.id x).edge =
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ p := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality]
    change catInfinity.{u}.σ 0 x = catInfinity.{u}.σ 0 (SSet.yonedaEquiv p)
    rw [Equiv.apply_symm_apply]
  have hF : SSet.yonedaEquiv (edgeToCoherent (Edge.id x)).val =
      (SimplicialThickening.functor (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap).comp
        SSet.{u + 1} (SSet.yonedaEquiv p) := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (Edge.id x).edge) = _
    rw [hedge]
    exact simplicialNerveHomSimplexEquiv_naturality
      (ForgetEnrichment SSet.{u + 1} SmallQuasicategory.{u}) (SimplexCategory.σ (0 : Fin 1)) p
  have hpath : coherentIntervalPathIso.{u + 1}.hom ≫
      (SimplicialThickening.functor
        (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap).map
        coherentIntervalSource coherentIntervalTarget =
      eId SSet.{u + 1} (SimplicialThickening.mk (ULift.up (0 : Fin 1))) := by
    have : Subsingleton (SimplicialThickening.Path
        (ULift.up (0 : Fin 1)) (ULift.up (0 : Fin 1))) :=
      SimplicialThickening.Path.subsingleton_of_forall_not_lt fun _ h₀ h₁ ↦
        (by decide : ∀ i : Fin 1, ¬ (0 < i ∧ i < 0)) _ ⟨h₀, h₁⟩
    ext d : 2
    ext s
    exact nerve.ext_of_isThin (C := SimplicialThickening.Path (ULift.up (0 : Fin 1))
      (ULift.up (0 : Fin 1))) (funext fun _ ↦ Subsingleton.elim _ _)
  have hobj₀ : (SSet.yonedaEquiv (edgeToCoherent (Edge.id x)).val).obj coherentIntervalSource = C' :=
    (coherentNerveEdge_source _).symm.trans (edgeToCoherent (Edge.id x)).property.1
  have hobj₁ : (SSet.yonedaEquiv (edgeToCoherent (Edge.id x)).val).obj coherentIntervalTarget = C' :=
    (coherentNerveEdge_target _).symm.trans (edgeToCoherent (Edge.id x)).property.2
  have hcast : ∀ (F : EnrichedFunctor SSet.{u + 1}
        (cosimplicialThickening.{u + 1}.obj ⦋1⦌) catInfinitySimplicial.{u})
      (_ : F = (SimplicialThickening.functor
        (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap).comp SSet.{u + 1}
        (SSet.yonedaEquiv p))
      (ho₀ : F.obj coherentIntervalSource = C') (ho₁ : F.obj coherentIntervalTarget = C'),
      coherentIntervalPathIso.hom ≫
        LeanFormalizations.Quasicategories.RightMappingComparison.homMap F ho₀ ho₁ =
      eId SSet.{u + 1} C' := by
    rintro F rfl ho₀ ho₁
    unfold LeanFormalizations.Quasicategories.RightMappingComparison.homMap
    have hstep :
        coherentIntervalPathIso.hom ≫
          ((SimplicialThickening.functor
            (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap).map
            coherentIntervalSource coherentIntervalTarget ≫
          (SSet.yonedaEquiv p).map (SimplicialThickening.mk (ULift.up (0 : Fin 1)))
            (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) =
          eId SSet.{u + 1}
            ((SSet.yonedaEquiv p).obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (SSet.yonedaEquiv p).map _ _) hpath).trans
          (EnrichedFunctor.map_id (SSet.yonedaEquiv p) _))
    have heid : ∀ {Q : SmallQuasicategory.{u}} (h₁ h₂ : Q = C'),
        eId SSet.{u + 1} Q ≫
          eqToHom (congrArg₂ (fun a b : SmallQuasicategory.{u} ↦ a ⟶[SSet.{u + 1}] b) h₁ h₂) =
        eId SSet.{u + 1} C' := by
      intro Q h₁ h₂
      subst h₁
      exact Category.comp_id _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eqToHom _) hstep).trans (heid ho₀ ho₁))
  exact hcast _ hF hobj₀ hobj₁

/-- On vertices, `simplicialULiftExpComparison` sends the lifted vertex of `f : C ⟶ D` to the
vertex of `uliftFunctor.map f`. -/
private theorem simplicialULiftExpComparison_app_vertex {C D : SSet.{u}} (f : C ⟶ D) :
    (simplicialULiftExpComparison.{u, u + 1} C D).app (op ⦋0⦌)
      (ULift.up (functionSpaceVertexEquiv C D f)) =
    SSet.unitHomEquiv ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C)).obj
      ((SSet.uliftFunctor.{u + 1, u}).obj D))
      (curry' ((SSet.uliftFunctor.{u + 1, u}).map f)) := by
  let F := SSet.uliftFunctor.{u + 1, u}
  let v : (𝟙_ SSet.{u}) ⟶ (ihom C).obj D := curry' f
  have hv : SSet.unitHomEquiv ((ihom C).obj D) v = functionSpaceVertexEquiv C D f := by
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, SSet.unitHomEquiv]
    rfl
  rw [← hv]
  have h1 : (SSet.unitHomEquiv ((ihom (F.obj C)).obj (F.obj D))).symm
      ((simplicialULiftExpComparison.{u, u + 1} C D).app (op ⦋0⦌)
        (ULift.up (SSet.unitHomEquiv ((ihom C).obj D) v))) =
      curry' (F.map f) := by
    apply uncurry_injective
    have hcomp : (SSet.unitHomEquiv ((ihom (F.obj C)).obj (F.obj D))).symm
        ((simplicialULiftExpComparison.{u, u + 1} C D).app (op ⦋0⦌)
          (ULift.up (SSet.unitHomEquiv ((ihom C).obj D) v))) =
        (Functor.LaxMonoidal.ε F) ≫ F.map v ≫ simplicialULiftExpComparison.{u, u + 1} C D := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hcomp, ← Category.assoc, uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
      ← Functor.map_comp, ← uncurry_eq]
    change (F.obj C ◁ Functor.LaxMonoidal.ε F) ≫
      Functor.LaxMonoidal.μ F C (𝟙_ SSet.{u}) ≫ F.map (uncurry (curry ((ρ_ C).hom ≫ f))) =
      uncurry (curry ((ρ_ (F.obj C)).hom ≫ F.map f))
    rw [uncurry_curry, uncurry_curry, Functor.map_comp,
      ← Category.assoc (Functor.LaxMonoidal.μ F C (𝟙_ SSet.{u})),
      ← Category.assoc (F.obj C ◁ Functor.LaxMonoidal.ε F),
      ← Functor.LaxMonoidal.right_unitality F C]
  exact (SSet.unitHomEquiv _).symm.injective
    ((Equiv.symm_apply_apply _ _).trans h1)

/-- The small-hom isomorphism `catInfinity.homIsoULiftEquivalenceCore` sends the vertex of a
functor `f` to `ULift.up ⟨functionSpaceVertexEquiv C.1 D.1 f, _⟩`. -/
private theorem homIsoULiftEquivalenceCore_app_vertex {C D : SmallQuasicategory.{u}}
    (f : C.1 ⟶ D.1) :
    ((ULift.down ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌)
      ((catInfinity.homVertexEquiv C D).symm f))).1) =
    functionSpaceVertexEquiv C.1 D.1 f := by
  have hcomp := congrArg (fun m ↦ m.app (op ⦋0⦌) ((catInfinity.homVertexEquiv C D).symm f))
    (catInfinity.homIsoULiftEquivalenceCore_hom_comp C D)
  rw [catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply] at hcomp
  have hinj : Function.Injective ((simplicialULiftExpComparison.{u, u + 1} C.1 D.1).app (op ⦋0⦌)) := by
    have := isIso_simplicialULiftExpComparison.{u, u + 1} C.1 D.1
    exact ((CategoryTheory.isIso_iff_bijective _).1
      ((NatTrans.isIso_iff_isIso_app _).1 this (op ⦋0⦌))).1
  have h2 := hinj (hcomp.trans (simplicialULiftExpComparison_app_vertex f).symm)
  exact congrArg ULift.down h2

private theorem isIso_homMk_ofEq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (e : Edge x y)
    (hx : x = x') (hy : y = y') (he : IsIso (HomotopyCategory.homMk e)) :
    IsIso (HomotopyCategory.homMk (e.ofEq hx hy)) := by
  subst hx hy
  exact he

/-- An edge in the hom Kan complex `C ⟶[SSet] D` of `catInfinitySimplicial` between the vertices
of `f` and `g` yields `AreHomotopic f g`. -/
private theorem areHomotopic_of_homEdge {C D : SmallQuasicategory.{u}} {f g : C.1 ⟶ D.1}
    (e : Edge ((catInfinity.homVertexEquiv C D).symm f) ((catInfinity.homVertexEquiv C D).symm g)) :
    AreHomotopic f g := by
  have : ((ihom C.1).obj D.1).Quasicategory := quasicategory_ihom _ _
  let v₀ := (catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌)
    ((catInfinity.homVertexEquiv C D).symm f)
  let v₁ := (catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌)
    ((catInfinity.homVertexEquiv C D).symm g)
  let e₁ : Edge v₀ v₁ := e.map (catInfinity.homIsoULiftEquivalenceCore C D).hom
  let e₂ : Edge (ULift.down v₀) (ULift.down v₁) :=
    Edge.mk (ULift.down e₁.edge) (congrArg ULift.down e₁.src_eq) (congrArg ULift.down e₁.tgt_eq)
  let e₃ : Edge (ULift.down v₀).1 (ULift.down v₁).1 :=
    e₂.map (equivalenceCore ((ihom C.1).obj D.1)).ι
  have hiso : IsIso (HomotopyCategory.homMk e₃) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk e₃).1 e₂.edge.2
  have hiso₄ : IsIso (HomotopyCategory.homMk
      (e₃.ofEq (homIsoULiftEquivalenceCore_app_vertex f) (homIsoULiftEquivalenceCore_app_vertex g))) :=
    isIso_homMk_ofEq e₃ (homIsoULiftEquivalenceCore_app_vertex f)
      (homIsoULiftEquivalenceCore_app_vertex g) hiso
  exact (areHomotopic_iff_nonempty_iso f g).2 ⟨@asIso _ _ _ _ _ hiso₄⟩

/-- Conversely, `AreHomotopic f g` yields an edge in the hom Kan complex `C ⟶[SSet] D` of
`catInfinitySimplicial` between the vertices of `f` and `g`. -/
private theorem exists_homEdge_of_areHomotopic {C D : SmallQuasicategory.{u}} {f g : C.1 ⟶ D.1}
    (h : AreHomotopic f g) :
    Nonempty (Edge ((catInfinity.homVertexEquiv C D).symm f)
      ((catInfinity.homVertexEquiv C D).symm g)) := by
  have : ((ihom C.1).obj D.1).Quasicategory := quasicategory_ihom _ _
  obtain ⟨iso⟩ := (areHomotopic_iff_nonempty_iso f g).1 h
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  have hiso : IsIso (HomotopyCategory.homMk e) := by rw [he]; exact Iso.isIso_hom iso
  have hmem : e.edge ∈ (equivalenceCore ((ihom C.1).obj D.1)).obj (op ⦋1⦌) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk e).2 hiso
  let τ : (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u}) _⦋1⦌ := ⟨e.edge, hmem⟩
  have hvf := homIsoULiftEquivalenceCore_app_vertex f
  have hvg := homIsoULiftEquivalenceCore_app_vertex g
  let v₀ : (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u}) _⦋0⦌ :=
    ULift.down ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌)
      ((catInfinity.homVertexEquiv C D).symm f))
  let v₁ : (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u}) _⦋0⦌ :=
    ULift.down ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌)
      ((catInfinity.homVertexEquiv C D).symm g))
  let e_core : Edge v₀ v₁ :=
    Edge.mk τ (Subtype.ext (e.src_eq.trans hvf.symm)) (Subtype.ext (e.tgt_eq.trans hvg.symm))
  let e_up : Edge ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌)
        ((catInfinity.homVertexEquiv C D).symm f))
      ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌)
        ((catInfinity.homVertexEquiv C D).symm g)) :=
    Edge.mk (ULift.up e_core.edge) (congrArg ULift.up e_core.src_eq)
      (congrArg ULift.up e_core.tgt_eq)
  let e_hom := (e_up.map (catInfinity.homIsoULiftEquivalenceCore C D).inv).ofEq
    (congrArg (fun m ↦ m.app (op ⦋0⦌) ((catInfinity.homVertexEquiv C D).symm f))
      (catInfinity.homIsoULiftEquivalenceCore C D).hom_inv_id)
    (congrArg (fun m ↦ m.app (op ⦋0⦌) ((catInfinity.homVertexEquiv C D).symm g))
      (catInfinity.homIsoULiftEquivalenceCore C D).hom_inv_id)
  exact ⟨e_hom⟩

private def toZero (k : SimplexCategory) : k ⟶ ⦋0⦌ :=
  SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩

/-- Map a simplex of `∂Δ[2]` into `X` along three compatible edges `e₁`, `e₂`, `e₃`. -/
private def boundaryTwoMapSimplex {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z)
    {k : SimplexCategory} (s : (∂Δ[2] : SSet.{u + 1}).obj (op k)) : X.obj (op k) := by
  classical
  let φ : Fin (k.len + 1) →o Fin 3 := SSet.stdSimplex.asOrderHom s.1
  exact if h2 : ∀ i, φ i ≠ 2 then
    let α : k ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if φ i = 0 then (0 : Fin 2) else 1, by
      intro a b hab
      have hfa := h2 a
      have hfb := h2 b
      have hm := φ.monotone hab
      rcases fin3_cases (φ a) with ha | ha | ha <;>
        rcases fin3_cases (φ b) with hb | hb | hb <;> simp_all⟩
    X.map α.op e₁.edge
  else if h0 : ∀ i, φ i ≠ 0 then
    let α : k ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if φ i = 1 then (0 : Fin 2) else 1, by
      intro a b hab
      have hfa := h0 a
      have hfb := h0 b
      have hm := φ.monotone hab
      rcases fin3_cases (φ a) with ha | ha | ha <;>
        rcases fin3_cases (φ b) with hb | hb | hb <;> simp_all⟩
    X.map α.op e₂.edge
  else
    let α : k ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if φ i = 0 then (0 : Fin 2) else 1, by
      intro a b hab
      have hm := φ.monotone hab
      have h1 : ∀ i, φ i ≠ 1 := by
        obtain ⟨m, hm'⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
        rcases fin3_cases m with rfl | rfl | rfl
        · exact absurd (fun i hi ↦ hm' ⟨i, hi⟩) h0
        · exact fun i hi ↦ hm' ⟨i, hi⟩
        · exact absurd (fun i hi ↦ hm' ⟨i, hi⟩) h2
      have hfa := h1 a
      have hfb := h1 b
      rcases fin3_cases (φ a) with ha | ha | ha <;>
        rcases fin3_cases (φ b) with hb | hb | hb <;> simp_all⟩
    X.map α.op e₃.edge

private theorem boundaryTwoMapSimplex_of_ne2 {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z)
    {k : SimplexCategory} (s : (∂Δ[2] : SSet.{u + 1}).obj (op k))
    (h2 : ∀ i, SSet.stdSimplex.asOrderHom s.1 i ≠ 2) (α : k ⟶ ⦋1⦌)
    (hα : ∀ i, α.toOrderHom i = if SSet.stdSimplex.asOrderHom s.1 i = 0 then 0 else 1) :
    boundaryTwoMapSimplex e₁ e₂ e₃ s = X.map α.op e₁.edge := by
  unfold boundaryTwoMapSimplex
  rw [dite_eq_left_of_eq_true (eq_true h2)]
  refine congrArg (fun m : k ⟶ ⦋1⦌ ↦ X.map m.op e₁.edge) ?_
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact (hα i).symm

private theorem boundaryTwoMapSimplex_of_ne0 {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z)
    {k : SimplexCategory} (s : (∂Δ[2] : SSet.{u + 1}).obj (op k))
    (h2 : ¬ ∀ i, SSet.stdSimplex.asOrderHom s.1 i ≠ 2)
    (h0 : ∀ i, SSet.stdSimplex.asOrderHom s.1 i ≠ 0) (α : k ⟶ ⦋1⦌)
    (hα : ∀ i, α.toOrderHom i = if SSet.stdSimplex.asOrderHom s.1 i = 1 then 0 else 1) :
    boundaryTwoMapSimplex e₁ e₂ e₃ s = X.map α.op e₂.edge := by
  unfold boundaryTwoMapSimplex
  rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_left_of_eq_true (eq_true h0)]
  refine congrArg (fun m : k ⟶ ⦋1⦌ ↦ X.map m.op e₂.edge) ?_
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact (hα i).symm

private theorem boundaryTwoMapSimplex_of_ne1 {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z)
    {k : SimplexCategory} (s : (∂Δ[2] : SSet.{u + 1}).obj (op k))
    (h2 : ¬ ∀ i, SSet.stdSimplex.asOrderHom s.1 i ≠ 2)
    (h0 : ¬ ∀ i, SSet.stdSimplex.asOrderHom s.1 i ≠ 0) (α : k ⟶ ⦋1⦌)
    (hα : ∀ i, α.toOrderHom i = if SSet.stdSimplex.asOrderHom s.1 i = 0 then 0 else 1) :
    boundaryTwoMapSimplex e₁ e₂ e₃ s = X.map α.op e₃.edge := by
  unfold boundaryTwoMapSimplex
  rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h0)]
  refine congrArg (fun m : k ⟶ ⦋1⦌ ↦ X.map m.op e₃.edge) ?_
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact (hα i).symm

private theorem boundaryTwoMapSimplex_const0 {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z)
    {k : SimplexCategory} (t : (∂Δ[2] : SSet.{u + 1}).obj (op k))
    (ht : ∀ i, SSet.stdSimplex.asOrderHom t.1 i = 0) :
    boundaryTwoMapSimplex e₁ e₂ e₃ t = X.map (toZero k).op x := by
  rw [boundaryTwoMapSimplex_of_ne2 e₁ e₂ e₃ t (fun i ↦ by rw [ht i]; decide)
    (toZero k ≫ SimplexCategory.δ (1 : Fin 2)) (fun i ↦ by simp [ht i]; rfl)]
  rw [op_comp, Functor.map_comp_apply]
  change X.map _ (X.δ 1 e₁.edge) = _
  rw [e₁.src_eq]

private theorem boundaryTwoMapSimplex_const1 {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z)
    {k : SimplexCategory} (t : (∂Δ[2] : SSet.{u + 1}).obj (op k))
    (ht : ∀ i, SSet.stdSimplex.asOrderHom t.1 i = 1) :
    boundaryTwoMapSimplex e₁ e₂ e₃ t = X.map (toZero k).op y := by
  rw [boundaryTwoMapSimplex_of_ne2 e₁ e₂ e₃ t (fun i ↦ by rw [ht i]; decide)
    (toZero k ≫ SimplexCategory.δ (0 : Fin 2)) (fun i ↦ by simp [ht i]; rfl)]
  rw [op_comp, Functor.map_comp_apply]
  change X.map _ (X.δ 0 e₁.edge) = _
  rw [e₁.tgt_eq]

private theorem boundaryTwoMapSimplex_const2 {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z)
    {k : SimplexCategory} (t : (∂Δ[2] : SSet.{u + 1}).obj (op k))
    (ht : ∀ i, SSet.stdSimplex.asOrderHom t.1 i = 2) :
    boundaryTwoMapSimplex e₁ e₂ e₃ t = X.map (toZero k).op z := by
  rw [boundaryTwoMapSimplex_of_ne0 e₁ e₂ e₃ t (fun h ↦ h 0 (ht 0))
    (fun i ↦ by rw [ht i]; decide)
    (toZero k ≫ SimplexCategory.δ (0 : Fin 2)) (fun i ↦ by simp [ht i]; rfl)]
  rw [op_comp, Functor.map_comp_apply]
  change X.map _ (X.δ 0 e₂.edge) = _
  rw [e₂.tgt_eq]

private theorem fin3_mono_ne2 {a b : Fin 3} (hab : a ≤ b) (ha : a ≠ 2) (hb : b ≠ 2) :
    (if a = 0 then (0 : Fin 2) else 1) ≤ (if b = 0 then (0 : Fin 2) else 1) := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem fin3_mono_ne0 {a b : Fin 3} (hab : a ≤ b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (if a = 1 then (0 : Fin 2) else 1) ≤ (if b = 1 then (0 : Fin 2) else 1) := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem fin3_mono_ne1 {a b : Fin 3} (hab : a ≤ b) (ha : a ≠ 1) (hb : b ≠ 1) :
    (if a = 0 then (0 : Fin 2) else 1) ≤ (if b = 0 then (0 : Fin 2) else 1) := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem fin3_eq1_of_ne0_ne2 {a : Fin 3} (h0 : a ≠ 0) (h2 : a ≠ 2) : a = 1 := by
  fin_cases a <;> simp_all

private theorem fin3_eq0_of_ne1_ne2 {a : Fin 3} (h1 : a ≠ 1) (h2 : a ≠ 2) : a = 0 := by
  fin_cases a <;> simp_all

private theorem fin3_eq2_of_ne0_ne1 {a : Fin 3} (h0 : a ≠ 0) (h1 : a ≠ 1) : a = 2 := by
  fin_cases a <;> simp_all

private theorem boundaryTwoMapSimplex_naturality {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z)
    {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') (s : (∂Δ[2] : SSet.{u + 1}).obj d) :
    boundaryTwoMapSimplex e₁ e₂ e₃ ((∂Δ[2] : SSet.{u + 1}).map f s) =
      X.map f (boundaryTwoMapSimplex e₁ e₂ e₃ s) := by
  let φ := SSet.stdSimplex.asOrderHom s.1
  let ψ := SSet.stdSimplex.asOrderHom ((∂Δ[2] : SSet.{u + 1}).map f s).1
  have hf : f = f.unop.op := (Quiver.Hom.op_unop f).symm
  by_cases h2 : ∀ i, φ i ≠ 2
  · let α : d.unop ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if φ i = 0 then (0 : Fin 2) else 1,
      fun a b hab ↦ fin3_mono_ne2 (φ.monotone hab) (h2 a) (h2 b)⟩
    rw [boundaryTwoMapSimplex_of_ne2 e₁ e₂ e₃ s h2 α (fun _ ↦ rfl)]
    rw [boundaryTwoMapSimplex_of_ne2 e₁ e₂ e₃ ((∂Δ[2] : SSet.{u + 1}).map f s)
      (fun i ↦ h2 (f.unop.toOrderHom i)) (f.unop ≫ α) (fun _ ↦ rfl)]
    rw [op_comp, Functor.map_comp_apply, Quiver.Hom.op_unop]
  · by_cases h0 : ∀ i, φ i ≠ 0
    · let α : d.unop ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if φ i = 1 then (0 : Fin 2) else 1,
        fun a b hab ↦ fin3_mono_ne0 (φ.monotone hab) (h0 a) (h0 b)⟩
      rw [boundaryTwoMapSimplex_of_ne0 e₁ e₂ e₃ s h2 h0 α (fun _ ↦ rfl)]
      by_cases h2' : ∀ i, ψ i ≠ 2
      · have hψ1 : ∀ i, ψ i = 1 := fun i ↦
          fin3_eq1_of_ne0_ne2 (h0 (f.unop.toOrderHom i)) (h2' i)
        rw [boundaryTwoMapSimplex_const1 e₁ e₂ e₃ _ hψ1, hf, ← Functor.map_comp_apply, ← op_comp]
        have hα : f.unop ≫ α = toZero d'.unop ≫ SimplexCategory.δ (1 : Fin 2) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          change (if ψ i = 1 then (0 : Fin 2) else 1) = 0; simp [hψ1 i]
        rw [hα, op_comp, Functor.map_comp_apply]
        change _ = X.map _ (X.δ 1 e₂.edge)
        rw [e₂.src_eq]
      · rw [boundaryTwoMapSimplex_of_ne0 e₁ e₂ e₃ ((∂Δ[2] : SSet.{u + 1}).map f s)
          h2' (fun i ↦ h0 (f.unop.toOrderHom i)) (f.unop ≫ α) (fun _ ↦ rfl)]
        rw [op_comp, Functor.map_comp_apply, Quiver.Hom.op_unop]
    · have h1 : ∀ i, φ i ≠ 1 := by
        obtain ⟨m, hm'⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
        rcases fin3_cases m with rfl | rfl | rfl
        · exact absurd (fun i hi ↦ hm' ⟨i, hi⟩) h0
        · exact fun i hi ↦ hm' ⟨i, hi⟩
        · exact absurd (fun i hi ↦ hm' ⟨i, hi⟩) h2
      let α : d.unop ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ if φ i = 0 then (0 : Fin 2) else 1,
        fun a b hab ↦ fin3_mono_ne1 (φ.monotone hab) (h1 a) (h1 b)⟩
      rw [boundaryTwoMapSimplex_of_ne1 e₁ e₂ e₃ s h2 h0 α (fun _ ↦ rfl)]
      by_cases h2' : ∀ i, ψ i ≠ 2
      · have hψ0 : ∀ i, ψ i = 0 := fun i ↦
          fin3_eq0_of_ne1_ne2 (h1 (f.unop.toOrderHom i)) (h2' i)
        rw [boundaryTwoMapSimplex_const0 e₁ e₂ e₃ _ hψ0, hf, ← Functor.map_comp_apply, ← op_comp]
        have hα : f.unop ≫ α = toZero d'.unop ≫ SimplexCategory.δ (1 : Fin 2) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          change (if ψ i = 0 then (0 : Fin 2) else 1) = 0; simp [hψ0 i]
        rw [hα, op_comp, Functor.map_comp_apply]
        change _ = X.map _ (X.δ 1 e₃.edge)
        rw [e₃.src_eq]
      · by_cases h0' : ∀ i, ψ i ≠ 0
        · have hψ2 : ∀ i, ψ i = 2 := fun i ↦
            fin3_eq2_of_ne0_ne1 (h0' i) (h1 (f.unop.toOrderHom i))
          rw [boundaryTwoMapSimplex_const2 e₁ e₂ e₃ _ hψ2, hf, ← Functor.map_comp_apply, ← op_comp]
          have hα : f.unop ≫ α = toZero d'.unop ≫ SimplexCategory.δ (0 : Fin 2) := by
            apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
            change (if ψ i = 0 then (0 : Fin 2) else 1) = 1; simp [hψ2 i]
          rw [hα, op_comp, Functor.map_comp_apply]
          change _ = X.map _ (X.δ 0 e₃.edge)
          rw [e₃.tgt_eq]
        · rw [boundaryTwoMapSimplex_of_ne1 e₁ e₂ e₃ ((∂Δ[2] : SSet.{u + 1}).map f s)
            h2' h0' (f.unop ≫ α) (fun _ ↦ rfl)]
          rw [op_comp, Functor.map_comp_apply, Quiver.Hom.op_unop]

/-- Build a triangle boundary `∂Δ[2] ⟶ X` from three compatible edges `e₁ : x → y`, `e₂ : y → z`,
and `e₃ : x → z`. -/
private def boundaryTwoOfEdges {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z) :
    (∂Δ[2] : SSet.{u + 1}) ⟶ X where
  app _ := TypeCat.ofHom (fun s ↦ boundaryTwoMapSimplex e₁ e₂ e₃ s)
  naturality {_ _} f := by
    apply ConcreteCategory.hom_ext
    intro s
    exact boundaryTwoMapSimplex_naturality e₁ e₂ e₃ f s

private theorem boundary_ι_asOrderHom (i : Fin 3) :
    SSet.stdSimplex.asOrderHom
      (((boundary.ι i : (Δ[1] : SSet.{u + 1}) ⟶ ∂Δ[2]).app (op ⦋1⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))).1) =
    (SimplexCategory.δ i).toOrderHom := by
  have h : (boundary.ι i : (Δ[1] : SSet.{u + 1}) ⟶ ∂Δ[2]) ≫ (boundary 2).ι =
      SSet.stdSimplex.map (SimplexCategory.δ i) := boundary.ι_ι i
  have h1 := congrArg (fun m ↦ m.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))) h
  change (((boundary.ι i : (Δ[1] : SSet.{u + 1}) ⟶ ∂Δ[2]).app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))).1) =
    (SSet.stdSimplex.map (SimplexCategory.δ i)).app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) at h1
  rw [h1]
  rfl

private theorem boundaryTwoOfEdges_face2 {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z) :
    boundary.ι 2 ≫ boundaryTwoOfEdges e₁ e₂ e₃ = SSet.yonedaEquiv.symm e₁.edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change boundaryTwoMapSimplex e₁ e₂ e₃
    ((boundary.ι (2 : Fin 3)).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) = e₁.edge
  have hord := boundary_ι_asOrderHom.{u} 2
  rw [boundaryTwoMapSimplex_of_ne2 e₁ e₂ e₃ _ (fun i ↦ by rw [hord]; fin_cases i <;> decide)
    (𝟙 ⦋1⦌) (fun i ↦ by rw [hord]; fin_cases i <;> decide)]
  rw [op_id, CategoryTheory.Functor.map_id]; rfl

private theorem boundaryTwoOfEdges_face0 {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z) :
    boundary.ι 0 ≫ boundaryTwoOfEdges e₁ e₂ e₃ = SSet.yonedaEquiv.symm e₂.edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change boundaryTwoMapSimplex e₁ e₂ e₃
    ((boundary.ι (0 : Fin 3)).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) = e₂.edge
  have hord := boundary_ι_asOrderHom.{u} 0
  rw [boundaryTwoMapSimplex_of_ne0 e₁ e₂ e₃ _
    (fun h ↦ by have h1 := h 1; rw [hord] at h1; exact h1 (by decide))
    (fun i ↦ by rw [hord]; fin_cases i <;> decide)
    (𝟙 ⦋1⦌) (fun i ↦ by rw [hord]; fin_cases i <;> decide)]
  rw [op_id, CategoryTheory.Functor.map_id]; rfl

private theorem boundaryTwoOfEdges_face1 {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z) :
    boundary.ι 1 ≫ boundaryTwoOfEdges e₁ e₂ e₃ = SSet.yonedaEquiv.symm e₃.edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change boundaryTwoMapSimplex e₁ e₂ e₃
    ((boundary.ι (1 : Fin 3)).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) = e₃.edge
  have hord := boundary_ι_asOrderHom.{u} 1
  rw [boundaryTwoMapSimplex_of_ne1 e₁ e₂ e₃ _
    (fun h ↦ by have h1 := h 1; rw [hord] at h1; exact h1 (by decide))
    (fun h ↦ by have h1 := h 0; rw [hord] at h1; exact h1 (by decide))
    (𝟙 ⦋1⦌) (fun i ↦ by rw [hord]; fin_cases i <;> decide)]
  rw [op_id, CategoryTheory.Functor.map_id]; rfl

/-- In any 2-simplex (composition triangle) of `catInfinity` with faces `e₁`, `e₂`, `e₃`,
the functor of the long edge `e₃` is homotopic to the composite `edgeFunctor e₁ ≫ edgeFunctor e₂`. -/
theorem areHomotopic_edgeFunctor_of_compStruct {x y z : catInfinity.{u} _⦋0⦌}
    {e₁ : Edge x y} {e₂ : Edge y z} {e₃ : Edge x z}
    (t : Edge.CompStruct e₁ e₂ e₃) :
    AreHomotopic (edgeFunctor e₃) (edgeFunctor e₁ ≫ edgeFunctor e₂) := by
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} := SSet.yonedaEquiv.symm t.simplex
  let b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} := (boundary 2).ι ≫ σ
  have hface (i : Fin 3) (e : catInfinity.{u} _⦋1⦌)
      (he : catInfinity.{u}.δ i t.simplex = e) :
      boundary.ι i ≫ b = SSet.yonedaEquiv.symm e := by
    change boundary.ι i ≫ (boundary 2).ι ≫ σ = SSet.yonedaEquiv.symm e
    rw [← Category.assoc, boundary.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ σ) = e
    rw [← SSet.yonedaEquiv_naturality]
    exact (congrArg (catInfinity.{u}.δ i) (Equiv.apply_symm_apply _ _)).trans he
  have h2 : boundary.ι 2 ≫ b =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv y)).symm
        (edgeFunctor e₁)).val := by
    rw [edgeFunctor, Equiv.symm_apply_apply]
    exact hface 2 e₁.edge t.d₂
  have h0 : boundary.ι 0 ≫ b =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv y) (catInfinity.vertexEquiv z)).symm
        (edgeFunctor e₂)).val := by
    rw [edgeFunctor, Equiv.symm_apply_apply]
    exact hface 0 e₂.edge t.d₀
  have h1 : boundary.ι 1 ≫ b =
      ((catInfinity.edgeEquiv (catInfinity.vertexEquiv x) (catInfinity.vertexEquiv z)).symm
        (edgeFunctor e₃)).val := by
    rw [edgeFunctor, Equiv.symm_apply_apply]
    exact hface 1 e₃.edge t.d₁
  exact areHomotopic_of_homEdge (catInfinity.twoSimplexEquiv b h2 h0 h1 ⟨σ, rfl⟩)

/-- Two parallel edges of `catInfinity` represent the same morphism in `catInfinity.HomotopyCategory`
if and only if their classified functors are homotopic (`AreHomotopic`). -/
theorem homMk_eq_iff_areHomotopic_edgeFunctor {x y : catInfinity.{u} _⦋0⦌} (e₁ e₂ : Edge x y) :
    HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂ ↔
      AreHomotopic (edgeFunctor e₁) (edgeFunctor e₂) := by
  constructor
  · intro h
    have h₂ : (homotopyCategoryIsoEdgeHomotopyCategory catInfinity.{u}).hom.toFunctor.map
          (HomotopyCategory.homMk e₁) =
        (homotopyCategoryIsoEdgeHomotopyCategory catInfinity.{u}).hom.toFunctor.map
          (HomotopyCategory.homMk e₂) :=
      congrArg (homotopyCategoryIsoEdgeHomotopyCategory catInfinity.{u}).hom.toFunctor.map h
    rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
      homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at h₂
    have ht : TargetHomotopic e₁ e₂ := Quotient.exact h₂
    obtain ⟨t⟩ := ht
    have hcomp := areHomotopic_edgeFunctor_of_compStruct t
    rw [edgeFunctor_id, Category.comp_id] at hcomp
    exact hcomp.symm
  · intro h
    let C := catInfinity.vertexEquiv x
    let D := catInfinity.vertexEquiv y
    let e_hom : Edge ((catInfinity.homVertexEquiv C D).symm (edgeFunctor e₂))
        ((catInfinity.homVertexEquiv C D).symm (edgeFunctor e₁ ≫ edgeFunctor (Edge.id y))) := by
      rw [edgeFunctor_id, Category.comp_id]
      exact (exists_homEdge_of_areHomotopic h.symm).some
    let b : (∂Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} := boundaryTwoOfEdges e₁ (Edge.id y) e₂
    have hb2 : boundary.ι 2 ≫ b = ((catInfinity.edgeEquiv C D).symm (edgeFunctor e₁)).val := by
      rw [boundaryTwoOfEdges_face2, edgeFunctor, Equiv.symm_apply_apply]; rfl
    have hb0 : boundary.ι 0 ≫ b = ((catInfinity.edgeEquiv D D).symm (edgeFunctor (Edge.id y))).val := by
      rw [boundaryTwoOfEdges_face0, edgeFunctor, Equiv.symm_apply_apply]; rfl
    have hb1 : boundary.ι 1 ≫ b = ((catInfinity.edgeEquiv C D).symm (edgeFunctor e₂)).val := by
      rw [boundaryTwoOfEdges_face1, edgeFunctor, Equiv.symm_apply_apply]; rfl
    let σ := (catInfinity.twoSimplexEquiv b hb2 hb0 hb1).symm e_hom
    let σ₀ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u} := σ.1
    have hσb : (boundary 2).ι ≫ σ₀ = b := σ.2
    have hd (i : Fin 3) : catInfinity.{u}.δ i (SSet.yonedaEquiv σ₀) =
        SSet.yonedaEquiv (boundary.ι i ≫ b) := by
      change catInfinity.{u}.map (SimplexCategory.δ i).op (SSet.yonedaEquiv σ₀) = _
      rw [SSet.yonedaEquiv_naturality]
      congr 1
      rw [← hσb, ← Category.assoc, boundary.ι_ι]
      rfl
    have ht : Edge.CompStruct e₁ (Edge.id y) e₂ :=
      Edge.CompStruct.mk (SSet.yonedaEquiv σ₀)
        ((hd 2).trans (by rw [boundaryTwoOfEdges_face2]; exact Equiv.apply_symm_apply _ _))
        ((hd 0).trans (by rw [boundaryTwoOfEdges_face0]; exact Equiv.apply_symm_apply _ _))
        ((hd 1).trans (by rw [boundaryTwoOfEdges_face1]; exact Equiv.apply_symm_apply _ _))
    rw [← HomotopyCategory.homMk_comp_homMk ht, HomotopyCategory.homMk_id, Category.comp_id]

/-- Parallel edges representing the same morphism in `catInfinity.HomotopyCategory` have left exact
functors together when the source admits finite limits. -/
theorem isLeftExact_edgeFunctor_iff_of_homMk_eq {x y : catInfinity.{u} _⦋0⦌}
    (hx : AdmitsFiniteLimits (catInfinity.vertexEquiv x).1) {e₁ e₂ : Edge x y}
    (h : HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂) :
    IsLeftExact (edgeFunctor e₁) ↔ IsLeftExact (edgeFunctor e₂) :=
  isLeftExact_iff_of_areHomotopic hx ((homMk_eq_iff_areHomotopic_edgeFunctor e₁ e₂).1 h)

/-- In any composition triangle of `catInfinity` whose source admits finite limits, if the two
short edges are left exact then so is the long edge. -/
theorem isLeftExact_edgeFunctor_of_compStruct {x y z : catInfinity.{u} _⦋0⦌}
    (hx : AdmitsFiniteLimits (catInfinity.vertexEquiv x).1)
    {e₁ : Edge x y} {e₂ : Edge y z} {e₃ : Edge x z}
    (t : Edge.CompStruct e₁ e₂ e₃)
    (h₁ : IsLeftExact (edgeFunctor e₁)) (h₂ : IsLeftExact (edgeFunctor e₂)) :
    IsLeftExact (edgeFunctor e₃) :=
  (isLeftExact_iff_of_areHomotopic hx (areHomotopic_edgeFunctor_of_compStruct t)).2
    (isLeftExact_comp h₁ h₂)

/-! ### The ordinary subcategory `h(Cat_∞^lex) ⊆ hCat_∞` (HTT §1.2.11) -/

/-- Objects of the ordinary subcategory `(hCat_∞)^lex ⊆ hCat_∞`: vertices of `Cat_∞` whose
underlying small ∞-category admits finite limits. -/
structure HCatInfinityLex : Type (u + 1) where
  /-- The underlying vertex of `Cat_∞`. -/
  vertex : catInfinity.{u} _⦋0⦌
  /-- The small ∞-category admits all finite limits. -/
  admitsFiniteLimits : AdmitsFiniteLimits (catInfinity.vertexEquiv vertex).1

attribute [ext] HCatInfinityLex

/-- Morphisms in `(hCat_∞)^lex`: morphisms in `hCat_∞` whose representing edges in `Cat_∞` are
left exact functors. -/
instance : Category.{u + 1} HCatInfinityLex.{u} where
  Hom X Y :=
    { α : HomotopyCategory.mk X.vertex ⟶ HomotopyCategory.mk Y.vertex //
      ∀ (e : Edge X.vertex Y.vertex), HomotopyCategory.homMk e = α → IsLeftExact (edgeFunctor e) }
  id X :=
    ⟨𝟙 (HomotopyCategory.mk X.vertex), fun e he ↦ by
      have hid : HomotopyCategory.homMk (Edge.id X.vertex) = HomotopyCategory.homMk e := by
        rw [HomotopyCategory.homMk_id, he]
      refine (isLeftExact_edgeFunctor_iff_of_homMk_eq X.admitsFiniteLimits hid).1 ?_
      rw [edgeFunctor_id]
      exact isLeftExact_id _⟩
  comp {X Y Z} α β :=
    ⟨α.1 ≫ β.1, fun e₃ he₃ ↦ by
      obtain ⟨e₁, he₁⟩ := exists_edge_of_homotopyCategory_hom α.1
      obtain ⟨e₂, he₂⟩ := exists_edge_of_homotopyCategory_hom β.1
      have h₁ : IsLeftExact (edgeFunctor e₁) := α.2 e₁ he₁
      have h₂ : IsLeftExact (edgeFunctor e₂) := β.2 e₂ he₂
      let t := e₁.compStruct e₂
      have hcomp_eq : HomotopyCategory.homMk (e₁.comp e₂) = HomotopyCategory.homMk e₃ :=
        (HomotopyCategory.homMk_comp_homMk t).symm.trans
          ((congrArg₂ (· ≫ ·) he₁ he₂).trans he₃.symm)
      exact (isLeftExact_edgeFunctor_iff_of_homMk_eq X.admitsFiniteLimits hcomp_eq).1
        (isLeftExact_edgeFunctor_of_compStruct X.admitsFiniteLimits t h₁ h₂)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- A morphism `α : mk X.vertex ⟶ mk Y.vertex` in `hCat_∞` lies in `(hCat_∞)^lex` if and only if
*some* representing edge is left exact (equivalently, *every* representing edge is left exact). -/
theorem mem_hCatInfinityLex_hom_iff_exists {X Y : HCatInfinityLex.{u}}
    (α : HomotopyCategory.mk X.vertex ⟶ HomotopyCategory.mk Y.vertex) :
    (∀ (e : Edge X.vertex Y.vertex), HomotopyCategory.homMk e = α → IsLeftExact (edgeFunctor e)) ↔
      ∃ (e : Edge X.vertex Y.vertex), HomotopyCategory.homMk e = α ∧ IsLeftExact (edgeFunctor e) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom α
    exact ⟨e, he, h e he⟩
  · rintro ⟨e, he, hlex⟩ e' he'
    exact (isLeftExact_edgeFunctor_iff_of_homMk_eq X.admitsFiniteLimits (he.trans he'.symm)).1 hlex

/-- The inclusion functor `(hCat_∞)^lex ⥤ hCat_∞`. -/
@[expose] def hCatInfinityLexIncl : HCatInfinityLex.{u} ⥤ catInfinity.{u}.HomotopyCategory where
  obj X := HomotopyCategory.mk X.vertex
  map α := α.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion `(hCat_∞)^lex ⥤ hCat_∞` is injective on objects. -/
theorem hCatInfinityLexIncl_obj_injective : Function.Injective hCatInfinityLexIncl.{u}.obj :=
  fun _ _ h ↦ HCatInfinityLex.ext (congrArg HomotopyCategory.objEquiv h)

/-- The inclusion `(hCat_∞)^lex ⥤ hCat_∞` is faithful. -/
instance : hCatInfinityLexIncl.{u}.Faithful where
  map_injective h := Subtype.ext h

/-- The nerve of the subcategory inclusion `N((hCat_∞)^lex) ⟶ N(hCat_∞)`. -/
@[expose] def hCatInfinityLexNerveIncl :
    nerve HCatInfinityLex.{u} ⟶ nerve catInfinity.{u}.HomotopyCategory :=
  nerveMap hCatInfinityLexIncl.{u}

private theorem hCatInfinityLexNerveIncl_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective (hCatInfinityLexNerveIncl.{u}.app d) := by
  intro x y h
  change x ⋙ hCatInfinityLexIncl.{u} = y ⋙ hCatInfinityLexIncl.{u} at h
  refine CategoryTheory.Functor.ext (fun i ↦
    hCatInfinityLexIncl_obj_injective (CategoryTheory.Functor.congr_obj h i)) ?_
  intro i j f
  apply hCatInfinityLexIncl.{u}.map_injective
  have w := CategoryTheory.Functor.congr_hom h f
  change hCatInfinityLexIncl.{u}.map (x.map f) =
    eqToHom (CategoryTheory.Functor.congr_obj h i) ≫
    hCatInfinityLexIncl.{u}.map (y.map f) ≫
    eqToHom (CategoryTheory.Functor.congr_obj h j).symm at w
  simpa only [Functor.map_comp, eqToHom_map] using w

/-- `N((hCat_∞)^lex) ⟶ N(hCat_∞)` is a monomorphism of simplicial sets. -/
instance : Mono hCatInfinityLexNerveIncl.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  exact (mono_iff_injective _).2 (hCatInfinityLexNerveIncl_app_injective d)

/-- `N((hCat_∞)^lex) ⟶ N(hCat_∞)` is an inner fibration (as the nerve of an ordinary functor). -/
theorem innerFibration_hCatInfinityLexNerveIncl :
    SSet.InnerFibration hCatInfinityLexNerveIncl.{u} :=
  innerFibration_nerveMap hCatInfinityLexIncl.{u}

/-! ### Low-degree unit calculations for `nerveAdjunction.unit` -/

private theorem nerveAdjunction_unit_obj_at {S : SSet.{u + 1}} {d : SimplexCategoryᵒᵖ}
    (x : S.obj d) (i : Fin (d.unop.len + 1)) :
    ((nerveAdjunction.unit.app S).app d x).obj i =
      HomotopyCategory.mk (S.map (SimplexCategory.const ⦋0⦌ d.unop i).op x) := by
  have h := congrArg nerveEquiv
    ((nerveAdjunction.unit.app S).naturality_apply (SimplexCategory.const ⦋0⦌ d.unop i).op x)
  exact h.symm.trans (nerveAdjunction_unit_vertex _)

private theorem subsingleton_hom_deltaOne (a b : (Δ[1] : SSet.{u + 1}).HomotopyCategory) :
    Subsingleton (a ⟶ b) := by
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
  congr 1
  apply Edge.ext
  refine stdSimplex.ext _ _ fun j ↦ ?_
  match j with
  | 0 => exact congrArg (fun v : (Δ[1] : SSet.{u + 1}) _⦋0⦌ ↦ v 0) (e.src_eq.trans e'.src_eq.symm)
  | 1 => exact congrArg (fun v : (Δ[1] : SSet.{u + 1}) _⦋0⦌ ↦ v 0) (e.tgt_eq.trans e'.tgt_eq.symm)

private theorem nerveAdjunction_unit_edge_at {S : SSet.{u + 1}} (s : S _⦋1⦌) :
    (nerveAdjunction.unit.app S).app (op ⦋1⦌) s =
      ComposableArrows.mk₁ (HomotopyCategory.homMk (Edge.mk' s)) := by
  let ι : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let p : (Δ[1] : SSet.{u + 1}) ⟶ S := SSet.yonedaEquiv.symm s
  have hp : p.app _ ι = s := SSet.yonedaEquiv_symm_app_id s
  have hΔ : (nerveAdjunction.unit.app (Δ[1] : SSet.{u + 1})).app (op ⦋1⦌) ι =
      ComposableArrows.mk₁ (HomotopyCategory.homMk (Edge.mk' ι)) := by
    have := subsingleton_hom_deltaOne.{u}
    refine ComposableArrows.ext₁ ?_ ?_ (Subsingleton.elim _ _)
    · refine (nerveAdjunction_unit_obj_at ι 0).trans ?_
      rw [← SimplexCategory.δ_one_eq_const]; rfl
    · refine (nerveAdjunction_unit_obj_at ι 1).trans ?_
      rw [← SimplexCategory.δ_zero_eq_const]; rfl
  have nat : (nerveAdjunction.unit.app S).app (op ⦋1⦌) (p.app _ ι) =
      (nerveMap (SSet.mapHomotopyCategory p)).app (op ⦋1⦌)
        ((nerveAdjunction.unit.app (Δ[1] : SSet.{u + 1})).app (op ⦋1⦌) ι) :=
    ConcreteCategory.congr_hom (congr_app (nerveAdjunction.unit.naturality p) (op ⦋1⦌)) ι
  rw [hp, hΔ, nerveMap_app_mk₁, SSet.mapHomotopyCategory_map_homMk] at nat
  rw [nat]
  apply ComposableArrows.arrowEquiv.injective
  exact Truncated.HomotopyCategory.congr_arrowMk_homMk ((Edge.mk' ι).map p).toTruncated
    (Edge.mk' s).toTruncated hp

/-- The order-preserving map `⦋1⦌ ⟶ d` sending `0 ↦ i` and `1 ↦ j` for `i ≤ j`. -/
@[expose] def edgeOp {d : SimplexCategory} {i j : Fin (d.len + 1)} (hij : i ≤ j) : ⦋1⦌ ⟶ d :=
  SimplexCategory.Hom.mk ⟨fun k ↦ if k = 0 then i else j, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

private theorem edgeOp_zero {d : SimplexCategory} {i j : Fin (d.len + 1)} (hij : i ≤ j) :
    (SimplexCategory.δ (1 : Fin 2)) ≫ edgeOp hij = SimplexCategory.const ⦋0⦌ d i := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k; rfl

private theorem edgeOp_one {d : SimplexCategory} {i j : Fin (d.len + 1)} (hij : i ≤ j) :
    (SimplexCategory.δ (0 : Fin 2)) ≫ edgeOp hij = SimplexCategory.const ⦋0⦌ d j := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k; rfl

private theorem edgeOp_src_vertex {S : SSet.{u + 1}} {d : SimplexCategoryᵒᵖ} (σ : S.obj d)
    {i j : Fin (d.unop.len + 1)} (hij : i ≤ j) :
    S.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ = S.δ 1 (S.map (edgeOp hij).op σ) := by
  change _ = S.map (SimplexCategory.δ (1 : Fin 2)).op (S.map (edgeOp hij).op σ)
  rw [← Functor.map_comp_apply, ← op_comp, edgeOp_zero]

private theorem edgeOp_tgt_vertex {S : SSet.{u + 1}} {d : SimplexCategoryᵒᵖ} (σ : S.obj d)
    {i j : Fin (d.unop.len + 1)} (hij : i ≤ j) :
    S.map (SimplexCategory.const ⦋0⦌ d.unop j).op σ = S.δ 0 (S.map (edgeOp hij).op σ) := by
  change _ = S.map (SimplexCategory.δ (0 : Fin 2)).op (S.map (edgeOp hij).op σ)
  rw [← Functor.map_comp_apply, ← op_comp, edgeOp_one]

private theorem nerveAdjunction_unit_map_eq {S : SSet.{u + 1}} {d : SimplexCategoryᵒᵖ}
    (σ : S.obj d) {i j : Fin (d.unop.len + 1)} (hij : i ≤ j) :
    ∃ (h₀ : ((nerveAdjunction.unit.app S).app d σ).obj i =
        HomotopyCategory.mk (S.δ 1 (S.map (edgeOp hij).op σ)))
      (h₁ : ((nerveAdjunction.unit.app S).app d σ).obj j =
        HomotopyCategory.mk (S.δ 0 (S.map (edgeOp hij).op σ))),
      ((nerveAdjunction.unit.app S).app d σ).map (homOfLE hij) =
        eqToHom h₀ ≫ HomotopyCategory.homMk (Edge.mk' (S.map (edgeOp hij).op σ)) ≫
          eqToHom h₁.symm := by
  have hnat := (nerveAdjunction.unit.app S).naturality_apply (edgeOp hij).op σ
  have h1 := nerveAdjunction_unit_edge_at (S.map (edgeOp hij).op σ)
  have heq : (nerve S.HomotopyCategory).map (edgeOp hij).op
      ((nerveAdjunction.unit.app S).app d σ) =
      ComposableArrows.mk₁ (HomotopyCategory.homMk (Edge.mk' (S.map (edgeOp hij).op σ))) :=
    hnat.symm.trans h1
  have hmap := CategoryTheory.Functor.congr_hom heq (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hlhs : ((nerve S.HomotopyCategory).map (edgeOp hij).op
        ((nerveAdjunction.unit.app S).app d σ)).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
      ((nerveAdjunction.unit.app S).app d σ).map (homOfLE hij) := rfl
  have hrhs : (ComposableArrows.mk₁ (HomotopyCategory.homMk
        (Edge.mk' (S.map (edgeOp hij).op σ)))).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
      HomotopyCategory.homMk (Edge.mk' (S.map (edgeOp hij).op σ)) := by
    simp [ComposableArrows.mk₁]
  rw [hlhs, hrhs] at hmap
  exact ⟨(nerveAdjunction_unit_obj_at σ i).trans (congrArg HomotopyCategory.mk (edgeOp_src_vertex σ hij)),
    (nerveAdjunction_unit_obj_at σ j).trans (congrArg HomotopyCategory.mk (edgeOp_tgt_vertex σ hij)),
    hmap⟩

private theorem homMk_ofEq_eq {X : SSet.{u + 1}} {x y x' y' : X _⦋0⦌}
    (e : Edge x y) (hx : x = x') (hy : y = y') :
    HomotopyCategory.homMk (e.ofEq hx hy) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
        HomotopyCategory.homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hx hy
  have h : e.ofEq rfl rfl = e := Edge.ext rfl
  rw [h]
  simp

/-! ### HTT Definition 6.3.4.3: `Cat_∞^lex ⊆ Cat_∞` -/

/-- **HTT Definition 6.3.4.3.** The subcategory `Cat_∞^lex ⊆ Cat_∞` of small ∞-categories that
admit finite limits and left exact (finite-limit-preserving) functors between them, defined as a
simplicial subcomplex of `catInfinity`. -/
@[expose] def catInfinityLex : catInfinity.{u}.Subcomplex where
  obj d :=
    { σ | (∀ v : ⦋0⦌ ⟶ d.unop,
            AdmitsFiniteLimits (catInfinity.vertexEquiv (catInfinity.{u}.map v.op σ)).1) ∧
          (∀ e : ⦋1⦌ ⟶ d.unop,
            IsLeftExact (simplexEdgeFunctor (catInfinity.{u}.map e.op σ))) }
  map f := by
    rintro σ ⟨hv, he⟩
    refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
    · rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp]
      exact hv (v ≫ f.unop)
    · rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop f, ← op_comp]
      exact he (e ≫ f.unop)

/-- Exact simplex membership criterion for `catInfinityLex`. -/
theorem mem_catInfinityLex_obj {d : SimplexCategoryᵒᵖ} (σ : catInfinity.{u}.obj d) :
    σ ∈ catInfinityLex.{u}.obj d ↔
      (∀ v : ⦋0⦌ ⟶ d.unop,
        AdmitsFiniteLimits (catInfinity.vertexEquiv (catInfinity.{u}.map v.op σ)).1) ∧
      (∀ e : ⦋1⦌ ⟶ d.unop,
        IsLeftExact (simplexEdgeFunctor (catInfinity.{u}.map e.op σ))) :=
  Iff.rfl

/-- The HTT §1.2.11 pullback defining `Cat_∞^lex` as the subcategory of `Cat_∞` spanned by
`(hCat_∞)^lex ⊆ hCat_∞`. -/
@[expose] def catInfinityLexPullback : SSet.{u + 1} :=
  pullback (nerveAdjunction.unit.app catInfinity.{u}) hCatInfinityLexNerveIncl.{u}

private theorem hCatInfinityLex_eqToHom_val {X Y : HCatInfinityLex.{u}} (h : X = Y) :
    (eqToHom h).1 =
      eqToHom (congrArg (fun Z : HCatInfinityLex.{u} ↦ HomotopyCategory.mk Z.vertex) h) := by
  cases h; rfl

private theorem functor_eq_of_comp_hCatInfinityLexIncl {J : Type*} [Category J]
    {F G : J ⥤ HCatInfinityLex.{u}}
    (h : F ⋙ hCatInfinityLexIncl.{u} = G ⋙ hCatInfinityLexIncl.{u}) : F = G := by
  have hobj : ∀ i : J, F.obj i = G.obj i :=
    fun i ↦ hCatInfinityLexIncl_obj_injective (CategoryTheory.Functor.congr_obj h i)
  refine CategoryTheory.Functor.ext hobj ?_
  intro i j f
  apply Subtype.ext
  have hmap := CategoryTheory.Functor.congr_hom h f
  change (F.map f).1 = eqToHom _ ≫ (G.map f).1 ≫ eqToHom _ at hmap
  change (F.map f).1 = (eqToHom (hobj i)).1 ≫ (G.map f).1 ≫ (eqToHom (hobj j).symm).1
  rw [hCatInfinityLex_eqToHom_val, hCatInfinityLex_eqToHom_val]
  exact hmap

private def catInfinityLexNerveLiftApp (d : SimplexCategoryᵒᵖ)
    (σ : (catInfinityLex.{u} : SSet.{u + 1}).obj d) :
    ComposableArrows HCatInfinityLex.{u} d.unop.len where
  obj i :=
    ⟨catInfinity.{u}.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ.1,
      σ.2.1 (SimplexCategory.const ⦋0⦌ d.unop i)⟩
  map {i j} hij :=
    let hle : i ≤ j := leOfHom hij
    let e₀ : Edge (catInfinity.{u}.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ.1)
        (catInfinity.{u}.map (SimplexCategory.const ⦋0⦌ d.unop j).op σ.1) :=
      (Edge.mk' (catInfinity.{u}.map (edgeOp hle).op σ.1)).ofEq
        (edgeOp_src_vertex σ.1 hle).symm (edgeOp_tgt_vertex σ.1 hle).symm
    ⟨HomotopyCategory.homMk e₀, fun e he ↦
      (isLeftExact_edgeFunctor_iff_of_homMk_eq (σ.2.1 _) he.symm).1
        ((isLeftExact_simplexEdgeFunctor_of_edge e₀).1 (σ.2.2 (edgeOp hle)))⟩
  map_id i := by
    apply Subtype.ext
    have hle : i ≤ i := le_rfl
    have hα : edgeOp hle =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ d.unop i := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k <;> rfl
    have hEdge : (Edge.mk' (catInfinity.{u}.map (edgeOp hle).op σ.1)).ofEq
        (edgeOp_src_vertex σ.1 hle).symm (edgeOp_tgt_vertex σ.1 hle).symm =
        Edge.id (catInfinity.{u}.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ.1) := by
      apply Edge.ext
      change catInfinity.{u}.map (edgeOp hle).op σ.1 = _
      rw [hα, op_comp, Functor.map_comp_apply]
      rfl
    change HomotopyCategory.homMk _ = 𝟙 _
    rw [hEdge, HomotopyCategory.homMk_id]
  map_comp {i j k} hij hjk := by
    apply Subtype.ext
    have h1 : i ≤ j := leOfHom hij
    have h2 : j ≤ k := leOfHom hjk
    have h3 : i ≤ k := h1.trans h2
    obtain ⟨hi₁, hj₁, hm₁⟩ := nerveAdjunction_unit_map_eq σ.1 h1
    obtain ⟨hj₂, hk₂, hm₂⟩ := nerveAdjunction_unit_map_eq σ.1 h2
    obtain ⟨hi₃, hk₃, hm₃⟩ := nerveAdjunction_unit_map_eq σ.1 h3
    have hcomp := ((nerveAdjunction.unit.app catInfinity.{u}).app d σ.1).map_comp
      (homOfLE h1) (homOfLE h2)
    have hle_eq : homOfLE h1 ≫ homOfLE h2 = homOfLE h3 := Subsingleton.elim _ _
    rw [hle_eq, hm₃, hm₁, hm₂] at hcomp
    change HomotopyCategory.homMk _ = HomotopyCategory.homMk _ ≫ HomotopyCategory.homMk _
    rw [homMk_ofEq_eq, homMk_ofEq_eq, homMk_ofEq_eq]
    have hcancel := congrArg (fun m ↦
      eqToHom (nerveAdjunction_unit_obj_at σ.1 i).symm ≫ m ≫
        eqToHom (nerveAdjunction_unit_obj_at σ.1 k)) hcomp
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at hcancel ⊢
    exact hcancel

private theorem eqToHom_sandwich {C : Type*} [Category C]
    {a b c d e f : C} (h1 : a = b) (h2 : b = c) (g : c ⟶ d) (h3 : d = e) (h4 : e = f)
    (h12 : a = c) (h34 : d = f) :
    eqToHom h12 ≫ g ≫ eqToHom h34 =
      eqToHom h1 ≫ (eqToHom h2 ≫ g ≫ eqToHom h3) ≫ eqToHom h4 := by
  subst h1 h2 h3 h4; simp

private theorem catInfinityLexNerveLiftApp_comp_incl (d : SimplexCategoryᵒᵖ)
    (σ : (catInfinityLex.{u} : SSet.{u + 1}).obj d) :
    ((nerveAdjunction.unit.app catInfinity.{u}).app d σ.1 :
      ComposableArrows catInfinity.{u}.HomotopyCategory d.unop.len) =
      catInfinityLexNerveLiftApp.{u} d σ ⋙ hCatInfinityLexIncl.{u} := by
  refine CategoryTheory.Functor.ext (fun i ↦ nerveAdjunction_unit_obj_at σ.1 i) ?_
  intro i j hij
  have hle : i ≤ j := leOfHom hij
  have hsub : hij = homOfLE hle := Subsingleton.elim _ _
  obtain ⟨h₀, h₁, hmap⟩ := nerveAdjunction_unit_map_eq σ.1 hle
  change ((nerveAdjunction.unit.app catInfinity.{u}).app d σ.1).map hij =
    eqToHom _ ≫ HomotopyCategory.homMk _ ≫ eqToHom _
  refine (congrArg (((nerveAdjunction.unit.app catInfinity.{u}).app d σ.1).map) hsub).trans ?_
  refine hmap.trans ?_
  refine Eq.trans ?_
    (congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) (homMk_ofEq_eq _ _ _).symm)
  exact eqToHom_sandwich _ _ _ _ _ _ _

/-- The canonical map `Cat_∞^lex ⟶ N((hCat_∞)^lex)` lifting the homotopy-category unit on
`Cat_∞^lex`. -/
def catInfinityLexNerveLift :
    (catInfinityLex.{u} : SSet.{u + 1}) ⟶ nerve HCatInfinityLex.{u} where
  app d := TypeCat.ofHom (catInfinityLexNerveLiftApp.{u} d)
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply functor_eq_of_comp_hCatInfinityLexIncl
    have h1 :
        catInfinityLexNerveLiftApp.{u} e ((catInfinityLex.{u} : SSet.{u + 1}).map f σ) ⋙
          hCatInfinityLexIncl.{u} =
        ((nerveAdjunction.unit.app catInfinity.{u}).app e (catInfinity.{u}.map f σ.1) :
          ComposableArrows catInfinity.{u}.HomotopyCategory e.unop.len) :=
      (catInfinityLexNerveLiftApp_comp_incl.{u} e
        ((catInfinityLex.{u} : SSet.{u + 1}).map f σ)).symm
    have hnat :
        ((nerveAdjunction.unit.app catInfinity.{u}).app e (catInfinity.{u}.map f σ.1) :
          ComposableArrows catInfinity.{u}.HomotopyCategory e.unop.len) =
        (nerve catInfinity.{u}.HomotopyCategory).map f
          ((nerveAdjunction.unit.app catInfinity.{u}).app d σ.1) :=
      congrArg (fun m ↦ m σ.1) ((nerveAdjunction.unit.app catInfinity.{u}).naturality f)
    have h2 :
        (nerve catInfinity.{u}.HomotopyCategory).map f
          ((nerveAdjunction.unit.app catInfinity.{u}).app d σ.1) =
        (nerve catInfinity.{u}.HomotopyCategory).map f
          (hCatInfinityLexNerveIncl.{u}.app d (catInfinityLexNerveLiftApp.{u} d σ)) :=
      congrArg ((nerve catInfinity.{u}.HomotopyCategory).map f)
        (catInfinityLexNerveLiftApp_comp_incl.{u} d σ)
    have hnat' :
        (nerve catInfinity.{u}.HomotopyCategory).map f
          (hCatInfinityLexNerveIncl.{u}.app d (catInfinityLexNerveLiftApp.{u} d σ)) =
        ((nerve HCatInfinityLex.{u}).map f (catInfinityLexNerveLiftApp.{u} d σ)) ⋙
          hCatInfinityLexIncl.{u} :=
      (congrArg (fun m ↦ m (catInfinityLexNerveLiftApp.{u} d σ))
        (hCatInfinityLexNerveIncl.{u}.naturality f)).symm
    exact h1.trans (hnat.trans (h2.trans hnat'))

private theorem catInfinityLexNerveLift_comm :
    catInfinityLex.{u}.ι ≫ nerveAdjunction.unit.app catInfinity.{u} =
      catInfinityLexNerveLift.{u} ≫ hCatInfinityLexNerveIncl.{u} := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro σ
  exact catInfinityLexNerveLiftApp_comp_incl.{u} d σ

/-- **HTT §1.2.11 pullback characterization:** `Cat_∞^lex ↪ Cat_∞` is the pullback of
`N((hCat_∞)^lex) ⟶ N(hCat_∞)` along `nerveAdjunction.unit.app catInfinity`. -/
theorem catInfinityLex_isPullback :
    IsPullback catInfinityLex.{u}.ι catInfinityLexNerveLift.{u}
      (nerveAdjunction.unit.app catInfinity.{u}) hCatInfinityLexNerveIncl.{u} := by
  let η : catInfinity.{u} ⟶ nerve catInfinity.{u}.HomotopyCategory :=
    nerveAdjunction.unit.app catInfinity.{u}
  let liftCone : ∀ s : PullbackCone η hCatInfinityLexNerveIncl.{u},
      s.pt ⟶ (catInfinityLex.{u} : SSet.{u + 1}) :=
    fun s ↦ SSet.Subcomplex.lift s.fst (by
      rintro d _ ⟨x, rfl⟩
      have hcond : η.app d (s.fst.app d x) =
          hCatInfinityLexNerveIncl.{u}.app d (s.snd.app d x) :=
        congrArg (fun f : s.pt ⟶ nerve catInfinity.{u}.HomotopyCategory ↦ f.app d x) s.condition
      have hobj_eq (i : Fin (d.unop.len + 1)) :
          catInfinity.{u}.map (SimplexCategory.const ⦋0⦌ d.unop i).op (s.fst.app d x) =
            ((s.snd.app d x).obj i).vertex := by
        have h := CategoryTheory.Functor.congr_obj hcond i
        change ((nerveAdjunction.unit.app catInfinity.{u}).app d (s.fst.app d x)).obj i = _ at h
        rw [nerveAdjunction_unit_obj_at] at h
        exact congrArg HomotopyCategory.objEquiv h
      constructor
      · intro v
        have hv_eq : v = SimplexCategory.const ⦋0⦌ d.unop (v.toOrderHom 0) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k; rfl
        rw [hv_eq, hobj_eq (v.toOrderHom 0)]
        exact ((s.snd.app d x).obj (v.toOrderHom 0)).admitsFiniteLimits
      · intro α
        let i : Fin (d.unop.len + 1) := α.toOrderHom 0
        let j : Fin (d.unop.len + 1) := α.toOrderHom 1
        have hij : i ≤ j := α.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
        have hα : α = edgeOp hij := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k <;> rfl
        rw [hα]
        obtain ⟨h₀, h₁, hmap⟩ := nerveAdjunction_unit_map_eq (s.fst.app d x) hij
        have hmap_snd := CategoryTheory.Functor.congr_hom hcond (homOfLE hij)
        let mor : ((s.snd.app d x).obj i) ⟶ ((s.snd.app d x).obj j) :=
          (s.snd.app d x).map (homOfLE hij)
        have heq_src : catInfinity.{u}.δ 1 (catInfinity.{u}.map (edgeOp hij).op (s.fst.app d x)) =
            ((s.snd.app d x).obj i).vertex :=
          (edgeOp_src_vertex (s.fst.app d x) hij).symm.trans (hobj_eq i)
        have heq_tgt : catInfinity.{u}.δ 0 (catInfinity.{u}.map (edgeOp hij).op (s.fst.app d x)) =
            ((s.snd.app d x).obj j).vertex :=
          (edgeOp_tgt_vertex (s.fst.app d x) hij).symm.trans (hobj_eq j)
        let e : Edge ((s.snd.app d x).obj i).vertex ((s.snd.app d x).obj j).vertex :=
          (Edge.mk' (catInfinity.{u}.map (edgeOp hij).op (s.fst.app d x))).ofEq heq_src heq_tgt
        have he_hom : HomotopyCategory.homMk e = mor.1 := by
          rw [homMk_ofEq_eq]
          have h1 : eqToHom (CategoryTheory.Functor.congr_obj hcond i).symm ≫
              (η.app d (s.fst.app d x)).map (homOfLE hij) ≫
              eqToHom (CategoryTheory.Functor.congr_obj hcond j) = mor.1 := by
            rw [hmap_snd]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
            rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
            rfl
          have hmap' : (η.app d (s.fst.app d x)).map (homOfLE hij) =
              eqToHom h₀ ≫ HomotopyCategory.homMk
                (Edge.mk' (catInfinity.{u}.map (edgeOp hij).op (s.fst.app d x))) ≫
                eqToHom h₁.symm := hmap
          rw [← h1, hmap']
          simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
          rfl
        exact (isLeftExact_simplexEdgeFunctor_of_edge e).2 (mor.2 e he_hom))
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (f := η) (g := hCatInfinityLexNerveIncl.{u})
    catInfinityLexNerveLift_comm liftCone (fun s ↦ SSet.Subcomplex.lift_ι s.fst _) ?_ ?_)
  · intro s
    apply (cancel_mono hCatInfinityLexNerveIncl.{u}).mp
    calc
      (liftCone s ≫ catInfinityLexNerveLift.{u}) ≫ hCatInfinityLexNerveIncl.{u} =
          liftCone s ≫ (catInfinityLexNerveLift.{u} ≫ hCatInfinityLexNerveIncl.{u}) :=
        Category.assoc _ _ _
      _ = liftCone s ≫ (catInfinityLex.{u}.ι ≫ η) :=
        congrArg (liftCone s ≫ ·) catInfinityLexNerveLift_comm.symm
      _ = (liftCone s ≫ catInfinityLex.{u}.ι) ≫ η := (Category.assoc _ _ _).symm
      _ = s.fst ≫ η := congrArg (· ≫ η) (SSet.Subcomplex.lift_ι s.fst _)
      _ = s.snd ≫ hCatInfinityLexNerveIncl.{u} := s.condition
  · intro s m hm _
    exact (cancel_mono catInfinityLex.{u}.ι).mp (hm.trans (SSet.Subcomplex.lift_ι _ _).symm)

/-- `Cat_∞^lex` is canonically isomorphic to the HTT §1.2.11 pullback of `N((hCat_∞)^lex) ⟶ N(hCat_∞)`. -/
@[expose] def catInfinityLexPullbackIso :
    (catInfinityLex.{u} : SSet.{u + 1}) ≅ catInfinityLexPullback.{u} :=
  catInfinityLex_isPullback.isoPullback

/-- The pullback isomorphism commutes with the inclusion into `Cat_∞`. -/
@[reassoc (attr := simp)]
theorem catInfinityLexPullbackIso_hom_fst :
    catInfinityLexPullbackIso.{u}.hom ≫
        pullback.fst (nerveAdjunction.unit.app catInfinity.{u}) hCatInfinityLexNerveIncl.{u} =
      catInfinityLex.{u}.ι :=
  catInfinityLex_isPullback.isoPullback_hom_fst

/-- `Cat_∞^lex` coincides as a simplicial subcomplex with the generic HTT §1.2.11
`homotopySubcategory` construction applied to `hCatInfinityLexIncl`. -/
theorem catInfinityLex_eq_homotopySubcategory :
    catInfinityLex.{u} = homotopySubcategory hCatInfinityLexIncl.{u} := by
  let e := catInfinityLexPullbackIso.{u} ≪≫
    (homotopySubcategoryIsoPullback hCatInfinityLexIncl.{u} hCatInfinityLexIncl_obj_injective).symm
  have he : e.hom ≫ (homotopySubcategory hCatInfinityLexIncl.{u}).ι = catInfinityLex.{u}.ι := by
    let e₁ := catInfinityLexPullbackIso.{u}
    let e₂ := homotopySubcategoryIsoPullback hCatInfinityLexIncl.{u}
      hCatInfinityLexIncl_obj_injective
    have h₂ : e₂.inv ≫ (homotopySubcategory hCatInfinityLexIncl.{u}).ι =
        pullback.fst (nerveAdjunction.unit.app catInfinity.{u}) hCatInfinityLexNerveIncl.{u} :=
      (congrArg (e₂.inv ≫ ·)
        (homotopySubcategoryIsoPullback_hom_fst hCatInfinityLexIncl.{u}
          hCatInfinityLexIncl_obj_injective)).symm.trans (e₂.inv_hom_id_assoc _)
    exact (Category.assoc e₁.hom e₂.inv _).trans
      ((congrArg (e₁.hom ≫ ·) h₂).trans catInfinityLexPullbackIso_hom_fst.{u})
  calc
    catInfinityLex.{u} = Subcomplex.range catInfinityLex.{u}.ι :=
      (Subfunctor.range_ι catInfinityLex.{u}).symm
    _ = Subcomplex.range (e.hom ≫ (homotopySubcategory hCatInfinityLexIncl.{u}).ι) :=
      congrArg Subcomplex.range he.symm
    _ = homotopySubcategory hCatInfinityLexIncl.{u} := by
      rw [Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]
      exact Subfunctor.range_ι _

/-- The inclusion `Cat_∞^lex ↪ Cat_∞` is an inner fibration (base change of
`innerFibration_nerveMap`). -/
theorem innerFibration_catInfinityLex_ι : SSet.InnerFibration catInfinityLex.{u}.ι := by
  constructor
  intro A B f hf
  exact @IsPullback.hasLiftingProperty _ _ _ _ _ _ _ _ _ _ catInfinityLex_isPullback.flip _ _ f
    (innerFibration_hCatInfinityLexNerveIncl.{u}.1 f hf)

/-- `Cat_∞^lex` is a quasicategory (an ∞-category). -/
instance quasicategory_catInfinityLex : (catInfinityLex.{u} : SSet.{u + 1}).Quasicategory :=
  have := innerFibration_catInfinityLex_ι.{u}
  quasicategory_of_innerFibration catInfinityLex.{u}.ι

/-! ### Exact HTT Definition 6.3.4.3 Clauses (1)–(2), Higher Simplices, and Closure -/

/-- **HTT Definition 6.3.4.3(1) on vertices of `Cat_∞`:** a vertex `x` belongs to `Cat_∞^lex`
if and only if its corresponding small ∞-category admits finite limits. -/
@[simp]
theorem mem_catInfinityLex_obj_zero (x : catInfinity.{u} _⦋0⦌) :
    x ∈ catInfinityLex.{u}.obj (op ⦋0⦌) ↔
      AdmitsFiniteLimits (catInfinity.vertexEquiv x).1 := by
  rw [mem_catInfinityLex_obj]
  constructor
  · intro ⟨hv, _⟩
    simpa using hv (𝟙 ⦋0⦌)
  · intro hx
    constructor
    · intro v
      have hv : v = 𝟙 ⦋0⦌ :=
        SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)
      simpa [hv] using hx
    · intro e
      have he : e = SimplexCategory.σ (0 : Fin 1) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
        exact Subsingleton.elim (α := Fin 1) _ _
      rw [he]
      change IsLeftExact (simplexEdgeFunctor (Edge.id x).edge)
      rw [isLeftExact_simplexEdgeFunctor_of_edge, edgeFunctor_id]
      exact isLeftExact_id _

/-- **HTT Definition 6.3.4.3(1) for a small ∞-category `C`:** `C` belongs to `Cat_∞^lex`
if and only if `C` admits finite limits. -/
theorem vertex_mem_catInfinityLex_iff (C : SmallQuasicategory.{u}) :
    catInfinity.vertexEquiv.symm C ∈ catInfinityLex.{u}.obj (op ⦋0⦌) ↔
      AdmitsFiniteLimits C.1 := by
  rw [mem_catInfinityLex_obj_zero, Equiv.apply_symm_apply]

/-- **HTT Definition 6.3.4.3(2) on 1-simplices of `Cat_∞`:** an edge `s` belongs to `Cat_∞^lex`
if and only if its source and target admit finite limits and its classified functor is left exact. -/
theorem mem_catInfinityLex_obj_one (s : catInfinity.{u} _⦋1⦌) :
    s ∈ catInfinityLex.{u}.obj (op ⦋1⦌) ↔
      AdmitsFiniteLimits (catInfinity.vertexEquiv (catInfinity.{u}.δ 1 s)).1 ∧
      AdmitsFiniteLimits (catInfinity.vertexEquiv (catInfinity.{u}.δ 0 s)).1 ∧
      IsLeftExact (simplexEdgeFunctor s) := by
  rw [mem_catInfinityLex_obj]
  have hid_app : catInfinity.{u}.map (𝟙 (op ⦋1⦌)) s = s := by
    rw [CategoryTheory.Functor.map_id]; rfl
  constructor
  · intro ⟨hv, he⟩
    refine ⟨hv (SimplexCategory.δ (1 : Fin 2)), hv (SimplexCategory.δ (0 : Fin 2)), ?_⟩
    have h1 := he (𝟙 ⦋1⦌)
    rwa [op_id, hid_app] at h1
  · rintro ⟨hsrc, htgt, hlex⟩
    constructor
    · intro v
      rcases fin2_cases (v.toOrderHom 0) with h0 | h1
      · have hv : v = SimplexCategory.δ (1 : Fin 2) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k; exact h0
        rw [hv]; exact hsrc
      · have hv : v = SimplexCategory.δ (0 : Fin 2) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k; exact h1
        rw [hv]; exact htgt
    · intro e
      rcases fin2_cases (e.toOrderHom 0) with h0 | h0 <;>
        rcases fin2_cases (e.toOrderHom 1) with h1 | h1
      · have he : e = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
          fin_cases k
          · exact h0
          · exact h1
        rw [he, op_comp, Functor.map_comp_apply]
        change IsLeftExact (simplexEdgeFunctor (Edge.id (catInfinity.{u}.δ 1 s)).edge)
        rw [isLeftExact_simplexEdgeFunctor_of_edge, edgeFunctor_id]
        exact isLeftExact_id _
      · have he : e = 𝟙 ⦋1⦌ := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
          fin_cases k
          · exact h0
          · exact h1
        rw [he, op_id, hid_app]
        exact hlex
      · have hle := e.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
        rw [h0, h1] at hle
        exact absurd hle (by decide)
      · have he : e = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
          fin_cases k
          · exact h0
          · exact h1
        rw [he, op_comp, Functor.map_comp_apply]
        change IsLeftExact (simplexEdgeFunctor (Edge.id (catInfinity.{u}.δ 0 s)).edge)
        rw [isLeftExact_simplexEdgeFunctor_of_edge, edgeFunctor_id]
        exact isLeftExact_id _

/-- **HTT Definition 6.3.4.3(2) for a functor `f : C ⟶ D`:** between small ∞-categories that
admit finite limits, `f` is a morphism in `Cat_∞^lex` if and only if `IsLeftExact f`. -/
theorem edge_mem_catInfinityLex_iff {C D : SmallQuasicategory.{u}}
    (hC : AdmitsFiniteLimits C.1) (hD : AdmitsFiniteLimits D.1) (f : C.1 ⟶ D.1) :
    (functorEdge f).edge ∈ catInfinityLex.{u}.obj (op ⦋1⦌) ↔ IsLeftExact f := by
  rw [mem_catInfinityLex_obj_one]
  have hsrc : catInfinity.{u}.δ 1 (functorEdge f).edge = catInfinity.vertexEquiv.symm C :=
    (functorEdge f).src_eq
  have htgt : catInfinity.{u}.δ 0 (functorEdge f).edge = catInfinity.vertexEquiv.symm D :=
    (functorEdge f).tgt_eq
  have hsrc_adm : AdmitsFiniteLimits
      (catInfinity.vertexEquiv (catInfinity.{u}.δ 1 (functorEdge f).edge)).1 := by
    rw [hsrc, Equiv.apply_symm_apply]; exact hC
  have htgt_adm : AdmitsFiniteLimits
      (catInfinity.vertexEquiv (catInfinity.{u}.δ 0 (functorEdge f).edge)).1 := by
    rw [htgt, Equiv.apply_symm_apply]; exact hD
  have hsimp : IsLeftExact (simplexEdgeFunctor (functorEdge f).edge) ↔ IsLeftExact f := by
    rw [isLeftExact_simplexEdgeFunctor_of_edge (functorEdge f), edgeFunctor_functorEdge_eq f]
    exact isLeftExact_eqToHom_conj_iff
      (congrArg Subtype.val (catInfinity.vertexEquiv.apply_symm_apply C))
      (congrArg Subtype.val (catInfinity.vertexEquiv.apply_symm_apply D)) f
  exact ⟨fun h ↦ hsimp.1 h.2.2, fun h ↦ ⟨hsrc_adm, htgt_adm, hsimp.2 h⟩⟩

/-- **HTT Definition 6.3.4.3(2), literal preservation-of-finite-limits form:** between small
∞-categories that admit finite limits, `f` is a morphism in `Cat_∞^lex` if and only if `f`
preserves all finite limit diagrams. -/
theorem edge_mem_catInfinityLex_iff_preservesFiniteLimitDiagrams {C D : SmallQuasicategory.{u}}
    (hC : AdmitsFiniteLimits C.1) (hD : AdmitsFiniteLimits D.1) (f : C.1 ⟶ D.1) :
    (functorEdge f).edge ∈ catInfinityLex.{u}.obj (op ⦋1⦌) ↔
      ∀ (K : SSet.{u}) [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C.1),
        IsLimitDiagram q → IsLimitDiagram (q ≫ f) := by
  rw [edge_mem_catInfinityLex_iff hC hD f, isLeftExact_iff_preservesFiniteLimitDiagrams hC f]

/-- Higher simplices of `Cat_∞^lex`: an `n`-simplex `σ` of `Cat_∞` belongs to `Cat_∞^lex`
if and only if every vertex of `σ` belongs to `Cat_∞^lex` and every 1-dimensional face
(strictly increasing map `⦋1⦌ ⟶ ⦋n⦌`) belongs to `Cat_∞^lex`. -/
theorem mem_catInfinityLex_obj_iff_vertices_and_edges {n : ℕ} (σ : catInfinity.{u} _⦋n⦌) :
    σ ∈ catInfinityLex.{u}.obj (op ⦋n⦌) ↔
      (∀ i : Fin (n + 1),
        catInfinity.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ ∈
          catInfinityLex.{u}.obj (op ⦋0⦌)) ∧
      (∀ (i j : Fin (n + 1)) (hij : i < j),
        catInfinity.{u}.map (edgeOp hij.le).op σ ∈ catInfinityLex.{u}.obj (op ⦋1⦌)) := by
  constructor
  · intro hσ
    exact ⟨fun i ↦ catInfinityLex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op hσ,
      fun i j hij ↦ catInfinityLex.{u}.map (edgeOp hij.le).op hσ⟩
  · rintro ⟨hv, he⟩
    rw [mem_catInfinityLex_obj]
    constructor
    · intro v
      have hv_eq : v = SimplexCategory.const ⦋0⦌ ⦋n⦌ (v.toOrderHom 0) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k; rfl
      rw [hv_eq]
      exact (mem_catInfinityLex_obj_zero _).1 (hv (v.toOrderHom 0))
    · intro α
      let i := α.toOrderHom 0
      let j := α.toOrderHom 1
      have hij : i ≤ j := α.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
      rcases hij.lt_or_eq with hlt | heq_ij
      · have hα : α = edgeOp hlt.le := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k <;> rfl
        rw [hα]
        exact ((mem_catInfinityLex_obj_one _).1 (he i j hlt)).2.2
      · have hα : α = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ i := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
          fin_cases k
          · rfl
          · exact heq_ij.symm
        rw [hα, op_comp, Functor.map_comp_apply]
        change IsLeftExact (simplexEdgeFunctor
          (Edge.id (catInfinity.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ)).edge)
        rw [isLeftExact_simplexEdgeFunctor_of_edge, edgeFunctor_id]
        exact isLeftExact_id _

/-- `Cat_∞^lex` is closed under identity edges. -/
theorem id_edge_mem_catInfinityLex {x : catInfinity.{u} _⦋0⦌}
    (hx : x ∈ catInfinityLex.{u}.obj (op ⦋0⦌)) :
    (Edge.id x).edge ∈ catInfinityLex.{u}.obj (op ⦋1⦌) :=
  catInfinityLex.{u}.map (SimplexCategory.σ (0 : Fin 1)).op hx

/-- `Cat_∞^lex` is closed under composition in `Cat_∞`: if two composable edges `e₁`, `e₂` lie in
`Cat_∞^lex` and `t : Edge.CompStruct e₁ e₂ e₃` is any witness 2-simplex in `Cat_∞`, then both
the composite edge `e₃` and the entire 2-simplex `t.simplex` lie in `Cat_∞^lex`. -/
theorem compStruct_mem_catInfinityLex {x y z : catInfinity.{u} _⦋0⦌}
    {e₁ : Edge x y} {e₂ : Edge y z} {e₃ : Edge x z}
    (t : Edge.CompStruct e₁ e₂ e₃)
    (h₁ : e₁.edge ∈ catInfinityLex.{u}.obj (op ⦋1⦌))
    (h₂ : e₂.edge ∈ catInfinityLex.{u}.obj (op ⦋1⦌)) :
    e₃.edge ∈ catInfinityLex.{u}.obj (op ⦋1⦌) ∧
      t.simplex ∈ catInfinityLex.{u}.obj (op ⦋2⦌) := by
  have hx : AdmitsFiniteLimits (catInfinity.vertexEquiv x).1 := by
    have h := ((mem_catInfinityLex_obj_one e₁.edge).1 h₁).1
    rwa [e₁.src_eq] at h
  have hy : AdmitsFiniteLimits (catInfinity.vertexEquiv y).1 := by
    have h := ((mem_catInfinityLex_obj_one e₁.edge).1 h₁).2.1
    rwa [e₁.tgt_eq] at h
  have hz : AdmitsFiniteLimits (catInfinity.vertexEquiv z).1 := by
    have h := ((mem_catInfinityLex_obj_one e₂.edge).1 h₂).2.1
    rwa [e₂.tgt_eq] at h
  have hf₁ : IsLeftExact (edgeFunctor e₁) :=
    (isLeftExact_simplexEdgeFunctor_of_edge e₁).1 ((mem_catInfinityLex_obj_one e₁.edge).1 h₁).2.2
  have hf₂ : IsLeftExact (edgeFunctor e₂) :=
    (isLeftExact_simplexEdgeFunctor_of_edge e₂).1 ((mem_catInfinityLex_obj_one e₂.edge).1 h₂).2.2
  have hf₃ : IsLeftExact (edgeFunctor e₃) :=
    isLeftExact_edgeFunctor_of_compStruct hx t hf₁ hf₂
  have h₃ : e₃.edge ∈ catInfinityLex.{u}.obj (op ⦋1⦌) := by
    rw [mem_catInfinityLex_obj_one]
    exact ⟨by rwa [e₃.src_eq], by rwa [e₃.tgt_eq],
      (isLeftExact_simplexEdgeFunctor_of_edge e₃).2 hf₃⟩
  refine ⟨h₃, (mem_catInfinityLex_obj_iff_vertices_and_edges t.simplex).2 ⟨?_, ?_⟩⟩
  · intro i
    fin_cases i
    · have hconst : SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3) =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k; rfl
      change catInfinity.{u}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)).op t.simplex ∈ _
      rw [hconst, op_comp, Functor.map_comp_apply]
      change catInfinity.{u}.δ 1 (catInfinity.{u}.δ 2 t.simplex) ∈ _
      rw [t.d₂, e₁.src_eq, mem_catInfinityLex_obj_zero]
      exact hx
    · have hconst : SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3) =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k; rfl
      change catInfinity.{u}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)).op t.simplex ∈ _
      rw [hconst, op_comp, Functor.map_comp_apply]
      change catInfinity.{u}.δ 0 (catInfinity.{u}.δ 2 t.simplex) ∈ _
      rw [t.d₂, e₁.tgt_eq, mem_catInfinityLex_obj_zero]
      exact hy
    · have hconst : SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3) =
          SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k; fin_cases k; rfl
      change catInfinity.{u}.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3)).op t.simplex ∈ _
      rw [hconst, op_comp, Functor.map_comp_apply]
      change catInfinity.{u}.δ 0 (catInfinity.{u}.δ 0 t.simplex) ∈ _
      rw [t.d₀, e₂.tgt_eq, mem_catInfinityLex_obj_zero]
      exact hz
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · have hδ : edgeOp hij.le = SimplexCategory.δ (2 : Fin 3) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
        fin_cases k <;> rfl
      rw [hδ]
      change catInfinity.{u}.δ 2 t.simplex ∈ _
      rwa [t.d₂]
    · have hδ : edgeOp hij.le = SimplexCategory.δ (1 : Fin 3) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
        fin_cases k <;> rfl
      rw [hδ]
      change catInfinity.{u}.δ 1 t.simplex ∈ _
      rwa [t.d₁]
    · have hδ : edgeOp hij.le = SimplexCategory.δ (0 : Fin 3) := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
        fin_cases k <;> rfl
      rw [hδ]
      change catInfinity.{u}.δ 0 t.simplex ∈ _
      rwa [t.d₀]

/-- `Cat_∞^lex` is replete (closed under categorical equivalences): if `f : C ⟶ D` is a
categorical equivalence between small ∞-categories, then `C` belongs to `Cat_∞^lex` if and only
if `D` does, and when they do, `f` is a morphism in `Cat_∞^lex`. -/
theorem categoricalEquivalences_mem_catInfinityLex_iff {C D : SmallQuasicategory.{u}}
    {f : C.1 ⟶ D.1} (hf : SSet.categoricalEquivalences f) :
    (catInfinity.vertexEquiv.symm C ∈ catInfinityLex.{u}.obj (op ⦋0⦌) ↔
      catInfinity.vertexEquiv.symm D ∈ catInfinityLex.{u}.obj (op ⦋0⦌)) ∧
    (AdmitsFiniteLimits C.1 → (functorEdge f).edge ∈ catInfinityLex.{u}.obj (op ⦋1⦌)) := by
  have heq := admitsFiniteLimits_iff_of_categoricalEquivalences hf
  refine ⟨?_, fun hC ↦ ?_⟩
  · rw [vertex_mem_catInfinityLex_iff, vertex_mem_catInfinityLex_iff]
    exact heq
  · exact (edge_mem_catInfinityLex_iff hC (heq.1 hC) f).2
      (isLeftExact_of_categoricalEquivalences hf)

end

end HigherToposTheory.LeftExactInfinityCategories
