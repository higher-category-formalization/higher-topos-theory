module

import HigherToposTheory.Chapter7.RelativeSingularSheafificationMapping
import HigherToposTheory.Chapter7.RelativeSheafificationMappingSpace
import HigherToposTheory.Chapter7.RelativeSingularPresheaf
import HigherToposTheory.Chapter1.RealizedOpenCells
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter7.RealizedCoveringNerve

/-!
# Examples for HTT Lemma 7.1.4.2 and Theorem 7.1.4.3

Let `X` be the discrete space with two points.

* The presheaf `χ_⊤` represented by `X` is a sheaf. By HTT Lemma 7.1.4.2 its unit
  `χ_⊤ ⟶ Sing_X(|χ_⊤|_X)` is a weak equivalence.
* The covering nerve `F_cov` of `X = {left} ∪ {right}` is projectively cofibrant, but
  `F_cov(X) = ∅`, while `Sing_X(|F_cov|_X)` has a global section. So the unit is not a weak
  equivalence and `F_cov` is not a sheaf. By HTT Theorem 7.1.4.3 the unit is a sheafification.
-/

namespace HigherToposTheory.Examples.RelativeSingularSheafification

/-- A discrete two-point space. -/
private inductive TwoPt : Type
  | left
  | right
  deriving DecidableEq

private def twoPtEquivBool : Bool ≃ TwoPt where
  toFun b := if b then .left else .right
  invFun p := match p with
    | .left => true
    | .right => false
  left_inv b := by cases b <;> rfl
  right_inv p := by cases p <;> rfl

private def twoPtLe : TwoPt → TwoPt → Prop
  | .left, _ => True
  | .right, .left => False
  | .right, .right => True

@[instance_reducible] private def twoPtDecLe : DecidableRel twoPtLe := fun a b ↦ by
  cases a <;> cases b <;> dsimp only [twoPtLe] <;> exact inferInstance

open CategoryTheory Convexity HomotopicalAlgebra Limits Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.RelativeSingularSheafification
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

local instance : TopologicalSpace TwoPt := ⊥
local instance : DiscreteTopology TwoPt := ⟨rfl⟩
local instance : Finite TwoPt := Finite.of_equiv Bool twoPtEquivBool
local instance : CompactSpace TwoPt := Finite.compactSpace
local instance : T2Space TwoPt := inferInstance
local instance : ParacompactSpace TwoPt := paracompact_of_compact

local instance : LinearOrder TwoPt where
  le := twoPtLe
  le_refl a := by cases a <;> trivial
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp [twoPtLe]
  le_antisymm a b := by cases a <;> cases b <;> simp [twoPtLe]
  le_total a b := by cases a <;> cases b <;> simp [twoPtLe]
  toDecidableLE := twoPtDecLe

private abbrev X : TopCat.{0} := TopCat.of TwoPt
private abbrev B : Set (Opens X) := paracompactOpens X

private def topB : B :=
  ⟨⊤, univ_mem_paracompactOpenBasis⟩

private def leftB : B :=
  ⟨⟨{TwoPt.left}, isOpen_discrete _⟩,
    ⟨isOpen_discrete _, fun _ ↦ {TwoPt.left}, fun _ ↦ isClosed_discrete _,
      by simp⟩⟩

private def rightB : B :=
  ⟨⟨{TwoPt.right}, isOpen_discrete _⟩,
    ⟨isOpen_discrete _, fun _ ↦ {TwoPt.right}, fun _ ↦ isClosed_discrete _,
      by simp⟩⟩

private def F_top : Bᵒᵖ ⥤ SSet.{0} :=
  representableSimplicialPresheaf topB

private theorem isCofibrant_F_top :
    letI := kanQuillenModelCategory.{0}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    IsCofibrant F_top := by
  let := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  exact isProjectivelyCofibrant_representableSimplicialPresheaf topB

private theorem isHomotopySheaf_F_top :
    letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
    IsHomotopySheaf (basisOpensCover (B := B)) F_top := by
  let : SemilatticeInf B := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  have hUnique : ∀ (W : Bᵒᵖ) (n : SimplexCategoryᵒᵖ), Unique ((F_top.obj W).obj n) := by
    intro W n
    refine ⟨⟨ULift.up (PLift.up (fun _ _ ↦ trivial))⟩, fun a ↦ ?_⟩
    rcases a with ⟨⟨_⟩⟩; rfl
  have hKan : ∀ W : Bᵒᵖ, (F_top.obj W).KanComplex := by
    intro W
    rw [SSet.KanComplex.iff]
    intro n k a _
    let φ : (Δ[n + 1] : SSet.{0}) ⟶ F_top.obj W :=
      { app := fun m ↦ ↾fun _ ↦ (hUnique W m).default
        naturality := fun _ _ _ ↦ by ext _; exact ((hUnique W _).uniq _).symm }
    refine ⟨φ, fun j hj ↦ ?_⟩
    ext m x
    exact ((hUnique W m).uniq _).trans ((hUnique W m).uniq _).symm
  rw [isHomotopySheaf_iff_of_kanValues _ F_top hKan]
  intro U S hS hU _ R r _ _
  have hMapUnique : ∀ (P : Bᵒᵖ ⥤ SSet.{0}) (n : SimplexCategoryᵒᵖ),
      Unique ((simplicialPresheafMappingSpace P F_top).obj n) := by
    intro P n
    let defaultMap : presheafTensor P (stdSimplex.obj n.unop) ⟶ F_top :=
      { app := fun W ↦
          { app := fun m ↦ ↾fun _ ↦ (hUnique W m).default
            naturality := fun _ _ _ ↦ by ext _; exact ((hUnique W _).uniq _).symm }
        naturality := fun _ _ _ ↦ by
          apply NatTrans.ext; funext m; ext _
          exact ((hUnique _ m).uniq _).symm }
    refine ⟨⟨defaultMap⟩, fun α ↦ ?_⟩
    apply NatTrans.ext; funext W; apply NatTrans.ext; funext m; ext x
    exact (hUnique W m).uniq _
  have hIso : IsIso (simplicialPresheafMappingPrecomp F_top (r ≫ sieveInclusion hS hU)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    exact ⟨fun _ _ _ ↦ ((hMapUnique _ n).uniq _).trans ((hMapUnique _ n).uniq _).symm,
      fun y ↦ ⟨(hMapUnique _ n).default, ((hMapUnique _ n).uniq _).trans ((hMapUnique _ n).uniq y).symm⟩⟩
  exact isWeakHomotopyEquivalence_of_isIso (toTop.map _)

/-- **Positive witness for HTT Lemma 7.1.4.2**: on `TwoPt`, the projectively cofibrant sheaf
`F_top = χ_⊤` has a projective weak-equivalence unit `F_top ⟶ Sing_X(|F_top|_X)`. -/
theorem example_lemma_7_1_4_2_positive :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := kanQuillenModelCategory.{0}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    WeakEquivalence ((relativeRealizationAdjunction X B).unit.app F_top) := by
  let := kanQuillenModelCategory.{0}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  have : IsCofibrant F_top := isCofibrant_F_top
  exact isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_paracompactOpens F_top
    isHomotopySheaf_F_top

/-! ### Negative control: covering-nerve presheaf `N_s` of `{left} ∪ {right} = TwoPt` -/

private def sTwo (p : TwoPt) : B :=
  match p with
  | .left => leftB
  | .right => rightB

private def F_cov : Bᵒᵖ ⥤ SSet.{0} :=
  coveringNervePresheaf sTwo

private theorem isCofibrant_F_cov :
    letI := kanQuillenModelCategory.{0}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    IsCofibrant F_cov := by
  let := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  exact isCofibrant_coveringNerve sTwo

/-- Mapping from the actual two-open covering nerve into the relative singular presheaf of its
realization is Kan. The nonconstant source is the same `F_cov` used in the negative control. -/
theorem kanComplex_coveringNerve_to_relativeSingular :
    (simplicialPresheafMappingSpace F_cov
      (relativeSingularBasisPresheaf B (RelativeRealization.obj F_cov))).KanComplex := by
  let := kanQuillenModelCategory.{0}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  have : IsCofibrant F_cov := isCofibrant_F_cov
  exact HigherToposTheory.kanComplex_simplicialPresheafMappingSpace F_cov _
    (fun W ↦ relativeSingularSet_kanComplex (RelativeRealization.obj F_cov) W.unop.1)

/-- **Negative control for HTT Lemma 7.1.4.2**: `F_cov = N_{left, right}` is projectively
cofibrant on `TwoPt`, yet `F_cov(⊤) = ∅` while `Sing_X(|F_cov|_X)(⊤)` has a global section;
therefore its unit `F_cov ⟶ Sing_X(|F_cov|_X)` is **not** a projective weak equivalence, and
`F_cov` is **not** a homotopy sheaf. -/
theorem example_lemma_7_1_4_2_negative :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := kanQuillenModelCategory.{0}
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
    ¬ WeakEquivalence ((relativeRealizationAdjunction X B).unit.app F_cov) ∧
    ¬ IsHomotopySheaf (basisOpensCover (B := B)) F_cov := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := kanQuillenModelCategory.{0}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let : SemilatticeInf B := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  have hNotWeq : ¬ WeakEquivalence ((relativeRealizationAdjunction X B).unit.app F_cov) := by
    intro hW
    have hTop : simplicialGeometricWeakEquivalences
        (((relativeRealizationAdjunction X B).unit.app F_cov).app (op topB)) := by
      have h := (weakEquivalence_iff _).1 hW
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
      exact h (op topB)
    have hEmptySrc : IsEmpty |(F_cov.obj (op topB))| := by
      refine ⟨fun z ↦ ?_⟩
      obtain ⟨⟨c, _⟩, _⟩ := (bijective_positive_realizationPoint (F_cov.obj (op topB))).2 z
      have h0 := (orderedSimplexEquiv ⦋c.dim⦌ c.simplex 0)
      rcases h0 with ⟨p, hp⟩
      cases p with
      | left =>
        have hmem : TwoPt.right ∈ (leftB.1 : Set TwoPt) := hp (Set.mem_univ TwoPt.right)
        exact TwoPt.noConfusion hmem
      | right =>
        have hmem : TwoPt.left ∈ (rightB.1 : Set TwoPt) := hp (Set.mem_univ TwoPt.left)
        exact TwoPt.noConfusion hmem
    let v0 (p : TwoPt) : (F_cov.obj (op (sTwo p))) _⦋0⦌ :=
      (orderedSimplexEquiv ⦋0⦌).symm ⟨fun _ ↦ ⟨p, le_rfl⟩, fun _ _ _ ↦ le_rfl⟩
    let globFun (q : (topB.1 : Set TwoPt) × StdSimplex ℝ (Fin 1)) :
        RelativeRealization.Space F_cov :=
      match q.1.1 with
      | .left => RelativeRealization.ι F_cov leftB ⦋0⦌ (v0 .left) (⟨.left, rfl⟩, q.2)
      | .right => RelativeRealization.ι F_cov rightB ⦋0⦌ (v0 .right) (⟨.right, rfl⟩, q.2)
    have hGlobCont : Continuous globFun := by
      rw [continuous_iff_continuousAt]
      intro q
      let S_q : Set ((topB.1 : Set TwoPt) × StdSimplex ℝ (Fin 1)) :=
        Set.ofPred fun r ↦ r.1.1 = q.1.1
      have hOpen : IsOpen S_q :=
        (isOpen_discrete {q.1.1}).preimage (continuous_subtype_val.comp continuous_fst)
      have hMem : q ∈ S_q := rfl
      cases hq : q.1.1 with
      | left =>
        have hC : Continuous (fun r : (topB.1 : Set TwoPt) × StdSimplex ℝ (Fin 1) ↦
            RelativeRealization.ι F_cov leftB ⦋0⦌ (v0 .left) (⟨.left, rfl⟩, r.2)) :=
          (RelativeRealization.ι F_cov leftB ⦋0⦌ (v0 .left)).continuous.comp
            (continuous_const.prodMk continuous_snd)
        refine hC.continuousAt.congr ?_
        filter_upwards [hOpen.mem_nhds hMem] with r hr
        have hrl : r.1.1 = .left := hr.trans hq
        simp only [globFun, hrl]
      | right =>
        have hC : Continuous (fun r : (topB.1 : Set TwoPt) × StdSimplex ℝ (Fin 1) ↦
            RelativeRealization.ι F_cov rightB ⦋0⦌ (v0 .right) (⟨.right, rfl⟩, r.2)) :=
          (RelativeRealization.ι F_cov rightB ⦋0⦌ (v0 .right)).continuous.comp
            (continuous_const.prodMk continuous_snd)
        refine hC.continuousAt.congr ?_
        filter_upwards [hOpen.mem_nhds hMem] with r hr
        have hrr : r.1.1 = .right := hr.trans hq
        simp only [globFun, hrr]
    have hGlobBase : ∀ q : (topB.1 : Set TwoPt) × StdSimplex ℝ (Fin 1),
        (RelativeRealization.obj F_cov).hom (globFun q) = q.1.1 := by
      intro ⟨⟨p, _⟩, _⟩
      cases p <;> rfl
    let s0 : (((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj
        ((relativeRealizationFunctor X B).obj F_cov)).obj (op topB)) _⦋0⦌ :=
      ⟨⟨globFun, hGlobCont⟩, hGlobBase⟩
    let y0 : |((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj
        ((relativeRealizationFunctor X B).obj F_cov)).obj (op topB)| :=
      realizationPoint s0 (StdSimplex.single 0)
    obtain ⟨x0, _⟩ := hTop.1.2 (Quot.mk _ y0)
    exact Quot.inductionOn x0 (fun x ↦ hEmptySrc.false x)
  refine ⟨hNotWeq, fun hSheaf ↦ ?_⟩
  have : IsCofibrant F_cov := isCofibrant_F_cov
  exact hNotWeq (isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_paracompactOpens
    F_cov hSheaf)

/-- **HTT Theorem 7.1.4.3 for a presheaf which is not a sheaf**: the unit of `F_cov` is not a weak
equivalence, but it induces isomorphisms on the derived mapping spaces into every fibrant sheaf,
and `Sing_X(|F_cov|_X)` is a sheaf. -/
theorem example_theorem_7_1_4_3 :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
    ¬ WeakEquivalence ((relativeRealizationAdjunction X B).unit.app F_cov) ∧
    IsSimplicialPresheafSheaf (basisOpensCover (B := B))
      (relativeSingularBasisPresheaf B (RelativeRealization.obj F_cov)) ∧
    ∀ (H : Bᵒᵖ ⥤ SSet.{0}) [IsFibrant H], IsHomotopySheaf (basisOpensCover (B := B)) H →
      IsIso ((derivedMappingInto (simplicialPresheafSimplicialTensorCotensor B)
        (projectiveKanQuillen_isModelCompatible B) H).map
          ((MorphismProperty.Q (weakEquivalences (Bᵒᵖ ⥤ SSet.{0}))).map
            ((relativeRealizationAdjunction X B).unit.app F_cov)).op) := by
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  have : IsCofibrant F_cov := isCofibrant_F_cov
  exact ⟨example_lemma_7_1_4_2_negative.1,
    (relativeRealization_unit_sheafification_paracompactOpens F_cov).1,
    fun H _ hH ↦ unit_mappingSpace_local (isTopologicalBasis_paracompactOpens X)
      (intersection_mem_paracompactOpens X) empty_mem_paracompactOpenBasis
      (fun W ↦ paracompactSpace_of_mem_paracompactOpenBasis W.2) F_cov H hH⟩

/-- In the ∞-category of simplicial presheaves on the basis, `F_cov` has a localization with
respect to the sheaves, although it is not a sheaf. The localization is given by the unit. -/
example :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    ∃ (x y : (bifibrantNerve (Bᵒᵖ ⥤ SSet.{0})) _⦋0⦌) (j : F_cov ⟶ BifibrantNerve.object x)
      (e : Edge x y), WeakEquivalence j ∧
      ¬ homotopySheafObjects (intersection_mem_paracompactOpens X) (HomotopyCategory.mk x) ∧
      IsLocalizationMorphism (homotopySheafObjects (intersection_mem_paracompactOpens X))
        (SSet.yonedaEquiv.symm e.edge) := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  have : IsCofibrant F_cov := isCofibrant_F_cov
  obtain ⟨x, y, j, _, e, hj, _, _, he⟩ := exists_edge_isLocalizationMorphism_unit F_cov
  refine ⟨x, y, j, e, hj, fun hx ↦ example_lemma_7_1_4_2_negative.2 ?_, he⟩
  have hjW : ∀ W, simplicialGeometricWeakEquivalences (j.app W) := by
    have h := (weakEquivalence_iff j).1 hj
    rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  exact (isHomotopySheaf_iff_of_weakEquivalence _ j hjW).2 hx

end

end HigherToposTheory.Examples.RelativeSingularSheafification
