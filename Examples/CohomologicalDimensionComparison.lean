module

import HigherToposTheory.Chapter7.CohomologicalDimensionComparison
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import HigherToposTheory.Chapter7.GrothendieckVanishing
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import HigherToposTheory.Chapter6.SliceEssentialImageReduction
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import all Examples.ConnectiveMorphisms
import all Examples.EilenbergMacLaneObjects
import all Examples.GerbesCohomologicalDimension
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Examples and separation witnesses for `CohomologicalDimensionComparison`

Exercises `HigherToposTheory.Chapter7.CohomologicalDimensionComparison` on Book objects:

1. **Positive witnesses on `spaces.{0}` (`n = 0, 1, 2`)**:
   - Sharp equivalence at `n = 1`: `HasCohomologicalDimensionLE spaces.{0} pt 1 ↔
     HasEilenbergMacLaneCohomologicalDimLE spaces.{0} pt 1`.
   - One-way arbitrary-`WithBot ℕ` implication at `n = 0`:
     `HasEilenbergMacLaneCohomologicalDimLE spaces.{0} pt 0 →
     HasCohomologicalDimensionLE spaces.{0} pt 0`.
   - Direct canonical HTT Corollary 7.2.2.30 converse and equivalence at `n = 2` (recovering
     `HasHomotopyDimensionLE spaces.{0} pt 2` from finite homotopy dimension bound `k = 3`,
     `HasCohomologicalDimensionLE spaces.{0} pt 2`, and `gerbeObstructionClasses_spaces`),
     plus `hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE_of_truncatedSections` at `n = 0`.
2. **Non-trivial `∞`-topos positive witness (`Shv(Spec ℤ)` at `n = 1`)**:
   - Transfers Grothendieck vanishing (`HasCohomologicalDimensionLE (Shv(Spec ℤ)) t 1`) across the
     `n = 1` bridge to `HasEilenbergMacLaneCohomologicalDimLE (Shv(Spec ℤ)) t 1`.
3. **Negative separation at `n = ⊥` (`-1`) with a final basepoint**:
   - In `C₀ = truncatedObjects 0 spaces.{0}` with final object `pt`, every Eilenberg–MacLane object
     of degree `k ≥ 1` (in particular `k ≥ 2`) is final, so `HasCohomologicalDimensionLE C₀ pt ⊥`
     holds by `hasCohomologicalDimensionLE_bot_of_forall_isFinal_of_two_le`, whereas
     `¬ HasEilenbergMacLaneCohomologicalDimLE C₀ pt ⊥` (witnessed at degree `k = 0` by `xBool`,
     which has two non-homotopic global sections `inlBool ≠ inrBool`).
4. **Negative separation at `n = 0` (and `n = ⊥`) with a final basepoint**:
   - In `C₁ = truncatedObjects 1 (𝒮_{/B(ℤ/2)})` with final object `id_{B(ℤ/2)}`, every
     Eilenberg–MacLane object of degree `k ≥ 2` is final, so
     `HasCohomologicalDimensionLE C₁ t 0` (and `HasCohomologicalDimensionLE C₁ t ⊥`) holds by
     `hasCohomologicalDimensionLE_bot_of_forall_isFinal_of_two_le`, whereas
     `¬ HasEilenbergMacLaneCohomologicalDimLE C₁ t 0` (and `⊥`), witnessed at degree `k = 1` by
     the constant `B(ℤ/2)`-bundle `B(ℤ/2) × B(ℤ/2) ⟶ B(ℤ/2)`, which admits two non-homotopic
     global sections (the diagonal and the constant-basepoint section).
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace HigherToposTheory
open HigherToposTheory.HomotopyVsCohomologicalDim (HasEilenbergMacLaneCohomologicalDimLE
  HasTruncatedConnectiveGlobalSections hasEilenbergMacLaneCohomologicalDimLE_of_hasHomotopyDimensionLE
  hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory hasHomotopyDimensionLE_mono)
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge
  arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.GerbesCohomologicalDimension
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open scoped Simplicial

namespace HigherToposTheory.Examples.CohomologicalDimensionComparison

noncomputable section

private abbrev ptObj : spaces.{0} _⦋0⦌ := spaces.ofKan (KanCat.of pt)

/-! ### 1. Positive witnesses on `spaces.{0}` (`n = 0, 1, 2`) -/

/-- At `n = 1` (the sharp boundary `1 ≤ n`), `HasCohomologicalDimensionLE` and
`HasEilenbergMacLaneCohomologicalDimLE` coincide on `spaces.{0}`, and at `n = 0` the one-way
implication transfers the EM bound to the canonical predicate. -/
example :
    (HasCohomologicalDimensionLE spaces.{0} ptObj (1 : ℕ) ↔
      HasEilenbergMacLaneCohomologicalDimLE spaces.{0} ptObj (1 : ℕ)) ∧
    HasEilenbergMacLaneCohomologicalDimLE spaces.{0} ptObj (1 : ℕ) ∧
    HasCohomologicalDimensionLE spaces.{0} ptObj ((0 : ℕ) : WithBot ℕ) := by
  have hDim0 : HasHomotopyDimensionLE spaces.{0} ptObj ((0 : ℕ) : WithBot ℕ) :=
    hasHomotopyDimensionLE_zero_spaces isFinal_pt
  have hEM0 : HasEilenbergMacLaneCohomologicalDimLE spaces.{0} ptObj ((0 : ℕ) : WithBot ℕ) :=
    hasEilenbergMacLaneCohomologicalDimLE_of_hasHomotopyDimensionLE isInfinityTopos_spaces
      isFinal_pt hDim0
  have hCoh1 : HasCohomologicalDimensionLE spaces.{0} ptObj (1 : ℕ) :=
    hasCohomologicalDimensionLE_spaces 1
  exact ⟨hasCohomologicalDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE (le_refl 1),
    hCoh1.hasEilenbergMacLaneCohomologicalDimLE (le_refl 1),
    hEM0.hasCohomologicalDimensionLE⟩

/-- Direct canonical HTT Corollary 7.2.2.30 converse and equivalence at `n = 2` on `spaces.{0}`,
starting from finite homotopy dimension bound `k = 3`, canonical `HasCohomologicalDimensionLE`,
and `gerbeObstructionClasses_spaces`; plus the parameterized equivalence at `n = 0`. -/
example :
    HasHomotopyDimensionLE spaces.{0} ptObj (2 : ℕ) ∧
    (HasHomotopyDimensionLE spaces.{0} ptObj (2 : ℕ) ↔
      HasCohomologicalDimensionLE spaces.{0} ptObj (2 : ℕ)) ∧
    (HasHomotopyDimensionLE spaces.{0} ptObj ((0 : ℕ) : WithBot ℕ) ↔
      HasCohomologicalDimensionLE spaces.{0} ptObj ((0 : ℕ) : WithBot ℕ)) := by
  have hDim0 : HasHomotopyDimensionLE spaces.{0} ptObj ((0 : ℕ) : WithBot ℕ) :=
    hasHomotopyDimensionLE_zero_spaces isFinal_pt
  have hDim3 : HasHomotopyDimensionLE spaces.{0} ptObj (3 : ℕ) :=
    hasHomotopyDimensionLE_mono (WithBot.coe_le_coe.2 (by omega : 0 ≤ 3)) hDim0
  have hFin : HasFiniteHomotopyDimension spaces.{0} ptObj := ⟨3, hDim3⟩
  have hDim2 : HasHomotopyDimensionLE spaces.{0} ptObj (2 : ℕ) :=
    isInfinityTopos_spaces
      |>.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE_of_gerbeObstructionClasses
        isFinal_pt le_rfl hFin gerbeObstructionClasses_spaces (hasCohomologicalDimensionLE_spaces 2)
  have hEquiv2 : HasHomotopyDimensionLE spaces.{0} ptObj (2 : ℕ) ↔
      HasCohomologicalDimensionLE spaces.{0} ptObj (2 : ℕ) :=
    isInfinityTopos_spaces
      |>.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE_of_gerbeObstructionClasses
        isFinal_pt le_rfl hFin gerbeObstructionClasses_spaces
  have hEquiv0 : HasHomotopyDimensionLE spaces.{0} ptObj ((0 : ℕ) : WithBot ℕ) ↔
      HasCohomologicalDimensionLE spaces.{0} ptObj ((0 : ℕ) : WithBot ℕ) :=
    isInfinityTopos_spaces
      |>.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE_of_truncatedSections
        isFinal_pt hFin (fun _ ↦ hasTruncatedConnectiveGlobalSections_spaces 0)
  exact ⟨hDim2, hEquiv2, hEquiv0⟩

/-! ### 2. Non-trivial `∞`-topos positive witness: `Shv(Spec ℤ)` at `n = 1` -/

/-- Grothendieck vanishing for `Spec ℤ` (Krull dimension `1`) gives canonical cohomological
dimension `≤ 1`, which our `n = 1` bridge transfers directly to
`HasEilenbergMacLaneCohomologicalDimLE`. -/
example :
    ∃ t, IsFinal (sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0} : SSet.{1}) t ∧
      HasCohomologicalDimensionLE
        (sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0} : SSet.{1}) t (1 : ℕ) ∧
      HasEilenbergMacLaneCohomologicalDimLE
        (sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0} : SSet.{1}) t (1 : ℕ) := by
  let : (sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0} : SSet.{1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ))).connectivityAmbient.quasicategory
  obtain ⟨⟨t, ht⟩, h⟩ := hasCohomologicalDimensionLE_sheavesOfSpace_of_noetherianSpace
    (PrimeSpectrum ℤ) (n := (1 : ℕ)) (by
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      have h : Ring.KrullDimLE 1 ℤ := inferInstance
      exact Ring.krullDimLE_iff.1 h)
  have hCoh : HasCohomologicalDimensionLE
      (sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0} : SSet.{1}) t (1 : ℕ) := h t ht
  exact ⟨t, ht, hCoh, hCoh.hasEilenbergMacLaneCohomologicalDimLE le_rfl⟩

/-! ### 3. General helpers for `truncatedObjects d X` (used for `n = ⊥` and `n = 0` separations) -/

section TruncatedSubcategoryHelpers

variable {X : SSet.{1}}

private theorem finite_rightCone (K : SSet.{1}) [K.Finite] :
    (simplicialJoin K (Δ[0] : SSet.{1})).Finite where
  finite := Finite.of_injective _
    (LeanFormalizations.Quasicategories.simplicialJoinNondegenerateEmbedding K
      (Δ[0] : SSet.{1})).injective

private theorem const_app_zero {K C : SSet.{1}} (x : C _⦋0⦌) (v : K _⦋0⦌) :
    (SSet.const x : K ⟶ C).app (op ⦋0⦌) v = x := by
  apply SSet.yonedaEquiv.symm.injective
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, SSet.comp_const]

private theorem admitsFiniteColimits_op_of_isInfinityTopos
    (hX : IsInfinityTopos.{0, 1} X) : AdmitsFiniteColimits X.op := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram K p
  exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, by
    rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]⟩

private theorem edge_mem_fullSubcategory {A : SSet.{1}}
    (Q : ObjectProperty A.HomotopyCategory) {x y : A _⦋0⦌} (e : SSet.Edge x y)
    (hx : x ∈ (fullSubcategory A Q).obj (op ⦋0⦌))
    (hy : y ∈ (fullSubcategory A Q).obj (op ⦋0⦌)) :
    e.edge ∈ (fullSubcategory A Q).obj (op ⦋1⦌) := by
  rw [mem_fullSubcategory_obj]
  intro v
  have hvCases : v = SimplexCategory.δ (n := 0) 1 ∨ v = SimplexCategory.δ (n := 0) 0 := by
    have hv0 : v.toOrderHom 0 = 0 ∨ v.toOrderHom 0 = 1 := by
      generalize v.toOrderHom 0 = i
      fin_cases i
      · exact .inl rfl
      · exact .inr rfl
    rcases hv0 with h0 | h1
    · left; ext i; fin_cases i; exact congrArg Fin.val h0
    · right; ext i; fin_cases i; exact congrArg Fin.val h1
  rcases hvCases with rfl | rfl
  · rw [show A.map (SimplexCategory.δ (n := 0) 1).op e.edge = x from e.src_eq]
    exact (mem_fullSubcategory_obj_zero _ _).1 hx
  · rw [show A.map (SimplexCategory.δ (n := 0) 0).op e.edge = y from e.tgt_eq]
    exact (mem_fullSubcategory_obj_zero _ _).1 hy

private def liftEdgeTruncated {d : ℤ} {a b : (truncatedObjects d X : SSet.{1}) _⦋0⦌}
    (e : Edge a.val b.val) : Edge a b where
  edge := ⟨e.edge, edge_mem_fullSubcategory (truncatedObjectProperty d X) e a.property b.property⟩
  src_eq := Subtype.ext e.src_eq
  tgt_eq := Subtype.ext e.tgt_eq

/-- In `C = truncatedObjects d X` (`d : ℕ`), triviality of a homotopy group of an object `x`
passes to `x.val` in the ambient `∞`-topos `X`. -/
private theorem hasTrivialHomotopyGroup_val_of_truncatedObjects
    (hX : IsInfinityTopos.{0, 1} X) (d : ℕ)
    {x : (truncatedObjects (d : ℤ) X : SSet.{1}) _⦋0⦌} {k : ℕ}
    (hx : HasTrivialHomotopyGroup x k) :
    HasTrivialHomotopyGroup x.val k := by
  let C : SSet.{1} := (truncatedObjects (d : ℤ) X : SSet.{1})
  let ι : C ⟶ X := (truncatedObjects (d : ℤ) X).ι
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let : C.Quasicategory := fullSubcategory_quasicategory _
  have hXfin : AdmitsFiniteColimits X.op := admitsFiniteColimits_op_of_isInfinityTopos hX
  have hιFF : SimplicialMap.IsFullyFaithful ι := isFullyFaithful_fullSubcategory_ι _
  have hιLex : IsLeftExact ι := isLeftExact_truncatedObjects_ι hXfin (d : ℤ)
  have hCLim : ∀ (K : SSet.{1}) [K.Finite] (p : K ⟶ C),
      ∃ q : simplicialJoin (Δ[0] : SSet.{1}) K ⟶ C,
        simplicialJoinInr (Δ[0] : SSet.{1}) K ≫ q = p ∧ IsLimitDiagram q := fun K _ p ↦ by
    obtain ⟨q, hq, hlim, -⟩ := exists_isLimitDiagram_truncatedObjects hXfin (d : ℤ) p
    exact ⟨q, hq, hlim⟩
  obtain ⟨q, hconst, hq, a, ev, hev, t, ht, unit, hunit⟩ := hx
  let Q := pointSliceMap ι x
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory
      (SSet.const (ι.app (op ⦋0⦌) x) : (Δ[0] : SSet.{1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hQFF : SimplicialMap.IsFullyFaithful Q := hιFF.isFullyFaithful_pointSliceMap x
  have hQLex : IsLeftExact Q := hιLex.isLeftExact_pointSliceMap hCLim x
  have hQSliceLim : ∀ (K : SSet.{1}) [K.Finite]
      (p : K ⟶ simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ C)),
      ∃ r : simplicialJoin (Δ[0] : SSet.{1}) K ⟶
          simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ C),
        simplicialJoinInr (Δ[0] : SSet.{1}) K ≫ r = p ∧ IsLimitDiagram r := by
    intro K _ p
    have : (simplicialJoin K (Δ[0] : SSet.{1})).Finite := finite_rightCone K
    obtain ⟨r, hr, hlim⟩ := hCLim _ (overcategoryJoinDiagram _ p)
    obtain ⟨c, hc, -, hclim⟩ := exists_limitDiagram_overcategory _ p hr hlim
    exact ⟨c, hc, hclim⟩
  have hQtNeg2 : IsTruncatedObject (-2) (Q.app (op ⦋0⦌) t) :=
    hQLex.isTruncatedObject_map (fun K _ p ↦ by
      obtain ⟨r, hr, hlim⟩ := hQSliceLim K p
      exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨r, hr⟩, by
        rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]⟩) (-2) ht
  have hQtZero : IsTruncatedObject 0 (Q.app (op ⦋0⦌) t) := hQtNeg2.mono (by decide)
  have hEssX : ∀ y : X _⦋0⦌, IsTruncatedObject (d : ℤ) y →
      (mapHomotopyCategory ι).essImage (HomotopyCategory.mk y) := fun y hy ↦
    ⟨HomotopyCategory.mk ⟨y, (mem_fullSubcategory_obj_zero _ _).2 hy⟩, ⟨Iso.refl _⟩⟩
  have hQUnitLoc : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (unit.map Q).edge) := by
    refine isLocalizationMorphism_zero_of_bijective (unit.map Q) hQtZero fun Z hZ ↦ ?_
    have hZ_d : IsTruncatedObject (d : ℤ) Z := hZ.mono (by omega)
    obtain ⟨zObj, ⟨isoZ⟩⟩ := hιFF.essSurj_truncated_pointSliceMap hEssX
      (isTruncatedObject_val x) Z hZ_d
    induction zObj using HomotopyCategory.rec with
    | mk z =>
      change HomotopyCategory.mk (Q.app (op ⦋0⦌) z) ≅ HomotopyCategory.mk Z at isoZ
      have hQzZero : IsTruncatedObject 0 (Q.app (op ⦋0⦌) z) :=
        (isTruncatedObject_iff_of_iso isoZ 0).2 hZ
      have hzZero : IsTruncatedObject 0 z := by
        have h1 : IsTruncatedMorphism 0
            (overVertexEdgeStruct (ι.app (op ⦋0⦌) x) (Q.app (op ⦋0⦌) z)) :=
          (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 _).2
            (by rwa [overcategoryVertex_overVertexEdgeStruct])
        have hQeq : Q.app (op ⦋0⦌) z = overcategoryVertex ((overVertexEdgeStruct x z).map ι) := by
          have h := pointSliceMap_overcategoryVertex ι (overVertexEdgeStruct x z)
          rwa [overcategoryVertex_overVertexEdgeStruct] at h
        have hEdgeEq : ((overVertexEdgeStruct x z).map ι).edge =
            (overVertexEdgeStruct (ι.app (op ⦋0⦌) x) (Q.app (op ⦋0⦌) z)).edge := by
          rw [hQeq, overVertexEdgeStruct_overcategoryVertex]
        have h2 : IsTruncatedMorphism 0 ((overVertexEdgeStruct x z).map ι) :=
          (isTruncatedMorphism_iff_of_edge_eq hEdgeEq).2 h1
        have h3 : IsTruncatedMorphism 0 (overVertexEdgeStruct x z) :=
          TruncatedSubcategoryLocalMorphisms.isTruncatedMorphism_of_fullSubcategory
            (overVertexEdgeStruct x z) h2
        rw [← overcategoryVertex_overVertexEdgeStruct x z]
        exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 _).1 h3
      obtain ⟨ff⟩ := hQFF.ordinary
      let qMap {u v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ C)) _⦋0⦌}
          (φ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v) :
          HomotopyCategory.mk (Q.app (op ⦋0⦌) u) ⟶ HomotopyCategory.mk (Q.app (op ⦋0⦌) v) :=
        (mapHomotopyCategory Q).map φ
      have hqComp {u v w} (φ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v)
          (ψ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
          qMap (φ ≫ ψ) = qMap φ ≫ qMap ψ := Functor.map_comp (mapHomotopyCategory Q) φ ψ
      have hqHomMk {u v} (e : Edge u v) : qMap (homMk e) = homMk (e.map Q) :=
        mapHomotopyCategory_map_homMk Q e
      have hBijC := hunit.bijective_homMk_comp (z := z) hzZero
      constructor
      · intro s₁ s₂ hs
        dsimp only at hs
        obtain ⟨r₁, hr₁⟩ := ff.map_surjective (X := HomotopyCategory.mk t)
          (Y := HomotopyCategory.mk z) (s₁ ≫ isoZ.inv)
        obtain ⟨r₂, hr₂⟩ := ff.map_surjective (X := HomotopyCategory.mk t)
          (Y := HomotopyCategory.mk z) (s₂ ≫ isoZ.inv)
        change qMap r₁ = s₁ ≫ isoZ.inv at hr₁
        change qMap r₂ = s₂ ≫ isoZ.inv at hr₂
        have hEq : homMk unit ≫ r₁ = homMk unit ≫ r₂ := by
          apply ff.map_injective
          change qMap (homMk unit ≫ r₁) = qMap (homMk unit ≫ r₂)
          rw [hqComp, hqComp, hqHomMk, hr₁, hr₂, ← Category.assoc, ← Category.assoc, hs]
        have hr : r₁ = r₂ := hBijC.1 hEq
        have hIso : s₁ ≫ isoZ.inv = s₂ ≫ isoZ.inv := by rw [← hr₁, ← hr₂, hr]
        rwa [cancel_mono isoZ.inv] at hIso
      · intro g
        obtain ⟨g₀, hg₀⟩ := ff.map_surjective (X := HomotopyCategory.mk (overcategoryVertex ev))
          (Y := HomotopyCategory.mk z) (g ≫ isoZ.inv)
        change qMap g₀ = g ≫ isoZ.inv at hg₀
        obtain ⟨r, hr⟩ := hBijC.2 g₀
        dsimp only at hr
        refine ⟨qMap r ≫ isoZ.hom, ?_⟩
        dsimp only
        rw [← Category.assoc, ← hqHomMk, ← hqComp, hr, hg₀, Category.assoc, isoZ.inv_hom_id,
          Category.comp_id]
  refine ⟨q ≫ ι, by rw [← Category.assoc, hconst, SSet.const_comp]; rfl,
    hq.comp_truncatedObjects_ι hXfin, a.val, ev.map ι,
    by rw [← Category.assoc, ← hev, SSet.yonedaEquiv_symm_comp]; rfl,
    Q.app (op ⦋0⦌) t, hQtNeg2, ?_⟩
  have hv : Q.app (op ⦋0⦌) (overcategoryVertex ev) = overcategoryVertex (ev.map ι) :=
    pointSliceMap_overcategoryVertex ι ev
  exact hv ▸ ⟨unit.map Q, hQUnitLoc⟩

/-- In `C = truncatedObjects d X` (`d : ℕ`), every Eilenberg–MacLane object of degree `k ≥ d + 1`
has final target. Consequently, for `d ≤ 1`, `HasCohomologicalDimensionLE C t ⊥` (and hence at `0`)
holds for every vertex `t`. -/
private theorem isFinal_target_of_isEilenbergMacLaneObject_truncatedObjects
    (hX : IsInfinityTopos.{0, 1} X) (d : ℕ) {k : ℕ} (hk : d + 1 ≤ k)
    {p : ((ihom (Δ[1] : SSet.{1})).obj (truncatedObjects (d : ℤ) X : SSet.{1})) _⦋0⦌}
    (hp : IsEilenbergMacLaneObject k p) :
    IsFinal (truncatedObjects (d : ℤ) X : SSet.{1})
      ((arrowEndpoint (truncatedObjects (d : ℤ) X : SSet.{1}) 1).app (op ⦋0⦌) p) := by
  let C : SSet.{1} := (truncatedObjects (d : ℤ) X : SSet.{1})
  let ι : C ⟶ X := (truncatedObjects (d : ℤ) X).ι
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let : C.Quasicategory := fullSubcategory_quasicategory _
  have hXfin : AdmitsFiniteColimits X.op := admitsFiniteColimits_op_of_isInfinityTopos hX
  obtain ⟨hs, -, hconn⟩ := isEilenbergMacLaneObject_iff.1 hp
  let s : C _⦋0⦌ := (arrowEndpoint C 0).app (op ⦋0⦌) p
  let x : C _⦋0⦌ := (arrowEndpoint C 1).app (op ⦋0⦌) p
  have hsX : IsFinal X (ι.app (op ⦋0⦌) s) :=
    (isTruncatedObject_neg_two_iff_isFinal s.val).1
      ((isTruncatedObject_truncatedObjects_iff hXfin s).1
        ((isTruncatedObject_neg_two_iff_isFinal s).2 hs))
  obtain ⟨e, he₁, he₀⟩ := hs.exists_hom x
  let f : Edge x s := Edge.mk e he₁ he₀
  have hfC : IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
    (isNConnectiveObject_iff hs f).1 hconn
  let sec : Edge s x := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge p
  obtain ⟨hTsX⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hsX).isTerminal_homotopyCategory
  have hSecComp : homMk (sec.map ι) ≫ homMk (f.map ι) = homMk (Edge.id (ι.app (op ⦋0⦌) s)) :=
    hTsX.hom_ext _ _
  have hIdIso : IsIso (homMk (Edge.id (ι.app (op ⦋0⦌) s))) := by
    rw [HomotopyCategory.homMk_id]; infer_instance
  have hfEffX : IsEffectiveEpimorphism (f.map ι) :=
    hX.connectivityAmbient.isEffectiveEpimorphism_of_comp hSecComp
      (isEffectiveEpimorphism_of_isIso _ hIdIso)
  have hfConnX : IsNConnective (connectivityDegreeOfInt ((d : ℤ) + 1)) (f.map ι) := by
    have hEq : connectivityDegreeOfInt ((d : ℤ) + 1) =
        (((d + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) := by
      have : ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, connectivityDegreeOfInt_natCast]
    rw [hEq, isNConnective_coe_iff]
    refine ⟨hfEffX, fun j hj ↦ ?_⟩
    have hjd : j < d + 1 := WithTop.coe_lt_coe.1 hj
    have hj_lt_k : j < k := Nat.lt_of_lt_of_le hjd hk
    have hjk : ((j : WithTop ℕ) : WithBot (WithTop ℕ)) < ((k : WithTop ℕ) : WithBot (WithTop ℕ)) :=
      WithBot.coe_lt_coe.2 (WithTop.coe_lt_coe.2 hj_lt_k)
    have hxTrivC : HasTrivialHomotopyGroup x j := hfC.hasTrivialHomotopyGroup_source hs hjk
    have hxTrivX : HasTrivialHomotopyGroup x.val j :=
      hasTrivialHomotopyGroup_val_of_truncatedObjects hX d hxTrivC
    have hTrivKan :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection (ι.app (op ⦋0⦌) s)).1 hsX
    have hProjV : (simplicialOvercategoryProjection
        (SSet.const (ι.app (op ⦋0⦌) s) : (Δ[0] : SSet.{1}) ⟶ X)).app
        (op ⦋0⦌) (overcategoryVertex (f.map ι)) = x.val :=
      simplicialOvercategoryProjection_overcategoryVertex (f.map ι)
    let : (simplicialOvercategory
        (SSet.const (ι.app (op ⦋0⦌) s) : (Δ[0] : SSet.{1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    exact (hasTrivialHomotopyGroup_iff_of_trivialKanFibration hTrivKan
      (overcategoryVertex (f.map ι)) j).2 (hProjV.symm ▸ hxTrivX)
  have hfTruncX : IsTruncatedMorphism (d : ℤ) (f.map ι) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism
      (((isTruncatedObject_neg_two_iff_isFinal _).2 hsX).mono (by omega)) (f.map ι)).1
      (isTruncatedObject_val x)
  have hfIsoX : IsIso (homMk (f.map ι)) :=
    hX.connectivityAmbient.isIso_homMk_of_isNConnective_of_isTruncatedMorphism hfConnX hfTruncX
  have hxFinalX : IsFinal X x.val :=
    (SimplicialMap.isHFinal_iff_isFinal x.val).1
      ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (homMk (f.map ι)))).2
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hsX))
  exact (isTruncatedObject_neg_two_iff_isFinal x).1
    ((isTruncatedObject_truncatedObjects_iff hXfin x).2
      ((isTruncatedObject_neg_two_iff_isFinal x.val).2 hxFinalX))

/-- For `d ≤ 1`, `C = truncatedObjects d X` satisfies `HasCohomologicalDimensionLE C t ⊥` (and
therefore `HasCohomologicalDimensionLE C t 0`) for every vertex `t`. -/
private theorem hasCohomologicalDimensionLE_bot_truncatedObjects
    (hX : IsInfinityTopos.{0, 1} X) {d : ℕ} (hd : d ≤ 1)
    (t : (truncatedObjects (d : ℤ) X : SSet.{1}) _⦋0⦌) :
    letI : X.Quasicategory := hX.connectivityAmbient.quasicategory
    letI : (truncatedObjects (d : ℤ) X : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
    HasCohomologicalDimensionLE (truncatedObjects (d : ℤ) X : SSet.{1}) t ⊥ := by
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let : (truncatedObjects (d : ℤ) X : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  exact hasCohomologicalDimensionLE_bot_of_forall_isFinal_of_two_le fun k hk p hp ↦
    isFinal_target_of_isEilenbergMacLaneObject_truncatedObjects hX d (by omega) hp

/-- Lifting an effective epimorphism between `d`-truncated objects from `X` to
`truncatedObjects d X`. -/
private theorem isEffectiveEpimorphism_truncatedObjects
    (hX : IsInfinityTopos.{0, 1} X) (d : ℕ)
    {x s : (truncatedObjects (d : ℤ) X : SSet.{1}) _⦋0⦌}
    (f : Edge x s) (hf : IsEffectiveEpimorphism (f.map (truncatedObjects (d : ℤ) X).ι)) :
    IsEffectiveEpimorphism f := by
  let C : SSet.{1} := (truncatedObjects (d : ℤ) X : SSet.{1})
  let ι : C ⟶ X := (truncatedObjects (d : ℤ) X).ι
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let : C.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨V, hVcech, hVres⟩ := hf
  have hVrange : Subcomplex.range V ≤ truncatedObjects (d : ℤ) X := by
    refine range_le_fullSubcategory_of_vertices _ V fun v ↦ ?_
    change IsTruncatedObject (d : ℤ) (V.app (op ⦋0⦌) v)
    have hLim : IsLimitDiagram
        (PointwiseKanExtension.inducedRightCommaCone (truncatedAugmentedSimplexProperty 0) V v) :=
      (isCechNerve_iff_isPointwiseRightKan V).1 hVcech.1 v
    have hApexEq : limitConeApex
        (PointwiseKanExtension.inducedRightCommaCone (truncatedAugmentedSimplexProperty 0) V v) =
        V.app (op ⦋0⦌) v := by
      unfold limitConeApex PointwiseKanExtension.inducedRightCommaCone
      have h1 : (simplicialJoinInl (Δ[0] : SSet.{1}) _ ≫
          PointwiseKanExtension.coLinkEvaluation
            (fullSubcategory _ (truncatedAugmentedSimplexProperty 0)).ι
            (SSet.yonedaEquiv.symm v) ≫ V) = SSet.yonedaEquiv.symm v ≫ V := by
        rw [← Category.assoc, PointwiseKanExtension.coLinkEvaluation_inl]
      have h2 := congrArg SSet.yonedaEquiv h1
      simp only [SSet.yonedaEquiv_comp] at h2
      exact h2
    rw [← hApexEq]
    refine hLim.isTruncatedObject (k := (d : ℤ)) fun w ↦ ?_
    have hBase : (simplicialJoinInr (Δ[0] : SSet.{1}) _ ≫
        PointwiseKanExtension.inducedRightCommaCone (truncatedAugmentedSimplexProperty 0) V v) =
        PointwiseKanExtension.coLinkProjection
          (fullSubcategory _ (truncatedAugmentedSimplexProperty 0)).ι
          (SSet.yonedaEquiv.symm v) ≫
          (fullSubcategory _ (truncatedAugmentedSimplexProperty 0)).ι ≫ V := by
      rw [PointwiseKanExtension.inducedRightCommaCone, ← Category.assoc,
        PointwiseKanExtension.coLinkEvaluation_inr, Category.assoc]
    rw [hBase]
    let uSub := (PointwiseKanExtension.coLinkProjection
      (fullSubcategory _ (truncatedAugmentedSimplexProperty 0)).ι
      (SSet.yonedaEquiv.symm v)).app (op ⦋0⦌) w
    have huProp : (truncatedAugmentedSimplexProperty.{1} 0) (HomotopyCategory.mk uSub.val) :=
      (mem_fullSubcategory_obj_zero _ _).1 uSub.property
    change IsTruncatedObject (d : ℤ) (V.app (op ⦋0⦌) uSub.val)
    rcases hu0 : (uSub.val.obj 0).unop with ⟨m⟩
    cases m with
    | star =>
      have hu : uSub.val = augmentedEmptyVertex :=
        ComposableArrows.ext₀ (Opposite.unop_injective hu0)
      rw [hu, hVcech.augmentation]
      exact isTruncatedObject_val s
    | of k =>
      have hkLe : (k.len : ℤ) ≤ 0 := by
        change augmentedSimplexDegree ((AsSmall.down).obj ((uSub.val.obj 0).unop)) ≤ 0 at huProp
        rw [hu0] at huProp
        exact huProp
      have hk0 : k.len = 0 := by omega
      have hkEq : k = ⦋0⦌ := by
        cases k with | mk len => cases hk0; rfl
      have hu : uSub.val = augmentedSimplexVertex.{1} 0 := by
        apply ComposableArrows.ext₀
        apply Opposite.unop_injective
        change (uSub.val.obj 0).unop = _
        rw [hu0, hkEq]
        rfl
      have hDeg0 : V.app (op ⦋0⦌) (augmentedSimplexVertex.{1} 0) = x.val := by
        change V.app (op ⦋0⦌) (augmentedSimplexVertex.{1} 0) = ι.app (op ⦋0⦌) x
        rw [← augmentationEdge_δ_one, ← (f.map ι).src_eq, ← hVcech.2]
        exact ConcreteCategory.congr_hom (V.naturality (SimplexCategory.δ (1 : Fin 2)).op)
          augmentationEdge
      rw [hu, hDeg0]
      exact isTruncatedObject_val x
  let V' : AugmentedSimplicialObjectIn C := Subcomplex.lift V hVrange
  have hV'ι : V' ≫ ι = V := Subcomplex.lift_ι V hVrange
  have hV'cech : IsCechNerveOf V' f := by
    refine ⟨?_, ?_⟩
    · rw [isCechNerve_iff V']
      refine ⟨fun n S T σ hU hI ↦ ?_, ?_⟩
      · apply IsLimitDiagram.isLimitDiagram_truncatedObjects
        have hforget : V'.forget ≫ ι = V.forget := by
          rw [AugmentedSimplicialObjectIn.forget_eq, AugmentedSimplicialObjectIn.forget_eq,
            Category.assoc, hV'ι]
        rw [← SimplicialObjectRestriction.faceSquareDiagram_comp, hforget]
        exact ((isCechNerve_iff V).1 hVcech.1).1 n S T σ hU hI
      · apply IsLimitDiagram.isLimitDiagram_truncatedObjects
        rw [← augmentationPullbackSquare_comp, hV'ι]
        exact ((isCechNerve_iff V).1 hVcech.1).2
    · apply Subtype.ext
      change (V' ≫ ι).app (op ⦋1⦌) augmentationEdge = (f.map ι).edge
      rw [hV'ι]
      exact hVcech.2
  have hV'res : IsSimplicialResolution V' := by
    unfold IsSimplicialResolution
    refine isColimitDiagram_of_fullSubcategory (truncatedObjectProperty (d : ℤ) X) _ ?_
    have hEq : augmentedSimplicialObjectConeEquiv C V' ≫ ι =
        augmentedSimplicialObjectConeEquiv X V := by
      rw [augmentedSimplicialObjectConeEquiv_apply, augmentedSimplicialObjectConeEquiv_apply,
        Category.assoc, hV'ι]
    rw [hEq]
    exact hVres
  exact ⟨V', hV'cech, hV'res⟩

/-- Lifting `HasTrivialHomotopyGroup` from `X` to `truncatedObjects d X` (`d : ℕ`). -/
private theorem hasTrivialHomotopyGroup_truncatedObjects_of_val
    (hX : IsInfinityTopos.{0, 1} X) (d : ℕ)
    {x : (truncatedObjects (d : ℤ) X : SSet.{1}) _⦋0⦌} {k : ℕ}
    (hx : HasTrivialHomotopyGroup x.val k) :
    HasTrivialHomotopyGroup x k := by
  let C : SSet.{1} := (truncatedObjects (d : ℤ) X : SSet.{1})
  let ι : C ⟶ X := (truncatedObjects (d : ℤ) X).ι
  let : X.Quasicategory := hX.connectivityAmbient.quasicategory
  let : C.Quasicategory := fullSubcategory_quasicategory _
  have hXfin : AdmitsFiniteColimits X.op := admitsFiniteColimits_op_of_isInfinityTopos hX
  have hιFF : SimplicialMap.IsFullyFaithful ι := isFullyFaithful_fullSubcategory_ι _
  have hιLex : IsLeftExact ι := isLeftExact_truncatedObjects_ι hXfin (d : ℤ)
  change HasTrivialHomotopyGroup (ι.app (op ⦋0⦌) x) k at hx
  obtain ⟨q, hconst, hq, a, ev, hev, t, ht, unit, hunit⟩ := hx
  have hqRange : Subcomplex.range q ≤ truncatedObjects (d : ℤ) X := by
    refine hq.range_le_truncatedObjects fun v ↦ ?_
    have hv : (simplicialJoinInr (Δ[0] : SSet.{1}) (∂Δ[k + 1] : SSet.{1}) ≫ q).app (op ⦋0⦌) v =
        ι.app (op ⦋0⦌) x := by
      rw [hconst]; exact const_app_zero (ι.app (op ⦋0⦌) x) v
    exact hv.symm ▸ isTruncatedObject_val x
  let qC : simplicialJoin (Δ[0] : SSet.{1}) (∂Δ[k + 1] : SSet.{1}) ⟶ C := Subcomplex.lift q hqRange
  have hqCι : qC ≫ ι = q := Subcomplex.lift_ι q hqRange
  have hqCconst : simplicialJoinInr (Δ[0] : SSet.{1}) (∂Δ[k + 1] : SSet.{1}) ≫ qC =
      SSet.const x := by
    apply (cancel_mono ι).1
    rw [Category.assoc, hqCι, hconst, SSet.const_comp]
  have hqClim : IsLimitDiagram qC :=
    IsLimitDiagram.isLimitDiagram_truncatedObjects (hqCι.symm ▸ hq)
  let evMap : (Δ[1] : SSet.{1}) ⟶ C := sphereEvaluationEdge k ≫ qC
  have hevMapι : evMap ≫ ι = SSet.yonedaEquiv.symm ev.edge := by
    simp only [evMap, Category.assoc, hqCι, hev]
  have hevEdgeVal : (SSet.yonedaEquiv evMap).val = ev.edge := by
    have h1 := congrArg SSet.yonedaEquiv hevMapι
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
    exact h1
  let aC : C _⦋0⦌ := C.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv evMap)
  have haC_val : aC.val = a := by
    have h2 : aC.val = X.map (SimplexCategory.δ (1 : Fin 2)).op ev.edge := by
      change (ι.app (op ⦋0⦌)) (C.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv evMap)) = _
      rw [← hevEdgeVal]
      exact (ConcreteCategory.congr_hom (ι.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        (SSet.yonedaEquiv evMap)).symm
    exact h2.trans ev.src_eq
  have hevTgt : C.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv evMap) = x := by
    apply Subtype.ext
    have h2 : (C.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv evMap)).val =
        X.map (SimplexCategory.δ (0 : Fin 2)).op ev.edge := by
      change (ι.app (op ⦋0⦌)) (C.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv evMap)) = _
      rw [← hevEdgeVal]
      exact (ConcreteCategory.congr_hom (ι.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        (SSet.yonedaEquiv evMap)).symm
    exact h2.trans ev.tgt_eq
  let evC : Edge aC x := Edge.mk (SSet.yonedaEquiv evMap) rfl hevTgt
  let Q := pointSliceMap ι x
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory
      (SSet.const (ι.app (op ⦋0⦌) x) : (Δ[0] : SSet.{1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hQFF : SimplicialMap.IsFullyFaithful Q := hιFF.isFullyFaithful_pointSliceMap x
  let tC := overcategoryVertex (Edge.id x)
  have htC : IsTruncatedObject (-2) tC :=
    (isTruncatedObject_neg_two_iff_isFinal tC).2 (isFinal_overcategoryVertex_id x)
  have htCZero : IsTruncatedObject 0 tC := htC.mono (by decide)
  obtain ⟨hT⟩ := ((SimplicialMap.isHFinal_iff_isFinal tC).2
    (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory
  obtain ⟨uEdge, -⟩ : ∃ e : Edge (overcategoryVertex evC) tC,
      homMk e = hT.from (HomotopyCategory.mk (overcategoryVertex evC)) :=
    exists_edge_of_homotopyCategory_hom
      (hT.from (HomotopyCategory.mk (overcategoryVertex evC)))
  have huLoc : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm uEdge.edge) := by
    refine isLocalizationMorphism_zero_of_bijective uEdge htCZero fun z hz ↦ ?_
    obtain ⟨ff⟩ := hQFF.ordinary
    have hCLim : ∀ (K : SSet.{1}) [K.Finite] (p : K ⟶ C),
        ∃ r : simplicialJoin (Δ[0] : SSet.{1}) K ⟶ C,
          simplicialJoinInr (Δ[0] : SSet.{1}) K ≫ r = p ∧ IsLimitDiagram r := fun K _ p ↦ by
      obtain ⟨r, hr, hlim, -⟩ := exists_isLimitDiagram_truncatedObjects hXfin (d : ℤ) p
      exact ⟨r, hr, hlim⟩
    have hQLex : IsLeftExact Q := hιLex.isLeftExact_pointSliceMap hCLim x
    have hQSliceLim : ∀ (K : SSet.{1}) [K.Finite]
        (p : K ⟶ simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ C)),
        ∃ r : simplicialJoin (Δ[0] : SSet.{1}) K ⟶
            simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ C),
          simplicialJoinInr (Δ[0] : SSet.{1}) K ≫ r = p ∧ IsLimitDiagram r := by
      intro K _ p
      have : (simplicialJoin K (Δ[0] : SSet.{1})).Finite := finite_rightCone K
      obtain ⟨r, hr, hlim⟩ := hCLim _ (overcategoryJoinDiagram _ p)
      obtain ⟨c, hc, -, hclim⟩ := exists_limitDiagram_overcategory _ p hr hlim
      exact ⟨c, hc, hclim⟩
    have hQzZero : IsTruncatedObject 0 (Q.app (op ⦋0⦌) z) :=
      hQLex.isTruncatedObject_map (fun K _ p ↦ by
        obtain ⟨r, hr, hlim⟩ := hQSliceLim K p
        exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨r, hr⟩, by
          rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]⟩) 0 hz
    have hSrcEq : Q.app (op ⦋0⦌) (overcategoryVertex evC) = overcategoryVertex ev := by
      rw [pointSliceMap_overcategoryVertex ι evC]
      have hevEq : (evC.map ι).edge = ev.edge := hevEdgeVal
      have hOver : ∀ {a₁ a₂ : X _⦋0⦌} (e₁ : Edge a₁ (ι.app (op ⦋0⦌) x))
          (e₂ : Edge a₂ (ι.app (op ⦋0⦌) x)),
          a₁ = a₂ → e₁.edge = e₂.edge → overcategoryVertex e₁ = overcategoryVertex e₂ := by
        rintro a₁ _ e₁ e₂ rfl he
        exact congrArg overcategoryVertex (Edge.ext he)
      exact hOver (evC.map ι) ev haC_val hevEq
    have hQtFinal : IsFinal _ (Q.app (op ⦋0⦌) tC) := by
      rw [pointSliceMap_overcategoryVertex ι (Edge.id x)]
      exact isFinal_overcategoryVertex_id (ι.app (op ⦋0⦌) x)
    obtain ⟨hT1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hQtFinal).isTerminal_homotopyCategory
    obtain ⟨hT2⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1 ht).isTerminal_homotopyCategory
    let isoT : HomotopyCategory.mk (Q.app (op ⦋0⦌) tC) ≅ HomotopyCategory.mk t :=
      hT1.uniqueUpToIso hT2
    let isoS : HomotopyCategory.mk (Q.app (op ⦋0⦌) (overcategoryVertex evC)) ≅
        HomotopyCategory.mk (overcategoryVertex ev) :=
      eqToIso (congrArg HomotopyCategory.mk hSrcEq)
    have hSq : homMk (uEdge.map Q) ≫ isoT.hom = isoS.hom ≫ homMk unit :=
      hT2.hom_ext _ _
    have hBijX := hunit.bijective_homMk_comp (z := Q.app (op ⦋0⦌) z) hQzZero
    let qMap {u v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ C)) _⦋0⦌}
        (φ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v) :
        HomotopyCategory.mk (Q.app (op ⦋0⦌) u) ⟶ HomotopyCategory.mk (Q.app (op ⦋0⦌) v) :=
      (mapHomotopyCategory Q).map φ
    have hqComp {u v w} (φ : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v)
        (ψ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
        qMap (φ ≫ ψ) = qMap φ ≫ qMap ψ := Functor.map_comp (mapHomotopyCategory Q) φ ψ
    have hqHomMk {u v} (e : Edge u v) : qMap (homMk e) = homMk (e.map Q) :=
      mapHomotopyCategory_map_homMk Q e
    constructor
    · intro s₁ s₂ hs
      dsimp only at hs
      apply ff.map_injective
      change qMap s₁ = qMap s₂
      have h1 : homMk unit ≫ (isoT.inv ≫ qMap s₁) = homMk unit ≫ (isoT.inv ≫ qMap s₂) := by
        rw [← cancel_epi isoS.hom, ← Category.assoc, ← hSq, Category.assoc, isoT.hom_inv_id_assoc,
          ← Category.assoc, ← hSq, Category.assoc, isoT.hom_inv_id_assoc,
          ← hqHomMk, ← hqComp, ← hqComp, hs]
      have h2 := hBijX.1 h1
      rwa [cancel_epi isoT.inv] at h2
    · intro g
      obtain ⟨r, hr⟩ := hBijX.2 (isoS.inv ≫ qMap g)
      dsimp only at hr
      obtain ⟨s, hs⟩ := ff.map_surjective (X := HomotopyCategory.mk tC)
        (Y := HomotopyCategory.mk z) (isoT.hom ≫ r)
      change qMap s = isoT.hom ≫ r at hs
      refine ⟨s, ff.map_injective ?_⟩
      change qMap (homMk uEdge ≫ s) = qMap g
      rw [hqComp, hqHomMk, hs, ← Category.assoc, hSq, Category.assoc, hr, isoS.hom_inv_id_assoc]
  exact ⟨qC, hqCconst, hqClim, aC, evC, Equiv.symm_apply_apply _ _, tC, htC, uEdge, huLoc⟩

end TruncatedSubcategoryHelpers

/-! ### 4. Negative separation at `n = ⊥` (`-1`) with a final basepoint -/

/-- The quasicategory `C₀ = truncatedObjects 0 spaces.{0}` of `0`-truncated spaces. -/
private abbrev discSpaces : SSet.{1} := (truncatedObjects 0 spaces.{0} : SSet.{1})

private abbrev ptDisc : discSpaces _⦋0⦌ :=
  ⟨ptObj, (mem_fullSubcategory_obj_zero _ _).2
    (((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by decide))⟩

private abbrev boolDisc : discSpaces _⦋0⦌ :=
  ⟨xBool, (mem_fullSubcategory_obj_zero _ _).2 (isTruncatedObject_ofKan_discreteKan Bool)⟩

/-- **Negative separation at `n = ⊥` (`-1`) with `IsFinal C₀ ptDisc`.**
In `C₀ = truncatedObjects 0 spaces.{0}`, canonical cohomological dimension `≤ -1` holds
(`HasCohomologicalDimensionLE C₀ ptDisc ⊥`), yet Eilenberg–MacLane cohomological dimension `≤ -1`
fails (`¬ HasEilenbergMacLaneCohomologicalDimLE C₀ ptDisc ⊥`), witnessed at degree `k = 0` by the
two-point discrete space `xBool` with distinct global sections `inlBool ≠ inrBool`. -/
example :
    letI : discSpaces.Quasicategory := fullSubcategory_quasicategory _
    IsFinal discSpaces ptDisc ∧
      HasCohomologicalDimensionLE discSpaces ptDisc ⊥ ∧
      ¬ HasEilenbergMacLaneCohomologicalDimLE discSpaces ptDisc ⊥ := by
  let : discSpaces.Quasicategory := fullSubcategory_quasicategory _
  have hXfin : AdmitsFiniteColimits spaces.{0}.op :=
    admitsFiniteColimits_op_of_isInfinityTopos isInfinityTopos_spaces
  have hFinal : IsFinal discSpaces ptDisc :=
    (isTruncatedObject_neg_two_iff_isFinal ptDisc).1
      ((isTruncatedObject_truncatedObjects_iff hXfin ptDisc).2
        ((isTruncatedObject_neg_two_iff_isFinal ptObj).2 isFinal_pt))
  have hCoh : HasCohomologicalDimensionLE discSpaces ptDisc ⊥ :=
    hasCohomologicalDimensionLE_bot_truncatedObjects isInfinityTopos_spaces (d := 0) (by omega) ptDisc
  refine ⟨hFinal, hCoh, fun hEM ↦ ?_⟩
  rw [hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory] at hEM
  let inlC : Edge ptDisc boolDisc := liftEdgeTruncated (spacesEdge inlBool)
  let inrC : Edge ptDisc boolDisc := liftEdgeTruncated (spacesEdge (SSet.const true : pt ⟶ discBool))
  let toPtC : Edge boolDisc ptDisc := liftEdgeTruncated (spacesEdge (toPt discBool))
  have hEffX : IsEffectiveEpimorphism (toPtC.map (truncatedObjects 0 spaces.{0}).ι) := by
    have hEq : toPtC.map (truncatedObjects 0 spaces.{0}).ι = spacesEdge (toPt discBool) :=
      Edge.ext rfl
    have hIdIso : IsIso (homMk (Edge.id ptObj)) := by
      rw [HomotopyCategory.homMk_id]; infer_instance
    rw [hEq]
    exact spacesAmbient.isEffectiveEpimorphism_of_comp (comp_eq inlBool)
      (isEffectiveEpimorphism_of_isIso _ hIdIso)
  have hEffC : IsEffectiveEpimorphism toPtC :=
    isEffectiveEpimorphism_truncatedObjects isInfinityTopos_spaces 0 toPtC hEffX
  have hEM0 : IsEilenbergMacLaneObject 0 (arrowVertexOfEdge inlC) :=
    (isEilenbergMacLaneObject_arrowVertexOfEdge_iff inlC).2
      ⟨hFinal,
        (isTruncatedObject_truncatedObjects_iff hXfin boolDisc).2 (isTruncatedObject_val boolDisc),
        (isNConnectiveObject_iff hFinal toPtC).2 ((isNConnective_zero_iff toPtC).2 hEffC)⟩
  have hSub := (hEM 0 (WithBot.bot_lt_coe 0) (arrowVertexOfEdge inlC) hEM0).2
  rw [arrowVertexOfEdge_endpoint_one] at hSub
  have hEq : homMk inlC = homMk inrC := hSub.elim _ _
  have hEqX := congrArg (mapHomotopyCategory (truncatedObjects 0 spaces.{0}).ι).map hEq
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hEqX
  have hEqSpaces : homMk (spacesEdge inlBool) =
      homMk (spacesEdge (SSet.const true : pt ⟶ discBool)) := hEqX
  have hpt : SSet.mapπ₀ (spacesHom (spacesEdge inlBool)).hom (SSet.π₀.mk (X := pt) PUnit.unit) =
      SSet.mapπ₀ (spacesHom (spacesEdge (SSet.const true : pt ⟶ discBool))).hom
        (SSet.π₀.mk (X := pt) PUnit.unit) :=
    congrFun (mapπ₀_spacesHom_eq_of_homMk_eq hEqSpaces) (SSet.π₀.mk (X := pt) PUnit.unit)
  have hhom (k : pt ⟶ discBool) : (spacesHom (spacesEdge k)).hom = k :=
    congrArg (fun φ : KanCat.of pt ⟶ KanCat.of discBool ↦ φ.hom) (spacesHom_spacesEdge k)
  rw [hhom inlBool, hhom (SSet.const true)] at hpt
  have hlift := congrArg (SSet.π₀.lift (X := discBool) (fun b : Bool ↦ b)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) hpt
  exact Bool.false_ne_true hlift

/-! ### 5. Negative separation at `n = 0` (and `n = ⊥`) with a final basepoint -/

/-- The slice `∞`-topos `𝒮_{/B(ℤ/2)}`. -/
private abbrev sliceB2 : SSet.{1} :=
  simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})

/-- The quasicategory `C₁ = truncatedObjects 1 (𝒮_{/B(ℤ/2)})` of `1`-truncated objects over
`B(ℤ/2)`. -/
private abbrev trunc1SliceB2 : SSet.{1} :=
  (truncatedObjects 1 sliceB2 : SSet.{1})

/-- **Negative separation at `n = 0` (and `n = ⊥`) with `IsFinal C₁ t`.**
In `C₁ = truncatedObjects 1 (𝒮_{/B(ℤ/2)})` with final object `t = id_{B(ℤ/2)}`:
- `HasCohomologicalDimensionLE C₁ t 0` (and `⊥`) holds because every Eilenberg–MacLane object of
  degree `k ≥ 2` in `C₁` is final;
- `¬ HasEilenbergMacLaneCohomologicalDimLE C₁ t 0` (and `⊥`), witnessed at degree `k = 1` by the
  constant `B(ℤ/2)`-bundle `B(ℤ/2) × B(ℤ/2) ⟶ B(ℤ/2)`, which is a degree-1 Eilenberg–MacLane
  object in `C₁` with two non-homotopic global sections (the diagonal and the constant-basepoint
  section). -/
example :
    letI : sliceB2.Quasicategory := quasicategory_simplicialOvercategory _
    letI : trunc1SliceB2.Quasicategory := fullSubcategory_quasicategory _
    ∃ t : trunc1SliceB2 _⦋0⦌,
      IsFinal trunc1SliceB2 t ∧
      HasCohomologicalDimensionLE trunc1SliceB2 t ((0 : ℕ) : WithBot ℕ) ∧
      HasCohomologicalDimensionLE trunc1SliceB2 t ⊥ ∧
      ¬ HasEilenbergMacLaneCohomologicalDimLE trunc1SliceB2 t ((0 : ℕ) : WithBot ℕ) ∧
      ¬ HasEilenbergMacLaneCohomologicalDimLE trunc1SliceB2 t ⊥ := by
  let : sliceB2.Quasicategory := quasicategory_simplicialOvercategory _
  let : trunc1SliceB2.Quasicategory := fullSubcategory_quasicategory _
  have hTopos : IsInfinityTopos.{0, 1} sliceB2 :=
    isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces xB2
  have hXfin : AdmitsFiniteColimits sliceB2.op := admitsFiniteColimits_op_of_isInfinityTopos hTopos
  let tSlice : sliceB2 _⦋0⦌ := overcategoryVertex (Edge.id xB2)
  have htSlice : IsFinal sliceB2 tSlice := isFinal_overcategoryVertex_id xB2
  let tC : trunc1SliceB2 _⦋0⦌ :=
    ⟨tSlice, (mem_fullSubcategory_obj_zero _ _).2
      (((isTruncatedObject_neg_two_iff_isFinal tSlice).2 htSlice).mono (by decide))⟩
  have htC : IsFinal trunc1SliceB2 tC :=
    (isTruncatedObject_neg_two_iff_isFinal tC).1
      ((isTruncatedObject_truncatedObjects_iff hXfin tC).2
        ((isTruncatedObject_neg_two_iff_isFinal tSlice).2 htSlice))
  have hCohBot : HasCohomologicalDimensionLE trunc1SliceB2 tC ⊥ :=
    hasCohomologicalDimensionLE_bot_truncatedObjects hTopos (d := 1) le_rfl tC
  have hCoh0 : HasCohomologicalDimensionLE trunc1SliceB2 tC ((0 : ℕ) : WithBot ℕ) :=
    hCohBot.mono bot_le
  -- Construct `P = B(ℤ/2) × B(ℤ/2)` in `spaces.{0}` as a pullback of `B(ℤ/2) ⟶ pt ← B(ℤ/2)`.
  obtain ⟨P, pr1, pr2, S, hS, hsq⟩ :=
    exists_isPullbackSquare_isSquareWithSides spacesAmbient.isCartesianFibration
      (spacesEdge (toPt B2)) (spacesEdge (toPt B2))
  have hB2_trunc1 : IsTruncatedObject 1 xB2 :=
    ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff (spacesEdge basepoint)).1
      isEilenbergMacLaneObject_pointedB2).2.1
  have hB2_conn1 : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdge (toPt B2)) :=
    (isNConnectiveObject_iff isFinal_pt (spacesEdge (toPt B2))).1
      (isConnectedObject_iff.1 isConnectedObject_xB2)
  have hpt_trunc1 : IsTruncatedObject 1 ptObj :=
    ((isTruncatedObject_neg_two_iff_isFinal ptObj).2 isFinal_pt).mono (by decide)
  -- `pr1 : P ⟶ xB2` is `1`-truncated and `1`-connective in `spaces.{0}` (pullback of `toPt B2`).
  have hpr1_trunc1 : IsTruncatedMorphism 1 pr1 :=
    hS.isTruncatedMorphism_left hsq
      ((isTruncatedObject_source_iff_isTruncatedMorphism hpt_trunc1 (spacesEdge (toPt B2))).1
        hB2_trunc1)
  have hpr1_conn1 : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) pr1 :=
    spacesAmbient.isNConnective_of_isPullbackSquare hS hsq hB2_conn1
  -- View `pr1 : P ⟶ xB2` as an object `eSlice` of `sliceB2`: it is `1`-truncated and `1`-connective.
  let eSlice : sliceB2 _⦋0⦌ := overcategoryVertex pr1
  have heSlice_trunc1 : IsTruncatedObject 1 eSlice :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory 1 pr1).1 hpr1_trunc1
  obtain ⟨fRaw, hf1, hf0⟩ := htSlice.exists_hom eSlice
  let fSlice : Edge eSlice tSlice := Edge.mk fRaw hf1 hf0
  have hfSlice_conn1 : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) fSlice := by
    rw [isNConnective_iff_map_sliceProjection _ isInfinityTopos_spaces.connectivityAmbient.exists_isInfinityColimit]
    have hIdIso : IsIso (homMk (overVertexEdgeStruct xB2 tSlice)) := by
      refine isIso_homMk_of_edge_eq (Edge.id xB2) _
        (overVertexEdgeStruct_overcategoryVertex (Edge.id xB2)).symm ?_
      rw [HomotopyCategory.homMk_id]; infer_instance
    have hcomp : homMk (fSlice.map (simplicialOvercategoryProjection _)) ≫
        homMk (overVertexEdgeStruct xB2 tSlice) =
        homMk (overVertexEdgeStruct xB2 eSlice) :=
      overEdge_comp_homMk xB2 fSlice
    exact (isNConnective_iff_of_commSq (Iso.refl _)
      (asIso (homMk (overVertexEdgeStruct xB2 tSlice)))
      (by simpa using hcomp) _).2
        ((isNConnective_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex pr1) _).2 hpr1_conn1)
  -- Construct two distinct global sections of `eSlice` over `xB2` (`pr1`-fiber):
  -- `diag = (id, id)` and `constSec = (id, toPt ≫ basepoint)`.
  obtain ⟨hTpt⟩ := isTerminal_mk isFinal_pt
  obtain ⟨diagHom, hdiag1, hdiag2⟩ := hS.exists_hom hsq.left hsq.top hsq.bottom hsq.right
    (𝟙 (HomotopyCategory.mk xB2)) (𝟙 (HomotopyCategory.mk xB2)) (hTpt.hom_ext _ _)
  obtain ⟨constHom, hconst1, hconst2⟩ := hS.exists_hom hsq.left hsq.top hsq.bottom hsq.right
    (𝟙 (HomotopyCategory.mk xB2))
    (homMk (spacesEdge (toPt B2)) ≫ homMk (spacesEdge basepoint)) (hTpt.hom_ext _ _)
  obtain ⟨diagSliceHom, hdiagSlice⟩ := exists_sourceHom_eq (f := Edge.id xB2) (g := pr1)
    diagHom (by rw [hdiag1, HomotopyCategory.homMk_id])
  obtain ⟨constSliceHom, hconstSlice⟩ := exists_sourceHom_eq (f := Edge.id xB2) (g := pr1)
    constHom (by rw [hconst1, HomotopyCategory.homMk_id])
  have hSecNe : diagSliceHom ≠ constSliceHom := by
    intro hEq
    have hBase : diagHom = constHom := by
      rw [← hdiagSlice, ← hconstSlice, hEq]
    have hPr2 : (𝟙 (HomotopyCategory.mk xB2)) =
        homMk (spacesEdge (toPt B2)) ≫ homMk (spacesEdge basepoint) := by
      rw [← hdiag2, hBase, hconst2]
    exact not_isIso_basepoint
      ⟨homMk (spacesEdge (toPt B2)), hTpt.hom_ext _ _, hPr2.symm⟩
  -- Lift `eSlice`, `fSlice`, and the two sections into `C₁ = trunc1SliceB2`.
  let eC : trunc1SliceB2 _⦋0⦌ := ⟨eSlice, (mem_fullSubcategory_obj_zero _ _).2 heSlice_trunc1⟩
  obtain ⟨diagEdge, hdiagEdge⟩ : ∃ e : Edge tSlice eSlice, homMk e = diagSliceHom :=
    exists_edge_of_homotopyCategory_hom diagSliceHom
  obtain ⟨constEdge, hconstEdge⟩ : ∃ e : Edge tSlice eSlice, homMk e = constSliceHom :=
    exists_edge_of_homotopyCategory_hom constSliceHom
  let diagC : Edge tC eC := liftEdgeTruncated diagEdge
  let constC : Edge tC eC := liftEdgeTruncated constEdge
  let fC : Edge eC tC := liftEdgeTruncated fSlice
  have hEffC : IsEffectiveEpimorphism fC :=
    isEffectiveEpimorphism_truncatedObjects hTopos 1 fC
      ((isNConnective_coe_iff fSlice 1).1 hfSlice_conn1).1
  have hConn1C : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) fC := by
    rw [isNConnective_coe_iff]
    refine ⟨hEffC, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := by
      have : j < 1 := WithTop.coe_lt_coe.1 hj
      omega
    subst hj0
    have hTrivSlice : HasTrivialHomotopyGroup eSlice 0 :=
      hfSlice_conn1.hasTrivialHomotopyGroup_source htSlice
        (WithBot.coe_lt_coe.2 (WithTop.coe_lt_coe.2 (by omega)))
    have hTrivC : HasTrivialHomotopyGroup eC 0 :=
      hasTrivialHomotopyGroup_truncatedObjects_of_val hTopos 1 hTrivSlice
    have hTrivKan := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection tC).1 htC
    let : (simplicialOvercategory (SSet.const tC : (Δ[0] : SSet.{1}) ⟶ trunc1SliceB2)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hProjV : (simplicialOvercategoryProjection
        (SSet.const tC : (Δ[0] : SSet.{1}) ⟶ trunc1SliceB2)).app (op ⦋0⦌)
        (overcategoryVertex fC) = eC :=
      simplicialOvercategoryProjection_overcategoryVertex fC
    exact (hasTrivialHomotopyGroup_iff_of_trivialKanFibration hTrivKan
      (overcategoryVertex fC) 0).2 (hProjV.symm ▸ hTrivC)
  have hEM1 : IsEilenbergMacLaneObject 1 (arrowVertexOfEdge diagC) :=
    (isEilenbergMacLaneObject_arrowVertexOfEdge_iff diagC).2
      ⟨htC,
        (isTruncatedObject_truncatedObjects_iff hXfin eC).2 heSlice_trunc1,
        (isNConnectiveObject_iff htC fC).2 hConn1C⟩
  have hNotEM0 : ¬ HasEilenbergMacLaneCohomologicalDimLE trunc1SliceB2 tC ((0 : ℕ) : WithBot ℕ) := by
    intro hEM
    rw [hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory] at hEM
    have hSub := (hEM 1 (WithBot.coe_lt_coe.2 (by omega : 0 < 1)) (arrowVertexOfEdge diagC) hEM1).2
    rw [arrowVertexOfEdge_endpoint_one] at hSub
    have hEq : homMk diagC = homMk constC := hSub.elim _ _
    have hEqX := congrArg (mapHomotopyCategory (truncatedObjects 1 sliceB2).ι).map hEq
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hEqX
    have hEqSlice : homMk diagEdge = homMk constEdge := hEqX
    rw [hdiagEdge, hconstEdge] at hEqSlice
    exact hSecNe hEqSlice
  have hNotEMBot : ¬ HasEilenbergMacLaneCohomologicalDimLE trunc1SliceB2 tC ⊥ :=
    fun h ↦ hNotEM0 (HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_mono bot_le h)
  exact ⟨tC, htC, hCoh0, hCohBot, hNotEM0, hNotEMBot⟩

end

end HigherToposTheory.Examples.CohomologicalDimensionComparison
