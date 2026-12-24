module

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.AdjointKappaContinuity
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter7.PosetColocalization

/-!
# Examples and negative control for HTT Proposition 5.5.7.2

1. **Positive witness (`Ind_{ℵ₀}(Δ[0])`)**: the identity adjunction on `Ind_{ℵ₀}(Δ[0])`
   instantiates `IsKappaAccessible`, `IsKappaAccessible.hasSmallKappaFilteredColimits`, and
   `isSmallKappaContinuous_iff_preservesKappaCompactObjects`.
2. **Positive witness (non-identity adjunction `nerve (Fin 1) ⇄ nerve (Fin 2)`)**: the Galois
   connection `0 ↦ 0 ⊣ collapse` between `nerve (Fin 1)` and `nerve (Fin 2)` instantiates
   `isKappaCompactObject_map_of_isSmallKappaContinuous`.
3. **Negative control (`κ`-accessibility of `C` is essential in Part 2)**:
   Let `OpenDown` be the complete lattice of open downward-closed subsets of `ℚ`, and consider
   the Galois connection `F : OpenDown ⇄ Set ℚ : G` where `F` is the inclusion and `G(A)` is the
   largest open downward-closed subset contained in `A`. Then:
   - `nerveMap F ⊣ nerveMap G` is an adjunction between quasicategories with `0`-small
     `ℵ₀`-filtered colimits;
   - the unique `ℵ₀`-compact object of `nerve (ULift OpenDown)` is `⊥ = ∅`, and `F(∅) = ∅` is
     initial hence `ℵ₀`-compact in `nerve (ULift (Set ℚ))`, so `nerveMap F` preserves all
     `ℵ₀`-compact objects;
   - yet `nerveMap G` is NOT `ℵ₀`-continuous (on the directed poset `Finset ℚ`,
     `⋃ s = Set.univ` has `G(Set.univ) = ⊤` whereas `G(s) = ⊥` for every finite `s`).
   Consequently, `isSmallKappaContinuous_of_preservesKappaCompactObjects` proves
   `¬ IsKappaAccessible.{0, 0} (nerve (ULift OpenDown)) Cardinal.aleph0.{0}`.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.AdjointKappaContinuity
open scoped Simplicial

namespace HigherToposTheory.Examples.AdjointKappaContinuity

noncomputable section

/-! ### Positive witness 1: `Ind_{ℵ₀}(Δ[0])` -/

private abbrev IndPoint : SSet.{1} := (indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0} : SSet.{1})

private theorem isKappaAccessible_indPoint :
    IsKappaAccessible.{0, 0} IndPoint Cardinal.aleph0.{0} :=
  ⟨Δ[0], inferInstance, 𝟙 IndPoint, categoricalEquivalences.id_mem _⟩

private theorem id_adjunction_indPoint :
    IsQuasicategoryLeftAdjoint (𝟙 IndPoint) (𝟙 IndPoint) :=
  isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (by rw [Category.comp_id]; exact AreHomotopic.refl _)
    (by rw [Category.comp_id]; exact AreHomotopic.refl _)

/-- Positive witness exercising `isSmallKappaContinuous_iff_preservesKappaCompactObjects` and
`IsKappaAccessible.hasSmallKappaFilteredColimits` on `Ind_{ℵ₀}(Δ[0])`. -/
theorem id_isSmallKappaContinuous_indPoint :
    IsSmallKappaContinuous.{1, 0, 0} (𝟙 IndPoint) Cardinal.aleph0.{0} :=
  (isSmallKappaContinuous_iff_preservesKappaCompactObjects Cardinal.isRegular_aleph0
    isKappaAccessible_indPoint
    (isKappaAccessible_indPoint.hasSmallKappaFilteredColimits Cardinal.isRegular_aleph0)
    id_adjunction_indPoint).2 fun _ hx ↦ hx

/-! ### Positive witness 2: non-identity adjunction `nerve (Fin 1) ⇄ nerve (Fin 2)` -/

private def fin1ToFin2 : Fin 1 →o Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
private def fin2ToFin1 : Fin 2 →o Fin 1 := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩

private theorem fin1ToFin2_galois : GaloisConnection fin1ToFin2 fin2ToFin1 :=
  fun a _ ↦ ⟨fun _ ↦ by fin_cases a; exact le_rfl, fun _ ↦ Fin.zero_le _⟩

private abbrev includeZero : nerve (Fin 1) ⟶ nerve (Fin 2) := nerveMap fin1ToFin2.monotone.functor
private abbrev collapseTwo : nerve (Fin 2) ⟶ nerve (Fin 1) := nerveMap fin2ToFin1.monotone.functor

private theorem includeZero_leftAdjoint :
    IsQuasicategoryLeftAdjoint includeZero collapseTwo :=
  isQuasicategoryLeftAdjoint_nerveMap (_root_.GaloisConnection.adjunction fin1ToFin2_galois)

private theorem hasSmallColimits_nerve_of_complete {U : Type u} [PartialOrder U]
    (hSup : ∀ s : Set U, ∃ u : U, IsLUB s u) (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u, v, w} (nerve U) κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit {K} _ _ p := (hasSmallColimits_nerve_iff.2 hSup) K p

private theorem isKappaCompactObject_of_isInitial_nerve {U : Type u} [PartialOrder U] [OrderBot U]
    (hSup : ∀ s : Set U, ∃ u : U, IsLUB s u) {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (x₀ : (nerve U) _⦋0⦌) (hx₀ : nerveEquiv x₀ = ⊥) :
    IsKappaCompactObject.{u, v, w} κ x₀ := by
  refine ⟨hasSmallColimits_nerve_of_complete hSup κ hκ, fun {K} _ hK c _ ↦ ?_⟩
  rw [isColimitDiagram_compactTestCone_iff]
  have hTriv : trivialKanFibrations
      (simplicialUndercategoryProjection (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ nerve U)) := by
    have hEq : x₀ = nerveEquiv.symm (⊥ : U) :=
      nerveEquiv.injective (hx₀.trans (Equiv.apply_symm_apply _ _).symm)
    rw [hEq]
    exact (trivialKanFibrations_simplicialUndercategoryProjection_nerve_iff (⊥ : U)).2
      ⟨Limits.IsInitial.ofUniqueHom (fun _ ↦ homOfLE bot_le) (fun _ _ ↦ Subsingleton.elim _ _)⟩
  let π := simplicialUndercategoryProjection (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ nerve U)
  let i := simplicialRightConeDiagram.app K
  let p₁ : pullback (pullback.snd π c) i ⟶ K := pullback.snd (pullback.snd π c) i
  let p₂ : pullback π c ⟶ simplicialRightCone K := pullback.snd π c
  let f : pullback (pullback.snd π c) i ⟶ pullback π c := pullback.fst (pullback.snd π c) i
  have hp₂ : simplicialGeometricWeakEquivalences p₂ :=
    simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback π c) hTriv)
  have hp₁ : simplicialGeometricWeakEquivalences p₁ :=
    simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback p₂ i)
        (trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback π c) hTriv))
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hi : simplicialGeometricWeakEquivalences i := by
    have hKwc : IsWeaklyContractible K := hK.isWeaklyContractible
    have hCwc : IsWeaklyContractible (simplicialRightCone K) :=
      isWeaklyContractible_simplicialRightCone K
    have hComp : i ≫ stdSimplex.isTerminalObj₀.from (simplicialRightCone K) =
        stdSimplex.isTerminalObj₀.from K := stdSimplex.isTerminalObj₀.hom_ext _ _
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hCwc (by rwa [hComp])
  have hSq : f ≫ p₂ = p₁ ≫ i := pullback.condition
  change simplicialGeometricWeakEquivalences f
  exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hp₂ (by
    rw [hSq]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hp₁ hi)

/-- Positive witness exercising `isKappaCompactObject_map_of_isSmallKappaContinuous` on the
non-identity adjunction `nerve (Fin 1) ⇄ nerve (Fin 2)`. -/
theorem includeZero_maps_compact :
    IsKappaCompactObject.{0, 0, 0} Cardinal.aleph0.{0}
      (includeZero.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 1))) := by
  have hFin1Sup : ∀ s : Set (Fin 1), ∃ u : Fin 1, IsLUB s u :=
    fun _ ↦ ⟨0, fun x _ ↦ by fin_cases x; exact le_rfl, fun _ _ ↦ Fin.zero_le _⟩
  have hFin2Sup : ∀ s : Set (Fin 2), ∃ u : Fin 2, IsLUB s u := fun s ↦ by
    by_cases h1 : (1 : Fin 2) ∈ s
    · exact ⟨1, fun _ _ ↦ Fin.le_last _, fun _ hb ↦ hb h1⟩
    · refine ⟨0, fun x hx ↦ ?_, fun _ _ ↦ Fin.zero_le _⟩
      fin_cases x
      · exact le_rfl
      · exact (h1 hx).elim
  have hCont : IsSmallKappaContinuous.{0, 0, 0} collapseTwo Cardinal.aleph0.{0} :=
    ⟨hasSmallColimits_nerve_of_complete hFin2Sup _ Cardinal.isRegular_aleph0, inferInstance,
      fun _ c _ ↦ (isColimitDiagram_nerve_iff _).2
        ⟨fun x _ ↦ by fin_cases x; exact le_rfl, fun _ _ ↦ Fin.zero_le _⟩⟩
  exact isKappaCompactObject_map_of_isSmallKappaContinuous includeZero_leftAdjoint hCont
    (isKappaCompactObject_of_isInitial_nerve hFin1Sup Cardinal.isRegular_aleph0
      (nerveEquiv.symm (0 : Fin 1)) (Equiv.apply_symm_apply _ _))

/-! ### Negative control: `κ`-accessibility of `C` is essential in HTT Proposition 5.5.7.2(2) -/

/-- Open downward-closed subsets of `ℚ`. -/
def OpenDown : Type 0 :=
  { S : Set ℚ // (∀ x ∈ S, ∀ y < x, y ∈ S) ∧ (∀ x ∈ S, ∃ y ∈ S, x < y) }

private local instance : PartialOrder OpenDown := Subtype.partialOrder _

private local instance : OrderBot OpenDown where
  bot := ⟨∅, ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩⟩
  bot_le _ := Set.empty_subset _

private def openDownIio (q : ℚ) : OpenDown :=
  ⟨Set.Iio q,
    ⟨fun _ hx _ hy ↦ lt_trans hy hx,
     fun _ hx ↦ let ⟨m, hxm, hmq⟩ := exists_between hx; ⟨m, hmq, hxm⟩⟩⟩

private def openToSet : ULift.{1} OpenDown →o ULift.{1} (Set ℚ) where
  toFun U := ULift.up U.down.val
  monotone' _ _ h := h

private def setToOpen : ULift.{1} (Set ℚ) →o ULift.{1} OpenDown where
  toFun A := ULift.up ⟨Set.ofPred (fun q : ℚ ↦ ∃ r : ℚ, q < r ∧ Set.Iio r ⊆ A.down),
    ⟨fun _ ⟨r, hqr, hSub⟩ _ hy ↦ ⟨r, lt_trans hy hqr, hSub⟩,
     fun _ ⟨r, hqr, hSub⟩ ↦
       let ⟨m, hqm, hmr⟩ := exists_between hqr
       ⟨m, ⟨r, hmr, hSub⟩, hqm⟩⟩⟩
  monotone' := fun _ _ h _ ⟨r, hqr, hSub⟩ ↦ ⟨r, hqr, hSub.trans h⟩

private theorem openToSet_galois : GaloisConnection openToSet setToOpen := by
  intro U A
  constructor
  · intro h q hq
    obtain ⟨r, hr, hqr⟩ := U.down.property.2 q hq
    exact ⟨r, hqr, fun y hy ↦ h (U.down.property.1 r hr y hy)⟩
  · intro h q hq
    obtain ⟨r, hqr, hSub⟩ := h hq
    exact hSub hqr

private abbrev openToSetNerve : nerve (ULift.{1} OpenDown) ⟶ nerve (ULift.{1} (Set ℚ)) :=
  nerveMap openToSet.monotone.functor

private abbrev setToOpenNerve : nerve (ULift.{1} (Set ℚ)) ⟶ nerve (ULift.{1} OpenDown) :=
  nerveMap setToOpen.monotone.functor

private theorem openToSetNerve_leftAdjoint :
    IsQuasicategoryLeftAdjoint openToSetNerve setToOpenNerve :=
  isQuasicategoryLeftAdjoint_nerveMap (_root_.GaloisConnection.adjunction openToSet_galois)

private theorem setRat_hasSup : ∀ s : Set (ULift.{1} (Set ℚ)), ∃ u, IsLUB s u := fun s ↦
  ⟨ULift.up (⋃ a ∈ s, a.down),
    fun a ha _ hx ↦ Set.mem_biUnion ha hx,
    fun _ hb _ hx ↦ by
      rcases Set.mem_iUnion₂.1 hx with ⟨a, ha, hxa⟩
      exact hb ha hxa⟩

private theorem hasSmallKappaFilteredColimits_setRat :
    HasSmallKappaFilteredColimits.{1, 0, 0} (nerve (ULift.{1} (Set ℚ))) Cardinal.aleph0.{0} :=
  hasSmallColimits_nerve_of_complete setRat_hasSup Cardinal.aleph0.{0} Cardinal.isRegular_aleph0

private theorem not_geometricWeakEquivalence_of_isEmpty_of_nonempty
    {A B : SSet.{1}} (f : A ⟶ B) (hA : IsEmpty (A _⦋0⦌)) (hB : Nonempty (B _⦋0⦌)) :
    ¬ simplicialGeometricWeakEquivalences f := by
  intro hf
  have hTopA : IsEmpty (toTop.obj A) := ⟨fun z ↦ by
    obtain ⟨d, x, _, _⟩ := exists_realizationPoint z
    exact hA.false (A.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op x)⟩
  obtain ⟨b⟩ := hB
  let w₀ : Convexity.StdSimplex ℝ (Fin 1) :=
    ⟨Finsupp.single (0 : Fin 1) (1 : ℝ),
      fun i ↦ by fin_cases i; simp,
      by simp⟩
  let p₀ : toTop.obj (Δ[0] : SSet.{1}) :=
    realizationPoint (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) w₀
  let y : toTop.obj B := (toTop.map (SSet.const b)).hom p₀
  have hSurj := hf.1.2 (Quot.mk _ y)
  obtain ⟨a, _⟩ := hSurj
  exact Quot.inductionOn a (fun x ↦ hTopA.false x)

private theorem eq_bot_of_isKappaCompactObject_openDown
    (U : (nerve (ULift.{1} OpenDown)) _⦋0⦌)
    (hU : IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} U) :
    nerveEquiv U = ULift.up ⊥ := by
  by_contra hNe
  have hNonempty : (nerveEquiv U).down.val.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    exact hNe (ULift.ext (Subtype.ext hEmpty))
  obtain ⟨q₀, hq₀⟩ := hNonempty
  let I : Type 0 := { q : ℚ // q ∈ (nerveEquiv U).down.val }
  let : PartialOrder I := Subtype.partialOrder _
  let K : SSet.{1} := nerve (ULift.{1} I)
  have hKSmall : FunctorToTypes.Small.{0} K := small_nerve_liftedPoset I
  have hKFilt : IsKappaFiltered K Cardinal.aleph0.{0} := by
    rw [isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
    intro S hS
    have hFin : S.Finite := by
      have hLt : Cardinal.mk S < Cardinal.aleph0.{1} := by
        simpa [HasCardinalLT] using hS
      have : Finite S := Cardinal.lt_aleph0_iff_finite.1 hLt
      exact Set.toFinite S
    by_cases hSE : S.Nonempty
    · let T := hFin.toFinset.image (fun a : ULift.{1} I ↦ a.down.val)
      have hTne : T.Nonempty := (hFin.toFinset_nonempty.2 hSE).image _
      obtain ⟨m, _, hEq⟩ := Finset.mem_image.1 (Finset.max'_mem T hTne)
      refine ⟨m, fun a ha ↦ ?_⟩
      show a.down.val ≤ m.down.val
      rw [hEq]
      exact Finset.le_max' T a.down.val (Finset.mem_image.2 ⟨a, hFin.mem_toFinset.2 ha, rfl⟩)
    · exact ⟨ULift.up ⟨q₀, hq₀⟩, fun a ha ↦ (hSE ⟨a, ha⟩).elim⟩
  let d : ULift.{1} I →o ULift.{1} OpenDown :=
    ⟨fun q ↦ ULift.up (openDownIio q.down.val),
      fun a b h x hx ↦ show x < b.down.val from lt_of_lt_of_le (show x < a.down.val from hx) h⟩
  let p : K ⟶ nerve (ULift.{1} OpenDown) := nerveMap d.monotone.functor
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} OpenDown) := SSet.const U
  have hpLe : ∀ k l, posetNerveEval p k ≤ posetNerveEval pt l := by
    intro k _ x hx
    exact (nerveEquiv U).down.property.1 (nerveEquiv k).down.val (nerveEquiv k).down.property x hx
  let c : simplicialRightCone K ⟶ nerve (ULift.{1} OpenDown) :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) (ULift.{1} OpenDown)).symm ⟨(p, pt), hpLe⟩
  have hcBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hcApex : rightConeApex c = nerveEquiv U := by
    change posetNerveEval (simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ c)
      (stdSimplex.obj₀Equiv.symm 0) = _
    rw [nervePosetJoinHomEquiv_symm_inr]
    rfl
  have hcColim : IsColimitDiagram c := by
    rw [isColimitDiagram_nerve_iff, hcApex]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      change posetNerveEval (simplicialRightConeDiagram.app K ≫ c) k ≤ nerveEquiv U
      rw [hcBase]
      exact fun x hx ↦ (nerveEquiv U).down.property.1 (nerveEquiv k).down.val
        (nerveEquiv k).down.property x hx
    · intro b hb x hx
      obtain ⟨q, hq, hxq⟩ := (nerveEquiv U).down.property.2 x hx
      have hMem : d (ULift.up ⟨q, hq⟩) ∈ Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c)) := by
        refine ⟨nerveEquiv.symm (ULift.up ⟨q, hq⟩), ?_⟩
        rw [show simplicialJoinInl K Δ[0] ≫ c = p from hcBase]
        rfl
      exact hb hMem hxq
  have hGeom := (isColimitDiagram_compactTestCone_iff U c).1 (hU.2 hKFilt c hcColim)
  let π := simplicialUndercategoryProjection (SSet.const U : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} OpenDown))
  let f := pullback.fst (pullback.snd π c) (simplicialRightConeDiagram.app K)
  have hEmpty : IsEmpty (pullback (pullback.snd π c) (simplicialRightConeDiagram.app K) _⦋0⦌) := by
    refine ⟨fun z ↦ ?_⟩
    let v : (simplicialUndercategory (SSet.const U : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} OpenDown))) _⦋0⦌ :=
      (pullback.fst π c).app (op ⦋0⦌) (f.app (op ⦋0⦌) z)
    let k : K _⦋0⦌ := (pullback.snd (pullback.snd π c) (simplicialRightConeDiagram.app K)).app (op ⦋0⦌) z
    have hProj : π.app (op ⦋0⦌) v = p.app (op ⦋0⦌) k := by
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := π) (g := c)) (op ⦋0⦌)) (f.app (op ⦋0⦌) z)
      have h2 := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := pullback.snd π c)
          (g := simplicialRightConeDiagram.app K)) (op ⦋0⦌)) z
      have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app hcBase (op ⦋0⦌)) k
      exact h1.trans ((congrArg (c.app (op ⦋0⦌)) h2).trans h3)
    let e := (simplicialUndercategoryVertexEquiv (SSet.const U : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} OpenDown)) v).val
    have hLe : nerveEquiv U ≤ nerveEquiv (π.app (op ⦋0⦌) v) := by
      have hPair := (nervePosetJoinHomEquiv (Δ[0] : SSet.{1}) Δ[0] (ULift.{1} OpenDown) e).2
        (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 0)
      have hL : posetNerveEval (simplicialJoinInl Δ[0] Δ[0] ≫ e) (stdSimplex.obj₀Equiv.symm 0) =
          nerveEquiv U := by
        rw [(simplicialUndercategoryVertexEquiv (SSet.const U : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} OpenDown)) v).property]
        rfl
      have hR : posetNerveEval (simplicialJoinInr Δ[0] Δ[0] ≫ e) (stdSimplex.obj₀Equiv.symm 0) =
          nerveEquiv (π.app (op ⦋0⦌) v) := by
        have hpv : SSet.yonedaEquiv.symm (π.app (op ⦋0⦌) v) =
            simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] ≫ e := by
          have hy : SSet.yonedaEquiv.symm (π.app (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ π :=
            SSet.yonedaEquiv.injective (by
              rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
          rw [hy, simplicialUndercategoryProjection_homEquiv]
          exact congrArg (simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] ≫ ·)
            (simplicialUndercategoryVertexEquiv_apply_val _ v).symm
        have h0 : stdSimplex.obj₀Equiv.symm (0 : Fin 1) = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
          apply stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
        change nerveEquiv ((simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] ≫ e).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) = _
        rw [h0]
        change nerveEquiv (SSet.yonedaEquiv (simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] ≫ e)) = _
        rw [← hpv, Equiv.apply_symm_apply]
      change posetNerveEval (simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] ≫ e)
          (stdSimplex.obj₀Equiv.symm 0) ≤
        posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] ≫ e)
          (stdSimplex.obj₀Equiv.symm 0) at hPair
      rwa [hL, hR] at hPair
    rw [hProj] at hLe
    have hMem : (nerveEquiv k).down.val ∈ (nerveEquiv (p.app (op ⦋0⦌) k)).down.val :=
      hLe (nerveEquiv k).down.property
    have hpEq : nerveEquiv (p.app (op ⦋0⦌) k) = d (nerveEquiv k) := rfl
    rw [hpEq] at hMem
    change (nerveEquiv k).down.val < (nerveEquiv k).down.val at hMem
    exact lt_irrefl _ hMem
  have hNonemptyB : Nonempty (pullback π c _⦋0⦌) := by
    let eSelf : simplicialJoin (Δ[0] : SSet.{1}) Δ[0] ⟶ nerve (ULift.{1} OpenDown) :=
      (nervePosetJoinHomEquiv (Δ[0] : SSet.{1}) Δ[0] (ULift.{1} OpenDown)).symm
        ⟨(SSet.const U, SSet.const U), fun _ _ ↦ le_rfl⟩
    let vSelf : (simplicialUndercategory (SSet.const U : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} OpenDown))) _⦋0⦌ :=
      (simplicialUndercategoryVertexEquiv (SSet.const U : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} OpenDown))).symm
        ⟨eSelf, nervePosetJoinHomEquiv_symm_inl _⟩
    have hProjSelf : π.app (op ⦋0⦌) vSelf = c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      have h1 : SSet.yonedaEquiv.symm (π.app (op ⦋0⦌) vSelf) = SSet.const U := by
        have hy : SSet.yonedaEquiv.symm (π.app (op ⦋0⦌) vSelf) = SSet.yonedaEquiv.symm vSelf ≫ π :=
          SSet.yonedaEquiv.injective (by
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
        rw [hy, simplicialUndercategoryProjection_homEquiv]
        have hEq : (simplicialUndercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm vSelf)).val = eSelf := by
          rw [← simplicialUndercategoryVertexEquiv_apply_val]
          have := Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv
            (SSet.const U : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} OpenDown)))
            ⟨eSelf, nervePosetJoinHomEquiv_symm_inl _⟩
          exact congrArg Subtype.val this
        rw [hEq]
        exact nervePosetJoinHomEquiv_symm_inr _
      have h2 : c.app (op ⦋0⦌) (simplicialRightConeVertex K) = U := by
        change c.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app K)) = U
        rw [← SSet.yonedaEquiv_comp]
        change SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ c) = U
        rw [nervePosetJoinHomEquiv_symm_inr, SSet.yonedaEquiv_const]
      exact (SSet.yonedaEquiv.symm.injective (h1.trans (by simp [h2])))
    let w : (Δ[0] : SSet.{1}) ⟶ pullback π c :=
      pullback.lift (SSet.const vSelf) (SSet.const (simplicialRightConeVertex K)) (by
        rw [SSet.const_comp, SSet.const_comp, hProjSelf])
    exact ⟨SSet.yonedaEquiv w⟩
  exact not_geometricWeakEquivalence_of_isEmpty_of_nonempty f hEmpty hNonemptyB hGeom

/-- `openToSetNerve` carries every `ℵ₀`-compact object of `nerve (ULift OpenDown)` to an
`ℵ₀`-compact object of `nerve (ULift (Set ℚ))`. -/
theorem openToSetNerve_preserves_compact (U : (nerve (ULift.{1} OpenDown)) _⦋0⦌)
    (hU : IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} U) :
    IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} (openToSetNerve.app (op ⦋0⦌) U) := by
  have hBot : nerveEquiv U = ULift.up ⊥ := eq_bot_of_isKappaCompactObject_openDown U hU
  have hImg : openToSetNerve.app (op ⦋0⦌) U = nerveEquiv.symm (⊥ : ULift.{1} (Set ℚ)) := by
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply]
    change openToSet (nerveEquiv U) = ULift.up ∅
    rw [hBot]
    rfl
  rw [hImg]
  exact isKappaCompactObject_of_isInitial_nerve setRat_hasSup Cardinal.isRegular_aleph0
    (nerveEquiv.symm (⊥ : ULift.{1} (Set ℚ))) (Equiv.apply_symm_apply _ _)

/-- The right adjoint `setToOpenNerve` fails to be `ℵ₀`-continuous. -/
theorem not_isSmallKappaContinuous_setToOpenNerve :
    ¬ IsSmallKappaContinuous.{1, 0, 0} setToOpenNerve Cardinal.aleph0.{0} := by
  intro hCont
  let K : SSet.{1} := nerve (ULift.{1} (Finset ℚ))
  have hKSmall : FunctorToTypes.Small.{0} K := small_nerve_liftedPoset (Finset ℚ)
  have hKFilt : IsKappaFiltered K Cardinal.aleph0.{0} := by
    rw [isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
    intro S hS
    have hFin : S.Finite := by
      have hLt : Cardinal.mk S < Cardinal.aleph0.{1} := by
        simpa [HasCardinalLT] using hS
      have : Finite S := Cardinal.lt_aleph0_iff_finite.1 hLt
      exact Set.toFinite S
    refine ⟨ULift.up (hFin.toFinset.biUnion fun a ↦ a.down), fun a ha ↦ ?_⟩
    exact Finset.subset_biUnion_of_mem (fun a : ULift.{1} (Finset ℚ) ↦ a.down) (hFin.mem_toFinset.2 ha)
  let d : ULift.{1} (Finset ℚ) →o ULift.{1} (Set ℚ) :=
    ⟨fun s ↦ ULift.up (s.down : Set ℚ), fun _ _ h ↦ Finset.coe_subset.2 h⟩
  let p : K ⟶ nerve (ULift.{1} (Set ℚ)) := nerveMap d.monotone.functor
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} (Set ℚ)) :=
    SSet.const (nerveEquiv.symm (ULift.up Set.univ))
  let c : simplicialRightCone K ⟶ nerve (ULift.{1} (Set ℚ)) :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) (ULift.{1} (Set ℚ))).symm
      ⟨(p, pt), fun _ _ _ _ ↦ trivial⟩
  have hcBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hcApex : rightConeApex c = ULift.up Set.univ := by
    change posetNerveEval (simplicialJoinInr K (Δ[0] : SSet.{1}) ≫ c)
      (stdSimplex.obj₀Equiv.symm 0) = _
    rw [nervePosetJoinHomEquiv_symm_inr]
    rfl
  have hcColim : IsColimitDiagram c := by
    rw [isColimitDiagram_nerve_iff, hcApex]
    refine ⟨fun _ _ _ _ ↦ trivial, fun b hb q _ ↦ ?_⟩
    have hMem : ULift.up ({q} : Set ℚ) ∈
        Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c)) := by
      refine ⟨nerveEquiv.symm (ULift.up ({q} : Finset ℚ)), ?_⟩
      rw [show simplicialJoinInl K Δ[0] ≫ c = p from hcBase]
      change d (ULift.up ({q} : Finset ℚ)) = ULift.up ({q} : Set ℚ)
      exact ULift.ext (Finset.coe_singleton q)
    exact hb hMem rfl
  have hImgColim := hCont.preserves_colimit hKFilt c hcColim
  have hLub := (isColimitDiagram_nerve_iff (c ≫ setToOpenNerve)).1 hImgColim
  have hBotUpper : ULift.up (⊥ : OpenDown) ∈
      upperBounds (Set.range (posetNerveEval (simplicialJoinInl K Δ[0] ≫ c ≫ setToOpenNerve))) := by
    rintro _ ⟨k, rfl⟩
    have hEq : posetNerveEval (simplicialJoinInl K Δ[0] ≫ c ≫ setToOpenNerve) k =
        setToOpen (ULift.up ((nerveEquiv k).down : Set ℚ)) := by
      rw [← Category.assoc, show simplicialJoinInl K Δ[0] ≫ c = p from hcBase]
      rfl
    rw [hEq]
    rintro q ⟨r, hqr, hSub⟩
    let s : Finset ℚ := (nerveEquiv k).down
    have hSub' : Set.Iio r ⊆ (s : Set ℚ) := hSub
    by_cases hs : s.Nonempty
    · let m : ℚ := min r (s.min' hs) - 1
      have hmR : m < r := lt_of_lt_of_le (sub_one_lt _) (min_le_left _ _)
      have hmS : m ∈ s := hSub' hmR
      have hGe : s.min' hs ≤ m := Finset.min'_le s m hmS
      have hLt : m < s.min' hs := lt_of_lt_of_le (sub_one_lt _) (min_le_right _ _)
      exact (not_lt_of_ge hGe hLt).elim
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      have hqIn : q ∈ (s : Set ℚ) := hSub' hqr
      rw [hs] at hqIn
      exact (Finset.notMem_empty q hqIn).elim
  have hTopLeBot : rightConeApex (c ≫ setToOpenNerve) ≤ ULift.up (⊥ : OpenDown) :=
    hLub.2 hBotUpper
  have hZeroMem : (0 : ℚ) ∈ (rightConeApex (c ≫ setToOpenNerve)).down.val := by
    have hApex : rightConeApex (c ≫ setToOpenNerve) = setToOpen (ULift.up Set.univ) := by
      change setToOpen (rightConeApex c) = _
      rw [hcApex]
    rw [hApex]
    exact ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩
  exact hTopLeBot hZeroMem

/-- Negative control for **HTT Proposition 5.5.7.2(2)**: `nerve (ULift OpenDown)` is NOT
`ℵ₀`-accessible, proved by applying `isSmallKappaContinuous_of_preservesKappaCompactObjects` to the
Galois connection `openToSetNerve ⊣ setToOpenNerve`. -/
theorem not_isKappaAccessible_openDown :
    ¬ IsKappaAccessible.{0, 0} (nerve (ULift.{1} OpenDown)) Cardinal.aleph0.{0} := fun hAcc ↦
  not_isSmallKappaContinuous_setToOpenNerve
    (isSmallKappaContinuous_of_preservesKappaCompactObjects Cardinal.isRegular_aleph0 hAcc
      hasSmallKappaFilteredColimits_setRat openToSetNerve_leftAdjoint
      openToSetNerve_preserves_compact)

end

end HigherToposTheory.Examples.AdjointKappaContinuity
