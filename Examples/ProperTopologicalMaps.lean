module

import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChangeComplete
import HigherToposTheory.Chapter7.ProperTopologicalMaps

/-!
# Concrete Witnesses and Sharpness Controls for HTT Theorem 7.3.1.16

Concrete positive and negative witnesses accompanying
`HigherToposTheory.Chapter7.ProperTopologicalMaps` (HTT Theorem 7.3.1.16):

1. **Non-compact completely regular source & target (`natHalveMap`)**:
   `fun n : ℕ ↦ n / 2 : C(ℕ, ℕ)` on discrete countable non-compact `ℕ` is finite-to-one,
   non-injective, and topologically proper (`IsProperMap` / `IsUniversallyClosed`), so
   Theorem 7.3.1.16 certifies `IsProperGeometricMorphism` on `Shv(ℕ) ⟶ Shv(ℕ)` (whereas compact
   Hausdorff global-sections properness HTT Corollary 7.3.4.11 alone applies only over a point for
   compact Hausdorff spaces), together with explicit Stone–Čech closed graph factorization
   `ℕ ↪ StoneCech ℕ × ℕ → ℕ`.
2. **Non-Hausdorff, non-completely-regular target (`sierpinskiClosedPointMap`)**:
   inclusion of the closed point `Unit → SierpinskiSpace` has target failing `T1Space`,
   `T2Space`, and `IsCompletelyRegular`, yet Theorem 7.3.1.16 applies unconditionally with zero
   target separation assumptions.
3. **Sharpness of properness (`natCollapseMap`, `sierpinskiOpenPointMap`)**:
   collapsing non-compact completely regular `ℕ → Unit` fails `IsProperMap`, `IsUniversallyClosed`,
   and Stone–Čech graph closedness (`¬ IsClosedEmbedding (stoneCechUnit, natCollapseMap)`); and
   including the open point `Unit → SierpinskiSpace` fails `IsClosedMap` and `IsProperMap`,
   matching `FilteredDiagonalBaseChangeComplete.not_isProperGeometricMorphism_sierpinskiOpenInclusion`.
4. **Sharpness contrast with HTT Remark 7.3.1.17 / Hub `#3240` (`indiscretePointMap`)**:
   `IndiscreteBool.{0}` is compact (`CompactSpace`) yet fails `IsCompletelyRegular`, and the point
   inclusion `Unit → IndiscreteBool.{0}` fails `IsClosedMap`, `IsProperMap`, and
   `IsUniversallyClosed`, yet its direct image on space-valued sheaves has an explicit two-sided
   inverse and is therefore a proper geometric morphism (`IsProperGeometricMorphism`).
-/

open CategoryTheory Opposite SSet TopologicalSpace Topology
open HigherToposTheory
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CompletelyRegularCompactification
open HigherToposTheory.FilteredDiagonalBaseChangeComplete
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ProperTopologicalMaps
open HigherToposTheory.TopologicalProperMaps

namespace ProperTopologicalMapsExamples

noncomputable section

/-! ### 1. Positive witness on non-compact completely regular `ℕ → ℕ` -/

def natHalveMap : C(ℕ, ℕ) :=
  ⟨fun n ↦ n / 2, continuous_of_discreteTopology⟩

theorem not_compactSpace_nat : ¬ CompactSpace ℕ :=
  fun h ↦ Set.infinite_univ (isCompact_iff_finite.1 h.isCompact_univ)

theorem isCompletelyRegular_nat : IsCompletelyRegular ℕ :=
  isCompletelyRegular_iff_t35Space.2 inferInstance

theorem not_injective_natHalveMap : ¬ Function.Injective natHalveMap :=
  fun h ↦ Nat.zero_ne_one (h rfl)

theorem isUniversallyClosed_natHalveMap : IsUniversallyClosed (TopCat.ofHom natHalveMap) := by
  refine (isUniversallyClosed_iff_isClosedMap_and_compact_fibers (TopCat.ofHom natHalveMap)).2
    ⟨fun F _ ↦ isClosed_discrete _, fun y ↦ ?_⟩
  refine (((Set.finite_singleton (2 * y)).insert (2 * y + 1)).subset fun n hn ↦ ?_).isCompact
  have hny : n / 2 = y := hn
  have hdiv := Nat.div_add_mod n 2
  have hmod := Nat.mod_lt n (by decide : 0 < 2)
  rw [← hny]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

theorem isProperMap_natHalveMap : IsProperMap natHalveMap :=
  (isUniversallyClosed_iff_isProperMap (TopCat.ofHom natHalveMap)).1
    isUniversallyClosed_natHalveMap

theorem isClosedEmbedding_stoneCechGraph_natHalveMap :
    Topology.IsClosedEmbedding (fun n : ℕ ↦ (stoneCechUnit n, natHalveMap n)) :=
  isClosedEmbedding_prodMk_of_isUniversallyClosed
    isEmbedding_stoneCechUnit natHalveMap isUniversallyClosed_natHalveMap

theorem isProperGeometricMorphism_natHalveMap :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} natHalveMap)) :=
  isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed
    isCompletelyRegular_nat natHalveMap isUniversallyClosed_natHalveMap

example :
    ¬ CompactSpace ℕ ∧
      IsCompletelyRegular ℕ ∧
      ¬ Function.Injective natHalveMap ∧
      IsProperMap natHalveMap ∧
      Topology.IsClosedEmbedding (fun n : ℕ ↦ (stoneCechUnit n, natHalveMap n)) ∧
      IsProperGeometricMorphism
        (sheafGeometricMorphism
          (uliftContinuousMap.{0, 1}
            ⟨fun n : ℕ ↦ (stoneCechUnit n, natHalveMap n),
              isClosedEmbedding_stoneCechGraph_natHalveMap.continuous⟩)) ∧
      IsProperGeometricMorphism
        (sheafGeometricMorphism
          (uliftContinuousMap.{0, 1} (ContinuousMap.snd : C(StoneCech ℕ × ℕ, ℕ)))) ∧
      IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} natHalveMap)) :=
  ⟨not_compactSpace_nat,
    isCompletelyRegular_nat,
    not_injective_natHalveMap,
    isProperMap_natHalveMap,
    isClosedEmbedding_stoneCechGraph_natHalveMap,
    isProperGeometricMorphism_of_isClosedEmbedding isClosedEmbedding_stoneCechGraph_natHalveMap,
    isProperGeometricMorphism_snd_compactHausdorff (StoneCech ℕ) ℕ,
    isProperGeometricMorphism_natHalveMap⟩

/-! ### 2. Positive witness with non-Hausdorff Sierpiński target -/

abbrev SierpinskiSpace : Type := ULift.{0} Bool

def SierpinskiSpace.closedPoint : SierpinskiSpace := ULift.up false

def SierpinskiSpace.openPoint : SierpinskiSpace := ULift.up true

local instance : TopologicalSpace SierpinskiSpace where
  IsOpen U := SierpinskiSpace.closedPoint ∈ U → SierpinskiSpace.openPoint ∈ U
  isOpen_univ _ := trivial
  isOpen_inter _ _ h₁ h₂ hc := ⟨h₁ hc.1, h₂ hc.2⟩
  isOpen_sUnion _ hS := fun ⟨t, ht, hct⟩ ↦ Set.mem_sUnion.2 ⟨t, ht, hS t ht hct⟩

theorem isOpen_sierpinski_iff (U : Set SierpinskiSpace) :
    IsOpen U ↔
      U = ∅ ∨ U = {SierpinskiSpace.openPoint} ∨ U = Set.univ := by
  constructor
  · intro hU
    by_cases hc : SierpinskiSpace.closedPoint ∈ U
    · right; right
      have ho : SierpinskiSpace.openPoint ∈ U := hU hc
      ext ⟨b⟩; cases b
      · exact ⟨fun _ ↦ trivial, fun _ ↦ hc⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ ho⟩
    · by_cases ho : SierpinskiSpace.openPoint ∈ U
      · right; left
        ext ⟨b⟩; cases b
        · exact ⟨fun h ↦ (hc h).elim,
            fun h ↦ absurd (congrArg ULift.down h) Bool.false_ne_true⟩
        · exact ⟨fun _ ↦ rfl, fun _ ↦ ho⟩
      · left
        ext ⟨b⟩; cases b
        · exact ⟨fun h ↦ (hc h).elim, False.elim⟩
        · exact ⟨fun h ↦ (ho h).elim, False.elim⟩
  · rintro (rfl | rfl | rfl)
    · exact isOpen_empty
    · intro hc; exact absurd (congrArg ULift.down hc) Bool.false_ne_true
    · exact isOpen_univ

theorem not_t1Space_sierpinskiSpace : ¬ T1Space SierpinskiSpace := by
  intro _
  have hOpenCompl : IsOpen (({SierpinskiSpace.openPoint} : Set SierpinskiSpace)ᶜ) :=
    isClosed_singleton.isOpen_compl
  have hClosedMem :
      SierpinskiSpace.closedPoint ∈ (({SierpinskiSpace.openPoint} : Set SierpinskiSpace)ᶜ) := by
    intro hEq
    exact Bool.false_ne_true (congrArg ULift.down hEq)
  have hOpenMem :
      SierpinskiSpace.openPoint ∈ (({SierpinskiSpace.openPoint} : Set SierpinskiSpace)ᶜ) := by
    rcases (isOpen_sierpinski_iff _).1 hOpenCompl with hEmpty | hSing | hUniv
    · rw [hEmpty] at hClosedMem; exact (Set.notMem_empty _ hClosedMem).elim
    · rw [hSing]; rfl
    · rw [hUniv]; trivial
  exact hOpenMem rfl

theorem not_t2Space_sierpinskiSpace : ¬ T2Space SierpinskiSpace :=
  fun _ ↦ not_t1Space_sierpinskiSpace inferInstance

theorem not_isCompletelyRegular_sierpinskiSpace : ¬ IsCompletelyRegular SierpinskiSpace := by
  intro h
  let _ : T35Space SierpinskiSpace := isCompletelyRegular_iff_t35Space.1 h
  exact not_t2Space_sierpinskiSpace inferInstance

def sierpinskiClosedPointMap : C(Unit, SierpinskiSpace) :=
  ⟨fun _ ↦ SierpinskiSpace.closedPoint, continuous_const⟩

theorem isUniversallyClosed_sierpinskiClosedPointMap :
    IsUniversallyClosed (TopCat.ofHom sierpinskiClosedPointMap) := by
  refine (isUniversallyClosed_iff_isClosedMap_and_compact_fibers
    (TopCat.ofHom sierpinskiClosedPointMap)).2 ⟨?_, fun y ↦ (Set.toFinite _).isCompact⟩
  intro F _
  by_cases hF : (() : Unit) ∈ F
  · have hImg : sierpinskiClosedPointMap '' F = {SierpinskiSpace.closedPoint} := by
      ext z
      constructor
      · rintro ⟨⟨⟩, -, rfl⟩; rfl
      · intro hz; rw [Set.mem_singleton_iff.1 hz]; exact ⟨(), hF, rfl⟩
    change IsClosed (sierpinskiClosedPointMap '' F)
    rw [hImg, ← isOpen_compl_iff]
    have hCompl :
        ({SierpinskiSpace.closedPoint} : Set SierpinskiSpace)ᶜ =
          {SierpinskiSpace.openPoint} := by
      ext ⟨b⟩
      cases b
      · simp [SierpinskiSpace.closedPoint, SierpinskiSpace.openPoint]
      · simp [SierpinskiSpace.closedPoint, SierpinskiSpace.openPoint]
    rw [hCompl]
    exact (isOpen_sierpinski_iff _).2 (Or.inr (Or.inl rfl))
  · have hEmpty : F = ∅ := by
      ext ⟨⟩; exact ⟨fun h ↦ (hF h).elim, False.elim⟩
    rw [hEmpty, Set.image_empty]
    exact isClosed_empty

theorem isProperGeometricMorphism_sierpinskiClosedPointMap :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} sierpinskiClosedPointMap)) :=
  isProperGeometricMorphism_sheafGeometricMorphism_of_isUniversallyClosed
    (isCompletelyRegular_iff_t35Space.2 inferInstance)
    sierpinskiClosedPointMap
    isUniversallyClosed_sierpinskiClosedPointMap

example :
    IsCompletelyRegular Unit ∧
      ¬ T2Space SierpinskiSpace ∧
      ¬ IsCompletelyRegular SierpinskiSpace ∧
      IsProperMap sierpinskiClosedPointMap ∧
      IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} sierpinskiClosedPointMap)) ∧
      IsProperGeometricMorphism
        (sheafGeometricMorphism
          (uliftContinuousMap.{0, 1}
            (ContinuousMap.snd : C(Bool × SierpinskiSpace, SierpinskiSpace)))) :=
  ⟨isCompletelyRegular_iff_t35Space.2 inferInstance,
    not_t2Space_sierpinskiSpace,
    not_isCompletelyRegular_sierpinskiSpace,
    (isUniversallyClosed_iff_isProperMap (TopCat.ofHom sierpinskiClosedPointMap)).1
      isUniversallyClosed_sierpinskiClosedPointMap,
    isProperGeometricMorphism_sierpinskiClosedPointMap,
    isProperGeometricMorphism_snd_compactHausdorff Bool SierpinskiSpace⟩

/-! ### 3. Sharpness of properness (`ℕ → Unit` and open point of Sierpiński space) -/

def natCollapseMap : C(ℕ, Unit) :=
  ⟨fun _ ↦ (), continuous_const⟩

theorem not_isProperMap_natCollapseMap : ¬ IsProperMap natCollapseMap := by
  intro hp
  have hUniv : natCollapseMap ⁻¹' ({()} : Set Unit) = Set.univ := by ext n; simp [natCollapseMap]
  have hComp : IsCompact (Set.univ : Set ℕ) := by
    rw [← hUniv]
    exact hp.isCompact_preimage isCompact_singleton
  exact not_compactSpace_nat ⟨hComp⟩

theorem not_isUniversallyClosed_natCollapseMap :
    ¬ IsUniversallyClosed (TopCat.ofHom natCollapseMap) :=
  fun h ↦ not_isProperMap_natCollapseMap ((isUniversallyClosed_iff_isProperMap _).1 h)

theorem not_isClosedEmbedding_stoneCechGraph_natCollapseMap :
    ¬ Topology.IsClosedEmbedding (fun n : ℕ ↦ (stoneCechUnit n, natCollapseMap n)) := by
  intro hEmb
  have hRangeCompact : IsCompact (Set.range (fun n : ℕ ↦ (stoneCechUnit n, natCollapseMap n))) :=
    hEmb.isClosed_range.isCompact
  have hUnivCompact : IsCompact (Set.univ : Set ℕ) :=
    hEmb.isInducing.isCompact_iff.2 (by simpa only [Set.image_univ] using hRangeCompact)
  exact not_compactSpace_nat ⟨hUnivCompact⟩

def sierpinskiOpenPointMap : C(Unit, SierpinskiSpace) :=
  ⟨fun _ ↦ SierpinskiSpace.openPoint, continuous_const⟩

theorem not_isClosedMap_sierpinskiOpenPointMap : ¬ IsClosedMap sierpinskiOpenPointMap := by
  intro hClosed
  have hImgClosed : IsClosed (sierpinskiOpenPointMap '' (Set.univ : Set Unit)) :=
    hClosed Set.univ isClosed_univ
  have hImgEq : sierpinskiOpenPointMap '' (Set.univ : Set Unit) = {SierpinskiSpace.openPoint} := by
    ext z
    constructor
    · rintro ⟨⟨⟩, -, rfl⟩; rfl
    · intro hz; rw [Set.mem_singleton_iff.1 hz]; exact ⟨(), trivial, rfl⟩
  rw [hImgEq, ← isOpen_compl_iff] at hImgClosed
  have hClosedMem :
      SierpinskiSpace.closedPoint ∈ (({SierpinskiSpace.openPoint} : Set SierpinskiSpace)ᶜ) :=
    fun hEq ↦ Bool.false_ne_true (congrArg ULift.down hEq)
  have hOpenMem :
      SierpinskiSpace.openPoint ∈ (({SierpinskiSpace.openPoint} : Set SierpinskiSpace)ᶜ) := by
    rcases (isOpen_sierpinski_iff _).1 hImgClosed with hEmpty | hSing | hUniv
    · rw [hEmpty] at hClosedMem; exact (Set.notMem_empty _ hClosedMem).elim
    · rw [hSing]; rfl
    · rw [hUniv]; trivial
  exact hOpenMem rfl

theorem not_isProperMap_sierpinskiOpenPointMap : ¬ IsProperMap sierpinskiOpenPointMap :=
  fun hp ↦ not_isClosedMap_sierpinskiOpenPointMap hp.isClosedMap

example :
    IsCompletelyRegular ℕ ∧
      ¬ IsProperMap natCollapseMap ∧
      ¬ IsUniversallyClosed (TopCat.ofHom natCollapseMap) ∧
      ¬ Topology.IsClosedEmbedding (fun n : ℕ ↦ (stoneCechUnit n, natCollapseMap n)) ∧
      ¬ IsProperMap sierpinskiOpenPointMap ∧
      PreservesSmallColimits.{0} sierpinskiOpenInclusion.{0}.pushforward ∧
      ¬ IsProperGeometricMorphism sierpinskiOpenInclusion.{0} :=
  ⟨isCompletelyRegular_nat,
    not_isProperMap_natCollapseMap,
    not_isUniversallyClosed_natCollapseMap,
    not_isClosedEmbedding_stoneCechGraph_natCollapseMap,
    not_isProperMap_sierpinskiOpenPointMap,
    preservesSmallColimits_sierpinskiOpenInclusion.{0},
    not_isProperGeometricMorphism_sierpinskiOpenInclusion.{0}⟩

/-! ### 4. Contrast with HTT Remark 7.3.1.17 / Hub `#3240` on `IndiscreteBool.{0}` -/

theorem not_isCompletelyRegular_indiscreteBool : ¬ IsCompletelyRegular IndiscreteBool.{0} := by
  intro h
  let _ : T35Space IndiscreteBool.{0} := isCompletelyRegular_iff_t35Space.1 h
  have hOpenCompl : IsOpen (({ULift.up true} : Set IndiscreteBool.{0})ᶜ) :=
    isClosed_singleton.isOpen_compl
  rcases indiscreteBool_opens_eq_bot_or_top ⟨_, hOpenCompl⟩ with hBot | hTop
  · have hMem : (ULift.up false : IndiscreteBool.{0}) ∈
        (({ULift.up true} : Set IndiscreteBool.{0})ᶜ) :=
      fun hEq ↦ Bool.false_ne_true (congrArg ULift.down hEq)
    have hEmpty : (({ULift.up true} : Set IndiscreteBool.{0})ᶜ) = ∅ :=
      congrArg SetLike.coe hBot
    rw [hEmpty] at hMem
    exact hMem
  · have hAll : (({ULift.up true} : Set IndiscreteBool.{0})ᶜ) = Set.univ :=
      congrArg SetLike.coe hTop
    have hMem : (ULift.up true : IndiscreteBool.{0}) ∈
        (({ULift.up true} : Set IndiscreteBool.{0})ᶜ) := by
      rw [hAll]; trivial
    exact hMem rfl

def indiscretePointMap : C(Unit, IndiscreteBool.{0}) :=
  ⟨fun _ ↦ ULift.up false, continuous_const⟩

def indiscreteTerminalMap : C(IndiscreteBool.{0}, Unit) :=
  ⟨fun _ ↦ (), continuous_const⟩

theorem not_isClosedMap_indiscretePointMap : ¬ IsClosedMap indiscretePointMap := by
  intro hClosed
  have hImgClosed : IsClosed (indiscretePointMap '' (Set.univ : Set Unit)) :=
    hClosed Set.univ isClosed_univ
  have hImgEq : indiscretePointMap '' (Set.univ : Set Unit) = {ULift.up false} := by
    ext z
    constructor
    · rintro ⟨⟨⟩, -, rfl⟩; rfl
    · intro hz; rw [Set.mem_singleton_iff.1 hz]; exact ⟨(), trivial, rfl⟩
  rw [hImgEq, ← isOpen_compl_iff] at hImgClosed
  rcases indiscreteBool_opens_eq_bot_or_top ⟨_, hImgClosed⟩ with hBot | hTop
  · have hMem : (ULift.up true : IndiscreteBool.{0}) ∈
        (({ULift.up false} : Set IndiscreteBool.{0})ᶜ) :=
      fun hEq ↦ Bool.false_ne_true (congrArg ULift.down hEq).symm
    have hEmpty : (({ULift.up false} : Set IndiscreteBool.{0})ᶜ) = ∅ :=
      congrArg SetLike.coe hBot
    rw [hEmpty] at hMem
    exact hMem
  · have hAll : (({ULift.up false} : Set IndiscreteBool.{0})ᶜ) = Set.univ :=
      congrArg SetLike.coe hTop
    have hMem : (ULift.up false : IndiscreteBool.{0}) ∈
        (({ULift.up false} : Set IndiscreteBool.{0})ᶜ) := by
      rw [hAll]; trivial
    exact hMem rfl

theorem not_isProperMap_indiscretePointMap : ¬ IsProperMap indiscretePointMap :=
  fun hp ↦ not_isClosedMap_indiscretePointMap hp.isClosedMap

theorem not_isUniversallyClosed_indiscretePointMap :
    ¬ IsUniversallyClosed (TopCat.ofHom indiscretePointMap) :=
  fun h ↦ not_isProperMap_indiscretePointMap ((isUniversallyClosed_iff_isProperMap _).1 h)

theorem isIso_sheafDirectImage_indiscretePointMap :
    IsIso (sheafDirectImage (uliftContinuousMap.{0, 1} indiscretePointMap) spaces.{0}) := by
  let i := uliftContinuousMap.{0, 1} indiscretePointMap
  let r := uliftContinuousMap.{0, 1} indiscreteTerminalMap
  refine ⟨⟨sheafDirectImage r spaces.{0}, ?_, ?_⟩⟩
  · rw [← sheafDirectImage_comp]
    have hri : r.comp i = ContinuousMap.id (ULift.{1} Unit) := by
      ext ⟨⟨⟩⟩
    rw [hri, sheafDirectImage_id]
  · rw [← sheafDirectImage_comp]
    have hPre : preimageOpens (i.comp r) =
        preimageOpens (ContinuousMap.id (ULift.{1} IndiscreteBool.{0})) := by
      ext U x
      rcases uliftIndiscreteBool_opens_eq_bot_or_top U with rfl | rfl <;> rfl
    have hEq : sheafDirectImage (i.comp r) spaces.{0} =
        sheafDirectImage (ContinuousMap.id (ULift.{1} IndiscreteBool.{0})) spaces.{0} := by
      apply (cancel_mono (sheavesOfSpace (ULift.{1} IndiscreteBool.{0}) spaces.{0}).ι).1
      rw [sheafDirectImage_ι, sheafDirectImage_ι, hPre]
    rw [hEq, sheafDirectImage_id]

theorem isProperGeometricMorphism_indiscretePointMap :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} indiscretePointMap)) := by
  let : IsIso (sheafGeometricMorphism (uliftContinuousMap.{0, 1} indiscretePointMap)).pushforward :=
    isIso_sheafDirectImage_indiscretePointMap
  exact isProperGeometricMorphism_of_equivalence
    (sheafGeometricMorphism (uliftContinuousMap.{0, 1} indiscretePointMap))
    (SSet.categoricalEquivalences.of_isIso _)

example :
    CompactSpace IndiscreteBool.{0} ∧
      ¬ IsCompletelyRegular IndiscreteBool.{0} ∧
      IsCompletelyRegular Unit ∧
      ¬ IsProperMap indiscretePointMap ∧
      ¬ IsUniversallyClosed (TopCat.ofHom indiscretePointMap) ∧
      IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} indiscretePointMap)) :=
  ⟨inferInstance,
    not_isCompletelyRegular_indiscreteBool,
    isCompletelyRegular_iff_t35Space.2 inferInstance,
    not_isProperMap_indiscretePointMap,
    not_isUniversallyClosed_indiscretePointMap,
    isProperGeometricMorphism_indiscretePointMap⟩

end

end ProperTopologicalMapsExamples
