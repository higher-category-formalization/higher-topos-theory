module

public import HigherToposTheory.Chapter3.CatInfinityColimitTotalSpace
public import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
public import HigherToposTheory.Chapter6.LTopRTopDuality

import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Small-Universe & Large-Universe CoCartesian Classification Helpers

Extends the bicartesian duality and large coCartesian classification API of
`HigherToposTheory.Chapter6.LTopRTopDuality` with the remaining same-universe (`SSet.{v}`) and
large-universe (`SSet.{v + 1}`) existence, equivalence-invariance, pullback, and comparison
lemmas needed for HTT Corollary 5.5.3.4:

1. **Same-universe (`SSet.{v}`) coCartesian classification**:
   - `exists_small_classifiesCocartesianFibration`: every functor `χ : S↑ ⟶ Cat_∞` classifies a
     coCartesian fibration `E ⟶ S` in the same universe `SSet.{v}`, deduced from
     `exists_small_classifiesCartesianFibration` (`Chapter3/CatInfinityColimitTotalSpace.lean`).
   - `ClassifiesCartesianFibration.cartesianFibrationsEquivalent`,
     `ClassifiesCocartesianFibration.of_cartesianFibrationsEquivalent_op`,
     `ClassifiesCocartesianFibration.cartesianFibrationsEquivalent_op`.
2. **Large-universe (`SSet.{v + 1}`) Cartesian & coCartesian classification**:
   - `ClassifiesLargeCartesianFibration.of_cartesianFibrationsEquivalent`,
     `.cartesianFibrationsEquivalent`, `.of_isPullback`,
     `exists_large_classifiesCartesianFibration`.
   - `ClassifiesLargeCocartesianFibration.of_cartesianFibrationsEquivalent_op`,
     `.cartesianFibrationsEquivalent_op`, `.of_isPullback`, `.exists_fiber_equivalence`,
     `exists_large_classifiesCocartesianFibration`, `classifiesCocartesianFibration_iff_large`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Same-universe coCartesian classifier existence and equivalence invariance -/

/-- Equivalence invariance of `ClassifiesCartesianFibration` in the total space. -/
private theorem classifiesCartesianFibration_of_equiv {X Y S : SSet.{v}}
    {p : X ⟶ S} {q : Y ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}}
    (hp : IsCartesianFibration p) (hχ : ClassifiesCartesianFibration q χ)
    (heq : CartesianFibrationsEquivalent p q) :
    ClassifiesCartesianFibration p χ := by
  let L := SSet.uliftFunctor.{v + 1, v}
  obtain ⟨f, hf, hfe, hfc⟩ := heq
  have hL : CartesianFibrationsEquivalent (L.map p) (L.map q) := by
    refine ⟨L.map f, by rw [← L.map_comp, hf], fun e he ↦ ?_,
      .of_categoricalEquivalences _
        (categoricalEquivalences_uliftFunctor_map hfc.categoricalEquivalences)⟩
    obtain ⟨e₀, rfl⟩ : ∃ e₀ : (Δ[1] : SSet.{v}) ⟶ X,
        (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e₀ = e := by
      obtain ⟨e₀, he₀⟩ :=
        fullyFaithfulSSetULift.map_surjective ((uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ e)
      exact ⟨e₀, by rw [he₀, Iso.inv_hom_id_assoc]⟩
    rw [Category.assoc, ← L.map_comp]
    exact isCartesianEdge_uliftFunctor_map (hfe e₀ (isCartesianEdge_of_uliftFunctor_map he))
  exact ⟨hp, hL.trans hχ.classifiesLarge.2⟩

/-- Two Cartesian fibrations in `SSet.{v}` classified by the same functor are equivalent. -/
theorem ClassifiesCartesianFibration.cartesianFibrationsEquivalent {X Y S : SSet.{v}}
    {p : X ⟶ S} {q : Y ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}}
    (hp : ClassifiesCartesianFibration p χ) (hq : ClassifiesCartesianFibration q χ) :
    CartesianFibrationsEquivalent p q := by
  have hqL : IsCartesianFibration ((SSet.uliftFunctor.{v + 1, v}).map q) :=
    isCartesianFibration_uliftFunctor_map hq.1
  have hPb : IsCartesianFibration (pullback.snd ambientUniversalProjection.{v}.hom χ) :=
    isCartesianFibration_ambientPullback χ
  exact CartesianFibrationsEquivalent.of_uliftFunctor_map
    (hp.classifiesLarge.2.trans (hq.classifiesLarge.2.symm hqL hPb))

/-- Equivalence invariance of `ClassifiesCocartesianFibration` in the total space. -/
theorem ClassifiesCocartesianFibration.of_cartesianFibrationsEquivalent_op {X Y S : SSet.{v}}
    {p : X ⟶ S} {q : Y ⟶ S} {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hp : IsCocartesianFibration p) (hχ : ClassifiesCocartesianFibration q χ)
    (heq : CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q)) :
    ClassifiesCocartesianFibration p χ :=
  ⟨hp, classifiesCartesianFibration_of_equiv hp hχ.2 heq⟩

/-- Two coCartesian fibrations in `SSet.{v}` classified by the same functor have equivalent
opposite Cartesian fibrations. -/
theorem ClassifiesCocartesianFibration.cartesianFibrationsEquivalent_op {X Y S : SSet.{v}}
    {p : X ⟶ S} {q : Y ⟶ S} {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hp : ClassifiesCocartesianFibration p χ) (hq : ClassifiesCocartesianFibration q χ) :
    CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q) :=
  hp.2.cartesianFibrationsEquivalent hq.2

/-- **Existence of small classified coCartesian fibrations.** Every functor
`χ : S↑ ⟶ Cat_∞` on the universe lift of `S : SSet.{v}` classifies a coCartesian fibration
`p : E ⟶ S` in the same universe `SSet.{v}`. -/
theorem exists_small_classifiesCocartesianFibration {S : SSet.{v}}
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) :
    ∃ (E : SSet.{v}) (p : E ⟶ S), ClassifiesCocartesianFibration p χ := by
  obtain ⟨Y, q, hq⟩ := exists_small_classifiesCartesianFibration (S := S.op) (oppositeClassifier χ)
  let p : Y.op ⟶ S := opFunctor.map q ≫ opFunctorCompOpFunctorIso.hom.app S
  have hcomm : opFunctorCompOpFunctorIso.hom.app Y ≫ q = opFunctor.map p := by
    ext d x; rfl
  have hpOp : IsCartesianFibration (opFunctor.map p) := by
    have hpb' : IsPullback (opFunctorCompOpFunctorIso.hom.app Y) (opFunctor.map p) q (𝟙 S.op) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hcomm]⟩
    exact isCartesianFibration_of_isPullback hpb' hq.1
  have heq : CartesianFibrationsEquivalent (opFunctor.map p) q :=
    CartesianFibrationsEquivalent.of_iso (opFunctorCompOpFunctorIso.app Y) hcomm
  exact ⟨Y.op, p, hpOp, classifiesCartesianFibration_of_equiv hpOp hq heq⟩

/-! ### Section 2: Large-universe (`SSet.{v + 1}`) Cartesian and coCartesian helpers -/

namespace ClassifiesLargeCartesianFibration

variable {X Y S : SSet.{v + 1}} {p : X ⟶ S} {q : Y ⟶ S}
  {χ : S ⟶ ambientOppositeCatInfinity.{v}}

/-- Equivalence invariance of `ClassifiesLargeCartesianFibration`. -/
theorem of_cartesianFibrationsEquivalent (hp : IsCartesianFibration p)
    (hq : ClassifiesLargeCartesianFibration q χ) (heq : CartesianFibrationsEquivalent p q) :
    ClassifiesLargeCartesianFibration p χ :=
  ⟨hp, heq.trans hq.2⟩

/-- Two large Cartesian fibrations classified by the same functor are equivalent. -/
theorem cartesianFibrationsEquivalent (hp : ClassifiesLargeCartesianFibration p χ)
    (hq : ClassifiesLargeCartesianFibration q χ) :
    CartesianFibrationsEquivalent p q :=
  hp.2.trans (hq.2.symm hq.1 (isCartesianFibration_ambientPullback χ))

/-- Base change of `ClassifiesLargeCartesianFibration`. -/
theorem of_isPullback {X' S' : SSet.{v + 1}} {p' : X' ⟶ S'} {r : X' ⟶ X} {f : S' ⟶ S}
    (hχ : ClassifiesLargeCartesianFibration p χ) (pb : IsPullback r p' p f) :
    ClassifiesLargeCartesianFibration p' (f ≫ χ) := by
  let qAmb := ambientUniversalProjection.{v}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection
  have hqχ : IsCartesianFibration (pullback.snd qAmb χ) :=
    isCartesianFibration_ambientPullback χ
  refine ⟨isCartesianFibration_of_isPullback pb hχ.1, ?_⟩
  exact ((CartesianFibrationsEquivalent.of_iso pb.isoPullback pb.isoPullback_hom_snd).trans
    (hχ.2.pullback_snd hχ.1 hqχ f)).trans
      (.of_iso (pullbackLeftPullbackSndIso qAmb χ f)
        (pullbackLeftPullbackSndIso_hom_snd qAmb χ f))

end ClassifiesLargeCartesianFibration

/-- Every functor `χ : S ⟶ Cat_∞ᵒᵖ` classifies the pullback of the universal Cartesian fibration. -/
theorem exists_large_classifiesCartesianFibration {S : SSet.{v + 1}}
    (χ : S ⟶ ambientOppositeCatInfinity.{v}) :
    ∃ (X : SSet.{v + 1}) (p : X ⟶ S), ClassifiesLargeCartesianFibration p χ :=
  ⟨pullback ambientUniversalProjection.{v}.hom χ,
    pullback.snd ambientUniversalProjection.{v}.hom χ,
    isCartesianFibration_ambientPullback χ, .refl _⟩

namespace ClassifiesLargeCocartesianFibration

variable {X Y S : SSet.{v + 1}} {p : X ⟶ S} {q : Y ⟶ S} {χ : S ⟶ catInfinity.{v}}

/-- Equivalence invariance of `ClassifiesLargeCocartesianFibration`. -/
theorem of_cartesianFibrationsEquivalent_op (hp : IsCocartesianFibration p)
    (hq : ClassifiesLargeCocartesianFibration q χ)
    (heq : CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q)) :
    ClassifiesLargeCocartesianFibration p χ :=
  ⟨hp, hq.2.of_cartesianFibrationsEquivalent hp heq⟩

/-- Two large coCartesian fibrations classified by the same functor have equivalent opposites. -/
theorem cartesianFibrationsEquivalent_op (hp : ClassifiesLargeCocartesianFibration p χ)
    (hq : ClassifiesLargeCocartesianFibration q χ) :
    CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q) :=
  hp.2.cartesianFibrationsEquivalent hq.2

/-- Base change of `ClassifiesLargeCocartesianFibration`. -/
theorem of_isPullback {X' S' : SSet.{v + 1}} {p' : X' ⟶ S'} {r : X' ⟶ X} {f : S' ⟶ S}
    (hχ : ClassifiesLargeCocartesianFibration p χ) (pb : IsPullback r p' p f) :
    ClassifiesLargeCocartesianFibration p' (f ≫ χ) := by
  have : opFunctor.{v + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  have h := hχ.2.of_isPullback (pb.map opFunctor)
  have heq : opFunctor.map f ≫ largeOppositeClassifier χ = largeOppositeClassifier (f ≫ χ) := by
    rw [largeOppositeClassifier, largeOppositeClassifier, ← Category.assoc, ← opFunctor.map_comp,
      Category.assoc]
  exact ⟨h.1, heq ▸ h⟩

/-- Every fiber of a classified large coCartesian fibration is equivalent to the lifted value of
its classifier, hence is essentially `v`-small. -/
theorem exists_fiber_equivalence (hχ : ClassifiesLargeCocartesianFibration p χ)
    (s : (Δ[0] : SSet.{v + 1}) ⟶ S) :
    ∃ (C : SmallQuasicategory.{v}) (f : (SSet.uliftFunctor.{v + 1, v}).obj C.1 ⟶ pullback p s),
      SimplicialMap.IsCategoricalEquivalence f := by
  let s' : (Δ[0] : SSet.{v + 1}) ⟶ S.op := (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map s
  have : opFunctor.{v + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  obtain ⟨f, hf⟩ := hχ.2.exists_fiber_equivalence s'
  let C := ambientOppositeVertex (s' ≫ largeOppositeClassifier χ)
  let pb : IsPullback (opFunctor.map (pullback.fst p s))
      (opFunctor.map (pullback.snd p s) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (opFunctor.map p) s' :=
    ((IsPullback.of_hasPullback p s).map opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [s'])
  let eFib : (pullback p s).op ≅ pullback (opFunctor.map p) s' := pb.isoPullback
  let : C.1.Quasicategory := C.2
  refine ⟨⟨C.1.op, quasicategory_op⟩,
    opFunctor.map (f ≫ eFib.inv) ≫ opFunctorCompOpFunctorIso.hom.app (pullback p s), ?_⟩
  refine .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _ ?_
    (categoricalEquivalences.of_isIso _))
  exact (categoricalEquivalences_op_iff _).2 (categoricalEquivalences.comp_mem _ _
    hf.categoricalEquivalences (categoricalEquivalences.of_isIso _))

end ClassifiesLargeCocartesianFibration

/-- Every functor `χ : S ⟶ Cat_∞` (for `S : SSet.{v + 1}`) classifies a coCartesian fibration
`p : X ⟶ S` in `SSet.{v + 1}`. -/
theorem exists_large_classifiesCocartesianFibration {S : SSet.{v + 1}}
    (χ : S ⟶ catInfinity.{v}) :
    ∃ (X : SSet.{v + 1}) (p : X ⟶ S), ClassifiesLargeCocartesianFibration p χ := by
  let Y := pullback ambientUniversalProjection.{v}.hom (largeOppositeClassifier χ)
  let q : Y ⟶ S.op := pullback.snd ambientUniversalProjection.{v}.hom (largeOppositeClassifier χ)
  have hq : ClassifiesLargeCartesianFibration q (largeOppositeClassifier χ) :=
    ⟨isCartesianFibration_ambientPullback _, .refl _⟩
  let p : Y.op ⟶ S := opFunctor.map q ≫ opFunctorCompOpFunctorIso.hom.app S
  have hcomm : opFunctorCompOpFunctorIso.hom.app Y ≫ q = opFunctor.map p := by
    ext d x; rfl
  have hpOp : IsCartesianFibration (opFunctor.map p) := by
    have hpb' : IsPullback (opFunctorCompOpFunctorIso.hom.app Y) (opFunctor.map p) q (𝟙 S.op) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hcomm]⟩
    exact isCartesianFibration_of_isPullback hpb' hq.1
  have heq : CartesianFibrationsEquivalent (opFunctor.map p) q :=
    CartesianFibrationsEquivalent.of_iso (opFunctorCompOpFunctorIso.app Y) hcomm
  exact ⟨Y.op, p, hpOp, hq.of_cartesianFibrationsEquivalent hpOp heq⟩

/-- A functor classifies a small coCartesian fibration iff it classifies its universe lift. -/
theorem classifiesCocartesianFibration_iff_large {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p)
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}) :
    ClassifiesCocartesianFibration p χ ↔
      ClassifiesLargeCocartesianFibration ((SSet.uliftFunctor.{v + 1, v}).map p) χ :=
  ⟨fun h ↦ ⟨isCartesianFibration_uliftFunctor_map hp, h.2.classifiesLarge⟩,
   fun h ↦ ⟨hp, (classifiesCartesianFibration_iff hp).2 h.2⟩⟩

end

end HigherToposTheory
