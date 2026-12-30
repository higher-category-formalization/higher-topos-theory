module

public import HigherToposTheory.Chapter6.UniversalCartesianTransport
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import all HigherToposTheory.Chapter6.UniversalColimits
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Classification of Cartesian fibrations and HTT Proposition 6.1.1.4

Formalization of [HTT Proposition 6.1.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=551)
(April 9, 2017, printed p. 533, PDF p. 551), together with the classification definitions it uses:

- **HTT Definition 3.3.2.2 (`ClassifiesCartesianFibration`)**: a functor
  `χ : S↑ ⟶ ambientOppositeCatInfinity.{v}` classifies a Cartesian fibration `p : E ⟶ S` if `p`
  is a Cartesian fibration and there is an equivalence of Cartesian fibrations over `S↑` between
  `p↑ : E↑ ⟶ S↑` and the strict pullback of `ambientUniversalProjection.{v}` along `χ`.
- **HTT Definition 5.5.3.1 (`prLOp`, `largePrLOp`, `FactorsThroughPrLOp`)**: the subcategory of
  `catInfinity` (at smallness universe `u` and ambient universe `max u v`, specializing at
  `v = u + 1` to `largeCatInfinity.{u}`) spanned by presentable quasicategories and
  small-colimit-preserving functors, and its opposite `prLOp ⊆ ambientOppositeCatInfinity`.
- **General classifying-functor transport (`ClassifiesCartesianFibration.factorsThroughPrLOp_iff`)**:
  for any Cartesian fibration `p : E ⟶ S` classified by `χ`, `χ` factors through `prLOp` if and
  only if every strict vertex fiber `E_s` is presentable and every pullback functor
  `e^* : E_{e(1)} ⟶ E_{e(0)}` preserves small colimits.
- **HTT Proposition 6.1.1.4**: for a quasicategory `X` admitting finite limits
  (`AdmitsFiniteColimits X.op`):
  1. `presentable_and_universalColimits_iff_fiberwise`: unconditional equivalence between
     `(IsPresentableQuasicategory X ∧ HasSmallUniversalColimits X)` and the fiberwise condition
     that every arrow fiber `X^{/U}` is presentable and every pullback functor `f^*` preserves
     small colimits.
  2. `presentable_and_universalColimits_iff_factorsThroughPrLOp`: unconditional equivalence with
     `FactorsThroughPrLOp χ` for any classifying functor `χ` of `arrowEndpoint X 1`.
  3. `presentable_and_universalColimits_of_exists_classifying_prLOp`: unconditional `(2) → (1)`.
  4. `presentable_and_universalColimits_iff_exists_classifying_prLOp`: full existential `(1) ↔ (2)`
     given the single checked classifying-functor existence boundary of HTT Theorem 3.2.0.1 /
     Remark 3.3.2.3 (`∃ χ, ClassifiesCartesianFibration (arrowEndpoint X 1) χ`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Universe lift of Cartesian edges, Cartesian fibrations, and pullback functors -/

private instance : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{v + 1, v} := by
  unfold SSet.uliftFunctor
  infer_instance

private theorem uliftTensor_app' {X Y : SSet.{v}} (d : SimplexCategoryᵒᵖ)
    (a : ((SSet.uliftFunctor.{v + 1, v}).obj X).obj d)
    (b : ((SSet.uliftFunctor.{v + 1, v}).obj Y).obj d) :
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{v + 1, v} X Y).app d ⟨a, b⟩ = ⟨⟨a.down, b.down⟩⟩ := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{v + 1, v} X Y) d) ⟨a, b⟩)
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{v + 1, v} X Y) d) ⟨a, b⟩)

private theorem uliftStdIso_natural {d e : SimplexCategory} (f : d ⟶ e) :
    (SSet.uliftFunctor.{v + 1, v}).map (stdSimplex.map f) ≫ (uliftStdIso.{v, v + 1} e).hom =
      (uliftStdIso.{v, v + 1} d).hom ≫ stdSimplex.map f := rfl

private theorem uliftStdIso_inv_natural {d e : SimplexCategory} (f : d ⟶ e) :
    stdSimplex.map f ≫ (uliftStdIso.{v, v + 1} e).inv =
      (uliftStdIso.{v, v + 1} d).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map (stdSimplex.map f) := rfl

/-- Inner fibrations are preserved by the one-step simplicial universe lift. -/
theorem innerFibration_uliftFunctor_map {E S : SSet.{v}} (p : E ⟶ S) [InnerFibration p] :
    InnerFibration ((SSet.uliftFunctor.{v + 1, v}).map p) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{v, v + 1}
  apply (innerFibration_iff (L.map p)).2
  intro A B i hi
  simp only [innerHornInclusions_eq_iSup, iSup_iff] at hi
  obtain ⟨n, ⟨k, hk0, hkn⟩⟩ := hi
  constructor
  intro f g sq
  let eH := uliftHornIso.{v, v + 1} (n + 2) k
  let eS := uliftStdIso.{v, v + 1} ⦋n + 2⦌
  let f₀ : (Λ[n + 2, k] : SSet.{v}) ⟶ E := ff.preimage (eH.hom ≫ f)
  let g₀ : (Δ[n + 2] : SSet.{v}) ⟶ S := ff.preimage (eS.hom ≫ g)
  have hsq₀ : CommSq f₀ (horn.{v} (n + 2) k).ι p g₀ := ⟨by
    apply ff.map_injective
    change L.map (f₀ ≫ p) = L.map ((horn.{v} (n + 2) k).ι ≫ g₀)
    rw [L.map_comp, L.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc, sq.w,
      ← Category.assoc, uliftHornIso_ι (n + 2) k, Category.assoc]⟩
  have hLift₀ : HasLiftingProperty (horn.{v} (n + 2) k).ι p :=
    ((innerFibration_iff p).1 inferInstance) _ (SSet.horn_ι_mem_innerHornInclusions hk0 hkn)
  obtain ⟨l₀⟩ := (hLift₀.sq_hasLift hsq₀).exists_lift
  refine CommSq.HasLift.mk' ⟨eS.inv ≫ L.map l₀.l, ?_, ?_⟩
  · apply (cancel_epi eH.hom).1
    rw [← Category.assoc, uliftHornIso_ι (n + 2) k, Category.assoc, Iso.hom_inv_id_assoc,
      ← L.map_comp, l₀.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← L.map_comp, l₀.fac_right, ff.map_preimage, Iso.inv_hom_id_assoc]

/-- Cartesian edges are preserved by the one-step simplicial universe lift. -/
theorem isCartesianEdge_uliftFunctor_map {E S : SSet.{v}} {p : E ⟶ S} {e : (Δ[1] : SSet.{v}) ⟶ E}
    (he : IsCartesianEdge p e) :
    IsCartesianEdge ((SSet.uliftFunctor.{v + 1, v}).map p)
      ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{v, v + 1}
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn (L.map p) _).2
  intro n f g sq hLast
  let eH := uliftHornIso.{v, v + 1} (0 + n + 2) (Fin.last (0 + n + 2))
  let eS := uliftStdIso.{v, v + 1} ⦋0 + n + 2⦌
  let f₀ : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{v}) ⟶ E := ff.preimage (eH.hom ≫ f)
  let g₀ : (Δ[0 + n + 2] : SSet.{v}) ⟶ S := ff.preimage (eS.hom ≫ g)
  have hsq₀ : CommSq f₀ (horn.{v} (0 + n + 2) (Fin.last (0 + n + 2))).ι p g₀ := ⟨by
    apply ff.map_injective
    change L.map (f₀ ≫ p) = L.map ((horn.{v} (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ g₀)
    rw [L.map_comp, L.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc, sq.w,
      ← Category.assoc, uliftHornIso_ι (0 + n + 2) (Fin.last (0 + n + 2)), Category.assoc]⟩
  have hLast₀ : lastOuterHornFinalEdge.{v} n ≫ f₀ = e := by
    apply ff.map_injective
    change L.map (lastOuterHornFinalEdge.{v} n ≫ f₀) = L.map e
    rw [L.map_comp, ff.map_preimage]
    have hEdgeCompat : L.map (lastOuterHornFinalEdge.{v} n) ≫ eH.hom =
        (uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ lastOuterHornFinalEdge.{v + 1} n := by
      apply (cancel_mono (horn.{v + 1} (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
      rw [Category.assoc, uliftHornIso_ι (0 + n + 2) (Fin.last (0 + n + 2)), ← Category.assoc]
      dsimp only [L]
      rw [← Functor.map_comp, lastOuterHornFinalEdge_comp_inclusion, Category.assoc,
        lastOuterHornFinalEdge_comp_inclusion]
      exact uliftStdIso_natural.{v} _
    rw [← Category.assoc, hEdgeCompat, Category.assoc, hLast, Iso.hom_inv_id_assoc]
  obtain ⟨⟨l₀⟩⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p e).1 he) n hsq₀ hLast₀
  refine CommSq.HasLift.mk' ⟨eS.inv ≫ L.map l₀.l, ?_, ?_⟩
  · apply (cancel_epi eH.hom).1
    rw [← Category.assoc, uliftHornIso_ι (0 + n + 2) (Fin.last (0 + n + 2)), Category.assoc,
      Iso.hom_inv_id_assoc, ← L.map_comp, l₀.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← L.map_comp, l₀.fac_right, ff.map_preimage, Iso.inv_hom_id_assoc]

/-- Cartesian fibrations are preserved by the one-step simplicial universe lift. -/
theorem isCartesianFibration_uliftFunctor_map {E S : SSet.{v}} {p : E ⟶ S}
    (hp : IsCartesianFibration p) :
    IsCartesianFibration ((SSet.uliftFunctor.{v + 1, v}).map p) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{v, v + 1}
  let : InnerFibration p := hp.innerFibration
  refine ⟨innerFibration_uliftFunctor_map p, fun f y hfy ↦ ?_⟩
  let f₀ : (Δ[1] : SSet.{v}) ⟶ S := ff.preimage ((uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ f)
  let y₀ : (Δ[0] : SSet.{v}) ⟶ E := ff.preimage ((uliftStdIso.{v, v + 1} ⦋0⦌).hom ≫ y)
  have hfy₀ : y₀ ≫ p = stdSimplex.δ (0 : Fin 2) ≫ f₀ := by
    apply ff.map_injective
    change L.map (y₀ ≫ p) = L.map (stdSimplex.δ (0 : Fin 2) ≫ f₀)
    rw [L.map_comp, L.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc, hfy,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ f) (uliftStdIso_natural.{v} (SimplexCategory.δ (0 : Fin 2))).symm
  obtain ⟨e₀, he₀0, he₀p, he₀Cart⟩ := hp.2 f₀ y₀ hfy₀
  refine ⟨(uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e₀, ?_, ?_,
    isCartesianEdge_uliftFunctor_map he₀Cart⟩
  · rw [← Category.assoc]
    change (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫
      L.map e₀ = y
    rw [uliftStdIso_inv_natural.{v} (SimplexCategory.δ (0 : Fin 2)), Category.assoc,
      ← L.map_comp]
    change (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ L.map (stdSimplex.δ (0 : Fin 2) ≫ e₀) = y
    rw [he₀0, ff.map_preimage, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, ← L.map_comp, he₀p, ff.map_preimage, Iso.inv_hom_id_assoc]

private theorem ulift_edgeEndpointPoint {S : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ S) (i : Fin 2) :
    (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map (edgeEndpointPoint e i) =
      edgeEndpointPoint ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map e) i := by
  fin_cases i
  · change (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map (edgeEndpointPoint e 0) =
      edgeEndpointPoint ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map e) 0
    rw [edgeEndpointPoint_zero, edgeEndpointPoint_zero, Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ _) (uliftStdIso_inv_natural.{v} (SimplexCategory.δ (1 : Fin 2))).symm).trans
      (Category.assoc _ _ _)
  · change (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map (edgeEndpointPoint e 1) =
      edgeEndpointPoint ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map e) 1
    rw [edgeEndpointPoint_one, edgeEndpointPoint_one, Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ _) (uliftStdIso_inv_natural.{v} (SimplexCategory.δ (0 : Fin 2))).symm).trans
      (Category.assoc _ _ _)

/-- Canonical isomorphism identifying the universe lift of a strict vertex fiber of `p` with the
strict vertex fiber of `L.map p` over the lifted point. -/
private def uliftFiberIso {E S : SSet.{v}} (p : E ⟶ S) (s : (Δ[0] : SSet.{v}) ⟶ S) :
    (SSet.uliftFunctor.{v + 1, v}).obj (pullback p s) ≅
      pullback ((SSet.uliftFunctor.{v + 1, v}).map p)
        ((uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map s) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let pb : IsPullback (L.map (pullback.fst p s))
      (L.map (pullback.snd p s) ≫ (uliftStdIso.{v, v + 1} ⦋0⦌).hom)
      (L.map p) ((uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ L.map s) :=
    ((IsPullback.of_hasPullback p s).map L).of_iso
      (Iso.refl _) (Iso.refl _) (uliftStdIso.{v, v + 1} ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  exact pb.isoPullback

private theorem uliftFiberIso_hom_fst {E S : SSet.{v}} (p : E ⟶ S) (s : (Δ[0] : SSet.{v}) ⟶ S) :
    (uliftFiberIso p s).hom ≫
        pullback.fst ((SSet.uliftFunctor.{v + 1, v}).map p)
          ((uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map s) =
      (SSet.uliftFunctor.{v + 1, v}).map (pullback.fst p s) := by
  unfold uliftFiberIso
  exact IsPullback.isoPullback_hom_fst _

/-- Canonical isomorphism identifying the universe lift of the strict pullback of `p` along an edge
`e` with the strict pullback of `L.map p` along the lifted edge `e'`. -/
private def uliftEdgePullbackIso {E S : SSet.{v}} (p : E ⟶ S) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    (SSet.uliftFunctor.{v + 1, v}).obj (pullback p e) ≅
      pullback ((SSet.uliftFunctor.{v + 1, v}).map p)
        ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let pb : IsPullback (L.map (pullback.fst p e))
      (L.map (pullback.snd p e) ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).hom)
      (L.map p) ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e) :=
    ((IsPullback.of_hasPullback p e).map L).of_iso
      (Iso.refl _) (Iso.refl _) (uliftStdIso.{v, v + 1} ⦋1⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  exact pb.isoPullback

private theorem uliftEdgePullbackIso_hom_fst {E S : SSet.{v}} (p : E ⟶ S)
    (e : (Δ[1] : SSet.{v}) ⟶ S) :
    (uliftEdgePullbackIso p e).hom ≫
        pullback.fst ((SSet.uliftFunctor.{v + 1, v}).map p)
          ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e) =
      (SSet.uliftFunctor.{v + 1, v}).map (pullback.fst p e) := by
  unfold uliftEdgePullbackIso
  exact IsPullback.isoPullback_hom_fst _

private theorem uliftEdgePullbackIso_hom_snd {E S : SSet.{v}} (p : E ⟶ S)
    (e : (Δ[1] : SSet.{v}) ⟶ S) :
    (uliftEdgePullbackIso p e).hom ≫
        pullback.snd ((SSet.uliftFunctor.{v + 1, v}).map p)
          ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e) =
      (SSet.uliftFunctor.{v + 1, v}).map (pullback.snd p e) ≫
        (uliftStdIso.{v, v + 1} ⦋1⦌).hom := by
  unfold uliftEdgePullbackIso
  exact IsPullback.isoPullback_hom_snd _

set_option backward.isDefEq.respectTransparency false in
/-- Lifting a Cartesian pullback functor along an edge `e : Δ[1] ⟶ S` produces a Cartesian
pullback functor for `L.map p` along the lifted edge `e'`. -/
private theorem ulift_isAssociatedRight {E S : SSet.{v}} {p : E ⟶ S}
    (e : (Δ[1] : SSet.{v}) ⟶ S)
    (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0))
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
    let L := SSet.uliftFunctor.{v + 1, v}
    let e' : (Δ[1] : SSet.{v + 1}) ⟶ L.obj S := (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e
    let φ (i : Fin 2) : L.obj (pullback p (edgeEndpointPoint e i)) ≅
        pullback (L.map p) (edgeEndpointPoint e' i) :=
      uliftFiberIso p (edgeEndpointPoint e i) ≪≫
        eqToIso (congrArg (fun t ↦ pullback (L.map p) t) (ulift_edgeEndpointPoint e i))
    (IntervalCorrespondence.ofEdge (L.map p) e').IsAssociatedRight
      ((φ 1).inv ≫ L.map g ≫ (φ 0).hom) := by
  intro L e' φ
  obtain ⟨G, hG⟩ := hg
  let A := pullback p (edgeEndpointPoint e 1)
  let B := pullback p (edgeEndpointPoint e 0)
  let A' := pullback (L.map p) (edgeEndpointPoint e' 1)
  let B' := pullback (L.map p) (edgeEndpointPoint e' 0)
  let Ghom : A ⊗ (Δ[1] : SSet.{v}) ⟶ pullback p e := G.hom
  have hGover : Ghom ≫ pullback.snd p e = snd A (Δ[1] : SSet.{v}) := G.over
  have hGsrc : IntervalCorrespondence.intervalFace A 0 ≫ Ghom =
      g ≫ (IntervalCorrespondence.ofEdge p e).sourceInclusion := G.atSource
  have hGtgt : IntervalCorrespondence.intervalFace A 1 ≫ Ghom =
      (IntervalCorrespondence.ofEdge p e).targetInclusion := G.atTarget
  let μ : L.obj A ⊗ L.obj (Δ[1] : SSet.{v}) ⟶ L.obj (A ⊗ (Δ[1] : SSet.{v})) :=
    Functor.LaxMonoidal.μ L A (Δ[1] : SSet.{v})
  let H : A' ⊗ (Δ[1] : SSet.{v + 1}) ⟶ pullback (L.map p) e' :=
    ((φ 1).inv ⊗ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ μ ≫ L.map Ghom ≫
      (uliftEdgePullbackIso p e).hom
  have hOver : H ≫ pullback.snd (L.map p) e' = snd A' (Δ[1] : SSet.{v + 1}) := by
    dsimp only [H]
    rw [Category.assoc, Category.assoc, Category.assoc, uliftEdgePullbackIso_hom_snd,
      ← Category.assoc (L.map Ghom), ← L.map_comp, hGover]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩
    change (uliftStdIso.{v, v + 1} ⦋1⦌).hom.app d
      ((L.map (snd A (Δ[1] : SSet.{v}))).app d
        (μ.app d ⟨(φ 1).inv.app d a, (uliftStdIso.{v, v + 1} ⦋1⦌).inv.app d t⟩)) = t
    rw [uliftTensor_app']
    change ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).hom).app d t = t
    rw [Iso.inv_hom_id]
    rfl
  have hFace (i : Fin 2) :
      IntervalCorrespondence.intervalFace A' i ≫
          (((φ 1).inv ⊗ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ μ) =
        (φ 1).inv ≫ L.map (IntervalCorrespondence.intervalFace A i) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    change μ.app d ⟨(φ 1).inv.app d a, (uliftStdIso.{v, v + 1} ⦋1⦌).inv.app d
      ((SSet.const (stdSimplex.obj₀Equiv.symm i) : A' ⟶ Δ[1]).app d a)⟩ = _
    rw [uliftTensor_app']
    apply ULift.ext
    apply Prod.ext
    · rfl
    · apply SSet.stdSimplex.objEquiv.injective; ext j; rfl
  have hIncl0 :
      L.map ((IntervalCorrespondence.ofEdge p e).sourceInclusion) ≫
          (uliftEdgePullbackIso p e).hom =
        (φ 0).hom ≫ (IntervalCorrespondence.ofEdge (L.map p) e').sourceInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, uliftEdgePullbackIso_hom_fst, ← L.map_comp]
      have hL : (IntervalCorrespondence.ofEdge p e).sourceInclusion ≫ pullback.fst p e =
          pullback.fst p (edgeEndpointPoint e 0) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫
          pullback.fst (pullback.snd p e) _) ≫ pullback.fst p e = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      have hR : (IntervalCorrespondence.ofEdge (L.map p) e').sourceInclusion ≫
          pullback.fst (L.map p) e' =
          pullback.fst (L.map p) (edgeEndpointPoint e' 0) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' 0).inv ≫
          pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.fst (L.map p) e' = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      rw [hL, Category.assoc, hR]
      dsimp only [φ]
      rw [Iso.trans_hom, Category.assoc]
      have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{v + 1}) ⟶ L.obj S} (h : t₁ = t₂),
          (eqToIso (congrArg (fun t ↦ pullback (L.map p) t) h)).hom ≫ pullback.fst (L.map p) t₂ =
            pullback.fst (L.map p) t₁ := by
        rintro _ _ rfl; exact Category.id_comp _
      rw [hEq (ulift_edgeEndpointPoint e 0), uliftFiberIso_hom_fst]
    · rw [Category.assoc, uliftEdgePullbackIso_hom_snd, ← Category.assoc, ← L.map_comp]
      have hL : (IntervalCorrespondence.ofEdge p e).sourceInclusion ≫ pullback.snd p e =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫
          pullback.fst (pullback.snd p e) _ ≫ pullback.snd p e = _
        rw [pullback.condition]; exact SSet.comp_const _ _
      have hR : (IntervalCorrespondence.ofEdge (L.map p) e').sourceInclusion ≫
          pullback.snd (L.map p) e' =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change (SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' 0).inv ≫
          pullback.fst (pullback.snd (L.map p) e') _ ≫ pullback.snd (L.map p) e' = _
        rw [pullback.condition]; exact SSet.comp_const _ _
      rw [hL, Category.assoc, hR]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
      apply SSet.stdSimplex.objEquiv.injective; ext j; rfl
  have hIncl1 :
      L.map ((IntervalCorrespondence.ofEdge p e).targetInclusion) ≫
          (uliftEdgePullbackIso p e).hom =
        (φ 1).hom ≫ (IntervalCorrespondence.ofEdge (L.map p) e').targetInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, uliftEdgePullbackIso_hom_fst, ← L.map_comp]
      have hL : (IntervalCorrespondence.ofEdge p e).targetInclusion ≫ pullback.fst p e =
          pullback.fst p (edgeEndpointPoint e 1) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv ≫
          pullback.fst (pullback.snd p e) _) ≫ pullback.fst p e = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      have hR : (IntervalCorrespondence.ofEdge (L.map p) e').targetInclusion ≫
          pullback.fst (L.map p) e' =
          pullback.fst (L.map p) (edgeEndpointPoint e' 1) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' 1).inv ≫
          pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.fst (L.map p) e' = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      rw [hL, Category.assoc, hR]
      dsimp only [φ]
      rw [Iso.trans_hom, Category.assoc]
      have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{v + 1}) ⟶ L.obj S} (h : t₁ = t₂),
          (eqToIso (congrArg (fun t ↦ pullback (L.map p) t) h)).hom ≫ pullback.fst (L.map p) t₂ =
            pullback.fst (L.map p) t₁ := by
        rintro _ _ rfl; exact Category.id_comp _
      rw [hEq (ulift_edgeEndpointPoint e 1), uliftFiberIso_hom_fst]
    · rw [Category.assoc, uliftEdgePullbackIso_hom_snd, ← Category.assoc, ← L.map_comp]
      have hL : (IntervalCorrespondence.ofEdge p e).targetInclusion ≫ pullback.snd p e =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        change (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv ≫
          pullback.fst (pullback.snd p e) _ ≫ pullback.snd p e = _
        rw [pullback.condition]; exact SSet.comp_const _ _
      have hR : (IntervalCorrespondence.ofEdge (L.map p) e').targetInclusion ≫
          pullback.snd (L.map p) e' =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        change (SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' 1).inv ≫
          pullback.fst (pullback.snd (L.map p) e') _ ≫ pullback.snd (L.map p) e' = _
        rw [pullback.condition]; exact SSet.comp_const _ _
      rw [hL, Category.assoc, hR]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
      apply SSet.stdSimplex.objEquiv.injective; ext j; rfl
  refine ⟨⟨H, hOver, ?_, ?_⟩, fun x ↦ ?_⟩
  · dsimp only [H]
    calc
      IntervalCorrespondence.intervalFace A' 0 ≫
          ((φ 1).inv ⊗ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ μ ≫ L.map Ghom ≫
            (uliftEdgePullbackIso p e).hom
        = (IntervalCorrespondence.intervalFace A' 0 ≫
            (((φ 1).inv ⊗ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ μ)) ≫
            L.map Ghom ≫ (uliftEdgePullbackIso p e).hom := by simp only [Category.assoc]
      _ = (φ 1).inv ≫ L.map (IntervalCorrespondence.intervalFace A 0 ≫ Ghom) ≫
            (uliftEdgePullbackIso p e).hom := by
            rw [hFace 0, L.map_comp]; simp only [Category.assoc]
      _ = (φ 1).inv ≫ L.map g ≫ (L.map ((IntervalCorrespondence.ofEdge p e).sourceInclusion) ≫
            (uliftEdgePullbackIso p e).hom) := by
            rw [hGsrc, L.map_comp]; simp only [Category.assoc]
      _ = ((φ 1).inv ≫ L.map g ≫ (φ 0).hom) ≫
            (IntervalCorrespondence.ofEdge (L.map p) e').sourceInclusion := by
            rw [hIncl0]; simp only [Category.assoc]
  · dsimp only [H]
    calc
      IntervalCorrespondence.intervalFace A' 1 ≫
          ((φ 1).inv ⊗ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ μ ≫ L.map Ghom ≫
            (uliftEdgePullbackIso p e).hom
        = (IntervalCorrespondence.intervalFace A' 1 ≫
            (((φ 1).inv ⊗ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ μ)) ≫
            L.map Ghom ≫ (uliftEdgePullbackIso p e).hom := by simp only [Category.assoc]
      _ = (φ 1).inv ≫ L.map (IntervalCorrespondence.intervalFace A 1 ≫ Ghom) ≫
            (uliftEdgePullbackIso p e).hom := by
            rw [hFace 1, L.map_comp]; simp only [Category.assoc]
      _ = (φ 1).inv ≫ (φ 1).hom ≫ (IntervalCorrespondence.ofEdge (L.map p) e').targetInclusion := by
            rw [hGtgt, hIncl1]
      _ = (IntervalCorrespondence.ofEdge (L.map p) e').targetInclusion := by
            rw [Iso.inv_hom_id_assoc]
  · let a₀ : A _⦋0⦌ := ((φ 1).inv.app (op ⦋0⦌) x).down
    have hProdExt : ∀ {u w : (Δ[1] : SSet.{v + 1}) ⟶ L.obj (A ⊗ (Δ[1] : SSet.{v}))},
        u ≫ L.map (fst A (Δ[1] : SSet.{v})) = w ≫ L.map (fst A (Δ[1] : SSet.{v})) →
        u ≫ L.map (snd A (Δ[1] : SSet.{v})) = w ≫ L.map (snd A (Δ[1] : SSet.{v})) →
        u = w := by
      intro u w h1 h2
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t
      apply ULift.ext
      apply Prod.ext
      · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h1 d) t)
      · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h2 d) t)
    have hEdge : IntervalCorrespondence.intervalEdge x ≫
        (((φ 1).inv ⊗ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ μ) =
        (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge a₀) := by
      apply hProdExt
      · rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_fst, tensorHom_fst,
          ← Category.assoc]
        have hFst : IntervalCorrespondence.intervalEdge x ≫ fst A' (Δ[1] : SSet.{v + 1}) =
            SSet.const x := lift_fst _ _
        have hFst₀ : IntervalCorrespondence.intervalEdge a₀ ≫ fst A (Δ[1] : SSet.{v}) =
            SSet.const a₀ := lift_fst _ _
        rw [hFst, SSet.const_comp, Category.assoc, ← L.map_comp, hFst₀]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t
        rfl
      · rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_snd, tensorHom_snd,
          ← Category.assoc]
        have hSnd : IntervalCorrespondence.intervalEdge x ≫ snd A' (Δ[1] : SSet.{v + 1}) =
            𝟙 (Δ[1] : SSet.{v + 1}) := lift_snd _ _
        have hSnd₀ : IntervalCorrespondence.intervalEdge a₀ ≫ snd A (Δ[1] : SSet.{v}) =
            𝟙 (Δ[1] : SSet.{v}) := lift_snd _ _
        rw [hSnd, Category.id_comp, Category.assoc, ← L.map_comp, hSnd₀, L.map_id, Category.comp_id]
    have hEqEdge : IntervalCorrespondence.intervalEdge x ≫ H =
        ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge a₀ ≫ Ghom)) ≫
          (uliftEdgePullbackIso p e).hom := by
      dsimp only [H]
      calc
        IntervalCorrespondence.intervalEdge x ≫
            ((φ 1).inv ⊗ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ μ ≫ L.map Ghom ≫
              (uliftEdgePullbackIso p e).hom
          = (IntervalCorrespondence.intervalEdge x ≫
              (((φ 1).inv ⊗ₘ (uliftStdIso.{v, v + 1} ⦋1⦌).inv) ≫ μ)) ≫
              L.map Ghom ≫ (uliftEdgePullbackIso p e).hom := by simp only [Category.assoc]
        _ = _ := by rw [hEdge, L.map_comp]; simp only [Category.assoc]
    rw [hEqEdge]
    have hCartLift : IsCartesianEdge (L.map (pullback.snd p e))
        ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge a₀ ≫ Ghom)) :=
      isCartesianEdge_uliftFunctor_map (hG a₀)
    have hPb2 : IsPullback (uliftEdgePullbackIso p e).inv (pullback.snd (L.map p) e')
        (L.map (pullback.snd p e)) (uliftStdIso.{v, v + 1} ⦋1⦌).inv := by
      have hw : (uliftEdgePullbackIso p e).inv ≫ L.map (pullback.snd p e) =
          pullback.snd (L.map p) e' ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc]
        exact ((congrArg (· ≫ (uliftStdIso.{v, v + 1} ⦋1⦌).inv)
          (uliftEdgePullbackIso_hom_snd p e)).trans
          (by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]; rfl)).symm
      exact IsPullback.of_horiz_isIso ⟨hw⟩
    exact isCartesianEdge_of_isPullback hPb2 _ (by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact hCartLift)

/-! ### Section 2: HTT Definition 3.3.2.2 (`ClassifiesCartesianFibration`) and fiber/edge transport -/

/-- The quasicategory represented by a vertex `x : Δ[0] ⟶ ambientOppositeCatInfinity.{v}`. -/
abbrev ambientOppositeVertex
    (x : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}) : SmallQuasicategory.{v} :=
  (coherentNerveVertexEquiv ambientOppositeQuasicategories.{v} (SSet.yonedaEquiv x)).unop

/-- **HTT Definition 3.3.2.2.** A functor `χ : S↑ ⟶ ambientOppositeCatInfinity.{v}` classifies a
Cartesian fibration `p : E ⟶ S` if `p` is a Cartesian fibration and there is a
Cartesian-edge-preserving categorical equivalence from `E↑` to the strict pullback of
`ambientUniversalProjection.{v}` along `χ` over `S↑`. By HTT Proposition 3.3.1.5
(`cartesianFibrationEquivalence_tfae`), this is equivalent to a fiberwise categorical equivalence
and to a marked Cartesian equivalence between the naturally marked total spaces. -/
@[expose] def ClassifiesCartesianFibration {E S : SSet.{v}} (p : E ⟶ S)
    (χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}) : Prop :=
  IsCartesianFibration p ∧
    ∃ (f : (SSet.uliftFunctor.{v + 1, v}).obj E ⟶
        pullback ambientUniversalProjection.{v}.hom χ),
      f ≫ pullback.snd ambientUniversalProjection.{v}.hom χ =
        (SSet.uliftFunctor.{v + 1, v}).map p ∧
      (∀ e : (Δ[1] : SSet.{v + 1}) ⟶ (SSet.uliftFunctor.{v + 1, v}).obj E,
        IsCartesianEdge ((SSet.uliftFunctor.{v + 1, v}).map p) e →
          IsCartesianEdge (pullback.snd ambientUniversalProjection.{v}.hom χ) (e ≫ f)) ∧
      SimplicialMap.IsCategoricalEquivalence f

/-- For any Cartesian fibration `p : E ⟶ S` classified by `χ`, the strict fiber `E_s` over a
vertex `s : Δ[0] ⟶ S` is presentable if and only if the quasicategory classified by `χ(s)` is
presentable. -/
theorem ClassifiesCartesianFibration.isPresentable_fiber_iff
    {E S : SSet.{max u v}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj S ⟶ ambientOppositeCatInfinity.{max u v}}
    (hχ : ClassifiesCartesianFibration p χ) (s : (Δ[0] : SSet.{max u v}) ⟶ S) :
    let s' : (Δ[0] : SSet.{max u v + 1}) ⟶ (SSet.uliftFunctor.{max u v + 1, max u v}).obj S :=
      (uliftStdIso.{max u v, max u v + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{max u v + 1, max u v}).map s
    IsPresentableQuasicategory.{u, max u v} (pullback p s) ↔
      IsPresentableQuasicategory.{u, max u v} (ambientOppositeVertex (s' ≫ χ)).1 := by
  intro s'
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  obtain ⟨hp, f, hw, hfCart, hfCat⟩ := hχ
  have hpL : IsCartesianFibration (L.map p) := isCartesianFibration_uliftFunctor_map hp
  have hqAmb : IsCartesianFibration ambientUniversalProjection.{max u v}.hom :=
    isCartesianFibration_ambientUniversalProjection.{max u v}
  have hqPb : IsCartesianFibration (pullback.snd ambientUniversalProjection.{max u v}.hom χ) :=
    isCartesianFibration_of_isPullback
      (IsPullback.of_hasPullback ambientUniversalProjection.{max u v}.hom χ) hqAmb
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration (L.map p) := hpL.innerFibration
  let : InnerFibration ambientUniversalProjection.{max u v}.hom := hqAmb.innerFibration
  let : InnerFibration (pullback.snd ambientUniversalProjection.{max u v}.hom χ) := hqPb.innerFibration
  let : (pullback p s).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd p s)
  let : (L.obj (pullback p s)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (pullback (L.map p) s').Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (L.map p) s')
  let : (pullback (pullback.snd ambientUniversalProjection.{max u v}.hom χ) s').Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ s')
  let : (pullback ambientUniversalProjection.{max u v}.hom (s' ≫ χ)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ (s' ≫ χ))
  let C := ambientOppositeVertex (s' ≫ χ)
  let : C.1.Quasicategory := C.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  have hFibCat : SSet.categoricalEquivalences (baseChangeMap hw s') := by
    have hAll : ∀ t : (Δ[0] : SSet.{max u v + 1}) ⟶ L.obj S,
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap hw t) :=
      ((cartesianFibrationEquivalence_tfae hpL hqPb f hw hfCart).out 1 2).1 hfCat
    exact (hAll s').categoricalEquivalences
  let pasteIso :
      pullback (pullback.snd ambientUniversalProjection.{max u v}.hom χ) s' ≅
        pullback ambientUniversalProjection.{max u v}.hom (s' ≫ χ) :=
    ((IsPullback.of_hasPullback (pullback.snd ambientUniversalProjection.{max u v}.hom χ) s').flip.paste_vert
      (IsPullback.of_hasPullback ambientUniversalProjection.{max u v}.hom χ).flip).flip.isoPullback
  have h1 : IsPresentableQuasicategory.{u, max u v} (pullback p s) ↔
      IsPresentableQuasicategory.{u, max u v + 1} (L.obj (pullback p s)) :=
    (IsPresentableQuasicategory.ulift_iff.{u, v} (pullback p s)).symm
  have h2 : IsPresentableQuasicategory.{u, max u v + 1} (L.obj (pullback p s)) ↔
      IsPresentableQuasicategory.{u, max u v + 1} (pullback (L.map p) s') :=
    isPresentableQuasicategory_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (uliftFiberIso p s).hom)
  have h3 : IsPresentableQuasicategory.{u, max u v + 1} (pullback (L.map p) s') ↔
      IsPresentableQuasicategory.{u, max u v + 1}
        (pullback (pullback.snd ambientUniversalProjection.{max u v}.hom χ) s') :=
    isPresentableQuasicategory_iff_of_categoricalEquivalences hFibCat
  have h4 : IsPresentableQuasicategory.{u, max u v + 1}
        (pullback (pullback.snd ambientUniversalProjection.{max u v}.hom χ) s') ↔
      IsPresentableQuasicategory.{u, max u v + 1}
        (pullback ambientUniversalProjection.{max u v}.hom (s' ≫ χ)) :=
    isPresentableQuasicategory_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso pasteIso.hom)
  have h5 : IsPresentableQuasicategory.{u, max u v + 1} (L.obj C.1) ↔
      IsPresentableQuasicategory.{u, max u v + 1}
        (pullback ambientUniversalProjection.{max u v}.hom (s' ≫ χ)) :=
    isPresentableQuasicategory_iff_of_categoricalEquivalences
      (categoricalEquivalences_ambientUniversalFiberComparison (s' ≫ χ))
  have h6 : IsPresentableQuasicategory.{u, max u v + 1} (L.obj C.1) ↔
      IsPresentableQuasicategory.{u, max u v} C.1 :=
    IsPresentableQuasicategory.ulift_iff.{u, v} C.1
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.symm.trans h6))))

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Let `χ` classify a Cartesian fibration `p : E ⟶ S`, and let `g` be a pullback functor of `p`
along an edge `e` of `S`. Up to homotopy and categorical equivalences, the universe lift of `g` is
the universe lift of the functor that `χ` assigns to `e`: both are equivalent to one functor `h`. -/
theorem ClassifiesCartesianFibration.exists_edgePullback_cospan
    {E S : SSet.{v}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}}
    (hχ : ClassifiesCartesianFibration p χ)
    (e : (Δ[1] : SSet.{v}) ⟶ S)
    (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0))
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
    let L := SSet.uliftFunctor.{v + 1, v}
    let F := ambientOppositeEdgeFunctor (((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e) ≫ χ)
    ∃ (A₁ A₀ : SSet.{v + 1}) (_ : A₁.Quasicategory) (_ : A₀.Quasicategory) (h : A₁ ⟶ A₀)
      (a₁ : L.obj (pullback p (edgeEndpointPoint e 1)) ⟶ A₁)
      (a₀ : L.obj (pullback p (edgeEndpointPoint e 0)) ⟶ A₀)
      (b₁ : L.obj _ ⟶ A₁) (b₀ : L.obj _ ⟶ A₀),
      SSet.categoricalEquivalences a₁ ∧ SSet.categoricalEquivalences a₀ ∧
      SSet.categoricalEquivalences b₁ ∧ SSet.categoricalEquivalences b₀ ∧
      AreHomotopic (a₁ ≫ h) (L.map g ≫ a₀) ∧ AreHomotopic (b₁ ≫ h) (L.map F ≫ b₀) := by
  intro L
  let e' : (Δ[1] : SSet.{v + 1}) ⟶ L.obj S := (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ L.map e
  let qAmb := ambientUniversalProjection.{v}.hom
  obtain ⟨hp, f, hw, hfCart, hfCat⟩ := hχ
  have hpL : IsCartesianFibration (L.map p) := isCartesianFibration_uliftFunctor_map hp
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{v}
  have hqPb : IsCartesianFibration (pullback.snd qAmb χ) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb χ) hqAmb
  have hqEdge : IsCartesianFibration (pullback.snd qAmb (e' ≫ χ)) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb (e' ≫ χ)) hqAmb
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration (L.map p) := hpL.innerFibration
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : InnerFibration (pullback.snd qAmb χ) := hqPb.innerFibration
  let : (pullback p (edgeEndpointPoint e 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  let : (pullback p (edgeEndpointPoint e 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  let : (L.obj (pullback p (edgeEndpointPoint e 1))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (L.obj (pullback p (edgeEndpointPoint e 0))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (pullback (L.map p) (edgeEndpointPoint e' 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (L.map p) _)
  let : (pullback (L.map p) (edgeEndpointPoint e' 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd (L.map p) _)
  let : (pullback qAmb (edgeEndpointPoint (e' ≫ χ) 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : (pullback qAmb (edgeEndpointPoint (e' ≫ χ) 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let C := ambientOppositeEdgeSource (e' ≫ χ)
  let D := ambientOppositeEdgeTarget (e' ≫ χ)
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let : (ambientMarkedValue (op C)).obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (ambientMarkedValue (op D)).obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  -- Step 1: pick a pullback functor `g_univ` for `qAmb` along `e' ≫ χ` and relate it to
  -- `ambientOppositeEdgeFunctor (e' ≫ χ)` via Milestone 1.
  obtain ⟨gUniv, hgUniv⟩ :=
    (IntervalCorrespondence.ofEdge qAmb (e' ≫ χ)).exists_isAssociatedRight hqEdge
  obtain ⟨u₁, u₀, hu₁, hu₀, hHomUniv⟩ :=
    ambientUniversalEdgePullback_areHomotopic (e' ≫ χ) gUniv hgUniv
  -- Step 2: lift `g` to `g'` for `L.map p` along `e'`.
  let φ (i : Fin 2) : L.obj (pullback p (edgeEndpointPoint e i)) ≅
      pullback (L.map p) (edgeEndpointPoint e' i) :=
    uliftFiberIso p (edgeEndpointPoint e i) ≪≫
      eqToIso (congrArg (fun t ↦ pullback (L.map p) t) (ulift_edgeEndpointPoint e i))
  let g' : pullback (L.map p) (edgeEndpointPoint e' 1) ⟶
      pullback (L.map p) (edgeEndpointPoint e' 0) :=
    (φ 1).inv ≫ L.map g ≫ (φ 0).hom
  have hg' : (IntervalCorrespondence.ofEdge (L.map p) e').IsAssociatedRight g' :=
    ulift_isAssociatedRight e g hg
  have hEq : (φ 1).hom ≫ g' = L.map g ≫ (φ 0).hom := by
    dsimp only [g']
    simp only [Iso.hom_inv_id_assoc]
  -- Step 3: push the Cartesian cylinder of `g'` through `f` to `pullback qAmb (e' ≫ χ)` and compare
  -- with `gUniv` via `areHomotopic_of_cartesian_cylinders`.
  let pasteEdge :
      pullback (pullback.snd qAmb χ) e' ≅ pullback qAmb (e' ≫ χ) :=
    ((IsPullback.of_hasPullback (pullback.snd qAmb χ) e').flip.paste_vert
      (IsPullback.of_hasPullback qAmb χ).flip).flip.isoPullback
  let fEdge : pullback (L.map p) e' ⟶ pullback qAmb (e' ≫ χ) :=
    baseChangeMap hw e' ≫ pasteEdge.hom
  have hfEdge_snd : fEdge ≫ pullback.snd qAmb (e' ≫ χ) = pullback.snd (L.map p) e' := by
    dsimp only [fEdge]
    rw [Category.assoc]
    have h1 : pasteEdge.hom ≫ pullback.snd qAmb (e' ≫ χ) =
        pullback.snd (pullback.snd qAmb χ) e' :=
      IsPullback.isoPullback_hom_snd _
    rw [h1]
    exact pullback.lift_snd _ _ _
  have hfEdge_fst : fEdge ≫ pullback.fst qAmb (e' ≫ χ) =
      pullback.fst (L.map p) e' ≫ f ≫ pullback.fst qAmb χ := by
    dsimp only [fEdge]
    rw [Category.assoc]
    have h1 : pasteEdge.hom ≫ pullback.fst qAmb (e' ≫ χ) =
        pullback.fst (pullback.snd qAmb χ) e' ≫ pullback.fst qAmb χ :=
      IsPullback.isoPullback_hom_fst _
    rw [h1, ← Category.assoc]
    dsimp only [baseChangeMap]
    rw [pullback.lift_fst, Category.assoc]
  have hPtComp (i : Fin 2) : edgeEndpointPoint e' i ≫ χ = edgeEndpointPoint (e' ≫ χ) i := by
    rw [SSet.const_comp]
    rfl
  let fFib (i : Fin 2) :
      pullback (L.map p) (edgeEndpointPoint e' i) ⟶
        pullback qAmb (edgeEndpointPoint (e' ≫ χ) i) :=
    baseChangeMap hw (edgeEndpointPoint e' i) ≫
      (((IsPullback.of_hasPullback (pullback.snd qAmb χ) (edgeEndpointPoint e' i)).flip.paste_vert
        (IsPullback.of_hasPullback qAmb χ).flip).flip.isoPullback).hom ≫
      eqToHom (congrArg (fun t ↦ pullback qAmb t) (hPtComp i))
  have hfFib_cat (i : Fin 2) : SSet.categoricalEquivalences (fFib i) := by
    have hAll : ∀ t : (Δ[0] : SSet.{v + 1}) ⟶ L.obj S,
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap hw t) :=
      ((cartesianFibrationEquivalence_tfae hpL hqPb f hw hfCart).out 1 2).1 hfCat
    exact SSet.categoricalEquivalences.comp_mem _ _
      (hAll (edgeEndpointPoint e' i)).categoricalEquivalences
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.of_isIso _))
  have hfFib_incl0 :
      (IntervalCorrespondence.ofEdge (L.map p) e').sourceInclusion ≫ fEdge =
        fFib 0 ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χ)).sourceInclusion := by
    apply pullback.hom_ext
    · have hL : (IntervalCorrespondence.ofEdge (L.map p) e').sourceInclusion ≫
          pullback.fst (L.map p) e' = pullback.fst (L.map p) (edgeEndpointPoint e' 0) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' 0).inv ≫
          pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.fst (L.map p) e' = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      have hR : (IntervalCorrespondence.ofEdge qAmb (e' ≫ χ)).sourceInclusion ≫
          pullback.fst qAmb (e' ≫ χ) = pullback.fst qAmb (edgeEndpointPoint (e' ≫ χ) 0) := by
        let e0 := SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χ) 0
        exact (Category.assoc e0.inv _ _).trans
          ((congrArg (e0.inv ≫ ·) (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst qAmb (e' ≫ χ) 0).symm).trans
            (e0.inv_hom_id_assoc _))
      have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}}
          (h : t₁ = t₂),
          eqToHom (congrArg (fun t ↦ pullback qAmb t) h) ≫ pullback.fst qAmb t₂ =
            pullback.fst qAmb t₁ := by
        rintro _ _ rfl; exact Category.id_comp _
      have hPaste : (((IsPullback.of_hasPullback (pullback.snd qAmb χ)
          (edgeEndpointPoint e' 0)).flip.paste_vert
          (IsPullback.of_hasPullback qAmb χ).flip).flip.isoPullback).hom ≫
          pullback.fst qAmb (edgeEndpointPoint e' 0 ≫ χ) =
          pullback.fst (pullback.snd qAmb χ) (edgeEndpointPoint e' 0) ≫ pullback.fst qAmb χ :=
        IsPullback.isoPullback_hom_fst _
      calc
        ((IntervalCorrespondence.ofEdge (L.map p) e').sourceInclusion ≫ fEdge) ≫
            pullback.fst qAmb (e' ≫ χ)
          = ((IntervalCorrespondence.ofEdge (L.map p) e').sourceInclusion ≫
              pullback.fst (L.map p) e') ≫ f ≫ pullback.fst qAmb χ :=
              (Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) hfEdge_fst).trans (Category.assoc _ _ _).symm)
        _ = pullback.fst (L.map p) (edgeEndpointPoint e' 0) ≫ f ≫ pullback.fst qAmb χ := by
              rw [hL]
        _ = (baseChangeMap hw (edgeEndpointPoint e' 0) ≫
              pullback.fst (pullback.snd qAmb χ) (edgeEndpointPoint e' 0)) ≫ pullback.fst qAmb χ := by
              dsimp only [baseChangeMap]; rw [pullback.lift_fst, Category.assoc]
        _ = baseChangeMap hw (edgeEndpointPoint e' 0) ≫
              ((((IsPullback.of_hasPullback (pullback.snd qAmb χ)
                (edgeEndpointPoint e' 0)).flip.paste_vert
                (IsPullback.of_hasPullback qAmb χ).flip).flip.isoPullback).hom ≫
                pullback.fst qAmb (edgeEndpointPoint e' 0 ≫ χ)) := by
              rw [hPaste, Category.assoc]
        _ = fFib 0 ≫ pullback.fst qAmb (edgeEndpointPoint (e' ≫ χ) 0) := by
              dsimp only [fFib]; rw [Category.assoc, Category.assoc, hEq (hPtComp 0)]
        _ = (fFib 0 ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χ)).sourceInclusion) ≫
              pullback.fst qAmb (e' ≫ χ) :=
              (congrArg (fFib 0 ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm
    · have hL : (IntervalCorrespondence.ofEdge (L.map p) e').sourceInclusion ≫
          pullback.snd (L.map p) e' = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd (L.map p) e')
            (g := SSet.const (stdSimplex.obj₀Equiv.symm 0)))).trans
            (by rw [← Category.assoc, SSet.comp_const]))
      have hR : (IntervalCorrespondence.ofEdge qAmb (e' ≫ χ)).sourceInclusion ≫
          pullback.snd qAmb (e' ≫ χ) = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd qAmb (e' ≫ χ))
            (g := SSet.const (stdSimplex.obj₀Equiv.symm 0)))).trans
            (by rw [← Category.assoc, SSet.comp_const]))
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hfEdge_snd).trans
          (hL.trans ((SSet.comp_const _ _).symm.trans
            ((congrArg (fFib 0 ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm))))
  have hfFib_incl1 :
      (IntervalCorrespondence.ofEdge (L.map p) e').targetInclusion ≫ fEdge =
        fFib 1 ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χ)).targetInclusion := by
    apply pullback.hom_ext
    · have hL : (IntervalCorrespondence.ofEdge (L.map p) e').targetInclusion ≫
          pullback.fst (L.map p) e' = pullback.fst (L.map p) (edgeEndpointPoint e' 1) := by
        change ((SimplicialCorrespondence.edgeEndpointFiberIso (L.map p) e' 1).inv ≫
          pullback.fst (pullback.snd (L.map p) e') _) ≫ pullback.fst (L.map p) e' = _
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      have hR : (IntervalCorrespondence.ofEdge qAmb (e' ≫ χ)).targetInclusion ≫
          pullback.fst qAmb (e' ≫ χ) = pullback.fst qAmb (edgeEndpointPoint (e' ≫ χ) 1) := by
        let e1 := SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χ) 1
        exact (Category.assoc e1.inv _ _).trans
          ((congrArg (e1.inv ≫ ·) (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst qAmb (e' ≫ χ) 1).symm).trans
            (e1.inv_hom_id_assoc _))
      have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}}
          (h : t₁ = t₂),
          eqToHom (congrArg (fun t ↦ pullback qAmb t) h) ≫ pullback.fst qAmb t₂ =
            pullback.fst qAmb t₁ := by
        rintro _ _ rfl; exact Category.id_comp _
      have hPaste : (((IsPullback.of_hasPullback (pullback.snd qAmb χ)
          (edgeEndpointPoint e' 1)).flip.paste_vert
          (IsPullback.of_hasPullback qAmb χ).flip).flip.isoPullback).hom ≫
          pullback.fst qAmb (edgeEndpointPoint e' 1 ≫ χ) =
          pullback.fst (pullback.snd qAmb χ) (edgeEndpointPoint e' 1) ≫ pullback.fst qAmb χ :=
        IsPullback.isoPullback_hom_fst _
      calc
        ((IntervalCorrespondence.ofEdge (L.map p) e').targetInclusion ≫ fEdge) ≫
            pullback.fst qAmb (e' ≫ χ)
          = ((IntervalCorrespondence.ofEdge (L.map p) e').targetInclusion ≫
              pullback.fst (L.map p) e') ≫ f ≫ pullback.fst qAmb χ :=
              (Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) hfEdge_fst).trans (Category.assoc _ _ _).symm)
        _ = pullback.fst (L.map p) (edgeEndpointPoint e' 1) ≫ f ≫ pullback.fst qAmb χ := by
              rw [hL]
        _ = (baseChangeMap hw (edgeEndpointPoint e' 1) ≫
              pullback.fst (pullback.snd qAmb χ) (edgeEndpointPoint e' 1)) ≫ pullback.fst qAmb χ := by
              dsimp only [baseChangeMap]; rw [pullback.lift_fst, Category.assoc]
        _ = baseChangeMap hw (edgeEndpointPoint e' 1) ≫
              ((((IsPullback.of_hasPullback (pullback.snd qAmb χ)
                (edgeEndpointPoint e' 1)).flip.paste_vert
                (IsPullback.of_hasPullback qAmb χ).flip).flip.isoPullback).hom ≫
                pullback.fst qAmb (edgeEndpointPoint e' 1 ≫ χ)) := by
              rw [hPaste, Category.assoc]
        _ = fFib 1 ≫ pullback.fst qAmb (edgeEndpointPoint (e' ≫ χ) 1) := by
              dsimp only [fFib]; rw [Category.assoc, Category.assoc, hEq (hPtComp 1)]
        _ = (fFib 1 ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χ)).targetInclusion) ≫
              pullback.fst qAmb (e' ≫ χ) :=
              (congrArg (fFib 1 ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm
    · have hL : (IntervalCorrespondence.ofEdge (L.map p) e').targetInclusion ≫
          pullback.snd (L.map p) e' = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd (L.map p) e')
            (g := SSet.const (stdSimplex.obj₀Equiv.symm 1)))).trans
            (by rw [← Category.assoc, SSet.comp_const]))
      have hR : (IntervalCorrespondence.ofEdge qAmb (e' ≫ χ)).targetInclusion ≫
          pullback.snd qAmb (e' ≫ χ) = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd qAmb (e' ≫ χ))
            (g := SSet.const (stdSimplex.obj₀Equiv.symm 1)))).trans
            (by rw [← Category.assoc, SSet.comp_const]))
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hfEdge_snd).trans
          (hL.trans ((SSet.comp_const _ _).symm.trans
            ((congrArg (fFib 1 ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm))))
  obtain ⟨G', hG'⟩ := hg'
  obtain ⟨GU, hGU⟩ := hgUniv
  let G'hom : pullback (L.map p) (edgeEndpointPoint e' 1) ⊗ (Δ[1] : SSet.{v + 1}) ⟶
      pullback (L.map p) e' := G'.hom
  let GUhom : pullback qAmb (edgeEndpointPoint (e' ≫ χ) 1) ⊗ (Δ[1] : SSet.{v + 1}) ⟶
      pullback qAmb (e' ≫ χ) := GU.hom
  let H₁ : pullback (L.map p) (edgeEndpointPoint e' 1) ⊗ (Δ[1] : SSet.{v + 1}) ⟶
      pullback qAmb (e' ≫ χ) :=
    G'hom ≫ fEdge
  let H₂ : pullback (L.map p) (edgeEndpointPoint e' 1) ⊗ (Δ[1] : SSet.{v + 1}) ⟶
      pullback qAmb (e' ≫ χ) :=
    (fFib 1 ▷ (Δ[1] : SSet.{v + 1})) ≫ GUhom
  have hOver₁ : H₁ ≫ pullback.snd qAmb (e' ≫ χ) = snd _ Δ[1] := by
    dsimp only [H₁]; rw [Category.assoc, hfEdge_snd]; exact G'.over
  have hOver₂ : H₂ ≫ pullback.snd qAmb (e' ≫ χ) = snd _ Δ[1] := by
    dsimp only [H₂]
    exact (Category.assoc _ _ _).trans
      ((congrArg ((fFib 1 ▷ (Δ[1] : SSet.{v + 1})) ≫ ·) GU.over).trans (whiskerRight_snd _ _))
  have hTgt : IntervalCorrespondence.intervalFace _ 1 ≫ H₁ =
      IntervalCorrespondence.intervalFace _ 1 ≫ H₂ := by
    dsimp only [H₁, H₂]
    have hL : IntervalCorrespondence.intervalFace _ 1 ≫ G'hom ≫ fEdge =
        (IntervalCorrespondence.ofEdge (L.map p) e').targetInclusion ≫ fEdge := by
      rw [← Category.assoc]
      exact congrArg (· ≫ fEdge) G'.atTarget
    have hFace : IntervalCorrespondence.intervalFace _ 1 ≫ (fFib 1 ▷ (Δ[1] : SSet.{v + 1})) =
        fFib 1 ≫ IntervalCorrespondence.intervalFace _ 1 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hR : IntervalCorrespondence.intervalFace _ 1 ≫
        (fFib 1 ▷ (Δ[1] : SSet.{v + 1})) ≫ GUhom =
        fFib 1 ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χ)).targetInclusion :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ GUhom) hFace).trans
          ((Category.assoc _ _ _).trans (congrArg (fFib 1 ≫ ·) GU.atTarget)))
    rw [hL, hR]
    exact hfFib_incl1
  have hCart₁ (x : (pullback (L.map p) (edgeEndpointPoint e' 1)) _⦋0⦌) :
      IsCartesianEdge (pullback.snd qAmb (e' ≫ χ)) (IntervalCorrespondence.intervalEdge x ≫ H₁) := by
    dsimp only [H₁]
    have hx := hG' x
    have hxBase : IsCartesianEdge (L.map p)
        ((IntervalCorrespondence.intervalEdge x ≫ G'hom) ≫ pullback.fst (L.map p) e') :=
      (hpL.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback (L.map p) e') _).1 hx
    have hxF : IsCartesianEdge (pullback.snd qAmb χ)
        (((IntervalCorrespondence.intervalEdge x ≫ G'hom) ≫ pullback.fst (L.map p) e') ≫ f) :=
      hfCart _ hxBase
    have hxAmb : IsCartesianEdge qAmb
        ((((IntervalCorrespondence.intervalEdge x ≫ G'hom) ≫ pullback.fst (L.map p) e') ≫ f) ≫
          pullback.fst qAmb χ) :=
      (hqAmb.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback qAmb χ) _).1 hxF
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback qAmb (e' ≫ χ))
    have hEqAmb : (IntervalCorrespondence.intervalEdge x ≫ G'hom ≫ fEdge) ≫
          pullback.fst qAmb (e' ≫ χ) =
        (((IntervalCorrespondence.intervalEdge x ≫ G'hom) ≫ pullback.fst (L.map p) e') ≫ f) ≫
          pullback.fst qAmb χ := by
      calc
        (IntervalCorrespondence.intervalEdge x ≫ G'hom ≫ fEdge) ≫ pullback.fst qAmb (e' ≫ χ)
          = (IntervalCorrespondence.intervalEdge x ≫ G'hom) ≫ (fEdge ≫ pullback.fst qAmb (e' ≫ χ)) := by
              simp only [Category.assoc]
        _ = (IntervalCorrespondence.intervalEdge x ≫ G'hom) ≫
              (pullback.fst (L.map p) e' ≫ f ≫ pullback.fst qAmb χ) := by rw [hfEdge_fst]
        _ = _ := by simp only [Category.assoc]
    exact hEqAmb.symm ▸ hxAmb
  have hCart₂ (x : (pullback (L.map p) (edgeEndpointPoint e' 1)) _⦋0⦌) :
      IsCartesianEdge (pullback.snd qAmb (e' ≫ χ)) (IntervalCorrespondence.intervalEdge x ≫ H₂) := by
    dsimp only [H₂]
    have hEdge : IntervalCorrespondence.intervalEdge x ≫ (fFib 1 ▷ (Δ[1] : SSet.{v + 1})) =
        IntervalCorrespondence.intervalEdge ((fFib 1).app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    rw [← Category.assoc, hEdge]
    exact hGU ((fFib 1).app (op ⦋0⦌) x)
  have hHomFib := areHomotopic_of_cartesian_cylinders hqEdge H₁ H₂ hOver₁ hOver₂ hTgt hCart₁ hCart₂
  let e0 := SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e' ≫ χ) 0
  have hEq1 : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ H₁)
      (stdSimplex.isTerminalObj₀.from _)
      (by rw [Category.assoc, hOver₁, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e0.hom =
      g' ≫ fFib 0 := by
    have hL : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ H₁)
        (stdSimplex.isTerminalObj₀.from _)
        (by rw [Category.assoc, hOver₁, lift_snd]; exact (SSet.comp_const _ _).symm) =
        g' ≫ fFib 0 ≫ e0.inv := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        dsimp only [H₁]
        rw [← Category.assoc]
        exact (congrArg (· ≫ fEdge) G'.atSource).trans
          ((Category.assoc _ _ _).trans (congrArg (g' ≫ ·) hfFib_incl0))
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hL]
    calc
      (g' ≫ fFib 0 ≫ e0.inv) ≫ e0.hom = g' ≫ fFib 0 ≫ (e0.inv ≫ e0.hom) := by
        simp only [Category.assoc]
      _ = g' ≫ fFib 0 := by rw [e0.inv_hom_id, Category.comp_id]
  have hEq2 : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ H₂)
      (stdSimplex.isTerminalObj₀.from _)
      (by rw [Category.assoc, hOver₂, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e0.hom =
      fFib 1 ≫ gUniv := by
    have hFace0 : IntervalCorrespondence.intervalFace _ 0 ≫ H₂ =
        fFib 1 ≫ gUniv ≫ (IntervalCorrespondence.ofEdge qAmb (e' ≫ χ)).sourceInclusion := by
      dsimp only [H₂]
      have hFace : IntervalCorrespondence.intervalFace _ 0 ≫ (fFib 1 ▷ (Δ[1] : SSet.{v + 1})) =
          fFib 1 ≫ IntervalCorrespondence.intervalFace _ 0 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ GUhom) hFace).trans
          ((Category.assoc _ _ _).trans (congrArg (fFib 1 ≫ ·) GU.atSource)))
    have hL : pullback.lift (IntervalCorrespondence.intervalFace _ 0 ≫ H₂)
        (stdSimplex.isTerminalObj₀.from _)
        (by rw [Category.assoc, hOver₂, lift_snd]; exact (SSet.comp_const _ _).symm) =
        fFib 1 ≫ gUniv ≫ e0.inv := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hFace0]; rfl
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hL]
    calc
      (fFib 1 ≫ gUniv ≫ e0.inv) ≫ e0.hom = fFib 1 ≫ gUniv ≫ (e0.inv ≫ e0.hom) := by
        simp only [Category.assoc]
      _ = fFib 1 ≫ gUniv := by rw [e0.inv_hom_id, Category.comp_id]
  have hHomG' : AreHomotopic (fFib 1 ≫ gUniv) (g' ≫ fFib 0) := by
    rw [← hEq1, ← hEq2]
    exact (hHomFib.comp_right e0.hom).symm
  refine ⟨_, _, inferInstance, inferInstance, gUniv, (φ 1).hom ≫ fFib 1, (φ 0).hom ≫ fFib 0, u₁, u₀,
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (hfFib_cat 1),
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (hfFib_cat 0), hu₁, hu₀, ?_, hHomUniv⟩
  have hSquare : (φ 1).hom ≫ g' ≫ fFib 0 = L.map g ≫ (φ 0).hom ≫ fFib 0 :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fFib 0) hEq).trans (Category.assoc _ _ _))
  have hHom := hHomG'.comp_left (φ 1).hom
  rw [hSquare] at hHom
  exact hHom

/-- For any Cartesian fibration `p : E ⟶ S` classified by `χ`, an associated pullback functor
`g : E_{e(1)} ⟶ E_{e(0)}` along an edge `e : Δ[1] ⟶ S` preserves `u`-small colimits if and only
if the functor `ambientOppositeEdgeFunctor (e' ≫ χ)` classified by `χ` along `e'` preserves
`u`-small colimits. -/
theorem ClassifiesCartesianFibration.edgePullback_preservesSmallColimits_iff
    {E S : SSet.{max u v}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj S ⟶ ambientOppositeCatInfinity.{max u v}}
    (hχ : ClassifiesCartesianFibration p χ)
    (e : (Δ[1] : SSet.{max u v}) ⟶ S)
    (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0))
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
    let e' : (Δ[1] : SSet.{max u v + 1}) ⟶ (SSet.uliftFunctor.{max u v + 1, max u v}).obj S :=
      (uliftStdIso.{max u v, max u v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{max u v + 1, max u v}).map e
    PresheafAmbient.PreservesSmallColimits.{u, max u v} g ↔
      PresheafAmbient.PreservesSmallColimits.{u, max u v} (ambientOppositeEdgeFunctor (e' ≫ χ)) := by
  intro e'
  have : InnerFibration p := hχ.1.innerFibration
  have (t : (Δ[0] : SSet.{max u v}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  have := (ambientOppositeEdgeSource (e' ≫ χ)).2
  have := (ambientOppositeEdgeTarget (e' ≫ χ)).2
  have (C : SSet.{max u v}) [C.Quasicategory] :
      ((SSet.uliftFunctor.{max u v + 1, max u v}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨A₁, A₀, _, _, h, a₁, a₀, b₁, b₀, ha₁, ha₀, hb₁, hb₀, ha, hb⟩ :=
    hχ.exists_edgePullback_cospan e g hg
  exact (preservesSmallColimits_ulift_iff.{u, v} g).symm.trans
    ((preservesSmallColimits_iff_of_homotopic_equivalences ha₁ ha₀ ha).trans
      ((preservesSmallColimits_iff_of_homotopic_equivalences hb₁ hb₀ hb).symm.trans
        (preservesSmallColimits_ulift_iff.{u, v} (ambientOppositeEdgeFunctor (e' ≫ χ)))))

/-! ### Section 3: HTT Definition 5.5.3.1 (`prLOp`, `largePrLOp`, and `FactorsThroughPrLOp`) -/

set_option linter.checkUnivs false in
/-- **HTT Definition 5.5.3.1 (opposite form).** The subcategory `prLOp.{u, v}` of
`ambientOppositeCatInfinity.{max u v}` spanned by `u`-presentable quasicategories and
`u`-small-colimit-preserving functors. At `v = u + 1`, this is the opposite of
`Pr^L ⊆ \widehat{Cat}_∞` (`largeCatInfinity.{u}.op ≅ ambientOppositeCatInfinity.{u + 1}`). -/
@[expose] def prLOp : (ambientOppositeCatInfinity.{max u v}).Subcomplex where
  obj n := { σ |
    (∀ i : ⦋0⦌ ⟶ n.unop,
      IsPresentableQuasicategory.{u, max u v}
        (ambientOppositeVertex (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)).1) ∧
    (∀ θ : ⦋1⦌ ⟶ n.unop,
      PresheafAmbient.PreservesSmallColimits.{u, max u v}
        (ambientOppositeEdgeFunctor (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ))) }
  map {n m} α σ hσ := by
    have hMap (k : SimplexCategory) (β : k ⟶ m.unop) :
        stdSimplex.map β ≫ SSet.yonedaEquiv.symm
            (ambientOppositeCatInfinity.{max u v}.map α σ) =
          stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
      have hα : SSet.yonedaEquiv.symm (ambientOppositeCatInfinity.{max u v}.map α σ) =
          stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        change ambientOppositeCatInfinity.{max u v}.map (stdSimplex.objEquiv x).op
            (ambientOppositeCatInfinity.{max u v}.map α σ) =
          ambientOppositeCatInfinity.{max u v}.map (stdSimplex.objEquiv x ≫ α.unop).op σ
        rw [op_comp, Functor.map_comp]
        rfl
      rw [hα, ← Category.assoc, ← stdSimplex.map_comp]
    exact ⟨fun i ↦ hMap ⦋0⦌ i ▸ hσ.1 (i ≫ α.unop),
      fun θ ↦ hMap ⦋1⦌ θ ▸ hσ.2 (θ ≫ α.unop)⟩

/-- **HTT Definition 5.5.3.1 (large specialization `(Pr^L)^op ⊆ (\widehat{Cat}_∞)^op`).** -/
abbrev largePrLOp : (ambientOppositeCatInfinity.{u + 1}).Subcomplex := prLOp.{u, u + 1}

set_option linter.checkUnivs false in
/-- A functor `χ : T ⟶ ambientOppositeCatInfinity.{max u v}` factors through `prLOp.{u, v}`
(HTT Proposition 6.1.1.4(2)) if it lifts across the inclusion `prLOp.{u, v}.ι`. -/
@[expose] def FactorsThroughPrLOp {T : SSet.{max u v + 1}}
    (χ : T ⟶ ambientOppositeCatInfinity.{max u v}) : Prop :=
  ∃ χ' : T ⟶ (prLOp.{u, v} : SSet.{max u v + 1}), χ' ≫ prLOp.{u, v}.ι = χ

private theorem preservesSmallColimits_ambientOppositeEdgeFunctor_of_eq
    {e₁ e₂ : (Δ[1] : SSet.{max u v + 1}) ⟶ ambientOppositeCatInfinity.{max u v}} (h : e₁ = e₂) :
    PresheafAmbient.PreservesSmallColimits.{u, max u v} (ambientOppositeEdgeFunctor e₁) →
      PresheafAmbient.PreservesSmallColimits.{u, max u v} (ambientOppositeEdgeFunctor e₂) := by
  subst h; exact id

/-- A functor `χ : T ⟶ ambientOppositeCatInfinity.{max u v}` factors through `prLOp.{u, v}`
if and only if every vertex represents a presentable quasicategory and every edge represents a
`u`-small-colimit-preserving functor. -/
theorem factorsThroughPrLOp_iff {T : SSet.{max u v + 1}}
    (χ : T ⟶ ambientOppositeCatInfinity.{max u v}) :
    FactorsThroughPrLOp.{u, v} χ ↔
      (∀ x : (Δ[0] : SSet.{max u v + 1}) ⟶ T,
        IsPresentableQuasicategory.{u, max u v} (ambientOppositeVertex (x ≫ χ)).1) ∧
      (∀ e : (Δ[1] : SSet.{max u v + 1}) ⟶ T,
        PresheafAmbient.PreservesSmallColimits.{u, max u v}
          (ambientOppositeEdgeFunctor (e ≫ χ))) := by
  constructor
  · rintro ⟨χ', rfl⟩
    refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
    · have hMem : SSet.yonedaEquiv (x ≫ χ' ≫ prLOp.{u, v}.ι) ∈ prLOp.{u, v}.obj (op ⦋0⦌) := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact (SSet.yonedaEquiv (x ≫ χ')).2
      have h0 := hMem.1 (𝟙 ⦋0⦌)
      simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Equiv.symm_apply_apply] using h0
    · have hMem : SSet.yonedaEquiv (e ≫ χ' ≫ prLOp.{u, v}.ι) ∈ prLOp.{u, v}.obj (op ⦋1⦌) := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact (SSet.yonedaEquiv (e ≫ χ')).2
      have hId : stdSimplex.map (𝟙 ⦋1⦌) ≫
          SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e ≫ χ' ≫ prLOp.{u, v}.ι)) =
          e ≫ χ' ≫ prLOp.{u, v}.ι := by
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Equiv.symm_apply_apply]
      intro K hKs q hq
      let : FunctorToTypes.Small.{u} K := hKs
      exact preservesSmallColimits_ambientOppositeEdgeFunctor_of_eq.{u, v} hId (hMem.2 (𝟙 ⦋1⦌)) q hq
  · rintro ⟨hV, hE⟩
    refine ⟨SSet.Subcomplex.lift χ ?_, SSet.Subcomplex.lift_ι _ _⟩
    rintro n _ ⟨t, rfl⟩
    have hEq (k : SimplexCategory) (β : k ⟶ n.unop) :
        stdSimplex.map β ≫ SSet.yonedaEquiv.symm (χ.app n t) =
          (stdSimplex.map β ≫ SSet.yonedaEquiv.symm t) ≫ χ := by
      rw [Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ⟨fun i ↦ hEq ⦋0⦌ i ▸ hV (stdSimplex.map i ≫ SSet.yonedaEquiv.symm t),
      fun θ ↦ preservesSmallColimits_ambientOppositeEdgeFunctor_of_eq.{u, v} (hEq ⦋1⦌ θ).symm
        (hE (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm t))⟩

/-- **First step of the proof of HTT Proposition 6.1.1.4.** If `χ` classifies a Cartesian
fibration `p : E ⟶ S`, then `χ` factors through `prLOp` if and only if every strict fiber `E_s`
is presentable and every pullback functor along an edge `e : Δ[1] ⟶ S` preserves `u`-small
colimits. -/
theorem ClassifiesCartesianFibration.factorsThroughPrLOp_iff
    {E S : SSet.{max u v}} {p : E ⟶ S}
    {χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj S ⟶ ambientOppositeCatInfinity.{max u v}}
    (hχ : ClassifiesCartesianFibration p χ) :
    FactorsThroughPrLOp.{u, v} χ ↔
      (∀ s : (Δ[0] : SSet.{max u v}) ⟶ S,
        IsPresentableQuasicategory.{u, max u v} (pullback p s)) ∧
      (∀ (e : (Δ[1] : SSet.{max u v}) ⟶ S)
        (g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)),
        (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g →
        PresheafAmbient.PreservesSmallColimits.{u, max u v} g) := by
  let L := SSet.uliftFunctor.{max u v + 1, max u v}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{max u v, max u v + 1}
  let : InnerFibration p := hχ.1.innerFibration
  rw [HigherToposTheory.factorsThroughPrLOp_iff]
  constructor
  · rintro ⟨hV, hE⟩
    refine ⟨fun s ↦ (hχ.isPresentable_fiber_iff.{u, v} s).2 (hV _), fun e g hg ↦
      (hχ.edgePullback_preservesSmallColimits_iff.{u, v} e g hg).2 (hE _)⟩
  · rintro ⟨hFib, hPull⟩
    refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
    · let s : (Δ[0] : SSet.{max u v}) ⟶ S :=
        ff.preimage ((uliftStdIso.{max u v, max u v + 1} ⦋0⦌).hom ≫ x)
      have hs : (uliftStdIso.{max u v, max u v + 1} ⦋0⦌).inv ≫
          (SSet.uliftFunctor.{max u v + 1, max u v}).map s = x := by
        dsimp only [s]; rw [ff.map_preimage, Iso.inv_hom_id_assoc]
      have hRes := (hχ.isPresentable_fiber_iff.{u, v} s).1 (hFib s)
      rwa [hs] at hRes
    · let e₀ : (Δ[1] : SSet.{max u v}) ⟶ S :=
        ff.preimage ((uliftStdIso.{max u v, max u v + 1} ⦋1⦌).hom ≫ e)
      have he₀ : (uliftStdIso.{max u v, max u v + 1} ⦋1⦌).inv ≫
          (SSet.uliftFunctor.{max u v + 1, max u v}).map e₀ = e := by
        dsimp only [e₀]; rw [ff.map_preimage, Iso.inv_hom_id_assoc]
      let : (pullback p (edgeEndpointPoint e₀ 0)).Quasicategory :=
        SSet.quasicategory_of_innerFibration (pullback.snd p _)
      let : (pullback p (edgeEndpointPoint e₀ 1)).Quasicategory :=
        SSet.quasicategory_of_innerFibration (pullback.snd p _)
      have hpEdge : IsCartesianFibration (pullback.snd p e₀) :=
        isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e₀) hχ.1
      obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge p e₀).exists_isAssociatedRight hpEdge
      intro K hKs q hq
      let : FunctorToTypes.Small.{u} K := hKs
      exact preservesSmallColimits_ambientOppositeEdgeFunctor_of_eq.{u, v}
        (congrArg (· ≫ χ) he₀)
        ((hχ.edgePullback_preservesSmallColimits_iff.{u, v} e₀ g hg).1 (hPull e₀ g hg)) q hq

/-! ### Section 4: HTT Proposition 6.1.1.4 -/

/-- If `X` admits finite limits (`AdmitsFiniteColimits X.op`), then `X` admits pullbacks, so
`arrowEndpoint X 1 : O_X ⟶ X` is a Cartesian fibration (HTT Lemma 6.1.1.1). -/
theorem isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op {X : SSet.{v}}
    [X.Quasicategory] (hFinLim : AdmitsFiniteColimits X.op) :
    IsCartesianFibration (arrowEndpoint X 1) :=
  isCartesianFibration_arrowTarget_iff_cospanLimits.2
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hFinLim (Λ[2, 2] : SSet.{v}))

/-- **HTT Proposition 6.1.1.4 (unconditional fiberwise equivalence).** Let `X` be an ∞-category
which admits finite limits. Then `X` is presentable and colimits in `X` are universal if and only
if every arrow fiber `X^{/U}` is presentable and every pullback functor `f^* : X^{/V} ⟶ X^{/U}`
preserves small colimits. -/
theorem presentable_and_universalColimits_iff_fiberwise
    {X : SSet.{max u v}} [X.Quasicategory] (hFinLim : AdmitsFiniteColimits X.op) :
    (IsPresentableQuasicategory.{u, max u v} X ∧ HasSmallUniversalColimits.{max u v, u} X) ↔
      (∀ s : (Δ[0] : SSet.{max u v}) ⟶ X,
        IsPresentableQuasicategory.{u, max u v} (fixedTargetArrowFiber s)) ∧
      (∀ (f : (Δ[1] : SSet.{max u v}) ⟶ X)
        (g : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⟶
          fixedTargetArrowFiber (edgeEndpointPoint f 0)),
        (arrowPullbackCorrespondence f).IsAssociatedRight g →
        PresheafAmbient.PreservesSmallColimits.{u, max u v} g) := by
  have hp : IsCartesianFibration (arrowEndpoint X 1) :=
    isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op hFinLim
  constructor
  · rintro ⟨hPres, hUniv⟩
    refine ⟨fun s ↦ hPres.fixedTargetArrowFiber s, fun f g hg K hKs q hq ↦ ?_⟩
    let : FunctorToTypes.Small.{u} K := hKs
    exact (hUniv K).2 f g hg q hq
  · rintro ⟨hFib, hPull⟩
    obtain ⟨t, ht⟩ := exists_isFinal_of_admitsFiniteColimits_op hFinLim
    have hPres : IsPresentableQuasicategory.{u, max u v} X :=
      isPresentableQuasicategory_of_fixedTargetArrowFiber_isFinal ht (hFib (SSet.const t))
    have hUniv : HasSmallUniversalColimits.{max u v, u} X := fun K hKs ↦ by
      let : FunctorToTypes.Small.{u} K := hKs
      exact ⟨hp, fun f g hg q hq ↦ hPull f g hg q hq⟩
    exact ⟨hPres, hUniv⟩

/-- **HTT Proposition 6.1.1.4 (for any classifying functor `χ`).** Let `X` be an ∞-category which
admits finite limits, and let `χ : X↑ ⟶ ambientOppositeCatInfinity` classify the Cartesian
fibration `arrowEndpoint X 1 : O_X ⟶ X`. Then `X` is presentable with universal small colimits
if and only if `χ` factors through `prLOp`. -/
theorem presentable_and_universalColimits_iff_factorsThroughPrLOp
    {X : SSet.{max u v}} [X.Quasicategory] (hFinLim : AdmitsFiniteColimits X.op)
    {χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶ ambientOppositeCatInfinity.{max u v}}
    (hχ : ClassifiesCartesianFibration (arrowEndpoint X 1) χ) :
    (IsPresentableQuasicategory.{u, max u v} X ∧ HasSmallUniversalColimits.{max u v, u} X) ↔
      FactorsThroughPrLOp.{u, v} χ :=
  (presentable_and_universalColimits_iff_fiberwise.{u, v} hFinLim).trans
    (hχ.factorsThroughPrLOp_iff).symm

/-- **HTT Proposition 6.1.1.4, `(2) → (1)` (unconditional).** If `X` admits finite limits and
`arrowEndpoint X 1 : O_X ⟶ X` is classified by a functor `χ` factoring through `prLOp`, then `X`
is presentable and small colimits in `X` are universal. -/
theorem presentable_and_universalColimits_of_exists_classifying_prLOp
    {X : SSet.{max u v}} [X.Quasicategory] (hFinLim : AdmitsFiniteColimits X.op)
    (h : ∃ χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶
        ambientOppositeCatInfinity.{max u v},
      ClassifiesCartesianFibration (arrowEndpoint X 1) χ ∧ FactorsThroughPrLOp.{u, v} χ) :
    IsPresentableQuasicategory.{u, max u v} X ∧ HasSmallUniversalColimits.{max u v, u} X := by
  obtain ⟨χ, hχ, hPrL⟩ := h
  exact (presentable_and_universalColimits_iff_factorsThroughPrLOp.{u, v} hFinLim hχ).2 hPrL

/-- **HTT Proposition 6.1.1.4 (full existential equivalence, parameterized by HTT Theorem 3.2.0.1 /
Remark 3.3.2.3).** Let `X` be an ∞-category which admits finite limits, and suppose the Cartesian
fibration `arrowEndpoint X 1 : O_X ⟶ X` admits a classifying functor `χ`. Then:
1. `X` is presentable and small colimits in `X` are universal
if and only if
2. `arrowEndpoint X 1 : O_X ⟶ X` is classified by a functor factoring through `prLOp`. -/
theorem presentable_and_universalColimits_iff_exists_classifying_prLOp
    {X : SSet.{max u v}} [X.Quasicategory] (hFinLim : AdmitsFiniteColimits X.op)
    (hClass : ∃ χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶
        ambientOppositeCatInfinity.{max u v},
      ClassifiesCartesianFibration (arrowEndpoint X 1) χ) :
    (IsPresentableQuasicategory.{u, max u v} X ∧ HasSmallUniversalColimits.{max u v, u} X) ↔
      ∃ χ : (SSet.uliftFunctor.{max u v + 1, max u v}).obj X ⟶
          ambientOppositeCatInfinity.{max u v},
        ClassifiesCartesianFibration (arrowEndpoint X 1) χ ∧ FactorsThroughPrLOp.{u, v} χ := by
  refine ⟨fun h1 ↦ ?_, presentable_and_universalColimits_of_exists_classifying_prLOp.{u, v} hFinLim⟩
  obtain ⟨χ, hχ⟩ := hClass
  exact ⟨χ, hχ,
    (presentable_and_universalColimits_iff_factorsThroughPrLOp.{u, v} hFinLim hχ).1 h1⟩

/-- **HTT Proposition 6.1.1.4 (canonical large-category specialization `X : SSet.{u + 1}`,
`largePrLOp ⊆ ambientOppositeCatInfinity.{u + 1} ≅ largeCatInfinity.{u}.op`).** -/
theorem presentable_and_universalColimits_iff_exists_classifying_largePrLOp
    {X : SSet.{u + 1}} [X.Quasicategory] (hFinLim : AdmitsFiniteColimits X.op)
    (hClass : ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ ambientOppositeCatInfinity.{u + 1},
      ClassifiesCartesianFibration (arrowEndpoint X 1) χ) :
    (IsPresentableQuasicategory.{u, u + 1} X ∧ HasSmallUniversalColimits.{u + 1, u} X) ↔
      ∃ χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ ambientOppositeCatInfinity.{u + 1},
        ClassifiesCartesianFibration (arrowEndpoint X 1) χ ∧ FactorsThroughPrLOp.{u, u + 1} χ :=
  presentable_and_universalColimits_iff_exists_classifying_prLOp.{u, u + 1} hFinLim hClass

end

end HigherToposTheory
