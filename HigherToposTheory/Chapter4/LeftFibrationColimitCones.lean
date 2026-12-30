module

public import HigherToposTheory.Chapter4.LeftFibrationRelativeColimits

import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.UndercategoryPostcompLifting
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinUnit

/-!
# Colimit cones over left fibrations

[HTT Proposition 4.4.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=316)
(April 9, 2017, printed p. 298, PDF p. 316). For a left fibration and a weakly
contractible diagram shape, the relative undercategory comparison is a
trivial Kan fibration. The postcomposition map on undercategories of the
base diagram is also a trivial Kan fibration, by the left-anodyne dual of
HTT Lemma 4.2.3.6. A section of this map lets trivial lifting descend from
the pullback to the base restriction. The same left-anodyne join result
applied to the inclusion of the empty set into a point lifts any specified
colimit cone in the base.
-/

public section

open CategoryTheory Limits MorphismProperty
open LeanFormalizations.Quasicategories (leftFibrations
  simplicialJoinOpIso simplicialJoinOpIso_naturality isIso_simplicialJoinInl_initial
  rlp_monomorphisms_of_rlp_precomp)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

private theorem isLeftAnodyne_join_map_of_isWeaklyContractible {K A B : SSet.{u}}
    (j : A ⟶ B) [Mono j] (hK : IsWeaklyContractible K) :
    IsLeftAnodyne (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) := by
  let u := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 K ×ₘ j)
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : Mono (SSet.opFunctor.map j) := inferInstance
  let v := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (SSet.opFunctor.map j ×ₘ 𝟙 K.op)
  let e : Arrow.mk (SSet.opFunctor.map u) ≅ Arrow.mk v :=
    Arrow.isoMk' _ _ (simplicialJoinOpIso K A) (simplicialJoinOpIso K B)
      (by simpa only [u, v, SSet.opFunctor.map_id] using (simplicialJoinOpIso_naturality (𝟙 K) j).symm)
  have hv : IsRightAnodyne v := isRightAnodyne_simplicialJoin_map_of_weaklyContractible
    (SSet.opFunctor.map j) ((isWeaklyContractible_op_iff K).2 hK)
  apply (isLeftAnodyne_iff_op_isRightAnodyne u).2
  intro X Y q hq
  exact (HasLiftingProperty.iff_of_arrow_iso_left e q).2 (hv q hq)

private theorem isLeftAnodyne_rightConeInclusion {K : SSet.{u}} (hK : IsWeaklyContractible K) :
    IsLeftAnodyne (simplicialJoinInl K (Δ[0] : SSet.{u})) := by
  let j : (⊥_ SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := initial.to _
  have : IsIso (simplicialJoinInl K (⊥_ SSet.{u})) := isIso_simplicialJoinInl_initial K
  have h := simplicialJoinInl_naturality (𝟙 K) j
  rw [Category.id_comp] at h
  rw [← h]
  intro X Y q hq
  have := isLeftAnodyne_join_map_of_isWeaklyContractible j hK q hq
  infer_instance

private theorem trivialKanFibrations_undercategoryPostcomp_of_leftFibrations
    {K C D : SSet.{u}} (p : K ⟶ C) (f : C ⟶ D) (hf : leftFibrations f)
    (hK : IsWeaklyContractible K) :
    trivialKanFibrations (simplicialUndercategoryPostcomp p f) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B j hj
  let : Mono j := hj
  apply hasLiftingProperty_simplicialUndercategoryPostcomp j p f
  exact isLeftAnodyne_join_map_of_isWeaklyContractible j hK f
    ((isLeftFibration_iff_leftFibrations f).2 hf)

private theorem trivialKanFibrations_of_pullback_of_section {X Y Z : SSet.{u}}
    {f : X ⟶ Z} {g : Y ⟶ Z} (s : Z ⟶ X) (hs : s ≫ f = 𝟙 Z)
    (h : trivialKanFibrations (pullback.fst f g)) : trivialKanFibrations g := by
  let l := pullback.lift (g ≫ s) (𝟙 Y) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
  apply (monomorphisms SSet.{u}).rlp.of_retract ?_ h
  refine { i := Arrow.homMk l s ?_, r := Arrow.homMk (pullback.snd f g) f ?_, retract := ?_ }
  · exact pullback.lift_fst _ _ _
  · exact pullback.condition.symm
  · apply Arrow.hom_ext
    · exact pullback.lift_snd _ _ _
    · exact hs

/-- HTT Proposition 4.4.2.9(1). A left fibration preserves and reflects colimit
cones on a weakly contractible simplicial set. -/
theorem isColimitDiagram_iff_comp_of_leftFibrations {K C D : SSet.{u}} (f : C ⟶ D)
    (hf : leftFibrations f) (hK : IsWeaklyContractible K)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram p ↔ IsColimitDiagram (p ≫ f) := by
  let k := simplicialJoinInl K (Δ[0] : SSet.{u})
  let φ := simplicialUndercategoryRelativeComparison k p f
  let θ := simplicialUndercategoryChange (r := k ≫ p ≫ f) (k ≫ p) (𝟙 K) f (by simp)
  let ψ := simplicialUndercategoryChange (r := k ≫ p ≫ f) (p ≫ f) k (𝟙 D) (by simp)
  have hφ : trivialKanFibrations φ := isRelativeColimitDiagram_of_leftFibrations f hf hK p
  rw [isColimitDiagram_iff_trivialKanFibrations_restrict p,
    isColimitDiagram_iff_trivialKanFibrations_restrict (p ≫ f),
    ← simplicialUndercategoryRelativeComparison_fst k p f]
  change trivialKanFibrations (φ ≫ pullback.fst θ ψ) ↔ trivialKanFibrations ψ
  constructor
  · intro h
    have hθ : trivialKanFibrations θ :=
      trivialKanFibrations_undercategoryPostcomp_of_leftFibrations (k ≫ p) f hf hK
    obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hθ
    apply trivialKanFibrations_of_pullback_of_section s hs
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hφ h ⊢
    exact rlp_monomorphisms_of_rlp_precomp φ (pullback.fst θ ψ) hφ h
  · intro h
    exact trivialKanFibrations.comp_mem _ _ hφ (trivialKanFibrations.pullback_fst _ _ h)

/-- HTT Proposition 4.4.2.9(2). A specified colimit cone on the image of a
diagram with weakly contractible shape lifts strictly along a left fibration
to a colimit cone on the original diagram. -/
theorem exists_colimitDiagram_lift_of_leftFibrations {K C D : SSet.{u}} (f : C ⟶ D)
    (hf : leftFibrations f) (hK : IsWeaklyContractible K) (p : K ⟶ C)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D)
    (hq : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q = p ≫ f) (hcolim : IsColimitDiagram q) :
    ∃ r : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ r = p ∧ r ≫ f = q ∧ IsColimitDiagram r := by
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  let sq : CommSq p i f q := ⟨hq.symm⟩
  have hi : HasLiftingProperty i f :=
    isLeftAnodyne_rightConeInclusion hK f ((isLeftFibration_iff_leftFibrations f).2 hf)
  obtain ⟨l⟩ := (hi.sq_hasLift sq).exists_lift
  refine ⟨l.l, l.fac_left, l.fac_right, (isColimitDiagram_iff_comp_of_leftFibrations f hf hK l.l).2 ?_⟩
  rwa [l.fac_right]

/-- HTT Proposition 4.4.2.9(1) with the Book left-fibration predicate. -/
theorem isColimitDiagram_iff_comp_of_isLeftFibration {K C D : SSet.{u}} (f : C ⟶ D)
    (hf : IsLeftFibration f) (hK : IsWeaklyContractible K)
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    IsColimitDiagram p ↔ IsColimitDiagram (p ≫ f) :=
  isColimitDiagram_iff_comp_of_leftFibrations f ((isLeftFibration_iff_leftFibrations f).1 hf) hK p

/-- HTT Proposition 4.4.2.9(2) with the Book left-fibration predicate. -/
theorem exists_colimitDiagram_lift_of_isLeftFibration {K C D : SSet.{u}} (f : C ⟶ D)
    (hf : IsLeftFibration f) (hK : IsWeaklyContractible K) (p : K ⟶ C)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D)
    (hq : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ q = p ≫ f) (hcolim : IsColimitDiagram q) :
    ∃ r : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ r = p ∧ r ≫ f = q ∧ IsColimitDiagram r :=
  exists_colimitDiagram_lift_of_leftFibrations f ((isLeftFibration_iff_leftFibrations f).1 hf)
    hK p q hq hcolim

end HigherToposTheory
