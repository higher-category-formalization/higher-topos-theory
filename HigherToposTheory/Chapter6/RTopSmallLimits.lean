module

public import HigherToposTheory.Chapter6.FilteredRTopLimits
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
public import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter6.RTopPullbacks.UnconditionalRTopPullbacks
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter6.ContinuousOrdinalDiagrams
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions

/-!
# Small limits of ∞-topoi (HTT Corollary 6.3.4.7)

[HTT Corollary 6.3.4.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=632)
(April 9, 2017, printed p. 614): the ∞-category `RTop` admits small limits.

The printed proof combines Theorem 6.3.3.1 (small filtered limits), Proposition 6.3.4.1 (a final
object) and Proposition 6.3.4.6 (pullbacks) through Corollaries 4.2.3.11 and 4.4.2.4. We follow it
in the opposite `RTopᵒᵖ`, where these are statements about colimits: Corollary 4.4.2.4 gives
finite colimits from an initial object and pushouts, Corollary 4.2.3.11 gives `κ`-small colimits
from finite colimits and colimits indexed by `κ`-small filtered posets, and the latter come from
Theorem 6.3.3.1 (corrected per Hub #3638 in its proof).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

namespace RTopSmallLimits

open ProperGeometricMorphisms

private theorem opFunctorCompOpFunctorIso_inv_comp_map_hom (Y : SSet.{v}) :
    (opFunctorCompOpFunctorIso.app Y.op).inv ≫
      opFunctor.map (opFunctorCompOpFunctorIso.app Y).hom = 𝟙 Y.op := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s; rfl

/-- A limit in `D` of the opposite of a diagram `p : K ⟶ Dᵒᵖ` gives a colimit of `p` in `Dᵒᵖ`. -/
theorem exists_isInfinityColimit_op {D K : SSet.{v}} (p : K ⟶ D.op)
    (q₀ : simplicialLeftCone K.op ⟶ D)
    (hq : simplicialLeftConeDiagram.app K.op ≫ q₀ =
      opFunctor.map p ≫ (opFunctorCompOpFunctorIso.app D).hom)
    (hlim : IsLimitDiagram q₀) :
    ∃ c : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p c := by
  let α := opFunctorCompOpFunctorIso.{v}
  let r := oppositeLimitConeDiagram q₀
  have hr : IsColimitDiagram r := (isLimitDiagram_iff_isColimitDiagram_opposite q₀).1 hlim
  let s : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ D.op :=
    simplicialJoinBifunctor.map ((α.app K).symm.hom ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫ r
  have hs : IsColimitDiagram s := (isColimitDiagram_iff_of_iso (α.app K).symm r).1 hr
  have hsd : simplicialJoinInl K (Δ[0] : SSet.{v}) ≫ s = p := by
    have h1 := simplicialJoinInl_naturality ((α.app K).symm.hom) (𝟙 (Δ[0] : SSet.{v}))
    have h2 : simplicialJoinInl K.op.op (Δ[0] : SSet.{v}) ≫ r =
        opFunctor.map (simplicialLeftConeDiagram.app K.op ≫ q₀) := by
      change simplicialRightConeDiagram.app K.op.op ≫ (simplicialLeftConeOpIso K.op).inv ≫
        opFunctor.map q₀ = _
      rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, Functor.map_comp]
    have h3 : (α.app K).symm.hom ≫ opFunctor.map (opFunctor.map p) = p ≫ (α.app D.op).inv :=
      (α.inv.naturality p).symm
    show (simplicialJoinInl K (Δ[0] : SSet.{v}) ≫
      simplicialJoinBifunctor.map ((α.app K).symm.hom ×ₘ 𝟙 (Δ[0] : SSet.{v}))) ≫ r = p
    erw [h1]
    show (α.app K).symm.hom ≫ (simplicialJoinInl K.op.op (Δ[0] : SSet.{v}) ≫ r) = p
    rw [h2]
    rw [hq, Functor.map_comp, ← Category.assoc, h3,
      Category.assoc, opFunctorCompOpFunctorIso_inv_comp_map_hom, Category.comp_id]
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨s, hsd⟩, ?_⟩
  rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact hs

set_option backward.isDefEq.respectTransparency false in
private theorem small_nonDegenerate_of_small (K : SSet.{v}) [hK : FunctorToTypes.Small.{u} K] :
    Small.{u} K.N := by
  have : ∀ n : ℕ, Small.{u} (K _⦋n⦌) := fun n ↦ hK (op ⦋n⦌)
  let e : K.N → Σ n : ℕ, K _⦋n⦌ := fun x ↦ ⟨x.dim, x.simplex⟩
  have he : Function.Injective e := by
    intro x y h
    obtain ⟨dx, ⟨sx, hnx⟩, rfl⟩ := SSet.N.mk_surjective x
    obtain ⟨dy, ⟨sy, hny⟩, rfl⟩ := SSet.N.mk_surjective y
    simp only [e, SSet.N.mk_dim, SSet.N.mk_simplex, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h'⟩
    cases eq_of_heq h'
    rfl
  exact small_of_injective he

private theorem pow_lt_of_isRegular {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    ∀ a < Cardinal.aleph0.{v}, ∀ b < κ, b ^ a < κ := by
  intro a ha b hb
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 ha
  rcases lt_or_ge b Cardinal.aleph0 with hb0 | hb0
  · exact (Cardinal.power_lt_aleph0 hb0 ha).trans_le hκ.aleph0_le
  · exact (Cardinal.power_nat_le hb0).trans_lt hb

/-- **HTT Corollary 6.3.4.7.** The ∞-category `RTop` admits small limits. -/
theorem admitsSmallLimits_rTop : AdmitsSmallLimitsOfSize.{u, u + 2} (rTop.{u} : SSet.{u + 2}) := by
  let X : SSet.{u + 2} := (rTop.{u} : SSet.{u + 2}).op
  let : X.Quasicategory := quasicategory_op
  -- Finite colimits in `RTopᵒᵖ` (Propositions 6.3.4.1 and 6.3.4.6, Corollary 4.4.2.4).
  have hPO : AdmitsPushouts X := admitsPushouts_op_of_admitsPullbacks admitsPullbacks_rTop
  have hInit : HasInitialObject X := ⟨_, isInitial_op_of_isFinal isFinal_spaces_rTop⟩
  have hFin : AdmitsFiniteColimits X :=
    (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts X).2 ⟨hInit, hPO⟩
  have h₀ : IsKappaClosed X Cardinal.aleph0.{u + 2} :=
    (FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits X).2 hFin
  -- Colimits in `RTopᵒᵖ` indexed by small filtered posets (Theorem 6.3.3.1).
  have hFilt (κ : Cardinal.{u}) :
      HasSmallFilteredPosetColimits X Cardinal.aleph0.{u + 2} (Cardinal.lift.{u + 2} κ) := by
    intro I _ hI hIf p
    have : Small.{u} I := ((hasCardinalLT_lift_iff I κ).1 hI).small
    let : FunctorToTypes.Small.{u} (nerve I) := ContinuousOrdinalDiagrams.small_nerve I
    obtain ⟨q₀, hq₀, hlim, -⟩ :=
      (FilteredRTopLimits.rTop_admitsFilteredLimits_and_preservesFilteredLimits hIf).1
        (opFunctor.map p ≫ (opFunctorCompOpFunctorIso.app _).hom)
    exact exists_isInfinityColimit_op p q₀ hq₀ hlim
  -- Small colimits in `RTopᵒᵖ` (Corollary 4.2.3.11), and their opposites.
  intro K _ d
  have : FunctorToTypes.Small.{u} K.op := fun n ↦ by
    have : Small.{u} (K.obj (op n.unop)) := ‹FunctorToTypes.Small.{u} K› _
    exact small_of_injective SSet.opObjEquiv.injective
  have : Small.{u} K.op.N := small_nonDegenerate_of_small K.op
  obtain ⟨κ, hκ, hK⟩ := HasCardinalLT.exists_regular_cardinal.{u} K.op.N
  have hX : IsKappaClosed X (Cardinal.lift.{u + 2} κ) :=
    (isKappaClosed_iff_smallFilteredPosetColimits Cardinal.isRegular_aleph0 hκ.lift
      (pow_lt_of_isRegular hκ.lift)).2 ⟨h₀, hFilt κ⟩
  obtain ⟨c, hc⟩ := hX.exists_colimit ((hasCardinalLT_lift_iff _ κ).2 hK) (opFunctor.map d)
  rw [isInfinityColimit_iff_isColimitDiagram] at hc
  generalize simplicialUndercategoryVertexEquiv (opFunctor.map d) c = sv at hc
  obtain ⟨s, hs⟩ := sv
  obtain ⟨q, rfl⟩ := (oppositeLimitConeDiagram_bijective K _).2 s
  refine ⟨q, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite q).2 hc⟩
  let ff : opFunctor.{u + 2}.FullyFaithful := opEquivalence.fullyFaithfulFunctor
  apply ff.map_injective
  rw [Functor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
  exact hs

end RTopSmallLimits

end

end HigherToposTheory
