module

public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FreeCocompletionProperty
import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter6.AccessiblePresheafLocalizations
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter7.GeometricMorphismImagePresentable
import HigherToposTheory.Chapter7.ReflectiveTopos

/-!
# Presentable full subcategories of ∞-topoi which are stable under colimits and finite limits

Let `X` be an ∞-topos.

* `IsInfinityTopos.exists_leftExact_presheafLocalization_of_isFullyFaithful`,
  `IsInfinityTopos.of_isFullyFaithful`: let `Y` be a presentable ∞-category with finite limits, and
  let `U : Y ⟶ X` be fully faithful, left exact, and preserve small colimits. Then `Y` is an
  ∞-topos.
* `IsInfinityTopos.fullSubcategory_of_isPresentableQuasicategory`: a presentable full subcategory of
  `X` which is stable under small colimits and finite limits is an ∞-topos.

In the source this is a consequence of Giraud's theorem ([HTT Theorem
6.1.0.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=547)), and it is the last step in the
proof of [HTT Proposition 6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653). Here an
∞-topos is an accessible left exact localization of an ∞-category of presheaves on a small
∞-category, and Giraud's theorem is not used.

Stability under small colimits cannot be omitted: the full subcategory of the discrete spaces is
presentable and stable under finite limits in the ∞-topos of spaces, but it is not an ∞-topos. This
is not formalized here.

## The proof

Choose a regular cardinal `τ` such that `Y` is `τ`-accessible and the `τ`-compact objects of `Y` are
stable under finite limits. Let `A` be a small model of the full subcategory of these objects. The
inclusion of `A` extends to a functor `R : P(A) ⟶ Y` which preserves small colimits. By
`exists_isFullyFaithful_rightAdjoint_of_presheaves`, `R` is a localization whose right adjoint
preserves `τ`-filtered colimits. The restriction of `R ≫ U` to `A` is left exact, so `R ≫ U` is
left exact by `IsInfinityTopos.isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp`. Since `U`
is fully faithful, it detects finite limits, and `R` is left exact.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem admitsFiniteColimits_of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : AdmitsFiniteColimits C) : AdmitsFiniteColimits D :=
  fun K _ d ↦ exists_colimitDiagram_of_categoricalEquivalences he (hC K) d

private theorem categoricalEquivalences_op {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {e : C ⟶ D} (he : categoricalEquivalences e) :
    categoricalEquivalences (opFunctor.map e) := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact (categoricalEquivalences_iff_exists_inverse _).2 ⟨opFunctor.map s,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁).op,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂).op⟩

/-- The existence of finite colimits descends along the lift to a larger universe. -/
private theorem admitsFiniteColimits_of_uliftFunctor {C : SSet.{v}}
    (hC : AdmitsFiniteColimits ((SSet.uliftFunctor.{w, v}).obj C)) : AdmitsFiniteColimits C := by
  intro K hK d
  have : ((SSet.uliftFunctor.{w, v}).obj K).Finite := by
    rw [← LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{max v w, 0},
      LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{v, w}]
    exact (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{v, w}
  obtain ⟨c, hc, hcolim⟩ := hC _ ((SSet.uliftFunctor.{w, v}).map d)
  let c' : simplicialRightCone (IndAmbient.lift.{v, w}.obj K) ⟶ IndAmbient.lift.{v, w}.obj C := c
  have h : IndAmbient.liftCone.{v, w} (IndAmbient.descendCone.{v, w} c') = c' :=
    IndAmbient.liftCone_descendCone c'
  refine ⟨IndAmbient.descendCone.{v, w} c', ff.map_injective ?_,
    (IndAmbient.isColimitDiagram_liftCone_iff.{v, w} _).1 (h.symm ▸ hcolim)⟩
  exact (IndAmbient.liftCone_diagram.{v, w} _).symm.trans
    ((congrArg (simplicialRightConeDiagram.app _ ≫ ·) h).trans hc)

/-- If the essential image of a fully faithful functor to an ∞-category with finite limits is stable
under finite limits, then the source has finite limits and the functor is left exact. -/
private theorem admitsFiniteColimits_op_of_isFullyFaithful {B Y : SSet.{v}} [B.Quasicategory]
    [Y.Quasicategory] (hY : AdmitsFiniteColimits Y.op) {g : B ⟶ Y}
    (hg : SimplicialMap.IsFullyFaithful g)
    (h : IsStableUnderFiniteLimits (essentialImageProperty g)) :
    AdmitsFiniteColimits B.op ∧ IsLeftExact g := by
  have hE := categoricalEquivalences_toEssentialImage hg
  have : (essentialImageSubcategory g : SSet.{v}).Quasicategory := inferInstance
  have : B.op.Quasicategory := quasicategory_op
  have : (essentialImageSubcategory g : SSet.{v}).op.Quasicategory := quasicategory_op
  have hI : AdmitsFiniteColimits (essentialImageSubcategory g : SSet.{v}).op :=
    h.admitsFiniteColimits_op hY
  constructor
  · obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hE
    have hs : categoricalEquivalences s :=
      (categoricalEquivalences_iff_exists_inverse s).2 ⟨_, h₂, h₁⟩
    exact admitsFiniteColimits_of_categoricalEquivalences (categoricalEquivalences_op hs) hI
  · rw [← toEssentialImage_ι g]
    exact IsKappaLeftExact.comp
      (isLeftExact_of_isCategoricalEquivalence (.of_categoricalEquivalences _ hE))
      (h.isLeftExact_ι hY)

/-- Let `X` be an ∞-topos, let `Y` be a presentable ∞-category with finite limits, and let
`U : Y ⟶ X` be a fully faithful functor which preserves small colimits and finite limits. Then `Y`
is an accessible left exact localization `R` of the presheaves on a small ∞-category `A` with finite
limits, and the functor `A ⟶ Y` which `R` extends is left exact. -/
theorem IsInfinityTopos.exists_leftExact_presheafLocalization_of_isFullyFaithful
    {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsPresentableQuasicategory.{u, u + 1} Y) (hYl : AdmitsFiniteColimits Y.op) {U : Y ⟶ X}
    (hU : SimplicialMap.IsFullyFaithful U) (hUc : PreservesSmallColimits.{u} U)
    (hUl : IsLeftExact U) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory) (R : PresheafAmbient.presheaves.{u, u + 1} A ⟶ Y)
      (G : Y ⟶ PresheafAmbient.presheaves.{u, u + 1} A) (τ : Cardinal.{u}),
      AdmitsFiniteColimits A.op ∧ IsQuasicategoryLeftAdjoint R G ∧
        SimplicialMap.IsFullyFaithful G ∧ IsLeftExact R ∧
        IsLeftExact (PresheafAmbient.yoneda.{u, u + 1} A ≫ R) ∧ τ.IsRegular ∧
        ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K τ →
          ∀ c : simplicialRightCone K ⟶ Y, IsColimitDiagram c → IsColimitDiagram (c ≫ G) := by
  have := hX.quasicategory_ambient
  obtain ⟨⟨hloc, κ, hκ⟩, hYc⟩ := hY
  have := hκ.1.quasicategory
  obtain ⟨τ, hτ, -, hYτ, -, hfin⟩ := hκ.exists_compact_family_and_finiteLimits
    (I := PEmpty.{u + 2}) PEmpty.elim
  -- A small model `A` of the ∞-category of `τ`-compact objects.
  obtain ⟨I, r, hr, hrep⟩ := small_compactIsoClasses hYτ
  obtain ⟨B, _, _, g, hg, hgS⟩ :=
    hloc.exists_isFullyFaithful_essentialImageProperty (Set.range r)
  have hgx (y : Y _⦋0⦌) : essentialImageProperty g (HomotopyCategory.mk y) ↔
      IsKappaCompactObject.{u + 1, u, u} τ y := by
    rw [hgS]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, ⟨e⟩⟩
      exact (hr i).of_iso e
    · intro h
      obtain ⟨i, ⟨e⟩⟩ := hrep y h
      exact ⟨_, ⟨i, rfl⟩, ⟨e.symm⟩⟩
  have hgfin : IsStableUnderFiniteLimits (essentialImageProperty g) := fun K _ c hc hk ↦
    (hgx _).2 (hfin c hc fun k ↦ (hgx _).1 (hk k))
  obtain ⟨hB, hgl⟩ := admitsFiniteColimits_op_of_isFullyFaithful hYl hg hgfin
  have hgen (y : Y _⦋0⦌) : kappaFilteredColimitObjects.{u} g τ (HomotopyCategory.mk y) := by
    obtain ⟨-, B₀, _, _, g₀, -, hg₀, hgen₀⟩ := hYτ
    obtain ⟨K, _, hK, d, c, hbase, hc, ⟨i⟩⟩ := hgen₀ y
    refine kappaFilteredColimitObjects_of_iso i
      (kappaFilteredColimitObjects_colimitConeApex_of_essentialImage hYc hg hK c hc fun k ↦ ?_)
    rw [hbase]
    exact (hgx _).2 (hg₀ (d.app (op ⦋0⦌) k))
  obtain ⟨A, _, ⟨e⟩⟩ := exists_smallModel_quasicategory.{u, u + 1} B
  let LA := (SSet.uliftFunctor.{u + 1, u}).obj A
  let i : LA ≅ PresheafAmbient.ambientLift.{u, u + 1}.obj LA :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  let j : printedPresheaves A ≅ PresheafAmbient.presheaves.{u, u + 1} A :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  have hij : i.hom ≫ PresheafAmbient.yoneda.{u, u + 1} A = printedYonedaEmbedding A ≫ j.hom := rfl
  have : LA.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  have := quasicategory_lifted.{u, u + 1} A
  have : B.op.Quasicategory := quasicategory_op
  have : LA.op.Quasicategory := quasicategory_op
  have hLA : AdmitsFiniteColimits LA.op := admitsFiniteColimits_of_categoricalEquivalences
      (SimplicialMap.IsCategoricalEquivalence.of_isIso
        (opFunctor.mapIso (i ≪≫ e).symm).hom).categoricalEquivalences hB
  have hA : AdmitsFiniteColimits A.op :=
    admitsFiniteColimits_of_uliftFunctor.{u, u + 1} (C := A.op) hLA
  -- The extension `R` of `A ⟶ Y` to presheaves.
  obtain ⟨R, hR', hRg⟩ := (isFreeCocompletion_yoneda.{u, u + 1} A).exists_extension
    (D := Y) (fun {K} hK d ↦ @hYc K hK d) (g := e.hom ≫ g)
    (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  have hR : PreservesSmallColimits.{u} R := fun {K} hK ↦ hR' hK
  have hff : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, u + 1} A ≫ R) :=
    isFullyFaithful_of_areHomotopic hRg.symm (isFullyFaithful_comp_iso e hg)
  have hcompact (a) : IsKappaCompactObject.{u + 1, u, u} τ
      ((PresheafAmbient.yoneda.{u, u + 1} A ≫ R).app (op ⦋0⦌) a) := by
    obtain ⟨i⟩ := hRg.nonempty_iso_app a
    exact ((hgx _).1 ⟨HomotopyCategory.mk (e.hom.app (op ⦋0⦌) a), ⟨Iso.refl _⟩⟩).of_iso i.symm
  have hgenR (y : Y _⦋0⦌) : kappaFilteredColimitObjects.{u}
      (PresheafAmbient.yoneda.{u, u + 1} A ≫ R) τ (HomotopyCategory.mk y) := by
    obtain ⟨K, _, hK, d, c, hbase, hc, ⟨i⟩⟩ := hgen y
    refine kappaFilteredColimitObjects_of_iso i
      (kappaFilteredColimitObjects_colimitConeApex_of_essentialImage hYc hff hK c hc fun k ↦ ?_)
    rw [hbase]
    obtain ⟨i'⟩ := hRg.nonempty_iso_app (e.inv.app (op ⦋0⦌) (d.app (op ⦋0⦌) k))
    have h : (e.inv ≫ e.hom ≫ g).app (op ⦋0⦌) (d.app (op ⦋0⦌) k) =
        (d ≫ g).app (op ⦋0⦌) k := by rw [e.inv_hom_id_assoc]; rfl
    exact ⟨HomotopyCategory.mk (e.inv.app (op ⦋0⦌) (d.app (op ⦋0⦌) k)),
      ⟨i' ≪≫ eqToIso (congrArg HomotopyCategory.mk h)⟩⟩
  obtain ⟨G, adj, hG, hGτ⟩ := exists_isFullyFaithful_rightAdjoint_of_presheaves hloc @hR hff
    hcompact hgenR
  have hP := PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, u + 1} A
  have hRU : IsLeftExact (j.hom ≫ R ≫ U) := by
    refine hX.isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp hA (fun {K} _ q hq ↦ ?_) ?_
    · have h := hUc _ (hR _ ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso j.hom) q).2 hq))
      exact h
    · have h : AreHomotopic (i.hom ≫ e.hom ≫ g ≫ U)
          (printedYonedaEmbedding A ≫ j.hom ≫ R ≫ U) :=
        (hRg.symm.comp_right U).comp_left i.hom
      exact isLeftExact_of_areHomotopic_of_finiteLimits hLA h (IsKappaLeftExact.comp
        (isLeftExact_of_isCategoricalEquivalence (.of_isIso i.hom))
        (IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso e.hom))
          (IsKappaLeftExact.comp hgl hUl)))
  have hRl : IsLeftExact R := by
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams hP R).2 fun K _ c hc ↦
      isLimitDiagram_of_fullyFaithful hU _ ?_
    have h : IsLeftExact (j.inv ≫ j.hom ≫ R ≫ U) :=
      IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso j.inv)) hRU
    rw [j.inv_hom_id_assoc] at h
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams hP _).1 h K c hc
  have : (PresheafAmbient.ambientLift.{u, u + 1}.obj LA).op.Quasicategory := quasicategory_op
  have hAl : IsLeftExact (PresheafAmbient.yoneda.{u, u + 1} A ≫ R) :=
    isLeftExact_of_areHomotopic_of_finiteLimits (admitsFiniteColimits_of_categoricalEquivalences
        (SimplicialMap.IsCategoricalEquivalence.of_isIso
          (opFunctor.mapIso e.symm).hom).categoricalEquivalences hB) hRg.symm
      (IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso e.hom)) hgl)
  exact ⟨A, inferInstance, R, G, τ, hA, adj, hG, hRl, hAl, hτ, hGτ⟩

/-- **Presentable ∞-categories embedded in an ∞-topos.** Let `X` be an ∞-topos, let `Y` be a
presentable ∞-category with finite limits, and let `U : Y ⟶ X` be a fully faithful functor which
preserves small colimits and finite limits. Then `Y` is an ∞-topos. -/
theorem IsInfinityTopos.of_isFullyFaithful {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsPresentableQuasicategory.{u, u + 1} Y) (hYl : AdmitsFiniteColimits Y.op) {U : Y ⟶ X}
    (hU : SimplicialMap.IsFullyFaithful U) (hUc : PreservesSmallColimits.{u} U)
    (hUl : IsLeftExact U) : IsInfinityTopos.{u, u + 1} Y := by
  have := hY.1.2.choose_spec.1.quasicategory
  obtain ⟨A, _, R, G, τ, -, adj, hG, hRl, -, hτ, hGτ⟩ :=
    hX.exists_leftExact_presheafLocalization_of_isFullyFaithful hY hYl hU hUc hUl
  exact isInfinityTopos_of_presheafEquivalence (F := 𝟙 _)
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 _)).categoricalEquivalences adj hG hRl hτ
    hGτ

/-- **The last step in the proof of [HTT Proposition
6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=653).** Let
`X` be an ∞-topos and let `P` be a class of objects of `X` which is stable under small colimits and
finite limits. If the full subcategory of `X` on `P` is presentable, then it is an ∞-topos. -/
theorem IsInfinityTopos.fullSubcategory_of_isPresentableQuasicategory {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {P : ObjectProperty X.HomotopyCategory}
    (hP : IsStableUnderSmallColimits.{u} P) (hP' : IsStableUnderFiniteLimits P)
    (hY : IsPresentableQuasicategory.{u, u + 1} (fullSubcategory X P : SSet.{u + 1})) :
    IsInfinityTopos.{u, u + 1} (fullSubcategory X P : SSet.{u + 1}) :=
  have := hX.quasicategory_ambient
  hX.of_isFullyFaithful hY (hP'.admitsFiniteColimits_op hX.admitsFiniteColimits_op)
    (isFullyFaithful_fullSubcategory_ι P)
    (IsStableUnderSmallColimits.preservesSmallColimits_ι hP hX.admitsSmallColimits)
    (hP'.isLeftExact_ι hX.admitsFiniteColimits_op)

end

end HigherToposTheory
