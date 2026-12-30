module

public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.ArrowPullbacks
public import HigherToposTheory.Chapter4.FiniteColimits
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter6.GroupoidObjects
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter4.CofinalUndercategories
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Existence of Čech nerves

By the definition following
[HTT Proposition 6.1.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=559)
(April 9, 2017, PDF pp. 559–561, printed pp. 541–543), a *Čech nerve* is an augmented simplicial
object that is a right Kan extension of its restriction to `N(Δ_+^{≤ 0})ᵒᵖ` (`IsCechNerve`).
From §6.2.3 on, proofs choose a Čech nerve of a morphism `f : U → X` of an ∞-topos. No numbered
item states that one exists; this follows from Proposition 4.3.2.15 once the relevant limits
exist. This file shows that pullbacks suffice.

- `admitsPushouts_op_of_cospanLimits`, `admitsPushouts_op_of_hasPullbacks`: if `C` has
  pullbacks, then `Cᵒᵖ` has pushouts.
- `exists_isCechNerveOf_of_admitsPushouts_op`, `exists_isCechNerveOf_of_cospanLimits`,
  `exists_isCechNerveOf_of_hasPullbacks`: in an ∞-category with pullbacks every edge `f` has a
  Čech nerve `V`, that is `IsCechNerveOf V f`.
- `isEffectiveEpimorphism_iff_forall_of_hasPullbacks`: `isEffectiveEpimorphism_iff_forall`
  without its hypothesis that `f` has a Čech nerve.

The construction takes place in `Cᵒᵖ`, where a Čech nerve becomes a left Kan extension along
`N(Δ_+^{≤ 0}) ⊆ N(Δ_+)`. As in the proof of Proposition 6.1.2.11, the comma simplicial set over
`[n]` is the nerve of a wide span with `n + 1` legs, and the Kan condition at `[n]` asks the
corresponding cocone to be a colimit. Such colimits exist by induction on `n`: the nerve of a
wide span is a strict pushout of two smaller ones along a single leg, so Proposition 4.4.2.2
applies, and the base cases are a single edge and a span. The existence half of Lemma 4.3.2.13
then extends the diagram given by `f`, prescribing these colimits at the vertices outside
`N(Δ_+^{≤ 0})`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Transporting colimit diagrams -/

/-- Colimits of diagrams indexed by `K'` give colimits of diagrams indexed by an isomorphic
`K`. -/
private theorem exists_isColimitDiagram_of_iso {K K' D : SSet.{u}} [D.Quasicategory]
    (e : K ≅ K')
    (h : ∀ d : K' ⟶ D, ∃ c : simplicialJoin K' (Δ[0] : SSet.{u}) ⟶ D,
      simplicialJoinInl K' Δ[0] ≫ c = d ∧ IsColimitDiagram c)
    (d : K ⟶ D) :
    ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D,
      simplicialJoinInl K Δ[0] ≫ c = d ∧ IsColimitDiagram c := by
  obtain ⟨c', hc', hlim⟩ := h (e.inv ≫ d)
  refine ⟨simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c', ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c').1 hlim⟩
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hc', e.hom_inv_id_assoc]

/-- If every diagram `K ⟶ C` has a limit, then every diagram `Kᵒᵖ ⟶ Cᵒᵖ` has a colimit. -/
private theorem exists_isColimitDiagram_op {K C : SSet.{u}}
    (h : ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c) (d : K.op ⟶ C.op) :
    ∃ c : simplicialJoin K.op (Δ[0] : SSet.{u}) ⟶ C.op,
      simplicialJoinInl K.op Δ[0] ≫ c = d ∧ IsColimitDiagram c := by
  obtain ⟨p, rfl⟩ := SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.surjective d
  obtain ⟨c, hc⟩ := h p
  let q := (simplicialOvercategoryVertexEquiv p c).val
  have hq : simplicialJoinInr Δ[0] K ≫ q = p := (simplicialOvercategoryVertexEquiv p c).property
  refine ⟨oppositeLimitConeDiagram q, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite q).1
    ((isInfinityLimit_iff_isLimitDiagram p c).1 hc)⟩
  change simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv ≫
    SSet.opFunctor.map q = _
  rw [simplicialLeftConeOpIso_inv_diagram_assoc]
  exact (SSet.opFunctor.map_comp (simplicialLeftConeDiagram.app K) q).symm.trans
    (congrArg SSet.opFunctor.map hq)

/-- If an ∞-category `C` admits pullbacks (every cospan `Λ²₂ ⟶ C` has a limit), then its
opposite admits pushouts. -/
theorem admitsPushouts_op_of_cospanLimits {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) :
    AdmitsPushouts C.op := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  intro s
  let e : (Λ[2, 0] : SSet.{u}) ≅ (Λ[2, 2] : SSet.{u}).op :=
    (Arrow.leftFunc.mapIso (LeanFormalizations.Quasicategories.opHornIso.{u} 2 2)).symm
  exact exists_isColimitDiagram_of_iso e (exists_isColimitDiagram_op hC) s

/-- If an ∞-category `C` admits pullbacks, in the form of HTT Lemma 6.1.1.1 used throughout
Chapter 6, then its opposite admits pushouts. -/
theorem admitsPushouts_op_of_hasPullbacks {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) : AdmitsPushouts C.op :=
  admitsPushouts_op_of_cospanLimits (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hC)

/-! ### Colimits of finite wide spans -/

/-- Every diagram of shape `K` in `D` has a colimit. -/
private def ColimitsExist (K D : SSet.{u}) : Prop :=
  ∀ d : K ⟶ D, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D,
    simplicialJoinInl K Δ[0] ≫ c = d ∧ IsColimitDiagram c

/-- The walking arrow as the wide span with one leg. -/
private def wideSpanOneOrderIso : WideSpan (ULift.{u} (Fin 1)) ≃o ArrowIdx.{u} where
  toFun w := match w.val with
    | none => .src
    | some _ => .tgt
  invFun a := match a with
    | .src => ⟨none⟩
    | .tgt => ⟨some ⟨0⟩⟩
  left_inv w := by
    rcases w with ⟨_ | ⟨⟨j⟩⟩⟩
    · rfl
    · have hj := Fin.eq_zero j
      subst hj
      rfl
  right_inv a := by cases a <;> rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨_ | ⟨⟨i⟩⟩⟩ <;> rcases b with ⟨_ | ⟨⟨j⟩⟩⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ le_refl _⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (show (0 : Fin 2) ≤ 1 by decide)⟩
    · refine ⟨fun h ↦ absurd h arrowIdx_not_tgt_le_src, fun h ↦ ?_⟩
      rcases h with h | h <;> cases h
    · have hi := Fin.eq_zero i
      have hj := Fin.eq_zero j
      subst hi hj
      exact ⟨fun _ ↦ le_refl _, fun _ ↦ le_refl _⟩

/-- In an ∞-category with pushouts, every wide span with a nonempty finite set of legs has a
colimit. For three or more legs, the wide span is glued from a smaller wide span and a span along
a single leg, and HTT Proposition 4.4.2.2 applies. -/
private theorem colimitsExist_wideSpan {D : SSet.{u}} [D.Quasicategory] (hD : AdmitsPushouts D)
    (n : ℕ) : ColimitsExist (nerve (WideSpan (ULift.{u} (Fin (n + 1))))) D := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n, ih with
  | 0, _ =>
    exact exists_isColimitDiagram_of_iso
      (NecklaceCubes.nerveIsoOfOrderIso wideSpanOneOrderIso ≪≫ nerveArrowIso)
      (exists_isColimitDiagram_stdSimplex 1)
  | 1, _ =>
    exact exists_isColimitDiagram_of_iso
      (nerveFunctor.mapIso (faceCospanOpIsoWideSpanOne.symm ≪≫ faceCospanOpIsoSpanIdx) ≪≫
        nerveSpanIsoHorn20) hD
  | m + 2, ih =>
    have hsub (E : Finset (Fin (m + 3))) (hE : E.Nonempty) (hcard : E.card - 1 < m + 2) :
        ColimitsExist (nerve (WideSpan (ULift.{u} E))) D :=
      exists_isColimitDiagram_of_iso (nerveFunctor.mapIso (wideSpanFinIso E hE).symm)
        (ih _ hcard)
    classical
    let S : Finset (Fin (m + 3)) := Finset.univ.erase (Fin.last (m + 2))
    let T : Finset (Fin (m + 3)) := {0, Fin.last (m + 2)}
    have h0 : (0 : Fin (m + 3)) ≠ Fin.last (m + 2) := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hUnion : S ∪ T = Finset.univ := by
      ext i
      simp only [S, T, Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton, iff_true]
      by_cases hi : i = Fin.last (m + 2)
      · exact Or.inr (Or.inr hi)
      · exact Or.inl hi
    have hInter : S ∩ T = {0} := by
      ext i
      simp only [S, T, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, rfl | rfl⟩
        · rfl
        · exact absurd rfl hi
      · rintro rfl
        exact ⟨h0, Or.inl rfl⟩
    have hT : (0 : Fin (m + 3)) ∈ T := Finset.mem_insert_self _ _
    have hPush := isPushout_wideSpanNerve.{u} S T 0 hUnion hInter
    have : Mono (nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hT))) :=
      mono_nerveMap_wideSpanMap
        (fun _ _ h ↦ ULift.ext (Subtype.ext (congrArg (fun z ↦ z.down.val) h)))
    have hScard : S.card = m + 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rfl
    have hTcard : T.card = 2 := Finset.card_pair h0
    intro p
    exact exists_isColimitDiagram_of_isPushout hPush p
      (hsub {0} (Finset.singleton_nonempty _) (by simp) _)
      (hsub S ⟨0, by simp [S, h0]⟩ (by omega) _)
      (hsub T ⟨0, hT⟩ (by omega) _) hD

/-! ### Extending along `N(Δ_+^{≤ 0}) ⊆ N(Δ_+)` -/

/-- A diagram on `N(Δ_+^{≤ 0})` with values in an ∞-category `D` with finite wide pushouts
extends to `N(Δ_+)` so that each wide-span cocone of degree `n ≥ 1` is a colimit diagram.
This is the existence half of HTT Lemma 4.3.2.13 at the vertices `[n]`, `n ≥ 1`, whose comma
simplicial sets are wide spans. -/
private theorem exists_extension_wideSpanCocone {D : SSet.{u}} [D.Quasicategory]
    (hW : ∀ n : ℕ, ColimitsExist (nerve (WideSpan (ULift.{u} (Fin (n + 1))))) D)
    (G₀ : (fullSubcategory (nerve AugCovCat.{u}) (covTruncatedProperty.{u} 0) : SSet.{u}) ⟶ D) :
    ∃ H : nerve AugCovCat.{u} ⟶ D,
      (fullSubcategory (nerve AugCovCat.{u}) (covTruncatedProperty.{u} 0)).ι ≫ H = G₀ ∧
      ∀ n : ℕ, 1 ≤ n → IsColimitDiagram (wideSpanCoconeIndex n ≫ H) := by
  let P₂ := covTruncatedProperty.{u} 0
  let p := terminal.from D
  let G := terminal.from (nerve AugCovCat.{u})
  have hp : SSet.categoricalFibrations p :=
    (SSet.quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have hG : G₀ ≫ p = (fullSubcategory (nerve AugCovCat.{u}) P₂).ι ≫ G := terminal.hom_ext _ _
  have hRel {K : SSet.{u}} (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D) :
      PointwiseKanExtension.IsRelativeColimitDiagram p c ↔ IsColimitDiagram c := by
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal terminalIsTerminal]
  have hOut (y : PointwiseKanExtension.OutsideVertex P₂) :
      ∃ c, PointwiseKanExtension.IsRelativeCommaColimit P₂ G₀ p G (x := y.val) c := by
    obtain ⟨y, hy⟩ := y
    rcases covVertex_cases y with rfl | ⟨n, rfl⟩
    · exact absurd (show (-1 : ℤ) ≤ 0 by omega) hy
    · let : IsIso (wideSpanToCommaLink.{u} n) := isIso_wideSpanToCommaLink n
      obtain ⟨c, hc, hlim⟩ := exists_isColimitDiagram_of_iso
        (asIso (wideSpanToCommaLink.{u} n)).symm (hW n)
        (PointwiseKanExtension.linkProjection (fullSubcategory (nerve AugCovCat.{u}) P₂).ι
          (SSet.yonedaEquiv.symm (covSimplexVertex n)) ≫ G₀)
      exact ⟨c, hc, terminal.hom_ext _ _, (hRel c).2 hlim⟩
  choose q hq using hOut
  obtain ⟨H, hH₀, -, hH⟩ :=
    PointwiseKanExtension.exists_strictExtension_of_outsideRelativeCommaColimits P₂ G₀ p G hp hG
      q hq
  refine ⟨H, hH₀, fun n hn ↦ ?_⟩
  have hy : ¬ P₂ (PointwiseKanExtension.vertexAt (covSimplexVertex.{u} n) 0) := by
    change ¬ ((n : ℤ) ≤ 0)
    omega
  let : IsIso (wideSpanToCommaLink.{u} n) := isIso_wideSpanToCommaLink n
  rw [← wideSpanToCommaLink_evaluation, Category.assoc]
  refine (isColimitDiagram_restrict_iff (isCofinal_of_isIso (wideSpanToCommaLink.{u} n)) _).1 ?_
  have h := hH ⟨covSimplexVertex n, hy⟩
  change PointwiseKanExtension.inducedCommaCone P₂ H (covSimplexVertex n) = _ at h
  change IsColimitDiagram (PointwiseKanExtension.inducedCommaCone P₂ H (covSimplexVertex n))
  rw [h]
  exact (hRel _).1 (hq ⟨covSimplexVertex n, hy⟩).isColimit

/-! ### Čech nerves from wide pushouts in the opposite -/

private instance isIso_truncatedAugmentationEdgeMap : IsIso truncatedAugmentationEdgeMap.{u} := by
  have : Mono truncatedAugmentationEdgeMap.{u} :=
    mono_of_mono_fac (Subcomplex.lift_ι augmentationEdgeMap range_augmentationEdgeMap_le)
  exact isIso_of_mono_of_epi _

/-- If the opposite of an ∞-category `C` admits pushouts, then every edge of `C` has a Čech
nerve. -/
theorem exists_isCechNerveOf_of_admitsPushouts_op {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsPushouts C.op) {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V f := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let P := truncatedAugmentedSimplexProperty.{u} 0
  let e : (Δ[1] : SSet.{u}) ≅ (fullSubcategory augmentedSimplicialObjectIndex.{u} P : SSet.{u}) :=
    @asIso _ _ _ _ truncatedAugmentationEdgeMap.{u} isIso_truncatedAugmentationEdgeMap
  have he : e.hom ≫ (fullSubcategory augmentedSimplicialObjectIndex.{u} P).ι =
      augmentationEdgeMap :=
    Subcomplex.lift_ι augmentationEdgeMap range_augmentationEdgeMap_le
  let F₀ : (fullSubcategory augmentedSimplicialObjectIndex.{u} P : SSet.{u}) ⟶ C :=
    e.inv ≫ SSet.yonedaEquiv.symm f.edge
  obtain ⟨H, hH₀, hH⟩ := exists_extension_wideSpanCocone (colimitsExist_wideSpan hC)
    (truncatedOpIso.inv ≫ PointwiseKanExtension.oppositeFullSubcategoryDiagram P F₀)
  obtain ⟨V, hV⟩ :=
    SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.surjective (augOpIso.hom ≫ H)
  have hV' : SSet.opFunctor.map V = augOpIso.hom ≫ H := hV
  have hAug : augmentedOpDiag V = H := by
    rw [augmentedOpDiag, hV', Iso.inv_hom_id_assoc]
  have hPre : (fullSubcategory augmentedSimplicialObjectIndex.{u} P).ι ≫ V = F₀ := by
    refine (PointwiseKanExtension.oppositeFullSubcategoryDiagram_prefix_iff P F₀ V).1 ?_
    rw [hV', ← Category.assoc, ← truncatedOpIso_hom_ι, Category.assoc, hH₀,
      Iso.hom_inv_id_assoc]
  refine ⟨V, (isCechNerve_iff_forall_wideSpanCocone V).2 fun n hn ↦ ?_, ?_⟩
  · rw [wideSpanCocone, hAug]
    exact hH n hn
  · have h : augmentationEdgeMap ≫ V = SSet.yonedaEquiv.symm f.edge := by
      have h2 : e.hom ≫ (fullSubcategory augmentedSimplicialObjectIndex.{u} P).ι ≫ V =
          SSet.yonedaEquiv.symm f.edge := by
        exact (congrArg (e.hom ≫ ·) hPre).trans (e.hom_inv_id_assoc _)
      rw [← he, Category.assoc]
      exact h2
    rw [augmentationEdgeMap_comp] at h
    exact SSet.yonedaEquiv.symm.injective h

/-! ### Čech nerves in ∞-categories with pullbacks -/

/-- **Existence of Čech nerves.** If every cospan in an ∞-category `C` has a limit, then every
edge of `C` has a Čech nerve. -/
theorem exists_isCechNerveOf_of_cospanLimits {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) {c d : C _⦋0⦌}
    (f : SSet.Edge c d) : ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V f :=
  exists_isCechNerveOf_of_admitsPushouts_op (admitsPushouts_op_of_cospanLimits hC) f

/-- **Existence of Čech nerves.** In an ∞-category `C` with pullbacks, stated as in HTT Lemma
6.1.1.1 by asking the target projection `Fun(Δ¹, C) → C` to be a Cartesian fibration, every edge
has a Čech nerve. -/
theorem exists_isCechNerveOf_of_hasPullbacks {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V f :=
  exists_isCechNerveOf_of_admitsPushouts_op (admitsPushouts_op_of_hasPullbacks hC) f

/-- In an ∞-category with pullbacks, an edge is an effective epimorphism exactly when every one
of its Čech nerves is a simplicial resolution. This is `isEffectiveEpimorphism_iff_forall`
without its hypothesis that a Čech nerve exists. -/
theorem isEffectiveEpimorphism_iff_forall_of_hasPullbacks {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {c d : C _⦋0⦌} {f : SSet.Edge c d} :
    IsEffectiveEpimorphism f ↔
      ∀ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V f → IsSimplicialResolution V :=
  isEffectiveEpimorphism_iff_forall (exists_isCechNerveOf_of_hasPullbacks hC f)

end

end HigherToposTheory
