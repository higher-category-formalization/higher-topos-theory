module

public import HigherToposTheory.Chapter4.StrongRetractionRightKan
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertex
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.CofinalUndercategories
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import Mathlib.Tactic.TFAE

/-!
# Effective idempotents

[HTT Corollary 4.4.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=325)
(April 2017, printed pp. 307–308) characterizes strict extensions of an
idempotent diagram by colimits and limits of that same diagram. The two
comma projections at the retract vertex identify its indexing diagrams
with the original idempotent. For the converse, the colimit supplies the
outside-vertex cone in Lemma 4.3.2.13. The limit supplies a colimit after
reversing the diagram and its indexing simplicial set.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (Idem quasicategory_op simplicialJoinOpIso simplicialJoinOpIso_naturality)

universe u

namespace HigherToposTheory

open PointwiseKanExtension WalkingRetract

private abbrev idemProperty : ObjectProperty IdemPlus.{u}.HomotopyCategory :=
  fun o ↦ o = SSet.HomotopyCategory.mk (nerveVertex X)

private abbrev idemFull := fullSubcategory IdemPlus.{u} idemProperty.{u}

private def idemFullIso : (Idem : SSet.{u}) ≅ (idemFull.{u} : SSet.{u}) :=
  asIso (SSet.Subcomplex.toRange idemToIdemPlus) ≪≫
    SSet.Subcomplex.eqToIso range_idemToIdemPlus_eq_fullSubcategory

@[reassoc]
private theorem idemFullIso_hom_inclusion : idemFullIso.{u}.hom ≫ idemFull.{u}.ι = idemToIdemPlus := by
  rw [idemFullIso, Iso.trans_hom, Category.assoc, SSet.Subcomplex.eqToIso_hom,
    SSet.Subcomplex.homOfLE_ι]
  exact SSet.Subcomplex.toRange_ι _

private theorem absoluteColimit_iff {K C : SSet.{u}} (c : simplicialJoin K Δ[0] ⟶ C) :
    PointwiseKanExtension.IsRelativeColimitDiagram (terminal.from C) c ↔ IsColimitDiagram c := by
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
    isRelativeColimitDiagram_terminal_iff]

private theorem includedCommaColimit {C : SSet.{u}} [C.Quasicategory]
    (F : (idemFull.{u} : SSet.{u}) ⟶ C) (x : (idemFull.{u} : SSet.{u}) _⦋0⦌) :
    ∃ c, IsRelativeCommaColimit idemProperty.{u} F (terminal.from C) (terminal.from IdemPlus.{u})
      (x := x.val) c := by
  have hx : includedVertexMap idemProperty.{u} x = SSet.yonedaEquiv.symm x.val := by
    rw [includedVertexMap_eq_const, SSet.yonedaEquiv_symm_zero]
    rfl
  suffices h : ∃ c : simplicialJoin (relativeLink idemFull.{u}.ι (includedVertexMap idemProperty.{u} x))
        Δ[0] ⟶ C, (simplicialJoinInl _ _ ≫ c =
          linkProjection idemFull.{u}.ι (includedVertexMap idemProperty.{u} x) ≫ F) ∧
          IsColimitDiagram c by
    rw [hx] at h
    obtain ⟨c, hc, hlim⟩ := h
    exact ⟨c, hc, terminalIsTerminal.hom_ext _ _, (absoluteColimit_iff _).2 hlim⟩
  let a := fullSubcategoryLinkEvaluation idemProperty.{u} (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _)
  refine ⟨a ≫ F, ?_, ?_⟩
  · rw [← Category.assoc, fullSubcategoryLinkEvaluation_inl]
  · have hk := isRightAnodyne_includedVertexCommaIdentityInclusion idemProperty.{u} x
    apply (isColimitDiagram_restrict_iff (isCofinal_of_isRightAnodyne hk) _).2
    rw [← Category.assoc, includedVertexCommaIdentityInclusion_evaluationLift, SSet.const_comp]
    let : (⊤_ SSet.{u}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
    exact (absoluteColimit_iff _).1 (isRelativeColimitDiagram_constantPoint (terminal.from C) _)

private theorem extends_idempotent_of_colimit {C : SSet.{u}} [C.Quasicategory]
    {F : (Idem : SSet.{u}) ⟶ C} (c : simplicialJoin (Idem : SSet.{u}) Δ[0] ⟶ C)
    (hc : simplicialJoinInl _ _ ≫ c = F) (hcolim : IsColimitDiagram c) :
    ∃ G : IdemPlus.{u} ⟶ C, idemToIdemPlus ≫ G = F := by
  let F₀ := idemFullIso.{u}.inv ≫ F
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp : categoricalFibrations (terminal.from C) :=
    (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance
  have hcolimits : HasRelativeCommaColimits idemProperty.{u} F₀ (terminal.from C)
      (terminal.from IdemPlus.{u}) := by
    intro x
    obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective x
    change ∃ c', IsRelativeCommaColimit idemProperty.{u} F₀ (terminal.from C)
      (terminal.from IdemPlus.{u}) (x := nerveVertex v) c'
    cases v
    · exact includedCommaColimit F₀ ⟨nerveVertex X, (mem_fullSubcategory_obj_zero _ _).2 rfl⟩
    · let σ : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u} := nervePoint Y
      have := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal isTerminalY.{u}
      let p := linkProjection idemFull.{u}.ι σ
      have : IsIso p := inferInstanceAs (IsIso (pullback.snd (simplicialOvercategoryProjection σ) _))
      let e := p ≫ idemFullIso.{u}.inv
      let c' := simplicialJoinBifunctor.map (e ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c
      refine ⟨c', ?_, terminalIsTerminal.hom_ext _ _, (absoluteColimit_iff _).2 ?_⟩
      · change simplicialJoinInl (relativeLink idemFull.{u}.ι σ) Δ[0] ≫ c' = p ≫ F₀
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hc]
        exact Category.assoc _ _ _
      · exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e) c).1 hcolim
  obtain ⟨G, hG⟩ := (exists_pointwiseRelativeLeftKanExtension_iff idemProperty.{u}
    F₀ _ _ hp (terminalIsTerminal.hom_ext _ _)).2 hcolimits
  exact ⟨G, by rw [← idemFullIso_hom_inclusion, Category.assoc, hG.prefix_eq, Iso.hom_inv_id_assoc]⟩

/-- The strict extension condition and the colimit condition of HTT 4.4.5.14. -/
theorem idempotent_extends_iff_hasColimit {C : SSet.{u}} [C.Quasicategory]
    (F : (Idem : SSet.{u}) ⟶ C) :
    (∃ G : IdemPlus.{u} ⟶ C, idemToIdemPlus ≫ G = F) ↔
      ∃ c : simplicialJoin (Idem : SSet.{u}) Δ[0] ⟶ C,
        simplicialJoinInl _ _ ≫ c = F ∧ IsColimitDiagram c := by
  refine ⟨?_, fun ⟨c, hc, hcolim⟩ ↦ extends_idempotent_of_colimit c hc hcolim⟩
  rintro ⟨G, hG⟩
  refine ⟨strongRetractionCone ≫ G, by rw [strongRetractionCone_inl_assoc, hG], ?_⟩
  have h := (isColimitDiagram_restrict_iff (isCofinal_of_isIso strongRetractionSliceYIso.{u}.hom)
    _).1 (isColimitDiagram_strongRetractionSliceYCone G)
  rwa [← Category.assoc, strongRetractionSliceYCone_restrict] at h

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeLimitConeDiagram_reindex {K L C : SSet.{u}} (f : K ⟶ L)
    (c : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ C) :
    oppositeLimitConeDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) ≫ c) =
      simplicialJoinBifunctor.map (SSet.opFunctor.map f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram c := by
  let D := (Δ[0] : SSet.{u})
  let t := (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv
  let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor
  let O := SSet.opFunctor.{u}
  have h : (simplicialJoinOpIso D K).inv ≫ O.map (J.map (𝟙 D ×ₘ f)) =
      J.map (O.map f ×ₘ 𝟙 D.op) ≫ (simplicialJoinOpIso D L).inv := by
    apply (cancel_mono (simplicialJoinOpIso D L).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      simplicialJoinOpIso_naturality, Iso.inv_hom_id_assoc, O.map_id]
  change J.map (𝟙 K.op ×ₘ t) ≫ (simplicialJoinOpIso D K).inv ≫
      O.map (J.map (𝟙 D ×ₘ f) ≫ c) =
    J.map (O.map f ×ₘ 𝟙 D) ≫ J.map (𝟙 L.op ×ₘ t) ≫
      (simplicialJoinOpIso D L).inv ≫ O.map c
  rw [O.map_comp, reassoc_of% h, ← Category.assoc (J.map (𝟙 K.op ×ₘ t)),
    ← Category.assoc (J.map (O.map f ×ₘ 𝟙 D)), ← J.map_comp, ← J.map_comp]
  rw [prod_comp, prod_comp, Category.id_comp, Category.id_comp,
    show t ≫ 𝟙 D.op = t from Category.comp_id t,
    show O.map f ≫ 𝟙 L.op = O.map f from Category.comp_id (O.map f)]

set_option backward.isDefEq.respectTransparency false in
/-- The strict extension condition and the limit condition of HTT 4.4.5.14. -/
theorem idempotent_extends_iff_hasLimit {C : SSet.{u}} [C.Quasicategory]
    (F : (Idem : SSet.{u}) ⟶ C) :
    (∃ G : IdemPlus.{u} ⟶ C, idemToIdemPlus ≫ G = F) ↔
      ∃ c : simplicialJoin (Δ[0] : SSet.{u}) (Idem : SSet.{u}) ⟶ C,
        simplicialJoinInr _ _ ≫ c = F ∧ IsLimitDiagram c := by
  let : C.op.Quasicategory := quasicategory_op
  constructor
  · rintro ⟨G, hG⟩
    let σ : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u} := nervePoint Y
    have : IsIso (simplicialUndercategoryProjection σ) :=
      isIso_simplicialUndercategoryProjection_nerve_of_isInitial isInitialY.{u}
    let p : strongRetractionUnderSlice.{u} Y ⟶ (Idem : SSet.{u}) :=
      pullback.fst idemToIdemPlus (simplicialUndercategoryProjection σ)
    have : IsIso p := inferInstanceAs (IsIso (pullback.fst idemToIdemPlus (simplicialUndercategoryProjection σ)))
    let c := strongRetractionUnderSliceCone Y ≫ G
    refine ⟨simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ inv p) ≫ c, ?_, ?_⟩
    · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      change inv p ≫ simplicialJoinInr Δ[0] (strongRetractionUnderSlice.{u} Y) ≫
        strongRetractionUnderSliceCone Y ≫ G = F
      rw [strongRetractionUnderSliceCone_inr_assoc]
      change inv p ≫ p ≫ idemToIdemPlus ≫ G = F
      rw [IsIso.inv_hom_id_assoc, hG]
    · apply (isLimitDiagram_iff_isColimitDiagram_opposite (K := Idem) _).2
      rw [oppositeLimitConeDiagram_reindex]
      exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso (SSet.opFunctor.map (inv p))) _).1
        ((isLimitDiagram_iff_isColimitDiagram_opposite c).1 (strongRetraction_isRightKanExtension G Y))
  · rintro ⟨c, hc, hlim⟩
    let e := idemOppositeIso.{u}
    let c' := simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ oppositeLimitConeDiagram c
    have hc' : simplicialJoinInl (Idem : SSet.{u}) Δ[0] ≫ c' = e.inv ≫ SSet.opFunctor.map F := by
      dsimp only [c']
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      change e.inv ≫ (simplicialRightConeDiagram.app (Idem : SSet.{u}).op ≫
        ((simplicialLeftConeOpIso (Idem : SSet.{u})).inv ≫ SSet.opFunctor.map c)) = _
      rw [simplicialLeftConeOpIso_inv_diagram_assoc, ← SSet.opFunctor.map_comp]
      exact congrArg (fun f ↦ e.inv ≫ SSet.opFunctor.map f) hc
    have hcolim := (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1
      ((isLimitDiagram_iff_isColimitDiagram_opposite c).1 hlim)
    obtain ⟨H, hH⟩ := extends_idempotent_of_colimit c' hc' hcolim
    obtain ⟨G, hG⟩ := SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.surjective
      (idemPlusOppositeIso.{u}.hom ≫ H)
    refine ⟨G, SSet.opEquivalence.functor.map_injective ?_⟩
    change SSet.opFunctor.map (idemToIdemPlus ≫ G) = SSet.opFunctor.map F
    change SSet.opFunctor.map G = idemPlusOppositeIso.{u}.hom ≫ H at hG
    rw [SSet.opFunctor.map_comp, hG, ← Category.assoc, idemOppositeIso_inclusion, Category.assoc,
      hH, Iso.hom_inv_id_assoc]

/-- **HTT Corollary 4.4.5.14.** A fixed idempotent diagram extends strictly to
the walking retract if and only if it has a colimit, if and only if it has a limit. -/
theorem effectiveIdempotent_tfae {C : SSet.{u}} [C.Quasicategory]
    (F : (Idem : SSet.{u}) ⟶ C) :
    List.TFAE [
      ∃ G : IdemPlus.{u} ⟶ C, idemToIdemPlus ≫ G = F,
      ∃ c : simplicialJoin (Idem : SSet.{u}) Δ[0] ⟶ C,
        simplicialJoinInl _ _ ≫ c = F ∧ IsColimitDiagram c,
      ∃ c : simplicialJoin (Δ[0] : SSet.{u}) (Idem : SSet.{u}) ⟶ C,
        simplicialJoinInr _ _ ≫ c = F ∧ IsLimitDiagram c] := by
  tfae_have 1 ↔ 2 := idempotent_extends_iff_hasColimit F
  tfae_have 1 ↔ 3 := idempotent_extends_iff_hasLimit F
  tfae_finish

end HigherToposTheory
