module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.CompactLocalClassifiers
import HigherToposTheory.Chapter6.LocalMorphismClasses
import HigherToposTheory.Chapter6.SpacesUniversalColimits
import HigherToposTheory.Chapter7.OpenSubsetSlices

/-!
# Examples for HTT Proposition 6.1.6.7 (relatively compact local classes)

Positive and negative moving witnesses in `spaces.{0}` for
`HigherToposTheory.Chapter6.CompactLocalClassifiers`:

* **Positive moving witness**: in `spaces.{0}` (presentable with universal small colimits),
  applying `exists_classifyingObject_relativelyKappaCompactLocalClass_above` above `ℵ₀` to the
  local classes `Set.univ` and `equivalenceArrows spaces.{0}` produces an uncountable regular
  cardinal `τ ≥ ℵ₀` where `spaces.{0}^τ` is pullback-closed, both `S_τ` classes are
  pullback-stable and coproduct-stable, their restricted slices over concrete targets
  `spaces.ofKan (discreteKan Unit)` and `spaces.ofKan (discreteKan Bool)` are essentially small,
  and the conditional locality and classifying-object implications from HTT Lemma 6.1.6.6 and
  HTT Proposition 6.1.6.3 instantiate. Moreover, `(Set.univ)_τ` strictly contains
  `(equivalenceArrows spaces.{0})_τ`: both contain `id_* : * → *`, while `! : ∅ → *` lies in
  `(Set.univ)_τ` (via `isRelativelyKappaCompact_of_compactEndpoints_of_pullbackClosed`) and is not
  an equivalence.
* **Negative control (dropping locality of `S`)**: for the pullback-stable non-local class `T` of
  arrows in `spaces.{0}` that are either equivalences or have initial source, at every regular
  pullback-closed rank `τ ≥ ℵ₀`, the restricted class `T_τ` is pullback-stable, contains both
  `id_* : * → *` and `! : ∅ → *`, and has essentially small restricted slices, yet fails even the
  unconditional small-coproduct stability conclusion (`IsStableUnderSmallCoproducts T_τ`) on the
  binary coproduct of `id_*` and `!`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory
open HigherToposTheory.LocalMorphismClasses
  (equivalenceArrows isPullbackStableArrowClass_equivalenceArrows
    isLocalMorphismClass_univ_spaces
    isColimitDiagram_arrow_iff isCartesianTransformation_of_discreteNerve
    coneRadialEdge δ_zero_coneRadialEdge δ_one_coneRadialEdge)
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.CompactLocalClassifiers

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem finite_discreteKan (A : Type 0) [Finite A] :
    SSet.Finite (discreteKan A).obj := by
  have : (discreteKan A).obj.HasDimensionLT 1 := ⟨fun n hn ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine Set.eq_univ_of_forall fun a ↦ ?_
    exact (discreteKan A).obj.σ_mem_degenerate (0 : Fin (n + 1)) a⟩
  refine finite_of_hasDimensionLT _ 1 fun n _ ↦ ?_
  have : Finite ((discreteKan A).obj _⦋n⦌) := inferInstanceAs (Finite A)
  exact Subtype.finite

private theorem isKappaCompactObject_discreteKan {A : Type 0} [Finite A]
    {τ : Cardinal.{0}} (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 ≤ τ) :
    IsKappaCompactObject.{1, 0, 0} τ (spaces.ofKan (discreteKan A)) := by
  have hFin := finite_discreteKan A
  have hComp : IsCompactObject.{1, 0} (spaces.ofKan (discreteKan A)) :=
    (isCompactObject_spaces_iff (discreteKan A)).2 ⟨_, hFin, ⟨Retract.refl _⟩⟩
  exact ⟨hComp.1.of_le hτ hτ₀,
    fun hK c hc ↦ hComp.2 (hK.of_le Cardinal.isRegular_aleph0 hτ₀) c hc⟩

private theorem isInitial_emptySpace :
    LeanFormalizations.Quasicategories.IsInitial spaces.{0}
      (spaces.ofKan (discreteKan PEmpty.{1})) := by
  rw [isInitial_spaces_iff_isEmpty, spaces.vertexEquiv_ofKan]
  exact ⟨fun x ↦ x.elim⟩

private theorem onePoint_not_initial :
    ¬ LeanFormalizations.Quasicategories.IsInitial spaces.{0}
        (spaces.ofKan (discreteKan Unit)) := by
  intro h
  have hEmpty := (isInitial_spaces_iff_isEmpty (spaces.ofKan (discreteKan Unit))).1 h
  rw [spaces.vertexEquiv_ofKan] at hEmpty
  exact hEmpty.false ()

private theorem const_mem_equivalenceArrows (x : spaces.{0} _⦋0⦌) :
    (SSet.const x : (Δ[1] : SSet.{1}) ⟶ spaces.{0}) ∈ equivalenceArrows spaces.{0} := by
  have hId : IsIso (HomotopyCategory.homMk (Edge.id x)) := by
    rw [HomotopyCategory.homMk_id]; infer_instance
  exact isIso_homMk_of_edge_eq (Edge.id x) (Edge.mk' (SSet.yonedaEquiv (SSet.const x)))
    (by
      change spaces.{0}.σ 0 x = spaces.{0}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ spaces.{0}.map f.op x)
        (by ext i; fin_cases i <;> rfl)) hId

private theorem point_comp_arrowEndpoint_zero
    (v : (Δ[0] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0}) :
    v ≫ arrowEndpoint spaces.{0} 0 =
      stdSimplex.δ (1 : Fin 2) ≫ arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv v) := by
  let w : 𝟙_ SSet.{1} ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
    (SSet.unitHomEquiv _).symm (SSet.yonedaEquiv v)
  have hv : v = CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{1}) ≫ w := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv v = (SSet.unitHomEquiv _) w
    exact (Equiv.apply_symm_apply (SSet.unitHomEquiv _) _).symm
  have hw : w = MonoidalClosed.curry ((ρ_ (Δ[1] : SSet.{1})).hom ≫
      arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv v)) := by
    change w = MonoidalClosed.curry ((ρ_ (Δ[1] : SSet.{1})).hom ≫
      (ρ_ (Δ[1] : SSet.{1})).inv ≫ MonoidalClosed.uncurry w)
    rw [Iso.hom_inv_id_assoc, MonoidalClosed.curry_uncurry]
  rw [hv, Category.assoc, hw, LeanFormalizations.Quasicategories.curry_arrowEndpoint,
    ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.obj₀Equiv.injective
  rfl

private theorem isInitial_of_edge_to_isInitial_spaces {x y : spaces.{0} _⦋0⦌}
    (f : (Δ[1] : SSet.{1}) ⟶ spaces.{0})
    (hSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) = x)
    (hTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) = y)
    (hy : LeanFormalizations.Quasicategories.IsInitial spaces.{0} y) :
    LeanFormalizations.Quasicategories.IsInitial spaces.{0} x := by
  have hEmptySmall : FunctorToTypes.Small.{0} (⊥_ SSet.{1}) := fun d ↦ by
    have : IsEmpty ((⊥_ SSet.{1}).obj d) :=
      ⟨fun z ↦ (Limits.initialIsInitial.to (nerve (Discrete PEmpty.{2}))).app d z
        |>.obj 0 |>.as.elim⟩
    infer_instance
  have hU0 : HasUniversalColimitsOfShape (⊥_ SSet.{1}) spaces.{0} :=
    @spaces_hasSmallUniversalColimits_original.{0} (⊥_ SSet.{1}) hEmptySmall
  have h0 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    rw [← hSrc, SSet.yonedaEquiv_comp]
    congr 1; exact stdSimplex.obj₀Equiv.injective rfl
  have h1 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    rw [← hTgt, SSet.yonedaEquiv_comp]
    congr 1; exact stdSimplex.obj₀Equiv.injective rfl
  rw [← h0]
  exact isInitial_of_edge_to_isInitial hU0 f (h1.symm ▸ hy)

private theorem not_equivalence_of_initial_to_onePoint
    (uArrow : (Δ[1] : SSet.{1}) ⟶ spaces.{0})
    (huSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ uArrow) =
      spaces.ofKan (discreteKan PEmpty.{1}))
    (huTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ uArrow) =
      spaces.ofKan (discreteKan Unit)) :
    uArrow ∉ equivalenceArrows spaces.{0} := by
  intro hEq
  obtain ⟨invS⟩ :=
    (isIso_homMk_iff_nonempty_invStruct (Edge.mk' (SSet.yonedaEquiv uArrow))).1 hEq
  let w := invS.inv
  exact onePoint_not_initial (isInitial_of_edge_to_isInitial_spaces (SSet.yonedaEquiv.symm w.edge)
    (by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact w.src_eq.trans (by rw [← huTgt, stdSimplex.yonedaEquiv_δ_comp]))
    (by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact w.tgt_eq.trans (by rw [← huSrc, stdSimplex.yonedaEquiv_δ_comp]))
    isInitial_emptySpace)

/-- Non-local pullback-stable control class in `spaces.{0}`: arrows that are either equivalences
or have initial source. -/
def isoOrInitialSourceArrowsSpaces : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0}) :=
  { f | f ∈ equivalenceArrows spaces.{0} ∨
      LeanFormalizations.Quasicategories.IsInitial spaces.{0}
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)) }

private theorem isPullbackStable_isoOrInitialSourceArrowsSpaces :
    IsPullbackStableArrowClass isoOrInitialSourceArrowsSpaces := by
  intro F hCart hMem
  rcases hMem with hEq | hInit
  · exact Or.inl (isPullbackStableArrowClass_equivalenceArrows spaces.{0} F hCart hEq)
  · refine Or.inr ?_
    have hSrc0 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (F ≫ arrowEndpoint spaces.{0} 0)) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
          arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F))) := by
      rw [← Category.assoc, point_comp_arrowEndpoint_zero]
    have hTgt0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (F ≫ arrowEndpoint spaces.{0} 0)) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
          arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F))) := by
      rw [← Category.assoc, point_comp_arrowEndpoint_zero]
    exact isInitial_of_edge_to_isInitial_spaces (F ≫ arrowEndpoint spaces.{0} 0) hSrc0 hTgt0 hInit

/-- Negative moving control: when `S` is pullback-stable but not local, even the relatively
`τ`-compact restriction `S_τ` at a pullback-closed regular rank `τ ≥ ℵ₀` fails small coproduct
stability (on the binary coproduct of `id_* : * → *` and `! : ∅ → *`), even though both legs
are relatively `τ`-compact and `S_τ` is pullback-stable with essentially small restricted
slices. -/
theorem not_isStableUnderSmallCoproducts_isoOrInitial_relativelyCompact
    {τ : Cardinal.{0}} (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 ≤ τ)
    (hPull : IsPullbackClosedCompactObjects spaces.{0} τ) :
    ¬ LocalMorphismClasses.IsStableUnderSmallCoproducts.{1, 0}
        (relativelyKappaCompactLocalClass spaces.{0} isoOrInitialSourceArrowsSpaces τ) := by
  intro hCoprod
  let e : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{1})
  let t : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Unit)
  obtain ⟨u, huSrc, huTgt⟩ := isInitial_emptySpace.exists_hom t
  let uArrow : (Δ[1] : SSet.{1}) ⟶ spaces.{0} := SSet.yonedaEquiv.symm u
  have huSrc' : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ uArrow) = e := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact huSrc
  have huTgt' : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ uArrow) = t := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact huTgt
  have hCompE : IsKappaCompactObject.{1, 0, 0} τ e := isKappaCompactObject_discreteKan hτ hτ₀
  have hCompT : IsKappaCompactObject.{1, 0, 0} τ t := isKappaCompactObject_discreteKan hτ hτ₀
  have hIdRel : IsRelativelyKappaCompact.{1, 0, 0} τ
      (SSet.const t : (Δ[1] : SSet.{1}) ⟶ spaces.{0}) :=
    isRelativelyKappaCompact_of_compactEndpoints_of_pullbackClosed hPull (SSet.const t) hCompT hCompT
  have huRel : IsRelativelyKappaCompact.{1, 0, 0} τ uArrow := by
    refine isRelativelyKappaCompact_of_compactEndpoints_of_pullbackClosed hPull uArrow ?_ ?_
    · have h0 : uArrow.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = e := by
        rw [← huSrc', SSet.yonedaEquiv_comp]; congr 1; exact stdSimplex.obj₀Equiv.injective rfl
      exact h0.symm ▸ hCompE
    · have h1 : uArrow.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t := by
        rw [← huTgt', SSet.yonedaEquiv_comp]; congr 1; exact stdSimplex.obj₀Equiv.injective rfl
      exact h1.symm ▸ hCompT
  let fam : ULift.{1} Bool → ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) _⦋0⦌ := fun b ↦
    match b.down with
    | false => (arrowVertexEquiv spaces.{0}).symm (SSet.const t)
    | true => (arrowVertexEquiv spaces.{0}).symm uArrow
  let p : nerve (Discrete (ULift.{1} Bool)) ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
    discreteDiagram fam
  have : Small.{0} (ULift.{1} Bool) := small_of_injective (f := ULift.down) ULift.down_injective
  obtain ⟨α, hαBase, hαColim⟩ :
      ∃ α : simplicialRightCone (nerve (Discrete (ULift.{1} Bool))) ⟶
          (ihom (Δ[1] : SSet.{1})).obj spaces.{0},
        simplicialRightConeDiagram.app (nerve (Discrete (ULift.{1} Bool))) ≫ α = p ∧
          IsColimitDiagram α :=
    exists_colimitDiagram_functorSpaces p
  have hColimSpaces : PresheafAmbient.AdmitsSmallColimits.{0} spaces.{0} :=
    fun {_} _ q ↦ exists_colimitDiagram_spaces q
  obtain ⟨h₀, h₁⟩ := (isColimitDiagram_arrow_iff hColimSpaces α).1 hαColim
  have hMem : ∀ i : ULift.{1} Bool,
      arrowVertexEquiv spaces.{0}
        ((simplicialRightConeDiagram.app _ ≫ α).app (op ⦋0⦌) (nerveVertex (Discrete.mk i))) ∈
        relativelyKappaCompactLocalClass spaces.{0} isoOrInitialSourceArrowsSpaces τ := fun ⟨b⟩ ↦ by
    rw [hαBase]
    have hp : p.app (op ⦋0⦌) (nerveVertex ⟨⟨b⟩⟩) = fam ⟨b⟩ := discreteDiagram_app_zero fam ⟨b⟩
    change arrowVertexEquiv spaces.{0} (p.app (op ⦋0⦌) (nerveVertex ⟨⟨b⟩⟩)) ∈ _
    rw [hp]
    cases b
    · refine ⟨Or.inl ?_, ?_⟩
      · change arrowVertexEquiv spaces.{0} ((arrowVertexEquiv spaces.{0}).symm (SSet.const t)) ∈ _
        rw [Equiv.apply_symm_apply]
        exact const_mem_equivalenceArrows t
      · change IsRelativelyKappaCompact.{1, 0, 0} τ
          (arrowVertexEquiv spaces.{0} ((arrowVertexEquiv spaces.{0}).symm (SSet.const t)))
        rw [Equiv.apply_symm_apply]
        exact hIdRel
    · refine ⟨Or.inr ?_, ?_⟩
      · change LeanFormalizations.Quasicategories.IsInitial spaces.{0}
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
            arrowVertexEquiv spaces.{0} ((arrowVertexEquiv spaces.{0}).symm uArrow)))
        rw [Equiv.apply_symm_apply, huSrc']
        exact isInitial_emptySpace
      · change IsRelativelyKappaCompact.{1, 0, 0} τ
          (arrowVertexEquiv spaces.{0} ((arrowVertexEquiv spaces.{0}).symm uArrow))
        rw [Equiv.apply_symm_apply]
        exact huRel
  have hApex := hCoprod (ULift.{1} Bool) α h₀ h₁ hMem
  have hCart : IsCartesianTransformation α :=
    (isLocalMorphismClass_univ_spaces.{0}.2 (nerve (Discrete (ULift.{1} Bool))) α h₀ h₁
      (isCartesianTransformation_of_discreteNerve _) (fun _ ↦ trivial)).1
  rcases hApex.1 with hApexEq | hApexInit
  · let radTrue := coneRadialEdge (nerve (Discrete (ULift.{1} Bool))) (nerveVertex ⟨⟨true⟩⟩) ≫ α
    have hRadCart : IsCartesianEdge (arrowEndpoint spaces.{0} 1) radTrue :=
      (isCartesianTransformation_iff_cartesianEdges α).1 hCart _
    have hRadTgt : arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ radTrue)) =
        arrowVertexEquiv spaces.{0} (α.app (op ⦋0⦌) (simplicialRightConeVertex _)) := by
      congr 1; dsimp only [radTrue]
      rw [← Category.assoc, δ_zero_coneRadialEdge, SSet.yonedaEquiv_comp]; rfl
    have hRadSrc : arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ radTrue)) =
        uArrow := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ radTrue = SSet.yonedaEquiv.symm (fam ⟨true⟩) := by
        dsimp only [radTrue]
        rw [← Category.assoc, δ_one_coneRadialEdge, Category.assoc]
        change SSet.yonedaEquiv.symm (nerveVertex ⟨⟨true⟩⟩) ≫
          simplicialRightConeDiagram.app (nerve (Discrete (ULift.{1} Bool))) ≫ α = _
        rw [hαBase]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact discreteDiagram_app_zero fam ⟨true⟩
      rw [h1, Equiv.apply_symm_apply]
      exact Equiv.apply_symm_apply (arrowVertexEquiv spaces.{0}) uArrow
    have huEq : uArrow ∈ equivalenceArrows spaces.{0} := by
      rw [← hRadSrc]
      exact isPullbackStableArrowClass_equivalenceArrows spaces.{0} radTrue
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram radTrue).1 hRadCart)
        (hRadTgt.symm ▸ hApexEq)
    exact not_equivalence_of_initial_to_onePoint uArrow huSrc' huTgt' huEq
  · let radFalse := coneRadialEdge (nerve (Discrete (ULift.{1} Bool))) (nerveVertex ⟨⟨false⟩⟩) ≫ α
    have hEdgeSrc : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ radFalse ≫ arrowEndpoint spaces.{0} 0) = t := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ radFalse = SSet.yonedaEquiv.symm (fam ⟨false⟩) := by
        dsimp only [radFalse]
        rw [← Category.assoc, δ_one_coneRadialEdge, Category.assoc]
        change SSet.yonedaEquiv.symm (nerveVertex ⟨⟨false⟩⟩) ≫
          simplicialRightConeDiagram.app (nerve (Discrete (ULift.{1} Bool))) ≫ α = _
        rw [hαBase]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact discreteDiagram_app_zero fam ⟨false⟩
      rw [← Category.assoc, h1, point_comp_arrowEndpoint_zero, Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        arrowVertexEquiv spaces.{0} ((arrowVertexEquiv spaces.{0}).symm (SSet.const t))) = t
      rw [Equiv.apply_symm_apply, SSet.comp_const, SSet.yonedaEquiv_const]
    have hEdgeTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ radFalse ≫ arrowEndpoint spaces.{0} 0) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
          arrowVertexEquiv spaces.{0} (α.app (op ⦋0⦌) (simplicialRightConeVertex _))) := by
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ radFalse =
          SSet.yonedaEquiv.symm (α.app (op ⦋0⦌) (simplicialRightConeVertex _)) := by
        dsimp only [radFalse]
        rw [← Category.assoc, δ_zero_coneRadialEdge]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
      rw [← Category.assoc, h1, point_comp_arrowEndpoint_zero, Equiv.apply_symm_apply]
    exact onePoint_not_initial (isInitial_of_edge_to_isInitial_spaces
      (radFalse ≫ arrowEndpoint spaces.{0} 0) hEdgeSrc hEdgeTgt hApexInit)

/-- Combined moving positive and negative witnesses for HTT Proposition 6.1.6.7 in `spaces.{0}`:
1. There exist regular cardinals `κ < τ` with `ℵ₀ < τ` where `spaces.{0}` is `κ`- and
   `τ`-accessible and `spaces.{0}^τ` is pullback-closed.
2. For `S = Set.univ`, `S_τ` is pullback-stable and coproduct-stable unconditionally; its
   restricted slices over `*` and `Bool` are essentially small unconditionally; it strictly
   contains `(equivalenceArrows spaces.{0})_τ` (containing both `id_*` and the non-equivalence
   `! : ∅ → *`); and the conditional locality and classifying-object implications from HTT Lemma
   6.1.6.6 and HTT Lemma 6.1.3.7 (`ArrowClassLocalityPreservesLimits`, via HTT Proposition 6.1.6.3)
   instantiate.
3. Dropping locality of `S`: for `T = isoOrInitialSourceArrowsSpaces`, `T_τ` is pullback-stable
   and contains both `id_*` and `!`, yet fails `IsStableUnderSmallCoproducts` (and hence fails
   `IsLocalMorphismClass`). -/
example :
    ∃ (κ τ : Cardinal.{0}), κ.IsRegular ∧ τ.IsRegular ∧ κ < τ ∧ Cardinal.aleph0 < τ ∧
      IsKappaAccessibleQuasicategory.{1, 0, 0} spaces.{0} κ ∧
      IsKappaAccessibleQuasicategory.{1, 0, 0} spaces.{0} τ ∧
      IsPullbackClosedCompactObjects spaces.{0} τ ∧
      IsPullbackStableArrowClass (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ) ∧
      LocalMorphismClasses.IsStableUnderSmallCoproducts.{1, 0}
        (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ) ∧
      IsEssentiallySmallQuasicategory.{0}
        (arrowClassSlice (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ)
          (spaces.ofKan (discreteKan Unit)) : SSet.{1}) ∧
      IsEssentiallySmallQuasicategory.{0}
        (arrowClassSlice (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ)
          (spaces.ofKan (discreteKan Bool)) : SSet.{1}) ∧
      ((SSet.const (spaces.ofKan (discreteKan Unit)) : (Δ[1] : SSet.{1}) ⟶ spaces.{0}) ∈
        relativelyKappaCompactLocalClass spaces.{0} (equivalenceArrows spaces.{0}) τ) ∧
      (∃ u : (Δ[1] : SSet.{1}) ⟶ spaces.{0},
        u ∈ relativelyKappaCompactLocalClass spaces.{0} Set.univ τ ∧
        u ∉ relativelyKappaCompactLocalClass spaces.{0} (equivalenceArrows spaces.{0}) τ) ∧
      (RelativeCompactCartesianPushoutHypothesis spaces.{0} τ →
        LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
          (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ)) ∧
      (RelativeCompactCartesianPushoutHypothesis spaces.{0} τ →
        ArrowClassLocalityPreservesLimits
          (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ) →
        ∃ y : spaces.{0} _⦋0⦌,
          IsClassifyingObject (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ) y) ∧
      IsPullbackStableArrowClass
        (relativelyKappaCompactLocalClass spaces.{0} isoOrInitialSourceArrowsSpaces τ) ∧
      ¬ LocalMorphismClasses.IsStableUnderSmallCoproducts.{1, 0}
        (relativelyKappaCompactLocalClass spaces.{0} isoOrInitialSourceArrowsSpaces τ) := by
  have hPres : IsPresentableQuasicategory.{0, 1} spaces.{0} := isPresentableQuasicategory_spaces.{0}
  have hUniv : HasSmallUniversalColimits.{1, 0} spaces.{0} :=
    fun K _ ↦ @spaces_hasSmallUniversalColimits_original.{0} K _
  obtain ⟨κ, τ, hκReg, hτReg, _, hκτ, hτ₀, hAccκ, hAccτ, hPull, hStab, hCoprod, hEss, hLocCond,
      hClassCond⟩ :=
    exists_classifyingObject_relativelyKappaCompactLocalClass_above
      hPres hUniv isLocalMorphismClass_univ_spaces.{0} Cardinal.aleph0
  let e : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{1})
  let t : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Unit)
  have hCompE : IsKappaCompactObject.{1, 0, 0} τ e := isKappaCompactObject_discreteKan hτReg hτ₀.le
  have hCompT : IsKappaCompactObject.{1, 0, 0} τ t := isKappaCompactObject_discreteKan hτReg hτ₀.le
  obtain ⟨u, huSrc, huTgt⟩ := isInitial_emptySpace.exists_hom t
  let uArrow : (Δ[1] : SSet.{1}) ⟶ spaces.{0} := SSet.yonedaEquiv.symm u
  have huSrc' : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ uArrow) = e := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact huSrc
  have huTgt' : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ uArrow) = t := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact huTgt
  have huRel : IsRelativelyKappaCompact.{1, 0, 0} τ uArrow := by
    refine isRelativelyKappaCompact_of_compactEndpoints_of_pullbackClosed hPull uArrow ?_ ?_
    · have h0 : uArrow.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = e := by
        rw [← huSrc', SSet.yonedaEquiv_comp]; congr 1; exact stdSimplex.obj₀Equiv.injective rfl
      exact h0.symm ▸ hCompE
    · have h1 : uArrow.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t := by
        rw [← huTgt', SSet.yonedaEquiv_comp]; congr 1; exact stdSimplex.obj₀Equiv.injective rfl
      exact h1.symm ▸ hCompT
  refine ⟨κ, τ, hκReg, hτReg, hκτ, hτ₀, hAccκ, hAccτ, hPull, hStab, hCoprod,
    hEss (spaces.ofKan (discreteKan Unit)),
    hEss (spaces.ofKan (discreteKan Bool)),
    ⟨const_mem_equivalenceArrows t,
      isRelativelyKappaCompact_of_compactEndpoints_of_pullbackClosed hPull (SSet.const t) hCompT hCompT⟩,
    ⟨uArrow, ⟨trivial, huRel⟩, fun h ↦ not_equivalence_of_initial_to_onePoint uArrow huSrc' huTgt' h.1⟩,
    hLocCond, hClassCond,
    isPullbackStableArrowClass_relativelyKappaCompactLocalClass
      isPullbackStable_isoOrInitialSourceArrowsSpaces τ,
    not_isStableUnderSmallCoproducts_isoOrInitial_relativelyCompact hτReg hτ₀.le hPull⟩

end

end HigherToposTheory.Examples.CompactLocalClassifiers
