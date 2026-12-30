module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.UnitIdentification
public import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
public import HigherToposTheory.Chapter6.InfinitySubobjects
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.UnitIdentification
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# The finite matching steps are effective epimorphisms

HTT 6.5.3.9: for each `m`, the map `fₘ : Uₘ → Vₘ` is a composition of finitely many pullbacks
of `fₙ`. Each face attachment is a pushout in the opposite quasicategory; reading it in `X`
gives a pullback square whose right leg is the unit at `[k + 1]` and whose base change is the
successor edge. Below the coskeletal degree the edge is degenerate, so every `fₘ` is an
effective epimorphism once `fₙ` is (`isEffectiveEpimorphism_cylinderEdgeAt`).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite SSet
open scoped Simplicial MonoidalCategory
open HigherToposTheory.SemiSimplexCoskeletal

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

noncomputable section

local notation "I" => (Δ[1] : SSet)

/-- The square in `X` underlying a square in `X.op`, with its two factors swapped. -/
@[expose] def opSquare {X : SSet.{u}} (P : I ⊗ I ⟶ X.op) : I ⊗ I ⟶ X :=
  letI : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  (β_ I I).hom ≫ opFunctor.preimage (squareOpIso.hom ≫ P)

/-- A pushout square in `X.op` gives a pullback square in `X`. -/
theorem isPullbackSquare_opSquare {X : SSet.{u}} {P : I ⊗ I ⟶ X.op} (hP : IsPushoutSquare P) :
    IsPullbackSquare (opSquare P) := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  rw [opSquare, isPullbackSquare_swap, isPullbackSquare_iff_isPushoutSquare_op,
    Functor.map_preimage, Iso.inv_hom_id_assoc]
  exact hP

private theorem opSquare_app {X : SSet.{u}} (P : I ⊗ I ⟶ X.op) (y : (I ⊗ I) _⦋1⦌) :
    (opSquare P).app _ y = opObjEquiv (P.app _
      (squareOpIso.hom.app _ (opObjEquiv.symm ((β_ I I).hom.app _ y)))) := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  have h := congr_app (Functor.map_preimage opFunctor (squareOpIso.hom ≫ P)) (op ⦋1⦌)
  have h' := ConcreteCategory.congr_hom h (opObjEquiv.symm ((β_ I I).hom.app _ y))
  exact h'

/-- The side `Δ¹ × {1}` of `opSquare P` is the side `{0} × Δ¹` of `P`. -/
theorem opSquare_side_one {X : SSet.{u}} (P : I ⊗ I ⟶ X.op) :
    SSet.yonedaEquiv (lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ opSquare P) =
      opObjEquiv (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 I) ≫ P)) := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, opSquare_app]
  congr 2
  apply Prod.ext <;>
  · apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t <;> rfl

/-- The side `Δ¹ × {0}` of `opSquare P` is the side `{1} × Δ¹` of `P`. -/
theorem opSquare_side_zero {X : SSet.{u}} (P : I ⊗ I ⟶ X.op) :
    SSet.yonedaEquiv (lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ opSquare P) =
      opObjEquiv (SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 I) ≫ P)) := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, opSquare_app]
  congr 2
  apply Prod.ext <;>
  · apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t <;> rfl

private theorem vertex_hom_ext {P : Type u} [PartialOrder P] {f g : I ⟶ nerve P}
    (h : ∀ i : Fin 2, (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ I) ≫ f =
      SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ g) : f = g := by
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  have := congrArg SSet.yonedaEquiv (h i)
  rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at this

private theorem inl_restrictRightCone {A B : SSet.{u}} (v : A ⟶ B) :
    simplicialJoinInl A (Δ[0] : SSet.{u}) ≫ restrictRightCone v =
      v ≫ simplicialJoinInl B (Δ[0] : SSet.{u}) :=
  simplicialJoinInl_naturality v (𝟙 _)

private theorem inr_restrictRightCone {A B : SSet.{u}} (v : A ⟶ B) :
    simplicialJoinInr A (Δ[0] : SSet.{u}) ≫ restrictRightCone v =
      simplicialJoinInr B (Δ[0] : SSet.{u}) :=
  (simplicialJoinInr_naturality v (𝟙 _)).trans
    (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
/-- The horn edge `0 → 2` is the side `{0} × Δ¹` of the square. -/
theorem spanRightHornEdge_horn20RightConeIsoSquare :
    spanRightHornEdge.{u} ≫ simplicialRightConeDiagram.app _ ≫ horn20RightConeIsoSquare.hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 I) := by
  rw [← cancel_mono squareIsoNerve.hom]
  change spanRightHornEdge ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫
    squareIsoNerve.hom = _
  rw [horn20RightConeIsoSquare_hom_inl, spanRightHornEdge_eq]
  apply vertex_hom_ext
  intro i
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₀
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The edge from the horn vertex `1` to the cone point is the side `{1} × Δ¹` of the square. -/
theorem coneEdge_horn20RightConeIsoSquare :
    (simplicialJoinStdIso 0 0).inv ≫
        restrictRightCone (coneEndpoint 1 ≫ spanLeftHornEdge.{u}) ≫
          horn20RightConeIsoSquare.hom =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 I) := by
  let w : (Δ[0] : SSet.{u}) ⟶ Λ[2, 0] := coneEndpoint 1 ≫ spanLeftHornEdge.{u}
  let e := simplicialJoinStdIso.{u} 0 0
  rw [← cancel_mono squareIsoNerve.hom]
  apply vertex_hom_ext
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h0 : coneEndpoint.{u} 0 ≫ e.inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl, coneEndpoint_zero_eq]
    have h : coneEndpoint.{u} 0 ≫ e.inv ≫ restrictRightCone w =
        w ≫ simplicialJoinInl _ (Δ[0] : SSet.{u}) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ restrictRightCone w) h0).trans (inl_restrictRightCone w))
    have h' : w ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u})
        (Δ[0] : SSet.{u}) ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom =
        coneEndpoint.{u} 0 ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 I) ≫
          squareIsoNerve.hom := by
      rw [horn20RightConeIsoSquare_hom_inl]
      simp only [w, Category.assoc, spanLeftHornEdge_eq]
      apply SSet.yonedaEquiv.injective
      apply ComposableArrows.ext₀
      rfl
    have h'' := (congrArg (· ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom) h).trans
      ((Category.assoc _ _ _).trans h')
    simp only [Category.assoc] at h'' ⊢
    exact h''
  · have h0 : coneEndpoint.{u} 1 ≫ e.inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr, coneEndpoint_one_eq]
    have h : coneEndpoint.{u} 1 ≫ e.inv ≫ restrictRightCone w =
        simplicialJoinInr _ (Δ[0] : SSet.{u}) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ restrictRightCone w) h0).trans (inr_restrictRightCone w))
    have h' : simplicialJoinInr (Λ[2, 0] : SSet.{u})
        (Δ[0] : SSet.{u}) ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom =
        coneEndpoint.{u} 1 ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 I) ≫
          squareIsoNerve.hom := by
      rw [horn20RightConeIsoSquare_hom_inr]
      apply SSet.yonedaEquiv.injective
      apply ComposableArrows.ext₀
      rfl
    have h'' := (congrArg (· ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom) h).trans h'
    simp only [Category.assoc] at h'' ⊢
    exact h''

set_option backward.isDefEq.respectTransparency false in
/-- **HTT 6.5.3.9, one face attachment is a base change.** Let `Q` be a pushout of a horn
`Λ²₀` in `X.op`. Read in `X`, the edge from the cone point to the horn vertex `1` is the base
change of the edge from the horn vertex `2` to the horn vertex `0` along the edge from the
horn vertex `1` to the horn vertex `0`. So if the latter is an effective epimorphism, so is the
former (HTT Remark 6.2.3.8). -/
theorem IsEffectiveEpimorphism.successorEdge_of_spanRightLeg {X : SSet.{u}} [X.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    {Q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ X.op} (hQ : IsColimitDiagram Q)
    {x t x' s : X _⦋0⦌} {f : SSet.Edge x t} {f' : SSet.Edge x' s}
    (hf : f.edge = opObjEquiv (SSet.yonedaEquiv
      (spanRightHornEdge ≫ simplicialRightConeDiagram.app _ ≫ Q)))
    (hf' : f'.edge = opObjEquiv (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      restrictRightCone (coneEndpoint 1 ≫ spanLeftHornEdge) ≫ Q)))
    (he : IsEffectiveEpimorphism f) : IsEffectiveEpimorphism f' := by
  let P := horn20RightConeIsoSquare.inv ≫ Q
  have hP : IsPushoutSquare P := by
    unfold IsPushoutSquare
    rwa [Iso.hom_inv_id_assoc]
  refine he.baseChange_of_isPullbackSquare hU hColim (isPullbackSquare_opSquare hP) ?_ ?_
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, opSquare_side_one, hf]
    congr 2
    rw [← spanRightHornEdge_horn20RightConeIsoSquare]
    simp only [P, Category.assoc, Iso.hom_inv_id_assoc]
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, opSquare_side_zero, hf']
    congr 2
    rw [← coneEdge_horn20RightConeIsoSquare]
    simp only [P, Category.assoc, Iso.hom_inv_id_assoc]

/-- Effective epimorphisms depend only on the edge simplex. -/
theorem isEffectiveEpimorphism_of_edge_eq {X : SSet.{u}} {a b a' b' : X _⦋0⦌}
    {e : SSet.Edge a b} {e' : SSet.Edge a' b'} (h : e.edge = e'.edge)
    (he : IsEffectiveEpimorphism e) : IsEffectiveEpimorphism e' := by
  obtain rfl : a = a' := by rw [← e.src_eq, h, e'.src_eq]
  obtain rfl : b = b' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  obtain rfl : e = e' := SSet.Edge.ext h
  exact he

/-- The reversed edge of `X` underlying an edge of `X.op`. -/
@[expose] def reverseOpEdge {X : SSet.{u}} {a b : X.op _⦋0⦌} (f : SSet.Edge a b) :
    SSet.Edge (X := X) (opObjEquiv b) (opObjEquiv a) :=
  SSet.Edge.mk (opObjEquiv f.edge)
    (by rw [SSet.δ_opObjEquiv, show (1 : Fin 2).rev = 0 from rfl, f.tgt_eq])
    (by rw [SSet.δ_opObjEquiv, show (0 : Fin 2).rev = 1 from rfl, f.src_eq])

@[simp]
theorem reverseOpEdge_edge {X : SSet.{u}} {a b : X.op _⦋0⦌} (f : SSet.Edge a b) :
    (reverseOpEdge f).edge = opObjEquiv f.edge := rfl

/-- Reversal of edges of `X.op` preserves equality of homotopy classes. -/
theorem homMk_reverseOpEdge_eq {X : SSet.{u}} [X.Quasicategory] {a b : X.op _⦋0⦌}
    {f g : SSet.Edge a b}
    (h : (let : X.op.Quasicategory := quasicategory_op
      HomotopyCategory.homMk f = HomotopyCategory.homMk g)) :
    HomotopyCategory.homMk (reverseOpEdge f) = HomotopyCategory.homMk (reverseOpEdge g) := by
  let : X.op.Quasicategory := quasicategory_op
  have hs := (LeanFormalizations.Quasicategories.homotopic_iff_homMk_eq f g).2 h
  have ht : TargetHomotopic f g := (targetHomotopic_iff_sourceHomotopic f g).2 hs
  have hs' : SourceHomotopic (reverseOpEdge f) (reverseOpEdge g) :=
    (sourceHomotopic_iff_targetHomotopic_op _ _).2 ht
  exact (LeanFormalizations.Quasicategories.homotopic_iff_homMk_eq _ _).1 hs'

/-- Reversal of edges of `X.op` turns a composition into the reversed composition. -/
theorem homMk_reverseOpEdge_comp {X : SSet.{u}} [X.Quasicategory] {a b c : X.op _⦋0⦌}
    {f₁ : SSet.Edge a b} {f₂ : SSet.Edge b c} {f₃ : SSet.Edge a c}
    (h : (let : X.op.Quasicategory := quasicategory_op
      HomotopyCategory.homMk f₁ ≫ HomotopyCategory.homMk f₂ = HomotopyCategory.homMk f₃)) :
    HomotopyCategory.homMk (reverseOpEdge f₂) ≫ HomotopyCategory.homMk (reverseOpEdge f₁) =
      HomotopyCategory.homMk (reverseOpEdge f₃) := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨t⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  refine HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk (opObjEquiv t.simplex) ?_ ?_ ?_)
  · rw [SSet.δ_opObjEquiv, show (2 : Fin 3).rev = 0 from rfl, t.d₀]; rfl
  · rw [SSet.δ_opObjEquiv, show (0 : Fin 3).rev = 2 from rfl, t.d₂]; rfl
  · rw [SSet.δ_opObjEquiv, show (1 : Fin 3).rev = 1 from rfl, t.d₁]; rfl

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT 6.5.3.9, one face attachment.** If the unit edge at `[k + 1]` of a cylinder `T` from
`U` to `V` constant on the `k`-truncation is an effective epimorphism, then for any limit
cones on the prior and the new stage, the successor stage edge built on the original boundary
and closed-face cones is, read in `X`, an effective epimorphism. It is the base change of the
unit at `[k + 1]` along the face attachment pullback. -/
theorem exists_effective_successorStageEdge {X : SSet.{u}} [X.Quasicategory]
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    {k m : ℕ} {U V : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U) (hV : IsCoskeletal k V)
    (hLower : ∀ l, sliceDiagram k l U = sliceDiagram k l V)
    (T : SimplexIndex.{u} ⊗ I ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ I) ≫ T = fst _ I ≫ i ≫ U)
    (hT₀ : coneEndMap SimplexIndex.{u} 0 ≫ T = U) (hT₁ : coneEndMap SimplexIndex.{u} 1 ≫ T = V)
    (hUnit : ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b), e.edge = cylinderEdgeAt T k (k + 1) →
      IsEffectiveEpimorphism e)
    {s : Finset (TopFace k m)} {f : TopFace k m} (hf : f ∉ s)
    (total : FaceLimitCone U (stage (insert f s))) (prior : FaceLimitCone U (stage s)) :
    ∃ τ : X.op _⦋1⦌, StageEdge (faceAttachment.{u} hf).le₂₄ prior total τ ∧
      ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b), e.edge = opObjEquiv τ → IsEffectiveEpimorphism e := by
  obtain ⟨g, rfl⟩ := topFace_surjective k m f
  obtain ⟨r, cone, -, hm, hl, hr, hCone, hWhole, hQ⟩ := exists_faceAttachmentComparison U hf
    total (originalFaceBoundaryLimit hV (hLower (k + 1)) g) prior (originalClosedFaceLimit hU g)
  refine ⟨_, stageEdge_spanApex hf total prior r cone hl hCone hWhole, fun e he ↦ ?_⟩
  obtain ⟨f₀, f₀', hf₀, hf₀', hff⟩ :=
    exists_spanRightLeg_homotopic_unit hU hV hLower T hT hT₀ hT₁ g hf r hm hr
  have h₁ : IsEffectiveEpimorphism (reverseOpEdge f₀') :=
    hUnit _ (by rw [reverseOpEdge_edge, hf₀', Equiv.apply_symm_apply])
  have h₂ : IsEffectiveEpimorphism (reverseOpEdge f₀) :=
    (isEffectiveEpimorphism_iff_of_homMk_eq (homMk_reverseOpEdge_eq hff)).2 h₁
  refine IsEffectiveEpimorphism.successorEdge_of_spanRightLeg hUniv hColim hQ ?_ he h₂
  rw [reverseOpEdge_edge, hf₀, ← hCone]
  exact congrArg (fun φ ↦ opObjEquiv (SSet.yonedaEquiv (spanRightHornEdge ≫ φ)))
    (rightConeDiagram_restrictRightCone_assoc _ _).symm

/-- The successor edge `τ` of `X.op`, read in `X`, is an effective epimorphism. -/
abbrev IsEffectiveOpEdge {X : SSet.{u}} (τ : X.op _⦋1⦌) : Prop :=
  ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b), e.edge = opObjEquiv τ → IsEffectiveEpimorphism e

theorem IsEffectiveOpEdge.reverseOpEdge {X : SSet.{u}} {τ : X.op _⦋1⦌} (h : IsEffectiveOpEdge τ)
    {a b : X.op _⦋0⦌} {f : SSet.Edge a b} (hf : f.edge = τ) :
    IsEffectiveEpimorphism (FiniteMatchingComparison.reverseOpEdge f) :=
  h _ (by rw [reverseOpEdge_edge, hf])

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT 6.5.3.9, the finite composite.** If every successor stage edge is, read in `X`, an
effective epimorphism, then so is a composite stage edge from the initial stage to every
nonempty stage (HTT Corollary 6.2.3.12 (1)). -/
theorem exists_effective_stageEdge {X : SSet.{u}} [X.Quasicategory]
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    -- Retain the positional argument for callers; composition builds Čech nerves from `hUniv.1`.
    (_hCech : ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b),
      ∃ W : AugmentedSimplicialObjectIn X, IsCechNerveOf W e)
    {k m : ℕ} {U : SimplexIndex.{u} ⟶ X} (c : ∀ s : Finset (TopFace k m), FaceLimitCone U (stage s))
    (hStep : ∀ (s : Finset (TopFace k m)) (f : TopFace k m) (hf : f ∉ s),
      ∃ τ : X.op _⦋1⦌, StageEdge (faceAttachment.{u} hf).le₂₄ (c s) (c (insert f s)) τ ∧
        IsEffectiveOpEdge τ)
    (s : Finset (TopFace k m)) (hs : s ≠ ∅) :
    ∃ (hle : stage.{u} (∅ : Finset (TopFace k m)) ≤ stage s) (σ : X.op _⦋1⦌),
      StageEdge hle (c ∅) (c s) σ ∧ IsEffectiveOpEdge σ := by
  let : X.op.Quasicategory := quasicategory_op
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs
  | insert f s hf ih =>
    by_cases hs₀ : s = ∅
    · subst hs₀
      obtain ⟨τ, hτ, hτe⟩ := hStep ∅ f hf
      exact ⟨_, τ, hτ, hτe⟩
    obtain ⟨hle, σ, hσ, hσe⟩ := ih hs₀
    obtain ⟨τ, hτ, hτe⟩ := hStep s f hf
    obtain ⟨σ', hσ', f₁, f₂, f₃, hf₁, hf₂, hf₃, hcomp⟩ := StageEdge.comp hσ hτ
    refine ⟨_, σ', hσ', fun e he ↦ ?_⟩
    have h₃ := isEffectiveEpimorphism_comp hUniv hColim (homMk_reverseOpEdge_comp hcomp)
      (hτe.reverseOpEdge hf₂) (hσe.reverseOpEdge hf₁)
    exact isEffectiveEpimorphism_of_edge_eq (by rw [reverseOpEdge_edge, hf₃, he]) h₃

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT 6.5.3.9, the finite matching step at a degree with top faces.** Let `T` be a
cylinder from a `(k + 1)`-coskeletal `U` to a `k`-coskeletal `V`, constant on the
`k`-truncation. If its edge at `[k + 1]` is an effective epimorphism, then so is its edge at
`[m]`, whenever some top-degree face `[k + 1] → [m]` exists: it is a composition of finitely
many pullbacks of the edge at `[k + 1]`. -/
theorem isEffectiveEpimorphism_cylinderEdgeAt_of_nonempty {X : SSet.{u}} [X.Quasicategory]
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hCech : ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b),
      ∃ W : AugmentedSimplicialObjectIn X, IsCechNerveOf W e)
    (hPush : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ X.op,
      ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ X.op,
        simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q)
    {k m : ℕ} {U V : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U) (hV : IsCoskeletal k V)
    (hLower : ∀ l, sliceDiagram k l U = sliceDiagram k l V)
    (full : Finset (TopFace k m)) (hFullMem : ∀ f, f ∈ full) (hNonempty : full ≠ ∅)
    (T : SimplexIndex.{u} ⊗ I ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ I) ≫ T = fst _ I ≫ i ≫ U)
    (hT₀ : coneEndMap SimplexIndex.{u} 0 ≫ T = U) (hT₁ : coneEndMap SimplexIndex.{u} 1 ≫ T = V)
    (hUnit : ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b), e.edge = cylinderEdgeAt T k (k + 1) →
      IsEffectiveEpimorphism e)
    {a b : X _⦋0⦌} (e : SSet.Edge a b) (he : e.edge = cylinderEdgeAt T k m) :
    IsEffectiveEpimorphism e := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨c, -, -, hle, σ, hσ, g, g', hg, hg', hgg⟩ :=
    exists_stageChain_homotopic_unit hU hV hLower hPush full hFullMem hNonempty T hT hT₀ hT₁
  obtain ⟨hle₂, σ₂, hσ₂, hσ₂e⟩ := exists_effective_stageEdge hUniv hColim hCech c
    (fun s _ hf ↦ exists_effective_successorStageEdge hUniv hColim hU hV hLower T hT hT₀ hT₁
      hUnit hf (c _) (c s)) full hNonempty
  obtain ⟨f, f', hf, hf', hff⟩ := HasUnderEdge.homMk_eq
    ((isLimitDiagram_iff_isColimitDiagram_opposite _).1 (c ∅).isLimit) hσ₂ hσ
  have h₁ := hσ₂e.reverseOpEdge hf
  have h₂ := (isEffectiveEpimorphism_iff_of_homMk_eq (homMk_reverseOpEdge_eq hff)).1 h₁
  have h₃ : IsEffectiveEpimorphism (reverseOpEdge g) :=
    isEffectiveEpimorphism_of_edge_eq (by rw [reverseOpEdge_edge, reverseOpEdge_edge, hf', hg]) h₂
  have h₄ := (isEffectiveEpimorphism_iff_of_homMk_eq (homMk_reverseOpEdge_eq hgg)).1 h₃
  exact isEffectiveEpimorphism_of_edge_eq
    (by rw [reverseOpEdge_edge, hg', he, Equiv.apply_symm_apply]) h₄


set_option backward.isDefEq.respectTransparency false in
/-- The apex of the original slice cone over `[d]` is the vertex `[d]` of the simplex index. -/
theorem sliceApexVertex_eq_const (k d : ℕ) :
    sliceApexVertex.{u} k d =
      SSet.const (nerveVertex (op (AsSmall.up.obj ⦋d⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ)) := by
  simp only [sliceApexVertex, originalSliceCone, rightSliceCone, joinNerveDiagram,
    Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
    Category.assoc (const _)]
  erw [LeanFormalizations.Quasicategories.nerveJoinIso_inl]
  simp only [const_comp]
  congr 1

/-- Below the coskeletal degree, the apex vertex `[d]` lies in the `k`-truncation. -/
theorem sliceApexVertex_eq_of_le {k d : ℕ} (hd : d ≤ k) :
    sliceApexVertex.{u} k d =
      SSet.const (nerveVertex (op (AsSmall.up.obj ⟨⦋d⦌, hd⟩) :
        (AsSmall.{u} (SimplexCategory.Truncated k))ᵒᵖ)) ≫
        nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op := by
  rw [sliceApexVertex_eq_const, const_comp]
  rfl

/-- Below the coskeletal degree, the edge at `[d]` of a cylinder constant on the
`k`-truncation is degenerate. -/
theorem cylinderEdgeAt_eq_of_le {X : SSet.{u}} {k d : ℕ} (hd : d ≤ k) {U : SimplexIndex.{u} ⟶ X}
    (T : SimplexIndex.{u} ⊗ I ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ I) ≫ T = fst _ I ≫ i ≫ U) :
    cylinderEdgeAt T k d =
      (SSet.Edge.id (SSet.yonedaEquiv (sliceApexVertex.{u} k d ≫ U))).edge := by
  dsimp only at hT
  have h : lift (SSet.stdSimplex.isTerminalObj₀.from I ≫ sliceApexVertex.{u} k d) (𝟙 I) ≫ T =
      SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ sliceApexVertex.{u} k d ≫ U := by
    rw [sliceApexVertex_eq_of_le hd, ← Category.assoc (SSet.stdSimplex.isTerminalObj₀.from I),
      ← lift_whiskerRight, Category.assoc, hT, lift_fst_assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from I)
        (SSet.stdSimplex.map (SimplexCategory.σ 0))]
    simp only [Category.assoc]
  rw [cylinderEdgeAt, h, ← SSet.yonedaEquiv_naturality, SSet.Edge.id_edge]
  rfl

/-- **HTT 6.5.3.9, below the coskeletal degree.** The edge at `[d]`, `d ≤ k`, of a cylinder
constant on the `k`-truncation is an identity, hence an effective epimorphism. -/
theorem isEffectiveEpimorphism_cylinderEdgeAt_of_le {X : SSet.{u}} [X.Quasicategory] {k d : ℕ}
    (hd : d ≤ k) {U : SimplexIndex.{u} ⟶ X} (T : SimplexIndex.{u} ⊗ I ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ I) ≫ T = fst _ I ≫ i ≫ U)
    {a b : X _⦋0⦌} (e : SSet.Edge a b) (he : e.edge = cylinderEdgeAt T k d) :
    IsEffectiveEpimorphism e :=
  isEffectiveEpimorphism_of_edge_eq (he.trans (cylinderEdgeAt_eq_of_le hd T hT)).symm
    (isEffectiveEpimorphism_id _)

/-- A top-degree face `[k + 1] → [m]` exists once `k < m`. -/
theorem exists_topFace {k m : ℕ} (hm : k < m) : Nonempty (TopFace k m) :=
  ⟨topFace (SemiSimplexCategory.homEquiv.symm
    (Fin.castLEOrderEmb (show k + 1 + 1 ≤ m + 1 by omega)))⟩

open Classical in
/-- **HTT 6.5.3.9, the finite matching comparison.** Let `T` be a cylinder from a
`(k + 1)`-coskeletal `U` to a `k`-coskeletal `V` with the same lower matching diagrams,
constant on the `k`-truncation. If its edge at `[k + 1]` is an effective epimorphism, then so
is its edge at every `[m]`: below `[k + 1]` it is an identity, and from `[k + 1]` on it is a
composition of finitely many pullbacks of the edge at `[k + 1]`. -/
theorem isEffectiveEpimorphism_cylinderEdgeAt {X : SSet.{u}} [X.Quasicategory]
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hCech : ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b),
      ∃ W : AugmentedSimplicialObjectIn X, IsCechNerveOf W e)
    (hPush : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ X.op,
      ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ X.op,
        simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q)
    {k : ℕ} {U V : SimplexIndex.{u} ⟶ X} (hU : IsCoskeletal (k + 1) U) (hV : IsCoskeletal k V)
    (hLower : ∀ l, sliceDiagram k l U = sliceDiagram k l V)
    (T : SimplexIndex.{u} ⊗ I ⟶ X)
    (hT : let i := nerveMap (raisedFunctor.{u} (SimplexCategory.Truncated.inclusion k)).op
      (i ▷ I) ≫ T = fst _ I ≫ i ≫ U)
    (hT₀ : coneEndMap SimplexIndex.{u} 0 ≫ T = U) (hT₁ : coneEndMap SimplexIndex.{u} 1 ≫ T = V)
    (hUnit : ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b), e.edge = cylinderEdgeAt T k (k + 1) →
      IsEffectiveEpimorphism e)
    (m : ℕ) {a b : X _⦋0⦌} (e : SSet.Edge a b) (he : e.edge = cylinderEdgeAt T k m) :
    IsEffectiveEpimorphism e := by
  rcases le_or_gt m k with hm | hm
  · exact isEffectiveEpimorphism_cylinderEdgeAt_of_le hm T hT e he
  let : Fintype (TopFace k m) := Fintype.ofFinite _
  obtain ⟨f⟩ := exists_topFace hm
  exact isEffectiveEpimorphism_cylinderEdgeAt_of_nonempty hUniv hColim hCech hPush hU hV hLower
    Finset.univ Finset.mem_univ (Finset.ne_empty_of_mem (Finset.mem_univ f)) T hT hT₀ hT₁ hUnit e
    he

end

end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
