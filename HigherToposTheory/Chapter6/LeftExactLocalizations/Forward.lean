module

public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.RightExactColimits
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import HigherToposTheory.Chapter6.SquareShapeCharts
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all LeanFormalizations.Quasicategories.CoherentSquareShapes
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import all LeanFormalizations.Quasicategories.SimplicialJoin


/-!
# Finite limit and arrow-class reductions for HTT Proposition 6.2.1.1

The exactness comparison uses the opposite of the actual joined cone. The
arrow-class implication uses target evaluation on the transposed image of the
supplied square.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint
  isPushout_cospanCone cospanConeTriangle invStruct_iff_isCartesianEdge_and_invStruct_map)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private theorem finite_op {K : SSet.{u}} [K.Finite] : K.op.Finite :=
  ⟨Finite.of_injective _ (SSet.N.opEquiv (X := K)).injective⟩

private theorem kappaClosed_aleph0_of_admitsFiniteColimits {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteColimits X) : IsKappaClosed X Cardinal.aleph0.{u} := by
  refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
  intro K hK p
  let : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
  exact (admitsFiniteColimits_iff_exists_isInfinityColimit X).1 hX K p

theorem admitsFiniteColimits_op_iff_exists_isInfinityLimit {X : SSet.{u}} :
    AdmitsFiniteColimits X.op ↔
      ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ X), ∃ c, IsInfinityLimit p c := by
  rw [admitsFiniteColimits_iff_exists_isInfinityColimit]
  let small (K : SSet.{u}) := LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K
  have h := hasKappaSmallLimits_iff_op_hasKappaSmallColimits X Cardinal.aleph0.{u}
  constructor
  · intro hc K hK p
    exact h.2 (fun {K} hK p ↦ letI := (small K).1 hK; hc K p) ((small K).2 hK) p
  · intro hl K hK p
    exact h.1 (fun {K} hK p ↦ letI := (small K).1 hK; hl K p) ((small K).2 hK) p

set_option backward.isDefEq.respectTransparency false in
theorem isLeftExact_iff_preservesFiniteLimitDiagrams
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (hX : AdmitsFiniteColimits X.op) (L : X ⟶ Y) :
    IsLeftExact L ↔ ∀ (K : SSet.{u}) [K.Finite]
      (q : simplicialJoin Δ[0] K ⟶ X), IsLimitDiagram q → IsLimitDiagram (q ≫ L) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  rw [show IsLeftExact L ↔ IsRightExact (opFunctor.map L) from
    isKappaLeftExact_iff_op L Cardinal.aleph0.{u}, isRightExact_iff_preservesFiniteColimits
    (kappaClosed_aleph0_of_admitsFiniteColimits hX)]
  constructor
  · intro h K _ q hq
    let : K.op.Finite := finite_op
    apply (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ L)).2
    have he : oppositeLimitConeDiagram (q ≫ L) =
        oppositeLimitConeDiagram q ≫ opFunctor.map L := by
      unfold oppositeLimitConeDiagram
      exact (congrArg ((simplicialLeftConeOpIso K).inv ≫ ·) (opFunctor.map_comp q L)).trans
        (Category.assoc _ _ _).symm
    change IsColimitDiagram (K := K.op) (oppositeLimitConeDiagram (q ≫ L))
    rw [he]
    exact h (K := K.op) inferInstance ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)
  · intro h K hK c hc
    let : K.Finite := hK
    let : K.op.Finite := finite_op
    let eX := SSet.opFunctorCompOpFunctorIso.app X
    let eY := SSet.opFunctorCompOpFunctorIso.app Y
    let q := (opUnderJoin0Iso K).inv ≫ opFunctor.map c
    have hq : IsLimitDiagram q := (isColimitDiagram_iff_isLimitDiagram_op c).1 hc
    have hq' := h K.op (q ≫ eX.hom) ((isLimitDiagram_iff_postcomp_iso q eX).1 hq)
    apply (isColimitDiagram_iff_isLimitDiagram_op _).2
    rw [Functor.map_comp, ← Category.assoc]
    change IsLimitDiagram (q ≫ opFunctor.map (opFunctor.map L))
    apply (isLimitDiagram_iff_postcomp_iso _ eY).2
    rw [Category.assoc, show opFunctor.map (opFunctor.map L) ≫ eY.hom = eX.hom ≫ L
      from SSet.opFunctorCompOpFunctorIso.hom.naturality L, ← Category.assoc]
    exact hq'


private abbrev I := (Δ[1] : SSet.{u})

private def horn22Flip : (Λ[2, 2] : SSet.{u}) ≅ Λ[2, 2] :=
  SSet.horn₂₂.isPushout.flip.isoIsPushout _ _ SSet.horn₂₂.isPushout

private theorem horn22Flip_leg0 :
    SSet.horn₂₂.ι₀₂ ≫ horn22Flip.{u}.hom = SSet.horn₂₂.ι₁₂ :=
  SSet.horn₂₂.isPushout.flip.inr_isoIsPushout_hom _ _ SSet.horn₂₂.isPushout

private theorem horn22Flip_leg1 :
    SSet.horn₂₂.ι₁₂ ≫ horn22Flip.{u}.hom = SSet.horn₂₂.ι₀₂ :=
  SSet.horn₂₂.isPushout.flip.inl_isoIsPushout_hom _ _ SSet.horn₂₂.isPushout

set_option backward.isDefEq.respectTransparency false in
private theorem cospanTriangle_flip (l : I.{u} ⟶ (Λ[2, 2] : SSet.{u})) :
    cospanConeTriangle l ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ horn22Flip.hom) =
      cospanConeTriangle (l ≫ horn22Flip.hom) := by
  let F := LeanFormalizations.Quasicategories.simplicialJoinUnderLeft (Δ[0] : SSet.{u}) ⋙ Under.forget Δ[0]
  change ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫ F.map l) ≫ F.map horn22Flip.hom =
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫ F.map (l ≫ horn22Flip.hom)
  rw [F.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem cospanConeProductIso_flip :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ horn22Flip.{u}.hom) ≫ cospanConeProductIso.hom =
      cospanConeProductIso.hom ≫ (β_ I.{u} I.{u}).hom := by
  apply isPushout_cospanCone.hom_ext
  · rw [← Category.assoc, cospanTriangle_flip, horn22Flip_leg0, cospanConeProductIso_triangleOne,
      ← Category.assoc, cospanConeProductIso_triangleZero]
    apply yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro i
    fin_cases i <;> rfl
  · rw [← Category.assoc, cospanTriangle_flip, horn22Flip_leg1, cospanConeProductIso_triangleZero,
      ← Category.assoc, cospanConeProductIso_triangleOne]
    apply yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro i
    fin_cases i <;> rfl

private theorem arrowClassEdge_eq {X : SSet.{u}} (F : I.{u} ⟶ (ihom I).obj X)
    (i : Fin 2) :
    arrowVertexEquiv X (yonedaEquiv (stdSimplex.δ i ≫ F)) =
      CartesianMonoidalCategory.lift (𝟙 I.{u})
        (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ uncurry F := by
  let point : (𝟙_ SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from _
  have hp : point.app (op ⦋0⦌) PUnit.unit = yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm)
  have h :
      (unitHomEquiv _).symm (yonedaEquiv (stdSimplex.δ i ≫ F)) =
        point ≫ stdSimplex.δ i ≫ F := by
    apply (unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change _ = (stdSimplex.δ i ≫ F).app (op ⦋0⦌) (point.app (op ⦋0⦌) PUnit.unit)
    rw [hp, ← SSet.yonedaEquiv_comp, Category.id_comp]
  change uncurry' ((unitHomEquiv _).symm (yonedaEquiv (stdSimplex.δ i ≫ F))) = _
  rw [h, uncurry', uncurry_natural_left, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [Category.assoc]
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd]
    have hi : stdSimplex.δ i =
        SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      fin_cases i
      · exact SSet.stdSimplex.δ_zero_eq_const
      · exact SSet.stdSimplex.δ_one_eq_const
    rw [hi, SSet.comp_const, SSet.comp_const, SSet.comp_const]

/-- The original edges whose images under a simplicial map admit inverse structures. -/
def invertedArrows {X Y : SSet.{u}} (L : X ⟶ Y) : Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  { f | Nonempty (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).InvStruct }

set_option backward.isDefEq.respectTransparency false in
private theorem invertedArrows_stable_of_preserves_cospan {X Y : SSet.{u}} [Y.Quasicategory]
    {L : X ⟶ Y}
    (hL : ∀ q : simplicialJoin Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ X,
      IsLimitDiagram q → IsLimitDiagram (q ≫ L)) :
    IsPullbackStableArrowClass (invertedArrows L) := by
  intro F hF hf
  let square := uncurry F
  let transposed := curry ((β_ I.{u} I.{u}).hom ≫ square ≫ L)
  have hc : IsLimitDiagram (arrowCoherentSquare transposed) := by
    have h := (isLimitDiagram_iff_of_iso horn22Flip (arrowCoherentSquare F ≫ L)).1 (hL _ hF)
    have h' : IsLimitDiagram ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 Δ[0] ×ₘ horn22Flip.hom) ≫ cospanConeProductIso.hom) ≫
          (β_ I.{u} I.{u}).hom ≫ square ≫ L) := by
      simpa only [arrowCoherentSquare_eq, square, Category.assoc, HigherToposTheory.simplicialJoinBifunctor] using h
    rw [cospanConeProductIso_flip] at h'
    rw [arrowCoherentSquare_eq, uncurry_curry]
    simpa only [square, Category.assoc] using h'
  let p := arrowEndpoint Y 1
  let : SSet.InnerFibration p := arrowTarget_innerFibration
  let e := Edge.mk' (SSet.yonedaEquiv transposed)
  have hcart : LeanFormalizations.Quasicategories.IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge) := by
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, ← isCartesianEdge_iff_shared]
    exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram transposed).2 hc
  have hside (i : Fin 2) : transposed ≫ arrowEndpoint Y i.rev =
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ i ≫ F)) ≫ L := by
    rw [arrowClassEdge_eq, Category.assoc, curry_arrowEndpoint, ← Category.assoc]
    congr 1
  change Nonempty (Edge.mk' (SSet.yonedaEquiv
    (arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ F)) ≫ L))).InvStruct at hf
  change Nonempty (Edge.mk' (SSet.yonedaEquiv
    (arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ F)) ≫ L))).InvStruct
  obtain ⟨hf⟩ := hf
  have hbase : Nonempty (e.map p).InvStruct := by
    refine ⟨hf.ofEq ?_⟩
    rw [Edge.mk'_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, ← hside 0]
    rfl
  obtain ⟨he⟩ := (invStruct_iff_isCartesianEdge_and_invStruct_map p e).2 ⟨hcart, hbase⟩
  refine ⟨(he.map (arrowEndpoint Y 0)).ofEq ?_⟩
  rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, ← hside 1]
  rfl


/-- `horn22LeftConeIsoSquare` is `cospanConeProductIso` followed by the swap of the two coordinates.
This is `horn22LeftConeIsoSquare_hom_eq` of `Chapter6/SquareShapeCharts`; the name is kept for
the modules that use it through `import all`. -/
private theorem pullbackChart :
    horn22LeftConeIsoSquare.{u}.hom =
      cospanConeProductIso.hom ≫ (β_ I.{u} I.{u}).hom :=
  horn22LeftConeIsoSquare_hom_eq


set_option backward.isDefEq.respectTransparency false in
/-- Pullback stability tests the two original columns of the Book product square. -/
theorem isPullbackStable_invertedArrows_iff {X Y : SSet.{u}} (L : X ⟶ Y) :
    IsPullbackStableArrowClass (invertedArrows L) ↔
      ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsPullbackSquare σ →
        SSet.ι₁ ≫ σ ∈ invertedArrows L → SSet.ι₀ ≫ σ ∈ invertedArrows L := by
  have hchart (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
      IsPullbackSquare (uncurry F) ↔ IsLimitDiagram (arrowCoherentSquare F) := by
    rw [IsPullbackSquare, pullbackChart, Category.assoc, ← arrowCoherentSquare_eq]
  have h₀ (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) =
        SSet.ι₀ ≫ uncurry F := arrowClassEdge_eq F 1
  have h₁ (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) :
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
        SSet.ι₁ ≫ uncurry F := arrowClassEdge_eq F 0
  constructor
  · intro h σ hσ hf
    let F := curry σ
    have hF : uncurry F = σ := uncurry_curry σ
    rw [← hF] at hσ hf ⊢
    rw [← h₁ F] at hf
    rw [← h₀ F]
    exact h F ((hchart F).1 hσ) hf
  · intro h F hF hf
    rw [h₀ F]
    rw [h₁ F] at hf
    exact h (uncurry F) ((hchart F).2 hF) hf

/-- Left exactness implies pullback stability of the actual inverted edges. -/
theorem IsLeftExact.isPullbackStable_invertedArrows {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} (hL : IsLeftExact L)
    (hX : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ X), ∃ c, IsInfinityLimit p c) :
    IsPullbackStableArrowClass (invertedArrows L) :=
  invertedArrows_stable_of_preserves_cospan fun q hq ↦
    (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 hX) L).1 hL (Λ[2, 2] : SSet.{u}) q hq

end

end HigherToposTheory
