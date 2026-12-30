module

import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
public import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
public import HigherToposTheory.Chapter6.GiraudCoequalizer
public import HigherToposTheory.Chapter6.GiraudRepresentableLimits
public import HigherToposTheory.Chapter6.PresheafGiraudPointwise
public import HigherToposTheory.Chapter6.GiraudDisjointnessUniverse
public import HigherToposTheory.Chapter6.GiraudEffectivenessUniverse
public import HigherToposTheory.Chapter6.LeftExactLocalizations.TerminalCriterion
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Left exactness from the Giraud axioms

The finite-limit test, density reductions, and small-colimit closure of
[HTT Proposition 6.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=580)
are assembled at the original presheaf-value and smallness bound.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

open GroupoidResolution DisjointCoproductPullback

set_option backward.isDefEq.respectTransparency false in
private theorem exists_isInfinityColimit_of_admitsSmallColimits
    {C K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    (h : PresheafAmbient.AdmitsSmallColimits.{u,v} C) (d : K ⟶ C) :
    ∃ c, IsInfinityColimit d c := by
  obtain ⟨q, hq, hc⟩ := h d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hc

private theorem admitsPushouts_of_admitsSmallColimits {C : SSet.{v}}
    (h : PresheafAmbient.AdmitsSmallColimits.{u,v} C) : AdmitsPushouts C := by
  let : (Λ[2, 0] : SSet.{v}).Finite := SSet.finite_of_mono (SSet.horn 2 (0 : Fin 3)).ι
  intro p
  let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{v}) := fun _ ↦ inferInstance
  exact h p

private theorem small_nerve_discrete (I : Type v) [Small.{u} I] :
    FunctorToTypes.Small.{u} (nerve (Discrete I)) := by
  rintro ⟨⟨n⟩⟩
  change Small.{u} (ComposableArrows (Discrete I) n)
  apply small_of_injective (f := fun f : ComposableArrows (Discrete I) n ↦ (f.obj 0).as)
  intro f g h
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  have hf := Discrete.eq_of_hom (f.map (homOfLE (Fin.zero_le i)))
  have hg := Discrete.eq_of_hom (g.map (homOfLE (Fin.zero_le i)))
  exact Discrete.ext (hf.symm.trans (h.trans hg))

set_option backward.isDefEq.respectTransparency false in
private theorem isFinal_iff_isLimitDiagram_empty {C : SSet.{v}} (x : C _⦋0⦌) :
    IsFinal C x ↔ IsLimitDiagram (SSet.const (X := simplicialLeftCone (⊥_ SSet.{v})) x) := by
  let O := SSet.opFunctor.{v}
  let : PreservesColimits O := SSet.opEquivalence.toAdjunction.leftAdjoint_preservesColimits
  have hE : Limits.IsInitial (O.obj (⊥_ SSet.{v})) := Limits.IsInitial.isInitialObj O _ initialIsInitial
  rw [isFinal_iff_isInitial_op, isLimitDiagram_iff_isColimitDiagram_opposite]
  rw [isColimitDiagram_iff_isInitial_of_isInitial hE]
  have hC : oppositeLimitConeDiagram (SSet.const (X := simplicialLeftCone (⊥_ SSet.{v})) x) =
      SSet.const (opObjEquiv.symm x) := by
    unfold oppositeLimitConeDiagram
    have he : O.map (SSet.const (X := simplicialLeftCone (⊥_ SSet.{v})) x) =
        SSet.const (opObjEquiv.symm x) := rfl
    rw [he, SSet.comp_const]
  rw [hC, SSet.comp_const, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
private theorem squareCospan_vertices (k : (Λ[2, 2] : SSet.{v}) _⦋0⦌) :
    ∃ i j : Fin 2, (i = 1 ∨ j = 1) ∧
      productSquareCospan.app (op ⦋0⦌) k = squareShapeVertex i j := by
  obtain ⟨y, hy⟩ := k
  obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  have hedge (leg : (Δ[1] : SSet.{v}) ⟶ (Λ[2, 2] : SSet.{v})) (j : Fin 2)
      (hj : leg.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = ⟨stdSimplex.obj₀Equiv.symm l, hy⟩)
      (a b : Fin 2) (hab : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
        leg ≫ productSquareCospan = SSet.const (squareShapeVertex a b)) :
      productSquareCospan.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm l, hy⟩ = squareShapeVertex a b := by
    rw [← hj]
    simp only [SSet.const_comp] at hab
    have hv := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) hab
    simpa only [SSet.yonedaEquiv_const, NatTrans.comp_app, ConcreteCategory.comp_apply] using hv
  fin_cases l
  · refine ⟨0, 1, Or.inr rfl, hedge SSet.horn₂₂.ι₀₂ 0 rfl 0 1 ?_⟩
    rw [productSquareCospan_first]
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    exact DFunLike.ext _ _ (fun i ↦ by fin_cases i; rfl)
  · refine ⟨1, 0, Or.inl rfl, hedge SSet.horn₂₂.ι₁₂ 0 rfl 1 0 ?_⟩
    rw [productSquareCospan_second]
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    exact DFunLike.ext _ _ (fun i ↦ by fin_cases i; rfl)
  · refine ⟨1, 1, Or.inl rfl, hedge SSet.horn₂₂.ι₀₂ 1 rfl 1 1 ?_⟩
    rw [productSquareCospan_first]
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    exact DFunLike.ext _ _ (fun i ↦ by fin_cases i; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem PresheafAmbient.isLeftExactAt_yoneda_of_giraud {A : SSet.{u}} [A.Quasicategory]
    {X : SSet.{max (u+1) w}} [X.Quasicategory]
    (hA : AdmitsFiniteColimits A.op)
    (L : presheaves.{u,w} A ⟶ X) (hL : PreservesSmallColimits.{u} L)
    (hC : HasSmallUniversalColimits.{max (u+1) w,u} (presheaves.{u,w} A))
    (hX : HasSmallUniversalColimits.{max (u+1) w,u} X)
    (hYon : IsLeftExact (yoneda.{u,w} A ≫ L))
    (a : (ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj A)) _⦋0⦌) :
    IsLeftExactAt L ((yoneda.{u,w} A).app (op ⦋0⦌) a) := by
  apply isLeftExactAt_of_smallDensityCones (yoneda.{u,w} A) (hasSmallDensityCones_ambientYoneda A)
    (presheaves_admitsSmallColimits.{u, w} A) L hL hC hX
  intro σ hσ hAt hLeft hRight
  let K : SSet.{max (u+1) w} := Λ[2, 2]
  let : K.Finite := SSet.finite_of_mono (SSet.horn 2 (2 : Fin 3)).ι
  let q : simplicialLeftCone K ⟶ presheaves.{u,w} A := cospanConeProductIso.hom ≫ σ
  have hp : IsLimitDiagram q := (isPullbackSquare_iff_isLimitDiagram_cospan σ).1 hσ
  have hi := preserves_limitDiagram_on_yoneda hA L hYon q hp (by
    intro k
    have hb : simplicialLeftConeDiagram.app K ≫ q = productSquareCospan ≫ σ := by
      change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ (cospanConeProductIso.hom ≫ σ) = _
      rw [← Category.assoc, productSquareCospan_eq]
    rw [hb]
    obtain ⟨i, j, hij, hk⟩ := squareCospan_vertices k
    change σ.app (op ⦋0⦌) (productSquareCospan.app (op ⦋0⦌) k) ∈ _
    rw [hk]
    fin_cases i <;> fin_cases j
    · cases hij <;> contradiction
    · exact hLeft
    · exact hRight
    · exact ⟨a, hAt.symm⟩)
  apply (isPullbackSquare_iff_isLimitDiagram_cospan (σ ≫ L)).2
  rwa [Category.assoc] at hi

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-value Giraud assembly. The source hypotheses are the three
properties supplied by the spaces model, carried to the actual presheaves. -/
theorem PresheafAmbient.isLeftExact_of_yoneda_of_sourceGiraud {A : SSet.{u}} [A.Quasicategory]
    {X : SSet.{max (u+1) w}} [X.Quasicategory]
    (hA : AdmitsFiniteColimits A.op)
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u+1) w,u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (hUnivC : HasSmallUniversalColimits.{max (u+1) w,u} (presheaves.{u,w} A))
    (hDisC : HasDisjointCoproducts (presheaves.{u,w} A))
    (hEffC : ∀ U : SimplicialObjectIn (presheaves.{u,w} A), IsGroupoidObject U → IsEffectiveGroupoid U)
    (L : presheaves.{u,w} A ⟶ X) (hL : PreservesSmallColimits.{u} L)
    (hYon : IsLeftExact (yoneda.{u,w} A ≫ L)) : IsLeftExact L := by
  let C := presheaves.{u,w} A
  let hColC : AdmitsSmallColimits.{u} C := presheaves_admitsSmallColimits.{u, w} A
  have hFin : AdmitsFiniteColimits C.op := by
    apply (admitsFiniteColimits_iff_exists_isInfinityColimit C.op).2
    intro K hK d
    apply (hasKappaSmallLimits_iff_op_hasKappaSmallColimits C Cardinal.aleph0.{max (u+1) w}).1 ?_
      ((isKappaSmall_aleph0_iff K).2 hK) d
    intro J hJ p
    let : J.Finite := (isKappaSmall_aleph0_iff J).1 hJ
    let : FunctorToTypes.Small.{u} J := fun _ ↦ inferInstance
    obtain ⟨c, hc, hl⟩ := PresheafAmbient.exists_limitDiagram A p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩,
      (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hl
  have hAll (z : C _⦋0⦌) : IsLeftExactAt L z := by
    apply isLeftExactAt_of_smallDensityCones_and_colimitClosure (yoneda.{u,w} A)
      (hasSmallDensityCones_ambientYoneda A) hColC L (isLeftExactAt_yoneda_of_giraud hA L hL hUnivC hUnivX hYon) _ _ z
    · exact stableUnderCoequalizers_of_smallDensityCones (yoneda.{u,w} A) (hasSmallDensityCones_ambientYoneda A)
        hColC (isCompletelyCompact_yoneda A) L hL hUnivC hUnivX (hasZeroTruncationLimits A) hEffC hEffX
    · intro I hI
      let : Small.{u} I := hI
      let : FunctorToTypes.Small.{u} (nerve (Discrete I)) := small_nerve_discrete I
      apply stableUnderColimitsOfShape_of_cones
      intro q z hq hz hg
      exact isLeftExactAt_coproduct_of_smallDensityCones (yoneda.{u,w} A) (hasSmallDensityCones_ambientYoneda A)
        hColC (isCompletelyCompact_yoneda A) L hL hUnivC hUnivX
        (exists_isInfinityColimit_of_admitsSmallColimits hColC)
        (exists_isInfinityColimit_of_admitsSmallColimits hColX)
        (hasInitialObject_of_admitsSmallColimits hColC) (hasInitialObject_of_admitsSmallColimits hColX)
        (admitsPushouts_of_admitsSmallColimits hColC) (admitsPushouts_of_admitsSmallColimits hColX)
        hDisC hDisX q hq z hz hg
  refine isLeftExact_of_preservesFinalObjects_and_pullbackSquares hFin ?_ ?_
  · intro x hx
    let K := (⊥_ SSet.{max (u+1) w})
    let : K.Finite := inferInstance
    have h := preserves_limitDiagram_on_yoneda hA L hYon (SSet.const (X := simplicialLeftCone K) x)
      ((isFinal_iff_isLimitDiagram_empty x).1 hx)
      (fun k ↦ (PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type (max (u+1) w)))).app _ k)))
    rw [SSet.const_comp] at h
    exact (isFinal_iff_isLimitDiagram_empty _).2 h
  · intro σ hσ
    exact (isLeftExactAt_iff_isPullbackSquare _ _).1 (hAll (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))
      σ hσ rfl

/-- At fixed presheaf value universe, disjointness and effectiveness in the
original ambient source complete the Giraud proof for the supplied map. -/
theorem PresheafAmbient.isLeftExact_of_yoneda_of_disjoint_effective_source
    {B : SSet.{u}} [B.Quasicategory] {X : SSet.{max (u+1) w}} [X.Quasicategory]
    (hB : AdmitsFiniteColimits B.op)
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u+1) w,u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (hDisC : HasDisjointCoproducts (presheaves.{u,w} B))
    (hEffC : ∀ U : SimplicialObjectIn (presheaves.{u,w} B), IsGroupoidObject U → IsEffectiveGroupoid U)
    (L : presheaves.{u,w} B ⟶ X) (hL : PreservesSmallColimits.{u} L)
    (hYon : IsLeftExact (yoneda.{u,w} B ≫ L)) : IsLeftExact L :=
  isLeftExact_of_yoneda_of_sourceGiraud hB hColX hUnivX hDisX hEffX
    (presheaves_hasSmallUniversalColimits.{u, w} B)
    hDisC hEffC L hL hYon

/-- For the common ambient, the two remaining source properties can be
tested on the fixed original value category. -/
theorem PresheafAmbient.isLeftExact_of_yoneda_of_liftedSpaces
    {B : SSet.{u}} [B.Quasicategory] {X : SSet.{max (u+1) w}} [X.Quasicategory]
    (hB : AdmitsFiniteColimits B.op)
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u+1) w,u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (hDis : HasDisjointCoproducts (ambientLift.{u,w}.obj spaces.{u}))
    (hEff : ∀ U : SimplicialObjectIn (ambientLift.{u,w}.obj spaces.{u}),
      IsGroupoidObject U → IsEffectiveGroupoid U)
    (L : presheaves.{u,w} B ⟶ X) (hL : PreservesSmallColimits.{u} L)
    (hYon : IsLeftExact (yoneda.{u,w} B ≫ L)) : IsLeftExact L :=
  isLeftExact_of_yoneda_of_disjoint_effective_source hB hColX hUnivX hDisX hEffX
    (hasDisjointCoproducts_of_liftedSpaces B hDis) (isEffectiveGroupoid_of_liftedSpaces B hEff)
    L hL hYon

/-- At fixed value and shape bound, the ambient Giraud assembly uses
effectiveness of groupoids in the lifted original spaces. -/
theorem PresheafAmbient.isLeftExact_of_yoneda_of_effective_liftedSpaces
    {B : SSet.{u}} [B.Quasicategory] {X : SSet.{max (u+1) w}} [X.Quasicategory]
    (hB : AdmitsFiniteColimits B.op)
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u+1) w,u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (hEff : ∀ U : SimplicialObjectIn (ambientLift.{u,w}.obj spaces.{u}),
      IsGroupoidObject U → IsEffectiveGroupoid U)
    (L : presheaves.{u,w} B ⟶ X) (hL : PreservesSmallColimits.{u} L)
    (hYon : IsLeftExact (yoneda.{u,w} B ≫ L)) : IsLeftExact L :=
  isLeftExact_of_yoneda_of_liftedSpaces hB hColX hUnivX hDisX hEffX
    (hasDisjointCoproducts_ulift spaces_hasDisjointCoproducts_original) hEff L hL hYon

/-- Coproducts of the original fixed-value ambient presheaves are disjoint. -/
theorem PresheafAmbient.hasDisjointCoproducts (B : SSet.{u}) :
    HasDisjointCoproducts (presheaves.{u,w} B) :=
  hasDisjointCoproducts_of_liftedSpaces B
    (hasDisjointCoproducts_ulift spaces_hasDisjointCoproducts_original)

/-- Groupoid objects of the original fixed-value ambient presheaves are effective. -/
theorem PresheafAmbient.isEffectiveGroupoid (B : SSet.{u})
    (U : SimplicialObjectIn (presheaves.{u,w} B)) (hU : IsGroupoidObject U) : IsEffectiveGroupoid U :=
  isEffectiveGroupoid_of_liftedSpaces B isEffectiveGroupoid_ambientLift_spaces U hU

/-- HTT Proposition 6.1.5.2 for the original presheaf values and small-colimit
bound in a common ambient universe. The proof uses the small-colimit
existence consequence of presentability. -/
theorem PresheafAmbient.isLeftExact_of_yoneda_giraud
    {B : SSet.{u}} [B.Quasicategory] {X : SSet.{max (u+1) w}} [X.Quasicategory]
    (hB : AdmitsFiniteColimits B.op)
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u+1) w,u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (L : presheaves.{u,w} B ⟶ X) (hL : PreservesSmallColimits.{u} L)
    (hYon : IsLeftExact (yoneda.{u,w} B ≫ L)) : IsLeftExact L :=
  isLeftExact_of_yoneda_of_disjoint_effective_source hB hColX hUnivX hDisX hEffX
    (hasDisjointCoproducts B) (isEffectiveGroupoid B) L hL hYon

/-- HTT Proposition 6.1.5.2 in the native ambient universe. From
presentability only the original small-colimit existence is used. -/
theorem PresheafAmbient.isLeftExact_of_yoneda_native
    {B : SSet.{u}} [B.Quasicategory] {X : SSet.{u+1}} [X.Quasicategory]
    (hB : AdmitsFiniteColimits B.op)
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{u+1,u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (L : presheaves.{u,0} B ⟶ X) (hL : PreservesSmallColimits.{u} L)
    (hYon : IsLeftExact (yoneda.{u,0} B ≫ L)) : IsLeftExact L :=
  isLeftExact_of_yoneda_of_disjoint_effective_source hB hColX hUnivX hDisX hEffX
    (hasDisjointCoproducts_native B) (isEffectiveGroupoid_native B) L hL hYon

end HigherToposTheory
