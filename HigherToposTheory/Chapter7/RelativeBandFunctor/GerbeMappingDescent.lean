module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import HigherToposTheory.Chapter7.ClosedComplementSubtopos

/-! # Descent of maps from banded gerbes (HTT Theorem 7.2.2.26) -/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible rightMappingSpace
open HigherToposTheory.GerbeCohomologyClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

-- Lift the whole augmented diagram with prescribed apex. Every simplicial degree
-- maps to degree zero, hence its source is a further base change of the first lift.
private theorem mappingSpace_of_cechLift {E X : SSet.{u}} [E.Quasicategory]
    {p : E ⟶ X} (hp : IsRightFibration p) (f g : E _⦋0⦌)
    {a : X _⦋0⦌} (e : Edge a (p.app (op ⦋0⦌) f)) (he : IsEffectiveEpimorphism e)
    (hdesc : ∀ W : AugmentedSimplicialObjectIn E,
      W.app (op ⦋0⦌) augmentedEmptyVertex = f →
      IsCechNerveOf (W ≫ p) e → IsSimplicialResolution (W ≫ p) → IsSimplicialResolution W)
    (hloc : ∀ {w : E _⦋0⦌} (b : Edge w f), (b.map p).edge = e.edge →
      ∀ {z : E _⦋0⦌}, Edge z w → IsWeaklyContractible (leftMappingSpace z g)) :
    IsWeaklyContractible (leftMappingSpace f g) := by
  obtain ⟨V, hV, hr⟩ := he
  obtain ⟨l, hl, hlp⟩ := exists_lift_rightCone_of_isRightFibration hp
    (augmentedSimplicialObjectConeEquiv X V) f (by
      rw [← hV.augmentation, ← SSet.const_comp]
      exact augmentedSimplicialObjectConeEquiv_inr V)
  let W := (augmentedSimplicialObjectConeEquiv E).symm l
  have hw : augmentedSimplicialObjectConeEquiv E W = l := Equiv.apply_symm_apply _ _
  have hwp : W ≫ p = V := by
    apply (augmentedSimplicialObjectConeEquiv X).injective
    rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc,
      ← augmentedSimplicialObjectConeEquiv_apply, hw]
    exact hlp
  have ha : W.app (op ⦋0⦌) augmentedEmptyVertex = f := by
    have h : (SSet.const augmentedEmptyVertex : (Δ[0] : SSet.{u}) ⟶ _) ≫ W = SSet.const f :=
      (augmentedSimplicialObjectConeEquiv_inr W).symm.trans (hw ▸ hl)
    rw [SSet.const_comp] at h
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  have hW := hdesc W ha (hwp.symm ▸ hV) (hwp.symm ▸ hr)
  have hb : W.forget.app (op ⦋0⦌) (CechTruncation.degreeVertex 0) =
      W.app (op ⦋0⦌) (augmentedSimplexVertex 0) := by
    have h := CechTruncation.const_degreeVertex_zero_comp_forget W
    rw [AugmentedSimplicialObjectIn.forget_degree] at h
    change _ = (SSet.const (augmentedSimplexVertex 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ W at h
    rw [SSet.const_comp, SSet.const_comp] at h
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  let b : Edge (W.forget.app (op ⦋0⦌) (CechTruncation.degreeVertex 0)) f :=
    ⟨W.app (op ⦋1⦌) augmentationEdge, by
      rw [hb, ← augmentationEdge_δ_one]
      exact ConcreteCategory.congr_hom (W.naturality (SimplexCategory.δ (1 : Fin 2)).op).symm _,
      by
      rw [← ha, ← augmentationEdge_δ_zero]
      exact ConcreteCategory.congr_hom (W.naturality (SimplexCategory.δ (0 : Fin 2)).op).symm _⟩
  have hbe : (b.map p).edge = e.edge := by
    change (W ≫ p).app (op ⦋1⦌) augmentationEdge = _
    rw [hwp, hV.2]
  have hc := ClosedComplementSubtopos.isWeaklyContractible_leftMappingSpace_of_colimitDiagram
    (augmentedSimplicialObjectConeEquiv E W) hW g (by
      intro k
      change IsWeaklyContractible (leftMappingSpace
        ((simplicialJoinInl _ _ ≫ augmentedSimplicialObjectConeEquiv E W).app _ k) g)
      rw [augmentedSimplicialObjectConeEquiv_inl]
      exact hloc b hbe ((CechTruncation.nonempty_edge_degreeVertex_zero k).some.map W.forget))
  rw [hw] at hc
  have hapex := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  have hconst : (SSet.const f : (Δ[0] : SSet.{u}) ⟶ E).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = f := by
    simp [SSet.const_app, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
  replace hapex := hapex.trans hconst
  exact (congrArg (fun x ↦ IsWeaklyContractible (leftMappingSpace x g)) hapex).mp hc

open LowDegreeNonabelianCohomologyDim
open SSet.HomotopyCategory (homMk)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A factorization through the total space gives a section of the pullback. -/
private theorem section_of_factorization
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {f w z : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌}
    (b : Edge w f) (a : Edge z w)
    (hb : (b.map (unbandedGerbesTarget X n)).edge =
      (overVertexEdgeStruct _ (unbandedGerbeSliceVertex f)).edge) :
    Nonempty (Edge (overcategoryVertex (Edge.id ((unbandedGerbesTarget X n).app (op ⦋0⦌) z)))
      (unbandedGerbeSliceVertex z)) := by
  let p := unbandedGerbesTarget X n
  let v := unbandedGerbeSliceVertex f
  let e := overVertexEdgeStruct _ v
  let := (isRightFibration_unbandedGerbesTarget hX n).innerFibration
  let := quasicategory_of_innerFibration p
  obtain ⟨s, hs⟩ := exists_edge_of_homotopyCategory_hom (homMk a ≫ homMk b)
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (s.map p)
  have hx := (b.map p).src_eq.symm.trans ((congrArg _ hb).trans e.src_eq)
  have he : (b.map p).ofEq hx rfl = e := Edge.ext hb
  have hbe := LeanFormalizations.Quasicategories.homMk_ofEq (b.map p) hx rfl
  rw [he, eqToHom_refl, Category.comp_id] at hbe
  let ψ := homMk (a.map p) ≫ eqToHom (congrArg HomotopyCategory.mk hx)
  have hψ : 𝟙 _ ≫ homMk (s.map p) = ψ ≫ homMk e := by
    have h := congrArg (SSet.mapHomotopyCategory p).map hs
    rw [CategoryTheory.Functor.map_comp] at h
    unfold ψ
    rw [Category.id_comp, Category.assoc, hbe]
    exact h
  obtain ⟨d, hd, _⟩ := P.exists_hom_object v (𝟙 _) ψ hψ
  have hsec : Nonempty (Edge (overcategoryVertex (Edge.id (p.app (op ⦋0⦌) z)))
      (P.functor.app (op ⦋0⦌) v)) := by
    rw [← overcategoryVertex_overVertexEdgeStruct _ (P.functor.app (op ⦋0⦌) v)]
    exact (nonempty_edge_overcategoryVertex_iff_section _).2 ⟨d, hd⟩
  let : (sliceAt X (p.app (op ⦋0⦌) z)).Quasicategory := quasicategory_simplicialOvercategory _
  have := isIso_gerbeEdgeSliceMap hX s P
  obtain ⟨r, _⟩ := exists_edge_of_homotopyCategory_hom
    (homMk hsec.some ≫ inv (gerbeEdgeSliceMap s P))
  exact ⟨r⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Descent in the finality argument of HTT 7.2.2.26. It suffices to compute maps
from gerbes admitting a section, provided the projection reflects realizations
of lifts of the Čech nerve of the given source gerbe. The classifier is arbitrary
so the same reduction applies to group bands in degree one. -/
theorem isWeaklyContractible_bandedGerbeMappingSpace_of_cechDescent
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {B B_A : Type (u + 1)} [Category.{u + 1} B] [Category.{u + 1} B_A]
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B) (φ : B_A ⥤ B)
    (hp : IsRightFibration (bandedGerbesTarget n χ φ))
    (f g : (bandedGerbesPullback n χ φ) _⦋0⦌) :
    let U := pullback.fst χ (nerveMap φ)
    let p := bandedGerbesTarget n χ φ
    let e := overVertexEdgeStruct (p.app (op ⦋0⦌) f)
      (unbandedGerbeSliceVertex (U.app (op ⦋0⦌) f))
    (∀ W : AugmentedSimplicialObjectIn (bandedGerbesPullback n χ φ),
      W.app (op ⦋0⦌) augmentedEmptyVertex = f →
      IsCechNerveOf (W ≫ p) e → IsSimplicialResolution (W ≫ p) → IsSimplicialResolution W) →
    (∀ z : (bandedGerbesPullback n χ φ) _⦋0⦌,
      Nonempty (Edge (overcategoryVertex (Edge.id (p.app (op ⦋0⦌) z)))
        (unbandedGerbeSliceVertex (U.app (op ⦋0⦌) z))) →
      IsWeaklyContractible (leftMappingSpace z g)) →
    IsWeaklyContractible (leftMappingSpace f g) := by
  intro U p e hdesc hpointed
  have hv : IsGerbe n (overcategoryVertex e) := by
    unfold e
    rw [overcategoryVertex_overVertexEdgeStruct]
    exact isGerbe_unbandedGerbeSliceVertex hX _
  have he := (isNConnective_coe_iff e n).1 ((isGerbe_overcategoryVertex_iff hX e n).1 hv).2
  let := hp.innerFibration
  let := quasicategory_of_innerFibration p
  refine mappingSpace_of_cechLift hp f g e he.1 hdesc ?_
  intro w b hb z a
  exact hpointed z (section_of_factorization hX (b.map U) (a.map U) hb)

end HigherToposTheory.RelativeBandFunctor
