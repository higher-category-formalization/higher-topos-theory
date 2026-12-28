module

public import HigherToposTheory.Chapter7.RelativeBandFunctor
public import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
public import HigherToposTheory.Chapter7.AbelianSheafCohomology
public import HigherToposTheory.Chapter7.BandedGerbeBaseChange
public import HigherToposTheory.Chapter7.BandedGerbeMappingEquivalence
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import HigherToposTheory.Chapter6.InfinityConnectiveFiniteLimits

/-! # The product source of the positive-degree fixed-band gerbe comparison -/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.BandedGerbeLemma HigherToposTheory.BandedGerbeMappingEquivalence
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.PointedGroupEMDefinition
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

private theorem overcategoryVertex_eq_of_edge_eq
    {X : SSet.{u + 1}} {a b a' b' : X _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) (hb : b = b') :
    (hb ▸ overcategoryVertex e :
      (simplicialOvercategory (SSet.const b' : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) =
      overcategoryVertex e' := by
  have ha := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  subst a'
  subst b'
  exact congrArg overcategoryVertex (SSet.Edge.ext h)

set_option backward.isDefEq.respectTransparency false in
/-- A gerbe in the slice gives a vertex of `Gerb_n(X)` represented by its actual structure
arrow. The slice vertex is recovered after identifying the base. -/
theorem exists_unbandedGerbeOfSlice
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {S : X _⦋0⦌} {K : (sliceAt X S) _⦋0⦌} (hK : IsGerbe n K) :
    ∃ (f : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget X n).app (op ⦋0⦌) f = S),
      (hS ▸ unbandedGerbeSliceVertex f : (sliceAt X S) _⦋0⦌) = K ∧
      (unbandedGerbesIncl X n).app (op ⦋0⦌) f =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K := by
  let e := overVertexEdgeStruct S K
  let a := (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) K
  have ha : (arrowVertexEdge a).edge = e.edge := arrowVertexEdge_overcategoryArrow K
  have hrel : SSet.yonedaEquiv.symm e.edge ∈ relativeNGerbeArrows X n := by
    change IsRelativeNGerbe n (SSet.yonedaEquiv.symm e.edge)
    let e' := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))
    have he : e'.edge = e.edge := by simp [e']
    obtain ⟨htr, hconn⟩ := (isGerbe_overcategoryVertex_iff hX e n).1
      ((overcategoryVertex_overVertexEdgeStruct S K).symm ▸ hK)
    exact ⟨(isNConnective_iff_of_edge_eq he _).2 hconn,
      (isTruncatedMorphism_iff_of_edge_eq he).2 htr⟩
  let f := arrowClassPullbackVertex hrel
  have hf : (unbandedGerbesIncl X n).app (op ⦋0⦌) f = a := by
    apply (arrowVertexEquiv X).injective
    change arrowVertexEquiv X f.val.val = arrowVertexEquiv X a
    rw [arrowVertexEquiv_arrowClassPullbackVertex]
    exact SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, ← arrowVertexEdge_edge_eq, ha])
  have hS : (unbandedGerbesTarget X n).app (op ⦋0⦌) f = S := by
    change (arrowEndpoint X 1).app (op ⦋0⦌) ((unbandedGerbesIncl X n).app (op ⦋0⦌) f) = S
    rw [hf]
    exact overcategoryArrow_app_arrowEndpoint_one S K
  refine ⟨f, hS, ?_, hf⟩
  unfold unbandedGerbeSliceVertex
  rw [← overcategoryVertex_overVertexEdgeStruct S K]
  apply overcategoryVertex_eq_of_edge_eq
  exact (congrArg (fun v ↦ (arrowVertexEdge v).edge) hf).trans ha

set_option backward.isDefEq.respectTransparency false in
/-- The pointed inverse image of a gerbe gives a section of the specified product projection
over `S`. Its class is the inverse image of the original point, transported by the final-object
and product isomorphisms. The output vertex of `Gerb_n(X)` represents this literal projection. -/
theorem exists_trivialGerbeProductSource
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {t K S : X _⦋0⦌} (p : Edge t K) (ht : IsFinal X t) (hK : IsGerbe n K)
    (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const S) (SSet.const K))
    (hlim : IsLimitDiagram q)
    {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) S}
    {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) K}
    (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
    (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q) :
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ (s : Edge (overcategoryVertex (Edge.id S)) (overcategoryVertex p₁))
      (i : HomotopyCategory.mk (overcategoryVertex (Edge.id S)) ≅
        HomotopyCategory.mk (πS.inverseImage.app (op ⦋0⦌) t))
      (f : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget X n).app (op ⦋0⦌) f = S),
      homMk s = i.hom ≫ homMk (p.map πS.inverseImage) ≫
        (eqToIso (SSet.mapHomotopyCategory_obj_mk πS.inverseImage K)).inv ≫
        (sliceInverseImageConstantIso πS adjS hq hlim h₁ h₂).hom ∧
      (hS ▸ unbandedGerbeSliceVertex f : (sliceAt X S) _⦋0⦌) = overcategoryVertex p₁ ∧
      (unbandedGerbesIncl X n).app (op ⦋0⦌) f =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex p₁) := by
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let e := (eqToIso (SSet.mapHomotopyCategory_obj_mk πS.inverseImage K)).symm ≪≫
    sliceInverseImageConstantIso πS adjS hq hlim h₁ h₂
  let i := (((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_overcategoryVertex_id S)).isTerminal_homotopyCategory.some).uniqueUpToIso
    (((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_inverseImage πS ht)).isTerminal_homotopyCategory.some)
  obtain ⟨s, hs⟩ := exists_edge_of_homotopyCategory_hom (i.hom ≫ homMk (p.map πS.inverseImage) ≫ e.hom)
  obtain ⟨hn, hc⟩ := isGerbe_inverseImage πS hK
  have hprod : IsGerbe n (overcategoryVertex p₁) :=
    ⟨(isTruncatedObject_iff_of_iso e _).1 hn,
      πS.sourceTopos.connectivityAmbient.isNConnectiveObject_of_iso e hc⟩
  obtain ⟨f, hS, hslice, hf⟩ := exists_unbandedGerbeOfSlice hX hprod
  exact ⟨s, i, f, hS, hs, hslice, hf⟩

section Coefficients

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_pointedFibreIso_of_classificationIso
    {m : ℕ} {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    (T : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [T.Full] [T.Faithful]
    (em : PureProp72212Input hX m 𝒢 (T ⋙ Grp.forget _) T rfl)
    (p : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (G : CommGrp (discreteObjectsCategory X)) (eG : G.X ≅ HomotopyCategory.mk A)
    (e : T.obj ((nerveHomotopyEquiv _).functor.obj
      ((SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p))) ≅ G.toGrp)
    (piK : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
    (P : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge)) :
    ∃ iso : (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk piK.t) ≅
        HomotopyCategory.mk A.val,
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A G.toGrp eG
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX
          (pointedObjects_source_isFinal
            ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ p.property⟩) P
      letI : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso.hom := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let := piK.cartSlice
  let := piK.grpObj
  let := grpObjOfDiscreteIso hX A G.toGrp eG
  let : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX
      (pointedObjects_source_isFinal
        ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ p.property⟩) P
  let : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk piK.t)
  let B := T.obj ((nerveHomotopyEquiv _).functor.obj
    ((SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p)))
  let := (discreteObjectsInclusion X).monObjObj B.X
  let := (discreteObjectsInclusion X).monObjObj G.X
  let e₁ : (discreteObjectsInclusion X).obj B.X ≅
      (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk piK.t) := em.fiberIso p piK P
  let e₂ : (discreteObjectsInclusion X).obj B.X ≅ (discreteObjectsInclusion X).obj G.X :=
    (discreteObjectsInclusion X).mapIso ((Grp.forget _).mapIso e)
  let e₃ : (discreteObjectsInclusion X).obj G.X ≅ HomotopyCategory.mk A.val :=
    (discreteObjectsInclusion X).mapIso eG
  have h₁ : IsMonHom e₁.hom := by
    simpa only [eqToHom_refl, Category.id_comp] using em.fiberIso_isMonHom p piK P
  have h₂ : IsMonHom e₂.hom := by
    change IsMonHom ((discreteObjectsInclusion X).map e.hom.hom.hom)
    infer_instance
  have h₃ : IsMonHom e₃.hom := isMonHom_grpObjOfDiscreteIso hX A G.toGrp eG
  refine ⟨e₁.symm ≪≫ e₂ ≪≫ e₃, ?_⟩
  change IsMonHom (e₁.inv ≫ e₂.hom ≫ e₃.hom)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- At the point of the chosen `K(G,1)`, any sphere and basepoint pullback presentation
recovers the original coefficient as a group object. -/
theorem exists_pointedFibreIso_abelianEMObject_one
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (G : CommGrp (discreteObjectsCategory X)) (eG : G.X ≅ HomotopyCategory.mk A) :
    let p := abelianEMObject hX 1 G
    ∀ (piK : SphereHomotopyGroupData hX 0 (abelianEMTarget hX 1 G))
      (P : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
        (SSet.const (abelianEMTarget hX 1 G))
        (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge)),
    ∃ iso : (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk piK.t) ≅
        HomotopyCategory.mk A.val,
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A G.toGrp eG
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX
          (pointedObjects_source_isFinal
            ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects 1 _ p.property⟩) P
      letI : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso.hom := by
  intro p piK P
  obtain ⟨em, hem⟩ := exists_pureProp72212GrpInput_areHomotopic hX
  obtain ⟨e⟩ := (areHomotopic_homotopyGroupOne_comp_inverse hX hem).2.nonempty_iso_app
    (nerveVertex G.toGrp)
  have he : (SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p) =
      HomotopyCategory.mk ((eilenbergMacLaneOneInverse hX ≫ em.F).app (op ⦋0⦌)
        (nerveVertex G.toGrp)) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    rfl
  have hG : (nerveHomotopyEquiv _).functor.obj (HomotopyCategory.mk (nerveVertex G.toGrp)) = G.toGrp :=
    (nerveHomotopyEquiv_obj_mk _).trans (Equiv.apply_symm_apply _ _)
  exact exists_pointedFibreIso_of_classificationIso hX (𝟭 _) em p A G eG
    ((nerveHomotopyEquiv _).functor.mapIso (eqToIso he ≪≫ e) ≪≫ eqToIso hG) piK P

set_option backward.isDefEq.respectTransparency false in
/-- At the point of the chosen `K(G,m+2)`, any sphere and basepoint pullback presentation
recovers the original coefficient as a group object. -/
theorem exists_pointedFibreIso_abelianEMObject
    (m : ℕ) (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (G : CommGrp (discreteObjectsCategory X)) (eG : G.X ≅ HomotopyCategory.mk A) :
    let p := abelianEMObject hX (m + 2) G
    ∀ (piK : SphereHomotopyGroupData hX (m + 1) (abelianEMTarget hX (m + 2) G))
      (P : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
        (SSet.const (abelianEMTarget hX (m + 2) G))
        (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge)),
    ∃ iso : (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk piK.t) ≅
        HomotopyCategory.mk A.val,
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A G.toGrp eG
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX
          (pointedObjects_source_isFinal
            ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects (m + 2) _ p.property⟩) P
      letI : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso.hom := by
  intro p piK P
  obtain ⟨em, hem⟩ := exists_pureProp72212CommGrpInput_areHomotopic hX m
  let h := (areHomotopic_homotopyGroupCommGrp_comp_inverse hX m hem).2
  obtain ⟨e⟩ := h.nonempty_iso_app (nerveVertex G)
  have he : (SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p) =
      HomotopyCategory.mk ((eilenbergMacLaneCommGrpInverse hX m ≫ em.F).app (op ⦋0⦌)
        (nerveVertex G)) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    rfl
  have hG : (nerveHomotopyEquiv _).functor.obj (HomotopyCategory.mk (nerveVertex G)) = G := by
    exact (nerveHomotopyEquiv_obj_mk _).trans (Equiv.apply_symm_apply _ _)
  exact exists_pointedFibreIso_of_classificationIso hX (CommGrp.forget₂Grp _) em p A G eG
    ((CommGrp.forget₂Grp _).mapIso
      ((nerveHomotopyEquiv _).functor.mapIso (eqToIso he ≪≫ e) ≪≫ eqToIso hG)) piK P

end Coefficients

end HigherToposTheory.RelativeBandFunctor
